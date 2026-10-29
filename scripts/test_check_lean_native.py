"""Small fake-Lake regressions for optional native inputs; no Lean or C builds."""
from pathlib import Path
from unittest.mock import patch
import contextlib
import hashlib
import importlib.util
import io
import json
import sys
import tempfile
import unittest

ROOT = Path(__file__).resolve().parents[1]
spec = importlib.util.spec_from_file_location('runner', ROOT / 'scripts/check_lean.py')
runner = importlib.util.module_from_spec(spec)
spec.loader.exec_module(runner)


class NativeInputs(unittest.TestCase):
    def setUp(self):
        self.temp = tempfile.TemporaryDirectory(prefix='native-checker-test-')
        self.base = Path(self.temp.name).resolve()
        self.root = self.base / 'repo'
        self.formal = self.root / 'formal'
        self.formal.mkdir(parents=True)
        self.logs = self.base / 'logs'
        self.source = self.formal / 'A.lean'
        self.source.write_text('def a := 1\n')
        self.plugin = self.base / 'plugin.dylib'
        self.plugin.write_text('fake plugin; never loaded by Lean')
        self.input = self.base / 'input.txt'
        self.input.write_text('original')
        self.fake = self.base / 'fake-lake'
        self.fake.write_text(f'''#!{sys.executable}
from pathlib import Path
import sys
a=sys.argv
Path(a[a.index('-o')+1]).write_text('new object')
source=Path(a[a.index('-o')-1]).read_text()
if '-c' in a and 'NO_C' not in source:
    Path(a[a.index('-c')+1]).write_text('emitted C')
if 'MUTATE' in source:
    Path({str(self.input)!r}).write_text('changed during check')
''')
        self.fake.chmod(0o700)

    def tearDown(self):
        self.temp.cleanup()

    def item(self):
        return dict(path=str(self.plugin), sha256=runner.digest(self.plugin),
                    initializer='initialize_Selected',
                    input_hashes={str(self.input): runner.digest(self.input)})

    def check(self, *, emit=False, items=None):
        args = ['check_lean.py', 'A.lean', '--lake', str(self.fake),
                '--log-dir', str(self.logs)]
        if emit:
            args.append('--native-emit-c')
        if items is not None:
            manifest = self.base / 'plugins.json'
            manifest.write_text(json.dumps(dict(schema='selected-native-plugins-v1', plugins=items)))
            args += ['--native-plugin-manifest', str(manifest)]
        with patch.object(runner, 'ROOT', self.root), patch.object(runner, 'FORMAL', self.formal), \
                patch.object(sys, 'argv', args), contextlib.redirect_stdout(io.StringIO()):
            code = runner.main()
        return code, json.loads((self.logs / 'A.json').read_text())

    def test_default_then_c_output_fingerprinted(self):
        self.assertEqual(self.check()[0], 0)
        code, receipt = self.check(emit=True)
        self.assertEqual(code, 0)
        self.assertTrue(any(p.endswith('/A.c') for p in receipt['output_hashes']))

    def test_missing_c_fails_and_preserves_old_object(self):
        self.assertEqual(self.check()[0], 0)
        obj = self.formal / '.lake/build/lib/lean/A.olean'
        obj.write_text('previous artifact')
        self.source.write_text('NO_C')
        code, receipt = self.check(emit=True)
        self.assertEqual(code, 1)
        self.assertFalse(receipt['success'])
        self.assertEqual(obj.read_text(), 'previous artifact')

    def test_valid_plugin_inputs_recorded(self):
        code, receipt = self.check(items=[self.item()])
        self.assertEqual(code, 0)
        self.assertEqual(receipt['native_plugin_inputs'][str(self.plugin)], runner.digest(self.plugin))
        self.assertEqual(receipt['native_plugin_inputs'][str(self.input)], runner.digest(self.input))

    def test_invalid_plugins_fail_before_spawn(self):
        for kind in ['stale', 'missing', 'empty', 'initializer', 'duplicate']:
            with self.subTest(kind=kind):
                item = self.item()
                if kind == 'stale': item['input_hashes'][str(self.input)] = '0' * 64
                if kind == 'missing': item['path'] = str(self.base / 'missing')
                if kind == 'empty': item['input_hashes'] = {}
                if kind == 'initializer': item['initializer'] = 'invalid symbol name'
                code, receipt = self.check(items=[item, item] if kind == 'duplicate' else [item])
                self.assertEqual(code, 1)
                self.assertNotIn('child_pgid', receipt)

    def test_midrun_native_input_change_prevents_success(self):
        self.source.write_text('MUTATE')
        code, receipt = self.check(items=[self.item()])
        self.assertEqual(code, 1)
        self.assertFalse(receipt['inputs_unchanged'])
        self.assertEqual(receipt['reason'], 'input fingerprint changed during check')


if __name__ == '__main__':
    unittest.main()
