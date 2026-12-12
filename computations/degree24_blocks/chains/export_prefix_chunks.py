"""Exports the chain certificates of the selected actions, in chunks of 30, serially through run_capped.py."""
import json,subprocess,sys
from pathlib import Path
root=Path(__file__).resolve().parents[1]
manifest=json.loads((root/'coverage/selected_actions.json').read_text())
assert manifest['full_catalog']
actions=manifest['actions']
(root/'chains/chunks').mkdir(exist_ok=True)
(root/'chains/drivers').mkdir(exist_ok=True)
for offset in range(0,len(actions),30):
 selected=actions[offset:offset+30]
 label=f'prefix_{offset:04d}_{offset+len(selected):04d}'
 driver=root/f'chains/drivers/{label}.g'
 target=f'chains/chunks/{label}.jsonl'
 pairs=[[x['degree'],x['index']] for x in selected]
 driver.write_text('Read("chains/encode.g");\nUPExportSelected('+json.dumps(pairs)+',"'+target+'");\nQUIT;\n')
 result=subprocess.run([sys.executable,str(root/'run_capped.py'),'--timeout','120',label,str(driver)],
                        cwd=root,capture_output=True,text=True)
 print(result.stdout[-2000:],flush=True)
 if result.returncode:
  print(result.stderr,flush=True);raise SystemExit(result.returncode)
print('ALL PREFIX CHUNKS EXPORTED',flush=True)
