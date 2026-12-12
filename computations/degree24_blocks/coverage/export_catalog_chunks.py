"""Exports the TransGrp catalogue in chunks, serially through run_capped.py."""
import subprocess,sys
from pathlib import Path
root=Path(__file__).resolve().parents[1]
chunks=[(6,1,16),(8,1,50),(9,1,34),(12,1,301),(16,1,1954),(18,1,983)]
chunks += [(24,start,min(start+999,25000)) for start in range(1,25001,1000)]
(root/'coverage/chunks').mkdir(exist_ok=True)
(root/'coverage/drivers').mkdir(exist_ok=True)
for k,a,b in chunks:
 label=f'catalog_{k}_{a}_{b}'
 driver=root/f'coverage/drivers/{label}.g'
 target=f'coverage/chunks/{label}.jsonl'
 driver.write_text(f'Read("coverage/catalog_producer.g");\nCoverageExport({k},{a},{b},"{target}");\nQUIT;\n')
 result=subprocess.run([sys.executable,str(root/'run_capped.py'),'--timeout','120',label,str(driver)],
                        cwd=root,capture_output=True,text=True)
 print(result.stdout[-500:],flush=True)
 if result.returncode:
  print(result.stderr,flush=True)
  raise SystemExit(result.returncode)
print('ALL CATALOG CHUNKS EXPORTED',flush=True)
