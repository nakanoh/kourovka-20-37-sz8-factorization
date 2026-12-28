"""Check the transitive dependencies of all comparison targets."""
import json, re, subprocess
from pathlib import Path

config = json.loads(Path('comparator.json').read_text())
names = config['theorem_names']
allowed = set(config['permitted_axioms'])
assert allowed == {'propext','Classical.choice','Quot.sound'}
cmd = ['module','import Solution'] + ['#print axioms '+name for name in names]
out = subprocess.run(['lake','env','lean','--stdin'],input='\n'.join(cmd)+'\n',
                     text=True,stdout=subprocess.PIPE)
print(out.stdout,end='')
out.check_returncode()
seen = set()
pattern = r"'([^']+)' (?:depends on axioms: \[([^\]]*)\]|does not depend on any axioms)"
for name,raw in re.findall(pattern,out.stdout):
    used = {s.strip() for s in raw.split(',') if s.strip()}
    assert used <= allowed, (name,used-allowed)
    seen.add(name)
assert seen == set(names), seen ^ set(names)
print(f'PASS all {len(names)} comparison targets, transitive dependencies within allowlist')
