"""Check release layout, proof tokens, and template/solution coverage."""
import json
import re
from pathlib import Path

root = Path(__file__).resolve().parents[1]
config = json.loads((root/'comparator.json').read_text())
assert set(config) == {'challenge_module', 'solution_module', 'theorem_names', 'permitted_axioms'}
assert config['challenge_module']=='Challenge' and config['solution_module']=='Solution'
assert set(config['permitted_axioms']) == {'propext','Classical.choice','Quot.sound'}
names = config['theorem_names']
assert len(names) == len(set(names)) > 0
for n in ['formalization.yaml','comparator.json','LICENSE','README.md','lakefile.toml',
          'lean-toolchain','lake-manifest.json','Challenge.lean','Solution.lean']:
    assert (root/n).is_file() and not (root/n).is_symlink(), n
assert 'allowNonModules' not in (root/'lakefile.toml').read_text()
assert (root/'lean-toolchain').read_text().strip() == 'leanprover/lean4:v4.36.0'
assert 'Apache License' in (root/'LICENSE').read_text()
assert 'Apache-2.0' in (root/'formalization.yaml').read_text()
assert names == re.findall(r'^  - lean: "([^"]+)"', (root/'formalization.yaml').read_text(),re.M)
assert 'import Challenge' not in (root/'Solution.lean').read_text()
for module in ['Challenge','Solution']:
    body = (root/f'{module}.lean').read_text().split('namespace Sz.Result\n')[1]
    assert ['Sz.Result.'+s for s in re.findall(r'^theorem (\w+)',body,re.M)] == names
blocked = re.compile(r'\b(?:sorr' + r'y|ad' + r'mit|axi' + r'om|native_' + r'decide|un' + r'safe|implemented_' + r'by)\b')
def sources(base):
    for path in sorted(base.iterdir()):
        if path.name in ('.lake','.git','__pycache__'):continue
        assert not path.is_symlink(),path
        if path.is_dir(): yield from sources(path)
        elif path.suffix == '.lean':yield path
files = list(sources(root))
for p in files:
    data=p.read_text()
    lines=data.splitlines()
    assert lines[0]=='module',p
    assert len(lines)<=10000,p
    if p == root/'Challenge.lean':
        assert len(lines)<=1000 and p.stat().st_size <= 100*1024
        assert len(re.findall(r'^  sorr' + r'y$',data,re.M))==len(names)
        data=re.sub(r'^  sorr' + r'y$','',data,flags=re.M)
        assert all(x.startswith('public import Mathlib.') or x == 'public import Sz.Base' for x in lines if 'import ' in x)
    else:
        assert 'import Challenge' not in data
    assert not blocked.search(data),p
    print(f'{p.relative_to(root)} {len(lines)} lines {p.stat().st_size} bytes')
print('PASS regular files, module headers, size limits, forbidden-token check, metadata')
print(f'PASS {len(files)} Lean modules, {len(names)} aligned comparator entries')
