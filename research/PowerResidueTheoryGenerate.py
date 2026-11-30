"""Generate the h=27 modular monoid certificate; no numerical conjecture used."""
from pathlib import Path
from collections import deque

H, PERIOD = 27, 15840
SMALL = [3,5,7,11,13,17,19,23]
PARAMS = [(3,q) for q in [3,5,7,11,13,17,19,23,31,37,41,67,89,193]]+[(6,17)]
supports = [tuple(p for p in SMALL if pow(2,e,p)==H%p) for e in range(PERIOD)]
sets = sorted(set(supports), key=lambda t:(-len(t),t))

def closure(ps,m):
    seen={1%m}; todo=deque(seen)
    while todo:
        x=todo.popleft()
        for p in ps:
            y=p*x%m
            if y not in seen:
                seen.add(y);todo.append(y)
    return sum(1<<x for x in seen)

candidates=[]
for A,q in PARAMS:
    m=2**A*q
    values=[(pow(2,e,q)-H)%q for e in range(PERIOD)]
    # Direct residues modulo the full modulus correspond to e >= 6.
    vals=[(64*pow(2,r,m)-H)%m for r in range(PERIOD)]
    for ps in sets:
        if q in ps:continue
        mask=closure(ps,m)
        cover=0
        for r in range(PERIOD):
            if set(supports[(r+6)%PERIOD]).issubset(ps) and not (mask>>vals[r]&1):
                cover|=1<<r
        if cover:candidates.append((cover,A,q,ps,mask))

todo=(1<<PERIOD)-1
chosen=[]
while todo:
    row=max(candidates,key=lambda x:(x[0]&todo).bit_count())
    assert row[0]&todo, 'cover is incomplete'
    todo &= ~row[0]
    chosen.append(row)
    print(row[1:4], 'covers',row[0].bit_count(),'left',todo.bit_count(),flush=True)

rows='private def rows : List Row := [\n'+''.join(
    f'  \u27e8{q}, {2**A}, [{",".join(map(str,ps))}], {mask}\u27e9,\n'
    for _,A,q,ps,mask in chosen)+']\n\n'
source=Path(__file__).with_name('PowerResidueTheoryTwentySeven.lean')
assert rows in source.read_text(encoding='utf-8')
print('all exponent classes covered; exact',len(chosen),'source rows matched')
