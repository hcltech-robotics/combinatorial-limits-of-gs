"""Check the displayed examples with exact fractions. Requires Python 3.9+.

Run beside examples.json. Each solution proves attainability. General lower
bounds are mathematical results and are distinct from these finite checks.
"""
import json
from fractions import Fraction as F
from itertools import permutations
from math import prod
from pathlib import Path

def require(test, label):
    if not test:
        raise ValueError(label)

def stack(word, factors, q):
    require(len(word)==len(factors), "Missing factor")
    t=F(1)
    g=dict.fromkeys(word,F(0))
    for colour,p in zip(word,factors):
        require(0<p<1, "Invalid transmission")
        g[colour]+=t*(1-p)
        t*=p
    for c in g:
        require(prod(p for k,p in zip(word,factors) if k==c)==q,"Optical depth changed")
    require(sum(g.values())+t==1,"Gain sum changed")
    return g

def four(row,g):
    m=F(255,1024)
    require(g=={c:F(v) for c,v in row['gains'].items()},"Four-colour gains")
    require(max(abs(g[c]-m) for c in 'RGB')==F(row["max_error"]),"Maximum channel error")

def check_partition(row, wing):
    """Check every red/blue placement without floating-point roots."""
    low,high=row['min_layers'],row['max_layers']
    require((low,high)==(3,100) and row['whole_layers']==['R','B'], "Layer range")
    q=F(row['total_green_transmission'])
    w=F(row['volume_gain'])
    require(q==1-F(wing['common_opacity']) and w==F(wing['volume_gain']), "Same volume")
    gap=F(row['weight_error_bound'])
    require(w-gap==q*(w+gap) and gap>0, "Error bound from ratio constraint")
    total=0
    for n in range(low,high+1):
        # m identical green factors multiply to q. If i greens precede
        # the earlier whole layer and j precede the later one, raising
        # their weights to the m-th power removes the irrational roots.
        m=n-2
        early=[(1-q)**m*q**i for i in range(m+1)]
        late=[q**m*u for u in early]
        u,v=(w+gap)**m,(w-gap)**m
        positions=0
        for i,x in enumerate(early):
            for y in late[i:]:
                require(y<=late[i], "Later weight exceeds the ratio bound")
                require(x>=u or y<=v, "Target neighbourhood reached")
                positions+=2  # Either red or blue can come first.
        require(positions==n*(n-1),"Missed a placement")
        total+=positions
    return total

def main():
    ex=json.loads(Path(__file__).with_name('examples.json').read_text(encoding="utf-8"))
    require(len(ex['stacks'])==len(ex['blends'])==4,"Four constructions required")
    require(F(ex['pair_volume_gain'])==F(3,8) and F(ex['four_volume_gain'])==F(255,1024),"Volume gains")
    wing=ex["wing"]
    q=1-F(wing["common_opacity"])
    require(q==F(2,5) and q**3==F(wing["background_weight"]),"Three-profile transmitted weight")
    a=F(wing["volume_gain"])
    require(3*a==1-q**3,"Three-profile volume gain")
    require({row['sequence'] for row in wing['orders']}==set(map(''.join,permutations('RGB'))),"Six different orders")
    for row in wing["orders"]:
        g=stack(row["sequence"],list(map(F,row["transmissions"])),q)
        require(g=={k:F(v) for k,v in row["gains"].items()},"Three-profile order")
        require(sorted(g.values())==[F(12,125),F(6,25),F(3,5)],"Three position weights")
    pieces=ex['wing_split']
    factors=list(map(F,pieces['transmissions']))
    require(pieces['sequence']=='RBGBR',"Five-piece colour sequence")
    require(stack(pieces['sequence'],factors,q)=={c:a for c in 'RGB'},"Five-piece stack gains")
    require([prod(factors[:i]) for i in range(1,6)]==[F(26,35),F(13,25),F(26,125),F(104,875),F(8,125)],
            "Five-piece cumulative transmission")
    tested=check_partition(ex["green_partition"],wing)
    print(f"Verified the 117/875 weight bound for {tested:,} colour sequences with 3 to 100 layers and the exact five-piece match.")
    for row,expected in zip(ex["pair"],[F(1,8),F(1,8),F(0)]):
        g=stack(row['sequence'],list(map(F,row['transmissions'])),F(1,2))
        require(max(abs(g[c]-F(3,8)) for c in 'RB')==expected,"Two-colour example")
    for step in range(1,100):
        a=F(step,100)
        r=1-a
        if 5<=step<=95:
            vg=(1-r**3)/3
            gains=[stack(w,[r]*3,r) for w in permutations("RGB")]
            require(all(g!={c:vg for c in "RGB"} for g in gains),"No exact triple of weights")
            require(all(sum(g[c] for g in gains)==6*vg for c in 'RGB'),"Mean across the six orders")
            cyclic=[stack(word,[r]*3,r) for word in ("RGB","GBR","BRG")]
            require(all(sum(g[c] for g in cyclic)==3*vg for c in 'RGB'),"Cyclic mean")
        f=1-a/2
        m=(1-r*r)/2
        for word in ["RB","BR"]:
            g=stack(word,[r,r],r)
            require(all(abs(g[c]-m)==a*a/2 for c in "RB"),"Order error")
        require(stack("RBR",[f,r,r/f],r)=={"R":m,"B":m},"Split error")
    q=F(1,4)
    for n,row in enumerate(ex["stacks"],4):
        require(len(row["sequence"])==n==row["pieces"],"Piece count")
        four(row,stack(row["sequence"],list(map(F,row["transmissions"])),q))
    for n,row in enumerate(ex["blends"],1):
        require(len(row["orders"])==n and F(row["order_weight"])*n==1,"Blend weights")
        require(all(sorted(w)==sorted("RGBK") for w in row['orders']),"Expected whole orders")
        solutions=[stack(w,[q]*4,q) for w in row["orders"]]
        four(row,{k:sum(g[k] for g in solutions)/n for k in 'RGBK'})
    minimum=min(max(abs(g[c]-F(255,1024)) for c in 'RGB') for g in
                (stack(w,[q]*4,q) for w in permutations("RGBK")))
    require(minimum==F(243,1024),"Best uncut order")
    print("Verified six RGB orders at 91 opacities, two-cloud cases at 99 opacities, 24 four-cloud orders, four stacks and four blends.")

if __name__=='__main__':
    main()
