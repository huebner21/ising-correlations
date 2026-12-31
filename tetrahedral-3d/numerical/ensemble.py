"""Spread of finite sums over the public numerical bootstrap spectra.
Use python-flint 0.9.0. Supply the original zenodo_data.zip, DOI
10.5281/zenodo.25297979. Store beside verify.py. No distributional model.
"""
from pathlib import Path
from statistics import median
import csv
import hashlib
import json
import sys
import zipfile

from verify import Ball, Q, leg, radial

def rational(f):
    return Ball(Q(f["numerator"],f["denominator"]))

def families(obj, spectrum, objective):
    dim = obj["externalDims"]
    vec = obj["objective"]["contents"][0]["toVector"]
    sigma = rational(dim["deltaSig"])
    norm2 = abs(Ball(objective))
    # The magnitude of the stress coefficient in the unit-normalized scalar channel is
    # delta_sigma * (lambda_B + lambda_F).
    yield 0, rational(dim["deltaEps"]), norm2*rational(vec[2])**2
    yield 2, Ball(3), norm2*(sigma*(rational(vec[0])+rational(vec[1])))**2
    for ch in spectrum:
        j,parity,z2 = ch["channel"]
        if j%2 or j>=20 or parity!="ParityEven" or z2!="Z2Even":
            continue
        assert float(ch["error"])<1
        for row in ch["states"]:
            d = Ball(row["Delta"])
            w = Ball(row["lambda"][1 if j<4 else 2])**2
            if d<20 and w>0:
                yield j,d,w

def test(obj,spectrum,objective):
    r = 2-Ball(3).sqrt()
    values = {lim: Ball(0) for lim in [12,16,20]}
    for j,d,w in families(obj,spectrum,objective):
        n = max(k for k in range(11) if d+2*k<20)
        fac = w*(4*r)**d
        for k,level in enumerate(radial(j,d,n)):
            off = sum(v*leg(ell)[0] for ell,v in level.items())
            for lim in values:
                if d+2*k<lim:
                    values[lim] += fac*off
            fac *= r*r
    result = [(1+a)/3 for a in values.values()]
    assert all(v.rad()<1e-14 for v in result)
    return [float(v) for v in result]

def main(fname):
    assert hashlib.sha256(Path(fname).read_bytes()).hexdigest()=="59b41a4efcbcb38b23e77b05c768f1e2e90993b1951d2386cbee79f629e95b6f"
    with zipfile.ZipFile(fname) as z:
        def read(name):
            return json.loads(z.read("zenodo_data/"+name))
        catalogue=read("catalogue.json")
        assert len(catalogue)==117
        rows=[]
        for i,rec in enumerate(catalogue):
            spec=read(rec["spectrum_path"])
            assert spec["run_key"]==rec["run_key"] and spec["result"]==rec["result"]
            obj=rec["run_key"]["boundKey"]
            label=("22C" if i<68 else "26A" if i<97 else "26C")
            assert len(obj["spectrum"]["deltaGaps"])==(20 if label=="26A" else 4)
            rows.append([i,label,rec["result"]["terminateReason"]]+test(obj,spec["spectrum"],rec["result"]["primalObjective"]))
        out=csv.writer(sys.stdout,lineterminator="\n")
        out.writerow(["index","sample","termination","Q12","Q16","Q20"])
        out.writerows(rows)
        for label in ["22C","26A","26C","all"]:
            sel=[r for r in rows if r[1]==label or label=="all"]
            print(label,len(sel),"iteration limit",sum(r[2]=="MaxIterationsExceeded" for r in sel),file=sys.stderr)
            for i in [3,4,5]:
                a=sorted(r[i] for r in sel)
                print(["Q12","Q16","Q20"][i-3],min(a),median(a),max(a),file=sys.stderr)
            print("max difference 16 to 20",max(abs(r[4]-r[5]) for r in sel),file=sys.stderr)

if __name__=="__main__":
    if not __debug__:
        raise SystemExit("Run without -O so that all checks execute")
    main(sys.argv[1])
