export GOLF_LOGS=$OUT/logs; mkdir -p $GOLF_LOGS; export PATH=$HOME/.elan/bin:$PATH; rm -f $OUT/p1/*.json
printf '%s\n' OAI/NumberTheory/Transcendence/Shared/SpectralBooks/Fermion.lean OAI/M248.lean OAI/NumberTheory/Transcendence/Tensor/Diagonal/DiskRouting.lean OAI/M274.lean | xargs -P 4 -n 1 timeout 300 python3 -u p1.py $OUT/p1
python3 - <<'P'
import json,os,collections
o=os.environ['OUT']+'/p1'
for f in sorted(os.listdir(o)):
    for r in json.load(open(o+'/'+f))['decls']:
        if not r['ok']: print(f[:30],r['i'],r.get('name','')[-40:],r['why'][:1500]); print()
P
