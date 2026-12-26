"""dump.py FILE OUT: commands of a file and the section variables that every declaration uses."""
import golf, json, sys, os
for rel in sys.argv[2:]:
    w=golf.Worker(rel,threads=1); w.send({"op":"ctx"}); ctx={}
    while True:
        m=w.q.get(timeout=900)
        if m is None or m.get("op")=="end": break
        ctx[m["i"]]=m
    json.dump({"file":rel,"cmds":[{k:c[k] for k in ("i","start","stop","ms","kind","consts","proofs","errs","text")} for c in w.cmds],"ctx":ctx},
              open(os.path.join(sys.argv[1],rel.replace("/",".")[:-5]+".ctx.json"),"w"),ensure_ascii=False)
    print(rel,len(w.cmds),len(ctx),flush=True); w.close()
