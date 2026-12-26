"""Section variables of a file, simulated on its text and checked against what Lean reported."""
import json, re, os, collections, golf
from binders_lib import groups, DECL
KIND={'(':0,'{':1,'⦃':2,'[':3}

class Var:
    __slots__=('uid','name','kind','ty','deps','cmd')
    def __init__(s,uid,name,kind,ty,deps,cmd): s.uid,s.name,s.kind,s.ty,s.deps,s.cmd=uid,name,kind,ty,deps,cmd

def root(tok):
    """first component of a name token, without guillemets"""
    if tok.startswith('.'): return None
    m=re.match(r'«([^»]*)»|([^\W\d][\w\'!?₀-₉ₐ-ₜ]*)',tok)
    return (m[1] or m[2]) if m else None

def refs(ty,scope):
    """uids of the variables that a type text mentions"""
    out=[]
    for t in ty:
        r=root(t)
        if r in scope and scope[r].uid not in out: out.append(scope[r].uid)
    return out

def head(ts):
    """index of the declaration keyword in the tokens of a command, or None"""
    for i,x in enumerate(ts):
        if x[3] in DECL: return i
    return None

class File:
    def __init__(self,path):
        d=json.load(open(path,encoding='utf-8')); self.rel=d['file']; self.cmds=d['cmds']; self.ctx={int(k):v for k,v in d['ctx'].items()}
        self.run()

    def run(self):
        stack=[[]]; self.uid=0; self.vars={}; self.decls=[]; self.bad=[]; self.other=collections.Counter()
        for c in self.cmds:
            ts=golf.ltoks(c['text']); s=[x[3] for x in ts]; k=s[0] if s else ''
            if k=='noncomputable' and len(s)>1 and s[1]=='section': k='section'
            if k in('section','namespace'): stack.append(list(stack[-1])); continue
            if k=='end':
                if len(stack)>1: stack.pop()
                continue
            if k=='variable' and 'in' not in s[-1:]:
                g,j=groups(ts,1,len(ts))
                if j>=len(ts):
                    self.declare(stack,g,c['i']); continue
            i=c['i']; x=self.ctx.get(i)
            pre=[]                       # `variable .. in` before a declaration
            if x is None or x['vars'] is None:
                self.other[k]+=1; continue
            scope=[self.vars_[-1] for self.vars_ in []] or stack[-1]
            names=[v.name for v in scope]
            lean=[('_' if v[0]=='inst' or v[1]==3 else v[0]) for v in x['vars']]
            mine=[('_' if v.kind==3 else v.name) for v in scope]
            ok=mine==lean and [v.kind for v in scope]==[v[1] for v in x['vars']]
            if not ok: self.bad.append((i,mine,lean))
            self.decls.append((i,c,ts,list(scope) if ok else None,x))
        return self

    def declare(self,stack,g,cmd):
        for o,ns,ty,c in g:
            top=stack[-1]; scope={v.name:v for v in top if v.name}
            tt=ty.split() if ty else []
            if o=='[':
                name=''
                if len(tt)>2 and tt[1]==':' : name=root(tt[0]) or ''; tt=tt[2:]
                self.uid+=1; v=Var(self.uid,name,3,tuple(tt),refs(tt,scope),cmd); self.vars[v.uid]=v; top.append(v); continue
            for n in ns:
                n=root(n)
                if not tt:
                    scope={v.name:v for v in top if v.name}
                if not tt and n in scope:                    # only the bracket changes
                    old=scope[n]; self.uid+=1
                    v=Var(self.uid,n,KIND[o],old.ty,old.deps,cmd); self.vars[v.uid]=v
                    top[top.index(old)]=v; new={old.uid:v.uid}
                    # what depended on the old one depends on this one
                    for j,w in enumerate(top):
                        if any(d in new for d in w.deps):
                            self.uid+=1; w2=Var(self.uid,w.name,w.kind,w.ty,[new.get(d,d) for d in w.deps],w.cmd); self.vars[w2.uid]=w2; top[j]=w2; new[w.uid]=w2.uid
                    continue
                self.uid+=1; v=Var(self.uid,n,KIND[o],tuple(tt),refs(tt,scope),cmd); self.vars[v.uid]=v; top.append(v)

if __name__=='__main__':
    import sys
    tot=collections.Counter()
    for f in sorted(os.listdir('ctx')):
        F=File('ctx/'+f); tot['files']+=1; tot['decls']+=len(F.decls); tot['bad']+=len(F.bad)
        if F.bad: print(F.rel,len(F.decls),'bad',len(F.bad),F.bad[0][0],F.bad[0][1][-9:],F.bad[0][2][-9:])
        for k,v in F.other.items(): tot['other '+k]+=v
    print(dict(tot))
