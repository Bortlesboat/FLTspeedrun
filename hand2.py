q='best_d/OAI.NumberTheory.Beal.WindowPrice.Existence.lean'; s=open(q,encoding='utf-8').read(); a='one_mul,\n            Cone.Env.Mux.base_scale,\n            Band.scale_one'; assert s.count(a)==1
open(q,'w',encoding='utf-8',newline='\n').write(s.replace(a,'one_mul,\n            Band.scale_one'))
