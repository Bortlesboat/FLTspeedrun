import cProfile, pstats, sys, p2, p3, named
F,p1=p2.load(sys.argv[1]); P=p3.Plan3(F,p1,dict(named=named.named(sys.argv[1]),at=named.with_at()))
pr=cProfile.Profile(); pr.enable(); P.run3(); pr.disable()
print(P.secs, dict(P.log), P.trace); pstats.Stats(pr).sort_stats('tottime').print_stats(14)
