import CubeCycleIntegration

example : MeridianChains.CubeCycleEndpoint := MeridianChains.cube_cycle

-- RemainingGoals.CubeCycle in the supplied RemainingGoals.lean is the abbreviation
-- MeridianChains.CubeCycleEndpoint, so the same proof term closes that goal.

#check MeridianChains.cube_cycle
#check MeridianChains.torusChain_isCycle
#print axioms MeridianChains.cube_cycle
#print axioms MeridianChains.boundary_eq_chainBoundary
#print axioms MeridianChains.torusChain_isCycle
#print axioms MeridianChains.pointChain_isCycle
