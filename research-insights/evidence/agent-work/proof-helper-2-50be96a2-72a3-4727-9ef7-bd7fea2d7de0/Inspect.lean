import ArtinDeligne
import Proofs.UniversalBrinkHowlettCover
import Proofs.AtomicMatsumoto
import Proofs.StandardGeodesicCorrespondence

set_option autoImplicit false
open Set Function
open scoped Topology ContDiff Manifold

#check CompactExhaustion.choice
#check ChartedSpace.locallyCompactSpace
#check LocallyCompactSpace.sigmaCompactSpace
#check ContinuousLinearMap.contMDiff
#check ContinuousLinearMap.mfderiv_eq
#check ContMDiffOn.contMDiffAt
#check ContMDiffAt.mdifferentiableAt
#check mfderiv_comp
#check ContMDiff.add
#check contMDiff_iff_contDiff
#check hasFDerivAt_const_add
#check HasFDerivAt.hasMFDerivAt
#check HasMFDerivAt.mfderiv
#check Set.finite_Iio
#check Set.finite_lt_nat
#check Set.Finite.biUnion
#check Set.Finite.fiber
#check PreAbstractSimplicialComplex
#check Continuous.exists_contMDiff_approx_and_eqOn
#check exists_embedding_euclidean_of_compact
