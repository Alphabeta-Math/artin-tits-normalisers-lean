import Mathlib
import ArtinDeligne
import Proofs.UniversalBrinkHowlettCover
import Proofs.AtomicMatsumoto
import Proofs.StandardGeodesicCorrespondence
open CategoryTheory Limits HomologicalComplex Opposite
open scoped Simplicial
#check IsPushout.map
#check Functor.map_isPushout
#check SSet.Subcomplex.BicartSq.isPushout
#check Lattice.BicartSq.of_isPushout
#check Lattice.BicartSq.of_sup_eq_inf_eq
#check IsColimit.coconePointUniqueUpToIso
#check cokernel.isoOfπ
#check CokernelCofork.IsColimit.isIso_π
#check HomotopyEquiv.homologyIso
example : PreservesColimitsOfShape WalkingSpan
    ((SSet.chainComplexFunctor (ModuleCat.{0} Rat)).obj (ModuleCat.of Rat Rat)) := by
  apply HomologicalComplex.preservesColimitsOfShape_of_eval
  intro n
  change PreservesColimitsOfShape WalkingSpan
    ((evaluation _ _).obj (op (SimplexCategory.mk n)) ⋙
      (sigmaConst.obj (ModuleCat.of Rat Rat)))
  infer_instance
