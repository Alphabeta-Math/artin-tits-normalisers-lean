import Support
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 800000
open CategoryTheory Limits HomologicalComplex Opposite
open scoped Simplicial
/- Internal algebraic comparison for Research insight 02, numbered argument 4,
   Immediate dependency mayer-vietoris.  Append after the supplied adapters. -/
namespace BinarySingularDescent

-- This is also the body of the supplied chainPreservesPushouts instance.
-- Evaluation in degree n is evaluation of the simplicial set followed by
-- the coproduct of copies of Q indexed by its n-simplices.
lemma chainPreservesPushouts_by_degree : PreservesColimitsOfShape WalkingSpan F := by
  apply HomologicalComplex.preservesColimitsOfShape_of_eval
  intro n
  change PreservesColimitsOfShape WalkingSpan
    ((evaluation _ _).obj (op (SimplexCategory.mk n)) ⋙ sigmaConst.obj Q)
  infer_instance

noncomputable def cokernelComparisonIso (X : TopCat.{0}) (A B : Set X) :
    let i : TopCat.of {x : X // x ∈ A ∩ B} ⟶ TopCat.of A :=
      TopCat.ofHom (ContinuousMap.inclusion Set.inter_subset_left)
    let j : TopCat.of {x : X // x ∈ A ∩ B} ⟶ TopCat.of B :=
      TopCat.ofHom (ContinuousMap.inclusion Set.inter_subset_right)
    cokernel (biprod.lift (C.map i) (-(C.map j))) ≅
      (TopCat.toSSet.subcomplexOfSet A ⊔
        TopCat.toSSet.subcomplexOfSet B).toSSet.chainComplex Q := by
  dsimp only
  letI : PreservesColimitsOfShape WalkingSpan F := chainPreservesPushouts_by_degree
  let hp := (singularPushout X A B).map F
  exact (cokernelIsCokernel _).coconePointUniqueUpToIso hp.isColimitCokernelCofork

lemma cokernelComparisonIso_π (X : TopCat.{0}) (A B : Set X) :
    let i : TopCat.of {x : X // x ∈ A ∩ B} ⟶ TopCat.of A :=
      TopCat.ofHom (ContinuousMap.inclusion Set.inter_subset_left)
    let j : TopCat.of {x : X // x ∈ A ∩ B} ⟶ TopCat.of B :=
      TopCat.ofHom (ContinuousMap.inclusion Set.inter_subset_right)
    cokernel.π (biprod.lift (C.map i) (-(C.map j))) ≫
        (cokernelComparisonIso X A B).hom =
      biprod.desc (F.map (leftMap A B)) (F.map (rightMap A B)) := by
  dsimp only
  exact IsColimit.comp_coconePointUniqueUpToIso_hom
    (cokernelIsCokernel _)
    (((singularPushout X A B).map F).isColimitCokernelCofork)
    WalkingParallelPair.one

end BinarySingularDescent

#print axioms BinarySingularDescent.chainPreservesPushouts_by_degree
#print axioms BinarySingularDescent.cokernelComparisonIso
#print axioms BinarySingularDescent.cokernelComparisonIso_π
