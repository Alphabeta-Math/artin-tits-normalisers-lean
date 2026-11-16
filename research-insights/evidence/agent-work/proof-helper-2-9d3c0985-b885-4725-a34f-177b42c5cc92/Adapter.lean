import Port
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 0
open CategoryTheory Limits HomologicalComplex Opposite
open scoped Simplicial
namespace BinarySingularDescent
noncomputable abbrev Q := ModuleCat.of Rat Rat
noncomputable abbrev C := (AlgebraicTopology.singularChainComplexFunctor (ModuleCat.{0} Rat)).obj Q
noncomputable abbrev F := (SSet.chainComplexFunctor (ModuleCat.{0} Rat)).obj Q
noncomputable def inclusion {X : TopCat.{0}} (V : Set X) : TopCat.of V ⟶ X :=
  TopCat.ofHom ⟨Subtype.val, continuous_subtype_val⟩
lemma singular_mono {X Y : TopCat.{0}} (f : X ⟶ Y) (hf : Function.Injective f) :
    Mono (TopCat.toSSet.map f) := by
  rw [NatTrans.mono_iff_mono_app]
  intro ⟨⟨n⟩⟩
  rw [CategoryTheory.mono_iff_injective]
  intro x y h
  apply (TopCat.toSSetObjEquiv _ _).injective
  ext t
  exact hf (DFunLike.congr_fun ((TopCat.toSSetObjEquiv Y (op ⦋n⦌)).congr_arg h) t)
noncomputable def subspaceIso {X : TopCat.{0}} (V : Set X) :
    TopCat.toSSet.obj (TopCat.of V) ≅ (TopCat.toSSet.subcomplexOfSet V).toSSet := by
  letI : Mono (TopCat.toSSet.map (inclusion V)) := singular_mono _ Subtype.val_injective
  exact asIso (SSet.Subcomplex.toRange (TopCat.toSSet.map (inclusion V)))
@[reassoc (attr := simp)]
lemma subspaceIso_ι {X : TopCat.{0}} (V : Set X) :
    (subspaceIso V).hom ≫ (TopCat.toSSet.subcomplexOfSet V).ι =
      TopCat.toSSet.map (inclusion V) := rfl
instance chainPreservesPushouts : PreservesColimitsOfShape WalkingSpan F := by
  apply HomologicalComplex.preservesColimitsOfShape_of_eval
  intro n
  change PreservesColimitsOfShape WalkingSpan
    ((evaluation _ _).obj (op (SimplexCategory.mk n)) ⋙ (sigmaConst.obj Q))
  infer_instance
noncomputable def leftMap {X : TopCat.{0}} (A B : Set X) :
    TopCat.toSSet.obj (TopCat.of A) ⟶
      (TopCat.toSSet.subcomplexOfSet A ⊔ TopCat.toSSet.subcomplexOfSet B).toSSet :=
  (subspaceIso A).hom ≫ SSet.Subcomplex.homOfLE le_sup_left
noncomputable def rightMap {X : TopCat.{0}} (A B : Set X) :
    TopCat.toSSet.obj (TopCat.of B) ⟶
      (TopCat.toSSet.subcomplexOfSet A ⊔ TopCat.toSSet.subcomplexOfSet B).toSSet :=
  (subspaceIso B).hom ≫ SSet.Subcomplex.homOfLE le_sup_right
lemma singularPushout (X : TopCat.{0}) (A B : Set X) :
    IsPushout
      (TopCat.toSSet.map (TopCat.ofHom (ContinuousMap.inclusion (Set.inter_subset_left : A ∩ B ⊆ A))))
      (TopCat.toSSet.map (TopCat.ofHom (ContinuousMap.inclusion (Set.inter_subset_right : A ∩ B ⊆ B))))
      (leftMap A B) (rightMap A B) := by
  let SA := TopCat.toSSet.subcomplexOfSet A
  let SB := TopCat.toSSet.subcomplexOfSet B
  let sq : (SA ⊓ SB).BicartSq SA SB (SA ⊔ SB) := ⟨rfl, rfl⟩
  let eI := subspaceIso (A ∩ B) ≪≫
    SSet.Subcomplex.eqToIso (TopCat.toSSet.subcomplexOfSet_inter A B)
  apply sq.isPushout.of_iso' eI (subspaceIso A) (subspaceIso B) (Iso.refl _)
  · apply (cancel_mono SA.ι).1
    simp only [eI, SA, SB, Iso.trans_hom, SSet.Subcomplex.eqToIso_hom, Category.assoc,
      SSet.Subcomplex.homOfLE_ι, subspaceIso_ι, ← Functor.map_comp]
    rfl
  · apply (cancel_mono SB.ι).1
    simp only [eI, SA, SB, Iso.trans_hom, SSet.Subcomplex.eqToIso_hom, Category.assoc,
      SSet.Subcomplex.homOfLE_ι, subspaceIso_ι, ← Functor.map_comp]
    rfl
  · rfl
  · rfl
end BinarySingularDescent
