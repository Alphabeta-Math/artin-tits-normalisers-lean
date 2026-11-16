import Port
/-
Internal adapter for the supplied support. No additional imports are required.
Alphabeta Math, Research insight 02, numbered argument 4 (Mayer--Vietoris context):
https://alphabetamath.cc/research-portal/artin-tits-normalisers-2509-21915/open-questions-and-potential-solutions
This adapter works for arbitrary subsets; openness belongs to the later small-chain comparison.

Mathlib, Apache-2.0, revision 65d730f7150f21fdfa32f3e73a3f549c1f96a0e9:
* SSet.Subcomplex.toRange, toRange_ι, eqToIso, homOfLE_ι:
  https://github.com/leanprover-community/mathlib4/blob/65d730f7150f21fdfa32f3e73a3f549c1f96a0e9/Mathlib/AlgebraicTopology/SimplicialSet/Subcomplex.lean
* SSet.Subcomplex.BicartSq.isPushout:
  https://github.com/leanprover-community/mathlib4/blob/65d730f7150f21fdfa32f3e73a3f549c1f96a0e9/Mathlib/AlgebraicTopology/SimplicialSet/SubcomplexColimits.lean
* CategoryTheory.IsPushout.of_iso':
  https://github.com/leanprover-community/mathlib4/blob/65d730f7150f21fdfa32f3e73a3f549c1f96a0e9/Mathlib/CategoryTheory/Limits/Shapes/Pullback/IsPullback/Basic.lean

Supplied support, Joël Riou, Apache-2.0 source-header notice, revision
582239cb501207d0bfb089935a7c2d2068f753d1:
TopCat.toSSet.subcomplexOfSet, TopCat.toSSet.subcomplexOfSet_inter:
https://github.com/joelriou/excision/blob/582239cb501207d0bfb089935a7c2d2068f753d1/Excision/SmallSimplices.lean
-/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 0
open CategoryTheory Limits HomologicalComplex Opposite
open scoped Simplicial
namespace BinarySingularDescent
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
noncomputable def leftMap {X : TopCat.{0}} (A B : Set X) :
    TopCat.toSSet.obj (TopCat.of A) ⟶
      (TopCat.toSSet.subcomplexOfSet A ⊔ TopCat.toSSet.subcomplexOfSet B).toSSet :=
  (subspaceIso A).hom ≫ SSet.Subcomplex.homOfLE le_sup_left
noncomputable def rightMap {X : TopCat.{0}} (A B : Set X) :
    TopCat.toSSet.obj (TopCat.of B) ⟶
      (TopCat.toSSet.subcomplexOfSet A ⊔ TopCat.toSSet.subcomplexOfSet B).toSSet :=
  (subspaceIso B).hom ≫ SSet.Subcomplex.homOfLE le_sup_right
@[reassoc (attr := simp)]
lemma leftMap_ι {X : TopCat.{0}} (A B : Set X) :
    leftMap A B ≫
      (TopCat.toSSet.subcomplexOfSet A ⊔ TopCat.toSSet.subcomplexOfSet B).ι =
      TopCat.toSSet.map (inclusion A) := by
  simp [leftMap]

@[reassoc (attr := simp)]
lemma rightMap_ι {X : TopCat.{0}} (A B : Set X) :
    rightMap A B ≫
      (TopCat.toSSet.subcomplexOfSet A ⊔ TopCat.toSSet.subcomplexOfSet B).ι =
      TopCat.toSSet.map (inclusion B) := by
  simp [rightMap]

noncomputable def interIso {X : TopCat.{0}} (A B : Set X) :
    TopCat.toSSet.obj (TopCat.of (A ∩ B : Set X)) ≅
      (TopCat.toSSet.subcomplexOfSet A ⊓ TopCat.toSSet.subcomplexOfSet B).toSSet :=
  subspaceIso (A ∩ B) ≪≫
    SSet.Subcomplex.eqToIso (TopCat.toSSet.subcomplexOfSet_inter A B)

lemma interIso_left {X : TopCat.{0}} (A B : Set X) :
    (interIso A B).hom ≫ SSet.Subcomplex.homOfLE inf_le_left =
      TopCat.toSSet.map (TopCat.ofHom
        (ContinuousMap.inclusion (Set.inter_subset_left : A ∩ B ⊆ A))) ≫
      (subspaceIso A).hom := by
  apply (cancel_mono (TopCat.toSSet.subcomplexOfSet A).ι).1
  simp only [interIso, Iso.trans_hom, SSet.Subcomplex.eqToIso_hom, Category.assoc,
    SSet.Subcomplex.homOfLE_ι, subspaceIso_ι, ← Functor.map_comp]
  rfl

lemma interIso_right {X : TopCat.{0}} (A B : Set X) :
    (interIso A B).hom ≫ SSet.Subcomplex.homOfLE inf_le_right =
      TopCat.toSSet.map (TopCat.ofHom
        (ContinuousMap.inclusion (Set.inter_subset_right : A ∩ B ⊆ B))) ≫
      (subspaceIso B).hom := by
  apply (cancel_mono (TopCat.toSSet.subcomplexOfSet B).ι).1
  simp only [interIso, Iso.trans_hom, SSet.Subcomplex.eqToIso_hom, Category.assoc,
    SSet.Subcomplex.homOfLE_ι, subspaceIso_ι, ← Functor.map_comp]
  rfl

lemma singularPushout (X : TopCat.{0}) (A B : Set X) :
    IsPushout
      (TopCat.toSSet.map (TopCat.ofHom (ContinuousMap.inclusion (Set.inter_subset_left : A ∩ B ⊆ A))))
      (TopCat.toSSet.map (TopCat.ofHom (ContinuousMap.inclusion (Set.inter_subset_right : A ∩ B ⊆ B))))
      (leftMap A B) (rightMap A B) := by
  let SA := TopCat.toSSet.subcomplexOfSet A
  let SB := TopCat.toSSet.subcomplexOfSet B
  let sq : (SA ⊓ SB).BicartSq SA SB (SA ⊔ SB) := ⟨rfl, rfl⟩
  exact sq.isPushout.of_iso' (interIso A B) (subspaceIso A) (subspaceIso B)
    (Iso.refl _) (interIso_left A B) (interIso_right A B) (by rfl) (by rfl)
end BinarySingularDescent

#print axioms BinarySingularDescent.singularPushout
#print axioms BinarySingularDescent.subspaceIso
#print axioms BinarySingularDescent.interIso_left
#print axioms BinarySingularDescent.interIso_right
