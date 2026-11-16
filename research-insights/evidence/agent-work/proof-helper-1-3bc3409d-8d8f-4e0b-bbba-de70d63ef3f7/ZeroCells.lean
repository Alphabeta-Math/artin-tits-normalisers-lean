import RationalExcision

noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicTopology HomologicalComplex Simplicial
namespace FiniteCWSingularHomologyEuler

/-- The singular simplicial set of the empty space is empty in every degree. -/
lemma singular_hasDimensionLT_zero (X : TopCat.{0}) [IsEmpty X] :
    (TopCat.toSSet.obj X).HasDimensionLT 0 := by
  apply (SSet.notNonempty_iff_hasDimensionLT_zero _).mp
  rintro ⟨s⟩
  have f := TopCat.toSSetObjEquiv X (Opposite.op ⦋0⦌) s
  exact isEmptyElim (f (Classical.arbitrary _))

abbrev emptyIntersectionPair {X : TopCat.{0}} (A B : Set X) : SSetPair.{0} :=
  TopPair.toSSetPair.obj (TopPair.ofSubsets (Set.inter_subset_right : A ∩ B ⊆ B))

lemma intersectionPair_left_empty {X : TopCat.{0}} {A B : Set X} (hd : Disjoint A B) :
    (emptyIntersectionPair A B).left.HasDimensionLT 0 := by
  have : IsEmpty (A ∩ B : Set X) := by
    refine ⟨fun x => ?_⟩
    exact Set.disjoint_left.mp hd x.property.1 x.property.2
  exact singular_hasDimensionLT_zero (TopCat.of (A ∩ B : Set X))

/-- Removing the empty subspace leaves the actual absolute singular-chain complex. -/
noncomputable def emptyIntersectionRelativeIso {X : TopCat.{0}} {A B : Set X}
    (hd : Disjoint A B) (n : ℕ) :
    (H n).obj (TopCat.of B) ≅ (emptyIntersectionPair A B).homology Q n := by
  letI : (emptyIntersectionPair A B).left.HasDimensionLT 0 := intersectionPair_left_empty hd
  letI : IsIso ((emptyIntersectionPair A B).chainComplexπ Q) :=
    SSetPair.isIso_chainComplexπ (emptyIntersectionPair A B) Q
  let e := asIso ((emptyIntersectionPair A B).chainComplexπ Q)
  exact (homologyFunctor (ModuleCat.{0} ℚ) (ComplexShape.down ℕ) n).mapIso e

/-- A topological attachment of a family of isolated 0-cells has the expected relative H0. -/
noncomputable def zeroCellAttachmentH0 {X : TopCat.{0}} {A B : Set X}
    [DiscreteTopology B]
    (hd : Disjoint A B) (hc : interior A ∪ interior B = Set.univ) :
    (TopPair.toSSetPair.obj (TopPair.ofSubset A)).homology Q 0 ≅
      ∐ (fun _ : B => Q) :=
  (rationalExcisionIso hc 0).symm ≪≫ (emptyIntersectionRelativeIso hd 0).symm ≪≫
    singularHomologyFunctorZeroOfTotallyDisconnectedSpace (ModuleCat.{0} ℚ) Q (TopCat.of B)

lemma zeroCellAttachment_isZero {X : TopCat.{0}} {A B : Set X}
    [DiscreteTopology B]
    (hd : Disjoint A B) (hc : interior A ∪ interior B = Set.univ)
    (n : ℕ) (hn : n ≠ 0) :
    IsZero ((TopPair.toSSetPair.obj (TopPair.ofSubset A)).homology Q n) := by
  exact IsZero.of_iso
    (isZero_singularHomologyFunctor_of_totallyDisconnectedSpace
      (ModuleCat.{0} ℚ) n Q (TopCat.of B) hn)
    ((rationalExcisionIso hc n).symm ≪≫ (emptyIntersectionRelativeIso hd n).symm)

#print axioms singular_hasDimensionLT_zero
#print axioms zeroCellAttachmentH0
#print axioms zeroCellAttachment_isZero
end FiniteCWSingularHomologyEuler
