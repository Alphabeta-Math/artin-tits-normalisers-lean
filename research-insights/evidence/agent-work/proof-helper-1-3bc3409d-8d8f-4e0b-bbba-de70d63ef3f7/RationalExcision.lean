import ProofParts
import Excision.Excision

noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicTopology HomologicalComplex
namespace FiniteCWSingularHomologyEuler

/-- Rational relative singular-homology excision for an interior cover. -/
noncomputable def rationalExcisionIso {X : TopCat.{0}} {A B : Set X}
    (h : interior A ∪ interior B = Set.univ) (n : ℕ) :
    ((TopPair.toSSetPair.obj
      (TopPair.ofSubsets (Set.inter_subset_right : A ∩ B ⊆ B))).homology Q n) ≅
    ((TopPair.toSSetPair.obj (TopPair.ofSubset A)).homology Q n) := by
  let hc : TopCat.ExcisionCondition A B := ⟨h⟩
  exact (Classical.choose (hc.homotopyEquivalences Q)).toHomologyIso n

/-- The same comparison as a statement about the induced inclusion map. -/
lemma rationalExcision_isIso {X : TopCat.{0}} {A B : Set X}
    (h : TopCat.ExcisionCondition A B) (n : ℕ) :
    IsIso (SSetPair.homologyMap
      (TopPair.toSSetPair.map h.topPairHom) Q n) := by
  obtain ⟨e, he⟩ := h.homotopyEquivalences Q
  rw [SSetPair.homologyMap, ← he]
  exact (e.toHomologyIso n).isIso_hom

#print axioms rationalExcisionIso
#print axioms rationalExcision_isIso
end FiniteCWSingularHomologyEuler
