import ProofParts
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Zero

noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicTopology Topology
namespace FiniteCWSingularHomologyEuler

/-- The union definition agrees with Mathlib's skeleton when that API is available. -/
lemma sk_eq_skeletonLT (X : TopCat.{0}) [T2Space X]
    [CWComplex (Set.univ : Set X)] (n : ℕ) :
    sk X n = (CWComplex.skeletonLT (Set.univ : Set X) (n : ℕ∞) : Set X) := by
  simp only [sk, RelCWComplex.coe_skeletonLT, Set.empty_union]
  simp only [ENat.natCast_lt_natCast]

lemma sk_succ_eq_of_isEmpty (X : TopCat.{0})
    [CWComplex (Set.univ : Set X)] (n : ℕ)
    [IsEmpty (RelCWComplex.cell (Set.univ : Set X) n)] :
    sk X (n+1) = sk X n := by
  apply Set.Subset.antisymm
  · intro x hx
    rcases Set.mem_iUnion.mp hx with ⟨m, hm⟩
    rcases Set.mem_iUnion.mp hm with ⟨hm, hj⟩
    rcases Set.mem_iUnion.mp hj with ⟨j, hx⟩
    by_cases hm' : m < n
    · exact Set.mem_iUnion.mpr ⟨m, Set.mem_iUnion.mpr ⟨hm', Set.mem_iUnion.mpr ⟨j, hx⟩⟩⟩
    · have : m = n := by omega
      subst m
      exact isEmptyElim j
  · exact sk_mono X n

lemma inclusion_isIso_of_eq {X : TopCat.{0}} {A B : Set X}
    (h : A ⊆ B) (heq : A = B) : IsIso (inclusion h) := by
  subst B
  change IsIso (𝟙 (TopCat.of A))
  infer_instance

lemma relativeChains_isZero_of_eq {X : TopCat.{0}} {A B : Set X}
    (h : A ⊆ B) (heq : A = B) : IsZero (relativeChains h) := by
  have := inclusion_isIso_of_eq h heq
  have : IsIso ((singularPair h).hom) := by
    change IsIso (TopCat.toSSet.map (inclusion h))
    infer_instance
  have : IsIso (SSet.chainComplexMap (singularPair h).hom Q) :=
    inferInstanceAs (IsIso (((SSet.chainComplexFunctor (ModuleCat.{0} ℚ)).obj Q).map
      (singularPair h).hom))
  exact CokernelCofork.IsColimit.isZero_of_epi
    ((singularPair h).isColimitCokernelCoforkChainComplex Q)

/-- A genuine relative singular-homology calculation at a skeleton stage with no new cells. -/
lemma skeleton_relative_isZero_of_isEmpty (X : TopCat.{0})
    [CWComplex (Set.univ : Set X)] (n : ℕ)
    [IsEmpty (RelCWComplex.cell (Set.univ : Set X) n)] (k : ℕ) :
    IsZero ((skeletonPair X n).homology Q k) := by
  exact (HomologicalComplex.homologyFunctor (ModuleCat.{0} ℚ) (ComplexShape.down ℕ) k).map_isZero
    (relativeChains_isZero_of_eq (sk_mono X n) (sk_succ_eq_of_isEmpty X n).symm)

/-- A finite CW filtration really reaches X in a bounded number of steps. -/
lemma finite_sk_exhaustion (X : TopCat.{0})
    [CWComplex (Set.univ : Set X)] [CWComplex.Finite (Set.univ : Set X)] :
    ∃ N : ℕ, sk X N = Set.univ ∧
      ∀ n : ℕ, N ≤ n → IsEmpty (RelCWComplex.cell (Set.univ : Set X) n) := by
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp
    (RelCWComplex.FiniteDimensional.eventually_isEmpty_cell (C := (Set.univ : Set X)) (D := (∅ : Set X)))
  refine ⟨N, Set.Subset.antisymm (Set.subset_univ _) ?_, hN⟩
  intro x hx
  have hx' : x ∈ ⋃ (m : ℕ) (j : RelCWComplex.cell (Set.univ : Set X) m),
      RelCWComplex.closedCell m j := by rw [CWComplex.union]; exact hx
  rcases Set.mem_iUnion.mp hx' with ⟨m, hm⟩
  rcases Set.mem_iUnion.mp hm with ⟨j, hj⟩
  have hmN : m < N := by
    by_contra h
    have := hN m (Nat.le_of_not_gt h)
    exact isEmptyElim j
  exact Set.mem_iUnion.mpr ⟨m, Set.mem_iUnion.mpr ⟨hmN, Set.mem_iUnion.mpr ⟨j, hj⟩⟩⟩

abbrev cellModule (X : TopCat.{0}) [CWComplex (Set.univ : Set X)] (n : ℕ) : ModuleCat.{0} ℚ :=
  ModuleCat.of ℚ (RelCWComplex.cell (Set.univ : Set X) n →₀ ℚ)

lemma cellModule_finite (X : TopCat.{0})
    [CWComplex (Set.univ : Set X)] [CWComplex.Finite (Set.univ : Set X)] (n : ℕ) :
    Module.Finite ℚ (cellModule X n) := by
  have := RelCWComplex.FiniteType.finite_cell (C := (Set.univ : Set X)) (D := (∅ : Set X)) n
  infer_instance

lemma cellModule_finrank (X : TopCat.{0})
    [CWComplex (Set.univ : Set X)] [CWComplex.Finite (Set.univ : Set X)] (n : ℕ) :
    Module.finrank ℚ (cellModule X n) =
      Nat.card (RelCWComplex.cell (Set.univ : Set X) n) := by
  have := RelCWComplex.FiniteType.finite_cell
    (C := (Set.univ : Set X)) (D := (∅ : Set X)) n
  let := Fintype.ofFinite (RelCWComplex.cell (Set.univ : Set X) n)
  simp only [cellModule, ModuleCat.coe_of, Module.finrank_finsupp_self,
    Nat.card_eq_fintype_card]

lemma cellModule_bounded (X : TopCat.{0})
    [CWComplex (Set.univ : Set X)] [CWComplex.Finite (Set.univ : Set X)] :
    ∃ N : ℕ, ∀ n : ℕ, N < n → IsZero (cellModule X n) := by
  obtain ⟨N, _, hN⟩ := finite_sk_exhaustion X
  refine ⟨N, fun n hn => ?_⟩
  have := hN n (Nat.le_of_lt hn)
  exact ModuleCat.isZero_of_subsingleton _

/-- This is the substantive UNPROVED prerequisite, only a checked proposition definition.
It is not an axiom, instance, theorem, or hypothesis of any result in this file. -/
def SkeletonCellHomology : Prop :=
  ∀ (X : TopCat.{0}) (c : CWComplex (Set.univ : Set X)),
    letI : CWComplex (Set.univ : Set X) := c
    ∀ n : ℕ,
      Nonempty ((skeletonPair X n).homology Q n ≅ cellModule X n) ∧
      ∀ k : ℕ, k ≠ n → IsZero ((skeletonPair X n).homology Q k)

#check SkeletonCellHomology
#print axioms sk_eq_skeletonLT
#print axioms sk_succ_eq_of_isEmpty
#print axioms relativeChains_isZero_of_eq
#print axioms skeleton_relative_isZero_of_isEmpty
#print axioms finite_sk_exhaustion
#print axioms cellModule_finite
#print axioms cellModule_finrank
#print axioms cellModule_bounded
end FiniteCWSingularHomologyEuler
