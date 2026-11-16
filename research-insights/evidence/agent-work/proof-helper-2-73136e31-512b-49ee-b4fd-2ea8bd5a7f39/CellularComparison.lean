/-
Copyright (c) 2026. Released under Apache 2.0.
Proof fragments and one unproved endpoint specification for finite CW comparison.
Inspiration: Alphabeta Math, Research insight 02, numbered argument 3, 5, 6;
Hatcher, Algebraic Topology, Lemma 2.34 and Theorem 2.35, pp.137-140,
and the coefficient version p.153. Theorem 2.44 is a downstream application.
-/
import Mathlib
import ArtinDeligne
import Proofs.UniversalBrinkHowlettCover
import Proofs.AtomicMatsumoto
import Proofs.StandardGeodesicCorrespondence

noncomputable section
open CategoryTheory CategoryTheory.Limits
set_option linter.style.haveILetI false

namespace FiniteCWComparison

abbrev H (X : TopCat.{0}) (n : ℕ) : ModuleCat.{0} ℚ :=
  ((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{0} ℚ) n).obj
    (ModuleCat.of ℚ ℚ)).obj X

/-- This is a proposition specifying the missing comparison, not a proof of it.
The quantified `c` is installed before its cells are used. -/
def ComparisonAt (X : TopCat.{0}) (c : Topology.CWComplex (Set.univ : Set X)) : Prop :=
  letI : Topology.CWComplex (Set.univ : Set X) := c
  ∃ C : ChainComplex (ModuleCat.{0} ℚ) ℕ,
    (∀ n, Nonempty ((C.X n) ≃ₗ[ℚ]
      (Topology.RelCWComplex.cell (Set.univ : Set X) n →₀ ℚ))) ∧
    (∀ n, Nonempty (C.homology n ≅ H X n))

/-- One standalone topological endpoint still to prove. -/
def CellularSingularComparison : Prop :=
  ∀ (X : TopCat.{0}) (c : Topology.CWComplex (Set.univ : Set X)),
    letI : Topology.CWComplex (Set.univ : Set X) := c
    Topology.CWComplex.Finite (Set.univ : Set X) → ComparisonAt X c

/-- Finite-dimensionality of homology is purely algebraic once its chain module is finite. -/
theorem finite_homology (C : ChainComplex (ModuleCat.{0} ℚ) ℕ) (n : ℕ)
    [Module.Finite ℚ (C.X n)] : Module.Finite ℚ (C.homology n) := by
  let S := C.sc n
  haveI : Module.Finite ℚ S.X₂ := inferInstanceAs (Module.Finite ℚ (C.X n))
  haveI : Module.Finite ℚ S.moduleCatLeftHomologyData.H := by
    dsimp [ShortComplex.moduleCatLeftHomologyData]
    infer_instance
  exact Module.Finite.equiv S.moduleCatHomologyIso.symm.toLinearEquiv

/-- No topology is needed to deduce vanishing from a zero chain module. -/
theorem isZero_homology (C : ChainComplex (ModuleCat.{0} ℚ) ℕ) (n : ℕ)
    (hn : IsZero (C.X n)) : IsZero (C.homology n) :=
  (HomologicalComplex.ExactAt.of_isZero hn).isZero_homology

/-- Conditional consequence, with the entire missing topological comparison explicit. -/
theorem finite_and_bounded_of_comparison
    (X : TopCat.{0}) (c : Topology.CWComplex (Set.univ : Set X))
    (hfin : letI := c; Topology.CWComplex.Finite (Set.univ : Set X))
    (comparison : ComparisonAt X c) :
    (∀ n, Module.Finite ℚ (H X n)) ∧
      ∃ N : ℕ, ∀ n : ℕ, N < n → IsZero (H X n) := by
  letI : Topology.CWComplex (Set.univ : Set X) := c
  letI : Topology.CWComplex.Finite (Set.univ : Set X) := hfin
  obtain ⟨C, cells, homology⟩ := comparison
  constructor
  · intro n
    letI := Topology.RelCWComplex.FiniteType.finite_cell
      (C := (Set.univ : Set X)) (D := (∅ : Set X)) n
    haveI : Module.Finite ℚ (C.X n) := Module.Finite.equiv (cells n).some.symm
    haveI : Module.Finite ℚ (C.homology n) := finite_homology C n
    exact Module.Finite.equiv (homology n).some.toLinearEquiv
  · obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp
      (Topology.RelCWComplex.FiniteDimensional.eventually_isEmpty_cell
        (C := (Set.univ : Set X)) (D := (∅ : Set X)))
    refine ⟨N, fun n hn => ?_⟩
    letI := hN n (Nat.le_of_lt hn)
    haveI : Subsingleton (C.X n) := (cells n).some.injective.subsingleton
    have hz : IsZero (C.homology n) := isZero_homology C n
      (ModuleCat.isZero_iff_subsingleton.mpr inferInstance)
    exact ((homology n).some.isZero_iff).mp hz

/-- The chain ranks equal the cardinalities of the specified cells. -/
theorem finrank_eq_cell_card
    (X : TopCat.{0}) (c : Topology.CWComplex (Set.univ : Set X))
    (hfin : letI := c; Topology.CWComplex.Finite (Set.univ : Set X))
    (C : ChainComplex (ModuleCat.{0} ℚ) ℕ)
    (cells : letI := c; ∀ n, Nonempty ((C.X n) ≃ₗ[ℚ]
      (Topology.RelCWComplex.cell (Set.univ : Set X) n →₀ ℚ))) (n : ℕ) :
    letI := c
    Module.finrank ℚ (C.X n) =
      Nat.card (Topology.RelCWComplex.cell (Set.univ : Set X) n) := by
  letI : Topology.CWComplex (Set.univ : Set X) := c
  letI : Topology.CWComplex.Finite (Set.univ : Set X) := hfin
  letI := Topology.RelCWComplex.FiniteType.finite_cell (C := (Set.univ : Set X)) (D := (∅ : Set X)) n
  letI := Fintype.ofFinite (Topology.RelCWComplex.cell (Set.univ : Set X) n)
  rw [(cells n).some.finrank_eq, Module.finrank_finsupp]
  simp [Nat.card_eq_fintype_card]

#print axioms finite_homology
#print axioms isZero_homology
#print axioms finite_and_bounded_of_comparison
#print axioms finrank_eq_cell_card
#check CellularSingularComparison
end FiniteCWComparison
