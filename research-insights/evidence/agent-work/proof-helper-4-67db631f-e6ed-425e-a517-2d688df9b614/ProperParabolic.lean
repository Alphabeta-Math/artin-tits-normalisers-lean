import ArtinDeligne
import Proofs.UniversalBrinkHowlettCover
import Proofs.AtomicMatsumoto
import Proofs.StandardGeodesicCorrespondence
import ResearchProofs.RelativeProductConeComplement
import ResearchProofs.PositiveDefiniteCoxeterParabolicFinite

-- Alphabeta Proof 3.2 and 4.1, with the outputs of preceding blocks explicit.
theorem properParabolicBlock (S : Type) [Finite S] (M : CoxeterMatrix S)
    (hpsd : ∀ v : S →₀ ℝ, 0 ≤ M.geometricForm v v)
    (hsupport : ∀ x : S →₀ ℝ, x ∈ LinearMap.ker M.geometricForm →
      x ≠ 0 → ∀ s : S, x s ≠ 0) :
    ∀ T : Set S, T ⊂ Set.univ →
      (∀ v : S →₀ ℝ, v ≠ 0 → (∀ s : S, s ∉ T → v s = 0) →
        0 < M.geometricForm v v) ∧
      Finite (ArtinNormalisers.Artin.coxeterParabolic M T) := by
  classical
  let B := M.geometricForm
  let R := LinearMap.ker B
  have hsymm : LinearMap.IsSymm B := ⟨M.geometricForm_comm⟩
  -- Alphabeta Proof 1.2: the PSD null-vector criterion.
  have hnull (v : S →₀ ℝ) : B v v = 0 ↔ v ∈ R :=
    B.apply_apply_same_eq_zero_iff hpsd hsymm
  intro T hT
  -- Alphabeta positive-radical Proof 3.2, using Proof 1.2 and 2.1.
  obtain ⟨s, _, hs⟩ := Set.exists_of_ssubset hT
  have hpos : ∀ v : S →₀ ℝ, v ≠ 0 →
      (∀ s : S, s ∉ T → v s = 0) → 0 < B v v := by
    intro v hv hsupp
    apply lt_of_le_of_ne (hpsd v)
    intro he
    have hvR : v ∈ R := (hnull v).mp he.symm
    exact hsupport v hvR hv s (hsupp s hs)
  -- Alphabeta positive-radical Proof 4.1: the supplied prerequisite
  -- applies to every T, including ∅; no ambient group finiteness is needed.
  exact ⟨hpos, PositiveDefiniteCoxeterParabolicFinite S M T hpos⟩

#print axioms properParabolicBlock
#check @PositiveDefiniteCoxeterParabolicFinite
#print axioms PositiveDefiniteCoxeterParabolicFinite

-- The empty-set instance uses exactly the same theorem.
theorem emptyParabolicCheck (S : Type) [Finite S] [Nonempty S]
    (M : CoxeterMatrix S)
    (hpsd : ∀ v : S →₀ ℝ, 0 ≤ M.geometricForm v v)
    (hsupport : ∀ x : S →₀ ℝ, x ∈ LinearMap.ker M.geometricForm →
      x ≠ 0 → ∀ s : S, x s ≠ 0) :
    Finite (ArtinNormalisers.Artin.coxeterParabolic M (∅ : Set S)) :=
  (properParabolicBlock S M hpsd hsupport ∅
    (Set.empty_ssubset.mpr Set.univ_nonempty)).2

#print axioms emptyParabolicCheck
