import Mathlib
import ArtinDeligne
import Proofs.UniversalBrinkHowlettCover
import Proofs.AtomicMatsumoto
import Proofs.StandardGeodesicCorrespondence
import ResearchProofs.RelativeProductConeComplement

set_option maxHeartbeats 2000000

theorem ChamberPointStabilizers : (∀ (S : Type) [Finite S] (M : CoxeterMatrix S)
  (f₀ : ArtinNormalisers.Theorem18.Dual S),
  (∀ s : S, 0 ≤ f₀ (ArtinNormalisers.Theorem18.simpleRoot s)) →
  (∀ g : CoxeterMatrix.Group M,
    ArtinNormalisers.Theorem18.dualAction M g f₀ = f₀ ↔
      g ∈ ArtinNormalisers.Artin.coxeterParabolic M
        (ArtinNormalisers.Landmark1.zeroIndices f₀)) ∧
  (∀ w g : CoxeterMatrix.Group M,
    ArtinNormalisers.Theorem18.dualAction M g
        (ArtinNormalisers.Theorem18.dualAction M w f₀) =
      ArtinNormalisers.Theorem18.dualAction M w f₀ ↔
    w⁻¹ * g * w ∈ ArtinNormalisers.Artin.coxeterParabolic M
      (ArtinNormalisers.Landmark1.zeroIndices f₀))) :=
(by
  intro S _ M f₀ hf₀
  -- Alphabeta, thm-cg-dual-chamber-intersections-and-point-stabilizers,
  -- Proof step 3.1 (first formula): reuse the proved length-induction result
  -- dominant_fixed_iff rather than repeat steps 1.2, 1.3 and 2.1.
  -- Its sole point hypothesis is precisely the supplied nonnegativity hf₀.
  have hbase := ArtinNormalisers.Landmark1.dominant_fixed_iff M hf₀
  have hmul (a b : CoxeterMatrix.Group M)
      (v : ArtinNormalisers.Theorem18.Dual S) :
      ArtinNormalisers.Theorem18.dualAction M (a * b) v =
        ArtinNormalisers.Theorem18.dualAction M a
          (ArtinNormalisers.Theorem18.dualAction M b v) := by
    rw [map_mul, mul_apply_eq_comp]
  have hone (v : ArtinNormalisers.Theorem18.Dual S) :
      ArtinNormalisers.Theorem18.dualAction M 1 v = v := by
    rw [map_one, one_apply_eq_self]
  have hinv (w : CoxeterMatrix.Group M)
      (v : ArtinNormalisers.Theorem18.Dual S) :
      ArtinNormalisers.Theorem18.dualAction M w⁻¹
        (ArtinNormalisers.Theorem18.dualAction M w v) = v := by
    rw [← hmul, inv_mul_cancel, hone]
  refine ⟨hbase, ?_⟩
  -- Step 3.1 (second formula), using the left-action law [F2]:
  -- g fixes w.f₀ iff w⁻¹*g*w fixes f₀. All conjugation is proved below;
  -- no finite-W regular-point criterion or extra geometric input is used.
  intro w g
  have hconjugate :
      ArtinNormalisers.Theorem18.dualAction M (w⁻¹ * g * w) f₀ =
        ArtinNormalisers.Theorem18.dualAction M w⁻¹
          (ArtinNormalisers.Theorem18.dualAction M g
            (ArtinNormalisers.Theorem18.dualAction M w f₀)) := by
    rw [hmul, hmul]
  constructor
  · intro hfix
    apply (hbase (w⁻¹ * g * w)).1
    rw [hconjugate, hfix, hinv]
  · intro hmem
    have hfix := (hbase (w⁻¹ * g * w)).2 hmem
    have hcancel : w * (w⁻¹ * g * w) = g * w := by
      rw [← mul_assoc, mul_inv_cancel_left]
    calc
      ArtinNormalisers.Theorem18.dualAction M g
          (ArtinNormalisers.Theorem18.dualAction M w f₀) =
          ArtinNormalisers.Theorem18.dualAction M w
            (ArtinNormalisers.Theorem18.dualAction M (w⁻¹ * g * w) f₀) := by
        rw [← hmul, ← hmul, hcancel]
      _ = ArtinNormalisers.Theorem18.dualAction M w f₀ := by rw [hfix]
)
