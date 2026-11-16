import ArtinDeligne
import Proofs.UniversalBrinkHowlettCover
import Proofs.AtomicMatsumoto
import Proofs.StandardGeodesicCorrespondence

set_option autoImplicit false

theorem hLiftChecked : ∀ (E B Y : Type) [TopologicalSpace E] [TopologicalSpace B]
    [TopologicalSpace Y] (p : E → B),
  IsCoveringMap p →
  ∀ (H : ContinuousMap (Y × unitInterval) B) (h₀ : ContinuousMap Y E),
    (∀ y : Y, p (h₀ y) = H (y, 0)) →
    ∃! L : ContinuousMap (Y × unitInterval) E,
      (∀ q : Y × unitInterval, p (L q) = H q) ∧
      (∀ y : Y, L (y, 0) = h₀ y) := by
  have hLift : ∀ (E B Y : Type) [TopologicalSpace E] [TopologicalSpace B]
      [TopologicalSpace Y] (p : E → B),
    IsCoveringMap p →
    ∀ (H : ContinuousMap (Y × unitInterval) B) (h₀ : ContinuousMap Y E),
      (∀ y : Y, p (h₀ y) = H (y, 0)) →
      ∃! L : ContinuousMap (Y × unitInterval) E,
        (∀ q : Y × unitInterval, p (L q) = H q) ∧
        (∀ y : Y, L (y, 0) = h₀ y) := by
    classical
    intro E B Y _ _ _ p hp H h₀ hzero
    -- Alphabeta Math, Potential solution 01, step 5; D-homotopy-lifting.
    -- https://alphabetamath.cc/research-portal/artin-tits-normalisers-2509-21915/open-questions-and-potential-solutions
    let swapIY : ContinuousMap (unitInterval × Y) (Y × unitInterval) :=
      ⟨Prod.swap, continuous_swap⟩
    let swapYI : ContinuousMap (Y × unitInterval) (unitInterval × Y) :=
      ⟨Prod.swap, continuous_swap⟩
    let H' : ContinuousMap (unitInterval × Y) B := H.comp swapIY
    have hzero' : ∀ y : Y, H' (0, y) = p (h₀ y) :=
      fun y => (hzero y).symm
    let L' := hp.liftHomotopy H' h₀ hzero'
    refine ⟨L'.comp swapYI, ⟨?_, ?_⟩, ?_⟩
    · intro q
      exact congr_fun (hp.liftHomotopy_lifts H' h₀ hzero') (q.2, q.1)
    · intro y
      exact hp.liftHomotopy_zero H' h₀ hzero' y
    · intro M hM
      have hM' : M.comp swapIY = L' := by
        apply (hp.eq_liftHomotopy_iff' hzero' (M.comp swapIY)).mpr
        constructor
        · funext q
          exact hM.1 (q.2, q.1)
        · intro y
          exact hM.2 y
      apply ContinuousMap.ext
      intro q
      exact congrArg (fun f : ContinuousMap (unitInterval × Y) E => f (q.2, q.1)) hM'
  exact hLift

#print axioms hLiftChecked
