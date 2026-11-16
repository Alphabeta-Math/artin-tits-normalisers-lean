import ArtinDeligne
import Proofs.UniversalBrinkHowlettCover
import Proofs.AtomicMatsumoto
import Proofs.StandardGeodesicCorrespondence

-- Alphabeta step 1.1: construct exactly w / (1 + ‖w‖).
-- The library's Homeomorph.unitBall has a different formula, so it is not used.
noncomputable def radialDiskHomeomorph :
    Complex ≃ₜ {z : Complex // ‖z‖ < (1 : Real)} := by
  let f : Complex → Complex := fun w => w / Complex.ofReal (1 + ‖w‖)
  let g : {z : Complex // ‖z‖ < (1 : Real)} → Complex :=
    fun z => z.val / Complex.ofReal (1 - ‖z.val‖)
  have denpos (w : Complex) : 0 < 1 + ‖w‖ := by positivity
  have fnorm (w : Complex) : ‖f w‖ = ‖w‖ / (1 + ‖w‖) := by
    dsimp [f]
    rw [norm_div, Complex.norm_real, Real.norm_of_nonneg (le_of_lt (denpos w))]
  have fmem (w : Complex) : ‖f w‖ < (1 : Real) := by
    rw [fnorm]
    exact (div_lt_one (denpos w)).2 (by linarith)
  have gnorm (z : {z : Complex // ‖z‖ < (1 : Real)}) :
      ‖g z‖ = ‖z.val‖ / (1 - ‖z.val‖) := by
    dsimp [g]
    rw [norm_div, Complex.norm_real, Real.norm_of_nonneg (by linarith [z.property])]
  refine
    { toFun := fun w => ⟨f w, fmem w⟩
      invFun := g
      left_inv := ?_
      right_inv := ?_
      continuous_toFun := ?_
      continuous_invFun := ?_ }
  · intro w
    dsimp [g]
    rw [fnorm]
    have hr : 1 - ‖w‖ / (1 + ‖w‖) = (1 + ‖w‖)⁻¹ := by
      field_simp [ne_of_gt (denpos w)]
      ; ring
    rw [hr, Complex.ofReal_inv]
    dsimp [f]
    rw [div_inv_eq_mul, div_mul_cancel₀ _ (Complex.ofReal_ne_zero.mpr (ne_of_gt (denpos w)))]
  · intro z
    apply Subtype.ext
    change f (g z) = z.val
    dsimp [f]
    rw [gnorm]
    have hr : 1 + ‖z.val‖ / (1 - ‖z.val‖) = (1 - ‖z.val‖)⁻¹ := by
      field_simp [show (1 - ‖z.val‖) ≠ 0 by linarith [z.property]]
      ; ring
    rw [hr, Complex.ofReal_inv]
    dsimp [g]
    rw [div_inv_eq_mul, div_mul_cancel₀ _ (Complex.ofReal_ne_zero.mpr (show (1 - ‖z.val‖) ≠ 0 by linarith [z.property]))]
  · apply Continuous.subtype_mk
    exact continuous_id.div
      (Complex.continuous_ofReal.comp (continuous_const.add continuous_norm))
      (fun w => Complex.ofReal_ne_zero.mpr (ne_of_gt (denpos w)))
  · exact continuous_subtype_val.div
      (Complex.continuous_ofReal.comp
        (continuous_const.sub (continuous_norm.comp continuous_subtype_val)))
      (fun z => Complex.ofReal_ne_zero.mpr (by linarith [z.property]))

#print axioms radialDiskHomeomorph

-- Step 1.1: restriction to complements uses only injectivity of the homeomorphism.
-- No injectivity assumption on the indexed family is needed for this local fact.
noncomputable def radialPuncturedHomeomorph (k : Nat) (p : Fin k → Complex)
    (h : Complex ≃ₜ {z : Complex // ‖z‖ < (1 : Real)}) :
    {z : Complex // z ∉ Set.range p} ≃ₜ
    {z : Complex // ‖z‖ < (1 : Real) ∧
      z ∉ Set.range (fun i : Fin k => (h (p i)).val)} := by
  let e := h.subtype (p := fun z => z ∉ Set.range p)
    (q := fun z => z.val ∉ Set.range (fun i : Fin k => (h (p i)).val)) (by
      intro z
      constructor
      · intro hz hm
        obtain ⟨i, hi⟩ := hm
        apply hz
        exact ⟨i, h.injective (Subtype.ext hi)⟩
      · intro hz hm
        obtain ⟨i, hi⟩ := hm
        apply hz
        exact ⟨i, congrArg (fun z => (h z).val) hi⟩)
  let flatten :
      {z : {z : Complex // ‖z‖ < (1 : Real)} //
        z.val ∉ Set.range (fun i : Fin k => (h (p i)).val)} ≃ₜ
      {z : Complex // ‖z‖ < (1 : Real) ∧
        z ∉ Set.range (fun i : Fin k => (h (p i)).val)} :=
    { toFun := fun z => ⟨z.val.val, z.val.property, z.property⟩
      invFun := fun z => ⟨⟨z.val, z.property.1⟩, z.property.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      continuous_toFun :=
        (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _
      continuous_invFun :=
        (continuous_subtype_val.subtype_mk _).subtype_mk _ }
  exact e.trans flatten

example (k : Nat) (p : Fin k → Complex)
    (h : Complex ≃ₜ {z : Complex // ‖z‖ < (1 : Real)})
    (z : {z : Complex // z ∉ Set.range p}) :
    (radialPuncturedHomeomorph k p h z).val = (h z.val).val := rfl

-- Step 6.1 at EVERY basepoint, with no path-connectedness premise.
theorem transportHigherVanishing {X Y : Type} [TopologicalSpace X]
    [TopologicalSpace Y] (e : ContinuousMap.HomotopyEquiv X Y)
    (hY : ∀ (y : Y) (j : Nat), 2 ≤ j → Subsingleton (HomotopyGroup.Pi j Y y)) :
    ∀ (x : X) (j : Nat), 2 ≤ j → Subsingleton (HomotopyGroup.Pi j X x) := by
  intro x j hj
  letI := hY (e.toFun x) j hj
  exact (HomotopyGroup.equivOfHomotopyEquiv (N := Fin j) e x).injective.subsingleton

#print axioms radialPuncturedHomeomorph
#print axioms transportHigherVanishing

/- Source implementation gap retained for integration:
https://alphabetamath.cc/item/lem-a-finitely-punctured-disk-retracts-to-a-wedge-of-circles
Steps 5.1 and 6.1 transfer positive meridians through a shear and the radial map.
The resulting image loops are not in general Euclidean round circles. To obtain
exactly the accepted parametrisation, a puncture-local annular homotopy and its
basepoint paths must be supplied; orientation preservation alone does not give
the required pointwise formula. Disposition: helper task, no endpoint change and
no assumption that transported loops already satisfy that formula.

The compiled radial fragment has axiom footprint
[propext, Classical.choice, Quot.sound]. This is reported, not a claim of a
choice-free proof. No complete proof of the requested endpoint is asserted.
-/
