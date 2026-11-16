import Preparation

namespace Planar

/- This definition copies the accepted endpoint verbatim. It is used only
   for typechecking the export bridge and the vacuous zero-puncture case. -/
def AcceptedEndpoint : Prop :=
∀ (k : Nat) (p : Fin k → Complex), Function.Injective p →
  let X := {z : Complex // z ∈ (Set.univ : Set Complex) ∧ z ∉ Set.range p};
  let A := Sum Unit (Fin k × AddCircle (1 : Real));
  let isBase : A → Prop := fun a =>
    match a with
    | Sum.inl _ => True
    | Sum.inr v => v.2 = 0;
  let R : A → A → Prop := fun a b => a = b ∨ (isBase a ∧ isBase b);
  let W := Quot R;
  let w₀ : W := Quot.mk R (Sum.inl ());
  let incl : Fin k → AddCircle (1 : Real) → W :=
    fun i t => Quot.mk R (Sum.inr (i, t));
  let hIncl : ∀ i : Fin k, Continuous (incl i) := fun i =>
    Continuous.comp continuous_quot_mk
      (Continuous.comp continuous_inr
        (Continuous.prodMk continuous_const continuous_id));
  let σ : (i : Fin k) → Path w₀ w₀ := fun i =>
    { toFun := fun t => incl i (t.val : AddCircle (1 : Real))
      continuous_toFun :=
        (hIncl i).comp
          ((AddCircle.continuous_mk' (1 : Real)).comp continuous_subtype_val)
      source' := by
        change Quot.mk R (Sum.inr (i, ((0 : Real) : AddCircle (1 : Real)))) = w₀
        rw [AddCircle.coe_zero]
        exact Quot.sound (Or.inr ⟨rfl, True.intro⟩)
      target' := by
        change Quot.mk R (Sum.inr (i, ((1 : Real) : AddCircle (1 : Real)))) = w₀
        rw [AddCircle.coe_period]
        exact Quot.sound (Or.inr ⟨rfl, True.intro⟩) };
  ∃ E : ContinuousMap.HomotopyEquiv W X,
    ∀ i : Fin k, ∃ r : Real, 0 < r ∧
      (∀ z : Complex, ‖z - p i‖ ≤ r → ∀ j : Fin k, z = p j → j = i) ∧
      ∃ a : X, a.val = p i + Complex.ofReal r ∧
        ∃ α : Path (E w₀) a, ∃ c : Path a a,
          (∀ t : Set.Icc (0 : Real) 1,
            (c t).val = p i + Complex.ofReal r *
              Complex.exp (Complex.ofReal (2 * Real.pi * t.val) * Complex.I)) ∧
          Path.Homotopic (Path.map (σ i) E.continuous)
            (Path.trans (Path.trans α c) (Path.symm α))

-- A spelling of the same geometric obligation using the previously compiled
-- local wedge and complement definitions. This is a proposition, not a proof.
def PlaneComparison : Prop :=
  ∀ (k : ℕ) (p : Fin k → ℂ), Function.Injective p →
    ∃ E : ContinuousMap.HomotopyEquiv (W k) (Complement p),
      ∀ i : Fin k, ∃ r : ℝ, 0 < r ∧
        (∀ z : ℂ, ‖z - p i‖ ≤ r → ∀ j : Fin k, z = p j → j = i) ∧
        ∃ a : Complement p, a.val = p i + Complex.ofReal r ∧
          ∃ α : Path (E (wedgePoint k)) a, ∃ c : Path a a,
            (∀ t : unitInterval, (c t).val = meridianValue p i r t) ∧
            ((standardLoop i).map E.continuous).Homotopic ((α.trans c).trans α.symm)

-- Subtype bookkeeping for step 4.1; no mathematical endpoint is changed.
def flattenComplement {k : ℕ} (p : Fin k → ℂ) : Complement p ≃ₜ
    {z : ℂ // z ∈ (Set.univ : Set ℂ) ∧ z ∉ Set.range p} where
  toFun z := ⟨z.val, Set.mem_univ _, z.property⟩
  invFun z := ⟨z.val, z.property.2⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := continuous_subtype_val.subtype_mk _
  continuous_invFun := continuous_subtype_val.subtype_mk _

theorem export_comparison (G : PlaneComparison) : AcceptedEndpoint := by
  intro k p hp
  dsimp only
  obtain ⟨E, hE⟩ := G k p hp
  let f := flattenComplement p
  refine ⟨E.trans f.toHomotopyEquiv, ?_⟩
  intro i
  obtain ⟨r, hr, hi, a, ha, α, c, hc, hh⟩ := hE i
  refine ⟨r, hr, hi, f a, ha, α.map f.continuous, c.map f.continuous, hc, ?_⟩
  change ((standardLoop i).map (f.continuous.comp E.continuous)).Homotopic
    (((α.map f.continuous).trans (c.map f.continuous)).trans (α.map f.continuous).symm)
  have hh' := hh.map ⟨f, f.continuous⟩
  simpa only [Path.map_map, Path.map_trans, Path.map_symm] using hh'

-- Alphabeta 1.2: the empty complement is a plane and the empty wedge is a
-- point. The previously checked contractions prove this case directly.
theorem zero_comparison (p : Fin 0 → ℂ) :
    ∃ E : ContinuousMap.HomotopyEquiv (W 0) (Complement p),
      ∀ i : Fin 0, ∃ r : ℝ, 0 < r ∧
        (∀ z : ℂ, ‖z - p i‖ ≤ r → ∀ j : Fin 0, z = p j → j = i) ∧
        ∃ a : Complement p, a.val = p i + Complex.ofReal r ∧
          ∃ α : Path (E (wedgePoint 0)) a, ∃ c : Path a a,
            (∀ t : unitInterval, (c t).val = meridianValue p i r t) ∧
            ((standardLoop i).map E.continuous).Homotopic ((α.trans c).trans α.symm) := by
  obtain ⟨E⟩ := zeroPlaneComparison p
  exact ⟨E.symm, fun i => Fin.elim0 i⟩

#print axioms export_comparison
#print axioms zero_comparison
end Planar
