/- SPDX-License-Identifier: Apache-2.0 -/
import ArtinDeligne
import Proofs.UniversalBrinkHowlettCover
import Proofs.AtomicMatsumoto
import Proofs.StandardGeodesicCorrespondence
import DiskTransfer

noncomputable section
open PuncturedAssembly

-- All of the accepted endpoint is proved conditional on the ONE remaining
-- standalone planar geometric comparison. This hypothesis is explicit;
-- no unconditional proof of PuncturedDiskAsphericity is claimed.
theorem final_of_geometry (G : PlaneGeometry) :
let D : Type := {z : Complex // Norm.norm z < (1 : Real)};
∃ h : Homeomorph Complex D,
  (∀ w : Complex, (h w).val =
    w / Complex.ofReal (1 + Norm.norm w)) ∧
  (∀ z : D, h.symm z =
    z.val / Complex.ofReal (1 - Norm.norm z.val)) ∧
  ∀ k : Nat,
    let A : Type := Sum Unit (Fin k × AddCircle (1 : Real));
    let isBase : A → Prop := fun a =>
      match a with
      | Sum.inl _ => True
      | Sum.inr v => v.2 = 0;
    let W : Type := Quot (fun a b : A =>
      a = b ∨ (isBase a ∧ isBase b));
    let conclusions : Set Complex → (Fin k → Complex) → Prop := fun U p =>
      let X : Type := {z : Complex // z ∈ U ∧ z ∉ Set.range p};
      Nonempty (ContinuousMap.HomotopyEquiv X W) ∧
      (∃ b : X, ∃ e : MulEquiv (FreeGroup (Fin k)) (FundamentalGroup X b),
        ∀ i : Fin k, ∃ r : Real, 0 < r ∧
          (∀ z : Complex, Norm.norm (z - p i) ≤ r →
            z ∈ U ∧ ∀ j : Fin k, z = p j → j = i) ∧
          ∃ a : X, a.val = p i + Complex.ofReal r ∧
          ∃ α : Path b a, ∃ c : Path a a,
            (∀ t : unitInterval,
              (c t).val = p i + Complex.ofReal r *
                Complex.exp (Complex.ofReal (2 * Real.pi * t.val) * Complex.I)) ∧
            e (FreeGroup.of i) =
              FundamentalGroup.fromPath
                (Path.Homotopic.Quotient.mk
                  (Path.trans (Path.trans α c) (Path.symm α)))) ∧
      (∀ (x : X) (j : Nat), 2 ≤ j →
        Subsingleton (HomotopyGroup.Pi j X x)) ∧
      (k = 0 → ContractibleSpace X);
    (k = 0 → Nonempty (Homeomorph W Unit)) ∧
    (∀ p : Fin k → Complex, Function.Injective p →
      (∀ i : Fin k, Norm.norm (p i) < (1 : Real)) →
      conclusions {z : Complex | Norm.norm z < (1 : Real)} p) ∧
    (∀ p : Fin k → Complex, Function.Injective p →
      conclusions (Set.univ : Set Complex) p) ∧
    (∀ p : Fin k → Complex, Function.Injective p →
      ∃ hQ : Homeomorph
        {z : Complex // z ∉ Set.range p}
        {z : Complex // Norm.norm z < (1 : Real) ∧
          z ∉ Set.range (fun i : Fin k => (h (p i)).val)},
        ∀ z : {z : Complex // z ∉ Set.range p},
          (hQ z).val = (h z.val).val) := by
  refine ⟨radialDiskHomeomorph, (fun _ => rfl), (fun _ => rfl), ?_⟩
  intro k
  change (k = 0 → Nonempty (Homeomorph (ExactWedge.W k) Unit)) ∧
    (∀ p : Fin k → Complex, Function.Injective p →
      (∀ i, ‖p i‖ < (1 : ℝ)) → Conclusions disk p) ∧
    (∀ p : Fin k → Complex, Function.Injective p → Conclusions Set.univ p) ∧
    (∀ p : Fin k → Complex, Function.Injective p →
      ∃ hQ : Homeomorph {z : Complex // z ∉ Set.range p}
        {z : Complex // ‖z‖ < (1 : ℝ) ∧ z ∉ Set.range (radialConfig p)},
        ∀ z, (hQ z).val = (radialDiskHomeomorph z.val).val)
  refine ⟨?_, disk_of_geometry G k, plane_of_geometry G k, ?_⟩
  · intro hk
    subst k
    exact ⟨ExactWedge.zeroHomeo⟩
  · intro p _
    exact ⟨radialPuncturedHomeomorph k p radialDiskHomeomorph, fun _ => rfl⟩

#print axioms final_of_geometry
