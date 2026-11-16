/- SPDX-License-Identifier: Apache-2.0 -/
import Assembly

open scoped unitInterval
noncomputable section
namespace PuncturedAssembly
open Meridian

abbrev disk : Set ℂ := {z | ‖z‖ < (1 : ℝ)}
def radialConfig {k : ℕ} (p : Fin k → ℂ) : Fin k → ℂ :=
  fun i => (radialDiskHomeomorph (p i)).val

def forgetUniv {k : ℕ} (p : Fin k → ℂ) :
    X Set.univ p ≃ₜ {z : ℂ // z ∉ Set.range p} where
  toFun z := ⟨z.val, z.property.2⟩
  invFun z := ⟨z.val, Set.mem_univ _, z.property⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := continuous_subtype_val.subtype_mk _
  continuous_invFun := continuous_subtype_val.subtype_mk _

def radialMap {k : ℕ} (p : Fin k → ℂ) : X Set.univ p ≃ₜ X disk (radialConfig p) :=
  (forgetUniv p).trans (radialPuncturedHomeomorph k p radialDiskHomeomorph)

-- Steps 1.1 and 6.1 do not make the image of a round circle round.
-- This cylinder, with its moving seam, supplies the missing geometric bridge.
-- It uses a radius capped by the old meridian radius and the uniform
-- neighborhood bound from Meridian.Anchored.small_capped.
def radialCylinder {k : ℕ} {p : Fin k → ℂ} {i : Fin k} {ρ r : ℝ}
    (hr : 0 < r) (hρiso : Isolates disk (radialConfig p) i ρ) (hrρ : r ≤ ρ)
    (hsrc : Isolates Set.univ p i r)
    (hb : ∀ (s : unitInterval) (v : ℂ), ‖v‖ ≤ r →
      ‖(radialAnchored (p i)).F (s, v) - K 1 (p i)‖ < ρ) :
    Cylinder ((roundPath hr hsrc).map (radialMap p).continuous)
      (roundPath hr (fun z hz => hρiso z (hz.trans hrρ))) := by
  let A := radialAnchored (p i)
  have hq : K 1 (p i) = radialConfig p i := K_one_eq_radial _
  refine {
    H := ⟨fun st => ⟨A.F (st.1, Complex.ofReal r * u st.2),
      A.mem hq hr hρiso hb st.1 st.2⟩, by unfold A radialAnchored K u; fun_prop⟩
    start := ?_
    finish := ?_
    seam := ?_ }
  · intro t
    apply Subtype.ext
    exact radial_start (p i) (Complex.ofReal r * u t)
  · intro t
    apply Subtype.ext
    exact (A.finish _).trans (congrArg (fun z => z + Complex.ofReal r * u t) hq)
  · intro s
    apply Subtype.ext
    change A.F (s, Complex.ofReal r * u 0) = A.F (s, Complex.ofReal r * u 1)
    rw [u_zero, u_one]

-- Complete radial transfer of the EXACT conjunction used by the endpoint.
theorem radial_conclusions {k : ℕ} (p : Fin k → ℂ) (hp : Function.Injective p)
    (C : Conclusions Set.univ p) : Conclusions disk (radialConfig p) := by
  obtain ⟨⟨E⟩, ⟨b, e, hmer⟩, hh, _⟩ := C
  let H := radialMap p
  let q := radialConfig p
  have hqi : ∀ i, q i ∈ disk := fun i => (radialDiskHomeomorph (p i)).property
  have hqinj : Function.Injective q := by
    intro i j hij
    exact hp (radialDiskHomeomorph.injective (Subtype.ext hij))
  let f : FundamentalGroup (X Set.univ p) b ≃* FundamentalGroup (X disk q) (H b) :=
    (FundamentalGroupoidFunctor.equivOfHomotopyEquiv H.toHomotopyEquiv).fullyFaithfulFunctor.mulEquivEnd
      (FundamentalGroupoid.mk b)
  refine ⟨⟨H.symm.toHomotopyEquiv.trans E⟩, ⟨H b, e.trans f, ?_⟩, ?_, ?_⟩
  · intro i
    obtain ⟨R, hR, hRiso, a, ha, α, c, hc, he⟩ := hmer i
    -- Identify an arbitrary endpoint witness with the canonical round loop.
    have ha' : a = roundBase hR hRiso :=
      Subtype.ext (ha.trans (roundBase_val hR hRiso).symm)
    subst a
    have hc' : c = roundPath hR hRiso := by
      ext t
      exact hc t
    subst c
    obtain ⟨ρ, hρ, hρiso⟩ := exists_isolates
      (isOpen_lt continuous_norm continuous_const) q hqinj hqi i
    obtain ⟨r, hr, hrR, hrρ, hb⟩ := (radialAnchored (p i)).small_capped hρ hR
    let hsrc : Isolates Set.univ p i r := fun z hz => hRiso z (hz.trans hrR)
    let htgt : Isolates disk q i r := fun z hz => hρiso z (hz.trans hrρ)
    let C₁ := (radiusCylinder hR hr hrR hRiso).map (⟨H, H.continuous⟩ : C(X Set.univ p, X disk q))
    let C₂ := radialCylinder hr hρiso hrρ hsrc hb
    let β := α.map H.continuous
    let β₁ := β.trans C₁.seamPath
    refine ⟨r, hr, htgt, roundBase hr htgt, roundBase_val hr htgt,
      β₁.trans C₂.seamPath, roundPath hr htgt, (fun _ => rfl), ?_⟩
    have hf : (e.trans f) (FreeGroup.of i) =
        FundamentalGroup.fromPath (.mk ((β.trans ((roundPath hR hRiso).map H.continuous)).trans β.symm)) := by
      rw [MulEquiv.trans_apply, he]
      change FundamentalGroup.fromPath (.mk (((α.trans (roundPath hR hRiso)).trans α.symm).map H.continuous)) = _
      simp only [Path.map_trans, Path.map_symm]
      rfl
    exact hf.trans ((C₁.whisker_class β).trans (C₂.whisker_class β₁))
  · exact transportHigherVanishing H.symm.toHomotopyEquiv hh
  · intro hk
    subst k
    exact zeroDisk q

-- The original disk configuration is recovered by the explicit radial inverse.
theorem disk_of_geometry (G : PlaneGeometry) (k : ℕ) (p : Fin k → ℂ)
    (hp : Function.Injective p) (hi : ∀ i, ‖p i‖ < (1 : ℝ)) : Conclusions disk p := by
  let q : Fin k → ℂ := fun i => radialDiskHomeomorph.symm ⟨p i, hi i⟩
  have hqp : radialConfig q = p := by
    funext i
    exact congrArg Subtype.val (radialDiskHomeomorph.apply_symm_apply ⟨p i, hi i⟩)
  have hq : Function.Injective q := by
    intro i j hij
    apply hp
    have hz := congrArg (fun z => (radialDiskHomeomorph z).val) hij
    change radialConfig q i = radialConfig q j at hz
    simpa only [hqp] using hz
  simpa only [hqp] using radial_conclusions q hq (plane_of_geometry G k q hq)

#print axioms radialCylinder
#print axioms radial_conclusions
#print axioms disk_of_geometry
end PuncturedAssembly
