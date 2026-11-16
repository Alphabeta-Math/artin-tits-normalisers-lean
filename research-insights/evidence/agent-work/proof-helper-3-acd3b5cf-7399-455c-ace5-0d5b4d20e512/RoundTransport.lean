import TwoShear

noncomputable section
open scoped unitInterval

namespace Meridian.Cylinder

-- Reverse the family parameter, keeping the orientation of each circle.
def reverse {Y : Type*} [TopologicalSpace Y] {a b : Y}
    {c : Path a a} {d : Path b b} (C : Meridian.Cylinder c d) :
    Meridian.Cylinder d c where
  H := ⟨fun st => C.H (unitInterval.symm st.1, st.2),
    C.H.continuous.comp ((unitInterval.continuous_symm.comp continuous_fst).prodMk
      continuous_snd)⟩
  start t := by simpa using C.finish t
  finish t := by simpa using C.start t
  seam s := C.seam (unitInterval.symm s)

-- Two cylinders give the displayed boundary relation with the concatenated seam.
theorem boundary_trans {Y : Type*} [TopologicalSpace Y] {a b c : Y}
    {l₀ : Path a a} {l₁ : Path b b} {l₂ : Path c c}
    (C : Meridian.Cylinder l₀ l₁) (D : Meridian.Cylinder l₁ l₂) :
    (l₀.trans (C.seamPath.trans D.seamPath)).Homotopic
      ((C.seamPath.trans D.seamPath).trans l₂) := by
  apply Path.Homotopic.Quotient.eq.mp
  have hC := Path.Homotopic.Quotient.eq.mpr C.boundary
  have hD := Path.Homotopic.Quotient.eq.mpr D.boundary
  simp only [Path.Homotopic.Quotient.mk_trans] at hC hD ⊢
  rw [← Path.Homotopic.Quotient.trans_assoc, hC,
    Path.Homotopic.Quotient.trans_assoc, hD,
    ← Path.Homotopic.Quotient.trans_assoc]

end Meridian.Cylinder

namespace Planar

-- Explicit maps between the two literal complement subtypes.
def univComplementHomeomorph {k : ℕ} (p : Fin k → ℂ) :
    Meridian.X Set.univ p ≃ₜ Complement p where
  toFun z := ⟨z.val, z.property.2⟩
  invFun z := ⟨z.val, Set.mem_univ _, z.property⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := continuous_subtype_val.subtype_mk _
  continuous_invFun := continuous_subtype_val.subtype_mk _

/- Alphabeta steps 1.2 and 5.1 inspire the chart transfer; step 1.3 supplies
   the isolated target disk. The actual chart is the horizontal shear followed
   by a polynomial vertical shear, as required by the accepted obligation.
   We use its explicit centered family, not an orientation-only assertion.
   Compactness caps the SOURCE radius by its own closed isolation radius and
   controls the entire image family inside the target disk. A second cylinder
   expands the resulting small round circle to exactly the requested epsilon.
   Its seam, concatenated with the chart seam, records the moving basepoint. -/
theorem roundMeridianTransport : MissingRoundMeridianTransport := by
  intro k p c s q h hp hpq hh ε hsep i
  let target : Fin k → ℂ := fun j => Complex.ofReal (c j)
  let e := complementHomeomorph p target h hpq
  let B := univComplementHomeomorph p
  let B' := univComplementHomeomorph target
  have htiso : Meridian.Isolates Set.univ target i ε := by
    intro z hz
    exact ⟨Set.mem_univ _, separated_isolates hsep i z hz⟩
  obtain ⟨R, hR, hRiso⟩ := Meridian.exists_isolates isOpen_univ p hp
    (fun _ => Set.mem_univ _) i
  let A := chartAnchored (h (p i)) ((p i).re + s * (p i).im) s q
  obtain ⟨r, hr, hrR, hrε, hb⟩ := A.small_capped hsep.1 hR
  have hsiso : Meridian.Isolates Set.univ p i r :=
    fun z hz => hRiso z (hz.trans hrR)
  have hsmalliso : Meridian.Isolates Set.univ target i r :=
    fun z hz => htiso z (hz.trans hrε)
  let a := B (Meridian.roundBase hr hsiso)
  let γ : Path a a := (Meridian.roundPath hr hsiso).map B.continuous
  let a' := B' (Meridian.roundBase hsep.1 htiso)
  let γ' : Path a' a' := (Meridian.roundPath hsep.1 htiso).map B'.continuous
  let a₁ := B' (Meridian.roundBase hr hsmalliso)
  let γ₁ : Path a₁ a₁ := (Meridian.roundPath hr hsmalliso).map B'.continuous
  have hmem (u t : unitInterval) := A.mem (hpq i) hr htiso hb u t
  let C : Meridian.Cylinder (γ.map e.continuous) γ₁ := {
    H := ⟨fun st => ⟨A.F (st.1, Complex.ofReal r * Meridian.u st.2),
      (hmem st.1 st.2).2⟩, by unfold Meridian.u; fun_prop⟩
    start := by
      intro t
      apply Subtype.ext
      change A.F (0, Complex.ofReal r * Meridian.u t) =
        h (Meridian.round (p i) r t)
      exact chartAnchored_start h s q hh (p i) _
    finish := by
      intro t
      apply Subtype.ext
      change A.F (1, Complex.ofReal r * Meridian.u t) =
        Meridian.round (target i) r t
      rw [A.finish, hpq i]
      rfl
    seam := by intro u; apply Subtype.ext; simp }
  let D : Meridian.Cylinder γ₁ γ' :=
    ((Meridian.radiusCylinder hsep.1 hr hrε htiso).map ⟨B', B'.continuous⟩).reverse
  refine ⟨r, hr, (fun z hz j hj => (hsiso z hz).2 j hj), a, γ, ?_,
    a', γ', ?_, C.seamPath.trans D.seamPath, C.boundary_trans D⟩
  · constructor
    · exact Meridian.roundBase_val hr hsiso
    · intro t; rfl
  · constructor
    · exact Meridian.roundBase_val hsep.1 htiso
    · intro t; rfl

#print axioms roundMeridianTransport
#check (roundMeridianTransport : MissingRoundMeridianTransport)

end Planar
