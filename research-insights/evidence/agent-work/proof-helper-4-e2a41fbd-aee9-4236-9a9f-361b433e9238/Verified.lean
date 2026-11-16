/-
SPDX-License-Identifier: Apache-2.0
The square-boundary argument adapts mathlib's Path.Homotopic.map_trans_evalAt.
Copyright (c) 2022 Praneeth Kolichala. All rights reserved.
Released under Apache 2.0 license as described in the accompanying LICENSE.mathlib.
Original authors of that argument: Praneeth Kolichala, Yury Kudryashov.
Modified here to accept a cylinder with equal seam edges.
-/
-- Original meridian helpers for the prescribed research-insights environment.
-- Radial support reused from the task-supplied implementation; see proposal.json provenance.
import ArtinDeligne
import Proofs.UniversalBrinkHowlettCover
import Proofs.AtomicMatsumoto
import Proofs.StandardGeodesicCorrespondence
import Mathlib.Analysis.Convex.Contractible
import Mathlib.AlgebraicTopology.FundamentalGroupoid.InducedMaps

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


noncomputable section
open scoped unitInterval
namespace Meridian
abbrev X {k : Nat} (U : Set ℂ) (p : Fin k → ℂ) :=
  {z : ℂ // z ∈ U ∧ z ∉ Set.range p}

def zeroPoint (U : Set ℂ) (p : Fin 0 → ℂ) (h0 : (0 : ℂ) ∈ U) : X U p :=
  ⟨0, h0, by simp⟩

-- Step 1.2: direct contraction in the original subtype, not radial transport.
def zeroContraction (U : Set ℂ) (p : Fin 0 → ℂ) (h0 : (0 : ℂ) ∈ U)
    (hs : ∀ (t : I) (z : ℂ), z ∈ U → (1 - (t : ℝ)) • z ∈ U) :
    (ContinuousMap.id (X U p)).Homotopy
      (ContinuousMap.const (X U p) (zeroPoint U p h0)) where
  toFun tx := ⟨(1 - (tx.1 : ℝ)) • tx.2.val, hs tx.1 tx.2.val tx.2.property.1,
    by simp⟩
  continuous_toFun := by fun_prop
  map_zero_left z := by apply Subtype.ext; simp
  map_one_left z := by apply Subtype.ext; simp [zeroPoint]

theorem zeroPlane (p : Fin 0 → ℂ) : ContractibleSpace (X Set.univ p) := by
  apply (contractible_iff_id_nullhomotopic _).2
  exact ⟨zeroPoint _ p (by simp), ⟨zeroContraction _ p (by simp) (by simp)⟩⟩

theorem zeroDisk (p : Fin 0 → ℂ) :
    ContractibleSpace (X {z : ℂ | ‖z‖ < (1 : ℝ)} p) := by
  apply (contractible_iff_id_nullhomotopic _).2
  refine ⟨zeroPoint _ p (by simp), ⟨zeroContraction _ p (by simp) ?_⟩⟩
  intro t z hz
  change ‖(1 - (t : ℝ)) • z‖ < (1 : ℝ)
  rw [norm_smul, Real.norm_of_nonneg (by linarith [t.property.2])]
  have : (1 - (t : ℝ)) * ‖z‖ ≤ ‖z‖ := by
    nlinarith [t.property.1, norm_nonneg z]
  exact lt_of_le_of_lt this hz

-- The endpoint's closed-radius condition, including all boundary points.
def Isolates {k : Nat} (U : Set ℂ) (p : Fin k → ℂ) (i : Fin k) (r : ℝ) : Prop :=
  ∀ z : ℂ, ‖z - p i‖ ≤ r → z ∈ U ∧ ∀ j : Fin k, z = p j → j = i

theorem exists_isolates {k : Nat} {U : Set ℂ} (hU : IsOpen U)
    (p : Fin k → ℂ) (hp : Function.Injective p) (hi : ∀ i, p i ∈ U) (i : Fin k) :
    ∃ r : ℝ, 0 < r ∧ Isolates U p i r := by
  let bad : Set ℂ := p '' {j | j ≠ i}
  have hbad : IsClosed bad := (Set.toFinite _).image p |>.isClosed
  have hmem : p i ∈ U ∩ badᶜ := by
    refine ⟨hi i, ?_⟩
    rintro ⟨j, hj, heq⟩
    exact hj (hp heq)
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp (hU.inter hbad.isOpen_compl) (p i) hmem
  refine ⟨ε / 2, by positivity, ?_⟩
  intro z hz
  have hz' : z ∈ U ∩ badᶜ := hball (by
    rw [Metric.mem_ball, dist_eq_norm]
    linarith)
  refine ⟨hz'.1, ?_⟩
  intro j heq
  by_contra hj
  exact hz'.2 ⟨j, hj, heq.symm⟩

def u (t : I) : ℂ := Complex.exp (Complex.ofReal (2 * Real.pi * t.val) * Complex.I)
@[simp] theorem u_zero : u 0 = 1 := by simp [u]
@[simp] theorem u_one : u 1 = 1 := by
  simp [u, Complex.ofReal_mul]
@[simp] theorem norm_u (t : I) : ‖u t‖ = 1 := by
  simp [u, Complex.norm_exp]
theorem u_ne (t : I) : u t ≠ 0 := Complex.exp_ne_zero _

def round (q : ℂ) (r : ℝ) (t : I) : ℂ := q + Complex.ofReal r * u t

theorem round_mem {k : Nat} {U : Set ℂ} {p : Fin k → ℂ} {i : Fin k} {r : ℝ}
    (hr : 0 < r) (hiso : Isolates U p i r) (t : I) :
    round (p i) r t ∈ U ∧ round (p i) r t ∉ Set.range p := by
  have hn : ‖round (p i) r t - p i‖ = r := by
    simp [round, Complex.norm_real, Real.norm_of_nonneg hr.le]
  obtain ⟨hU, hother⟩ := hiso _ hn.le
  refine ⟨hU, ?_⟩
  rintro ⟨j, hj⟩
  have hji := hother j hj.symm
  subst j
  have heq : round (p i) r t - p i = 0 := sub_eq_zero.mpr hj.symm
  rw [heq, norm_zero] at hn
  linarith

def roundBase {k : Nat} {U : Set ℂ} {p : Fin k → ℂ} {i : Fin k} {r : ℝ}
    (hr : 0 < r) (hiso : Isolates U p i r) : X U p :=
  ⟨round (p i) r 0, round_mem hr hiso 0⟩

-- Exactly p i + ofReal r * exp (ofReal (2*pi*t.val)*I).
def roundPath {k : Nat} {U : Set ℂ} {p : Fin k → ℂ} {i : Fin k} {r : ℝ}
    (hr : 0 < r) (hiso : Isolates U p i r) :
    Path (roundBase hr hiso) (roundBase hr hiso) where
  toFun t := ⟨round (p i) r t, round_mem hr hiso t⟩
  continuous_toFun := by unfold round u; fun_prop
  source' := rfl
  target' := by apply Subtype.ext; simp [roundBase, round]

-- A cylinder allows the initial point of the loop to move.
structure Cylinder {Y : Type*} [TopologicalSpace Y] {a₀ a₁ : Y}
    (c₀ : Path a₀ a₀) (c₁ : Path a₁ a₁) where
  H : C(I × I, Y)
  start : ∀ t, H (0, t) = c₀ t
  finish : ∀ t, H (1, t) = c₁ t
  seam : ∀ s, H (s, 0) = H (s, 1)

namespace Cylinder
variable {Y : Type*} [TopologicalSpace Y] {a₀ a₁ : Y}
    {c₀ : Path a₀ a₀} {c₁ : Path a₁ a₁}

def seamPath (C : Cylinder c₀ c₁) : Path a₀ a₁ where
  toFun s := C.H (s, 0)
  continuous_toFun := by fun_prop
  source' := by rw [C.start]; exact c₀.source
  target' := by rw [C.finish]; exact c₁.source

theorem boundary (C : Cylinder c₀ c₁) :
    (c₀.trans C.seamPath).Homotopic (C.seamPath.trans c₁) := by
  let p₁ : Path ((0, 0) : I × I) (1, 1) :=
    .prod (.trans (.refl _) .id) (.trans .id (.refl _))
  let p₂ : Path ((0, 0) : I × I) (1, 1) :=
    .prod (.trans .id (.refl _)) (.trans (.refl _) .id)
  let Fsq : p₁.Homotopy p₂ :=
    Path.Homotopic.prodHomotopy (.trans (.reflTrans _) (.symm <| .transRefl _))
      (.trans (.transRefl _) (.symm <| .reflTrans _))
  refine ⟨((Fsq.map C.H).pathCast ?H0 ?H1).cast ?hp ?hq⟩
  · exact ((C.start 0).trans c₀.source).symm
  · exact ((C.finish 1).trans c₁.target).symm
  · ext t
    simp only [Path.cast_coe, Path.map_coe, Function.comp_apply,
      Path.prod_coe, Path.trans_apply, p₁]
    split_ifs <;> simp_all [seamPath, C.start, ← C.seam]
  · ext t
    simp only [Path.cast_coe, Path.map_coe, Function.comp_apply,
      Path.prod_coe, Path.trans_apply, p₂]
    split_ifs <;> simp_all [seamPath, C.finish]

-- For any old whisker α, the new one is α followed by the cylinder seam.
theorem whisker {b : Y} (C : Cylinder c₀ c₁) (α : Path b a₀) :
    ((α.trans c₀).trans α.symm).Homotopic
      (((α.trans C.seamPath).trans c₁).trans (α.trans C.seamPath).symm) := by
  apply Path.Homotopic.Quotient.eq.mp
  have hb := Path.Homotopic.Quotient.eq.mpr C.boundary
  have hc := congrArg (fun z => Path.Homotopic.Quotient.trans z
      (Path.Homotopic.Quotient.mk C.seamPath.symm)) hb
  simp only [← Path.Homotopic.Quotient.mk_trans] at hc
  have hc' : Path.Homotopic.Quotient.mk c₀ =
      Path.Homotopic.Quotient.mk ((C.seamPath.trans c₁).trans C.seamPath.symm) := by
    simpa only [Path.Homotopic.Quotient.mk_trans,
      Path.Homotopic.Quotient.mk_symm, Path.Homotopic.Quotient.trans_assoc,
      Path.Homotopic.Quotient.trans_symm, Path.Homotopic.Quotient.trans_refl] using hc
  have hw := congrArg (fun z => Path.Homotopic.Quotient.trans
    (Path.Homotopic.Quotient.trans (Path.Homotopic.Quotient.mk α) z)
      (Path.Homotopic.Quotient.mk α.symm)) hc'
  simpa only [Path.Homotopic.Quotient.mk_trans, Path.Homotopic.Quotient.mk_symm,
    Path.Homotopic.Quotient.trans_assoc, Path.trans_symm] using hw
end Cylinder

-- A compact family of embeddings at the origin. No orientation hypothesis.
structure Anchored (q : ℂ) where
  F : C(I × ℂ, ℂ)
  center : ∀ s, F (s, 0) = q
  avoids : ∀ s v, v ≠ 0 → F (s, v) ≠ q
  finish : ∀ v, F (1, v) = q + v

namespace Anchored
variable {q : ℂ} (A : Anchored q)

-- Compactness of the parameter interval supplies a single small input radius.
theorem small {ρ : ℝ} (hρ : 0 < ρ) :
    ∃ r : ℝ, 0 < r ∧ r ≤ ρ ∧
      ∀ (s : I) (v : ℂ), ‖v‖ ≤ r → ‖A.F (s, v) - q‖ < ρ := by
  let N : Set (I × ℂ) := {sv | ‖A.F sv - q‖ < ρ}
  have hN : IsOpen N := isOpen_lt (by fun_prop) continuous_const
  have hsub : (Set.univ : Set I) ×ˢ ({0} : Set ℂ) ⊆ N := by
    rintro ⟨s, v⟩ ⟨_, hv⟩
    simp only [Set.mem_singleton_iff] at hv
    subst v
    simpa [N, A.center] using hρ
  obtain ⟨V, W, _, hW, hV, h0W, hVW⟩ :=
    generalized_tube_lemma isCompact_univ isCompact_singleton hN hsub
  obtain ⟨ε, hε, hεW⟩ := Metric.isOpen_iff.mp hW 0 (h0W (by simp))
  refine ⟨min (ε / 2) ρ, lt_min (by positivity) hρ, min_le_right _ _, ?_⟩
  intro s v hv
  apply hVW
  refine ⟨hV (Set.mem_univ s), hεW ?_⟩
  rw [Metric.mem_ball, dist_zero_right]
  exact lt_of_le_of_lt (hv.trans (min_le_left _ _)) (by linarith)

-- Every intermediate point is in the target complement, using CLOSED isolation.
theorem mem {k : Nat} {U : Set ℂ} {p : Fin k → ℂ} {i : Fin k} {ρ r : ℝ}
    (hq : q = p i) (hr : 0 < r) (hiso : Isolates U p i ρ)
    (hb : ∀ (s : I) (v : ℂ), ‖v‖ ≤ r → ‖A.F (s, v) - q‖ < ρ)
    (s t : I) : A.F (s, Complex.ofReal r * u t) ∈ U ∧
      A.F (s, Complex.ofReal r * u t) ∉ Set.range p := by
  have hn : ‖Complex.ofReal r * u t‖ = r := by
    simp [Complex.norm_real, Real.norm_of_nonneg hr.le]
  have hball := hb s _ hn.le
  have hball' : ‖A.F (s, Complex.ofReal r * u t) - p i‖ < ρ := by
    simpa only [hq] using hball
  obtain ⟨hU, ho⟩ := hiso _ hball'.le
  refine ⟨hU, ?_⟩
  rintro ⟨j, hj⟩
  have hji := ho j hj.symm
  subst j
  apply A.avoids s _ (mul_ne_zero (Complex.ofReal_ne_zero.mpr hr.ne') (u_ne t))
  exact hj.symm.trans hq.symm

def inputBase {k : Nat} {U : Set ℂ} {p : Fin k → ℂ} {i : Fin k} {ρ r : ℝ}
    (hq : q = p i) (hr : 0 < r) (hiso : Isolates U p i ρ)
    (hb : ∀ (s : I) (v : ℂ), ‖v‖ ≤ r → ‖A.F (s, v) - q‖ < ρ) : X U p :=
  ⟨A.F (0, Complex.ofReal r * u 0), A.mem hq hr hiso hb 0 0⟩

def inputPath {k : Nat} {U : Set ℂ} {p : Fin k → ℂ} {i : Fin k} {ρ r : ℝ}
    (hq : q = p i) (hr : 0 < r) (hiso : Isolates U p i ρ)
    (hb : ∀ (s : I) (v : ℂ), ‖v‖ ≤ r → ‖A.F (s, v) - q‖ < ρ) :
    Path (A.inputBase hq hr hiso hb) (A.inputBase hq hr hiso hb) where
  toFun t := ⟨A.F (0, Complex.ofReal r * u t), A.mem hq hr hiso hb 0 t⟩
  continuous_toFun := by unfold u; fun_prop
  source' := rfl
  target' := by apply Subtype.ext; simp [inputBase]

def cylinder {k : Nat} {U : Set ℂ} {p : Fin k → ℂ} {i : Fin k} {ρ r : ℝ}
    (hq : q = p i) (hr : 0 < r) (hiso : Isolates U p i ρ) (hrρ : r ≤ ρ)
    (hb : ∀ (s : I) (v : ℂ), ‖v‖ ≤ r → ‖A.F (s, v) - q‖ < ρ) :
    Cylinder (A.inputPath hq hr hiso hb)
      (roundPath hr (fun z hz => hiso z (hz.trans hrρ))) where
  H := ⟨fun st => ⟨A.F (st.1, Complex.ofReal r * u st.2),
    A.mem hq hr hiso hb st.1 st.2⟩, by unfold u; fun_prop⟩
  start t := rfl
  finish t := by apply Subtype.ext; simp [A.finish, roundPath, round, hq]
  seam s := by apply Subtype.ext; simp
end Anchored

-- Radial family: K_a(w) = w/(1+a*‖w‖), a≥0.
def K (a : ℝ) (w : ℂ) : ℂ := w / Complex.ofReal (1 + a * ‖w‖)

theorem K_injective {a : ℝ} (ha : 0 ≤ a) : Function.Injective (K a) := by
  intro z w heq
  have hd (x : ℂ) : 0 < 1 + a * ‖x‖ := by positivity
  have hn (x : ℂ) : ‖K a x‖ = ‖x‖ / (1 + a * ‖x‖) := by
    simp only [K, norm_div, Complex.norm_real, Real.norm_of_nonneg (hd x).le]
  have he := congrArg norm heq
  rw [hn, hn] at he
  have hx := (div_eq_div_iff (hd z).ne' (hd w).ne').mp he
  have hnzw : ‖z‖ = ‖w‖ := by nlinarith
  dsimp [K] at heq
  rw [hnzw] at heq
  exact (div_left_inj₀ (Complex.ofReal_ne_zero.mpr (hd w).ne')).mp heq

def radialAnchored (c : ℂ) : Anchored (K 1 c) where
  F := ⟨fun sv => K 1 c + K (1 - (sv.1 : ℝ)) (c + sv.2) -
      K (1 - (sv.1 : ℝ)) c, by
    have hd (s : I) (w : ℂ) : Complex.ofReal (1 + (1 - (s : ℝ)) * ‖w‖) ≠ 0 := by
      apply Complex.ofReal_ne_zero.mpr
      have : 0 ≤ 1 - (s : ℝ) := by linarith [s.property.2]
      positivity
    have hs : Continuous (fun sv : I × ℂ => 1 - (sv.1 : ℝ)) :=
      continuous_const.sub (continuous_subtype_val.comp continuous_fst)
    have hc : Continuous (fun sv : I × ℂ => c + sv.2) :=
      continuous_const.add continuous_snd
    have hd₁ : Continuous (fun sv : I × ℂ =>
        Complex.ofReal (1 + (1 - (sv.1 : ℝ)) * ‖c + sv.2‖)) :=
      Complex.continuous_ofReal.comp (continuous_const.add (hs.mul hc.norm))
    have hd₂ : Continuous (fun sv : I × ℂ =>
        Complex.ofReal (1 + (1 - (sv.1 : ℝ)) * ‖c‖)) :=
      Complex.continuous_ofReal.comp (continuous_const.add (hs.mul continuous_const))
    exact (continuous_const.add (hc.div hd₁ (fun sv => hd sv.1 (c + sv.2)))).sub
      (continuous_const.div hd₂ (fun sv => hd sv.1 c))⟩
  center s := by
    change K 1 c + K (1 - (s : ℝ)) (c + 0) - K (1 - (s : ℝ)) c = K 1 c
    simp only [add_zero, add_sub_cancel_right]
  avoids s v hv := by
    intro he
    change K 1 c + K (1 - (s : ℝ)) (c + v) - K (1 - (s : ℝ)) c = K 1 c at he
    have : K (1 - (s : ℝ)) (c + v) = K (1 - (s : ℝ)) c := by
      linear_combination he
    have hv' := K_injective (by linarith [s.property.2]) this
    apply hv
    linear_combination hv'
  finish v := by
    change K 1 c + K (1 - 1) (c + v) - K (1 - 1) c = K 1 c + v
    simp only [sub_self, K, zero_mul, add_zero, Complex.ofReal_one, div_one]
    ring

-- Inverse shear, followed by a rotation through θ; its final chart is a translation.
def shearCore (f : ℝ → ℝ) (a lam : ℝ) (v : ℂ) : ℂ :=
  v + Complex.I * Complex.ofReal (lam * (f (a + v.re) - f a))

theorem shearCore_ne (f : ℝ → ℝ) (a lam : ℝ) {v : ℂ} (hv : v ≠ 0) :
    shearCore f a lam v ≠ 0 := by
  intro he
  have hr : v.re = 0 := by simpa [shearCore] using congrArg Complex.re he
  have he' : v = 0 := by simpa [shearCore, hr] using he
  exact hv he'

def shearAnchored (q : ℂ) (f : ℝ → ℝ) (hf : Continuous f) (a θ : ℝ) : Anchored q where
  F := ⟨fun sv => q +
    Complex.exp (Complex.ofReal ((1 - (sv.1 : ℝ)) * θ) * Complex.I) *
      shearCore f a (1 - (sv.1 : ℝ)) sv.2, by unfold shearCore; fun_prop⟩
  center s := by simp [shearCore]
  avoids s v hv := by
    intro he
    change q + Complex.exp (Complex.ofReal ((1 - (s : ℝ)) * θ) * Complex.I) *
      shearCore f a (1 - (s : ℝ)) v = q at he
    have he' : Complex.exp (Complex.ofReal ((1 - (s : ℝ)) * θ) * Complex.I) *
        shearCore f a (1 - (s : ℝ)) v = 0 := by linear_combination he
    exact (mul_ne_zero (Complex.exp_ne_zero _) (shearCore_ne f a _ hv)) he'
  finish v := by simp [shearCore]

-- Shrink an already chosen meridian before applying the small-chart construction.
def radiusCylinder {k : Nat} {U : Set ℂ} {p : Fin k → ℂ} {i : Fin k} {R r : ℝ}
    (hR : 0 < R) (hr : 0 < r) (hrR : r ≤ R) (hiso : Isolates U p i R) :
    Cylinder (roundPath hR hiso)
      (roundPath hr (fun z hz => hiso z (hz.trans hrR))) := by
  let a : I → ℝ := fun s => (1 - (s : ℝ)) * R + (s : ℝ) * r
  have ha (s : I) : 0 < a s ∧ a s ≤ R := by
    dsimp [a]
    constructor <;> nlinarith [s.property.1, s.property.2]
  refine {
    H := ⟨fun st => ⟨round (p i) (a st.1) st.2,
      round_mem (ha st.1).1 (fun z hz => hiso z (hz.trans (ha st.1).2)) st.2⟩,
      by unfold round u a; fun_prop⟩
    start := ?_
    finish := ?_
    seam := ?_ }
  · intro t; apply Subtype.ext
    change round (p i) (a 0) t = round (p i) R t
    simp [a]
  · intro t; apply Subtype.ext
    change round (p i) (a 1) t = round (p i) r t
    simp [a]
  · intro s; apply Subtype.ext; simp [round]

def Cylinder.map {Y Z : Type*} [TopologicalSpace Y] [TopologicalSpace Z]
    {a₀ a₁ : Y} {c₀ : Path a₀ a₀} {c₁ : Path a₁ a₁} (C : Cylinder c₀ c₁)
    (f : C(Y, Z)) : Cylinder (c₀.map f.continuous) (c₁.map f.continuous) where
  H := f.comp C.H
  start t := congrArg f (C.start t)
  finish t := congrArg f (C.finish t)
  seam s := congrArg f (C.seam s)

theorem localTransfer {k : Nat} {U : Set ℂ} (hU : IsOpen U)
    (p : Fin k → ℂ) (hp : Function.Injective p) (hi : ∀ i, p i ∈ U)
    (i : Fin k) (A : Anchored (p i)) :
    ∃ (r : ℝ) (hr : 0 < r) (hiso : Isolates U p i r),
      ∃ (a : X U p) (c : Path a a),
        (∀ t : I, (c t).val = A.F (0, Complex.ofReal r * u t)) ∧
        Nonempty (Cylinder c (roundPath hr hiso)) := by
  obtain ⟨ρ, hρ, hρiso⟩ := exists_isolates hU p hp hi i
  obtain ⟨r, hr, hrρ, hb⟩ := A.small hρ
  refine ⟨r, hr, (fun z hz => hρiso z (hz.trans hrρ)),
    A.inputBase rfl hr hρiso hb, A.inputPath rfl hr hρiso hb, (fun _ => rfl), ?_⟩
  exact ⟨A.cylinder rfl hr hρiso hrρ hb⟩

@[simp] theorem roundBase_val {k : Nat} {U : Set ℂ} {p : Fin k → ℂ}
    {i : Fin k} {r : ℝ} (hr : 0 < r) (hiso : Isolates U p i r) :
    (roundBase hr hiso).val = p i + Complex.ofReal r := by
  simp [roundBase, round]

-- This is the precise group-class equality required to replace an old meridian.
theorem Cylinder.whisker_class {Y : Type*} [TopologicalSpace Y] {a₀ a₁ b : Y}
    {c₀ : Path a₀ a₀} {c₁ : Path a₁ a₁} (C : Cylinder c₀ c₁) (α : Path b a₀) :
    FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk ((α.trans c₀).trans α.symm)) =
      FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk
        (((α.trans C.seamPath).trans c₁).trans (α.trans C.seamPath).symm)) := by
  exact congrArg FundamentalGroup.fromPath (Path.Homotopic.Quotient.eq.mpr (C.whisker α))

abbrev A0 := Sum Unit (Fin 0 × AddCircle (1 : ℝ))
abbrev W0 : Type := Quot (fun a b : A0 => a = b ∨
  ((match a with | .inl _ => True | .inr v => v.2 = 0) ∧
   (match b with | .inl _ => True | .inr v => v.2 = 0)))

instance : Subsingleton A0 := ⟨by
  intro a b
  cases a with
  | inl a =>
    cases b with
    | inl b => congr
    | inr b => exact Fin.elim0 b.1
  | inr a => exact Fin.elim0 a.1⟩

instance : Unique W0 where
  default := Quot.mk _ (Sum.inl ())
  uniq x := by
    induction x using Quot.ind with
    | _ a => exact congrArg (Quot.mk _) (Subsingleton.elim a (Sum.inl ()))

def zeroWedgeHomeomorph : W0 ≃ₜ Unit := Homeomorph.homeomorphOfUnique W0 Unit

#print axioms radiusCylinder
#print axioms localTransfer
#print axioms Cylinder.whisker_class
#print axioms zeroWedgeHomeomorph

#print axioms Cylinder.boundary
#print axioms Cylinder.whisker
#print axioms Anchored.small
#print axioms Anchored.cylinder
#print axioms radialAnchored
#print axioms shearAnchored

#print axioms zeroPlane
#print axioms zeroDisk
#print axioms exists_isolates
#print axioms roundPath
-- The zero case also supplies the wedge equivalence, trivial free group, and all higher groups.
theorem zeroConsequences (U : Set ℂ) (p : Fin 0 → ℂ) (h0 : (0 : ℂ) ∈ U)
    (hc : ContractibleSpace (X U p)) :
    Nonempty (ContinuousMap.HomotopyEquiv (X U p) W0) ∧
      (∃ b : X U p, Nonempty (FreeGroup (Fin 0) ≃* FundamentalGroup (X U p) b)) ∧
      (∀ (x : X U p) (j : ℕ), 2 ≤ j → Subsingleton (HomotopyGroup.Pi j (X U p) x)) := by
  letI := hc
  refine ⟨ContractibleSpace.hequiv _ _, ?_, ?_⟩
  · let b := zeroPoint U p h0
    letI : Unique (FundamentalGroup (X U p) b) :=
      { default := 1, uniq := fun _ => Subsingleton.elim _ _ }
    exact ⟨b, ⟨MulEquiv.ofUnique⟩⟩
  · intro x j _
    infer_instance

-- r can be selected below a pre-existing source-meridian radius.
theorem Anchored.small_capped {q : ℂ} (A : Anchored q) {ρ R : ℝ}
    (hρ : 0 < ρ) (hR : 0 < R) :
    ∃ r : ℝ, 0 < r ∧ r ≤ R ∧ r ≤ ρ ∧
      ∀ (s : I) (v : ℂ), ‖v‖ ≤ r → ‖A.F (s, v) - q‖ < ρ := by
  obtain ⟨r, hr, hrmin, hb⟩ := A.small (lt_min hρ hR)
  exact ⟨r, hr, hrmin.trans (min_le_right _ _), hrmin.trans (min_le_left _ _),
    fun s v hv => lt_of_lt_of_le (hb s v hv) (min_le_left _ _)⟩

#print axioms zeroConsequences
#print axioms Anchored.small_capped

-- Explicit compatibility with the exact radial implementation reused above.
theorem K_one_eq_radial (w : ℂ) : K 1 w = (radialDiskHomeomorph w).val := by
  simp only [K, one_mul]
  rfl

theorem radial_start (c v : ℂ) :
    (radialAnchored c).F (0, v) = (radialDiskHomeomorph (c + v)).val := by
  change K 1 c + K (1 - (0 : ℝ)) (c + v) - K (1 - (0 : ℝ)) c = _
  rw [sub_zero, ← K_one_eq_radial]
  ring

#print axioms radial_start
-- A loop initially based at any angular phase is moved to the positive real radius.
def phase (q : ℂ) (R θ : ℝ) (s t : I) : ℂ :=
  q + Complex.ofReal R *
    Complex.exp (Complex.ofReal ((1 - (s : ℝ)) * θ) * Complex.I) * u t

theorem phase_mem {k : Nat} {U : Set ℂ} {p : Fin k → ℂ} {i : Fin k}
    {R : ℝ} (hR : 0 < R) (hiso : Isolates U p i R) (θ : ℝ) (s t : I) :
    phase (p i) R θ s t ∈ U ∧ phase (p i) R θ s t ∉ Set.range p := by
  have hn : ‖phase (p i) R θ s t - p i‖ = R := by
    simp [phase, Complex.norm_exp, Complex.norm_real, Real.norm_of_nonneg hR.le]
  obtain ⟨hU, ho⟩ := hiso _ hn.le
  refine ⟨hU, ?_⟩
  rintro ⟨j, hj⟩
  have hji := ho j hj.symm
  subst j
  rw [sub_eq_zero.mpr hj.symm, norm_zero] at hn
  linarith

def phaseBase {k : Nat} {U : Set ℂ} {p : Fin k → ℂ} {i : Fin k}
    {R : ℝ} (hR : 0 < R) (hiso : Isolates U p i R) (θ : ℝ) : X U p :=
  ⟨phase (p i) R θ 0 0, phase_mem hR hiso θ 0 0⟩

def phasePath {k : Nat} {U : Set ℂ} {p : Fin k → ℂ} {i : Fin k}
    {R : ℝ} (hR : 0 < R) (hiso : Isolates U p i R) (θ : ℝ) :
    Path (phaseBase hR hiso θ) (phaseBase hR hiso θ) where
  toFun t := ⟨phase (p i) R θ 0 t, phase_mem hR hiso θ 0 t⟩
  continuous_toFun := by unfold phase u; fun_prop
  source' := rfl
  target' := by
    apply Subtype.ext
    change phase (p i) R θ 0 1 = phase (p i) R θ 0 0
    simp only [phase, u_zero, u_one]

def phaseCylinder {k : Nat} {U : Set ℂ} {p : Fin k → ℂ} {i : Fin k}
    {R : ℝ} (hR : 0 < R) (hiso : Isolates U p i R) (θ : ℝ) :
    Cylinder (phasePath hR hiso θ) (roundPath hR hiso) where
  H := ⟨fun st => ⟨phase (p i) R θ st.1 st.2, phase_mem hR hiso θ st.1 st.2⟩,
    by unfold phase u; fun_prop⟩
  start t := rfl
  finish t := by
    apply Subtype.ext
    change phase (p i) R θ 1 t = round (p i) R t
    simp [phase, round]
  seam s := by
    apply Subtype.ext
    change phase (p i) R θ s 0 = phase (p i) R θ s 1
    simp only [phase, u_zero, u_one]

#print axioms phaseCylinder

end Meridian

