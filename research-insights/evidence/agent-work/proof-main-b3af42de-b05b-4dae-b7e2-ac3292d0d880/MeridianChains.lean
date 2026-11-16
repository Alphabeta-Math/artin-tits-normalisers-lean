import Mathlib
import ResearchProofs.NormalizedLogarithmicSingularCocycles

-- Inspiration: Alphabeta Math, Research insight 01, Numbered argument 2,
-- D-os-comparison and D-circle-generator (positive normalized circles):
-- https://alphabetamath.cc/research-portal/artin-tits-normalisers-2509-21915/open-questions-and-potential-solutions
-- These blocks use continuous singular simplices instead of differential forms.
-- CubeCycleEndpoint below is an unproved prerequisite, never an axiom.

set_option maxHeartbeats 2000000

noncomputable section
open scoped BigOperators

namespace MeridianChains

abbrev Delta (n : ℕ) := Convexity.StdSimplex ℝ (Fin (n + 1))
abbrev Simplex (X : Type) [TopologicalSpace X] (n : ℕ) := ContinuousMap (Delta n) X
abbrev Chain (X : Type) [TopologicalSpace X] (n : ℕ) := Simplex X n →₀ ℂ
abbrev Cochain (X : Type) [TopologicalSpace X] (n : ℕ) := Simplex X n → ℂ

def face (n : ℕ) (i : Fin (n + 2)) : ContinuousMap (Delta n) (Delta (n + 1)) :=
  ⟨Convexity.StdSimplex.map i.succAbove,
    Convexity.StdSimplex.continuous_map ℝ i.succAbove⟩

def coboundary (X : Type) [TopologicalSpace X] (n : ℕ) :
    Cochain X n →ₗ[ℂ] Cochain X (n + 1) where
  toFun c σ := ∑ i : Fin (n + 2), (-1 : ℂ) ^ i.val * c (σ.comp (face n i))
  map_add' c b := by funext σ; simp [mul_add, Finset.sum_add_distrib]
  map_smul' a c := by funext σ; simp [Finset.mul_sum, mul_left_comm]

def boundary (X : Type) [TopologicalSpace X] (n : ℕ) :
    Chain X (n + 1) →ₗ[ℂ] Chain X n :=
  Finsupp.linearCombination ℂ (fun σ =>
    ∑ i : Fin (n + 2), Finsupp.single (σ.comp (face n i)) ((-1 : ℂ) ^ i.val))

def evaluate {X : Type} [TopologicalSpace X] {n : ℕ}
    (c : Cochain X n) : Chain X n →ₗ[ℂ] ℂ := Finsupp.linearCombination ℂ c

@[simp] theorem evaluate_single {X : Type} [TopologicalSpace X] {n : ℕ}
    (c : Cochain X n) (σ : Simplex X n) (a : ℂ) :
    evaluate c (Finsupp.single σ a) = a * c σ := by simp [evaluate]

theorem stokes {X : Type} [TopologicalSpace X] (n : ℕ)
    (c : Cochain X n) (z : Chain X (n + 1)) :
    evaluate (coboundary X n c) z = evaluate c (boundary X n z) := by
  have h : (evaluate c).comp (boundary X n) = evaluate (coboundary X n c) := by
    ext σ
    simp [boundary, evaluate, coboundary, map_sum]
  exact (LinearMap.congr_fun h z).symm

abbrev Cocycles (X : Type) [TopologicalSpace X] (n : ℕ) :=
  LinearMap.ker (coboundary X n)

def boundaries (X : Type) [TopologicalSpace X] : (n : ℕ) → Submodule ℂ (Cocycles X n)
  | 0 => ⊥
  | k + 1 => Submodule.comap (Cocycles X (k + 1)).subtype
      (LinearMap.range (coboundary X k))

theorem annihilate_range {X : Type} [TopologicalSpace X] {k : ℕ}
    (z : Chain X (k + 1)) (hz : boundary X k z = 0)
    (c : Cochain X (k + 1)) (hc : c ∈ LinearMap.range (coboundary X k)) :
    evaluate c z = 0 := by
  obtain ⟨b, rfl⟩ := hc
  rw [stokes, hz, map_zero]

theorem annihilate_boundaries_succ {X : Type} [TopologicalSpace X] {k : ℕ}
    (z : Chain X (k + 1)) (hz : boundary X k z = 0)
    (c : Cocycles X (k + 1)) (hc : c ∈ boundaries X (k + 1)) :
    evaluate c.val z = 0 := annihilate_range z hz c.val hc

theorem annihilate_boundaries_zero {X : Type} [TopologicalSpace X]
    (z : Chain X 0) (c : Cocycles X 0) (hc : c ∈ boundaries X 0) :
    evaluate c.val z = 0 := by
  have h : c = 0 := by simpa [boundaries] using hc
  subst c
  simp [evaluate]

def pointChain {X : Type} [TopologicalSpace X] (x : X) : Chain X 0 :=
  Finsupp.single (ContinuousMap.const (Delta 0) x) 1

-- Degree zero is the zero differential; positive degrees use the face sum above.
def totalBoundary (X : Type) [TopologicalSpace X] :
    (n : ℕ) → Chain X n →ₗ[ℂ] Chain X (n - 1)
  | 0 => 0
  | k + 1 => boundary X k

@[simp] theorem point_cycle {X : Type} [TopologicalSpace X] (x : X) :
    totalBoundary X 0 (pointChain x) = 0 := rfl

theorem point_evaluate_one {X : Type} [TopologicalSpace X] (x : X)
    (u : Cochain X 0) (hu : ∀ σ, u σ = 1) : evaluate u (pointChain x) = 1 := by
  simp [pointChain, hu]

theorem class_zero_evaluation {X : Type} [TopologicalSpace X]
    {B : Type} [AddCommGroup B] [Module ℂ B] {k : ℕ}
    (cl : Cocycles X (k + 1) →ₗ[ℂ] B)
    (hcl : LinearMap.ker cl = boundaries X (k + 1))
    (z : Chain X (k + 1)) (hz : boundary X k z = 0)
    (c : Cocycles X (k + 1)) (hc : cl c = 0) : evaluate c.val z = 0 := by
  apply annihilate_boundaries_succ z hz c
  rw [← hcl]
  exact hc

theorem loop_cycle {X : Type} [TopologicalSpace X] (σ : Simplex X 1)
    (hσ : σ (Convexity.StdSimplex.single (1 : Fin 2)) =
      σ (Convexity.StdSimplex.single (0 : Fin 2))) :
    boundary X 0 (Finsupp.single σ 1) = 0 := by
  have he : σ.comp (face 0 (0 : Fin 2)) = σ.comp (face 0 (1 : Fin 2)) := by
    ext t
    have ht : t = Convexity.StdSimplex.single (0 : Fin 1) := Subsingleton.elim _ _
    subst t
    simpa [face, Convexity.StdSimplex.map_single, Fin.succAbove] using hσ
  simp [boundary, Fin.sum_univ_succ, he]

theorem complement_nonempty
    (V : Type) [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]
    (A : Set (Submodule ℂ V)) [Finite A]
    (hcodim : ∀ H : A, Module.finrank ℂ (V ⧸ H.val) = 1) :
    Nonempty {z : V // ∀ H : A, z ∉ H.val} := by
  have hproper (H : A) : H.val ≠ ⊤ := by
    intro h
    have : Subsingleton (V ⧸ H.val) := Submodule.Quotient.subsingleton_iff.mpr h
    have hz : Module.finrank ℂ (V ⧸ H.val) = 0 := Module.finrank_zero_of_subsingleton
    have := hcodim H
    omega
  obtain ⟨x, hx⟩ := Submodule.exists_forall_notMem_of_forall_ne_top
    (fun H : A => H.val) hproper
  exact ⟨⟨x, hx⟩⟩

-- Generic choice in any flat; the index set may be empty and the flat may be zero.
theorem generic_in_flat
    {V : Type} [AddCommGroup V] [Module ℂ V]
    {ι : Type} [Finite ι] (X : Submodule ℂ V) (α : ι → Module.Dual ℂ V) :
    ∃ v ∈ X, ∀ i, (∃ x ∈ X, α i x ≠ 0) → α i v ≠ 0 := by
  let J := {i : ι // ∃ x ∈ X, α i x ≠ 0}
  obtain ⟨v, hv, h⟩ := Module.Dual.exists_forall_mem_ne_zero_of_forall_exists
    X (fun i : J => α i.val) (fun i => i.property)
  exact ⟨v, hv, fun i hi => h ⟨i, hi⟩⟩

-- This estimate is the avoidance step for every hyperplane of a flag torus.
theorem dominant_sum_ne_zero {ι : Type} [DecidableEq ι]
    (s : Finset ι) (a : ι → ℂ) (j : ι) (hj : j ∈ s)
    (h : (∑ i ∈ s.erase j, ‖a i‖) < ‖a j‖) : (∑ i ∈ s, a i) ≠ 0 := by
  intro hz
  have he : a j + ∑ i ∈ s.erase j, a i = 0 := by
    rw [Finset.add_sum_erase s a hj]
    exact hz
  have hn : ‖a j‖ = ‖∑ i ∈ s.erase j, a i‖ := by
    have ha : a j = -(∑ i ∈ s.erase j, a i) := eq_neg_of_add_eq_zero_left he
    rw [ha, norm_neg]
  have hb := norm_sum_le (s.erase j) a
  rw [← hn] at hb
  exact (not_lt_of_ge hb) h

-- The monotone-path simplex of the cube: vertex r has switched on the
-- coordinates π(0), ..., π(r-1). These are real barycentric coordinates.
def cubeSimplex (n : ℕ) (π : Equiv.Perm (Fin n)) :
    ContinuousMap (Delta n) (Fin n → ℝ) where
  toFun t j := ∑ i : Fin (n + 1), if (π.symm j).val < i.val then t.weights i else 0
  continuous_toFun := by
    apply continuous_pi
    intro j
    apply continuous_finsetSum
    intro i hi
    split_ifs
    · exact Convexity.StdSimplex.continuous_weights_apply ℝ i
    · exact continuous_const

def torusChain {X : Type} [TopologicalSpace X] (n : ℕ)
    (T : ContinuousMap (Fin n → ℝ) X) : Chain X n :=
  ∑ π : Equiv.Perm (Fin n),
    Finsupp.single (T.comp (cubeSimplex n π)) ((Equiv.Perm.sign π : ℤ) : ℂ)

-- Exact open prerequisite; a Prop definition, not an asserted theorem or axiom.
-- The sole geometric hypothesis identifies opposite cubical faces pointwise.
def CubeCycleEndpoint : Prop :=
  ∀ (X : Type) [TopologicalSpace X] (k : ℕ)
    (T : ContinuousMap (Fin (k + 1) → ℝ) X),
    (∀ (j : Fin (k + 1)) (t : Fin (k + 1) → ℝ),
      T (Function.update t j 0) = T (Function.update t j 1)) →
    boundary X k (torusChain (k + 1) T) = 0

def increments {X : Type} [TopologicalSpace X]
    (f : ContinuousMap X ℂ) (ω : Cocycles X 1) : Prop :=
  ∀ σ : Simplex X 1,
    (∃ L : ContinuousMap (Delta 1) ℂ, ∀ t, Complex.exp (L t) = f (σ t)) ∧
    ∀ L : ContinuousMap (Delta 1) ℂ,
      (∀ t, Complex.exp (L t) = f (σ t)) →
      ω.val σ = (L (Convexity.StdSimplex.single (1 : Fin 2)) -
        L (Convexity.StdSimplex.single (0 : Fin 2))) /
        (2 * (Real.pi : ℂ) * Complex.I)

-- Reuse the existing normalized-logarithm theorem, with exactly the same domains.
theorem normalized_exists {X : Type} [TopologicalSpace X]
    (f : ContinuousMap X ℂ) (hf : ∀ x, f x ≠ 0) :
    ∃! ω : Cocycles X 1, increments f ω := by
  exact (NormalizedLogarithmicSingularCocycles.1 X f hf).1

def phase (t : ℝ) : ℂ := Complex.exp ((2 * Real.pi * t : ℝ) * Complex.I)

@[simp] theorem norm_phase (t : ℝ) : ‖phase t‖ = 1 :=
  Complex.norm_exp_ofReal_mul_I _

@[simp] theorem phase_zero : phase 0 = 1 := by simp [phase]
@[simp] theorem phase_one : phase 1 = 1 := by
  simp [phase]

def phases {n : ℕ} (t : Fin n → ℝ) : Fin (n + 1) → ℂ :=
  Fin.cases 1 (fun j => phase (t j))

@[simp] theorem norm_phases {n : ℕ} (t : Fin n → ℝ) (i : Fin (n + 1)) :
    ‖phases t i‖ = 1 := by
  refine Fin.cases ?_ (fun j => ?_) i <;> simp [phases]

def vectorTorus {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V]
    (n : ℕ) (v : Fin (n + 1) → V) (r : Fin (n + 1) → ℂ) :
    ContinuousMap (Fin n → ℝ) V where
  toFun t := ∑ i : Fin (n + 1), (r i * phases t i) • v i
  continuous_toFun := by
    apply continuous_finsetSum
    intro i hi
    refine Fin.cases ?_ (fun j => ?_) i
    · simp only [phases, Fin.cases_zero]
      exact continuous_const
    · simp only [phases, Fin.cases_succ, phase]
      fun_prop

theorem vectorTorus_avoids {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V]
    (n : ℕ) (v : Fin (n + 1) → V) (r : Fin (n + 1) → ℂ)
    (α : V →L[ℂ] ℂ) (d : Fin (n + 1))
    (hd : (∑ i ∈ (Finset.univ : Finset (Fin (n + 1))).erase d,
      ‖r i * α (v i)‖) < ‖r d * α (v d)‖) (t : Fin n → ℝ) :
    α (vectorTorus n v r t) ≠ 0 := by
  change α (∑ i : Fin (n + 1), (r i * phases t i) • v i) ≠ 0
  simp only [map_sum, map_smul, smul_eq_mul]
  apply dominant_sum_ne_zero Finset.univ
    (fun i => r i * phases t i * α (v i)) d (Finset.mem_univ d)
  have hn (i : Fin (n + 1)) : ‖r i * phases t i * α (v i)‖ = ‖r i * α (v i)‖ := by
    simp
  simpa only [hn] using hd

def complementTorus {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V]
    (A : Set (Submodule ℂ V))
    (α : A → V →L[ℂ] ℂ) (hker : ∀ H, LinearMap.ker (α H).toLinearMap = H.val)
    (n : ℕ) (v : Fin (n + 1) → V) (r : Fin (n + 1) → ℂ)
    (dom : ∀ H : A, ∃ d : Fin (n + 1),
      (∑ i ∈ (Finset.univ : Finset (Fin (n + 1))).erase d,
        ‖r i * α H (v i)‖) < ‖r d * α H (v d)‖) :
    ContinuousMap (Fin n → ℝ) {z : V // ∀ H : A, z ∉ H.val} where
  toFun t := ⟨vectorTorus n v r t, by
    intro H hH
    obtain ⟨d, hd⟩ := dom H
    apply vectorTorus_avoids n v r (α H) d hd t
    exact LinearMap.mem_ker.mp (by rwa [hker H])⟩
  continuous_toFun := (vectorTorus n v r).continuous.subtype_mk _

-- Direct positive-circle evaluation from the already supplied increment law.
theorem positive_circle_evaluation {X : Type} [TopologicalSpace X]
    (f : ContinuousMap X ℂ) (ω : Cocycles X 1) (hω : increments f ω)
    (σ : Simplex X 1) (a : ℂ) (ha : a ≠ 0)
    (hσ : ∀ t, f (σ t) = a * phase (t.weights (1 : Fin 2))) :
    evaluate ω.val (Finsupp.single σ 1) = 1 := by
  let L : ContinuousMap (Delta 1) ℂ :=
    ⟨fun t => Complex.log a + ((2 * Real.pi * t.weights (1 : Fin 2) : ℝ) * Complex.I), by
      fun_prop⟩
  have hL : ∀ t, Complex.exp (L t) = f (σ t) := by
    intro t
    simp [L, Complex.exp_add, Complex.exp_log ha, hσ, phase]
  rw [evaluate_single, one_mul, (hω σ).2 L hL]
  simp [L]

-- Precise finite-radius statement, proved immediately below.
def DominatingRadiiEndpoint : Prop :=
  ∀ (ι : Type) [Finite ι] (n : ℕ) (a : ι → Fin (n + 1) → ℂ),
    (∀ H, ∃ i, a H i ≠ 0) →
    ∃ ε : ℝ, 0 < ε ∧ ε < 1 ∧ ∀ H, ∃ d : Fin (n + 1),
      a H d ≠ 0 ∧ (∀ i, i < d → a H i = 0) ∧
      (∑ i ∈ (Finset.univ : Finset (Fin (n + 1))).erase d,
        ‖(ε : ℂ) ^ i.val * a H i‖) < ‖(ε : ℂ) ^ d.val * a H d‖

theorem dominating_radii : DominatingRadiiEndpoint := by
  classical
  intro ι _ n a ha
  have hfirst (H : ι) : ∃ d : Fin (n + 1), a H d ≠ 0 ∧ ∀ i, i < d → a H i = 0 := by
    let s := (Finset.univ : Finset (Fin (n + 1))).filter (fun i => a H i ≠ 0)
    have hs : s.Nonempty := by
      obtain ⟨i, hi⟩ := ha H
      exact ⟨i, by simp [s, hi]⟩
    refine ⟨s.min' hs, (Finset.mem_filter.mp (Finset.min'_mem s hs)).2, ?_⟩
    intro i hi
    by_contra h
    have hm : i ∈ s := by simp [s, h]
    exact (not_le_of_gt hi) (Finset.min'_le s i hm)
  choose d hd hbefore using hfirst
  let g (H : ι) (x : ℝ) : ℝ :=
    ∑ i ∈ (Finset.univ : Finset (Fin (n + 1))).erase (d H),
      x ^ (i.val - (d H).val) * ‖a H i‖
  have hg0 (H : ι) : g H 0 = 0 := by
    apply Finset.sum_eq_zero
    intro i hi
    have hne : i ≠ d H := (Finset.mem_erase.mp hi).1
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · simp [hbefore H i hlt]
    · have hexp : i.val - (d H).val ≠ 0 := by omega
      simp [hexp]
  have hgcont (H : ι) : Continuous (g H) := by dsimp [g]; fun_prop
  have hev : ∀ᶠ x : ℝ in nhds 0, ∀ H, g H x < ‖a H (d H)‖ := by
    apply Filter.eventually_all.mpr
    intro H
    apply (hgcont H).continuousAt.eventually_lt_const
    rw [hg0]
    exact norm_pos_iff.mpr (hd H)
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.mp hev
  let ε := min δ 1 / 2
  have hε : 0 < ε := by dsimp [ε]; positivity
  have hεδ : ε < δ := by dsimp [ε]; have := min_le_left δ 1; linarith
  have hε1 : ε < 1 := by dsimp [ε]; have := min_le_right δ 1; linarith
  have hsmall : ∀ H, g H ε < ‖a H (d H)‖ :=
    hball (by simpa [Real.dist_eq, abs_of_pos hε] using hεδ)
  refine ⟨ε, hε, hε1, fun H => ⟨d H, hd H, hbefore H, ?_⟩⟩
  have heq (i : Fin (n + 1)) :
      ‖(ε : ℂ) ^ i.val * a H i‖ =
        ε ^ (d H).val * (ε ^ (i.val - (d H).val) * ‖a H i‖) := by
    by_cases hi : i < d H
    · simp [hbefore H i hi]
    · have hle : (d H).val ≤ i.val := by omega
      simp only [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hε]
      rw [← mul_assoc, ← pow_add, Nat.add_sub_of_le hle]
  simp_rw [heq]
  rw [← Finset.mul_sum]
  simpa only [g, Nat.sub_self, pow_zero, one_mul] using
    mul_lt_mul_of_pos_left (hsmall H) (pow_pos hε (d H).val)

theorem flag_vectors_and_radii
    (V : Type) [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]
    (A : Set (Submodule ℂ V)) [Finite A]
    (hcodim : ∀ H : A, Module.finrank ℂ (V ⧸ H.val) = 1)
    (α : A → V →L[ℂ] ℂ) (hker : ∀ H, LinearMap.ker (α H).toLinearMap = H.val)
    (n : ℕ) (X : Fin (n + 1) → Submodule ℂ V) (hX : X (Fin.last n) = ⊤) :
    ∃ (v : Fin (n + 1) → V) (ε : ℝ),
      (∀ i, v i ∈ X i ∧ ∀ H : A,
        (∃ x ∈ X i, α H x ≠ 0) → α H (v i) ≠ 0) ∧
      0 < ε ∧ ε < 1 ∧ ∀ H : A, ∃ d : Fin (n + 1),
        α H (v d) ≠ 0 ∧ (∀ i, i < d → α H (v i) = 0) ∧
        (∑ i ∈ (Finset.univ : Finset (Fin (n + 1))).erase d,
          ‖(ε : ℂ) ^ i.val * α H (v i)‖) < ‖(ε : ℂ) ^ d.val * α H (v d)‖ := by
  classical
  have hg (i : Fin (n + 1)) := generic_in_flat (X i) (fun H : A => (α H).toLinearMap)
  choose v hv hgeneric using hg
  obtain ⟨x⟩ := complement_nonempty V A hcodim
  have hnonzero (H : A) : α H x.val ≠ 0 := by
    intro hx
    apply x.property H
    rw [← hker H]
    exact LinearMap.mem_ker.mpr hx
  have hdetect (H : A) : ∃ i : Fin (n + 1), α H (v i) ≠ 0 := by
    refine ⟨Fin.last n, hgeneric (Fin.last n) H ⟨x.val, ?_, hnonzero H⟩⟩
    rw [hX]; trivial
  obtain ⟨ε, hε, hε1, hdom⟩ := dominating_radii A n (fun H i => α H (v i)) hdetect
  exact ⟨v, ε, fun i => ⟨hv i, hgeneric i⟩, hε, hε1, hdom⟩

theorem phases_faces {n : ℕ} (j : Fin n) (t : Fin n → ℝ) :
    phases (Function.update t j 0) = phases (Function.update t j 1) := by
  have htail : (fun l : Fin n => phase ((Function.update t j 0) l)) =
      (fun l : Fin n => phase ((Function.update t j 1) l)) := by
    funext l
    by_cases h : l = j
    · simpa only [h, Function.update_self] using phase_zero.trans phase_one.symm
    · rw [Function.update_of_ne h, Function.update_of_ne h]
  exact congrArg (fun f : Fin n → ℂ => (Fin.cases (motive := fun _ : Fin (n + 1) => ℂ) (1 : ℂ) f)) htail
theorem vectorTorus_faces {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V]
    (n : ℕ) (v : Fin (n + 1) → V) (r : Fin (n + 1) → ℂ)
    (j : Fin n) (t : Fin n → ℝ) :
    vectorTorus n v r (Function.update t j 0) =
      vectorTorus n v r (Function.update t j 1) := by
  exact congrArg (fun p : Fin (n + 1) → ℂ => ∑ i, (r i * p i) • v i) (phases_faces j t)

theorem complementTorus_faces {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V]
    (A : Set (Submodule ℂ V))
    (α : A → V →L[ℂ] ℂ) (hker : ∀ H, LinearMap.ker (α H).toLinearMap = H.val)
    (n : ℕ) (v : Fin (n + 1) → V) (r : Fin (n + 1) → ℂ)
    (dom : ∀ H : A, ∃ d : Fin (n + 1),
      (∑ i ∈ (Finset.univ : Finset (Fin (n + 1))).erase d,
        ‖r i * α H (v i)‖) < ‖r d * α H (v d)‖)
    (j : Fin n) (t : Fin n → ℝ) :
    complementTorus A α hker n v r dom (Function.update t j 0) =
      complementTorus A α hker n v r dom (Function.update t j 1) :=
  Subtype.ext (vectorTorus_faces n v r j t)

@[simp] theorem cubeSimplex_one (t : Delta 1) :
    cubeSimplex 1 (1 : Equiv.Perm (Fin 1)) t (0 : Fin 1) = t.weights (1 : Fin 2) := by
  simp [cubeSimplex, Fin.sum_univ_succ]

theorem torusChain_one {X : Type} [TopologicalSpace X]
    (T : ContinuousMap (Fin 1 → ℝ) X) :
    torusChain 1 T = Finsupp.single (T.comp (cubeSimplex 1 (1 : Equiv.Perm (Fin 1)))) 1 := by
  simp [torusChain, Finset.univ_unique, Equiv.Perm.default_eq]

theorem cube_cycle_one {X : Type} [TopologicalSpace X]
    (T : ContinuousMap (Fin 1 → ℝ) X)
    (hT : ∀ (j : Fin 1) (t : Fin 1 → ℝ),
      T (Function.update t j 0) = T (Function.update t j 1)) :
    boundary X 0 (torusChain 1 T) = 0 := by
  rw [torusChain_one]
  apply loop_cycle
  have h0 : cubeSimplex 1 (1 : Equiv.Perm (Fin 1))
      (Convexity.StdSimplex.single (0 : Fin 2)) = Function.update (fun _ => 0) (0 : Fin 1) 0 := by
    ext j
    fin_cases j
    simp
  have h1 : cubeSimplex 1 (1 : Equiv.Perm (Fin 1))
      (Convexity.StdSimplex.single (1 : Fin 2)) = Function.update (fun _ => 0) (0 : Fin 1) 1 := by
    ext j
    fin_cases j
    simp
  simpa only [ContinuousMap.comp_apply, h0, h1] using (hT 0 (fun _ => 0)).symm

end MeridianChains
