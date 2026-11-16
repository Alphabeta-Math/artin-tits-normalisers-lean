import Mathlib
import ArtinDeligne
import Proofs.UniversalBrinkHowlettCover
import Proofs.AtomicMatsumoto
import Proofs.StandardGeodesicCorrespondence
set_option maxHeartbeats 2000000
set_option maxRecDepth 4096
theorem exterior_lift_partial : (V : Type) → [NormedAddCommGroup V] → [NormedSpace Complex V] →
[FiniteDimensional Complex V] →
(A : Set (Submodule Complex V)) → [Finite A] →
(∀ H : A, Module.finrank Complex (V ⧸ H.val) = 1) →
(α : A → V →L[Complex] Complex) →
(∀ H : A, LinearMap.ker (α H).toLinearMap = H.val) →
let M := {z : V // ∀ H : A, z ∉ H.val};
let Δ := fun n : Nat => Convexity.StdSimplex Real (Fin (n + 1));
let simplex := fun n : Nat => ContinuousMap (Δ n) M;
let C := fun n : Nat => simplex n → Complex;
let face : (n : Nat) → Fin (n + 2) → ContinuousMap (Δ n) (Δ (n + 1)) :=
  fun n i => ⟨Convexity.StdSimplex.map i.succAbove,
    Convexity.StdSimplex.continuous_map Real i.succAbove⟩;
let d : (n : Nat) → C n →ₗ[Complex] C (n + 1) := fun n =>
  { toFun := fun c σ => Finset.sum Finset.univ
      (fun i : Fin (n + 2) => (-1 : Complex) ^ i.val * c (ContinuousMap.comp σ (face n i)))
    map_add' := by
      intro c b
      funext σ
      change (Finset.sum Finset.univ (fun i : Fin (n + 2) => (-1 : Complex) ^ i.val * (c (ContinuousMap.comp σ (face n i)) + b (ContinuousMap.comp σ (face n i))))) = _
      simp only [mul_add, Finset.sum_add_distrib]
      rfl
    map_smul' := by
      intro a c
      funext σ
      change (Finset.sum Finset.univ (fun i : Fin (n + 2) => (-1 : Complex) ^ i.val * (a * c (ContinuousMap.comp σ (face n i))))) = a * _
      simp only [Finset.mul_sum, mul_left_comm] };
let Z : (n : Nat) → Submodule Complex (C n) := fun n => LinearMap.ker (d n);
let boundaries : (n : Nat) → Submodule Complex (Z n) := fun n =>
  match n with
  | 0 => ⊥
  | k + 1 => Submodule.comap (Z (k + 1)).subtype (LinearMap.range (d k));
let front : (p q : Nat) → ContinuousMap (Δ p) (Δ (p + q)) := fun p q =>
  ⟨Convexity.StdSimplex.map (fun i : Fin (p + 1) => (⟨i.val, by omega⟩ : Fin (p + q + 1))),
   Convexity.StdSimplex.continuous_map Real _⟩;
let back : (p q : Nat) → ContinuousMap (Δ q) (Δ (p + q)) := fun p q =>
  ⟨Convexity.StdSimplex.map (fun i : Fin (q + 1) => (⟨p + i.val, by omega⟩ : Fin (p + q + 1))),
   Convexity.StdSimplex.continuous_map Real _⟩;
let cup := fun (p q : Nat) (c : C p) (b : C q) (σ : simplex (p + q)) =>
  c (ContinuousMap.comp σ (front p q)) * b (ContinuousMap.comp σ (back p q));
let F := A →₀ Complex;
let E := ExteriorAlgebra Complex F;
let e : A → E := fun H => ExteriorAlgebra.ι Complex (Finsupp.single H (1 : Complex));
let boundary : List A → E := fun hs =>
  Finset.sum (Finset.univ : Finset (Fin hs.length)) (fun i =>
    ((-1 : Complex) ^ i.val) • List.prod (List.map e (List.eraseIdx hs i.val)));
let dependent : List A → Prop := fun hs =>
  Module.finrank Complex (V ⧸ (iInf (fun i : Fin hs.length => (List.get hs i).val))) < hs.length;
∀ (B : Type) [Ring B] [Algebra Complex B]
  (cl : (n : Nat) → Z n →ₗ[Complex] B),
  (∀ n : Nat, LinearMap.ker (cl n) = boundaries n) →
  DirectSum.IsInternal (fun n : Nat => LinearMap.range (cl n)) →
  (∃ u : Z 0, (∀ σ : simplex 0, u.val σ = 1) ∧ cl 0 u = 1) →
  (∀ (p q : Nat) (c : Z p) (b : Z q),
    ∃ r : Z (p + q), r.val = cup p q c.val b.val ∧
      cl (p + q) r = cl p c * cl q b) →
  Nonempty (GradedAlgebra (fun n : Nat => LinearMap.range (cl n))) →
  ∀ ω : A → Z 1,
  (∀ (H : A) (σ : simplex 1),
    (∃ L : ContinuousMap (Δ 1) Complex,
      ∀ t : Δ 1, Complex.exp (L t) = α H (σ t).val) ∧
    ∀ L : ContinuousMap (Δ 1) Complex,
      (∀ t : Δ 1, Complex.exp (L t) = α H (σ t).val) →
      (ω H).val σ =
        (L (Convexity.StdSimplex.single (1 : Fin 2)) -
         L (Convexity.StdSimplex.single (0 : Fin 2))) /
        (2 * (Real.pi : Complex) * Complex.I)) →
  let lambda : A → B := fun H => cl 1 (ω H);
  ∃ q : E →ₐ[Complex] B, ∀ H : A, q (e H) = lambda H := by
  classical
  intro V _ _ _ A _ hcod α hkerα M Δ simplex C face d Z boundaries front back cup F E e boundary dependent B _ _ cl hker hinternal hone hcup hgraded ω hω lambda
  /- Alphabeta Math, Research insight 01, numbered argument 2,
  D-os-comparison:
  https://alphabetamath.cc/research-portal/artin-tits-normalisers-2509-21915/open-questions-and-potential-solutions
  This file proves only the exterior-lift construction, an intermediate lemma.
  It does not prove the accepted generation-and-relations endpoint.
  Necessary departure from the differential-form shorthand: the accepted
  endpoint uses all continuous singular simplices, so prove square-zero directly
  from the 1-cocycle equation. The primitive on an edge is -c(edge)^2/2.
  No graded-commutativity theorem, de Rham comparison, or arrangement-generation
  theorem is assumed in this intermediate construction. No source defect is
  asserted or correction applied.
  The subsequent lift uses ExteriorAlgebra.lift and lift_ι_apply, from
  https://github.com/leanprover-community/mathlib4/blob/65d730f7150f21fdfa32f3e73a3f549c1f96a0e9/Mathlib/LinearAlgebra/ExteriorAlgebra/Basic.lean
  Apache-2.0, copyright Adam Topaz; authors Zhangir Azerbayev, Adam Topaz,
  Eric Wieser. Usage: universal algebra map for the proved square-zero linear
  map on Finsupp generators; no external arrangement-cohomology proof used. -/
  have hsq : ∀ c : Z 1, cl 1 c * cl 1 c = 0 := by
    intro c
    obtain ⟨r, hr, hcl⟩ := hcup 1 1 c c
    have hbound : r ∈ boundaries 2 := by
      change r.val ∈ LinearMap.range (d 1)
      refine ⟨fun σ => -(c.val σ * c.val σ) / 2, ?_⟩
      funext σ
      have hc := congrFun c.property σ
      change (d 1 c.val) σ = 0 at hc
      change (∑ i : Fin 3, (-1 : Complex) ^ i.val * c.val (σ.comp (face 1 i))) = 0 at hc
      change (∑ i : Fin 3, (-1 : Complex) ^ i.val * (-(c.val (σ.comp (face 1 i)) * c.val (σ.comp (face 1 i))) / 2)) = _
      simp only [Fin.sum_univ_three] at hc ⊢
      norm_num at hc ⊢
      rw [hr]
      change _ = c.val (σ.comp (front 1 1)) * c.val (σ.comp (back 1 1))
      have hf : face 1 (0 : Fin 3) = back 1 1 := by
        apply ContinuousMap.ext
        intro t
        change Convexity.StdSimplex.map _ t = Convexity.StdSimplex.map _ t
        congr 1
        funext i
        fin_cases i <;> rfl
      have hb : face 1 (2 : Fin 3) = front 1 1 := by
        apply ContinuousMap.ext
        intro t
        change Convexity.StdSimplex.map _ t = Convexity.StdSimplex.map _ t
        congr 1
        funext i
        fin_cases i <;> rfl
      simp only [hf, hb] at hc ⊢
      have he : c.val (σ.comp (face 1 (1 : Fin 3))) =
          c.val (σ.comp (front 1 1)) + c.val (σ.comp (back 1 1)) := by
        linear_combination -hc
      rw [he]
      ring
    have hz : cl 2 r = 0 := by
      rw [← LinearMap.mem_ker, hker]
      exact hbound
    exact hcl.symm.trans hz
  let fZ : F →ₗ[Complex] Z 1 := Finsupp.linearCombination Complex ω
  let f : F →ₗ[Complex] B := (cl 1).comp fZ
  let q : E →ₐ[Complex] B := ExteriorAlgebra.lift Complex ⟨f, fun x => hsq (fZ x)⟩
  refine ⟨q, ?_⟩
  intro H
  change ExteriorAlgebra.lift Complex ⟨f, _⟩ (ExteriorAlgebra.ι Complex (Finsupp.single H 1)) = _
  rw [ExteriorAlgebra.lift_ι_apply]
  change cl 1 (Finsupp.linearCombination Complex ω (Finsupp.single H 1)) = cl 1 (ω H)
  congr 1
  exact (Finsupp.linearCombination_single _ _ _).trans (one_smul Complex _)

#print axioms exterior_lift_partial

/- Alphabeta Math, Research insight 01, numbered argument 2, D-os-comparison:
https://alphabetamath.cc/research-portal/artin-tits-normalisers-2509-21915/open-questions-and-potential-solutions
This is conditional algebraic assembly only. Logarithmic generation and relation
vanishing are explicit hypotheses; neither is asserted proved here.
Departure from differential-form shorthand: degrees are submodules of a possibly
noncommutative algebra and every product retains the original list order.
Meaningful supporting facts: exteriorPower is the power of the iota range;
Submodule.map_mul and map_one transport these powers, and
DirectSum.IsInternal.submodule_iSup_eq_top makes the homogeneous ranges span.
Sources at revision 65d730f7150f21fdfa32f3e73a3f549c1f96a0e9:
https://github.com/leanprover-community/mathlib4/blob/65d730f7150f21fdfa32f3e73a3f549c1f96a0e9/Mathlib/Algebra/Algebra/Operations.lean
https://github.com/leanprover-community/mathlib4/blob/65d730f7150f21fdfa32f3e73a3f549c1f96a0e9/Mathlib/Algebra/DirectSum/Module.lean
Both Apache-2.0, author Kenny Lau, copyright 2019 and 2018 respectively.
No source proof text was copied; the assembly below applies these library laws.
No literature defect or correction is used. -/
theorem assemble_given_logarithmic_inputs
    (A : Type) (B : Type) [Ring B] [Algebra ℂ B]
    (G : ℕ → Submodule ℂ B) (lambda : A → B)
    (hunit : (1 : B) ∈ G 0)
    (hmul : ∀ p q x, x ∈ G p → ∀ y, y ∈ G q → x * y ∈ G (p + q))
    (hlambda : ∀ a, lambda a ∈ G 1)
    (hi : DirectSum.IsInternal G)
    (q : ExteriorAlgebra ℂ (A →₀ ℂ) →ₐ[ℂ] B)
    (hq : ∀ a, q (ExteriorAlgebra.ι ℂ (Finsupp.single a 1)) = lambda a)
    (hgen : ∀ n, G n = Submodule.span ℂ {b | ∃ hs : List A,
      hs.length = n ∧ b = (hs.map lambda).prod})
    (dep : List A → Prop)
    (hrel : ∀ hs : List A, dep hs →
      (∑ i : Fin hs.length, ((-1 : ℂ)^i.val) • ((hs.eraseIdx i.val).map lambda).prod) = 0) :
    Function.Surjective q ∧
      (∀ n, Submodule.map q.toLinearMap (ExteriorAlgebra.exteriorPower ℂ n (A →₀ ℂ)) = G n) ∧
      ∀ hs : List A, dep hs →
        q (∑ i : Fin hs.length, ((-1 : ℂ)^i.val) •
          ((hs.eraseIdx i.val).map (fun a => ExteriorAlgebra.ι ℂ (Finsupp.single a 1))).prod) = 0 := by
  classical
  let P := LinearMap.range (ExteriorAlgebra.ι ℂ : (A →₀ ℂ) →ₗ[ℂ] _)
  have hdegree1 : Submodule.map q.toLinearMap P ≤ G 1 := by
    rintro b ⟨_, ⟨v, rfl⟩, rfl⟩
    have hv : ∀ v : A →₀ ℂ, q (ExteriorAlgebra.ι ℂ v) ∈ G 1 := by
      intro v
      induction v using Finsupp.induction_linear with
      | zero => simp
      | add f g hf hg => simpa only [map_add] using (G 1).add_mem hf hg
      | single a c =>
        have hc := (G 1).smul_mem c (hlambda a)
        simpa only [← hq a, ← map_smul, Finsupp.smul_single, smul_eq_mul, mul_one] using hc
    exact hv v
  have hupper : ∀ n, Submodule.map q.toLinearMap (P ^ n) ≤ G n := by
    intro n
    induction n with
    | zero => simpa only [pow_zero, Submodule.map_one] using (Submodule.one_le.mpr hunit)
    | succ n ih =>
      rw [pow_succ, Submodule.map_mul]
      exact Submodule.mul_le.mpr (fun x hx y hy => hmul n 1 x (ih hx) y (hdegree1 hy))
  have hwords : ∀ hs : List A,
      ((hs.map (fun a => ExteriorAlgebra.ι ℂ (Finsupp.single a 1))).prod) ∈ P ^ hs.length := by
    intro hs
    induction hs with
    | nil => simpa only [List.map_nil, List.prod_nil, List.length_nil, pow_zero] using
        (Submodule.one_le.mp (le_refl (1 : Submodule ℂ (ExteriorAlgebra ℂ (A →₀ ℂ)))))
    | cons a hs ih =>
      simp only [List.map_cons, List.prod_cons, List.length_cons]
      rw [pow_succ']
      exact Submodule.mul_mem_mul ⟨Finsupp.single a 1, rfl⟩ ih
  have hmapword (hs : List A) :
      q ((hs.map (fun a => ExteriorAlgebra.ι ℂ (Finsupp.single a 1))).prod) = (hs.map lambda).prod := by
    rw [map_list_prod, List.map_map]
    congr 1
    exact List.map_congr_left (fun a _ => hq a)
  have hdegrees : ∀ n,
      Submodule.map q.toLinearMap (ExteriorAlgebra.exteriorPower ℂ n (A →₀ ℂ)) = G n := by
    intro n
    apply le_antisymm (hupper n)
    rw [hgen n]
    apply Submodule.span_le.mpr
    rintro b ⟨hs, hlen, rfl⟩
    refine Submodule.mem_map.mpr ⟨_, ?_, hmapword hs⟩
    simpa only [hlen] using hwords hs
  have hsurj : Function.Surjective q := by
    have ht : LinearMap.range q.toLinearMap = ⊤ := by
      apply top_unique
      rw [← hi.submodule_iSup_eq_top]
      apply iSup_le
      intro n
      rw [← hdegrees n]
      rintro b ⟨v, hv, rfl⟩
      exact ⟨v, rfl⟩
    exact LinearMap.range_eq_top.mp ht
  refine ⟨hsurj, hdegrees, ?_⟩
  intro hs hdep
  simpa only [map_sum, map_smul, hmapword] using hrel hs hdep

#print axioms assemble_given_logarithmic_inputs

theorem conditional_full_endpoint : (V : Type) → [NormedAddCommGroup V] → [NormedSpace Complex V] →
[FiniteDimensional Complex V] →
(A : Set (Submodule Complex V)) → [Finite A] →
(∀ H : A, Module.finrank Complex (V ⧸ H.val) = 1) →
(α : A → V →L[Complex] Complex) →
(∀ H : A, LinearMap.ker (α H).toLinearMap = H.val) →
let M := {z : V // ∀ H : A, z ∉ H.val};
let Δ := fun n : Nat => Convexity.StdSimplex Real (Fin (n + 1));
let simplex := fun n : Nat => ContinuousMap (Δ n) M;
let C := fun n : Nat => simplex n → Complex;
let face : (n : Nat) → Fin (n + 2) → ContinuousMap (Δ n) (Δ (n + 1)) :=
  fun n i => ⟨Convexity.StdSimplex.map i.succAbove,
    Convexity.StdSimplex.continuous_map Real i.succAbove⟩;
let d : (n : Nat) → C n →ₗ[Complex] C (n + 1) := fun n =>
  { toFun := fun c σ => Finset.sum Finset.univ
      (fun i : Fin (n + 2) => (-1 : Complex) ^ i.val * c (ContinuousMap.comp σ (face n i)))
    map_add' := by
      intro c b
      funext σ
      change (Finset.sum Finset.univ (fun i : Fin (n + 2) => (-1 : Complex) ^ i.val * (c (ContinuousMap.comp σ (face n i)) + b (ContinuousMap.comp σ (face n i))))) = _
      simp only [mul_add, Finset.sum_add_distrib]
      rfl
    map_smul' := by
      intro a c
      funext σ
      change (Finset.sum Finset.univ (fun i : Fin (n + 2) => (-1 : Complex) ^ i.val * (a * c (ContinuousMap.comp σ (face n i))))) = a * _
      simp only [Finset.mul_sum, mul_left_comm] };
let Z : (n : Nat) → Submodule Complex (C n) := fun n => LinearMap.ker (d n);
let boundaries : (n : Nat) → Submodule Complex (Z n) := fun n =>
  match n with
  | 0 => ⊥
  | k + 1 => Submodule.comap (Z (k + 1)).subtype (LinearMap.range (d k));
let front : (p q : Nat) → ContinuousMap (Δ p) (Δ (p + q)) := fun p q =>
  ⟨Convexity.StdSimplex.map (fun i : Fin (p + 1) => (⟨i.val, by omega⟩ : Fin (p + q + 1))),
   Convexity.StdSimplex.continuous_map Real _⟩;
let back : (p q : Nat) → ContinuousMap (Δ q) (Δ (p + q)) := fun p q =>
  ⟨Convexity.StdSimplex.map (fun i : Fin (q + 1) => (⟨p + i.val, by omega⟩ : Fin (p + q + 1))),
   Convexity.StdSimplex.continuous_map Real _⟩;
let cup := fun (p q : Nat) (c : C p) (b : C q) (σ : simplex (p + q)) =>
  c (ContinuousMap.comp σ (front p q)) * b (ContinuousMap.comp σ (back p q));
let F := A →₀ Complex;
let E := ExteriorAlgebra Complex F;
let e : A → E := fun H => ExteriorAlgebra.ι Complex (Finsupp.single H (1 : Complex));
let boundary : List A → E := fun hs =>
  Finset.sum (Finset.univ : Finset (Fin hs.length)) (fun i =>
    ((-1 : Complex) ^ i.val) • List.prod (List.map e (List.eraseIdx hs i.val)));
let dependent : List A → Prop := fun hs =>
  Module.finrank Complex (V ⧸ (iInf (fun i : Fin hs.length => (List.get hs i).val))) < hs.length;
∀ (B : Type) [Ring B] [Algebra Complex B]
  (cl : (n : Nat) → Z n →ₗ[Complex] B),
  (∀ n : Nat, LinearMap.ker (cl n) = boundaries n) →
  DirectSum.IsInternal (fun n : Nat => LinearMap.range (cl n)) →
  (∃ u : Z 0, (∀ σ : simplex 0, u.val σ = 1) ∧ cl 0 u = 1) →
  (∀ (p q : Nat) (c : Z p) (b : Z q),
    ∃ r : Z (p + q), r.val = cup p q c.val b.val ∧
      cl (p + q) r = cl p c * cl q b) →
  Nonempty (GradedAlgebra (fun n : Nat => LinearMap.range (cl n))) →
  ∀ ω : A → Z 1,
  (∀ (H : A) (σ : simplex 1),
    (∃ L : ContinuousMap (Δ 1) Complex,
      ∀ t : Δ 1, Complex.exp (L t) = α H (σ t).val) ∧
    ∀ L : ContinuousMap (Δ 1) Complex,
      (∀ t : Δ 1, Complex.exp (L t) = α H (σ t).val) →
      (ω H).val σ =
        (L (Convexity.StdSimplex.single (1 : Fin 2)) -
         L (Convexity.StdSimplex.single (0 : Fin 2))) /
        (2 * (Real.pi : Complex) * Complex.I)) →
  let lambda : A → B := fun H => cl 1 (ω H);
  (∀ n : Nat, LinearMap.range (cl n) =
    Submodule.span Complex {b : B | ∃ hs : List A,
      hs.length = n ∧ b = (hs.map lambda).prod}) →
  (∀ hs : List A, dependent hs →
    (∑ i : Fin hs.length, ((-1 : Complex) ^ i.val) •
      ((hs.eraseIdx i.val).map lambda).prod) = 0) →
  ∃ q : E →ₐ[Complex] B,
    Function.Surjective q ∧
    (∀ H : A, q (e H) = lambda H) ∧
    (∀ n : Nat,
      Submodule.map q.toLinearMap (ExteriorAlgebra.exteriorPower Complex n F) =
        LinearMap.range (cl n)) ∧
    ∀ hs : List A, dependent hs → q (boundary hs) = 0 := by
  classical
  intro V _ _ _ A _ hcod α hkerα M Δ simplex C face d Z boundaries front back cup F E e boundary dependent B _ _ cl hker hinternal hone hcup hgraded ω hω lambda hgen hrel
  obtain ⟨q, hq⟩ := exterior_lift_partial V A hcod α hkerα B cl hker hinternal hone hcup hgraded ω hω
  have hunit : (1 : B) ∈ LinearMap.range (cl 0) := by
    obtain ⟨u, _, hu⟩ := hone
    exact ⟨u, hu⟩
  have hmul : ∀ p q x, x ∈ LinearMap.range (cl p) →
      ∀ y, y ∈ LinearMap.range (cl q) → x * y ∈ LinearMap.range (cl (p + q)) := by
    rintro p q _ ⟨c, rfl⟩ _ ⟨b, rfl⟩
    obtain ⟨r, _, hr⟩ := hcup p q c b
    exact ⟨r, hr⟩
  have hlam : ∀ H : A, lambda H ∈ LinearMap.range (cl 1) :=
    fun H => ⟨ω H, rfl⟩
  obtain ⟨hsurj, hdegrees, hrels⟩ := assemble_given_logarithmic_inputs A B
    (fun n => LinearMap.range (cl n)) lambda hunit hmul hlam hinternal q hq hgen dependent hrel
  exact ⟨q, hsurj, hq, hdegrees, hrels⟩

#print axioms conditional_full_endpoint
