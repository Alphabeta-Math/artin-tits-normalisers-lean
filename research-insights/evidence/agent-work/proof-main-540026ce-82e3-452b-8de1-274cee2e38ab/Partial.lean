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
