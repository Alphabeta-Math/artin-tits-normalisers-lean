import Mathlib
import ArtinDeligne
import Proofs.UniversalBrinkHowlettCover
import Proofs.AtomicMatsumoto
import Proofs.StandardGeodesicCorrespondence
set_option maxHeartbeats 2000000
set_option maxRecDepth 4096

/- Candidate interfaces only: these definitions elaborate propositions and do not
assert them, supply axioms, or prove the parent endpoint. Both statements use
all and only the accepted parent hypotheses, without changing its endpoint. -/
def LogarithmicSingularDegreeSpanningStatement : Prop :=
(V : Type) → [NormedAddCommGroup V] → [NormedSpace Complex V] →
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
  ∀ n : Nat, LinearMap.range (cl n) =
    Submodule.span Complex {b : B | ∃ hs : List A,
      hs.length = n ∧ b = (hs.map lambda).prod}

def LogarithmicSingularDependentRelationsStatement : Prop :=
(V : Type) → [NormedAddCommGroup V] → [NormedSpace Complex V] →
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
  ∀ hs : List A, dependent hs →
    (∑ i : Fin hs.length, ((-1 : Complex) ^ i.val) •
      ((hs.eraseIdx i.val).map lambda).prod) = 0
