import Mathlib
import ArtinDeligne
import Proofs.UniversalBrinkHowlettCover
import Proofs.AtomicMatsumoto
import Proofs.StandardGeodesicCorrespondence
import ResearchProofs.SingularComplexCupAlgebra
import ResearchProofs.NormalizedLogarithmicSingularCocycles

set_option maxHeartbeats 2000000

/- DRIVER BLOCKER: no completed proof expression is available.

The proof field is null intentionally. Do not replace null with an empty Lean
expression: the previous driver compiled that absence as (), producing the
unrelated Unit-versus-target diagnostic in context.feedback. This response must
be handled as an interface-blocker report, not submitted as a theorem proof.

The accepted endpoint is preserved verbatim in
/tmp/lean-agent-9BiHFv/PreservedAcceptedEndpoint.lean.
Command (from the configured research-insights project):
  lake env lean --trust=0 /tmp/lean-agent-9BiHFv/PreservedAcceptedEndpoint.lean
Exit code: 0. This checks elaboration only; it proves no target theorem.

The retained integration requires an NBC index conversion at Integration.lean:23,33.
Read-only source directory:
/home/lazyinspirit/Projects/artin-tits-normalisers-lean/research-insights/evidence/agent-work/proof-helper-1-cb68d983-867f-4b4c-a92f-f3e5b62cf5f4/retained/
The required conversion is reproduced without altering instances or endpoints:
  lake env lean --trust=0 /tmp/lean-agent-9BiHFv/IndexDiagnostic.lean
Exit code: 1. Exact error:
/tmp/lean-agent-9BiHFv/IndexDiagnostic.lean:118:2: error: Type mismatch
  b
has type
  writtenNBC V A n
but is expected to have type
  helperNBC V A n

writtenNBC uses List.Pairwise (fun H K : A => H < K).
helperNBC uses List.Pairwise (fun H K : A => @LT.lt A ord.toLT H K).
The separate InheritedRelation.lean check exits 0 and proves by rfl that
the written relation elaborates to fun H K : A => H.val < K.val.
No definitional conversion between these interfaces is available in the tested
integration. No propositional compatibility bridge is supplied or assumed.
The driver must resolve this interface obstruction before the retained proof
can be assembled. The accepted endpoint and instance priorities are unchanged.
This is a concrete compilation report, not a translation review.

Alphabeta Math: Research insight 01, Numbered argument 2,
D-os-definition and D-os-comparison:
https://alphabetamath.cc/research-portal/artin-tits-normalisers-2509-21915/open-questions-and-potential-solutions
Step 2 inspires the retained NBC construction. Necessary departure: assembly
stops at the reproduced interface obstruction; no comparison is assumed.
No literature defect is asserted. No external proof is used in these checks;
retained mathematical helper compilation claims are not refreshed.
Full fresh results: /tmp/lean-agent-9BiHFv/verification.json.
-/

theorem ArrangementNBCSingularIndependence : ((V : Type) → [NormedAddCommGroup V] → [NormedSpace Complex V] →
[FiniteDimensional Complex V] →
(A : Set (Submodule Complex V)) → [Finite A] → [LinearOrder A] →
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
      change (Finset.sum Finset.univ (fun i : Fin (n + 2) => (-1 : Complex) ^ i.val * (c (σ.comp (face n i)) + b (σ.comp (face n i))))) = _
      simp only [mul_add, Finset.sum_add_distrib]
      rfl
    map_smul' := by
      intro a c
      funext σ
      change (Finset.sum Finset.univ (fun i : Fin (n + 2) => (-1 : Complex) ^ i.val * (a * c (σ.comp (face n i))))) = a * _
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
let I : TwoSidedIdeal E := TwoSidedIdeal.span
  {x : E | ∃ hs : List A, dependent hs ∧ boundary hs = x};
let rel : E → E → Prop := fun x y => x - y ∈ I;
let OS := RingQuot rel;
let π : E →ₐ[Complex] OS := RingQuot.mkAlgHom Complex rel;
let OSdegree : Nat → Submodule Complex OS := fun n =>
  Submodule.map π.toLinearMap (ExteriorAlgebra.exteriorPower Complex n F);
let dependentSet : Finset A → Prop := fun c =>
  Module.finrank Complex
    (V ⧸ (iInf (fun H : A => iInf (fun _ : H ∈ c => H.val)))) < Finset.card c;
let circuit : Finset A → Prop := fun c =>
  dependentSet c ∧ ∀ t : Finset A, t ⊂ c → ¬ dependentSet t;
let NBC : Nat → Type := fun n =>
  {hs : List A // List.length hs = n ∧
    List.Pairwise (fun H K : A => H < K) hs ∧
    ∀ (c : Finset A) (hc : Finset.Nonempty c), circuit c →
      ¬ (Finset.erase c (Finset.min' c hc) ⊆ List.toFinset hs)};
(∀ n : Nat,
  Submodule.span Complex
    (Set.range (fun b : NBC n => π (List.prod (List.map e b.val)))) = OSdegree n) ∧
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
    ∀ n : Nat,
      LinearIndependent Complex
        (fun b : NBC n => List.prod
          (List.map (fun H : A => cl 1 (ω H)) b.val))) :=
(null)
