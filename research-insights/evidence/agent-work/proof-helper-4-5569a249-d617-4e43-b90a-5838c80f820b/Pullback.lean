import Mathlib
import ArtinDeligne
import Proofs.UniversalBrinkHowlettCover
import Proofs.AtomicMatsumoto
import Proofs.StandardGeodesicCorrespondence

set_option maxHeartbeats 2000000

theorem quotientPullbackCoordinates : (X : Type) → [TopologicalSpace X] →
let Δ := fun n : Nat => Convexity.StdSimplex Real (Fin (n + 1));
let simplex := fun n : Nat => ContinuousMap (Δ n) X;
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
(∃ u : Z 0, ∀ σ : simplex 0, u.val σ = 1) ∧
  ∀ (h : Homeomorph X X) (n : ℕ),
    ∃ e : ((Z n) ⧸ boundaries n) ≃ₗ[ℂ] ((Z n) ⧸ boundaries n),
      ∀ c : Z n, ∃ c' : Z n,
        (∀ σ : simplex n, c'.val σ =
          c.val (ContinuousMap.comp (⟨h, h.continuous⟩ : ContinuousMap X X) σ)) ∧
        e ((boundaries n).mkQ c) = (boundaries n).mkQ c' := by
  classical
  intro X _ Δ simplex C face d Z boundaries front back cup
  /- Alphabeta Research insight 01, numbered arguments 1 and 2,
  D-cohomology-basics. The report imports the singular cup construction.
  We expand its literal coordinates here; no finite CW assumption is needed. -/
  have one_cycle : ∃ u : Z 0, ∀ σ : simplex 0, u.val σ = 1 := by
    refine ⟨⟨fun _ => 1, ?_⟩, fun _ => rfl⟩
    change (fun σ => ∑ i : Fin 2, (-1 : ℂ) ^ i.val * (1 : ℂ)) = 0
    funext σ
    simp [Fin.sum_univ_two]
  let pull (f : ContinuousMap X X) (n : ℕ) : C n →ₗ[ℂ] C n :=
    { toFun := fun c σ => c (f.comp σ)
      map_add' := by intros; rfl
      map_smul' := by intros; rfl }
  have pull_d (f : ContinuousMap X X) (n : ℕ) (c : C n) :
      d n (pull f n c) = pull f (n+1) (d n c) := by
    ext σ
    simp only [pull, d, LinearMap.coe_mk, AddHom.coe_mk]
    rfl
  let pullZ (f : ContinuousMap X X) (n : ℕ) : Z n →ₗ[ℂ] Z n :=
    { toFun := fun c => ⟨pull f n c, by
        rw [LinearMap.mem_ker, pull_d]
        rw [show d n c.val = 0 from c.property, map_zero]⟩
      map_add' := by intros; apply Subtype.ext; rfl
      map_smul' := by intros; apply Subtype.ext; rfl }
  have pull_boundary (f : ContinuousMap X X) (n : ℕ) :
      boundaries n ≤ Submodule.comap (pullZ f n) (boundaries n) := by
    intro c hc
    cases n with
    | zero =>
      change c = 0 at hc
      rw [hc]
      exact (boundaries 0).zero_mem
    | succ k =>
      change c.val ∈ LinearMap.range (d k) at hc
      obtain ⟨b, hb⟩ := hc
      change pull f (k+1) c.val ∈ LinearMap.range (d k)
      exact ⟨pull f k b, by rw [pull_d, hb]⟩
  have pull_cup (f : ContinuousMap X X) (p q : ℕ) (c : C p) (b : C q) :
      pull f (p+q) (cup p q c b) =
        cup p q (pull f p c) (pull f q b) := by
    rfl
  let H := fun n => (Z n) ⧸ boundaries n
  let pullH (f : ContinuousMap X X) (n : ℕ) : H n →ₗ[ℂ] H n :=
    (boundaries n).mapQ (boundaries n) (pullZ f n) (pull_boundary f n)
  have pullZ_id (n : ℕ) (c : Z n) :
      pullZ (ContinuousMap.id X) n c = c := by rfl
  have pullZ_comp (f g : ContinuousMap X X) (n : ℕ) (c : Z n) :
      pullZ f n (pullZ g n c) = pullZ (g.comp f) n c := by rfl
  have pullZ_inverse (h : Homeomorph X X) (n : ℕ) (c : Z n) :
      pullZ (⟨h.symm, h.symm.continuous⟩ : ContinuousMap X X) n
        (pullZ (⟨h, h.continuous⟩ : ContinuousMap X X) n c) = c := by
    apply Subtype.ext
    funext σ
    change c.val ((⟨h, h.continuous⟩ : ContinuousMap X X).comp
      ((⟨h.symm, h.symm.continuous⟩ : ContinuousMap X X).comp σ)) = c.val σ
    apply congrArg c.val
    apply ContinuousMap.ext
    intro t
    exact h.apply_symm_apply (σ t)
  have pullH_inverse (h : Homeomorph X X) (n : ℕ) (x : H n) :
      pullH (⟨h.symm, h.symm.continuous⟩ : ContinuousMap X X) n
        (pullH (⟨h, h.continuous⟩ : ContinuousMap X X) n x) = x := by
    obtain ⟨c, rfl⟩ := (boundaries n).mkQ_surjective x
    change (boundaries n).mkQ
      (pullZ (⟨h.symm, h.symm.continuous⟩ : ContinuousMap X X) n
        (pullZ (⟨h, h.continuous⟩ : ContinuousMap X X) n c)) = _
    rw [pullZ_inverse]
  let pullHEquiv (h : Homeomorph X X) (n : ℕ) : H n ≃ₗ[ℂ] H n :=
    { pullH (⟨h, h.continuous⟩ : ContinuousMap X X) n with
      invFun := pullH (⟨h.symm, h.symm.continuous⟩ : ContinuousMap X X) n
      left_inv := pullH_inverse h n
      right_inv := pullH_inverse h.symm n }
  have pullHEquiv_class (h : Homeomorph X X) (n : ℕ) (c : Z n) :
      pullHEquiv h n ((boundaries n).mkQ c) =
        (boundaries n).mkQ (pullZ (⟨h, h.continuous⟩ : ContinuousMap X X) n c) := by
    rfl
  refine ⟨one_cycle, ?_⟩
  intro h n
  refine ⟨pullHEquiv h n, ?_⟩
  intro c
  exact ⟨pullZ (⟨h, h.continuous⟩ : ContinuousMap X X) n c,
    fun _ => rfl, pullHEquiv_class h n c⟩

#print axioms quotientPullbackCoordinates
