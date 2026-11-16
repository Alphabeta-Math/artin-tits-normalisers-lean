import Mathlib
import ArtinDeligne
import Proofs.UniversalBrinkHowlettCover
import Proofs.AtomicMatsumoto
import Proofs.StandardGeodesicCorrespondence

set_option maxHeartbeats 2000000

theorem logarithmic_auxiliary_blocks :
let Δ := fun n : Nat => Convexity.StdSimplex Real (Fin (n + 1));
let simplex := fun (X : Type) [TopologicalSpace X] (n : Nat) => ContinuousMap (Δ n) X;
let C := fun (X : Type) [TopologicalSpace X] (n : Nat) => simplex X n → Complex;
let face : (n : Nat) → Fin (n + 2) → ContinuousMap (Δ n) (Δ (n + 1)) :=
  fun n i => ⟨Convexity.StdSimplex.map i.succAbove,
    Convexity.StdSimplex.continuous_map Real i.succAbove⟩;
let d : (X : Type) → [TopologicalSpace X] → (n : Nat) → C X n →ₗ[Complex] C X (n + 1) := fun X _ n =>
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
let Z := fun (X : Type) [TopologicalSpace X] (n : Nat) => LinearMap.ker (d X n);
let boundaries : (X : Type) → [TopologicalSpace X] → (n : Nat) → Submodule Complex (Z X n) := fun X _ n =>
  match n with
  | 0 => ⊥
  | k + 1 => Submodule.comap (Z X (k + 1)).subtype (LinearMap.range (d X k));
let front : (p q : Nat) → ContinuousMap (Δ p) (Δ (p + q)) := fun p q =>
  ⟨Convexity.StdSimplex.map (fun i : Fin (p + 1) => (⟨i.val, by omega⟩ : Fin (p + q + 1))),
   Convexity.StdSimplex.continuous_map Real _⟩;
let back : (p q : Nat) → ContinuousMap (Δ q) (Δ (p + q)) := fun p q =>
  ⟨Convexity.StdSimplex.map (fun i : Fin (q + 1) => (⟨p + i.val, by omega⟩ : Fin (p + q + 1))),
   Convexity.StdSimplex.continuous_map Real _⟩;
let cup := fun (X : Type) [TopologicalSpace X] (p q : Nat) (c : C X p) (b : C X q) (σ : simplex X (p + q)) =>
  c (ContinuousMap.comp σ (front p q)) * b (ContinuousMap.comp σ (back p q));
let increments := fun (X : Type) [TopologicalSpace X]
  (f : ContinuousMap X Complex) (ω : Z X 1) =>
  ∀ σ : simplex X 1,
    (∃ L : ContinuousMap (Δ 1) Complex,
      ∀ t : Δ 1, Complex.exp (L t) = f (σ t)) ∧
    ∀ L : ContinuousMap (Δ 1) Complex,
      (∀ t : Δ 1, Complex.exp (L t) = f (σ t)) →
      ω.val σ =
        (L (Convexity.StdSimplex.single (1 : Fin 2)) -
         L (Convexity.StdSimplex.single (0 : Fin 2))) /
        (2 * (Real.pi : Complex) * Complex.I);
let endpoint := fun (X : Type) [TopologicalSpace X] (f : ContinuousMap X Complex) =>
  (∃! ω : Z X 1, increments X f ω) ∧
  (∀ (Y : Type) [TopologicalSpace Y] (k : ContinuousMap Y X)
     (ω : Z X 1) (η : Z Y 1),
    increments X f ω → increments Y (ContinuousMap.comp f k) η →
    ∀ σ : simplex Y 1, η.val σ = ω.val (ContinuousMap.comp k σ)) ∧
  (∀ (a : Complex), a ≠ 0 →
    let af : ContinuousMap X Complex :=
      ⟨fun x => a * f x, Continuous.mul continuous_const f.continuous⟩;
    ∀ (ω η : Z X 1), increments X f ω → increments X af η → η = ω);
(∀ (X : Type) [TopologicalSpace X] (f : ContinuousMap X Complex)
  (Y : Type) [TopologicalSpace Y] (k : ContinuousMap Y X)
  (ω : Z X 1) (η : Z Y 1),
  increments X f ω → increments Y (ContinuousMap.comp f k) η →
  ∀ σ : simplex Y 1, η.val σ = ω.val (ContinuousMap.comp k σ)) ∧
(∀ (X : Type) [TopologicalSpace X] (f : ContinuousMap X Complex)
  (a : Complex), a ≠ 0 →
  let af : ContinuousMap X Complex :=
    ⟨fun x => a * f x, Continuous.mul continuous_const f.continuous⟩;
  ∀ (ω η : Z X 1), increments X f ω → increments X af η → η = ω) ∧
((∀ (X : Type) [TopologicalSpace X] (f : ContinuousMap X Complex),
  (∀ x : X, f x ≠ 0) → endpoint X f) →
(∀ (V : Type) [NormedAddCommGroup V] [NormedSpace Complex V]
   [FiniteDimensional Complex V]
   (A : Set (Submodule Complex V)) [Finite A],
   (∀ H : A, Module.finrank Complex (V ⧸ H.val) = 1) →
   ∀ (α : A → V →L[Complex] Complex),
   (∀ H : A, LinearMap.ker (α H).toLinearMap = H.val) →
   let M := {z : V // ∀ H : A, z ∉ H.val};
   ∀ H : A,
     let fH : ContinuousMap M Complex :=
       ⟨fun z => α H z.val,
        Continuous.comp (α H).continuous continuous_subtype_val⟩;
     endpoint M fH)) := by
  dsimp only
  refine ⟨?_, ?_, ?_⟩
  · -- Research insight 01, numbered argument 2: naturality of logarithmic generators.
    intro X _ f Y _ k ω η hω hη σ
    obtain ⟨L, hL⟩ := (hω (k.comp σ)).1
    rw [(hη σ).2 L (by simpa only [ContinuousMap.comp_apply] using hL),
      (hω (k.comp σ)).2 L hL]
  · -- Research insight 01, numbered argument 2: invariance under nonzero rescaling.
    intro X _ f a ha ω η hω hη
    have hpoint : ∀ σ, η.val σ = ω.val σ := by
      intro σ
      obtain ⟨L, hL⟩ := (hω σ).1
      let L' : ContinuousMap (Convexity.StdSimplex Real (Fin (1 + 1))) Complex :=
        ⟨fun t => Complex.log a + L t, continuous_const.add L.continuous⟩
      have hL' : ∀ t, Complex.exp (L' t) = a * f (σ t) := by
        intro t
        change Complex.exp (Complex.log a + L t) = a * f (σ t)
        rw [Complex.exp_add, Complex.exp_log ha, hL t]
      rw [(hη σ).2 L' hL', (hω σ).2 L hL]
      change ((Complex.log a + L _) - (Complex.log a + L _)) / _ = _
      congr 1
      ring
    apply Subtype.ext
    funext σ
    exact hpoint σ
  · -- Research insight 01, numbered argument 2: apply the general result to α_H|M.
    intro generalEndpoint V _ _ _ A _ _ α hker H
    apply generalEndpoint
    intro z hz
    apply z.property H
    rw [← hker H]
    exact LinearMap.mem_ker.mpr hz

#print axioms logarithmic_auxiliary_blocks
