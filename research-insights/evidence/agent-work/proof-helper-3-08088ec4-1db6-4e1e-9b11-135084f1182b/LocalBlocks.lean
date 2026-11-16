import Mathlib
import ArtinDeligne
import Proofs.UniversalBrinkHowlettCover
import Proofs.AtomicMatsumoto
import Proofs.StandardGeodesicCorrespondence
set_option maxHeartbeats 800000
theorem localBlocks : let Δ := fun n : Nat => Convexity.StdSimplex Real (Fin (n + 1));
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
∀ (hlog : ∀ (n : Nat) (g : ContinuousMap (Δ n) Complex),
  (∀ t, g t ≠ 0) →
  ∃ L : ContinuousMap (Δ n) Complex, ∀ t, Complex.exp (L t) = g t)
(hind : ∀ (L K : ContinuousMap (Δ 1) Complex),
  (∀ t, Complex.exp (L t) = Complex.exp (K t)) →
  L (Convexity.StdSimplex.single (1 : Fin 2)) -
    L (Convexity.StdSimplex.single (0 : Fin 2)) =
  K (Convexity.StdSimplex.single (1 : Fin 2)) -
    K (Convexity.StdSimplex.single (0 : Fin 2))),
∀ (X : Type) [TopologicalSpace X] (f : ContinuousMap X Complex),
  (∀ x, f x ≠ 0) → ∃! ω : Z X 1, increments X f ω := by
  classical
  intro Δ simplex C face d Z boundaries front back cup increments hlog hind
  -- Source: https://alphabetamath.cc/research-portal/artin-tits-normalisers-2509-21915/open-questions-and-potential-solutions
  -- Research insight 01, numbered argument 2 (normalized logarithmic classes).
  -- These are continuous logarithm increments on singular simplices. Restricting
  -- one triangle lift to its faces needs no differentiability of the simplex.
  have cocycle (X : Type) [TopologicalSpace X] (f : ContinuousMap X Complex)
      (hf : ∀ x, f x ≠ 0) : ∃! ω : Z X 1, increments X f ω := by
    have hl (σ : simplex X 1) := hlog 1 (f.comp σ) (fun t => hf (σ t))
    choose L hL using hl
    let c : C X 1 := fun σ =>
      (L σ (Convexity.StdSimplex.single (1 : Fin 2)) -
       L σ (Convexity.StdSimplex.single (0 : Fin 2))) /
        (2 * (Real.pi : Complex) * Complex.I)
    -- Research insight 01, numbered argument 2: hind makes the increment
    -- independent of the chosen continuous logarithm lift.
    have eval (σ : simplex X 1) (K : ContinuousMap (Δ 1) Complex)
        (hK : ∀ t, Complex.exp (K t) = f (σ t)) :
        c σ = (K (Convexity.StdSimplex.single (1 : Fin 2)) -
          K (Convexity.StdSimplex.single (0 : Fin 2))) /
            (2 * (Real.pi : Complex) * Complex.I) := by
      dsimp [c]
      rw [hind (L σ) K (fun t => (hL σ t).trans (hK t).symm)]
    -- Argument 2: a single triangle lift restricts to its three edge lifts.
    -- The ordered face sum telescopes; this proves the actual singular cocycle equation.
    have hc : d X 1 c = 0 := by
      funext σ
      obtain ⟨K, hK⟩ := hlog 2 (f.comp σ) (fun t => hf (σ t))
      have he (i : Fin 3) := eval (σ.comp (face 1 i)) (K.comp (face 1 i))
        (fun t => hK ((face 1 i) t))
      change (∑ i : Fin 3, (-1 : Complex) ^ i.val * c (σ.comp (face 1 i))) = 0
      simp only [he, ContinuousMap.comp_apply]
      dsimp [face]
      simp only [Convexity.StdSimplex.map_single]
      simp [Fin.sum_univ_succ, Fin.succAbove]
      ring
    let ω : Z X 1 := ⟨c, hc⟩
    have hω : increments X f ω := by
      intro σ
      exact ⟨⟨L σ, hL σ⟩, fun K hK => eval σ K hK⟩
    have uniq (η : Z X 1) (hη : increments X f η) : η = ω := by
      apply Subtype.ext
      funext σ
      exact ((hη σ).2 (L σ) (hL σ)).trans (eval σ (L σ) (hL σ)).symm
    exact ⟨ω, hω, uniq⟩
  exact cocycle

#print axioms localBlocks
