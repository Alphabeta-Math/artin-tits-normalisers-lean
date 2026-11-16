import Mathlib
import ArtinDeligne
import Proofs.UniversalBrinkHowlettCover
import Proofs.AtomicMatsumoto
import Proofs.StandardGeodesicCorrespondence
theorem candidate : let Δ := fun n : Nat => Convexity.StdSimplex Real (Fin (n + 1));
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
(∀ (X : Type) [TopologicalSpace X] (f : ContinuousMap X Complex),
  (∀ x : X, f x ≠ 0) → endpoint X f) ∧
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
     endpoint M fH) :=
by
  classical
  intro Δ simplex C face d Z boundaries front back cup increments endpoint
  -- Source: https://alphabetamath.cc/research-portal/artin-tits-normalisers-2509-21915/open-questions-and-potential-solutions
  -- Research insight 01, numbered argument 2: replace the differential-form
  -- shorthand by continuous logarithm lifts, so arbitrary singular simplices apply.
  have hlog (n : Nat) (g : ContinuousMap (Δ n) Complex)
      (hg : ∀ t, g t ≠ 0) :
      ∃ L : ContinuousMap (Δ n) Complex, ∀ t, Complex.exp (L t) = g t := by
    -- Convex.contractibleSpace and Convex.locallyPathConnectedSpace, transported
    -- across the weights embedding, supply both covering-lift hypotheses.
    let e := (Convexity.StdSimplex.isEmbedding_toFun_comp_weights Real (Fin (n + 1))).toHomeomorph
    have hc : Convex Real (Set.range (fun t : Δ n => (t.weights : Fin (n + 1) → Real))) := by
      rw [Convexity.StdSimplex.range_toFun_comp_weights]
      intro x hx y hy a b ha hb hab
      simp only [Set.mem_inter_iff, Set.mem_iInter, Set.mem_ofPred_eq] at hx hy ⊢
      refine ⟨fun i => add_nonneg (mul_nonneg ha (hx.1 i))
        (mul_nonneg hb (hy.1 i)), ?_⟩
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
        ← Finset.mul_sum, hx.2, hy.2, mul_one]
      exact hab
    haveI : ContractibleSpace (Set.range (fun t : Δ n => (t.weights : Fin (n + 1) → Real))) :=
      hc.contractibleSpace (Set.range_nonempty _)
    haveI : ContractibleSpace (Δ n) := e.contractibleSpace
    haveI : LocallyPathConnectedSpace
        (Set.range (fun t : Δ n => (t.weights : Fin (n + 1) → Real))) :=
      hc.locallyPathConnectedSpace _
    haveI : LocallyPathConnectedSpace (Δ n) := e.symm.locallyPathConnectedSpace
    obtain ⟨L, ⟨_, hL⟩, _⟩ :=
      Complex.isCoveringMapOn_exp.existsUnique_continuousMap_lifts g
        (a₀ := Convexity.StdSimplex.single (0 : Fin (n + 1)))
        (Complex.exp_log (hg _)) (by simpa using hg)
    exact ⟨L, fun t => congrFun hL t⟩
  have hind (L K : ContinuousMap (Δ 1) Complex)
      (h : ∀ t, Complex.exp (L t) = Complex.exp (K t)) :
      L (Convexity.StdSimplex.single (1 : Fin 2)) -
        L (Convexity.StdSimplex.single (0 : Fin 2)) =
      K (Convexity.StdSimplex.single (1 : Fin 2)) -
        K (Convexity.StdSimplex.single (0 : Fin 2)) := by
    -- The difference maps into one discrete exponential fiber; connectedness
    -- of the edge forces it to be constant (IsCoveringMap.const_of_comp).
    have hc := Complex.isCoveringMap_exp.const_of_comp
      (L.continuous.sub K.continuous)
      (fun t s => Subtype.ext (by
        simp only [Pi.sub_apply, Complex.exp_sub, h, div_self (Complex.exp_ne_zero _)]))
      (Convexity.StdSimplex.single (1 : Fin 2))
      (Convexity.StdSimplex.single (0 : Fin 2))
    dsimp at hc
    linear_combination hc
  have main (X : Type) [TopologicalSpace X] (f : ContinuousMap X Complex)
      (hf : ∀ x, f x ≠ 0) : endpoint X f := by
    have hl (σ : simplex X 1) := hlog 1 (f.comp σ) (fun t => hf (σ t))
    choose L hL using hl
    let c : C X 1 := fun σ =>
      (L σ (Convexity.StdSimplex.single (1 : Fin 2)) -
       L σ (Convexity.StdSimplex.single (0 : Fin 2))) /
        (2 * (Real.pi : Complex) * Complex.I)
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
    refine ⟨⟨ω, hω, uniq⟩, ?_, ?_⟩
    -- Argument 2: the same lift on a pulled-back singular edge proves naturality.
    · intro Y _ k ω' η hω' hη σ
      obtain ⟨K, hK⟩ := (hω' (k.comp σ)).1
      exact ((hη σ).2 K hK).trans ((hω' (k.comp σ)).2 K hK).symm
    -- Argument 2: adding a constant logarithm of a cancels in the increment.
    · intro a ha af ω' η hω' hη
      apply Subtype.ext
      funext σ
      obtain ⟨K, hK⟩ := (hω' σ).1
      let T : ContinuousMap (Δ 1) Complex :=
        ⟨fun t => Complex.log a + K t, continuous_const.add K.continuous⟩
      have hT : ∀ t, Complex.exp (T t) = a * f (σ t) := by
        intro t
        simp only [T, ContinuousMap.coe_mk, Complex.exp_add, Complex.exp_log ha, hK]
      rw [(hη σ).2 T hT, (hω' σ).2 K hK]
      dsimp [T]
      ring
  refine ⟨main, ?_⟩
  -- Argument 2's arrangement specialization: ker(alpha_H)=H makes its
  -- restriction to the complement nowhere zero. No extra arrangement input is needed.
  intro V _ _ _ A _ _ α hα M H fH
  apply main
  intro z hz
  exact z.property H (by
    rw [← hα H]
    exact hz)

#print axioms candidate
