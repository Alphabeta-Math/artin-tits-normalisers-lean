import Mathlib
import ArtinDeligne
import Proofs.UniversalBrinkHowlettCover
import Proofs.AtomicMatsumoto
import Proofs.StandardGeodesicCorrespondence


set_option maxHeartbeats 2000000

theorem NormalizedLogarithmicSingularCocycles : (let Δ := fun n : Nat => Convexity.StdSimplex Real (Fin (n + 1));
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
     endpoint M fH)) :=
(by
  classical
  intro Δ simplex C face d Z boundaries front back cup increments endpoint
  -- Source: https://alphabetamath.cc/research-portal/artin-tits-normalisers-2509-21915/open-questions-and-potential-solutions
  -- Research insight 01, numbered argument 2: replace the differential-form
  -- shorthand by continuous logarithm lifts, so arbitrary singular simplices apply.
  have hlog : ∀ (n : Nat) (g : ContinuousMap (Δ n) Complex),
      (∀ t, g t ≠ 0) →
      ∃ L : ContinuousMap (Δ n) Complex, ∀ t, Complex.exp (L t) = g t := by
    intro n g hg
    -- Argument 2: MathlibSimplexWeights and MathlibSimplexWeightsEmbedding
    -- identify the simplex with nonnegative weights summing to one.
    let w : Δ n → (Fin (n + 1) → Real) := fun t => t.weights
    have hw : Convex Real (Set.range w) := by
      rw [show Set.range w = _ from
        Convexity.StdSimplex.range_toFun_comp_weights]
      intro x hx y hy a b ha hb hab
      simp only [Set.mem_inter_iff, Set.mem_iInter, Set.mem_ofPred_eq] at hx hy ⊢
      constructor
      · intro i
        exact add_nonneg (mul_nonneg ha (hx.1 i)) (mul_nonneg hb (hy.1 i))
      · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul,
          Finset.sum_add_distrib, ← Finset.mul_sum, hx.2, hy.2, mul_one]
        exact hab
    -- A zeroth vertex witnesses nonemptiness, including for n = 0.
    have hne : (Set.range w).Nonempty :=
      ⟨w (Convexity.StdSimplex.single (0 : Fin (n + 1))),
        ⟨Convexity.StdSimplex.single (0 : Fin (n + 1)), rfl⟩⟩
    let e : Δ n ≃ₜ Set.range w :=
      (Convexity.StdSimplex.isEmbedding_toFun_comp_weights Real (Fin (n + 1))).toHomeomorph
    -- MathlibConvexContractibility and MathlibConvexLocalPathConnectivity
    -- apply to this nonempty convex subset of real coordinate space. Transport
    -- both properties along e; MathlibContractibleSimplyConnected gives the
    -- remaining hypothesis of MathlibSimplyConnectedCoverLift.
    let : ContractibleSpace (Set.range w) := hw.contractibleSpace hne
    let : LocallyPathConnectedSpace (Set.range w) := hw.locallyPathConnectedSpace
    let : ContractibleSpace (Δ n) := e.contractibleSpace
    let : LocallyPathConnectedSpace (Δ n) := e.symm.locallyPathConnectedSpace
    let v : Δ n := Convexity.StdSimplex.single (0 : Fin (n + 1))
    -- MathlibComplexExponentialCover: hg puts g in the nonzero locus, and
    -- exp_log at v supplies the initial lift value. Only lift existence is used.
    obtain ⟨L, hL, _⟩ :=
      Complex.isCoveringMapOn_exp.existsUnique_continuousMap_lifts g
        (a₀ := v) (e₀ := Complex.log (g v)) (Complex.exp_log (hg v))
        (fun t => by simpa using hg t)
    exact ⟨L, fun t => congrFun hL.2 t⟩
  -- Argument 2: two lifts differ in a single exponential fiber. The edge is
  -- path connected; const_of_comp needs only preconnectedness.
  have hind : ∀ (L K : ContinuousMap (Δ 1) Complex),
      (∀ t, Complex.exp (L t) = Complex.exp (K t)) →
      L (Convexity.StdSimplex.single (1 : Fin 2)) -
          L (Convexity.StdSimplex.single (0 : Fin 2)) =
        K (Convexity.StdSimplex.single (1 : Fin 2)) -
          K (Convexity.StdSimplex.single (0 : Fin 2)) := by
    intro L K hLK
    -- MathlibRealStdSimplexPathConnected supplies the exact accepted domain.
    have : PathConnectedSpace (Δ 1) :=
      Convexity.StdSimplex.pathConnectedSpace (Fin 2)
    have : PreconnectedSpace (Δ 1) := inferInstance
    have hexp : ∀ t : Δ 1, Complex.exp (L t - K t) = 1 := by
      intro t
      rw [Complex.exp_sub, hLK t, div_self (Complex.exp_ne_zero (K t))]
    -- MathlibConnectedCoverFiber applies since exp(L-K) is the constant 1.
    have hconst := Complex.isCoveringMap_exp.const_of_comp
      (g := fun t : Δ 1 => L t - K t)
      (L.continuous.sub K.continuous)
      (fun t t' => Subtype.ext ((hexp t).trans (hexp t').symm))
      (Convexity.StdSimplex.single (1 : Fin 2))
      (Convexity.StdSimplex.single (0 : Fin 2))
    linear_combination hconst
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
      -- MathlibStdSimplexVertexMap: the ordered edges are (v1,v2),
      -- (v0,v2), (v0,v1). Their signed increments cancel exactly.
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
    exact LinearMap.mem_ker.mpr hz)
)
