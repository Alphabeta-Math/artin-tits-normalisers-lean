import ArtinDeligne
import Proofs.UniversalBrinkHowlettCover
import Proofs.AtomicMatsumoto
import Proofs.StandardGeodesicCorrespondence

set_option maxHeartbeats 2000000
set_option autoImplicit false

theorem submittedProof : (let simplices := fun (S : SSet.{0}) (n : Nat) => S.obj (Opposite.op (SimplexCategory.mk n));
let cochains := fun (K : Type) (S : SSet.{0}) (n : Nat) => simplices S n → K;
let differential := fun (K : Type) [Field K] (S : SSet.{0}) (n : Nat) =>
  ({ toFun := fun a s => Finset.univ.sum (fun i : Fin (n + 2) =>
       (-1 : K) ^ i.val * a (S.map (Opposite.op (SimplexCategory.δ i)) s))
     map_add' := by dsimp only [cochains]; intros a b; funext s; change (Finset.univ.sum (fun i : Fin (n + 2) => (-1 : K) ^ i.val * (a (S.map (Opposite.op (SimplexCategory.δ i)) s) + b (S.map (Opposite.op (SimplexCategory.δ i)) s)))) = _; simp only [mul_add, Finset.sum_add_distrib]; rfl
     map_smul' := by dsimp only [cochains]; intros r a; funext s; change (Finset.univ.sum (fun i : Fin (n + 2) => (-1 : K) ^ i.val * (r * a (S.map (Opposite.op (SimplexCategory.δ i)) s)))) = r * _; rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intros i hi; exact mul_left_comm _ _ _ } :
    cochains K S n →ₗ[K] cochains K S (n + 1));
let cycles := fun (K : Type) [Field K] (S : SSet.{0}) (n : Nat) =>
  LinearMap.ker (differential K S n);
let Cstar := TopCat.of { z : Complex // z ≠ 0 };
let S := TopCat.toSSet.obj Cstar;
let circleMap : ContinuousMap (Convexity.StdSimplex Real (Fin 2)) Cstar :=
  { toFun := fun t =>
      ⟨Complex.exp ((2 * (Real.pi : Complex) * Complex.I) * (t.weights 1 : Complex)),
        Complex.exp_ne_zero _⟩
    continuous_toFun := by fun_prop };
let positiveCircle : simplices S 1 :=
  (TopCat.toSSetObjEquiv Cstar (Opposite.op (SimplexCategory.mk 1))).symm circleMap;
∀ a : cycles Rat S 1, a.val positiveCircle = 0 →
  ∃ b : cochains Rat S 0, differential Rat S 0 b = a.val) :=
by
  open CategoryTheory CategoryTheory.Limits in
    classical
    intro simplices cochains differential cycles Cstar S circleMap positiveCircle a ha
    /- Source: Alphabeta Math, Research insight 01, numbered argument 2,
       D-circle-generator:
       https://alphabetamath.cc/research-portal/artin-tits-normalisers-2509-21915/open-questions-and-potential-solutions
       The source uses radial retraction and a cellular computation. Here we give
       the actual singular primitive bridge by exponential-cover descent instead.
       This avoids requiring a cellular/singular comparison or treating a pi_1
       computation as a cochain computation. All coefficients below are rational.
       Scope of the source: step 2's D-circle-generator is used only for this
       degree-one evaluation claim. The explicit dualization and descent below
       supply its singular-cochain bridge; no broader Orlik-Solomon comparison
       is assumed, and no literature defect is needed for this argument.
       Supporting external results at mathlib revision
       65d730f7150f21fdfa32f3e73a3f549c1f96a0e9 (Apache-2.0):
       TopCat.Homotopy.singularChainComplexFunctorObjMap and the singular-chain
       coproduct/boundary formulas; Complex.isCoveringMap_exp;
       IsCoveringMap.exists_path_lifts; Complex.exp_eq_exp_iff_exists_int. -/
    let Simp := fun n : Nat =>
      (TopCat.toSSet.obj (TopCat.of Complex)).obj (Opposite.op (SimplexCategory.mk n))
    let dif := fun (n : Nat) (c : Simp n → Rat) (s : Simp (n+1)) =>
      ∑ i : Fin (n+2), (-1 : Rat)^i.val *
        c ((TopCat.toSSet.obj (TopCat.of Complex)).map (Opposite.op (SimplexCategory.δ i)) s)
    -- Step 2: pullbacks to the contractible exponential cover have primitives.
    -- Dualize the chain homotopy only after proving the alternating-face formula
    -- agrees with the accepted cochain differential on the full function space.
    have primitive (c : Simp 1 → Rat) (hc : ∀ s, dif 1 c s = 0) :
        ∃ b : Simp 0 → Rat, ∀ s, dif 0 b s = c s := by
      let T := TopCat.toSSet.obj (TopCat.of Complex)
      let R := ModuleCat.of Rat Rat
      let C := T.chainComplex R
      let ev : (n : Nat) → (C.X n ⟶ R) → (Simp n → Rat) :=
        fun n a s => ((T.ιChainComplex s) ≫ a).hom 1
      let liftC : (n : Nat) → (Simp n → Rat) → (C.X n ⟶ R) :=
        fun n a => Sigma.desc (fun s => ModuleCat.ofHom (a s • (LinearMap.id : Rat →ₗ[Rat] Rat)))
      have hev (n : Nat) (a : Simp n → Rat) : ev n (liftC n a) = a := by
        funext s
        simp [ev, liftC, SSet.ιChainComplex]
      have hinj (n : Nat) : Function.Injective (ev n) := by
        intro a b hab
        apply SSet.chainComplex_hom_ext
        intro s
        apply ModuleCat.hom_ext
        apply LinearMap.ext
        intro q
        change Rat at q
        have h := congrFun hab s
        have hq := congrArg (fun r : Rat => q * r) h
        simpa [ev, R, ← smul_eq_mul, ← map_smul, Rat.cast_id] using hq
      have hd (n : Nat) (a : C.X n ⟶ R) :
          ev (n+1) (C.d (n+1) n ≫ a) = dif n (ev n a) := by
        funext s
        change ((T.ιChainComplex s) ≫ C.d (n+1) n ≫ a).hom 1 = _
        rw [← Category.assoc, SSet.ιChainComplex_d]
        simp only [Preadditive.sum_comp, Preadditive.zsmul_comp, ModuleCat.hom_sum,
          LinearMap.sum_apply, ModuleCat.hom_zsmul, LinearMap.smul_apply]
        change (∑ i : Fin (n+2), ((-1 : Int)^i.val) •
          ((T.ιChainComplex (T.map (Opposite.op (SimplexCategory.δ i)) s)) ≫ a).hom 1) = _
        simp [ev, dif, T, zsmul_eq_mul]
      let idf : TopCat.of Complex ⟶ TopCat.of Complex := 𝟙 _
      let constf : TopCat.of Complex ⟶ TopCat.of Complex := TopCat.ofHom (.const _ 0)
      -- The explicit contraction has source id and target the constant map at zero.
      let H : TopCat.Homotopy idf constf :=
        { toFun := fun p => (1 - (p.1 : Real)) • p.2
          continuous_toFun := by fun_prop
          map_zero_left := by intro z; simp [idf]
          map_one_left := by intro z; simp [constf] }
      let f := SSet.chainComplexMap (TopCat.toSSet.map idf) R
      let g := SSet.chainComplexMap (TopCat.toSSet.map constf) R
      let h : _root_.Homotopy f g := H.singularChainComplexFunctorObjMap R
      let a := liftC 1 c
      have ha : C.d 2 1 ≫ a = 0 := by
        apply hinj 2
        rw [hd]
        change dif 1 (ev 1 (liftC 1 c)) = _
        rw [hev]
        funext s
        exact hc s
      -- The cocycle equation on a constant triangle kills the constant edge.
      have hcst : ∀ s : Simp 1,
          c ((TopCat.toSSet.map constf).app _ s) = 0 := by
        intro s
        let k : Simp 2 := (TopCat.toSSetObjEquiv (TopCat.of Complex) _).symm (.const _ 0)
        have hk := hc k
        have he (i : Fin 3) : T.map (Opposite.op (SimplexCategory.δ i)) k =
            (TopCat.toSSet.map constf).app _ s := by
          apply (TopCat.toSSetObjEquiv (TopCat.of Complex) _).injective
          rfl
        change (∑ i : Fin 3, (-1 : Rat)^i.val * c (T.map (Opposite.op (SimplexCategory.δ i)) k)) = 0 at hk
        simpa [he, Fin.sum_univ_succ] using hk
      have hg : g.f 1 ≫ a = 0 := by
        apply hinj 1
        funext s
        change ((T.ιChainComplex s) ≫ g.f 1 ≫ a).hom 1 = 0
        rw [← Category.assoc, SSet.ι_chainComplexMap_f]
        change ev 1 (liftC 1 c) ((TopCat.toSSet.map constf).app _ s) = 0
        rw [hev]
        exact hcst s
      have hf : f = 𝟙 C := by
        change ((AlgebraicTopology.singularChainComplexFunctor.{0,0,1}
          (ModuleCat.{0} Rat)).obj R).map (𝟙 (TopCat.of Complex)) = _
        exact CategoryTheory.Functor.map_id _ _
      -- The chain-homotopy identity gives the primitive itself, not just a
      -- vanishing abstract cohomology group. No finiteness of singular chains is used.
      have hh := congrArg (fun t : C.X 1 ⟶ C.X 1 => t ≫ a) (h.comm 1)
      rw [dNext_nat, prevD_eq _ (show (ComplexShape.down Nat).Rel 2 1 from rfl)] at hh
      have hh' : a = C.d 1 0 ≫ h.hom 0 1 ≫ a := by
        have hh2 : f.f 1 ≫ a = (C.d 1 0 ≫ h.hom 0 1 ≫ a +
            h.hom 1 2 ≫ C.d 2 1 ≫ a) + g.f 1 ≫ a := by
          simpa only [Preadditive.add_comp, Category.assoc] using hh
        rw [ha, hg] at hh2
        simpa [hf, C, T] using hh2
      refine ⟨ev 0 (h.hom 0 1 ≫ a), ?_⟩
      intro s
      rw [← hd, ← hh']
      exact congrFun (hev 1 c) s
    let T := TopCat.toSSet.obj (TopCat.of Complex)
    let expf : TopCat.of Complex ⟶ Cstar :=
      TopCat.ofHom ⟨fun z => ⟨Complex.exp z, Complex.exp_ne_zero _⟩, by fun_prop⟩
    let e := TopCat.toSSet.map expf
    let A : Simp 1 → Rat := fun s => a.val (e.app _ s)
    -- Step 2: naturality of singular faces preserves the literal cocycle equation.
    have hA : ∀ s, dif 1 A s = 0 := by
      intro s
      have h := congrFun a.property (e.app _ s)
      change (∑ i : Fin 3, (-1 : Rat)^i.val * a.val (S.map (Opposite.op (SimplexCategory.δ i)) (e.app _ s))) = 0 at h
      change (∑ i : Fin 3, (-1 : Rat)^i.val * a.val (e.app _ (T.map (Opposite.op (SimplexCategory.δ i)) s))) = 0
      convert h using 1
      apply Finset.sum_congr rfl
      intro i hi
      congr 2
    obtain ⟨B, hB⟩ := primitive A hA
    let vertex : Complex → Simp 0 := fun z =>
      (TopCat.toSSetObjEquiv (TopCat.of Complex) _).symm (.const _ z)
    let beta : Complex → Rat := fun z => B (vertex z)
    have zero_simplex (s : Simp 0) : s = vertex
        (TopCat.toSSetObjEquiv (TopCat.of Complex) _ s (Convexity.StdSimplex.single 0)) := by
      apply (TopCat.toSSetObjEquiv (TopCat.of Complex) _).injective
      apply ContinuousMap.ext
      intro t
      have ht : t = Convexity.StdSimplex.single 0 := Subsingleton.elim _ _
      subst t
      rfl
    have hzero (s : Simp 0) : B s = beta
        (TopCat.toSSetObjEquiv (TopCat.of Complex) _ s (Convexity.StdSimplex.single 0)) :=
      congrArg B (zero_simplex s)
    let edge : ContinuousMap (Convexity.StdSimplex Real (Fin 2)) Complex → simplices S 1 :=
      fun L => e.app _ ((TopCat.toSSetObjEquiv (TopCat.of Complex) _).symm L)
    have face_zero (X : TopCat.{0})
        (s : (TopCat.toSSet.obj X).obj (Opposite.op (SimplexCategory.mk 1))) (i : Fin 2) :
        TopCat.toSSetObjEquiv X _ ((TopCat.toSSet.obj X).map (Opposite.op (SimplexCategory.δ i)) s)
            (Convexity.StdSimplex.single 0) =
          TopCat.toSSetObjEquiv X _ s (Convexity.StdSimplex.single (Fin.succAbove i 0)) := by
      change TopCat.toSSetObjEquiv X _ s
        (Convexity.StdSimplex.map (SimplexCategory.δ i).toOrderHom (Convexity.StdSimplex.single 0)) = _
      rw [Convexity.StdSimplex.map_single]
      rfl
    have edge_eval (L : ContinuousMap (Convexity.StdSimplex Real (Fin 2)) Complex) :
        a.val (edge L) = beta (L (Convexity.StdSimplex.single 1)) -
          beta (L (Convexity.StdSimplex.single 0)) := by
      have h := hB ((TopCat.toSSetObjEquiv (TopCat.of Complex) _).symm L)
      change (∑ i : Fin 2, (-1 : Rat)^i.val * B (T.map (Opposite.op (SimplexCategory.δ i)) _)) = a.val (edge L) at h
      rw [Fin.sum_univ_two] at h
      simp only [Fin.val_zero, pow_zero, one_mul, Fin.val_one, pow_one, neg_one_mul] at h
      rw [hzero, hzero] at h
      rw [face_zero, face_zero] at h
      simpa [Fin.succAbove, sub_eq_add_neg] using h.symm
    let P : Complex := 2 * (Real.pi : Complex) * Complex.I
    let line : Complex → Complex → ContinuousMap (Convexity.StdSimplex Real (Fin 2)) Complex :=
      fun u v => ⟨fun t => u + (v-u) * (t.weights 1 : Complex), by fun_prop⟩
    have hline (u v : Complex) : a.val (edge (line u v)) = beta v - beta u := by
      simpa [line] using edge_eval (line u v)
    have hpositive : edge (line 0 P) = positiveCircle := by
      apply (TopCat.toSSetObjEquiv Cstar _).injective
      apply ContinuousMap.ext
      intro t
      apply Subtype.ext
      simp [edge, line, e, expf, P, positiveCircle, circleMap]
      rfl
    -- Step 2, positive-circle normalization: its zero value kills the
    -- primitive increment across one exponential period.
    have hperiod0 : beta P = beta 0 := by
      have h := hline 0 P
      rw [hpositive, ha] at h
      exact (sub_eq_zero.mp h.symm)
    -- Translated straight edges have the same exponential image, so their
    -- primitive increments agree. The increment is therefore zero everywhere.
    have hperiod : Function.Periodic beta P := by
      intro z
      have heq : edge (line P (z+P)) = edge (line 0 z) := by
        apply (TopCat.toSSetObjEquiv Cstar _).injective
        apply ContinuousMap.ext
        intro t
        apply Subtype.ext
        change Complex.exp (P + (z+P-P) * (t.weights 1 : Complex)) =
          Complex.exp (0 + (z-0) * (t.weights 1 : Complex))
        simp [Complex.exp_add, P, Complex.exp_two_pi_mul_I]
      have h := congrArg a.val heq
      rw [hline, hline, hperiod0] at h
      exact (sub_left_inj).mp h
    have hfiber (u v : Complex) (h : Complex.exp u = Complex.exp v) : beta u = beta v := by
      obtain ⟨n, hn⟩ := Complex.exp_eq_exp_iff_exists_int.mp h
      change u = v + (n : Complex) * P at hn
      rw [hn]
      exact hperiod.int_mul n v
    let b : cochains Rat S 0 := fun s => beta
      (Complex.log (TopCat.toSSetObjEquiv Cstar _ s (Convexity.StdSimplex.single 0)).val)
    refine ⟨b, ?_⟩
    funext s
    let sigma := TopCat.toSSetObjEquiv Cstar (Opposite.op (SimplexCategory.mk 1)) s
    -- Step 2: every singular edge lifts to the cover. Evaluate the primitive
    -- on that lift; fiber independence identifies its endpoint values with b.
    let f : ContinuousMap unitInterval Cstar := sigma.comp
      ⟨Convexity.StdSimplex.homeomorphI.symm, Convexity.StdSimplex.homeomorphI.symm.continuous⟩
    let z : Complex := Complex.log (f 0).val
    have hz : (⟨Complex.exp z, Complex.exp_ne_zero z⟩ : Cstar) = f 0 := by
      apply Subtype.ext
      exact Complex.exp_log (f 0).property
    obtain ⟨F, hF, _⟩ := Complex.isCoveringMap_exp.exists_path_lifts f z hz.symm
    let L : ContinuousMap (Convexity.StdSimplex Real (Fin 2)) Complex :=
      F.comp ⟨Convexity.StdSimplex.homeomorphI, Convexity.StdSimplex.homeomorphI.continuous⟩
    have hL (t : Convexity.StdSimplex Real (Fin 2)) : Complex.exp (L t) = (sigma t).val := by
      have h := congrArg (fun g : unitInterval → Cstar => (g (Convexity.StdSimplex.homeomorphI t)).val) hF
      simpa [L, f] using h
    have he : edge L = s := by
      apply (TopCat.toSSetObjEquiv Cstar _).injective
      apply ContinuousMap.ext
      intro t
      apply Subtype.ext
      exact hL t
    have hb (j : Fin 2) : beta (L (Convexity.StdSimplex.single j)) =
        beta (Complex.log (sigma (Convexity.StdSimplex.single j)).val) := by
      apply hfiber
      rw [hL, Complex.exp_log (sigma _).property]
    have h := edge_eval L
    rw [he, hb, hb] at h
    change (∑ i : Fin 2, (-1 : Rat)^i.val * b (S.map (Opposite.op (SimplexCategory.δ i)) s)) = a.val s
    rw [Fin.sum_univ_two]
    simp only [Fin.val_zero, pow_zero, one_mul, Fin.val_one, pow_one, neg_one_mul]
    dsimp only [b]
    rw [face_zero, face_zero]
    simpa [Fin.succAbove, sub_eq_add_neg, sigma] using h.symm


#print axioms submittedProof
