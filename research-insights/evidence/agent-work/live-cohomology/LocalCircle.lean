import Mathlib
import ArtinDeligne
import Proofs.UniversalBrinkHowlettCover
import Proofs.AtomicMatsumoto
import Proofs.StandardGeodesicCorrespondence

set_option maxHeartbeats 4000000

theorem localCircle :
let simplices := fun (S : SSet.{0}) (n : ℕ) => S.obj (Opposite.op (SimplexCategory.mk n));
let cochains := fun (K : Type) (S : SSet.{0}) (n : ℕ) => simplices S n → K;
let differential := fun (K : Type) [Field K] (S : SSet.{0}) (n : ℕ) =>
  ({ toFun := fun a s => Finset.univ.sum (fun i : Fin (n + 2) =>
       (-1 : K) ^ i.val * a (S.map (Opposite.op (SimplexCategory.δ i)) s))
     map_add' := by dsimp only [cochains]; intros a b; funext s; change (Finset.univ.sum (fun i : Fin (n + 2) => (-1 : K) ^ i.val * (a (S.map (Opposite.op (SimplexCategory.δ i)) s) + b (S.map (Opposite.op (SimplexCategory.δ i)) s)))) = _; simp only [mul_add, Finset.sum_add_distrib]; rfl
     map_smul' := by dsimp only [cochains]; intros r a; funext s; change (Finset.univ.sum (fun i : Fin (n + 2) => (-1 : K) ^ i.val * (r * a (S.map (Opposite.op (SimplexCategory.δ i)) s)))) = r * _; rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intros i hi; exact mul_left_comm _ _ _ } :
    cochains K S n →ₗ[K] cochains K S (n + 1));
let cycles := fun (K : Type) [Field K] (S : SSet.{0}) (n : ℕ) =>
  LinearMap.ker (differential K S n);
let boundaries := fun (K : Type) [Field K] (S : SSet.{0}) (n : ℕ) =>
  (match n with
   | 0 => (⊥ : Submodule K (cochains K S 0))
   | m + 1 => LinearMap.range (differential K S m) : Submodule K (cochains K S n));
let coboundaries := fun (K : Type) [Field K] (S : SSet.{0}) (n : ℕ) =>
  Submodule.comap (Submodule.subtype (cycles K S n)) (boundaries K S n);
let cohomology := fun (K : Type) [Field K] (S : SSet.{0}) (n : ℕ) =>
  (cycles K S n) ⧸ (coboundaries K S n);
let classOf := fun (K : Type) [Field K] (S : SSet.{0}) (n : ℕ) =>
  Submodule.mkQ (coboundaries K S n);
let front := fun (p q : ℕ) => SimplexCategory.mkHom
  ({ toFun := fun i : Fin (p + 1) => (⟨i.val, by omega⟩ : Fin (p + q + 1))
     monotone' := by intros i j h; exact h } : Fin (p + 1) →o Fin (p + q + 1));
let back := fun (p q : ℕ) => SimplexCategory.mkHom
  ({ toFun := fun i : Fin (q + 1) => (⟨p + i.val, by omega⟩ : Fin (p + q + 1))
     monotone' := by intros i j h; exact Nat.add_le_add_left h p } :
      Fin (q + 1) →o Fin (p + q + 1));
let cup := fun (K : Type) [Field K] (S : SSet.{0}) (p q : ℕ)
  (a : cochains K S p) (b : cochains K S q) =>
  fun s : simplices S (p + q) =>
    a (S.map (Opposite.op (front p q)) s) * b (S.map (Opposite.op (back p q)) s);
let multiplicative := fun (S T : SSet.{0})
  (e : ∀ n : ℕ, cohomology ℚ S n ≃ₗ[ℚ] cohomology ℚ T n) =>
  (∃ (a : cycles ℚ S 0) (b : cycles ℚ T 0),
    (∀ s, a.val s = 1) ∧ (∀ t, b.val t = 1) ∧
    e 0 (classOf ℚ S 0 a) = classOf ℚ T 0 b) ∧
  (∀ (p q : ℕ) (a : cycles ℚ S p) (b : cycles ℚ S q)
      (a' : cycles ℚ T p) (b' : cycles ℚ T q),
    e p (classOf ℚ S p a) = classOf ℚ T p a' →
    e q (classOf ℚ S q b) = classOf ℚ T q b' →
    ∃ (c : cycles ℚ S (p + q)) (c' : cycles ℚ T (p + q)),
      c.val = cup ℚ S p q a.val b.val ∧
      c'.val = cup ℚ T p q a'.val b'.val ∧
      e (p + q) (classOf ℚ S (p + q) c) = classOf ℚ T (p + q) c');
let groupNerve := fun (G : Type) [Group G] =>
  CategoryTheory.nerve (CategoryTheory.SingleObj (MulOpposite G));
let singular := fun (X : TopCat.{0}) => TopCat.toSSet.obj X;
(∀ (a : cycles ℚ (singular (TopCat.of {z : ℂ // z ≠ 0})) 1),
    (a.val ((TopCat.toSSetObjEquiv (TopCat.of {z : ℂ // z ≠ 0})
      (Opposite.op (SimplexCategory.mk 1))).symm
      ⟨fun t => ⟨Complex.exp ((2 * (Real.pi : ℂ) * Complex.I) * (t.weights 1 : ℂ)),
        Complex.exp_ne_zero _⟩, by fun_prop⟩) = 0) →
    ∃ b : cochains ℚ (singular (TopCat.of {z : ℂ // z ≠ 0})) 0,
      differential ℚ (singular (TopCat.of {z : ℂ // z ≠ 0})) 0 b = a.val) → (let Cstar := TopCat.of { z : ℂ // z ≠ 0 };
 let S := singular Cstar;
 let simplex := TopCat.toSSetObjEquiv Cstar (Opposite.op (SimplexCategory.mk 1));
 ∃ (positiveCircle : simplices S 1) (winding : cycles ℚ S 1)
   (complexWinding logarithmic : cycles ℂ S 1),
   (∀ t : Convexity.StdSimplex ℝ (Fin 2),
     (simplex positiveCircle t).val =
       Complex.exp ((2 * (Real.pi : ℂ) * Complex.I) * (t.weights 1 : ℂ))) ∧
   winding.val positiveCircle = 1 ∧
   classOf ℚ S 1 winding ≠ 0 ∧
   (∀ a : cycles ℚ S 1,
     classOf ℚ S 1 a = (a.val positiveCircle) • classOf ℚ S 1 winding) ∧
   complexWinding.val = (fun s => (winding.val s : ℂ)) ∧
   classOf ℂ S 1 complexWinding = classOf ℂ S 1 logarithmic ∧
   (∀ s : simplices S 1,
     ∃ L : ContinuousMap (Convexity.StdSimplex ℝ (Fin 2)) ℂ,
       (∀ t, Complex.exp (L t) = (simplex s t).val) ∧
       logarithmic.val s =
         (L (Convexity.StdSimplex.single (1 : Fin 2)) -
          L (Convexity.StdSimplex.single (0 : Fin 2))) /
           (2 * (Real.pi : ℂ) * Complex.I))) :=
by
  classical
  intro simplices cochains differential cycles boundaries coboundaries cohomology classOf front back cup multiplicative groupNerve singular
  -- Research insight 01, step 2 and D-circle-generator: lift each singular
  -- edge through exp. Subtract a principal-log endpoint coboundary before
  -- taking rational coefficients; increments on arbitrary open edges
  -- need not be rational. This is a necessary cochain-level departure.
  let Cstar := TopCat.of { z : ℂ // z ≠ 0 }
  let Delta (n : ℕ) := Convexity.StdSimplex ℝ (Fin (n + 1))
  let Sing (n : ℕ) := (TopCat.toSSet.obj Cstar).obj (Opposite.op (SimplexCategory.mk n))
  let simplex (n : ℕ) := TopCat.toSSetObjEquiv Cstar (Opposite.op (SimplexCategory.mk n))
  let period : ℂ := 2 * (Real.pi : ℂ) * Complex.I
  let positiveMap : C(Delta 1, Cstar) := {
    toFun t := ⟨Complex.exp (period * (t.weights 1 : ℂ)), Complex.exp_ne_zero _⟩
    continuous_toFun := by dsimp only [Delta]; fun_prop }
  let positiveCircle : Sing 1 := (simplex 1).symm positiveMap

  have positiveCircle_param (t : Delta 1) :
      (simplex 1 positiveCircle t).val =
        Complex.exp ((2 * (Real.pi : ℂ) * Complex.I) * (t.weights 1 : ℂ)) := by
    simp [positiveCircle, period, positiveMap]

  have period_ne_zero : period ≠ 0 := by
    unfold period
    exact mul_ne_zero (mul_ne_zero (by norm_num) (by exact_mod_cast Real.pi_ne_zero))
      Complex.I_ne_zero

  have positiveMap_source : positiveMap (Convexity.StdSimplex.single (0 : Fin 2)) = ⟨1, one_ne_zero⟩ := by
    apply Subtype.ext
    simp [positiveMap]

  have positiveMap_target : positiveMap (Convexity.StdSimplex.single (1 : Fin 2)) = ⟨1, one_ne_zero⟩ := by
    apply Subtype.ext
    simp [positiveMap, period, Complex.exp_two_pi_mul_I]

  have exists_log (s : Sing 1) :
      ∃ L : C(Delta 1, ℂ),
        (∀ t, Complex.exp (L t) = (simplex 1 s t).val) ∧
        L (Convexity.StdSimplex.single 0) = Complex.log (simplex 1 s (Convexity.StdSimplex.single 0)).val := by
    let e := Convexity.StdSimplex.homeomorphI
    let f : C(unitInterval, Cstar) := (simplex 1 s).comp ⟨e.symm, e.symm.continuous⟩
    let z : ℂ := Complex.log (f 0).val
    have hz : (⟨Complex.exp z, Complex.exp_ne_zero z⟩ : Cstar) = f 0 := by
      apply Subtype.ext
      exact Complex.exp_log (f 0).property
    obtain ⟨F, hF, hF0⟩ := Complex.isCoveringMap_exp.exists_path_lifts f z hz.symm
    refine ⟨F.comp ⟨e, e.continuous⟩, ?_, ?_⟩
    · intro t
      have ht := congrArg (fun g : unitInterval → Cstar => (g (e t)).val) hF
      simpa [f] using ht
    · simpa [e, f, z] using hF0

  let chosenLog (s : Sing 1) : C(Delta 1, ℂ) := (exists_log s).choose
  have chosenLog_exp (s : Sing 1) (t : Delta 1) :
      Complex.exp (chosenLog s t) = (simplex 1 s t).val :=
    (exists_log s).choose_spec.1 t
  have chosenLog_source (s : Sing 1) :
      chosenLog s (Convexity.StdSimplex.single 0) = Complex.log (simplex 1 s (Convexity.StdSimplex.single 0)).val :=
    (exists_log s).choose_spec.2

  let logIncrement (s : Sing 1) : ℂ :=
    (chosenLog s (Convexity.StdSimplex.single 1) - chosenLog s (Convexity.StdSimplex.single 0)) / period

  have logIncrement_eq (s : Sing 1) (L : C(Delta 1, ℂ))
      (hL : ∀ t, Complex.exp (L t) = (simplex 1 s t).val) :
      logIncrement s = (L (Convexity.StdSimplex.single 1) - L (Convexity.StdSimplex.single 0)) / period := by
    have hc := Complex.isCoveringMap_exp.const_of_comp
      ((chosenLog s).continuous.sub L.continuous)
      (fun a b => by
        apply Subtype.ext
        simp only [Pi.sub_apply, Complex.exp_sub, chosenLog_exp, hL]
        rw [div_self (simplex 1 s a).property, div_self (simplex 1 s b).property])
      (Convexity.StdSimplex.single 1) (Convexity.StdSimplex.single 0)
    change chosenLog s (Convexity.StdSimplex.single 1) - L (Convexity.StdSimplex.single 1) =
      chosenLog s (Convexity.StdSimplex.single 0) - L (Convexity.StdSimplex.single 0) at hc
    unfold logIncrement
    congr 1
    linear_combination hc

  let endpointCorrection (s : Sing 1) : ℂ :=
    (Complex.log (simplex 1 s (Convexity.StdSimplex.single 1)).val -
     Complex.log (simplex 1 s (Convexity.StdSimplex.single 0)).val) / period

  have exists_windingInt (s : Sing 1) :
      ∃ n : ℤ, chosenLog s (Convexity.StdSimplex.single 1) =
        Complex.log (simplex 1 s (Convexity.StdSimplex.single 1)).val + (n : ℂ) * period := by
    apply Complex.exp_eq_exp_iff_exists_int.mp
    rw [chosenLog_exp, Complex.exp_log (simplex 1 s (Convexity.StdSimplex.single 1)).property]

  let windingInt (s : Sing 1) : ℤ := (exists_windingInt s).choose
  let windingQ (s : Sing 1) : ℚ := (windingInt s : ℚ)

  have windingQ_cast (s : Sing 1) :
      (windingQ s : ℂ) = logIncrement s - endpointCorrection s := by
    have hn := (exists_windingInt s).choose_spec
    change chosenLog s (Convexity.StdSimplex.single 1) = _ + (windingInt s : ℂ) * period at hn
    unfold windingQ logIncrement endpointCorrection
    push_cast
    rw [chosenLog_source, hn]
    field_simp [period_ne_zero]
    ring

  have logIncrement_positive : logIncrement positiveCircle = 1 := by
    let L : C(Delta 1, ℂ) := ⟨fun t => period * (t.weights 1 : ℂ), by dsimp only [Delta]; fun_prop⟩
    rw [logIncrement_eq positiveCircle L (by intro t; simpa [L, period] using (positiveCircle_param t).symm)]
    simp [L, period_ne_zero]

  have windingQ_positive : windingQ positiveCircle = 1 := by
    have h := windingQ_cast positiveCircle
    have he : endpointCorrection positiveCircle = 0 := by
      unfold endpointCorrection
      simp only [positiveCircle, simplex, Equiv.apply_symm_apply]
      rw [positiveMap_source, positiveMap_target]
      simp
    rw [logIncrement_positive, he, sub_zero] at h
    exact_mod_cast h

  let contraction (n : ℕ) : C(unitInterval × Delta n, Delta n) := {
    toFun p := Convexity.convexCombPair (R := ℝ) (unitInterval.symm p.1) p.1
      (unitInterval.nonneg _) (unitInterval.nonneg _) (by simp) (Convexity.StdSimplex.single 0) p.2
    continuous_toFun := by
      dsimp only [Delta]
      rw [(Convexity.StdSimplex.isEmbedding_toFun_comp_weights ℝ _).continuous_iff]
      unfold Function.comp
      apply continuous_pi
      intro i
      simp only [Convexity.StdSimplex.weights_convexCombPair, Finsupp.coe_add,
        Finsupp.coe_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul, unitInterval.coe_symm_eq]
      fun_prop }

  have exists_log_n (n : ℕ) (s : Sing n) :
      ∃ L : C(Delta n, ℂ), ∀ t, Complex.exp (L t) = (simplex n s t).val := by
    let H : C(unitInterval × Delta n, Cstar) := (simplex n s).comp (contraction n)
    let z := Complex.log (simplex n s (Convexity.StdSimplex.single 0)).val
    have h0 : ∀ a, H (0, a) = (⟨Complex.exp z, Complex.exp_ne_zero z⟩ : Cstar) := by
      intro a
      apply Subtype.ext
      simpa [H, contraction, z] using
        (Complex.exp_log (simplex n s (Convexity.StdSimplex.single 0)).property).symm
    let F := Complex.isCoveringMap_exp.liftHomotopy H (.const _ z) h0
    refine ⟨⟨fun a => F (1, a), F.continuous.comp (by dsimp only [Delta]; fun_prop)⟩, ?_⟩
    intro t
    have ht := congrArg (fun g : unitInterval × Delta n → Cstar => (g (1,t)).val)
      (Complex.isCoveringMap_exp.liftHomotopy_lifts H (.const _ z) h0)
    simpa [F, H, contraction] using ht

  have simplex_face {n : ℕ} (s : Sing (n + 1)) (i : Fin (n + 2)) (t : Delta n) :
      simplex n ((TopCat.toSSet.obj Cstar).map (Opposite.op (SimplexCategory.δ i)) s) t =
        simplex (n+1) s (Convexity.StdSimplex.map (SimplexCategory.δ i).toOrderHom t) := by
    rfl

  let edge (s : Sing 2) (i : Fin 3) : Sing 1 :=
    (TopCat.toSSet.obj Cstar).map (Opposite.op (SimplexCategory.δ i)) s

  let edgeMap (i : Fin 3) : C(Delta 1, Delta 2) :=
    ⟨Convexity.StdSimplex.map (SimplexCategory.δ i).toOrderHom, Convexity.StdSimplex.continuous_map ℝ _⟩

  have logIncrement_triangle (s : Sing 2) :
      logIncrement (edge s 0) - logIncrement (edge s 1) + logIncrement (edge s 2) = 0 := by
    obtain ⟨L, hL⟩ := exists_log_n 2 s
    have he (i : Fin 3) := logIncrement_eq (edge s i) (L.comp (edgeMap i)) (by
      intro t
      dsimp only [edge]
      rw [simplex_face]
      exact hL _)
    rw [he 0, he 1, he 2]
    simp only [ContinuousMap.comp_apply, edgeMap, ContinuousMap.coe_mk, Convexity.StdSimplex.map_single]
    norm_num [SimplexCategory.δ, Fin.succAbove]; ring

  have edge_vertex (s : Sing 2) (i : Fin 3) (j : Fin 2) :
      simplex 1 (edge s i) (Convexity.StdSimplex.single j) =
        simplex 2 s (Convexity.StdSimplex.single ((SimplexCategory.δ i).toOrderHom j)) := by
    dsimp only [edge]
    rw [simplex_face, Convexity.StdSimplex.map_single]

  have correction_triangle (s : Sing 2) :
      endpointCorrection (edge s 0) - endpointCorrection (edge s 1) +
        endpointCorrection (edge s 2) = 0 := by
    unfold endpointCorrection
    have h (i : Fin 3) (j : Fin 2) := congrArg Subtype.val (edge_vertex s i j)
    rw [h 0 1, h 0 0, h 1 1, h 1 0, h 2 1, h 2 0]
    norm_num [SimplexCategory.δ, Fin.succAbove]; ring

  have windingQ_triangle (s : Sing 2) :
      windingQ (edge s 0) - windingQ (edge s 1) + windingQ (edge s 2) = 0 := by
    apply Rat.cast_injective (α := ℂ)
    push_cast
    rw [windingQ_cast, windingQ_cast, windingQ_cast]
    linear_combination logIncrement_triangle s - correction_triangle s

  let winding : cycles ℚ (TopCat.toSSet.obj Cstar) 1 := ⟨windingQ, by
    apply LinearMap.mem_ker.mpr
    funext s
    change (∑ i : Fin 3, (-1 : ℚ)^i.val * windingQ (edge s i)) = 0
    simpa [Fin.sum_univ_succ, sub_eq_add_neg, add_assoc] using windingQ_triangle s⟩

  let logarithmic : cycles ℂ (TopCat.toSSet.obj Cstar) 1 := ⟨logIncrement, by
    apply LinearMap.mem_ker.mpr
    funext s
    change (∑ i : Fin 3, (-1 : ℂ)^i.val * logIncrement (edge s i)) = 0
    simpa [Fin.sum_univ_succ, sub_eq_add_neg, add_assoc] using logIncrement_triangle s⟩

  let complexWinding : cycles ℂ (TopCat.toSSet.obj Cstar) 1 := ⟨fun s => (windingQ s : ℂ), by
    apply LinearMap.mem_ker.mpr
    funext s
    change (∑ i : Fin 3, (-1 : ℂ)^i.val * (windingQ (edge s i) : ℂ)) = 0
    have h := congrArg (fun q : ℚ => (q : ℂ)) (windingQ_triangle s)
    push_cast at h
    simpa [Fin.sum_univ_succ, sub_eq_add_neg, add_assoc] using h⟩

  let logZeroCochain : cochains ℂ (TopCat.toSSet.obj Cstar) 0 :=
    fun s => Complex.log (simplex 0 s (Convexity.StdSimplex.single 0)).val / period

  have correction_is_differential (s : Sing 1) :
      differential ℂ (TopCat.toSSet.obj Cstar) 0 logZeroCochain s = endpointCorrection s := by
    change (∑ i : Fin 2, (-1 : ℂ)^i.val * logZeroCochain
      ((TopCat.toSSet.obj Cstar).map (Opposite.op (SimplexCategory.δ i)) s)) = _
    simp only [Fin.sum_univ_succ, Fin.val_zero, pow_zero, one_mul, Fin.val_succ,
      Fin.sum_univ_zero, add_zero]
    unfold logZeroCochain endpointCorrection
    rw [simplex_face, simplex_face]
    simp only [Convexity.StdSimplex.map_single]
    norm_num [SimplexCategory.δ, Fin.succAbove]
    ring

  have complex_class_eq :
      classOf ℂ (TopCat.toSSet.obj Cstar) 1 complexWinding =
        classOf ℂ (TopCat.toSSet.obj Cstar) 1 logarithmic := by
    apply (Submodule.Quotient.eq _).mpr
    change (complexWinding - logarithmic).val ∈
      LinearMap.range (differential ℂ (TopCat.toSSet.obj Cstar) 0)
    refine ⟨-logZeroCochain, ?_⟩
    funext s
    simp only [map_neg, Pi.neg_apply, Submodule.coe_sub, Pi.sub_apply]
    change -(differential ℂ (TopCat.toSSet.obj Cstar) 0 logZeroCochain s) =
      (windingQ s : ℂ) - logIncrement s
    rw [correction_is_differential, windingQ_cast]
    ring

  have positive_faces :
      (TopCat.toSSet.obj Cstar).map (Opposite.op (SimplexCategory.δ (0 : Fin 2))) positiveCircle =
      (TopCat.toSSet.obj Cstar).map (Opposite.op (SimplexCategory.δ (1 : Fin 2))) positiveCircle := by
    apply (simplex 0).injective
    apply ContinuousMap.ext
    intro t
    have ht : t = Convexity.StdSimplex.single 0 := Subsingleton.elim _ _
    subst t
    rw [simplex_face, simplex_face, Convexity.StdSimplex.map_single, Convexity.StdSimplex.map_single]
    change simplex 1 positiveCircle (Convexity.StdSimplex.single 1) =
      simplex 1 positiveCircle (Convexity.StdSimplex.single 0)
    simp only [positiveCircle, Equiv.apply_symm_apply]
    exact positiveMap_target.trans positiveMap_source.symm

  have boundary_positive (K : Type) [Field K]
      (b : cochains K (TopCat.toSSet.obj Cstar) 0) :
      differential K (TopCat.toSSet.obj Cstar) 0 b positiveCircle = 0 := by
    change (∑ i : Fin 2, (-1 : K)^i.val * b
      ((TopCat.toSSet.obj Cstar).map (Opposite.op (SimplexCategory.δ i)) positiveCircle)) = 0
    simpa only [Fin.sum_univ_succ, Fin.val_zero, pow_zero, one_mul, Fin.val_succ,
      Fin.sum_univ_zero, add_zero, zero_add, pow_one, neg_mul, sub_eq_add_neg,
      show (0 : Fin 1).succ = (1 : Fin 2) from rfl] using
      sub_eq_zero.mpr (congrArg b positive_faces)

  have winding_class_ne_zero : classOf ℚ (TopCat.toSSet.obj Cstar) 1 winding ≠ 0 := by
    intro h
    have hm := (Submodule.Quotient.mk_eq_zero (coboundaries ℚ (TopCat.toSSet.obj Cstar) 1)).mp h
    change winding.val ∈ LinearMap.range (differential ℚ (TopCat.toSSet.obj Cstar) 0) at hm
    obtain ⟨b, hb⟩ := hm
    have hh := congrArg (fun f => f positiveCircle) hb
    change differential ℚ (TopCat.toSSet.obj Cstar) 0 b positiveCircle = windingQ positiveCircle at hh
    rw [boundary_positive, windingQ_positive] at hh
    norm_num at hh

  have logarithmic_formula (s : Sing 1) :
      ∃ L : C(Delta 1, ℂ),
        (∀ t, Complex.exp (L t) = (simplex 1 s t).val) ∧
        logarithmic.val s =
          (L (Convexity.StdSimplex.single 1) - L (Convexity.StdSimplex.single 0)) / period :=
    ⟨chosenLog s, chosenLog_exp s, rfl⟩

  have complexWinding_cast : complexWinding.val = fun s => (winding.val s : ℂ) := rfl

  have winding_normalized : winding.val positiveCircle = 1 := windingQ_positive

  -- The only remaining circle input is evaluation injectivity. It is a
  -- standalone H^1 computation, not a consequence of normalization alone.
  have spanning (exactness : ∀ a : cycles ℚ (singular Cstar) 1,
      ∃ b : cochains ℚ (singular Cstar) 0,
        differential ℚ (singular Cstar) 0 b =
          a.val - (a.val positiveCircle) • winding.val) :
      ∀ a : cycles ℚ (singular Cstar) 1,
        classOf ℚ (singular Cstar) 1 a =
          (a.val positiveCircle) • classOf ℚ (singular Cstar) 1 winding := by
    intro a
    rw [← map_smul]
    apply (Submodule.Quotient.eq _).mpr
    obtain ⟨b, hb⟩ := exactness a
    exact ⟨b, hb⟩
  intro evalExact
  have exactness : ∀ a : cycles ℚ (singular Cstar) 1,
      ∃ b : cochains ℚ (singular Cstar) 0,
        differential ℚ (singular Cstar) 0 b =
          a.val - (a.val positiveCircle) • winding.val := by
    intro a
    apply evalExact (a - (a.val positiveCircle) • winding)
    change a.val positiveCircle - a.val positiveCircle * winding.val positiveCircle = 0
    rw [winding_normalized, mul_one, sub_self]
  exact ⟨positiveCircle, winding, complexWinding, logarithmic,
    positiveCircle_param, winding_normalized, winding_class_ne_zero,
    spanning exactness, complexWinding_cast, complex_class_eq, logarithmic_formula⟩

#print axioms localCircle
