import ArtinDeligne
import Proofs.UniversalBrinkHowlettCover
import Proofs.AtomicMatsumoto
import Proofs.StandardGeodesicCorrespondence
import Mathlib.AlgebraicTopology.SingularSet
import Mathlib.Analysis.Complex.CoveringMap
import Mathlib.Topology.Homotopy.Lifting
import Mathlib.Geometry.Convex.ConvexSpace.PathConnectedSpaceStdSimplex

open CategoryTheory Convexity
namespace CstarProposal
noncomputable section

abbrev simplices := fun (S : SSet.{0}) (n : ℕ) => S.obj (Opposite.op (SimplexCategory.mk n))

abbrev cochains := fun (K : Type) (S : SSet.{0}) (n : ℕ) => simplices S n → K

def differential := fun (K : Type) [Field K] (S : SSet.{0}) (n : ℕ) =>
  ({ toFun := fun a s => Finset.univ.sum (fun i : Fin (n + 2) =>
       (-1 : K) ^ i.val * a (S.map (Opposite.op (SimplexCategory.δ i)) s))
     map_add' := by dsimp only [cochains]; intros a b; funext s; change (Finset.univ.sum (fun i : Fin (n + 2) => (-1 : K) ^ i.val * (a (S.map (Opposite.op (SimplexCategory.δ i)) s) + b (S.map (Opposite.op (SimplexCategory.δ i)) s)))) = _; simp only [mul_add, Finset.sum_add_distrib]; rfl
     map_smul' := by dsimp only [cochains]; intros r a; funext s; change (Finset.univ.sum (fun i : Fin (n + 2) => (-1 : K) ^ i.val * (r * a (S.map (Opposite.op (SimplexCategory.δ i)) s)))) = r * _; rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intros i hi; exact mul_left_comm _ _ _ } :
    cochains K S n →ₗ[K] cochains K S (n + 1))

def cycles := fun (K : Type) [Field K] (S : SSet.{0}) (n : ℕ) =>
  LinearMap.ker (differential K S n)

def boundaries := fun (K : Type) [Field K] (S : SSet.{0}) (n : ℕ) =>
  (match n with
   | 0 => (⊥ : Submodule K (cochains K S 0))
   | m + 1 => LinearMap.range (differential K S m) : Submodule K (cochains K S n))

def coboundaries := fun (K : Type) [Field K] (S : SSet.{0}) (n : ℕ) =>
  Submodule.comap (Submodule.subtype (cycles K S n)) (boundaries K S n)

def cohomology := fun (K : Type) [Field K] (S : SSet.{0}) (n : ℕ) =>
  (cycles K S n) ⧸ (coboundaries K S n)

def classOf := fun (K : Type) [Field K] (S : SSet.{0}) (n : ℕ) =>
  Submodule.mkQ (coboundaries K S n)

abbrev Cstar := TopCat.of { z : ℂ // z ≠ 0 }
abbrev Delta (n : ℕ) := StdSimplex ℝ (Fin (n + 1))
abbrev Sing (n : ℕ) := (TopCat.toSSet.obj Cstar).obj (Opposite.op (SimplexCategory.mk n))
noncomputable def simplex (n : ℕ) := TopCat.toSSetObjEquiv Cstar (Opposite.op (SimplexCategory.mk n))
noncomputable def period : ℂ := 2 * (Real.pi : ℂ) * Complex.I
noncomputable def positiveMap : C(Delta 1, Cstar) where
  toFun t := ⟨Complex.exp (period * (t.weights 1 : ℂ)), Complex.exp_ne_zero _⟩
  continuous_toFun := by fun_prop
noncomputable def positiveCircle : Sing 1 := (simplex 1).symm positiveMap

theorem positiveCircle_param (t : Delta 1) :
    (simplex 1 positiveCircle t).val =
      Complex.exp ((2 * (Real.pi : ℂ) * Complex.I) * (t.weights 1 : ℂ)) := by
  simp [positiveCircle, period, positiveMap]

theorem period_ne_zero : period ≠ 0 := by
  unfold period
  exact mul_ne_zero (mul_ne_zero (by norm_num) (by exact_mod_cast Real.pi_ne_zero))
    Complex.I_ne_zero

theorem positiveMap_source : positiveMap (StdSimplex.single (0 : Fin 2)) = ⟨1, one_ne_zero⟩ := by
  apply Subtype.ext
  simp [positiveMap]

theorem positiveMap_target : positiveMap (StdSimplex.single (1 : Fin 2)) = ⟨1, one_ne_zero⟩ := by
  apply Subtype.ext
  simp [positiveMap, period, Complex.exp_two_pi_mul_I]

theorem exists_log (s : Sing 1) :
    ∃ L : C(Delta 1, ℂ),
      (∀ t, Complex.exp (L t) = (simplex 1 s t).val) ∧
      L (StdSimplex.single 0) = Complex.log (simplex 1 s (StdSimplex.single 0)).val := by
  let e := StdSimplex.homeomorphI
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

def chosenLog (s : Sing 1) : C(Delta 1, ℂ) := (exists_log s).choose
lemma chosenLog_exp (s : Sing 1) (t : Delta 1) :
    Complex.exp (chosenLog s t) = (simplex 1 s t).val :=
  (exists_log s).choose_spec.1 t
lemma chosenLog_source (s : Sing 1) :
    chosenLog s (StdSimplex.single 0) = Complex.log (simplex 1 s (StdSimplex.single 0)).val :=
  (exists_log s).choose_spec.2

def logIncrement (s : Sing 1) : ℂ :=
  (chosenLog s (StdSimplex.single 1) - chosenLog s (StdSimplex.single 0)) / period

theorem logIncrement_eq (s : Sing 1) (L : C(Delta 1, ℂ))
    (hL : ∀ t, Complex.exp (L t) = (simplex 1 s t).val) :
    logIncrement s = (L (StdSimplex.single 1) - L (StdSimplex.single 0)) / period := by
  have hc := Complex.isCoveringMap_exp.const_of_comp
    ((chosenLog s).continuous.sub L.continuous)
    (fun a b => by
      apply Subtype.ext
      simp only [Pi.sub_apply, Complex.exp_sub, chosenLog_exp, hL]
      rw [div_self (simplex 1 s a).property, div_self (simplex 1 s b).property])
    (StdSimplex.single 1) (StdSimplex.single 0)
  change chosenLog s (StdSimplex.single 1) - L (StdSimplex.single 1) =
    chosenLog s (StdSimplex.single 0) - L (StdSimplex.single 0) at hc
  unfold logIncrement
  congr 1
  linear_combination hc

def endpointCorrection (s : Sing 1) : ℂ :=
  (Complex.log (simplex 1 s (StdSimplex.single 1)).val -
   Complex.log (simplex 1 s (StdSimplex.single 0)).val) / period

theorem exists_windingInt (s : Sing 1) :
    ∃ n : ℤ, chosenLog s (StdSimplex.single 1) =
      Complex.log (simplex 1 s (StdSimplex.single 1)).val + (n : ℂ) * period := by
  apply Complex.exp_eq_exp_iff_exists_int.mp
  rw [chosenLog_exp, Complex.exp_log (simplex 1 s (StdSimplex.single 1)).property]

def windingInt (s : Sing 1) : ℤ := (exists_windingInt s).choose
def windingQ (s : Sing 1) : ℚ := (windingInt s : ℚ)

theorem windingQ_cast (s : Sing 1) :
    (windingQ s : ℂ) = logIncrement s - endpointCorrection s := by
  have hn := (exists_windingInt s).choose_spec
  change chosenLog s (StdSimplex.single 1) = _ + (windingInt s : ℂ) * period at hn
  unfold windingQ logIncrement endpointCorrection
  push_cast
  rw [chosenLog_source, hn]
  field_simp [period_ne_zero]
  ring

theorem logIncrement_positive : logIncrement positiveCircle = 1 := by
  let L : C(Delta 1, ℂ) := ⟨fun t => period * (t.weights 1 : ℂ), by fun_prop⟩
  rw [logIncrement_eq positiveCircle L (by intro t; simpa [L, period] using (positiveCircle_param t).symm)]
  simp [L, period_ne_zero]

theorem windingQ_positive : windingQ positiveCircle = 1 := by
  have h := windingQ_cast positiveCircle
  have he : endpointCorrection positiveCircle = 0 := by
    unfold endpointCorrection
    simp only [positiveCircle, simplex, Equiv.apply_symm_apply]
    rw [positiveMap_source, positiveMap_target]
    simp
  rw [logIncrement_positive, he, sub_zero] at h
  exact_mod_cast h

def contraction (n : ℕ) : C(unitInterval × Delta n, Delta n) where
  toFun p := convexCombPair (R := ℝ) (unitInterval.symm p.1) p.1
    (unitInterval.nonneg _) (unitInterval.nonneg _) (by simp) (StdSimplex.single 0) p.2
  continuous_toFun := by
    rw [(StdSimplex.isEmbedding_toFun_comp_weights ℝ _).continuous_iff]
    unfold Function.comp
    apply continuous_pi
    intro i
    simp only [StdSimplex.weights_convexCombPair, Finsupp.coe_add,
      Finsupp.coe_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul, unitInterval.coe_symm_eq]
    fun_prop

theorem exists_log_n (n : ℕ) (s : Sing n) :
    ∃ L : C(Delta n, ℂ), ∀ t, Complex.exp (L t) = (simplex n s t).val := by
  let H : C(unitInterval × Delta n, Cstar) := (simplex n s).comp (contraction n)
  let z := Complex.log (simplex n s (StdSimplex.single 0)).val
  have h0 : ∀ a, H (0, a) = (⟨Complex.exp z, Complex.exp_ne_zero z⟩ : Cstar) := by
    intro a
    apply Subtype.ext
    simpa [H, contraction, z] using
      (Complex.exp_log (simplex n s (StdSimplex.single 0)).property).symm
  let F := Complex.isCoveringMap_exp.liftHomotopy H (.const _ z) h0
  refine ⟨⟨fun a => F (1, a), F.continuous.comp (by fun_prop)⟩, ?_⟩
  intro t
  have ht := congrArg (fun g : unitInterval × Delta n → Cstar => (g (1,t)).val)
    (Complex.isCoveringMap_exp.liftHomotopy_lifts H (.const _ z) h0)
  simpa [F, H, contraction] using ht

theorem simplex_face {n : ℕ} (s : Sing (n + 1)) (i : Fin (n + 2)) (t : Delta n) :
    simplex n ((TopCat.toSSet.obj Cstar).map (Opposite.op (SimplexCategory.δ i)) s) t =
      simplex (n+1) s (StdSimplex.map (SimplexCategory.δ i).toOrderHom t) := by
  rfl

def edge (s : Sing 2) (i : Fin 3) : Sing 1 :=
  (TopCat.toSSet.obj Cstar).map (Opposite.op (SimplexCategory.δ i)) s

def edgeMap (i : Fin 3) : C(Delta 1, Delta 2) :=
  ⟨StdSimplex.map (SimplexCategory.δ i).toOrderHom, StdSimplex.continuous_map ℝ _⟩

theorem logIncrement_triangle (s : Sing 2) :
    logIncrement (edge s 0) - logIncrement (edge s 1) + logIncrement (edge s 2) = 0 := by
  obtain ⟨L, hL⟩ := exists_log_n 2 s
  have he (i : Fin 3) := logIncrement_eq (edge s i) (L.comp (edgeMap i)) (by
    intro t
    rw [edge, simplex_face]
    exact hL _)
  rw [he 0, he 1, he 2]
  simp only [ContinuousMap.comp_apply, edgeMap, ContinuousMap.coe_mk, StdSimplex.map_single]
  norm_num [SimplexCategory.δ, Fin.succAbove]; ring

theorem edge_vertex (s : Sing 2) (i : Fin 3) (j : Fin 2) :
    simplex 1 (edge s i) (StdSimplex.single j) =
      simplex 2 s (StdSimplex.single ((SimplexCategory.δ i).toOrderHom j)) := by
  rw [edge, simplex_face, StdSimplex.map_single]

theorem correction_triangle (s : Sing 2) :
    endpointCorrection (edge s 0) - endpointCorrection (edge s 1) +
      endpointCorrection (edge s 2) = 0 := by
  unfold endpointCorrection
  have h (i : Fin 3) (j : Fin 2) := congrArg Subtype.val (edge_vertex s i j)
  rw [h 0 1, h 0 0, h 1 1, h 1 0, h 2 1, h 2 0]
  norm_num [SimplexCategory.δ, Fin.succAbove]; ring

theorem windingQ_triangle (s : Sing 2) :
    windingQ (edge s 0) - windingQ (edge s 1) + windingQ (edge s 2) = 0 := by
  apply Rat.cast_injective (α := ℂ)
  push_cast
  rw [windingQ_cast, windingQ_cast, windingQ_cast]
  linear_combination logIncrement_triangle s - correction_triangle s

def winding : cycles ℚ (TopCat.toSSet.obj Cstar) 1 := ⟨windingQ, by
  apply LinearMap.mem_ker.mpr
  funext s
  change (∑ i : Fin 3, (-1 : ℚ)^i.val * windingQ (edge s i)) = 0
  simpa [Fin.sum_univ_succ, sub_eq_add_neg, add_assoc] using windingQ_triangle s⟩

def logarithmic : cycles ℂ (TopCat.toSSet.obj Cstar) 1 := ⟨logIncrement, by
  apply LinearMap.mem_ker.mpr
  funext s
  change (∑ i : Fin 3, (-1 : ℂ)^i.val * logIncrement (edge s i)) = 0
  simpa [Fin.sum_univ_succ, sub_eq_add_neg, add_assoc] using logIncrement_triangle s⟩

def complexWinding : cycles ℂ (TopCat.toSSet.obj Cstar) 1 := ⟨fun s => (windingQ s : ℂ), by
  apply LinearMap.mem_ker.mpr
  funext s
  change (∑ i : Fin 3, (-1 : ℂ)^i.val * (windingQ (edge s i) : ℂ)) = 0
  have h := congrArg (fun q : ℚ => (q : ℂ)) (windingQ_triangle s)
  push_cast at h
  simpa [Fin.sum_univ_succ, sub_eq_add_neg, add_assoc] using h⟩

def logZeroCochain : cochains ℂ (TopCat.toSSet.obj Cstar) 0 :=
  fun s => Complex.log (simplex 0 s (StdSimplex.single 0)).val / period

theorem correction_is_differential (s : Sing 1) :
    differential ℂ (TopCat.toSSet.obj Cstar) 0 logZeroCochain s = endpointCorrection s := by
  change (∑ i : Fin 2, (-1 : ℂ)^i.val * logZeroCochain
    ((TopCat.toSSet.obj Cstar).map (Opposite.op (SimplexCategory.δ i)) s)) = _
  simp only [Fin.sum_univ_succ, Fin.val_zero, pow_zero, one_mul, Fin.val_succ,
    Fin.sum_univ_zero, add_zero]
  unfold logZeroCochain endpointCorrection
  rw [simplex_face, simplex_face]
  simp only [StdSimplex.map_single]
  norm_num [SimplexCategory.δ, Fin.succAbove]
  ring

theorem complex_class_eq :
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

theorem positive_faces :
    (TopCat.toSSet.obj Cstar).map (Opposite.op (SimplexCategory.δ (0 : Fin 2))) positiveCircle =
    (TopCat.toSSet.obj Cstar).map (Opposite.op (SimplexCategory.δ (1 : Fin 2))) positiveCircle := by
  apply (simplex 0).injective
  apply ContinuousMap.ext
  intro t
  have ht : t = StdSimplex.single 0 := Subsingleton.elim _ _
  subst t
  rw [simplex_face, simplex_face, StdSimplex.map_single, StdSimplex.map_single]
  change simplex 1 positiveCircle (StdSimplex.single 1) =
    simplex 1 positiveCircle (StdSimplex.single 0)
  simp only [positiveCircle, Equiv.apply_symm_apply]
  exact positiveMap_target.trans positiveMap_source.symm

theorem boundary_positive (K : Type) [Field K]
    (b : cochains K (TopCat.toSSet.obj Cstar) 0) :
    differential K (TopCat.toSSet.obj Cstar) 0 b positiveCircle = 0 := by
  change (∑ i : Fin 2, (-1 : K)^i.val * b
    ((TopCat.toSSet.obj Cstar).map (Opposite.op (SimplexCategory.δ i)) positiveCircle)) = 0
  simpa only [Fin.sum_univ_succ, Fin.val_zero, pow_zero, one_mul, Fin.val_succ,
    Fin.sum_univ_zero, add_zero, zero_add, pow_one, neg_mul, sub_eq_add_neg,
    show (0 : Fin 1).succ = (1 : Fin 2) from rfl] using
    sub_eq_zero.mpr (congrArg b positive_faces)

theorem winding_class_ne_zero : classOf ℚ (TopCat.toSSet.obj Cstar) 1 winding ≠ 0 := by
  intro h
  have hm := (Submodule.Quotient.mk_eq_zero (coboundaries ℚ (TopCat.toSSet.obj Cstar) 1)).mp h
  change winding.val ∈ LinearMap.range (differential ℚ (TopCat.toSSet.obj Cstar) 0) at hm
  obtain ⟨b, hb⟩ := hm
  have hh := congrArg (fun f => f positiveCircle) hb
  change differential ℚ (TopCat.toSSet.obj Cstar) 0 b positiveCircle = windingQ positiveCircle at hh
  rw [boundary_positive, windingQ_positive] at hh
  norm_num at hh

theorem logarithmic_formula (s : Sing 1) :
    ∃ L : C(Delta 1, ℂ),
      (∀ t, Complex.exp (L t) = (simplex 1 s t).val) ∧
      logarithmic.val s =
        (L (StdSimplex.single 1) - L (StdSimplex.single 0)) / period :=
  ⟨chosenLog s, chosenLog_exp s, rfl⟩

theorem complexWinding_cast : complexWinding.val = fun s => (winding.val s : ℂ) := rfl

theorem winding_normalized : winding.val positiveCircle = 1 := windingQ_positive

#print axioms positiveCircle_param
#print axioms windingQ_positive
#print axioms winding_normalized
#print axioms winding
#print axioms logarithmic
#print axioms complexWinding
#print axioms complex_class_eq
#print axioms winding_class_ne_zero
#print axioms exists_log_n
#print axioms logarithmic_formula
#print axioms complexWinding_cast
end
end CstarProposal
