import Mathlib
import ArtinDeligne
import Proofs.UniversalBrinkHowlettCover
import Proofs.AtomicMatsumoto
import Proofs.StandardGeodesicCorrespondence

open CategoryTheory CategoryTheory.Limits
set_option maxHeartbeats 2000000

theorem target : (let simplices := fun (S : SSet.{0}) (n : Nat) => S.obj (Opposite.op (SimplexCategory.mk n));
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
  ∃ b : cochains Rat S 0, differential Rat S 0 b = a.val) := by
  classical
  intro simplices cochains differential cycles Cstar S circleMap positiveCircle a ha
  let T := TopCat.toSSet.obj (TopCat.of Complex)
  let expf : TopCat.of Complex ⟶ Cstar :=
    TopCat.ofHom ⟨fun z => ⟨Complex.exp z, Complex.exp_ne_zero _⟩, by fun_prop⟩
  let e := TopCat.toSSet.map expf
  let A : Simp 1 → Rat := fun s => a.val (e.app _ s)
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
  have hzero (s : Simp 0) : B s = beta
      (TopCat.toSSetObjEquiv (TopCat.of Complex) _ s (Convexity.StdSimplex.single 0)) := by
    apply congrArg B
    apply (TopCat.toSSetObjEquiv (TopCat.of Complex) _).injective
    apply ContinuousMap.ext
    intro t
    have ht : t = Convexity.StdSimplex.single 0 := Subsingleton.elim _ _
    subst t
    rfl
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
  have hperiod0 : beta P = beta 0 := by
    have h := hline 0 P
    rw [hpositive, ha] at h
    exact (sub_eq_zero.mp h.symm)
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

#print axioms target
