import Mathlib
import ArtinDeligne
import Proofs.UniversalBrinkHowlettCover
import Proofs.AtomicMatsumoto
import Proofs.StandardGeodesicCorrespondence

set_option maxHeartbeats 4000000

theorem localScalar :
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
True :=
by
  classical
  intro simplices cochains differential cycles boundaries coboundaries cohomology classOf front back cup multiplicative groupNerve singular
  let castCochain (S : SSet.{0}) (n : ℕ) :
      cochains ℚ S n →ₗ[ℚ] cochains ℂ S n := {
    toFun a s := (a s : ℂ)
    map_add' a b := by ext s; change ((a s + b s : ℚ) : ℂ) = _; exact Rat.cast_add _ _
    map_smul' r a := by ext s; change ((r * a s : ℚ) : ℂ) = (r : ℂ) * (a s : ℂ); exact Rat.cast_mul _ _ }

  have differential_cast (S : SSet.{0}) (n : ℕ) (a : cochains ℚ S n) :
      differential ℂ S n (castCochain S n a) =
        castCochain S (n + 1) (differential ℚ S n a) := by
    ext s
    simp [differential, castCochain]

  let castCycle (S : SSet.{0}) (n : ℕ) :
      cycles ℚ S n →ₗ[ℚ] cycles ℂ S n := {
    toFun a := ⟨castCochain S n a, by
      rw [LinearMap.mem_ker, differential_cast]
      have ha : differential ℚ S n a = 0 := a.property
      rw [ha, map_zero]⟩
    map_add' a b := by apply Subtype.ext; funext s; change (((a.val s + b.val s) : ℚ) : ℂ) = _; exact Rat.cast_add _ _
    map_smul' r a := by apply Subtype.ext; funext s; change ((r * a.val s : ℚ) : ℂ) = (r : ℂ) * (a.val s : ℂ); exact Rat.cast_mul _ _ }

  have cast_boundary (S : SSet.{0}) (n : ℕ) (a : cochains ℚ S n)
      (ha : a ∈ boundaries ℚ S n) :
      castCochain S n a ∈ boundaries ℂ S n := by
    cases n with
    | zero =>
      have h : a = 0 := ha
      simp [h, boundaries]
    | succ m =>
      obtain ⟨c, rfl⟩ := ha
      exact ⟨castCochain S m c, differential_cast S m c⟩

  let castClass (S : SSet.{0}) (n : ℕ) :
      cohomology ℚ S n →ₗ[ℚ] cohomology ℂ S n :=
    (coboundaries ℚ S n).liftQ
      (((classOf ℂ S n).restrictScalars ℚ).comp (castCycle S n)) (by
        intro a ha
        apply (Submodule.Quotient.mk_eq_zero _).mpr
        exact cast_boundary S n a ha)

  have castClass_classOf (S : SSet.{0}) (n : ℕ) (a : cycles ℚ S n) :
      castClass S n (classOf ℚ S n a) = classOf ℂ S n (castCycle S n a) := rfl

  let extensionMap (S : SSet.{0}) (n : ℕ) :
      TensorProduct ℚ ℂ (cohomology ℚ S n) →ₗ[ℂ] cohomology ℂ S n :=
    (castClass S n).liftBaseChange ℂ

  have extensionMap_tmul (S : SSet.{0}) (n : ℕ)
      (z : ℂ) (a : cycles ℚ S n) :
      extensionMap S n (TensorProduct.tmul ℚ z (classOf ℚ S n a)) =
        z • classOf ℂ S n (castCycle S n a) := rfl

  let extensionEquiv (S : SSet.{0}) (n : ℕ)
      (h : Function.Bijective (extensionMap S n)) :
      TensorProduct ℚ ℂ (cohomology ℚ S n) ≃ₗ[ℂ] cohomology ℂ S n :=
    LinearEquiv.ofBijective (extensionMap S n) h

  have representative_identity (S : SSet.{0})
      (h : ∀ n, Function.Bijective (extensionMap S n)) :
      ∃ extension : ∀ n, TensorProduct ℚ ℂ (cohomology ℚ S n) ≃ₗ[ℂ] cohomology ℂ S n,
        ∀ (n : ℕ) (a : cycles ℚ S n), ∃ b : cycles ℂ S n,
          b.val = (fun s => (a.val s : ℂ)) ∧
          ∀ z : ℂ, extension n (TensorProduct.tmul ℚ z (classOf ℚ S n a)) =
            z • classOf ℂ S n b := by
    refine ⟨fun n => extensionEquiv S n (h n), ?_⟩
    intro n a
    exact ⟨castCycle S n a, rfl, fun _ => rfl⟩

  trivial

#print axioms localScalar
