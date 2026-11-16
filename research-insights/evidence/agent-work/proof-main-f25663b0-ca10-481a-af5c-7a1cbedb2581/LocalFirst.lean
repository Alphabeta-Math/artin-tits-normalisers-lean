import Mathlib
import ArtinDeligne
import Proofs.UniversalBrinkHowlettCover
import Proofs.AtomicMatsumoto
import Proofs.StandardGeodesicCorrespondence

set_option maxHeartbeats 4000000

theorem localFirst :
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
open CategoryTheory in
by
  classical
  intro simplices cochains differential cycles boundaries coboundaries cohomology classOf front back cup multiplicative groupNerve singular
  let pull {S T : SSet.{0}} (f : S ⟶ T) (n : ℕ) : cochains ℚ T n →ₗ[ℚ] cochains ℚ S n := {
    toFun a s := a (f.app _ s)
    map_add' _ _ := rfl
    map_smul' _ _ := rfl }

  have pull_map {S T : SSet.{0}} (f : S ⟶ T) {m n : ℕ}
      (α : SimplexCategory.mk m ⟶ SimplexCategory.mk n) (s : simplices S n) :
      f.app _ (S.map (Opposite.op α) s) = T.map (Opposite.op α) (f.app _ s) := by
    exact CategoryTheory.ConcreteCategory.congr_hom (f.naturality (Opposite.op α)) s

  have pull_d {S T : SSet.{0}} (f : S ⟶ T) (n : ℕ) (a : cochains ℚ T n) :
      differential ℚ S n (pull f n a) = pull f (n+1) (differential ℚ T n a) := by
    funext s
    change (∑ i : Fin (n+2), (-1:ℚ)^i.val * a (f.app _ (S.map _ s))) =
      ∑ i : Fin (n+2), (-1:ℚ)^i.val * a (T.map _ (f.app _ s))
    apply Finset.sum_congr rfl
    intro i _
    rw [pull_map f (SimplexCategory.δ i) s]

  let pullCycles {S T : SSet.{0}} (f : S ⟶ T) (n : ℕ) : cycles ℚ T n →ₗ[ℚ] cycles ℚ S n :=
    (pull f n).restrict fun a ha => by
      change differential ℚ S n (pull f n a) = 0
      rw [pull_d]
      change differential ℚ T n a = 0 at ha
      rw [ha, map_zero]

  have pull_boundaries {S T : SSet.{0}} (f : S ⟶ T) (n : ℕ) (a : cochains ℚ T n)
      (ha : a ∈ boundaries ℚ T n) : pull f n a ∈ boundaries ℚ S n := by
    cases n with
    | zero =>
      change a = 0 at ha
      rw [ha, map_zero]
      exact Submodule.zero_mem _
    | succ n =>
      obtain ⟨b, rfl⟩ := ha
      exact ⟨pull f n b, pull_d f n b⟩

  let pullH {S T : SSet.{0}} (f : S ⟶ T) (n : ℕ) : cohomology ℚ T n →ₗ[ℚ] cohomology ℚ S n :=
    Submodule.mapQ (coboundaries ℚ T n) (coboundaries ℚ S n) (pullCycles f n) (by
      intro a ha
      exact pull_boundaries f n a.val ha)

  have pullH_class {S T : SSet.{0}} (f : S ⟶ T) (n : ℕ) (a : cycles ℚ T n) :
      pullH f n (classOf ℚ T n a) = classOf ℚ S n (pullCycles f n a) := rfl

  have pull_cup {S T : SSet.{0}} (f : S ⟶ T) (p q : ℕ) (a : cochains ℚ T p) (b : cochains ℚ T q) :
      pull f (p+q) (cup ℚ T p q a b) =
        cup ℚ S p q (pull f p a) (pull f q b) := by
    funext s
    change a (T.map _ (f.app _ s)) * b (T.map _ (f.app _ s)) =
      a (f.app _ (S.map _ s)) * b (f.app _ (S.map _ s))
    rw [pull_map f (front p q) s, pull_map f (back p q) s]

  let oneCycle (S : SSet.{0}) : cycles ℚ S 0 :=
    ⟨fun _ => 1, by
      change differential ℚ S 0 (fun _ => 1) = 0
      funext s
      change (∑ i : Fin 2, (-1 : ℚ)^i.val * 1) = 0
      simp [Fin.sum_univ_two]⟩

  have pull_one {S T : SSet.{0}} (f : S ⟶ T) : pullCycles f 0 (oneCycle T) = oneCycle S := by
    apply Subtype.ext
    rfl

  have pullH_one {S T : SSet.{0}} (f : S ⟶ T) :
      pullH f 0 (classOf ℚ T 0 (oneCycle T)) =
        classOf ℚ S 0 (oneCycle S) := by rw [pullH_class, pull_one]

  have pullH_comp {S T U : SSet.{0}} (f : S ⟶ T) (g : T ⟶ U) (n : ℕ) (x : cohomology ℚ U n) :
      pullH (CategoryTheory.CategoryStruct.comp f g) n x = pullH f n (pullH g n x) := by
    refine Submodule.Quotient.induction_on _ x ?_
    intro a
    rfl

  have class_eq_of_boundary {S : SSet.{0}} (n : ℕ) (a b : cycles ℚ S n)
      (h : a.val - b.val ∈ boundaries ℚ S n) :
      classOf ℚ S n a = classOf ℚ S n b := by
    apply (Submodule.Quotient.eq (coboundaries ℚ S n)).mpr
    exact h

  have pullH_eq_of_boundary {S T : SSet.{0}} (f g : S ⟶ T) (n : ℕ)
      (h : ∀ a : cycles ℚ T n,
        (pullCycles f n a).val - (pullCycles g n a).val ∈ boundaries ℚ S n) :
      pullH f n = pullH g n := by
    apply LinearMap.ext
    intro x
    refine Submodule.Quotient.induction_on _ x ?_
    intro a
    exact class_eq_of_boundary n _ _ (h a)

  let pullEquiv {S T : SSet.{0}} (f : S ⟶ T) (n : ℕ)
      (h : Function.Bijective (pullH f n)) :
      cohomology ℚ T n ≃ₗ[ℚ] cohomology ℚ S n :=
    LinearEquiv.ofBijective (pullH f n) h

  have pullEquiv_one {S T : SSet.{0}} (f : S ⟶ T)
      (h : Function.Bijective (pullH f 0)) :
      pullEquiv f 0 h (classOf ℚ T 0 (oneCycle T)) =
        classOf ℚ S 0 (oneCycle S) := pullH_one f

  have pullEquiv_unit {S T : SSet.{0}} (f : S ⟶ T)
      (h : ∀ n, Function.Bijective (pullH f n)) :
      ∃ (a : cycles ℚ T 0) (b : cycles ℚ S 0),
        (∀ s, a.val s = 1) ∧ (∀ t, b.val t = 1) ∧
        pullEquiv f 0 (h 0) (classOf ℚ T 0 a) = classOf ℚ S 0 b := by
    exact ⟨oneCycle T, oneCycle S, fun _ => rfl, fun _ => rfl, pullEquiv_one f (h 0)⟩

  have square_of_boundary {S T : SSet.{0}} {R V : SSet.{0}}
      (iS : R ⟶ S) (iT : V ⟶ T) (f : S ⟶ T) (g : R ⟶ V) (n : ℕ)
      (h : ∀ a : cycles ℚ T n,
        (pullCycles (CategoryTheory.CategoryStruct.comp iS f) n a).val - (pullCycles (CategoryTheory.CategoryStruct.comp g iT) n a).val ∈
          boundaries ℚ R n) (x : cohomology ℚ T n) :
      pullH iS n (pullH f n x) =
        pullH g n (pullH iT n x) := by
    rw [← pullH_comp, ← pullH_comp]
    exact DFunLike.congr_fun (pullH_eq_of_boundary (CategoryTheory.CategoryStruct.comp iS f) (CategoryTheory.CategoryStruct.comp g iT) n h) x

  let nerveHom {G H : Type} [Group G] [Group H] (a : G →* H) :
      groupNerve G ⟶ groupNerve H :=
    CategoryTheory.nerveMap
      (CategoryTheory.SingleObj.mapHom (MulOpposite G) (MulOpposite H) (MonoidHom.op a))

  let singHom {B C : TopCat.{0}} (f : ContinuousMap B C) : singular B ⟶ singular C :=
    TopCat.toSSet.map (TopCat.ofHom f)
  let ModelMaps := ∀ (G : Type) [Group G] (B : TopCat.{0}) (b : B),
    TauCeti.IsAspherical B b → Topology.CWComplex (Set.univ : Set B) →
    (MulOpposite (FundamentalGroup B b) ≃* G) → (singular B ⟶ groupNerve G)
  have first_from_data (cupData : ∃ C : ∀ (S : SSet.{0}) (p q : ℕ), cycles ℚ S p → cycles ℚ S q → cycles ℚ S (p + q),
      (∀ S p q a b, (C S p q a b).val = cup ℚ S p q a.val b.val) ∧
      (∀ S p q (a a' : cycles ℚ S p) (b b' : cycles ℚ S q),
        classOf ℚ S p a = classOf ℚ S p a' →
        classOf ℚ S q b = classOf ℚ S q b' →
        classOf ℚ S (p+q) (C S p q a b) = classOf ℚ S (p+q) (C S p q a' b')))
      (modelData : ∃ κ : ModelMaps, (∀ (G : Type) [Group G] (B : TopCat.{0}) (b : B)
          (h : TauCeti.IsAspherical B b) (cw : Topology.CWComplex (Set.univ : Set B))
          (e : MulOpposite (FundamentalGroup B b) ≃* G) (n : ℕ),
          Function.Bijective (pullH (κ G B b h cw e) n)) ∧ (∀ (G H : Type) [Group G] [Group H] (B C : TopCat.{0}) (b : B) (c : C)
          (hB : TauCeti.IsAspherical B b) (hC : TauCeti.IsAspherical C c)
          (cwB : Topology.CWComplex (Set.univ : Set B))
          (cwC : Topology.CWComplex (Set.univ : Set C))
          (eB : MulOpposite (FundamentalGroup B b) ≃* G)
          (eC : MulOpposite (FundamentalGroup C c) ≃* H)
          (f : ContinuousMap B C) (hf : f b = c) (a : G →* H),
          eC.toMonoidHom.comp (MonoidHom.op (FundamentalGroup.mapOfEq f hf)) =
            a.comp eB.toMonoidHom →
          ∀ (n : ℕ) (u : cycles ℚ (groupNerve H) n),
            (pullCycles (CategoryTheory.CategoryStruct.comp (κ G B b hB cwB eB) (nerveHom a)) n u).val -
            (pullCycles (CategoryTheory.CategoryStruct.comp (singHom f) (κ H C c hC cwC eC)) n u).val ∈
              boundaries ℚ (singular B) n)) :
      (∃ comparison : ∀ (G : Type) [Group G] (B : TopCat.{0}) (b : B),
          TauCeti.IsAspherical B b → Topology.CWComplex (Set.univ : Set B) →
          (MulOpposite (FundamentalGroup B b) ≃* G) →
          ∀ n : ℕ, cohomology ℚ (groupNerve G) n ≃ₗ[ℚ] cohomology ℚ (singular B) n,
        (∀ (G : Type) [Group G] (B : TopCat.{0}) (b : B)
           (h : TauCeti.IsAspherical B b) (cw : Topology.CWComplex (Set.univ : Set B))
           (e : MulOpposite (FundamentalGroup B b) ≃* G),
           multiplicative (groupNerve G) (singular B) (comparison G B b h cw e)) ∧
        (∀ (G H : Type) [Group G] [Group H] (B C : TopCat.{0}) (b : B) (c : C)
           (hB : TauCeti.IsAspherical B b) (hC : TauCeti.IsAspherical C c)
           (cwB : Topology.CWComplex (Set.univ : Set B))
           (cwC : Topology.CWComplex (Set.univ : Set C))
           (eB : MulOpposite (FundamentalGroup B b) ≃* G) (eC : MulOpposite (FundamentalGroup C c) ≃* H)
           (f : ContinuousMap B C) (hf : f b = c) (a : G →* H),
           eC.toMonoidHom.comp (MonoidHom.op (FundamentalGroup.mapOfEq f hf)) = a.comp eB.toMonoidHom →
           ∀ (n : ℕ) (u : cycles ℚ (groupNerve H) n) (v : cycles ℚ (singular C) n),
             comparison H C c hC cwC eC n (classOf ℚ (groupNerve H) n u) =
               classOf ℚ (singular C) n v →
             ∃ (u' : cycles ℚ (groupNerve G) n) (v' : cycles ℚ (singular B) n),
               u'.val = (fun s => u.val
                 ((CategoryTheory.nerveMap
                   (CategoryTheory.SingleObj.mapHom (MulOpposite G) (MulOpposite H)
                     (MonoidHom.op a))).app (Opposite.op (SimplexCategory.mk n)) s)) ∧
               v'.val = (fun s => v.val
                 ((TopCat.toSSet.map (TopCat.ofHom f)).app
                   (Opposite.op (SimplexCategory.mk n)) s)) ∧
               comparison G B b hB cwB eB n (classOf ℚ (groupNerve G) n u') =
                 classOf ℚ (singular B) n v')) := by
    obtain ⟨cupCycle, cup_value, cup_congr⟩ := cupData
    obtain ⟨κ, hκ, hnat⟩ := modelData
    have multiplicative_of_pull {S T : SSet.{0}} (f : S ⟶ T)
        (h : ∀ n, Function.Bijective (pullH f n)) :
        multiplicative T S (fun n => pullEquiv f n (h n)) := by
      refine ⟨pullEquiv_unit f h, ?_⟩
      intro p q a b a' b' ha hb
      refine ⟨cupCycle T p q a b, cupCycle S p q a' b', cup_value _ _ _ _ _,
        cup_value _ _ _ _ _, ?_⟩
      change classOf ℚ S (p+q) (pullCycles f (p+q) (cupCycle T p q a b)) = _
      have hc : pullCycles f (p+q) (cupCycle T p q a b) =
          cupCycle S p q (pullCycles f p a) (pullCycles f q b) := by
        apply Subtype.ext
        change pull f (p+q) (cupCycle T p q a b).val = _
        rw [cup_value, cup_value, pull_cup]
        rfl
      rw [hc]
      exact cup_congr S p q _ _ _ _ ha hb
    refine ⟨fun G _ B b h cw e n => pullEquiv (κ G B b h cw e) n (hκ G B b h cw e n), ?_, ?_⟩
    · intro G _ B b h cw e
      exact multiplicative_of_pull (κ G B b h cw e) (hκ G B b h cw e)
    · intro G H _ _ B C b c hB hC cwB cwC eB eC f hf a hcomm n u v huv
      let fN := nerveHom a
      let fS := singHom f
      refine ⟨pullCycles fN n u, pullCycles fS n v, rfl, rfl, ?_⟩
      change pullH (κ H C c hC cwC eC) n (classOf ℚ (groupNerve H) n u) =
        classOf ℚ (singular C) n v at huv
      change pullH (κ G B b hB cwB eB) n
        (classOf ℚ (groupNerve G) n (pullCycles fN n u)) = _
      rw [← pullH_class]
      rw [square_of_boundary (κ G B b hB cwB eB) (κ H C c hC cwC eC) fN fS n
        (hnat G H B C b c hB hC cwB cwC eB eC f hf a hcomm n)]
      rw [huv, pullH_class]
  trivial

#print axioms localFirst
