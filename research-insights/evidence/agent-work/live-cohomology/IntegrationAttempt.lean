import Mathlib
import ArtinDeligne
import Proofs.UniversalBrinkHowlettCover
import Proofs.AtomicMatsumoto
import Proofs.StandardGeodesicCorrespondence

set_option maxHeartbeats 4000000

theorem integrationAttempt :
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
           classOf ℚ (singular B) n v')) ∧
(∀ X : TopCat.{0},
  (∃ (K : TopCat.{0}) (cw : Topology.CWComplex (Set.univ : Set K)),
    letI := cw;
    Topology.CWComplex.Finite (Set.univ : Set K) ∧
      Nonempty (ContinuousMap.HomotopyEquiv K X)) →
  (∀ n : ℕ, FiniteDimensional ℚ (cohomology ℚ (singular X) n)) ∧
  (∃ N : ℕ, ∀ n : ℕ, N ≤ n → Subsingleton (cohomology ℚ (singular X) n)) ∧
  (∃ extension : ∀ n : ℕ,
      TensorProduct ℚ ℂ (cohomology ℚ (singular X) n) ≃ₗ[ℂ]
        cohomology ℂ (singular X) n,
    ∀ (n : ℕ) (a : cycles ℚ (singular X) n),
      ∃ b : cycles ℂ (singular X) n,
        b.val = (fun s => (a.val s : ℂ)) ∧
        ∀ z : ℂ,
          extension n (TensorProduct.tmul ℚ z (classOf ℚ (singular X) n a)) =
            z • classOf ℂ (singular X) n b)) ∧
(let Cstar := TopCat.of { z : ℂ // z ≠ 0 };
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
  -- STATUS: integration below is proved conditional on four displayed open
  -- obligations. The full endpoint is not claimed proved. Three substantial
  -- standalone prerequisites are requested separately; cup descent stays local.
  -- Alphabeta Math, Research insight 01, argument step 1 motivates pullback
  -- from a single classifying-map family; step 2 requires actual finite-CW
  -- data and coefficient compatibility. An additive comparison alone does not
  -- supply cup compatibility. Source: https://alphabetamath.cc/research-portal/
  -- artin-tits-normalisers-2509-21915/open-questions-and-potential-solutions .
  -- No literature defect is asserted or silently repaired here. The missing
  -- formal suppliers are proof obligations, not evidence of a source defect.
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
  have finish
      (cupData : ∃ C : ∀ (S : SSet.{0}) (p q : ℕ), cycles ℚ S p → cycles ℚ S q → cycles ℚ S (p + q),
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
                    boundaries ℚ (singular B) n))
      (finiteInput : ∀ X : TopCat.{0},
          (∃ (K : TopCat.{0}) (cw : Topology.CWComplex (Set.univ : Set K)),
            letI := cw;
            Topology.CWComplex.Finite (Set.univ : Set K) ∧
              Nonempty (ContinuousMap.HomotopyEquiv K X)) →
          (∀ n : ℕ, FiniteDimensional ℚ (cohomology ℚ (singular X) n)) ∧
          (∃ N : ℕ, ∀ n : ℕ, N ≤ n → Subsingleton (cohomology ℚ (singular X) n)) ∧
          (∀ n : ℕ, Function.Bijective (extensionMap (singular X) n)))
      (evalExact : ∀ (a : cycles ℚ (singular (TopCat.of {z : ℂ // z ≠ 0})) 1),
          (a.val ((TopCat.toSSetObjEquiv (TopCat.of {z : ℂ // z ≠ 0})
            (Opposite.op (SimplexCategory.mk 1))).symm
            ⟨fun t => ⟨Complex.exp ((2 * (Real.pi : ℂ) * Complex.I) * (t.weights 1 : ℂ)),
              Complex.exp_ne_zero _⟩, by fun_prop⟩) = 0) →
          ∃ b : cochains ℚ (singular (TopCat.of {z : ℂ // z ≠ 0})) 0,
            differential ℚ (singular (TopCat.of {z : ℂ // z ≠ 0})) 0 b = a.val)
      : (∃ comparison : ∀ (G : Type) [Group G] (B : TopCat.{0}) (b : B),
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
                 classOf ℚ (singular B) n v')) ∧
      (∀ X : TopCat.{0},
        (∃ (K : TopCat.{0}) (cw : Topology.CWComplex (Set.univ : Set K)),
          letI := cw;
          Topology.CWComplex.Finite (Set.univ : Set K) ∧
            Nonempty (ContinuousMap.HomotopyEquiv K X)) →
        (∀ n : ℕ, FiniteDimensional ℚ (cohomology ℚ (singular X) n)) ∧
        (∃ N : ℕ, ∀ n : ℕ, N ≤ n → Subsingleton (cohomology ℚ (singular X) n)) ∧
        (∃ extension : ∀ n : ℕ,
            TensorProduct ℚ ℂ (cohomology ℚ (singular X) n) ≃ₗ[ℂ]
              cohomology ℂ (singular X) n,
          ∀ (n : ℕ) (a : cycles ℚ (singular X) n),
            ∃ b : cycles ℂ (singular X) n,
              b.val = (fun s => (a.val s : ℂ)) ∧
              ∀ z : ℂ,
                extension n (TensorProduct.tmul ℚ z (classOf ℚ (singular X) n a)) =
                  z • classOf ℂ (singular X) n b)) ∧
      (let Cstar := TopCat.of { z : ℂ // z ≠ 0 };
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
                 (2 * (Real.pi : ℂ) * Complex.I))) := by
    refine And.intro (first_from_data cupData modelData) (And.intro ?_ ?_)
    · intro X hX
      obtain ⟨hfin, hzero, hext⟩ := finiteInput X hX
      exact ⟨hfin, hzero, representative_identity (singular X) hext⟩
    · have exactness : ∀ a : cycles ℚ (singular Cstar) 1,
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
  refine finish ?_ ?_ ?_ ?_
