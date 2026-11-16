import ArtinDeligne
import Proofs.UniversalBrinkHowlettCover
import Proofs.AtomicMatsumoto
import Proofs.StandardGeodesicCorrespondence
import Mathlib.Algebra.Group.Equiv.Opposite
import Mathlib.AlgebraicTopology.SingularSet
import Mathlib.LinearAlgebra.Quotient.Basic
import Mathlib.Topology.CWComplex.Classical.Basic

open CategoryTheory
noncomputable section
namespace FirstConjunct
abbrev simplices := fun (S : SSet.{0}) (n : ℕ) => S.obj (Opposite.op (SimplexCategory.mk n))
abbrev cochains := fun (K : Type) (S : SSet.{0}) (n : ℕ) => simplices S n → K
abbrev differential := fun (K : Type) [Field K] (S : SSet.{0}) (n : ℕ) =>
  ({ toFun := fun a s => Finset.univ.sum (fun i : Fin (n + 2) =>
       (-1 : K) ^ i.val * a (S.map (Opposite.op (SimplexCategory.δ i)) s))
     map_add' := by dsimp only [cochains]; intros a b; funext s; change (Finset.univ.sum (fun i : Fin (n + 2) => (-1 : K) ^ i.val * (a (S.map (Opposite.op (SimplexCategory.δ i)) s) + b (S.map (Opposite.op (SimplexCategory.δ i)) s)))) = _; simp only [mul_add, Finset.sum_add_distrib]; rfl
     map_smul' := by dsimp only [cochains]; intros r a; funext s; change (Finset.univ.sum (fun i : Fin (n + 2) => (-1 : K) ^ i.val * (r * a (S.map (Opposite.op (SimplexCategory.δ i)) s)))) = r * _; rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intros i hi; exact mul_left_comm _ _ _ } :
    cochains K S n →ₗ[K] cochains K S (n + 1))
abbrev cycles := fun (K : Type) [Field K] (S : SSet.{0}) (n : ℕ) =>
  LinearMap.ker (differential K S n)
abbrev boundaries := fun (K : Type) [Field K] (S : SSet.{0}) (n : ℕ) =>
  (match n with
   | 0 => (⊥ : Submodule K (cochains K S 0))
   | m + 1 => LinearMap.range (differential K S m) : Submodule K (cochains K S n))
abbrev coboundaries := fun (K : Type) [Field K] (S : SSet.{0}) (n : ℕ) =>
  Submodule.comap (Submodule.subtype (cycles K S n)) (boundaries K S n)
abbrev cohomology := fun (K : Type) [Field K] (S : SSet.{0}) (n : ℕ) =>
  (cycles K S n) ⧸ (coboundaries K S n)
abbrev classOf := fun (K : Type) [Field K] (S : SSet.{0}) (n : ℕ) =>
  Submodule.mkQ (coboundaries K S n)
abbrev front := fun (p q : ℕ) => SimplexCategory.mkHom
  ({ toFun := fun i : Fin (p + 1) => (⟨i.val, by omega⟩ : Fin (p + q + 1))
     monotone' := by intros i j h; exact h } : Fin (p + 1) →o Fin (p + q + 1))
abbrev back := fun (p q : ℕ) => SimplexCategory.mkHom
  ({ toFun := fun i : Fin (q + 1) => (⟨p + i.val, by omega⟩ : Fin (p + q + 1))
     monotone' := by intros i j h; exact Nat.add_le_add_left h p } :
      Fin (q + 1) →o Fin (p + q + 1))
abbrev cup := fun (K : Type) [Field K] (S : SSet.{0}) (p q : ℕ)
  (a : cochains K S p) (b : cochains K S q) =>
  fun s : simplices S (p + q) =>
    a (S.map (Opposite.op (front p q)) s) * b (S.map (Opposite.op (back p q)) s)
abbrev multiplicative := fun (S T : SSet.{0})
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
      e (p + q) (classOf ℚ S (p + q) c) = classOf ℚ T (p + q) c')
abbrev groupNerve := fun (G : Type) [Group G] =>
  CategoryTheory.nerve (CategoryTheory.SingleObj (MulOpposite G))
abbrev singular := fun (X : TopCat.{0}) => TopCat.toSSet.obj X

variable {K : Type} [Field K] {S T U : SSet.{0}}

/-- Precomposition with a simplicial map, in the literal endpoint cochains. -/
def pull (f : S ⟶ T) (n : ℕ) : cochains K T n →ₗ[K] cochains K S n where
  toFun a s := a (f.app _ s)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

lemma pull_map (f : S ⟶ T) {m n : ℕ}
    (α : SimplexCategory.mk m ⟶ SimplexCategory.mk n) (s : simplices S n) :
    f.app _ (S.map (Opposite.op α) s) = T.map (Opposite.op α) (f.app _ s) := by
  exact ConcreteCategory.congr_hom (f.naturality (Opposite.op α)) s

lemma pull_d (f : S ⟶ T) (n : ℕ) (a : cochains K T n) :
    differential K S n (pull f n a) = pull f (n+1) (differential K T n a) := by
  funext s
  change (∑ i : Fin (n+2), (-1:K)^i.val * a (f.app _ (S.map _ s))) =
    ∑ i : Fin (n+2), (-1:K)^i.val * a (T.map _ (f.app _ s))
  apply Finset.sum_congr rfl
  intro i _
  rw [pull_map f (SimplexCategory.δ i) s]

def pullCycles (f : S ⟶ T) (n : ℕ) : cycles K T n →ₗ[K] cycles K S n :=
  (pull f n).restrict fun a ha => by
    change differential K S n (pull f n a) = 0
    rw [pull_d]
    change differential K T n a = 0 at ha
    rw [ha, map_zero]

lemma pull_boundaries (f : S ⟶ T) (n : ℕ) (a : cochains K T n)
    (ha : a ∈ boundaries K T n) : pull f n a ∈ boundaries K S n := by
  cases n with
  | zero =>
    change a = 0 at ha
    rw [ha, map_zero]
    exact Submodule.zero_mem _
  | succ n =>
    obtain ⟨b, rfl⟩ := ha
    exact ⟨pull f n b, pull_d f n b⟩

def pullH (f : S ⟶ T) (n : ℕ) : cohomology K T n →ₗ[K] cohomology K S n :=
  Submodule.mapQ (coboundaries K T n) (coboundaries K S n) (pullCycles f n) (by
    intro a ha
    exact pull_boundaries f n a.val ha)

@[simp] lemma pullH_class (f : S ⟶ T) (n : ℕ) (a : cycles K T n) :
    pullH (K := K) f n (classOf K T n a) = classOf K S n (pullCycles f n a) := rfl

lemma pull_cup (f : S ⟶ T) (p q : ℕ) (a : cochains K T p) (b : cochains K T q) :
    pull f (p+q) (cup K T p q a b) =
      cup K S p q (pull f p a) (pull f q b) := by
  funext s
  change a (T.map _ (f.app _ s)) * b (T.map _ (f.app _ s)) =
    a (f.app _ (S.map _ s)) * b (f.app _ (S.map _ s))
  rw [pull_map f (front p q) s, pull_map f (back p q) s]

def oneCycle (S : SSet.{0}) : cycles K S 0 :=
  ⟨fun _ => 1, by
    change differential K S 0 (fun _ => 1) = 0
    funext s
    change (∑ i : Fin 2, (-1 : K)^i.val * 1) = 0
    simp [Fin.sum_univ_two]⟩

lemma pull_one (f : S ⟶ T) : pullCycles (K := K) f 0 (oneCycle T) = oneCycle S := by
  apply Subtype.ext
  rfl

lemma pullH_one (f : S ⟶ T) :
    pullH (K := K) f 0 (classOf K T 0 (oneCycle T)) =
      classOf K S 0 (oneCycle S) := by rw [pullH_class, pull_one]

lemma pullH_id (n : ℕ) (x : cohomology K S n) : pullH (K := K) (𝟙 S) n x = x := by
  refine Submodule.Quotient.induction_on _ x ?_
  intro a
  rfl

lemma pullH_comp (f : S ⟶ T) (g : T ⟶ U) (n : ℕ) (x : cohomology K U n) :
    pullH (K := K) (f ≫ g) n x = pullH (K := K) f n (pullH (K := K) g n x) := by
  refine Submodule.Quotient.induction_on _ x ?_
  intro a
  rfl

/-- An elementary final step for naturality, once a cohomology square is proved. -/
lemma naturality_representatives (f : S ⟶ T) {R V : SSet.{0}} (g : R ⟶ V)
    (n : ℕ) (eS : cohomology K S n ≃ₗ[K] cohomology K R n)
    (eT : cohomology K T n ≃ₗ[K] cohomology K V n)
    (square : ∀ x, eS (pullH (K := K) f n x) = pullH (K := K) g n (eT x))
    (u : cycles K T n) (v : cycles K V n)
    (huv : eT (classOf K T n u) = classOf K V n v) :
    ∃ (u' : cycles K S n) (v' : cycles K R n),
      u'.val = (fun s => u.val (f.app _ s)) ∧
      v'.val = (fun s => v.val (g.app _ s)) ∧
      eS (classOf K S n u') = classOf K R n v' := by
  refine ⟨pullCycles f n u, pullCycles g n v, rfl, rfl, ?_⟩
  rw [← pullH_class, square, huv, pullH_class]

/-- Equality can be checked by an explicit boundary difference. -/
lemma class_eq_of_boundary (n : ℕ) (a b : cycles K S n)
    (h : a.val - b.val ∈ boundaries K S n) :
    classOf K S n a = classOf K S n b := by
  apply (Submodule.Quotient.eq (coboundaries K S n)).mpr
  exact h

/-- The quotient-level consequence of a cochain homotopy on cycles. -/
lemma pullH_eq_of_boundary (f g : S ⟶ T) (n : ℕ)
    (h : ∀ a : cycles K T n,
      (pullCycles f n a).val - (pullCycles g n a).val ∈ boundaries K S n) :
    pullH (K := K) f n = pullH (K := K) g n := by
  apply LinearMap.ext
  intro x
  refine Submodule.Quotient.induction_on _ x ?_
  intro a
  exact class_eq_of_boundary n _ _ (h a)

/-- Packaging a proved bijectivity theorem introduces no separate choices of inverses. -/
def pullEquiv (f : S ⟶ T) (n : ℕ)
    (h : Function.Bijective (pullH (K := K) f n)) :
    cohomology K T n ≃ₗ[K] cohomology K S n :=
  LinearEquiv.ofBijective (pullH (K := K) f n) h

lemma pullEquiv_one (f : S ⟶ T)
    (h : Function.Bijective (pullH (K := K) f 0)) :
    pullEquiv f 0 h (classOf K T 0 (oneCycle T)) =
      classOf K S 0 (oneCycle S) := pullH_one f

lemma pullEquiv_unit (f : S ⟶ T)
    (h : ∀ n, Function.Bijective (pullH (K := ℚ) f n)) :
    ∃ (a : cycles ℚ T 0) (b : cycles ℚ S 0),
      (∀ s, a.val s = 1) ∧ (∀ t, b.val t = 1) ∧
      pullEquiv f 0 (h 0) (classOf ℚ T 0 a) = classOf ℚ S 0 b := by
  exact ⟨oneCycle T, oneCycle S, fun _ => rfl, fun _ => rfl, pullEquiv_one f (h 0)⟩

/-- A boundary witness for the comparison square suffices for all cohomology classes. -/
lemma square_of_boundary {R V : SSet.{0}}
    (iS : R ⟶ S) (iT : V ⟶ T) (f : S ⟶ T) (g : R ⟶ V) (n : ℕ)
    (h : ∀ a : cycles K T n,
      (pullCycles (iS ≫ f) n a).val - (pullCycles (g ≫ iT) n a).val ∈
        boundaries K R n) (x : cohomology K T n) :
    pullH (K := K) iS n (pullH (K := K) f n x) =
      pullH (K := K) g n (pullH (K := K) iT n x) := by
  rw [← pullH_comp, ← pullH_comp]
  exact DFunLike.congr_fun (pullH_eq_of_boundary (iS ≫ f) (g ≫ iT) n h) x

/-- Transport the accepted opposite identification to the group used by the nerve. -/
def oppositeIdentification {G : Type} [Group G] (B : TopCat.{0}) (b : B)
    (e : MulOpposite (FundamentalGroup B b) ≃* G) :
    FundamentalGroup B b ≃* MulOpposite G :=
  (MulEquiv.opOp _).trans (MulEquiv.op e)

lemma oppositeIdentification_natural {G H : Type} [Group G] [Group H]
    (B C : TopCat.{0}) (b : B) (c : C)
    (eB : MulOpposite (FundamentalGroup B b) ≃* G)
    (eC : MulOpposite (FundamentalGroup C c) ≃* H)
    (f : ContinuousMap B C) (hf : f b = c) (a : G →* H)
    (h : eC.toMonoidHom.comp (MonoidHom.op (FundamentalGroup.mapOfEq f hf)) =
      a.comp eB.toMonoidHom) :
    (oppositeIdentification C c eC).toMonoidHom.comp (FundamentalGroup.mapOfEq f hf) =
      (MonoidHom.op a).comp (oppositeIdentification B b eB).toMonoidHom := by
  ext x
  exact congrArg MulOpposite.op (DFunLike.congr_fun h (MulOpposite.op x))

/-- Standalone cochain algebra data needed by the assembly theorem; no existence is asserted. -/
structure CupData where
  cycle : ∀ (S : SSet.{0}) (p q : ℕ), cycles ℚ S p → cycles ℚ S q → cycles ℚ S (p+q)
  value : ∀ S p q a b, (cycle S p q a b).val = cup ℚ S p q a.val b.val
  congr : ∀ S p q (a a' : cycles ℚ S p) (b b' : cycles ℚ S q),
    classOf ℚ S p a = classOf ℚ S p a' →
    classOf ℚ S q b = classOf ℚ S q b' →
    classOf ℚ S (p+q) (cycle S p q a b) = classOf ℚ S (p+q) (cycle S p q a' b')

lemma multiplicative_of_pull (D : CupData) (f : S ⟶ T)
    (h : ∀ n, Function.Bijective (pullH (K := ℚ) f n)) :
    multiplicative T S (fun n => pullEquiv f n (h n)) := by
  refine ⟨pullEquiv_unit f h, ?_⟩
  intro p q a b a' b' ha hb
  refine ⟨D.cycle T p q a b, D.cycle S p q a' b', D.value _ _ _ _ _,
    D.value _ _ _ _ _, ?_⟩
  change classOf ℚ S (p+q) (pullCycles f (p+q) (D.cycle T p q a b)) = _
  have hc : pullCycles f (p+q) (D.cycle T p q a b) =
      D.cycle S p q (pullCycles f p a) (pullCycles f q b) := by
    apply Subtype.ext
    change pull f (p+q) (D.cycle T p q a b).val = _
    rw [D.value, D.value, pull_cup]
    rfl
  rw [hc]
  exact D.congr S p q _ _ _ _ ha hb

abbrev ModelMaps := ∀ (G : Type) [Group G] (B : TopCat.{0}) (b : B),
  TauCeti.IsAspherical B b → Topology.CWComplex (Set.univ : Set B) →
  (MulOpposite (FundamentalGroup B b) ≃* G) → (singular B ⟶ groupNerve G)

abbrev nerveHom {G H : Type} [Group G] [Group H] (a : G →* H) :
    groupNerve G ⟶ groupNerve H :=
  CategoryTheory.nerveMap
    (CategoryTheory.SingleObj.mapHom (MulOpposite G) (MulOpposite H) (MonoidHom.op a))

abbrev singHom {B C : TopCat.{0}} (f : ContinuousMap B C) : singular B ⟶ singular C :=
  TopCat.toSSet.map (TopCat.ofHom f)

/-- A conditional assembly theorem, not an existence theorem for its three inputs. -/
theorem assembleFirstConjunct (D : CupData) (κ : ModelMaps)
    (hκ : ∀ (G : Type) [Group G] (B : TopCat.{0}) (b : B)
      (h : TauCeti.IsAspherical B b) (cw : Topology.CWComplex (Set.univ : Set B))
      (e : MulOpposite (FundamentalGroup B b) ≃* G) (n : ℕ),
      Function.Bijective (pullH (K := ℚ) (κ G B b h cw e) n))
    (hnat : ∀ (G H : Type) [Group G] [Group H] (B C : TopCat.{0}) (b : B) (c : C)
      (hB : TauCeti.IsAspherical B b) (hC : TauCeti.IsAspherical C c)
      (cwB : Topology.CWComplex (Set.univ : Set B))
      (cwC : Topology.CWComplex (Set.univ : Set C))
      (eB : MulOpposite (FundamentalGroup B b) ≃* G)
      (eC : MulOpposite (FundamentalGroup C c) ≃* H)
      (f : ContinuousMap B C) (hf : f b = c) (a : G →* H),
      eC.toMonoidHom.comp (MonoidHom.op (FundamentalGroup.mapOfEq f hf)) =
        a.comp eB.toMonoidHom →
      ∀ (n : ℕ) (u : cycles ℚ (groupNerve H) n),
        (pullCycles (κ G B b hB cwB eB ≫ nerveHom a) n u).val -
        (pullCycles (singHom f ≫ κ H C c hC cwC eC) n u).val ∈
          boundaries ℚ (singular B) n) :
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
  refine ⟨fun G _ B b h cw e n => pullEquiv (κ G B b h cw e) n (hκ G B b h cw e n), ?_, ?_⟩
  · intro G _ B b h cw e
    exact multiplicative_of_pull D (κ G B b h cw e) (hκ G B b h cw e)
  · intro G H _ _ B C b c hB hC cwB cwC eB eC f hf a hcomm n u v huv
    let fN := nerveHom a
    let fS := singHom f
    refine ⟨pullCycles fN n u, pullCycles fS n v, rfl, rfl, ?_⟩
    change pullH (K := ℚ) (κ H C c hC cwC eC) n (classOf ℚ (groupNerve H) n u) =
      classOf ℚ (singular C) n v at huv
    change pullH (K := ℚ) (κ G B b hB cwB eB) n
      (classOf ℚ (groupNerve G) n (pullCycles fN n u)) = _
    rw [← pullH_class]
    rw [square_of_boundary (κ G B b hB cwB eB) (κ H C c hC cwC eC) fN fS n
      (hnat G H B C b c hB hC cwB cwC eB eC f hf a hcomm n)]
    rw [huv, pullH_class]

end FirstConjunct
