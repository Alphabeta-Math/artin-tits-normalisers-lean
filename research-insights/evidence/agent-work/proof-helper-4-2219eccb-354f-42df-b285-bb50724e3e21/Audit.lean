/-
SPDX-License-Identifier: Apache-2.0
Portions adapted from the Apache-2.0 repository
https://github.com/lazyinspirit/artin-tits-normalisers-lean
Local untracked helper snapshots: FiniteCW.lean and CochainHelpers.lean;
exact paths and SHA256 digests are in provenance.json.
Mathlib supplied chain-homotopy and simplicial-chain APIs:
https://github.com/leanprover-community/mathlib4/tree/65d730f7150f21fdfa32f3e73a3f549c1f96a0e9
The topological comparison data in assembleComparison are explicit parameters.
-/
import ArtinDeligne
import Proofs.UniversalBrinkHowlettCover
import Proofs.AtomicMatsumoto
import Proofs.StandardGeodesicCorrespondence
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

lemma pullH_id (n : ℕ) (x : cohomology K S n) : pullH (K := K) (𝟙 S) n x = x := by
  refine Submodule.Quotient.induction_on _ x ?_
  intro a
  rfl

lemma pullH_comp (f : S ⟶ T) (g : T ⟶ U) (n : ℕ) (x : cohomology K U n) :
    pullH (K := K) (f ≫ g) n x = pullH (K := K) f n (pullH (K := K) g n x) := by
  refine Submodule.Quotient.induction_on _ x ?_
  intro a
  rfl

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


end FirstConjunct

noncomputable section
namespace FiniteCWSubtask
open CategoryTheory

abbrev simplices (S : SSet.{0}) (n : ℕ) := S.obj (Opposite.op (SimplexCategory.mk n))
abbrev cochains (S : SSet.{0}) (n : ℕ) := simplices S n → ℚ

abbrev differential (S : SSet.{0}) (n : ℕ) := FirstConjunct.differential ℚ S n

section Algebra
variable {V : ℕ → Type} [∀ n, AddCommGroup (V n)] [∀ n, Module ℚ (V n)]

def boundaries (d : ∀ n, V n →ₗ[ℚ] V (n+1)) : ∀ n, Submodule ℚ (V n)
  | 0 => ⊥
  | m+1 => LinearMap.range (d m)

abbrev H (d : ∀ n, V n →ₗ[ℚ] V (n+1)) (n : ℕ) :=
  (LinearMap.ker (d n)) ⧸
    (boundaries d n).comap (LinearMap.ker (d n)).subtype

end Algebra
section QuotientBridge
variable {V W : ℕ → Type} [∀ n, AddCommGroup (V n)] [∀ n, Module ℚ (V n)]
  [∀ n, AddCommGroup (W n)] [∀ n, Module ℚ (W n)]
  (d : ∀ n, V n →ₗ[ℚ] V (n+1)) (d' : ∀ n, W n →ₗ[ℚ] W (n+1))
  (e : ∀ n, V n ≃ₗ[ℚ] W n)
  (comm : ∀ n a, e (n+1) (d n a) = d' n (e n a))
include comm

 theorem cycle_iff (n : ℕ) (a : V n) :
    e n a ∈ LinearMap.ker (d' n) ↔ a ∈ LinearMap.ker (d n) := by
  change d' n (e n a) = 0 ↔ d n a = 0
  rw [← comm, ← map_zero (e (n+1)), (e (n+1)).injective.eq_iff]

 theorem boundary_iff (n : ℕ) (a : V n) :
    e n a ∈ boundaries d' n ↔ a ∈ boundaries d n := by
  cases n with
  | zero => simp [boundaries]
  | succ m =>
    change (∃ b, d' m b = e (m+1) a) ↔ ∃ b, d m b = a
    constructor
    · rintro ⟨b, hb⟩
      refine ⟨(e m).symm b, (e (m+1)).injective ?_⟩
      simpa [comm] using hb
    · rintro ⟨b, rfl⟩
      exact ⟨e m b, (comm m b).symm⟩

 def cyclesEquiv (n : ℕ) : LinearMap.ker (d n) ≃ₗ[ℚ] LinearMap.ker (d' n) where
  toFun a := ⟨e n a, (cycle_iff d d' e comm n a).mpr a.property⟩
  invFun a := ⟨(e n).symm a,
    (cycle_iff d d' e comm n ((e n).symm a)).mp (by simpa using a.property)⟩
  left_inv a := by ext; simp
  right_inv a := by ext; simp
  map_add' a b := by ext; simp
  map_smul' r a := by ext; simp

 def quotientEquiv (n : ℕ) : H d n ≃ₗ[ℚ] H d' n :=
  Submodule.Quotient.equiv _ _ (cyclesEquiv d d' e comm n) (by
    ext y
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact (boundary_iff d d' e comm n x.val).mpr hx
    · intro hy
      refine ⟨(cyclesEquiv d d' e comm n).symm y, ?_,
        (cyclesEquiv d d' e comm n).apply_symm_apply y⟩
      apply (boundary_iff d d' e comm n _).mp
      simpa [cyclesEquiv] using hy)
end QuotientBridge

abbrev ratObj := ModuleCat.of ℚ ℚ

section Dualization
abbrev dualCochains (C : ChainComplex (ModuleCat.{0} ℚ) ℕ) (n : ℕ) := C.X n ⟶ ratObj

def dualDifferential (C : ChainComplex (ModuleCat.{0} ℚ) ℕ) (n : ℕ) :
    dualCochains C n →ₗ[ℚ] dualCochains C (n+1) where
  toFun a := C.d (n+1) n ≫ a
  map_add' a b := by simp
  map_smul' r a := by simp

 theorem dual_d_squared (C : ChainComplex (ModuleCat.{0} ℚ) ℕ) (n : ℕ) :
    (dualDifferential C (n+1)).comp (dualDifferential C n) = 0 := by
  ext a
  simp [dualDifferential, ← Category.assoc]

 theorem dual_homotopy_boundary {C D : ChainComplex (ModuleCat.{0} ℚ) ℕ}
    {f g : C ⟶ D} (h : _root_.Homotopy f g) (n : ℕ)
    (a : dualCochains D n) (ha : dualDifferential D n a = 0) :
    f.f n ≫ a - g.f n ≫ a ∈ boundaries (dualDifferential C) n := by
  change D.d (n+1) n ≫ a = 0 at ha
  have hh := congrArg (fun t : C.X n ⟶ D.X n => t ≫ a) (h.comm n)
  rw [dNext_nat, prevD_eq _ (show (ComplexShape.down ℕ).Rel (n+1) n from rfl)] at hh
  cases n with
  | zero =>
    change f.f 0 ≫ a - g.f 0 ≫ a ∈ (⊥ : Submodule ℚ (dualCochains C 0))
    simpa [Preadditive.add_comp, Category.assoc, ha] using
      (sub_eq_zero.mpr (by simpa [Preadditive.add_comp, Category.assoc, ha] using hh))
  | succ m =>
    refine ⟨h.hom m (m+1) ≫ a, ?_⟩
    change C.d (m+1) m ≫ h.hom m (m+1) ≫ a = f.f (m+1) ≫ a - g.f (m+1) ≫ a
    have hh' : f.f (m+1) ≫ a =
        C.d (m+1) m ≫ h.hom m (m+1) ≫ a + g.f (m+1) ≫ a := by
      simpa [Preadditive.add_comp, Category.assoc, ha] using hh
    exact (eq_sub_iff_add_eq.mpr hh'.symm)

def dualCyclesMap {C D : ChainComplex (ModuleCat.{0} ℚ) ℕ} (f : C ⟶ D) (n : ℕ) :
    LinearMap.ker (dualDifferential D n) →ₗ[ℚ] LinearMap.ker (dualDifferential C n) where
  toFun a := ⟨f.f n ≫ a.val, by
    change C.d (n+1) n ≫ (f.f n ≫ a.val) = 0
    rw [← Category.assoc, ← f.comm, Category.assoc]
    have ha := a.property
    change D.d (n+1) n ≫ a.val = 0 at ha
    rw [ha]
    simp⟩
  map_add' a b := by ext; simp
  map_smul' r a := by ext; simp

 def dualHMap {C D : ChainComplex (ModuleCat.{0} ℚ) ℕ} (f : C ⟶ D) (n : ℕ) :
    H (dualDifferential D) n →ₗ[ℚ] H (dualDifferential C) n :=
  Submodule.mapQ _ _ (dualCyclesMap f n) (by
    intro a ha
    change f.f n ≫ a.val ∈ boundaries (dualDifferential C) n
    change a.val ∈ boundaries (dualDifferential D) n at ha
    cases n with
    | zero =>
      change a.val = 0 at ha
      simp [ha, boundaries]
    | succ m =>
      obtain ⟨b, hb⟩ := ha
      refine ⟨f.f m ≫ b, ?_⟩
      change D.d (m+1) m ≫ b = a.val at hb
      change C.d (m+1) m ≫ (f.f m ≫ b) = f.f (m+1) ≫ a.val
      rw [← Category.assoc, ← f.comm, Category.assoc, hb])

 theorem dualHMap_homotopy {C D : ChainComplex (ModuleCat.{0} ℚ) ℕ}
    {f g : C ⟶ D} (h : _root_.Homotopy f g) (n : ℕ) : dualHMap f n = dualHMap g n := by
  apply LinearMap.ext
  intro q
  induction q using Submodule.Quotient.induction_on with
  | _ a =>
    change Submodule.Quotient.mk (dualCyclesMap f n a) = Submodule.Quotient.mk (dualCyclesMap g n a)
    apply (Submodule.Quotient.eq _).mpr
    exact dual_homotopy_boundary h n a.val a.property

@[simp] theorem dualHMap_id (C : ChainComplex (ModuleCat.{0} ℚ) ℕ) (n : ℕ) :
    dualHMap (𝟙 C) n = LinearMap.id := by
  apply LinearMap.ext
  intro q
  induction q using Submodule.Quotient.induction_on with
  | _ a =>
    change Submodule.Quotient.mk (dualCyclesMap (𝟙 C) n a) = Submodule.Quotient.mk a
    congr 1

 theorem dualHMap_comp {C D E : ChainComplex (ModuleCat.{0} ℚ) ℕ}
    (f : C ⟶ D) (g : D ⟶ E) (n : ℕ) :
    dualHMap (f ≫ g) n = (dualHMap f n).comp (dualHMap g n) := by
  apply LinearMap.ext
  intro q
  induction q using Submodule.Quotient.induction_on with
  | _ a =>
    change Submodule.Quotient.mk (dualCyclesMap (f ≫ g) n a) =
      Submodule.Quotient.mk (dualCyclesMap f n (dualCyclesMap g n a))
    congr 1

 def dualHomotopyEquiv {C D : ChainComplex (ModuleCat.{0} ℚ) ℕ}
    (e : _root_.HomotopyEquiv C D) (n : ℕ) : H (dualDifferential D) n ≃ₗ[ℚ] H (dualDifferential C) n :=
  { dualHMap e.hom n with
    invFun := dualHMap e.inv n
    left_inv := fun a => by
      have h := dualHMap_homotopy e.homotopyInvHomId n
      rw [dualHMap_comp, dualHMap_id] at h
      exact DFunLike.congr_fun h a
    right_inv := fun a => by
      have h := dualHMap_homotopy e.homotopyHomInvId n
      rw [dualHMap_comp, dualHMap_id] at h
      exact DFunLike.congr_fun h a }

end Dualization

section Evaluation
open CategoryTheory.Limits
abbrev categoricalCochains (S : SSet.{0}) (n : ℕ) :=
  (S.chainComplex ratObj).X n ⟶ ratObj

def evaluate (S : SSet.{0}) (n : ℕ) : categoricalCochains S n →ₗ[ℚ] cochains S n where
  toFun a s := ((S.ιChainComplex s) ≫ a).hom 1
  map_add' a b := by funext s; simp
  map_smul' r a := by funext s; simp

def fromFunction (S : SSet.{0}) (n : ℕ) (a : cochains S n) : categoricalCochains S n :=
  Sigma.desc (fun s => ModuleCat.ofHom (a s • (LinearMap.id : ℚ →ₗ[ℚ] ℚ)))

@[simp] theorem evaluate_fromFunction (S : SSet.{0}) (n : ℕ) (a : cochains S n) :
    evaluate S n (fromFunction S n a) = a := by
  funext s
  simp [evaluate, fromFunction, SSet.ιChainComplex]

@[simp] theorem fromFunction_evaluate (S : SSet.{0}) (n : ℕ) (a : categoricalCochains S n) :
    fromFunction S n (evaluate S n a) = a := by
  apply SSet.chainComplex_hom_ext
  intro s
  simp only [fromFunction, SSet.ιChainComplex, Sigma.ι_comp_desc]
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro q
  change (evaluate S n a s) * q = _
  rw [mul_comm]
  simpa [evaluate, SSet.ιChainComplex] using (map_smul (((S.ιChainComplex s) ≫ a).hom) q (1 : ℚ)).symm

def evaluationEquiv (S : SSet.{0}) (n : ℕ) : categoricalCochains S n ≃ₗ[ℚ] cochains S n :=
  { evaluate S n with
    invFun := fromFunction S n
    left_inv := fromFunction_evaluate S n
    right_inv := evaluate_fromFunction S n }

def categoricalDifferential (S : SSet.{0}) (n : ℕ) :
    categoricalCochains S n →ₗ[ℚ] categoricalCochains S (n+1) where
  toFun a := (S.chainComplex ratObj).d (n+1) n ≫ a
  map_add' a b := by simp
  map_smul' r a := by simp

theorem evaluation_differential (S : SSet.{0}) (n : ℕ) (a : categoricalCochains S n) :
    evaluate S (n+1) (categoricalDifferential S n a) =
      differential S n (evaluate S n a) := by
  funext s
  change ((S.ιChainComplex s) ≫ (S.chainComplex ratObj).d (n+1) n ≫ a).hom 1 = _
  rw [← Category.assoc, SSet.ιChainComplex_d]
  simp only [Preadditive.sum_comp, Preadditive.zsmul_comp, ModuleCat.hom_sum,
    LinearMap.sum_apply, ModuleCat.hom_zsmul, LinearMap.smul_apply]
  change (∑ i : Fin (n+2), ((-1 : ℤ)^i.val) •
      ((S.ιChainComplex (S.map (Opposite.op (SimplexCategory.δ i)) s)) ≫ a).hom 1) = _
  simp [evaluate, differential, zsmul_eq_mul]

def categoricalQuotientEquiv (S : SSet.{0}) (n : ℕ) :
    H (categoricalDifferential S) n ≃ₗ[ℚ] H (differential S) n :=
  quotientEquiv (categoricalDifferential S) (differential S) (evaluationEquiv S)
    (evaluation_differential S) n

end Evaluation


end FiniteCWSubtask

namespace PrismAdapter
open FirstConjunct FiniteCWSubtask
variable {S T : SSet.{0}}

/-- Alphabeta Math, Research insight 01, Argument and next steps, step 1,
and D-group-cohomology:
https://alphabetamath.cc/research-portal/artin-tits-normalisers-2509-21915/open-questions-and-potential-solutions
We use the actual unnormalised simplicial chains and their supplied chain
homotopy, rather than assuming the resolution shorthand gives a comparison.
Evaluation identifies their rational dual with the accepted literal cochains. -/
theorem evaluate_chainMap (k : S ⟶ T) (n : ℕ)
    (a : categoricalCochains T n) :
    evaluate S n ((SSet.chainComplexMap k ratObj).f n ≫ a) =
      FirstConjunct.pull k n (evaluate T n a) := by
  funext s
  change ((S.ιChainComplex s) ≫ (SSet.chainComplexMap k ratObj).f n ≫ a).hom 1 = _
  rw [← Category.assoc, SSet.ι_chainComplexMap_f]
  rfl

/-- The actual positive-degree primitive obtained by dualising a chain homotopy. -/
def primitive {k l : S ⟶ T}
    (h : _root_.Homotopy (SSet.chainComplexMap k ratObj) (SSet.chainComplexMap l ratObj))
    (m : ℕ) (u : FirstConjunct.cochains ℚ T (m+1)) : FirstConjunct.cochains ℚ S m :=
  evaluate S m (h.hom m (m+1) ≫ fromFunction T (m+1) u)

theorem chainHomotopy_boundary {k l : S ⟶ T}
    (h : _root_.Homotopy (SSet.chainComplexMap k ratObj) (SSet.chainComplexMap l ratObj))
    (n : ℕ) (u : FirstConjunct.cycles ℚ T n) :
    FirstConjunct.pull k n u.val - FirstConjunct.pull l n u.val ∈
      FirstConjunct.boundaries ℚ S n := by
  let a := fromFunction T n u.val
  have ha : dualDifferential (T.chainComplex ratObj) n a = 0 := by
    apply (evaluationEquiv T (n+1)).injective
    change evaluate T (n+1) (categoricalDifferential T n a) = evaluate T (n+1) 0
    rw [evaluation_differential]
    have hu := u.property
    change FirstConjunct.differential ℚ T _ u.val = 0 at hu
    simpa only [a, evaluate_fromFunction, map_zero] using hu
  have hb := dual_homotopy_boundary h n a ha
  have hc := (boundary_iff (dualDifferential (S.chainComplex ratObj))
    (FiniteCWSubtask.differential S) (evaluationEquiv S)
    (evaluation_differential S) n _).mpr hb
  have hbEq : FiniteCWSubtask.boundaries (FiniteCWSubtask.differential S) n =
      FirstConjunct.boundaries ℚ S n := by cases n <;> rfl
  rw [hbEq] at hc
  simpa only [map_sub, evaluationEquiv, LinearEquiv.coe_mk, LinearMap.coe_mk,
    AddHom.coe_mk, evaluate_chainMap, a, evaluate_fromFunction] using hc

theorem primitive_correct {k l : S ⟶ T}
    (h : _root_.Homotopy (SSet.chainComplexMap k ratObj) (SSet.chainComplexMap l ratObj))
    (m : ℕ) (u : FirstConjunct.cycles ℚ T (m+1)) :
    FirstConjunct.differential ℚ S m (primitive h m u.val) =
      FirstConjunct.pull k (m+1) u.val - FirstConjunct.pull l (m+1) u.val := by
  let a := fromFunction T (m+1) u.val
  have ha : (T.chainComplex ratObj).d (m+2) (m+1) ≫ a = 0 := by
    apply (evaluationEquiv T (m+2)).injective
    change evaluate T (m+2) (categoricalDifferential T (m+1) a) = evaluate T (m+2) 0
    rw [evaluation_differential]
    have hu := u.property
    change FirstConjunct.differential ℚ T _ u.val = 0 at hu
    simpa only [a, evaluate_fromFunction, map_zero] using hu
  have hh := congrArg (fun t : (S.chainComplex ratObj).X (m+1) ⟶
      (T.chainComplex ratObj).X (m+1) => t ≫ a) (h.comm (m+1))
  rw [dNext_nat, prevD_eq _ (show (ComplexShape.down ℕ).Rel (m+2) (m+1) from rfl)] at hh
  have hh' : (SSet.chainComplexMap k ratObj).f (m+1) ≫ a =
      (S.chainComplex ratObj).d (m+1) m ≫ h.hom m (m+1) ≫ a +
        (SSet.chainComplexMap l ratObj).f (m+1) ≫ a := by
    simpa [Preadditive.add_comp, Category.assoc, ha] using hh
  have he := congrArg (evaluate S (m+1)) (eq_sub_iff_add_eq.mpr hh'.symm)
  rw [map_sub, evaluate_chainMap, evaluate_chainMap] at he
  change evaluate S (m+1) (categoricalDifferential S m (h.hom m (m+1) ≫ a)) = _ at he
  rw [evaluation_differential] at he
  simpa [a, primitive] using he

/-- Actual simplicial homotopy implies the required literal boundary assertion. -/
theorem homotopy_boundary {k l : S ⟶ T} (h : SSet.Homotopy k l)
    (n : ℕ) (u : FirstConjunct.cycles ℚ T n) :
    FirstConjunct.pull k n u.val - FirstConjunct.pull l n u.val ∈
      FirstConjunct.boundaries ℚ S n :=
  chainHomotopy_boundary (h.chainComplexMap ratObj) n u

theorem homotopy_zero {k l : S ⟶ T} (h : SSet.Homotopy k l)
    (u : FirstConjunct.cycles ℚ T 0) :
    FirstConjunct.pull k 0 u.val - FirstConjunct.pull l 0 u.val = 0 :=
  homotopy_boundary h 0 u

theorem homotopy_positive {k l : S ⟶ T} (h : SSet.Homotopy k l)
    (m : ℕ) (u : FirstConjunct.cycles ℚ T (m+1)) :
    FirstConjunct.differential ℚ S m (primitive (h.chainComplexMap ratObj) m u.val) =
      FirstConjunct.pull k (m+1) u.val - FirstConjunct.pull l (m+1) u.val :=
  primitive_correct (h.chainComplexMap ratObj) m u

end PrismAdapter

namespace PrismAdapter
open FirstConjunct FiniteCWSubtask
variable {S T : SSet.{0}}

/-- Evaluation on chains induces an equivalence with the accepted quotient. -/
def quotientEvaluation (S : SSet.{0}) (n : ℕ) :
    H (dualDifferential (S.chainComplex ratObj)) n ≃ₗ[ℚ]
      FirstConjunct.cohomology ℚ S n := by
  cases n <;> exact categoricalQuotientEquiv S _

theorem quotientEvaluation_natural (k : S ⟶ T) (n : ℕ)
    (q : H (dualDifferential (T.chainComplex ratObj)) n) :
    quotientEvaluation S n (dualHMap (SSet.chainComplexMap k ratObj) n q) =
      FirstConjunct.pullH (K := ℚ) k n (quotientEvaluation T n q) := by
  cases n <;> induction q using Submodule.Quotient.induction_on with
  | _ a =>
    change Submodule.Quotient.mk _ = Submodule.Quotient.mk _
    congr 1
    apply Subtype.ext
    exact evaluate_chainMap k _ a.val

/-- The induced map is bijective for an actual chain homotopy inverse of its
actual simplicial chain map. The inverse need not come from a simplicial map. -/
theorem pullH_bijective_chain (k : S ⟶ T)
    (r : T.chainComplex ratObj ⟶ S.chainComplex ratObj)
    (hkr : _root_.Homotopy (SSet.chainComplexMap k ratObj ≫ r) (𝟙 _))
    (hrk : _root_.Homotopy (r ≫ SSet.chainComplexMap k ratObj) (𝟙 _))
    (n : ℕ) : Function.Bijective (FirstConjunct.pullH (K := ℚ) k n) := by
  let e : _root_.HomotopyEquiv (S.chainComplex ratObj) (T.chainComplex ratObj) :=
    ⟨SSet.chainComplexMap k ratObj, r, hkr, hrk⟩
  let E := (quotientEvaluation T n).symm |>.trans
    ((dualHomotopyEquiv e n).trans (quotientEvaluation S n))
  have he : (E : FirstConjunct.cohomology ℚ T n → FirstConjunct.cohomology ℚ S n) =
      FirstConjunct.pullH (K := ℚ) k n := by
    funext x
    change quotientEvaluation S n
      (dualHMap (SSet.chainComplexMap k ratObj) n ((quotientEvaluation T n).symm x)) = _
    rw [quotientEvaluation_natural, LinearEquiv.apply_symm_apply]
  rw [← he]
  exact E.bijective

theorem pullH_homotopy {k l : S ⟶ T} (h : SSet.Homotopy k l) (n : ℕ) :
    FirstConjunct.pullH (K := ℚ) k n = FirstConjunct.pullH l n :=
  FirstConjunct.pullH_eq_of_boundary k l n (homotopy_boundary h n)

/-- The simplicial homotopy equivalence criterion, with both homotopies supplied. -/
theorem pullH_bijective_simplicial (k : S ⟶ T) (r : T ⟶ S)
    (hkr : SSet.Homotopy (k ≫ r) (𝟙 S))
    (hrk : SSet.Homotopy (r ≫ k) (𝟙 T))
    (n : ℕ) : Function.Bijective (FirstConjunct.pullH (K := ℚ) k n) := by
  let F := (SSet.chainComplexFunctor (ModuleCat.{0} ℚ)).obj ratObj
  apply pullH_bijective_chain k (SSet.chainComplexMap r ratObj)
  · change _root_.Homotopy (F.map k ≫ F.map r) (𝟙 (F.obj S))
    rw [← F.map_comp, ← F.map_id]
    exact hkr.chainComplexMap ratObj
  · change _root_.Homotopy (F.map r ≫ F.map k) (𝟙 (F.obj T))
    rw [← F.map_comp, ← F.map_id]
    exact hrk.chainComplexMap ratObj

end PrismAdapter

namespace FirstConjunct
abbrev groupNerve := fun (G : Type) [Group G] =>
  CategoryTheory.nerve (CategoryTheory.SingleObj (MulOpposite G))
abbrev singular := fun (X : TopCat.{0}) => TopCat.toSSet.obj X

abbrev ModelMaps := ∀ (G : Type) [Group G] (B : TopCat.{0}) (b : B),
  TauCeti.IsAspherical B b → Topology.CWComplex (Set.univ : Set B) →
  (MulOpposite (FundamentalGroup B b) ≃* G) → (singular B ⟶ groupNerve G)

abbrev nerveHom {G H : Type} [Group G] [Group H] (a : G →* H) :
    groupNerve G ⟶ groupNerve H :=
  CategoryTheory.nerveMap
    (CategoryTheory.SingleObj.mapHom (MulOpposite G) (MulOpposite H) (MonoidHom.op a))

abbrev singHom {B C : TopCat.{0}} (f : ContinuousMap B C) : singular B ⟶ singular C :=
  TopCat.toSSet.map (TopCat.ofHom f)


/-- Actual chain data for this particular map, not a cohomology isomorphism hypothesis. -/
structure ChainInverse {S T : SSet.{0}} (k : S ⟶ T) where
  inv : T.chainComplex FiniteCWSubtask.ratObj ⟶ S.chainComplex FiniteCWSubtask.ratObj
  homInv : _root_.Homotopy (SSet.chainComplexMap k FiniteCWSubtask.ratObj ≫ inv) (𝟙 _)
  invHom : _root_.Homotopy (inv ≫ SSet.chainComplexMap k FiniteCWSubtask.ratObj) (𝟙 _)

/-- Alphabeta Math Research insight 01, numbered step 1 and D-group-cohomology,
https://alphabetamath.cc/research-portal/artin-tits-normalisers-2509-21915/open-questions-and-potential-solutions
Final assembly after the specific topological/groupoid helpers provide κ, an actual
chain inverse for each κ, and actual simplicial homotopies for the naturality squares.
These data remain arguments; the resolution shorthand is not asserted as a supplier. -/
theorem assembleComparison (κ : ModelMaps)
    (hκ : ∀ (G : Type) [Group G] (B : TopCat.{0}) (b : B)
      (h : TauCeti.IsAspherical B b) (cw : Topology.CWComplex (Set.univ : Set B))
      (e : MulOpposite (FundamentalGroup B b) ≃* G), ChainInverse (κ G B b h cw e))
    (hnat : ∀ (G H : Type) [Group G] [Group H] (B C : TopCat.{0}) (b : B) (c : C)
      (hB : TauCeti.IsAspherical B b) (hC : TauCeti.IsAspherical C c)
      (cwB : Topology.CWComplex (Set.univ : Set B))
      (cwC : Topology.CWComplex (Set.univ : Set C))
      (eB : MulOpposite (FundamentalGroup B b) ≃* G)
      (eC : MulOpposite (FundamentalGroup C c) ≃* H)
      (f : ContinuousMap B C) (hf : f b = c) (a : G →* H),
      eC.toMonoidHom.comp (MonoidHom.op (FundamentalGroup.mapOfEq f hf)) =
        a.comp eB.toMonoidHom →
      SSet.Homotopy (κ G B b hB cwB eB ≫ nerveHom a)
        (singHom f ≫ κ H C c hC cwC eC)) :
let simplices := fun (S : SSet.{0}) (n : Nat) => S.obj (Opposite.op (SimplexCategory.mk n));
let cochains := fun (K : Type) (S : SSet.{0}) (n : Nat) => simplices S n → K;
let differential := fun (K : Type) [Field K] (S : SSet.{0}) (n : Nat) =>
  ({ toFun := fun a s => Finset.univ.sum (fun i : Fin (n + 2) =>
       (-1 : K) ^ i.val * a (S.map (Opposite.op (SimplexCategory.δ i)) s))
     map_add' := by dsimp only [cochains]; intros a b; funext s; change (Finset.univ.sum (fun i : Fin (n + 2) => (-1 : K) ^ i.val * (a (S.map (Opposite.op (SimplexCategory.δ i)) s) + b (S.map (Opposite.op (SimplexCategory.δ i)) s)))) = _; simp only [mul_add, Finset.sum_add_distrib]; rfl
     map_smul' := by dsimp only [cochains]; intros r a; funext s; change (Finset.univ.sum (fun i : Fin (n + 2) => (-1 : K) ^ i.val * (r * a (S.map (Opposite.op (SimplexCategory.δ i)) s)))) = r * _; rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intros i hi; exact mul_left_comm _ _ _ } :
    cochains K S n →ₗ[K] cochains K S (n + 1));
let cycles := fun (K : Type) [Field K] (S : SSet.{0}) (n : Nat) =>
  LinearMap.ker (differential K S n);
let boundaries := fun (K : Type) [Field K] (S : SSet.{0}) (n : Nat) =>
  (match n with
   | 0 => (⊥ : Submodule K (cochains K S 0))
   | m + 1 => LinearMap.range (differential K S m) : Submodule K (cochains K S n));
let coboundaries := fun (K : Type) [Field K] (S : SSet.{0}) (n : Nat) =>
  Submodule.comap (Submodule.subtype (cycles K S n)) (boundaries K S n);
let cohomology := fun (K : Type) [Field K] (S : SSet.{0}) (n : Nat) =>
  (cycles K S n) ⧸ (coboundaries K S n);
let classOf := fun (K : Type) [Field K] (S : SSet.{0}) (n : Nat) =>
  Submodule.mkQ (coboundaries K S n);
let groupNerve := fun (G : Type) [Group G] =>
  CategoryTheory.nerve (CategoryTheory.SingleObj (MulOpposite G));
let singular := fun (B : TopCat.{0}) => TopCat.toSSet.obj B;
let pull := fun {S T : SSet.{0}} (k : CategoryTheory.NatTrans S T)
  (n : Nat) (u : cochains Rat T n) =>
  fun s : simplices S n => u (k.app (Opposite.op (SimplexCategory.mk n)) s);
∃ κ : ∀ (G : Type) [Group G] (B : TopCat.{0}) (b : B),
    TauCeti.IsAspherical B b → Topology.CWComplex (Set.univ : Set B) →
    (MulOpposite (FundamentalGroup B b) ≃* G) →
    CategoryTheory.NatTrans (singular B) (groupNerve G),
  (∀ (G : Type) [Group G] (B : TopCat.{0}) (b : B)
      (h : TauCeti.IsAspherical B b)
      (cw : Topology.CWComplex (Set.univ : Set B))
      (e : MulOpposite (FundamentalGroup B b) ≃* G) (n : Nat),
    ∃ comparison : cohomology Rat (groupNerve G) n →ₗ[Rat]
        cohomology Rat (singular B) n,
      Function.Bijective comparison ∧
      ∀ u : cycles Rat (groupNerve G) n,
        ∃ v : cycles Rat (singular B) n,
          v.val = pull (κ G B b h cw e) n u.val ∧
          comparison (classOf Rat (groupNerve G) n u) =
            classOf Rat (singular B) n v) ∧
  (∀ (G H : Type) [Group G] [Group H]
      (B C : TopCat.{0}) (b : B) (c : C)
      (hB : TauCeti.IsAspherical B b) (hC : TauCeti.IsAspherical C c)
      (cwB : Topology.CWComplex (Set.univ : Set B))
      (cwC : Topology.CWComplex (Set.univ : Set C))
      (eB : MulOpposite (FundamentalGroup B b) ≃* G)
      (eC : MulOpposite (FundamentalGroup C c) ≃* H)
      (f : ContinuousMap B C) (hf : f b = c) (a : G →* H),
    eC.toMonoidHom.comp (MonoidHom.op (FundamentalGroup.mapOfEq f hf)) =
      a.comp eB.toMonoidHom →
    ∀ (n : Nat) (u : cycles Rat (groupNerve H) n),
      (pull (κ G B b hB cwB eB) n
          (pull (CategoryTheory.nerveMap
            (CategoryTheory.SingleObj.mapHom (MulOpposite G) (MulOpposite H)
              (MonoidHom.op a))) n u.val) -
        pull (TopCat.toSSet.map (TopCat.ofHom f)) n
          (pull (κ H C c hC cwC eC) n u.val)) ∈
        boundaries Rat (singular B) n) := by
  dsimp only
  refine ⟨κ, ?_, ?_⟩
  · intro G instG B b h cw e n
    let d := hκ G B b h cw e
    refine ⟨pullH (K := ℚ) (κ G B b h cw e) n,
      PrismAdapter.pullH_bijective_chain _ d.inv d.homInv d.invHom n, ?_⟩
    intro u
    exact ⟨pullCycles (κ G B b h cw e) n u, rfl, rfl⟩
  · intro G H instG instH B C b c hB hC cwB cwC eB eC f hf a compat n u
    exact PrismAdapter.homotopy_boundary
      (hnat G H B C b c hB hC cwB cwC eB eC f hf a compat) n u

end FirstConjunct

set_option pp.proofs false

#check @FirstConjunct.simplices
#print axioms FirstConjunct.simplices

#check @FirstConjunct.cochains
#print axioms FirstConjunct.cochains

#check @FirstConjunct.differential
#print axioms FirstConjunct.differential

#check @FirstConjunct.cycles
#print axioms FirstConjunct.cycles

#check @FirstConjunct.boundaries
#print axioms FirstConjunct.boundaries

#check @FirstConjunct.coboundaries
#print axioms FirstConjunct.coboundaries

#check @FirstConjunct.cohomology
#print axioms FirstConjunct.cohomology

#check @FirstConjunct.classOf
#print axioms FirstConjunct.classOf

#check @FirstConjunct.pull
#print axioms FirstConjunct.pull

#check @FirstConjunct.pull_map
#print axioms FirstConjunct.pull_map

#check @FirstConjunct.pull_d
#print axioms FirstConjunct.pull_d

#check @FirstConjunct.pullCycles
#print axioms FirstConjunct.pullCycles

#check @FirstConjunct.pull_boundaries
#print axioms FirstConjunct.pull_boundaries

#check @FirstConjunct.pullH
#print axioms FirstConjunct.pullH

#check @FirstConjunct.pullH_class
#print axioms FirstConjunct.pullH_class

#check @FirstConjunct.pullH_id
#print axioms FirstConjunct.pullH_id

#check @FirstConjunct.pullH_comp
#print axioms FirstConjunct.pullH_comp

#check @FirstConjunct.class_eq_of_boundary
#print axioms FirstConjunct.class_eq_of_boundary

#check @FirstConjunct.pullH_eq_of_boundary
#print axioms FirstConjunct.pullH_eq_of_boundary

#check @FiniteCWSubtask.simplices
#print axioms FiniteCWSubtask.simplices

#check @FiniteCWSubtask.cochains
#print axioms FiniteCWSubtask.cochains

#check @FiniteCWSubtask.differential
#print axioms FiniteCWSubtask.differential

#check @FiniteCWSubtask.boundaries
#print axioms FiniteCWSubtask.boundaries

#check @FiniteCWSubtask.H
#print axioms FiniteCWSubtask.H

#check @FiniteCWSubtask.cycle_iff
#print axioms FiniteCWSubtask.cycle_iff

#check @FiniteCWSubtask.boundary_iff
#print axioms FiniteCWSubtask.boundary_iff

#check @FiniteCWSubtask.cyclesEquiv
#print axioms FiniteCWSubtask.cyclesEquiv

#check @FiniteCWSubtask.quotientEquiv
#print axioms FiniteCWSubtask.quotientEquiv

#check @FiniteCWSubtask.ratObj
#print axioms FiniteCWSubtask.ratObj

#check @FiniteCWSubtask.dualCochains
#print axioms FiniteCWSubtask.dualCochains

#check @FiniteCWSubtask.dualDifferential
#print axioms FiniteCWSubtask.dualDifferential

#check @FiniteCWSubtask.dual_d_squared
#print axioms FiniteCWSubtask.dual_d_squared

#check @FiniteCWSubtask.dual_homotopy_boundary
#print axioms FiniteCWSubtask.dual_homotopy_boundary

#check @FiniteCWSubtask.dualCyclesMap
#print axioms FiniteCWSubtask.dualCyclesMap

#check @FiniteCWSubtask.dualHMap
#print axioms FiniteCWSubtask.dualHMap

#check @FiniteCWSubtask.dualHMap_homotopy
#print axioms FiniteCWSubtask.dualHMap_homotopy

#check @FiniteCWSubtask.dualHMap_id
#print axioms FiniteCWSubtask.dualHMap_id

#check @FiniteCWSubtask.dualHMap_comp
#print axioms FiniteCWSubtask.dualHMap_comp

#check @FiniteCWSubtask.dualHomotopyEquiv
#print axioms FiniteCWSubtask.dualHomotopyEquiv

#check @FiniteCWSubtask.categoricalCochains
#print axioms FiniteCWSubtask.categoricalCochains

#check @FiniteCWSubtask.evaluate
#print axioms FiniteCWSubtask.evaluate

#check @FiniteCWSubtask.fromFunction
#print axioms FiniteCWSubtask.fromFunction

#check @FiniteCWSubtask.evaluate_fromFunction
#print axioms FiniteCWSubtask.evaluate_fromFunction

#check @FiniteCWSubtask.fromFunction_evaluate
#print axioms FiniteCWSubtask.fromFunction_evaluate

#check @FiniteCWSubtask.evaluationEquiv
#print axioms FiniteCWSubtask.evaluationEquiv

#check @FiniteCWSubtask.categoricalDifferential
#print axioms FiniteCWSubtask.categoricalDifferential

#check @FiniteCWSubtask.evaluation_differential
#print axioms FiniteCWSubtask.evaluation_differential

#check @FiniteCWSubtask.categoricalQuotientEquiv
#print axioms FiniteCWSubtask.categoricalQuotientEquiv

#check @PrismAdapter.evaluate_chainMap
#print axioms PrismAdapter.evaluate_chainMap

#check @PrismAdapter.primitive
#print axioms PrismAdapter.primitive

#check @PrismAdapter.chainHomotopy_boundary
#print axioms PrismAdapter.chainHomotopy_boundary

#check @PrismAdapter.primitive_correct
#print axioms PrismAdapter.primitive_correct

#check @PrismAdapter.homotopy_boundary
#print axioms PrismAdapter.homotopy_boundary

#check @PrismAdapter.homotopy_zero
#print axioms PrismAdapter.homotopy_zero

#check @PrismAdapter.homotopy_positive
#print axioms PrismAdapter.homotopy_positive

#check @PrismAdapter.quotientEvaluation
#print axioms PrismAdapter.quotientEvaluation

#check @PrismAdapter.quotientEvaluation_natural
#print axioms PrismAdapter.quotientEvaluation_natural

#check @PrismAdapter.pullH_bijective_chain
#print axioms PrismAdapter.pullH_bijective_chain

#check @PrismAdapter.pullH_homotopy
#print axioms PrismAdapter.pullH_homotopy

#check @PrismAdapter.pullH_bijective_simplicial
#print axioms PrismAdapter.pullH_bijective_simplicial

#check @FirstConjunct.groupNerve
#print axioms FirstConjunct.groupNerve

#check @FirstConjunct.singular
#print axioms FirstConjunct.singular

#check @FirstConjunct.ModelMaps
#print axioms FirstConjunct.ModelMaps

#check @FirstConjunct.nerveHom
#print axioms FirstConjunct.nerveHom

#check @FirstConjunct.singHom
#print axioms FirstConjunct.singHom

#check @FirstConjunct.ChainInverse
#print axioms FirstConjunct.ChainInverse

#check @FirstConjunct.assembleComparison
#print axioms FirstConjunct.assembleComparison

#check @SSet.Homotopy.chainComplexMap
#print axioms SSet.Homotopy.chainComplexMap

#check @SSet.ι_chainComplexMap_f
#print axioms SSet.ι_chainComplexMap_f

#check @SSet.ιChainComplex_d
#print axioms SSet.ιChainComplex_d

#check @SSet.chainComplex_hom_ext
#print axioms SSet.chainComplex_hom_ext

#check @Submodule.mapQ
#print axioms Submodule.mapQ

#check @Submodule.Quotient.equiv
#print axioms Submodule.Quotient.equiv

#check @Submodule.Quotient.eq
#print axioms Submodule.Quotient.eq
