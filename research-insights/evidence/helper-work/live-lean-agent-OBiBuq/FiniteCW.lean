import ArtinDeligne
import Proofs.UniversalBrinkHowlettCover
import Proofs.AtomicMatsumoto
import Proofs.StandardGeodesicCorrespondence
import Mathlib.AlgebraicTopology.SingularHomology.HomotopyInvariance
import Mathlib.Topology.CWComplex.Classical.Finite
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.LinearAlgebra.Quotient.Basic

noncomputable section
namespace FiniteCWSubtask
open CategoryTheory

abbrev simplices (S : SSet.{0}) (n : ℕ) := S.obj (Opposite.op (SimplexCategory.mk n))
abbrev cochains (S : SSet.{0}) (n : ℕ) := simplices S n → ℚ

def differential (S : SSet.{0}) (n : ℕ) : cochains S n →ₗ[ℚ] cochains S (n+1) where
  toFun a s := Finset.univ.sum fun i : Fin (n+2) =>
    (-1 : ℚ)^i.val * a (S.map (Opposite.op (SimplexCategory.δ i)) s)
  map_add' a b := by
    funext s
    simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib]
  map_smul' r a := by
    funext s
    change (∑ i : Fin (n+2), (-1 : ℚ)^i.val * (r * a _)) =
      r * (∑ i : Fin (n+2), (-1 : ℚ)^i.val * a _)
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i hi
    exact mul_left_comm _ _ _

section Algebra
variable {V : ℕ → Type} [∀ n, AddCommGroup (V n)] [∀ n, Module ℚ (V n)]

def boundaries (d : ∀ n, V n →ₗ[ℚ] V (n+1)) : ∀ n, Submodule ℚ (V n)
  | 0 => ⊥
  | m+1 => LinearMap.range (d m)

abbrev H (d : ∀ n, V n →ₗ[ℚ] V (n+1)) (n : ℕ) :=
  (LinearMap.ker (d n)) ⧸
    (boundaries d n).comap (LinearMap.ker (d n)).subtype

theorem finite_quotient (d : ∀ n, V n →ₗ[ℚ] V (n+1)) (n : ℕ)
    [FiniteDimensional ℚ (V n)] : FiniteDimensional ℚ (H d n) := by
  infer_instance

theorem zero_quotient (d : ∀ n, V n →ₗ[ℚ] V (n+1)) (n : ℕ)
    [Subsingleton (V n)] : Subsingleton (H d n) := by
  infer_instance
end Algebra

abbrev singularH (X : TopCat.{0}) (n : ℕ) := H (differential (TopCat.toSSet.obj X)) n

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

abbrev singularChains (X : TopCat.{0}) :=
  ((AlgebraicTopology.singularChainComplexFunctor.{0,0,1} (ModuleCat.{0} ℚ)).obj ratObj).obj X

def singularChainHomotopyEquiv {K X : TopCat.{0}} (e : ContinuousMap.HomotopyEquiv K X) :
    _root_.HomotopyEquiv (singularChains K) (singularChains X) where
  hom := ((AlgebraicTopology.singularChainComplexFunctor.{0,0,1} (ModuleCat.{0} ℚ)).obj ratObj).map
    (TopCat.ofHom e.toFun)
  inv := ((AlgebraicTopology.singularChainComplexFunctor.{0,0,1} (ModuleCat.{0} ℚ)).obj ratObj).map
    (TopCat.ofHom e.invFun)
  homotopyHomInvId := by
    let h : TopCat.Homotopy (TopCat.ofHom e.toFun ≫ TopCat.ofHom e.invFun) (𝟙 K) := e.left_inv.some
    let F := (AlgebraicTopology.singularChainComplexFunctor.{0,0,1} (ModuleCat.{0} ℚ)).obj ratObj
    change _root_.Homotopy (F.map _ ≫ F.map _) (𝟙 (F.obj _))
    rw [← F.map_comp, ← F.map_id]
    exact h.singularChainComplexFunctorObjMap ratObj
  homotopyInvHomId := by
    let h : TopCat.Homotopy (TopCat.ofHom e.invFun ≫ TopCat.ofHom e.toFun) (𝟙 X) := e.right_inv.some
    let F := (AlgebraicTopology.singularChainComplexFunctor.{0,0,1} (ModuleCat.{0} ℚ)).obj ratObj
    change _root_.Homotopy (F.map _ ≫ F.map _) (𝟙 (F.obj _))
    rw [← F.map_comp, ← F.map_id]
    exact h.singularChainComplexFunctorObjMap ratObj

def singularHomotopyEquiv {K X : TopCat.{0}} (e : ContinuousMap.HomotopyEquiv K X) (n : ℕ) :
    singularH X n ≃ₗ[ℚ] singularH K n :=
  (categoricalQuotientEquiv (TopCat.toSSet.obj X) n).symm |>.trans
    ((dualHomotopyEquiv (singularChainHomotopyEquiv e) n).trans
      (categoricalQuotientEquiv (TopCat.toSSet.obj K) n))

/-- A missing theorem specification, NOT an axiom or proved theorem. -/
def CellularComparison : Prop :=
  ∀ (K : TopCat.{0}) (cw : Topology.CWComplex (Set.univ : Set K)),
    letI := cw
    Topology.CWComplex.Finite (Set.univ : Set K) →
    ∃ d : ∀ n, (Topology.CWComplex.cell (Set.univ : Set K) n → ℚ) →ₗ[ℚ]
                 (Topology.CWComplex.cell (Set.univ : Set K) (n+1) → ℚ),
      (∀ n, (d (n+1)).comp (d n) = 0) ∧
      ∀ n, Nonempty (H d n ≃ₗ[ℚ] singularH K n)

/-- This reduction is conditional on the stated missing comparison theorem. -/
theorem finiteness_and_vanishing_of_comparison (comparison : CellularComparison)
    (X : TopCat.{0})
    (h : ∃ (K : TopCat.{0}) (cw : Topology.CWComplex (Set.univ : Set K)),
      letI := cw
      Topology.CWComplex.Finite (Set.univ : Set K) ∧
        Nonempty (ContinuousMap.HomotopyEquiv K X)) :
    (∀ n, FiniteDimensional ℚ (singularH X n)) ∧
      ∃ N : ℕ, ∀ n, N ≤ n → Subsingleton (singularH X n) := by
  obtain ⟨K, cw, hfin, ⟨e⟩⟩ := h
  letI := cw
  letI := hfin
  obtain ⟨d, _, he⟩ := comparison K cw hfin
  let heX (n : ℕ) := (he n).some.trans (singularHomotopyEquiv e n).symm
  constructor
  · intro n
    letI := Topology.CWComplex.FiniteType.finite_cell (C := (Set.univ : Set K)) (D := (∅ : Set K)) n
    letI : FiniteDimensional ℚ (H d n) := finite_quotient d n
    exact (heX n).finiteDimensional
  · have hempty := Topology.CWComplex.FiniteDimensional.eventually_isEmpty_cell
      (C := (Set.univ : Set K)) (D := (∅ : Set K))
    obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp hempty
    refine ⟨N, fun n hn => ?_⟩
    letI := hN n hn
    letI : Subsingleton (H d n) := zero_quotient d n
    exact (heX n).symm.injective.subsingleton

/-- Uses the literal accepted cohomology definition; the comparison is an explicit hypothesis. -/
theorem accepted_finite_conclusions (comparison : CellularComparison) :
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
∀ X : TopCat.{0},
  (∃ (K : TopCat.{0}) (cw : Topology.CWComplex (Set.univ : Set K)),
    letI := cw;
    Topology.CWComplex.Finite (Set.univ : Set K) ∧
      Nonempty (ContinuousMap.HomotopyEquiv K X)) →
  (∀ n : ℕ, FiniteDimensional ℚ (cohomology ℚ (TopCat.toSSet.obj X) n)) ∧
  (∃ N : ℕ, ∀ n : ℕ, N ≤ n → Subsingleton (cohomology ℚ (TopCat.toSSet.obj X) n)) := by
  dsimp only
  exact finiteness_and_vanishing_of_comparison comparison

#print axioms singularHomotopyEquiv
#print axioms finiteness_and_vanishing_of_comparison
#print axioms accepted_finite_conclusions

end FiniteCWSubtask
