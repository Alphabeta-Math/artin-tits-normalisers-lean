import SingularNerve
import EtaBoundaryReduction
import ComparisonAdapters
import Adapter
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
open CategoryTheory Opposite
open scoped Simplicial
namespace Integration
/- Alphabeta Math, Research insight 01, Argument and next steps, step 1:
https://alphabetamath.cc/research-portal/artin-tits-normalisers-2509-21915/open-questions-and-potential-solutions
The chosen-path groupoid equivalence and actual chain homotopies replace its
resolution shorthand. The sole topological boundary-extension theorem remains
an explicit argument below. It is neither assumed as an axiom nor claimed proved.
-/
lemma eta_characterizes (B : TopCat.{0}) :
    AsphericalEta.CharacterizesEta B (SingularNerve.eta B) := by
  constructor
  · intro s
    exact ComposableArrows.ext₀ rfl
  · intro s
    refine ComposableArrows.ext (fun i => ?_) ?_
    · fin_cases i <;> rfl
    · intro i hi
      change i < 1 at hi
      have hi0 : i = 0 := by omega
      subst i
      simp only [eqToHom_refl, Category.id_comp, Category.comp_id]
      change Path.Homotopic.Quotient.mk (SingularNerve.edge s 0 1) =
        Path.Homotopic.Quotient.mk (AsphericalEta.affineEdge B s)
      congr 1
      ext t
      rw [SingularNerve.edge_apply]
      rfl

def chainEquivOfSimplicialInverse {S T : SSet.{0}} (k : S ⟶ T) (r : T ⟶ S)
    (hkr : SSet.Homotopy (k ≫ r) (𝟙 S))
    (hrk : SSet.Homotopy (r ≫ k) (𝟙 T)) :
    _root_.HomotopyEquiv (S.chainComplex FiniteCWSubtask.ratObj)
      (T.chainComplex FiniteCWSubtask.ratObj) := by
  let F := (SSet.chainComplexFunctor.{0,0,1} (ModuleCat.{0} Rat)).obj
    FiniteCWSubtask.ratObj
  refine { hom := SSet.chainComplexMap k FiniteCWSubtask.ratObj
           inv := SSet.chainComplexMap r FiniteCWSubtask.ratObj
           homotopyHomInvId := ?_
           homotopyInvHomId := ?_ }
  · have h := hkr.chainComplexMap FiniteCWSubtask.ratObj
    change _root_.Homotopy (F.map (k ≫ r)) (F.map (𝟙 S)) at h
    rw [CategoryTheory.Functor.map_comp, CategoryTheory.Functor.map_id] at h
    exact h
  · have h := hrk.chainComplexMap FiniteCWSubtask.ratObj
    change _root_.Homotopy (F.map (r ≫ k)) (F.map (𝟙 T)) at h
    rw [CategoryTheory.Functor.map_comp, CategoryTheory.Functor.map_id] at h
    exact h

lemma nerveMap_id (C : Type) [Category.{0} C] :
    nerveMap (𝟭 C) = 𝟙 (nerve C) :=
  nerveFunctor.map_id (Cat.of C)

def nerveChainEquiv {C D : Type} [Category.{0} C] [Category.{0} D] (E : C ≌ D) :
    _root_.HomotopyEquiv ((nerve C).chainComplex FiniteCWSubtask.ratObj)
      ((nerve D).chainComplex FiniteCWSubtask.ratObj) := by
  have hkr : SSet.Homotopy (nerveMap E.functor ≫ nerveMap E.inverse) (𝟙 (nerve C)) := by
    simpa only [ClassifyingGroupoid.nerveMap_comp_eq, nerveMap_id] using
      ClassifyingGroupoid.nerveNatTransHomotopy E.unitIso.inv
  have hrk : SSet.Homotopy (nerveMap E.inverse ≫ nerveMap E.functor) (𝟙 (nerve D)) := by
    simpa only [ClassifyingGroupoid.nerveMap_comp_eq, nerveMap_id] using
      ClassifyingGroupoid.nerveNatTransHomotopy E.counitIso.hom
  exact chainEquivOfSimplicialInverse (nerveMap E.functor) (nerveMap E.inverse) hkr hrk

def kappaChainInverse (supply : AsphericalEta.AsphericalEtaBoundaryLifting)
    (G : Type) [Group G] (B : TopCat.{0}) (b : B)
    (h : TauCeti.IsAspherical B b) (cw : Topology.CWComplex (Set.univ : Set B))
    (e : MulOpposite (FundamentalGroup B b) ≃* G) :
    FirstConjunct.ChainInverse
      (ClassifyingGroupoid.kappa SingularNerve.eta G B b h cw e) := by
  letI : PathConnectedSpace B := h.pathConnectedSpace
  let a := AsphericalEta.rationalComparisonOfSupplier supply B b h cw
    (SingularNerve.eta B) (eta_characterizes B)
  let q := nerveChainEquiv (ClassifyingGroupoid.equivalence B b e)
  let w := a.trans q
  have hw : w.hom = SSet.chainComplexMap
      (ClassifyingGroupoid.kappa SingularNerve.eta G B b h cw e)
      FiniteCWSubtask.ratObj := by
    change SSet.chainComplexMap (SingularNerve.eta B) FiniteCWSubtask.ratObj ≫
      SSet.chainComplexMap (nerveMap (ClassifyingGroupoid.F B b e))
        FiniteCWSubtask.ratObj = _
    exact (((SSet.chainComplexFunctor.{0,0,1} (ModuleCat.{0} Rat)).obj
      FiniteCWSubtask.ratObj).map_comp _ _).symm
  refine { inv := w.inv, homInv := ?_, invHom := ?_ }
  · rw [← hw]
    exact w.homotopyHomInvId
  · rw [← hw]
    exact w.homotopyInvHomId

/- Conditional integration only: the accepted endpoint is reproduced verbatim.
All algebra, the SAME classifying family and its naturality are discharged.
The map-specific topological boundary-lifting hypothesis is still unproved.
Research insight 01 step 1 does not itself supply that Lean theorem. -/

theorem acceptedEndpoint_of_boundaryLifting
    (supply : AsphericalEta.AsphericalEtaBoundaryLifting) :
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
  exact FirstConjunct.assembleComparison
    (ClassifyingGroupoid.kappa SingularNerve.eta)
    (kappaChainInverse supply)
    (ClassifyingGroupoid.kappaHomotopy SingularNerve.eta
      (fun _ _ f => SingularNerve.eta_naturality f))

#print axioms eta_characterizes
#print axioms chainEquivOfSimplicialInverse
#print axioms nerveChainEquiv
#print axioms kappaChainInverse
#print axioms acceptedEndpoint_of_boundaryLifting
end Integration
