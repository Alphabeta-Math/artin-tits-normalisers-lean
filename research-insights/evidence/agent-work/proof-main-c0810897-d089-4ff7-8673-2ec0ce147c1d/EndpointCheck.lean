import EtaBoundaryReduction
set_option autoImplicit false
noncomputable section
def boundaryLiftingStatement : Prop :=
let singular := fun (B : TopCat.{0}) => TopCat.toSSet.obj B;
let piNerve := fun (B : TopCat.{0}) => CategoryTheory.nerve (FundamentalGroupoid B);
let affineEdge := fun (B : TopCat.{0})
    (s : (singular B).obj (Opposite.op (SimplexCategory.mk 1))) =>
  ({ toFun := fun t => B.toSSetObjEquiv (Opposite.op (SimplexCategory.mk 1)) s
        (Convexity.StdSimplex.homeomorphI.symm t)
     continuous_toFun := (B.toSSetObjEquiv (Opposite.op (SimplexCategory.mk 1)) s).continuous.comp
        Convexity.StdSimplex.homeomorphI.symm.continuous
     source' := by simp
     target' := by simp } :
    Path ((B.toSSetObjEquiv (Opposite.op (SimplexCategory.mk 1)) s) (.single 0))
      ((B.toSSetObjEquiv (Opposite.op (SimplexCategory.mk 1)) s) (.single 1)));
∀ (B : TopCat.{0}) (b : B), TauCeti.IsAspherical B b →
  Topology.CWComplex (Set.univ : Set B) →
  ∀ eta : CategoryTheory.NatTrans (singular B) (piNerve B),
    ((∀ s : (singular B).obj (Opposite.op (SimplexCategory.mk 0)),
        eta.app (Opposite.op (SimplexCategory.mk 0)) s =
          CategoryTheory.ComposableArrows.mk₀
            (FundamentalGroupoid.mk
              (B.toSSetObjEquiv (Opposite.op (SimplexCategory.mk 0)) s (.single 0)))) ∧
      (∀ s : (singular B).obj (Opposite.op (SimplexCategory.mk 1)),
        eta.app (Opposite.op (SimplexCategory.mk 1)) s =
          CategoryTheory.ComposableArrows.mk₁
            (FundamentalGroupoid.fromPath (Path.Homotopic.Quotient.mk (affineEdge B s))))) →
    ∀ n : Nat, CategoryTheory.HasLiftingProperty (SSet.boundary n).ι eta
example : boundaryLiftingStatement = AsphericalEta.AsphericalEtaBoundaryLifting := rfl
#print axioms boundaryLiftingStatement
