import Mathlib
import ResearchProofs.SingularComplexCupAlgebra
import ResearchProofs.NormalizedLogarithmicSingularCocycles

-- Research insight 01, numbered argument 2: once actual singular cycles give
-- Kronecker evaluations, apply this finite-relation argument. The construction
-- of those cycles and their evaluations is a separate, still missing argument.
example {ι M : Type} [DecidableEq ι] [AddCommGroup M] [Module Complex M]
    (v : ι → M) (p : ι → M →ₗ[Complex] Complex)
    (hp : ∀ i j, p i (v j) = if i = j then 1 else 0) :
    LinearIndependent Complex v := by
  classical
  refine linearIndependent_iff'.mpr ?_
  intro s g h i hi
  have h' := congrArg (p i) h
  simpa [map_sum, map_smul, hp, Finset.sum_ite_eq', hi] using h'
