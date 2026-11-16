import Coordinates
noncomputable section
namespace WhiteheadAssembly
@[reducible] local instance (α : Type) : DecidableEq α := Classical.decEq α
open WhiteheadInternal
variable {ι : Type} {V : ι → Type} (A : ∀ i, PreAbstractSimplicialComplex (V i))
example (i : ι) (k : realization (V i) (A i)) : sumEquiv A ⟨i,k⟩ = join A i k := by rfl
example [∀i,TopologicalSpace (realization (V i) (A i))] :
    Continuous (fun x : (Σ i, realization (V i) (A i)) => (sumEquiv A).symm ((sumEquiv A) x)) := by
  simp only [Equiv.symm_apply_apply]
  exact continuous_id
end WhiteheadAssembly
