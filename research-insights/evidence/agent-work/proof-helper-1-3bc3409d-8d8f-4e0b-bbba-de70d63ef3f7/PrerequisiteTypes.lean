import SkeletonParts
import RationalExcision

noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicTopology Topology
namespace FiniteCWSingularHomologyEuler

-- A second, smaller independent prerequisite: the disk-boundary relative calculation.
-- This proposition definition has NO proof and is not used as an assumption elsewhere.
def DiskBoundaryHomology : Prop :=
  ∀ n : ℕ,
    let D : Set (Fin n → ℝ) := Metric.closedBall 0 1
    let S : Set (Fin n → ℝ) := Metric.sphere 0 1
    let h : S ⊆ D := Metric.sphere_subset_closedBall
    Nonempty ((singularPair (X := TopCat.of (Fin n → ℝ)) h).homology Q n ≅ Q) ∧
    ∀ k : ℕ, k ≠ n →
      IsZero ((singularPair (X := TopCat.of (Fin n → ℝ)) h).homology Q k)

#check DiskBoundaryHomology
#check SkeletonCellHomology
#print axioms skeleton_relative_isZero_of_isEmpty
#print axioms rationalExcision_isIso
end FiniteCWSingularHomologyEuler
