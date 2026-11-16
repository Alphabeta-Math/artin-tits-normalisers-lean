/-
SPDX-License-Identifier: Apache-2.0
Alphabeta proof steps 1.4, 2.2 and 3.2:
https://alphabetamath.cc/item/lem-a-finitely-punctured-disk-retracts-to-a-wedge-of-circles
We use the proved free-groupoid path cover and its arborescence contraction,
rather than duplicating a second geometric Cayley realization.  The quotient
comparison ExactWedge.bouquetHomeo is explicit and has already been checked.
In particular, neither a contractible cover nor the covering property is an
unproved input.  The arborescence contraction uses closed-edge formulas and
quotient-product descent; its continuity is supplied by TreeContraction.lean.
This classical mathlib implementation does not certify the source's
choice-free prose: its actual kernel axiom footprint is printed below.
-/
import ExactWedge
import TauCeti.Topology.Homotopy.HomotopyGroup.Covering
import ArtinAsphericityVendor.Topology.Homotopy.HomotopyGroup.HomotopyEquiv

open CategoryTheory Quiver FiniteGraphFreeGroup PresentationComplex
noncomputable section

namespace ExactWedge

-- The surjectivity hypothesis needed for arbitrary basepoints is proved,
-- since Mathlib's IsCoveringMap alone permits empty fibers.
theorem graphCover_surjective {V : Type} [Quiver V] [WeaklyConnected V] (root : V) :
    Function.Surjective (graphCoverRealizationProjection root) := by
  letI : PathConnectedSpace (graphRealization V) := graphRealization_pathConnected root
  let p := graphCoverRealizationProjection root
  have hp : IsCoveringMap p := graphCoverRealizationProjection_isCovering root
  let e := graphVertex (graphCoverRootVertex root)
  have he : p e = graphVertex root := graphRealizationMap_vertex _ _
  intro x
  let γ := PathConnectedSpace.somePath (graphVertex root) x
  have hγ : γ.toContinuousMap 0 = p e := γ.source.trans he.symm
  refine ⟨hp.liftPath γ.toContinuousMap e hγ 1, ?_⟩
  exact (congrFun (hp.liftPath_lifts γ.toContinuousMap e hγ) 1).trans γ.target

-- Step 3.2, at every basepoint, for exactly the quotient in the accepted endpoint.
theorem higher (k : ℕ) (w : W k) (j : ℕ) (hj : 2 ≤ j) :
    Subsingleton (HomotopyGroup.Pi j (W k) w) := by
  let root : Vertex (Fin k) := default
  let h := bouquetHomeo k
  let x := h.symm w
  have hc := graphCoverRealizationProjection_isCovering root
  obtain ⟨e, he⟩ := graphCover_surjective root x
  have hx : Subsingleton (HomotopyGroup.Pi j (B k) x) := by
    rw [← he]
    obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le hj
    simpa only [Nat.add_comm] using
      (hc.homotopyGroupPiMulEquiv e n).symm.toEquiv.injective.subsingleton
  letI : Subsingleton (HomotopyGroup (Fin j) (B k) (h.symm.toHomotopyEquiv.toFun w)) := hx
  have hh := HomotopyGroup.equivOfHomotopyEquiv (N := Fin j) h.symm.toHomotopyEquiv w
  exact hh.injective.subsingleton

#print axioms higher
#print axioms graphCoverRealizationProjection_isCovering
#print axioms graphCoverRealization_contractible
end ExactWedge
