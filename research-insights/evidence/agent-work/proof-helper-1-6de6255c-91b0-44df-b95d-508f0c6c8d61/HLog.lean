import Mathlib.Analysis.Complex.CoveringMap
import Mathlib.Topology.Homotopy.Lifting
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Topology.Algebra.Module.LocallyConvex
import Mathlib.Geometry.Convex.ConvexSpace.Topology

set_option autoImplicit false

theorem hlog_local_check :
    ∀ (n : Nat)
      (g : ContinuousMap (Convexity.StdSimplex Real (Fin (n + 1))) Complex),
      (∀ t, g t ≠ 0) →
      ∃ L : ContinuousMap (Convexity.StdSimplex Real (Fin (n + 1))) Complex,
        ∀ t, Complex.exp (L t) = g t := by
  let Δ := fun n : Nat => Convexity.StdSimplex Real (Fin (n + 1))
  have hlog : ∀ (n : Nat) (g : ContinuousMap (Δ n) Complex),
      (∀ t, g t ≠ 0) →
      ∃ L : ContinuousMap (Δ n) Complex, ∀ t, Complex.exp (L t) = g t := by
    intro n g hg
    let w : Δ n → (Fin (n + 1) → Real) := fun t => t.weights
    have hw : Convex Real (Set.range w) := by
      rw [show Set.range w = _ from
        Convexity.StdSimplex.range_toFun_comp_weights]
      intro x hx y hy a b ha hb hab
      simp only [Set.mem_inter_iff, Set.mem_iInter, Set.mem_ofPred_eq] at hx hy ⊢
      constructor
      · intro i
        exact add_nonneg (mul_nonneg ha (hx.1 i)) (mul_nonneg hb (hy.1 i))
      · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul,
          Finset.sum_add_distrib, ← Finset.mul_sum, hx.2, hy.2, mul_one]
        exact hab
    have hne : (Set.range w).Nonempty :=
      ⟨w (Convexity.StdSimplex.single (0 : Fin (n + 1))),
        ⟨Convexity.StdSimplex.single (0 : Fin (n + 1)), rfl⟩⟩
    let e : Δ n ≃ₜ Set.range w :=
      (Convexity.StdSimplex.isEmbedding_toFun_comp_weights Real (Fin (n + 1))).toHomeomorph
    let : ContractibleSpace (Set.range w) := hw.contractibleSpace hne
    let : LocallyPathConnectedSpace (Set.range w) := hw.locallyPathConnectedSpace
    let : ContractibleSpace (Δ n) := e.contractibleSpace
    let : LocallyPathConnectedSpace (Δ n) := e.symm.locallyPathConnectedSpace
    let v : Δ n := Convexity.StdSimplex.single (0 : Fin (n + 1))
    obtain ⟨L, hL, _⟩ :=
      Complex.isCoveringMapOn_exp.existsUnique_continuousMap_lifts g
        (a₀ := v) (e₀ := Complex.log (g v)) (Complex.exp_log (hg v))
        (fun t => by simpa using hg t)
    exact ⟨L, fun t => congrFun hL.2 t⟩
  exact hlog

#print axioms hlog_local_check
