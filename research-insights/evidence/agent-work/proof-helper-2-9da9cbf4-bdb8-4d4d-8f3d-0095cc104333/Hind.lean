import Mathlib.Analysis.Complex.CoveringMap
import Mathlib.Geometry.Convex.ConvexSpace.PathConnectedSpaceStdSimplex
import Mathlib.Tactic

theorem hind_checked
    (L K : ContinuousMap (Convexity.StdSimplex Real (Fin 2)) Complex)
    (hLK : ∀ t, Complex.exp (L t) = Complex.exp (K t)) :
    L (Convexity.StdSimplex.single (1 : Fin 2)) -
        L (Convexity.StdSimplex.single (0 : Fin 2)) =
      K (Convexity.StdSimplex.single (1 : Fin 2)) -
        K (Convexity.StdSimplex.single (0 : Fin 2)) := by
  let Δ := fun n : Nat => Convexity.StdSimplex Real (Fin (n + 1))
  have hind : ∀ (L K : ContinuousMap (Δ 1) Complex),
      (∀ t, Complex.exp (L t) = Complex.exp (K t)) →
      L (Convexity.StdSimplex.single (1 : Fin 2)) -
          L (Convexity.StdSimplex.single (0 : Fin 2)) =
        K (Convexity.StdSimplex.single (1 : Fin 2)) -
          K (Convexity.StdSimplex.single (0 : Fin 2)) := by
    intro L K hLK
    have : PathConnectedSpace (Δ 1) :=
      Convexity.StdSimplex.pathConnectedSpace (Fin 2)
    have : PreconnectedSpace (Δ 1) := inferInstance
    have hexp : ∀ t : Δ 1, Complex.exp (L t - K t) = 1 := by
      intro t
      rw [Complex.exp_sub, hLK t, div_self (Complex.exp_ne_zero (K t))]
    have hconst := Complex.isCoveringMap_exp.const_of_comp
      (g := fun t : Δ 1 => L t - K t)
      (L.continuous.sub K.continuous)
      (fun t t' => Subtype.ext ((hexp t).trans (hexp t').symm))
      (Convexity.StdSimplex.single (1 : Fin 2))
      (Convexity.StdSimplex.single (0 : Fin 2))
    linear_combination hconst
  exact hind L K hLK

#print axioms hind_checked
