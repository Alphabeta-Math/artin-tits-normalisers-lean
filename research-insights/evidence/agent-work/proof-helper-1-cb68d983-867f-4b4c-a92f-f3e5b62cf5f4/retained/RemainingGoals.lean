import NBCPairingMatrix
import MeridianChains
import CupEvaluation

/-! These are internal helper goals, not asserted theorems or added hypotheses
on ArrangementNBCSingularIndependence. Research insight 01, numbered argument 2,
invokes the comparison; these elementary algebraic and singular-chain arguments
supply ingredients of an independent proof of that comparison's injectivity. -/

namespace RemainingGoals

def Straightening : Prop :=
  ∀ (A Q : Type) [LinearOrder A] [Finite A] [Ring Q] [Algebra Complex Q]
    (q : NBCSupport.E A →ₐ[Complex] Q), NBCSupport.BoundaryStraightening q

abbrev CubeCycle : Prop := MeridianChains.CubeCycleEndpoint

def DominatedLogarithm : Prop :=
  ∀ c a : Complex, (‖c‖ < ‖a‖ ∨ ‖a‖ < ‖c‖) →
    ∃ L : ContinuousMap (MeridianChains.Delta 1) Complex,
      (∀ t, Complex.exp (L t) = c + a * MeridianChains.phase (t.weights (1 : Fin 2))) ∧
      L (Convexity.StdSimplex.single (1 : Fin 2)) -
        L (Convexity.StdSimplex.single (0 : Fin 2)) =
        if ‖c‖ < ‖a‖ then 2 * (Real.pi : Complex) * Complex.I else 0

def FlagTorusData : Prop :=
  ∀ (V : Type) [NormedAddCommGroup V] [NormedSpace Complex V]
    [FiniteDimensional Complex V]
    (A : Set (Submodule Complex V)) [Finite A] [LinearOrder A]
    (hcodim : ∀ H : A, Module.finrank Complex (V ⧸ H.val) = 1)
    (α : A → V →L[Complex] Complex)
    (hker : ∀ H : A, LinearMap.ker (α H).toLinearMap = H.val)
    (n : Nat) (b : NBCSupport.NBC A n),
    ∃ (v : Fin (n + 1) → V) (r : Fin (n + 1) → Complex)
      (d : A → Fin (n + 1)),
      (∀ H : A,
        (∑ i ∈ (Finset.univ : Finset (Fin (n + 1))).erase (d H),
          ‖r i * α H (v i)‖) < ‖r (d H) * α H (v (d H))‖) ∧
      (∀ (i : Fin n) (H : A),
        d H = i.succ ↔
          H ∈ (ArrangementBridge.M A α).closure
            ((NBCPairingMatrix.tuple A n b) '' {k : Fin n | i ≤ k}) ∧
          H ∉ (ArrangementBridge.M A α).closure
            ((NBCPairingMatrix.tuple A n b) '' {k : Fin n | i < k}))

end RemainingGoals
