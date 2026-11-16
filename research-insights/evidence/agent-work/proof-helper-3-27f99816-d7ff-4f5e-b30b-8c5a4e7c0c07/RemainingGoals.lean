import TorusLogarithm

/- Exact internal goal from task 3. Alphabeta Math, Research insight 01,
numbered argument 2, D-os-definition and D-os-comparison:
https://alphabetamath.cc/research-portal/artin-tits-normalisers-2509-21915/open-questions-and-potential-solutions
This definition is a proposition; the theorem below supplies its proof. -/
namespace RemainingGoals

def DominatedLogarithm : Prop :=
  ∀ c a : Complex, (‖c‖ < ‖a‖ ∨ ‖a‖ < ‖c‖) →
    ∃ L : ContinuousMap (MeridianChains.Delta 1) Complex,
      (∀ t, Complex.exp (L t) = c + a * MeridianChains.phase (t.weights (1 : Fin 2))) ∧
      L (Convexity.StdSimplex.single (1 : Fin 2)) -
        L (Convexity.StdSimplex.single (0 : Fin 2)) =
        if ‖c‖ < ‖a‖ then 2 * (Real.pi : Complex) * Complex.I else 0

theorem dominatedLogarithm_proved : DominatedLogarithm :=
  _root_.DominatedLogarithm.dominated_logarithm

end RemainingGoals
