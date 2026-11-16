/- SPDX-License-Identifier: Apache-2.0 -/
import Meridian
import WedgeHigher
import Obligations

open scoped unitInterval
noncomputable section

namespace PuncturedAssembly
open Meridian

-- This is the single remaining geometric comparison interface. It is a
-- definition of a proposition, not an axiom or an installed proof instance.
-- Alphabeta steps 1.2, 1.3, 2.1, 3.1, 4.1 and 5.1 motivate its construction.
-- It contains no fundamental-group or higher-homotopy conclusion.
def PlaneGeometry : Prop :=
  ∀ (k : ℕ) (p : Fin k → ℂ), Function.Injective p →
    ∃ e : ContinuousMap.HomotopyEquiv (ExactWedge.W k) (X Set.univ p),
      ∀ i : Fin k, ∃ r : ℝ, 0 < r ∧ Isolates Set.univ p i r ∧
        ∃ a : X Set.univ p, a.val = p i + Complex.ofReal r ∧
          ∃ α : Path (e (ExactWedge.w0 k)) a, ∃ c : Path a a,
            (∀ t : unitInterval, (c t).val = round (p i) r t) ∧
            ((ExactWedge.sigma i).map e.continuous).Homotopic ((α.trans c).trans α.symm)

def Conclusions {k : ℕ} (U : Set ℂ) (p : Fin k → ℂ) : Prop :=
  Nonempty (ContinuousMap.HomotopyEquiv (X U p) (ExactWedge.W k)) ∧
  (∃ b : X U p, ∃ e : FreeGroup (Fin k) ≃* FundamentalGroup (X U p) b,
    ∀ i : Fin k, ∃ r : ℝ, 0 < r ∧ Isolates U p i r ∧
      ∃ a : X U p, a.val = p i + Complex.ofReal r ∧
      ∃ α : Path b a, ∃ c : Path a a,
        (∀ t : unitInterval, (c t).val = round (p i) r t) ∧
        e (FreeGroup.of i) = FundamentalGroup.fromPath
          (Path.Homotopic.Quotient.mk ((α.trans c).trans α.symm))) ∧
  (∀ (x : X U p) (j : ℕ), 2 ≤ j → Subsingleton (HomotopyGroup.Pi j (X U p) x)) ∧
  (k = 0 → ContractibleSpace (X U p))

-- The algebraic and higher-homotopy stages are fully proved here, conditional
-- only on PlaneGeometry. No desired conclusion is installed unconditionally.
theorem plane_of_geometry (G : PlaneGeometry) (k : ℕ) (p : Fin k → ℂ)
    (hp : Function.Injective p) : Conclusions Set.univ p := by
  obtain ⟨E, hE⟩ := G k p hp
  let f : FundamentalGroup (ExactWedge.W k) (ExactWedge.w0 k) ≃*
      FundamentalGroup (X Set.univ p) (E (ExactWedge.w0 k)) :=
    (FundamentalGroupoidFunctor.equivOfHomotopyEquiv E).fullyFaithfulFunctor.mulEquivEnd
      (FundamentalGroupoid.mk (ExactWedge.w0 k))
  -- Steps 5.1 and F2: preserve the positively oriented free generators.
  have hf (i : Fin k) :
      ((ExactWedge.e k).trans f) (FreeGroup.of i) =
        FundamentalGroup.fromPath (.mk ((ExactWedge.sigma i).map E.continuous)) := by
    rw [MulEquiv.trans_apply, ExactWedge.e_of]
    rfl
  refine ⟨⟨E.symm⟩, ⟨E (ExactWedge.w0 k), (ExactWedge.e k).trans f, ?_⟩, ?_, ?_⟩
  · intro i
    obtain ⟨r, hr, hi, a, ha, α, c, hc, hhom⟩ := hE i
    refine ⟨r, hr, hi, a, ha, α, c, hc, ?_⟩
    exact (hf i).trans (congrArg FundamentalGroup.fromPath (Path.Homotopic.Quotient.eq.mpr hhom))
  -- Step 6.1: the equivOfHomotopyEquiv interface handles every basepoint.
  · exact transportHigherVanishing E.symm (ExactWedge.higher k)
  -- Step 1.2: direct zero-puncture contraction in the literal plane subtype.
  · intro hk
    subst k
    exact zeroPlane p

#print axioms plane_of_geometry
end PuncturedAssembly
