import ScalarExtension

noncomputable section
open TensorProduct

namespace ScalarExtension

variable {V W : Type} [AddCommGroup V] [Module ℚ V]
  [AddCommGroup W] [Module ℚ W]

noncomputable def kernelBaseChange (d : V →ₗ[ℚ] W) :
    ℂ ⊗[ℚ] LinearMap.ker d ≃ₗ[ℂ] LinearMap.ker (d.baseChange ℂ) :=
  LinearMap.tensorKerEquiv ℂ ℂ d

noncomputable def quotientBaseChange (B : Submodule ℚ V) :
    ℂ ⊗[ℚ] (V ⧸ B) ≃ₗ[ℂ] (ℂ ⊗[ℚ] V) ⧸ B.baseChange ℂ :=
  AlgebraTensorModule.tensorQuotientEquiv ℂ ℚ ℂ B

variable {WC : Type} [AddCommGroup WC] [Module ℂ WC]

noncomputable def quotientTransport (B : Submodule ℚ V) (D : Submodule ℂ WC)
    (e : ℂ ⊗[ℚ] V ≃ₗ[ℂ] WC)
    (h : (B.baseChange ℂ).map e.toLinearMap = D) :
    ℂ ⊗[ℚ] (V ⧸ B) ≃ₗ[ℂ] WC ⧸ D :=
  (quotientBaseChange B).trans (Submodule.Quotient.equiv _ _ e h)

theorem quotientTransport_tmul (B : Submodule ℚ V) (D : Submodule ℂ WC)
    (e : ℂ ⊗[ℚ] V ≃ₗ[ℂ] WC)
    (h : (B.baseChange ℂ).map e.toLinearMap = D) (z : ℂ) (v : V) :
    quotientTransport B D e h (z ⊗ₜ[ℚ] B.mkQ v) = D.mkQ (e (z ⊗ₜ[ℚ] v)) := rfl

noncomputable def finiteFunctionBaseChange (ι : Type) [Fintype ι] :
    ℂ ⊗[ℚ] (ι → ℚ) ≃ₗ[ℂ] (ι → ℂ) := by
  classical
  exact TensorProduct.piScalarRight ℚ ℂ ℂ ι

theorem finiteFunctionBaseChange_tmul (ι : Type) [Fintype ι] (z : ℂ) (a : ι → ℚ) :
    finiteFunctionBaseChange ι (z ⊗ₜ[ℚ] a) = fun i => z * (a i : ℂ) := by
  classical
  ext i
  simp [finiteFunctionBaseChange, TensorProduct.piScalarRight_apply,
    TensorProduct.piScalarRightHom_tmul, Algebra.smul_def, mul_comm]

open CategoryTheory

/-- This algebraic homology base-change theorem does not require finite modules.
    Finiteness is needed separately to compare the coefficient cochain complexes. -/
noncomputable def flatHomologyIso (S : ShortComplex (ModuleCat.{0} ℚ)) :
    (S.map (ModuleCat.extendScalars (algebraMap ℚ ℂ))).homology ≅
      (ModuleCat.extendScalars (algebraMap ℚ ℂ)).obj S.homology := by
  have hf : (algebraMap ℚ ℂ).Flat := RingHom.flat_algebraMap_iff.mpr inferInstance
  letI := ModuleCat.preservesFiniteLimits_extendScalars_of_flat hf
  exact S.mapHomologyIso _

end ScalarExtension
