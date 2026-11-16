import ScalarExtension

noncomputable section
open TensorProduct

namespace ScalarExtension

variable (V : Type) [AddCommGroup V] [Module ℚ V]

noncomputable def castFunctional : Module.Dual ℚ V →ₗ[ℚ] (V →ₗ[ℚ] ℂ) where
  toFun f := (Algebra.linearMap ℚ ℂ).comp f
  map_add' _ _ := by ext v; simp
  map_smul' _ _ := by ext v; simp [Algebra.smul_def]

noncomputable def dualExtensionMap :
    ℂ ⊗[ℚ] Module.Dual ℚ V →ₗ[ℂ] (V →ₗ[ℚ] ℂ) :=
  (castFunctional V).liftBaseChange ℂ

theorem dualExtensionMap_tmul (z : ℂ) (f : Module.Dual ℚ V) (v : V) :
    dualExtensionMap V (z ⊗ₜ[ℚ] f) v = z * (f v : ℂ) := by
  simp [dualExtensionMap, castFunctional, LinearMap.liftBaseChange_tmul]

theorem dualExtensionMap_bijective [FiniteDimensional ℚ V] :
    Function.Bijective (dualExtensionMap V) := by
  have h : (dualExtensionMap V : _ → _) =
      (dualTensorHomEquiv ℚ V ℂ) ∘
        (TensorProduct.comm ℚ ℂ (Module.Dual ℚ V)) := by
    funext t
    induction t with
    | tmul z f =>
      ext v
      simp [dualExtensionMap_tmul, Algebra.smul_def, mul_comm]
    | add x y hx hy =>
      simp_all
  rw [h]
  exact (dualTensorHomEquiv ℚ V ℂ).bijective.comp
    (TensorProduct.comm ℚ ℂ (Module.Dual ℚ V)).bijective

noncomputable def dualExtensionEquiv [FiniteDimensional ℚ V] :
    ℂ ⊗[ℚ] Module.Dual ℚ V ≃ₗ[ℂ] (V →ₗ[ℚ] ℂ) :=
  LinearEquiv.ofBijective (dualExtensionMap V) (dualExtensionMap_bijective V)

theorem extension_bijective_of_pairings (S : SSet.{0}) (n : ℕ)
    [FiniteDimensional ℚ V]
    (q : cohomology ℚ S n ≃ₗ[ℚ] Module.Dual ℚ V)
    (c : cohomology ℂ S n ≃ₗ[ℂ] (V →ₗ[ℚ] ℂ))
    (hc : ∀ (a : cycles ℚ S n) (v : V),
      c (classOf ℂ S n (castCycle S n a)) v =
        ((q (classOf ℚ S n a)) v : ℂ)) :
    Function.Bijective (extensionMap S n) := by
  let e := ((q.baseChange ℚ ℂ).trans (dualExtensionEquiv V)).trans c.symm
  have he : (extensionMap S n : _ → _) = e := by
    funext t
    induction t with
    | tmul z u =>
      obtain ⟨a, rfl⟩ := (coboundaries ℚ S n).mkQ_surjective u
      apply c.injective
      change c (z • classOf ℂ S n (castCycle S n a)) = _
      simp only [map_smul]
      change z • c (classOf ℂ S n (castCycle S n a)) =
        c (c.symm (dualExtensionEquiv V
          ((q.baseChange ℚ ℂ) (z ⊗ₜ[ℚ] classOf ℚ S n a))))
      rw [c.apply_symm_apply, LinearEquiv.baseChange_tmul]
      ext v
      change (z • c (classOf ℂ S n (castCycle S n a))) v =
        dualExtensionMap V (z ⊗ₜ[ℚ] q (classOf ℚ S n a)) v
      rw [dualExtensionMap_tmul]
      change z * c (classOf ℂ S n (castCycle S n a)) v = _
      rw [hc]
    | add x y hx hy => simp_all
  rw [he]
  exact e.bijective

end ScalarExtension
