import Mathlib

noncomputable section
open TensorProduct

namespace ScalarExtension

abbrev simplices (S : SSet.{0}) (n : ℕ) :=
  S.obj (Opposite.op (SimplexCategory.mk n))
abbrev cochains (K : Type) (S : SSet.{0}) (n : ℕ) := simplices S n → K

noncomputable def differential (K : Type) [Field K] (S : SSet.{0}) (n : ℕ) :
    cochains K S n →ₗ[K] cochains K S (n + 1) where
  toFun a s := ∑ i : Fin (n + 2),
    (-1 : K) ^ i.val * a (S.map (Opposite.op (SimplexCategory.δ i)) s)
  map_add' a b := by ext s; simp [mul_add, Finset.sum_add_distrib]
  map_smul' r a := by
    ext s
    simp only [RingHom.id_apply, Pi.smul_apply, smul_eq_mul]
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    exact mul_left_comm _ _ _

abbrev cycles (K : Type) [Field K] (S : SSet.{0}) (n : ℕ) :=
  LinearMap.ker (differential K S n)
noncomputable def boundaries (K : Type) [Field K] (S : SSet.{0}) (n : ℕ) :
    Submodule K (cochains K S n) :=
  match n with
  | 0 => ⊥
  | m + 1 => LinearMap.range (differential K S m)
abbrev coboundaries (K : Type) [Field K] (S : SSet.{0}) (n : ℕ) :=
  (boundaries K S n).comap (cycles K S n).subtype
abbrev cohomology (K : Type) [Field K] (S : SSet.{0}) (n : ℕ) :=
  cycles K S n ⧸ coboundaries K S n
noncomputable def classOf (K : Type) [Field K] (S : SSet.{0}) (n : ℕ) :=
  (coboundaries K S n).mkQ

noncomputable def castCochain (S : SSet.{0}) (n : ℕ) :
    cochains ℚ S n →ₗ[ℚ] cochains ℂ S n where
  toFun a s := (a s : ℂ)
  map_add' a b := by ext s; simp
  map_smul' r a := by ext s; simp [Algebra.smul_def]

theorem differential_cast (S : SSet.{0}) (n : ℕ) (a : cochains ℚ S n) :
    differential ℂ S n (castCochain S n a) =
      castCochain S (n + 1) (differential ℚ S n a) := by
  ext s
  simp [differential, castCochain]

noncomputable def castCycle (S : SSet.{0}) (n : ℕ) :
    cycles ℚ S n →ₗ[ℚ] cycles ℂ S n where
  toFun a := ⟨castCochain S n a, by
    rw [LinearMap.mem_ker, differential_cast]
    have ha : differential ℚ S n a = 0 := a.property
    rw [ha, map_zero]⟩
  map_add' a b := by ext s; simp [castCochain]
  map_smul' r a := by ext s; simp [castCochain, Algebra.smul_def]

theorem cast_boundary (S : SSet.{0}) (n : ℕ) (a : cochains ℚ S n)
    (ha : a ∈ boundaries ℚ S n) :
    castCochain S n a ∈ boundaries ℂ S n := by
  cases n with
  | zero =>
    have h : a = 0 := ha
    simp [h, boundaries]
  | succ m =>
    obtain ⟨c, rfl⟩ := ha
    exact ⟨castCochain S m c, differential_cast S m c⟩

noncomputable def castClass (S : SSet.{0}) (n : ℕ) :
    cohomology ℚ S n →ₗ[ℚ] cohomology ℂ S n :=
  (coboundaries ℚ S n).liftQ
    (((classOf ℂ S n).restrictScalars ℚ).comp (castCycle S n)) (by
      intro a ha
      apply (Submodule.Quotient.mk_eq_zero _).mpr
      exact cast_boundary S n a ha)

@[simp] theorem castClass_classOf (S : SSet.{0}) (n : ℕ) (a : cycles ℚ S n) :
    castClass S n (classOf ℚ S n a) = classOf ℂ S n (castCycle S n a) := rfl

noncomputable def extensionMap (S : SSet.{0}) (n : ℕ) :
    ℂ ⊗[ℚ] cohomology ℚ S n →ₗ[ℂ] cohomology ℂ S n :=
  (castClass S n).liftBaseChange ℂ

@[simp] theorem extensionMap_tmul (S : SSet.{0}) (n : ℕ)
    (z : ℂ) (a : cycles ℚ S n) :
    extensionMap S n (z ⊗ₜ[ℚ] classOf ℚ S n a) =
      z • classOf ℂ S n (castCycle S n a) := rfl

noncomputable def extensionEquiv (S : SSet.{0}) (n : ℕ)
    (h : Function.Bijective (extensionMap S n)) :
    ℂ ⊗[ℚ] cohomology ℚ S n ≃ₗ[ℂ] cohomology ℂ S n :=
  LinearEquiv.ofBijective (extensionMap S n) h

theorem representative_identity (S : SSet.{0})
    (h : ∀ n, Function.Bijective (extensionMap S n)) :
    ∃ extension : ∀ n, ℂ ⊗[ℚ] cohomology ℚ S n ≃ₗ[ℂ] cohomology ℂ S n,
      ∀ (n : ℕ) (a : cycles ℚ S n), ∃ b : cycles ℂ S n,
        b.val = (fun s => (a.val s : ℂ)) ∧
        ∀ z : ℂ, extension n (z ⊗ₜ[ℚ] classOf ℚ S n a) =
          z • classOf ℂ S n b := by
  refine ⟨fun n => extensionEquiv S n (h n), ?_⟩
  intro n a
  exact ⟨castCycle S n a, rfl, fun _ => rfl⟩

end ScalarExtension
