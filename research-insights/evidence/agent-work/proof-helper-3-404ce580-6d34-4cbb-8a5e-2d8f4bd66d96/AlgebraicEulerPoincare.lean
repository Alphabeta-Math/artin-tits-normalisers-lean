import Mathlib.Algebra.Homology.EulerCharacteristic
import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Tactic

open CategoryTheory CategoryTheory.Limits

namespace AlgebraicEulerPoincare

/-- The algebraic Euler–Poincaré identity, including finite and bounded homology. -/
theorem finite_bounded_identity
    (C : ChainComplex (ModuleCat.{0} Rat) Nat)
    (hfinite : ∀ n, Module.Finite Rat (C.X n))
    (N : Nat) (hzero : ∀ n, N < n → IsZero (C.X n)) :
    (∀ n, Module.Finite Rat (C.homology n)) ∧
    (∀ n, N < n → IsZero (C.homology n)) ∧
    finsum (fun n => (-1 : Int)^n * Int.ofNat (Module.finrank Rat (C.homology n))) =
      finsum (fun n => (-1 : Int)^n * Int.ofNat (Module.finrank Rat (C.X n))) := by
  classical
  let (n : Nat) : Module.Finite Rat (C.X n) := hfinite n
  have finiteH (n : Nat) : Module.Finite Rat (C.homology n) := by
    let S := C.sc n
    have : Module.Finite Rat S.X₂ := hfinite n
    let e := S.moduleCatHomologyIso.toLinearEquiv
    have : Module.Finite Rat S.moduleCatLeftHomologyData.H :=
      inferInstanceAs (Module.Finite Rat
        ((LinearMap.ker S.g.hom) ⧸ LinearMap.range S.moduleCatToCycles))
    exact Module.Finite.equiv e.symm
  have zeroH (n : Nat) (hn : N < n) : IsZero (C.homology n) :=
    (C.sc n).isZero_homology_of_isZero_X₂ (hzero n hn)
  refine ⟨finiteH, zeroH, ?_⟩
  let r (i j : Nat) : Nat := Module.finrank Rat (LinearMap.range (C.d i j).hom)
  let b (n : Nat) : Nat := Module.finrank Rat (LinearMap.range (C.sc n).g.hom)
  have local_rank (n : Nat) :
      Module.finrank Rat (C.homology n) + b (n+1) + b n =
        Module.finrank Rat (C.X n) := by
    let S := C.sc n
    have : Module.Finite Rat S.X₂ := hfinite n
    have : Module.Finite Rat S.X₁ := hfinite _
    have hq := (LinearMap.range S.moduleCatToCycles).finrank_quotient_add_finrank
    have hg := S.g.hom.finrank_range_add_finrank_ker
    have hf := S.f.hom.finrank_range_add_finrank_ker
    have ht := S.moduleCatToCycles.finrank_range_add_finrank_ker
    have hk : LinearMap.ker S.moduleCatToCycles = LinearMap.ker S.f.hom :=
      LinearMap.ker_codRestrict _ _ _
    have he := S.moduleCatHomologyIso.toLinearEquiv.finrank_eq
    have hb : b (n+1) = Module.finrank Rat (LinearMap.range S.f.hom) := by
      change r (n+1) ((ComplexShape.down Nat).next (n+1)) =
        r ((ComplexShape.down Nat).prev n) n
      rw [ChainComplex.next_nat_succ, ChainComplex.prev]
    change Module.finrank Rat S.homology + b (n+1) + b n = Module.finrank Rat S.X₂
    change Module.finrank Rat (LinearMap.range S.g.hom) +
      Module.finrank Rat (LinearMap.ker S.g.hom) = Module.finrank Rat S.X₂ at hg
    change Module.finrank Rat S.homology =
      Module.finrank Rat ((LinearMap.ker S.g.hom) ⧸ LinearMap.range S.moduleCatToCycles) at he
    rw [hk] at ht
    have hb' : b n = Module.finrank Rat (LinearMap.range S.g.hom) := rfl
    omega
  have bzero : b 0 = 0 := by
    have hd : C.d 0 0 = 0 := C.shape 0 0 (by simp [ComplexShape.down])
    change r 0 ((ComplexShape.down Nat).next 0) = 0
    rw [ChainComplex.next_nat_zero]
    change Module.finrank Rat (LinearMap.range (C.d 0 0).hom) = 0
    rw [hd]
    simp
  have btop : b (N+1) = 0 := by
    have : Subsingleton (C.X (N+1)) :=
      ModuleCat.isZero_iff_subsingleton.mp (hzero (N+1) (by omega))
    have hd : (C.sc (N+1)).g.hom = 0 := by
      change (C.d (N+1) ((ComplexShape.down Nat).next (N+1))).hom = 0
      ext x
      have hx : x = 0 := Subsingleton.elim _ _
      simp [hx]
    change Module.finrank Rat (LinearMap.range (C.sc (N+1)).g.hom) = 0
    rw [hd]
    simp
  have telescope (m : Nat) :
      (∑ n ∈ Finset.range m, (-1 : Int)^n * Int.ofNat (Module.finrank Rat (C.X n))) =
      (∑ n ∈ Finset.range m, (-1 : Int)^n * Int.ofNat (Module.finrank Rat (C.homology n))) +
        (-1 : Int)^(m+1) * Int.ofNat (b m) := by
    induction m with
    | zero => simp [bzero]
    | succ m ih =>
      rw [Finset.sum_range_succ, Finset.sum_range_succ, ih]
      have hr : Int.ofNat (Module.finrank Rat (C.X m)) =
          Int.ofNat (Module.finrank Rat (C.homology m)) + Int.ofNat (b (m+1)) + Int.ofNat (b m) := by
        simpa only [Int.ofNat_eq_natCast, Int.natCast_add] using congrArg Int.ofNat (local_rank m).symm
      rw [hr]
      simp only [pow_succ]
      ring
  have rank_zero_X (n : Nat) (hn : N < n) : Module.finrank Rat (C.X n) = 0 := by
    have := ModuleCat.isZero_iff_subsingleton.mp (hzero n hn)
    exact Module.finrank_zero_of_subsingleton
  have rank_zero_H (n : Nat) (hn : N < n) : Module.finrank Rat (C.homology n) = 0 := by
    have := ModuleCat.isZero_iff_subsingleton.mp (zeroH n hn)
    exact Module.finrank_zero_of_subsingleton
  have sumX : finsum (fun n => (-1 : Int)^n * Int.ofNat (Module.finrank Rat (C.X n))) =
      ∑ n ∈ Finset.range (N+1), (-1 : Int)^n * Int.ofNat (Module.finrank Rat (C.X n)) := by
    apply finsum_eq_sum_of_support_subset
    intro n hn
    by_contra h
    have hz := rank_zero_X n (by simpa using h)
    simp [Function.mem_support, hz] at hn
  have sumH : finsum (fun n => (-1 : Int)^n * Int.ofNat (Module.finrank Rat (C.homology n))) =
      ∑ n ∈ Finset.range (N+1), (-1 : Int)^n * Int.ofNat (Module.finrank Rat (C.homology n)) := by
    apply finsum_eq_sum_of_support_subset
    intro n hn
    by_contra h
    have hz := rank_zero_H n (by simpa using h)
    simp [Function.mem_support, hz] at hn
  rw [sumH, sumX]
  simpa [btop] using (telescope (N+1)).symm

#print axioms finite_bounded_identity
end AlgebraicEulerPoincare
