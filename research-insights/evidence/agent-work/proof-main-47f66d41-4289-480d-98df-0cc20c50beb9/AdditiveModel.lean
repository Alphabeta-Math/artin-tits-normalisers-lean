import Mathlib
import ArtinDeligne
import Proofs.UniversalBrinkHowlettCover
import Proofs.AtomicMatsumoto
import Proofs.StandardGeodesicCorrespondence
set_option maxHeartbeats 2000000
open scoped DirectSum

/- Research insight 01, numbered arguments 1 and 2. The report uses the
ordinary cohomology graded algebra. Its additive direct-sum construction
is independent of the Alexander-Whitney identities still to be proved.
This is a local construction lemma, not another reviewed prerequisite. -/
theorem quotientDirectSum (Z : ℕ → Type) [∀ n, AddCommGroup (Z n)]
    [∀ n, Module ℂ (Z n)] (D : ∀ n, Submodule ℂ (Z n)) :
    ∃ (B : Type) (_ : AddCommGroup B) (_ : Module ℂ B)
      (cl : ∀ n, Z n →ₗ[ℂ] B),
      (∀ n, LinearMap.ker (cl n) = D n) ∧
      DirectSum.IsInternal (fun n => LinearMap.range (cl n)) := by
  classical
  let H := fun n => Z n ⧸ D n
  let B := ⨁ n, H n
  let incl := DirectSum.lof ℂ ℕ H
  let cl := fun n => (incl n).comp (D n).mkQ
  have incl_inj (n : ℕ) : Function.Injective (incl n) := by
    intro x y h
    have := congrArg (fun z : B => z n) h
    simpa [incl, DirectSum.lof_eq_of] using this
  have hker (n : ℕ) : LinearMap.ker (cl n) = D n := by
    ext x
    change incl n ((D n).mkQ x) = 0 ↔ x ∈ D n
    rw [← (incl n).map_zero, (incl_inj n).eq_iff]
    exact Submodule.Quotient.mk_eq_zero _
  have hrange (n : ℕ) : LinearMap.range (cl n) = LinearMap.range (incl n) := by
    change LinearMap.range ((incl n).comp (D n).mkQ) = LinearMap.range (incl n)
    rw [LinearMap.range_comp, (D n).range_mkQ, Submodule.map_top]
  have hi : iSupIndep (fun n => LinearMap.range (incl n)) := by
    rw [iSupIndep_iff_finsetSum_eq_zero_imp_eq_zero]
    intro s v hv heq i hi
    have hzero (j : ℕ) (hj : j ∈ s) (hji : j ≠ i) : (v j) i = 0 := by
      obtain ⟨x, hx⟩ := hv j hj
      rw [← hx]
      change (DFinsupp.single j x) i = 0
      simp [DFinsupp.single_apply, hji]
    have hvzero : (v i) i = 0 := by
      have hz := congrArg (fun x : B => x i) heq
      rw [DFinsupp.finsetSum_apply] at hz
      simpa [Finset.sum_eq_single i (fun j hj hji => hzero j hj hji)
        (fun hin => False.elim (hin hi))] using hz
    obtain ⟨x, hx⟩ := hv i hi
    rw [← hx] at hvzero ⊢
    have hxzero : x = 0 := by simpa [incl, DirectSum.lof_eq_of] using hvzero
    rw [hxzero, map_zero]
  have hs : (⨆ n, LinearMap.range (incl n)) = ⊤ := by
    exact DFinsupp.iSup_range_lsingle
  refine ⟨B, inferInstance, inferInstance, cl, hker, ?_⟩
  simp_rw [hrange]
  exact DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top hi hs

#print axioms quotientDirectSum
