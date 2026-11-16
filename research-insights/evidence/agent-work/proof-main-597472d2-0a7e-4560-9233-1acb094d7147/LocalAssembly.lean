import Mathlib
import ArtinDeligne
import Proofs.UniversalBrinkHowlettCover
import Proofs.AtomicMatsumoto
import Proofs.StandardGeodesicCorrespondence

set_option maxHeartbeats 2000000
set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false
set_option linter.style.haveILetI false
open scoped DirectSum

/-
Source: https://alphabetamath.cc/research-portal/artin-tits-normalisers-2509-21915/open-questions-and-potential-solutions
Research insight 01, numbered arguments 1 and 2, D-cohomology-basics.
Argument 1 supplies the front/back convention; argument 2 uses the resulting
complex cohomology algebra. Expanding the general singular cup construction
is a necessary departure from the report, which imports that construction.
This conditional local assembly uses the homogeneous laws as explicit inputs;
it does not assert the full SingularComplexCupAlgebra endpoint.
-/
theorem checkedLocalAssembly
    (S : ℕ → Type) (Z : ∀ n, Submodule ℂ (S n → ℂ))
    (D : ∀ n, Submodule ℂ (Z n))
    (cup : ∀ p q, (S p → ℂ) → (S q → ℂ) → (S (p + q) → ℂ))
    (u : Z 0) (hu : ∀ σ, u.val σ = 1)
    (μ : ∀ p q, (Z p ⧸ D p) →ₗ[ℂ] (Z q ⧸ D q) →ₗ[ℂ] (Z (p + q) ⧸ D (p + q)))
    (hleft : ∀ n (x : Z n ⧸ D n), HEq (μ 0 n ((D 0).mkQ u) x) x)
    (hright : ∀ n (x : Z n ⧸ D n), HEq (μ n 0 x ((D 0).mkQ u)) x)
    (hassoc : ∀ p q r (x : Z p ⧸ D p) (y : Z q ⧸ D q) (z : Z r ⧸ D r),
      HEq (μ (p + q) r (μ p q x y) z) (μ p (q + r) x (μ q r y z)))
    (hcup : ∀ p q (c : Z p) (b : Z q), ∃ r : Z (p + q),
      r.val = cup p q c.val b.val ∧
      (D (p + q)).mkQ r = μ p q ((D p).mkQ c) ((D q).mkQ b)) :
    ∃ (B : Type) (_ : Ring B) (_ : Algebra ℂ B) (cl : ∀ n, Z n →ₗ[ℂ] B),
      (∀ n, LinearMap.ker (cl n) = D n) ∧
      DirectSum.IsInternal (fun n => LinearMap.range (cl n)) ∧
      (∃ u : Z 0, (∀ σ, u.val σ = 1) ∧ cl 0 u = 1) ∧
      (∀ p q (c : Z p) (b : Z q), ∃ r : Z (p + q),
        r.val = cup p q c.val b.val ∧ cl (p + q) r = cl p c * cl q b) ∧
      Nonempty (GradedAlgebra (fun n => LinearMap.range (cl n))) := by
  have hAssemble :
    ∃ (B : Type) (_ : Ring B) (_ : Algebra ℂ B) (cl : ∀ n, Z n →ₗ[ℂ] B),
      (∀ n, LinearMap.ker (cl n) = D n) ∧
      DirectSum.IsInternal (fun n => LinearMap.range (cl n)) ∧
      (∃ u : Z 0, (∀ σ, u.val σ = 1) ∧ cl 0 u = 1) ∧
      (∀ p q (c : Z p) (b : Z q), ∃ r : Z (p + q),
        r.val = cup p q c.val b.val ∧ cl (p + q) r = cl p c * cl q b) ∧
      Nonempty (GradedAlgebra (fun n => LinearMap.range (cl n))) := by
    classical
    let H := fun n => Z n ⧸ D n
    letI : ∀ n, AddCommGroup (H n) := fun n => inferInstance
    let e : H 0 := (D 0).mkQ u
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
      apply (iSupIndep_iff_finsetSum_eq_zero_imp_eq_zero
        (R := ℂ) (N := B) (fun n => LinearMap.range (incl n))).2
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
      have hxzero : x = 0 := by
        change (DFinsupp.single i x) i = 0 at hvzero
        simpa only [DFinsupp.single_eq_same] using hvzero
      rw [hxzero, map_zero]
    have hs : (⨆ n, LinearMap.range (incl n)) = ⊤ := by
      exact DFinsupp.iSup_range_lsingle
    have hint : DirectSum.IsInternal (fun n => LinearMap.range (cl n)) := by
      simp_rw [hrange]
      exact DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top
        (R := ℂ) (M := B) hi hs
    letI : GradedMonoid.GOne H := ⟨e⟩
    letI : GradedMonoid.GMul H := ⟨fun {p q} x y => μ p q x y⟩
    letI : GradedMonoid.GMonoid H :=
      { one_mul := fun ⟨n, x⟩ => Sigma.ext (zero_add n) (hleft n x)
        mul_one := fun ⟨n, x⟩ => Sigma.ext (add_zero n) (hright n x)
        mul_assoc := fun ⟨p, x⟩ ⟨q, y⟩ ⟨r, z⟩ =>
          Sigma.ext (add_assoc p q r) (hassoc p q r x y z) }
    letI gRing : DirectSum.GRing H :=
      { (inferInstance : GradedMonoid.GMonoid H) with
        mul_zero := fun a => (μ _ _ a).map_zero
        zero_mul := fun b => by
          change (μ _ _ 0) b = 0
          simp only [map_zero, LinearMap.zero_apply]
        mul_add := fun a b c => (μ _ _ a).map_add b c
        add_mul := fun a b c => by
          change (μ _ _ (a + b)) c = (μ _ _ a) c + (μ _ _ b) c
          simp only [map_add, LinearMap.add_apply]
        natCast := fun n => n • e
        natCast_zero := zero_nsmul e
        natCast_succ := fun n => succ_nsmul e n
        intCast := fun n => n • e
        intCast_ofNat := fun n => natCast_zsmul e n
        intCast_negSucc_ofNat := fun n => negSucc_zsmul e n }
    letI : DirectSum.GSemiring H := gRing.toGSemiring
    have hL (n : ℕ) (r : ℂ) (x : H n) :
        GradedMonoid.mk (0 + n) (μ 0 n (r • e) x) = GradedMonoid.mk n (r • x) := by
      have h0 : GradedMonoid.mk (0 + n) (μ 0 n e x) = GradedMonoid.mk n x :=
        Sigma.ext (zero_add n) (hleft n x)
      have h := congrArg (fun a : GradedMonoid H => r • a) h0
      simpa only [GradedMonoid.smul_mk, LinearMap.map_smul, LinearMap.smul_apply] using h
    have hR (n : ℕ) (r : ℂ) (x : H n) :
        GradedMonoid.mk (n + 0) (μ n 0 x (r • e)) = GradedMonoid.mk n (r • x) := by
      have h0 : GradedMonoid.mk (n + 0) (μ n 0 x e) = GradedMonoid.mk n x :=
        Sigma.ext (add_zero n) (hright n x)
      have h := congrArg (fun a : GradedMonoid H => r • a) h0
      simpa only [GradedMonoid.smul_mk, LinearMap.map_smul] using h
    letI : DirectSum.GAlgebra ℂ H :=
      { toFun :=
          { toFun := fun r => r • e
            map_zero' := zero_smul ℂ e
            map_add' := fun r s => add_smul r s e }
        map_one := one_smul ℂ e
        map_mul := fun r s => by
          change GradedMonoid.mk 0 ((r * s) • e) =
            GradedMonoid.mk (0 + 0) (μ 0 0 (r • e) (s • e))
          simpa only [smul_smul] using (hL 0 r (s • e)).symm
        commutes := fun r ⟨n, x⟩ => (hL n r x).trans (hR n r x).symm
        smul_def := fun r ⟨n, x⟩ => (hL n r x).symm }
    have hmodule : (inferInstance : Module ℂ B) =
        (@Algebra.toModule ℂ B _ _ (inferInstance : Algebra ℂ B)) := rfl
    have hunit : cl 0 u = (1 : B) := rfl
    have hmul (p q : ℕ) (c : Z p) (b : Z q) : ∃ r : Z (p + q),
        r.val = cup p q c.val b.val ∧ cl (p + q) r = cl p c * cl q b := by
      obtain ⟨r, hr, hm⟩ := hcup p q c b
      refine ⟨r, hr, ?_⟩
      change DirectSum.of H (p + q) ((D (p + q)).mkQ r) =
        DirectSum.of H p ((D p).mkQ c) * DirectSum.of H q ((D q).mkQ b)
      rw [DirectSum.of_mul_of]
      exact congrArg (DirectSum.of H (p + q)) hm
    let A := fun n => LinearMap.range (cl n)
    letI : SetLike.GradedMonoid A :=
      { one_mem := ⟨u, hunit⟩
        mul_mem := by
          intro p q x y hx hy
          obtain ⟨c, rfl⟩ := hx
          obtain ⟨b, rfl⟩ := hy
          obtain ⟨r, _, hr⟩ := hmul p q c b
          exact ⟨r, hr⟩ }
    letI : DirectSum.Decomposition A := hint.chooseDecomposition
    have hgraded : Nonempty (GradedAlgebra (R := ℂ) (A := B) A) :=
      ⟨{ toGradedMonoid := inferInstance
         toDecomposition := inferInstance }⟩
    exact ⟨B, inferInstance, inferInstance, cl, hker, hint,
      ⟨u, hu, hunit⟩, hmul, hgraded⟩
  exact hAssemble

#print axioms checkedLocalAssembly
