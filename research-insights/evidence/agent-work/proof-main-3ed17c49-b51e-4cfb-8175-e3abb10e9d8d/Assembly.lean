import Mathlib
import ArtinDeligne
import Proofs.UniversalBrinkHowlettCover
import Proofs.AtomicMatsumoto
import Proofs.StandardGeodesicCorrespondence

set_option maxHeartbeats 2000000
set_option maxRecDepth 4096

/- Alphabeta Math, Research insight 01, numbered argument 2, D-os-comparison:
https://alphabetamath.cc/research-portal/artin-tits-normalisers-2509-21915/open-questions-and-potential-solutions
This is conditional algebraic assembly only. Logarithmic generation and relation
vanishing are explicit hypotheses; neither is asserted proved here.
Departure from differential-form shorthand: degrees are submodules of a possibly
noncommutative algebra and every product retains the original list order.
Meaningful supporting facts: exteriorPower is the power of the iota range;
Submodule.map_mul and map_one transport these powers, and
DirectSum.IsInternal.submodule_iSup_eq_top makes the homogeneous ranges span.
Sources at revision 65d730f7150f21fdfa32f3e73a3f549c1f96a0e9:
https://github.com/leanprover-community/mathlib4/blob/65d730f7150f21fdfa32f3e73a3f549c1f96a0e9/Mathlib/Algebra/Algebra/Operations.lean
https://github.com/leanprover-community/mathlib4/blob/65d730f7150f21fdfa32f3e73a3f549c1f96a0e9/Mathlib/Algebra/DirectSum/Module.lean
Both Apache-2.0, author Kenny Lau, copyright 2019 and 2018 respectively.
No source proof text was copied; the assembly below applies these library laws.
No literature defect or correction is used. -/
theorem assemble_given_logarithmic_inputs
    (A : Type) (B : Type) [Ring B] [Algebra ℂ B]
    (G : ℕ → Submodule ℂ B) (lambda : A → B)
    (hunit : (1 : B) ∈ G 0)
    (hmul : ∀ p q x, x ∈ G p → ∀ y, y ∈ G q → x * y ∈ G (p + q))
    (hlambda : ∀ a, lambda a ∈ G 1)
    (hi : DirectSum.IsInternal G)
    (q : ExteriorAlgebra ℂ (A →₀ ℂ) →ₐ[ℂ] B)
    (hq : ∀ a, q (ExteriorAlgebra.ι ℂ (Finsupp.single a 1)) = lambda a)
    (hgen : ∀ n, G n = Submodule.span ℂ {b | ∃ hs : List A,
      hs.length = n ∧ b = (hs.map lambda).prod})
    (dep : List A → Prop)
    (hrel : ∀ hs : List A, dep hs →
      (∑ i : Fin hs.length, ((-1 : ℂ)^i.val) • ((hs.eraseIdx i.val).map lambda).prod) = 0) :
    Function.Surjective q ∧
      (∀ n, Submodule.map q.toLinearMap (ExteriorAlgebra.exteriorPower ℂ n (A →₀ ℂ)) = G n) ∧
      ∀ hs : List A, dep hs →
        q (∑ i : Fin hs.length, ((-1 : ℂ)^i.val) •
          ((hs.eraseIdx i.val).map (fun a => ExteriorAlgebra.ι ℂ (Finsupp.single a 1))).prod) = 0 := by
  classical
  let P := LinearMap.range (ExteriorAlgebra.ι ℂ : (A →₀ ℂ) →ₗ[ℂ] _)
  have hdegree1 : Submodule.map q.toLinearMap P ≤ G 1 := by
    rintro b ⟨_, ⟨v, rfl⟩, rfl⟩
    have hv : ∀ v : A →₀ ℂ, q (ExteriorAlgebra.ι ℂ v) ∈ G 1 := by
      intro v
      induction v using Finsupp.induction_linear with
      | zero => simp
      | add f g hf hg => simpa only [map_add] using (G 1).add_mem hf hg
      | single a c =>
        have hc := (G 1).smul_mem c (hlambda a)
        simpa only [← hq a, ← map_smul, Finsupp.smul_single, smul_eq_mul, mul_one] using hc
    exact hv v
  have hupper : ∀ n, Submodule.map q.toLinearMap (P ^ n) ≤ G n := by
    intro n
    induction n with
    | zero => simpa only [pow_zero, Submodule.map_one] using (Submodule.one_le.mpr hunit)
    | succ n ih =>
      rw [pow_succ, Submodule.map_mul]
      exact Submodule.mul_le.mpr (fun x hx y hy => hmul n 1 x (ih hx) y (hdegree1 hy))
  have hwords : ∀ hs : List A,
      ((hs.map (fun a => ExteriorAlgebra.ι ℂ (Finsupp.single a 1))).prod) ∈ P ^ hs.length := by
    intro hs
    induction hs with
    | nil => simpa only [List.map_nil, List.prod_nil, List.length_nil, pow_zero] using
        (Submodule.one_le.mp (le_refl (1 : Submodule ℂ (ExteriorAlgebra ℂ (A →₀ ℂ)))))
    | cons a hs ih =>
      simp only [List.map_cons, List.prod_cons, List.length_cons]
      rw [pow_succ']
      exact Submodule.mul_mem_mul ⟨Finsupp.single a 1, rfl⟩ ih
  have hmapword (hs : List A) :
      q ((hs.map (fun a => ExteriorAlgebra.ι ℂ (Finsupp.single a 1))).prod) = (hs.map lambda).prod := by
    rw [map_list_prod, List.map_map]
    congr 1
    exact List.map_congr_left (fun a _ => hq a)
  have hdegrees : ∀ n,
      Submodule.map q.toLinearMap (ExteriorAlgebra.exteriorPower ℂ n (A →₀ ℂ)) = G n := by
    intro n
    apply le_antisymm (hupper n)
    rw [hgen n]
    apply Submodule.span_le.mpr
    rintro b ⟨hs, hlen, rfl⟩
    refine Submodule.mem_map.mpr ⟨_, ?_, hmapword hs⟩
    simpa only [hlen] using hwords hs
  have hsurj : Function.Surjective q := by
    have ht : LinearMap.range q.toLinearMap = ⊤ := by
      apply top_unique
      rw [← hi.submodule_iSup_eq_top]
      apply iSup_le
      intro n
      rw [← hdegrees n]
      rintro b ⟨v, hv, rfl⟩
      exact ⟨v, rfl⟩
    exact LinearMap.range_eq_top.mp ht
  refine ⟨hsurj, hdegrees, ?_⟩
  intro hs hdep
  simpa only [map_sum, map_smul, hmapword] using hrel hs hdep

#print axioms assemble_given_logarithmic_inputs
