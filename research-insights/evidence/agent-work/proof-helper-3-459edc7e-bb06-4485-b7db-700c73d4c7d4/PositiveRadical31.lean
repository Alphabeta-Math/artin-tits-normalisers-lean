import ArtinDeligne
import Proofs.UniversalBrinkHowlettCover
import Proofs.AtomicMatsumoto
import Proofs.StandardGeodesicCorrespondence

set_option autoImplicit false

namespace PositiveRadical31

/-- Internal adapter for Alphabeta positive-radical Proof 3.1.
`habs` is the absolute-value radical membership obtained in helper 1 / Proof 2.1;
`hfull` is helper 2's full-support conclusion. No additional Coxeter input is used. -/
theorem positive_generator
    (S : Type) [Finite S] (R : Submodule ℝ (S →₀ ℝ))
    (hne : Nonempty S) (hR : R ≠ ⊥)
    (habs : ∀ x : S →₀ ℝ, x ∈ R → Finsupp.mapRange abs (abs_zero) x ∈ R)
    (hfull : ∀ x : S →₀ ℝ, x ∈ R → x ≠ 0 → ∀ s : S, x s ≠ 0) :
    ∃ δ : S →₀ ℝ,
      (∀ s : S, 0 < δ s) ∧
      δ ∈ R ∧
      R = Submodule.span ℝ ({δ} : Set (S →₀ ℝ)) ∧
      Module.finrank ℝ R = 1 ∧
      (∀ x : S →₀ ℝ,
        (x ∈ R ∧ ∀ s : S, 0 < x s) ↔
        ∃ a : ℝ, 0 < a ∧ x = a • δ) := by
  classical
  -- Proof 3.1, using the absolute-value membership from Proof 2.1.
  obtain ⟨x, hxR, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hR
  let δ : S →₀ ℝ := Finsupp.mapRange abs (abs_zero) x
  have hδR : δ ∈ R := habs x hxR
  have hδpos : ∀ s : S, 0 < δ s := by
    intro s
    exact abs_pos.mpr (hfull x hxR hx0 s)
  obtain ⟨s₀⟩ := hne
  have hδs₀ : δ s₀ ≠ 0 := ne_of_gt (hδpos s₀)
  have hδ0 : δ ≠ 0 := by
    intro h
    exact hδs₀ (by simp [h])
  /- Coordinate matching replaces the minimum-ratio argument of Proof 3.1:
  subtracting (z s₀ / δ s₀) • δ produces a radical vector with a zero
  s₀ coordinate. By Proof 2.1 every nonzero radical vector has full support,
  so this difference is zero. This also spans arbitrary radical vectors
  directly, avoiding the report's positive perturbation construction. -/
  have hmultiple : ∀ z : S →₀ ℝ, z ∈ R → z = (z s₀ / δ s₀) • δ := by
    intro z hzR
    have hwR : z - (z s₀ / δ s₀) • δ ∈ R :=
      R.sub_mem hzR (R.smul_mem _ hδR)
    have hwcoord : (z - (z s₀ / δ s₀) • δ) s₀ = 0 := by
      simp only [Finsupp.sub_apply, Finsupp.smul_apply, smul_eq_mul]
      rw [div_mul_cancel₀ _ hδs₀, sub_self]
    have hw0 : z - (z s₀ / δ s₀) • δ = 0 := by
      by_contra hwne
      exact hfull _ hwR hwne s₀ hwcoord
    exact sub_eq_zero.mp hw0
  have hspan : R = Submodule.span ℝ ({δ} : Set (S →₀ ℝ)) := by
    apply le_antisymm
    · intro z hz
      exact Submodule.mem_span_singleton.mpr
        ⟨z s₀ / δ s₀, (hmultiple z hz).symm⟩
    · exact (Submodule.span_singleton_le_iff_mem δ R).mpr hδR
  have hdim : Module.finrank ℝ R = 1 := by
    rw [hspan]
    exact finrank_span_singleton hδ0
  have hpositive : ∀ z : S →₀ ℝ,
      (z ∈ R ∧ ∀ s : S, 0 < z s) ↔
      ∃ a : ℝ, 0 < a ∧ z = a • δ := by
    intro z
    constructor
    · rintro ⟨hzR, hzpos⟩
      exact ⟨z s₀ / δ s₀, div_pos (hzpos s₀) (hδpos s₀), hmultiple z hzR⟩
    · rintro ⟨a, ha, rfl⟩
      refine ⟨R.smul_mem a hδR, ?_⟩
      intro s
      simpa only [Finsupp.smul_apply, smul_eq_mul] using mul_pos ha (hδpos s)
  exact ⟨δ, hδpos, hδR, hspan, hdim, hpositive⟩

/-- Paste the local `have hpositiveGenerator` block after the previous helpers.
The only connectedness component needed here is its nonemptiness component. -/
theorem in_coxeter_context
    (S : Type) [Finite S] (M : CoxeterMatrix S)
    (hconn : Nonempty S ∧ ∀ s t : S,
      Relation.ReflTransGen (fun i j : S => i ≠ j ∧ M i j ≠ 2) s t)
    (hR : LinearMap.ker (CoxeterMatrix.geometricForm M) ≠ ⊥)
    (habs : ∀ x : S →₀ ℝ,
      x ∈ LinearMap.ker (CoxeterMatrix.geometricForm M) →
      Finsupp.mapRange abs (abs_zero) x ∈ LinearMap.ker (CoxeterMatrix.geometricForm M))
    (hfull : ∀ x : S →₀ ℝ,
      x ∈ LinearMap.ker (CoxeterMatrix.geometricForm M) →
      x ≠ 0 → ∀ s : S, x s ≠ 0) :
    ∃ δ : S →₀ ℝ,
      (∀ s : S, 0 < δ s) ∧
      δ ∈ LinearMap.ker (CoxeterMatrix.geometricForm M) ∧
      LinearMap.ker (CoxeterMatrix.geometricForm M) =
        Submodule.span ℝ ({δ} : Set (S →₀ ℝ)) ∧
      Module.finrank ℝ (LinearMap.ker (CoxeterMatrix.geometricForm M)) = 1 ∧
      (∀ x : S →₀ ℝ,
        (x ∈ LinearMap.ker (CoxeterMatrix.geometricForm M) ∧ ∀ s : S, 0 < x s) ↔
        ∃ a : ℝ, 0 < a ∧ x = a • δ) := by
  let R : Submodule ℝ (S →₀ ℝ) := LinearMap.ker (CoxeterMatrix.geometricForm M)
  have hpositiveGenerator : ∃ δ : S →₀ ℝ,
      (∀ s : S, 0 < δ s) ∧ δ ∈ R ∧
      R = Submodule.span ℝ ({δ} : Set (S →₀ ℝ)) ∧
      Module.finrank ℝ R = 1 ∧
      (∀ x : S →₀ ℝ,
        (x ∈ R ∧ ∀ s : S, 0 < x s) ↔
        ∃ a : ℝ, 0 < a ∧ x = a • δ) := by
    exact positive_generator S R hconn.1 hR habs hfull
  exact hpositiveGenerator

#print axioms positive_generator
#print axioms in_coxeter_context
end PositiveRadical31
