import ArtinDeligne
import Proofs.UniversalBrinkHowlettCover
import Proofs.AtomicMatsumoto
import Proofs.StandardGeodesicCorrespondence

set_option maxHeartbeats 0
set_option maxRecDepth 10000

theorem orbitSeparation (S : Type) [Finite S] (M : CoxeterMatrix S)
    (hpos : ∀ v : S →₀ ℝ, v ≠ 0 → 0 < M.geometricForm v v) :
    ∃ n : NormedAddCommGroup (S →₀ ℝ),
      letI := n
      ∃ p : InnerProductSpace ℝ (S →₀ ℝ),
        letI := p
        (∀ u v : S →₀ ℝ, inner ℝ u v = M.geometricForm u v) ∧
        ∃ x : S →₀ ℝ,
          M.geometricForm x = ArtinNormalisers.Landmark1.canonicalDominant (∅ : Set S) ∧
          (∀ g : M.Group, g ≠ 1 →
            1 ≤ ‖x - M.toCoxeterSystem.geometricRepresentation g x‖) ∧
          (∀ g h : M.Group, g ≠ h →
            1 ≤ dist (M.toCoxeterSystem.geometricRepresentation g x)
              (M.toCoxeterSystem.geometricRepresentation h x)) := by
  classical
  letI : Fintype S := Fintype.ofFinite S
  let V := S →₀ ℝ
  let B := M.geometricForm
  -- Inspired by Alphabeta finite-type criterion, Proof 1.1.
  -- Construct the form-induced inner product and the inverse image of f.
  let core : InnerProductSpace.Core ℝ V := {
    inner := fun u v => B u v
    conj_inner_symm := fun u v => by simpa [B] using M.geometricForm_comm v u
    re_inner_nonneg := fun v => by
      change 0 ≤ B v v
      by_cases hv : v = 0
      · simp [hv]
      · exact (hpos v hv).le
    add_left := fun u v w => by simp
    smul_left := fun u v r => by simp
    definite := fun v hv => by
      by_contra hn
      exact (ne_of_gt (hpos v hn)) hv }
  letI : InnerProductSpace.Core ℝ V := core
  letI : NormedAddCommGroup V := InnerProductSpace.Core.toNormedAddCommGroup (𝕜 := ℝ)
  letI : InnerProductSpace ℝ V := InnerProductSpace.ofCore (𝕜 := ℝ) (inferInstance)
  have innerB (u v : V) : inner ℝ u v = B u v := rfl
  have b_inj : Function.Injective B := by
    apply (LinearMap.ker_eq_bot).mp
    apply le_antisymm
    · intro v hv
      change v = 0
      by_contra hn
      have hz : B v v = 0 := congrArg (fun f : Module.Dual ℝ V => f v) hv
      exact (ne_of_gt (hpos v hn)) hz
    · exact bot_le
  have b_surj : Function.Surjective B :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (by simp : Module.finrank ℝ V = Module.finrank ℝ (Module.Dual ℝ V))).mp b_inj
  let f := ArtinNormalisers.Landmark1.canonicalDominant (∅ : Set S)
  obtain ⟨x, hx⟩ := b_surj f
  let A := M.toCoxeterSystem.geometricRepresentation
  have norm_A (g : M.Group) (v : V) : ‖A g v‖ = ‖v‖ := by
    rw [norm_eq_sqrt_real_inner, norm_eq_sqrt_real_inner, innerB, innerB]
    exact congrArg Real.sqrt (M.toCoxeterSystem.geometricForm_geometricRepresentation g v v)
  have root_norm (i : S) : ‖(ArtinNormalisers.Theorem18.simpleRoot i : V)‖ = 1 := by
    rw [norm_eq_sqrt_real_inner, innerB]
    change Real.sqrt (M.geometricForm (Finsupp.single i 1) (Finsupp.single i 1)) = 1
    rw [M.geometricForm_single_self]
    norm_num
  -- Inspired by the isolation argument of Alphabeta Proof 1.2.
  -- Descents, root signs and Cauchy--Schwarz give quantitative separation.
  have away (g : M.Group) (hg : g ≠ 1) : 1 ≤ ‖x - A g x‖ := by
    obtain ⟨i, hi⟩ := M.toCoxeterSystem.exists_leftDescent_of_ne_one hg
    have hn : A g⁻¹ (ArtinNormalisers.Theorem18.simpleRoot i) < 0 :=
      (M.toCoxeterSystem.geometricRepresentation_single_neg_iff g⁻¹ i).mpr
        (M.toCoxeterSystem.isRightDescent_inv_iff.mpr hi)
    have he : B (A g x) (ArtinNormalisers.Theorem18.simpleRoot i) = f (A g⁻¹ (ArtinNormalisers.Theorem18.simpleRoot i)) := by
      have hinv : A g (A g⁻¹ (ArtinNormalisers.Theorem18.simpleRoot i)) = ArtinNormalisers.Theorem18.simpleRoot i := by
        rw [← mul_apply_eq_comp, ← map_mul, mul_inv_cancel, map_one, one_apply_eq_self]
      calc
        B (A g x) (ArtinNormalisers.Theorem18.simpleRoot i) = B (A g x) (A g (A g⁻¹ (ArtinNormalisers.Theorem18.simpleRoot i))) :=
          congrArg (fun v => B (A g x) v) hinv.symm
        _ = B x (A g⁻¹ (ArtinNormalisers.Theorem18.simpleRoot i)) :=
          M.toCoxeterSystem.geometricForm_geometricRepresentation _ _ _
        _ = f (A g⁻¹ (ArtinNormalisers.Theorem18.simpleRoot i)) :=
          congrArg (fun q : Module.Dual ℝ V => q (A g⁻¹ (ArtinNormalisers.Theorem18.simpleRoot i))) hx
    have hle : B (A g x) (ArtinNormalisers.Theorem18.simpleRoot i) ≤ 0 := by
      rw [he]
      exact ArtinNormalisers.Landmark1.evaluation_nonpos_of_nonpos (ArtinNormalisers.Landmark1.canonicalDominant_isDominant _) hn.le
    have hone : B x (ArtinNormalisers.Theorem18.simpleRoot i) = 1 := by
      rw [show B x = f from hx]
      simp [f]
    have hc := real_inner_le_norm (x - A g x) (ArtinNormalisers.Theorem18.simpleRoot i)
    rw [innerB, map_sub, LinearMap.sub_apply, root_norm, mul_one] at hc
    linarith
  have sep (g h : M.Group) (hne : g ≠ h) : 1 ≤ dist (A g x) (A h x) := by
    have hn : g⁻¹ * h ≠ 1 := by
      intro he
      apply hne
      have hp := congrArg (fun u : M.Group => g * u) he
      simpa only [mul_inv_cancel_left, mul_one] using hp.symm
    have hd := away (g⁻¹ * h) hn
    have heq : A g (x - A (g⁻¹ * h) x) = A g x - A h x := by
      rw [map_sub, ← mul_apply_eq_comp, ← map_mul, mul_inv_cancel_left]
    rw [dist_eq_norm]
    rw [← heq, norm_A]
    exact hd
  exact ⟨inferInstance, inferInstance, innerB, x, hx, away, sep⟩

#print axioms orbitSeparation
