import Mathlib
open Set
open scoped Convex
set_option maxHeartbeats 2000000

-- Adapted from the pinned mathlib countable-complement proof. The extra open
-- convex domain is maintained by choosing the intermediate vertex near the midpoint.
theorem planar_joined (O D : Set ℂ) (ho : IsOpen O) (hc : Convex ℝ O)
    (hd : D.Countable) {a b : ℂ} (ha : a ∈ O \ D) (hb : b ∈ O \ D) :
    JoinedIn (O \ D) a b := by
  rcases eq_or_ne a b with rfl | hab
  · exact JoinedIn.refl ha
  let c := (2 : ℝ)⁻¹ • (a + b)
  let x := (2 : ℝ)⁻¹ • (b - a)
  have Ia : c - x = a := by simp only [c, x]; module
  have Ib : c + x = b := by simp only [c, x]; module
  have hx : x ≠ 0 := by simpa [x] using sub_ne_zero.mpr hab.symm
  have hr : 1 < Module.rank ℝ ℂ := by rw [Complex.rank_real_complex]; norm_num
  obtain ⟨y, hy⟩ := exists_linearIndependent_pair_of_one_lt_rank hr hx
  have A : Set.Countable {t : ℝ | (segment ℝ (c + x) (c + t • y) ∩ D).Nonempty} := by
    apply countable_ofPred_nonempty_of_disjoint _ (fun t => inter_subset_right) hd
    intro t t' htt'
    apply disjoint_iff_inter_eq_empty.mpr
    have N : {c + x} ∩ D = ∅ := by
      simpa only [singleton_inter_eq_empty, Ib] using hb.2
    rw [inter_assoc, inter_comm D, inter_assoc, inter_self, ← inter_assoc,
      ← subset_empty_iff, ← N]
    apply inter_subset_inter_left
    apply Eq.subset
    exact segment_inter_eq_endpoint_of_linearIndependent_of_ne hy htt'.symm c
  have B : Set.Countable {t : ℝ | (segment ℝ (c - x) (c + t • y) ∩ D).Nonempty} := by
    apply countable_ofPred_nonempty_of_disjoint _ (fun t => inter_subset_right) hd
    intro t t' htt'
    apply disjoint_iff_inter_eq_empty.mpr
    have N : {c - x} ∩ D = ∅ := by
      simpa only [singleton_inter_eq_empty, Ia] using ha.2
    rw [inter_assoc, inter_comm D, inter_assoc, inter_self, ← inter_assoc,
      ← subset_empty_iff, ← N]
    apply inter_subset_inter_left
    apply Eq.subset
    rw [sub_eq_add_neg _ x]
    apply segment_inter_eq_endpoint_of_linearIndependent_of_ne _ htt'.symm
    convert hy.units_smul ![-1, 1] using 1
    simp [← List.ofFn_inj]
  let V : Set ℝ := {t | c + t • y ∈ O}
  have hV : IsOpen V := ho.preimage (continuous_const.add (continuous_id.smul continuous_const))
  have hcO : c ∈ O := by
    have := hc ha.1 hb.1 (by norm_num : (0 : ℝ) ≤ 1/2)
      (by norm_num : (0 : ℝ) ≤ 1/2) (by norm_num : (1/2 : ℝ) + 1/2 = 1)
    simpa [c, smul_add] using this
  have hVne : V.Nonempty := ⟨0, by simpa [V] using hcO⟩
  obtain ⟨t, htV, ht⟩ := ((A.union B).dense_compl ℝ).inter_open_nonempty V hV hVne
  simp only [compl_union, mem_inter_iff, mem_compl_iff, mem_setOf_eq,
    not_nonempty_iff_eq_empty] at ht
  let z := c + t • y
  have hz : z ∈ O := htV
  have JA : JoinedIn (O \ D) a z := by
    apply JoinedIn.of_segment_subset
    intro u hu
    refine ⟨hc.segment_subset ha.1 hz hu, ?_⟩
    have hseg : segment ℝ a z ∩ D = ∅ := by simpa only [Ia] using ht.2
    intro huD
    have : u ∈ (∅ : Set ℂ) := hseg ▸ ⟨hu, huD⟩
    exact this
  have JB : JoinedIn (O \ D) b z := by
    apply JoinedIn.of_segment_subset
    intro u hu
    refine ⟨hc.segment_subset hb.1 hz hu, ?_⟩
    have hseg : segment ℝ b z ∩ D = ∅ := by simpa only [Ib] using ht.1
    intro huD
    have : u ∈ (∅ : Set ℂ) := hseg ▸ ⟨hu, huD⟩
    exact this
  exact JA.trans JB.symm
