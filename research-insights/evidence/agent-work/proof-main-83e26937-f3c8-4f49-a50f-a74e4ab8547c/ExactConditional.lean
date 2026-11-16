import Mathlib
import ArtinDeligne
import Proofs.UniversalBrinkHowlettCover
import Proofs.AtomicMatsumoto
import Proofs.StandardGeodesicCorrespondence
set_option maxHeartbeats 2000000
theorem exactConditional (FiniteRankTitsConeConvexity : ∀ (S : Type) [Finite S] (M : CoxeterMatrix S),
  let E := ArtinNormalisers.Theorem18.Dual S
  let C : Set E := {f | ∀ s : S, 0 ≤ f (ArtinNormalisers.Theorem18.simpleRoot s)}
  Convex ℝ {f : E | ∃ (w : CoxeterMatrix.Group M) (g : E),
    g ∈ C ∧ ArtinNormalisers.Theorem18.dualAction M w g = f}) : (∀ (S : Type) [Finite S] (M : CoxeterMatrix S),
  let W := CoxeterMatrix.Group M;
  let E := ArtinNormalisers.Theorem18.Dual S;
  let C : Set E := {f | ∀ s : S,
    0 ≤ f (ArtinNormalisers.Theorem18.simpleRoot s)};
  let U : Set E := {f | ∃ (w : W) (g : E),
    g ∈ C ∧ ArtinNormalisers.Theorem18.dualAction M w g = f};
  let I : Set E := interior U;
  let X := {p : E × E // p.1 ∈ I ∧ p.2 ∈ I ∧
    ∀ r ∈ ArtinNormalisers.Theorem18.roots M,
      ¬(p.1 r = 0 ∧ p.2 r = 0)};
  PathConnectedSpace X) :=
by
  classical
  -- Integration is conditional on the requested standalone prerequisite
  -- FiniteRankTitsConeConvexity. It is to be proved by the driver before use;
  -- it is not introduced as an axiom. The entire conditional expression was checked.
  -- Potential solution 01, step 5 (D-classical): the finite-arrangement
  -- template must be extended to countable deletion inside an open convex domain.
  -- Adapted from Sébastien Gouëzel, mathlib Analysis/Normed/Module/Connected.lean,
  -- revision 65d730f7150f21fdfa32f3e73a3f549c1f96a0e9, Apache-2.0.
  have planar_joined : ∀  (O D : Set ℂ) (ho : IsOpen O) (hc : Convex ℝ O)
    (hd : D.Countable) {a b : ℂ} (ha : a ∈ O \ D) (hb : b ∈ O \ D),
    JoinedIn (O \ D) a b := by
    intro O D ho hc hd a b ha hb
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
      apply Set.countable_ofPred_nonempty_of_disjoint _ (fun t => Set.inter_subset_right) hd
      intro t t' htt'
      apply Set.disjoint_iff_inter_eq_empty.mpr
      have N : {c + x} ∩ D = ∅ := by
        simpa only [Set.singleton_inter_eq_empty, Ib] using hb.2
      rw [Set.inter_assoc, Set.inter_comm D, Set.inter_assoc, Set.inter_self, ← Set.inter_assoc,
        ← Set.subset_empty_iff, ← N]
      apply Set.inter_subset_inter_left
      apply Eq.subset
      exact segment_inter_eq_endpoint_of_linearIndependent_of_ne hy htt'.symm c
    have B : Set.Countable {t : ℝ | (segment ℝ (c - x) (c + t • y) ∩ D).Nonempty} := by
      apply Set.countable_ofPred_nonempty_of_disjoint _ (fun t => Set.inter_subset_right) hd
      intro t t' htt'
      apply Set.disjoint_iff_inter_eq_empty.mpr
      have N : {c - x} ∩ D = ∅ := by
        simpa only [Set.singleton_inter_eq_empty, Ia] using ha.2
      rw [Set.inter_assoc, Set.inter_comm D, Set.inter_assoc, Set.inter_self, ← Set.inter_assoc,
        ← Set.subset_empty_iff, ← N]
      apply Set.inter_subset_inter_left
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
    simp only [Set.compl_union, Set.mem_inter_iff, Set.mem_compl_iff, Set.mem_ofPred_eq,
      Set.not_nonempty_iff_eq_empty] at ht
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
  exact fun S _ M => by
    classical
    let E := ArtinNormalisers.Theorem18.Dual S
    let C : Set E := {f | ∀ s : S, 0 ≤ f (ArtinNormalisers.Theorem18.simpleRoot s)}
    let U : Set E := {f | ∃ (w : CoxeterMatrix.Group M) (g : E),
      g ∈ C ∧ ArtinNormalisers.Theorem18.dualAction M w g = f}
    let I : Set E := interior U
    let T : Set (E × E) := {p | p.1 ∈ I ∧ p.2 ∈ I ∧
      ∀ r ∈ ArtinNormalisers.Theorem18.roots M, ¬(p.1 r = 0 ∧ p.2 r = 0)}
    -- Potential solution 01, step 5, D-geometry/D-classical. Convexity is a
    -- separate, genuinely missing Coxeter-geometric input; no finite-W hypothesis.
    have hI : Convex ℝ I := (FiniteRankTitsConeConvexity S M).interior
    letI : Countable (CoxeterMatrix.Group M) :=
      M.toCoxeterSystem.wordProd_surjective.countable
    -- The root index type is countable even when the root arrangement is infinite.
    let A := CoxeterMatrix.Group M × S
    let ev : A → E →ₗ[ℝ] ℝ := fun a =>
      Module.Dual.eval ℝ (ArtinNormalisers.Theorem18.Vector S)
        (ArtinNormalisers.Theorem18.root M a.1 a.2)
    have hopen (a : A) : IsOpen {f : E | ev a f ≠ 0} :=
      (isClosed_eq (ArtinNormalisers.Theorem18.continuous_evaluation _) continuous_const).isOpen_compl
    have hdense (a : A) : Dense {f : E | ev a f ≠ 0} := by
      have he : interior ((ev a).ker : Set E) = ∅ := by
        apply Set.not_nonempty_iff_eq_empty.mp
        intro h
        have htop := Submodule.eq_top_of_nonempty_interior' (ev a).ker h
        obtain ⟨g, hg⟩ := Module.Projective.exists_dual_ne_zero ℝ
          (ArtinNormalisers.Theorem18.root_ne_zero M a.1 a.2)
        apply hg
        have : g ∈ (ev a).ker := by rw [htop]; trivial
        exact this
      exact interior_eq_empty_iff_dense_compl.mp he
    -- Include nonemptiness (also S empty): the strict chamber is nonempty and
    -- open in the coordinate topology; Baire avoids countably many proper kernels.
    let V : Set E := {f | ∀ s : S, 0 < f (ArtinNormalisers.Theorem18.simpleRoot s)}
    have hVo : IsOpen V := by
      have he : V = ⋂ s : S, {f : E | 0 < f (ArtinNormalisers.Theorem18.simpleRoot s)} := by
        ext f; simp only [V, Set.mem_ofPred_eq, Set.mem_iInter]
      rw [he]
      exact isOpen_iInter_of_finite fun s =>
        isOpen_lt continuous_const (ArtinNormalisers.Theorem18.continuous_evaluation _)
    have hVne : V.Nonempty := by
      refine ⟨ArtinNormalisers.Theorem18.dualCoordinates.symm (fun _ => 1), ?_⟩
      intro s
      have he := ArtinNormalisers.Theorem18.dualCoordinates.apply_symm_apply (fun _ : S => (1 : ℝ))
      change (ArtinNormalisers.Theorem18.dualCoordinates
        (ArtinNormalisers.Theorem18.dualCoordinates.symm (fun _ : S => (1 : ℝ)))) s > 0
      rw [he]
      norm_num
    have hVI : V ⊆ I := by
      apply interior_maximal _ hVo
      intro f hf
      refine ⟨1, f, fun s => (hf s).le, ?_⟩
      simp only [map_one, one_apply_eq_self]
    letI : BaireSpace E := ArtinNormalisers.Theorem18.dualCoordinatesHomeomorph.symm.baireSpace
    have hreg : Dense (⋂ a : A, {f : E | ev a f ≠ 0}) :=
      dense_iInter_of_isOpen hopen hdense
    obtain ⟨g, hgV, hg⟩ := hreg.inter_open_nonempty V hVo hVne
    have hgne (a : A) : ev a g ≠ 0 := Set.mem_iInter.mp hg a
    have hTne : T.Nonempty := by
      refine ⟨(g, g), hVI hgV, hVI hgV, ?_⟩
      rintro r ⟨w, s, rfl⟩ hzero
      exact hgne (w, s) hzero.1
    change PathConnectedSpace ↥T
    apply (isPathConnected_iff_pathConnectedSpace (F := T)).mp
    apply isPathConnected_iff.mpr
    refine ⟨hTne, ?_⟩
    intro p hp q hq
    have hpreg : p ∈ ArtinNormalisers.Theorem18.pairComplement ev := by
      rw [ArtinNormalisers.Theorem18.mem_pairComplement_iff]
      intro a
      exact hp.2.2 _ ⟨a.1, a.2, rfl⟩
    have hqreg : q ∈ ArtinNormalisers.Theorem18.pairComplement ev := by
      rw [ArtinNormalisers.Theorem18.mem_pairComplement_iff]
      intro a
      exact hq.2.2 _ ⟨a.1, a.2, rfl⟩
    -- Step 5 departure from joinedIn_pairComplement: remove countably many bad
    -- complex parameters and restrict to the open convex preimage of I × I.
    let L := ArtinNormalisers.Theorem18.pairAffineLine p q
    let O : Set ℂ := L ⁻¹' (I ×ˢ I)
    let D : Set ℂ := {z | ∃ a : A, ArtinNormalisers.Theorem18.pairEvaluation (ev a) (L z) = 0}
    have hDo : D.Countable := by
      have he : D = ⋃ a : A, {z | ArtinNormalisers.Theorem18.pairEvaluation (ev a) (L z) = 0} := by
        ext z; simp only [D, Set.mem_ofPred_eq, Set.mem_iUnion]
      rw [he]
      apply Set.countable_iUnion
      intro a
      apply Set.Subsingleton.countable
      intro z hz z' hz'
      change ArtinNormalisers.Theorem18.pairEvaluation (ev a)
        (ArtinNormalisers.Theorem18.pairAffineLine p q z) = 0 at hz
      change ArtinNormalisers.Theorem18.pairEvaluation (ev a)
        (ArtinNormalisers.Theorem18.pairAffineLine p q z') = 0 at hz'
      rw [ArtinNormalisers.Theorem18.pairEvaluation_affineLine] at hz hz'
      have hdelta : ArtinNormalisers.Theorem18.pairEvaluation (ev a) q -
          ArtinNormalisers.Theorem18.pairEvaluation (ev a) p ≠ 0 := by
        intro heq
        rw [heq, mul_zero, add_zero] at hz
        exact hpreg a hz
      exact mul_right_cancel₀ hdelta (add_left_cancel (hz.trans hz'.symm))
    have hLo : IsOpen O :=
      (isOpen_interior.prod isOpen_interior).preimage
        (ArtinNormalisers.Theorem18.continuous_pairAffineLine p q)
    have hLc : Convex ℝ O := by
      intro z hz z' hz' a b ha hb hab
      have he : L (a • z + b • z') = a • L z + b • L z' := by
        have hbval : b = 1 - a := by linarith
        rw [hbval]
        apply Prod.ext <;> simp only [L, ArtinNormalisers.Theorem18.pairAffineLine,
          Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
          Complex.add_re, Complex.add_im, Complex.smul_re, Complex.smul_im, smul_eq_mul]
        all_goals module
      change L (a • z + b • z') ∈ I ×ˢ I
      rw [he]
      exact hI.prod hI hz hz' ha hb hab
    have hzero : (0 : ℂ) ∈ O \ D := by
      constructor
      · change ArtinNormalisers.Theorem18.pairAffineLine p q 0 ∈ I ×ˢ I
        simpa only [ArtinNormalisers.Theorem18.pairAffineLine_zero] using ⟨hp.1, hp.2.1⟩
      · rintro ⟨a, ha⟩
        exact hpreg a (by simpa [L] using ha)
    have hone : (1 : ℂ) ∈ O \ D := by
      constructor
      · change ArtinNormalisers.Theorem18.pairAffineLine p q 1 ∈ I ×ˢ I
        simpa only [ArtinNormalisers.Theorem18.pairAffineLine_one] using ⟨hq.1, hq.2.1⟩
      · rintro ⟨a, ha⟩
        exact hqreg a (by simpa [L] using ha)
    have hpath := (planar_joined O D hLo hLc hDo hzero hone).map
      (ArtinNormalisers.Theorem18.continuous_pairAffineLine p q).continuousOn
    have hsub : L '' (O \ D) ⊆ T := by
      rintro _ ⟨z, hz, rfl⟩
      refine ⟨hz.1.1, hz.1.2, ?_⟩
      rintro r ⟨w, s, rfl⟩ hzero
      apply hz.2
      refine ⟨(w, s), ?_⟩
      apply Complex.ext
      · exact hzero.1
      · exact hzero.2
    simpa only [ArtinNormalisers.Theorem18.pairAffineLine_zero,
      ArtinNormalisers.Theorem18.pairAffineLine_one] using hpath.mono hsub

#print axioms exactConditional
