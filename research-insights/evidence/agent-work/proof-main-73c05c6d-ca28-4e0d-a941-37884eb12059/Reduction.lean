import ArtinDeligne
import Proofs.UniversalBrinkHowlettCover
import Proofs.AtomicMatsumoto
import Proofs.StandardGeodesicCorrespondence

set_option autoImplicit false
set_option maxHeartbeats 2000000
open ArtinNormalisers.Theorem18

/-- Internal conditional reduction: both missing geometric results are
explicit parameters, not axioms or unproved declarations. -/
theorem compact_labels_reduction
    (S : Type) [Finite S] (M : CoxeterMatrix S)
    (hfinite : ∀ f : Dual S,
      (∀ s, 0 ≤ f (simpleRoot s)) →
      f ∈ interior {x : Dual S | ∃ (w : M.Group) (g : Dual S),
        (∀ s, 0 ≤ g (simpleRoot s)) ∧ dualAction M w g = x} →
      Finite (ArtinNormalisers.Artin.coxeterParabolic M
        (ArtinNormalisers.Landmark1.zeroIndices f)))
    (hstar : ∀ f : Dual S,
      (∀ s, 0 ≤ f (simpleRoot s)) →
      Finite (ArtinNormalisers.Artin.coxeterParabolic M
        (ArtinNormalisers.Landmark1.zeroIndices f)) →
      ∃ O : Set (Dual S), IsOpen O ∧ f ∈ O ∧
        ∀ v : M.Group,
          ((dualAction M v '' {g : Dual S | ∀ s, 0 ≤ g (simpleRoot s)}) ∩ O).Nonempty →
          v ∈ ArtinNormalisers.Artin.coxeterParabolic M
            (ArtinNormalisers.Landmark1.zeroIndices f)) :
    let W := CoxeterMatrix.Group M
    let E := Dual S
    let C : Set E := {f : E | ∀ s : S, 0 ≤ f (simpleRoot s)}
    let U : Set E := {f : E | ∃ (w : W) (g : E), g ∈ C ∧ dualAction M w g = f}
    let I : Set E := interior U
    ∀ K : Set E, IsCompact K → K ⊆ I →
      Set.Finite {w : W | ((dualAction M w '' C) ∩ K).Nonempty} := by
  classical
  let C : Set (Dual S) := {f | ∀ s, 0 ≤ f (simpleRoot s)}
  let U : Set (Dual S) := {f | ∃ (w : M.Group) (g : Dual S),
    g ∈ C ∧ dualAction M w g = f}
  change ∀ K : Set (Dual S), IsCompact K → K ⊆ interior U →
    Set.Finite {w : M.Group | ((dualAction M w '' C) ∩ K).Nonempty}
  -- Alphabeta thm-cg-tits-cone-interior-and-local-finiteness, Proof 5.1:
  -- transport open neighborhoods using the continuous dual representation,
  -- replacing the explicit coordinate matrix estimates in that step.
  have he (w : M.Group) : ∃ e : Dual S ≃ₜ Dual S,
      (∀ f, e f = dualAction M w f) ∧ e ⁻¹' U = U := by
    let e : Dual S ≃ₜ Dual S := {
      toFun := dualAction M w
      invFun := dualAction M w⁻¹
      left_inv := fun f => by simp [← mul_apply_eq_comp, ← map_mul]
      right_inv := fun f => by simp [← mul_apply_eq_comp, ← map_mul]
      continuous_toFun := continuous_dualAction M w
      continuous_invFun := continuous_dualAction M w⁻¹ }
    refine ⟨e, fun _ => rfl, ?_⟩
    ext f
    constructor
    · rintro ⟨v, g, hg, hv⟩
      refine ⟨w⁻¹ * v, g, hg, ?_⟩
      change dualAction M v g = dualAction M w f at hv
      have hc := congrArg (fun x : Dual S => dualAction M w⁻¹ x) hv
      simpa only [← mul_apply_eq_comp, ← map_mul, inv_mul_cancel,
        map_one, one_apply_eq_self] using hc
    · rintro ⟨v, g, hg, rfl⟩
      exact ⟨w * v, g, hg, by rw [map_mul, mul_apply_eq_comp]; rfl⟩
  have hlocal (x : Dual S) (hx : x ∈ interior U) :
      ∃ O : Set (Dual S), IsOpen O ∧ x ∈ O ∧
        Set.Finite {v : M.Group | ((dualAction M v '' C) ∩ O).Nonempty} := by
    obtain ⟨w, f, hf, rfl⟩ := interior_subset hx
    obtain ⟨e, heval, heU⟩ := he w
    have hfi : f ∈ interior U := by
      have hm : f ∈ e ⁻¹' interior U := by simpa only [Set.mem_preimage, heval] using hx
      rw [e.preimage_interior, heU] at hm
      exact hm
    -- Proof 2.2, invoked by 5.1: finite zero parabolic at an interior point.
    -- This is an explicit outstanding premise; finite rank alone is not used
    -- to infer finiteness of the Coxeter group or of an arbitrary parabolic.
    have hP := hfinite f hf hfi
    let P := ArtinNormalisers.Artin.coxeterParabolic M
      (ArtinNormalisers.Landmark1.zeroIndices f)
    let : Finite P := hP
    -- Proof 3.1--4.1: local label membership, including boundary incidence,
    -- is the second outstanding premise. Hyperplane counts do not replace it.
    obtain ⟨O, hO, hfO, hlabels⟩ := hstar f hf hP
    refine ⟨e '' O, e.isOpenMap O hO, ⟨f, hfO, heval f⟩, ?_⟩
    apply (Set.finite_range (fun u : P => w * u.val)).subset
    rintro v ⟨y, ⟨g, hg, hgy⟩, z, hz, hzy⟩
    have heq : dualAction M (w⁻¹ * v) g = z := by
      have hh : dualAction M v g = dualAction M w z := by
        rw [hgy, ← heval, hzy]
      have hc := congrArg (fun a : Dual S => dualAction M w⁻¹ a) hh
      simpa only [← mul_apply_eq_comp, ← map_mul, inv_mul_cancel,
        map_one, one_apply_eq_self] using hc
    have hm : w⁻¹ * v ∈ P := hlabels _ ⟨z, ⟨g, hg, heq⟩, hz⟩
    exact ⟨⟨w⁻¹ * v, hm⟩, by simp only [mul_inv_cancel_left]⟩
  intro K hK hKI
  /- Literature defect retained from the supplied report:
     https://alphabetamath.cc/research-portal/artin-tits-normalisers-2509-21915/prerequisite-omissions-and-potential-defects,
     finding pdf-lemma35-boundary-inferences, article Lemma 3.5 proof p.8
     (https://arxiv.org/pdf/2509.21915v3#page=8): a nontrivial label of a
     closed-chamber point need not give a negative simple coordinate.
     Evidence: in rank one, w=s and g=0 give w.g=0, whose negative simple
     coordinate set is empty. Disposition: do not use that inference;
     the hstar premise must control labels even at closed-face points.
     This is not a defect in the accepted endpoint. -/
  -- Proof 6.1: take a finite subcover and a finite union of finite LABEL sets.
  -- Subtype indexing includes empty K, and no nonempty-S assumption is used.
  choose O hO hxO hfin using fun x : K => hlocal x.val (hKI x.property)
  obtain ⟨t, ht⟩ := hK.elim_finite_subcover O hO (by
    intro x hx
    exact Set.mem_iUnion.mpr ⟨⟨x, hx⟩, hxO ⟨x, hx⟩⟩)
  apply (t.finite_toSet.biUnion (fun x _ => hfin x)).subset
  rintro v ⟨x, hxC, hxK⟩
  obtain ⟨i, hi⟩ := Set.mem_iUnion.mp (ht hxK)
  obtain ⟨hit, hxi⟩ := Set.mem_iUnion.mp hi
  exact Set.mem_iUnion.mpr ⟨i, Set.mem_iUnion.mpr ⟨hit, ⟨x, hxC, hxi⟩⟩⟩

#print axioms compact_labels_reduction
