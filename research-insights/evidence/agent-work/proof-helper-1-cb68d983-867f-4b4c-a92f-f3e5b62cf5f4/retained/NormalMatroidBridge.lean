import NBCFlagSeparation

set_option autoImplicit false
set_option maxHeartbeats 2000000

/-!
Research insight 01, numbered argument 2 and D-os-comparison motivate the
NBC pairing. The report invokes the comparison rather than proving this bridge.
Here finite linear algebra identifies codimension circuits with actual matroid
circuits; neither comparison nor singular independence is used as an input.
-/
namespace NormalMatroidBridge
open Set Submodule
variable {K V ι : Type*} [Field K] [AddCommGroup V] [Module K V]
  [FiniteDimensional K V] [Finite ι]

lemma span_finrank {a : ι → V} {I : Set ι} (hI : LinearIndepOn K a I) :
    Module.finrank K (Submodule.span K (a '' I)) = I.ncard := by
  classical
  letI := Fintype.ofFinite I
  rw [Set.image_eq_range, finrank_span_eq_card hI.linearIndependent]
  exact Set.fintypeCard_eq_ncard I

lemma augment {a : ι → V} {I J : Set ι}
    (hI : LinearIndepOn K a I) (hJ : LinearIndepOn K a J)
    (hcard : I.ncard < J.ncard) :
    ∃ e ∈ J, e ∉ I ∧ LinearIndepOn K a (insert e I) := by
  classical
  by_contra hn
  have hspan : Submodule.span K (a '' J) ≤ Submodule.span K (a '' I) := by
    apply Submodule.span_le.mpr
    rintro _ ⟨j, hj, rfl⟩
    by_contra hmem
    have hjI : j ∉ I := fun h => hmem (Submodule.subset_span ⟨j, h, rfl⟩)
    exact hn ⟨j, hj, hjI, hI.insert hmem⟩
  have hle := Submodule.finrank_mono hspan
  rw [span_finrank hI, span_finrank hJ] at hle
  omega

noncomputable def vectorMatroid (a : ι → V) : Matroid ι :=
  (IndepMatroid.ofFinite (Set.toFinite (Set.univ : Set ι)) (LinearIndepOn K a)
    (by simp)
    (fun {_ _} h hsub => h.mono hsub)
    (fun {_ _} hI hJ hcard => augment hI hJ hcard)
    (fun {_} _ => Set.subset_univ _)).matroid

@[simp] lemma ground (a : ι → V) : (vectorMatroid (K := K) a).E = Set.univ := rfl
@[simp] lemma indep_iff (a : ι → V) (I : Set ι) :
    (vectorMatroid (K := K) a).Indep I ↔ LinearIndepOn K a I := Iff.rfl

lemma indep_mem_closure {a : ι → V} {I : Set ι}
    (hI : LinearIndepOn K a I) (e : ι) :
    e ∈ (vectorMatroid (K := K) a).closure I ↔ a e ∈ Submodule.span K (a '' I) := by
  have hm : (vectorMatroid (K := K) a).Indep I := hI
  rw [hm.mem_closure_iff']
  simpa using hI.mem_span_iff.symm

lemma basis_span {a : ι → V} {I S : Set ι}
    (hI : (vectorMatroid (K := K) a).IsBasis I S) :
    Submodule.span K (a '' I) = Submodule.span K (a '' S) := by
  apply le_antisymm (Submodule.span_mono (Set.image_mono hI.subset))
  apply Submodule.span_le.mpr
  rintro _ ⟨s, hs, rfl⟩
  exact (indep_mem_closure hI.indep s).mp (hI.subset_closure hs)

lemma mem_closure (a : ι → V) (S : Set ι) (e : ι) :
    e ∈ (vectorMatroid (K := K) a).closure S ↔ a e ∈ Submodule.span K (a '' S) := by
  obtain ⟨I, hI⟩ := (vectorMatroid (K := K) a).exists_isBasis S (by simp)
  rw [← hI.closure_eq_closure, indep_mem_closure hI.indep, basis_span hI]

lemma not_indep_iff (a : ι → V) (s : Finset ι) :
    ¬ (vectorMatroid (K := K) a).Indep (s : Set ι) ↔
      Module.finrank K (Submodule.span K (a '' (s : Set ι))) < s.card := by
  classical
  rw [indep_iff, LinearIndepOn, linearIndependent_iff_card_le_finrank_span,
    ← Set.image_eq_range]
  simp only [Set.fintypeCard_eq_ncard, Set.ncard_coe_finset, not_le]
  rfl

-- The following last bridge uses the actual accepted codimension convention.
lemma codimension_dependence {W : Type*} [AddCommGroup W] [Module Complex W]
    [FiniteDimensional Complex W] (a : ι → Module.Dual Complex W) (s : Finset ι) :
    ¬ (vectorMatroid (K := Complex) a).Indep (s : Set ι) ↔
      Module.finrank Complex (W ⧸ (⨅ i : s, LinearMap.ker (a i))) < s.card := by
  rw [NBCFlagSeparation.codim_iInf_ker]
  change ¬ (vectorMatroid (K := Complex) a).Indep (s : Set ι) ↔
    Module.finrank Complex (Submodule.span Complex (Set.range (fun i : s => a i))) < s.card
  have heq : Set.range (fun i : s => a i) = a '' (s : Set ι) := by
    ext x
    constructor
    · rintro ⟨i, rfl⟩
      exact ⟨i.val, i.property, rfl⟩
    · rintro ⟨i, hi, rfl⟩
      exact ⟨⟨i, hi⟩, rfl⟩
  rw [heq]
  exact not_indep_iff (K := Complex) a s

lemma circuit_iff (a : ι → V) (c : Finset ι) :
    (vectorMatroid (K := K) a).IsCircuit (c : Set ι) ↔
      (¬ LinearIndepOn K a (c : Set ι) ∧
        ∀ t : Finset ι, t ⊂ c → LinearIndepOn K a (t : Set ι)) := by
  classical
  constructor
  · intro hc
    refine ⟨hc.dep.not_indep, fun t ht => ?_⟩
    apply hc.ssubset_indep
    exact_mod_cast ht
  · rintro ⟨hc, hmin⟩
    apply Matroid.isCircuit_iff.mpr
    refine ⟨⟨hc, by simp⟩, ?_⟩
    intro D hD hDc
    by_contra hne
    let t := (Set.toFinite D).toFinset
    have ht : (t : Set ι) = D := by simp [t]
    have htc : t ⊂ c := by
      apply Finset.ssubset_iff_subset_ne.mpr
      constructor
      · exact_mod_cast (show (t : Set ι) ⊆ (c : Set ι) by rwa [ht])
      · intro h
        exact hne (by simpa [← ht, h])
    apply hD.not_indep
    change LinearIndepOn K a D
    simpa only [ht] using hmin t htc

#print axioms vectorMatroid
#print axioms mem_closure
#print axioms circuit_iff
#print axioms codimension_dependence
end NormalMatroidBridge
