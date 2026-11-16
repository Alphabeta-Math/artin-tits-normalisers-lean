import Mathlib
import ArtinDeligne
import Proofs.UniversalBrinkHowlettCover
import Proofs.AtomicMatsumoto
import Proofs.StandardGeodesicCorrespondence

set_option autoImplicit false

namespace NBCFlagSeparation

/-- The broken-circuit exclusion, phrased without choosing a finite-set representation. -/
def NoBroken {α : Type*} [LinearOrder α] (M : Matroid α) (S : Set α) : Prop :=
  ∀ (C : Set α), M.IsCircuit C → ∀ e ∈ C,
    (∀ f ∈ C, e ≤ f) → ¬ C \ {e} ⊆ S

lemma closure_lower_bound {α : Type*} [LinearOrder α] {M : Matroid α}
    {S T : Set α} {b e : α} (hS : NoBroken M S) (hTS : T ⊆ S)
    (hb : ∀ f ∈ T, b ≤ f) (he : e ∈ M.closure T) : b ≤ e := by
  by_contra h
  have heb : e < b := lt_of_not_ge h
  have heT : e ∉ T := fun h => (not_lt_of_ge (hb e h)) heb
  obtain ⟨C, hCT, hC, heC⟩ := Matroid.exists_isCircuit_of_mem_closure he heT
  apply hS C hC e heC
  · intro f hf
    rcases hCT hf with hfe | hfT
    · exact le_of_eq hfe.symm
    · exact heb.le.trans (hb f hfT)
  · intro f hf
    apply hTS
    rcases hCT hf.1 with hfe | hfT
    · exact False.elim (hf.2 (by simp [hfe]))
    · exact hfT

lemma noBroken_indep {α : Type*} [LinearOrder α] [Finite α]
    {M : Matroid α} {S : Set α} (hS : NoBroken M S) (hSE : S ⊆ M.E) :
    M.Indep S := by
  classical
  apply (Matroid.indep_iff_forall_subset_not_isCircuit hSE).2
  intro C hCS hC
  let c := (Set.toFinite C).toFinset
  have hc : c.Nonempty := by simpa [c] using hC.nonempty
  let e := c.min' hc
  have heC : e ∈ C := by simpa [c, e] using c.min'_mem hc
  apply hS C hC e heC
  · intro f hf
    exact c.min'_le f (by simpa [c] using hf)
  · exact fun f hf => hCS hf.1

/-- A nonzero determinant has a permutation all of whose chosen entries are nonzero. -/
lemma det_support {n : Nat} (E : Matrix (Fin n) (Fin n) Complex) (hE : E.det ≠ 0) :
    ∃ σ : Equiv.Perm (Fin n), ∀ j, E (σ j) j ≠ 0 := by
  classical
  by_contra! h
  apply hE
  rw [Matrix.det_apply']
  apply Finset.sum_eq_zero
  intro σ _
  obtain ⟨j, hj⟩ := h σ
  have hp : ∏ i, E (σ i) i = 0 := Finset.prod_eq_zero (Finset.mem_univ j) hj
  rw [hp, mul_zero]

/-- The support bound supplied by suffix-flat minima controls the total label weight. -/
lemma weight_le_of_det_ne_zero {α : Type*} [LinearOrder α] {n : Nat}
    (w : α → Nat) (hw : Monotone w) (b c : Fin n → α)
    (E : Matrix (Fin n) (Fin n) Complex)
    (hbound : ∀ i j, E i j ≠ 0 → b i ≤ c j) (hE : E.det ≠ 0) :
    ∑ i, w (b i) ≤ ∑ i, w (c i) := by
  obtain ⟨σ, hσ⟩ := det_support E hE
  calc
    ∑ i, w (b i) = ∑ i, w (b (σ i)) := (Equiv.sum_comp σ (fun i => w (b i))).symm
    _ ≤ ∑ i, w (c i) := Finset.sum_le_sum (fun i _ => hw (hbound _ _ (hσ i)))

lemma range_eq_of_det_ne_zero_of_weight_ge {α : Type*} [LinearOrder α] {n : Nat}
    (w : α → Nat) (hw : StrictMono w) (b c : Fin n → α)
    (E : Matrix (Fin n) (Fin n) Complex)
    (hbound : ∀ i j, E i j ≠ 0 → b i ≤ c j) (hE : E.det ≠ 0)
    (hge : ∑ i, w (c i) ≤ ∑ i, w (b i)) : Set.range b = Set.range c := by
  obtain ⟨σ, hσ⟩ := det_support E hE
  have hle : ∀ i ∈ (Finset.univ : Finset (Fin n)), w (b (σ i)) ≤ w (c i) :=
    fun i _ => hw.monotone (hbound _ _ (hσ i))
  have heq : ∑ i, w (b (σ i)) = ∑ i, w (c i) := by
    rw [Equiv.sum_comp σ (fun i => w (b i))]
    exact le_antisymm (weight_le_of_det_ne_zero w hw.monotone b c E hbound hE) hge
  have hpoint := (Finset.sum_eq_sum_iff_of_le hle).1 heq
  have hbc : ∀ i, b (σ i) = c i := fun i => hw.injective (hpoint i (Finset.mem_univ i))
  ext x
  constructor
  · rintro ⟨i, rfl⟩
    obtain ⟨j, rfl⟩ := σ.surjective i
    exact ⟨j, (hbc j).symm⟩
  · rintro ⟨j, rfl⟩
    exact ⟨σ j, hbc j⟩

/-- A finite family of flag incidence determinants is unit upper triangular when sorted
by total label weight; ties may be ordered arbitrarily. This includes empty index types. -/
theorem incidence_det_eq_one {α ι : Type*} [LinearOrder α] [LinearOrder ι]
    [Fintype ι] [DecidableEq ι] {n : Nat}
    (w : α → Nat) (hw : StrictMono w) (b : ι → Fin n → α)
    (hb : Function.Injective (fun a => Set.range (b a)))
    (hsort : Monotone (fun a => ∑ i, w (b a i)))
    (E : ι → ι → Matrix (Fin n) (Fin n) Complex)
    (hbound : ∀ a d i j, E a d i j ≠ 0 → b a i ≤ b d j)
    (hdiag : ∀ a, E a a = 1) :
    (Matrix.of (fun a d => (E a d).det)).det = 1 := by
  have htri : (Matrix.of (fun a d => (E a d).det)).IsUpperTriangular := by
    intro a d hda
    by_contra hne
    have heq := range_eq_of_det_ne_zero_of_weight_ge w hw (b a) (b d) (E a d)
      (hbound a d) hne (hsort hda.le)
    exact hda.ne (hb heq).symm
  rw [Matrix.det_of_isUpperTriangular htri]
  simp [hdiag]

/-- Row i records the hyperplanes in the i-th suffix-flat layer. -/
noncomputable def flagMatrix {α : Type*} (M : Matroid α) {n : Nat}
    (b c : Fin n → α) : Matrix (Fin n) (Fin n) Complex := by
  classical
  exact Matrix.of fun i j =>
    if c j ∈ M.closure (b '' {k | i ≤ k}) ∧ c j ∉ M.closure (b '' {k | i < k})
    then 1 else 0

lemma indep_notMem_closure_image {α : Type*} {M : Matroid α} {n : Nat}
    (b : Fin n → α) (hb : Function.Injective b) (hI : M.Indep (Set.range b))
    (s : Set (Fin n)) (j : Fin n) (hj : j ∉ s) : b j ∉ M.closure (b '' s) := by
  intro h
  apply hI.notMem_closure_sdiff_of_mem (Set.mem_range_self j)
  apply M.closure_mono (show b '' s ⊆ Set.range b \ {b j} from ?_) h
  rintro _ ⟨k, hk, rfl⟩
  refine ⟨⟨k, rfl⟩, ?_⟩
  intro heq
  have : k = j := hb (by simpa using heq)
  exact hj (this ▸ hk)

lemma flagMatrix_self {α : Type*} {M : Matroid α} {n : Nat}
    (b : Fin n → α) (hI : M.Indep (Set.range b)) (hb : Function.Injective b) :
    flagMatrix M b b = 1 := by
  classical
  have hmem (s : Set (Fin n)) (j : Fin n) (hj : j ∈ s) :
      b j ∈ M.closure (b '' s) :=
    M.mem_closure_of_mem' (Set.mem_image_of_mem b hj) (hI.subset_ground (Set.mem_range_self j))
  ext i j
  by_cases hij : i = j
  · subst j
    simp [flagMatrix, hmem {k | i ≤ k} i (le_refl i),
      indep_notMem_closure_image b hb hI {k | i < k} i (lt_irrefl i)]
  · rcases lt_or_gt_of_ne hij with hlt | hgt
    · simp [flagMatrix, hij, hmem {k | i < k} j hlt]
    · simp [flagMatrix, hij,
        indep_notMem_closure_image b hb hI {k | i ≤ k} j (not_le_of_gt hgt)]

lemma flagMatrix_bound {α : Type*} [LinearOrder α] {M : Matroid α} {n : Nat}
    (b c : Fin n → α) (hb : StrictMono b) (hS : NoBroken M (Set.range b)) :
    ∀ i j, flagMatrix M b c i j ≠ 0 → b i ≤ c j := by
  classical
  intro i j hij
  have hmem : c j ∈ M.closure (b '' {k | i ≤ k}) := by
    by_contra hn
    simp [flagMatrix, hn] at hij
  apply closure_lower_bound hS (Set.image_subset_range _ _) ?_ hmem
  rintro _ ⟨k, hk, rfl⟩
  exact hb.monotone hk

/-- The algebraic flag-versus-NBC pairing theorem, independent of any singular cycles.
The row family is sorted by total order-rank weight with arbitrary ordering of ties. -/
theorem nbc_flag_det_eq_one {α ι : Type*} [LinearOrder α] [Finite α]
    [LinearOrder ι] [Fintype ι] [DecidableEq ι] (M : Matroid α) {n : Nat}
    (b : ι → Fin n → α) (hinc : ∀ a, StrictMono (b a))
    (hnbc : ∀ a, NoBroken M (Set.range (b a)))
    (hground : ∀ a, Set.range (b a) ⊆ M.E)
    (hlabel : Function.Injective (fun a => Set.range (b a)))
    (w : α → Nat) (hw : StrictMono w)
    (hsort : Monotone (fun a => ∑ i, w (b a i))) :
    (Matrix.of fun a d => (flagMatrix M (b a) (b d)).det).det = 1 := by
  apply incidence_det_eq_one w hw b hlabel hsort
  · exact fun a d => flagMatrix_bound (b a) (b d) (hinc a) (hnbc a)
  · intro a
    exact flagMatrix_self (b a) (noBroken_indep (hnbc a) (hground a)) (hinc a).injective

/-- A generic point of the coannihilator avoids every form outside the specified span. -/
theorem generic_point {V κ : Type*} [AddCommGroup V] [Module Complex V]
    [FiniteDimensional Complex V] [Finite κ]
    (W : Submodule Complex (Module.Dual Complex V))
    (a : κ → Module.Dual Complex V) (ha : ∀ k, a k ∉ W) :
    ∃ p ∈ W.dualCoannihilator, ∀ k, a k p ≠ 0 := by
  apply Module.Dual.exists_forall_mem_ne_zero_of_forall_exists W.dualCoannihilator a
  intro k
  by_contra! h
  apply ha k
  have : a k ∈ W.dualCoannihilator.dualAnnihilator :=
    (Submodule.mem_dualAnnihilator _).2 h
  simpa only [Subspace.dualCoannihilator_dualAnnihilator_eq] using this

/-- Independent covectors admit simultaneously normalized transverse vectors. -/
theorem adapted_vectors {V ι : Type*} [AddCommGroup V] [Module Complex V]
    [FiniteDimensional Complex V] [DecidableEq ι]
    (a : ι → Module.Dual Complex V) (ha : LinearIndependent Complex a) :
    ∃ v : ι → V, ∀ i j, a j (v i) = if i = j then 1 else 0 := by
  let W := Submodule.span Complex (Set.range a)
  let φ : ι → Module.Dual Complex W := fun i => (Finsupp.lapply i).comp ha.repr
  let ψ : ι → Module.Dual Complex (Module.Dual Complex V) := fun i => Subspace.dualLift W (φ i)
  let v : ι → V := fun i => (Module.evalEquiv Complex V).symm (ψ i)
  refine ⟨v, ?_⟩
  intro i j
  have heval : a j (v i) = ψ i (a j) := by
    change ((Module.evalEquiv Complex V) (v i)) (a j) = _
    rw [show (Module.evalEquiv Complex V) (v i) = ψ i from
      (Module.evalEquiv Complex V).apply_symm_apply (ψ i)]
  rw [heval]
  have hj : a j ∈ W := Submodule.subset_span ⟨j, rfl⟩
  change Subspace.dualLift W (φ i) (a j) = _
  rw [Subspace.dualLift_of_mem hj]
  change (ha.repr ⟨a j, hj⟩) i = _
  rw [ha.repr_eq_single j _ rfl]
  simp [Finsupp.single_apply, eq_comm]

/-- Codimension of an annihilator equals dimension of the covector span. -/
theorem quotient_coannihilator_finrank {V : Type*} [AddCommGroup V] [Module Complex V]
    [FiniteDimensional Complex V] (W : Submodule Complex (Module.Dual Complex V)) :
    Module.finrank Complex (V ⧸ W.dualCoannihilator) = Module.finrank Complex W := by
  have h₁ := Submodule.finrank_quotient_add_finrank W.dualCoannihilator
  have h₂ := Subspace.finrank_add_finrank_dualCoannihilator_eq W
  omega

theorem span_coannihilator_eq_iInf_ker {V ι : Type*} [AddCommGroup V]
    [Module Complex V] (a : ι → Module.Dual Complex V) :
    (Submodule.span Complex (Set.range a)).dualCoannihilator = ⨅ i, LinearMap.ker (a i) := by
  apply SetLike.coe_injective
  rw [Submodule.coe_dualCoannihilator_span]
  ext x
  simp

theorem codim_iInf_ker {V ι : Type*} [AddCommGroup V] [Module Complex V]
    [FiniteDimensional Complex V] (a : ι → Module.Dual Complex V) :
    Module.finrank Complex (V ⧸ (⨅ i, LinearMap.ker (a i))) =
      Module.finrank Complex (Submodule.span Complex (Set.range a)) := by
  rw [← span_coannihilator_eq_iInf_ker]
  exact quotient_coannihilator_finrank _

#print axioms nbc_flag_det_eq_one
#print axioms codim_iInf_ker
#print axioms closure_lower_bound
#print axioms noBroken_indep
#print axioms incidence_det_eq_one
#print axioms generic_point
#print axioms adapted_vectors
#print axioms quotient_coannihilator_finrank
end NBCFlagSeparation
