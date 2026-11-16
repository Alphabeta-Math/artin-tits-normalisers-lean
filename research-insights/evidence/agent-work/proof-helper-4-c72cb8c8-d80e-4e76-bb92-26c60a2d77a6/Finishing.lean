import TopologyAssembly
noncomputable section
open scoped BigOperators
open Set Topology
namespace WhiteheadAssembly
open WhiteheadInternal
@[reducible] local instance (priority := 100000) (α : Type) : DecidableEq α := Classical.decEq α
variable {ι : Type} {V : ι → Type}

lemma bary_sum {W : Type} (s : Finset W) (hs : s.Nonempty) (x : T s) :
    ∑ v, bary s x v = 1 := by
  have hx := (mem_zeroSum x.val).mp x.property
  have hn : (s.card : Real) ≠ 0 := by exact_mod_cast Finset.card_ne_zero.mpr hs
  simp only [bary, Finset.sum_add_distrib]
  rw [hx]
  simp [hn]

lemma extend_reindex_raw (i : ι) (s : Finset (V i)) (a : s → Real) :
    extend (tagFace i s) (fun v => a ((Finset.equivMap (tag i) s).symm v)) =
      joinFun i (extend s a) := by
  funext v
  by_cases hv : v ∈ tagFace i s
  · obtain ⟨w, hw, rfl⟩ := Finset.mem_map.mp hv
    change (⟨i,w⟩ : Sigma V) ∈ tagFace i s at hv
    change extend (tagFace i s) _ ⟨i,w⟩ = joinFun i (extend s a) ⟨i,w⟩
    rw [joinFun_tag]
    simp only [extend, dite_eq_left hv, dite_eq_left hw]
    exact congrArg a ((Finset.equivMap (tag i) s).symm_apply_eq.mpr rfl)
  · rw [extend, dite_eq_right hv]
    rcases v with ⟨j,v⟩
    by_cases h : j = i
    · subst j
      simp only [joinFun_tag]
      symm
      apply dite_eq_right
      simpa [tagFace, tag] using hv
    · exact (joinFun_other i _ ⟨j,v⟩ h).symm

lemma extend_bary (i : ι) (s : Finset (V i)) (y : T (tagFace i s)) :
    extend (tagFace i s) (bary (tagFace i s) y) =
      joinFun i (extend s (bary s (zeroSumEquiv (Finset.equivMap (tag i) s) y))) := by
  rw [← extend_reindex_raw]
  congr 1
  funext v
  have hb := bary_reindex i s y ((Finset.equivMap (tag i) s).symm v)
  rw [Equiv.apply_symm_apply] at hb
  exact hb.symm

lemma supported_pullback (A : ∀ i, PreAbstractSimplicialComplex (V i))
    (i : ι) (s : Finset (V i)) (hs : s ∈ (A i).faces)
    (y : T (tagFace i s)) (k : realization (Sigma V) (sumComplex A))
    (hk : k.val = extend (tagFace i s) (bary (tagFace i s) y)) :
    ∃ a : realization (V i) (A i),
      a.val = extend s (bary s (zeroSumEquiv (Finset.equivMap (tag i) s) y)) ∧
      join A i a = k := by
  let r := zeroSumEquiv (Finset.equivMap (tag i) s)
  let b := extend s (bary s (r y))
  have he : k.val = joinFun i b := hk.trans (extend_bary i s y)
  have hpos : ∀ v, 0 ≤ b v := by
    intro v
    obtain ⟨t,ht,hp,hz,hsm⟩ := k.property
    have heq := congrFun he ⟨i,v⟩
    have hh := hp ⟨i,v⟩
    rw [heq, joinFun_tag] at hh
    exact hh
  let a : realization (V i) (A i) := ⟨b, s, hs, hpos,
    (by intro v hv; exact dite_eq_right hv),
    (sum_extend s _).trans (bary_sum s ((A i).isRelLowerSet_faces hs).1 (r y))⟩
  exact ⟨a,rfl,Subtype.ext he.symm⟩


lemma face_component_unique (A : ∀ i, PreAbstractSimplicialComplex (V i))
    {s : Finset (Sigma V)} (hs : s ∈ (sumComplex A).faces) :
    ∃! i, ∀ v ∈ s, v.1 = i := by
  obtain ⟨i,hi⟩ := face_component A hs
  refine ⟨i,hi,?_⟩
  intro j hj
  obtain ⟨v,hv⟩ := ((sumComplex A).isRelLowerSet_faces hs).1
  exact (hj v hv).symm.trans (hi v hv)

-- Exact zero-sum tangent and barycentric translate of the accepted endpoint.
def SmoothFaces {n : Nat} {M : Type} [TopologicalSpace M]
    [ChartedSpace (Fin n → Real) M] {W : Type}
    (A : PreAbstractSimplicialComplex W) (e : realization W A → M) : Prop :=
  ∀ (s : Finset W), s ∈ A.faces →
    ∀ x : T s, (∀ v : s, 0 ≤ bary s x v) →
    ∃ (F : T s → M) (U : Set (T s)),
      IsOpen U ∧ x ∈ U ∧
      ContMDiffOn (modelWithCornersSelf Real (T s))
        (modelWithCornersSelf Real (Fin n → Real)) ((⊤ : ENat) : WithTop ENat) F U ∧
      Function.Injective (mfderiv (modelWithCornersSelf Real (T s))
        (modelWithCornersSelf Real (Fin n → Real)) F x) ∧
      ∀ y : T s, y ∈ U → ∀ k : realization W A,
        k.val = extend s (bary s y) → e k = F y

lemma smoothFaces_assembly {n : Nat} {M : Type} [TopologicalSpace M]
    [ChartedSpace (Fin n → Real) M]
    (A : ∀ i, PreAbstractSimplicialComplex (V i))
    [∀ i, TopologicalSpace (realization (V i) (A i))]
    (O : ι → TopologicalSpace.Opens M)
    (hdis : ∀ i j, i ≠ j → Disjoint (O i : Set M) (O j : Set M))
    (hcov : ∀ x : M, ∃ i, x ∈ O i)
    (e : ∀ i, realization (V i) (A i) ≃ₜ O i)
    (hsmooth : ∀ i, SmoothFaces (n := n) (A i) (e i)) :
    SmoothFaces (n := n) (sumComplex A) (assembledHomeomorph A O hdis hcov e) := by
  intro s hs x hx
  obtain ⟨i,t,ht,rfl⟩ := hs
  let r := zeroSumEquiv (Finset.equivMap (tag i) t)
  have hx' : ∀ v : t, 0 ≤ bary t (r x) v := by
    intro v
    rw [bary_reindex]
    exact hx _
  obtain ⟨F,U,hU,hxU,hF,hinj,hagree⟩ := hsmooth i t ht (r x) hx'
  have hc := compose_open_inclusion (O i) F U (r x) hU hxU hF hinj
  let G := Subtype.val ∘ F
  have hr : ContMDiff (modelWithCornersSelf Real (T (tagFace i t)))
      (modelWithCornersSelf Real (T t)) ((⊤ : ENat) : WithTop ENat) r :=
    r.contDiff.contMDiff
  refine ⟨G ∘ r, r ⁻¹' U, hU.preimage r.continuous, hxU,
    hc.1.comp hr.contMDiffOn (fun y hy => hy), ?_, ?_⟩
  · rw [mfderiv_comp x
      ((hc.1.contMDiffAt (hU.mem_nhds hxU)).mdifferentiableAt (by simp))
      (r.mdifferentiableAt)]
    rw [r.mfderiv_eq]
    exact hc.2.comp r.injective
  · intro y hy k hk
    obtain ⟨a,ha,hak⟩ := supported_pullback A i t ht y k hk
    rw [← hak, assembledHomeomorph_join]
    exact congrArg Subtype.val (hagree (r y) hy a ha)

-- Assembly uses local have blocks, with no parent Whitehead theorem assumption.
theorem assembly {n : Nat} {M : Type} [TopologicalSpace M]
    [ChartedSpace (Fin n → Real) M]
    (A : ∀ i, PreAbstractSimplicialComplex (V i))
    [∀ i, TopologicalSpace (realization (V i) (A i))]
    (hfinite : ∀ i v, {s : Finset (V i) | s ∈ (A i).faces ∧ v ∈ s}.Finite)
    (hweak : ∀ i (U : Set (realization (V i) (A i))), IsOpen U ↔
      ∀ s, s ∈ (A i).faces → IsOpen {a : simplex s | ∃ k : realization (V i) (A i),
        k.val = extend s a.val ∧ k ∈ U})
    (O : ι → TopologicalSpace.Opens M)
    (hdis : ∀ i j, i ≠ j → Disjoint (O i : Set M) (O j : Set M))
    (hcov : ∀ x : M, ∃ i, x ∈ O i)
    (e : ∀ i, realization (V i) (A i) ≃ₜ O i)
    (hsmooth : ∀ i, SmoothFaces (n := n) (A i) (e i)) :
    (∀ v : Sigma V, {s | s ∈ (sumComplex A).faces ∧ v ∈ s}.Finite) ∧
    ∃ tK : TopologicalSpace (realization (Sigma V) (sumComplex A)),
      letI := tK
      (∀ U : Set (realization (Sigma V) (sumComplex A)), IsOpen U ↔
        ∀ s, s ∈ (sumComplex A).faces →
          IsOpen {a : simplex s | ∃ k : realization (Sigma V) (sumComplex A),
            k.val = extend s a.val ∧ k ∈ U}) ∧
      ∃ eK : realization (Sigma V) (sumComplex A) ≃ₜ M,
        SmoothFaces (n := n) (sumComplex A) eK := by
  have hlocalFinite := locallyFinite A hfinite
  have hlocalWeak : ∀ i (U : Set (realization (V i) (A i))), IsOpen U ↔
      ∀ s (hs : s ∈ (A i).faces), IsOpen ((simplexMap (A i) ⟨s,hs⟩) ⁻¹' U) :=
    fun i => (weak_iff_preimage (A i)).mp (hweak i)
  letI := sumTopology A
  have hglobalWeak := (weak_iff_preimage (sumComplex A)).mpr
    (sum_isOpen_iff A hlocalWeak)
  have hglobalSmooth := smoothFaces_assembly A O hdis hcov e hsmooth
  exact ⟨hlocalFinite, sumTopology A, hglobalWeak,
    assembledHomeomorph A O hdis hcov e, hglobalSmooth⟩
end WhiteheadAssembly
