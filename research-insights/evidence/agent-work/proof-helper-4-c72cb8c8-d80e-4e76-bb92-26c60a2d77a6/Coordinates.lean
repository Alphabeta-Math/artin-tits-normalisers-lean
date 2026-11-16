import Assembly
noncomputable section
open scoped BigOperators
open Set Topology
namespace WhiteheadAssembly
open WhiteheadInternal
@[reducible] local instance (priority := 100000) (α : Type) : DecidableEq α := Classical.decEq α

abbrev zeroSum (α : Type) [Fintype α] := LinearMap.ker
  (Finset.sum Finset.univ (fun v : α => (LinearMap.proj v : (α → Real) →ₗ[Real] Real)))

lemma mem_zeroSum {α : Type} [Fintype α] (a : α → Real) :
    a ∈ (Finset.sum Finset.univ (fun v : α =>
      (LinearMap.proj v : (α → Real) →ₗ[Real] Real))).ker ↔ ∑ v, a v = 0 := by
  simp [LinearMap.mem_ker, LinearMap.sum_apply, LinearMap.proj_apply]

def zeroSumEquiv {α β : Type} [Fintype α] [Fintype β] (e : α ≃ β) :
    zeroSum β ≃L[Real] zeroSum α :=
  LinearEquiv.toContinuousLinearEquiv
  { toFun := fun x => ⟨fun v => x.val (e v), by
      rw [mem_zeroSum, e.sum_comp]
      exact (mem_zeroSum _).mp x.property⟩
    invFun := fun x => ⟨fun v => x.val (e.symm v), by
      rw [mem_zeroSum, e.symm.sum_comp]
      exact (mem_zeroSum _).mp x.property⟩
    left_inv := by intro x; ext v; simp
    right_inv := by intro x; ext v; simp
    map_add' := by intro x y; rfl
    map_smul' := by intro r x; rfl }

@[simp] lemma zeroSumEquiv_apply {α β : Type} [Fintype α] [Fintype β]
    (e : α ≃ β) (x : zeroSum β) (v : α) :
    (zeroSumEquiv e x).val v = x.val (e v) := rfl

abbrev T {W : Type} (s : Finset W) := zeroSum s
def bary {W : Type} (s : Finset W) (x : T s) (v : s) : Real :=
  (1 / (s.card : Real)) + x.val v

variable {ι : Type} {V : ι → Type}
lemma bary_reindex (i : ι) (s : Finset (V i)) (x : T (tagFace i s)) (v : s) :
    bary s (zeroSumEquiv (Finset.equivMap (tag i) s) x) v =
      bary (tagFace i s) x ((Finset.equivMap (tag i) s) v) := by
  simp only [bary, tagFace, Finset.card_map]
  rfl

-- This is a homeomorphism of CLOSED simplices; zero coordinates are allowed.
def simplexReindex (i : ι) (s : Finset (V i)) :
    simplex s ≃ₜ simplex (tagFace i s) := by
  let e := Finset.equivMap (tag i) s
  refine ⟨{
    toFun := fun a => ⟨fun v => a.val (e.symm v),
      (fun v => a.property.1 _), (e.symm.sum_comp a.val).trans a.property.2⟩
    invFun := fun a => ⟨fun v => a.val (e v),
      (fun v => a.property.1 _), (e.sum_comp a.val).trans a.property.2⟩
    left_inv := ?_
    right_inv := ?_ }, ?_, ?_⟩
  · intro a; apply Subtype.ext; funext v
    change a.val (e.symm (e v)) = a.val v
    rw [e.symm_apply_apply]
  · intro a; apply Subtype.ext; funext v
    change a.val (e (e.symm v)) = a.val v
    rw [e.apply_symm_apply]
  · exact (continuous_pi fun v => (continuous_apply (e.symm v)).comp
      (continuous_subtype_val : Continuous (Subtype.val : simplex s → (s → Real)))).subtype_mk _
  · exact (continuous_pi fun v => (continuous_apply (e v)).comp
      (continuous_subtype_val : Continuous (Subtype.val : simplex (tagFace i s) → (tagFace i s → Real)))).subtype_mk _

lemma extend_reindex (i : ι) (s : Finset (V i)) (a : simplex s) :
    extend (tagFace i s) (simplexReindex i s a).val = joinFun i (extend s a.val) := by
  funext v
  by_cases hv : v ∈ tagFace i s
  · obtain ⟨w, hw, rfl⟩ := Finset.mem_map.mp hv
    change extend (tagFace i s) (simplexReindex i s a).val ⟨i,w⟩ =
      joinFun i (extend s a.val) ⟨i,w⟩
    change (⟨i,w⟩ : Sigma V) ∈ tagFace i s at hv
    rw [joinFun_tag]
    simp only [extend, dite_eq_left hv, dite_eq_left hw]
    change a.val ((Finset.equivMap (tag i) s).symm ⟨⟨i,w⟩,hv⟩) = a.val ⟨w,hw⟩
    exact congrArg a.val ((Finset.equivMap (tag i) s).symm_apply_eq.mpr rfl)
  · rw [extend, dite_eq_right hv]
    rcases v with ⟨j,v⟩
    by_cases h : j = i
    · subst j
      simp only [joinFun_tag]
      symm
      apply dite_eq_right
      simpa [tagFace, tag] using hv
    · exact (joinFun_other i _ ⟨j,v⟩ h).symm

-- Inclusion of an open submanifold has injective differential.
lemma inclusion_mfderiv_injective {n : Nat} {M : Type} [TopologicalSpace M]
    [ChartedSpace (Fin n → Real) M]
    (O : TopologicalSpace.Opens M) (x : O) :
    Function.Injective (mfderiv (modelWithCornersSelf Real (Fin n → Real))
      (modelWithCornersSelf Real (Fin n → Real)) (Subtype.val : O → M) x) := by
  let I := modelWithCornersSelf Real (Fin n → Real)
  let e := O.openPartialHomeomorphSubtypeCoe ⟨x⟩
  have hleft : ContMDiffOn I I ((⊤ : ENat) : WithTop ENat) e Set.univ :=
    (contMDiff_subtype_val (I := I) (U := O)).contMDiffOn
  have hright : ContMDiffOn I I ((⊤ : ENat) : WithTop ENat) e.symm O := by
    intro z hz
    apply (ContMDiffWithinAt.subtypeVal_comp_iff O e.symm O z).mp
    have heq : (Subtype.val ∘ e.symm) =ᶠ[𝓝 z] id := by
      filter_upwards [O.isOpen.mem_nhds hz] with y hy
      exact e.right_inv (by simpa [e] using hy)
    exact (contMDiffAt_id.congr_of_eventuallyEq heq).contMDiffWithinAt
  have he : e.MDifferentiable I I :=
    ⟨by simpa [e] using hleft.mdifferentiableOn (by simp),
      by simpa [e] using hright.mdifferentiableOn (by simp)⟩
  exact he.mfderiv_injective (by simp [e])

lemma compose_open_inclusion {n : Nat} {M : Type} [TopologicalSpace M]
    [ChartedSpace (Fin n → Real) M]
    {E : Type} [NormedAddCommGroup E] [NormedSpace Real E]
    (O : TopologicalSpace.Opens M) (F : E → O) (U : Set E) (x : E)
    (hU : IsOpen U) (hx : x ∈ U)
    (hF : ContMDiffOn (modelWithCornersSelf Real E)
      (modelWithCornersSelf Real (Fin n → Real)) ((⊤ : ENat) : WithTop ENat) F U)
    (hinj : Function.Injective (mfderiv (modelWithCornersSelf Real E)
      (modelWithCornersSelf Real (Fin n → Real)) F x)) :
    ContMDiffOn (modelWithCornersSelf Real E)
      (modelWithCornersSelf Real (Fin n → Real)) ((⊤ : ENat) : WithTop ENat)
      (Subtype.val ∘ F) U ∧
    Function.Injective (mfderiv (modelWithCornersSelf Real E)
      (modelWithCornersSelf Real (Fin n → Real)) (Subtype.val ∘ F) x) := by
  have hc := contMDiff_subtype_val (I := modelWithCornersSelf Real (Fin n → Real))
    (U := O) (n := ((⊤ : ENat) : WithTop ENat))
  refine ⟨hc.comp_contMDiffOn hF, ?_⟩
  rw [mfderiv_comp x (hc _ |>.mdifferentiableAt (by simp))
    ((hF.contMDiffAt (hU.mem_nhds hx)).mdifferentiableAt (by simp))]
  exact (inclusion_mfderiv_injective O (F x)).comp hinj
end WhiteheadAssembly
