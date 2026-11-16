import SpineExpansion
namespace Planar

noncomputable def wedgeIncl {k : ℕ} (i : Fin k) : C(AddCircle (1 : ℝ), W k) :=
  ⟨fun t => Quot.mk _ (.inr (i,t)), continuous_quot_mk.comp
    (continuous_inr.comp (continuous_const.prodMk continuous_id))⟩

 theorem wedgeIncl_zero {k : ℕ} (i : Fin k) : wedgeIncl i 0 = wedgePoint k := by
  exact Quot.sound (Or.inr ⟨rfl, trivial⟩)

 theorem wedgeIncl_one {k : ℕ} (i : Fin k) : wedgeIncl i ((1 : ℝ) : AddCircle (1 : ℝ)) = wedgePoint k := by
  rw [AddCircle.coe_period]
  exact wedgeIncl_zero i

 theorem upperParameter_tree {k : ℕ} {c : Fin k → ℝ} {ε a b : ℝ}
    (hs : Separated c ε) (hb : Bounds c ε a b) (i : Fin k) (z : CSpine c ε a b)
    (hz : z ∈ upperSpinePiece c ε a b i) (ht : z ∈ CTree c ε a b) :
    upperSpineParameter c ε a b i z = 0 ∨ upperSpineParameter c ε a b i z = 1 := by
  have hm : z ∈ Set.range (upperSpinePoint hs hb i) := by
    rw [upperSpinePoint_range hs hb i]; exact hz
  obtain ⟨u,rfl⟩ := hm
  rw [upperSpineParameter_point hs hb i u]
  have he := upperSpinePiece_inter_tree hs i _ hz ht
  change c i + ε - 2 * ε * u.val = c i - ε ∨
    c i + ε - 2 * ε * u.val = c i + ε at he
  rcases he with he | he
  · right; apply Subtype.ext; change u.val = 1; nlinarith [hs.1]
  · left; apply Subtype.ext; change u.val = 0; nlinarith [hs.1]

noncomputable def upperWedgeMap {k : ℕ} (c : Fin k → ℝ) (ε a b : ℝ) (i : Fin k) :
    C(CSpine c ε a b, W k) :=
  (wedgeIncl i).comp ⟨fun z => ((upperSpineParameter c ε a b i z).val : AddCircle (1 : ℝ)),
    (AddCircle.continuous_mk' (1 : ℝ)).comp
      (continuous_subtype_val.comp (upperSpineParameter c ε a b i).continuous)⟩

noncomputable def spineWedgeFun {k : ℕ} {c : Fin k → ℝ} {ε a b : ℝ}
    (hs : Separated c ε) (z : CSpine c ε a b) : W k := by
  classical
  exact if ht : z ∈ CTree c ε a b then wedgePoint k
    else upperWedgeMap c ε a b
      (Classical.choose ((spine_closed_cover c ε a b hs z).resolve_left ht)) z

 theorem spineWedgeFun_tree {k : ℕ} {c : Fin k → ℝ} {ε a b : ℝ}
    (hs : Separated c ε) (z : CSpine c ε a b) (ht : z ∈ CTree c ε a b) :
    spineWedgeFun hs z = wedgePoint k := by simp [spineWedgeFun, ht]

 theorem spineWedgeFun_upper {k : ℕ} {c : Fin k → ℝ} {ε a b : ℝ}
    (hs : Separated c ε) (hb : Bounds c ε a b) (z : CSpine c ε a b)
    (i : Fin k) (hz : z ∈ upperSpinePiece c ε a b i) :
    spineWedgeFun hs z = upperWedgeMap c ε a b i z := by
  classical
  by_cases ht : z ∈ CTree c ε a b
  · rw [spineWedgeFun_tree hs z ht]
    change wedgePoint k = wedgeIncl i ((upperSpineParameter c ε a b i z).val : AddCircle (1 : ℝ))
    rcases upperParameter_tree hs hb i z hz ht with he | he
    · rw [he]; exact (wedgeIncl_zero i).symm
    · rw [he]; exact (wedgeIncl_one i).symm
  · simp only [spineWedgeFun, ht, ↓reduceDIte]
    let h := (spine_closed_cover c ε a b hs z).resolve_left ht
    have hj := Classical.choose_spec h
    have he : Classical.choose h = i := by
      by_contra hne
      exact Set.disjoint_left.mp (upperSpinePiece_disjoint hs hne) hj hz
    change upperWedgeMap c ε a b (Classical.choose h) z = _
    rw [he]

 theorem continuous_spineWedgeFun {k : ℕ} {c : Fin k → ℝ} {ε a b : ℝ}
    (hs : Separated c ε) (hb : Bounds c ε a b) : Continuous (spineWedgeFun (a := a) (b := b) hs) := by
  let pieces : Option (Fin k) → Set (CSpine c ε a b) := fun i =>
    match i with | none => CTree c ε a b | some i => upperSpinePiece c ε a b i
  apply finiteClosedPasting pieces _
  · ext z
    simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
    rcases spine_closed_cover c ε a b hs z with ht | ⟨i,hi⟩
    · exact ⟨none,ht⟩
    · exact ⟨some i,hi⟩
  · intro i
    cases i with
    | none => exact (complexLowerTreeFacts c ε a b hb.1).1
    | some i => exact upperSpinePiece_closed c ε a b i
  · intro i
    cases i with
    | none =>
      apply continuous_const.continuousOn.congr
      intro z hz
      exact spineWedgeFun_tree hs z hz
    | some i =>
      apply (upperWedgeMap c ε a b i).continuous.continuousOn.congr
      intro z hz
      exact spineWedgeFun_upper hs hb z i hz

noncomputable def spineQuotToWedge {k : ℕ} {c : Fin k → ℝ} {ε a b : ℝ}
    (hs : Separated c ε) (hb : Bounds c ε a b) : C(SpineQuot c ε a b, W k) := by
  let hr : ∀ z w : CSpine c ε a b, spineRel z w → spineWedgeFun hs z = spineWedgeFun hs w := by
    intro z w h
    rcases h with h | ⟨hz,hw⟩
    · exact congrArg _ h
    · rw [spineWedgeFun_tree hs z hz, spineWedgeFun_tree hs w hw]
  exact ⟨Quot.lift (spineWedgeFun hs) hr,
    continuous_quot_lift hr (continuous_spineWedgeFun hs hb)⟩

 theorem spineQuotToWedge_tree {k : ℕ} {c : Fin k → ℝ} {ε a b : ℝ}
    (hs : Separated c ε) (hb : Bounds c ε a b) (z : CSpine c ε a b)
    (hz : z ∈ CTree c ε a b) : spineQuotToWedge hs hb (collapse z) = wedgePoint k :=
  spineWedgeFun_tree hs z hz

 theorem spineQuotToWedge_upper {k : ℕ} {c : Fin k → ℝ} {ε a b : ℝ}
    (hs : Separated c ε) (hb : Bounds c ε a b) (i : Fin k) (u : unitInterval) :
    spineQuotToWedge hs hb (collapse (upperSpinePoint hs hb i u)) =
      wedgeIncl i (u.val : AddCircle (1 : ℝ)) := by
  change spineWedgeFun hs (upperSpinePoint hs hb i u) = _
  rw [spineWedgeFun_upper hs hb _ i
    ((upperSpinePoint_range hs hb i) ▸ Set.mem_range_self u)]
  change wedgeIncl i ((upperSpineParameter c ε a b i (upperSpinePoint hs hb i u)).val : AddCircle (1 : ℝ)) = _
  rw [upperSpineParameter_point hs hb i u]

/- The exact AddCircle quotient is used here, rather than a replacement
   circle type. The maps descend to the literal Planar.W of the obligation. -/
noncomputable def upperQuotLine {k : ℕ} {c : Fin k → ℝ} {ε a b : ℝ}
    (hs : Separated c ε) (hb : Bounds c ε a b) (i : Fin k) :
    C(ℝ, SpineQuot c ε a b) :=
  ⟨fun t => collapse (upperSpinePoint hs hb i (Set.projIcc 0 1 zero_le_one t)),
    continuous_quot_mk.comp ((continuous_upperSpinePoint hs hb i).comp
      (by fun_prop))⟩

 theorem upperQuotLine_zero_one {k : ℕ} {c : Fin k → ℝ} {ε a b : ℝ}
    (hs : Separated c ε) (hb : Bounds c ε a b) (i : Fin k) :
    upperQuotLine hs hb i 0 = upperQuotLine hs hb i 1 := by
  change collapse (upperSpinePoint hs hb i (Set.projIcc 0 1 zero_le_one 0)) =
    collapse (upperSpinePoint hs hb i (Set.projIcc 0 1 zero_le_one 1))
  have h0 : Set.projIcc (0 : ℝ) 1 zero_le_one 0 = (0 : unitInterval) := by ext; simp
  have h1 : Set.projIcc (0 : ℝ) 1 zero_le_one 1 = (1 : unitInterval) := by ext; simp
  rw [h0,h1,upperSpinePoint_zero,upperSpinePoint_one]
  exact Quot.sound (Or.inr ⟨lowerSpinePoint_mem_tree _ _ _ _ hb.1 _,
    lowerSpinePoint_mem_tree _ _ _ _ hb.1 _⟩)

noncomputable def upperQuotCircle {k : ℕ} {c : Fin k → ℝ} {ε a b : ℝ}
    (hs : Separated c ε) (hb : Bounds c ε a b) (i : Fin k) :
    C(AddCircle (1 : ℝ), SpineQuot c ε a b) :=
  ⟨AddCircle.liftIco (1 : ℝ) 0 (upperQuotLine hs hb i),
    AddCircle.liftIco_zero_continuous (upperQuotLine_zero_one hs hb i)
      (upperQuotLine hs hb i).continuous.continuousOn⟩

 theorem upperQuotCircle_coe_lt {k : ℕ} {c : Fin k → ℝ} {ε a b : ℝ}
    (hs : Separated c ε) (hb : Bounds c ε a b) (i : Fin k)
    (u : unitInterval) (hu : u.val < 1) :
    upperQuotCircle hs hb i (u.val : AddCircle (1 : ℝ)) = collapse (upperSpinePoint hs hb i u) := by
  change AddCircle.liftIco (1 : ℝ) 0 (upperQuotLine hs hb i) (u.val : AddCircle (1 : ℝ)) = _
  rw [AddCircle.liftIco_zero_coe_apply ⟨u.property.1, hu⟩]
  change collapse (upperSpinePoint hs hb i (Set.projIcc 0 1 zero_le_one u.val)) = _
  rw [Set.projIcc_val]

 theorem upperQuotCircle_apply {k : ℕ} {c : Fin k → ℝ} {ε a b : ℝ}
    (hs : Separated c ε) (hb : Bounds c ε a b) (i : Fin k) (u : unitInterval) :
    upperQuotCircle hs hb i (u.val : AddCircle (1 : ℝ)) = collapse (upperSpinePoint hs hb i u) := by
  by_cases hu : u.val < 1
  · exact upperQuotCircle_coe_lt hs hb i u hu
  · have he : u = 1 := by apply Subtype.ext; exact le_antisymm u.property.2 (le_of_not_gt hu)
    subst u
    change upperQuotCircle hs hb i ((1 : ℝ) : AddCircle (1 : ℝ)) = _
    rw [AddCircle.coe_period]
    have h0 := upperQuotCircle_coe_lt hs hb i 0 (by norm_num)
    change upperQuotCircle hs hb i 0 = _ at h0
    rw [h0,upperSpinePoint_zero,upperSpinePoint_one]
    exact Quot.sound (Or.inr ⟨lowerSpinePoint_mem_tree _ _ _ _ hb.1 _,
      lowerSpinePoint_mem_tree _ _ _ _ hb.1 _⟩)

noncomputable def wedgeToSpineQuot {k : ℕ} {c : Fin k → ℝ} {ε a b : ℝ}
    (hs : Separated c ε) (hb : Bounds c ε a b) : C(W k, SpineQuot c ε a b) := by
  let root := lowerSpinePoint c ε a b hb.1 a
  let F : A k → SpineQuot c ε a b :=
    Sum.elim (fun _ => collapse root) (fun it => upperQuotCircle hs hb it.1 it.2)
  have hF : Continuous F := continuous_sum_dom.mpr ⟨continuous_const,
    continuous_prod_of_discrete_left.mpr (fun i => (upperQuotCircle hs hb i).continuous)⟩
  have hbase : ∀ x, isBase x → F x = collapse root := by
    intro x hx
    cases x with
    | inl u => rfl
    | inr it =>
      change it.2 = 0 at hx
      change upperQuotCircle hs hb it.1 it.2 = _
      rw [hx]
      have h0 := upperQuotCircle_apply hs hb it.1 0
      change upperQuotCircle hs hb it.1 0 = _ at h0
      rw [h0, upperSpinePoint_zero]
      exact Quot.sound (Or.inr ⟨lowerSpinePoint_mem_tree _ _ _ _ hb.1 _,
        lowerSpinePoint_mem_tree _ _ _ _ hb.1 _⟩)
  let hr : ∀ x y, wedgeRel x y → F x = F y := by
    intro x y h
    rcases h with he | ⟨hx,hy⟩
    · exact congrArg F he
    · exact (hbase x hx).trans (hbase y hy).symm
  exact ⟨Quot.lift F hr, continuous_quot_lift hr hF⟩

 theorem wedgeToSpineQuot_base {k : ℕ} {c : Fin k → ℝ} {ε a b : ℝ}
    (hs : Separated c ε) (hb : Bounds c ε a b) :
    wedgeToSpineQuot hs hb (wedgePoint k) =
      collapse (lowerSpinePoint c ε a b hb.1 a) := rfl

 theorem wedgeToSpineQuot_incl {k : ℕ} {c : Fin k → ℝ} {ε a b : ℝ}
    (hs : Separated c ε) (hb : Bounds c ε a b) (i : Fin k) (u : unitInterval) :
    wedgeToSpineQuot hs hb (wedgeIncl i (u.val : AddCircle (1 : ℝ))) =
      collapse (upperSpinePoint hs hb i u) := upperQuotCircle_apply hs hb i u

noncomputable def spineQuotWedgeHomeomorph {k : ℕ} {c : Fin k → ℝ} {ε a b : ℝ}
    (hs : Separated c ε) (hb : Bounds c ε a b) : SpineQuot c ε a b ≃ₜ W k where
  toFun := spineQuotToWedge hs hb
  invFun := wedgeToSpineQuot hs hb
  continuous_toFun := (spineQuotToWedge hs hb).continuous
  continuous_invFun := (wedgeToSpineQuot hs hb).continuous
  left_inv := by
    intro z
    induction z using Quot.ind with | _ z =>
      rcases spine_closed_cover c ε a b hs z with ht | ⟨i,hi⟩
      · change wedgeToSpineQuot hs hb (spineQuotToWedge hs hb (collapse z)) = collapse z
        rw [spineQuotToWedge_tree hs hb z ht, wedgeToSpineQuot_base]
        exact Quot.sound (Or.inr ⟨lowerSpinePoint_mem_tree _ _ _ _ hb.1 _, ht⟩)
      · have hm : z ∈ Set.range (upperSpinePoint hs hb i) := by
          rw [upperSpinePoint_range hs hb i]; exact hi
        obtain ⟨u,rfl⟩ := hm
        change wedgeToSpineQuot hs hb (spineQuotToWedge hs hb (collapse _)) = collapse _
        rw [spineQuotToWedge_upper, wedgeToSpineQuot_incl]
  right_inv := by
    intro w
    induction w using Quot.ind with | _ x =>
      cases x with
      | inl u =>
        change spineQuotToWedge hs hb (wedgeToSpineQuot hs hb (wedgePoint k)) = wedgePoint k
        rw [wedgeToSpineQuot_base]
        exact spineQuotToWedge_tree hs hb _ (lowerSpinePoint_mem_tree _ _ _ _ hb.1 _)
      | inr it =>
        obtain ⟨u,hu⟩ := (AddCircle.equivIco (1 : ℝ) 0).symm.surjective it.2
        let v : unitInterval := ⟨u.val, u.property.1, by simpa using u.property.2.le⟩
        have hv : (v.val : AddCircle (1 : ℝ)) = it.2 := hu
        change spineQuotToWedge hs hb (wedgeToSpineQuot hs hb (wedgeIncl it.1 it.2)) = wedgeIncl it.1 it.2
        rw [← hv, wedgeToSpineQuot_incl, spineQuotToWedge_upper]

#print axioms spineQuotWedgeHomeomorph
end Planar
