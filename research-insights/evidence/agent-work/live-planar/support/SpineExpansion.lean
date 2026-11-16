import SpineGeometry

/- Alphabeta 3.1 and 4.1. Explicit inverse and homotopies for the actual
   lower-tree quotient. This replaces the source's CW-pair argument. -/
namespace Planar

noncomputable def spineTreeExpansion {k : ℕ} {c : Fin k → ℝ} {ε a b : ℝ}
    (hb : Bounds c ε a b) : C(unitInterval × CSpine c ε a b, CSpine c ε a b) where
  toFun p := lowerSpinePoint c ε a b hb.1 ((1 - p.1.val) * p.2.val.re + p.1.val * a)
  continuous_toFun := (continuous_lowerSpinePoint c ε a b hb.1).comp (by fun_prop)

noncomputable def spineUpperExpansion {k : ℕ} {c : Fin k → ℝ} {ε a b : ℝ}
    (hs : Separated c ε) (hb : Bounds c ε a b) (i : Fin k) :
    C(unitInterval × CSpine c ε a b, CSpine c ε a b) :=
  (expandEdge ⟨_, continuous_lowerSpinePoint c ε a b hb.1⟩ a (c i + ε) (c i - ε)
    (upperSpinePath hs hb i)).comp
      ⟨fun p => (p.1, upperSpineParameter c ε a b i p.2),
        continuous_fst.prodMk ((upperSpineParameter c ε a b i).continuous.comp continuous_snd)⟩

 theorem expansion_compatible {k : ℕ} {c : Fin k → ℝ} {ε a b : ℝ}
    (hs : Separated c ε) (hb : Bounds c ε a b) (i : Fin k)
    (s : unitInterval) (z : CSpine c ε a b)
    (hz : z ∈ upperSpinePiece c ε a b i) (ht : z ∈ CTree c ε a b) :
    spineUpperExpansion hs hb i (s, z) = spineTreeExpansion hb (s, z) := by
  obtain ⟨u, hu⟩ : ∃ u, upperSpinePoint hs hb i u = z :=
    by
      have hm : z ∈ Set.range (upperSpinePoint hs hb i) := by
        rw [upperSpinePoint_range hs hb i]
        exact hz
      exact hm
  subst z
  have hcases := upperSpinePiece_inter_tree hs i (upperSpinePoint hs hb i u) hz ht
  change c i + ε - 2 * ε * u.val = c i - ε ∨
    c i + ε - 2 * ε * u.val = c i + ε at hcases
  change expandEdge _ a (c i + ε) (c i - ε) _
    (s, upperSpineParameter c ε a b i (upperSpinePoint hs hb i u)) = _
  rw [upperSpineParameter_point hs hb i u]
  rcases hcases with h | h
  · have hu : u = 1 := by
      apply Subtype.ext
      change u.val = 1
      nlinarith [hs.1]
    subst u
    rw [expandEdge_right]
    change lowerSpinePoint c ε a b hb.1 ((1 - s.val) * (c i - ε) + s.val * a) =
      lowerSpinePoint c ε a b hb.1 ((1 - s.val) * (c i + ε - 2 * ε * (1 : ℝ)) + s.val * a)
    congr 1
    ring
  · have hu : u = 0 := by
      apply Subtype.ext
      change u.val = 0
      nlinarith [hs.1]
    subst u
    rw [expandEdge_left]
    change lowerSpinePoint c ε a b hb.1 ((1 - s.val) * (c i + ε) + s.val * a) =
      lowerSpinePoint c ε a b hb.1 ((1 - s.val) * (c i + ε - 2 * ε * (0 : ℝ)) + s.val * a)
    congr 1
    ring

noncomputable def spineExpansionFun {k : ℕ} {c : Fin k → ℝ} {ε a b : ℝ}
    (hs : Separated c ε) (hb : Bounds c ε a b)
    (p : unitInterval × CSpine c ε a b) : CSpine c ε a b := by
  classical
  exact if ht : p.2 ∈ CTree c ε a b then spineTreeExpansion hb p
    else spineUpperExpansion hs hb
      (Classical.choose ((spine_closed_cover c ε a b hs p.2).resolve_left ht)) p

 theorem spineExpansionFun_tree {k : ℕ} {c : Fin k → ℝ} {ε a b : ℝ}
    (hs : Separated c ε) (hb : Bounds c ε a b) (s : unitInterval)
    (z : CSpine c ε a b) (ht : z ∈ CTree c ε a b) :
    spineExpansionFun hs hb (s, z) = spineTreeExpansion hb (s, z) := by
  simp [spineExpansionFun, ht]

 theorem spineExpansionFun_upper {k : ℕ} {c : Fin k → ℝ} {ε a b : ℝ}
    (hs : Separated c ε) (hb : Bounds c ε a b) (s : unitInterval)
    (z : CSpine c ε a b) (i : Fin k) (hz : z ∈ upperSpinePiece c ε a b i) :
    spineExpansionFun hs hb (s, z) = spineUpperExpansion hs hb i (s, z) := by
  classical
  by_cases ht : z ∈ CTree c ε a b
  · rw [spineExpansionFun_tree hs hb s z ht]
    exact (expansion_compatible hs hb i s z hz ht).symm
  · simp only [spineExpansionFun, ht, ↓reduceDIte]
    let h := (spine_closed_cover c ε a b hs z).resolve_left ht
    have hj := Classical.choose_spec h
    have he : Classical.choose h = i := by
      by_contra hne
      exact Set.disjoint_left.mp (upperSpinePiece_disjoint hs hne) hj hz
    change spineUpperExpansion hs hb (Classical.choose h) (s, z) = _
    rw [he]

 theorem continuous_spineExpansionFun {k : ℕ} {c : Fin k → ℝ} {ε a b : ℝ}
    (hs : Separated c ε) (hb : Bounds c ε a b) : Continuous (spineExpansionFun hs hb) := by
  let pieces : Option (Fin k) → Set (unitInterval × CSpine c ε a b) := fun i =>
    match i with
    | none => {p | p.2 ∈ CTree c ε a b}
    | some i => {p | p.2 ∈ upperSpinePiece c ε a b i}
  apply finiteClosedPasting pieces _
  · ext p
    simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
    rcases spine_closed_cover c ε a b hs p.2 with ht | ⟨i, hi⟩
    · exact ⟨none, ht⟩
    · exact ⟨some i, hi⟩
  · intro i
    cases i with
    | none => exact (complexLowerTreeFacts c ε a b hb.1).1.preimage continuous_snd
    | some i => exact (upperSpinePiece_closed c ε a b i).preimage continuous_snd
  · intro i
    cases i with
    | none =>
      apply (spineTreeExpansion hb).continuous.continuousOn.congr
      intro p hp
      exact spineExpansionFun_tree hs hb p.1 p.2 hp
    | some i =>
      apply (spineUpperExpansion hs hb i).continuous.continuousOn.congr
      intro p hp
      exact spineExpansionFun_upper hs hb p.1 p.2 i hp

 theorem spineExpansionFun_zero {k : ℕ} {c : Fin k → ℝ} {ε a b : ℝ}
    (hs : Separated c ε) (hb : Bounds c ε a b) (z : CSpine c ε a b) :
    spineExpansionFun hs hb (0, z) = z := by
  rcases spine_closed_cover c ε a b hs z with ht | ⟨i, hi⟩
  · rw [spineExpansionFun_tree hs hb 0 z ht]
    change lowerSpinePoint c ε a b hb.1 ((1 - (0 : ℝ)) * z.val.re + (0 : ℝ) * a) = z
    simpa using lowerSpinePoint_retract c ε a b hb.1 z ht
  · rw [spineExpansionFun_upper hs hb 0 z i hi]
    change expandEdge _ a (c i + ε) (c i - ε) _
      (0, upperSpineParameter c ε a b i z) = z
    rw [expandEdge_zero]
    exact upperSpinePoint_parameter hs hb i z hi

 theorem spineExpansionFun_preserves_tree {k : ℕ} {c : Fin k → ℝ} {ε a b : ℝ}
    (hs : Separated c ε) (hb : Bounds c ε a b) (s : unitInterval)
    (z : CSpine c ε a b) (ht : z ∈ CTree c ε a b) :
    spineExpansionFun hs hb (s, z) ∈ CTree c ε a b := by
  rw [spineExpansionFun_tree hs hb s z ht]
  exact lowerSpinePoint_mem_tree c ε a b hb.1 _

 theorem spineExpansionFun_one_tree {k : ℕ} {c : Fin k → ℝ} {ε a b : ℝ}
    (hs : Separated c ε) (hb : Bounds c ε a b)
    (z : CSpine c ε a b) (ht : z ∈ CTree c ε a b) :
    spineExpansionFun hs hb (1, z) = lowerSpinePoint c ε a b hb.1 a := by
  rw [spineExpansionFun_tree hs hb 1 z ht]
  change lowerSpinePoint c ε a b hb.1 ((1 - (1 : ℝ)) * z.val.re + (1 : ℝ) * a) = _
  simp

noncomputable def spineCollapseEquiv {k : ℕ} {c : Fin k → ℝ} {ε a b : ℝ}
    (hs : Separated c ε) (hb : Bounds c ε a b) :
    ContinuousMap.HomotopyEquiv (CSpine c ε a b) (SpineQuot c ε a b) := by
  let f : C(CSpine c ε a b, CSpine c ε a b) :=
    ⟨fun z => spineExpansionFun hs hb (1, z),
      (continuous_spineExpansionFun hs hb).comp (continuous_const.prodMk continuous_id)⟩
  let H : (ContinuousMap.id (CSpine c ε a b)).Homotopy f :=
    { toFun := spineExpansionFun hs hb
      continuous_toFun := continuous_spineExpansionFun hs hb
      map_zero_left := spineExpansionFun_zero hs hb
      map_one_left := fun _ => rfl }
  apply quotientEquivOfHomotopy spineRel f H
  · intro x y hxy
    rcases hxy with he | ⟨hx, hy⟩
    · exact congrArg f he
    · exact (spineExpansionFun_one_tree hs hb x hx).trans
        (spineExpansionFun_one_tree hs hb y hy).symm
  · intro s x y hxy
    apply Quot.sound
    rcases hxy with he | ⟨hx, hy⟩
    · exact Or.inl (congrArg (fun z => H (s, z)) he)
    · exact Or.inr ⟨spineExpansionFun_preserves_tree hs hb s x hx,
        spineExpansionFun_preserves_tree hs hb s y hy⟩

@[simp] theorem spineCollapseEquiv_apply {k : ℕ} {c : Fin k → ℝ} {ε a b : ℝ}
    (hs : Separated c ε) (hb : Bounds c ε a b) (z : CSpine c ε a b) :
    spineCollapseEquiv hs hb z = collapse z := rfl

#print axioms spineCollapseEquiv
end Planar
