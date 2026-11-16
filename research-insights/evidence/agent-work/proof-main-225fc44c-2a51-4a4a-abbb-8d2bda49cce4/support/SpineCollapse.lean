import SpineMeridians
namespace Planar

noncomputable def collapseToWedge {k : ℕ} {c : Fin k → ℝ} {ε a b : ℝ}
    (hs : Separated c ε) (hb : Bounds c ε a b) : C(CSpine c ε a b, W k) :=
  ((spineCollapseEquiv hs hb).trans (spineQuotWedgeHomeomorph hs hb).toHomotopyEquiv).toFun

 theorem collapseToWedge_tree {k : ℕ} {c : Fin k → ℝ} {ε a b : ℝ}
    (hs : Separated c ε) (hb : Bounds c ε a b) (z : CSpine c ε a b)
    (hz : z ∈ CTree c ε a b) : collapseToWedge hs hb z = wedgePoint k :=
  spineQuotToWedge_tree hs hb z hz

 theorem collapseToWedge_upper {k : ℕ} {c : Fin k → ℝ} {ε a b : ℝ}
    (hs : Separated c ε) (hb : Bounds c ε a b) (i : Fin k) (u : unitInterval) :
    collapseToWedge hs hb (upperSpinePoint hs hb i u) = wedgeIncl i (u.val : AddCircle (1 : ℝ)) :=
  spineQuotToWedge_upper hs hb i u

 theorem spineRoundPath_mapped {k : ℕ} {c : Fin k → ℝ} {ε a b : ℝ}
    (hs : Separated c ε) (hb : Bounds c ε a b) (i : Fin k)
    (hbase : collapseToWedge hs hb (lowerSpinePoint c ε a b hb.1 (c i + ε)) = wedgePoint k) :
    ((spineRoundPath hs hb i).map (collapseToWedge hs hb).continuous).Homotopic
      ((standardLoop i).cast hbase hbase) := by
  let p := (standardLoop i).cast hbase hbase
  have he : (spineRoundPath hs hb i).map (collapseToWedge hs hb).continuous =
      p.reparam roundUpperPhase roundUpperPhase.continuous roundUpperPhase_zero roundUpperPhase_one := by
    apply Path.ext
    funext t
    change collapseToWedge hs hb (spineRoundPoint hs hb i t) = standardLoop i (roundUpperPhase t)
    by_cases ht : t.val ≤ 1/2
    · rw [spineRoundPoint_upper hs hb i t ht, collapseToWedge_upper]
      rfl
    · rw [collapseToWedge_tree hs hb _ (spineRoundPoint_lower hs hb i t (le_of_not_ge ht))]
      have hp : roundUpperPhase t = 1 := by
        apply Subtype.ext
        change (1 - Real.cos (2 * Real.pi * min t.val (1/2))) / 2 = 1
        rw [min_eq_right (le_of_not_ge ht), show 2 * Real.pi * (1/2) = Real.pi by ring]
        simp
      rw [hp]
      exact (standardLoop i).target.symm
  rw [he]
  exact ⟨(Path.Homotopy.reparam p roundUpperPhase roundUpperPhase.continuous
    roundUpperPhase_zero roundUpperPhase_one).symm⟩

noncomputable def spineStem {k : ℕ} {c : Fin k → ℝ} {ε a b : ℝ}
    (hb : Bounds c ε a b) (i : Fin k) :
    Path (lowerSpinePoint c ε a b hb.1 a) (lowerSpinePoint c ε a b hb.1 (c i + ε)) where
  toFun t := lowerSpinePoint c ε a b hb.1 ((1 - t.val) * a + t.val * (c i + ε))
  continuous_toFun := (continuous_lowerSpinePoint c ε a b hb.1).comp (by fun_prop)
  source' := by simp
  target' := by simp

 theorem spineStem_mem_tree {k : ℕ} {c : Fin k → ℝ} {ε a b : ℝ}
    (hb : Bounds c ε a b) (i : Fin k) (t : unitInterval) :
    spineStem hb i t ∈ CTree c ε a b := lowerSpinePoint_mem_tree _ _ _ _ hb.1 _

 theorem spineMeridian_whiskered {k : ℕ} {c : Fin k → ℝ} {ε a b : ℝ}
    (hs : Separated c ε) (hb : Bounds c ε a b) (i : Fin k)
    (hbase : collapseToWedge hs hb (lowerSpinePoint c ε a b hb.1 a) = wedgePoint k) :
    ((((spineStem hb i).trans (spineRoundPath hs hb i)).trans (spineStem hb i).symm).map
      (collapseToWedge hs hb).continuous).Homotopic ((standardLoop i).cast hbase hbase) := by
  let f := collapseToWedge hs hb
  let α := spineStem hb i
  let γ := spineRoundPath hs hb i
  have hi : f (lowerSpinePoint c ε a b hb.1 (c i + ε)) = wedgePoint k :=
    collapseToWedge_tree hs hb _ (lowerSpinePoint_mem_tree _ _ _ _ hb.1 _)
  have hα : α.map f.continuous = (Path.refl (wedgePoint k)).cast hbase hi := by
    apply Path.ext
    funext t
    exact collapseToWedge_tree hs hb _ (spineStem_mem_tree hb i t)
  have hα' : α.symm.map f.continuous = (Path.refl (wedgePoint k)).cast hi hbase := by
    apply Path.ext
    funext t
    exact collapseToWedge_tree hs hb _ (spineStem_mem_tree hb i (unitInterval.symm t))
  have hγ : (γ.map f.continuous).Homotopic ((standardLoop i).cast hi hi) :=
    spineRoundPath_mapped hs hb i hi
  have h := ((Path.Homotopic.refl (α.map f.continuous)).hcomp hγ).hcomp
    (Path.Homotopic.refl (α.symm.map f.continuous))
  rw [hα,hα'] at h
  have hc := ((Path.Homotopic.trans_refl ((Path.refl (wedgePoint k)).trans (standardLoop i))).trans
    (Path.Homotopic.refl_trans (standardLoop i))).pathCast hbase hbase
  change (((α.trans γ).trans α.symm).map f.continuous).Homotopic _
  rw [Path.map_trans, Path.map_trans, hα, hα']
  exact h.trans hc

/- Alphabeta 3.1, 4.1, 5.1. All bounds remain arbitrary, and the empty
   family is handled by the same construction. No CW collapse is assumed. -/
theorem missingSpineCollapse : MissingSpineCollapse := by
  intro k c ε a b hs hb
  let e := spineCollapseEquiv hs hb
  let w := spineQuotWedgeHomeomorph hs hb
  let root := lowerSpinePoint c ε a b hb.1 a
  have htroot : root ∈ CTree c ε a b := lowerSpinePoint_mem_tree _ _ _ _ hb.1 _
  have hbase : (e.trans w.toHomotopyEquiv) root = wedgePoint k :=
    collapseToWedge_tree hs hb root htroot
  refine ⟨e, spineCollapseEquiv_apply hs hb, w, ?_, root, htroot, hbase, ?_⟩
  · intro z hz
    exact spineQuotToWedge_tree hs hb z hz
  · intro i
    let aᵢ := lowerSpinePoint c ε a b hb.1 (c i + ε)
    refine ⟨aᵢ, lowerSpinePoint_mem_tree _ _ _ _ hb.1 _, ?_,
      spineStem hb i, spineStem_mem_tree hb i, spineRoundPath hs hb i, fun _ => rfl, ?_⟩
    · change (lowerSpinePoint c ε a b hb.1 (c i + ε)).val = _
      rw [lowerSpinePoint_val c ε a b hb.1
        ⟨by linarith [(hb.2 i).1, hs.1], (hb.2 i).2⟩, (diskHeight_endpoint hs i).2]
      apply Complex.ext <;> simp
    · exact spineMeridian_whiskered hs hb i hbase

#print axioms missingSpineCollapse
end Planar
