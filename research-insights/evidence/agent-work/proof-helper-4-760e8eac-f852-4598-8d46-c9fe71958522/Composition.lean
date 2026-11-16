import Endpoint
import ArtinDeligne
import Proofs.UniversalBrinkHowlettCover
import Proofs.AtomicMatsumoto
import Proofs.StandardGeodesicCorrespondence
import Mathlib.AlgebraicTopology.FundamentalGroupoid.InducedMaps

/- Internal composition for Alphabeta steps 1.2, 4.1, 5.1.
   Departure: keep all homotopies at Path.Homotopic, including the moving
   basepoint seam, instead of invoking a fundamental-group calculation. -/
set_option backward.isDefEq.respectTransparency false

namespace Planar
open Path.Homotopic

private theorem seam_conjugate {X : Type*} [TopologicalSpace X]
    {a b : X} {P : Path a a} {Q : Path b b} (δ : Path a b)
    (h : (P.trans δ).Homotopic (δ.trans Q)) :
    P.Homotopic ((δ.trans Q).trans δ.symm) := by
  have hc : ((P.trans δ).trans δ.symm).Homotopic P :=
    (trans_assoc P δ δ.symm).trans
      (((Path.Homotopic.refl P).hcomp (trans_symm δ)).trans (trans_refl P))
  exact hc.symm.trans (h.hcomp (Path.Homotopic.refl δ.symm))

private theorem unseam {X : Type*} [TopologicalSpace X]
    {a b : X} {P : Path a a} {Q : Path b b} (δ : Path a b)
    (h : (P.trans δ).Homotopic (δ.trans Q)) :
    Q.Homotopic ((δ.symm.trans P).trans δ) := by
  have hc : (δ.symm.trans (δ.trans Q)).Homotopic Q :=
    (trans_assoc δ.symm δ Q).symm.trans
      (((symm_trans δ).hcomp (Path.Homotopic.refl Q)).trans (refl_trans Q))
  exact hc.symm.trans (((Path.Homotopic.refl δ.symm).hcomp h.symm).trans
    (trans_assoc δ.symm P δ).symm)

private theorem join_whiskers {X : Type*} [TopologicalSpace X]
    {a b c : X} (η : Path a b) (α : Path b c) (γ : Path c c) :
    ((η.trans ((α.trans γ).trans α.symm)).trans η.symm).Homotopic
      (((η.trans α).trans γ).trans (η.trans α).symm) := by
  rw [Path.trans_symm]
  exact ((trans_assoc η (α.trans γ) α.symm).symm.hcomp (Path.Homotopic.refl η.symm)).trans
    (((trans_assoc η α γ).symm.hcomp (Path.Homotopic.refl α.symm)).hcomp (Path.Homotopic.refl η.symm) |>.trans
      (trans_assoc ((η.trans α).trans γ) α.symm η.symm))

-- The inverse homotopy supplies a path e⁻¹(e x) → x. No fixed-basepoint
-- hypothesis on this homotopy is needed: map_trans_evalAt handles its seam.
private theorem inverse_loop {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (e : ContinuousMap.HomotopyEquiv X Y) {x : X} {y : Y}
    (hx : e x = y) (L : Path x x) (σ : Path y y)
    (h : (L.map e.continuous).Homotopic (σ.cast hx hx)) :
    ∃ η : Path (e.symm y) x,
      (σ.map e.symm.continuous).Homotopic ((η.trans L).trans η.symm) := by
  subst y
  let H := e.left_inv.some
  let η := H.evalAt x
  refine ⟨η, ?_⟩
  have hn := Path.Homotopic.map_trans_evalAt H L
  have hn' : (((L.map e.continuous).map e.symm.continuous).trans η).Homotopic
      (η.trans L) := by
    change ((L.map (e.invFun.continuous.comp e.continuous)).trans η).Homotopic
      (η.trans (L.map continuous_id)) at hn
    have hid : L.map (ContinuousMap.id X).continuous = L := by ext t; rfl
    rw [hid] at hn
    simpa only [Path.map_map] using hn
  have hm := (h.map e.invFun).symm
  simp only [Path.cast_rfl_rfl] at hm
  exact hm.trans (seam_conjugate η hn')

-- Alphabeta 4.1 composes the geometric equivalences; 5.1 tracks the loops.
-- D, C, T remain explicit proposition arguments, never axioms or instances.
theorem comparison_of_inputs
    (D : MissingDiskSpineComparison) (C : MissingSpineCollapse)
    (T : MissingRoundMeridianTransport) : PlaneComparison := by
  intro k p hp
  cases k with
  | zero => exact zero_comparison p
  | succ n =>
    obtain ⟨s, q, c, h, hc, hpq, hformula⟩ := exists_lineStraightening p hp
    obtain ⟨ε, a, b, hsep, hbounds⟩ := exists_separated_bounds c hc
    obtain ⟨d, hdval, hdret⟩ := D (n+1) c ε a b hsep hbounds
    obtain ⟨e, he, w, hw, root, hroot, hbase, hloops⟩ :=
      C (n+1) c ε a b hsep hbounds
    let F := e.trans w.toHomotopyEquiv
    let H := complementHomeomorph p (fun j => Complex.ofReal (c j)) h hpq
    let G := F.symm.trans d.symm
    let E := G.trans H.symm.toHomotopyEquiv
    refine ⟨E, ?_⟩
    intro i
    obtain ⟨aᵢ, haiTree, hai, α, hα, γ, hγ, hloop⟩ := hloops i
    obtain ⟨η, hη⟩ := inverse_loop F hbase ((α.trans γ).trans α.symm)
      (standardLoop i) hloop
    have hsp := hη.trans (join_whiskers η α γ)
    let β := (η.trans α).map d.symm.continuous
    let γX := γ.map d.symm.continuous
    have hstraight : ((standardLoop i).map G.continuous).Homotopic
        ((β.trans γX).trans β.symm) := by
      simpa only [β, γX, Path.map_map, Path.map_trans, ← Path.map_symm] using hsp.map d.invFun
    obtain ⟨r, hr, hiso, ar, γr, hround, a', γ', hround', δ, ht⟩ :=
      T (n+1) p c s q h hp hpq hformula ε hsep i
    have ha' : a' = d.symm aᵢ := by
      apply Subtype.ext
      exact hround'.1.trans ((hdval aᵢ).trans hai).symm
    subst a'
    have heqγ : γ' = γX := by
      apply Path.ext
      funext t
      apply Subtype.ext
      exact (hround'.2 t).trans ((hdval (γ t)).trans (hγ t)).symm
    subst γ'
    have hback := unseam δ ht
    have hconj := ((Path.Homotopic.refl β).hcomp hback).hcomp
      (Path.Homotopic.refl β.symm)
    have hj := join_whiskers β δ.symm (γr.map H.continuous)
    simp only [Path.symm_symm] at hj
    have hnew := hstraight.trans (hconj.trans hj)
    let αr : Path (E (wedgePoint (n+1))) ar :=
      ((β.trans δ.symm).map H.symm.continuous).cast rfl (H.symm_apply_apply ar).symm
    refine ⟨r, hr, hiso, ar, hround.1, αr, γr, hround.2, ?_⟩
    have hm := hnew.map ⟨H.symm, H.symm.continuous⟩
    have heq :
        ((((β.trans δ.symm).trans (γr.map H.continuous)).trans
          (β.trans δ.symm).symm).map H.symm.continuous) =
          ((αr.trans γr).trans αr.symm) := by
      apply Path.ext
      funext t
      simp only [Path.map_coe, Function.comp_apply, Path.trans_apply,
        Path.symm_apply, Path.cast_coe, αr]
      split_ifs <;> first | rfl | exact H.symm_apply_apply _
    rw [heq] at hm
    simpa only [Path.map_map] using hm

#print axioms comparison_of_inputs
end Planar
