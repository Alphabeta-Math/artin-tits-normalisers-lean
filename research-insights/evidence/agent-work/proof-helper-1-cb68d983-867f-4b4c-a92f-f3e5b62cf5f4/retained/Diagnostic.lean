import AcceptedEndpoint
import Straightening
import CubeCycleIntegration
import TorusLogarithm
import FlagTorusGeometry

set_option maxHeartbeats 4000000

/- Alphabeta Math, Research insight 01, numbered argument 2,
D-os-definition and D-os-comparison:
https://alphabetamath.cc/research-portal/artin-tits-normalisers-2509-21915/open-questions-and-potential-solutions
Argument 2 invokes the classical comparison. The additional proof here establishes
NBC spanning by straightening, constructs actual continuous singular torus cycles,
and computes their normalized logarithmic evaluations. The determinant and exact
cocycle kernels give independence without assuming that comparison. All degrees,
including zero, are handled by the same torus-chain pairing. -/
theorem integrated : AcceptedEndpoint := by
  classical
  intro V _ _ _ A _ _ hcodim α hker
  dsimp only
  constructor
  · intro n
    set_option pp.all true in
     exact NBCSupport.algebraic_spanning A n
  · intro B _ _ cl hcl _ hu hmul _ ω hω n
    change (∀ n, (cl n).ker = ArrangementCupEvaluation.boundaries _ n) at hcl
    change (∃ u : ArrangementCupEvaluation.Z _ 0,
      (∀ σ, u.val σ = 1) ∧ cl 0 u = 1) at hu
    change (∀ (p q : Nat) (c : ArrangementCupEvaluation.Z _ p)
      (b : ArrangementCupEvaluation.Z _ q),
      ∃ r : ArrangementCupEvaluation.Z _ (p + q),
        r.val = ArrangementCupEvaluation.cup p q c.val b.val ∧
        cl (p + q) r = cl p c * cl q b) at hmul
    set_option pp.all true in
     change LinearIndependent Complex
      (fun b : NBCSupport.NBC A n =>
        (b.val.map (fun H => cl 1 (ω H))).prod)
    letI := Fintype.ofFinite (NBCSupport.NBC A n)
    choose v r d hdom hlayer using
      fun b : NBCSupport.NBC A n =>
        FlagTorusGeometry.flagTorusData V A hcodim α hker n b
    let T := fun b : NBCSupport.NBC A n =>
      MeridianChains.complementTorus A α hker n (v b) (r b)
        (fun H => ⟨d b H, hdom b H⟩)
    let z := fun b : NBCSupport.NBC A n => MeridianChains.torusChain n (T b)
    have hz : ∀ b, ArrangementCupEvaluation.IsCycle n (z b) := by
      intro b
      cases n with
      | zero => trivial
      | succ k =>
        apply MeridianChains.torusChain_isCycle k (T b)
        exact MeridianChains.complementTorus_faces A α hker (k+1) (v b) (r b)
          (fun H => ⟨d b H, hdom b H⟩)
    let W := fun b c : NBCSupport.NBC A n =>
      NBCFlagSeparation.flagMatrix (ArrangementBridge.M A α)
        (NBCPairingMatrix.tuple A n b) (NBCPairingMatrix.tuple A n c)
    have heval : ∀ b c : NBCSupport.NBC A n,
        ArrangementCupEvaluation.evaluate n (z b)
          (ArrangementCupEvaluation.word n
            (fun j => (ω (NBCPairingMatrix.tuple A n c j)).val)) = (W b c).det := by
      intro b c
      change ArrangementCupEvaluation.evaluate n
        (∑ τ : Equiv.Perm (Fin n),
          ((Equiv.Perm.sign τ : Int) : Complex) •
            Finsupp.single ((T b).comp (MeridianChains.cubeSimplex n τ)) 1) _ = _
      apply ArrangementCupEvaluation.permutation_simplex_evaluation
      intro τ j
      rw [DominatedLogarithm.complementTorus_edge_value A α hker n (v b) (r b)
        (fun H => ⟨d b H, hdom b H⟩)
        (NBCPairingMatrix.tuple A n c j) (d b (NBCPairingMatrix.tuple A n c j))
        (hdom b _) (ω (NBCPairingMatrix.tuple A n c j)).val
        (fun σ L hL => (hω (NBCPairingMatrix.tuple A n c j) σ).2 L hL) τ j]
      simp only [W, NBCFlagSeparation.flagMatrix, Matrix.of_apply, hlayer]
    have hdet : Matrix.det (fun b c : NBCSupport.NBC A n =>
        ArrangementCupEvaluation.evaluate n (z b)
          (ArrangementCupEvaluation.word n
            (fun j => (ω (NBCPairingMatrix.tuple A n c j)).val))) ≠ 0 := by
      simp_rw [heval]
      rw [show (fun b c : NBCSupport.NBC A n => (W b c).det) =
        Matrix.of (fun b c : NBCSupport.NBC A n => (W b c).det) from rfl]
      rw [NBCPairingMatrix.determinant_one A α hker n]
      exact one_ne_zero
    have hli := ArrangementCupEvaluation.singular_word_pairing_independent
      cl hcl hu hmul n
      (fun b j => ω (NBCPairingMatrix.tuple A n b j)) z hz hdet
    have hlist (b : NBCSupport.NBC A n) :
        List.ofFn (fun j : Fin n => cl 1 (ω (NBCPairingMatrix.tuple A n b j))) =
        b.val.map (fun H => cl 1 (ω H)) := by
      have hb : b.val.length = n := b.property.1
      subst n
      exact List.ofFn_getElem_eq_map b.val (fun H => cl 1 (ω H))
    simpa only [hlist] using hli

#print axioms integrated
