import OrbitSeparation
set_option linter.unusedVariables false
example (S : Type) [Finite S] (M : CoxeterMatrix S)
    (hpos : ∀ v : S →₀ ℝ, v ≠ 0 → 0 < M.geometricForm v v) : True := by
  classical
  obtain ⟨n, p, innerB, x, hx, away, sep⟩ := orbitSeparation S M hpos
  letI : NormedAddCommGroup (S →₀ ℝ) := n
  letI : InnerProductSpace ℝ (S →₀ ℝ) := p
  let V := S →₀ ℝ
  let B := M.geometricForm
  let f := ArtinNormalisers.Landmark1.canonicalDominant (∅ : Set S)
  let A := M.toCoxeterSystem.geometricRepresentation
  have hx' : B x = f := hx
  have away' : ∀ g : M.Group, g ≠ 1 → 1 ≤ ‖x - A g x‖ := away
  have sep' : ∀ g h : M.Group, g ≠ h → 1 ≤ dist (A g x) (A h x) := sep
  have norm_A (g : M.Group) (v : V) : ‖A g v‖ = ‖v‖ := by
    rw [norm_eq_sqrt_real_inner, norm_eq_sqrt_real_inner, innerB, innerB]
    exact congrArg Real.sqrt (M.toCoxeterSystem.geometricForm_geometricRepresentation g v v)
  trivial
