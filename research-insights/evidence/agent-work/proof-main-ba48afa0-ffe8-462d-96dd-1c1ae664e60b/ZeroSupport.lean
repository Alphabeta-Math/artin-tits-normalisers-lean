import ArtinDeligne
import Proofs.UniversalBrinkHowlettCover
import Proofs.AtomicMatsumoto
import Proofs.StandardGeodesicCorrespondence

/- Alphabeta Math, Research insight 01, Numbered argument 2,
D-os-definition and D-os-comparison, at
https://alphabetamath.cc/research-portal/artin-tits-normalisers-2509-21915/open-questions-and-potential-solutions.
Departure from the comparison invoked there: verify the empty-word boundary
case directly. No comparison theorem or singular independence is assumed. -/
namespace ArrangementNBCPartial

theorem degree_zero_span {A Q : Type} [Ring Q] [Algebra Complex Q]
    (q : ExteriorAlgebra Complex (A →₀ Complex) →ₐ[Complex] Q)
    (R : A → A → Prop) (P : List A → Prop) (hempty : P []) :
    Submodule.span Complex (Set.range (fun b :
      {hs : List A // hs.length = 0 ∧ hs.Pairwise R ∧ P hs} =>
      q ((b.val.map (fun H => ExteriorAlgebra.ι Complex
        (Finsupp.single H (1 : Complex)))).prod))) =
    Submodule.map q.toLinearMap
      (ExteriorAlgebra.exteriorPower Complex 0 (A →₀ Complex)) := by
  have hrange : (Set.range (fun b :
      {hs : List A // hs.length = 0 ∧ hs.Pairwise R ∧ P hs} =>
      q ((b.val.map (fun H => ExteriorAlgebra.ι Complex
        (Finsupp.single H (1 : Complex)))).prod))) = {1} := by
    ext x
    constructor
    · rintro ⟨b, rfl⟩
      have hb : b.val = [] := List.length_eq_zero_iff.mp b.property.1
      simp [hb]
    · intro hx
      have hx' : x = 1 := Set.mem_singleton_iff.mp hx
      subst x
      refine ⟨⟨[], rfl, by simp, hempty⟩, ?_⟩
      simp
  rw [hrange]
  change _ = Submodule.map q.toLinearMap (_ ^ (0 : Nat))
  rw [pow_zero, Submodule.map_one, Submodule.one_eq_span]

/- This proves admission of the empty word for the exact codimension-based
circuit predicate. The minimum is used only through its membership in c. -/
theorem empty_has_no_broken_circuit (V : Type) [NormedAddCommGroup V]
    [NormedSpace Complex V] [FiniteDimensional Complex V]
    (A : Set (Submodule Complex V)) [LinearOrder A]
    (hcodim : ∀ H : A, Module.finrank Complex (V ⧸ H.val) = 1) :
    let dep := fun c : Finset A => Module.finrank Complex
      (V ⧸ (iInf (fun H : A => iInf (fun _ : H ∈ c => H.val)))) < c.card
    ∀ (c : Finset A) (hc : c.Nonempty),
      (dep c ∧ ∀ t : Finset A, t ⊂ c → ¬ dep t) →
      ¬ (c.erase (c.min' hc) ⊆ ([] : List A).toFinset) := by
  classical
  dsimp only
  intro c hc hcir hsub
  have he : c.erase (c.min' hc) = ∅ := by
    exact Finset.subset_empty.mp (by simpa only [List.toFinset_nil] using hsub)
  have hs : c = {c.min' hc} := by
    rcases (Finset.erase_eq_empty_iff c (c.min' hc)).mp he with h | h
    · exact False.elim (hc.ne_empty h)
    · exact h
  have hi : (iInf (fun H : A =>
      iInf (fun _ : H ∈ ({c.min' hc} : Finset A) => H.val))) = (c.min' hc).val := by
    ext x
    simp
  have hd := hcir.1
  rw [hs, hi, hcodim, Finset.card_singleton] at hd
  exact (Nat.lt_irrefl 1) hd

/- The two preceding lemmas assemble directly at the degree-zero instance
of the accepted NBC subtype, without converting its Pairwise relation. -/
theorem degree_zero_nbc_span (V : Type) [NormedAddCommGroup V]
    [NormedSpace Complex V] [FiniteDimensional Complex V]
    (A : Set (Submodule Complex V)) [LinearOrder A]
    (hcodim : ∀ H : A, Module.finrank Complex (V ⧸ H.val) = 1)
    {Q : Type} [Ring Q] [Algebra Complex Q]
    (q : ExteriorAlgebra Complex (A →₀ Complex) →ₐ[Complex] Q) :
    let dep := fun c : Finset A => Module.finrank Complex
      (V ⧸ (iInf (fun H : A => iInf (fun _ : H ∈ c => H.val)))) < c.card
    let cir := fun c : Finset A => dep c ∧ ∀ t : Finset A, t ⊂ c → ¬ dep t
    let N := {hs : List A // hs.length = 0 ∧
      hs.Pairwise (fun H K : A => H < K) ∧
      ∀ (c : Finset A) (hc : c.Nonempty), cir c →
        ¬ (c.erase (c.min' hc) ⊆ hs.toFinset)}
    Submodule.span Complex (Set.range (fun b : N => q
      ((b.val.map (fun H => ExteriorAlgebra.ι Complex
        (Finsupp.single H (1 : Complex)))).prod))) =
    Submodule.map q.toLinearMap
      (ExteriorAlgebra.exteriorPower Complex 0 (A →₀ Complex)) := by
  dsimp only
  apply degree_zero_span
  exact empty_has_no_broken_circuit V A hcodim

end ArrangementNBCPartial
#print axioms ArrangementNBCPartial.degree_zero_span
#print axioms ArrangementNBCPartial.empty_has_no_broken_circuit

#print axioms ArrangementNBCPartial.degree_zero_nbc_span
