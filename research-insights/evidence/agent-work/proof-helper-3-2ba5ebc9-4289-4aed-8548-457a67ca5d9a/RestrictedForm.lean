import ArtinDeligne
import Proofs.UniversalBrinkHowlettCover
import Proofs.AtomicMatsumoto
import Proofs.StandardGeodesicCorrespondence

namespace RestrictedForm

def restrictedMatrix (S : Type) (M : CoxeterMatrix S) (T : Set S) :
    CoxeterMatrix T where
  M := fun i j => M i.val j.val
  isSymm := M.isSymm.submatrix Subtype.val
  diagonal := fun i => M.diagonal i.val
  off_diagonal := fun i j hij =>
    M.off_diagonal i.val j.val (fun h => hij (Subtype.ext h))

theorem restricted_geometricForm_positive
    (S : Type) [Finite S] (M : CoxeterMatrix S) (T : Set S)
    (hpos : ∀ v : S →₀ ℝ, v ≠ 0 →
      (∀ s : S, s ∉ T → v s = 0) → 0 < M.geometricForm v v) :
    ∀ v : T →₀ ℝ, v ≠ 0 →
      0 < (restrictedMatrix S M T).geometricForm v v := by
  classical
  let N : CoxeterMatrix T := restrictedMatrix S M T
  change ∀ v : T →₀ ℝ, v ≠ 0 → 0 < N.geometricForm v v
  intro v hv
  have emb : v.mapDomain (Subtype.val : T → S) ≠ 0 := by
    intro hz
    apply hv
    apply Finsupp.mapDomain_injective Subtype.val_injective
    simpa using hz
  have supported : ∀ s : S, s ∉ T →
      v.mapDomain (Subtype.val : T → S) s = 0 := by
    intro s hs
    apply Finsupp.mapDomain_of_notMem_range
    rintro ⟨i, rfl⟩
    exact hs i.property
  have form := CoxeterMatrix.geometricForm_mapDomain_mapDomain
    (M := N) (M' := M) (f := (Subtype.val : T → S))
    (fun _ _ => rfl) v v
  rw [← form]
  exact hpos _ emb supported

end RestrictedForm

#print axioms RestrictedForm.restricted_geometricForm_positive
