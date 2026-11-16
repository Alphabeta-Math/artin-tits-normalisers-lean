import Mathlib
set_option pp.all true
#check Set.image_eq_range
example {ι W : Type*} (a : ι → W) (s : Finset ι) :
    Set.range (fun i : s => a i) = a '' (s : Set ι) := by
  ext x
  constructor
  · rintro ⟨i, rfl⟩
    exact ⟨i.val, i.property, rfl⟩
  · rintro ⟨i, hi, rfl⟩
    exact ⟨⟨i, hi⟩, rfl⟩
