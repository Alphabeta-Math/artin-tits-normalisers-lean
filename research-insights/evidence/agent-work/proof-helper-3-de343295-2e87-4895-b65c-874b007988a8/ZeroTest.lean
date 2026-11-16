import CayleyWedge
open PuncturedDiskCayley
example : Subsingleton (G 0) := inferInstance
example : Subsingleton (RawTree 0) := by
  constructor
  intro a b
  rcases a with a | ⟨⟨g,i⟩,s⟩
  · rcases b with b | ⟨⟨g,i⟩,s⟩
    · congr 1
      exact Subsingleton.elim _ _
    · exact Fin.elim0 i
  · exact Fin.elim0 i
