import Mathlib
example : True := open CategoryTheory in by
  have h : ∀ {C : Type} [Category C] (X : C), (𝟙 X) = 𝟙 X := by intros; rfl
  trivial
example : True := by
  open CategoryTheory in
    have h : ∀ {C : Type} [Category C] (X : C), (𝟙 X) = 𝟙 X := by intros; rfl
  trivial
