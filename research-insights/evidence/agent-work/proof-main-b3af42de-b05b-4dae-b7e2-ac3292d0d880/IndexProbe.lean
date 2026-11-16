import Mathlib
#check LinearOrder.lift'
#check LinearOrder.lift
#check LinearOrder.lift_le
#check Prod.Lex.le_iff
#check Prod.lex_le_def
#check Prod.Lex.fst_mono
#check Prod.Lex.fst_le_fst
#check Finite.of_injective
#check List.Pairwise.rel_get_of_lt
#check List.mem_iff_get
#check List.Pairwise.eq_of_mem_iff
#check List.ext_get
#check List.get_eq_getElem
#check Equiv.ofInjective
#check Fintype.equivFin
#check Finset.sum_attach
example : LinearOrder (Nat ×ₗ Nat) := inferInstance
