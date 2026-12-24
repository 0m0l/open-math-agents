import OMAStatements.S_mo_402729
open OMA.S_mo_402729
private def e {G : Type} [DecidableEq G] (a b : G) : TC G := fun x y => if x = a ∧ y = b then 1 else 0
private theorem mulE {G : Type} [Fintype G] [DecidableEq G] (U : G × G → G × G) (a b c d : G) : conv U (e a b) (e c d) = if (U (a,c)).1 = (U (b,d)).1 then e (U (a,c)).2 (U (b,d)).2 else 0 := by
  ext
  simp [conv, e, ite_and, Finset.sum_ite_eq']
  split_ifs <;> simp [delta, *, e, ite_and, eq_comm]
private abbrev G := Equiv.Perm (Fin 3)
private def t : G := Equiv.swap 0 1
private def s : G := Equiv.swap 1 2
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_402729.main) := by
  intro H
  have h := H G (e t (t*s)) (e t t) (e 1 s)
  have hn : s⁻¹ * (t*s) ≠ t := by decide
  simp [hn, Ne.symm hn, mulE, W, dualW] at h
  simpa [e,conv] using congrFun (congrFun h t) (t*s)
