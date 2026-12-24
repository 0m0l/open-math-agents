import OMAStatements.S_mo_202780

open OMA.S_mo_202780
open scoped Pointwise

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_202780.main) := by
  intro h
  letI : ContinuousConstSMul PUnit PUnit :=
    ⟨fun g => continuous_of_const (fun x y => Subsingleton.elim _ _)⟩
  have hp : TopPrimitive PUnit PUnit := by
    intro P hs hn
    apply hn.2
    intro U hU
    refine ⟨PUnit.unit, ?_⟩
    rw [(hs.1 U hU).2.eq_univ]
    ext x
    simp [Subsingleton.elim x PUnit.unit]
  obtain ⟨g, hg, _⟩ := ((h PUnit PUnit).mp hp).2 Set.univ isOpen_univ
    ⟨PUnit.unit, Set.mem_univ _⟩
  exact hg (Set.smul_set_univ)
