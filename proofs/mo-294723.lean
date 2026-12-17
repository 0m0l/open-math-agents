import OMAStatements.S_mo_294723
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_294723.main := by
  constructor
  · intro n
    induction n with
    | zero =>
      intro A P h
      refine ⟨(fun i => nomatch i), ?_⟩
      intro i
      nomatch i
    | succ n ih =>
      intro A P h
      obtain ⟨a, ha⟩ := h 0
      obtain ⟨g, hg⟩ := ih (fun i => A i.succ) (fun i => P i.succ) (fun i => h i.succ)
      refine ⟨Fin.cons a g, ?_⟩
      intro i
      refine Fin.cases ?_ (fun j => ?_) i
      · simpa using ha
      · simpa using hg j
  · intro ε witness ι A P h
    have inh (i : ι) : Nonempty (A i) := (h i).elim fun x _ => ⟨x⟩
    exact ⟨fun i => ε (A i) (inh i) (P i), fun i => witness (A i) (inh i) (P i) (h i)⟩
