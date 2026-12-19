import OMAStatements.S_mo_471046
import Mathlib.Logic.Function.Iterate

open Order Function

theorem OMA.solution : type_of% @OMA.S_mo_471046.main := by
  intro α _ _ _ decomp f
  have preserve (l : α) (hl : IsSuccPrelimit l) : IsSuccPrelimit (f l) := by
    intro b hb
    obtain ⟨a, rfl⟩ := f.surjective b
    exact hl a ((apply_covBy_apply_iff f).mp hb)
  have hc : Function.Commute f succ := f.map_succ
  constructor
  · intro l n hl
    exact ⟨f l, preserve l hl, hc.iterate_right n l⟩
  · intro x
    obtain ⟨l, n, hl, rfl⟩ := decomp x
    intro he
    have eq : f l = succ l := by
      apply succ_injective.iterate n
      exact (hc.iterate_right n l).symm.trans
        (he.trans ((Function.Commute.refl succ).iterate_right n l))
    have h := preserve l hl
    rw [eq] at h
    exact h l (covBy_succ l)
