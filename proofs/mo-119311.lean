import OMAStatements.S_mo_119311
import Mathlib

open FirstOrder FirstOrder.Language in
theorem OMA.solution : type_of% @OMA.S_mo_119311.main := by
  let c : (constantsOn Unit).Constants := ()
  refine ⟨constantsOn Unit, ((Term.var ()).equal (Constants.term c)).not,
    fun n => constantsOn.structure (fun _ => n + 1), ?_, ?_⟩
  · intro n k hk
    letI : (constantsOn Unit).Structure ℕ := constantsOn.structure (fun _ => n + 1)
    simp only [Formula.realize_not, Formula.realize_equal, Term.realize_var,
      Term.realize_constants]
    show ¬ k = n + 1
    omega
  · rintro ⟨N, _, S, h⟩
    letI := S
    have := h (c : N)
    simp only [Formula.realize_not, Formula.realize_equal, Term.realize_var,
      Term.realize_constants] at this
    exact this trivial
