import OMAStatements.S_arxiv_2511_02111
import Mathlib.Tactic.Ring

open unitInterval Set.Icc
open OMA.S_arxiv_2511_02111 (fold)

theorem OMA.solution : type_of% @OMA.S_arxiv_2511_02111.main := by
  intro n X _ h
  let lift : C((Fin n → I) × I × I × I, (Fin n → I) × I) :=
    ⟨fun p => (p.1, convexComb p.2.1 p.2.2.1 p.2.2.2),
      continuous_fst.prodMk (continuous_convexComb_prod.comp continuous_snd)⟩
  refine ⟨h.comp lift, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro u x y
    simp [lift]
  · intro u x y
    simp [lift]
  all_goals
    intro u a t
    apply congrArg (fun z : I => h (u, z))
    apply Subtype.ext
    simp [fold]
    ring
