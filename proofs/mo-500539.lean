import OMAStatements.S_mo_500539

/-!
Source: https://mathoverflow.net/questions/500539
Credit: @Kay0k1

Obstruction to a strongest notion when ordinal-parameter tail refinements
are allowed. Represent possible forcing outcomes by nonempty admissibility
spectra. Suppose each outcome can be further extended to code any specified
ordinal, with the new real computing the old one, so the new spectrum is
contained in the old one and lies strictly above the coded ordinal.
Then every attainable predicate has a strictly stronger attainable tail
refinement, even within a tail-closed family. This is conditional on the
coding and spectrum hypotheses, and does not classify parameter-free
recursive largeness properties or formalize class forcing.
-/

open OMA.S_mo_500539

theorem OMA.solution : type_of% @OMA.S_mo_500539.main := by
  intro S P inhabited code tails
  intro ex
  ·
    have improve : ∀ X ∈ P, attainable S X → ∀ t : Ordinal.{0},
        ∃ Y ∈ P, attainable S Y ∧ Y ⊂ X ∧ Y ⊆ Set.Ioi t := by
      rintro X hx ⟨A,ha,sub⟩ t
      obtain ⟨a,mem⟩ := inhabited A ha
      obtain ⟨B,hb,ba,high⟩ := code A ha (max a t)
      refine ⟨X ∩ Set.Ioi (max a t),tails X hx _,⟨B,hb,?_⟩,⟨Set.inter_subset_left,?_⟩,?_⟩
      · exact fun b h => ⟨sub (ba h),high b h⟩
      · intro rev
        exact (not_lt_of_ge (le_max_left a t)) (rev (sub mem)).2
      · exact fun b h => lt_of_le_of_lt (le_max_right a t) h.2
    refine ⟨improve,?_⟩
    rintro ⟨A,ha,sub⟩
    obtain ⟨a,mem⟩ := inhabited A ha
    obtain ⟨X,hx,ok⟩ := ex
    obtain ⟨Y,hy,okY,_,high⟩ := improve X hx ok a
    exact (lt_irrefl a) (high (sub mem Y hy okY))
