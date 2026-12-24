import OMAStatements.S_mo_500539
import Mathlib
theorem OMA.solution : type_of% @OMA.S_mo_500539.main := by
  intro S P hne hext hP hex
  have key : ∀ X, OMA.S_mo_500539.attainable S X → ∀ t, OMA.S_mo_500539.attainable S (X ∩ Set.Ioi t) := by
    rintro X ⟨A, hA, hAX⟩ t
    obtain ⟨B, hB, hBA, hb⟩ := hext A hA t
    exact ⟨B, hB, fun b h => ⟨hAX (hBA h), hb b h⟩⟩
  refine ⟨?_, ?_⟩
  · intro X hX hatt t
    obtain ⟨A, hA, hAX⟩ := id hatt
    obtain ⟨a, ha⟩ := hne A hA
    refine ⟨X ∩ Set.Ioi (max a t), hP X hX _, key X hatt _, ?_, ?_⟩
    · refine ⟨Set.inter_subset_left, fun h => ?_⟩
      have h1 : max a t < a := (h (hAX ha)).2
      exact absurd (le_max_left a t) (not_le.mpr h1)
    · intro b hb
      have h1 : max a t < b := hb.2
      exact lt_of_le_of_lt (le_max_right a t) h1
  · rintro ⟨A, hA, hAX⟩
    obtain ⟨a, ha⟩ := hne A hA
    obtain ⟨X, hX, hatt⟩ := hex
    have h1 : a < a := (hAX ha (X ∩ Set.Ioi a) (hP X hX a) (key X hatt a)).2
    exact lt_irrefl a h1
