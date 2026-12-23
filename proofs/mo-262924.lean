import OMAStatements.S_mo_262924
import Mathlib
open OMA.S_mo_262924
theorem OMA.solution : type_of% @OMA.S_mo_262924.main := by
  rintro ⟨A, hA, hc⟩
  obtain ⟨s, hs⟩ := hA 0
  obtain ⟨n, hn⟩ := exists_nat_ge (∑ x ∈ s, 2 / x.1)
  have h0 := hc 0 (.inl rfl) 0 ⟨1, one_pos, by simp⟩
  have h1 := hc _ (.inr ⟨n, rfl⟩) 1 ⟨1 / (n + 1), by positivity, fun x hx => by
    have := (lt_div_iff₀ (by positivity)).1 hx
    simp [min_eq_left (show 1 ≤ 2 - n * x.1 by nlinarith [x.2])]⟩
  rw [← hs _ fun x hx => ?_] at h1
  · linarith [(abs_le.1 h0).2, (abs_le.1 h1).1]
  have := (div_le_iff₀ x.2).1 ((Finset.single_le_sum (f := fun x : Pos => 2 / x.1) (fun i _ => (div_pos two_pos i.2).le) hx).trans hn)
  simp [max_eq_left (min_le_of_right_le (by linarith : 2 - n * x.1 ≤ 0))]
