import OMAStatements.S_oeis_a358617

-- Reduction oeis-a358617.R2 of A358617: a(n) is the number of zeros among the first n terms of row n of the Gilbreath array shown in A036262.
-- Credit: @EN1AK
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
# Separating the two density estimates from the limit arguments

It suffices to establish each density bound with a fixed strict margin,
eventually along `n`. The reduction below handles the passage from these
bounds to `liminf` and `limsup`.
-/

namespace OMA.R_oeis_a358617_R2

open OMA.S_oeis_a358617

/-- The zero density is eventually bounded below by a constant strictly above `2 / 5`. -/
def H1 : Prop := ∃ c : ℝ, (2 / 5 : ℝ) < c ∧
  ∀ᶠ n : ℕ in Filter.atTop, c ≤ (a n : ℝ) / n

/-- The zero density is eventually bounded above by a constant strictly below `3 / 5`. -/
def H2 : Prop := ∃ c : ℝ, c < (3 / 5 : ℝ) ∧
  ∀ᶠ n : ℕ in Filter.atTop, (a n : ℝ) / n ≤ c

lemma ratio_nonneg (n : ℕ) : 0 ≤ (a n : ℝ) / n := by
  positivity

lemma ratio_le_one (n : ℕ) : (a n : ℝ) / n ≤ 1 := by
  rcases n with _ | n
  · simp
  · have hcard : a (n + 1) ≤ n + 1 := by
      unfold a
      simpa using Finset.card_filter_le (Finset.range (n + 1))
        (fun j => gil n j = 0)
    apply (div_le_one (by positivity)).2
    exact_mod_cast hcard

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a358617.main := by
  intro h1 h2
  obtain ⟨c, hc, hc_event⟩ := h1
  obtain ⟨d, hd, hd_event⟩ := h2
  constructor
  · exact hc.trans_le (Filter.le_liminf_of_le
      (Filter.isCoboundedUnder_ge_of_le Filter.atTop ratio_le_one) hc_event)
  · exact (Filter.limsup_le_of_le
      (Filter.isCoboundedUnder_le_of_le Filter.atTop ratio_nonneg) hd_event).trans_lt hd

end OMA.R_oeis_a358617_R2
