import OMAReductions.R_oeis_a389852_R1_H1_R1_H1_R1

-- Step oeis-a389852.R1.H1.R1.H1.R1.H1
-- Credit: @Qwert-ly

/-- All positive multiples of 18. In the odd and even cases of n/18,
    respectively, d and z differ by n/6 and n/9
    (with a separate witness at 36). -/
lemma OMA.multiples_of_eighteen (n : ℕ) (hp : 0 < n) (h : n % 18 = 0) :
    ∃ d x y z : ℕ, 0 < d ∧ 0 < x ∧ 0 < y ∧ 0 < z ∧
      n + d ^ 3 = x ^ 3 + y ^ 3 + z ^ 3 := by
  by_cases h1 : n % 36 = 18
  · obtain ⟨t, rfl⟩ : ∃ t : ℕ, n = 36 * t + 18 := ⟨n / 36, by omega⟩
    refine ⟨72 * t^4 + 144 * t^3 + 192 * t^2 + 123 * t + 51,
      36 * t^3 + 66 * t^2 + 63 * t + 28, 36 * t^3 + 42 * t^2 + 39 * t + 5,
      72 * t^4 + 144 * t^3 + 192 * t^2 + 117 * t + 48,
      by positivity, by positivity, by positivity, by positivity, ?_⟩
    ring
  by_cases hn : n = 36
  · subst n
    exact ⟨11, 8, 8, 7, by decide⟩
  obtain ⟨t, rfl⟩ : ∃ t : ℕ, n = 36 * t + 72 := ⟨n / 36 - 2, by omega⟩
  refine ⟨6 * t^4 + 48 * t^3 + 174 * t^2 + 314 * t + 257,
    6 * t^3 + 30 * t^2 + 62 * t + 38, 6 * t^3 + 42 * t^2 + 110 * t + 114,
    6 * t^4 + 48 * t^3 + 174 * t^2 + 310 * t + 249,
    by positivity, by positivity, by positivity, by positivity, ?_⟩
  ring

theorem OMA.solution : OMA.R_oeis_a389852_R1_H1_R1_H1_R1.H1 := by
  intro n hn _ h
  repeat intro
  exact OMA.multiples_of_eighteen n (by omega) (by omega)
