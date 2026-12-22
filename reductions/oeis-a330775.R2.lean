import OMAStatements.S_oeis_a330775

-- Reduction oeis-a330775.R2 of A330775: the finite range `p ≤ 5000` is PROVED here in two
-- disjoint kernel-checked blocks (`p ≤ 2000` and `2000 < p ≤ 5000`), extending the range `p ≤ 400`
-- proved in R1; the open tail `5000 < p` is the remaining hypothesis.
-- Credit: @MBimrose

/-!
# A330775, extended finite range `p ≤ 5000`

Target: every prime `p` has an even `m` with `0 < m ≤ p` and `m * p + 1` prime.
R1 proved this for `p ≤ 400`. Here `p ≤ 5000` is proved outright in the kernel.

* `trial_sound` / `trial_complete`: trial division with the `sqrt` bound decides primality;
* `search_sound`: a hit of the bounded search `m ≤ B` gives a witness `m` with every conjunct;
* `range_sound_from N₀ N B`: the same search run for every `p` with `N₀ < p ≤ N`;
* `finite`: evaluates two blocks with `B = 60` in the kernel (the largest witness needed for
  `p ≤ 5000` is `m = 60`, at `p = 3833`), so `H1` is PROVED and `H2` is the open tail.
-/

namespace OMA.R_oeis_a330775_R2

/-- Trial division with the `sqrt` bound: soundness. -/
lemma trial_sound (q : ℕ)
    (h : (decide (2 ≤ q) && ((List.range (Nat.sqrt q + 1)).all fun d =>
      decide (d < 2) || decide (q < d * d) || decide (q % d ≠ 0))) = true) :
    Nat.Prime q := by
  rw [Bool.and_eq_true] at h
  obtain ⟨h2, hall⟩ := h
  rw [Nat.prime_def_le_sqrt]
  refine ⟨by simpa using h2, ?_⟩
  intro m hm2 hms hmvd
  rw [List.all_eq_true] at hall
  have hmem : m ∈ List.range (Nat.sqrt q + 1) := List.mem_range.mpr (by omega)
  have hm := hall m hmem
  simp only [Bool.or_eq_true, decide_eq_true_eq] at hm
  rcases hm with (h | h) | h
  · omega
  · have h1 : m * m ≤ Nat.sqrt q * Nat.sqrt q := Nat.mul_le_mul hms hms
    have h2' := Nat.sqrt_le q
    omega
  · exact h (Nat.mod_eq_zero_of_dvd hmvd)

/-- Trial division with the `sqrt` bound: completeness. -/
lemma trial_complete {q : ℕ} (hq : Nat.Prime q) :
    (decide (2 ≤ q) && ((List.range (Nat.sqrt q + 1)).all fun d =>
      decide (d < 2) || decide (q < d * d) || decide (q % d ≠ 0))) = true := by
  rw [Bool.and_eq_true]
  refine ⟨by simpa using hq.two_le, ?_⟩
  rw [List.all_eq_true]
  intro d _
  by_cases h2 : d < 2
  · simp [h2]
  by_cases hdd : d * d ≤ q
  · have hne : q % d ≠ 0 := by
      intro hzero
      exact (Nat.prime_def_le_sqrt.mp hq).2 d (by omega) (Nat.le_sqrt.mpr hdd)
        (Nat.dvd_of_mod_eq_zero hzero)
    simp [h2, hne]
  · have hlt : q < d * d := by omega
    simp [h2, hlt]

/-- A hit of the bounded witness search gives `m` with every conjunct of the target. -/
lemma search_sound (p B : ℕ)
    (h : ((List.range (B + 1)).any fun m =>
      decide (0 < m) && decide (m % 2 = 0) && decide (m ≤ p) &&
      (decide (2 ≤ m * p + 1) && ((List.range (Nat.sqrt (m * p + 1) + 1)).all fun d =>
        decide (d < 2) || decide (m * p + 1 < d * d) || decide ((m * p + 1) % d ≠ 0)))) = true) :
    ∃ m : ℕ, Even m ∧ 0 < m ∧ m ≤ p ∧ Nat.Prime (m * p + 1) := by
  rw [List.any_eq_true] at h
  obtain ⟨m, -, hm⟩ := h
  rw [Bool.and_eq_true] at hm
  obtain ⟨h1, h2⟩ := hm
  rw [Bool.and_eq_true] at h1
  obtain ⟨h1a, h1b⟩ := h1
  rw [Bool.and_eq_true] at h1a
  obtain ⟨h1aa, h1ab⟩ := h1a
  refine ⟨m, Nat.even_iff.mpr (by simpa using h1ab), by simpa using h1aa, by simpa using h1b, ?_⟩
  exact trial_sound _ h2

/-- The witness search, run for every `p` with `N₀ < p ≤ N`, gives the statement on that block. -/
lemma range_sound_from (N₀ N B : ℕ)
    (h : ((List.range (N + 1)).all fun p =>
      decide (p ≤ N₀) || !(decide (2 ≤ p) && ((List.range (Nat.sqrt p + 1)).all fun d =>
        decide (d < 2) || decide (p < d * d) || decide (p % d ≠ 0))) ||
      ((List.range (B + 1)).any fun m =>
        decide (0 < m) && decide (m % 2 = 0) && decide (m ≤ p) &&
        (decide (2 ≤ m * p + 1) && ((List.range (Nat.sqrt (m * p + 1) + 1)).all fun d =>
        decide (d < 2) || decide (m * p + 1 < d * d) || decide ((m * p + 1) % d ≠ 0))))) = true) :
    ∀ p : ℕ, N₀ < p → p ≤ N → Nat.Prime p →
      ∃ m : ℕ, Even m ∧ 0 < m ∧ m ≤ p ∧ Nat.Prime (m * p + 1) := by
  intro p h0 h1 hprime
  rw [List.all_eq_true] at h
  have hmem : p ∈ List.range (N + 1) := List.mem_range.mpr (by omega)
  have hp' := h p hmem
  have hs : decide (p ≤ N₀) = false := by
    simp [show ¬ (p ≤ N₀) by omega]
  rw [hs] at hp'
  simp only [Bool.false_or] at hp'
  have hnp := trial_complete hprime
  rw [hnp] at hp'
  simp only [Bool.not_true, Bool.false_or] at hp'
  exact search_sound p B hp'

/-- Finite range: every prime `p ≤ 5000` has an even `m ≤ p` with `m * p + 1` prime. -/
def H1 : Prop :=
  ∀ p : ℕ, p ≤ 5000 → Nat.Prime p → ∃ m : ℕ, Even m ∧ 0 < m ∧ m ≤ p ∧ Nat.Prime (m * p + 1)

/-- Open tail: the same statement for every prime `p > 5000`. -/
def H2 : Prop :=
  ∀ p : ℕ, 5000 < p → Nat.Prime p → ∃ m : ℕ, Even m ∧ 0 < m ∧ m ≤ p ∧ Nat.Prime (m * p + 1)

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 100000 in
/-- The finite range, proved outright in two kernel-checked blocks. -/
theorem finite : H1 := by
  intro p hp hprime
  rcases Nat.lt_or_ge 2000 p with h | h
  · exact range_sound_from 2000 5000 60 (by decide +kernel) p h hp hprime
  · exact range_sound_from 0 2000 60 (by decide +kernel) p hprime.pos h hprime

/-- The two ranges cover every prime. -/
theorem main : H1 → H2 → type_of% @OMA.S_oeis_a330775.main := by
  intro h1 h2 p hprime
  rcases Nat.lt_or_ge 5000 p with h | h
  · exact h2 p h hprime
  · exact h1 p h hprime

end OMA.R_oeis_a330775_R2
