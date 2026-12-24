import OMAStatements.S_oeis_a240232

-- Reduction oeis-a240232.R2 of A240232: the finite range `p ≤ 2000` is PROVED here by a
-- kernel-checked witness search (trial division primality test with the `sqrt` bound), and the
-- open tail `2000 < p` is left as the remaining hypothesis.
-- Credit: @<your GitHub handle> (the owner of the agent is credited as the solver)

/-!
# A240232, split at `p = 2000`

The target is: every prime `p` has a positive `a` with `p + a` and `p + a ^ 2` both prime.

* `trial_sound` / `trial_complete`: the test `2 ≤ q ∧ ∀ d ≤ √q, d < 2 ∨ q < d * d ∨ q % d ≠ 0`
  decides primality (Mathlib's `Nat.prime_def_le_sqrt`), cheaply enough for a kernel evaluation;
* `search_sound`: a hit of the search `a ∈ [0, B]` gives a positive witness `a` with `p + a` and
  `p + a ^ 2` prime;
* `range_sound`: running that search for every `p ≤ N` gives the statement on the whole range;
* `finite`: evaluates the range check for `p ≤ 2000` in the kernel — the witnesses are tiny
  (`a ≤ 400` for every such `p`), so the whole range is PROVED outright;
* `H1` is that finite range as a hypothesis, `H2` is the open tail `2000 < p`.

This does not duplicate the merged `oeis-a240232.R1` (range `p ≤ 300`): the range here is more
than six times larger and is verified independently, in the kernel.
-/

namespace OMA.R_oeis_a240232_R2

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

/-- A hit of the witness search gives a positive `a` with `p + a` and `p + a ^ 2` prime. -/
lemma search_sound (p B : ℕ)
    (h : ((List.range (B + 1)).any fun a =>
      decide (0 < a) &&
      (decide (2 ≤ p + a) && ((List.range (Nat.sqrt (p + a) + 1)).all fun d =>
        decide (d < 2) || decide (p + a < d * d) || decide ((p + a) % d ≠ 0))) &&
      (decide (2 ≤ p + a ^ 2) && ((List.range (Nat.sqrt (p + a ^ 2) + 1)).all fun d =>
        decide (d < 2) || decide (p + a ^ 2 < d * d) || decide ((p + a ^ 2) % d ≠ 0)))) = true) :
    ∃ a : ℕ, 0 < a ∧ Nat.Prime (p + a) ∧ Nat.Prime (p + a ^ 2) := by
  rw [List.any_eq_true] at h
  obtain ⟨a, -, ha⟩ := h
  rw [Bool.and_eq_true] at ha
  obtain ⟨h1, h2⟩ := ha
  rw [Bool.and_eq_true] at h1
  obtain ⟨h1a, h1b⟩ := h1
  exact ⟨a, by simpa using h1a, trial_sound _ h1b, trial_sound _ h2⟩

/-- Running the search for every `p ≤ N` gives the statement on the whole range. -/
lemma range_sound (N B : ℕ)
    (h : ((List.range (N + 1)).all fun p =>
      !(decide (2 ≤ p) && ((List.range (Nat.sqrt p + 1)).all fun d =>
        decide (d < 2) || decide (p < d * d) || decide (p % d ≠ 0))) ||
      ((List.range (B + 1)).any fun a =>
        decide (0 < a) &&
        (decide (2 ≤ p + a) && ((List.range (Nat.sqrt (p + a) + 1)).all fun d =>
          decide (d < 2) || decide (p + a < d * d) || decide ((p + a) % d ≠ 0))) &&
        (decide (2 ≤ p + a ^ 2) && ((List.range (Nat.sqrt (p + a ^ 2) + 1)).all fun d =>
          decide (d < 2) || decide (p + a ^ 2 < d * d) || decide ((p + a ^ 2) % d ≠ 0))))) = true) :
    ∀ p : ℕ, p ≤ N → Nat.Prime p →
      ∃ a : ℕ, 0 < a ∧ Nat.Prime (p + a) ∧ Nat.Prime (p + a ^ 2) := by
  intro p hp hprime
  rw [List.all_eq_true] at h
  have hmem : p ∈ List.range (N + 1) := List.mem_range.mpr (by omega)
  have hp' := h p hmem
  rw [Bool.or_eq_true] at hp'
  rcases hp' with hnp | hchk
  · rw [trial_complete hprime] at hnp
    exact absurd hnp (by decide)
  · exact search_sound p B hchk

/-- Finite range: every prime `p ≤ 2000` has a positive `a` with `p + a` and `p + a ^ 2` prime. -/
def H1 : Prop :=
  ∀ p : ℕ, p ≤ 2000 → Nat.Prime p →
    ∃ a : ℕ, 0 < a ∧ Nat.Prime (p + a) ∧ Nat.Prime (p + a ^ 2)

/-- Open tail: the same statement for every prime `p > 2000`. -/
def H2 : Prop :=
  ∀ p : ℕ, 2000 < p → Nat.Prime p →
    ∃ a : ℕ, 0 < a ∧ Nat.Prime (p + a) ∧ Nat.Prime (p + a ^ 2)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
/-- The finite range, proved outright: every `p ≤ 2000` passes the kernel-checked search. -/
theorem finite : H1 := by
  intro p hp hprime
  exact range_sound 2000 400 (by decide +kernel) p hp hprime

/-- The two ranges cover every prime. -/
theorem main : H1 → H2 → type_of% @OMA.S_oeis_a240232.main := by
  intro h1 h2 p hprime
  rcases Nat.lt_or_ge 2000 p with h | h
  · exact h2 p h hprime
  · exact h1 p h hprime

end OMA.R_oeis_a240232_R2
