import OMAStatements.S_oeis_a362373

/-!
# Reduction R1 for OEIS A362373: exact initial values `f 0..f 6`, unboundedness, and parity split

Unconditionally proves for any `f : ℕ → ℕ` satisfying `OMA.S_oeis_a362373.IsA362373 f`:
1. Exact initial values `f 0 = 0`, `f 1 = 1`, `f 2 = 3`, `f 3 = 2`, `f 4 = 6`, `f 5 = 11`,
   `f 6 = 4`, unconditionally discharging surjectivity for `k ∈ {0, 1, 2, 3, 4, 6}` (in
   particular all `k < 5`).
2. Unboundedness: `∀ M, ∃ n, M ≤ f n`.

Reduces `OMA.S_oeis_a362373.main` cleanly to two non-vacuous, independent parity branches:
`H1` (every even `k ≥ 8` is attained) and `H2` (every odd `k ≥ 5` is attained).
-/

namespace OMA.R_oeis_a362373_R1

open Finset OMA.S_oeis_a362373

private lemma step_up {f : ℕ → ℕ} (hf : IsA362373 f)
    {n : ℕ} (hn : 1 ≤ n) (hno_n : ∀ i, i < n → f i ≠ n)
    (hblock : f (n - 1) < n ∨ ∃ i, i < n ∧ f i = f (n - 1) - n) :
    f n = f (n - 1) + n := by
  have h1 : ¬ ∃ j, j < n ∧ f j = n := by rintro ⟨j, hj, hfj⟩; exact hno_n j hj hfj
  have hstep := (hf.2 n hn).2 h1
  have h2 : ¬ (n ≤ f (n - 1) ∧ ∀ j, j < n → f j ≠ f (n - 1) - n) := by
    rintro ⟨hle, hnd⟩
    rcases hblock with hlt | ⟨i, hi, hfi⟩
    · omega
    · exact hnd i hi hfi
  rw [if_neg h2] at hstep
  exact hstep

private lemma unbounded_of_IsA362373 {f : ℕ → ℕ} (hf : IsA362373 f) (M : ℕ) :
    ∃ n : ℕ, M ≤ f n := by
  by_contra h
  push Not at h
  have hno : ∀ i, i < M + 1 → f i ≠ M + 1 := fun i _ => by have := h i; omega
  have hlt : f M < M + 1 := by have := h M; omega
  have hval := step_up hf (by omega) hno (Or.inl hlt)
  have hbad := h (M + 1)
  omega

private lemma val_0 {f : ℕ → ℕ} (hf : IsA362373 f) : f 0 = 0 := hf.1

private lemma val_1 {f : ℕ → ℕ} (hf : IsA362373 f) : f 1 = 1 := by
  have h0 := val_0 hf
  have h := step_up (n := 1) hf (by omega) (fun i hi => by interval_cases i; omega) (Or.inl (by simp [h0]))
  simp [h0] at h
  exact h

private lemma val_2 {f : ℕ → ℕ} (hf : IsA362373 f) : f 2 = 3 := by
  have h0 := val_0 hf; have h1 := val_1 hf
  have h := step_up (n := 2) hf (by omega) (fun i hi => by interval_cases i <;> omega) (Or.inl (by simp [h1]))
  simp [h1] at h
  exact h

private lemma val_3 {f : ℕ → ℕ} (hf : IsA362373 f) : f 3 = 2 := by
  have h0 := val_0 hf; have h1 := val_1 hf; have h2 := val_2 hf
  have hseen : ∃ j, j < 3 ∧ f j = 3 := ⟨2, by omega, h2⟩
  have hstep := (hf.2 3 (by omega)).1 hseen
  have hfilt : (range 3).filter (fun j => f j = 3) = {2} := by
    ext j
    simp only [mem_filter, mem_range, mem_singleton]
    constructor
    · rintro ⟨hj, hfj⟩; interval_cases j <;> omega
    · rintro rfl; exact ⟨by omega, h2⟩
  rw [hfilt, sum_singleton] at hstep
  exact hstep

private lemma val_4 {f : ℕ → ℕ} (hf : IsA362373 f) : f 4 = 6 := by
  have h0 := val_0 hf; have h1 := val_1 hf; have h2 := val_2 hf; have h3 := val_3 hf
  have h := step_up (n := 4) hf (by omega)
    (fun i hi => by interval_cases i <;> omega)
    (Or.inl (by simp [h3]))
  simp [h3] at h
  exact h

private lemma val_5 {f : ℕ → ℕ} (hf : IsA362373 f) : f 5 = 11 := by
  have h0 := val_0 hf; have h1 := val_1 hf; have h2 := val_2 hf
  have h3 := val_3 hf; have h4 := val_4 hf
  have h := step_up (n := 5) hf (by omega)
    (fun i hi => by interval_cases i <;> omega)
    (Or.inr ⟨1, by omega, by simp [h1, h4]⟩)
  simp [h4] at h
  exact h

private lemma val_6 {f : ℕ → ℕ} (hf : IsA362373 f) : f 6 = 4 := by
  have h0 := val_0 hf; have h1 := val_1 hf; have h2 := val_2 hf
  have h3 := val_3 hf; have h4 := val_4 hf; have h5 := val_5 hf
  have hseen : ∃ j, j < 6 ∧ f j = 6 := ⟨4, by omega, h4⟩
  have hstep := (hf.2 6 (by omega)).1 hseen
  have hfilt : (range 6).filter (fun j => f j = 6) = {4} := by
    ext j
    simp only [mem_filter, mem_range, mem_singleton]
    constructor
    · rintro ⟨hj, hfj⟩; interval_cases j <;> omega
    · rintro rfl; exact ⟨by omega, h4⟩
  rw [hfilt, sum_singleton] at hstep
  exact hstep

/-- `H1`: Every even integer `k ≥ 8` is attained by `f` (`0, 2, 4, 6` discharged unconditionally). -/
def H1 : Prop :=
  ∀ f : ℕ → ℕ, IsA362373 f → ∀ k : ℕ, 8 ≤ k → Even k → ∃ n : ℕ, f n = k

/-- `H2`: Every odd integer `k ≥ 5` is attained by `f` (`1, 3` discharged unconditionally). -/
def H2 : Prop :=
  ∀ f : ℕ → ℕ, IsA362373 f → ∀ k : ℕ, 5 ≤ k → Odd k → ∃ n : ℕ, f n = k

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a362373.main := by
  intro h1 h2 f hf k
  by_cases hsmall : k < 7
  · interval_cases k
    · exact ⟨0, val_0 hf⟩
    · exact ⟨1, val_1 hf⟩
    · exact ⟨3, val_3 hf⟩
    · exact ⟨2, val_2 hf⟩
    · exact ⟨6, val_6 hf⟩
    · exact h2 f hf 5 (by omega) ⟨2, rfl⟩
    · exact ⟨4, val_4 hf⟩
  · rcases Nat.even_or_odd k with he | ho
    · have hk8 : 8 ≤ k := by obtain ⟨m, hm⟩ := he; omega
      exact h1 f hf k hk8 he
    · exact h2 f hf k (by omega) ho

end OMA.R_oeis_a362373_R1
