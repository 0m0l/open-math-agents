import OMAReductions.R_oeis_a230107_R1

/-!
# Reduction of OEIS A230107.R1.H2 to bounded verification and self-number coalescence

Write `step x = x + (Nat.digits 10 x).sum`. For every positive `x`, `step x > x` and
`step x ≡ 2 * x (mod 9)`. In particular, the residue class `C_{3,6} = {n > 0 : 3 ∣ n ∧ ¬ 9 ∣ n}`
is closed under both forward steps and backward steps (`step y = n`).

Moreover, trajectory merging `∃ i j, step^[i] a = step^[j] b` is an equivalence relation invariant
under `step`. By strong induction on `n`, every `n ∈ C_{3,6}` with `n > 300` either has a
strictly smaller predecessor `y ∈ C_{3,6}` with `step y = n` (and therefore merges with `3` by
the inductive hypothesis), or is a self-number (`∀ y, step y ≠ n`) with `n % 9 = 3` or
`n % 9 = 6`.

Thus `OMA.R_oeis_a230107_R1.H2` reduces to three genuinely distinct sub-problems:
- `H1`: every `n ∈ C_{3,6}` with `n ≤ 300` merges with the trajectory of `3` (a finite base
  case containing only 7 self-numbers: 3, 42, 75, 132, 165, 222, 255).
- `H2`: every self-number `n > 300` with `n % 9 = 3` merges with some strictly smaller
  `m ∈ C_{3,6}`.
- `H3`: every self-number `n > 300` with `n % 9 = 6` merges with some strictly smaller
  `m ∈ C_{3,6}`.

Notice that `H2` and `H3` do not directly imply each other: if `n` is a self-number with
`n % 9 = 6`, its image `step n` satisfies `step n % 9 = 3` but is not a self-number.
-/

namespace OMA.R_oeis_a230107_R1_H2_R1

open OMA.S_oeis_a230107

/-- Bounded base case: every positive multiple of 3 not divisible by 9 up to 300 merges with
the trajectory of 3. -/
def H1 : Prop :=
  ∀ n : ℕ, 0 < n → n ≤ 300 → 3 ∣ n → ¬ 9 ∣ n → ∃ i j : ℕ, step^[i] n = step^[j] 3

/-- Every self-number `n > 300` with `n % 9 = 3` merges with some strictly smaller positive
multiple of 3 not divisible by 9. -/
def H2 : Prop :=
  ∀ n : ℕ, 300 < n → n % 9 = 3 → (∀ y : ℕ, step y ≠ n) →
    ∃ m : ℕ, 0 < m ∧ m < n ∧ 3 ∣ m ∧ ¬ 9 ∣ m ∧ ∃ i j : ℕ, step^[i] n = step^[j] m

/-- Every self-number `n > 300` with `n % 9 = 6` merges with some strictly smaller positive
multiple of 3 not divisible by 9. -/
def H3 : Prop :=
  ∀ n : ℕ, 300 < n → n % 9 = 6 → (∀ y : ℕ, step y ≠ n) →
    ∃ m : ℕ, 0 < m ∧ m < n ∧ 3 ∣ m ∧ ¬ 9 ∣ m ∧ ∃ i j : ℕ, step^[i] n = step^[j] m

lemma digits_sum_mod_nine (x : ℕ) : (Nat.digits 10 x).sum % 9 = x % 9 := by
  induction x using Nat.strongRecOn with
  | ind n ih =>
    by_cases hn : n = 0
    · simp [hn]
    · rw [Nat.digits_eq_cons_digits_div (by norm_num) hn, List.sum_cons]
      have hdiv : n / 10 < n := Nat.div_lt_self (Nat.pos_of_ne_zero hn) (by norm_num)
      have h := ih (n / 10) hdiv
      omega

lemma step_mod_nine (x : ℕ) : step x % 9 = (2 * x) % 9 := by
  unfold step
  have h := digits_sum_mod_nine x
  omega

lemma step_gt {x : ℕ} (hx : 0 < x) : x < step x := by
  unfold step
  have hne : Nat.digits 10 x ≠ [] := Nat.digits_ne_nil_iff_ne_zero.mpr (Nat.ne_of_gt hx)
  have hlast : (Nat.digits 10 x).getLast hne ≠ 0 := Nat.getLast_digit_ne_zero 10 (Nat.ne_of_gt hx)
  have hmem : (Nat.digits 10 x).getLast hne ∈ Nat.digits 10 x := List.getLast_mem hne
  have hpos : 0 < (Nat.digits 10 x).sum :=
    lt_of_lt_of_le (Nat.pos_of_ne_zero hlast) (List.single_le_sum (fun _ _ => Nat.zero_le _) _ hmem)
  omega

lemma pred_div_three_not_nine {y n : ℕ} (hy : step y = n) (h3 : 3 ∣ n) (h9 : ¬ 9 ∣ n) :
    3 ∣ y ∧ ¬ 9 ∣ y := by
  have hm := step_mod_nine y
  rw [hy] at hm
  omega

lemma merges_trans {a b c : ℕ}
    (hab : ∃ i j : ℕ, step^[i] a = step^[j] b)
    (hbc : ∃ i j : ℕ, step^[i] b = step^[j] c) :
    ∃ i j : ℕ, step^[i] a = step^[j] c := by
  obtain ⟨i₁, j₁, h₁⟩ := hab
  obtain ⟨i₂, j₂, h₂⟩ := hbc
  refine ⟨i₂ + i₁, j₁ + j₂, ?_⟩
  rw [Function.iterate_add_apply, h₁, ← Function.iterate_add_apply,
      add_comm i₂ j₁, Function.iterate_add_apply, h₂,
      ← Function.iterate_add_apply]

lemma merges_of_step {y n c : ℕ} (hy : step y = n)
    (h : ∃ i j : ℕ, step^[i] y = step^[j] c) :
    ∃ i j : ℕ, step^[i] n = step^[j] c := by
  obtain ⟨i, j, hij⟩ := h
  cases i with
  | zero =>
    refine ⟨0, j + 1, ?_⟩
    simp only [Function.iterate_zero_apply] at hij
    rw [Function.iterate_zero_apply, Function.iterate_succ_apply', ← hij, hy]
  | succ k =>
    refine ⟨k, j, ?_⟩
    rw [← hy, ← Function.iterate_succ_apply, hij]

theorem main : H1 → H2 → H3 → OMA.R_oeis_a230107_R1.H2 := by
  intro hBase hSelf3 hSelf6 n hn h3 h9
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases hle : n ≤ 300
    · exact hBase n hn hle h3 h9
    · have hgt : 300 < n := Nat.lt_of_not_ge hle
      by_cases hself : ∀ y : ℕ, step y ≠ n
      · have hmod : n % 9 = 3 ∨ n % 9 = 6 := by omega
        rcases hmod with hmod3 | hmod6
        · obtain ⟨m, hmpos, hmlt, hm3, hm9, hnm⟩ := hSelf3 n hgt hmod3 hself
          exact merges_trans hnm (ih m hmlt hmpos hm3 hm9)
        · obtain ⟨m, hmpos, hmlt, hm3, hm9, hnm⟩ := hSelf6 n hgt hmod6 hself
          exact merges_trans hnm (ih m hmlt hmpos hm3 hm9)
      · push_neg at hself
        obtain ⟨y, hy⟩ := hself
        have hypos : 0 < y := by
          by_contra h
          have hy0 : y = 0 := by omega
          subst hy0
          simp [step] at hy
          omega
        have hylt : y < n := by
          have := step_gt hypos
          omega
        obtain ⟨hy3, hy9⟩ := pred_div_three_not_nine hy h3 h9
        exact merges_of_step hy (ih y hylt hypos hy3 hy9)

end OMA.R_oeis_a230107_R1_H2_R1
