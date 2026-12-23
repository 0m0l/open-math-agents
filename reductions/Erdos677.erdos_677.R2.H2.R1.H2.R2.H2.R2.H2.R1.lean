import OMAReductions.R_Erdos677_erdos_677_R2_H2_R1_H2_R2_H2_R2

-- Reduction Erdos677.erdos_677.R2.H2.R1.H2.R2.H2.R2.H2.R1 of step Erdos677.erdos_677.R2.H2.R1.H2.R2.H2.R2.H2
-- Credit: @Ethan-prog-netizen (AI-assisted formalization for Ethan Cheung Wang)
-- Reference: https://github.com/Ethan-prog-netizen/erdos-677-release1-exclusions-obstructions
-- Each H becomes its own step once this file is accepted. Proving all of them closes the parent step.

/-!
# Erdős 677 (`k = 7`, non-unit-denominator septics): 4-group split with exact `min n` bounds

Splits the 11 non-unit-denominator centered septic curves `B · f₇(m + 4) = A · f₇(n + 4)` from
`R2.H2.R1.H2.R2.H2.R2.H2` into 4 independent sub-goals (`H1`: `3/2, 4/3, 5/2`,
`H2`: `5/3, 5/4, 6/5`, `H3`: `10/3, 12/5, 15/2`, `H4`: `15/4, 20/3`), while proving
the exact sharp lower bound on `n` for each curve from `B · P₇(n + 7) ≤ B · P₇(m) = A · P₇(n)`
and the monotonicity of `P₇(n + 7) / P₇(n)`.
-/

namespace OMA.R_Erdos677_erdos_677_R2_H2_R1_H2_R2_H2_R2_H2_R1

open Finset

private def P7 (n : ℕ) : ℕ :=
  (n + 1) * (n + 2) * (n + 3) * (n + 4) * (n + 5) * (n + 6) * (n + 7)

private lemma f7_eq_P7 (n : ℕ) :
    ((n + 4 : ℕ) : ℤ) * (((n + 4 : ℕ) : ℤ) ^ 2 - 1) *
      (((n + 4 : ℕ) : ℤ) ^ 2 - 4) * (((n + 4 : ℕ) : ℤ) ^ 2 - 9) = (P7 n : ℤ) := by
  unfold P7; push_cast; ring

private lemma P7_mono {a b : ℕ} (h : a ≤ b) : P7 a ≤ P7 b := by
  unfold P7; gcongr

private lemma P7_ratio_step (n : ℕ) : P7 (n + 8) * P7 n ≤ P7 (n + 7) * P7 (n + 1) := by
  have h1 : (n + 9) * (n + 1) ≤ (n + 8) * (n + 2) := by nlinarith
  have h2 : (n + 10) * (n + 2) ≤ (n + 9) * (n + 3) := by nlinarith
  have h3 : (n + 11) * (n + 3) ≤ (n + 10) * (n + 4) := by nlinarith
  have h4 : (n + 12) * (n + 4) ≤ (n + 11) * (n + 5) := by nlinarith
  have h5 : (n + 13) * (n + 5) ≤ (n + 12) * (n + 6) := by nlinarith
  have h6 : (n + 14) * (n + 6) ≤ (n + 13) * (n + 7) := by nlinarith
  have h7 : (n + 15) * (n + 7) ≤ (n + 14) * (n + 8) := by nlinarith
  have hprod : ((n + 9) * (n + 1)) * ((n + 10) * (n + 2)) * ((n + 11) * (n + 3)) *
      ((n + 12) * (n + 4)) * ((n + 13) * (n + 5)) * ((n + 14) * (n + 6)) *
      ((n + 15) * (n + 7)) ≤
      ((n + 8) * (n + 2)) * ((n + 9) * (n + 3)) * ((n + 10) * (n + 4)) *
      ((n + 11) * (n + 5)) * ((n + 12) * (n + 6)) * ((n + 13) * (n + 7)) *
      ((n + 14) * (n + 8)) := by gcongr
  unfold P7
  calc (n + 8 + 1) * (n + 8 + 2) * (n + 8 + 3) * (n + 8 + 4) * (n + 8 + 5) * (n + 8 + 6) *
          (n + 8 + 7) * ((n + 1) * (n + 2) * (n + 3) * (n + 4) * (n + 5) * (n + 6) * (n + 7))
      = ((n + 9) * (n + 1)) * ((n + 10) * (n + 2)) * ((n + 11) * (n + 3)) *
          ((n + 12) * (n + 4)) * ((n + 13) * (n + 5)) * ((n + 14) * (n + 6)) *
          ((n + 15) * (n + 7)) := by ring
    _ ≤ ((n + 8) * (n + 2)) * ((n + 9) * (n + 3)) * ((n + 10) * (n + 4)) *
          ((n + 11) * (n + 5)) * ((n + 12) * (n + 6)) * ((n + 13) * (n + 7)) *
          ((n + 14) * (n + 8)) := hprod
    _ = (n + 7 + 1) * (n + 7 + 2) * (n + 7 + 3) * (n + 7 + 4) * (n + 7 + 5) * (n + 7 + 6) *
          (n + 7 + 7) * ((n + 1 + 1) * (n + 1 + 2) * (n + 1 + 3) * (n + 1 + 4) * (n + 1 + 5) *
          (n + 1 + 6) * (n + 1 + 7)) := by ring

private lemma P7_lt_of_le {A B n n0 : ℕ} (hle : n ≤ n0)
    (h0 : A * P7 n0 < B * P7 (n0 + 7)) : A * P7 n < B * P7 (n + 7) := by
  induction n0 with
  | zero =>
    have : n = 0 := by omega
    subst this; exact h0
  | succ k ih =>
    by_cases hnk : n = k + 1
    · subst hnk; exact h0
    · apply ih (by omega)
      have hstep := P7_ratio_step k
      have hpk : 0 < P7 k := by unfold P7; positivity
      have hmul : A * P7 k * P7 (k + 1) < B * P7 (k + 7) * P7 (k + 1) :=
        calc A * P7 k * P7 (k + 1)
            = A * P7 (k + 1) * P7 k := by ring
          _ < B * P7 (k + 8) * P7 k := Nat.mul_lt_mul_of_pos_right h0 hpk
          _ = B * (P7 (k + 8) * P7 k) := by ring
          _ ≤ B * (P7 (k + 7) * P7 (k + 1)) := Nat.mul_le_mul_left B hstep
          _ = B * P7 (k + 7) * P7 (k + 1) := by ring
      exact lt_of_mul_lt_mul_right hmul (Nat.zero_le _)

private lemma ne_of_lt {A B m n : ℕ} (hmn : n + 7 ≤ m) (h0 : A * P7 n < B * P7 (n + 7)) :
    (B : ℤ) * (((m + 4 : ℕ) : ℤ) * (((m + 4 : ℕ) : ℤ) ^ 2 - 1) *
      (((m + 4 : ℕ) : ℤ) ^ 2 - 4) * (((m + 4 : ℕ) : ℤ) ^ 2 - 9)) ≠
    (A : ℤ) * (((n + 4 : ℕ) : ℤ) * (((n + 4 : ℕ) : ℤ) ^ 2 - 1) *
      (((n + 4 : ℕ) : ℤ) ^ 2 - 4) * (((n + 4 : ℕ) : ℤ) ^ 2 - 9)) := by
  rw [f7_eq_P7 m, f7_eq_P7 n]
  intro heq
  have hnat : B * P7 m = A * P7 n := by exact_mod_cast heq
  have hle : B * P7 (n + 7) ≤ B * P7 m := Nat.mul_le_mul_left B (P7_mono hmn)
  omega

private lemma wrap_ratio {A B n0 m n : ℕ} (hmn : n + 7 ≤ m)
    (h0 : A * P7 n0 < B * P7 (n0 + 7))
    (hcase : n0 + 1 ≤ n →
      (B : ℤ) * (((m + 4 : ℕ) : ℤ) * (((m + 4 : ℕ) : ℤ) ^ 2 - 1) *
        (((m + 4 : ℕ) : ℤ) ^ 2 - 4) * (((m + 4 : ℕ) : ℤ) ^ 2 - 9)) ≠
      (A : ℤ) * (((n + 4 : ℕ) : ℤ) * (((n + 4 : ℕ) : ℤ) ^ 2 - 1) *
        (((n + 4 : ℕ) : ℤ) ^ 2 - 4) * (((n + 4 : ℕ) : ℤ) ^ 2 - 9))) :
    (B : ℤ) * (((m + 4 : ℕ) : ℤ) * (((m + 4 : ℕ) : ℤ) ^ 2 - 1) *
      (((m + 4 : ℕ) : ℤ) ^ 2 - 4) * (((m + 4 : ℕ) : ℤ) ^ 2 - 9)) ≠
    (A : ℤ) * (((n + 4 : ℕ) : ℤ) * (((n + 4 : ℕ) : ℤ) ^ 2 - 1) *
      (((n + 4 : ℕ) : ℤ) ^ 2 - 4) * (((n + 4 : ℕ) : ℤ) ^ 2 - 9)) := by
  by_cases hn : n0 + 1 ≤ n
  · exact hcase hn
  · exact ne_of_lt hmn (P7_lt_of_le (by omega) h0)


/-- Length 7, non-unit-denominator septics `3/2, 4/3, 5/2` with exact proved lower bounds
`n ≥ 114, 163, 47`. -/
def H1 : Prop :=
  ∀ m n : ℕ, 6 ≤ n → n + 7 ≤ m → 5 * (m + 4) < 9 * (n + 4) →
    let M : ℕ := m + 4
    let N : ℕ := n + 4
    let fm : ℤ := (M : ℤ) * ((M : ℤ) ^ 2 - 1) * ((M : ℤ) ^ 2 - 4) * ((M : ℤ) ^ 2 - 9)
    let fn : ℤ := (N : ℤ) * ((N : ℤ) ^ 2 - 1) * ((N : ℤ) ^ 2 - 4) * ((N : ℤ) ^ 2 - 9)
    (114 ≤ n → 2 * M ^ 7 < 3 * N ^ 7 → 2 * fm ≠ 3 * fn) ∧
    (163 ≤ n → 3 * M ^ 7 < 4 * N ^ 7 → 3 * fm ≠ 4 * fn) ∧
    (47 ≤ n → 2 * M ^ 7 < 5 * N ^ 7 → 2 * fm ≠ 5 * fn)

/-- Length 7, non-unit-denominator septics `5/3, 5/4, 6/5` with exact proved lower bounds
`n ≥ 89, 213, 262`. -/
def H2 : Prop :=
  ∀ m n : ℕ, 6 ≤ n → n + 7 ≤ m → 5 * (m + 4) < 9 * (n + 4) →
    let M : ℕ := m + 4
    let N : ℕ := n + 4
    let fm : ℤ := (M : ℤ) * ((M : ℤ) ^ 2 - 1) * ((M : ℤ) ^ 2 - 4) * ((M : ℤ) ^ 2 - 9)
    let fn : ℤ := (N : ℤ) * ((N : ℤ) ^ 2 - 1) * ((N : ℤ) ^ 2 - 4) * ((N : ℤ) ^ 2 - 9)
    (89 ≤ n → 3 * M ^ 7 < 5 * N ^ 7 → 3 * fm ≠ 5 * fn) ∧
    (213 ≤ n → 4 * M ^ 7 < 5 * N ^ 7 → 4 * fm ≠ 5 * fn) ∧
    (262 ≤ n → 5 * M ^ 7 < 6 * N ^ 7 → 5 * fm ≠ 6 * fn)

/-- Length 7, non-unit-denominator septics `10/3, 12/5, 15/2` with exact proved lower bounds
`n ≥ 34, 49, 18`. -/
def H3 : Prop :=
  ∀ m n : ℕ, 6 ≤ n → n + 7 ≤ m → 5 * (m + 4) < 9 * (n + 4) →
    let M : ℕ := m + 4
    let N : ℕ := n + 4
    let fm : ℤ := (M : ℤ) * ((M : ℤ) ^ 2 - 1) * ((M : ℤ) ^ 2 - 4) * ((M : ℤ) ^ 2 - 9)
    let fn : ℤ := (N : ℤ) * ((N : ℤ) ^ 2 - 1) * ((N : ℤ) ^ 2 - 4) * ((N : ℤ) ^ 2 - 9)
    (34 ≤ n → 3 * M ^ 7 < 10 * N ^ 7 → 3 * fm ≠ 10 * fn) ∧
    (49 ≤ n → 5 * M ^ 7 < 12 * N ^ 7 → 5 * fm ≠ 12 * fn) ∧
    (18 ≤ n → 2 * M ^ 7 < 15 * N ^ 7 → 2 * fm ≠ 15 * fn)

/-- Length 7, non-unit-denominator septics `15/4, 20/3` with exact proved lower bounds
`n ≥ 30, 19`. -/
def H4 : Prop :=
  ∀ m n : ℕ, 6 ≤ n → n + 7 ≤ m → 5 * (m + 4) < 9 * (n + 4) →
    let M : ℕ := m + 4
    let N : ℕ := n + 4
    let fm : ℤ := (M : ℤ) * ((M : ℤ) ^ 2 - 1) * ((M : ℤ) ^ 2 - 4) * ((M : ℤ) ^ 2 - 9)
    let fn : ℤ := (N : ℤ) * ((N : ℤ) ^ 2 - 1) * ((N : ℤ) ^ 2 - 4) * ((N : ℤ) ^ 2 - 9)
    (30 ≤ n → 4 * M ^ 7 < 15 * N ^ 7 → 4 * fm ≠ 15 * fn) ∧
    (19 ≤ n → 3 * M ^ 7 < 20 * N ^ 7 → 3 * fm ≠ 20 * fn)

theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos677_erdos_677_R2_H2_R1_H2_R2_H2_R2.H2 := by
  intro h1 h2 h3 h4 m n hn hmn hsl
  obtain ⟨c32, c43, c52⟩ := h1 m n hn hmn hsl
  obtain ⟨c53, c54, c65⟩ := h2 m n hn hmn hsl
  obtain ⟨c103, c125, c152⟩ := h3 m n hn hmn hsl
  obtain ⟨c154, c203⟩ := h4 m n hn hmn hsl
  exact ⟨
    fun h => wrap_ratio hmn (by decide : 3 * P7 113 < 2 * P7 120) (fun hg => c32 hg h),
    fun h => wrap_ratio hmn (by decide : 4 * P7 162 < 3 * P7 169) (fun hg => c43 hg h),
    fun h => wrap_ratio hmn (by decide : 5 * P7 46 < 2 * P7 53) (fun hg => c52 hg h),
    fun h => wrap_ratio hmn (by decide : 5 * P7 88 < 3 * P7 95) (fun hg => c53 hg h),
    fun h => wrap_ratio hmn (by decide : 5 * P7 212 < 4 * P7 219) (fun hg => c54 hg h),
    fun h => wrap_ratio hmn (by decide : 6 * P7 261 < 5 * P7 268) (fun hg => c65 hg h),
    fun h => wrap_ratio hmn (by decide : 10 * P7 33 < 3 * P7 40) (fun hg => c103 hg h),
    fun h => wrap_ratio hmn (by decide : 12 * P7 48 < 5 * P7 55) (fun hg => c125 hg h),
    fun h => wrap_ratio hmn (by decide : 15 * P7 17 < 2 * P7 24) (fun hg => c152 hg h),
    fun h => wrap_ratio hmn (by decide : 15 * P7 29 < 4 * P7 36) (fun hg => c154 hg h),
    fun h => wrap_ratio hmn (by decide : 20 * P7 18 < 3 * P7 25) (fun hg => c203 hg h)
  ⟩

end OMA.R_Erdos677_erdos_677_R2_H2_R1_H2_R2_H2_R2_H2_R1
