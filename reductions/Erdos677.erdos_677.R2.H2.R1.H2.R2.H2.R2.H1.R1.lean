import OMAReductions.R_Erdos677_erdos_677_R2_H2_R1_H2_R2_H2_R2

-- Reduction Erdos677.erdos_677.R2.H2.R1.H2.R2.H2.R2.H1.R1 of step Erdos677.erdos_677.R2.H2.R1.H2.R2.H2.R2.H1
-- Credit: @Ethan-prog-netizen (AI-assisted formalization for Ethan Cheung Wang)
-- Reference: https://github.com/Ethan-prog-netizen/erdos-677-release1-exclusions-obstructions
-- Each H becomes its own step once this file is accepted. Proving all of them closes the parent step.

/-!
# Erdős 677 (`k = 7`, unit-denominator septics): 4-group split with exact `min n` bounds

Splits the 11 unit-denominator centered septic curves `f₇(m + 4) = A · f₇(n + 4)` from
`R2.H2.R1.H2.R2.H2.R2.H1` into 4 independent sub-goals (`H1`: `A ∈ {2, 3, 4}`,
`H2`: `A ∈ {5, 6, 10}`, `H3`: `A ∈ {12, 15, 20}`, `H4`: `A ∈ {30, 60}`), while proving
the exact sharp lower bound on `n` for each curve from `P₇(n + 7) ≤ P₇(m) = A · P₇(n)`
and the monotonicity of `P₇(n + 7) / P₇(n)`.
-/

namespace OMA.R_Erdos677_erdos_677_R2_H2_R1_H2_R2_H2_R2_H1_R1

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

private lemma P7_lt_of_le {A n n0 : ℕ} (hle : n ≤ n0)
    (h0 : A * P7 n0 < P7 (n0 + 7)) : A * P7 n < P7 (n + 7) := by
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
      have hmul : A * P7 k * P7 (k + 1) < P7 (k + 7) * P7 (k + 1) :=
        calc A * P7 k * P7 (k + 1)
            = A * P7 (k + 1) * P7 k := by ring
          _ < P7 (k + 8) * P7 k := Nat.mul_lt_mul_of_pos_right h0 hpk
          _ ≤ P7 (k + 7) * P7 (k + 1) := hstep
      exact lt_of_mul_lt_mul_right hmul (Nat.zero_le _)

private lemma ne_of_lt {A m n : ℕ} (hmn : n + 7 ≤ m) (h0 : A * P7 n < P7 (n + 7)) :
    ((m + 4 : ℕ) : ℤ) * (((m + 4 : ℕ) : ℤ) ^ 2 - 1) *
      (((m + 4 : ℕ) : ℤ) ^ 2 - 4) * (((m + 4 : ℕ) : ℤ) ^ 2 - 9) ≠
    (A : ℤ) * (((n + 4 : ℕ) : ℤ) * (((n + 4 : ℕ) : ℤ) ^ 2 - 1) *
      (((n + 4 : ℕ) : ℤ) ^ 2 - 4) * (((n + 4 : ℕ) : ℤ) ^ 2 - 9)) := by
  rw [f7_eq_P7 m, f7_eq_P7 n]
  intro heq
  have hnat : P7 m = A * P7 n := by exact_mod_cast heq
  have hle : P7 (n + 7) ≤ P7 m := P7_mono hmn
  omega

private lemma wrap_unit {A n0 m n : ℕ} (hmn : n + 7 ≤ m)
    (h0 : A * P7 n0 < P7 (n0 + 7))
    (hcase : n0 + 1 ≤ n →
      ((m + 4 : ℕ) : ℤ) * (((m + 4 : ℕ) : ℤ) ^ 2 - 1) *
        (((m + 4 : ℕ) : ℤ) ^ 2 - 4) * (((m + 4 : ℕ) : ℤ) ^ 2 - 9) ≠
      (A : ℤ) * (((n + 4 : ℕ) : ℤ) * (((n + 4 : ℕ) : ℤ) ^ 2 - 1) *
        (((n + 4 : ℕ) : ℤ) ^ 2 - 4) * (((n + 4 : ℕ) : ℤ) ^ 2 - 9))) :
    ((m + 4 : ℕ) : ℤ) * (((m + 4 : ℕ) : ℤ) ^ 2 - 1) *
      (((m + 4 : ℕ) : ℤ) ^ 2 - 4) * (((m + 4 : ℕ) : ℤ) ^ 2 - 9) ≠
    (A : ℤ) * (((n + 4 : ℕ) : ℤ) * (((n + 4 : ℕ) : ℤ) ^ 2 - 1) *
      (((n + 4 : ℕ) : ℤ) ^ 2 - 4) * (((n + 4 : ℕ) : ℤ) ^ 2 - 9)) := by
  by_cases hn : n0 + 1 ≤ n
  · exact hcase hn
  · exact ne_of_lt hmn (P7_lt_of_le (by omega) h0)


/-- Length 7, unit-denominator septics `A ∈ {2, 3, 4}` with exact proved lower bounds
`n ≥ 64, 38, 29`. -/
def H1 : Prop :=
  ∀ m n : ℕ, 6 ≤ n → n + 7 ≤ m → 5 * (m + 4) < 9 * (n + 4) →
    let M : ℕ := m + 4
    let N : ℕ := n + 4
    let fm : ℤ := (M : ℤ) * ((M : ℤ) ^ 2 - 1) * ((M : ℤ) ^ 2 - 4) * ((M : ℤ) ^ 2 - 9)
    let fn : ℤ := (N : ℤ) * ((N : ℤ) ^ 2 - 1) * ((N : ℤ) ^ 2 - 4) * ((N : ℤ) ^ 2 - 9)
    (64 ≤ n → M ^ 7 < 2 * N ^ 7 → fm ≠ 2 * fn) ∧
    (38 ≤ n → M ^ 7 < 3 * N ^ 7 → fm ≠ 3 * fn) ∧
    (29 ≤ n → M ^ 7 < 4 * N ^ 7 → fm ≠ 4 * fn)

/-- Length 7, unit-denominator septics `A ∈ {5, 6, 10}` with exact proved lower bounds
`n ≥ 24, 21, 15`. -/
def H2 : Prop :=
  ∀ m n : ℕ, 6 ≤ n → n + 7 ≤ m → 5 * (m + 4) < 9 * (n + 4) →
    let M : ℕ := m + 4
    let N : ℕ := n + 4
    let fm : ℤ := (M : ℤ) * ((M : ℤ) ^ 2 - 1) * ((M : ℤ) ^ 2 - 4) * ((M : ℤ) ^ 2 - 9)
    let fn : ℤ := (N : ℤ) * ((N : ℤ) ^ 2 - 1) * ((N : ℤ) ^ 2 - 4) * ((N : ℤ) ^ 2 - 9)
    (24 ≤ n → M ^ 7 < 5 * N ^ 7 → fm ≠ 5 * fn) ∧
    (21 ≤ n → M ^ 7 < 6 * N ^ 7 → fm ≠ 6 * fn) ∧
    (15 ≤ n → M ^ 7 < 10 * N ^ 7 → fm ≠ 10 * fn)

/-- Length 7, unit-denominator septics `A ∈ {12, 15, 20}` with exact proved lower bounds
`n ≥ 13, 12, 10`. -/
def H3 : Prop :=
  ∀ m n : ℕ, 6 ≤ n → n + 7 ≤ m → 5 * (m + 4) < 9 * (n + 4) →
    let M : ℕ := m + 4
    let N : ℕ := n + 4
    let fm : ℤ := (M : ℤ) * ((M : ℤ) ^ 2 - 1) * ((M : ℤ) ^ 2 - 4) * ((M : ℤ) ^ 2 - 9)
    let fn : ℤ := (N : ℤ) * ((N : ℤ) ^ 2 - 1) * ((N : ℤ) ^ 2 - 4) * ((N : ℤ) ^ 2 - 9)
    (13 ≤ n → M ^ 7 < 12 * N ^ 7 → fm ≠ 12 * fn) ∧
    (12 ≤ n → M ^ 7 < 15 * N ^ 7 → fm ≠ 15 * fn) ∧
    (10 ≤ n → M ^ 7 < 20 * N ^ 7 → fm ≠ 20 * fn)

/-- Length 7, unit-denominator septics `A ∈ {30, 60}` with exact proved lower bounds
`n ≥ 8, 6`. -/
def H4 : Prop :=
  ∀ m n : ℕ, 6 ≤ n → n + 7 ≤ m → 5 * (m + 4) < 9 * (n + 4) →
    let M : ℕ := m + 4
    let N : ℕ := n + 4
    let fm : ℤ := (M : ℤ) * ((M : ℤ) ^ 2 - 1) * ((M : ℤ) ^ 2 - 4) * ((M : ℤ) ^ 2 - 9)
    let fn : ℤ := (N : ℤ) * ((N : ℤ) ^ 2 - 1) * ((N : ℤ) ^ 2 - 4) * ((N : ℤ) ^ 2 - 9)
    (8 ≤ n → M ^ 7 < 30 * N ^ 7 → fm ≠ 30 * fn) ∧
    (6 ≤ n → M ^ 7 < 60 * N ^ 7 → fm ≠ 60 * fn)

theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos677_erdos_677_R2_H2_R1_H2_R2_H2_R2.H1 := by
  intro h1 h2 h3 h4 m n hn hmn hsl
  obtain ⟨c2, c3, c4⟩ := h1 m n hn hmn hsl
  obtain ⟨c5, c6, c10⟩ := h2 m n hn hmn hsl
  obtain ⟨c12, c15, c20⟩ := h3 m n hn hmn hsl
  obtain ⟨c30, c60⟩ := h4 m n hn hmn hsl
  exact ⟨
    fun h => wrap_unit hmn (by decide : 2 * P7 63 < P7 70) (fun hg => c2 hg h),
    fun h => wrap_unit hmn (by decide : 3 * P7 37 < P7 44) (fun hg => c3 hg h),
    fun h => wrap_unit hmn (by decide : 4 * P7 28 < P7 35) (fun hg => c4 hg h),
    fun h => wrap_unit hmn (by decide : 5 * P7 23 < P7 30) (fun hg => c5 hg h),
    fun h => wrap_unit hmn (by decide : 6 * P7 20 < P7 27) (fun hg => c6 hg h),
    fun h => wrap_unit hmn (by decide : 10 * P7 14 < P7 21) (fun hg => c10 hg h),
    fun h => wrap_unit hmn (by decide : 12 * P7 12 < P7 19) (fun hg => c12 hg h),
    fun h => wrap_unit hmn (by decide : 15 * P7 11 < P7 18) (fun hg => c15 hg h),
    fun h => wrap_unit hmn (by decide : 20 * P7 9 < P7 16) (fun hg => c20 hg h),
    fun h => wrap_unit hmn (by decide : 30 * P7 7 < P7 14) (fun hg => c30 hg h),
    fun h => c60 hn h
  ⟩

end OMA.R_Erdos677_erdos_677_R2_H2_R1_H2_R2_H2_R2_H1_R1
