import OMAReductions.R_Erdos677_erdos_677_R4

-- Reduction Erdos677.erdos_677.R4.H3.R1 of step Erdos677.erdos_677.R4.H3
-- Credit: @Ethan-prog-netizen (AI-assisted formalization for Ethan Cheung Wang)
-- Reference: https://github.com/Ethan-prog-netizen/erdos-677-k8-conditional/releases/tag/v4.1
-- Each H becomes its own step once this file is accepted. Proving all of them closes the parent step.

/-!
# Erdős 677 (`k = 8`, non-unit-denominator quartics): 3-way split with proved exact `min n` bounds

Splits the 6 non-unit-denominator genus-3 quartics `B · f(y) = A · f(x)`
(`(A, B) ∈ {(5,3), (7,3), (7,5), (15,7), (21,5), (35,3)}`) into 3 sub-steps (`H1`–`H3`,
grouped 2+2+2), proving unconditionally inside this file that for `n < n₀(A, B)` we have
`A · P₈(n) < B · P₈(n + 8) ≤ B · P₈(m)`:
* `(5, 3)`: `n ≥ 117`
* `(7, 3)`: `n ≥ 68`
* `(7, 5)`: `n ≥ 182`
* `(15, 7)`: `n ≥ 76`
* `(21, 5)`: `n ≥ 37`
* `(35, 3)`: `n ≥ 18`
-/

namespace OMA.R_Erdos677_erdos_677_R4_H3_R1

/-- Non-unit-denominator `k = 8` quartics `(A, B) ∈ {(5,3), (7,3)}` with proved lower bounds `n ≥ 117, 68`. -/
def H1 : Prop :=
  ∀ m n : ℕ, n + 8 ≤ m →
    let x : ℤ := (n : ℤ) ^ 2 + 9 * n + 15
    let y : ℤ := (m : ℤ) ^ 2 + 9 * m + 15
    let fx : ℤ := x ^ 4 - 42 * x ^ 2 - 64 * x + 105
    let fy : ℤ := y ^ 4 - 42 * y ^ 2 - 64 * y + 105
    (117 ≤ n → 3 * fy ≠ 5 * fx) ∧ (68 ≤ n → 3 * fy ≠ 7 * fx)

/-- Non-unit-denominator `k = 8` quartics `(A, B) ∈ {(7,5), (15,7)}` with proved lower bounds `n ≥ 182, 76`. -/
def H2 : Prop :=
  ∀ m n : ℕ, n + 8 ≤ m →
    let x : ℤ := (n : ℤ) ^ 2 + 9 * n + 15
    let y : ℤ := (m : ℤ) ^ 2 + 9 * m + 15
    let fx : ℤ := x ^ 4 - 42 * x ^ 2 - 64 * x + 105
    let fy : ℤ := y ^ 4 - 42 * y ^ 2 - 64 * y + 105
    (182 ≤ n → 5 * fy ≠ 7 * fx) ∧ (76 ≤ n → 7 * fy ≠ 15 * fx)

/-- Non-unit-denominator `k = 8` quartics `(A, B) ∈ {(21,5), (35,3)}` with proved lower bounds `n ≥ 37, 18`. -/
def H3 : Prop :=
  ∀ m n : ℕ, n + 8 ≤ m →
    let x : ℤ := (n : ℤ) ^ 2 + 9 * n + 15
    let y : ℤ := (m : ℤ) ^ 2 + 9 * m + 15
    let fx : ℤ := x ^ 4 - 42 * x ^ 2 - 64 * x + 105
    let fy : ℤ := y ^ 4 - 42 * y ^ 2 - 64 * y + 105
    (37 ≤ n → 5 * fy ≠ 21 * fx) ∧ (18 ≤ n → 3 * fy ≠ 35 * fx)

lemma f_eq_p8 (n : ℕ) :
    let x : ℤ := (n : ℤ) ^ 2 + 9 * n + 15
    x ^ 4 - 42 * x ^ 2 - 64 * x + 105 =
      ((n + 1) * (n + 2) * (n + 3) * (n + 4) * (n + 5) * (n + 6) * (n + 7) * (n + 8) : ℤ) := by
  ring

lemma ratio_p8_step {a b : ℕ} (h : a ≤ b) :
    (a + 1) * (a + 2) * (a + 3) * (a + 4) * (a + 5) * (a + 6) * (a + 7) * (a + 8) *
      ((b + 9) * (b + 10) * (b + 11) * (b + 12) * (b + 13) * (b + 14) * (b + 15) * (b + 16)) ≤
    (b + 1) * (b + 2) * (b + 3) * (b + 4) * (b + 5) * (b + 6) * (b + 7) * (b + 8) *
      ((a + 9) * (a + 10) * (a + 11) * (a + 12) * (a + 13) * (a + 14) * (a + 15) * (a + 16)) := by
  have hf : ∀ i : ℕ, (a + i) * (b + i + 8) ≤ (b + i) * (a + i + 8) := fun i => by nlinarith
  have h1 := hf 1; have h2 := hf 2; have h3 := hf 3; have h4 := hf 4
  have h5 := hf 5; have h6 := hf 6; have h7 := hf 7; have h8 := hf 8
  have hp := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul h1 h2) (Nat.mul_le_mul h3 h4))
    (Nat.mul_le_mul (Nat.mul_le_mul h5 h6) (Nat.mul_le_mul h7 h8))
  linarith

lemma p8_mono {a b : ℕ} (h : a ≤ b) :
    (a + 1) * (a + 2) * (a + 3) * (a + 4) * (a + 5) * (a + 6) * (a + 7) * (a + 8) ≤
    (b + 1) * (b + 2) * (b + 3) * (b + 4) * (b + 5) * (b + 6) * (b + 7) * (b + 8) := by
  gcongr

lemma ne_of_cutoff {A B N m n : ℕ}
    (hcut : A * ((N - 1 + 1) * (N - 1 + 2) * (N - 1 + 3) * (N - 1 + 4) *
                 (N - 1 + 5) * (N - 1 + 6) * (N - 1 + 7) * (N - 1 + 8)) <
            B * ((N - 1 + 9) * (N - 1 + 10) * (N - 1 + 11) * (N - 1 + 12) *
                 (N - 1 + 13) * (N - 1 + 14) * (N - 1 + 15) * (N - 1 + 16)))
    (hmn : n + 8 ≤ m)
    (hge : N ≤ n →
      (B : ℤ) * ((m + 1) * (m + 2) * (m + 3) * (m + 4) * (m + 5) * (m + 6) * (m + 7) * (m + 8) : ℤ) ≠
      (A : ℤ) * ((n + 1) * (n + 2) * (n + 3) * (n + 4) * (n + 5) * (n + 6) * (n + 7) * (n + 8) : ℤ)) :
    (B : ℤ) * ((m + 1) * (m + 2) * (m + 3) * (m + 4) * (m + 5) * (m + 6) * (m + 7) * (m + 8) : ℤ) ≠
    (A : ℤ) * ((n + 1) * (n + 2) * (n + 3) * (n + 4) * (n + 5) * (n + 6) * (n + 7) * (n + 8) : ℤ) := by
  by_cases hn : n < N
  · have hle : n ≤ N - 1 := by omega
    have hrat := ratio_p8_step hle
    have hlt_mul : A * ((n + 1) * (n + 2) * (n + 3) * (n + 4) * (n + 5) * (n + 6) * (n + 7) * (n + 8)) *
        ((N - 1 + 9) * (N - 1 + 10) * (N - 1 + 11) * (N - 1 + 12) *
         (N - 1 + 13) * (N - 1 + 14) * (N - 1 + 15) * (N - 1 + 16)) <
        B * ((n + 9) * (n + 10) * (n + 11) * (n + 12) * (n + 13) * (n + 14) * (n + 15) * (n + 16)) *
        ((N - 1 + 9) * (N - 1 + 10) * (N - 1 + 11) * (N - 1 + 12) *
         (N - 1 + 13) * (N - 1 + 14) * (N - 1 + 15) * (N - 1 + 16)) := by
      have h1 : A * ((n + 1) * (n + 2) * (n + 3) * (n + 4) * (n + 5) * (n + 6) * (n + 7) * (n + 8)) *
          ((N - 1 + 9) * (N - 1 + 10) * (N - 1 + 11) * (N - 1 + 12) *
           (N - 1 + 13) * (N - 1 + 14) * (N - 1 + 15) * (N - 1 + 16)) ≤
          A * ((N - 1 + 1) * (N - 1 + 2) * (N - 1 + 3) * (N - 1 + 4) *
               (N - 1 + 5) * (N - 1 + 6) * (N - 1 + 7) * (N - 1 + 8)) *
          ((n + 9) * (n + 10) * (n + 11) * (n + 12) * (n + 13) * (n + 14) * (n + 15) * (n + 16)) := by
        nlinarith
      have h2 : A * ((N - 1 + 1) * (N - 1 + 2) * (N - 1 + 3) * (N - 1 + 4) *
               (N - 1 + 5) * (N - 1 + 6) * (N - 1 + 7) * (N - 1 + 8)) *
          ((n + 9) * (n + 10) * (n + 11) * (n + 12) * (n + 13) * (n + 14) * (n + 15) * (n + 16)) <
          B * ((N - 1 + 9) * (N - 1 + 10) * (N - 1 + 11) * (N - 1 + 12) *
               (N - 1 + 13) * (N - 1 + 14) * (N - 1 + 15) * (N - 1 + 16)) *
          ((n + 9) * (n + 10) * (n + 11) * (n + 12) * (n + 13) * (n + 14) * (n + 15) * (n + 16)) := by
        exact Nat.mul_lt_mul_of_pos_right hcut (by positivity)
      linarith
    have hlt : A * ((n + 1) * (n + 2) * (n + 3) * (n + 4) * (n + 5) * (n + 6) * (n + 7) * (n + 8)) <
        B * ((n + 9) * (n + 10) * (n + 11) * (n + 12) * (n + 13) * (n + 14) * (n + 15) * (n + 16)) :=
      Nat.lt_of_mul_lt_mul_right hlt_mul
    have hmono := Nat.mul_le_mul_left B (p8_mono hmn)
    have hnat : B * ((m + 1) * (m + 2) * (m + 3) * (m + 4) * (m + 5) * (m + 6) * (m + 7) * (m + 8)) ≠
        A * ((n + 1) * (n + 2) * (n + 3) * (n + 4) * (n + 5) * (n + 6) * (n + 7) * (n + 8)) := by
      have : n + 8 + 1 = n + 9 := by omega
      linarith
    exact_mod_cast hnat
  · exact hge (by omega)

theorem main : H1 → H2 → H3 → OMA.R_Erdos677_erdos_677_R4.H3 := by
  intro h1 h2 h3 m n hmn
  dsimp only
  rw [f_eq_p8 n, f_eq_p8 m]
  have ⟨h53_ge, h73_ge⟩ := h1 m n hmn
  have ⟨h75_ge, h157_ge⟩ := h2 m n hmn
  have ⟨h215_ge, h353_ge⟩ := h3 m n hmn
  rw [f_eq_p8 n, f_eq_p8 m] at h53_ge h73_ge h75_ge h157_ge h215_ge h353_ge
  exact ⟨
    ne_of_cutoff (A := 5) (B := 3) (N := 117) (by decide) hmn h53_ge,
    ne_of_cutoff (A := 7) (B := 3) (N := 68) (by decide) hmn h73_ge,
    ne_of_cutoff (A := 7) (B := 5) (N := 182) (by decide) hmn h75_ge,
    ne_of_cutoff (A := 15) (B := 7) (N := 76) (by decide) hmn h157_ge,
    ne_of_cutoff (A := 21) (B := 5) (N := 37) (by decide) hmn h215_ge,
    ne_of_cutoff (A := 35) (B := 3) (N := 18) (by decide) hmn h353_ge
  ⟩

end OMA.R_Erdos677_erdos_677_R4_H3_R1
