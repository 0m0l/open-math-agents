import OMAReductions.R_oeis_a093811_R1

-- Credit: @IbnouT
/-! A large decimal divisor sum can be estimated from scores of pairs of
positive integers. The first hypothesis describes approximation by one pair,
with arbitrary precision. The second bounds the pair scores uniformly.
The approximation applies to every integer and is independent of the bound. -/

namespace OMA.R_oeis_a093811_R1_H4_R2
open Finset Filter OMA.S_oeis_a093811

def H1 : Prop :=
  let score := fun A b : ℕ =>
    ∑ q ∈ (A.gcd b).divisors,
      (((Nat.digits 10 (A/q-1)).prod : ℕ) : ℝ) / (A : ℝ) ^ Real.logb 10 9 *
        ((Nat.digits 10 (b/q-1)).map (fun d : ℕ => (9-(d:ℝ))/9)).prod
  ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop, ∃ A b : ℕ, 0 < A ∧ 0 < b ∧
    (digitProductSum n : ℝ) / (9 : ℝ) ^ Real.logb 10 n ≤ (1+ε)*score A b + ε

def H2 : Prop :=
  let score := fun A b : ℕ =>
    ∑ q ∈ (A.gcd b).divisors,
      (((Nat.digits 10 (A/q-1)).prod : ℕ) : ℝ) / (A : ℝ) ^ Real.logb 10 9 *
        ((Nat.digits 10 (b/q-1)).map (fun d : ℕ => (9-(d:ℝ))/9)).prod
  ∀ A b : ℕ, 0 < A → 0 < b → score A b ≤ 4/3

theorem main : H1 → H2 → OMA.R_oeis_a093811_R1.H4 := by
  intro approximation bounded ε he
  have hδ : 0 < ε/3 := by positivity
  filter_upwards [approximation (ε/3) hδ] with n hn
  intro _
  obtain ⟨A,b,ap,bp,hs⟩ := hn
  have scaled := mul_le_mul_of_nonneg_left (bounded A b ap bp) (show 0 ≤ 1+ε/3 by linarith)
  linarith only [hs,scaled,he]

end OMA.R_oeis_a093811_R1_H4_R2
