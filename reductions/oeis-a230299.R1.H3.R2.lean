import OMAReductions.R_oeis_a230299_R1

/-!
Reduction of `oeis-a230299.R1.H3` into two sub-hypotheses:
- `H1`: Adjacent-pair coalescence of consecutive multiples of 9 in
  `Finset.Ico (10^k) (10^k + 9*k)` implies simultaneous confluence to a single
  common target `y`.
- `H2`: Cofinal double-carry alignment — for every `K`, there exists `k ≥ K`
  (`1 ≤ k`) such that every adjacent pair `(x, x + 9)` of multiples of 9 in
  `Finset.Ico (10^k) (10^k + 9*k)` eventually reaches a shifted pair `(u, u + 9)`
  lying in the exact double-carry collision zone `91 ≤ u % 100` and
  `(u / 100) % 10 < 9`.

In the double-carry zone, adding 9 triggers exactly two carries (units to tens
and tens to hundreds, with no carry out of the hundreds place), reducing the
decimal digit sum by exactly 9 and forcing `digitAdd u = digitAdd (u + 9)` in
one step.
-/

namespace OMA.R_oeis_a230299_R1_H3_R2
open OMA.S_oeis_a230299

def H1 : Prop :=
  ∀ k : ℕ, 1 ≤ k →
    (∀ x ∈ Finset.Ico (10^k) (10^k + 9*k), (9 ∣ x) → (x + 9 < 10^k + 9*k) →
      ∃ i j : ℕ, digitAdd^[i] x = digitAdd^[j] (x + 9)) →
    ∃ y : ℕ, ∀ x ∈ Finset.Ico (10^k) (10^k + 9*k), (9 ∣ x) → ∃ j : ℕ, digitAdd^[j] x = y

def H2 : Prop :=
  ∀ K : ℕ, ∃ k ≥ K, 1 ≤ k ∧
    ∀ x ∈ Finset.Ico (10^k) (10^k + 9*k), (9 ∣ x) → (x + 9 < 10^k + 9*k) →
      ∃ i j : ℕ,
        digitAdd^[j] (x + 9) = digitAdd^[i] x + 9 ∧
        91 ≤ digitAdd^[i] x % 100 ∧
        (digitAdd^[i] x / 100) % 10 < 9

lemma digits_sum_step (n : ℕ) (hn : 0 < n) :
    (Nat.digits 10 n).sum = n % 10 + (Nat.digits 10 (n / 10)).sum := by
  rw [Nat.digits_def' (by decide : 1 < 10) hn, List.sum_cons]

lemma digits_sum_mod1000 (u : ℕ) :
    (Nat.digits 10 u).sum =
      u % 10 + (u / 10) % 10 + (u / 100) % 10 + (Nat.digits 10 (u / 1000)).sum := by
  rcases Nat.eq_zero_or_pos u with rfl | hu0
  · simp [Nat.digits_zero]
  rw [digits_sum_step u hu0]
  rcases Nat.eq_zero_or_pos (u / 10) with hu1 | hu1
  · have h100 : u / 100 = 0 := by omega
    have h1000 : u / 1000 = 0 := by omega
    rw [hu1, h100, h1000, Nat.digits_zero]
    simp
  rw [digits_sum_step (u / 10) hu1]
  have hdiv100 : u / 10 / 10 = u / 100 := by omega
  rw [hdiv100]
  rcases Nat.eq_zero_or_pos (u / 100) with hu2 | hu2
  · have h1000 : u / 1000 = 0 := by omega
    rw [hu2, h1000, Nat.digits_zero]
    simp
  rw [digits_sum_step (u / 100) hu2]
  have hdiv1000 : u / 100 / 10 = u / 1000 := by omega
  rw [hdiv1000]
  omega

lemma double_carry_sum {u : ℕ} (hd : 91 ≤ u % 100) (hh : (u / 100) % 10 < 9) :
    (Nat.digits 10 u).sum = (Nat.digits 10 (u + 9)).sum + 9 := by
  rw [digits_sum_mod1000 u, digits_sum_mod1000 (u + 9)]
  have hq : (u + 9) / 1000 = u / 1000 := by omega
  rw [hq]
  omega

lemma double_carry_coalesce {u : ℕ} (hd : 91 ≤ u % 100) (hh : (u / 100) % 10 < 9) :
    digitAdd u = digitAdd (u + 9) := by
  have hs := double_carry_sum hd hh
  unfold digitAdd
  omega

theorem main : H1 → H2 → OMA.R_oeis_a230299_R1.H3 := by
  intro h₁ h₂ K
  obtain ⟨k, hk, hk1, hadj⟩ := h₂ K
  refine ⟨k, hk, h₁ k hk1 ?_⟩
  intro x hx h9 hlt
  obtain ⟨i, j, heq, hd, hh⟩ := hadj x hx h9 hlt
  refine ⟨i + 1, j + 1, ?_⟩
  rw [Function.iterate_succ_apply', Function.iterate_succ_apply', heq]
  exact double_carry_coalesce hd hh

end OMA.R_oeis_a230299_R1_H3_R2
