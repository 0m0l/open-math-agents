import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R1_H3_R2_H2_R1_H2_R3
import Mathlib

/-!
# Step `H2` of the reduction `Erdos1052.erdos_1052.R2.H2.R1.H3.R2.H2.R1.H2.R3`

Every `p ≡ 2 (mod 3)` with an odd exponent makes `1 + p ^ e p` divisible by `3`, so
`3 ^ (filtered.card)` divides the sub-product, hence the full product; comparing the two
`3`-adic exponents gives the bound on the factorization.
-/

-- Credit: @TnzGit

private theorem pow_dvd_prod {P : Finset ℕ} {g : ℕ → ℕ} {p : ℕ}
    (hp : ∀ i ∈ P, p ∣ g i) : p ^ P.card ∣ ∏ i ∈ P, g i := by
  induction P using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    rw [Finset.card_insert_of_notMem hi, Finset.prod_insert hi, ← Nat.succ_eq_add_one,
      Nat.pow_succ, mul_comm (g i)]
    exact mul_dvd_mul (ih fun j hj => hp j (Finset.mem_insert_of_mem hj))
      (hp i (Finset.mem_insert_self i s))

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H2_R1_H3_R2_H2_R1_H2_R3.H2 := by
  intro P e
  have hprod : (∏ p ∈ P, (1 + p ^ e p)) ≠ 0 := by positivity
  have hd3 : ∀ p ∈ P.filter (fun p => p % 3 = 2 ∧ Odd (e p)), 3 ∣ 1 + p ^ e p := by
    intro p hp
    obtain ⟨_, h2, hm⟩ := Finset.mem_filter.mp hp
    obtain ⟨m, hmul⟩ := (odd_iff_exists_bit1 (α := ℕ)).2 hm
    rw [hmul, Nat.pow_add, Nat.pow_mul, Nat.pow_one]
    have hsq : p ^ 2 % 3 = 1 := by
      rw [Nat.pow_mod, h2]
    have hpow : (p ^ 2) ^ m % 3 = 1 := by
      rw [Nat.pow_mod, hsq]
      norm_num
    have hsum : (1 + (p ^ 2) ^ m * p) % 3 = 0 := by
      rw [Nat.add_mod, Nat.mul_mod, hpow, h2]
    exact Nat.dvd_of_mod_eq_zero hsum
  have hle : 3 ^ (P.filter (fun p => p % 3 = 2 ∧ Odd (e p))).card
      ∣ ∏ p ∈ P.filter (fun p => p % 3 = 2 ∧ Odd (e p)), (1 + p ^ e p) :=
    pow_dvd_prod hd3
  have hsub : P.filter (fun p => p % 3 = 2 ∧ Odd (e p)) ⊆ P :=
    @Finset.filter_subset ℕ (fun p => p % 3 = 2 ∧ Odd (e p)) _ P
  exact Iff.mp (Nat.Prime.pow_dvd_iff_le_factorization Nat.prime_three hprod)
    (Nat.dvd_trans hle (Finset.prod_dvd_prod_of_subset _ _ _ hsub))

