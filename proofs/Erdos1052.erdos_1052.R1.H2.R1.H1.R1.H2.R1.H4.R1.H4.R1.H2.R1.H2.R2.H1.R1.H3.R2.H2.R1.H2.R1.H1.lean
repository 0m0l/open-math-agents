import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R2_H1_R1_H3_R2_H2_R1_H2_R1
import Mathlib

/-!
# Proof of `Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H4.R1.H4.R1.H2.R1.H2.R2.H1.R1.H3.R2.H2.R1.H2.R1.H1`

Divisibility `132287621890049 ∣ 41 ^ 65536 + 1` combined with `ud_pow_add_one_dvd` and
`ledger3_kill` eliminates the `n.factorization 41 % 131072 = 65536` branch.
-/

private def sq16 (x m : ℕ) : ℕ → ℕ
  | 0 => x % m
  | k + 1 => (sq16 x m k * sq16 x m k) % m

private lemma sq16_eq (x m : ℕ) : ∀ k : ℕ, sq16 x m k = x ^ (2 ^ k) % m
  | 0 => by simp [sq16]
  | k + 1 => by
    rw [sq16, sq16_eq x m k, ← Nat.mul_mod, ← sq, ← pow_mul, ← pow_succ]

private lemma dvd_41_65536 : 132287621890049 ∣ 41 ^ 65536 + 1 := by
  apply Nat.dvd_of_mod_eq_zero
  rw [show (65536 : ℕ) = 2 ^ 16 by decide, Nat.add_mod, ← sq16_eq]
  decide +kernel

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R2_H1_R1_H3_R2_H2_R1_H2_R1.H1 := by
  refine ⟨0, ?_⟩
  intro n hn hS hc _ _ ha
  intros
  have hn0 : n ≠ 0 := hn.2.ne'
  have h41sq : 41 ^ 2 ∣ n := ((hS 41).mpr rfl).2.2
  have hzmem : 41 ∈ n.primeFactors :=
    Nat.mem_primeFactors.mpr ⟨by norm_num, (dvd_pow_self 41 (by decide)).trans h41sq, hn0⟩
  have hK : n.factorization 41 % (2 * 65536) = 65536 := hc
  have hd := dvd_41_65536.trans (OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R2_H1_R1_H3_R2_H2_R1_H2_R1.ud_pow_add_one_dvd hn hzmem hK)
  exact False.elim (OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R2_H1_R1_H3_R2_H2_R1_H2_R1.ledger3_kill hn hS (by norm_num) (by norm_num) ha hd
    (by norm_num) (by norm_num) (by norm_num) (by norm_num))
