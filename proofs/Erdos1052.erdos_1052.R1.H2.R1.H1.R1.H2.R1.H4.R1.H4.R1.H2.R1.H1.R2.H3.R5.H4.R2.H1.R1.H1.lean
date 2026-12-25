import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R2_H3_R5_H4_R2_H1_R1

-- Credit: @para1lel
/-
If v₁₉(n) is an odd multiple of 8192, the unitary divisor sum forces
q = 9509784532697089, then 269, and finally 3² to divide 2n.
This contradicts the uniqueness of 19 as a repeated odd prime.

The factor q is listed at https://factordb.com/api?query=19%5E8192%2B1 .
The sibling proof below also uses q and the Lucas witness 31, with a different
contradiction via 5². Both numerical facts are certified here in the kernel.
https://github.com/lefttosolve2/open-math-agents/blob/a6c6531b52b94dfd7533d2b6298dcf985cf13b59/proofs/Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H4.R1.H4.R1.H2.R1.H1.R2.H3.R5.H4.R2.H2.R1.H1.lean
-/

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R2_H3_R5_H4_R2_H1_R1
  (ud_pow_add_one_dvd chain_step square_kill)

private def residue (m : ℕ) : ℕ → ℕ → ℕ → ℕ
  | 0, a, e => a ^ e % m
  | k + 1, a, e => a ^ (e % 2) * residue m k (a * a % m) (e / 2) % m

private lemma residue_eq (m k a e : ℕ) : residue m k a e = a ^ e % m := by
  induction k generalizing a e with
  | zero => rfl
  | succ k ih =>
      rw [residue, ih, ← Nat.pow_mod, Nat.mul_mod_mod, ← pow_two, ← pow_mul,
        ← pow_add, Nat.mod_add_div]

private lemma witness (e : ℕ) :
    ((31 : ℕ) : ZMod 9509784532697089) ^ e = 1 ↔
      residue 9509784532697089 54 31 e = 1 := by
  rw [← Nat.cast_pow, ← Nat.cast_one, ZMod.natCast_eq_natCast_iff', residue_eq]

private lemma large_prime : Nat.Prime 9509784532697089 := by
  apply lucas_primality _ ((31 : ℕ) : ZMod 9509784532697089)
  · rw [witness]
    decide +kernel
  · intro p hp hd
    have factors : 9509784532697089 - 1 = 2 ^ 14 * (3 ^ 5 * (191 * (631 * 19819))) := by
      decide
    rw [factors] at hd
    simp only [hp.dvd_mul, hp.prime.dvd_pow_iff_dvd (by decide : 14 ≠ 0),
      hp.prime.dvd_pow_iff_dvd (by decide : 5 ≠ 0)] at hd
    rcases hd with h | h | h | h | h <;>
      rw [(Nat.prime_dvd_prime_iff_eq hp (by norm_num)).mp h, Ne, witness] <;>
      decide +kernel

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R2_H3_R5_H4_R2_H1_R1.H1 := by
  refine ⟨0, ?_⟩
  intro n hn hs he _ _ _ _ _
  have mem : 19 ∈ n.primeFactors :=
    Nat.mem_primeFactors.mpr ⟨by norm_num,
      (dvd_pow_self 19 (by decide : 2 ≠ 0)).trans ((hs 19).mpr rfl).2.2, hn.2.ne'⟩
  have factor : 9509784532697089 ∣ 19 ^ 8192 + 1 := by
    apply Nat.dvd_of_mod_eq_zero
    rw [Nat.add_mod, ← residue_eq 9509784532697089 14 19 8192]
    decide +kernel
  have hq := factor.trans (ud_pow_add_one_dvd (K := 8192) hn mem he)
  have h269 : 269 ∣ 2 * n :=
    (by decide : 269 ∣ 9509784532697089 + 1).trans
      (chain_step hn hs large_prime (by decide) (by decide) hq)
  have h270 := chain_step hn hs (by norm_num : Nat.Prime 269) (by decide) (by decide) h269
  exact (square_kill hs Nat.prime_three (by decide) (by decide)
    ((by decide : 3 ^ 2 ∣ 269 + 1).trans h270)).elim
