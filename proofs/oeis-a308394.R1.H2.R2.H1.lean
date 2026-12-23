import OMAReductions.R_oeis_a308394_R1_H2_R2

-- Step oeis-a308394.R1.H2.R2.H1: hypothesis H1 of reduction oeis-a308394.R1.H2.R2
-- H1 := ∀ r s h : ℕ, 1 < h → Even h → 0 < r → 0 < s → 3^r = 13*h+1 → 13^s = 3*h+1 →     r % 6 = 0 → s % 6 = 2 → 3*13*h = 2184
--
-- Proof: eliminating h gives 13^(s+1) = 3^(r+1) + 10. If r ≥ 7 then 3^8 ∣ 3^(r+1), so
-- 13^(s+1) ≡ 10 (mod 3^8), which forces s+1 ≡ 1461 (mod 2187). Since s+1 is odd, s+1 mod 8748
-- is 1461 or 5835, and modulo the prime 17497 (ord 13 = 8748, ord 3 = 729) the residue
-- 13^(s+1) - 10 is not a power of 3. So r ≤ 6, hence r = 6 and h = 56.

theorem OMA.solution : OMA.R_oeis_a308394_R1_H2_R2.H1 := by
  intro r s h _ _ hr _ e e' hr6 hs6
  have key : 13 ^ (s + 1) = 3 ^ (r + 1) + 10 := by
    rw [pow_succ, pow_succ, e, e']; ring
  by_cases hsmall : r ≤ 6
  · have r6 : r = 6 := by omega
    subst r6
    norm_num at e
    omega
  · exfalso
    obtain ⟨t, ht⟩ : ∃ t, r + 1 = 8 + t := ⟨r - 7, by omega⟩
    have fin0 : ∀ i < 54, ∀ j < 81, 13 ^ (2 * (81 * i + j) + 1) % 6561 = 10 →
        ((13 ^ (2 * (81 * i + j) + 1) + 17487) % 17497) ^ 729 % 17497 ≠ 1 := by
      decide +kernel
    have fin : ∀ k < 8748, k % 2 = 1 → 13 ^ k % 6561 = 10 →
        ((13 ^ k + 17487) % 17497) ^ 729 % 17497 ≠ 1 := by
      intro k hk hodd
      have := fin0 (k / 2 / 81) (by omega) (k / 2 % 81) (by omega)
      rwa [show 2 * (81 * (k / 2 / 81) + k / 2 % 81) + 1 = k by omega] at this
    have c1 : 13 ^ 8748 % 6561 = 1 := by decide +kernel
    have c2 : 13 ^ 8748 % 17497 = 1 := by decide +kernel
    have c3 : 3 ^ 729 % 17497 = 1 := by decide +kernel
    set n := s + 1 with hn
    have hk : n = 8748 * (n / 8748) + n % 8748 := (Nat.div_add_mod n 8748).symm
    have split : ∀ M : ℕ, 1 < M → 13 ^ 8748 % M = 1 → 13 ^ n % M = 13 ^ (n % 8748) % M := by
      intro M hM2 hM
      rw [hk, pow_add, pow_mul, Nat.mul_mod, Nat.pow_mod, hM, one_pow,
        Nat.one_mod_eq_one.mpr (by omega), one_mul, Nat.mod_mod, ← hk]
    have m1 : 13 ^ n % 6561 = 10 := by
      rw [key, ht, pow_add]
      norm_num [Nat.add_mod]
    have m2 : (3 ^ (r + 1)) % 17497 = (13 ^ n + 17487) % 17497 := by
      rw [key]; omega
    have m3 : (13 ^ n + 17487) % 17497 = (13 ^ (n % 8748) + 17487) % 17497 := by
      rw [Nat.add_mod, split 17497 (by norm_num) c2, ← Nat.add_mod]
    have m4 : ((3 ^ (r + 1)) % 17497) ^ 729 % 17497 = 1 := by
      rw [← Nat.pow_mod, ← pow_mul, mul_comm, pow_mul, Nat.pow_mod, c3, one_pow]
      exact Nat.one_mod_eq_one.mpr (by norm_num)
    have odd : n % 8748 % 2 = 1 := by omega
    exact fin (n % 8748) (Nat.mod_lt _ (by norm_num)) odd (by rw [← split 6561 (by norm_num) c1]; exact m1)
      (by rw [← m3, ← m2]; exact m4)
