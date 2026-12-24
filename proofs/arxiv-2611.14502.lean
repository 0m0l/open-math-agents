import OMAStatements.S_arxiv_2611_14502

-- Proof (Doğa Özden and Claude) of Proposition 6.2 of arXiv:2611.14502 (Sebbar–Besrour).
-- Write n = ap + b with 0 ≤ b < p. Lucas: binom(2n,n) ≡ binom(2b,b) binom(2a,a) if b ≤ r and
-- ≡ 0 if b > r (then (2n) mod p = 2b - p < b). Fermat: 16^{ap+b} = 16^a 16^b in F_p. Lemma 6.1:
-- binom(2b,b) = (-4)^b binom(r,b) in F_p for b ≤ r, since 2r = -1 there. So
-- a_{ap+b} = binom(r,b)^2 a_a, the coefficient of λ^n in H_p(λ) F(λ^p).

namespace OMA.P2611_14502

open OMA.S_arxiv_2611_14502 Finset

theorem main_proof (p : ℕ) (hp : p.Prime) (h5 : 5 ≤ p) :
    F p = (H p : PowerSeries (ZMod p)) * Fpow p := by
  have := Fact.mk hp
  set r := (p - 1) / 2 with hr_def
  have hodd : p % 2 = 1 := by
    rcases Nat.mod_two_eq_zero_or_one p with h | h
    · exfalso
      have := hp.eq_one_or_self_of_dvd 2 (Nat.dvd_of_mod_eq_zero h)
      omega
    · exact h
  have h2r : 2 * r + 1 = p := by omega
  have hcast0 : ∀ m : ℕ, 0 < m → m < p → (m : ZMod p) ≠ 0 := by
    intro m hm hmp h
    rw [CharP.cast_eq_zero_iff (ZMod p) p] at h
    have := Nat.le_of_dvd hm h
    omega
  have hrel : (2 : ZMod p) * (r : ZMod p) + 1 = 0 := by
    have : ((2 * r + 1 : ℕ) : ZMod p) = 0 := by rw [h2r]; exact ZMod.natCast_self p
    exact_mod_cast this
  have h2 : (2 : ZMod p) ≠ 0 := by exact_mod_cast hcast0 2 (by norm_num) (by omega)
  have h16 : (16 : ZMod p) ≠ 0 := by
    rw [show (16 : ZMod p) = 2 ^ 4 by norm_num]; exact pow_ne_zero _ h2
  -- Lemma 6.1 in the form binom(2b,b) = (-4)^b binom(r,b) in F_p
  have hCB : ∀ b, b ≤ r →
      ((b.centralBinom : ℕ) : ZMod p) = (-4) ^ b * ((r.choose b : ℕ) : ZMod p) := by
    intro b
    induction b with
    | zero => intro _; simp
    | succ k ih =>
      intro hk
      have hk1 : ((k + 1 : ℕ) : ZMod p) ≠ 0 := hcast0 (k + 1) (by omega) (by omega)
      apply mul_left_cancel₀ hk1
      have hc1 := congrArg (fun n : ℕ => (n : ZMod p)) (Nat.succ_mul_centralBinom_succ k)
      have hc2 := congrArg (fun n : ℕ => (n : ZMod p)) (Nat.choose_succ_right_eq r k)
      simp only [Nat.cast_mul, Nat.cast_add, Nat.cast_one, Nat.cast_ofNat] at hc1 hc2
      rw [Nat.cast_sub (by omega)] at hc2
      push_cast at hc1 hc2 ⊢
      rw [hc1, ih (by omega), pow_succ]
      linear_combination 4 * (-4 : ZMod p) ^ k * hc2 + 2 * (-4 : ZMod p) ^ k *
        ((r.choose k : ℕ) : ZMod p) * hrel
  have hL : ∀ m k : ℕ, ((m.choose k : ℕ) : ZMod p) =
      (((m % p).choose (k % p) : ℕ) : ZMod p) * (((m / p).choose (k / p) : ℕ) : ZMod p) := by
    intro m k
    rw [← Nat.cast_mul]
    exact (ZMod.natCast_eq_natCast_iff _ _ _).mpr Choose.choose_modEq_choose_mod_mul_choose_div_nat
  have hHc : ∀ k, (H p).coeff k = ((r.choose k : ℕ) : ZMod p) ^ 2 := by
    intro k
    simp only [H, ← hr_def, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul_X_pow]
    rw [Finset.sum_ite_eq]
    split_ifs with h
    · rfl
    · rw [Finset.mem_range, not_lt] at h
      rw [Nat.choose_eq_zero_of_lt (by omega)]; simp
  ext n
  set b := n % p with hb
  set a := n / p with ha
  have hbp : b < p := Nat.mod_lt _ hp.pos
  have hn : n = b + p * a := (Nat.mod_add_div n p).symm
  have hpow : (16 : ZMod p) ^ n = 16 ^ b * 16 ^ a := by
    rw [hn, pow_add, pow_mul, ZMod.pow_card]
  have hRHS : PowerSeries.coeff n ((H p : PowerSeries (ZMod p)) * Fpow p) =
      ((r.choose b : ℕ) : ZMod p) ^ 2 * coeffF p a := by
    rw [PowerSeries.coeff_mul, Finset.sum_eq_single (b, n - b)]
    · have hd : p ∣ n - b := ⟨a, by omega⟩
      have hq : (n - b) / p = a := by
        rw [show n - b = p * a by omega, Nat.mul_div_cancel_left _ hp.pos]
      simp only [Polynomial.coeff_coe, hHc, Fpow, PowerSeries.coeff_mk, if_pos hd, hq]
    · rintro ⟨i, j⟩ hij hne
      rw [Finset.HasAntidiagonal.mem_antidiagonal] at hij
      simp only [Polynomial.coeff_coe, hHc, Fpow, PowerSeries.coeff_mk]
      by_cases hj : p ∣ j
      · rw [if_pos hj]
        by_cases hi : i ≤ r
        · exfalso
          obtain ⟨c, rfl⟩ := hj
          have hip : i < p := by omega
          have : n % p = i := by
            rw [← hij, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hip]
          apply hne
          simp only [Prod.mk.injEq]
          omega
        · rw [Nat.choose_eq_zero_of_lt (by omega)]; simp
      · rw [if_neg hj]; simp
    · intro h
      exact absurd (Finset.HasAntidiagonal.mem_antidiagonal.2 (show b + (n - b) = n by omega)) h
  rw [hRHS]
  simp only [F, PowerSeries.coeff_mk, coeffF, Nat.centralBinom]
  rw [hL (2 * n) n, ← hb, ← ha, hpow]
  by_cases hbr : b ≤ r
  · have h2n : 2 * n = 2 * b + p * (2 * a) := by rw [hn]; ring
    have hm : (2 * n) % p = 2 * b := by
      rw [h2n, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]
    have hd : (2 * n) / p = 2 * a := by
      rw [h2n, Nat.add_mul_div_left _ _ hp.pos, Nat.div_eq_of_lt (by omega), zero_add]
    rw [hm, hd]
    have hcb := hCB b hbr
    rw [Nat.centralBinom] at hcb
    rw [hcb]
    have h4 : ((-4 : ZMod p) ^ b) ^ 2 = 16 ^ b := by
      rw [← pow_mul, mul_comm, pow_mul]; norm_num
    have h16b : (16 : ZMod p) ^ b ≠ 0 := pow_ne_zero _ h16
    rw [mul_inv]
    field_simp
    rw [h4]
    ring
  · have h2n : 2 * n = (2 * b - p) + p * (2 * a + 1) := by rw [hn]; ring_nf; omega
    have hm : (2 * n) % p = 2 * b - p := by
      rw [h2n, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]
    rw [hm, Nat.choose_eq_zero_of_lt (by omega : 2 * b - p < b),
      Nat.choose_eq_zero_of_lt (by omega : r < b)]
    simp

end OMA.P2611_14502

theorem OMA.solution : type_of% @OMA.S_arxiv_2611_14502.main :=
  fun p hp h5 => OMA.P2611_14502.main_proof p hp h5
