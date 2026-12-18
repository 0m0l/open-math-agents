import OMAStatements.S_arxiv_2611_14502
import Mathlib

namespace OMA.P_arxiv_2611_14502

open OMA.S_arxiv_2611_14502

lemma lucas_cb (p : ℕ) [hp : Fact p.Prime] (m k : ℕ) (hk : k < p) :
    (((p * m + k).centralBinom : ℕ) : ZMod p) =
      if 2 * k < p then ((k.centralBinom : ℕ) : ZMod p) * ((m.centralBinom : ℕ) : ZMod p)
      else 0 := by
  have hp0 : 0 < p := hp.out.pos
  have hL := (ZMod.natCast_eq_natCast_iff _ _ _).2
    (Choose.choose_modEq_choose_mod_mul_choose_div_nat (n := 2 * (p * m + k)) (k := p * m + k)
      (p := p))
  rw [Nat.centralBinom_eq_two_mul_choose, hL]
  have e2 : (p * m + k) % p = k := by
    rw [add_comm, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hk]
  have e3 : (p * m + k) / p = m := by
    rw [add_comm, Nat.add_mul_div_left _ _ hp0, Nat.div_eq_of_lt hk, zero_add]
  rw [e2, e3]
  split_ifs with h
  · have e0 : 2 * (p * m + k) = 2 * k + p * (2 * m) := by ring
    rw [e0, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt h, Nat.add_mul_div_left _ _ hp0,
      Nat.div_eq_of_lt h, zero_add, Nat.centralBinom_eq_two_mul_choose,
      Nat.centralBinom_eq_two_mul_choose]
    push_cast
    ring
  · have e0 : 2 * (p * m + k) = (2 * k - p) + p * (2 * m + 1) := by
      have e4 : p * (2 * m + 1) = 2 * (p * m) + p := by ring
      rw [e4]; generalize p * m = q; omega
    have hlt : 2 * k - p < p := by omega
    rw [e0, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hlt,
      Nat.choose_eq_zero_of_lt (by omega : 2 * k - p < k)]
    simp

lemma two_r_succ (p : ℕ) [hp : Fact p.Prime] (h5 : 5 ≤ p) : 2 * ((p - 1) / 2) + 1 = p := by
  have := hp.out.eq_two_or_odd
  omega

lemma key (p : ℕ) [hp : Fact p.Prime] (h5 : 5 ≤ p) :
    ∀ k : ℕ, k ≤ (p - 1) / 2 →
      (4 : ZMod p) ^ k * ((((p - 1) / 2).choose k : ℕ) : ZMod p) =
        (-1) ^ k * ((k.centralBinom : ℕ) : ZMod p) := by
  have hr := two_r_succ p h5
  set r := (p - 1) / 2 with hrdef
  have h3 : (2 * (r : ZMod p) + 1) = 0 := by
    have : ((2 * r + 1 : ℕ) : ZMod p) = 0 := by rw [hr]; exact ZMod.natCast_self p
    exact_mod_cast this
  intro k
  induction k with
  | zero => intro _; simp
  | succ k ih =>
    intro hk
    have IH := ih (by omega)
    have hk1 : ((k + 1 : ℕ) : ZMod p) ≠ 0 := by
      rw [Ne, ZMod.natCast_eq_zero_iff]
      intro hd
      have := Nat.le_of_dvd (by omega) hd
      omega
    have h1 : ((r.choose (k + 1) : ℕ) : ZMod p) * ((k : ZMod p) + 1) =
        ((r.choose k : ℕ) : ZMod p) * ((r : ZMod p) - k) := by
      have := Nat.choose_succ_right_eq r k
      have h' : ((r.choose (k + 1) * (k + 1) : ℕ) : ZMod p) =
          ((r.choose k * (r - k) : ℕ) : ZMod p) := by rw [this]
      push_cast [Nat.cast_sub (show k ≤ r by omega)] at h'
      exact h'
    have h2 : ((k : ZMod p) + 1) * (((k + 1).centralBinom : ℕ) : ZMod p) =
        2 * (2 * k + 1) * ((k.centralBinom : ℕ) : ZMod p) := by
      have := congrArg (Nat.cast : ℕ → ZMod p) (Nat.succ_mul_centralBinom_succ k)
      push_cast at this
      exact this
    apply mul_right_cancel₀ hk1
    push_cast
    linear_combination (4 : ZMod p) ^ (k + 1) * h1 - (-1 : ZMod p) ^ (k + 1) * h2 +
      4 * ((r : ZMod p) - k) * IH + 2 * (-1 : ZMod p) ^ k * ((k.centralBinom : ℕ) : ZMod p) * h3

lemma sixteen_ne (p : ℕ) [hp : Fact p.Prime] (h5 : 5 ≤ p) : (16 : ZMod p) ≠ 0 := by
  intro h
  have h' : ((16 : ℕ) : ZMod p) = 0 := by exact_mod_cast h
  rw [ZMod.natCast_eq_zero_iff] at h'
  have : p ∣ 2 ^ 4 := by norm_num; exact h'
  have := Nat.le_of_dvd (by norm_num) (hp.out.dvd_of_dvd_pow this)
  omega

lemma key_sq (p : ℕ) [hp : Fact p.Prime] (h5 : 5 ≤ p) (k : ℕ) (hk : k ≤ (p - 1) / 2) :
    ((((p - 1) / 2).choose k : ℕ) : ZMod p) ^ 2 =
      ((k.centralBinom : ℕ) : ZMod p) ^ 2 * ((16 : ZMod p) ^ k)⁻¹ := by
  have h := key p h5 k hk
  have h16 : (16 : ZMod p) ^ k ≠ 0 := pow_ne_zero _ (sixteen_ne p h5)
  rw [eq_mul_inv_iff_mul_eq₀ h16]
  have e : (16 : ZMod p) ^ k = ((4 : ZMod p) ^ k) ^ 2 := by
    rw [← pow_mul, mul_comm, pow_mul]; norm_num
  rw [e]
  calc _ = ((4 : ZMod p) ^ k * ((((p - 1) / 2).choose k : ℕ) : ZMod p)) ^ 2 := by ring
    _ = ((-1 : ZMod p) ^ k * ((k.centralBinom : ℕ) : ZMod p)) ^ 2 := by rw [h]
    _ = _ := by rw [mul_pow, ← pow_mul, mul_comm k 2, pow_mul, neg_one_sq, one_pow, one_mul]

lemma H_coeff (p i : ℕ) :
    (H p).coeff i = if i ≤ (p - 1) / 2 then ((((p - 1) / 2).choose i : ℕ) : ZMod p) ^ 2 else 0 := by
  rw [H, Polynomial.finsetSum_coeff]
  simp only [Polynomial.coeff_C_mul_X_pow]
  rw [Finset.sum_ite_eq]
  simp only [Finset.mem_range, Nat.lt_succ_iff]

theorem solution_main : type_of% @OMA.S_arxiv_2611_14502.main := by
  intro p hpp h5
  have : Fact p.Prime := ⟨hpp⟩
  have hp0 : 0 < p := hpp.pos
  have hr := two_r_succ p h5
  ext n
  set k := n % p with hkdef
  set m := n / p with hmdef
  have hkp : k < p := Nat.mod_lt _ hp0
  have hn : n = p * m + k := (Nat.div_add_mod n p).symm
  rw [PowerSeries.coeff_mul, F, PowerSeries.coeff_mk]
  rw [Finset.sum_eq_single_of_mem (k, p * m) (by rw [Finset.HasAntidiagonal.mem_antidiagonal]; omega)]
  · rw [Polynomial.coeff_coe, H_coeff, Fpow, PowerSeries.coeff_mk,
      if_pos (dvd_mul_right p m), Nat.mul_div_cancel_left m hp0, hn, coeffF, lucas_cb p m k hkp]
    have e16 : (16 : ZMod p) ^ (p * m + k) = (16 : ZMod p) ^ m * (16 : ZMod p) ^ k := by
      rw [pow_add, pow_mul, ZMod.pow_card]
    rw [e16]
    by_cases hk : k ≤ (p - 1) / 2
    · rw [if_pos (by omega), if_pos hk, key_sq p h5 k hk, coeffF, mul_inv]
      ring
    · rw [if_neg (by omega), if_neg hk]
      simp
  · rintro ⟨i, j⟩ hij hne
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at hij
    simp only at hij
    rw [Polynomial.coeff_coe, H_coeff, Fpow, PowerSeries.coeff_mk]
    by_cases h1 : i ≤ (p - 1) / 2
    · by_cases h2 : p ∣ j
      · exfalso
        obtain ⟨j', rfl⟩ := h2
        have hip : i < p := by omega
        have e1 : n % p = i := by
          rw [← hij, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hip]
        have e2 : n / p = j' := by
          rw [← hij, Nat.add_mul_div_left _ _ hp0, Nat.div_eq_of_lt hip, zero_add]
        apply hne
        rw [hkdef, hmdef, e1, e2]
      · rw [if_neg h2, mul_zero]
    · rw [if_neg h1, zero_mul]

end OMA.P_arxiv_2611_14502

theorem OMA.solution : type_of% @OMA.S_arxiv_2611_14502.main :=
  OMA.P_arxiv_2611_14502.solution_main
