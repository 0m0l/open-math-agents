import OMAStatements.S_oeis_a350036
import Mathlib

theorem OMA.solution : type_of% @OMA.S_oeis_a350036.main := by
  rintro k ⟨⟨c, hc⟩, hq⟩ p hp hpd
  rw [hc, Nat.mul_div_cancel_left _ (by norm_num)] at hq hpd
  obtain rfl := (Nat.prime_dvd_prime_iff_eq hp hq).1 hpd
  have := Fact.mk hp
  have m : 81 ^ k % 80 = 1 := by simp [Nat.pow_mod]
  have : Fact (2 < p) := ⟨by have := hp.two_le; omega⟩
  have hk : k ≠ 0 := by rintro rfl; omega
  have h : (3 : ZMod p) ^ (4 * k) = -1 := by
    have := congrArg (Nat.cast : ℕ → ZMod p) hc
    simp at this
    rw [pow_mul]
    norm_num
    linear_combination this
  have o := orderOf_eq_prime_pow (x := (3 : ZMod p) ^ k) (p := 2) (n := 2)
    (by rw [← pow_mul, mul_comm, show 2 ^ 2 * k = 4 * k by norm_num, h]; exact ZMod.neg_one_ne_one)
    (by rw [← pow_mul, show k * 2 ^ 3 = 4 * k * 2 by ring, pow_mul, h]; norm_num)
  have hd := ZMod.orderOf_dvd_card_sub_one (p := p) (a := 3) fun h0 => by simp [h0, hk] at h
  rw [orderOf_pow' _ hk] at o
  obtain ⟨t, ht⟩ := Nat.gcd_dvd_right (orderOf (3 : ZMod p)) k
  have hg := Nat.div_mul_cancel (Nat.gcd_dvd_left (orderOf (3 : ZMod p)) k)
  rw [o] at hg
  generalize (orderOf (3 : ZMod p)).gcd k = g at *
  have g0 : 0 < g := Nat.pos_of_ne_zero (by rintro rfl; exact hk (by simpa using ht))
  obtain rfl : t = 1 := by
    by_contra h1
    have e : ((3 : ZMod p) ^ (4 * g)) * (3 : ZMod p) ^ (4 * g) = 1 := by
      rw [← pow_add, show 4 * g + 4 * g = 2 ^ 3 * g by ring, hg]; exact pow_orderOf_eq_one _
    rcases mul_self_eq_one_iff.1 e with e | e
    · have := Nat.le_of_dvd (by omega) (orderOf_dvd_of_pow_eq_one e)
      omega
    · have hy := Nat.le_of_dvd (by positivity) ((ZMod.natCast_eq_zero_iff (81 ^ g + 1) p).1
        (by push_cast; rw [show (81 : ZMod p) = 3 ^ 4 by norm_num, ← pow_mul, e]; ring))
      have h2 : 81 ^ (g * 2) ≤ 81 ^ k := Nat.pow_le_pow_right (by norm_num)
        (ht ▸ Nat.mul_le_mul_left g (by rcases t with _ | _ | t <;> simp_all))
      have h3 := dvd_pow_self 81 g0.ne'
      have h4 : 81 ^ 2 ∣ 81 ^ k := pow_dvd_pow 81 (by rcases t with _ | _ | t <;> simp_all; nlinarith)
      rw [pow_mul] at h2
      generalize 81 ^ g = y at *
      generalize 81 ^ k = z at *
      have : y ≤ 82 := by nlinarith
      omega
  rw [mul_one] at ht
  subst ht
  exact (Eq.symm ((Nat.modEq_iff_dvd' hp.one_lt.le).2 (hg ▸ hd))).trans
    (Nat.mod_eq_of_lt (by omega))
