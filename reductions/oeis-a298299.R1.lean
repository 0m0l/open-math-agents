import OMAStatements.S_oeis_a298299

/-!
For an even base, any prime divisor violating the required congruence at n
already divides the polynomial at a smaller index d with n / d odd. Conversely
each such lower polynomial divides the one at n. At odd prime indices this
leaves exactly the quadratic b²+1. The existence of suitable bases at odd
primes and at composite indices with odd proper quotients remains open.
-/

namespace OMA.R_oeis_a298299_R1

theorem lower_or_congruent {n b p : ℕ} (hn : 0 < n) (hb : Even b)
    (hp : p.Prime) (h : p ∣ b ^ (2 * n) + 1) :
    p % (2 * n) = 1 ∨ ∃ d, (0 < d ∧ ∃ k : ℕ, n = d * (2 * k + 3)) ∧ p ∣ b ^ (2 * d) + 1 := by
  have hp2 : p ≠ 2 := by
    intro h2
    subst p
    obtain ⟨c, hc⟩ := hb
    have hpow : 2 ∣ b ^ (2 * n) := dvd_pow (show 2 ∣ b from ⟨c, by omega⟩) (by omega)
    omega
  let : Fact p.Prime := ⟨hp⟩
  let a : ZMod p := (b : ZMod p) ^ 2
  have eqneg (m : ℕ) : p ∣ b ^ (2 * m) + 1 ↔ a ^ m = -1 := by
    rw [← ZMod.natCast_eq_zero_iff]
    push_cast
    dsimp [a]
    rw [pow_mul]
    exact add_eq_zero_iff_eq_neg
  have ha := (eqneg n).mp h
  have negne : (-1 : ZMod p) ≠ 1 := by
    intro he
    have hz : ((2 : ℕ) : ZMod p) = 0 := by push_cast; linear_combination -he
    have hd := (ZMod.natCast_eq_zero_iff 2 p).mp hz
    exact hp2 ((Nat.le_of_dvd (by decide) hd).antisymm hp.two_le)
  have hane : a ≠ 0 := by
    intro e
    rw [e, zero_pow hn.ne'] at ha
    exact one_ne_zero (neg_eq_zero.mp ha.symm)
  let t := orderOf a
  have htp : t ∣ p - 1 := ZMod.orderOf_dvd_card_sub_one hane
  have ht : 0 < t := Nat.pos_of_dvd_of_pos htp (by have := hp.two_le; omega)
  have htwice (j : ℕ) (hj : a ^ j = -1) : t ∣ 2 * j := by
    apply orderOf_dvd_of_pow_eq_one
    rw [Nat.mul_comm, pow_mul, hj]
    norm_num
  by_cases hl : n < t
  · left
    have he : 2 * n = t := Nat.eq_of_dvd_of_lt_two_mul (by omega) (htwice n ha) (by omega)
    rw [← he] at htp
    have hc : 1 ≡ p [MOD 2 * n] := (Nat.modEq_iff_dvd' hp.one_le).mpr htp
    have h1 : 1 < 2 * n := by omega
    change 1 % (2 * n) = p % (2 * n) at hc
    exact hc.symm.trans (Nat.mod_eq_of_lt h1)
  · right
    let d := n % t
    have hd : d < t := Nat.mod_lt _ ht
    have hda : a ^ d = -1 := (pow_mod_orderOf a n).trans ha
    have hdpos : 0 < d := by
      by_contra! hd'
      have de : d = 0 := by omega
      rw [de, pow_zero] at hda
      exact negne hda.symm
    have he : 2 * d = t := Nat.eq_of_dvd_of_lt_two_mul (by omega) (htwice d hda) (by omega)
    have hquot : 0 < n / t := Nat.div_pos (by omega) ht
    obtain ⟨k,hk⟩ := Nat.exists_eq_succ_of_ne_zero hquot.ne'
    refine ⟨d, ⟨hdpos,k, ?_⟩,(eqneg d).mpr hda⟩
    have H := Nat.mod_add_div n t
    change d + t * (n / t) = n at H
    rw [hk, ← he] at H
    nlinarith

/-- The lower - index tests are necessary and sufficient, uniformly in the even base. -/
theorem test_iff {n b : ℕ} (hn : 0 < n) (hb : Even b) :
    (∀ p : ℕ, p.Prime → p ∣ b ^ (2 * n) + 1 → p % (2 * n) = 1) ↔
    ∀ d : ℕ, (0 < d ∧ ∃ k : ℕ, n = d * (2 * k + 3)) → ∀ p : ℕ, p.Prime → p ∣ b ^ (2 * d) + 1 → p % (2 * n) = 1 := by
  constructor
  · intro good d hd p hp h
    obtain ⟨_, k, hk⟩ := hd
    apply good p hp
    apply h.trans
    have o : Odd (2 * k + 3) := ⟨k + 1, by omega⟩
    have hh := o.nat_add_dvd_pow_add_pow (b ^ (2 * d)) 1
    simpa only [one_pow, ← pow_mul, Nat.mul_assoc, ← hk] using hh
  · intro smaller p hp h
    rcases lower_or_congruent hn hb hp h with ok | ⟨d, hd, hdvd⟩
    · exact ok
    · exact smaller d hd p hp hdvd

/-- For an odd prime index the only lower polynomial is quadratic. -/
theorem odd_prime_test {q b : ℕ} (hq : q.Prime) (hq2 : 2 < q) (hb : Even b) :
    (∀ p : ℕ, p.Prime → p ∣ b ^ (2 * q) + 1 → p % (2 * q) = 1) ↔
    ∀ p : ℕ, p.Prime → p ∣ b ^ 2 + 1 → p % (2 * q) = 1 := by
  rw [test_iff hq.pos hb]
  constructor
  · intro good
    have odd := hq.odd_of_ne_two (by omega)
    obtain ⟨k, hk⟩ := odd
    have kpos : 0 < k := by omega
    obtain ⟨j, hj⟩ := Nat.exists_eq_succ_of_ne_zero kpos.ne'
    have hindex : (0 < (1 : ℕ) ∧ ∃ k : ℕ, q = 1 * (2 * k + 3)) := ⟨by decide, j, by omega⟩
    simpa using good 1 hindex
  · intro good d hd
    obtain ⟨dpos, k, hk⟩ := hd
    rcases hq.eq_one_or_self_of_dvd d ⟨_, hk⟩ with one | self
    · simpa [one] using good
    · exfalso
      nlinarith

/-- A single quadratic input suffices at each odd prime index. -/
def H1 : Prop := ∀ q : ℕ, q.Prime → 2 < q → ∃ b : ℕ, 0 < b ∧ Even b ∧
  ∀ p : ℕ, p.Prime → p ∣ b ^ 2 + 1 → p % (2 * q) = 1

/-- Composite indices with an odd proper quotient only need their lower - index factors. -/
def H2 : Prop := ∀ n : ℕ, 0 < n → ¬ n.Prime → (∃ d, (0 < d ∧ ∃ k : ℕ, n = d * (2 * k + 3))) →
  ∃ b : ℕ, 0 < b ∧ Even b ∧ ∀ d : ℕ, (0 < d ∧ ∃ k : ℕ, n = d * (2 * k + 3)) →
    ∀ p : ℕ, p.Prime → p ∣ b ^ (2 * d) + 1 → p % (2 * n) = 1

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a298299.main := by
  intro h1 h2 n hn
  by_cases hex : ∃ d, (0 < d ∧ ∃ k : ℕ, n = d * (2 * k + 3))
  · by_cases prime : n.Prime
    · obtain ⟨d, hd, k, eq⟩ := hex
      have h3 : 3 ≤ n := by nlinarith
      obtain ⟨b, hb, even, quad⟩ := h1 n prime (by omega)
      exact ⟨b, hb, (odd_prime_test prime (by omega) even).mpr quad⟩
    · obtain ⟨b, hb, even, small⟩ := h2 n hn prime hex
      exact ⟨b, hb, (test_iff hn even).mpr small⟩
  · exact ⟨2, by decide, (test_iff hn (by decide : Even 2)).mpr
        (fun d hd => (hex ⟨d, hd⟩).elim)⟩

end OMA.R_oeis_a298299_R1
