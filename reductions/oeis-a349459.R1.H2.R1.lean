import OMAReductions.R_oeis_a349459_R1

-- Reduction oeis-a349459.R1.H2.R1 of step oeis-a349459.R1.H2
-- Credit: @MacChan1203

namespace OMA.R_oeis_a349459_R1_H2_R1

open OMA.S_oeis_a349459

-- Upper range. See A349459Square.better_than_composite in
-- proofs/oeis-a349459.R2.H1.lean for a proof route independent of admissibility.
def H1 : Prop :=
  ∀ n p e : ℕ, 1 < n → p.Prime → 3 ≤ e → 2 * n < p ^ e →
    n * (n - 1) ≤ p ^ e → ∃ q < p ^ e, IsGoodPrime n q

-- Lower range. If every candidate prime has a sum-of-squares obstruction,
-- find a pair and split the required valuation between its two factors.
-- The endpoints r = 0 and r = 2*k+1 allow a single factor to suffice.
def H2 : Prop :=
  ∀ n p k : ℕ, 1 < n → p.Prime → 1 ≤ k →
    2 * n < p ^ (2*k+1) → p ^ (2*k+1) < n * (n-1) →
    2 * n < (p+1) * p^k →
    (∀ q : ℕ, q.Prime → 2*n < q → q < p ^ (2*k+1) →
      ∃ a b : ℕ, 1 ≤ a ∧ a < b ∧ b ≤ n ∧ q ∣ a^2 + b^2 - 1) →
    ∃ i j r : ℕ, 1 ≤ i ∧ i < j ∧ j ≤ n ∧ r ≤ 2*k+1 ∧
      p^r ∣ (j-i)*(i+j) ∧ p^(2*k+1-r) ∣ i^2 + j^2 - 1

-- A gap t = p^k and sum p*t give a collision as soon as both
-- endpoints fit. For p = 2, k positive makes the gap even as well.
theorem symmetric_bound {n p k : ℕ} (hp : p.Prime) (hk : 1 ≤ k)
    (ha : IsAdmissible n (p ^ (2*k+1))) : 2*n < (p+1)*p^k := by
  have ht : 2 ≤ p^k := by
    have h : p^1 ≤ p^k := Nat.pow_le_pow_right hp.pos hk
    rw [pow_one] at h
    exact hp.two_le.trans h
  have hmul := Nat.mul_le_mul_right (p^k) hp.two_le
  have parity : p^k % 2 = p * p^k % 2 := by
    rcases hp.eq_two_or_odd with h | h
    · subst p
      obtain ⟨l, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show k ≠ 0 by omega)
      rw [pow_succ]
      omega
    · rw [Nat.mul_mod p, h, one_mul, Nat.mod_mod]
  by_contra! h
  rw [add_mul, one_mul] at h
  apply OMA.R_oeis_a349459_R1.factor_rectangle ha
    (show 0 < p^k by omega) (show p^k + 2 ≤ p * p^k by omega) parity (by omega)
  have he : p^(2*k+1) = p^k * (p * p^k) := by
    rw [two_mul, pow_succ, pow_add]
    ring
  exact dvd_of_eq he

theorem main : H1 → H2 → OMA.R_oeis_a349459_R1.H2 := by
  intro upper lower n p e hn hp he hs hw _ ha
  by_cases high : n * (n-1) ≤ p^e
  · exact upper n p e hn hp he hw high
  let k := e / 2
  have hkdef : k = e / 2 := rfl
  have odd : e = 2*k+1 := by
    by_contra h
    have ee : e = k+k := by omega
    have half : (e+1)/2 = k := by omega
    rw [half] at hs
    rw [ee, pow_add] at high
    exact high (Nat.mul_le_mul hs.le (by omega))
  have hk : 1 ≤ k := by omega
  rw [odd] at ha hw high ⊢
  by_contra bad
  have obs : ∀ q : ℕ, q.Prime → 2*n < q → q < p^(2*k+1) →
      ∃ a b : ℕ, 1 ≤ a ∧ a < b ∧ b ≤ n ∧ q ∣ a^2 + b^2 - 1 := by
    intro q hq hqn hqm
    by_contra none
    exact bad ⟨q, hqm, hq, hqn, fun a b ha' hab hb hd =>
      none ⟨a, b, ha', hab, hb, hd⟩⟩
  obtain ⟨i,j,r,hi,hij,hj,hr,hd,hc⟩ :=
    lower n p k hn hp hk hw (lt_of_not_ge high) (symmetric_bound hp hk ha) obs
  apply ha.2 i j hi hij hj
  apply (OMA.R_oeis_a349459_R1.collision_iff hi hij).2
  have h := mul_dvd_mul hd hc
  rw [← pow_add, Nat.add_sub_of_le hr] at h
  exact h

end OMA.R_oeis_a349459_R1_H2_R1
