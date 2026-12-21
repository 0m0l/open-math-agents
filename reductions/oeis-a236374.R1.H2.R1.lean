import OMAReductions.R_oeis_a236374_R1

-- Reduction of the tail of Sun's A236374 by @MMexicann.
-- For an odd prime p take z with z + z⁻¹ = x in the quadratic extension.
-- Each trace iteration squares z. A zero trace after t iterations gives
-- order 2^(t+2), while Frobenius sends z to z or z⁻¹.
namespace OMA.R_oeis_a236374_R1_H2_R1

-- Even and odd sumsets have different possible parities of the two
-- summands. In each problem all iterates can be kept small by reducing
-- modulo N. No primality test occurs in either hypothesis.
def H1 : Prop :=
  ∀ j : ℕ, 50 < j → ∃ a b m : ℕ, 0 < a ∧ 0 < b ∧ a + b = 2 * j ∧ 5 ≤ m ∧
    4 * a.totient + b.totient = 8 * m ∧
    let N : ℤ := ((2 ^ (m - 1) * m.totient - 1 : ℕ) : ℤ)
    ∃ x : ℤ, ((fun y : ℤ => (y ^ 2 - 2) % N)^[m - 3]) x = 0

def H2 : Prop :=
  ∀ j : ℕ, 50 ≤ j → ∃ a b m : ℕ, 0 < a ∧ 0 < b ∧ a + b = 2 * j + 1 ∧ 5 ≤ m ∧
    4 * a.totient + b.totient = 8 * m ∧
    let N : ℤ := ((2 ^ (m - 1) * m.totient - 1 : ℕ) : ℤ)
    ∃ x : ℤ, ((fun y : ℤ => (y ^ 2 - 2) % N)^[m - 3]) x = 0

lemma trace_order (K : Type*) [Field K] [IsAlgClosed K] (p t : ℕ)
    [Fact p.Prime] [CharP K p] (h2 : p ≠ 2) (x : ℤ)
    (ht : (p : ℤ) ∣ ((fun y : ℤ => y ^ 2 - 2)^[t]) x) : 2 ^ (t + 2) ≤ p + 1 := by
  have hp := (Fact.out : p.Prime)
  have he : (2 : K) ≠ 0 := by
    intro e
    have e' : ((2 : ℕ) : K) = 0 := by simpa using e
    exact h2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp ((CharP.cast_eq_zero_iff K p _).mp e'))
  obtain ⟨r, hr⟩ := IsAlgClosed.exists_pow_nat_eq ((x : K)^2 - 4) (by decide : 0 < 2)
  let z := ((x : K) + r) / 2
  let w := ((x : K) - r) / 2
  have hs : z + w = (x : K) := by
    dsimp [z, w]
    field_simp
    ring
  have hw : z * w = 1 := by
    dsimp [z, w]
    field_simp
    linear_combination -hr
  have trace (j : ℕ) :
      (((fun y : ℤ => y ^ 2 - 2)^[j]) x : K) = z ^ (2 ^ j) + w ^ (2 ^ j) := by
    induction j with
    | zero => simpa using hs.symm
    | succ j ih =>
      rw [Function.iterate_succ_apply', Int.cast_sub, Int.cast_pow, Int.cast_ofNat, ih,
        pow_succ 2 j, pow_mul, pow_mul]
      have hzw : z ^ (2 ^ j) * w ^ (2 ^ j) = 1 := by rw [← mul_pow, hw, one_pow]
      linear_combination 2 * hzw
  have hz : z ^ (2 ^ (t + 1)) = -1 := by
    have ht' := trace t
    obtain ⟨k, hk⟩ := ht
    rw [hk, Int.cast_mul, Int.cast_natCast, CharP.cast_eq_zero K p, zero_mul] at ht'
    rw [pow_succ, pow_mul]
    have hzw : z ^ (2 ^ t) * w ^ (2 ^ t) = 1 := by rw [← mul_pow, hw, one_pow]
    linear_combination -(z ^ (2 ^ t)) * ht' - hzw
  have hord : orderOf z = 2 ^ (t + 2) := by
    apply orderOf_eq_prime_pow (p := 2) (n := t + 1)
    · rw [hz]
      intro h
      exact he (by linear_combination -h)
    · rw [pow_succ, pow_mul, hz]
      ring
  have hq : z ^ 2 - (x : K) * z + 1 = 0 := by
    rw [← hs]
    linear_combination -hw
  have hrp : (z ^ p - z) * (z ^ p - w) = 0 := by
    have h := congrArg (frobenius K p) hq
    rw [map_add, map_sub, map_pow, map_mul, map_intCast, map_one, map_zero] at h
    change (z ^ p) ^ 2 - (x : K) * z ^ p + 1 = 0 at h
    rw [← hs] at h
    linear_combination h + hw
  rw [← hord]
  rcases mul_eq_zero.mp hrp with h | h
  · have eq : z ^ (p - 1) = 1 := by
      apply mul_right_cancel₀ (show z ≠ 0 from left_ne_zero_of_mul_eq_one hw)
      rw [← pow_succ, Nat.sub_add_cancel hp.pos, sub_eq_zero.mp h, one_mul]
    exact (Nat.le_of_dvd (by have := hp.two_le; omega) (orderOf_dvd_iff_pow_eq_one.mpr eq)).trans
      (by omega)
  · apply Nat.le_of_dvd (by omega)
    rw [orderOf_dvd_iff_pow_eq_one, pow_succ, sub_eq_zero.mp h, mul_comm, hw]

lemma trace_bound (p t : ℕ) (hp : p.Prime) (h2 : p ≠ 2) (x : ℤ)
    (ht : (p : ℤ) ∣ ((fun y : ℤ => y ^ 2 - 2)^[t]) x) : 2 ^ (t + 2) ≤ p + 1 := by
  let _ : Fact p.Prime := ⟨hp⟩
  exact trace_order (AlgebraicClosure (ZMod p)) p t h2 x ht

lemma trace_mod (N x : ℤ) (t : ℕ) :
    ((fun y : ℤ => y ^ 2 - 2)^[t]) x ≡
      ((fun y : ℤ => (y ^ 2 - 2) % N)^[t]) x [ZMOD N] := by
  induction t with
  | zero => exact Int.ModEq.rfl
  | succ t ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    exact ((ih.pow 2).sub_right 2).trans (by rw [Int.ModEq, Int.emod_emod])

lemma size_bound (m : ℕ) (hm : 5 ≤ m) : m + 2 ≤ 2 ^ (m - 1) := by
  induction m, hm using Nat.le_induction with
  | base => decide
  | succ m hm ih =>
    rw [show m.succ - 1 = m - 1 + 1 by omega, pow_succ]
    omega

lemma trace_prime (m : ℕ) (hm : 5 ≤ m) (x : ℤ)
    (hx : ((2 ^ (m - 1) * m.totient - 1 : ℕ) : ℤ) ∣
      ((fun y : ℤ => y ^ 2 - 2)^[m - 3]) x) :
    (2 ^ (m - 1) * m.totient - 1).Prime := by
  let B := 2 ^ (m - 1)
  let N := B * m.totient - 1
  have hb : m + 2 ≤ B := size_bound m hm
  have hpos : B ≤ B * m.totient :=
    Nat.le_mul_of_pos_right _ (Nat.totient_pos.mpr (by omega))
  have hn : 2 ≤ N := by unfold N; omega
  have hs : N < (B - 1) ^ 2 := by
    unfold N
    refine lt_of_le_of_lt ((Nat.sub_le _ _).trans (Nat.mul_le_mul_left B (Nat.totient_le m))) ?_
    have he : B - 1 + 1 = B := by omega
    generalize B - 1 = a at he ⊢
    rw [← he] at hb ⊢
    nlinarith only [Nat.mul_le_mul_left (a + 1) hb]
  have hodd : N.minFac ≠ 2 := by
    intro he
    have hd := Nat.minFac_dvd N
    rw [he] at hd
    have hd' : 2 ∣ B * m.totient := dvd_mul_of_dvd_left (dvd_pow_self 2 (by omega)) _
    unfold N at hd
    omega
  have ha := trace_bound N.minFac (m - 3) (Nat.minFac_prime (by omega)) hodd x
    (dvd_trans (Int.natCast_dvd_natCast.mpr (Nat.minFac_dvd N)) hx)
  rw [show m - 3 + 2 = m - 1 by omega] at ha
  change B ≤ N.minFac + 1 at ha
  change N.Prime
  by_contra hc
  exact hs.not_ge ((Nat.pow_le_pow_left (show B - 1 ≤ N.minFac by omega) 2).trans
    (Nat.minFac_sq_le_self (by omega) hc))

theorem main : H1 → H2 → OMA.R_oeis_a236374_R1.H2 := by
  intro even_sum odd_sum n hn _
  have cert : ∃ a b m : ℕ, 0 < a ∧ 0 < b ∧ a + b = n ∧ 5 ≤ m ∧
      4 * a.totient + b.totient = 8 * m ∧
      let N : ℤ := ((2 ^ (m - 1) * m.totient - 1 : ℕ) : ℤ)
      ∃ x : ℤ, ((fun y : ℤ => (y ^ 2 - 2) % N)^[m - 3]) x = 0 := by
    rcases (show n = 2 * (n / 2) ∨ n = 2 * (n / 2) + 1 by omega) with he | ho
    · rw [he]
      exact even_sum _ (by omega)
    · rw [ho]
      exact odd_sum _ (by omega)
  obtain ⟨a, b, m, ha, hb, rfl, hm, he, x, hx⟩ := cert
  refine ⟨a, ha, by omega, ?_⟩
  unfold OMA.S_oeis_a236374.Good
  rw [Nat.add_sub_cancel_left, he, Nat.mul_div_cancel_left _ (by decide : 0 < 8)]
  refine ⟨dvd_mul_right _ _, trace_prime m hm x ?_⟩
  exact Int.modEq_zero_iff_dvd.mp ((trace_mod _ _ _).trans (by rw [hx]))

end OMA.R_oeis_a236374_R1_H2_R1
