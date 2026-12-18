import OMAReductions.R_oeis_a402459_R1

-- Reduction oeis-a402459.R1.H2.R1 of step oeis-a402459.R1.H2
-- Credit: @steven-khimba

/-!
The finite extension separates the lengths 129 through 160. For larger
composite lengths, an even length can survive only if both half-repunits
are composite. For larger prime lengths the root is divisible by the
length, prime powers are excluded, and sufficiently large prime factors
must be endpoints of the close factor pair.
-/

namespace OMA.R_oeis_a402459_R1_H2_R1

private theorem twice_add_one (L : ℕ) : 2 * ((3 ^ L - 1) / 2 : ℕ) + 1 = 3 ^ L := by
  obtain ⟨a, ha⟩ := (show Odd (3 : ℕ) by decide).pow (n := L)
  omega

private theorem not_two_dvd {L : ℕ} (hL : Odd L) : ¬ 2 ∣ ((3 ^ L - 1) / 2 : ℕ) := by
  obtain ⟨k, hk⟩ := hL
  have h9 : (3 : ℕ) ^ 2 ≡ 1 [MOD 4] := by decide
  have hb : (3 ^ 2) ^ k ≡ 1 [MOD 4] := by simpa using h9.pow k
  have hc : 3 ^ L % 4 = 3 := by
    have h := hb.mul (Nat.ModEq.refl (3 : ℕ))
    have he : L = 2 * k + 1 := by omega
    rw [he, pow_add, pow_mul, pow_one]
    exact h
  intro hd
  obtain ⟨j, hj⟩ := hd
  have h := twice_add_one L
  omega

private theorem exponent_dvd_prime_sub_one {L p : ℕ} (hL : L.Prime) (hodd : Odd L)
    (hp : p.Prime) (hd : p ∣ ((3 ^ L - 1) / 2 : ℕ)) : L ∣ p - 1 := by
  let : Fact p.Prime := ⟨hp⟩
  have hp2 : p ≠ 2 := by
    rintro rfl
    exact not_two_dvd hodd hd
  have hr : (((3 ^ L - 1) / 2 : ℕ) : ZMod p) = 0 := (ZMod.natCast_eq_zero_iff _ _).mpr hd
  have hh := congrArg (fun a : ℕ => (a : ZMod p)) (twice_add_one L)
  push_cast at hh
  have hpow : (3 : ZMod p) ^ L = 1 := by simpa [hr] using hh.symm
  have hz : (3 : ZMod p) ≠ 0 := by
    intro hz
    rw [hz, zero_pow hL.ne_zero] at hpow
    exact zero_ne_one hpow
  have ho : (3 : ZMod p) ≠ 1 := by
    intro ho
    have htwo : (2 : ZMod p) = 0 := by linear_combination ho
    have hpdiv : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp htwo
    rcases (Nat.dvd_prime Nat.prime_two).mp hpdiv with h | h
    · exact hp.ne_one h
    · exact hp2 h
  rcases (Nat.dvd_prime hL).mp (orderOf_dvd_of_pow_eq_one hpow) with h | h
  · exact (ho (orderOf_eq_one_iff.mp h)).elim
  · rw [← h]
    exact ZMod.orderOf_dvd_card_sub_one hz

private theorem divisor_cast_eq_one {L : ℕ} (hL : L.Prime) (hodd : Odd L) {d : ℕ}
    (hd : d ∣ ((3 ^ L - 1) / 2 : ℕ)) : (d : ZMod L) = 1 := by
  have hpos : 0 < ((3 ^ L - 1) / 2 : ℕ) := by
    have h := twice_add_one L
    have hpow : 1 < (3 : ℕ) ^ L := one_lt_pow₀ (by decide) hL.ne_zero
    omega
  induction d using Nat.strong_induction_on with
  | h d ih =>
    by_cases h1 : d = 1
    · simp [h1]
    obtain ⟨p, hp, k, hk⟩ := Nat.exists_prime_and_dvd h1
    have hpd : p ∣ ((3 ^ L - 1) / 2 : ℕ) := (show p ∣ d from ⟨k, hk⟩).trans hd
    have hkd : k ∣ ((3 ^ L - 1) / 2 : ℕ) := (show k ∣ d from hk ▸ Nat.dvd_mul_left k p).trans hd
    have hdpos : 0 < d := Nat.pos_of_dvd_of_pos hd hpos
    have hklt : k < d := by
      have hkpos : 0 < k := by
        by_contra! hn
        simp [show k = 0 by omega] at hk
        omega
      nlinarith [hp.two_le]
    have hple : 1 ≤ p := hp.one_lt.le
    have hpc : ((p - 1 : ℕ) : ZMod L) = 0 :=
      (ZMod.natCast_eq_zero_iff _ _).mpr (exponent_dvd_prime_sub_one hL hodd hp hpd)
    rw [Nat.cast_sub hple, Nat.cast_one, sub_eq_zero] at hpc
    rw [hk, Nat.cast_mul, hpc, ih k hklt hkd, one_mul]

private theorem root_dvd_of_prime_length {L d e x : ℕ} (hL : L.Prime) (hodd : Odd L)
    (hprod : d * e = ((3 ^ L - 1) / 2 : ℕ)) (hpair : e = d + 2 * x) : L ∣ x := by
  let : Fact L.Prime := ⟨hL⟩
  have hd : (d : ZMod L) = 1 :=
    divisor_cast_eq_one hL hodd (hprod ▸ Nat.dvd_mul_right d e)
  have he : (e : ZMod L) = 1 :=
    divisor_cast_eq_one hL hodd (hprod ▸ Nat.dvd_mul_left e d)
  have h := congrArg (fun n : ℕ => (n : ZMod L)) hpair
  push_cast at h
  rw [hd, he] at h
  have hz : (2 : ZMod L) * x = 0 := by linear_combination -h
  have ht : (2 : ZMod L) ≠ 0 := by
    intro ht
    rcases (Nat.dvd_prime Nat.prime_two).mp ((ZMod.natCast_eq_zero_iff 2 L).mp ht) with h | h
    · exact hL.ne_one h
    · subst L
      exact (by decide : ¬ Odd 2) hodd
  exact (ZMod.natCast_eq_zero_iff x L).mp ((mul_eq_zero.mp hz).resolve_left ht)

private theorem no_close_factor_pair_of_prime_power {L p k d e : ℕ}
    (hL : L.Prime) (hgt : 128 < L) (hodd : Odd L) (hp : p.Prime) (hk : 0 < k)
    (hr : ((3 ^ L - 1) / 2 : ℕ) = p ^ k) (hprod : d * e = ((3 ^ L - 1) / 2 : ℕ))
    (hlo : 4 * d < e) (hhi : e < 6 * d) : False := by
  have hpd : p ∣ ((3 ^ L - 1) / 2 : ℕ) := hr ▸ dvd_pow_self p hk.ne'
  have hlp := exponent_dvd_prime_sub_one hL hodd hp hpd
  have hpbig : 6 ≤ p := by
    have hpos : 0 < p - 1 := by have := hp.two_le; omega
    have hle := Nat.le_of_dvd hpos hlp
    omega
  obtain ⟨a, _, ha⟩ := (Nat.dvd_prime_pow hp).mp
    (show d ∣ p ^ k from (hprod.trans hr) ▸ Nat.dvd_mul_right d e)
  obtain ⟨b, _, hb⟩ := (Nat.dvd_prime_pow hp).mp
    (show e ∣ p ^ k from (hprod.trans hr) ▸ Nat.dvd_mul_left e d)
  have hab : a < b := by
    by_contra! h
    have he := Nat.pow_le_pow_right hp.pos h
    omega
  have he := Nat.pow_le_pow_right hp.pos (show a + 1 ≤ b by omega)
  rw [pow_succ, ← ha, ← hb] at he
  have hge := Nat.mul_le_mul_left d hpbig
  omega

private theorem odd_prime_length_divisor_gap {L k : ℕ} (hL : L.Prime) (hodd : Odd L)
    (hd : k ∣ ((3 ^ L - 1) / 2 : ℕ)) : k = 1 ∨ 2 * L + 1 ≤ k := by
  have hR : 0 < ((3 ^ L - 1) / 2 : ℕ) := by
    have h := twice_add_one L
    have hpow : 1 < (3 : ℕ) ^ L := one_lt_pow₀ (by decide) hL.ne_zero
    omega
  have hp : 0 < k := Nat.pos_of_dvd_of_pos hd hR
  have hk0 : ((k - 1 : ℕ) : ZMod L) = 0 := by
    rw [Nat.cast_sub hp, divisor_cast_eq_one hL hodd hd, Nat.cast_one, sub_self]
  obtain ⟨a, ha⟩ := (ZMod.natCast_eq_zero_iff (k - 1) L).mp hk0
  have hk : k = L * a + 1 := by omega
  rcases a with _ | a
  · exact Or.inl (by simpa using hk)
  rcases a with _ | a
  · obtain ⟨c, hc⟩ := hodd
    have h2 : 2 ∣ k := ⟨c + 1, by simp at hk; omega⟩
    exact (not_two_dvd (L := L) (show Odd L from ⟨c, hc⟩) (h2.trans hd)).elim
  · right
    have hmul := Nat.mul_le_mul_left L (show 2 ≤ a + 1 + 1 by omega)
    simpa [hk, Nat.mul_comm 2 L] using Nat.add_le_add_right hmul 1

/-- A prime divisor sufficiently large relative to the factor window is one of its endpoints. -/
private theorem prime_length_large_factor_is_endpoint {L p d e : ℕ} (hL : L.Prime) (hodd : Odd L)
    (hp : p.Prime) (hpd : p ∣ ((3 ^ L - 1) / 2 : ℕ))
    (hprod : d * e = ((3 ^ L - 1) / 2 : ℕ)) (hlo : 4 * d < e) (hhi : e < 6 * d)
    (hlarge : 6 * (d * e) ≤ ((2 * L + 1) * p) ^ 2) : p = d ∨ p = e := by
  have hd : 0 < d := by omega
  have he : 0 < e := by omega
  have hlt : d ≤ e := by omega
  have he_bound : e ^ 2 < 6 * (d * e) := by
    simpa only [pow_two, mul_assoc] using Nat.mul_lt_mul_of_pos_right hhi he
  have hd_bound : d ^ 2 < 6 * (d * e) :=
    (Nat.pow_le_pow_left hlt 2).trans_lt he_bound
  have endpoint {z : ℕ} (hzd : z ∣ ((3 ^ L - 1) / 2 : ℕ)) (hz : p ∣ z)
      (hbound : z ^ 2 < 6 * (d * e)) : p = z := by
    obtain ⟨k, hk⟩ := hz
    have hkr : k ∣ ((3 ^ L - 1) / 2 : ℕ) := (hk ▸ dvd_mul_left k p).trans hzd
    rcases odd_prime_length_divisor_gap hL hodd hkr with h | h
    · simpa [h] using hk.symm
    · have hle : (2 * L + 1) * p ≤ z := by
        rw [hk, Nat.mul_comm (2 * L + 1) p]
        exact Nat.mul_le_mul_left p h
      exact (not_lt_of_ge (hlarge.trans (Nat.pow_le_pow_left hle 2)) hbound).elim
  rcases hp.dvd_mul.mp (hprod ▸ hpd) with h | h
  · exact Or.inl (endpoint (hprod ▸ Nat.dvd_mul_right d e) h hd_bound)
  · exact Or.inr (endpoint (hprod ▸ Nat.dvd_mul_left e d) h he_bound)


private theorem window_relative_to_half {A q d e : ℕ} (hA : 9 ≤ A)
    (hql : A ≤ 2 * q + 1) (hqu : 2 * q ≤ A + 1)
    (hprod : 2 * (d * e) + 1 = A * A)
    (hlo : 4 * d < e) (hhi : e < 6 * d) :
    d < q ∧ 2 * q < e ∧ e < 4 * q := by
  have ha : 9 ≤ (A : ℤ) := by exact_mod_cast hA
  have hql' : (A : ℤ) ≤ 2 * q + 1 := by exact_mod_cast hql
  have hqu' : (2 : ℤ) * q ≤ A + 1 := by exact_mod_cast hqu
  have hprod' : 2 * ((d : ℤ) * e) + 1 = (A : ℤ) * A := by exact_mod_cast hprod
  have hlo' : 4 * (d : ℤ) < e := by exact_mod_cast hlo
  have hhi' : (e : ℤ) < 6 * d := by exact_mod_cast hhi
  have hd : 0 < (d : ℤ) := by
    have he0 : 0 ≤ (e : ℤ) := by positivity
    omega
  have he : 0 < (e : ℤ) := by omega
  have hq : 0 < (q : ℤ) := by omega
  have hd_mul := mul_pos hd (sub_pos.mpr hlo')
  have he_mul_lo := mul_pos he (sub_pos.mpr hlo')
  have he_mul_hi := mul_pos he (sub_pos.mpr hhi')
  have hq_sq_lo := mul_nonneg (show 0 ≤ 2 * (q : ℤ) - (A - 1) by omega)
    (show 0 ≤ 2 * (q : ℤ) + (A - 1) by omega)
  have hq_sq_hi := mul_nonneg (show 0 ≤ (A : ℤ) + 1 - 2 * q by omega)
    (show 0 ≤ (A : ℤ) + 1 + 2 * q by omega)
  have hgap_lo := mul_pos (show 0 < (A : ℤ) - 1 by omega)
    (show 0 < (A : ℤ) - 3 by omega)
  have hgap_e_lo := mul_pos (show 0 < (A : ℤ) - 3 by omega)
    (show 0 < (A : ℤ) + 1 by omega)
  have hgap_e_hi := mul_pos (show 0 < (A : ℤ) - 7 by omega)
    (show 0 < (A : ℤ) - 1 by omega)
  have hdsq : (d : ℤ) ^ 2 < (q : ℤ) ^ 2 := by
    nlinarith only [hd_mul, hprod', hq_sq_lo, hgap_lo]
  have hesq_lo : (2 * (q : ℤ)) ^ 2 < (e : ℤ) ^ 2 := by
    nlinarith only [he_mul_lo, hprod', hq_sq_hi, hgap_e_lo]
  have hesq_hi : (e : ℤ) ^ 2 < (4 * (q : ℤ)) ^ 2 := by
    nlinarith only [he_mul_hi, hprod', hq_sq_lo, hgap_e_hi]
  have hbound {a b : ℤ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hsq : a ^ 2 < b ^ 2) : a < b := by
    by_contra! h
    have := mul_nonneg (sub_nonneg.mpr h) (add_nonneg ha hb)
    nlinarith only [hsq, this]
  exact ⟨by exact_mod_cast hbound hd.le hq.le hdsq,
    by exact_mod_cast hbound (by positivity) he.le hesq_lo,
    by exact_mod_cast hbound he.le (by positivity) hesq_hi⟩

private theorem even_length_halves_nonprime {m d e : ℕ} (hm : 2 ≤ m)
    (hprod : d * e = (3 ^ (2 * m) - 1) / 2)
    (hlo : 4 * d < e) (hhi : e < 6 * d) :
    ¬ Nat.Prime ((3 ^ m - 1) / 2) ∧ ¬ Nat.Prime ((3 ^ m + 1) / 2) := by
  let A := (3 : ℕ) ^ m
  have hA : 9 ≤ A := Nat.pow_le_pow_right (by decide : 0 < (3 : ℕ)) hm
  have hAodd : Odd A := (show Odd (3 : ℕ) by decide).pow
  obtain ⟨t, ht⟩ := show Odd A from hAodd
  have hminus : (A - 1) / 2 = t := by omega
  have hplus : (A + 1) / 2 = t + 1 := by omega
  have hSqOdd : Odd (A * A) := hAodd.mul hAodd
  have hprod' : d * e = (A * A - 1) / 2 := by
    change d * e = (3 ^ (2 * m) - 1) / 2 at hprod
    rw [Nat.mul_comm 2 m, pow_mul] at hprod
    change _ = (A ^ 2 - 1) / 2 at hprod
    rwa [pow_two] at hprod
  have htwo : 2 * (d * e) + 1 = A * A := by
    obtain ⟨v, hv⟩ := hSqOdd
    omega
  have hfact : d * e = (2 * t) * (t + 1) := by
    rw [ht] at htwo
    nlinarith only [htwo]
  have h3A : 3 ∣ A := dvd_pow_self 3 (by omega : m ≠ 0)
  have h3 : ¬ 3 ∣ d * e := by
    rintro ⟨v, hv⟩
    obtain ⟨w, hw⟩ := h3A.trans (Nat.dvd_mul_right A A)
    omega
  have hd : 0 < d := by omega
  have exclude (q : ℕ) (hp : q.Prime) (hql : A ≤ 2 * q + 1)
      (hqu : 2 * q ≤ A + 1) (hqd : q ∣ d * e) : False := by
    obtain ⟨hdq, hql', hqu'⟩ := window_relative_to_half hA hql hqu htwo hlo hhi
    rcases hp.dvd_mul.mp hqd with h1 | h2
    · exact (not_le_of_gt hdq) (Nat.le_of_dvd hd h1)
    · obtain ⟨c, hc⟩ := h2
      have hl : 2 < c := by
        by_contra! h
        have hmul := Nat.mul_le_mul_left q h
        omega
      have hu : c < 4 := by
        by_contra! h
        have hmul := Nat.mul_le_mul_left q h
        omega
      have hc3 : c = 3 := by omega
      have h3e : 3 ∣ e := ⟨q, by simpa [hc3, Nat.mul_comm] using hc⟩
      exact h3 (h3e.trans (Nat.dvd_mul_left e d))
  change ¬ Nat.Prime ((A - 1) / 2) ∧ ¬ Nat.Prime ((A + 1) / 2)
  rw [hminus, hplus]
  exact ⟨fun hp => exclude t hp (by omega) (by omega)
      ⟨2 * (t + 1), by rw [hfact]; ring⟩,
    fun hp => exclude (t + 1) hp (by omega) (by omega)
      (hfact ▸ Nat.dvd_mul_left (t + 1) (2 * t))⟩

/-- Extend the finite verification through 160 digits. -/
def H1 : Prop :=
  ∀ L d e x : ℕ, 128 < L → L ≤ 160 → d * e = (3 ^ L - 1) / 2 →
    4 * d < e → e < 6 * d → e = d + 2 * x →
    (Nat.digits 3 (x * x)).length = L → 2 ∈ Nat.digits 3 (x * x)

/-- Composite lengths above the verified finite range. -/
def H2 : Prop :=
  ∀ L d e x : ℕ, 160 < L → ¬ L.Prime →
    (∀ m : ℕ, L = 2 * m → ¬ Nat.Prime ((3 ^ m - 1) / 2) ∧
      ¬ Nat.Prime ((3 ^ m + 1) / 2)) →
    d * e = (3 ^ L - 1) / 2 → 4 * d < e → e < 6 * d → e = d + 2 * x →
    (Nat.digits 3 (x * x)).length = L → 2 ∈ Nat.digits 3 (x * x)

/-- Prime lengths above the finite range with a potentially admissible factor pair. -/
def H3 : Prop :=
  ∀ L d e y : ℕ, 160 < L → L.Prime →
    (∀ p k : ℕ, p.Prime → 0 < k → (3 ^ L - 1) / 2 ≠ p ^ k) →
    (∀ p : ℕ, p.Prime → p ∣ ((3 ^ L - 1) / 2 : ℕ) →
      6 * (d * e) ≤ ((2 * L + 1) * p) ^ 2 → p = d ∨ p = e) →
    d * e = (3 ^ L - 1) / 2 → 4 * d < e → e < 6 * d → e = d + 2 * (L * y) →
    (Nat.digits 3 ((L * y) * (L * y))).length = L →
    2 ∈ Nat.digits 3 ((L * y) * (L * y))

theorem main : H1 → H2 → H3 → OMA.R_oeis_a402459_R1.H2 := by
  intro hFinite hComposite hPrime L d e x hL hprod hlo hhi hpair hlen
  by_cases hFiniteL : L ≤ 160
  · exact hFinite L d e x hL hFiniteL hprod hlo hhi hpair hlen
  have hBeyond : 160 < L := by omega
  by_cases hp : L.Prime
  · have hodd := hp.odd_of_ne_two (by omega)
    by_cases hpow : ∃ p k : ℕ, p.Prime ∧ 0 < k ∧ (3 ^ L - 1) / 2 = p ^ k
    · obtain ⟨p, k, hpp, hk, hr⟩ := hpow
      exact (no_close_factor_pair_of_prime_power hp hL hodd hpp hk hr hprod hlo hhi).elim
    · have hlarge p hpp hpd hsize :=
        prime_length_large_factor_is_endpoint hp hodd (p := p) hpp hpd hprod hlo hhi hsize
      obtain ⟨y, rfl⟩ := root_dvd_of_prime_length hp hodd hprod hpair
      exact hPrime L d e y hBeyond hp (fun p k hpp hk hr => hpow ⟨p, k, hpp, hk, hr⟩)
        hlarge hprod hlo hhi hpair hlen
  · refine hComposite L d e x hBeyond hp ?_ hprod hlo hhi hpair hlen
    intro m hm
    have hm2 : 2 ≤ m := by omega
    exact even_length_halves_nonprime hm2 (hm ▸ hprod) hlo hhi

end OMA.R_oeis_a402459_R1_H2_R1
