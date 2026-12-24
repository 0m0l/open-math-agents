import OMAStatements.S_wp_new_mersenne_conjecture

namespace OMA.R_wp_new_mersenne_conjecture_R2

open OMA.S_wp_new_mersenne_conjecture

private lemma small_factor_iff (n bound : ℕ) (hn : 2 ≤ n)
    (hlo : n ≤ bound) (hhi : bound < n ^ 2) :
    ¬n.Prime ↔ ∃ q : ℕ, q.Prime ∧ q ^ 2 ≤ bound ∧ q ∣ n := by
  constructor
  · intro h
    exact ⟨n.minFac, Nat.minFac_prime (by omega),
      (Nat.minFac_sq_le_self (by omega) h).trans hlo, Nat.minFac_dvd n⟩
  · rintro ⟨q, hq, hbound, hd⟩ hp
    rcases hp.eq_one_or_self_of_dvd q hd with h | h
    · exact hq.ne_one h
    · subst q
      omega

private lemma no_three {p : ℕ} (hp : p.Prime) (h5 : 5 ≤ p) (ho : Odd p) :
    ¬3 ∣ 2 ^ p - 1 ∧ ¬3 ∣ (2 ^ p + 1) / 3 := by
  have h3p : ¬3 ∣ p := fun h => by
    rcases hp.eq_one_or_self_of_dvd 3 h with h | h <;> omega
  have hr : p % 6 = 1 ∨ p % 6 = 5 := by
    obtain ⟨t, ht⟩ := ho
    omega
  have hperiod : (2 : ℕ) ^ 6 ≡ 1 [MOD 9] := by decide
  have hx := ((hperiod.pow (p / 6)).mul_left (2 ^ (p % 6)))
  have hres : (2 : ℕ) ^ p ≡ 2 ^ (p % 6) [MOD 9] := by
    simpa only [one_pow, mul_one, ← pow_mul, ← pow_add, Nat.mod_add_div] using hx
  change 2 ^ p % 9 = 2 ^ (p % 6) % 9 at hres
  obtain ⟨k, hk⟩ : ∃ k : ℕ, 2 ^ p = 9 * k + 2 ∨ 2 ^ p = 9 * k + 5 := by
    refine ⟨2 ^ p / 9, ?_⟩
    have hd := Nat.mod_add_div (2 ^ p) 9
    rcases hr with hr | hr <;> rw [hr] at hres <;> norm_num at hres
    · left; omega
    · right; omega
  rcases hk with hk | hk <;> rw [hk] <;> omega

private lemma sign_divisors {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hne : q ≠ 3) :
    orderOf (4 : ZMod q) = p ↔ q ∣ 2 ^ p - 1 ∨ q ∣ 2 ^ p + 1 := by
  letI : Fact p.Prime := ⟨hp⟩
  letI : Fact q.Prime := ⟨hq⟩
  have hnq : ¬q ∣ 3 := fun h => by
    rcases Nat.prime_three.eq_one_or_self_of_dvd q h with h | h
    · exact hq.ne_one h
    · exact hne h
  have hfour : (4 : ZMod q) ≠ 1 := by
    intro he
    apply hnq
    apply (CharP.cast_eq_zero_iff (ZMod q) q 3).mp
    norm_num
    linear_combination he
  have hminus : q ∣ 2 ^ p - 1 ↔ (2 : ZMod q) ^ p = 1 := by
    rw [← CharP.cast_eq_zero_iff (ZMod q) q]
    simp [Nat.cast_sub (Nat.one_le_pow p 2 (by decide)), sub_eq_zero]
  have hplus : q ∣ 2 ^ p + 1 ↔ (2 : ZMod q) ^ p = -1 := by
    rw [← CharP.cast_eq_zero_iff (ZMod q) q]
    simp [add_eq_zero_iff_eq_neg]
  have hpow : (4 : ZMod q) ^ p = ((2 : ZMod q) ^ p) ^ 2 := by
    rw [← pow_mul, Nat.mul_comm p 2, pow_mul]
    norm_num
  rw [orderOf_eq_prime_iff, and_iff_left hfour, hpow, sq_eq_one_iff, hminus, hplus]

private theorem square_of_odd_pow_one {A : Type*} [Monoid A] {x : A} {p : ℕ}
    (ho : Odd p) (hx : x ^ p = 1) : IsSquare x := by
  obtain ⟨k, hk⟩ := ho
  refine ⟨x ^ (k + 1), ?_⟩
  rw [← pow_add, show k + 1 + (k + 1) = p + 1 by omega, pow_succ, hx, one_mul]

/-- An order witness is confined to one progression. The sign determines which
of `2` and `-2` is a square, excluding the residue class 5 modulo 8. -/
private lemma modulus_filters {p q : ℕ} (hp : 0 < p) (ho : Odd p)
    (hq : q.Prime) (hord : orderOf (4 : ZMod q) = p) :
    2 * p ∣ q - 1 ∧ q % 8 ≠ 5 := by
  letI : Fact q.Prime := ⟨hq⟩
  have hn : (4 : ZMod q) ≠ 0 := by
    intro h
    rw [h, orderOf_zero] at hord
    omega
  have htwo : (4 : ZMod 2) = 0 := by decide
  have hq2 : q ≠ 2 := by
    rintro rfl
    exact hn htwo
  constructor
  · apply ho.coprime_two_left.mul_dvd_of_dvd_of_dvd
    · exact even_iff_two_dvd.mp (hq.even_sub_one hq2)
    · rw [← hord]
      exact ZMod.orderOf_dvd_card_sub_one hn
  · have hpow := pow_orderOf_eq_one (4 : ZMod q)
    rw [hord, show (4 : ZMod q) = (2 : ZMod q) ^ 2 by norm_num,
      ← pow_mul, Nat.mul_comm 2 p, pow_mul, sq_eq_one_iff] at hpow
    rcases hpow with h | h
    · have hs := (ZMod.exists_sq_eq_two_iff hq2).mp (square_of_odd_pow_one ho h)
      omega
    · have hm : (-2 : ZMod q) ^ p = 1 := by rw [ho.neg_pow, h, neg_neg]
      have hs := (ZMod.exists_sq_eq_neg_two_iff hq2).mp (square_of_odd_pow_one ho hm)
      omega

/-- The safe-prime candidate lies below the common square-root cutoff from 9 on. -/
private lemma safe_square_bound {p : ℕ} (hp : 9 ≤ p) : (2 * p + 1) ^ 2 ≤ 2 ^ p - 1 := by
  have hg : (2 * p + 1) ^ 2 + 1 ≤ 2 ^ p := by
    induction p, hp using Nat.le_induction with
    | base => decide
    | succ n hn ih =>
      rw [pow_succ 2 n]
      nlinarith [Nat.mul_le_mul_right n (show 2 ≤ n by omega)]
  omega

/-- Fermat's theorem supplies an order witness when the associated safe prime exists. -/
private lemma safe_order {p : ℕ} (hp : p.Prime) (h9 : 9 ≤ p) (hq : (2 * p + 1).Prime) :
    orderOf (4 : ZMod (2 * p + 1)) = p := by
  letI : Fact p.Prime := ⟨hp⟩
  letI : Fact (2 * p + 1).Prime := ⟨hq⟩
  have ht : (2 : ZMod (2 * p + 1)) ≠ 0 := by
    intro he
    have hd := (CharP.cast_eq_zero_iff (ZMod (2 * p + 1)) (2 * p + 1) 2).mp
      (by simpa only [Nat.cast_ofNat] using he)
    have := Nat.le_of_dvd (by decide : 0 < 2) hd
    omega
  apply orderOf_eq_prime_iff.mpr
  constructor
  · calc
      (4 : ZMod (2 * p + 1)) ^ p = ((2 : ZMod (2 * p + 1)) ^ 2) ^ p := by norm_num
      _ = (2 : ZMod (2 * p + 1)) ^ (2 * p) := (pow_mul _ _ _).symm
      _ = 1 := by simpa using ZMod.pow_card_sub_one_eq_one ht
  · intro he
    have hz : (3 : ZMod (2 * p + 1)) = 0 := by linear_combination he
    have hd := (CharP.cast_eq_zero_iff (ZMod (2 * p + 1)) (2 * p + 1) 3).mp
      (by simpa only [Nat.cast_ofNat] using hz)
    have := Nat.le_of_dvd (by decide : 0 < 3) hd
    omega

private lemma signed_quotient {p q : ℕ} (ho : Odd p) (hq : q.Prime) (hne : q ≠ 3) :
    q ∣ 2 ^ p + 1 ↔ q ∣ (2 ^ p + 1) / 3 := by
  have h3 : 3 ∣ 2 ^ p + 1 := by simpa using ho.nat_add_dvd_pow_add_pow (x := 2) (y := 1)
  have he := Nat.div_mul_cancel h3
  constructor
  · intro hd
    rw [← he] at hd
    rcases hq.dvd_mul.mp hd with h | h
    · exact h
    · rcases Nat.prime_three.eq_one_or_self_of_dvd q h with h | h
      · exact (hq.ne_one h).elim
      · exact (hne h).elim
  · intro hd
    exact hd.trans ⟨3, he.symm⟩

-- Adapted from the composite-exponent argument in Formal Conjectures.
-- Copyright 2025 The Formal Conjectures Authors. Licensed under Apache-2.0.
-- Source: https://github.com/google-deepmind/formal-conjectures/blob/9097e2f90e66d2f6244209cb1c07f7120d17ec53/FormalConjectures/Wikipedia/Mersenne.lean#L91-L126
private lemma prime_of_wagstaff {p : ℕ} (hp_odd : Odd p)
    (hP : ((2 ^ p + 1) / 3).Prime) : p.Prime := by
  by_contra hp_prime
  by_cases hp1 : p = 1
  · subst p
    norm_num at hP
  set q := p.minFac
  have hq_dvd : q ∣ p := Nat.minFac_dvd p
  have hq_ne2 : q ≠ 2 := fun h =>
    Nat.not_even_iff_odd.mpr hp_odd (even_iff_two_dvd.mpr (h ▸ hq_dvd))
  have hq_odd : Odd q := (Nat.minFac_prime hp1).odd_of_ne_two hq_ne2
  obtain ⟨s, hs⟩ := hq_dvd
  have hs_odd : Odd s := (Nat.odd_mul.mp (hs ▸ hp_odd)).2
  have hpow_dvd : 2 ^ q + 1 ∣ 2 ^ p + 1 := by
    grind [one_pow, ← pow_mul, Odd.nat_add_dvd_pow_add_pow (x := 2 ^ q) (y := 1) hs_odd]
  have h3q : 3 ∣ 2 ^ q + 1 := by
    grind [Odd.nat_add_dvd_pow_add_pow (x := 2) (y := 1)]
  have h3p : 3 ∣ 2 ^ p + 1 := h3q.trans hpow_dvd
  obtain ⟨k, hk⟩ := hpow_dvd
  set d := (2 ^ q + 1) / 3 with hd
  have hd_dvd : d ∣ (2 ^ p + 1) / 3 := by
    use k
    grind [mul_comm, Nat.mul_div_assoc, mul_comm]
  have h8 : 8 ≤ 2 ^ q := by
    calc 8 = 2 ^ 3 := by norm_num
      _ ≤ 2 ^ q := Nat.pow_le_pow_right (by norm_num) (by grind [(Nat.minFac_prime hp1).two_le])
  have hd_lt : d < (2 ^ p + 1) / 3 := by
    have hpow : 2 ^ q < 2 ^ p := by
      apply Nat.pow_lt_pow_right <;> grind [Nat.not_prime_iff_minFac_lt]
    grind [Nat.mul_div_cancel_left]
  rcases hP.eq_one_or_self_of_dvd d hd_dvd with h | h <;> grind

/-- At special exponents a small prime of order p for 4 forces small prime
divisors of both signs. The prime 3 is removed from the plus sign. -/
def H1 : Prop :=
  ∀ p : ℕ, p.Prime → 5 ≤ p → OfMersenneLikeForm p →
    (∃ q : ℕ, q.Prime ∧ 2 * p ∣ q - 1 ∧ q % 8 ≠ 5 ∧
      q ^ 2 ≤ 2 ^ p - 1 ∧ orderOf (4 : ZMod q) = p) →
    (∃ r : ℕ, r.Prime ∧ r ^ 2 ≤ 2 ^ p - 1 ∧ r ∣ 2 ^ p - 1) ∧
    (∃ s : ℕ, s.Prime ∧ s ≠ 3 ∧ s ^ 2 ≤ 2 ^ p - 1 ∧ s ∣ 2 ^ p + 1)

/-- At other prime exponents there is a small prime modulus for which
4 has multiplicative order exactly p. The candidate is 1 modulo `2*p` and
lies outside residue class 5 modulo 8. When `2*p+1` is prime it already
supplies the witness. -/
def H2 : Prop :=
  ∀ p : ℕ, p.Prime → 5 ≤ p → ¬OfMersenneLikeForm p →
    ¬(2 * p + 1).Prime →
    ∃ q : ℕ, q.Prime ∧ 2 * p ∣ q - 1 ∧ q % 8 ≠ 5 ∧
      q ^ 2 ≤ 2 ^ p - 1 ∧ orderOf (4 : ZMod q) = p

theorem main : H1 → H2 → type_of% @OMA.S_wp_new_mersenne_conjecture.main := by
  intro hs hn p ho
  by_cases hp : p.Prime
  case neg =>
    have hm : ¬ MersennePrimality p := fun h => hp (Nat.Prime.of_mersenne h)
    have hw : ¬ FermatQuotientPrimality p := fun h => hp (prime_of_wagstaff ho h)
    tauto
  by_cases h5 : 5 ≤ p
  case neg =>
    have h3 : p = 3 := by
      have := hp.two_le
      obtain ⟨x, hx⟩ := ho
      omega
    subst p
    have hf : OfMersenneLikeForm 3 := ⟨1, Or.inl rfl⟩
    have hm : MersennePrimality 3 := (by decide : Nat.Prime 7)
    have hw : FermatQuotientPrimality 3 := (by decide : Nat.Prime 3)
    exact ⟨fun _ => hw, fun _ => hm, fun _ => hf⟩
  let M := 2 ^ p - 1
  let W := (2 ^ p + 1) / 3
  have hpow : 32 ≤ 2 ^ p := (show 2 ^ 5 ≤ 2 ^ p from Nat.pow_le_pow_right (by decide) h5)
  have h3 : 3 ∣ 2 ^ p + 1 := by simpa using ho.nat_add_dvd_pow_add_pow (x := 2) (y := 1)
  have hmul : W * 3 = 2 ^ p + 1 := Nat.div_mul_cancel h3
  have mlo : 2 ≤ M := by dsimp [M]; omega
  have wlo : 3 ≤ W := by omega
  have leM : W ≤ M := by dsimp [M]; omega
  have msq : M < M ^ 2 := by nlinarith [Nat.mul_le_mul_right M mlo]
  have wsq : M < W ^ 2 := by
    have hm : M + 2 = W * 3 := by dsimp [M]; omega
    nlinarith [Nat.mul_le_mul_right W wlo]
  have mtest := small_factor_iff M M mlo le_rfl msq
  have wtest := small_factor_iff W M (by omega) leM wsq
  obtain ⟨hm3, hw3⟩ := no_three hp h5 ho
  have combined :
      (∃ q : ℕ, q.Prime ∧ 2 * p ∣ q - 1 ∧ q % 8 ≠ 5 ∧
        q ^ 2 ≤ M ∧ orderOf (4 : ZMod q) = p) ↔
        ¬M.Prime ∨ ¬W.Prime := by
    constructor
    · rintro ⟨q, hq, _, _, hcut, hord⟩
      have hne : q ≠ 3 := by
        rintro rfl
        rw [show (4 : ZMod 3) = 1 by decide, orderOf_one] at hord
        omega
      rcases (sign_divisors hp hq hne).mp hord with hm | hw
      · exact Or.inl (mtest.mpr ⟨q, hq, hcut, hm⟩)
      · exact Or.inr (wtest.mpr ⟨q, hq, hcut, (signed_quotient ho hq hne).mp hw⟩)
    · rintro (hm | hw)
      · obtain ⟨q, hq, hcut, hd⟩ := mtest.mp hm
        have hne : q ≠ 3 := fun h => hm3 (h ▸ hd)
        have hord := (sign_divisors hp hq hne).mpr (Or.inl hd)
        obtain ⟨hcong, hres⟩ := modulus_filters hp.pos ho hq hord
        exact ⟨q, hq, hcong, hres, hcut, hord⟩
      · obtain ⟨q, hq, hcut, hd⟩ := wtest.mp hw
        have hne : q ≠ 3 := by
          rintro rfl
          exact hw3 hd
        have hord := (sign_divisors hp hq hne).mpr (Or.inr ((signed_quotient ho hq hne).mpr hd))
        obtain ⟨hcong, hres⟩ := modulus_filters hp.pos ho hq hord
        exact ⟨q, hq, hcong, hres, hcut, hord⟩
  change (OfMersenneLikeForm p ∧ M.Prime → W.Prime) ∧
    (OfMersenneLikeForm p ∧ W.Prime → M.Prime) ∧
    (M.Prime ∧ W.Prime → OfMersenneLikeForm p)
  by_cases hform : OfMersenneLikeForm p
  · have pair : ¬M.Prime ∨ ¬W.Prime → ¬M.Prime ∧ ¬W.Prime := by
      intro h
      obtain ⟨⟨r, hr, hrcut, hrd⟩, ⟨s, hsp, hs3, hscut, hsd⟩⟩ := hs p hp h5 hform (combined.mpr h)
      exact ⟨mtest.mpr ⟨r, hr, hrcut, hrd⟩,
        wtest.mpr ⟨s, hsp, hscut, (signed_quotient ho hsp hs3).mp hsd⟩⟩
    tauto
  · have h : ¬M.Prime ∨ ¬W.Prime := by
      apply combined.mp
      by_cases hq : (2 * p + 1).Prime
      · have h9 : 9 ≤ p := by
          by_contra! hsmall
          have heither : p = 5 ∨ p = 7 := by
            obtain ⟨k, hk⟩ := ho
            omega
          rcases heither with rfl | rfl
          · exact hform ⟨2, Or.inl rfl⟩
          · exact hform ⟨3, Or.inr (Or.inl rfl)⟩
        have hord := safe_order hp h9 hq
        obtain ⟨hcong, hres⟩ := modulus_filters hp.pos ho hq hord
        exact ⟨2*p+1, hq, hcong, hres, safe_square_bound h9, hord⟩
      · exact hn p hp h5 hform hq
    tauto

end OMA.R_wp_new_mersenne_conjecture_R2
