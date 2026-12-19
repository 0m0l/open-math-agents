import OMAStatements.S_mo_504015

/-!
Reduction of MathOverflow 504015 (existence of a prime modulus p > q for which a given prime q
is a primitive root) into the two odd prime residue classes q % 4 = 1 and q % 4 = 3 for q >= 31.

Above H1 and H2 we establish unconditionally:
1. Order divisibility orderOf (q : ZMod p) | p - 1 and the prime-divisor primitive root criterion
   orderOf (q : ZMod p) = p - 1 <-> forall r prime dividing p - 1, q ^ ((p - 1) / r) != 1 (mod p).
2. Quadratic nonresidue necessity: whenever orderOf (q : ZMod p) = p - 1 for primes q < p, q is not
   a square modulo p and jacobiSym q p = -1.
3. Quadratic reciprocity consequences for odd primes q < p:
   - if q % 4 = 1, any primitive-root modulus p > q satisfies jacobiSym p q = -1;
   - if q % 4 = 3, any primitive-root modulus p > q satisfies
     jacobiSym p q = (if p % 4 = 1 then -1 else 1);
   yielding exact bidirectional equivalences with the reciprocity-enriched subgoals.
4. Complete unconditional verification of explicit prime witnesses p > q for all ten primes q < 31
   (q in {2, 3, 5, 7, 11, 13, 17, 19, 23, 29}).
-/

namespace OMA.R_mo_504015_R1

/-- For `0 < q < p`, the residue class of `q` in `ZMod p` is nonzero. -/
private lemma natCast_zmod_ne_zero {q p : ℕ} (hq : 0 < q) (hqp : q < p) :
    (q : ZMod p) ≠ 0 := by
  intro h
  rw [ZMod.natCast_eq_zero_iff] at h
  have hle : p ≤ q := Nat.le_of_dvd hq h
  omega

/-- Fermat's Little Theorem for `0 < q < p` when `p` is prime. -/
private lemma fermat_pow_eq_one {q p : ℕ} (hp : p.Prime) (hq : 0 < q) (hqp : q < p) :
    (q : ZMod p) ^ (p - 1) = 1 := by
  have : Fact p.Prime := ⟨hp⟩
  exact ZMod.pow_card_sub_one_eq_one (natCast_zmod_ne_zero hq hqp)

/-- For prime `p` and `0 < q < p`, the multiplicative order of `q` modulo `p` divides `p - 1`. -/
private lemma orderOf_dvd_pred {q p : ℕ} (hp : p.Prime) (hq : 0 < q) (hqp : q < p) :
    orderOf (q : ZMod p) ∣ p - 1 :=
  orderOf_dvd_iff_pow_eq_one.mpr (fermat_pow_eq_one hp hq hqp)

/-- Prime-divisor primitive root test: for prime `p` and `0 < q < p`, `q` has multiplicative order
`p - 1` modulo `p` if and only if `q ^ ((p - 1) / r) ≠ 1` in `ZMod p` for every prime `r ∣ p - 1`. -/
private lemma orderOf_eq_pred_iff {q p : ℕ} (hp : p.Prime) (hq : 0 < q) (hqp : q < p) :
    orderOf (q : ZMod p) = p - 1 ↔
      ∀ r : ℕ, r.Prime → r ∣ p - 1 → (q : ZMod p) ^ ((p - 1) / r) ≠ 1 := by
  constructor
  · intro hord r hr hdvd hpow
    have hdvd' : orderOf (q : ZMod p) ∣ (p - 1) / r :=
      orderOf_dvd_iff_pow_eq_one.mpr hpow
    rw [hord] at hdvd'
    have hmul : r * ((p - 1) / r) = p - 1 := Nat.mul_div_cancel' hdvd
    have hpos : 0 < (p - 1) / r := by
      rcases Nat.eq_zero_or_pos ((p - 1) / r) with h0 | hpos
      · rw [h0, mul_zero] at hmul
        omega
      · exact hpos
    have hle : p - 1 ≤ (p - 1) / r := Nat.le_of_dvd hpos hdvd'
    have hr2 : 2 ≤ r := hr.two_le
    nlinarith
  · intro hd
    exact orderOf_eq_of_pow_and_pow_div_prime (by omega) (fermat_pow_eq_one hp hq hqp) hd

/-- Quadratic nonresidue necessity: if prime `q` is a primitive root modulo a prime `p > q`,
then `q` is not a square in `ZMod p`. -/
private lemma not_isSquare_of_orderOf_eq_pred {q p : ℕ}
    (hq : q.Prime) (hp : p.Prime) (hqp : q < p) (hord : orderOf (q : ZMod p) = p - 1) :
    ¬ IsSquare (q : ZMod p) := by
  have : Fact p.Prime := ⟨hp⟩
  have hq2 : 2 ≤ q := hq.two_le
  have hp_odd : Odd p := hp.eq_two_or_odd'.resolve_left (by omega)
  have hp_mod2 : p % 2 = 1 := Nat.odd_iff.mp hp_odd
  have hdvd2 : 2 ∣ p - 1 := ⟨(p - 1) / 2, by omega⟩
  have hpow_ne : (q : ZMod p) ^ ((p - 1) / 2) ≠ 1 :=
    (orderOf_eq_pred_iff hp hq.pos hqp).mp hord 2 Nat.prime_two hdvd2
  have hdiv_eq : (p - 1) / 2 = p / 2 := by omega
  rw [hdiv_eq] at hpow_ne
  rw [ZMod.euler_criterion p (natCast_zmod_ne_zero hq.pos hqp)]
  exact hpow_ne

/-- Jacobi symbol necessity: if prime `q` is a primitive root modulo a prime `p > q`,
then `jacobiSym q p = -1`. -/
private lemma jacobiSym_eq_neg_one_of_orderOf_eq_pred {q p : ℕ}
    (hq : q.Prime) (hp : p.Prime) (hqp : q < p) (hord : orderOf (q : ZMod p) = p - 1) :
    jacobiSym q p = -1 := by
  have : Fact p.Prime := ⟨hp⟩
  rw [ZMod.nonsquare_iff_jacobiSym_eq_neg_one]
  simpa only [Int.cast_natCast] using not_isSquare_of_orderOf_eq_pred hq hp hqp hord

/-- Quadratic reciprocity for `q % 4 = 1`: if prime `q ≡ 1 (mod 4)` is a primitive root modulo
a prime `p > q`, then `jacobiSym p q = -1`. -/
private lemma jacobiSym_flip_of_mod_four_eq_one {q p : ℕ}
    (hq : q.Prime) (hp : p.Prime) (hqp : q < p) (hq4 : q % 4 = 1)
    (hord : orderOf (q : ZMod p) = p - 1) :
    jacobiSym p q = -1 := by
  have hq2 : 2 ≤ q := hq.two_le
  have hp_odd : Odd p := hp.eq_two_or_odd'.resolve_left (by omega)
  have hjp : jacobiSym q p = -1 := jacobiSym_eq_neg_one_of_orderOf_eq_pred hq hp hqp hord
  rw [← jacobiSym.quadratic_reciprocity_one_mod_four hq4 hp_odd]
  exact hjp

/-- Quadratic reciprocity for `q % 4 = 3`: if prime `q ≡ 3 (mod 4)` is a primitive root modulo
a prime `p > q`, then `jacobiSym p q = -1` when `p % 4 = 1` and `jacobiSym p q = 1` otherwise. -/
private lemma jacobiSym_flip_of_mod_four_eq_three {q p : ℕ}
    (hq : q.Prime) (hp : p.Prime) (hqp : q < p) (hq4 : q % 4 = 3)
    (hord : orderOf (q : ZMod p) = p - 1) :
    jacobiSym p q = (if p % 4 = 1 then -1 else 1) := by
  have hq2 : 2 ≤ q := hq.two_le
  have hq_odd : Odd q := hq.eq_two_or_odd'.resolve_left (by omega)
  have hp_odd : Odd p := hp.eq_two_or_odd'.resolve_left (by omega)
  have hp_mod2 : p % 2 = 1 := Nat.odd_iff.mp hp_odd
  have hjp : jacobiSym q p = -1 := jacobiSym_eq_neg_one_of_orderOf_eq_pred hq hp hqp hord
  have hp4 : p % 4 = 1 ∨ p % 4 = 3 := by omega
  rcases hp4 with hp1 | hp3
  · rw [if_pos hp1, ← jacobiSym.quadratic_reciprocity_one_mod_four' hq_odd hp1]
    exact hjp
  · have hp1_ne : p % 4 ≠ 1 := by omega
    rw [if_neg hp1_ne]
    have hqr : jacobiSym q p = -jacobiSym p q :=
      jacobiSym.quadratic_reciprocity_three_mod_four hq4 hp3
    linarith

/-- Equivalence between primitive-root existence and the reciprocity-enriched condition when
`q` is prime with `q % 4 = 1`. -/
private lemma exists_primRoot_iff_of_mod_four_eq_one {q : ℕ}
    (hq : q.Prime) (hq4 : q % 4 = 1) :
    (∃ p : ℕ, p.Prime ∧ q < p ∧ orderOf (q : ZMod p) = p - 1) ↔
      (∃ p : ℕ, p.Prime ∧ q < p ∧ jacobiSym p q = -1 ∧ orderOf (q : ZMod p) = p - 1) := by
  constructor
  · rintro ⟨p, hp, hqp, hord⟩
    exact ⟨p, hp, hqp, jacobiSym_flip_of_mod_four_eq_one hq hp hqp hq4 hord, hord⟩
  · rintro ⟨p, hp, hqp, _, hord⟩
    exact ⟨p, hp, hqp, hord⟩

/-- Equivalence between primitive-root existence and the reciprocity-enriched condition when
`q` is prime with `q % 4 = 3`. -/
private lemma exists_primRoot_iff_of_mod_four_eq_three {q : ℕ}
    (hq : q.Prime) (hq4 : q % 4 = 3) :
    (∃ p : ℕ, p.Prime ∧ q < p ∧ orderOf (q : ZMod p) = p - 1) ↔
      (∃ p : ℕ, p.Prime ∧ q < p ∧ jacobiSym p q = (if p % 4 = 1 then -1 else 1) ∧
        orderOf (q : ZMod p) = p - 1) := by
  constructor
  · rintro ⟨p, hp, hqp, hord⟩
    exact ⟨p, hp, hqp, jacobiSym_flip_of_mod_four_eq_three hq hp hqp hq4 hord, hord⟩
  · rintro ⟨p, hp, hqp, _, hord⟩
    exact ⟨p, hp, hqp, hord⟩

/-- Sufficient condition for `orderOf (q : ZMod p) = p - 1` when `p - 1 = 2 ^ a * s ^ b`
with `s` prime. -/
private lemma orderOf_eq_pred_of_prime_pow_mul {q p a b s : ℕ}
    (hp : p.Prime) (hs : s.Prime) (hq : 0 < q) (hqp : q < p)
    (hpred : p - 1 = 2 ^ a * s ^ b)
    (h2 : (q : ZMod p) ^ ((p - 1) / 2) ≠ 1)
    (hs_pow : (q : ZMod p) ^ ((p - 1) / s) ≠ 1) :
    orderOf (q : ZMod p) = p - 1 := by
  rw [orderOf_eq_pred_iff hp hq hqp]
  intro r hr hdvd
  rw [hpred] at hdvd
  rcases hr.dvd_mul.mp hdvd with hd2 | hds
  · have hr2 : r = 2 :=
      (Nat.prime_dvd_prime_iff_eq hr Nat.prime_two).mp (hr.dvd_of_dvd_pow hd2)
    rw [hr2]
    exact h2
  · have hrs : r = s :=
      (Nat.prime_dvd_prime_iff_eq hr hs).mp (hr.dvd_of_dvd_pow hds)
    rw [hrs]
    exact hs_pow

private lemma primRoot_two : ∃ p : ℕ, p.Prime ∧ 2 < p ∧ orderOf (2 : ZMod p) = p - 1 :=
  ⟨3, by decide, by decide,
    orderOf_eq_pred_of_prime_pow_mul (a := 1) (b := 0) (s := 2)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)⟩

private lemma primRoot_three : ∃ p : ℕ, p.Prime ∧ 3 < p ∧ orderOf (3 : ZMod p) = p - 1 :=
  ⟨5, by decide, by decide,
    orderOf_eq_pred_of_prime_pow_mul (a := 2) (b := 0) (s := 2)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)⟩

private lemma primRoot_five : ∃ p : ℕ, p.Prime ∧ 5 < p ∧ orderOf (5 : ZMod p) = p - 1 :=
  ⟨7, by decide, by decide,
    orderOf_eq_pred_of_prime_pow_mul (a := 1) (b := 1) (s := 3)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)⟩

private lemma primRoot_seven : ∃ p : ℕ, p.Prime ∧ 7 < p ∧ orderOf (7 : ZMod p) = p - 1 :=
  ⟨11, by decide, by decide,
    orderOf_eq_pred_of_prime_pow_mul (a := 1) (b := 1) (s := 5)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)⟩

private lemma primRoot_eleven : ∃ p : ℕ, p.Prime ∧ 11 < p ∧ orderOf (11 : ZMod p) = p - 1 :=
  ⟨13, by decide, by decide,
    orderOf_eq_pred_of_prime_pow_mul (a := 2) (b := 1) (s := 3)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)⟩

private lemma primRoot_thirteen : ∃ p : ℕ, p.Prime ∧ 13 < p ∧ orderOf (13 : ZMod p) = p - 1 :=
  ⟨19, by decide, by decide,
    orderOf_eq_pred_of_prime_pow_mul (a := 1) (b := 2) (s := 3)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)⟩

private lemma primRoot_seventeen : ∃ p : ℕ, p.Prime ∧ 17 < p ∧ orderOf (17 : ZMod p) = p - 1 :=
  ⟨23, by decide, by decide,
    orderOf_eq_pred_of_prime_pow_mul (a := 1) (b := 1) (s := 11)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)⟩

private lemma primRoot_nineteen : ∃ p : ℕ, p.Prime ∧ 19 < p ∧ orderOf (19 : ZMod p) = p - 1 :=
  ⟨23, by decide, by decide,
    orderOf_eq_pred_of_prime_pow_mul (a := 1) (b := 1) (s := 11)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)⟩

private lemma primRoot_twenty_three : ∃ p : ℕ, p.Prime ∧ 23 < p ∧ orderOf (23 : ZMod p) = p - 1 :=
  ⟨47, by decide, by decide,
    orderOf_eq_pred_of_prime_pow_mul (a := 1) (b := 1) (s := 23)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)⟩

private lemma primRoot_twenty_nine : ∃ p : ℕ, p.Prime ∧ 29 < p ∧ orderOf (29 : ZMod p) = p - 1 :=
  ⟨41, by decide, by decide,
    orderOf_eq_pred_of_prime_pow_mul (a := 3) (b := 1) (s := 5)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)⟩

/-- Exhaustive enumeration of all primes strictly below `31`. -/
private lemma prime_lt_31_cases {q : ℕ} (hq : q.Prime) (hlt : q < 31) :
    q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 11 ∨ q = 13 ∨ q = 17 ∨ q = 19 ∨ q = 23 ∨ q = 29 := by
  have h : ∀ n < 31, n.Prime →
      n = 2 ∨ n = 3 ∨ n = 5 ∨ n = 7 ∨ n = 11 ∨ n = 13 ∨ n = 17 ∨ n = 19 ∨ n = 23 ∨ n = 29 := by
    decide
  exact h q hlt hq

/-- Unconditional existence of a prime modulus `p > q` with `orderOf (q : ZMod p) = p - 1`
for every prime `q < 31`. -/
private lemma exists_primRoot_of_lt_31 {q : ℕ} (hq : q.Prime) (hlt : q < 31) :
    ∃ p : ℕ, p.Prime ∧ q < p ∧ orderOf (q : ZMod p) = p - 1 := by
  rcases prime_lt_31_cases hq hlt with
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact primRoot_two
  · exact primRoot_three
  · exact primRoot_five
  · exact primRoot_seven
  · exact primRoot_eleven
  · exact primRoot_thirteen
  · exact primRoot_seventeen
  · exact primRoot_nineteen
  · exact primRoot_twenty_three
  · exact primRoot_twenty_nine

/-- Subgoal 1: existence of a primitive-root prime `p > q` (necessarily satisfying
`jacobiSym p q = -1` by quadratic reciprocity) for every prime `q ≥ 31` with `q ≡ 1 (mod 4)`. -/
def H1 : Prop :=
  ∀ q : ℕ, q.Prime → 31 ≤ q → q % 4 = 1 →
    ∃ p : ℕ, p.Prime ∧ q < p ∧ jacobiSym p q = -1 ∧ orderOf (q : ZMod p) = p - 1

/-- Subgoal 2: existence of a primitive-root prime `p > q` (necessarily satisfying
`jacobiSym p q = if p % 4 = 1 then -1 else 1` by quadratic reciprocity) for every prime `q ≥ 31`
with `q ≡ 3 (mod 4)`. -/
def H2 : Prop :=
  ∀ q : ℕ, q.Prime → 31 ≤ q → q % 4 = 3 →
    ∃ p : ℕ, p.Prime ∧ q < p ∧ jacobiSym p q = (if p % 4 = 1 then -1 else 1) ∧
      orderOf (q : ZMod p) = p - 1

theorem main : H1 → H2 → type_of% @OMA.S_mo_504015.main := by
  intro h1 h2 q hq
  rcases lt_or_ge q 31 with hlt | hge
  · exact exists_primRoot_of_lt_31 hq hlt
  · have hq_odd : Odd q := hq.eq_two_or_odd'.resolve_left (by omega)
    have hq_mod2 : q % 2 = 1 := Nat.odd_iff.mp hq_odd
    have hq4 : q % 4 = 1 ∨ q % 4 = 3 := by omega
    rcases hq4 with hq1 | hq3
    · exact (exists_primRoot_iff_of_mod_four_eq_one hq hq1).mpr (h1 q hq hge hq1)
    · exact (exists_primRoot_iff_of_mod_four_eq_three hq hq3).mpr (h2 q hq hge hq3)

end OMA.R_mo_504015_R1
