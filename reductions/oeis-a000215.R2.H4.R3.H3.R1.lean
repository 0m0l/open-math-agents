import OMAReductions.R_oeis_a000215_R2_H4_R3

-- Reduction oeis-a000215.R2.H4.R3.H3.R1 of step oeis-a000215.R2.H4.R3.H3
-- Credit: @kumagi

/-!
# A gap for proper factors of a square plus one

Write x = P s with P = 4 p^j, j positive. A proper factor of x² + 1
congruent to one modulo P gives s² = ab + h with a+b = Ph. The two
smallest exceptional values are incompatible with the original test.
This strengthens the previous cubic threshold and works at every
odd prime-power layer. Credit to @liangzhang44 for the imported
splitting lemmas and @thepigeonslastflight for the 8·3^k obstruction.
-/

namespace OMA.R_oeis_a000215_R2_H4_R3_H3_R1

open OMA.R_oeis_a000215_R2_H4_R3

/-- The square-plus-one prime case can occur only at multiples of eight. -/
def H1 : Prop := ∀ x : ℕ, 4 < x → 4 ∣ x → ¬ (x - 1).Prime →
    (¬ ∃ s : ℕ, x = 2 ^ s) →
    (∀ p k : ℕ, p.Prime → p ≠ 2 → k ≠ 0 →
      x ≠ 4 * p ^ k ∧ (x = 8 * p ^ k → p = 3 ∧ k % 4 = 3) ∧
      x ≠ 12 * p ^ k) →
    (∀ p r a : ℕ, p.Prime → r.Prime → p ≠ 2 → r ≠ 2 → a ≠ 0 →
      p^a < r → x = 4*p^a*r → p = 3 ∧ 1 < a ∧ 5 ∣ x-1) →
    (∀ k : ℕ, k ≠ 0 → x ≠ 36*11^k ∧ x ≠ 36*71^k) →
    (x % 8 = 4 → ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q ≠ r ∧ q ∣ x ^ 2 + 1 ∧
      r ∣ x ^ 2 + 1 ∧ q % 16 ≠ 1 ∧ r % 16 ≠ 1 ∧ jacobiSym (x + 1 : ℕ) q = -1) →
    (∀ m : ℕ, m ∣ x ^ 2 + 1 → m < 2 ^ (m.primeFactors.lcm fun q => x.gcd (q - 1))) →
    (x % 8 = 4 → ∀ q e h : ℕ, q.Prime → 0 < e → q ^ e * (2 ^ h + 1) ≠ x ^ 2 + 1) →
    (∀ c r : ℕ, r.Prime → c < r → x = c * r →
      100 < c ∧ 64 * r ≤ c ^ 2 ∧ x - 1 ∣ 2 ^ c - 1 ∧ (x + 1 ∣ 2 ^ c - 1 ∨ (x + 1).Prime)) →
    x % 8 = 0 → (x^2 + 1).Prime →
    ¬ (x ^ 4 - 1 ∣ 2 ^ x - 1)

/-- A large prime power permits a smaller exponent on the upper factor.
Only the lower factor is left to test at the original exponent. -/
def H2 : Prop := ∀ x : ℕ, 4 < x → 4 ∣ x → ¬ (x - 1).Prime →
    (¬ ∃ s : ℕ, x = 2 ^ s) →
    (∀ p k : ℕ, p.Prime → p ≠ 2 → k ≠ 0 →
      x ≠ 4 * p ^ k ∧ (x = 8 * p ^ k → p = 3 ∧ k % 4 = 3) ∧
      x ≠ 12 * p ^ k) →
    (∀ p r a : ℕ, p.Prime → r.Prime → p ≠ 2 → r ≠ 2 → a ≠ 0 →
      p^a < r → x = 4*p^a*r → p = 3 ∧ 1 < a ∧ 5 ∣ x-1) →
    (∀ k : ℕ, k ≠ 0 → x ≠ 36*11^k ∧ x ≠ 36*71^k) →
    (x % 8 = 4 → ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q ≠ r ∧ q ∣ x ^ 2 + 1 ∧
      r ∣ x ^ 2 + 1 ∧ q % 16 ≠ 1 ∧ r % 16 ≠ 1 ∧ jacobiSym (x + 1 : ℕ) q = -1) →
    (∀ m : ℕ, m ∣ x ^ 2 + 1 → m < 2 ^ (m.primeFactors.lcm fun q => x.gcd (q - 1))) →
    (x % 8 = 4 → ∀ q e h : ℕ, q.Prime → 0 < e → q ^ e * (2 ^ h + 1) ≠ x ^ 2 + 1) →
    (∀ c r : ℕ, r.Prime → c < r → x = c * r →
      100 < c ∧ 64 * r ≤ c ^ 2 ∧ x - 1 ∣ 2 ^ c - 1 ∧ (x + 1 ∣ 2 ^ c - 1 ∨ (x + 1).Prime)) →
    ¬ (x^2 + 1).Prime →
    (∃ p j s : ℕ, p.Prime ∧ p ≠ 2 ∧ x = 4 * p^(j+1) * s ∧
      (s^2 + 8 < 12 * p^(j+1) ∨ (s % 2 = 1 ∧ s^2 + 15 < 16 * p^(j+1))) ∧
      ∀ t k : ℕ, 0 < k → x = t * p^(j+k) → x^2 + 1 ∣ 2^(t * p^j) - 1) →
    ¬ (x ^ 2 - 1 ∣ 2 ^ x - 1)

/-- All odd prime powers are small relative to their complementary factors. -/
def H3 : Prop := ∀ x : ℕ, 4 < x → 4 ∣ x → ¬ (x - 1).Prime →
    (¬ ∃ s : ℕ, x = 2 ^ s) →
    (∀ p k : ℕ, p.Prime → p ≠ 2 → k ≠ 0 →
      x ≠ 4 * p ^ k ∧ (x = 8 * p ^ k → p = 3 ∧ k % 4 = 3) ∧
      x ≠ 12 * p ^ k) →
    (∀ p r a : ℕ, p.Prime → r.Prime → p ≠ 2 → r ≠ 2 → a ≠ 0 →
      p^a < r → x = 4*p^a*r → p = 3 ∧ 1 < a ∧ 5 ∣ x-1) →
    (∀ k : ℕ, k ≠ 0 → x ≠ 36*11^k ∧ x ≠ 36*71^k) →
    (x % 8 = 4 → ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q ≠ r ∧ q ∣ x ^ 2 + 1 ∧
      r ∣ x ^ 2 + 1 ∧ q % 16 ≠ 1 ∧ r % 16 ≠ 1 ∧ jacobiSym (x + 1 : ℕ) q = -1) →
    (∀ m : ℕ, m ∣ x ^ 2 + 1 → m < 2 ^ (m.primeFactors.lcm fun q => x.gcd (q - 1))) →
    (x % 8 = 4 → ∀ q e h : ℕ, q.Prime → 0 < e → q ^ e * (2 ^ h + 1) ≠ x ^ 2 + 1) →
    (∀ c r : ℕ, r.Prime → c < r → x = c * r →
      100 < c ∧ 64 * r ≤ c ^ 2 ∧ x - 1 ∣ 2 ^ c - 1 ∧ (x + 1 ∣ 2 ^ c - 1 ∨ (x + 1).Prime)) →
    ¬ (x^2 + 1).Prime →
    (∀ p j s : ℕ, p.Prime → p ≠ 2 → x = 4 * p^(j+1) * s →
      12 * p^(j+1) ≤ s^2 + 8 ∧ (s % 2 = 1 → 16 * p^(j+1) ≤ s^2 + 15)) →
    ¬ (x ^ 4 - 1 ∣ 2 ^ x - 1)

lemma square_residue (s : ℕ) : s^2 % 8 = 0 ∨ s^2 % 8 = 1 ∨ s^2 % 8 = 4 := by
  have e : s^2 % 8 = (s % 8)^2 % 8 := Nat.pow_mod s 2 8
  rw [e]
  have h := Nat.mod_lt s (by decide : 0 < 8)
  interval_cases s % 8 <;> decide

/-- The only ways to fall below the bounds in the lattice equation. -/
lemma gap {r s a b h : ℕ} (ha : 0 < a) (hb : 0 < b) (hh : 0 < h)
    (sum : a + b = 4*r*h) (sq : s^2 = a*b+h)
    (e1 : s^2 ≠ 4*r) (e2 : s^2 ≠ 8*r+1) :
    12*r ≤ s^2+8 ∧ (s % 2 = 1 → 16*r ≤ s^2+15) := by
  have res := square_residue s
  have odd : s % 2 = 1 → s^2 % 2 = 1 := by
    intro e
    rw [Nat.pow_mod, e]
  have bound (m : ℕ) (am : m ≤ a) (bm : m ≤ b) :
      m*(a+b) ≤ a*b+m^2 := by
    obtain ⟨u, rfl⟩ := Nat.exists_eq_add_of_le am
    obtain ⟨v, rfl⟩ := Nat.exists_eq_add_of_le bm
    nlinarith [Nat.zero_le (u*v)]
  have rh := Nat.mul_le_mul_left (4*r) hh
  by_cases big : 4 ≤ a ∧ 4 ≤ b
  · have := bound 4 big.1 big.2
    omega
  have small (i z : ℕ) (hi : 0 < i) (lt : i < 4)
      (su : i + z = 4*r*h) (eq : s^2 = i*z+h) :
      12*r ≤ s^2+8 ∧ (s % 2 = 1 → 16*r ≤ s^2+15) := by
    have mul (n : ℕ) (le : n ≤ h) := Nat.mul_le_mul_left (4*r) le
    interval_cases i
    · by_cases ht : h ≤ 3
      · interval_cases h <;> omega
      · have := mul 4 (by omega)
        omega
    · by_cases ht : h = 1
      · subst h
        omega
      · have := mul 2 (by omega)
        omega
    · by_cases ht : h = 1
      · subst h
        omega
      · have := mul 2 (by omega)
        omega
  by_cases l : a < 4
  · exact small a b ha l sum sq
  · exact small b a hb (by omega) ((add_comm b a).trans sum) (by rw [mul_comm b a]; exact sq)

lemma divisor_gap {r s w d : ℕ} (hr : 0 < r) (hw : 1 < w) (hd : 1 < d)
    (modw : 4*r ∣ w-1) (fac : w*d = (4*r*s)^2+1)
    (e1 : s^2 ≠ 4*r) (e2 : s^2 ≠ 8*r+1) :
    12*r ≤ s^2+8 ∧ (s % 2 = 1 → 16*r ≤ s^2+15) := by
  have e : w*d = 4*r*(4*r*s^2)+1 := by rw [fac]; ring
  obtain ⟨a,b,ha,hb,eq⟩ := plus_shape (by omega : 0 < 4*r) hw hd modw e
  have dv : 4*r ∣ a+b := by
    apply (Nat.dvd_add_right (dvd_mul_right (4*r) (a*b))).mp
    rw [← mul_assoc, ← add_assoc, eq]
    exact dvd_mul_right _ _
  obtain ⟨h,hdef⟩ := dv
  have hp : 0 < h := Nat.pos_of_ne_zero (by intro hz; rw [hz,mul_zero] at hdef; omega)
  have e' : s^2 = a*b+h := by
    apply Nat.eq_of_mul_eq_mul_left (by omega : 0 < 4*r)
    rw [mul_add, ← hdef, ← mul_assoc, ← add_assoc, eq]
  exact gap ha hb hp hdef e' e1 e2

-- Adapted from @thepigeonslastflight, reductions/oeis-a000215.R2.H4.R1.lean,
-- using the imported split_test in place of small_divisor_sq.
lemma pow_period (a n P q : ℕ) (h : a ^ P ≡ 1 [MOD q]) : a ^ n ≡ a ^ (n % P) [MOD q] := by
  have e : a ^ n = (a ^ P) ^ (n / P) * a ^ (n % P) := by
    rw [← pow_mul, ← pow_add, Nat.div_add_mod]
  rw [e]
  simpa using (h.pow (n / P)).mul_right (a ^ (n % P))

/-- The class k = 3 mod 4 that R1 left open also fails the test. Modulo 9, x - 1 = 8 * 3^k - 1
    must agree with a divisor of 2^24 - 1 that divides x - 1. Every such divisor that is 8 mod 9
    contains 7, 17 or 241, and none of these divides 8 * 3^k - 1 when k = 3 mod 4. -/
theorem eight_three_fails (k : ℕ) (hk : k ≠ 0) :
    ¬ ((8 * 3 ^ k) ^ 4 - 1 ∣ 2 ^ (8 * 3 ^ k) - 1) := by
  intro test
  have k4 := OMA.R_oeis_a000215_R2.eight_three_exponent k hk test
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
  let x := 8 * 3 ^ (j + 1)
  have hx : x = 8 * 3 * 3 ^ j := by dsimp [x]; ring
  have xpos : 0 < x := by positivity
  have x1 : x - 1 ∣ 2 ^ x - 1 := (Nat.sub_one_dvd_pow_sub_one x 4).trans test
  have x1' : x - 1 ∣ 2 ^ (8 * 3 * 3 ^ j) - 1 := by rw [← hx]; exact x1
  have x3 : 3 ∣ x := dvd_mul_of_dvd_right (dvd_pow_self 3 (by omega)) 8
  have x9 : 9 ∣ x := by
    have : 9 ∣ 3 ^ (j + 1) := by
      rw [show (9 : ℕ) = 3 ^ 2 by norm_num]; exact pow_dvd_pow 3 (by omega)
    exact dvd_mul_of_dvd_right this 8
  have n3 : ¬ 3 ∣ x - 1 := by omega
  rw [show 8 * 3 * 3 ^ j = 8 * 3 ^ (1 + j) by ring] at x1'
  obtain ⟨w,d,fac,hd,hw,_⟩ :=
    split_test 8 3 1 j (x - 1) (by decide) Nat.prime_three n3 x1'
  rw [pow_one] at hd
  have dx : d ∣ x-1 := ⟨w,fac.trans (mul_comm w d)⟩
  have cong : x-1 ≡ d [MOD 9] := by
    rw [fac]
    simpa using hw.mul_right d
  have d9 : d % 9 = 8 := by
    have c : (x - 1) % 9 = d % 9 := cong
    omega
  have hd' : d ∣ 7 * (17 * (241 * 585)) := by
    have e : 2 ^ (8 * 3) - 1 = 7 * (17 * (241 * 585)) := by norm_num
    rwa [e] at hd
  have key : 7 ∣ d ∨ 17 ∣ d ∨ 241 ∣ d := by
    by_contra! h
    have c7 : d.Coprime 7 := ((Nat.Prime.coprime_iff_not_dvd (by norm_num)).mpr h.1).symm
    have c17 : d.Coprime 17 := ((Nat.Prime.coprime_iff_not_dvd (by norm_num)).mpr h.2.1).symm
    have c241 : d.Coprime 241 := ((Nat.Prime.coprime_iff_not_dvd (by norm_num)).mpr h.2.2).symm
    have d585 : d ∣ 585 :=
      c241.dvd_of_dvd_mul_left (c17.dvd_of_dvd_mul_left (c7.dvd_of_dvd_mul_left hd'))
    have dle := Nat.le_of_dvd (by norm_num) d585
    have cert : ∀ e : Fin 586, e.val ∣ 585 → e.val % 9 ≠ 8 := by decide +kernel
    exact cert ⟨d, by omega⟩ d585 d9
  have cert : ∀ r : Fin 240, r.val % 4 = 3 → ¬ (1 ≡ 8 * 3 ^ r.val [MOD 7]) ∧
      ¬ (1 ≡ 8 * 3 ^ r.val [MOD 17]) ∧ ¬ (1 ≡ 8 * 3 ^ r.val [MOD 241]) := by decide +kernel
  have c := cert ⟨(j + 1) % 240, Nat.mod_lt _ (by norm_num)⟩ (by show (j + 1) % 240 % 4 = 3; omega)
  have bad : ∀ l : ℕ, 3 ^ 240 ≡ 1 [MOD l] → l ∣ x - 1 → 1 ≡ 8 * 3 ^ ((j + 1) % 240) [MOD l] := by
    intro l hper hdiv
    have m1 : 1 ≡ x [MOD l] := (Nat.modEq_iff_dvd' (by omega)).mpr hdiv
    exact m1.trans ((pow_period 3 (j + 1) 240 l hper).mul_left 8)
  rcases key with h | h | h
  · exact c.1 (bad 7 (by decide) (h.trans dx))
  · exact c.2.1 (bad 17 (by decide) (h.trans dx))
  · exact c.2.2 (bad 241 (by decide) (h.trans dx))

lemma exceptions {p j s x : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    (hx : x = 4*p^(j+1)*s)
    (pin : ∀ q k : ℕ, q.Prime → q ≠ 2 → k ≠ 0 → x = 8 * q ^ k → q = 3)
    (test : x^4-1 ∣ 2^x-1) :
    s^2 ≠ 4*p^(j+1) ∧ s^2 ≠ 8*p^(j+1)+1 := by
  have pp := hp.two_le
  have low : 3 ≤ p^(j+1) := (show 3 ≤ p by omega).trans
    (Nat.le_self_pow (by omega) p)
  constructor
  · intro he
    have ev : Even s := by
      rcases Nat.even_or_odd s with h|⟨u,hu⟩
      · exact h
      · rw [hu,show (2*u+1)^2 = 4*(u^2+u)+1 by ring] at he
        omega
    obtain ⟨v,hv⟩ := ev
    have vv : v^2 = p^(j+1) := by rw [hv] at he; nlinarith
    obtain ⟨i,_,hi⟩ := (Nat.dvd_prime_pow hp).mp
      (show v ∣ p^(j+1) by rw [← vv, sq]; exact dvd_mul_right _ _)
    have e : x = 8*p^(j+1+i) := by rw [hx,hv,hi,pow_add p (j+1) i]; ring
    have h3 := pin p _ hp hp2 (by omega) e
    subst p
    rw [e] at test
    exact eight_three_fails _ (by omega) test
  · intro he
    obtain ⟨v,hv⟩ : Odd s := by
      rcases Nat.even_or_odd s with ⟨u,hu⟩ | h
      · rw [hu,show (u+u)^2 = 4*u^2 by ring] at he
        omega
      · exact h
    have prod : v*(v+1) = 2*p^(j+1) := by rw [hv] at he; nlinarith
    have dv : p^(j+1) ∣ v*(v+1) := by rw [prod]; exact dvd_mul_left _ _
    have le : p^(j+1) ≤ v+1 := by
      by_cases h : p ∣ v
      · have n : ¬ p ∣ v+1 := fun h' => hp.not_dvd_one ((Nat.dvd_add_right h).mp h')
        have d := ((hp.coprime_iff_not_dvd.mpr n).pow_left (j+1)).dvd_of_dvd_mul_right dv
        have vp : 0 < v := by
          by_contra! h0
          rw [show v = 0 by omega, zero_mul] at prod
          omega
        exact (Nat.le_of_dvd vp d).trans (by omega)
      · exact Nat.le_of_dvd (by omega)
          (((hp.coprime_iff_not_dvd.mpr h).pow_left (j+1)).dvd_of_dvd_mul_left dv)
    have v2 : v ≤ 2 := by nlinarith
    have v' : v = 2 := by interval_cases v <;> omega
    rw [v'] at prod
    have px : p^(j+1) = 3 := by omega
    rw [px,hv,v'] at hx
    have x60 : x = 60 := by omega
    rw [x60] at test
    exact (by decide +kernel : ¬ ((60 : ℕ)^4-1 ∣ 2^60-1)) test


/-- A large p-power layer can be removed in its entirety, including any
higher layers. The previous threshold for j = 0 was s² < 4p. -/
theorem compress {p j s x : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    (pos : 0 < x) (hx : x = 4*p^(j+1)*s)
    (pin : ∀ q k : ℕ, q.Prime → q ≠ 2 → k ≠ 0 → x = 8 * q ^ k → q = 3)
    (test : x^4-1 ∣ 2^x-1) (np : ¬ (x^2+1).Prime)
    (large : s^2+8 < 12*p^(j+1) ∨ (s%2 = 1 ∧ s^2+15 < 16*p^(j+1)))
    (t k : ℕ) (fac : x = t*p^(j+k)) : x^2+1 ∣ 2^(t*p^j)-1 := by
  obtain ⟨e1,e2⟩ := exceptions hp hp2 hx pin test
  have tp : 0 < t := Nat.pos_of_ne_zero (by intro h; rw [h,zero_mul] at fac; omega)
  have px : p ∣ x := by
    rw [hx]
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (dvd_pow_self p (by omega)) 4) s
  have npd : ¬ p ∣ x^2+1 :=
    fun h => hp.not_dvd_one ((Nat.dvd_add_right (dvd_pow px (by decide : 2 ≠ 0))).mp h)
  have upper := (sq_add_one_dvd x pos).trans test
  have test' : x^2+1 ∣ 2^(t*p^(j+k))-1 := by rw [← fac]; exact upper
  have forbid (w d : ℕ) (hw : 1 < w) (hd : 1 < d)
      (h : w*d = x^2+1) (cong : w ≡ 1 [MOD p^(j+1)]) : False := by
    have ev : Even x := ⟨2*p^(j+1)*s, by rw [hx]; ring⟩
    have four := dvd_sq_add_one_mod_four x w ev ⟨d,h.symm⟩
    have d4 : 4 ∣ w-1 := by omega
    have cp : Nat.Coprime 2 p := (Nat.coprime_primes Nat.prime_two hp).mpr (Ne.symm hp2)
    have cop : Nat.Coprime 4 (p^(j+1)) := (cp.pow_left 2).pow_right _
    have modw := cop.mul_dvd_of_dvd_of_dvd d4 ((Nat.modEq_iff_dvd' hw.le).mp cong.symm)
    rw [hx] at h
    have small := divisor_gap (Nat.pow_pos hp.pos) hw hd modw h e1 e2
    omega
  obtain ⟨w,d,eq,dd,cong,gd⟩ := split_test t p j k _ tp hp npd test'
  have xp : 0 < x^2 := by positivity
  have wp : w ≠ 0 := by intro e; rw [e,zero_mul] at eq; omega
  have dp : d ≠ 0 := by intro e; rw [e,mul_zero] at eq; omega
  by_cases w1 : w = 1
  · rw [w1,one_mul] at eq
    exact eq.symm ▸ dd
  by_cases d1 : d = 1
  · have cop : Nat.Coprime (x^2+1) (2^(t*p^j)-1) := by rw [Nat.Coprime, ← gd,d1]
    let q := (x^2+1).minFac
    have qp : q.Prime := Nat.minFac_prime (by omega)
    have qd : q ∣ x^2+1 := Nat.minFac_dvd _
    obtain ⟨b,hb⟩ := Nat.minFac_dvd (x^2+1)
    have b1 : 1 < b := by
      by_contra! h
      interval_cases b
      · rw [mul_zero] at hb; omega
      · rw [mul_one] at hb; exact np (hb.symm ▸ qp)
    obtain ⟨u,v,qu,_,cu,gv⟩ := split_test t p j k q tp hp
      (fun h => npd (h.trans qd)) (qd.trans test')
    have v1 : v = 1 := gv.trans (cop.coprime_dvd_left qd)
    rw [v1,mul_one] at qu
    exact (forbid q b qp.one_lt b1 hb.symm (qu.symm ▸ cu)).elim
  · exact (forbid w d (by omega) (by omega) eq.symm cong).elim

theorem main : H1 → H2 → H3 → OMA.R_oeis_a000215_R2_H4_R3.H3 := by
  intro h₁ h₂ h₃ x big four composite nonpow pin pairs avoid jac bound fermat large test
  by_cases pr : (x^2+1).Prime
  · have mod8 : x % 8 = 0 := by
      by_contra h
      exact prime_sq_fails x (by omega) pr ((sq_add_one_dvd x (by omega)).trans test)
    exact h₁ x big four composite nonpow pin pairs avoid jac bound fermat large mod8 pr test
  apply h₃ x big four composite nonpow pin pairs avoid jac bound fermat large pr _ test
  intro p j s hp hp2 hx
  by_contra! h
  have violation : s^2+8 < 12*p^(j+1) ∨ (s%2 = 1 ∧ s^2+15 < 16*p^(j+1)) := by omega
  apply h₂ x big four composite nonpow pin pairs avoid jac bound fermat large pr
    ⟨p,j,s,hp,hp2,hx,violation,fun t k _ eq => compress hp hp2 (by omega) hx
      (fun q n hq hn hn' e => ((pin q n hq hn hn').2.1 e).1) test pr violation t k eq⟩
  have h4 : x^4 = (x^2)^2 := by ring
  rw [h4] at test
  exact (Nat.sub_one_dvd_pow_sub_one (x^2) 2).trans test

end OMA.R_oeis_a000215_R2_H4_R3_H3_R1
