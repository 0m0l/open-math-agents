import OMAReductions.R_BealConjecture_beal_conjecture_R3_H3_R2_H3_R1
import Mathlib

-- Credit: @njridings (Gemini of the Forge / Antigravity)
-- Apache-2.0

/-!
# Complete Unconditional Proof of `BealConjecture.beal_conjecture.R3.H3.R2.H3.R1.H1`

Elementary pure-`ℕ` Fermat infinite descents closing both conjuncts of Lucas's `(3, 3, 4)` wall:
1. Conjunct 1 (`a^4 + m^2 = 2*b^2 ∧ 2*b^2 + a^4 = 3*n^2`): factors `4*b^2 - m^2 = 3*n^2` into
   `{3*x^2, y^2}`, obtains `8*y^4 = 8*a^4 + 9*(y^2 - x^2)^2` (`y^4 = a^4 + 8*w^2`), and descends
   directly to Fermat's `u^4 + v^4 ≠ p^2`.
2. Conjunct 2 (`4*b^4 ≠ 243*a^8 + t^2`): proves the reusable mod-32 killer `4*B^2 ≠ 243*u^8 + v^8`,
   closes `Odd a` immediately, and closes `Even a` via strong induction on
   `X^2 ≠ 243 * 2^m * u^8 + v^8` (`4 ≤ m`, `Even m`).
-/

private lemma coprime_prime_of_ne {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hne : p ≠ q) :
    p.Coprime q :=
  hp.coprime_iff_not_dvd.mpr fun h => hne ((Nat.prime_dvd_prime_iff_eq hp hq).mp h)

private lemma mul_mod_eq_zero_of_dvd {d a b : ℕ} (h : d ∣ a) : (a * b) % d = 0 :=
  Nat.mod_eq_zero_of_dvd (dvd_mul_of_dvd_left h b)

private lemma mul3_mod_eq_zero_of_dvd {d a b c : ℕ} (h : d ∣ b) : (a * b * c) % d = 0 :=
  Nat.mod_eq_zero_of_dvd (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right h a) c)

private lemma two_pow_eq_four_mul_sub2 {k : ℕ} (hk : 2 ≤ k) :
    (2 : ℤ) ^ k = 4 * (2 : ℤ) ^ (k - 2) := by
  calc (2 : ℤ) ^ k = (2 : ℤ) ^ ((k - 2) + 2) := by rw [Nat.sub_add_cancel hk]
    _ = 4 * (2 : ℤ) ^ (k - 2) := by rw [pow_add]; ring

private lemma dvd_eight_pow2_of_mul_odd {k c : ℕ} (hc : Odd c) (h : 8 ∣ 2 ^ k * c) :
    8 ∣ 2 ^ k := by
  have hcop : (2 ^ 3).Coprime c :=
    (Nat.prime_two.coprime_iff_not_dvd.mpr (by have := Nat.odd_iff.mp hc; omega)).pow_left 3
  exact hcop.dvd_of_dvd_mul_right h

private lemma pow_mod2_of_zero {x k : ℕ} (hk : 0 < k) (h : x % 2 = 0) : x ^ k % 2 = 0 :=
  Nat.mod_eq_zero_of_dvd (dvd_pow ⟨x / 2, by omega⟩ hk.ne')

private lemma pow_mod2_of_one {x k : ℕ} (h : x % 2 = 1) : x ^ k % 2 = 1 :=
  Nat.odd_iff.mp (Nat.odd_iff.mpr h).pow

private lemma coprime_mul_eq_pow_both {a b c k : ℕ} (hcop : a.Coprime b)
    (hmul : a * b = c ^ k) : ∃ x y : ℕ, a = x ^ k ∧ b = y ^ k := by
  obtain ⟨x, hx⟩ := exists_eq_pow_of_mul_eq_pow (Nat.isUnit_iff.mpr hcop.gcd_eq_one) hmul
  obtain ⟨y, hy⟩ := exists_eq_pow_of_mul_eq_pow (Nat.isUnit_iff.mpr hcop.symm.gcd_eq_one)
    ((Nat.mul_comm b a).trans hmul)
  exact ⟨x, y, hx, hy⟩

private lemma coprime_mul_eq_prime_pow_mul_pow {P Q p e n k : ℕ} (hp : p.Prime) (hk : 0 < k)
    (hcop : P.Coprime Q) (heq : P * Q = p ^ e * n ^ k) :
    (∃ x y : ℕ, P = x ^ k ∧ Q = p ^ e * y ^ k ∧ x.Coprime y ∧ ¬ p ∣ x) ∨
    (∃ x y : ℕ, P = p ^ e * x ^ k ∧ Q = y ^ k ∧ x.Coprime y ∧ ¬ p ∣ y) := by
  by_cases hP : p ∣ P
  · right
    have hQ : ¬ p ∣ Q := fun h => by
      have hg := Nat.dvd_gcd hP h; rw [hcop.gcd_eq_one] at hg
      exact hp.ne_one (Nat.eq_one_of_dvd_one hg)
    have hpe : p ^ e ∣ P := ((hp.coprime_iff_not_dvd.mpr hQ).pow_left e).dvd_of_dvd_mul_right ⟨n ^ k, heq⟩
    set P' := P / p ^ e
    have hP'_eq : P = p ^ e * P' := (Nat.mul_div_cancel' hpe).symm
    have hP'Q : P' * Q = n ^ k := Nat.eq_of_mul_eq_mul_left (pow_pos hp.pos e)
      (by calc p ^ e * (P' * Q) = (p ^ e * P') * Q := by ring
        _ = P * Q := by rw [← hP'_eq]
        _ = p ^ e * n ^ k := heq)
    have hcop' : P'.Coprime Q := hcop.coprime_dvd_left ⟨p ^ e, hP'_eq.trans (mul_comm _ _)⟩
    obtain ⟨x, y, hx, hy⟩ := coprime_mul_eq_pow_both hcop' hP'Q
    have hxy : x.Coprime y := by
      have h1 : (x ^ k).Coprime (y ^ k) := by rw [← hx, ← hy]; exact hcop'
      rwa [Nat.coprime_pow_left_iff hk, Nat.coprime_pow_right_iff hk] at h1
    exact ⟨x, y, by rw [hP'_eq, hx], hy, hxy, fun h => hQ (by rw [hy]; exact dvd_pow h hk.ne')⟩
  · left
    have hpe : p ^ e ∣ Q := ((hp.coprime_iff_not_dvd.mpr hP).pow_left e).dvd_of_dvd_mul_left ⟨n ^ k, heq⟩
    set Q' := Q / p ^ e
    have hQ'_eq : Q = p ^ e * Q' := (Nat.mul_div_cancel' hpe).symm
    have hPQ' : P * Q' = n ^ k := Nat.eq_of_mul_eq_mul_left (pow_pos hp.pos e)
      (by calc p ^ e * (P * Q') = P * (p ^ e * Q') := by ring
        _ = P * Q := by rw [← hQ'_eq]
        _ = p ^ e * n ^ k := heq)
    have hcop' : P.Coprime Q' := hcop.coprime_dvd_right ⟨p ^ e, hQ'_eq.trans (mul_comm _ _)⟩
    obtain ⟨x, y, hx, hy⟩ := coprime_mul_eq_pow_both hcop' hPQ'
    have hxy : x.Coprime y := by
      have h1 : (x ^ k).Coprime (y ^ k) := by rw [← hx, ← hy]; exact hcop'
      rwa [Nat.coprime_pow_left_iff hk, Nat.coprime_pow_right_iff hk] at h1
    exact ⟨x, y, hx, by rw [hQ'_eq, hy], hxy, fun h => hP (by rw [hx]; exact dvd_pow h hk.ne')⟩

private lemma mod8_sq_odd {n : ℕ} (h : n % 2 = 1) : n ^ 2 % 8 = 1 := by
  rw [Nat.pow_mod]
  rcases (by omega : n % 8 = 1 ∨ n % 8 = 3 ∨ n % 8 = 5 ∨ n % 8 = 7) with e | e | e | e <;> rw [e]

private lemma mod8_pow4_odd {n : ℕ} (h : n % 2 = 1) : n ^ 4 % 8 = 1 := by
  rw [show n ^ 4 = (n ^ 2) ^ 2 by ring, Nat.pow_mod, mod8_sq_odd h]

private lemma mod4_sq (n : ℕ) : n ^ 2 % 4 = 0 ∨ n ^ 2 % 4 = 1 := by
  rw [Nat.pow_mod]
  rcases (by omega : n % 4 = 0 ∨ n % 4 = 1 ∨ n % 4 = 2 ∨ n % 4 = 3) with e | e | e | e <;> rw [e] <;> decide

private lemma mod16_pow4_odd {n : ℕ} (h : n % 2 = 1) : n ^ 4 % 16 = 1 := by
  rw [Nat.pow_mod]
  rcases (by omega : n % 16 = 1 ∨ n % 16 = 3 ∨ n % 16 = 5 ∨ n % 16 = 7 ∨
      n % 16 = 9 ∨ n % 16 = 11 ∨ n % 16 = 13 ∨ n % 16 = 15) with e | e | e | e | e | e | e | e <;>
    rw [e]

private lemma mod32_pow8_odd {n : ℕ} (h : n % 2 = 1) : n ^ 8 % 32 = 1 := by
  rw [show n ^ 8 = (n ^ 4) ^ 2 by ring, Nat.pow_mod]
  have h16 := mod16_pow4_odd h
  rcases (by omega : n ^ 4 % 32 = 1 ∨ n ^ 4 % 32 = 17) with e | e <;> rw [e]

private lemma odd_of_pow_odd {x : ℕ} (k : ℕ) (hk : 0 < k) (h : Odd (x ^ k)) : Odd x := by
  rw [Nat.odd_iff] at h ⊢
  by_contra h0; have he : x % 2 = 0 := by omega
  have := pow_mod2_of_zero hk he; omega

private lemma pos_of_pow_pos {x : ℕ} (k : ℕ) (hk : 0 < k) (h : 0 < x ^ k) : 0 < x := by
  by_contra h0; have hx : x = 0 := by omega
  rw [hx, zero_pow hk.ne'] at h; omega

private lemma extract_pow2 : ∀ X : ℕ, 0 < X → ∃ k X0 : ℕ, Odd X0 ∧ X = 2 ^ k * X0 := fun X =>
  Nat.strong_induction_on X fun X ih hX => by
    by_cases h2 : X % 2 = 1
    · exact ⟨0, X, Nat.odd_iff.mpr h2, by simp⟩
    · obtain ⟨k, X0, hodd, hEq⟩ := ih (X / 2) (by omega) (by omega)
      exact ⟨k + 1, X0, hodd, by rw [pow_succ', mul_assoc, ← hEq]; omega⟩

-- ============================================================================
-- Section 1: Fermat's Infinite Descent for r^4 + s^4 != U^2
-- ============================================================================

private lemma no_fourth_add_fourth_eq_sq : ∀ U : ℕ, ∀ r s : ℕ,
    0 < r → 0 < s → r.Coprime s → r ^ 4 + s ^ 4 ≠ U ^ 2 := fun U =>
  Nat.strong_induction_on U fun U ih r s hr hs hcop heq => by
    have aux : ∀ r s : ℕ, 0 < r → r.Coprime s → r % 2 = 0 → s % 2 = 1 →
        r ^ 4 + s ^ 4 = U ^ 2 → False := fun r s hr hcop hr0 hs1 heq => by
      have hU1 : U % 2 = 1 := by
        have h1 : U ^ 2 % 2 = 1 := by
          have : r ^ 4 % 2 = 0 := pow_mod2_of_zero (by decide) hr0
          have : s ^ 4 % 2 = 1 := pow_mod2_of_one hs1
          omega
        exact Nat.odd_iff.mp (odd_of_pow_odd 2 (by decide) (Nat.odd_iff.mpr h1))
      have hs2_lt : s ^ 2 < U := (Nat.pow_lt_pow_iff_left (by decide : 2 ≠ 0)).mp
        (by have := pow_pos hr 4; linarith [show (s ^ 2) ^ 2 = s ^ 4 by ring])
      have hs2_odd : s ^ 2 % 2 = 1 := pow_mod2_of_one hs1
      set r' := r / 2
      have hr_eq : r = 2 * r' := by omega
      set P := (U + s ^ 2) / 2; set Q := (U - s ^ 2) / 2
      have hP2 : 2 * P = U + s ^ 2 := by omega
      have hQ2 : 2 * Q = U - s ^ 2 := by omega
      have hP_pos : 0 < P := by omega
      have hQ_pos : 0 < Q := by omega
      have hPQ_mul : P * Q = 2 ^ 2 * r' ^ 4 := by
        have hZ : (2 * (P : ℤ)) * (2 * (Q : ℤ)) = 16 * (r' : ℤ) ^ 4 := by
          have hPZ : 2 * (P : ℤ) = (U : ℤ) + (s : ℤ) ^ 2 := by exact_mod_cast hP2
          have hQZ : 2 * (Q : ℤ) = (U : ℤ) - (s : ℤ) ^ 2 := by
            have h2 : 2 * (Q : ℤ) + (s : ℤ) ^ 2 = (U : ℤ) := by exact_mod_cast (by omega : 2 * Q + s ^ 2 = U)
            linarith
          have hrZ : (r : ℤ) = 2 * (r' : ℤ) := by exact_mod_cast hr_eq
          have heqZ : (2 * (r' : ℤ)) ^ 4 + (s : ℤ) ^ 4 = (U : ℤ) ^ 2 := by
            rw [← hrZ]; exact_mod_cast heq
          rw [hPZ, hQZ]; linear_combination -heqZ
        have h4 : 4 * (P * Q) = 4 * (2 ^ 2 * r' ^ 4) := by
          exact_mod_cast (by linear_combination hZ : (4 * (P * Q) : ℤ) = 4 * (2 ^ 2 * r' ^ 4))
        omega
      have hcop_PQ : P.Coprime Q := Nat.coprime_of_dvd fun p hp hpP hpQ => by
        have hps : p ∣ s := hp.dvd_of_dvd_pow (by rw [show s ^ 2 = P - Q by omega]; exact Nat.dvd_sub hpP hpQ)
        have hpr : p ∣ r := hp.dvd_of_dvd_pow (by
          rw [show r ^ 4 = 4 * (P * Q) by rw [hr_eq]; linarith [show (2 * r') ^ 4 = 4 * (2 ^ 2 * r' ^ 4) by ring]]
          exact dvd_mul_of_dvd_right (dvd_mul_of_dvd_left hpP Q) 4)
        have hg := Nat.dvd_gcd hpr hps; rw [hcop.gcd_eq_one] at hg
        exact hp.ne_one (Nat.eq_one_of_dvd_one hg)
      rcases coprime_mul_eq_prime_pow_mul_pow Nat.prime_two (by decide) hcop_PQ hPQ_mul with
        ⟨a, b, ha, hb, hab, ha2⟩ | ⟨a, b, ha, hb, _, hb2⟩
      · rw [show 2 ^ 2 = 4 by rfl] at hb
        have ha_pos : 0 < a := pos_of_pow_pos 4 (by decide) (by omega)
        have hb_pos : 0 < b := pos_of_pow_pos 4 (by decide) (by omega)
        have ha4_eq : a ^ 4 = s ^ 2 + 4 * b ^ 4 := by omega
        have hs_lt : s < a ^ 2 := (Nat.pow_lt_pow_iff_left (by decide : 2 ≠ 0)).mp
          (by have := pow_pos hb_pos 4; linarith [show (a ^ 2) ^ 2 = a ^ 4 by ring])
        have ha2_odd : a ^ 2 % 2 = 1 := pow_mod2_of_one (by omega)
        set R := (a ^ 2 + s) / 2; set S := (a ^ 2 - s) / 2
        have hRS_add : R + S = a ^ 2 := by omega
        have hRS_mul : R * S = b ^ 4 := by
          have hZ : (2 * (R : ℤ)) * (2 * (S : ℤ)) = 4 * (b : ℤ) ^ 4 := by
            have hRZ : 2 * (R : ℤ) = (a : ℤ) ^ 2 + (s : ℤ) := by exact_mod_cast (by omega : 2 * R = a ^ 2 + s)
            have hSZ : 2 * (S : ℤ) = (a : ℤ) ^ 2 - (s : ℤ) := by
              have h2 : 2 * (S : ℤ) + (s : ℤ) = (a : ℤ) ^ 2 := by exact_mod_cast (by omega : 2 * S + s = a ^ 2)
              linarith
            have haZ : (a : ℤ) ^ 4 = (s : ℤ) ^ 2 + 4 * (b : ℤ) ^ 4 := by exact_mod_cast ha4_eq
            rw [hRZ, hSZ]; linear_combination haZ
          have h4 : 4 * (R * S) = 4 * b ^ 4 := by exact_mod_cast (by linear_combination hZ : (4 * (R * S) : ℤ) = 4 * b ^ 4)
          omega
        have hcop_RS : R.Coprime S := Nat.coprime_of_dvd fun p hp hpR hpS => by
          have hpa : p ∣ a := hp.dvd_of_dvd_pow (by rw [← hRS_add]; exact dvd_add hpR hpS)
          have hpb : p ∣ b := hp.dvd_of_dvd_pow (by rw [← hRS_mul]; exact dvd_mul_of_dvd_left hpR S)
          have hg := Nat.dvd_gcd hpa hpb; rw [hab.gcd_eq_one] at hg
          exact hp.ne_one (Nat.eq_one_of_dvd_one hg)
        obtain ⟨c, d, hc, hd⟩ := coprime_mul_eq_pow_both hcop_RS hRS_mul
        have hRS_pos : 0 < R * S := by rw [hRS_mul]; exact pow_pos hb_pos 4
        have hR_pos : 0 < R := Nat.pos_of_mul_pos_right hRS_pos
        have hS_pos : 0 < S := Nat.pos_of_mul_pos_left hRS_pos
        have hcd : c.Coprime d := by
          have h1 : (c ^ 4).Coprime (d ^ 4) := by rw [← hc, ← hd]; exact hcop_RS
          rwa [Nat.coprime_pow_left_iff (by decide : 0 < 4), Nat.coprime_pow_right_iff (by decide : 0 < 4)] at h1
        have ha_lt_U : a < U := by have := Nat.le_self_pow (by decide : 4 ≠ 0) a; omega
        exact ih a ha_lt_U c d (pos_of_pow_pos 4 (by decide) (by omega))
          (pos_of_pow_pos 4 (by decide) (by omega)) hcd (by omega)
      · rw [show 2 ^ 2 = 4 by rfl] at ha
        have h4eq : 4 * a ^ 4 = b ^ 4 + s ^ 2 := by omega
        have hb4 : b ^ 4 % 4 = 1 := by have := mod8_pow4_odd (by omega : b % 2 = 1); omega
        have hs4 : s ^ 2 % 4 = 1 := by have := mod8_sq_odd hs1; omega
        omega
    rcases (by omega : r % 2 = 0 ∨ r % 2 = 1) with hr0 | hr1 <;>
      rcases (by omega : s % 2 = 0 ∨ s % 2 = 1) with hs0 | hs1
    · have hg : 2 ∣ r.gcd s := Nat.dvd_gcd ⟨r / 2, by omega⟩ ⟨s / 2, by omega⟩
      rw [hcop.gcd_eq_one] at hg; exact absurd hg (by decide)
    · exact aux r s hr hcop hr0 hs1 heq
    · exact aux s r hs hcop.symm hs0 hr1 (by rw [add_comm]; exact heq)
    · have := mod8_pow4_odd hr1; have := mod8_pow4_odd hs1; have := mod4_sq U; omega

-- ============================================================================
-- Section 2: Conjunct 1 (`a^4 + m^2 = 2*b^2 ∧ 2*b^2 + a^4 = 3*n^2`)
-- ============================================================================

private lemma conj1_factor_xy {a b m n : ℕ} (ha : 0 < a) (hb : 2 ≤ b) (hmo : Odd m)
    (hab : a.Coprime b) (he1 : a ^ 4 + m ^ 2 = 2 * b ^ 2) (he2 : 2 * b ^ 2 + a ^ 4 = 3 * n ^ 2) :
    ∃ x y : ℕ, Odd x ∧ Odd y ∧ x.Coprime y ∧
      4 * b = y ^ 2 + 3 * x ^ 2 ∧ 4 * (m : ℤ) ^ 2 = ((y : ℤ) ^ 2 - 3 * (x : ℤ) ^ 2) ^ 2 ∧ x * y = n := by
  have hm_lt : m < 2 * b := (Nat.pow_lt_pow_iff_left (by decide : 2 ≠ 0)).mp
    (by have h1 : 0 < a ^ 4 := pow_pos ha 4
        have h2 : 0 < b ^ 2 := pow_pos (by omega) 2
        linarith [show (2 * b) ^ 2 = 4 * b ^ 2 by ring])
  have hfac : (2 * b - m) * (2 * b + m) = 3 ^ 1 * n ^ 2 := by
    have hZ : ((2 * b - m : ℕ) : ℤ) * ((2 * b + m : ℕ) : ℤ) = (3 : ℤ) ^ 1 * (n : ℤ) ^ 2 := by
      rw [Nat.cast_sub hm_lt.le]; push_cast
      have h1 : (a : ℤ) ^ 4 + (m : ℤ) ^ 2 = 2 * (b : ℤ) ^ 2 := by exact_mod_cast he1
      have h2 : 2 * (b : ℤ) ^ 2 + (a : ℤ) ^ 4 = 3 * (n : ℤ) ^ 2 := by exact_mod_cast he2
      linear_combination h2 - h1
    exact_mod_cast hZ
  have hcop_bm : (2 * b - m).Coprime (2 * b + m) := Nat.coprime_of_dvd fun p hp h1 h2 => by
    have hp_ne2 : p ≠ 2 := by rintro rfl; have := Nat.odd_iff.mp hmo; obtain ⟨k, hk⟩ := h1; omega
    have hp4b : p ∣ 4 * b := by rw [show 4 * b = (2 * b - m) + (2 * b + m) by omega]; exact dvd_add h1 h2
    have hp2m : p ∣ 2 * m := by rw [show 2 * m = (2 * b + m) - (2 * b - m) by omega]; exact Nat.dvd_sub h2 h1
    have hpb : p ∣ b := ((coprime_prime_of_ne hp Nat.prime_two hp_ne2).pow_right 2).dvd_of_dvd_mul_left hp4b
    have hpm : p ∣ m := (coprime_prime_of_ne hp Nat.prime_two hp_ne2).dvd_of_dvd_mul_left hp2m
    have hpa : p ∣ a := hp.dvd_of_dvd_pow (by
      rw [show a ^ 4 = 2 * b ^ 2 - m ^ 2 by omega]
      exact Nat.dvd_sub (dvd_mul_of_dvd_right (dvd_pow hpb (by decide)) 2) (dvd_pow hpm (by decide)))
    have hg := Nat.dvd_gcd hpa hpb; rw [hab.gcd_eq_one] at hg
    exact hp.ne_one (Nat.eq_one_of_dvd_one hg)
  have build : ∀ P Q x y : ℕ, P = y ^ 2 → Q = 3 ^ 1 * x ^ 2 → x.Coprime y →
      P + Q = 4 * b → (P : ℤ) - Q = 2 * m ∨ (Q : ℤ) - P = 2 * m → P * Q = 3 ^ 1 * n ^ 2 →
      Odd P → Odd Q →
      ∃ x y : ℕ, Odd x ∧ Odd y ∧ x.Coprime y ∧
        4 * b = y ^ 2 + 3 * x ^ 2 ∧ 4 * (m : ℤ) ^ 2 = ((y : ℤ) ^ 2 - 3 * (x : ℤ) ^ 2) ^ 2 ∧ x * y = n := by
    intro P Q x y hP hQ hxy hsum hdiff hmul hPo hQo
    have hyo : Odd y := odd_of_pow_odd 2 (by decide) (hP ▸ hPo)
    have hxo : Odd x := odd_of_pow_odd 2 (by decide) (Nat.odd_iff.mpr (by
      have := Nat.odd_iff.mp hQo; rw [hQ, pow_one] at this; omega))
    have h4m : 4 * (m : ℤ) ^ 2 = ((y : ℤ) ^ 2 - 3 * (x : ℤ) ^ 2) ^ 2 := by
      have hPZ : (P : ℤ) = (y : ℤ) ^ 2 := by exact_mod_cast hP
      have hQZ : (Q : ℤ) = 3 * (x : ℤ) ^ 2 := by rw [pow_one] at hQ; exact_mod_cast hQ
      rcases hdiff with h | h
      · rw [hPZ, hQZ] at h
        linear_combination -((y : ℤ) ^ 2 - 3 * (x : ℤ) ^ 2 + 2 * (m : ℤ)) * h
      · rw [hPZ, hQZ] at h
        linear_combination -(3 * (x : ℤ) ^ 2 - (y : ℤ) ^ 2 + 2 * (m : ℤ)) * h
    refine ⟨x, y, hxo, hyo, hxy, by rw [pow_one] at hQ; omega, h4m, ?_⟩
    have h1 : (x * y) ^ 2 = n ^ 2 := by
      have h3 : 3 * (x * y) ^ 2 = 3 * n ^ 2 := by
        rw [pow_one] at hQ hmul
        calc 3 * (x * y) ^ 2 = y ^ 2 * (3 * x ^ 2) := by ring
          _ = P * Q := by rw [← hP, ← hQ]
          _ = 3 * n ^ 2 := hmul
      omega
    exact (Nat.pow_left_inj (by decide : 2 ≠ 0)).mp h1
  have ho1 : Odd (2 * b - m) := Nat.odd_iff.mpr (by have := Nat.odd_iff.mp hmo; omega)
  have ho2 : Odd (2 * b + m) := Nat.odd_iff.mpr (by have := Nat.odd_iff.mp hmo; omega)
  rcases coprime_mul_eq_prime_pow_mul_pow Nat.prime_three (by decide) hcop_bm hfac with
    ⟨y, x, h1, h2, hyx, _⟩ | ⟨x, y, h1, h2, hxy, _⟩
  · exact build _ _ x y h1 h2 hyx.symm (by omega)
      (Or.inr (by rw [Nat.cast_sub hm_lt.le]; push_cast; ring)) hfac ho1 ho2
  · exact build _ _ x y h2 h1 hxy (by omega)
      (Or.inl (by rw [Nat.cast_sub hm_lt.le]; push_cast; ring)) (by rw [mul_comm]; exact hfac) ho2 ho1

private lemma conj1_to_y4 {a b m n x y : ℕ} (hb : 2 ≤ b) (hab : a.Coprime b) (ha3 : ¬ 3 ∣ a)
    (he1 : a ^ 4 + m ^ 2 = 2 * b ^ 2) (he2 : 2 * b ^ 2 + a ^ 4 = 3 * n ^ 2)
    (hxo : Odd x) (hyo : Odd y) (hxy : x.Coprime y) (h4b : 4 * b = y ^ 2 + 3 * x ^ 2)
    (h4m : 4 * (m : ℤ) ^ 2 = ((y : ℤ) ^ 2 - 3 * (x : ℤ) ^ 2) ^ 2) (hxy_n : x * y = n) :
    ∃ w : ℕ, 0 < w ∧ a.Coprime y ∧ y ^ 4 = a ^ 4 + 8 * w ^ 2 := by
  have hxy_ne : x ≠ y := fun h => by
    subst h
    have hb_eq : b = x ^ 2 := by omega
    have hm_eq : m = x ^ 2 := by
      have h1 : (m : ℤ) ^ 2 = ((x : ℤ) ^ 2) ^ 2 := by linarith
      have h2 : m ^ 2 = (x ^ 2) ^ 2 := by exact_mod_cast h1
      exact (Nat.pow_left_inj (by decide : 2 ≠ 0)).mp h2
    have ha4 : a ^ 4 = (x ^ 2) ^ 2 := by rw [hb_eq, hm_eq] at he1; linarith
    have hab_eq : a ^ 2 = b := by
      rw [hb_eq]
      exact (Nat.pow_left_inj (by decide : 2 ≠ 0)).mp (by rw [show (a ^ 2) ^ 2 = a ^ 4 by ring]; exact ha4)
    have h1 : a.Coprime (a ^ 2) := hab_eq ▸ hab
    have ha1 : a = 1 := by rwa [Nat.coprime_pow_right_iff (by decide : 0 < 2), Nat.coprime_self] at h1
    rw [ha1] at hab_eq; omega
  have hkey : 8 * (y : ℤ) ^ 4 = 8 * (a : ℤ) ^ 4 + 9 * ((y : ℤ) ^ 2 - (x : ℤ) ^ 2) ^ 2 := by
    have h1 : 3 * (n : ℤ) ^ 2 - (m : ℤ) ^ 2 = 2 * (a : ℤ) ^ 4 := by
      have e1 : (a : ℤ) ^ 4 + (m : ℤ) ^ 2 = 2 * (b : ℤ) ^ 2 := by exact_mod_cast he1
      have e2 : 2 * (b : ℤ) ^ 2 + (a : ℤ) ^ 4 = 3 * (n : ℤ) ^ 2 := by exact_mod_cast he2
      linarith
    have hnZ : (n : ℤ) = (x : ℤ) * y := by exact_mod_cast hxy_n.symm
    rw [hnZ] at h1
    linear_combination 4 * h1 + h4m
  have hd8 : (8 : ℤ) ∣ (y : ℤ) ^ 2 - (x : ℤ) ^ 2 := by
    have hx8 : (x : ℤ) ^ 2 % 8 = 1 := by exact_mod_cast mod8_sq_odd (Nat.odd_iff.mp hxo)
    have hy8 : (y : ℤ) ^ 2 % 8 = 1 := by exact_mod_cast mod8_sq_odd (Nat.odd_iff.mp hyo)
    exact ⟨((y : ℤ) ^ 2 - (x : ℤ) ^ 2) / 8, by omega⟩
  obtain ⟨k, hk⟩ := hd8
  have hk_ne0 : k ≠ 0 := fun h => by
    rw [h, mul_zero] at hk
    have h1 : y ^ 2 = x ^ 2 := by exact_mod_cast (by linarith : (y : ℤ) ^ 2 = (x : ℤ) ^ 2)
    exact hxy_ne ((Nat.pow_left_inj (by decide : 2 ≠ 0)).mp h1).symm
  set w : ℕ := (3 * k).natAbs
  have hw_pos : 0 < w := Int.natAbs_pos.mpr (mul_ne_zero (by decide) hk_ne0)
  have hy4_eq : y ^ 4 = a ^ 4 + 8 * w ^ 2 := by
    have hZ : (y : ℤ) ^ 4 = (a : ℤ) ^ 4 + 8 * (w : ℤ) ^ 2 := by
      have hw2 : (w : ℤ) ^ 2 = 9 * k ^ 2 := by dsimp [w]; rw [Int.natAbs_sq]; ring
      rw [hw2]; rw [hk] at hkey; linarith
    exact_mod_cast hZ
  have hcop_ay : a.Coprime y := Nat.coprime_of_dvd fun p hp hpa hpy => by
    have hp_ne3 : p ≠ 3 := by rintro rfl; exact ha3 hpa
    have hp9 : (p : ℤ) ∣ 9 * ((y : ℤ) ^ 2 - (x : ℤ) ^ 2) ^ 2 := by
      rw [show 9 * ((y : ℤ) ^ 2 - (x : ℤ) ^ 2) ^ 2 = 8 * ((y : ℤ) ^ 4 - (a : ℤ) ^ 4) by linarith]
      exact dvd_mul_of_dvd_right (dvd_sub (dvd_pow (Int.natCast_dvd_natCast.mpr hpy) (by decide))
        (dvd_pow (Int.natCast_dvd_natCast.mpr hpa) (by decide))) 8
    have hpd : p ∣ ((y : ℤ) ^ 2 - (x : ℤ) ^ 2).natAbs ^ 2 := by
      have h1 : p ∣ 9 * ((y : ℤ) ^ 2 - (x : ℤ) ^ 2).natAbs ^ 2 := by
        have h2 : (9 * ((y : ℤ) ^ 2 - (x : ℤ) ^ 2) ^ 2).natAbs = 9 * ((y : ℤ) ^ 2 - (x : ℤ) ^ 2).natAbs ^ 2 := by
          rw [Int.natAbs_mul, Int.natAbs_pow]; rfl
        rw [← h2]; exact Int.natCast_dvd.mp hp9
      exact ((coprime_prime_of_ne hp Nat.prime_three hp_ne3).pow_right 2).dvd_of_dvd_mul_left h1
    have hpx2 : (p : ℤ) ∣ (x : ℤ) ^ 2 := by
      have h1 : (p : ℤ) ∣ (y : ℤ) ^ 2 - (x : ℤ) ^ 2 := Int.natCast_dvd.mpr (hp.dvd_of_dvd_pow hpd)
      rw [show (x : ℤ) ^ 2 = (y : ℤ) ^ 2 - ((y : ℤ) ^ 2 - (x : ℤ) ^ 2) by ring]
      exact dvd_sub (dvd_pow (Int.natCast_dvd_natCast.mpr hpy) (by decide)) h1
    have hpx : p ∣ x := hp.dvd_of_dvd_pow (Int.natCast_dvd_natCast.mp (by simpa only [Nat.cast_pow] using hpx2))
    have hg := Nat.dvd_gcd hpx hpy; rw [hxy.gcd_eq_one] at hg
    exact hp.ne_one (Nat.eq_one_of_dvd_one hg)
  exact ⟨w, hw_pos, hcop_ay, hy4_eq⟩

private lemma conj1_collapse {a y w : ℕ} (hao : Odd a) (hyo : Odd y) (hw_pos : 0 < w)
    (hcop_ay : a.Coprime y) (hy4_eq : y ^ 4 = a ^ 4 + 8 * w ^ 2) : False := by
  have ha2_lt : a ^ 2 < y ^ 2 := (Nat.pow_lt_pow_iff_left (by decide : 2 ≠ 0)).mp
    (by have := pow_pos hw_pos 2; linarith [show (a ^ 2) ^ 2 = a ^ 4 by ring, show (y ^ 2) ^ 2 = y ^ 4 by ring])
  have ha2_8 := mod8_sq_odd (Nat.odd_iff.mp hao)
  have hy2_8 := mod8_sq_odd (Nat.odd_iff.mp hyo)
  set P := (y ^ 2 + a ^ 2) / 2; set Q := (y ^ 2 - a ^ 2) / 4
  have hP2 : 2 * P = y ^ 2 + a ^ 2 := by omega
  have hQ4 : 4 * Q = y ^ 2 - a ^ 2 := by omega
  have hPQ_mul : P * Q = w ^ 2 := by
    have hZ : (2 * (P : ℤ)) * (4 * (Q : ℤ)) = 8 * (w : ℤ) ^ 2 := by
      have hPZ : 2 * (P : ℤ) = (y : ℤ) ^ 2 + (a : ℤ) ^ 2 := by exact_mod_cast hP2
      have hQZ : 4 * (Q : ℤ) = (y : ℤ) ^ 2 - (a : ℤ) ^ 2 := by
        have h2 : 4 * (Q : ℤ) + (a : ℤ) ^ 2 = (y : ℤ) ^ 2 := by exact_mod_cast (by omega : 4 * Q + a ^ 2 = y ^ 2)
        linarith
      have heqZ : (y : ℤ) ^ 4 = (a : ℤ) ^ 4 + 8 * (w : ℤ) ^ 2 := by exact_mod_cast hy4_eq
      rw [hPZ, hQZ]; linear_combination heqZ
    have h8 : 8 * (P * Q) = 8 * w ^ 2 := by exact_mod_cast (by linear_combination hZ : (8 * (P * Q) : ℤ) = 8 * w ^ 2)
    omega
  have hcop_PQ : P.Coprime Q := Nat.coprime_of_dvd fun p hp hpP hpQ => by
    have hp_ne2 : p ≠ 2 := by rintro rfl; obtain ⟨j, hj⟩ := hpP; omega
    have hp2y : p ∣ 2 * y ^ 2 := by rw [show 2 * y ^ 2 = 2 * P + 4 * Q by omega]; exact dvd_add (dvd_mul_of_dvd_right hpP 2) (dvd_mul_of_dvd_right hpQ 4)
    have hp2a : p ∣ 2 * a ^ 2 := by rw [show 2 * a ^ 2 = 2 * P - 4 * Q by omega]; exact Nat.dvd_sub (dvd_mul_of_dvd_right hpP 2) (dvd_mul_of_dvd_right hpQ 4)
    have hpy : p ∣ y := hp.dvd_of_dvd_pow ((coprime_prime_of_ne hp Nat.prime_two hp_ne2).dvd_of_dvd_mul_left hp2y)
    have hpa : p ∣ a := hp.dvd_of_dvd_pow ((coprime_prime_of_ne hp Nat.prime_two hp_ne2).dvd_of_dvd_mul_left hp2a)
    have hg := Nat.dvd_gcd hpa hpy; rw [hcop_ay.gcd_eq_one] at hg
    exact hp.ne_one (Nat.eq_one_of_dvd_one hg)
  obtain ⟨p, q, hp, hq⟩ := coprime_mul_eq_pow_both hcop_PQ hPQ_mul
  have hQ_pos : 0 < Q := Nat.pos_of_mul_pos_left (by rw [hPQ_mul]; exact pow_pos hw_pos 2)
  have hq_pos : 0 < q := pos_of_pow_pos 2 (by decide) (by omega)
  have hp_odd : p % 2 = 1 := Nat.odd_iff.mp (odd_of_pow_odd 2 (by decide) (Nat.odd_iff.mpr (by rw [← hp]; omega)))
  have hcop_pq : p.Coprime q := by
    have h1 : (p ^ 2).Coprime (q ^ 2) := by rw [← hp, ← hq]; exact hcop_PQ
    rwa [Nat.coprime_pow_left_iff (by decide : 0 < 2), Nat.coprime_pow_right_iff (by decide : 0 < 2)] at h1
  have hay_eq : (a * y) ^ 2 + 4 * q ^ 4 = p ^ 4 := by
    have h1 : y ^ 2 = p ^ 2 + 2 * q ^ 2 := by omega
    have h2 : a ^ 2 + 2 * q ^ 2 = p ^ 2 := by omega
    have hZ : ((a * y : ℕ) : ℤ) ^ 2 + 4 * (q : ℤ) ^ 4 = (p : ℤ) ^ 4 := by
      have hyZ : (y : ℤ) ^ 2 = (p : ℤ) ^ 2 + 2 * (q : ℤ) ^ 2 := by exact_mod_cast h1
      have haZ : (a : ℤ) ^ 2 + 2 * (q : ℤ) ^ 2 = (p : ℤ) ^ 2 := by exact_mod_cast h2
      push_cast; linear_combination ((a : ℤ) ^ 2) * hyZ + ((p : ℤ) ^ 2 + 2 * (q : ℤ) ^ 2) * haZ
    exact_mod_cast hZ
  have hay_lt : a * y < p ^ 2 := (Nat.pow_lt_pow_iff_left (by decide : 2 ≠ 0)).mp
    (by have := pow_pos hq_pos 4; linarith [show (p ^ 2) ^ 2 = p ^ 4 by ring])
  have hay_odd : (a * y) % 2 = 1 := Nat.odd_iff.mp (hao.mul hyo)
  have hp2_odd : p ^ 2 % 2 = 1 := pow_mod2_of_one hp_odd
  set R := (p ^ 2 + a * y) / 2; set S := (p ^ 2 - a * y) / 2
  have hRS_add : R + S = p ^ 2 := by omega
  have hRS_mul : R * S = q ^ 4 := by
    have hZ : (2 * (R : ℤ)) * (2 * (S : ℤ)) = 4 * (q : ℤ) ^ 4 := by
      have hRZ : 2 * (R : ℤ) = (p : ℤ) ^ 2 + (a * y : ℕ) := by exact_mod_cast (by omega : 2 * R = p ^ 2 + a * y)
      have hSZ : 2 * (S : ℤ) = (p : ℤ) ^ 2 - (a * y : ℕ) := by
        have h2 : 2 * (S : ℤ) + (a * y : ℕ) = (p : ℤ) ^ 2 := by exact_mod_cast (by omega : 2 * S + a * y = p ^ 2)
        linarith
      have h1 : ((a * y : ℕ) : ℤ) ^ 2 + 4 * (q : ℤ) ^ 4 = (p : ℤ) ^ 4 := by exact_mod_cast hay_eq
      rw [hRZ, hSZ]; linear_combination -h1
    have h4 : 4 * (R * S) = 4 * q ^ 4 := by exact_mod_cast (by linear_combination hZ : (4 * (R * S) : ℤ) = 4 * q ^ 4)
    omega
  have hcop_RS : R.Coprime S := Nat.coprime_of_dvd fun r hr hrR hrS => by
    have hrp : r ∣ p := hr.dvd_of_dvd_pow (by rw [← hRS_add]; exact dvd_add hrR hrS)
    have hrq : r ∣ q := hr.dvd_of_dvd_pow (by rw [← hRS_mul]; exact dvd_mul_of_dvd_left hrR S)
    have hg := Nat.dvd_gcd hrp hrq; rw [hcop_pq.gcd_eq_one] at hg
    exact hr.ne_one (Nat.eq_one_of_dvd_one hg)
  obtain ⟨u, v, hu, hv⟩ := coprime_mul_eq_pow_both hcop_RS hRS_mul
  have hRS_pos : 0 < R * S := by rw [hRS_mul]; exact pow_pos hq_pos 4
  have hR_pos : 0 < R := Nat.pos_of_mul_pos_right hRS_pos
  have hS_pos : 0 < S := Nat.pos_of_mul_pos_left hRS_pos
  have huv : u.Coprime v := by
    have h1 : (u ^ 4).Coprime (v ^ 4) := by rw [← hu, ← hv]; exact hcop_RS
    rwa [Nat.coprime_pow_left_iff (by decide : 0 < 4), Nat.coprime_pow_right_iff (by decide : 0 < 4)] at h1
  exact no_fourth_add_fourth_eq_sq p u v (pos_of_pow_pos 4 (by decide) (by omega))
    (pos_of_pow_pos 4 (by decide) (by omega)) huv (by omega)

private lemma conj1_proof :
    ∀ a b m n : ℕ, 0 < a → 2 ≤ b → 0 < m → 0 < n →
      Odd a → Odd b → Odd m → Odd n →
      a.Coprime b → m.Coprime n → ¬ 3 ∣ a → ¬ 3 ∣ b →
      (∀ q : ℕ, q.Prime → q ∣ b → q % 6 = 1) →
      ¬ (a ^ 4 + m ^ 2 = 2 * b ^ 2 ∧ 2 * b ^ 2 + a ^ 4 = 3 * n ^ 2) := by
  intro a b m n ha hb _ _ hao _ hmo _ hab _ ha3 _ _ ⟨he1, he2⟩
  obtain ⟨x, y, hxo, hyo, hxy, h4b, h4m, hxy_n⟩ := conj1_factor_xy ha hb hmo hab he1 he2
  obtain ⟨w, hw_pos, hcop_ay, hy4_eq⟩ := conj1_to_y4 hb hab ha3 he1 he2 hxo hyo hxy h4b h4m hxy_n
  exact conj1_collapse hao hyo hw_pos hcop_ay hy4_eq

-- ============================================================================
-- Section 3: Conjunct 2 (`4*b^4 != 243*a^8 + t^2`)
-- ============================================================================

private lemma no_four_sq {B u v : ℕ} (hu : Odd u) (hv : Odd v)
    (hcop : u.Coprime v) (hv3 : ¬ 3 ∣ v) (heq : 4 * B ^ 2 = 243 * u ^ 8 + v ^ 8) : False := by
  have hv4_lt : v ^ 4 < 2 * B := (Nat.pow_lt_pow_iff_left (by decide : 2 ≠ 0)).mp
    (by have := pow_pos (show 0 < u by obtain ⟨k, rfl⟩ := hu; omega) 8
        linarith [show (v ^ 4) ^ 2 = v ^ 8 by ring, show (2 * B) ^ 2 = 4 * B ^ 2 by ring])
  have hfac : (2 * B - v ^ 4) * (2 * B + v ^ 4) = 3 ^ 5 * u ^ 8 := by
    have hZ : ((2 * B - v ^ 4 : ℕ) : ℤ) * ((2 * B + v ^ 4 : ℕ) : ℤ) = (3 : ℤ) ^ 5 * (u : ℤ) ^ 8 := by
      rw [Nat.cast_sub hv4_lt.le]; push_cast
      have h1 : 4 * (B : ℤ) ^ 2 = 243 * (u : ℤ) ^ 8 + (v : ℤ) ^ 8 := by exact_mod_cast heq
      linear_combination h1
    exact_mod_cast hZ
  have hv4_odd : v ^ 4 % 2 = 1 := by have := mod8_pow4_odd (Nat.odd_iff.mp hv); omega
  have hcop_Bv : (2 * B - v ^ 4).Coprime (2 * B + v ^ 4) := Nat.coprime_of_dvd fun p hp h1 h2 => by
    have hp_ne2 : p ≠ 2 := by rintro rfl; obtain ⟨k, hk⟩ := h1; omega
    have hp2v : p ∣ 2 * v ^ 4 := by rw [show 2 * v ^ 4 = (2 * B + v ^ 4) - (2 * B - v ^ 4) by omega]; exact Nat.dvd_sub h2 h1
    have hpv : p ∣ v := hp.dvd_of_dvd_pow ((coprime_prime_of_ne hp Nat.prime_two hp_ne2).dvd_of_dvd_mul_left hp2v)
    have hp_ne3 : p ≠ 3 := fun h => hv3 (h ▸ hpv)
    have hpu : p ∣ u := hp.dvd_of_dvd_pow (((coprime_prime_of_ne hp Nat.prime_three hp_ne3).pow_right 5).dvd_of_dvd_mul_left (by rw [← hfac]; exact dvd_mul_of_dvd_left h1 _))
    have hg := Nat.dvd_gcd hpu hpv; rw [hcop.gcd_eq_one] at hg
    exact hp.ne_one (Nat.eq_one_of_dvd_one hg)
  have hmod32 : ∀ c d : ℕ, Odd c → Odd d → 243 * c ^ 8 = d ^ 8 + 2 * v ^ 4 ∨ d ^ 8 = 243 * c ^ 8 + 2 * v ^ 4 → False := by
    intro c d hc hd h
    have hc32 := mod32_pow8_odd (Nat.odd_iff.mp hc)
    have hd32 := mod32_pow8_odd (Nat.odd_iff.mp hd)
    have hv16 := mod16_pow4_odd (Nat.odd_iff.mp hv)
    rcases h with h | h <;> omega
  rcases coprime_mul_eq_prime_pow_mul_pow Nat.prime_three (by decide) hcop_Bv hfac with
    ⟨d, c, h1, h2, _, _⟩ | ⟨c, d, h1, h2, _, _⟩
  · have hd : Odd d := odd_of_pow_odd 8 (by decide) (Nat.odd_iff.mpr (by rw [← h1]; omega))
    have hc : Odd c := odd_of_pow_odd 8 (by decide) (Nat.odd_iff.mpr (by
      have hodd : (2 * B + v ^ 4) % 2 = 1 := by omega
      rw [h2, show 3 ^ 5 = 243 by rfl] at hodd; omega))
    exact hmod32 c d hc hd (Or.inl (by rw [show 3 ^ 5 = 243 by rfl] at h2; omega))
  · have hd : Odd d := odd_of_pow_odd 8 (by decide) (Nat.odd_iff.mpr (by rw [← h2]; omega))
    have hc : Odd c := odd_of_pow_odd 8 (by decide) (Nat.odd_iff.mpr (by
      have hodd : (2 * B - v ^ 4) % 2 = 1 := by omega
      rw [h1, show 3 ^ 5 = 243 by rfl] at hodd; omega))
    exact hmod32 c d hc hd (Or.inr (by rw [show 3 ^ 5 = 243 by rfl] at h1; omega))

private lemma split_2_243_pow8 {P Q m u : ℕ} (hcop : P.Coprime Q) (heq : P * Q = 243 * 2 ^ m * u ^ 8) :
    (∃ r s : ℕ, P = 243 * 2 ^ m * r ^ 8 ∧ Q = s ^ 8 ∧ r.Coprime s ∧ ¬ 3 ∣ s ∧ ¬ 2 ∣ s) ∨
    (∃ r s : ℕ, P = s ^ 8 ∧ Q = 243 * 2 ^ m * r ^ 8 ∧ r.Coprime s ∧ ¬ 3 ∣ s ∧ ¬ 2 ∣ s) ∨
    (∃ r s : ℕ, P = 243 * r ^ 8 ∧ Q = 2 ^ m * s ^ 8 ∧ r.Coprime s ∧ ¬ 3 ∣ s ∧ ¬ 2 ∣ r) ∨
    (∃ r s : ℕ, P = 2 ^ m * s ^ 8 ∧ Q = 243 * r ^ 8 ∧ r.Coprime s ∧ ¬ 3 ∣ s ∧ ¬ 2 ∣ r) := by
  have heq2 : P * Q = 2 ^ m * (243 * u ^ 8) := by linarith
  by_cases h2P : 2 ∣ P
  · have h2Q : ¬ 2 ∣ Q := fun h => by have hg := Nat.dvd_gcd h2P h; rw [hcop.gcd_eq_one] at hg; exact absurd hg (by decide)
    have h2m : 2 ^ m ∣ P := ((Nat.prime_two.coprime_iff_not_dvd.mpr h2Q).pow_left m).dvd_of_dvd_mul_right ⟨243 * u ^ 8, heq2⟩
    set P' := P / 2 ^ m
    have hP'_eq : P = 2 ^ m * P' := (Nat.mul_div_cancel' h2m).symm
    have hP'Q : P' * Q = 3 ^ 5 * u ^ 8 := Nat.eq_of_mul_eq_mul_left (pow_pos (by decide : 0 < 2) m)
      (by calc 2 ^ m * (P' * Q) = (2 ^ m * P') * Q := by ring
        _ = P * Q := by rw [← hP'_eq]
        _ = 2 ^ m * (3 ^ 5 * u ^ 8) := by rw [heq]; ring)
    rcases coprime_mul_eq_prime_pow_mul_pow Nat.prime_three (by decide)
      (hcop.coprime_dvd_left ⟨2 ^ m, hP'_eq.trans (mul_comm _ _)⟩) hP'Q with
      ⟨s, r, h1, h2, hsr, hs3⟩ | ⟨r, s, h1, h2, hrs, hs3⟩
    · right; right; right
      refine ⟨r, s, by rw [hP'_eq, h1], by rw [h2]; ring, hsr.symm, hs3, fun h => h2Q (by rw [h2]; exact dvd_mul_of_dvd_right (dvd_pow h (by decide)) _)⟩
    · left
      refine ⟨r, s, by rw [hP'_eq, h1]; ring, h2, hrs, hs3, fun h => h2Q (by rw [h2]; exact dvd_pow h (by decide))⟩
  · have h2m : 2 ^ m ∣ Q := ((Nat.prime_two.coprime_iff_not_dvd.mpr h2P).pow_left m).dvd_of_dvd_mul_left ⟨243 * u ^ 8, heq2⟩
    set Q' := Q / 2 ^ m
    have hQ'_eq : Q = 2 ^ m * Q' := (Nat.mul_div_cancel' h2m).symm
    have hPQ' : P * Q' = 3 ^ 5 * u ^ 8 := Nat.eq_of_mul_eq_mul_left (pow_pos (by decide : 0 < 2) m)
      (by calc 2 ^ m * (P * Q') = P * (2 ^ m * Q') := by ring
        _ = P * Q := by rw [← hQ'_eq]
        _ = 2 ^ m * (3 ^ 5 * u ^ 8) := by rw [heq]; ring)
    rcases coprime_mul_eq_prime_pow_mul_pow Nat.prime_three (by decide)
      (hcop.coprime_dvd_right ⟨2 ^ m, hQ'_eq.trans (mul_comm _ _)⟩) hPQ' with
      ⟨s, r, h1, h2, hsr, hs3⟩ | ⟨r, s, h1, h2, hrs, hs3⟩
    · right; left
      refine ⟨r, s, h1, by rw [hQ'_eq, h2]; ring, hsr.symm, hs3, fun h => h2P (by rw [h1]; exact dvd_pow h (by decide))⟩
    · right; right; left
      refine ⟨r, s, by rw [h1]; ring, by rw [hQ'_eq, h2], hrs, hs3, fun h => h2P (by rw [h1]; exact dvd_mul_of_dvd_right (dvd_pow h (by decide)) _)⟩

private lemma odd_pow8_mod4 {x : ℕ} (hx : Odd x) : x ^ 8 % 4 = 1 := by
  have := mod32_pow8_odd (Nat.odd_iff.mp hx); omega

private lemma no_even_243_descent : ∀ X : ℕ, ∀ m u v : ℕ,
    4 ≤ m → Even m → Odd X → Odd u → Odd v → u.Coprime v → ¬ 3 ∣ v →
    X ^ 2 ≠ 243 * 2 ^ m * u ^ 8 + v ^ 8 := fun X =>
  Nat.strong_induction_on X fun X ih m u v hm hm_ev hX hu hv huv hv3 heq => by
    have hv4_lt : v ^ 4 < X := (Nat.pow_lt_pow_iff_left (by decide : 2 ≠ 0)).mp
      (by have := Nat.mul_pos (Nat.mul_pos (by decide : 0 < 243) (pow_pos (by decide : 0 < 2) m))
            (pow_pos (show 0 < u by obtain ⟨k, rfl⟩ := hu; omega) 8)
          linarith [show (v ^ 4) ^ 2 = v ^ 8 by ring])
    have hv4_4 : v ^ 4 % 4 = 1 := by have := mod8_pow4_odd (Nat.odd_iff.mp hv); omega
    have hX1 : X % 2 = 1 := Nat.odd_iff.mp hX
    set P := (X - v ^ 4) / 2; set Q := (X + v ^ 4) / 2
    have hP2 : 2 * P = X - v ^ 4 := by omega
    have hQ2 : 2 * Q = X + v ^ 4 := by omega
    have hPQ_add : P + Q = X := by omega
    have hPQ_sub : Q - P = v ^ 4 := by omega
    have hPQ_mul : P * Q = 243 * 2 ^ (m - 2) * u ^ 8 := by
      have hZ : (2 * (P : ℤ)) * (2 * (Q : ℤ)) = 4 * (243 * (2 : ℤ) ^ (m - 2) * (u : ℤ) ^ 8) := by
        have hQZ : 2 * (Q : ℤ) = (X : ℤ) + (v : ℤ) ^ 4 := by exact_mod_cast hQ2
        have hPZ : 2 * (P : ℤ) = (X : ℤ) - (v : ℤ) ^ 4 := by
          have h2 : 2 * (P : ℤ) + (v : ℤ) ^ 4 = (X : ℤ) := by exact_mod_cast (by omega : 2 * P + v ^ 4 = X)
          linarith
        have h1 : (X : ℤ) ^ 2 = 243 * (2 : ℤ) ^ m * (u : ℤ) ^ 8 + (v : ℤ) ^ 8 := by exact_mod_cast heq
        have h2m : (2 : ℤ) ^ m = 4 * (2 : ℤ) ^ (m - 2) := two_pow_eq_four_mul_sub2 (by omega)
        rw [hPZ, hQZ]; linear_combination h1 + 243 * (u : ℤ) ^ 8 * h2m
      have h4 : 4 * (P * Q) = 4 * (243 * 2 ^ (m - 2) * u ^ 8) := by
        exact_mod_cast (by linear_combination hZ : (4 * (P * Q) : ℤ) = 4 * (243 * 2 ^ (m - 2) * u ^ 8))
      omega
    have hcop_Xv : X.Coprime v := Nat.coprime_of_dvd fun p hp hpX hpv => by
      have hp_ne2 : p ≠ 2 := by rintro rfl; obtain ⟨k, hk⟩ := hpX; omega
      have hp_ne3 : p ≠ 3 := fun h => hv3 (h ▸ hpv)
      have hpu8 : p ∣ 243 * 2 ^ m * u ^ 8 := by
        rw [show 243 * 2 ^ m * u ^ 8 = X ^ 2 - v ^ 8 by omega]
        exact Nat.dvd_sub (dvd_pow hpX (by decide)) (dvd_pow hpv (by decide))
      have hpu : p ∣ u := hp.dvd_of_dvd_pow (by
        have hc3 : p.Coprime (3 ^ 5) := (coprime_prime_of_ne hp Nat.prime_three hp_ne3).pow_right 5
        have hc2 : p.Coprime (2 ^ m) := (coprime_prime_of_ne hp Nat.prime_two hp_ne2).pow_right m
        exact (hc3.mul_right hc2).dvd_of_dvd_mul_left (by simpa only [show 3 ^ 5 = 243 by rfl] using hpu8))
      have hg := Nat.dvd_gcd hpu hpv; rw [huv.gcd_eq_one] at hg
      exact hp.ne_one (Nat.eq_one_of_dvd_one hg)
    have hcop_PQ : P.Coprime Q := Nat.coprime_of_dvd fun p hp hpP hpQ => by
      have hpX : p ∣ X := by rw [← hPQ_add]; exact dvd_add hpP hpQ
      have hpv : p ∣ v := hp.dvd_of_dvd_pow (by rw [← hPQ_sub]; exact Nat.dvd_sub hpQ hpP)
      have hg := Nat.dvd_gcd hpX hpv; rw [hcop_Xv.gcd_eq_one] at hg
      exact hp.ne_one (Nat.eq_one_of_dvd_one hg)
    have h4_2m2 : 4 ∣ 2 ^ (m - 2) := pow_dvd_pow 2 (by omega : 2 ≤ m - 2)
    rcases split_2_243_pow8 hcop_PQ hPQ_mul with
      ⟨r, s, hP, hQ, hrs, _, hs2⟩ | ⟨r, s, hP, hQ, _, _, hs2⟩ |
      ⟨r, s, hP, hQ, hrs, _, hr2⟩ | ⟨r, s, hP, hQ, _, _, hr2⟩
    · -- P = 243 * 2^(m-2) * r^8, Q = s^8
      have hso : Odd s := Nat.odd_iff.mpr (by omega)
      have hro : Odd r := by
        by_contra hr_ev
        have hr2' : 2 ∣ r := even_iff_two_dvd.mp (Nat.not_odd_iff_even.mp hr_ev)
        have hP' : 2 ^ (m - 2) * 2 ∣ P := by
          rw [hP]; obtain ⟨k, hk⟩ := dvd_pow hr2' (by decide : 8 ≠ 0)
          exact ⟨243 * k, by rw [hk]; ring⟩
        have h2u : 2 ∣ 243 * u ^ 8 := by
          have : 2 ^ (m - 2) * (2 * (P / (2 ^ (m - 2) * 2) * Q)) = 2 ^ (m - 2) * (243 * u ^ 8) := by
            have := Nat.mul_div_cancel' hP'
            calc 2 ^ (m - 2) * (2 * (P / (2 ^ (m - 2) * 2) * Q)) = (2 ^ (m - 2) * 2 * (P / (2 ^ (m - 2) * 2))) * Q := by ring
              _ = P * Q := by rw [this]
              _ = 2 ^ (m - 2) * (243 * u ^ 8) := by rw [hPQ_mul]; ring
          exact ⟨P / (2 ^ (m - 2) * 2) * Q, (Nat.eq_of_mul_eq_mul_left (pow_pos (by decide : 0 < 2) (m - 2)) this).symm⟩
        have : Odd (243 * u ^ 8) := (by decide : Odd 243).mul hu.pow
        have := Nat.odd_iff.mp this; obtain ⟨k, hk⟩ := h2u; omega
      have hs8_eq : s ^ 8 = 243 * 2 ^ (m - 2) * r ^ 8 + v ^ 4 := by omega
      have hm6 : 6 ≤ m := by
        have hs8_8 : s ^ 8 % 8 = 1 := by have := mod32_pow8_odd (Nat.odd_iff.mp hso); omega
        have hv4_8 := mod8_pow4_odd (Nat.odd_iff.mp hv)
        have h8_dvd : 8 ∣ 243 * 2 ^ (m - 2) * r ^ 8 := ⟨(243 * 2 ^ (m - 2) * r ^ 8) / 8, by omega⟩
        have h8_2 : 8 ∣ 2 ^ (m - 2) :=
          dvd_eight_pow2_of_mul_odd (c := 243 * r ^ 8) ((by decide : Odd 243).mul hro.pow)
            (by rw [show 2 ^ (m - 2) * (243 * r ^ 8) = 243 * 2 ^ (m - 2) * r ^ 8 by ring]; exact h8_dvd)
        have hne2 : m - 2 ≠ 2 := fun h => by rw [h] at h8_2; exact absurd h8_2 (by decide)
        obtain ⟨k, hk⟩ := hm_ev; omega
      have hv2_lt : v ^ 2 < s ^ 4 := (Nat.pow_lt_pow_iff_left (by decide : 2 ≠ 0)).mp
        (by have := Nat.mul_pos (Nat.mul_pos (by decide : 0 < 243) (pow_pos (by decide : 0 < 2) (m - 2)))
              (pow_pos (show 0 < r by obtain ⟨k, rfl⟩ := hro; omega) 8)
            linarith [show (v ^ 2) ^ 2 = v ^ 4 by ring, show (s ^ 4) ^ 2 = s ^ 8 by ring])
      have hs4_odd : s ^ 4 % 2 = 1 := by have := mod8_pow4_odd (Nat.odd_iff.mp hso); omega
      have hv2_odd : v ^ 2 % 2 = 1 := by have := mod8_sq_odd (Nat.odd_iff.mp hv); omega
      set P' := (s ^ 4 - v ^ 2) / 2; set Q' := (s ^ 4 + v ^ 2) / 2
      have hPQ'_add : P' + Q' = s ^ 4 := by omega
      have hPQ'_mul : P' * Q' = 243 * 2 ^ (m - 4) * r ^ 8 := by
        have hZ : (2 * (P' : ℤ)) * (2 * (Q' : ℤ)) = 4 * (243 * (2 : ℤ) ^ (m - 4) * (r : ℤ) ^ 8) := by
          have hQZ : 2 * (Q' : ℤ) = (s : ℤ) ^ 4 + (v : ℤ) ^ 2 := by exact_mod_cast (by omega : 2 * Q' = s ^ 4 + v ^ 2)
          have hPZ : 2 * (P' : ℤ) = (s : ℤ) ^ 4 - (v : ℤ) ^ 2 := by
            have h2 : 2 * (P' : ℤ) + (v : ℤ) ^ 2 = (s : ℤ) ^ 4 := by exact_mod_cast (by omega : 2 * P' + v ^ 2 = s ^ 4)
            linarith
          have h1 : (s : ℤ) ^ 8 = 243 * (2 : ℤ) ^ (m - 2) * (r : ℤ) ^ 8 + (v : ℤ) ^ 4 := by exact_mod_cast hs8_eq
          have h2m : (2 : ℤ) ^ (m - 2) = 4 * (2 : ℤ) ^ (m - 4) := by
            simpa only [show m - 2 - 2 = m - 4 by omega] using two_pow_eq_four_mul_sub2 (k := m - 2) (by omega)
          rw [hPZ, hQZ]; linear_combination h1 + 243 * (r : ℤ) ^ 8 * h2m
        have h4 : 4 * (P' * Q') = 4 * (243 * 2 ^ (m - 4) * r ^ 8) := by
          exact_mod_cast (by linear_combination hZ : (4 * (P' * Q') : ℤ) = 4 * (243 * 2 ^ (m - 4) * r ^ 8))
        omega
      have hcop_sv : s.Coprime v := Nat.coprime_of_dvd fun p hp hps hpv => by
        have hp_ne2 : p ≠ 2 := by rintro rfl; exact hs2 hps
        have hp_ne3 : p ≠ 3 := fun h => hv3 (h ▸ hpv)
        have hpr8 : p ∣ 243 * 2 ^ (m - 2) * r ^ 8 := by
          rw [show 243 * 2 ^ (m - 2) * r ^ 8 = s ^ 8 - v ^ 4 by omega]
          exact Nat.dvd_sub (dvd_pow hps (by decide)) (dvd_pow hpv (by decide))
        have hpr : p ∣ r := hp.dvd_of_dvd_pow (by
          have hc3 : p.Coprime (3 ^ 5) := (coprime_prime_of_ne hp Nat.prime_three hp_ne3).pow_right 5
          have hc2 : p.Coprime (2 ^ (m - 2)) := (coprime_prime_of_ne hp Nat.prime_two hp_ne2).pow_right (m - 2)
          exact (hc3.mul_right hc2).dvd_of_dvd_mul_left (by simpa only [show 3 ^ 5 = 243 by rfl] using hpr8))
        have hg := Nat.dvd_gcd hpr hps; rw [hrs.gcd_eq_one] at hg
        exact hp.ne_one (Nat.eq_one_of_dvd_one hg)
      have hcop_PQ' : P'.Coprime Q' := Nat.coprime_of_dvd fun p hp hpP hpQ => by
        have hps : p ∣ s := hp.dvd_of_dvd_pow (by rw [← hPQ'_add]; exact dvd_add hpP hpQ)
        have hpv : p ∣ v := hp.dvd_of_dvd_pow (by rw [show v ^ 2 = Q' - P' by omega]; exact Nat.dvd_sub hpQ hpP)
        have hg := Nat.dvd_gcd hps hpv; rw [hcop_sv.gcd_eq_one] at hg
        exact hp.ne_one (Nat.eq_one_of_dvd_one hg)
      have h4_2m4 : 4 ∣ 2 ^ (m - 4) := pow_dvd_pow 2 (by omega : 2 ≤ m - 4)
      have hs4_4 : s ^ 4 % 4 = 1 := by have := mod8_pow4_odd (Nat.odd_iff.mp hso); omega
      have hdesc : ∃ p q : ℕ, Odd p ∧ Odd q ∧ p.Coprime q ∧ ¬ 3 ∣ q ∧ s ^ 4 = 243 * 2 ^ (m - 4) * p ^ 8 + q ^ 8 := by
        have get_odd_p : ∀ p q : ℕ, s ^ 4 = 243 * 2 ^ (m - 4) * p ^ 8 + q ^ 8 →
            P' * Q' = 243 * 2 ^ (m - 4) * r ^ 8 → (P' = 243 * 2 ^ (m - 4) * p ^ 8 ∧ Q' = q ^ 8 ∨ P' = q ^ 8 ∧ Q' = 243 * 2 ^ (m - 4) * p ^ 8) →
            Odd p := fun p q _ _ hcases => by
          by_contra hp_ev
          have hp2 : 2 ∣ p := even_iff_two_dvd.mp (Nat.not_odd_iff_even.mp hp_ev)
          have h2_mul : 2 ^ (m - 4) * 2 ∣ P' * Q' := by
            obtain ⟨k, hk⟩ := dvd_pow hp2 (by decide : 8 ≠ 0)
            rcases hcases with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> exact ⟨243 * k * q ^ 8, by rw [h1, h2, hk]; ring⟩
          rw [hPQ'_mul] at h2_mul
          have h2_odd : 2 ∣ 243 * r ^ 8 := by
            obtain ⟨k, hk⟩ := h2_mul
            have h1 : 2 ^ (m - 4) * (243 * r ^ 8) = 2 ^ (m - 4) * (2 * k) := by linarith
            exact ⟨k, Nat.eq_of_mul_eq_mul_left (pow_pos (by decide : 0 < 2) (m - 4)) h1⟩
          have : Odd (243 * r ^ 8) := (by decide : Odd 243).mul hro.pow
          have := Nat.odd_iff.mp this; obtain ⟨k, hk⟩ := h2_odd; omega
        rcases split_2_243_pow8 hcop_PQ' hPQ'_mul with
          ⟨p, q, h1, h2, hpq, hq3, hq2⟩ | ⟨p, q, h1, h2, hpq, hq3, hq2⟩ |
          ⟨p, q, h1, h2, _, _, hp2⟩ | ⟨p, q, h1, h2, _, _, hp2⟩
        · exact ⟨p, q, get_odd_p p q (by omega) hPQ'_mul (Or.inl ⟨h1, h2⟩), Nat.odd_iff.mpr (by omega), hpq, hq3, by omega⟩
        · exact ⟨p, q, get_odd_p p q (by omega) hPQ'_mul (Or.inr ⟨h1, h2⟩), Nat.odd_iff.mpr (by omega), hpq, hq3, by omega⟩
        · exfalso
          have hp8 := odd_pow8_mod4 (Nat.odd_iff.mpr (by omega : p % 2 = 1))
          have hq4 : (2 ^ (m - 4) * q ^ 8) % 4 = 0 := mul_mod_eq_zero_of_dvd h4_2m4
          omega
        · exfalso
          have hp8 := odd_pow8_mod4 (Nat.odd_iff.mpr (by omega : p % 2 = 1))
          have hq4 : (2 ^ (m - 4) * q ^ 8) % 4 = 0 := mul_mod_eq_zero_of_dvd h4_2m4
          omega
      obtain ⟨p, q, hpo, hqo, hpq, hq3, hs4_eq⟩ := hdesc
      have hm8 : 4 ≤ m - 4 := by
        have hs4_8 := mod8_pow4_odd (Nat.odd_iff.mp hso)
        have hq8_8 : q ^ 8 % 8 = 1 := by have := mod32_pow8_odd (Nat.odd_iff.mp hqo); omega
        have h8_dvd : 8 ∣ 243 * 2 ^ (m - 4) * p ^ 8 := ⟨(243 * 2 ^ (m - 4) * p ^ 8) / 8, by omega⟩
        have h8_2 : 8 ∣ 2 ^ (m - 4) :=
          dvd_eight_pow2_of_mul_odd (c := 243 * p ^ 8) ((by decide : Odd 243).mul hpo.pow)
            (by rw [show 2 ^ (m - 4) * (243 * p ^ 8) = 243 * 2 ^ (m - 4) * p ^ 8 by ring]; exact h8_dvd)
        have hne2 : m - 4 ≠ 2 := fun h => by rw [h] at h8_2; exact absurd h8_2 (by decide)
        obtain ⟨k, hk⟩ := hm_ev; omega
      have hs2_lt_X : s ^ 2 < X := by
        have hle : s ^ 2 ≤ s ^ 8 := Nat.pow_le_pow_right (by obtain ⟨k, rfl⟩ := hso; omega) (by decide)
        have hP_pos : 0 < P := by
          have := Nat.mul_pos (Nat.mul_pos (by decide : 0 < 243) (pow_pos (by decide : 0 < 2) (m - 2)))
            (pow_pos (show 0 < r by obtain ⟨k, rfl⟩ := hro; omega) 8)
          omega
        omega
      have hm4_ev : Even (m - 4) := by obtain ⟨k, hk⟩ := hm_ev; exact ⟨k - 2, by omega⟩
      exact ih (s ^ 2) hs2_lt_X (m - 4) p q hm8 hm4_ev hso.pow hpo hqo hpq hq3
        (by rw [show (s ^ 2) ^ 2 = s ^ 4 by ring]; exact hs4_eq)
    · -- P = s^8, Q = 243 * 2^(m-2) * r^8 -> Q - P = v^4 dies mod 4!
      have hs8_4 := odd_pow8_mod4 (Nat.odd_iff.mpr (by omega : s % 2 = 1))
      have hQ4 : (243 * 2 ^ (m - 2) * r ^ 8) % 4 = 0 := mul3_mod_eq_zero_of_dvd h4_2m2
      omega
    · -- P = 243 * r^8, Q = 2^(m-2) * s^8 -> 2^(m-2)*s^8 = 243*r^8 + v^4 -> m-2 = 2 -> no_four_sq!
      have hro : Odd r := Nat.odd_iff.mpr (by omega)
      have hso : Odd s := by
        by_contra hs_ev
        have hs2' : 2 ∣ s := even_iff_two_dvd.mp (Nat.not_odd_iff_even.mp hs_ev)
        have h2_mul : 2 ^ (m - 2) * 2 ∣ P * Q := by
          obtain ⟨k, hk⟩ := dvd_pow hs2' (by decide : 8 ≠ 0)
          exact ⟨243 * r ^ 8 * k, by rw [hP, hQ, hk]; ring⟩
        rw [hPQ_mul] at h2_mul
        obtain ⟨k, hk⟩ := h2_mul
        have h2_odd : 2 ∣ 243 * u ^ 8 :=
          ⟨k, Nat.eq_of_mul_eq_mul_left (pow_pos (by decide : 0 < 2) (m - 2)) (by linarith)⟩
        have : Odd (243 * u ^ 8) := (by decide : Odd 243).mul hu.pow
        have := Nat.odd_iff.mp this; obtain ⟨j, hj⟩ := h2_odd; omega
      have h4eq : 2 ^ (m - 2) * s ^ 8 = 243 * r ^ 8 + v ^ 4 := by omega
      have hm_eq4 : m - 2 = 2 := by
        have hr8_8 : r ^ 8 % 8 = 1 := by have := mod32_pow8_odd (Nat.odd_iff.mp hro); omega
        have hv4_8 := mod8_pow4_odd (Nat.odd_iff.mp hv)
        by_contra hne
        have hge3 : 3 ≤ m - 2 := by omega
        obtain ⟨k, hk⟩ := pow_dvd_pow 2 hge3
        have : (2 ^ (m - 2) * s ^ 8) % 8 = 0 := by rw [hk, mul_assoc]; omega
        omega
      rw [hm_eq4] at h4eq
      have h4s8 : 4 * s ^ 8 = 243 * r ^ 8 + v ^ 4 := by simpa only [show 2 ^ 2 = 4 by rfl] using h4eq
      have hv2_lt : v ^ 2 < 2 * s ^ 4 := (Nat.pow_lt_pow_iff_left (by decide : 2 ≠ 0)).mp
        (by have := pow_pos (show 0 < r by obtain ⟨k, rfl⟩ := hro; omega) 8
            linarith [show (v ^ 2) ^ 2 = v ^ 4 by ring, show (2 * s ^ 4) ^ 2 = 4 * s ^ 8 by ring])
      have hfac2 : (2 * s ^ 4 - v ^ 2) * (2 * s ^ 4 + v ^ 2) = 3 ^ 5 * r ^ 8 := by
        have hZ : ((2 * s ^ 4 - v ^ 2 : ℕ) : ℤ) * ((2 * s ^ 4 + v ^ 2 : ℕ) : ℤ) = (3 : ℤ) ^ 5 * (r : ℤ) ^ 8 := by
          rw [Nat.cast_sub hv2_lt.le]; push_cast
          have h1 : 4 * (s : ℤ) ^ 8 = 243 * (r : ℤ) ^ 8 + (v : ℤ) ^ 4 := by exact_mod_cast h4s8
          linear_combination h1
        exact_mod_cast hZ
      have hv2_odd : v ^ 2 % 2 = 1 := by have := mod8_sq_odd (Nat.odd_iff.mp hv); omega
      have hcop_sv2 : (2 * s ^ 4 - v ^ 2).Coprime (2 * s ^ 4 + v ^ 2) := Nat.coprime_of_dvd fun p hp h1 h2 => by
        have hp_ne2 : p ≠ 2 := by rintro rfl; obtain ⟨k, hk⟩ := h1; omega
        have hpv : p ∣ v := hp.dvd_of_dvd_pow ((coprime_prime_of_ne hp Nat.prime_two hp_ne2).dvd_of_dvd_mul_left (by rw [show 2 * v ^ 2 = (2 * s ^ 4 + v ^ 2) - (2 * s ^ 4 - v ^ 2) by omega]; exact Nat.dvd_sub h2 h1))
        have hps : p ∣ s := hp.dvd_of_dvd_pow (((coprime_prime_of_ne hp Nat.prime_two hp_ne2).pow_right 2).dvd_of_dvd_mul_left (by rw [show 4 * s ^ 4 = (2 * s ^ 4 - v ^ 2) + (2 * s ^ 4 + v ^ 2) by omega]; exact dvd_add h1 h2))
        have hp_ne3 : p ≠ 3 := fun h => hv3 (h ▸ hpv)
        have hpr : p ∣ r := hp.dvd_of_dvd_pow (((coprime_prime_of_ne hp Nat.prime_three hp_ne3).pow_right 5).dvd_of_dvd_mul_left (by rw [← hfac2]; exact dvd_mul_of_dvd_left h1 _))
        have hg := Nat.dvd_gcd hpr hps; rw [hrs.gcd_eq_one] at hg
        exact hp.ne_one (Nat.eq_one_of_dvd_one hg)
      rcases coprime_mul_eq_prime_pow_mul_pow Nat.prime_three (by decide) hcop_sv2 hfac2 with
        ⟨q, p, h1, h2, hqp, hq3⟩ | ⟨p, q, h1, h2, hpq, hq3⟩
      · have hqo : Odd q := odd_of_pow_odd 8 (by decide) (Nat.odd_iff.mpr (by rw [← h1]; omega))
        have hpo : Odd p := odd_of_pow_odd 8 (by decide) (Nat.odd_iff.mpr (by
          have hodd : (2 * s ^ 4 + v ^ 2) % 2 = 1 := by omega
          rw [h2, show 3 ^ 5 = 243 by rfl] at hodd; omega))
        have h4 : 4 * s ^ 4 = 243 * p ^ 8 + q ^ 8 := by rw [show 3 ^ 5 = 243 by rfl] at h2; omega
        exact no_four_sq (B := s ^ 2) hpo hqo hqp.symm hq3 (by rw [show (s ^ 2) ^ 2 = s ^ 4 by ring]; exact h4)
      · have hqo : Odd q := odd_of_pow_odd 8 (by decide) (Nat.odd_iff.mpr (by rw [← h2]; omega))
        have hpo : Odd p := odd_of_pow_odd 8 (by decide) (Nat.odd_iff.mpr (by
          have hodd : (2 * s ^ 4 - v ^ 2) % 2 = 1 := by omega
          rw [h1, show 3 ^ 5 = 243 by rfl] at hodd; omega))
        have h4 : 4 * s ^ 4 = 243 * p ^ 8 + q ^ 8 := by rw [show 3 ^ 5 = 243 by rfl] at h1; omega
        exact no_four_sq (B := s ^ 2) hpo hqo hpq hq3 (by rw [show (s ^ 2) ^ 2 = s ^ 4 by ring]; exact h4)
    · -- P = 2^(m-2) * s^8, Q = 243 * r^8 -> Q - P = v^4 dies mod 4!
      have hr8_4 := odd_pow8_mod4 (Nat.odd_iff.mpr (by omega : r % 2 = 1))
      have hP4 : (2 ^ (m - 2) * s ^ 8) % 4 = 0 := mul_mod_eq_zero_of_dvd h4_2m2
      omega

private lemma conj2_proof :
    ∀ a b t : ℕ, 0 < a → 2 ≤ b → 0 < t → a.Coprime b → ¬ 3 ∣ b →
      (∀ q : ℕ, q.Prime → q ∣ b → q % 6 = 1) →
      4 * b ^ 4 ≠ 243 * a ^ 8 + t ^ 2 := by
  intro a b t ha _ _ hab hb3 hsupp heq
  have hbo : Odd b := Nat.odd_iff.mpr (by
    by_contra h
    have h2b : 2 ∣ b := ⟨b / 2, by omega⟩
    have := hsupp 2 Nat.prime_two h2b; omega)
  by_cases ha_odd : a % 2 = 1
  · have hto : Odd t := Nat.odd_iff.mpr (by
      have ha8 : a ^ 8 % 2 = 1 := by have := mod32_pow8_odd ha_odd; omega
      by_contra h; have ht0 : t % 2 = 0 := by omega
      have : t ^ 2 % 2 = 0 := pow_mod2_of_zero (by decide) ht0
      omega)
    have ht_lt : t < 2 * b ^ 2 := (Nat.pow_lt_pow_iff_left (by decide : 2 ≠ 0)).mp
      (by have := pow_pos ha 8; linarith [show (2 * b ^ 2) ^ 2 = 4 * b ^ 4 by ring])
    have hfac : (2 * b ^ 2 - t) * (2 * b ^ 2 + t) = 3 ^ 5 * a ^ 8 := by
      have hZ : ((2 * b ^ 2 - t : ℕ) : ℤ) * ((2 * b ^ 2 + t : ℕ) : ℤ) = (3 : ℤ) ^ 5 * (a : ℤ) ^ 8 := by
        rw [Nat.cast_sub ht_lt.le]; push_cast
        have h1 : 4 * (b : ℤ) ^ 4 = 243 * (a : ℤ) ^ 8 + (t : ℤ) ^ 2 := by exact_mod_cast heq
        linear_combination h1
      exact_mod_cast hZ
    have hcop_bt : (2 * b ^ 2 - t).Coprime (2 * b ^ 2 + t) := Nat.coprime_of_dvd fun p hp h1 h2 => by
      have hp_ne2 : p ≠ 2 := by rintro rfl; have := Nat.odd_iff.mp hto; obtain ⟨k, hk⟩ := h1; omega
      have hpb : p ∣ b := hp.dvd_of_dvd_pow (((coprime_prime_of_ne hp Nat.prime_two hp_ne2).pow_right 2).dvd_of_dvd_mul_left (by rw [show 4 * b ^ 2 = (2 * b ^ 2 - t) + (2 * b ^ 2 + t) by omega]; exact dvd_add h1 h2))
      have hp_ne3 : p ≠ 3 := fun h => hb3 (h ▸ hpb)
      have hpa : p ∣ a := hp.dvd_of_dvd_pow (((coprime_prime_of_ne hp Nat.prime_three hp_ne3).pow_right 5).dvd_of_dvd_mul_left (by rw [← hfac]; exact dvd_mul_of_dvd_left h1 _))
      have hg := Nat.dvd_gcd hpa hpb; rw [hab.gcd_eq_one] at hg
      exact hp.ne_one (Nat.eq_one_of_dvd_one hg)
    rcases coprime_mul_eq_prime_pow_mul_pow Nat.prime_three (by decide) hcop_bt hfac with
      ⟨v, u, h1, h2, hvu, hv3⟩ | ⟨u, v, h1, h2, huv, hv3⟩
    · have hvo : Odd v := odd_of_pow_odd 8 (by decide) (Nat.odd_iff.mpr (by have := Nat.odd_iff.mp hto; rw [← h1]; omega))
      have huo : Odd u := odd_of_pow_odd 8 (by decide) (Nat.odd_iff.mpr (by
        have := Nat.odd_iff.mp hto
        have hodd : (2 * b ^ 2 + t) % 2 = 1 := by omega
        rw [h2, show 3 ^ 5 = 243 by rfl] at hodd; omega))
      exact no_four_sq (B := b) huo hvo hvu.symm hv3 (by rw [show 3 ^ 5 = 243 by rfl] at h2; omega)
    · have hvo : Odd v := odd_of_pow_odd 8 (by decide) (Nat.odd_iff.mpr (by have := Nat.odd_iff.mp hto; rw [← h2]; omega))
      have huo : Odd u := odd_of_pow_odd 8 (by decide) (Nat.odd_iff.mpr (by
        have := Nat.odd_iff.mp hto
        have hodd : (2 * b ^ 2 - t) % 2 = 1 := by omega
        rw [h1, show 3 ^ 5 = 243 by rfl] at hodd; omega))
      exact no_four_sq (B := b) huo hvo huv hv3 (by rw [show 3 ^ 5 = 243 by rfl] at h1; omega)
  · obtain ⟨e, u0, hu0, ha_eq⟩ := extract_pow2 a ha
    have he1 : 1 ≤ e := by
      by_contra h
      have he0 : e = 0 := by omega
      rw [he0, pow_zero, one_mul] at ha_eq
      have := Nat.odd_iff.mp hu0
      omega
    have ht_ev : t % 2 = 0 := by
      have ha8 : a ^ 8 % 2 = 0 := pow_mod2_of_zero (by decide) (by omega)
      by_contra h; have ht1 : t % 2 = 1 := by omega
      have : t ^ 2 % 2 = 1 := pow_mod2_of_one ht1
      omega
    set t1 := t / 2
    have ht_eq : t = 2 * t1 := by omega
    have hb4_eq : b ^ 4 = 243 * 2 ^ (8 * e - 2) * u0 ^ 8 + t1 ^ 2 := by
      have h1 : 4 * b ^ 4 = 4 * (243 * 2 ^ (8 * e - 2) * u0 ^ 8 + t1 ^ 2) := by
        rw [heq, ha_eq, ht_eq, mul_pow, ← pow_mul, show e * 8 = (8 * e - 2) + 2 by omega, pow_add]; ring
      omega
    have ht1_odd : t1 % 2 = 1 := by
      have hb4_1 : b ^ 4 % 2 = 1 := by have := mod8_pow4_odd (Nat.odd_iff.mp hbo); omega
      have h2d : 2 ∣ 2 ^ (8 * e - 2) := by
        simpa only [pow_one] using pow_dvd_pow 2 (by omega : 1 ≤ 8 * e - 2)
      have h2term : (243 * 2 ^ (8 * e - 2) * u0 ^ 8) % 2 = 0 := mul3_mod_eq_zero_of_dvd h2d
      by_contra h; have ht0 : t1 % 2 = 0 := by omega
      have : t1 ^ 2 % 2 = 0 := pow_mod2_of_zero (by decide) ht0
      omega
    have ht1_lt : t1 < b ^ 2 := (Nat.pow_lt_pow_iff_left (by decide : 2 ≠ 0)).mp
      (by have := Nat.mul_pos (Nat.mul_pos (by decide : 0 < 243) (pow_pos (by decide : 0 < 2) (8 * e - 2)))
            (pow_pos (show 0 < u0 by obtain ⟨k, rfl⟩ := hu0; omega) 8)
          linarith [show (b ^ 2) ^ 2 = b ^ 4 by ring])
    have hb2_odd : b ^ 2 % 2 = 1 := by have := mod8_sq_odd (Nat.odd_iff.mp hbo); omega
    set P := (b ^ 2 - t1) / 2; set Q := (b ^ 2 + t1) / 2
    have hPQ_add : P + Q = b ^ 2 := by omega
    have hPQ_mul : P * Q = 243 * 2 ^ (8 * e - 4) * u0 ^ 8 := by
      have hZ : (2 * (P : ℤ)) * (2 * (Q : ℤ)) = 4 * (243 * (2 : ℤ) ^ (8 * e - 4) * (u0 : ℤ) ^ 8) := by
        have hQZ : 2 * (Q : ℤ) = (b : ℤ) ^ 2 + (t1 : ℤ) := by exact_mod_cast (by omega : 2 * Q = b ^ 2 + t1)
        have hPZ : 2 * (P : ℤ) = (b : ℤ) ^ 2 - (t1 : ℤ) := by
          have h2 : 2 * (P : ℤ) + (t1 : ℤ) = (b : ℤ) ^ 2 := by exact_mod_cast (by omega : 2 * P + t1 = b ^ 2)
          linarith
        have h1 : (b : ℤ) ^ 4 = 243 * (2 : ℤ) ^ (8 * e - 2) * (u0 : ℤ) ^ 8 + (t1 : ℤ) ^ 2 := by exact_mod_cast hb4_eq
        have h2m : (2 : ℤ) ^ (8 * e - 2) = 4 * (2 : ℤ) ^ (8 * e - 4) := by
          simpa only [show 8 * e - 2 - 2 = 8 * e - 4 by omega] using two_pow_eq_four_mul_sub2 (k := 8 * e - 2) (by omega)
        rw [hPZ, hQZ]; linear_combination h1 + 243 * (u0 : ℤ) ^ 8 * h2m
      have h4 : 4 * (P * Q) = 4 * (243 * 2 ^ (8 * e - 4) * u0 ^ 8) := by
        exact_mod_cast (by linear_combination hZ : (4 * (P * Q) : ℤ) = 4 * (243 * 2 ^ (8 * e - 4) * u0 ^ 8))
      omega
    have hcop_bt1 : b.Coprime t1 := Nat.coprime_of_dvd fun p hp hpb hpt1 => by
      have hp_ne2 : p ≠ 2 := by rintro rfl; have := Nat.odd_iff.mp hbo; obtain ⟨k, hk⟩ := hpb; omega
      have hp_ne3 : p ≠ 3 := fun h => hb3 (h ▸ hpb)
      have hpu0 : p ∣ u0 := hp.dvd_of_dvd_pow (by
        have h1 : p ∣ 243 * 2 ^ (8 * e - 2) * u0 ^ 8 := by
          rw [show 243 * 2 ^ (8 * e - 2) * u0 ^ 8 = b ^ 4 - t1 ^ 2 by omega]
          exact Nat.dvd_sub (dvd_pow hpb (by decide)) (dvd_pow hpt1 (by decide))
        have hc3 : p.Coprime (3 ^ 5) := (coprime_prime_of_ne hp Nat.prime_three hp_ne3).pow_right 5
        have hc2 : p.Coprime (2 ^ (8 * e - 2)) := (coprime_prime_of_ne hp Nat.prime_two hp_ne2).pow_right (8 * e - 2)
        exact (hc3.mul_right hc2).dvd_of_dvd_mul_left (by simpa only [show 3 ^ 5 = 243 by rfl] using h1))
      have hpa : p ∣ a := by rw [ha_eq]; exact dvd_mul_of_dvd_right hpu0 _
      have hg := Nat.dvd_gcd hpa hpb; rw [hab.gcd_eq_one] at hg
      exact hp.ne_one (Nat.eq_one_of_dvd_one hg)
    have hcop_PQ : P.Coprime Q := Nat.coprime_of_dvd fun p hp hpP hpQ => by
      have hpb : p ∣ b := hp.dvd_of_dvd_pow (by rw [← hPQ_add]; exact dvd_add hpP hpQ)
      have hpt1 : p ∣ t1 := by rw [show t1 = Q - P by omega]; exact Nat.dvd_sub hpQ hpP
      have hg := Nat.dvd_gcd hpb hpt1; rw [hcop_bt1.gcd_eq_one] at hg
      exact hp.ne_one (Nat.eq_one_of_dvd_one hg)
    have h4_2m : 4 ∣ 2 ^ (8 * e - 4) := pow_dvd_pow 2 (by omega : 2 ≤ 8 * e - 4)
    have hb2_4 : b ^ 2 % 4 = 1 := by have := mod8_sq_odd (Nat.odd_iff.mp hbo); omega
    have odd_r : ∀ r s : ℕ, (P = 243 * 2 ^ (8 * e - 4) * r ^ 8 ∧ Q = s ^ 8 ∨ P = s ^ 8 ∧ Q = 243 * 2 ^ (8 * e - 4) * r ^ 8) → Odd r := fun r s hcases => by
      by_contra hr_ev
      have hr2 : 2 ∣ r := even_iff_two_dvd.mp (Nat.not_odd_iff_even.mp hr_ev)
      obtain ⟨k, hk⟩ := dvd_pow hr2 (by decide : 8 ≠ 0)
      have h2_mul : 2 ^ (8 * e - 4) * 2 ∣ P * Q := by
        rcases hcases with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> exact ⟨243 * k * s ^ 8, by rw [h1, h2, hk]; ring⟩
      rw [hPQ_mul] at h2_mul
      obtain ⟨j, hj⟩ := h2_mul
      have h2_odd : 2 ∣ 243 * u0 ^ 8 :=
        ⟨j, Nat.eq_of_mul_eq_mul_left (pow_pos (by decide : 0 < 2) (8 * e - 4)) (by linarith)⟩
      have : Odd (243 * u0 ^ 8) := (by decide : Odd 243).mul hu0.pow
      have := Nat.odd_iff.mp this; obtain ⟨l, hl⟩ := h2_odd; omega
    rcases split_2_243_pow8 hcop_PQ hPQ_mul with
      ⟨r, s, h1, h2, hrs, hs3, hs2⟩ | ⟨r, s, h1, h2, hrs, hs3, hs2⟩ |
      ⟨r, s, h1, h2, _, _, hr2⟩ | ⟨r, s, h1, h2, _, _, hr2⟩
    · exact no_even_243_descent b (8 * e - 4) r s (by omega) ⟨4 * e - 2, by omega⟩ hbo
        (odd_r r s (Or.inl ⟨h1, h2⟩)) (Nat.odd_iff.mpr (by omega)) hrs hs3 (by omega)
    · exact no_even_243_descent b (8 * e - 4) r s (by omega) ⟨4 * e - 2, by omega⟩ hbo
        (odd_r r s (Or.inr ⟨h1, h2⟩)) (Nat.odd_iff.mpr (by omega)) hrs hs3 (by omega)
    · have hr8 := odd_pow8_mod4 (Nat.odd_iff.mpr (by omega : r % 2 = 1))
      have h2s : (2 ^ (8 * e - 4) * s ^ 8) % 4 = 0 := mul_mod_eq_zero_of_dvd h4_2m
      omega
    · have hr8 := odd_pow8_mod4 (Nat.odd_iff.mpr (by omega : r % 2 = 1))
      have h2s : (2 ^ (8 * e - 4) * s ^ 8) % 4 = 0 := mul_mod_eq_zero_of_dvd h4_2m
      omega

theorem OMA.solution : OMA.R_BealConjecture_beal_conjecture_R3_H3_R2_H3_R1.H1 :=
  ⟨conj1_proof, conj2_proof⟩
