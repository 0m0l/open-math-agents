import OMAReductions.R_Arxiv_2110_04263_multiplicative_persistence_conjecture_R1_H2_R1
import Mathlib

-- Credit: @William7743
/-!
# A sparse-digit bound and a suffix sieve for multiplicative persistence

For @Oceanswave's trailing-five step, first settle every multiple of five
with at most 33 digits different from one. The length itself is unrestricted.
Classify its odd digit product by the weights of 3, 5, 7. Check the resulting
simplex in the kernel, with ten low-digit parity tests to avoid computing
orbits that necessarily hit zero.

For two consecutive dense states, use the uniqueness of an odd decimal digit
in each class modulo five. This forces up to 32 terminal digits and gives a
spacing of 2^30 in the high exponent of five at fixed odd cofactor.

H1 is proved below. H2 is a stronger sufficient condition about dense words,
not a consequence of results for odd terminal digits. It remains open.
-/

namespace OMA.R_Arxiv_2110_04263_multiplicative_persistence_conjecture_R1_H2_R1_H2_R2
open Arxiv.«2110.04263»

/-- A sparse state can be arbitrarily long. Only digits different from one
are charged against the budget. -/
def H1 : Prop :=
  ∀ n : ℕ, 5 ∣ n → ((Nat.digits 10 n).filter (· != 1)).length ≤ 33 →
    (digitProduct^[5]) n < 10

/-- A digit-distribution question about two dense states. The modular tests
are necessary for odd digits, but cheap to check from the exponents. -/
def H2 : Prop :=
  ∀ b c d : ℕ,
    let m := 3 ^ b * 5 ^ (c+1) * 7 ^ d
    let p := digitProduct m
    33 < ((Nat.digits 10 m).filter (· != 1)).length →
    33 < ((Nat.digits 10 p).filter (· != 1)).length →
    (∀ x : ℕ, x = m ∨ x = p → ∀ k : ℕ, k ≤ 32 → 5 ^ k ∣ x →
      x ≡ 71735999337397515773773193359375 [MOD 10 ^ k]) →
    Even (digitProduct p)

theorem five_step {m : ℕ} (hm : 5 ∣ m) : 5 ∣ digitProduct m := by
  cases m with
  | zero => exact dvd_zero _
  | succ m =>
    rw [digitProduct, Nat.digits_def' (by decide) (Nat.succ_pos _), List.prod_cons]
    exact dvd_mul_of_dvd_left ((Nat.dvd_mod_iff (by decide : 5 ∣ 10)).mpr hm) _

theorem kill {m : ℕ} (hm : 5 ∣ m) (he : Even (digitProduct m)) :
    digitProduct (digitProduct m) = 0 := by
  have hd : 10 ∣ digitProduct m :=
    (show Nat.Coprime 2 5 by decide).mul_dvd_of_dvd_of_dvd (even_iff_two_dvd.mp he) (five_step hm)
  generalize digitProduct m = t at hd ⊢
  cases t with
  | zero => rfl
  | succ t =>
    rw [digitProduct, Nat.digits_def' (by decide) (Nat.succ_pos _),
      Nat.mod_eq_zero_of_dvd hd, List.prod_cons, zero_mul]

theorem stay {m : ℕ} (hm : m < 10) (k : ℕ) : (digitProduct^[k]) m < 10 := by
  rwa [Function.iterate_fixed (digit_product_eq_of_lt_ten hm)]

theorem even_finish {m : ℕ} (hm : 5 ∣ m) (he : Even (digitProduct m))
    (k : ℕ) : (digitProduct^[k + 2]) m < 10 := by
  rw [Function.iterate_succ_apply, Function.iterate_succ_apply, kill hm he]
  exact stay (by decide) k

theorem odd_places {m : ℕ} (h : Odd ((Nat.digits 10 m).prod)) (j : ℕ) :
    m / 10 ^ j = 0 ∨ m / 10 ^ j % 2 = 1 := by
  induction j generalizing m with
  | zero =>
    simp only [pow_zero, Nat.div_one]
    by_cases hm : m = 0
    · exact Or.inl hm
    rw [Nat.digits_def' (by decide) (Nat.pos_of_ne_zero hm), List.prod_cons,
      Nat.odd_mul] at h
    have := Nat.odd_iff.mp h.1
    omega
  | succ j ih =>
    by_cases hm : m = 0
    · simp [hm]
    rw [Nat.digits_def' (by decide) (Nat.pos_of_ne_zero hm), List.prod_cons,
      Nat.odd_mul] at h
    rw [pow_succ', ← Nat.div_div_eq_div_mul]
    exact ih h.2

theorem odd_prod {m : ℕ} (h : Odd (digitProduct m)) : Odd ((Nat.digits 10 m).prod) := by
  cases m with
  | zero => simp
  | succ m => exact h

/-- Ones cost nothing. Each remaining odd digit contributes at most two
units of weight if 3 costs one and 5 and 7 cost two each. -/
theorem shape (l : List ℕ) (hl : ∀ x ∈ l, x < 10) (ho : Odd l.prod) :
    ∃ b c d : ℕ, l.prod = 3 ^ b * 5 ^ c * 7 ^ d ∧
      b + 2 * (c + d) ≤ 2 * (l.filter (· != 1)).length := by
  induction l with
  | nil => exact ⟨0, 0, 0, by simp⟩
  | cons x xs ih =>
    rw [List.prod_cons, Nat.odd_mul] at ho
    obtain ⟨b, c, d, eq, le⟩ := ih (fun t ht => hl t (List.mem_cons_of_mem _ ht)) ho.2
    have small := hl x List.mem_cons_self
    have parity := Nat.odd_iff.mp ho.1
    rw [List.prod_cons, eq]
    rcases (show x = 1 ∨ x = 3 ∨ x = 5 ∨ x = 7 ∨ x = 9 by omega) with rfl|rfl|rfl|rfl|rfl
    · exact ⟨b, c, d, by simp, by simpa using le⟩
    · exact ⟨b+1, c, d, by ring, by simp; omega⟩
    · exact ⟨b, c+1, d, by ring, by simp; omega⟩
    · exact ⟨b, c, d+1, by ring, by simp; omega⟩
    · exact ⟨b+2, c, d, by ring, by simp; omega⟩

theorem smooth_shape {n : ℕ} (hn : 5 ∣ n) (ho : Odd (digitProduct n)) :
    ∃ b c d : ℕ, digitProduct n = 3 ^ b * 5 ^ (c+1) * 7 ^ d ∧
      b + 2 * (c + d + 1) ≤ 2 * ((Nat.digits 10 n).filter (· != 1)).length := by
  have hp : n ≠ 0 := by
    rintro rfl
    simp [digitProduct] at ho
  have e : digitProduct n = (Nat.digits 10 n).prod := by
    cases n with
    | zero => contradiction
    | succ n => rfl
  obtain ⟨b, c, d, eq, le⟩ := shape (Nat.digits 10 n)
    (fun _ => Nat.digits_lt_base (by decide)) (odd_prod ho)
  rw [← e] at eq
  cases c with
  | zero =>
    have h := five_step hn
    rw [eq, pow_zero, mul_one] at h
    have cop : Nat.Coprime 5 (3 ^ b * 7 ^ d) :=
      ((show Nat.Coprime 5 3 by decide).pow_right b).mul_right
        ((show Nat.Coprime 5 7 by decide).pow_right d)
    exact absurd (cop.eq_one_of_dvd h) (by decide)
  | succ c => exact ⟨b, c, d, eq, by omega⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 6000 in
theorem smooth_box :
    ∀ (c : Fin 33) (d : Fin (33 - c.val))
      (b : Fin (2 * (32 - (c.val + d.val)) + 1)),
      let m := 3 ^ b.val * 5 ^ (c.val + 1) * 7 ^ d.val
      (∀ j : Fin 10, m / (10 ^ j.val) = 0 ∨ m / (10 ^ j.val) % 2 = 1) →
        (digitProduct^[4]) m < 10 := by
  decide +kernel

theorem sparse_five : H1 := by
  intro n hn hs
  rcases Nat.even_or_odd (digitProduct n) with he | ho
  · exact even_finish hn he 3
  obtain ⟨b, c, d, eq, le⟩ := smooth_shape hn ho
  rw [Function.iterate_succ_apply]
  rcases Nat.even_or_odd (digitProduct (digitProduct n)) with he | ho'
  · exact even_finish (five_step hn) he 2
  have small : b + 2 * (c + d) ≤ 64 := by omega
  have odd := odd_prod ho'
  rw [eq] at odd ⊢
  exact smooth_box ⟨c, by omega⟩ ⟨d, by simp; omega⟩ ⟨b, by simp; omega⟩
    (fun j => odd_places odd j.val)

/-- Odd low digits lift congruences modulo 5^k to congruences modulo 10^k.
The size hypotheses ensure we never treat padding by leading zeros as odd. -/
theorem lift_suffix (k : ℕ) {x y : ℕ}
    (hx : Odd ((Nat.digits 10 x).prod)) (hy : Odd ((Nat.digits 10 y).prod))
    (sx : 10 ^ k ≤ 10 * x) (sy : 10 ^ k ≤ 10 * y)
    (h : x ≡ y [MOD 5 ^ k]) : x ≡ y [MOD 10 ^ k] := by
  induction k generalizing x y with
  | zero => simp [Nat.ModEq, Nat.mod_one]
  | succ k ih =>
    rw [pow_succ] at sx sy
    have sp : 0 < 10 ^ k := by positivity
    have xp : 0 < x := by omega
    have yp : 0 < y := by omega
    rw [Nat.digits_def' (by decide) xp, List.prod_cons, Nat.odd_mul] at hx
    rw [Nat.digits_def' (by decide) yp, List.prod_cons, Nat.odd_mul] at hy
    have units : x % 10 = y % 10 := by
      have r : x % 5 = y % 5 := h.of_dvd (dvd_pow_self _ (Nat.succ_ne_zero _))
      have ax := Nat.odd_iff.mp hx.1
      have ay := Nat.odd_iff.mp hy.1
      omega
    have old : 10 * (x / 10) ≡ 10 * (y / 10) [MOD 5 ^ (k+1)] := by
      apply Nat.ModEq.add_left_cancel (show x % 10 ≡ y % 10 [MOD 5 ^ (k+1)] from units ▸ .rfl)
      simpa only [Nat.mod_add_div] using h
    have div : x / 10 ≡ y / 10 [MOD 5 ^ k] := by
      apply Nat.ModEq.cancel_left_of_coprime
        (show (5 ^ k).gcd 2 = 1 from (show Nat.Coprime 5 2 by decide).pow_left k)
      apply Nat.ModEq.mul_left_cancel' (by decide : 5 ≠ 0)
      simpa only [← mul_assoc, pow_succ', show 5 * 2 = 10 by decide] using old
    by_cases hk : k = 0
    · subst k
      exact units
    have ten : 10 ∣ 10 ^ k := dvd_pow_self _ hk
    obtain ⟨t, ht⟩ := ten
    have lifted := ih hx.2 hy.2 (by omega) (by omega) div
    have r := (Nat.ModEq.mul_left' 10 lifted).add_left (x % 10)
    rw [Nat.mod_add_div, units, Nat.mod_add_div, ← pow_succ'] at r
    exact r

/-- The final 32 digits of a dense odd-digit multiple of 5^32 are forced.
For smaller k, truncate the same witness. -/
theorem suffix_screen {x : ℕ} (h : Odd (digitProduct x))
    (hd : 33 < ((Nat.digits 10 x).filter (· != 1)).length) :
    ∀ k : ℕ, k ≤ 32 → 5 ^ k ∣ x →
      x ≡ 71735999337397515773773193359375 [MOD 10 ^ k] := by
  intro k hk dvd
  have large : 10 ^ 33 ≤ x := by
    by_contra! hl
    have hlen := (Nat.digits_length_le_iff (by decide : 1 < 10) x).mpr hl
    exact Nat.not_lt_of_ge (le_trans (List.length_filter_le _ _) hlen) hd
  have le : 10 ^ k ≤ 10 ^ 32 := Nat.pow_le_pow_right (by decide) hk
  apply lift_suffix k (odd_prod h) (by decide +kernel) (by omega) (by omega)
  have de : 5 ^ k ∣ 71735999337397515773773193359375 :=
    (pow_dvd_pow 5 hk).trans (by decide)
  exact (Nat.mod_eq_zero_of_dvd dvd).trans (Nat.mod_eq_zero_of_dvd de).symm

theorem quotient_congruence {q : ℕ} (h : Odd (digitProduct (5^32 * q)))
    (hd : 33 < ((Nat.digits 10 (5^32 * q)).filter (· != 1)).length) :
    q ≡ 3081037711 [MOD 2^32] := by
  apply Nat.ModEq.mul_left_cancel' (show (5 : ℕ)^32 ≠ 0 by decide)
  exact suffix_screen h hd 32 le_rfl (dvd_mul_right _ _)

theorem order_five : orderOf (5 : ZMod 4294967296) = 1073741824 := by
  apply orderOf_eq_prime_pow (p := 2) (n := 29)
  · change (5 : ZMod 4294967296) ^ (536870912 : ℕ) ≠ 1
    reduce_mod_char
    decide
  · change (5 : ZMod 4294967296) ^ (1073741824 : ℕ) = 1
    reduce_mod_char

/-- At fixed odd cofactor, the exponent of 5 beyond the first 32 factors
is restricted to a single class modulo 2^30. -/
theorem exponent_spacing {w i j : ℕ} (hw : Odd w) (hij : i ≤ j)
    (hi : Odd (digitProduct (5^32 * (5^i * w))))
    (hj : Odd (digitProduct (5^32 * (5^j * w))))
    (di : 33 < ((Nat.digits 10 (5^32 * (5^i * w))).filter (· != 1)).length)
    (dj : 33 < ((Nat.digits 10 (5^32 * (5^j * w))).filter (· != 1)).length) :
    1073741824 ∣ j - i := by
  have e := (quotient_congruence hj dj).trans (quotient_congruence hi di).symm
  have cop : Nat.Coprime (2^32) (5^i * w) :=
    (((show Nat.Coprime 2 5 by decide).pow_right i).mul_right
      (Nat.coprime_two_left.mpr hw)).pow_left 32
  have r : 5 ^ (j-i) ≡ 1 [MOD 4294967296] := by
    apply Nat.ModEq.cancel_right_of_coprime (show (2^32).gcd (5^i * w) = 1 from cop)
    rw [← mul_assoc, ← pow_add, Nat.sub_add_cancel hij, one_mul]
    exact e
  have s := (ZMod.natCast_eq_natCast_iff _ _ _).mpr r
  rw [Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one] at s
  rw [← order_five]
  exact orderOf_dvd_of_pow_eq_one s

theorem dense_or_sparse (short : H1) (screen : H2) (b c d : ℕ) :
    (digitProduct^[10]) (3 ^ b * 5 ^ (c+1) * 7 ^ d) < 10 := by
  let m := 3 ^ b * 5 ^ (c+1) * 7 ^ d
  have hm : 5 ∣ m := dvd_mul_of_dvd_left
    (dvd_mul_of_dvd_right (dvd_pow_self 5 (Nat.succ_ne_zero c)) _) _
  change (digitProduct^[10]) m < 10
  rcases Nat.even_or_odd (digitProduct m) with he | ho
  · exact even_finish hm he 8
  rcases Nat.even_or_odd (digitProduct (digitProduct m)) with he | ho'
  · rw [Function.iterate_succ_apply]
    exact even_finish (five_step hm) he 7
  by_cases a : ((Nat.digits 10 m).filter (· != 1)).length ≤ 33
  · rw [show 10 = 5 + 5 from rfl, Function.iterate_add_apply]
    exact stay (short m hm a) 5
  by_cases t : ((Nat.digits 10 (digitProduct m)).filter (· != 1)).length ≤ 33
  · rw [Function.iterate_succ_apply, show 9 = 4 + 5 from rfl, Function.iterate_add_apply]
    exact stay (short _ (five_step hm) t) 4
  have he := screen b c d (lt_of_not_ge a) (lt_of_not_ge t) (by
    intro x hx
    rcases hx with rfl | rfl
    · exact suffix_screen ho (lt_of_not_ge a)
    · exact suffix_screen ho' (lt_of_not_ge t))
  rw [Function.iterate_succ_apply]
  exact even_finish (five_step hm) he 7

theorem main : H1 → H2 →
    OMA.R_Arxiv_2110_04263_multiplicative_persistence_conjecture_R1_H2_R1.H2 := by
  intro short screen b c d ht _
  let m := 3 ^ b * 5 ^ (c+1) * 7 ^ d
  have units : m % 10 = 5 := by
    have ho : Odd m :=
      (((show Odd 3 by decide).pow).mul (show Odd (5 ^ (c+1)) from
        (show Odd 5 by decide).pow)).mul (show Odd (7 ^ d) from (show Odd 7 by decide).pow)
    have hm : 5 ∣ m := dvd_mul_of_dvd_left
      (dvd_mul_of_dvd_right (dvd_pow_self 5 (Nat.succ_ne_zero c)) _) _
    have := Nat.odd_iff.mp ho
    omega
  have big : 10 ≤ m := by
    have hb := Nat.le_self_pow (show c + 1 ≠ 0 by omega) 5
    have h3 : 0 < 3 ^ b := by positivity
    have h7 : 0 < 7 ^ d := by positivity
    unfold m
    rcases ht with h | h | h
    · have h' := Nat.le_self_pow (show b ≠ 0 by omega) 3
      nlinarith [Nat.mul_le_mul_right (3 ^ b * 5 ^ (c+1)) h7]
    · have h' := Nat.pow_le_pow_right (by decide : 0 < 5) (show 2 ≤ c+1 by omega)
      nlinarith [Nat.mul_le_mul_right (3 ^ b * 5 ^ (c+1)) h7]
    · have h' := Nat.le_self_pow (show d ≠ 0 by omega) 7
      nlinarith [Nat.mul_le_mul_right (5 ^ (c+1)) h3]
  have peel : digitProduct m = 5 * digitProduct (m / 10) := by
    have dp (x : ℕ) (h : 0 < x) : digitProduct x = (Nat.digits 10 x).prod := by
      cases x with
      | zero => omega
      | succ x => rfl
    rw [dp m (by omega), Nat.digits_def' (by decide) (show 0 < m by omega),
      List.prod_cons, units, dp (m / 10) (by omega)]
  have ht' := dense_or_sparse short screen b c d
  change (digitProduct^[10]) m < 10 at ht'
  rw [Function.iterate_succ_apply, peel] at ht'
  exact ht'

end OMA.R_Arxiv_2110_04263_multiplicative_persistence_conjecture_R1_H2_R1_H2_R2

