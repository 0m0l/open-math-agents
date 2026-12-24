import OMAReductions.R_oeis_a376338_R1_H2_R3_H1_R1

-- Step oeis-a376338.R1.H2.R3.H1.R1.H2: hypothesis H2 of reduction oeis-a376338.R1.H2.R3.H1.R1
-- Credit: @JieMing-0625, from checked notes by @ksepehr and @Value-DD
-- H2 := ∀ prime height : ℕ, prime.Prime → prime % 4 = 3 → 0 < height →   ¬ IsTerm (prime ^ (2 * height + 1))

namespace PhiOdd

open Finset OMA.S_oeis_a376338

/-- Gauss's identity over a proper divisor leaves at least the
full totient of the original number outside that subsum. -/
lemma missing {n a : ℕ} (ha : a ∣ n) (lt : a < n) : a + n.totient ≤ n := by
  have hn : n ∈ n.divisors := Nat.mem_divisors_self _ (by omega)
  have sub : a.divisors ⊆ n.divisors.erase n := by
    intro d hd
    obtain ⟨dv, ne⟩ := Nat.mem_divisors.mp hd
    have le := Nat.le_of_dvd (Nat.pos_of_ne_zero ne) dv
    exact mem_erase.mpr ⟨by omega, Nat.mem_divisors.mpr ⟨dv.trans ha, by omega⟩⟩
  calc
    _ = a.divisors.sum Nat.totient + n.totient := by rw [Nat.sum_totient]
    _ ≤ (n.divisors.erase n).sum Nat.totient + n.totient :=
      Nat.add_le_add_right (sum_le_sum_of_subset sub) _
    _ = n := by rw [sum_erase_add _ _ hn, Nat.sum_totient]

/-- A primitive cube root modulo the whole odd part.
This works even when the modulus has several prime divisors. -/
lemma cube {m x : ℕ} (hm : 3 < m) (eq : x ^ 2 + x + 1 = 3 * m) :
    3 ∣ m.totient := by
  let z : ZMod m := x
  have hz : z ^ 2 + z + 1 = 0 := by
    have h : m ∣ x ^ 2 + x + 1 := ⟨3, by rw [eq, mul_comm]⟩
    simpa only [Nat.cast_add, Nat.cast_pow, Nat.cast_one, z] using
      (ZMod.natCast_eq_zero_iff _ _).mpr h
  have ne : z ≠ 1 := by
    intro h
    rw [h] at hz
    have zero : ((3 : ℕ) : ZMod m) = 0 := by
      convert hz using 1
      norm_num
    have d := (ZMod.natCast_eq_zero_iff _ _).mp zero
    exact hm.not_ge (Nat.le_of_dvd (by decide) d)
  have pow : z ^ 3 = 1 := by
    calc
      _ = (z ^ 2 + z + 1) * (z - 1) + 1 := by ring
      _ = 1 := by rw [hz, zero_mul, zero_add]
  let u : (ZMod m)ˣ := ⟨z, z ^ 2, by rw [← pow, show z * z ^ 2 = z ^ 3 by ring],
    by rw [← pow_succ]; exact pow⟩
  have hu : u ≠ 1 := fun h => ne (congrArg Units.val h)
  have h3 : u ^ 3 = 1 := Units.ext (by simpa only [Units.val_pow_eq_pow_val, Units.val_one] using pow)
  have : Fact (Nat.Prime 3) := ⟨by decide⟩
  rw [← orderOf_eq_prime h3 hu]
  exact orderOf_dvd_of_pow_eq_one (ZMod.pow_totient u)

lemma three {j m : ℕ} (hj : 0 < j) (eq : 3 ^ (2 * j + 1) + 1 = 4 * m) :
    3 ∣ m.totient := by
  have hm : 3 < m := by
    have := Nat.pow_le_pow_right (by decide : 0 < 3) (by omega : 3 ≤ 2 * j + 1)
    omega
  obtain ⟨x, hx⟩ := (show Odd (3 ^ (j + 1) : ℕ) from (show Odd (3 : ℕ) by decide).pow)
  apply cube (x := x) hm
  have pw : (2 * x + 1) ^ 2 = 3 * 3 ^ (2 * j + 1) := by
    rw [← hx, ← pow_mul, show (j + 1) * 2 = 2 * j + 1 + 1 by omega, pow_succ, mul_comm]
  nlinarith

lemma odd_part {p j m : ℕ} (h4 : p % 4 = 3)
    (eq : p ^ (2 * j + 1) + 1 = 4 * m)
    (term : p ^ (2 * j) * (p - 1) = 2 * (4 * m).totient + 2) : Odd m := by
  by_contra no
  have dvd : 8 ∣ 4 * m := by
    obtain ⟨a, ha⟩ := Nat.not_odd_iff_even.mp no
    exact ⟨a, by omega⟩
  have hd := (show 4 ∣ Nat.totient 8 by decide).trans (Nat.totient_dvd_of_dvd dvd)
  have sq : p ^ 2 % 8 = 1 := by
    rcases (show p % 8 = 3 ∨ p % 8 = 7 by omega) with h | h <;> norm_num [pow_two, Nat.mul_mod, h]
  have pw : p ^ (2 * j) % 8 = 1 := by rw [pow_mul, Nat.pow_mod, sq, one_pow]; decide
  have rem : p ^ (2 * j + 1) % 8 = p % 8 := by
    rw [pow_succ, Nat.mul_mod, pw, one_mul, Nat.mod_mod]
  have h : (p ^ (2 * j) * (p - 1)) % 8 = 6 := by
    rw [Nat.mul_mod, pw, one_mul, Nat.mod_mod]
    omega
  omega

/-- When p > 3, the divisor a = (p^(2j+1)+1)/(p+1) alone
already forces too large a deficit from the totient. -/
lemma large {p j m a : ℕ} (hp : 3 < p) (hj : 0 < j) (h4 : p % 4 = 3)
    (eq : p ^ (2 * j + 1) + 1 = 4 * m) (ha : 4 * m = (p + 1) * a)
    (term : p ^ (2 * j) * (p - 1) = 4 * m.totient + 2) : False := by
  have hpos : 0 < a := by
    by_contra! z
    rw [show a = 0 by omega, mul_zero] at ha
    omega
  obtain ⟨b, hb⟩ := (show 4 ∣ p + 1 by omega)
  have key : m = a * b := by nlinarith
  have sm := missing (show a ∣ m from ⟨b, key⟩) (by nlinarith [show 2 ≤ b by omega])
  rw [pow_succ] at eq
  have ht : 4 * a ≤ p ^ (2 * j) + 3 := by
    have lift : p ^ (2 * j) * (p - 1) + p ^ (2 * j) = p ^ (2 * j) * p := by
      rw [← Nat.mul_succ, Nat.succ_eq_add_one, Nat.sub_add_cancel (by omega)]
    nlinarith
  have h := Nat.mul_le_mul_left (p + 1) ht
  have he : 1 < p ^ (2 * j) := Nat.one_lt_pow (by omega) (by omega)
  nlinarith [show 0 < (3 * p - 1) * (p ^ (2 * j) - 1) from Nat.mul_pos (by omega) (by omega),
    Nat.sub_add_cancel (show 1 ≤ 3 * p by omega), Nat.sub_add_cancel he.le]

theorem result : OMA.R_oeis_a376338_R1_H2_R3_H1_R1.H2 := by
  intro p j hp h4 hj term
  have odd : Odd (2 * j + 1) := ⟨j, rfl⟩
  have dv : p + 1 ∣ p ^ (2 * j + 1) + 1 := by
    simpa only [one_pow] using odd.nat_add_dvd_pow_add_pow p 1
  obtain ⟨m, eq⟩ := (show 4 ∣ p + 1 by omega).trans dv
  have h : (p ^ (2 * j + 1)).totient = 2 * (p ^ (2 * j + 1) + 1).totient + 2 := by
    exact_mod_cast (show ((p ^ (2 * j + 1)).totient : ℚ) =
        2 * ((p ^ (2 * j + 1) + 1).totient : ℚ) + 2 from by linarith [term.2])
  rw [Nat.totient_prime_pow_succ hp, eq] at h
  have hm := odd_part h4 eq h
  have hc : Nat.Coprime 4 m := hm.coprime_two_left.pow_left 2
  rw [Nat.totient_mul hc, show Nat.totient 4 = 2 by decide, ← mul_assoc] at h
  rcases eq_or_lt_of_le (show 3 ≤ p by omega) with hh | hh
  · subst p
    have hd := three hj eq
    have h3 : 3 ∣ 3 ^ (2 * j) := dvd_pow_self _ (by omega)
    omega
  obtain ⟨a, ha⟩ := dv
  exact large hh hj h4 eq (eq.symm.trans ha) h

end PhiOdd

theorem OMA.solution : OMA.R_oeis_a376338_R1_H2_R3_H1_R1.H2 := by
  exact PhiOdd.result