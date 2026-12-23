import OMAReductions.R_oeis_a273875_R1_H2_R1
import Mathlib.NumberTheory.SumTwoSquares

namespace OMA.R_oeis_a273875_R1_H2_R1_H1_R1

open OMA.S_oeis_a273875

private theorem residue_three (w x y z : ZMod 3) :
    w ^ 2 + x ^ 2 + y ^ 2 + z ^ 2 = 0 →
      x * y + 2 * y * z + 4 * z * x = 0 →
      w = 0 ∧ x + y = 0 ∧ x + z = 0 := by
  decide +revert

private theorem nine_dvd_difference {w x y z : ℤ}
    (hs : (3 : ℤ) ∣ w ^ 2 + x ^ 2 + y ^ 2 + z ^ 2)
    (hq : (3 : ℤ) ∣ x * y + 2 * y * z + 4 * z * x) :
    (9 : ℤ) ∣ (w ^ 2 + x ^ 2 + y ^ 2 + z ^ 2) - 2 * (x * y + 2 * y * z + 4 * z * x) := by
  have hS := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 3).mpr hs
  have hQ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 3).mpr hq
  push_cast at hS hQ
  obtain ⟨hw, hxy, hxz⟩ := residue_three _ _ _ _ hS hQ
  obtain ⟨c, hc⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd w 3).mp hw
  obtain ⟨a, ha⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd (x + y) 3).mp
    (by simpa only [Int.cast_add] using hxy)
  obtain ⟨b, hb⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd (x + z) 3).mp
    (by simpa only [Int.cast_add] using hxz)
  have hy : y = 3 * a - x := by omega
  have hz : z = 3 * b - x := by omega
  refine ⟨c ^ 2 + x ^ 2 - 2 * x * b + a ^ 2 + b ^ 2 - 4 * a * b, ?_⟩
  rw [hc, hy, hz]
  ring

private theorem witness_three_iff {m : ℕ} (hm3 : 3 ∣ m) (hm9 : ¬ 9 ∣ m) :
    (∃ w x y z : ℤ, P m w x y z) ↔
      ∃ (w x y z : ℤ) (t : ℕ), 0 ≤ w ∧ 0 < x ∧ ¬ 3 ∣ t ∧
        x * y + 2 * y * z + 4 * z * x = (t : ℤ) ^ 3 ∧
        w ^ 2 + x ^ 2 + y ^ 2 + z ^ 2 = (m : ℤ) := by
  constructor
  · rintro ⟨w, x, y, z, hw, hx, ⟨t, hq⟩, hs⟩
    refine ⟨w, x, y, z, t, hw, hx, ?_, hq, hs⟩
    intro ht
    have htZ : (3 : ℤ) ∣ (t : ℤ) := by exact_mod_cast ht
    have h27 : (27 : ℤ) ∣ (t : ℤ) ^ 3 := by
      simpa only [show (3 : ℤ) ^ 3 = 27 by decide] using pow_dvd_pow_of_dvd htZ 3
    have h9q : (9 : ℤ) ∣ x * y + 2 * y * z + 4 * z * x := by
      rw [hq]
      exact (by decide : (9 : ℤ) ∣ 27).trans h27
    have h3s : (3 : ℤ) ∣ w ^ 2 + x ^ 2 + y ^ 2 + z ^ 2 := by
      rw [hs]
      exact_mod_cast hm3
    have hd := nine_dvd_difference h3s ((by decide : (3 : ℤ) ∣ 9).trans h9q)
    have hd' := dvd_add hd (dvd_mul_of_dvd_right h9q 2)
    have hm9Z : (9 : ℤ) ∣ (m : ℤ) := by simpa only [sub_add_cancel, hs] using hd'
    exact hm9 (by exact_mod_cast hm9Z)
  · rintro ⟨w, x, y, z, t, hw, hx, _, hq, hs⟩
    exact ⟨w, x, y, z, hw, hx, ⟨t, hq⟩, hs⟩

private theorem witness_two_squares {m u v : ℕ} (hm : 0 < m)
    (he : m = u ^ 2 + v ^ 2) : ∃ w x y z : ℤ, P m w x y z := by
  have witness (w x : ℕ) (hx : 0 < x) (h : m = w ^ 2 + x ^ 2) :
      ∃ w x y z : ℤ, P m w x y z := by
    have hz : (m : ℤ) = (w : ℤ) ^ 2 + (x : ℤ) ^ 2 := by exact_mod_cast h
    refine ⟨(w : ℤ), (x : ℤ), 0, 0, by positivity, by exact_mod_cast hx,
      ⟨0, by norm_num⟩, ?_⟩
    simpa using hz.symm
  by_cases hv : 0 < v
  · exact witness u v hv he
  · have hv0 : v = 0 := by omega
    have hu : 0 < u := by
      by_contra! h
      have hu0 : u = 0 := by omega
      simp [hu0, hv0] at he
      omega
    exact witness v u hu (by simpa only [add_comm] using he)

private theorem zero_cube_family {m w s : ℕ} {a b c : ℤ} (ha : 0 < a) (hs : 0 < s)
    (hzero : a * b + 2 * b * c + 4 * c * a = 0)
    (hm : (m : ℤ) = (w : ℤ) ^ 2 + (a ^ 2 + b ^ 2 + c ^ 2) * (s : ℤ) ^ 2) :
    ∃ w x y z : ℤ, P m w x y z := by
  refine ⟨(w : ℤ), a * s, b * s, c * s, by positivity, by positivity, ⟨0, ?_⟩, ?_⟩
  · calc
      _ = (a * b + 2 * b * c + 4 * c * a) * (s : ℤ) ^ 2 := by ring
      _ = _ := by norm_num [hzero]
  · rw [hm]
    ring

/-- Explicit primitive inputs through 64. Each certificate has a nonnegative cube. -/
private theorem witness_small {m : ℕ} (hm : 0 < m) (hfour : ¬ 4 ∣ m) (hbound : m ≤ 64) :
    ∃ w x y z : ℤ, P m w x y z := by
  interval_cases m
  · exact ⟨0, 1, 0, 0, by norm_num, by norm_num, ⟨0, by norm_num⟩, by norm_num⟩
  · exact ⟨1, 1, 0, 0, by norm_num, by norm_num, ⟨0, by norm_num⟩, by norm_num⟩
  · exact ⟨0, 1, (-1), 1, by norm_num, by norm_num, ⟨1, by norm_num⟩, by norm_num⟩
  · exact (hfour (by decide)).elim

  · exact ⟨2, 1, 0, 0, by norm_num, by norm_num, ⟨0, by norm_num⟩, by norm_num⟩
  · exact ⟨1, 1, 0, 2, by norm_num, by norm_num, ⟨2, by norm_num⟩, by norm_num⟩
  · exact ⟨2, 1, (-1), 1, by norm_num, by norm_num, ⟨1, by norm_num⟩, by norm_num⟩
  · exact (hfour (by decide)).elim
  · exact ⟨2, 1, 0, 2, by norm_num, by norm_num, ⟨2, by norm_num⟩, by norm_num⟩
  · exact ⟨3, 1, 0, 0, by norm_num, by norm_num, ⟨0, by norm_num⟩, by norm_num⟩
  · exact ⟨3, 1, 1, 0, by norm_num, by norm_num, ⟨1, by norm_num⟩, by norm_num⟩
  · exact (hfour (by decide)).elim
  · exact ⟨2, 2, (-2), 1, by norm_num, by norm_num, ⟨0, by norm_num⟩, by norm_num⟩
  · exact ⟨0, 1, (-3), (-2), by norm_num, by norm_num, ⟨1, by norm_num⟩, by norm_num⟩
  · exact ⟨1, 1, (-3), (-2), by norm_num, by norm_num, ⟨1, by norm_num⟩, by norm_num⟩
  · exact (hfour (by decide)).elim
  · exact ⟨4, 1, 0, 0, by norm_num, by norm_num, ⟨0, by norm_num⟩, by norm_num⟩
  · exact ⟨0, 1, (-4), (-1), by norm_num, by norm_num, ⟨0, by norm_num⟩, by norm_num⟩
  · exact ⟨1, 1, (-4), (-1), by norm_num, by norm_num, ⟨0, by norm_num⟩, by norm_num⟩
  · exact (hfour (by decide)).elim
  · exact ⟨4, 1, 0, 2, by norm_num, by norm_num, ⟨2, by norm_num⟩, by norm_num⟩
  · exact ⟨2, 1, (-4), (-1), by norm_num, by norm_num, ⟨0, by norm_num⟩, by norm_num⟩
  · exact ⟨3, 1, (-3), (-2), by norm_num, by norm_num, ⟨1, by norm_num⟩, by norm_num⟩
  · exact (hfour (by decide)).elim
  · exact ⟨4, 2, (-2), 1, by norm_num, by norm_num, ⟨0, by norm_num⟩, by norm_num⟩
  · exact ⟨0, 1, (-4), (-3), by norm_num, by norm_num, ⟨2, by norm_num⟩, by norm_num⟩
  · exact ⟨0, 1, (-5), (-1), by norm_num, by norm_num, ⟨1, by norm_num⟩, by norm_num⟩
  · exact (hfour (by decide)).elim
  · exact ⟨5, 2, 0, 0, by norm_num, by norm_num, ⟨0, by norm_num⟩, by norm_num⟩
  · exact ⟨2, 1, (-4), (-3), by norm_num, by norm_num, ⟨2, by norm_num⟩, by norm_num⟩
  · exact ⟨2, 1, (-5), (-1), by norm_num, by norm_num, ⟨1, by norm_num⟩, by norm_num⟩
  · exact (hfour (by decide)).elim
  · exact ⟨4, 2, (-2), 3, by norm_num, by norm_num, ⟨2, by norm_num⟩, by norm_num⟩
  · exact ⟨4, 1, (-4), (-1), by norm_num, by norm_num, ⟨0, by norm_num⟩, by norm_num⟩
  · exact ⟨3, 1, (-4), (-3), by norm_num, by norm_num, ⟨2, by norm_num⟩, by norm_num⟩
  · exact (hfour (by decide)).elim
  · exact ⟨6, 1, 0, 0, by norm_num, by norm_num, ⟨0, by norm_num⟩, by norm_num⟩
  · exact ⟨6, 1, 1, 0, by norm_num, by norm_num, ⟨1, by norm_num⟩, by norm_num⟩
  · exact ⟨5, 1, (-3), (-2), by norm_num, by norm_num, ⟨1, by norm_num⟩, by norm_num⟩
  · exact (hfour (by decide)).elim
  · exact ⟨6, 1, 0, 2, by norm_num, by norm_num, ⟨2, by norm_num⟩, by norm_num⟩
  · exact ⟨4, 1, (-4), (-3), by norm_num, by norm_num, ⟨2, by norm_num⟩, by norm_num⟩
  · exact ⟨4, 1, (-5), (-1), by norm_num, by norm_num, ⟨1, by norm_num⟩, by norm_num⟩
  · exact (hfour (by decide)).elim
  · exact ⟨6, 2, (-2), 1, by norm_num, by norm_num, ⟨0, by norm_num⟩, by norm_num⟩
  · exact ⟨2, 1, 4, 5, by norm_num, by norm_num, ⟨4, by norm_num⟩, by norm_num⟩
  · exact ⟨5, 2, (-3), 3, by norm_num, by norm_num, ⟨0, by norm_num⟩, by norm_num⟩
  · exact (hfour (by decide)).elim
  · exact ⟨0, 2, (-6), (-3), by norm_num, by norm_num, ⟨0, by norm_num⟩, by norm_num⟩
  · exact ⟨6, 1, (-3), (-2), by norm_num, by norm_num, ⟨1, by norm_num⟩, by norm_num⟩
  · exact ⟨5, 1, (-4), (-3), by norm_num, by norm_num, ⟨2, by norm_num⟩, by norm_num⟩
  · exact (hfour (by decide)).elim
  · exact ⟨2, 2, (-6), (-3), by norm_num, by norm_num, ⟨0, by norm_num⟩, by norm_num⟩
  · exact ⟨6, 1, (-4), (-1), by norm_num, by norm_num, ⟨0, by norm_num⟩, by norm_num⟩
  · exact ⟨1, 2, (-5), (-5), by norm_num, by norm_num, ⟨0, by norm_num⟩, by norm_num⟩
  · exact (hfour (by decide)).elim
  · exact ⟨4, 4, (-4), 3, by norm_num, by norm_num, ⟨2, by norm_num⟩, by norm_num⟩
  · exact ⟨4, 1, 4, 5, by norm_num, by norm_num, ⟨4, by norm_num⟩, by norm_num⟩
  · exact ⟨5, 3, (-4), 3, by norm_num, by norm_num, ⟨0, by norm_num⟩, by norm_num⟩
  · exact (hfour (by decide)).elim
  · exact ⟨5, 4, (-4), 2, by norm_num, by norm_num, ⟨0, by norm_num⟩, by norm_num⟩
  · exact ⟨6, 1, (-4), (-3), by norm_num, by norm_num, ⟨2, by norm_num⟩, by norm_num⟩
  · exact ⟨6, 1, (-5), (-1), by norm_num, by norm_num, ⟨1, by norm_num⟩, by norm_num⟩
  · exact (hfour (by decide)).elim

/-- In the once-divisible-by-three case any cube parameter is coprime to three. -/
def H1 : Prop := ∀ m : ℕ, 64 < m → ¬ 4 ∣ m → 3 ∣ m → ¬ 9 ∣ m →
    ∃ (w x y z : ℤ) (t : ℕ), 0 ≤ w ∧ 0 < x ∧ ¬ 3 ∣ t ∧
      x * y + 2 * y * z + 4 * z * x = (t : ℤ) ^ 3 ∧
      w ^ 2 + x ^ 2 + y ^ 2 + z ^ 2 = (m : ℤ)

/-- Outside the once-divisible-by-three case, exclude sums of two squares and
the two explicit zero-cube families before asking for a representation. -/
def H2 : Prop := ∀ m : ℕ, 64 < m → ¬ 4 ∣ m → (¬ 3 ∣ m ∨ 9 ∣ m) →
    (∃ q ∈ m.primeFactors, q % 4 = 3 ∧ Odd (padicValNat q m)) →
    (¬ ∃ w s : ℕ, 0 < s ∧ m = w ^ 2 + 34 * s ^ 2) →
    (¬ ∃ w s : ℕ, 0 < s ∧ m = w ^ 2 + 73 * s ^ 2) →
    ∃ w x y z : ℤ, P m w x y z

theorem main : H1 → H2 → OMA.R_oeis_a273875_R1_H2_R1.H1 := by
  intro hOne hOther m hm hfour
  by_cases hsmall : m ≤ 64
  · exact witness_small hm hfour hsmall
  have hlarge : 64 < m := Nat.lt_of_not_ge hsmall
  by_cases hthree : 3 ∣ m ∧ ¬ 9 ∣ m
  · exact (witness_three_iff hthree.1 hthree.2).mpr
      (hOne m hlarge hfour hthree.1 hthree.2)
  have hother : ¬ 3 ∣ m ∨ 9 ∣ m := by
    by_cases h3 : 3 ∣ m
    · exact Or.inr (by by_contra hn; exact hthree ⟨h3, hn⟩)
    · exact Or.inl h3
  by_cases hsum : ∃ w x : ℕ, m = w ^ 2 + x ^ 2
  · obtain ⟨w, x, he⟩ := hsum
    exact witness_two_squares hm he
  by_cases h34 : ∃ w s : ℕ, 0 < s ∧ m = w ^ 2 + 34 * s ^ 2
  · obtain ⟨w, s, hs, he⟩ := h34
    have heZ : (m : ℤ) = (w : ℤ) ^ 2 + 34 * (s : ℤ) ^ 2 := by exact_mod_cast he
    exact zero_cube_family (a := 3) (b := -4) (c := 3) (by norm_num) hs (by norm_num)
      (by simpa only [show (3 : ℤ) ^ 2 + (-4) ^ 2 + 3 ^ 2 = 34 by norm_num] using heZ)
  by_cases h73 : ∃ w s : ℕ, 0 < s ∧ m = w ^ 2 + 73 * s ^ 2
  · obtain ⟨w, s, hs, he⟩ := h73
    have heZ : (m : ℤ) = (w : ℤ) ^ 2 + 73 * (s : ℤ) ^ 2 := by exact_mod_cast he
    exact zero_cube_family (a := 6) (b := 6) (c := -1) (by norm_num) hs (by norm_num)
      (by simpa only [show (6 : ℤ) ^ 2 + 6 ^ 2 + (-1) ^ 2 = 73 by norm_num] using heZ)
  have hodd : ∃ q ∈ m.primeFactors, q % 4 = 3 ∧ Odd (padicValNat q m) := by
    by_contra hno
    apply hsum
    apply Nat.eq_sq_add_sq_iff.mpr
    intro q hq hmod
    rcases Nat.even_or_odd (padicValNat q m) with he | ho
    · exact he
    · exact (hno ⟨q, hq, hmod, ho⟩).elim
  exact hOther m hlarge hfour hother hodd h34 h73

end OMA.R_oeis_a273875_R1_H2_R1_H1_R1
