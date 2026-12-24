import OMAReductions.R_PollocksConjecture_pollock_tetrahedral_salzer_levine_R1
import Mathlib

/-!
# Divisor and square tests for complementary sums of two tetrahedral numbers

Reduction of PollocksConjecture.pollock_tetrahedral.salzer_levine.R1.H2.
Credit: @TheBeems. The small ZMod divisibility argument follows
OMAFaddatPollock.six_dvd in the proof of the ordered-cubic branch.
For related pair factorizations and residue tests see Warren (2021),
doi:10.1155/2021/9956343 and Lycan–Ponomarenko, doi:10.46787/pump.v5i0.3329.

The pair test below is proved in both directions, including a sum of zero.
The two open coverage questions only search divisors, with no second free
index in a pair. The equality check is needed because subtraction and
division on naturals truncate.

Why these residues? A tetrahedral number is 0 or ±1 modulo 5.
If two residues cancel, start with that pair. Otherwise at least three
have the same nonzero sign and the fourth has that sign or is zero.
Two repeated negatives then give residue 3 for total residue 1 or 2,
and two positives give 2 for total residue 3 or 4. Only the sufficiency
of the two coverage conditions is needed for the transfer.
-/

namespace OMA.R_PollocksConjecture_pollock_tetrahedral_salzer_levine_R1_H2_R2

open PollocksConjecture

/-- On multiples of five it suffices to use the zero class twice. -/
def H1 : Prop :=
  let P := fun r : ℕ => ∃ s : ℕ, 2 ≤ s ∧ s ∣ 6 * r ∧
      let d := Nat.sqrt ((4 * (6 * r / s + 1) - s ^ 2) / 3)
      d + 2 ≤ s ∧ s ^ 2 + 3 * d ^ 2 = 4 * (6 * r / s + 1)
  ∀ n : ℕ, 343867 < n → n % 5 = 0 →
    ∃ r t : ℕ, r + t = n ∧ P r ∧ P t ∧ r % 5 = 0 ∧ t % 5 = 0

/-- Otherwise one extra residue for the first pair is allowed. -/
def H2 : Prop :=
  let P := fun r : ℕ => ∃ s : ℕ, 2 ≤ s ∧ s ∣ 6 * r ∧
      let d := Nat.sqrt ((4 * (6 * r / s + 1) - s ^ 2) / 3)
      d + 2 ≤ s ∧ s ^ 2 + 3 * d ^ 2 = 4 * (6 * r / s + 1)
  ∀ n : ℕ, 343867 < n → n % 5 ≠ 0 →
    ∃ r t : ℕ, r + t = n ∧ P r ∧ P t ∧
      (r % 5 = 0 ∨ r % 5 = if n % 5 = 1 ∨ n % 5 = 2 then 3 else 2)

lemma six_tet (a : ℕ) : 6 * tetrahedral a = a * (a + 1) * (a + 2) := by
  have div : 6 ∣ a * (a + 1) * (a + 2) := by
    have h : ∀ z : ZMod 6, z * (z + 1) * (z + 2) = 0 := by decide
    rw [← ZMod.natCast_eq_zero_iff]
    push_cast
    exact h (a : ZMod 6)
  unfold tetrahedral
  rw [Nat.mul_comm 6, Nat.div_mul_cancel div]

lemma auto_parity (s d q : ℕ) (h : s ^ 2 + 3 * d ^ 2 = 4 * (q + 1)) :
    s % 2 = d % 2 := by
  have sq (x : ℕ) : x ^ 2 % 2 = x % 2 := by
    rw [pow_two, Nat.mul_mod]
    rcases (show x % 2 = 0 ∨ x % 2 = 1 by omega) with hx | hx <;>
      rw [hx] <;> decide
  have hs := sq s
  have hd := sq d
  omega

lemma pair_factor (a d : ℕ) :
    6 * (tetrahedral a + tetrahedral (a + d)) =
      (2 * a + d + 2) * (a ^ 2 + a * d + d ^ 2 + 2 * a + d) := by
  rw [Nat.mul_add, six_tet, six_tet]
  ring

lemma pair_test (r : ℕ) :
    (∃ a b : ℕ, tetrahedral a + tetrahedral b = r) ↔
    ∃ s : ℕ, 2 ≤ s ∧ s ∣ 6 * r ∧
      let d := Nat.sqrt ((4 * (6 * r / s + 1) - s ^ 2) / 3)
      d + 2 ≤ s ∧ s ^ 2 + 3 * d ^ 2 = 4 * (6 * r / s + 1) := by
  constructor
  · rintro ⟨i, j, hij⟩
    obtain ⟨a, b, hab, hr⟩ :
        ∃ a b : ℕ, a ≤ b ∧ tetrahedral a + tetrahedral b = r := by
      rcases le_total i j with h | h
      · exact ⟨i, j, h, hij⟩
      · exact ⟨j, i, h, (Nat.add_comm _ _).trans hij⟩
    let d := b - a
    let s := 2 * a + d + 2
    let q := a ^ 2 + a * d + d ^ 2 + 2 * a + d
    have hb : b = a + d := by dsimp [d]; omega
    have hr' : 6 * r = s * q := by
      calc
        6 * r = 6 * (tetrahedral a + tetrahedral (a + d)) := by rw [← hb, hr]
        _ = s * q := pair_factor a d
    have hs : 2 ≤ s := by dsimp [s]; omega
    have hdiv : s ∣ 6 * r := ⟨q, hr'⟩
    have hquot : 6 * r / s = q := by
      apply Nat.eq_of_mul_eq_mul_left (show 0 < s by omega)
      rw [Nat.mul_comm s (6 * r / s), Nat.div_mul_cancel hdiv, hr']
    have hsq : s ^ 2 + 3 * d ^ 2 = 4 * (q + 1) := by dsimp [s, q]; ring
    have hdisc : (4 * (6 * r / s + 1) - s ^ 2) / 3 = d ^ 2 := by
      rw [hquot, ← hsq]
      omega
    refine ⟨s, hs, hdiv, ?_⟩
    have he : Nat.sqrt ((4 * (6 * r / s + 1) - s ^ 2) / 3) = d := by
      rw [hdisc, Nat.sqrt_eq']
    constructor
    · rw [he]
      dsimp only [s]
      omega
    · rw [he, hquot]
      exact hsq
  · rintro ⟨s, hs, hdiv, h⟩
    let d := Nat.sqrt ((4 * (6 * r / s + 1) - s ^ 2) / 3)
    change d + 2 ≤ s ∧ s ^ 2 + 3 * d ^ 2 = 4 * (6 * r / s + 1) at h
    obtain ⟨hd, hsq⟩ := h
    have hpar := auto_parity s d (6 * r / s) hsq
    let a := (s - d) / 2 - 1
    let q := a ^ 2 + a * d + d ^ 2 + 2 * a + d
    have hs' : 2 * a + d + 2 = s := by
      dsimp only [a]
      omega
    have hq : q = 6 * r / s := by
      have hpoly : (2 * a + d + 2) ^ 2 + 3 * d ^ 2 = 4 * (q + 1) := by
        dsimp only [q]
        ring
      rw [hs'] at hpoly
      omega
    have hmul : s * (6 * r / s) = 6 * r :=
      (Nat.mul_comm s (6 * r / s)).trans (Nat.div_mul_cancel hdiv)
    refine ⟨a, a + d, ?_⟩
    have hfac := pair_factor a d
    change 6 * (tetrahedral a + tetrahedral (a + d)) = (2 * a + d + 2) * q at hfac
    rw [hs', hq, hmul] at hfac
    exact Nat.eq_of_mul_eq_mul_left (by decide : 0 < 6) hfac

theorem main : H1 → H2 → OMA.R_PollocksConjecture_pollock_tetrahedral_salzer_levine_R1.H2 := by
  intro zero other n hn
  by_contra! large
  let P := fun r : ℕ => ∃ s : ℕ, 2 ≤ s ∧ s ∣ 6 * r ∧
      let d := Nat.sqrt ((4 * (6 * r / s + 1) - s ^ 2) / 3)
      d + 2 ≤ s ∧ s ^ 2 + 3 * d ^ 2 = 4 * (6 * r / s + 1)
  have cover : ∃ r t : ℕ, r + t = n ∧ P r ∧ P t := by
    by_cases h : n % 5 = 0
    · obtain ⟨r, t, he, hr, ht, _⟩ := zero n large h
      exact ⟨r, t, he, hr, ht⟩
    · obtain ⟨r, t, he, hr, ht, _⟩ := other n large h
      exact ⟨r, t, he, hr, ht⟩
  obtain ⟨r, t, he, hr, ht⟩ := cover
  obtain ⟨a, b, hab⟩ := (pair_test r).mpr hr
  obtain ⟨c, d, hcd⟩ := (pair_test t).mpr ht
  apply hn ![a, b, c, d]
  rw [← he, ← hab, ← hcd]
  simp [Fin.sum_univ_four, add_assoc]

end OMA.R_PollocksConjecture_pollock_tetrahedral_salzer_levine_R1_H2_R2
