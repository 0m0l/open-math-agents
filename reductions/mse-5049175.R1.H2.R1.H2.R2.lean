import OMAReductions.R_mse_5049175_R1_H2_R1
import Mathlib

-- Credit: @bigdegenenergy

/-!
Standard root multiplicities and the open core with no common nonstandard complex root

`H1` is the classical part: the root multiplicities of `f n` at `0`, `-1` and `-1/2`
(simple endpoint roots for `n = 1` and even `n`, double endpoint roots for odd `n ≥ 3`,
and a simple root at `-1/2` exactly for even `n`). These follow from the nonvanishing
of the even Bernoulli numbers and the vanishing of the odd ones.

`H2` is the open core in its cleanest form: for `n, m > 3` with `n ≠ m` outside `{9, 10}`,
`f n` and `f m` have no common complex root outside `{0, -1, -1/2}`.

The glue proved here: the gcd splits over `ℂ`, so it divides the target as soon as its
root multiplicities are bounded by those of the target, which `H1` and `H2` give.
-/

namespace OMA.R_mse_5049175_R1_H2_R1_H2_R2

open OMA.S_mse_5049175 Polynomial

def H1 : Prop := ∀ n : ℕ, 1 ≤ n →
  rootMultiplicity (0 : ℚ) (f n) = (if n % 2 = 1 ∧ 3 ≤ n then 2 else 1) ∧
  rootMultiplicity (-1 : ℚ) (f n) = (if n % 2 = 1 ∧ 3 ≤ n then 2 else 1) ∧
  rootMultiplicity (-1/2 : ℚ) (f n) = (if n % 2 = 0 then 1 else 0)

def H2 : Prop := ∀ n m : ℕ, 3 < n → 3 < m → n ≠ m → ¬ (n = 9 ∧ m = 10) → ¬ (n = 10 ∧ m = 9) →
  ∀ z : ℂ, z ≠ 0 → z ≠ -1 → z ≠ -1/2 →
    ((f n).map (algebraMap ℚ ℂ)).IsRoot z → ¬ ((f m).map (algebraMap ℚ ℂ)).IsRoot z

theorem ne_zero_of_H1 (h1 : H1) (n : ℕ) (hn : 1 ≤ n) : f n ≠ 0 := by
  intro h0
  have hv := (h1 n hn).1
  rw [h0, rootMultiplicity_zero] at hv
  split_ifs at hv

theorem root_of_dvd {G P : ℚ[X]} (hd : G ∣ P) {z : ℂ}
    (hz : (G.map (algebraMap ℚ ℂ)).IsRoot z) : (P.map (algebraMap ℚ ℂ)).IsRoot z := by
  obtain ⟨c, hc⟩ := hd
  have hm : P.map (algebraMap ℚ ℂ) = G.map (algebraMap ℚ ℂ) * c.map (algebraMap ℚ ℂ) := by
    rw [hc, Polynomial.map_mul]
  show eval z (P.map (algebraMap ℚ ℂ)) = 0
  rw [hm, eval_mul, hz.eq_zero, zero_mul]

theorem main : H1 → H2 → OMA.R_mse_5049175_R1_H2_R1.H2 := by
  intro h1 h2 n m hn hm hne h9 h10
  classical
  have hfn : f n ≠ 0 := ne_zero_of_H1 h1 n (by omega)
  have hfm : f m ≠ 0 := ne_zero_of_H1 h1 m (by omega)
  have hG0 : gcd (f n) (f m) ≠ 0 := by
    intro h0
    apply hfn
    have hd := gcd_dvd_left (f n) (f m)
    rw [h0] at hd
    exact zero_dvd_iff.mp hd
  have hGn : gcd (f n) (f m) ∣ f n := gcd_dvd_left _ _
  have hGm : gcd (f n) (f m) ∣ f m := gcd_dvd_right _ _
  have hT : ∀ q : ℚ, (q = 0 ∨ q = -1 ∨ q = -1/2) →
      rootMultiplicity q (gcd (f n) (f m)) ≤ rootMultiplicity q
        (if Odd n ∧ Odd m then f 3 else if Even n ∧ Even m then f 2 else f 1) := by
    intro q hq
    have kn := rootMultiplicity_le_rootMultiplicity_of_dvd hfn hGn q
    have km := rootMultiplicity_le_rootMultiplicity_of_dvd hfm hGm q
    obtain ⟨a0, a1, a2⟩ := h1 n (by omega)
    obtain ⟨b0, b1, b2⟩ := h1 m (by omega)
    obtain ⟨c10, c11, c12⟩ := h1 1 le_rfl
    obtain ⟨c20, c21, c22⟩ := h1 2 (by norm_num)
    obtain ⟨c30, c31, c32⟩ := h1 3 (by norm_num)
    rw [if_neg (by decide)] at c10 c11 c12 c20 c21 c32
    rw [if_pos (by decide)] at c22 c30 c31
    have h3n : 3 ≤ n := by omega
    have h3m : 3 ≤ m := by omega
    rcases Nat.mod_two_eq_zero_or_one n with hn2 | hn2 <;>
    rcases Nat.mod_two_eq_zero_or_one m with hm2 | hm2
    · rw [if_neg (by omega)] at a0 a1 b0 b1
      rw [if_pos hn2] at a2
      rw [if_pos hm2] at b2
      rw [if_neg (fun h => by rw [Nat.odd_iff] at h; omega),
        if_pos ⟨Nat.even_iff.mpr hn2, Nat.even_iff.mpr hm2⟩]
      rcases hq with rfl | rfl | rfl
      · rw [a0] at kn; rw [c20]; omega
      · rw [a1] at kn; rw [c21]; omega
      · rw [a2] at kn; rw [c22]; omega
    · rw [if_neg (by omega)] at a0 a1
      rw [if_pos ⟨hm2, h3m⟩] at b0 b1
      rw [if_pos hn2] at a2
      rw [if_neg (by omega)] at b2
      rw [if_neg (fun h => by rw [Nat.odd_iff, Nat.odd_iff] at h; omega),
        if_neg (fun h => by rw [Nat.even_iff, Nat.even_iff] at h; omega)]
      rcases hq with rfl | rfl | rfl
      · rw [a0] at kn; rw [c10]; omega
      · rw [a1] at kn; rw [c11]; omega
      · rw [b2] at km; rw [c12]; omega
    · rw [if_pos ⟨hn2, h3n⟩] at a0 a1
      rw [if_neg (by omega)] at b0 b1
      rw [if_neg (by omega)] at a2
      rw [if_pos hm2] at b2
      rw [if_neg (fun h => by rw [Nat.odd_iff, Nat.odd_iff] at h; omega),
        if_neg (fun h => by rw [Nat.even_iff, Nat.even_iff] at h; omega)]
      rcases hq with rfl | rfl | rfl
      · rw [b0] at km; rw [c10]; omega
      · rw [b1] at km; rw [c11]; omega
      · rw [a2] at kn; rw [c12]; omega
    · rw [if_pos ⟨hn2, h3n⟩] at a0 a1
      rw [if_pos ⟨hm2, h3m⟩] at b0 b1
      rw [if_neg (by omega)] at a2
      rw [if_pos ⟨Nat.odd_iff.mpr hn2, Nat.odd_iff.mpr hm2⟩]
      rcases hq with rfl | rfl | rfl
      · rw [a0] at kn; rw [c30]; omega
      · rw [a1] at kn; rw [c31]; omega
      · rw [a2] at kn; rw [c32]; omega
  rw [← Polynomial.map_dvd_map' (algebraMap ℚ ℂ)]
  apply (IsAlgClosed.splits ((gcd (f n) (f m)).map (algebraMap ℚ ℂ))).dvd_of_roots_le_roots
    (Polynomial.map_ne_zero hG0)
  rw [Multiset.le_iff_count]
  intro z
  rw [count_roots, count_roots]
  by_cases hz : ((gcd (f n) (f m)).map (algebraMap ℚ ℂ)).IsRoot z
  · have rn := root_of_dvd hGn hz
    have rm := root_of_dvd hGm hz
    have hz3 : z = 0 ∨ z = -1 ∨ z = -1/2 := by
      by_contra hc
      push Not at hc
      exact h2 n m (by omega) (by omega) hne h9 h10 z hc.1 hc.2.1 hc.2.2 rn rm
    obtain ⟨q, hq, rfl⟩ : ∃ q : ℚ, (q = 0 ∨ q = -1 ∨ q = -1/2) ∧ algebraMap ℚ ℂ q = z := by
      rcases hz3 with rfl | rfl | rfl
      · exact ⟨0, Or.inl rfl, by simp⟩
      · exact ⟨-1, Or.inr (Or.inl rfl), by simp⟩
      · exact ⟨-1/2, Or.inr (Or.inr rfl), by simp⟩
    rw [← eq_rootMultiplicity_map (algebraMap ℚ ℂ).injective,
      ← eq_rootMultiplicity_map (algebraMap ℚ ℂ).injective]
    exact hT q hq
  · rw [rootMultiplicity_eq_zero hz]
    exact Nat.zero_le _

end OMA.R_mse_5049175_R1_H2_R1_H2_R2
