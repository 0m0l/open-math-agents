import OMAReductions.R_oeis_a000330_R1
import Mathlib

-- Reduction oeis-a000330.R1.H2.R1 of step oeis-a000330.R1.H2
-- Credit: @EN1AK

/-!
# Large moduli suffice for the height bound

For a proposed bound `B`, a soluble congruence at a modulus `m ≤ B` needs
no further hypothesis.  Reduce all three representatives modulo `6 * m`.
They then lie between `0` and `6 * B - 1`.  Division by `6` in the pyramidal
polynomial is harmless: its numerator is always divisible by `6`, and
congruence of the inputs modulo `6 * m` therefore gives congruence of the
values modulo `m`.  The remaining large-modulus assertion is split into
nonnegative and negative targets.
-/

namespace OMA.R_oeis_a000330_R1_H2_R1

open OMA.S_oeis_a000330 Finset

def H1 : Prop := ∀ (r : ℕ), 3 ≤ r → ∀ z : ℤ, 0 ≤ z → ∃ B : ℕ,
  ∀ m : ℕ, B < m → 0 < m →
    (∃ a b c : ℤ, z ≡ generalizedPolygonalPyramidal r a + generalizedPolygonalPyramidal r b +
      generalizedPolygonalPyramidal r c [ZMOD (m : ℤ)]) →
    ∃ a b c : ℤ, a ∈ Icc (-(B : ℤ)) B ∧ b ∈ Icc (-(B : ℤ)) B ∧
      c ∈ Icc (-(B : ℤ)) B ∧
      z ≡ generalizedPolygonalPyramidal r a + generalizedPolygonalPyramidal r b +
        generalizedPolygonalPyramidal r c [ZMOD (m : ℤ)]

def H2 : Prop := ∀ (r : ℕ), 3 ≤ r → ∀ z : ℤ, z < 0 → ∃ B : ℕ,
  ∀ m : ℕ, B < m → 0 < m →
    (∃ a b c : ℤ, z ≡ generalizedPolygonalPyramidal r a + generalizedPolygonalPyramidal r b +
      generalizedPolygonalPyramidal r c [ZMOD (m : ℤ)]) →
    ∃ a b c : ℤ, a ∈ Icc (-(B : ℤ)) B ∧ b ∈ Icc (-(B : ℤ)) B ∧
      c ∈ Icc (-(B : ℤ)) B ∧
      z ≡ generalizedPolygonalPyramidal r a + generalizedPolygonalPyramidal r b +
        generalizedPolygonalPyramidal r c [ZMOD (m : ℤ)]

lemma six_dvd (r : ℕ) (a : ℤ) :
    (6 : ℤ) ∣ a * (a + 1) * (((r : ℤ) - 2) * a - ((r : ℤ) - 5)) := by
  let q := a / 6
  have ha := Int.emod_add_mul_ediv a 6
  have hlo := Int.emod_nonneg a (by norm_num : (6 : ℤ) ≠ 0)
  have hhi := Int.emod_lt_of_pos a (by norm_num : (0 : ℤ) < 6)
  have haq : a = 6 * q + a % 6 := by dsimp [q]; omega
  have hcases : a % 6 = 0 ∨ a % 6 = 1 ∨ a % 6 = 2 ∨ a % 6 = 3 ∨
      a % 6 = 4 ∨ a % 6 = 5 := by omega
  rcases hcases with h | h | h | h | h | h
  · rw [show a = 6 * q by omega]
    exact ⟨q * (6 * q + 1) * (((r : ℤ) - 2) * (6 * q) - ((r : ℤ) - 5)), by ring⟩
  · rw [show a = 6 * q + 1 by omega]
    exact ⟨(6 * q + 1) * (3 * q + 1) * (2 * ((r : ℤ) - 2) * q + 1), by ring⟩
  · rw [show a = 6 * q + 2 by omega]
    exact ⟨(3 * q + 1) * (2 * q + 1) * (((r : ℤ) - 2) * (6 * q + 2) - ((r : ℤ) - 5)), by ring⟩
  · rw [show a = 6 * q + 3 by omega]
    exact ⟨(2 * q + 1) * (3 * q + 2) * (((r : ℤ) - 2) * (6 * q + 3) - ((r : ℤ) - 5)), by ring⟩
  · rw [show a = 6 * q + 4 by omega]
    exact ⟨(3 * q + 2) * (6 * q + 5) * (2 * ((r : ℤ) - 2) * q + (r : ℤ) - 1), by ring⟩
  · rw [show a = 6 * q + 5 by omega]
    exact ⟨(6 * q + 5) * (q + 1) * (((r : ℤ) - 2) * (6 * q + 5) - ((r : ℤ) - 5)), by ring⟩

lemma pyramidal_modEq (r m : ℕ) (a : ℤ) (hm : 0 < m) :
    generalizedPolygonalPyramidal r a ≡
      generalizedPolygonalPyramidal r (a % (6 * (m : ℤ))) [ZMOD (m : ℤ)] := by
  have hm6 : (0 : ℤ) < 6 * (m : ℤ) := by positivity
  have harg : a ≡ a % (6 * (m : ℤ)) [ZMOD 6 * (m : ℤ)] := by
    show a % (6 * (m : ℤ)) = (a % (6 * (m : ℤ))) % (6 * (m : ℤ))
    rw [Int.emod_emod]
  have hraw : a * (a + 1) * (((r : ℤ) - 2) * a - ((r : ℤ) - 5)) ≡
      (a % (6 * (m : ℤ))) * ((a % (6 * (m : ℤ))) + 1) *
        (((r : ℤ) - 2) * (a % (6 * (m : ℤ))) - ((r : ℤ) - 5))
        [ZMOD 6 * (m : ℤ)] := by
    exact (harg.mul (harg.add (Int.ModEq.refl 1))).mul
      (((Int.ModEq.refl ((r : ℤ) - 2)).mul harg).sub (Int.ModEq.refl ((r : ℤ) - 5)))
  unfold generalizedPolygonalPyramidal
  apply Int.ModEq.mul_right_cancel' (by norm_num : (6 : ℤ) ≠ 0)
  rw [Int.ediv_mul_cancel (six_dvd r a), Int.ediv_mul_cancel (six_dvd r (a % (6 * (m : ℤ))))]
  simpa [mul_comm] using hraw

lemma residue_mem (a : ℤ) (m B : ℕ) (hm : 0 < m) (hmB : m ≤ B) :
    a % (6 * (m : ℤ)) ∈ Icc (-((6 * B : ℕ) : ℤ)) (6 * B : ℕ) := by
  have hm6 : (0 : ℤ) < 6 * (m : ℤ) := by positivity
  have hlo := Int.emod_nonneg a (ne_of_gt hm6)
  have hhi := Int.emod_lt_of_pos a hm6
  simp only [mem_Icc, Nat.cast_mul, Nat.cast_ofNat]
  constructor <;> omega

lemma large_to_all (r : ℕ) (z : ℤ) (B : ℕ)
    (h : ∀ m : ℕ, B < m → 0 < m →
      (∃ a b c : ℤ, z ≡ generalizedPolygonalPyramidal r a + generalizedPolygonalPyramidal r b +
        generalizedPolygonalPyramidal r c [ZMOD (m : ℤ)]) →
      ∃ a b c : ℤ, a ∈ Icc (-(B : ℤ)) B ∧ b ∈ Icc (-(B : ℤ)) B ∧
        c ∈ Icc (-(B : ℤ)) B ∧
        z ≡ generalizedPolygonalPyramidal r a + generalizedPolygonalPyramidal r b +
          generalizedPolygonalPyramidal r c [ZMOD (m : ℤ)]) :
    ∀ m : ℕ, 0 < m →
      (∃ a b c : ℤ, z ≡ generalizedPolygonalPyramidal r a + generalizedPolygonalPyramidal r b +
        generalizedPolygonalPyramidal r c [ZMOD (m : ℤ)]) →
      ∃ a b c : ℤ, a ∈ Icc (-((6 * B : ℕ) : ℤ)) (6 * B : ℕ) ∧
        b ∈ Icc (-((6 * B : ℕ) : ℤ)) (6 * B : ℕ) ∧
        c ∈ Icc (-((6 * B : ℕ) : ℤ)) (6 * B : ℕ) ∧
        z ≡ generalizedPolygonalPyramidal r a + generalizedPolygonalPyramidal r b +
          generalizedPolygonalPyramidal r c [ZMOD (m : ℤ)] := by
  intro m hm hsol
  by_cases hlarge : B < m
  · obtain ⟨a, b, c, ha, hb, hc, hcong⟩ := h m hlarge hm hsol
    refine ⟨a, b, c, ?_, ?_, ?_, hcong⟩ <;>
      simp only [mem_Icc, Nat.cast_mul, Nat.cast_ofNat] at * <;>
      constructor <;> omega
  · have hmB : m ≤ B := by omega
    obtain ⟨a, b, c, hcong⟩ := hsol
    refine ⟨a % (6 * (m : ℤ)), b % (6 * (m : ℤ)), c % (6 * (m : ℤ)),
      residue_mem a m B hm hmB, residue_mem b m B hm hmB, residue_mem c m B hm hmB, ?_⟩
    exact hcong.trans (((pyramidal_modEq r m a hm).add (pyramidal_modEq r m b hm)).add
      (pyramidal_modEq r m c hm))

theorem main : H1 → H2 → OMA.R_oeis_a000330_R1.H2 := by
  intro hnonnegative hnegative r hr z
  have hlarge : ∃ B : ℕ, ∀ m : ℕ, B < m → 0 < m →
      (∃ a b c : ℤ, z ≡ generalizedPolygonalPyramidal r a + generalizedPolygonalPyramidal r b +
        generalizedPolygonalPyramidal r c [ZMOD (m : ℤ)]) →
      ∃ a b c : ℤ, a ∈ Icc (-(B : ℤ)) B ∧ b ∈ Icc (-(B : ℤ)) B ∧
        c ∈ Icc (-(B : ℤ)) B ∧
        z ≡ generalizedPolygonalPyramidal r a + generalizedPolygonalPyramidal r b +
          generalizedPolygonalPyramidal r c [ZMOD (m : ℤ)] := by
    by_cases hz : 0 ≤ z
    · exact hnonnegative r hr z hz
    · exact hnegative r hr z (by omega)
  obtain ⟨B, hB⟩ := hlarge
  exact ⟨6 * B, large_to_all r z B hB⟩

end OMA.R_oeis_a000330_R1_H2_R1
