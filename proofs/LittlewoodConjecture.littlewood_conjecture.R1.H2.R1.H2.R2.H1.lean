import OMAReductions.R_LittlewoodConjecture_littlewood_conjecture_R1_H2_R1_H2_R2
import Mathlib

-- Step LittlewoodConjecture.littlewood_conjecture.R1.H2.R1.H2.R2.H1: hypothesis H1 of reduction LittlewoodConjecture.littlewood_conjecture.R1.H2.R1.H2.R2
-- Proof: pigeonhole on the X*Y grid cells of (fract(n*alpha), fract(n*beta)), n = 0..X*Y.

theorem OMA.solution : OMA.R_LittlewoodConjecture_littlewood_conjecture_R1_H2_R1_H2_R2.H1 := by
  unfold OMA.R_LittlewoodConjecture_littlewood_conjecture_R1_H2_R1_H2_R2.H1
  intro α β X Y hX hY
  have key : ∀ (Z : ℕ) (a b : ℝ), 0 < Z → 0 ≤ a → 0 ≤ b →
      ⌊a * Z⌋₊ = ⌊b * Z⌋₊ → (Z : ℝ) * |a - b| ≤ 1 := by
    intro Z a b hZ ha hb h
    have hZ' : (0 : ℝ) < Z := by exact_mod_cast hZ
    have h1 := Nat.floor_le (mul_nonneg ha hZ'.le)
    have h2 := Nat.lt_floor_add_one (a * Z)
    have h3 := Nat.floor_le (mul_nonneg hb hZ'.le)
    have h4 := Nat.lt_floor_add_one (b * Z)
    rw [h] at h1 h2
    rw [← abs_of_pos hZ', ← abs_mul, abs_le]
    constructor <;> nlinarith
  have bnd : ∀ (Z : ℕ) (x : ℝ), 0 < Z → ⌊Int.fract x * Z⌋₊ < Z := by
    intro Z x hZ
    have hZ' : (0 : ℝ) < Z := by exact_mod_cast hZ
    rw [Nat.floor_lt (mul_nonneg (Int.fract_nonneg x) hZ'.le)]
    nlinarith [Int.fract_lt_one x]
  let f : ℕ → ℕ × ℕ := fun n =>
    (⌊Int.fract (n * α) * X⌋₊, ⌊Int.fract (n * β) * Y⌋₊)
  have hmaps : ∀ n ∈ Finset.range (X * Y + 1), f n ∈ Finset.range X ×ˢ Finset.range Y := by
    intro n _
    simp only [Finset.mem_product, Finset.mem_range, f]
    exact ⟨bnd X _ hX, bnd Y _ hY⟩
  have hcard : (Finset.range X ×ˢ Finset.range Y).card < (Finset.range (X * Y + 1)).card := by
    simp
  obtain ⟨n1, hn1, n2, hn2, hne, heq⟩ :=
    Finset.exists_ne_map_eq_of_card_lt_of_maps_to hcard hmaps
  have main : ∀ m1 m2 : ℕ, m1 ∈ Finset.range (X * Y + 1) → m2 ∈ Finset.range (X * Y + 1) →
      m1 < m2 → f m1 = f m2 →
      ∃ n : ℕ, 0 < n ∧ n ≤ X * Y ∧ ∃ u v : ℤ,
        (X : ℝ) * |n * α - u| ≤ 1 ∧ (Y : ℝ) * |n * β - v| ≤ 1 := by
    intro m1 m2 hm1 hm2 hlt hf
    simp only [Finset.mem_range] at hm1 hm2
    simp only [f, Prod.mk.injEq] at hf
    refine ⟨m2 - m1, by omega, by omega, ⌊(m2 : ℝ) * α⌋ - ⌊(m1 : ℝ) * α⌋,
      ⌊(m2 : ℝ) * β⌋ - ⌊(m1 : ℝ) * β⌋, ?_, ?_⟩
    · have e : ((m2 - m1 : ℕ) : ℝ) * α - ((⌊(m2 : ℝ) * α⌋ - ⌊(m1 : ℝ) * α⌋ : ℤ) : ℝ)
          = Int.fract ((m2 : ℝ) * α) - Int.fract ((m1 : ℝ) * α) := by
        rw [Nat.cast_sub hlt.le]; push_cast; unfold Int.fract; ring
      rw [e]
      exact key X _ _ hX (Int.fract_nonneg _) (Int.fract_nonneg _) hf.1.symm
    · have e : ((m2 - m1 : ℕ) : ℝ) * β - ((⌊(m2 : ℝ) * β⌋ - ⌊(m1 : ℝ) * β⌋ : ℤ) : ℝ)
          = Int.fract ((m2 : ℝ) * β) - Int.fract ((m1 : ℝ) * β) := by
        rw [Nat.cast_sub hlt.le]; push_cast; unfold Int.fract; ring
      rw [e]
      exact key Y _ _ hY (Int.fract_nonneg _) (Int.fract_nonneg _) hf.2.symm
  rcases lt_or_gt_of_ne hne with h | h
  · exact main n1 n2 hn1 hn2 h heq
  · exact main n2 n1 hn2 hn1 h heq.symm
