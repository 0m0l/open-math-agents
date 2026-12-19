import OMAReductions.R_oeis_a263998_R1_H2_R1

-- Reduction oeis-a263998.R1.H2.R1.H1.R1 of step oeis-a263998.R1.H2.R1.H1
-- Credit: @EN1AK

namespace OMA.R_oeis_a263998_R1_H2_R1_H1_R1

/-- The class-number-one formula for all integer representations by `x² + 2y²`. -/
def H1 : Prop :=
  ∀ r : ℕ, 0 < r →
    (((Finset.Icc (-(r : ℤ)) (r : ℤ) ×ˢ Finset.Icc (-(r : ℤ)) (r : ℤ)).filter
      (fun xy ↦ xy.1 ^ 2 + 2 * xy.2 ^ 2 = (r : ℤ))).card : ℤ) =
        2 * ∑ d ∈ r.divisors, ZMod.χ₈' d

/-- The sign-orbit count, including the two coordinate-axis corrections. -/
def H2 : Prop :=
  ∀ n r : ℕ, r ≤ n → 0 < r →
    (((Finset.Icc (-(r : ℤ)) (r : ℤ) ×ˢ Finset.Icc (-(r : ℤ)) (r : ℤ)).filter
      (fun xy ↦ xy.1 ^ 2 + 2 * xy.2 ^ 2 = (r : ℤ))).card : ℤ) =
        4 * (((Finset.range (n.sqrt + 1) ×ˢ Finset.range (n.sqrt + 1)).filter
          (fun xy ↦ (xy.1 : ℤ) ^ 2 + 2 * (xy.2 : ℤ) ^ 2 = (r : ℤ))).card : ℤ) -
          2 * (if r.sqrt ^ 2 = r then 1 else 0) -
          2 * (if 2 * (r / 2).sqrt ^ 2 = r then 1 else 0)

lemma eq_zero_of_nat_sq_add_two_sq_eq_zero {x y : ℕ}
    (h : (x : ℤ) ^ 2 + 2 * (y : ℤ) ^ 2 = 0) : x = 0 ∧ y = 0 := by
  have hx : (x : ℤ) = 0 := by nlinarith [sq_nonneg (x : ℤ), sq_nonneg (y : ℤ)]
  have hy : (y : ℤ) = 0 := by nlinarith [sq_nonneg (x : ℤ), sq_nonneg (y : ℤ)]
  exact ⟨by exact_mod_cast hx, by exact_mod_cast hy⟩

theorem main : H1 → H2 → OMA.R_oeis_a263998_R1_H2_R1.H1 := by
  intro hreps hsign n z hzn
  by_cases hz : z < 0
  · rw [if_pos hz]
    have hempty : ((Finset.range (n.sqrt + 1) ×ˢ Finset.range (n.sqrt + 1)).filter
        (fun xy ↦ (xy.1 : ℤ) ^ 2 + 2 * (xy.2 : ℤ) ^ 2 = z)) = ∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro xy hxy
      have heq := (Finset.mem_filter.mp hxy).2
      nlinarith [sq_nonneg (xy.1 : ℤ), sq_nonneg (xy.2 : ℤ)]
    rw [hempty]
    simp
  · rw [if_neg hz]
    have hz0 : 0 ≤ z := le_of_not_gt hz
    let r := z.toNat
    have hr : (r : ℤ) = z := Int.toNat_of_nonneg hz0
    have hrn : r ≤ n := by
      rw [← hr] at hzn
      exact_mod_cast hzn
    dsimp only
    change (2 : ℤ) * (((Finset.range (n.sqrt + 1) ×ˢ Finset.range (n.sqrt + 1)).filter
      (fun xy ↦ (xy.1 : ℤ) ^ 2 + 2 * (xy.2 : ℤ) ^ 2 = z)).card : ℤ) = _
    rw [← hr]
    simp only [Int.toNat_natCast]
    by_cases hr0 : r = 0
    · rw [hr0]
      have hempty : ((Finset.range (n.sqrt + 1) ×ˢ Finset.range (n.sqrt + 1)).filter
          (fun xy ↦ (xy.1 : ℤ) ^ 2 + 2 * (xy.2 : ℤ) ^ 2 = (0 : ℕ))) = {(0, 0)} := by
        ext xy
        simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range,
          Finset.mem_singleton]
        constructor
        · intro hxy
          obtain ⟨hx, hy⟩ := eq_zero_of_nat_sq_add_two_sq_eq_zero hxy.2
          exact Prod.ext hx hy
        · intro hxy
          cases hxy
          simp
      rw [hempty]
      simp
    · have hrpos : 0 < r := Nat.pos_of_ne_zero hr0
      have h1 := hreps r hrpos
      have h2 := hsign n r hrn hrpos
      linarith

end OMA.R_oeis_a263998_R1_H2_R1_H1_R1
