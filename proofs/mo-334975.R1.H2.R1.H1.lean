import OMAReductions.R_mo_334975_R1_H2_R1
import Mathlib

open Filter
open OMA.S_mo_334975 (curvesUpTo)

theorem OMA.solution : OMA.R_mo_334975_R1_H2_R1.H1 := by
  intro ε hε
  filter_upwards [eventually_ge_atTop (max 1 (1 / (64 * ε ^ 3) + 1))] with X hX
  have hX1 : 1 ≤ X := le_trans (le_max_left _ _) hX
  have hX_eps : 1 / (64 * ε ^ 3) + 1 ≤ X := le_trans (le_max_right _ _) hX
  set k : ℕ := ⌊ε * X⌋₊
  have hk_gt : ε * X < (k : ℝ) + 1 := Nat.lt_floor_add_one (ε * X)
  have hpow_gt : X < 64 * ((k : ℝ) + 1) ^ 3 := by
    have h64pos : (0 : ℝ) < 64 * ε ^ 3 := by positivity
    have hX2 : 1 / (64 * ε ^ 3) < X ^ 2 := by
      have hlt : 1 / (64 * ε ^ 3) < X := by linarith
      calc 1 / (64 * ε ^ 3) < X := hlt
        _ = X * 1 := by ring
        _ ≤ X * X := mul_le_mul_of_nonneg_left hX1 (by linarith)
        _ = X ^ 2 := by ring
    have hmul : 1 < 64 * ε ^ 3 * X ^ 2 := by
      calc (1 : ℝ) = 64 * ε ^ 3 * (1 / (64 * ε ^ 3)) := by field_simp
        _ < 64 * ε ^ 3 * X ^ 2 := mul_lt_mul_of_pos_left hX2 h64pos
    have hpow1 : X < 64 * (ε * X) ^ 3 := by
      calc X = X * 1 := by ring
        _ < X * (64 * ε ^ 3 * X ^ 2) := mul_lt_mul_of_pos_left hmul (by linarith)
        _ = 64 * (ε * X) ^ 3 := by ring
    have hpow2 : 64 * (ε * X) ^ 3 < 64 * ((k : ℝ) + 1) ^ 3 := by
      have hnn : 0 ≤ ε * X := mul_nonneg hε.le (by linarith)
      have hlt3 := pow_lt_pow_left₀ hk_gt hnn (by decide : 3 ≠ 0)
      linarith
    exact lt_trans hpow1 hpow2
  let S : Finset (ℤ × ℤ) := (Finset.Icc 1 k).image (fun n : ℕ => (-(n : ℤ), (0 : ℤ)))
  have hsub : curvesUpTo X ∩ {p : ℤ × ℤ | p.1 < 0 ∧ p.2 = 0} ⊆ (S : Set (ℤ × ℤ)) := by
    rintro ⟨A, B⟩ ⟨⟨_, _, hbd⟩, hA_neg, hB0⟩
    dsimp only at hA_neg hB0 hbd
    subst hB0
    set n : ℕ := (-A).toNat
    have hn_eq : -(n : ℤ) = A := by
      have hA_nonneg : 0 ≤ -A := by omega
      simp only [n]
      rw [Int.toNat_of_nonneg hA_nonneg]
      omega
    have hn1 : 1 ≤ n := by omega
    have hA_neg' : A = -(n : ℤ) := hn_eq.symm
    have hbd_real : 64 * (n : ℝ) ^ 3 ≤ X := by
      have h4 : 4 * A ^ 3 + 27 * (0 : ℤ) ^ 2 = -(4 * (n : ℤ) ^ 3) := by
        rw [hA_neg']; ring
      have hnonneg : (0 : ℤ) ≤ 4 * (n : ℤ) ^ 3 := by positivity
      have habs : |4 * A ^ 3 + 27 * (0 : ℤ) ^ 2| = 4 * (n : ℤ) ^ 3 := by
        rw [h4, abs_neg, abs_of_nonneg hnonneg]
      rw [habs] at hbd
      have hcast : ((16 * (4 * (n : ℤ) ^ 3) : ℤ) : ℝ) = 64 * (n : ℝ) ^ 3 := by push_cast; ring
      linarith
    have hlt_pow : (n : ℝ) ^ 3 < ((k : ℝ) + 1) ^ 3 := by linarith
    have hn_le_k : n ≤ k := by
      by_contra hgt
      have hkn : k + 1 ≤ n := by omega
      have hkn_r : (k : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast hkn
      have hle_pow := pow_le_pow_left₀ (by positivity : (0 : ℝ) ≤ (k : ℝ) + 1) hkn_r 3
      linarith
    exact Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨n, Finset.mem_Icc.mpr ⟨hn1, hn_le_k⟩, Prod.ext hn_eq rfl⟩)
  calc (curvesUpTo X ∩ {p : ℤ × ℤ | p.1 < 0 ∧ p.2 = 0}).encard
      ≤ (S : Set (ℤ × ℤ)).encard := Set.encard_le_encard hsub
    _ = (S.card : ℕ∞) := Set.encard_coe_eq_coe_finsetCard S
    _ ≤ ((Finset.Icc 1 k).card : ℕ∞) := by exact_mod_cast Finset.card_image_le
    _ = (k : ℕ∞) := by simp
