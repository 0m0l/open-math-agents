import OMAReductions.R_mo_334975_R1

/- Credit: @bigdegenenergy -/

open Filter
open OMA.S_mo_334975 (curvesUpTo)

private theorem intervalCardBound (l u : ℤ) (h : l ≤ u + 1) :
    ((Finset.Icc l u).card : ℝ) = (u : ℝ) + 1 - (l : ℝ) := by
  exact_mod_cast Int.card_Icc_of_le l u h

theorem OMA.solution : OMA.R_mo_334975_R1.H1 := by
  classical
  intro ε hε
  let t : ℝ := max 1 (6 / ε)
  have ht : 1 ≤ t := le_max_left _ _
  have htε : 6 / ε ≤ t := le_max_right _ _
  refine Filter.eventually_atTop.2 ⟨t ^ 6, ?_⟩
  intro X hX
  have hX0 : 0 ≤ X := (pow_nonneg (by linarith : 0 ≤ t) _).trans hX
  let y : ℝ := X ^ (1 / 6 : ℝ)
  have hy0 : 0 ≤ y := Real.rpow_nonneg hX0 _
  have hy6 : y ^ 6 = X := by
    calc
      y ^ 6 = X ^ ((1 / 6 : ℝ) * (6 : ℕ)) :=
        (Real.rpow_mul_natCast hX0 _ _).symm
      _ = X := by norm_num
  have hty : t ≤ y :=
    (pow_le_pow_iff_left₀ (by linarith : 0 ≤ t) hy0 (by decide : (6 : ℕ) ≠ 0)).1
      (hy6.symm ▸ hX)
  have hy : 1 ≤ y := ht.trans hty
  let a : ℤ := ⌊y ^ 2⌋
  let b : ℤ := ⌊y ^ 3⌋
  have ha0 : 0 ≤ a := Int.le_floor.mpr (by simp [sq_nonneg])
  have hb0 : 0 ≤ b := Int.le_floor.mpr (by simpa using pow_nonneg hy0 3)
  let box : Finset (ℤ × ℤ) := (Finset.Icc 0 a) ×ˢ (Finset.Icc (-b) b)
  have hsub : curvesUpTo X ∩ {p : ℤ × ℤ | 0 ≤ p.1} ⊆ (box : Set (ℤ × ℤ)) := by
    rintro ⟨A, B⟩ h
    obtain ⟨⟨_, _, hd⟩, hA⟩ := h
    change 0 ≤ A at hA
    change ((16 * |4 * A ^ 3 + 27 * B ^ 2| : ℤ) : ℝ) ≤ X at hd
    have hd0 : 0 ≤ 4 * A ^ 3 + 27 * B ^ 2 := by positivity
    rw [abs_of_nonneg hd0] at hd
    push_cast at hd
    have hAr : 0 ≤ (A : ℝ) := by exact_mod_cast hA
    have hAp : 0 ≤ (A : ℝ) ^ 3 := pow_nonneg hAr _
    have hBp := sq_nonneg (B : ℝ)
    have hAc : (A : ℝ) ^ 3 ≤ X := by linarith
    have hBc : |(B : ℝ)| ^ 2 ≤ X := by rw [sq_abs]; linarith
    have hAy : (A : ℝ) ≤ y ^ 2 := by
      apply (pow_le_pow_iff_left₀ hAr (pow_nonneg hy0 2) (by decide : (3 : ℕ) ≠ 0)).1
      rw [← pow_mul, show 2 * 3 = 6 by decide, hy6]
      exact hAc
    have hBy : |(B : ℝ)| ≤ y ^ 3 := by
      apply (pow_le_pow_iff_left₀ (abs_nonneg _) (pow_nonneg hy0 3) (by decide : (2 : ℕ) ≠ 0)).1
      rw [← pow_mul, show 3 * 2 = 6 by decide, hy6]
      exact hBc
    have hB : |B| ≤ b := Int.le_floor.mpr (by simpa only [Int.cast_abs] using hBy)
    exact Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr ⟨hA, Int.le_floor.mpr hAy⟩,
      Finset.mem_Icc.mpr (abs_le.mp hB)⟩
  have hcard : (box.card : ℝ) ≤ ε * X := by
    have ha : (a : ℝ) ≤ y ^ 2 := Int.floor_le _
    have hb : (b : ℝ) ≤ y ^ 3 := Int.floor_le _
    have hy2 : 1 ≤ y ^ 2 := one_le_pow₀ hy
    have hy3 : 1 ≤ y ^ 3 := one_le_pow₀ hy
    have hyε : 6 ≤ ε * y := by
      have hh := (div_le_iff₀ hε).1 (htε.trans hty)
      linarith
    calc
      (box.card : ℝ) = ((a : ℝ) + 1) * ((b : ℝ) + 1 - (-(b : ℝ))) := by
        dsimp [box]
        rw [Finset.card_product, Nat.cast_mul, intervalCardBound, intervalCardBound]
        · simp
        · omega
        · omega
      _ ≤ (2 * y ^ 2) * (3 * y ^ 3) := by
        apply mul_le_mul
        · linarith
        · linarith
        · have : 0 ≤ (b : ℝ) := by exact_mod_cast hb0
          linarith
        · positivity
      _ = 6 * y ^ 5 := by ring
      _ ≤ ε * X := by
        calc
          6 * y ^ 5 ≤ (ε * y) * y ^ 5 := mul_le_mul_of_nonneg_right hyε (pow_nonneg hy0 _)
          _ = ε * X := by rw [← hy6]; ring
  refine (Set.encard_le_encard hsub).trans ?_
  rw [Set.encard_coe_eq_coe_finsetCard]
  exact_mod_cast Nat.le_floor hcard
