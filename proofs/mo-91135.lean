import OMAStatements.S_mo_91135
import Mathlib

open HahnSeries

private lemma coeff_le_of_le {x y : Lex (HahnSeries ℤ ℝ)} (i : ℤ)
    (h : ∀ j < i, (ofLex x).coeff j = (ofLex y).coeff j) (hxy : x ≤ y) :
    (ofLex x).coeff i ≤ (ofLex y).coeff i := by
  by_contra hlt
  have : y < x := (HahnSeries.lt_iff y x).2 ⟨i, fun j hj => (h j hj).symm, lt_of_not_ge hlt⟩
  exact absurd hxy (not_le.2 this)

private noncomputable def A (n : ℕ) : Lex (HahnSeries ℤ ℝ) := toLex (single (0 : ℤ) (n : ℝ))

private noncomputable def B (n : ℕ) : Lex (HahnSeries ℤ ℝ) :=
  toLex (single (-1 : ℤ) (1 / ((n : ℝ) + 1)))

private lemma cA (n : ℕ) (j : ℤ) : (ofLex (A n)).coeff j = if j = 0 then (n : ℝ) else 0 := by
  simp [A, coeff_single]

private lemma cB (n : ℕ) (j : ℤ) :
    (ofLex (B n)).coeff j = if j = -1 then 1 / ((n : ℝ) + 1) else 0 := by
  simp [B, coeff_single]

theorem OMA.solution : type_of% @OMA.S_mo_91135.main := by
  intro H
  have hA : Monotone A := by
    intro m n hmn
    rcases hmn.lt_or_eq with h | h
    · refine le_of_lt ((HahnSeries.lt_iff _ _).2 ⟨0, fun j hj => ?_, ?_⟩)
      · simp [cA, hj.ne]
      · simp [cA]; exact_mod_cast h
    · rw [h]
  have hB : Antitone B := by
    intro m n hmn
    rcases hmn.lt_or_eq with h | h
    · refine le_of_lt ((HahnSeries.lt_iff _ _).2 ⟨-1, fun j hj => ?_, ?_⟩)
      · simp [cB, hj.ne]
      · simp only [cB, if_pos rfl]
        have : (m : ℝ) < n := by exact_mod_cast h
        apply one_div_lt_one_div_of_lt <;> linarith [(m.cast_nonneg : (0 : ℝ) ≤ m)]
    · rw [h]
  have hAB : ∀ n, A n ≤ B n := by
    intro n
    refine le_of_lt ((HahnSeries.lt_iff _ _).2 ⟨-1, fun j hj => ?_, ?_⟩)
    · simp [cA, cB, hj.ne, (hj.trans (by norm_num : (-1 : ℤ) < 0)).ne]
    · rw [cA, cB, if_neg (by norm_num), if_pos rfl]
      exact Nat.one_div_pos_of_nat
  obtain ⟨y, hy⟩ := H A B hA hB hAB
  -- y is nonzero, since 0 < A 1 ≤ y
  have hy0 : ofLex y ≠ 0 := by
    intro h0
    have h1 := coeff_le_of_le (x := A 1) (y := y) 0 (fun j hj => by
      simp [cA, hj.ne, h0]) (hy 1).1
    norm_num [cA, h0] at h1
  -- coefficients of y below -1 vanish
  have hlow : ∀ j < (-1 : ℤ), (ofLex y).coeff j = 0 := by
    by_contra hc
    push_neg at hc
    obtain ⟨j0, hj0, hne⟩ := hc
    set m := (ofLex y).order with hm
    have hmle : m ≤ j0 := HahnSeries.order_le_of_coeff_ne_zero hne
    have hm1 : m < -1 := lt_of_le_of_lt hmle hj0
    have hcm : (ofLex y).coeff m ≠ 0 := fun h => hy0 (HahnSeries.coeff_order_eq_zero.mp h)
    have hbelow : ∀ j < m, (ofLex y).coeff j = 0 := fun j hj =>
      HahnSeries.coeff_eq_zero_of_lt_order hj
    rcases lt_or_gt_of_ne hcm with hneg | hpos
    · have h := coeff_le_of_le (x := A 0) (y := y) m (fun j hj => by
        rw [hbelow j hj, cA, if_neg (by omega)]) (hy 0).1
      rw [cA, if_neg (by omega)] at h
      linarith
    · have h := coeff_le_of_le (x := y) (y := B 0) m (fun j hj => by
        rw [hbelow j hj, cB, if_neg (by omega)]) (hy 0).2
      rw [cB, if_neg (by omega)] at h
      linarith
  -- the coefficient at -1 is at most 1/(n+1) for every n, hence ≤ 0
  have hc_le : ∀ n : ℕ, (ofLex y).coeff (-1) ≤ 1 / ((n : ℝ) + 1) := by
    intro n
    have h := coeff_le_of_le (x := y) (y := B n) (-1) (fun j hj => by
      rw [hlow j hj, cB, if_neg hj.ne]) (hy n).2
    simpa [cB] using h
  -- and at least 0
  have hc_ge : 0 ≤ (ofLex y).coeff (-1) := by
    have h := coeff_le_of_le (x := A 0) (y := y) (-1) (fun j hj => by
      rw [hlow j hj, cA, if_neg (by omega)]) (hy 0).1
    simpa [cA] using h
  have hc0 : (ofLex y).coeff (-1) = 0 := by
    by_contra hne
    have hpos : 0 < (ofLex y).coeff (-1) := lt_of_le_of_ne hc_ge (Ne.symm hne)
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt hpos
    linarith [hc_le n]
  -- then y ≥ A n forces the constant coefficient to be at least n for every n
  have hd : ∀ n : ℕ, (n : ℝ) ≤ (ofLex y).coeff 0 := by
    intro n
    have h := coeff_le_of_le (x := A n) (y := y) 0 (fun j hj => by
      rcases lt_or_eq_of_le (Int.le_sub_one_of_lt hj) with h' | h'
      · rw [hlow j (by omega), cA, if_neg hj.ne]
      · subst h'; rw [cA, if_neg (by norm_num)]; simpa using hc0.symm) (hy n).1
    simpa [cA] using h
  obtain ⟨n, hn⟩ := exists_nat_gt ((ofLex y).coeff 0)
  linarith [hd n]
