import OMAStatements.S_mo_91135

open OMA.S_mo_91135 HahnSeries

private theorem single_mono (k : ℤ) {r s : ℝ} (h : r ≤ s) :
    (toLex (HahnSeries.single k r) : Lex (HahnSeries ℤ ℝ)) ≤
      toLex (HahnSeries.single k s) := by
  rcases h.eq_or_lt with h | h
  · rw [h]
  · exact (HahnSeries.lt_iff _ _).2 ⟨k, fun j hj => by
      simp [HahnSeries.coeff_single_of_ne hj.ne], by simpa using h⟩ |>.le

theorem OMA.solution : type_of% @OMA.S_mo_91135.main := by
  intro H
  let a : ℕ → Lex (HahnSeries ℤ ℝ) :=
    fun n => toLex (HahnSeries.single 0 (n : ℝ))
  let b : ℕ → Lex (HahnSeries ℤ ℝ) :=
    fun n => toLex (HahnSeries.single (-1) (1 / ((n : ℝ) + 1)))
  have ha : Monotone a := by
    intro m n h
    exact single_mono 0 (by exact_mod_cast h)
  have hb : Antitone b := by
    intro m n h
    apply single_mono (-1)
    apply one_div_le_one_div_of_le (by positivity)
    have hh : (m : ℝ) ≤ (n : ℝ) := by exact_mod_cast h
    linarith
  have hab : ∀ n, a n ≤ b n := by
    intro n
    apply le_of_lt
    refine (HahnSeries.lt_iff _ _).2 ⟨-1, ?_, ?_⟩
    · intro j hj
      have hj0 : j ≠ 0 := by omega
      simp [a, b, HahnSeries.coeff_single_of_ne hj.ne, HahnSeries.coeff_single_of_ne hj0]
    · simp [a, b, HahnSeries.coeff_single]
      positivity
  obtain ⟨y, hy⟩ := H a b ha hb hab
  have h01 : a 0 < a 1 := by
    refine (HahnSeries.lt_iff _ _).2 ⟨0, ?_, ?_⟩
    · intro j hj
      have hj0 : j ≠ 0 := by omega
      simp [a, HahnSeries.coeff_single, hj0]
    · simp [a]
  obtain ⟨i, hi, hip⟩ := (HahnSeries.lt_iff _ _).1 (h01.trans_le (hy 1).1)
  have hz : ∀ j : ℤ, j < i → (ofLex y).coeff j = 0 := by
    intro j hj
    simpa [a, HahnSeries.coeff_single] using (hi j hj).symm
  have hp : 0 < (ofLex y).coeff i := by
    simpa [a, HahnSeries.coeff_single] using hip
  by_cases hneg : i < 0
  · obtain ⟨n, hn⟩ := exists_nat_one_div_lt hp
    have hlt : b n < y := by
      refine (HahnSeries.lt_iff _ _).2 ⟨i, ?_, ?_⟩
      · intro j hj
        have hj' : j ≠ -1 := by omega
        simp [b, HahnSeries.coeff_single_of_ne hj', hz j hj]
      · by_cases he : i = -1
        · simpa [b, HahnSeries.coeff_single, he] using hn
        · simpa [b, HahnSeries.coeff_single_of_ne he] using hp
    exact (not_lt_of_ge (hy n).2) hlt
  · obtain ⟨n, hn⟩ := exists_nat_gt ((ofLex y).coeff 0)
    have hlt : y < a n := by
      refine (HahnSeries.lt_iff _ _).2 ⟨0, ?_, ?_⟩
      · intro j hj
        have hj' : j < i := by omega
        simp [a, HahnSeries.coeff_single_of_ne hj.ne, hz j hj']
      · simpa [a] using hn
    exact (not_lt_of_ge (hy n).1) hlt
