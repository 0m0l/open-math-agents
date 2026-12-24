import OMAStatements.S_mo_106117

open Filter Finset OMA.S_mo_106117

open Classical in
private noncomputable def f (k : ℕ) : ℝ :=
  if ∃ m : ℕ, k = 2 ^ m then 1 / 2 else min (1 / 2) (2 / ((k : ℝ) + 1))

private lemma f_le (k : ℕ) : f k ≤ 1 / 2 := by
  unfold f; split_ifs
  exacts [le_rfl, min_le_left _ _]

private lemma f_lower {k : ℕ} (hk : 4 ≤ k) : (3 / 2 : ℝ) / k ≤ f k := by
  have hr : (4 : ℝ) ≤ k := by exact_mod_cast hk
  have h : (3 / 2 : ℝ) / k ≤ 1 / 2 := (div_le_iff₀ (by positivity)).2 (by linarith)
  unfold f; split_ifs
  · exact h
  exact le_min h ((div_le_div_iff₀ (by positivity) (by positivity)).2 (by linarith))

private lemma gap {m k : ℕ} (h₁ : 2 ^ m < k) (h₂ : k < 2 ^ m * 2) :
    ¬ ∃ a : ℕ, k = 2 ^ a := by
  rintro ⟨a, rfl⟩
  by_cases h : a ≤ m
  · exact (not_le_of_gt h₁) (Nat.pow_le_pow_right (by decide) h)
  · apply (not_le_of_gt h₂)
    rw [← pow_succ]
    exact Nat.pow_le_pow_right (by decide) (by omega)

private lemma telescope {j t : ℕ} (h₀ : 4 ≤ j) (hj : ∃ m : ℕ, j = 2 ^ m) (ht : t < j) :
    (∏ k ∈ Icc j (j + t), (1 - f k)) =
      (j : ℝ) * (j + 1) / (2 * ((j : ℝ) + t) * ((j : ℝ) + t + 1)) := by
  have hjr : (4 : ℝ) ≤ j := by exact_mod_cast h₀
  induction t with
  | zero => simp [f, hj]; field_simp <;> ring
  | succ t ih =>
    rw [Nat.add_succ, prod_Icc_succ_top (by omega), ih (by omega)]
    have hn : ¬ ∃ a : ℕ, j + t + 1 = 2 ^ a := by
      obtain ⟨m, hm⟩ := hj
      exact gap (by omega : 2 ^ m < j + t + 1) (by omega : j + t + 1 < 2 ^ m * 2)
    have hmin : (2 : ℝ) / (↑(j + t + 1 : ℕ) + 1) ≤ 1 / 2 := by
      push_cast
      exact (div_le_iff₀ (by positivity)).2 (by linarith)
    rw [f, if_neg hn, min_eq_right hmin]
    push_cast
    field_simp <;> ring

private lemma term_lower {j t : ℕ} (h₀ : 4 ≤ j) (hj : ∃ m : ℕ, j = 2 ^ m) (ht : t < j) :
    1 / 8 ≤ dehanTerm f j t := by
  have hr : (4 : ℝ) ≤ j := by exact_mod_cast h₀
  have htr : (t : ℝ) ≤ j := by exact_mod_cast ht.le
  let A := (j : ℝ) * (j + 1) / (2 * ((j : ℝ) + t) * ((j : ℝ) + t + 1))
  have hD : 0 < 2 * ((j : ℝ) + t) * ((j : ℝ) + t + 1) := by positivity
  have hA : 1 / 8 ≤ A := by
    apply (le_div_iff₀ hD).2
    have hm : ((j : ℝ) + t) * ((j : ℝ) + t + 1) ≤ (2 * (j : ℝ)) * (2 * (j + 1)) := by
      gcongr <;> linarith
    linarith
  have hB : A ≤ 1 / 2 := by
    apply (div_le_iff₀ hD).2
    have hm : (j : ℝ) * (j + 1) ≤ ((j : ℝ) + t) * ((j : ℝ) + t + 1) := by
      gcongr <;> linarith
    linarith
  unfold dehanTerm
  rw [telescope h₀ hj ht]
  change 1 / 8 ≤ A / (1 - A) ^ 2
  rw [le_div_iff₀ (pow_pos (by linarith : 0 < 1 - A) 2)]
  nlinarith [mul_nonneg (show 0 ≤ A by linarith) (show 0 ≤ 2 - A by linarith)]

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_106117.main) := by
  intro h
  obtain ⟨_, C, -, -, H⟩ := h f (3/2) (1/2) (by norm_num) (by norm_num)
    (eventually_atTop.mpr ⟨4, fun j h => ⟨f_lower h, f_le j⟩⟩)
  obtain ⟨N, hN⟩ := eventually_atTop.mp H
  obtain ⟨M, hM⟩ := exists_nat_gt (32 * C)
  let j : ℕ := 2 ^ (N + M + 4)
  have hj : ∃ m : ℕ, j = 2 ^ m := ⟨_, rfl⟩
  have hk : N + M + 4 ≤ j := Nat.lt_two_pow_self.le
  obtain ⟨π, hs, -, hu⟩ := hN j (by omega)
  rw [f, if_pos hj] at hu
  have hπ := sum_le_hasSum (range j) (fun t _ => div_nonneg
    (prod_nonneg fun k _ => by linarith [f_le k]) (sq_nonneg _)) hs
  have hl : (j : ℝ) / 8 ≤ ∑ t ∈ range j, dehanTerm f j t := by
    simpa [div_eq_mul_inv] using
      (sum_le_sum fun t ht => term_lower (by omega) hj (mem_range.mp ht) :
        (∑ _t ∈ range j, (1 / 8 : ℝ)) ≤ _)
  have hMj : (M : ℝ) ≤ j := by exact_mod_cast (show M ≤ j by omega)
  norm_num at hu
  linarith [hl.trans hπ]
