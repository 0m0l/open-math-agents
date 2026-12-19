import OMAStatements.S_mo_446718

private lemma greedyStep {a b k : ℕ} (ha : 0 < a) (hk : k * a < b) :
    ∃ n c : ℕ, k < n ∧ c < a ∧ n * a = b + c := by
  let n := (b - 1) / a + 1
  have hb : 0 < b := Nat.zero_le _ |>.trans_lt hk
  have hprev : ((b - 1) / a) * a ≤ b - 1 := Nat.div_mul_le_self _ _
  have hn : b - 1 < n * a := (Nat.div_lt_iff_lt_mul ha).mp (Nat.lt_succ_self _)
  have hbn : b ≤ n * a := by omega
  refine ⟨n, n * a - b, ?_, ?_, by omega⟩
  · by_contra! h
    exact (hbn.trans (Nat.mul_le_mul_right a h)).not_gt hk
  · have heq : n * a = ((b - 1) / a) * a + a := Nat.add_mul .. |>.trans (by rw [Nat.one_mul])
    omega

-- Below 1/k, the greedy remainder has a smaller numerator and is below 1/n.
private lemma greedyExpansion (a b k : ℕ) (hk : 0 < k) (h : k * a < b) :
    ∃ S : Finset ℕ, (∀ n ∈ S, k < n) ∧ (a : ℚ) / b = ∑ n ∈ S, 1 / (n : ℚ) := by
  induction a using Nat.strong_induction_on generalizing b k with
  | h a ih =>
    by_cases ha : a = 0
    · exact ⟨∅, by simp, by simp [ha]⟩
    obtain ⟨n, c, hkn, hca, heq⟩ := greedyStep (Nat.pos_of_ne_zero ha) h
    have hab : a < b := (Nat.le_mul_of_pos_left a hk).trans_lt h
    have hn : 0 < n := hk.trans hkn
    have hb : 0 < b := hab.pos
    obtain ⟨S, hS, hsum⟩ := ih c hca (b * n) n hn (by
      rw [Nat.mul_comm b n]
      exact Nat.mul_lt_mul_of_pos_left (hca.trans hab) hn)
    refine ⟨insert n S, ?_, ?_⟩
    · intro m hm
      rcases Finset.mem_insert.mp hm with rfl | hm
      · exact hkn
      · exact hkn.trans (hS m hm)
    · rw [Finset.sum_insert (fun hm => (hS n hm).false), ← hsum, Nat.cast_mul]
      have heq' : (n : ℚ) * a = b + c := by exact_mod_cast heq
      have hb' : (b : ℚ) ≠ 0 := by positivity
      have hn' : (n : ℚ) ≠ 0 := by positivity
      field_simp
      linarith

-- The harmonic numbers are unbounded by their logarithmic lower bound.
private lemma exists_harmonic_gt (r : ℚ) : ∃ n : ℕ, r < harmonic n := by
  obtain ⟨n, hn⟩ := exists_nat_gt (Real.exp (r : ℝ))
  have hlog : (r : ℝ) < Real.log ((n + 1 : ℕ) : ℝ) :=
    (Real.lt_log_iff_exp_lt (by positivity)).mpr (hn.trans (by exact_mod_cast Nat.lt_succ_self n))
  exact ⟨n, by exact_mod_cast hlog.trans_le (log_add_one_le_harmonic n)⟩

theorem OMA.solution : type_of% @OMA.S_mo_446718.main := by
  intro r hr
  let m := Nat.find (exists_harmonic_gt r)
  have hm : r < harmonic m := Nat.find_spec (exists_harmonic_gt r)
  have hmpos : 0 < m := by
    by_contra! h
    have hz : m = 0 := by omega
    rw [hz, harmonic_zero] at hm
    exact (hr.trans hm).false
  let k := m - 1
  have hkm : k + 1 = m := by omega
  have hk : harmonic k ≤ r := le_of_not_gt (Nat.find_min (exists_harmonic_gt r) (by omega))
  let d := r - harmonic k
  have hd : 0 ≤ d := sub_nonneg.mpr hk
  have hdlt : d < 1 / (m : ℚ) := by
    rw [← hkm, harmonic_succ, hkm, ← one_div] at hm
    exact sub_lt_iff_lt_add'.mpr hm
  have hdfrac : (d.num.toNat : ℚ) / (d.den : ℚ) = d := by
    have hnum : (d.num.toNat : ℤ) = d.num := Int.toNat_of_nonneg (Rat.num_nonneg.mpr hd)
    exact (congrArg (fun z : ℤ => (z : ℚ) / d.den) hnum).trans (Rat.num_div_den d)
  have hbound : m * d.num.toNat < d.den := by
    rw [← hdfrac] at hdlt
    have hden : 0 < (d.den : ℚ) := by exact_mod_cast d.pos
    have hmq : 0 < (m : ℚ) := by exact_mod_cast hmpos
    have hmul := (div_lt_div_iff₀ hden hmq).mp hdlt
    rw [one_mul, mul_comm] at hmul
    exact_mod_cast hmul
  obtain ⟨S, hS, hsum⟩ := greedyExpansion d.num.toNat d.den m hmpos hbound
  have hdisjoint : Disjoint (Finset.Icc 1 k) S := by
    refine Finset.disjoint_left.mpr fun n hn hns => ?_
    have hnk := (Finset.mem_Icc.mp hn).2
    have hmn := hS n hns
    omega
  refine ⟨Finset.Icc 1 k ∪ S, ?_, ?_⟩
  · intro n hn
    rcases Finset.mem_union.mp hn with hn | hn
    · exact (Finset.mem_Icc.mp hn).1
    · exact hmpos.trans (hS n hn)
  · rw [Finset.sum_union hdisjoint, ← hsum, hdfrac]
    simp only [one_div, ← harmonic_eq_sum_Icc, d, add_sub_cancel]
