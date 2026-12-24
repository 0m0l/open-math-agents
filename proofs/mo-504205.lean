import OMAStatements.S_mo_504205

open OMA.S_mo_504205

lemma alt (N : ℕ) : ∀ c : ℝ, 0 < c →
    0 ≤ ∑ i ∈ Finset.range N, (-1 : ℝ) ^ i / (c + i) ∧
    ∑ i ∈ Finset.range N, (-1 : ℝ) ^ i / (c + i) ≤ 1 / c ∧
    (0 < N → 0 < ∑ i ∈ Finset.range N, (-1 : ℝ) ^ i / (c + i)) := by
  induction N with
  | zero => intro c hc; simp [hc.le]
  | succ N ih =>
    intro c hc
    obtain ⟨h1, h2, _⟩ := ih (c + 1) (by linarith)
    have e : ∑ i ∈ Finset.range (N + 1), (-1 : ℝ) ^ i / (c + i) =
        1 / c - ∑ i ∈ Finset.range N, (-1 : ℝ) ^ i / ((c + 1) + i) := by
      rw [Finset.sum_range_succ']
      have : ∑ i ∈ Finset.range N, (-1 : ℝ) ^ (i + 1) / (c + ((i + 1 : ℕ) : ℝ)) =
          - ∑ i ∈ Finset.range N, (-1 : ℝ) ^ i / ((c + 1) + i) := by
        rw [← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun i _ => ?_
        push_cast
        rw [pow_succ, show c + (i + 1) = c + 1 + i by ring]
        ring
      rw [this]; simp; ring
    have hlt : 1 / (c + 1) < 1 / c := one_div_lt_one_div_of_lt hc (by linarith)
    rw [e]
    refine ⟨by linarith, by linarith [h1], fun _ => by linarith⟩


lemma reflect_alt (n : ℕ) (x : ℝ) :
    ∑ k ∈ Finset.range (n + 1), (-1 : ℝ) ^ k / (x - k) =
      (-1) ^ n * ∑ i ∈ Finset.range (n + 1), (-1 : ℝ) ^ i / ((x - n) + i) := by
  rw [← Finset.sum_range_reflect (fun k : ℕ => (-1 : ℝ) ^ k / (x - k)) (n + 1), Finset.mul_sum]
  refine Finset.sum_congr rfl fun i hi => ?_
  have hi' : i ≤ n := by simpa [Nat.lt_succ_iff] using hi
  have e1 : n + 1 - 1 - i = n - i := by omega
  rw [e1]
  have e2 : (-1 : ℝ) ^ (n - i) = (-1) ^ n * (-1) ^ i := by
    have : (-1 : ℝ) ^ n = (-1) ^ (n - i) * (-1) ^ i := by
      rw [← pow_add, Nat.sub_add_cancel hi']
    rw [this, mul_assoc, ← pow_add, ← two_mul, pow_mul]; simp
  rw [e2, Nat.cast_sub hi']
  have : x - (n - i : ℝ) = (x - n) + i := by ring
  rw [this]; ring

lemma D_ne (n : ℕ) (x : ℝ) (hx : ∀ k : ℕ, k ≤ n → x ≠ k) :
    ∑ k ∈ Finset.range (n + 1), (-1 : ℝ) ^ k / (x - k) ≠ 0 := by
  by_cases h0 : x < 0
  · have : ∑ k ∈ Finset.range (n + 1), (-1 : ℝ) ^ k / (x - k) =
        - ∑ k ∈ Finset.range (n + 1), (-1 : ℝ) ^ k / ((-x) + k) := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [show x - k = -((-x) + k) by ring, div_neg]
    rw [this]
    have := (alt (n + 1) (-x) (by linarith)).2.2 (by omega)
    linarith
  by_cases h1 : (n : ℝ) < x
  · rw [reflect_alt]
    have := (alt (n + 1) (x - n) (by linarith)).2.2 (by omega)
    exact mul_ne_zero (pow_ne_zero _ (by norm_num)) this.ne'
  push_neg at h0 h1
  set m := ⌊x⌋₊ with hm
  have hm1 : (m : ℝ) ≤ x := Nat.floor_le h0
  have hm2 : x < m + 1 := Nat.lt_floor_add_one x
  have hm3 : (m : ℝ) < x := lt_of_le_of_ne hm1 (fun h => hx m (by
    have : (m : ℝ) ≤ n := h ▸ h1
    exact_mod_cast this) h.symm)
  have hmn : m + 1 ≤ n := by
    have : x < n := lt_of_le_of_ne h1 (fun h => hx n le_rfl h)
    have : (m : ℝ) < n := by linarith
    have : m < n := by exact_mod_cast this
    omega
  rw [← Finset.sum_range_add_sum_Ico _ (show m + 1 ≤ n + 1 by omega), reflect_alt,
    Finset.sum_Ico_eq_sum_range]
  have hB := (alt (m + 1) (x - m) (by linarith)).2.2 (by omega)
  have hA := (alt (n + 1 - (m + 1)) ((m + 1) - x) (by linarith)).1
  have e : ∑ i ∈ Finset.range (n + 1 - (m + 1)), (-1 : ℝ) ^ (m + 1 + i) / (x - ((m + 1 + i : ℕ) : ℝ)) =
      (-1) ^ m * ∑ i ∈ Finset.range (n + 1 - (m + 1)), (-1 : ℝ) ^ i / (((m + 1) - x) + i) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    push_cast
    rw [show x - ((m : ℝ) + 1 + i) = -(((m + 1) - x) + i) by ring, div_neg, pow_add, pow_succ]
    ring
  rw [e, ← mul_add]
  exact mul_ne_zero (pow_ne_zero _ (by norm_num)) (by linarith)

theorem OMA.solution : type_of% @OMA.S_mo_504205.main := by
  intro n x
  by_cases hx : ∀ k : ℕ, k ≤ n → x ≠ k
  · have e : P n x = (∏ j ∈ Finset.range (n + 1), (x - j)) *
        ∑ k ∈ Finset.range (n + 1), (-1 : ℝ) ^ k / (x - k) := by
      rw [OMA.S_mo_504205.P, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k hk => ?_
      have hk' : k ≤ n := by simpa [Nat.lt_succ_iff] using hk
      have hne : x - k ≠ 0 := sub_ne_zero.mpr (hx k hk')
      rw [← Finset.mul_prod_erase _ (fun j : ℕ => x - j) hk]
      field_simp
    rw [e]
    refine mul_ne_zero ?_ (D_ne n x hx)
    rw [Finset.prod_ne_zero_iff]
    intro j hj
    exact sub_ne_zero.mpr (hx j (by simpa [Nat.lt_succ_iff] using hj))
  · push_neg at hx
    obtain ⟨m, hmn, rfl⟩ := hx
    rw [OMA.S_mo_504205.P, Finset.sum_eq_single m]
    · refine mul_ne_zero (pow_ne_zero _ (by norm_num)) ?_
      rw [Finset.prod_ne_zero_iff]
      intro j hj
      have : j ≠ m := Finset.ne_of_mem_erase hj
      exact sub_ne_zero.mpr (by exact_mod_cast this.symm)
    · intro k hk hkm
      have : m ∈ (Finset.range (n + 1)).erase k := by
        simp [Finset.mem_erase, Ne.symm hkm]; omega
      rw [Finset.prod_eq_zero this (by simp), mul_zero]
    · intro h; exact absurd (Finset.mem_range.mpr (by omega)) h
