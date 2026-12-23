import OMAStatements.S_oeis_a178481

open OMA.S_oeis_a178481 Filter Topology

private lemma gl (k x : ℕ) (hk : 1 ≤ k) : g k x ≤ 9 * (k * (Nat.digits 10 x).length) := by
  have h1 : (Nat.digits 10 (x ^ k)).sum ≤ 9 * (Nat.digits 10 (x ^ k)).length := by
    simpa [mul_comm] using List.sum_le_card_nsmul (Nat.digits 10 (x ^ k)) 9 fun d hd => by
      have := Nat.digits_lt_base (by norm_num : 1 < 10) hd; omega
  have h2 : x ^ k < 10 ^ (k * (Nat.digits 10 x).length) := by
    rw [mul_comm, pow_mul]
    exact Nat.pow_lt_pow_left (Nat.lt_base_pow_length_digits (b := 10) (by norm_num)) (by omega)
  have h3 := (Nat.digits_length_le_iff (by norm_num) (x ^ k)).2 h2
  unfold g; omega

theorem OMA.solution : type_of% @OMA.S_oeis_a178481.main := by
  intro k hk x0
  have hev := (tendsto_pow_const_div_const_pow_of_one_lt 1 (by norm_num : (1 : ℝ) < 10)).eventually
    (gt_mem_nhds (by positivity : (0 : ℝ) < 1 / (90 * k + 1)))
  obtain ⟨L0, hL0⟩ := eventually_atTop.mp hev
  let B := max x0 (9 * (k * L0))
  have hB (x) (hx : x ≤ B) : g k x ≤ B := by
    have h3 := gl k x hk
    by_cases hc : x < 10 ^ L0
    · have hl := (Nat.digits_length_le_iff (by norm_num) x).2 hc
      have := Nat.mul_le_mul_left k hl
      have := le_max_right x0 (9 * (k * L0)); omega
    · rw [not_lt] at hc
      have hl := (Nat.lt_digits_length_iff (by norm_num) x).2 hc
      have h1 := hL0 _ hl.le
      rw [div_lt_div_iff₀ (by positivity) (by positivity), pow_one] at h1
      have hlt : 10 * (9 * (k * (Nat.digits 10 x).length)) < 10 ^ (Nat.digits 10 x).length := by
        exact_mod_cast (by push_cast; nlinarith [show (0 : ℝ) ≤ (Nat.digits 10 x).length from Nat.cast_nonneg _] :
          ((10 * (9 * (k * (Nat.digits 10 x).length)) : ℕ) : ℝ) < (10 : ℝ) ^ (Nat.digits 10 x).length)
      have hp : 0 < 10 ^ L0 := by positivity
      have := Nat.base_pow_length_digits_le 10 x (by norm_num) (by omega)
      omega
  have hit (i : ℕ) : (g k)^[i] x0 ≤ B :=
    Nat.rec (le_max_left _ _) (fun _ ih => by rw [Function.iterate_succ_apply']; exact hB _ ih) i
  obtain ⟨i, _, j, _, hij, heq⟩ := Finset.exists_ne_map_eq_of_card_lt_of_maps_to (by simp)
    (fun i _ => by simp only [Finset.coe_range, Set.mem_Iio]; have := hit i; omega :
      Set.MapsTo (fun i => (g k)^[i] x0) ↑(Finset.range (B + 2)) ↑(Finset.range (B + 1)))
  rcases lt_or_gt_of_ne hij with h | h
  · exact ⟨i, j, h, heq⟩
  · exact ⟨j, i, h, heq.symm⟩
