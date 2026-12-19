import FormalConjectures.ErdosProblems.«263»

open Filter Topology Finset

theorem OMA.solution : type_of% @Erdos263.erdos_263.variants.sub_doubly_exponential := by
  rintro a ha' ha'' ha''' ⟨hpos, -, hirr⟩
  let A (n : ℕ) : ℝ := a n
  have hA1 n : 1 ≤ A n := Nat.one_le_cast.2 (hpos n)
  have hA0 n : 0 < A n := by linarith [hA1 n]
  let t (n : ℕ) : ℝ := ∑' k, 1 / A (k + n)
  have ht_step n : t n = 1 / A n + t (n + 1) := by
    simpa [t, add_assoc, add_comm 1] using ((summable_nat_add_iff n).2 ha'').tsum_eq_zero_add
  obtain ⟨N, hN⟩ := eventually_atTop.1 (ha'''.eventually (Iic_mem_nhds (by norm_num : (0 : ℝ) < 1 / 4)))
  have hgrow n (hn : N ≤ n) : 4 / A n ^ 2 ≤ 1 / A (n + 1) := by
    have := (div_le_iff₀ (pow_pos (hA0 n) 2)).1 (hN n hn)
    rw [div_le_div_iff₀ (pow_pos (hA0 n) 2) (hA0 _)]; linarith
  let S : ℝ := ∑ k ∈ range N, 1 / A k
  obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn (show S + t N < S + t N + 1 / A N by linarith [one_div_pos.2 (hA0 N)])
  let r : ℝ := q; let bf (n : ℕ) (x : ℝ) := if n < N then a n else ⌈1 / (x - t (n + 1))⌉₊
  let R : ℕ → ℝ := Nat.rec r fun k x => x - 1 / (bf k x : ℝ)
  let b n := bf n (R n); let e n := R n - t n
  have hpart n : ∑ k ∈ range n, 1 / (b k : ℝ) = r - R n := by
    induction n with
    | zero => simp [R]
    | succ n ih => rw [sum_range_succ, ih]; change _ = r - (R n - 1 / (b n : ℝ)); ring
  have hbef n (hn : n ≤ N) : R n = r - ∑ k ∈ range n, 1 / A k := by
    induction n with
    | zero => simp [R]
    | succ n ih =>
      have hbn : bf n (R n) = a n := if_pos (by omega)
      change R n - 1 / (bf n (R n) : ℝ) = _; rw [hbn, ih (by omega), sum_range_succ]; ring
  have hinv m : 0 ≤ e (N + m) ∧ e (N + m) ≤ 1 / A (N + m) ∧ (1 ≤ m → e (N + m) ≤ 4 / A (N + m - 1) ^ 2) := by
    induction m with
    | zero =>
      have hRN : R N = r - S := hbef N le_rfl
      exact ⟨by simp only [e, hRN, add_zero]; linarith, by simp only [e, hRN, add_zero]; linarith, by omega⟩
    | succ m ih =>
      obtain ⟨he, hle, -⟩ := ih; set n := N + m
      have hD : R n - t (n + 1) = e n + 1 / A n := by simp [e, ht_step n]; ring
      have hDpos : 0 < R n - t (n + 1) := by linarith [one_div_pos.2 (hA0 n)]
      have hbn : bf n (R n) = ⌈1 / (R n - t (n + 1))⌉₊ := if_neg (by omega)
      have he' : e (n + 1) = (R n - t (n + 1)) - 1 / (bf n (R n) : ℝ) := by change (R n - 1 / (bf n (R n) : ℝ)) - t (n + 1) = _; ring
      set D := R n - t (n + 1)
      have h1 : 1 / D ≤ (⌈1 / D⌉₊ : ℝ) := Nat.le_ceil _
      have h2 : (⌈1 / D⌉₊ : ℝ) < 1 / D + 1 := Nat.ceil_lt_add_one (by positivity)
      have hc : (0 : ℝ) < ⌈1 / D⌉₊ := lt_of_lt_of_le (by positivity) h1
      have h1' : 1 ≤ (⌈1 / D⌉₊ : ℝ) * D := by rwa [div_le_iff₀ hDpos] at h1
      have h2' : (⌈1 / D⌉₊ : ℝ) * D < 1 + D := by have := mul_lt_mul_of_pos_right h2 hDpos; field_simp at this; linarith
      have c1 : 0 ≤ e (n + 1) := by rw [he', hbn, sub_nonneg, div_le_iff₀ hc]; linarith
      have c2 : e (n + 1) ≤ D ^ 2 := by
        rw [he', hbn, sub_le_iff_le_add, ← sub_le_iff_le_add', le_div_iff₀ hc]
        have := mul_le_mul_of_nonneg_left h1' hDpos.le; nlinarith
      have hsq : D ^ 2 ≤ 4 / A n ^ 2 := by
        simpa [div_pow, show (2 : ℝ) ^ 2 = 4 by norm_num] using
          pow_le_pow_left₀ hDpos.le (show D ≤ 2 / A n by linarith [show 2 / A n = 1 / A n + 1 / A n by ring]) 2
      have := hgrow n (by omega)
      rw [show N + (m + 1) = n + 1 by omega]
      exact ⟨c1, by linarith, fun _ => by rw [show n + 1 - 1 = n by omega]; linarith⟩
  have hbpos n : b n > 0 := by
    by_cases hn : n < N
    · simpa [b, bf, hn] using hpos n
    · obtain ⟨m, rfl⟩ : ∃ m, n = N + m := ⟨n - N, by omega⟩
      have hD : 0 < R (N + m) - t (N + m + 1) := by
        have := (hinv m).1; dsimp [e] at this; rw [ht_step] at this; linarith [one_div_pos.2 (hA0 (N + m))]
      simpa [b, bf, hn] using Nat.ceil_pos.2 (one_div_pos.2 hD)
  have hAe : Tendsto (fun m => A (N + m + 1) * e (N + m + 1)) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (by simpa [Function.comp, add_comm] using (ha'''.comp (tendsto_add_atTop_nat N)).const_mul 4)
      (fun m => mul_nonneg (hA0 _).le (by simpa [add_assoc] using (hinv (m + 1)).1)) fun m => ?_
    have h3 := (hinv (m + 1)).2.2 (by omega)
    rw [← add_assoc, show N + m + 1 - 1 = N + m by omega] at h3
    exact (mul_le_mul_of_nonneg_left h3 (hA0 _).le).trans_eq (by ring)
  have hstep m : A (m + (N + 1)) / (A (m + (N + 1)) + 1) ≤ A (m + (N + 1)) / b (m + (N + 1)) ∧
      A (m + (N + 1)) / b (m + (N + 1)) ≤ 1 + A (m + (N + 1)) * e (m + (N + 1)) := by
    set n := m + (N + 1)
    have he := (hinv (m + 1)).1; rw [show N + (m + 1) = n by omega] at he
    have hD : R n - t (n + 1) = e n + 1 / A n := by simp [e, ht_step n]; ring
    have hDpos : 0 < R n - t (n + 1) := by linarith [one_div_pos.2 (hA0 n)]
    have hbn : (b n : ℝ) = ⌈1 / (R n - t (n + 1))⌉₊ := by simp [b, bf, show ¬ n < N by omega]
    have hbp : (0 : ℝ) < b n := by exact_mod_cast hbpos n
    refine ⟨?_, ?_⟩
    · have hinvD : 1 / (R n - t (n + 1)) ≤ A n := by
        rw [div_le_iff₀ hDpos]; have := mul_le_mul_of_nonneg_left (show 1 / A n ≤ R n - t (n + 1) by linarith) (hA0 n).le
        rw [mul_one_div_cancel (hA0 n).ne'] at this; linarith
      have hblt : (b n : ℝ) < A n + 1 := by rw [hbn]; linarith [Nat.ceil_lt_add_one (show 0 ≤ 1 / (R n - t (n + 1)) by positivity)]
      rw [div_le_div_iff₀ (by linarith [hA0 n]) hbp]; exact mul_le_mul_of_nonneg_left hblt.le (hA0 n).le
    · have hbge : 1 ≤ (R n - t (n + 1)) * b n := by rw [mul_comm, ← div_le_iff₀ hDpos, hbn]; exact Nat.le_ceil _
      rw [div_le_iff₀ hbp]
      have hAD : A n * (R n - t (n + 1)) = 1 + A n * e n := by rw [hD, mul_add, mul_one_div_cancel (hA0 n).ne', add_comm]
      calc A n = A n * 1 := (mul_one _).symm
        _ ≤ A n * ((R n - t (n + 1)) * b n) := mul_le_mul_of_nonneg_left hbge (hA0 n).le
        _ = (1 + A n * e n) * b n := by rw [← mul_assoc, hAD]
  have hratio : Tendsto (fun n => (a n : ℝ) / b n) atTop (𝓝 1) := by
    rw [← tendsto_add_atTop_iff_nat (N + 1)]
    have hAtop : Tendsto (fun m => A (m + (N + 1))) atTop atTop :=
      (tendsto_atTop_mono (g := A) (fun n => Nat.cast_le.2 (ha'.le_apply (x := n))) tendsto_natCast_atTop_atTop).comp (tendsto_add_atTop_nat (N + 1))
    have hlow : Tendsto (fun m => A (m + (N + 1)) / (A (m + (N + 1)) + 1)) atTop (𝓝 1) := by
      have h2 := tendsto_const_nhds (x := (1 : ℝ)).sub (tendsto_atTop_add_const_right _ 1 hAtop).inv_tendsto_atTop
      rw [sub_zero] at h2; exact h2.congr fun m => by simp only [Pi.inv_apply]; have := hA0 (m + (N + 1)); field_simp; ring
    have hupp : Tendsto (fun m => 1 + A (m + (N + 1)) * e (m + (N + 1))) atTop (𝓝 1) := by
      simpa [show ∀ m, N + m + 1 = m + (N + 1) by omega] using tendsto_const_nhds (x := (1 : ℝ)).add hAe
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le hlow hupp (fun m => (hstep m).1) (fun m => (hstep m).2)
  have hR_lim : Tendsto R atTop (𝓝 0) := by
    rw [← tendsto_add_atTop_iff_nat (N + 1)]
    have he0 : Tendsto (fun m => e (m + (N + 1))) atTop (𝓝 0) :=
      tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
        (hAe.congr fun m => by rw [show N + m + 1 = m + (N + 1) by omega])
        (fun m => by simpa [show N + (m + 1) = m + (N + 1) by omega] using (hinv (m + 1)).1)
        fun m => le_mul_of_one_le_left (by simpa [show N + (m + 1) = m + (N + 1) by omega] using (hinv (m + 1)).1) (hA1 _)
    have ht0 : Tendsto (fun m => t (m + (N + 1))) atTop (𝓝 0) :=
      (tendsto_sum_nat_add fun k => 1 / A k).comp (tendsto_add_atTop_nat (N + 1))
    simpa [e] using he0.add ht0
  have hsum : HasSum (fun n => 1 / (b n : ℝ)) r := by
    rw [hasSum_iff_tendsto_nat_of_nonneg fun _ => by positivity]
    simpa only [hpart, sub_zero] using (tendsto_const_nhds (x := r)).sub hR_lim
  have := hirr b ⟨hbpos, hratio⟩; rw [hsum.tsum_eq] at this; exact q.not_irrational this
