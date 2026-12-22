import FormalConjectures.ErdosProblems.«1051»

namespace OMA1051

open Finset

lemma geo (f : ℕ → ℝ) (h : ∀ n, f (n + 1) ≤ f n / 2) (n k : ℕ) : f (k + n) ≤ f n * (1 / 2) ^ k := by
  induction k with
  | zero => simp
  | succ k ih => rw [show k + 1 + n = k + n + 1 by ring, pow_succ]; linarith [h (k + n)]

lemma core (b : ℕ → ℤ) (C : ℝ) (hC : 0 < C) (hb : ∀ n, (1 : ℝ) ≤ b n ∧ 2 ≤ C ^ 2 * b n)
    (hrec : ∀ n, C * (b n : ℝ) ^ 2 ≤ b (n + 1)) :
    Summable (fun n => 1 / ((b n : ℝ) * b (n + 1))) ∧
      Irrational (∑' n, 1 / ((b n : ℝ) * b (n + 1))) := by
  set t : ℕ → ℝ := fun n => 1 / ((b n : ℝ) * b (n + 1)) with ht
  have bpos : ∀ n, (0 : ℝ) < b n := fun n => one_pos.trans_le (hb n).1
  have hk : ∀ n, 2 * (b n : ℝ) * b (n + 1) ≤ b (n + 1 + 1) := fun n => by
    nlinarith [hrec n, hrec (n + 1), (hb n).2, mul_pos hC (bpos (n + 1)), mul_pos (bpos n) (bpos (n + 1))]
  have tpos : ∀ n, 0 < t n := fun n => one_div_pos.2 (mul_pos (bpos n) (bpos (n + 1)))
  have tgeo := geo t fun n => by
    have := bpos n; have := bpos (n + 1); have := bpos (n + 2)
    rw [ht, div_div, div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [hk n, (hb (n + 1)).1, mul_pos (bpos n) (bpos (n + 1))]
  have ts : ∀ n, Summable (fun k => t (k + n)) := fun n =>
    Summable.of_nonneg_of_le (fun k => (tpos _).le) (tgeo n) (summable_geometric_two.mul_left (t n))
  have tsumm : Summable t := ts 0
  have hint : ∀ N, ∃ z : ℤ, (z : ℝ) = (∏ i ∈ range (N + 1), (b i : ℝ)) * ∑ n ∈ range N, t n := fun N => by
    induction N with
    | zero => exact ⟨0, by simp⟩
    | succ N ih =>
      obtain ⟨z, hz⟩ := ih
      refine ⟨b (N + 1) * z + ∏ i ∈ range N, b i, ?_⟩
      have := bpos N; have := bpos (N + 1)
      simp only [ht, prod_range_succ, sum_range_succ] at hz ⊢
      push_cast; rw [hz]; field_simp
  have hQ : ∀ N, 2 ^ N * ∏ i ∈ range (N + 1), (b i : ℝ) ≤ b N * b (N + 1) := fun N => by
    induction N with
    | zero => simpa using mul_le_mul_of_nonneg_left (hb 1).1 (bpos 0).le
    | succ N ih => rw [prod_range_succ, pow_succ]; nlinarith [hk N, bpos (N + 1)]
  refine ⟨tsumm, fun ⟨r, hr⟩ => ?_⟩
  obtain ⟨N, hN⟩ := pow_unbounded_of_one_lt (2 * r.den : ℝ) one_lt_two
  obtain ⟨w, hw⟩ := hint N
  have hR := (ts N).tsum_le_tsum (tgeo N) (summable_geometric_two.mul_left _)
  rw [tsum_mul_left, tsum_geometric_two] at hR
  obtain ⟨z, hz⟩ : ∃ z : ℤ, (z : ℝ) = r.den * (∏ i ∈ range (N + 1), (b i : ℝ)) * ∑' k, t (k + N) :=
    ⟨r.num * ∏ i ∈ range (N + 1), b i - r.den * w, by
      push_cast
      rw [hw, show (r.num : ℝ) = r * r.den by exact_mod_cast (Rat.mul_den_eq_num r).symm, hr,
        ← tsumm.sum_add_tsum_nat_add N]
      ring⟩
  have hd : (0 : ℝ) < r.den := by positivity
  have hP := prod_pos fun i (_ : i ∈ range (N + 1)) => bpos i
  have h0 := Int.cast_pos.1 (hz ▸ mul_pos (mul_pos hd hP) ((ts N).tsum_pos (fun k => (tpos _).le) 0 (tpos _)))
  have ht1 : t N * (b N * b (N + 1)) = 1 := one_div_mul_cancel (mul_pos (bpos N) (bpos (N + 1))).ne'
  have hR' : (∑' k, t (k + N)) * (b N * b (N + 1)) ≤ 2 := by
    nlinarith [mul_pos (bpos N) (bpos (N + 1))]
  have h1 : (z : ℝ) < 1 := by
    rw [hz]
    nlinarith [mul_le_mul_of_nonneg_left hR' (mul_pos hd hP).le, mul_lt_mul_of_pos_right hN hP,
      hQ N, mul_pos (bpos N) (bpos (N + 1))]
  have : z < 1 := by exact_mod_cast h1
  omega

end OMA1051

theorem OMA.solution : type_of% @Erdos1051.erdos_1051.variants.rapid_growth := by
  intro a h_mono ⟨C, hC, hrec⟩
  have h := (tendsto_intCast_atTop_iff (R := ℝ)).2 (Filter.tendsto_atTop_atTop_of_monotone'
    h_mono.monotone h_mono.not_bddAbove_range_of_isSuccArchimedean)
  obtain ⟨M, hM⟩ := Filter.eventually_atTop.1 ((h.eventually_ge_atTop 1).and
    ((h.const_mul_atTop (pow_pos hC 2)).eventually_ge_atTop 2))
  obtain ⟨h1, h2⟩ := OMA1051.core (fun n => a (n + M)) C hC (fun n => hM _ (by omega))
    fun n => by simpa only [add_right_comm _ 1 M] using hrec (n + M)
  simp only [add_right_comm _ 1 M] at h1 h2
  rw [Erdos1051.ErdosSeries, ← Summable.sum_add_tsum_nat_add M ?_]
  · simpa using h2.ratCast_add (∑ i ∈ Finset.range M, 1 / ((a i : ℚ) * a (i + 1)))
  · exact (summable_nat_add_iff M).1 h1

