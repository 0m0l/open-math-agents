import OMAReductions.R_oeis_a214883_R1_H2_R1

-- Credit: @qwe75983
/-!
Average a finite block of translates along the progression supplied by the hypothesis.
The diagonal costs only one term per row. Each off-diagonal is a correlation up to a
bounded change of summation window.
-/

open Filter Finset
open scoped ComplexConjugate

namespace OMA.P_oeis_a214883_R1_H2_R1_H2

private lemma moveWindow (g : ℕ → ℂ) (hg : ∀ n, ‖g n‖ = 1) (N m : ℕ) :
    ‖(∑ n ∈ Icc 1 N, g (n + m)) - ∑ n ∈ Icc 1 N, g n‖ ≤ 2 * (m : ℝ) := by
  induction m with
  | zero => simp
  | succ m ih =>
    have h : (∑ n ∈ Icc 1 N, g (n + (m + 1))) - (∑ n ∈ Icc 1 N, g (n + m)) =
        g (N + m + 1) - g (1 + m) := by
      clear ih
      induction N with
      | zero => simp [Nat.add_comm]
      | succ N hN =>
        rw [sum_Icc_succ_top (by omega : 1 ≤ N + 1),
          sum_Icc_succ_top (by omega : 1 ≤ N + 1), add_sub_add_comm, hN,
          show N + 1 + m = N + m + 1 by omega,
          show N + 1 + (m + 1) = N + m + 1 + 1 by omega]
        abel
    apply (norm_sub_le_norm_sub_add_norm_sub _ (∑ n ∈ Icc 1 N, g (n + m)) _).trans
    rw [h, Nat.cast_succ]
    have b := norm_sub_le (g (N + m + 1)) (g (1 + m))
    rw [hg, hg] at b
    linarith

private lemma shiftSmall (m : ℕ) {δ : ℝ} (hd : 0 < δ) :
    ∀ᶠ N : ℕ in atTop, 2 * (m : ℝ) ≤ δ * N := by
  filter_upwards [tendsto_natCast_atTop_atTop.eventually
    (eventually_ge_atTop (2 * (m : ℝ) / δ))] with N hN
  rwa [mul_comm δ, ← div_le_iff₀ hd]

private def corr (f : ℕ → ℂ) (t N i j : ℕ) : ℝ :=
  ∑ n ∈ Icc 1 N, (f (n+t*i) * conj (f (n+t*j))).re

private lemma offDiag (f : ℕ → ℂ) (hf : ∀ n, ‖f n‖ = 1) {δ : ℝ} (hd : 0 < δ)
    (t : ℕ) (ht : ∀ k : ℕ, 0 < k → ∀ᶠ N : ℕ in atTop,
      ‖(∑ n ∈ Icc 1 N, f (n+t*k) / f n) / (N : ℂ)‖ ≤ δ)
    (i j : ℕ) (h : j < i) :
    ∀ᶠ N : ℕ in atTop, corr f t N i j ≤ 2 * δ * N := by
  let g (n : ℕ) := f (n+t*(i-j)) / f n
  have hg : ∀ n, ‖g n‖ = 1 := by simp [g, hf]
  filter_upwards [ht (i-j) (by omega), shiftSmall (t*j) hd,
    eventually_ge_atTop 1] with N hc hs hN
  have hp : 0 < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
  rw [norm_div, Complex.norm_natCast, div_le_iff₀ hp] at hc
  have hm (n : ℕ) : f (n+t*i) * conj (f (n+t*j)) = g (n+t*j) := by
    have hu : f (n+t*j) ≠ 0 := by
      intro e
      simpa [e] using hf (n+t*j)
    have hu' : f (n+t*j) * conj (f (n+t*j)) = 1 := by
      rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hf]
      norm_num
    unfold g
    rw [add_assoc n, ← Nat.left_distrib, Nat.add_sub_of_le h.le]
    exact (eq_div_iff hu).mpr (by rw [mul_assoc, mul_comm (conj _), hu', mul_one])
  unfold corr
  simp_rw [hm]
  rw [← Complex.re_sum]
  have hb : ‖∑ n ∈ Icc 1 N, g n‖ ≤ δ * N := hc
  apply (Complex.re_le_norm _).trans
  apply (norm_le_norm_sub_add _ (∑ n ∈ Icc 1 N, g n)).trans
  linarith [moveWindow g hg N (t*j)]

private lemma moment (f : ℕ → ℂ) (t H N : ℕ) :
    (∑ n ∈ Icc 1 N, ‖∑ i ∈ range H, f (n+t*i)‖ ^ 2) =
      ∑ i ∈ range H, ∑ j ∈ range H, corr f t N i j := by
  have sqr (n : ℕ) : ‖∑ i ∈ range H, f (n+t*i)‖ ^ 2 =
      ∑ i ∈ range H, ∑ j ∈ range H, (f (n+t*i) * conj (f (n+t*j))).re := by
    simp_rw [← Complex.re_sum, ← Finset.mul_sum, ← map_sum, ← Finset.sum_mul]
    rw [Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]
  simp_rw [sqr]
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_comm

private lemma corrBound (f : ℕ → ℂ) (hf : ∀ n, ‖f n‖ = 1) {δ : ℝ} (hd : 0 < δ)
    (t : ℕ) (ht : ∀ k : ℕ, 0 < k → ∀ᶠ N : ℕ in atTop,
      ‖(∑ n ∈ Icc 1 N, f (n+t*k) / f n) / (N : ℂ)‖ ≤ δ)
    (i j : ℕ) :
    ∀ᶠ N : ℕ in atTop, corr f t N i j ≤ (if i = j then (N : ℝ) else 0) + 2 * δ * N := by
  rcases lt_trichotomy i j with h | rfl | h
  · filter_upwards [offDiag f hf hd t ht j i h] with N hN
    have hsym : corr f t N i j = corr f t N j i := by
      unfold corr
      apply sum_congr rfl
      intro n _
      simp only [Complex.mul_re, Complex.conj_re, Complex.conj_im]
      ring
    rwa [hsym, if_neg h.ne, zero_add]
  · refine Eventually.of_forall fun N => ?_
    simp [corr, Complex.mul_conj, Complex.normSq_eq_norm_sq, hf, Nat.card_Icc]
    positivity
  · simpa [h.ne'] using offDiag f hf hd t ht i j h

private lemma criterion (f : ℕ → ℂ) (hf : ∀ n, ‖f n‖ = 1)
    (hc : ∀ ε : ℝ, 0 < ε → ∃ t : ℕ, 0 < t ∧ ∀ k : ℕ, 0 < k →
      ∀ᶠ N : ℕ in atTop, ‖(∑ n ∈ Icc 1 N, f (n+t*k) / f n) / (N : ℂ)‖ ≤ ε) :
    Tendsto (fun N : ℕ => (∑ n ∈ Icc 1 N, f n) / (N : ℂ)) atTop (nhds 0) := by
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  let δ := ε ^ 2 / 16
  have hd : 0 < δ := by unfold δ; positivity
  obtain ⟨t, -, ht⟩ := hc δ hd
  obtain ⟨H, hH⟩ := exists_nat_gt (1 / δ)
  have hpos : 0 < (H : ℝ) := lt_trans (by positivity) hH
  have hlarge : 1 ≤ (H : ℝ) * δ := ((div_lt_iff₀ hd).mp hH).le
  have hpair : ∀ᶠ N : ℕ in atTop, ∀ i ∈ range H, ∀ j ∈ range H,
      corr f t N i j ≤ (if i = j then (N : ℝ) else 0) + 2 * δ * N :=
    (eventually_all_finset _).mpr fun i _ =>
      (eventually_all_finset _).mpr fun j _ => corrBound f hf hd t ht i j
  have hshift : ∀ᶠ N : ℕ in atTop, ∀ i ∈ range H, 2 * (↑(t*i) : ℝ) ≤ ε / 4 * N :=
    (eventually_all_finset _).mpr fun i _ => shiftSmall (t*i) (by positivity)
  filter_upwards [hpair, hshift, eventually_ge_atTop 1] with N hp hs hN
  have hn : 0 < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
  let G (n : ℕ) := ∑ i ∈ range H, f (n+t*i)
  have hm : (∑ n ∈ Icc 1 N, ‖G n‖ ^ 2) ≤ (H : ℝ) * (N + H * (2 * δ * N)) := by
    unfold G
    rw [moment]
    calc
      _ ≤ ∑ i ∈ range H, ∑ j ∈ range H,
          ((if i = j then (N : ℝ) else 0) + 2 * δ * N) :=
        sum_le_sum fun i hi => sum_le_sum fun j hj => hp i hi j hj
      _ = ∑ _i ∈ range H, ((N : ℝ) + H * (2 * δ * N)) := by
        apply sum_congr rfl
        intro i hi
        simp [sum_add_distrib, hi]
      _ = _ := by rw [sum_const, card_range, nsmul_eq_mul]
  have havg : ‖∑ n ∈ Icc 1 N, G n‖ ≤ ε / 2 * H * N := by
    refine (norm_sum_le _ _).trans ?_
    apply (sq_le_sq₀ (by positivity) (by positivity)).mp
    calc
      _ ≤ ((Icc 1 N).card : ℝ) * ∑ n ∈ Icc 1 N, ‖G n‖ ^ 2 := sq_sum_le_card_mul_sum_sq
      _ ≤ (N : ℝ) * (H * (N + H * (2 * δ * N))) := by
        rw [Nat.card_Icc, Nat.add_sub_cancel]
        exact mul_le_mul_of_nonneg_left hm hn.le
      _ ≤ (ε / 2 * H * N) ^ 2 := by
        have hx := mul_le_mul_of_nonneg_right hlarge (show 0 ≤ (H : ℝ) * N ^ 2 by positivity)
        unfold δ at hx ⊢
        linarith [show 0 ≤ ε ^ 2 * (H : ℝ) ^ 2 * N ^ 2 by positivity]
  let S := ∑ n ∈ Icc 1 N, f n
  have herr : ‖(H : ℂ) * S - ∑ n ∈ Icc 1 N, G n‖ ≤ H * (ε / 4 * N) := by
    rw [norm_sub_rev, show (H : ℂ) * S = ∑ _i ∈ range H, S by simp]
    unfold G
    rw [sum_comm, ← sum_sub_distrib]
    refine (norm_sum_le _ _).trans ?_
    calc
      _ ≤ ∑ _i ∈ range H, (ε / 4 * N) :=
        sum_le_sum fun i hi => (moveWindow f hf N (t*i)).trans (hs i hi)
      _ = _ := by simp
  have hu := (norm_le_norm_sub_add ((H : ℂ) * S) (∑ n ∈ Icc 1 N, G n)).trans
    (add_le_add herr havg)
  rw [norm_mul, Complex.norm_natCast] at hu
  rw [dist_zero_right, norm_div, Complex.norm_natCast, div_lt_iff₀ hn]
  change ‖S‖ < ε * N
  apply lt_of_mul_lt_mul_left _ hpos.le
  linarith [show 0 < ε * (H : ℝ) * N by positivity]

end OMA.P_oeis_a214883_R1_H2_R1_H2

theorem OMA.solution : OMA.R_oeis_a214883_R1_H2_R1.H2 :=
  OMA.P_oeis_a214883_R1_H2_R1_H2.criterion
