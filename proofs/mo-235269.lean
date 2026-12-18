import OMAStatements.S_mo_235269
import Mathlib

namespace OMA_Proof_235269

open OMA.S_mo_235269

noncomputable def d0 (k : ℕ) : ℝ := if k % 3 = 0 then 1 else 2

open Classical in
noncomputable def dPert (k : ℕ) : ℝ :=
  if ∃ m : ℕ, k = 3 * (m + 3).factorial then 1 else 0

noncomputable def d (k : ℕ) : ℝ := d0 k + dPert k

noncomputable def θ : ℝ := ∑' k : ℕ, d k * (1 / 4 : ℝ) ^ (k + 1)

lemma dPert_bounds (k : ℕ) : 0 ≤ dPert k ∧ dPert k ≤ 1 := by
  unfold dPert
  split_ifs <;> norm_num

lemma d_eq_one_or_two (k : ℕ) : d k = 1 ∨ d k = 2 := by
  unfold d d0 dPert
  by_cases h : ∃ m : ℕ, k = 3 * (m + 3).factorial
  · obtain ⟨m, hm⟩ := h
    have hmod : k % 3 = 0 := by omega
    right
    rw [if_pos hmod, if_pos ⟨m, hm⟩]
    norm_num
  · by_cases hmod : k % 3 = 0
    · left; rw [if_pos hmod, if_neg h]; norm_num
    · right; rw [if_neg hmod, if_neg h]; norm_num

lemma d_bounds (k : ℕ) : 1 ≤ d k ∧ d k ≤ 2 := by
  rcases d_eq_one_or_two k with h | h <;> rw [h] <;> norm_num

lemma summable_geom4 : Summable (fun k : ℕ => (1 / 4 : ℝ) ^ (k + 1)) := by
  have h : Summable (fun k : ℕ => (1 / 4 : ℝ) ^ k) :=
    summable_geometric_of_lt_one (by norm_num) (by norm_num)
  simpa [pow_succ] using h.mul_right (1 / 4 : ℝ)

lemma tsum_geom4 : (∑' k : ℕ, (1 / 4 : ℝ) ^ (k + 1)) = 1 / 3 := by
  have h : (∑' k : ℕ, (1 / 4 : ℝ) ^ k) = (1 - 1 / 4 : ℝ)⁻¹ :=
    tsum_geometric_of_lt_one (by norm_num) (by norm_num)
  have h1 : (∑' k : ℕ, (1 / 4 : ℝ) ^ (k + 1)) = (1 / 4 : ℝ) * ∑' k : ℕ, (1 / 4 : ℝ) ^ k := by
    rw [← tsum_mul_left]
    congr 1; funext k; ring
  rw [h1, h]; norm_num

lemma summable_shift (r : ℕ) : Summable (fun k : ℕ => d (r + k) * (1 / 4 : ℝ) ^ (k + 1)) := by
  refine Summable.of_nonneg_of_le (fun k => ?_) (fun k => ?_) (summable_geom4.mul_left 2)
  · exact mul_nonneg (by linarith [(d_bounds (r + k)).1]) (by positivity)
  · exact mul_le_mul_of_nonneg_right (d_bounds (r + k)).2 (by positivity)

lemma summable_d0 : Summable (fun k : ℕ => d0 k * (1 / 4 : ℝ) ^ (k + 1)) := by
  refine Summable.of_nonneg_of_le (fun k => ?_) (fun k => ?_) (summable_geom4.mul_left 2)
  · unfold d0; split_ifs <;> positivity
  · refine mul_le_mul_of_nonneg_right ?_ (by positivity)
    unfold d0; split_ifs <;> norm_num

lemma summable_dPert : Summable (fun k : ℕ => dPert k * (1 / 4 : ℝ) ^ (k + 1)) := by
  refine Summable.of_nonneg_of_le (fun k => ?_) (fun k => ?_) summable_geom4
  · exact mul_nonneg (dPert_bounds k).1 (by positivity)
  · simpa using mul_le_mul_of_nonneg_right (dPert_bounds k).2 (by positivity : 0 ≤ (1 / 4 : ℝ) ^ (k + 1))

lemma summable_dPert_shift (N : ℕ) :
    Summable (fun k : ℕ => dPert (k + N) * (1 / 4 : ℝ) ^ (k + N + 1)) :=
  (summable_nat_add_iff N).mpr summable_dPert

lemma tail_bounds (r : ℕ) :
    (1 / 3 : ℝ) ≤ ∑' k : ℕ, d (r + k) * (1 / 4 : ℝ) ^ (k + 1) ∧
    (∑' k : ℕ, d (r + k) * (1 / 4 : ℝ) ^ (k + 1)) ≤ 2 / 3 := by
  constructor
  · calc (1 / 3 : ℝ) = ∑' k : ℕ, 1 * (1 / 4 : ℝ) ^ (k + 1) := by rw [tsum_mul_left, tsum_geom4]; ring
      _ ≤ ∑' k : ℕ, d (r + k) * (1 / 4 : ℝ) ^ (k + 1) :=
        (summable_geom4.mul_left 1).tsum_le_tsum
          (fun k => mul_le_mul_of_nonneg_right (d_bounds (r + k)).1 (by positivity))
          (summable_shift r)
  · calc (∑' k : ℕ, d (r + k) * (1 / 4 : ℝ) ^ (k + 1))
        ≤ ∑' k : ℕ, 2 * (1 / 4 : ℝ) ^ (k + 1) :=
        (summable_shift r).tsum_le_tsum
          (fun k => mul_le_mul_of_nonneg_right (d_bounds (r + k)).2 (by positivity))
          (summable_geom4.mul_left 2)
      _ = 2 / 3 := by rw [tsum_mul_left, tsum_geom4]; ring

lemma θ_bounds : 0 < θ ∧ θ < 1 := by
  have h := tail_bounds 0
  simp only [zero_add] at h
  change 1 / 3 ≤ θ ∧ θ ≤ 2 / 3 at h
  constructor <;> linarith

lemma pow_four_mul_θ (r : ℕ) :
    ∃ N : ℤ, (4 : ℝ) ^ r * θ = (N : ℝ) + ∑' k : ℕ, d (r + k) * (1 / 4 : ℝ) ^ (k + 1) := by
  have hsplit := (summable_shift 0).sum_add_tsum_nat_add r
  simp only [zero_add] at hsplit
  have hθ : θ = (∑ i ∈ Finset.range r, d i * (1 / 4 : ℝ) ^ (i + 1)) +
      ∑' k : ℕ, d (r + k) * (1 / 4 : ℝ) ^ (k + 1 + r) := by
    unfold θ
    rw [← hsplit]
    congr 1
    congr 1; funext k
    rw [add_comm k r, show r + k + 1 = k + 1 + r by omega]
  have htail : (4 : ℝ) ^ r * ∑' k : ℕ, d (r + k) * (1 / 4 : ℝ) ^ (k + 1 + r) =
      ∑' k : ℕ, d (r + k) * (1 / 4 : ℝ) ^ (k + 1) := by
    rw [← tsum_mul_left]
    congr 1; funext k
    rw [pow_add]
    have h4 : (4 : ℝ) ^ r * (1 / 4 : ℝ) ^ r = 1 := by
      rw [← mul_pow]; norm_num
    linear_combination d (r + k) * (1 / 4 : ℝ) ^ (k + 1) * h4
  have hint : ∃ N : ℤ, (4 : ℝ) ^ r * ∑ i ∈ Finset.range r, d i * (1 / 4 : ℝ) ^ (i + 1) = (N : ℝ) := by
    have hterm : ∀ i ∈ Finset.range r, ∃ m : ℤ, (4 : ℝ) ^ r * (d i * (1 / 4 : ℝ) ^ (i + 1)) = (m : ℝ) := by
      intro i hi
      have hir : i + 1 ≤ r := Finset.mem_range.mp hi
      have hpow : (4 : ℝ) ^ r * (1 / 4 : ℝ) ^ (i + 1) = (4 : ℝ) ^ (r - (i + 1)) := by
        have h1 : (4 : ℝ) ^ r = (4 : ℝ) ^ (r - (i + 1)) * (4 : ℝ) ^ (i + 1) := by
          rw [← pow_add, Nat.sub_add_cancel hir]
        rw [h1, mul_assoc, ← mul_pow]; norm_num
      rcases d_eq_one_or_two i with hd | hd
      · refine ⟨(4 ^ (r - (i + 1)) : ℕ), ?_⟩
        rw [hd, one_mul, hpow]; push_cast; rfl
      · refine ⟨(2 * 4 ^ (r - (i + 1)) : ℕ), ?_⟩
        rw [hd, mul_left_comm, hpow]; push_cast; ring
    choose f hf using hterm
    refine ⟨∑ i ∈ Finset.range r, if hi : i ∈ Finset.range r then f i hi else 0, ?_⟩
    rw [Finset.mul_sum]
    push_cast
    refine Finset.sum_congr rfl (fun i hi => ?_)
    rw [dif_pos hi]
    exact hf i hi
  obtain ⟨N, hN⟩ := hint
  refine ⟨N, ?_⟩
  rw [hθ, mul_add, hN, htail]

lemma dist_pow_two_mul_θ (n : ℕ) (m : ℤ) : (1 / 6 : ℝ) ≤ |(2 : ℝ) ^ n * θ - (m : ℝ)| := by
  rcases Nat.even_or_odd' n with ⟨r, rfl | rfl⟩
  · obtain ⟨N, hN⟩ := pow_four_mul_θ r
    have h24 : (2 : ℝ) ^ (2 * r) = (4 : ℝ) ^ r := by rw [pow_mul]; norm_num
    rw [h24, hN]
    have ht := tail_bounds r
    set T := ∑' k : ℕ, d (r + k) * (1 / 4 : ℝ) ^ (k + 1)
    by_cases hle : N ≤ m - 1
    · have : (N : ℝ) ≤ (m : ℝ) - 1 := by exact_mod_cast hle
      rw [abs_of_neg (by linarith)]; linarith
    · have hge : m ≤ N := by omega
      have : (m : ℝ) ≤ (N : ℝ) := by exact_mod_cast hge
      rw [abs_of_nonneg (by linarith)]; linarith
  · obtain ⟨N, hN⟩ := pow_four_mul_θ r
    have h24 : (2 : ℝ) ^ (2 * r + 1) = 2 * (4 : ℝ) ^ r := by
      rw [pow_succ, pow_mul]; norm_num; ring
    rw [h24, mul_assoc, hN]
    have hstep := (summable_shift r).tsum_eq_zero_add
    have hsh : (∑' k : ℕ, d (r + (k + 1)) * (1 / 4 : ℝ) ^ (k + 1 + 1)) =
        (1 / 4 : ℝ) * ∑' k : ℕ, d (r + 1 + k) * (1 / 4 : ℝ) ^ (k + 1) := by
      rw [← tsum_mul_left]
      congr 1; funext k
      have : r + (k + 1) = r + 1 + k := by omega
      rw [this, pow_succ]; ring
    rw [hsh, add_zero] at hstep
    set T1 := ∑' k : ℕ, d (r + 1 + k) * (1 / 4 : ℝ) ^ (k + 1)
    have ht1 := tail_bounds (r + 1)
    change 1 / 3 ≤ T1 ∧ T1 ≤ 2 / 3 at ht1
    rw [hstep]
    rcases d_eq_one_or_two r with hdr | hdr
    · rw [hdr]
      have hval : 2 * ((N : ℝ) + (1 * (1 / 4 : ℝ) ^ (0 + 1) + 1 / 4 * T1)) - (m : ℝ) =
          ((2 * N - m : ℤ) : ℝ) + (1 / 2 + T1 / 2) := by push_cast; ring
      rw [hval]
      by_cases hle : 2 * N - m ≤ -1
      · have : ((2 * N - m : ℤ) : ℝ) ≤ -1 := by exact_mod_cast hle
        rw [abs_of_neg (by linarith)]; linarith
      · have hge : 0 ≤ 2 * N - m := by omega
        have : (0 : ℝ) ≤ ((2 * N - m : ℤ) : ℝ) := by exact_mod_cast hge
        rw [abs_of_nonneg (by linarith)]; linarith
    · rw [hdr]
      have hval : 2 * ((N : ℝ) + (2 * (1 / 4 : ℝ) ^ (0 + 1) + 1 / 4 * T1)) - (m : ℝ) =
          ((2 * N + 1 - m : ℤ) : ℝ) + T1 / 2 := by push_cast; ring
      rw [hval]
      by_cases hle : 2 * N + 1 - m ≤ -1
      · have : ((2 * N + 1 - m : ℤ) : ℝ) ≤ -1 := by exact_mod_cast hle
        rw [abs_of_neg (by linarith)]; linarith
      · have hge : 0 ≤ 2 * N + 1 - m := by omega
        have : (0 : ℝ) ≤ ((2 * N + 1 - m : ℤ) : ℝ) := by exact_mod_cast hge
        rw [abs_of_nonneg (by linarith)]; linarith

lemma tsum_d0 : (∑' k : ℕ, d0 k * (1 / 4 : ℝ) ^ (k + 1)) = 26 / 63 := by
  have h64 : Summable (fun j : ℕ => (26 : ℝ) * (1 / 64 : ℝ) ^ (j + 1)) := by
    have h : Summable (fun j : ℕ => (1 / 64 : ℝ) ^ j) :=
      summable_geometric_of_lt_one (by norm_num) (by norm_num)
    have h1 := (h.mul_right (1 / 64 : ℝ)).mul_left (26 : ℝ)
    simpa [pow_succ] using h1
  have hsum64 : (∑' j : ℕ, (26 : ℝ) * (1 / 64 : ℝ) ^ (j + 1)) = 26 / 63 := by
    have h : (∑' j : ℕ, (1 / 64 : ℝ) ^ j) = (1 - 1 / 64 : ℝ)⁻¹ :=
      tsum_geometric_of_lt_one (by norm_num) (by norm_num)
    have h1 : (∑' j : ℕ, (26 : ℝ) * (1 / 64 : ℝ) ^ (j + 1)) =
        (26 / 64 : ℝ) * ∑' j : ℕ, (1 / 64 : ℝ) ^ j := by
      rw [← tsum_mul_left]; congr 1; funext j; rw [pow_succ]; ring
    rw [h1, h]; norm_num
  rw [← hsum64]
  have h3t : Filter.Tendsto (fun N : ℕ => 3 * N) Filter.atTop Filter.atTop := by
    rw [Filter.tendsto_atTop_atTop]
    intro b; exact ⟨b, fun n hn => by omega⟩
  have hlim1 : Filter.Tendsto (fun N : ℕ => ∑ k ∈ Finset.range (3 * N), d0 k * (1 / 4 : ℝ) ^ (k + 1))
      Filter.atTop (nhds (∑' k : ℕ, d0 k * (1 / 4 : ℝ) ^ (k + 1))) :=
    summable_d0.hasSum.tendsto_sum_nat.comp h3t
  have hlim2 : Filter.Tendsto (fun N : ℕ => ∑ j ∈ Finset.range N, (26 : ℝ) * (1 / 64 : ℝ) ^ (j + 1))
      Filter.atTop (nhds (∑' j : ℕ, (26 : ℝ) * (1 / 64 : ℝ) ^ (j + 1))) :=
    h64.hasSum.tendsto_sum_nat
  have heq : ∀ N : ℕ, (∑ k ∈ Finset.range (3 * N), d0 k * (1 / 4 : ℝ) ^ (k + 1)) =
      ∑ j ∈ Finset.range N, (26 : ℝ) * (1 / 64 : ℝ) ^ (j + 1) := by
    intro N
    induction N with
    | zero => simp
    | succ N ih =>
      rw [Finset.sum_range_succ, ← ih, show 3 * (N + 1) = 3 * N + 3 by omega,
        Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ]
      have hm0 : (3 * N) % 3 = 0 := by omega
      have hm1 : (3 * N + 1) % 3 ≠ 0 := by omega
      have hm2 : (3 * N + 2) % 3 ≠ 0 := by omega
      have hd0 : d0 (3 * N) = 1 := by unfold d0; rw [if_pos hm0]
      have hd1 : d0 (3 * N + 1) = 2 := by unfold d0; rw [if_neg hm1]
      have hd2 : d0 (3 * N + 2) = 2 := by unfold d0; rw [if_neg hm2]
      rw [hd0, hd1, hd2]
      have hpow : (1 / 64 : ℝ) ^ (N + 1) = ((1 / 4 : ℝ) ^ (3 * N)) * (1 / 64 : ℝ) := by
        rw [pow_succ, show (1 / 64 : ℝ) ^ N = ((1 / 4 : ℝ) ^ 3) ^ N by norm_num, ← pow_mul]
      rw [hpow]
      set P : ℝ := (1 / 4 : ℝ) ^ (3 * N)
      have e1 : (1 / 4 : ℝ) ^ (3 * N + 1) = P * (1 / 4) := by rw [pow_succ]
      have e2 : (1 / 4 : ℝ) ^ (3 * N + 1 + 1) = P * (1 / 16) := by rw [pow_succ, e1]; ring
      have e3 : (1 / 4 : ℝ) ^ (3 * N + 2 + 1) = P * (1 / 64) := by
        rw [show 3 * N + 2 + 1 = 3 * N + 1 + 1 + 1 by omega, pow_succ, e2]; ring
      rw [e1, e2, e3]; ring
  exact tendsto_nhds_unique hlim1 (by convert hlim2 using 1; funext N; exact heq N)

lemma θ_sub_eq : θ - 26 / 63 = ∑' k : ℕ, dPert k * (1 / 4 : ℝ) ^ (k + 1) := by
  have hsum : θ = (∑' k : ℕ, d0 k * (1 / 4 : ℝ) ^ (k + 1)) +
      ∑' k : ℕ, dPert k * (1 / 4 : ℝ) ^ (k + 1) := by
    rw [← summable_d0.tsum_add summable_dPert]
    unfold θ d
    congr 1; funext k; ring
  rw [hsum, tsum_d0]; ring

lemma θ_approx : 0 < θ - 26 / 63 ∧ θ - 26 / 63 < 1 / 100000 := by
  rw [θ_sub_eq]
  constructor
  · have hpos : (0 : ℝ) < dPert 18 * (1 / 4 : ℝ) ^ (18 + 1) := by
      have h18 : dPert 18 = 1 := by
        unfold dPert
        rw [if_pos ⟨0, by norm_num [Nat.factorial]⟩]
      rw [h18]; positivity
    have hle := Summable.le_tsum summable_dPert 18
      (fun k _ => mul_nonneg (dPert_bounds k).1 (by positivity))
    linarith
  · have hsplit := summable_dPert.sum_add_tsum_nat_add 18
    have hzero : (∑ i ∈ Finset.range 18, dPert i * (1 / 4 : ℝ) ^ (i + 1)) = 0 := by
      refine Finset.sum_eq_zero (fun i hi => ?_)
      have hi18 : i < 18 := Finset.mem_range.mp hi
      have hno : ¬ ∃ m : ℕ, i = 3 * (m + 3).factorial := by
        rintro ⟨m, rfl⟩
        have hfac : 6 ≤ (m + 3).factorial := by
          have := Nat.factorial_le (show 3 ≤ m + 3 by omega)
          simpa [Nat.factorial] using this
        omega
      have hd : dPert i = 0 := by unfold dPert; rw [if_neg hno]
      rw [hd, zero_mul]
    rw [← hsplit, hzero, zero_add]
    have hsum18 : Summable (fun k : ℕ => dPert (k + 18) * (1 / 4 : ℝ) ^ (k + 18 + 1)) :=
      (summable_nat_add_iff 18).mpr summable_dPert
    have htail_le : (∑' k : ℕ, dPert (k + 18) * (1 / 4 : ℝ) ^ (k + 18 + 1)) ≤
        ∑' k : ℕ, (1 / 4 : ℝ) ^ 18 * (1 / 4 : ℝ) ^ (k + 1) := by
      refine hsum18.tsum_le_tsum ?_ (summable_geom4.mul_left ((1 / 4 : ℝ) ^ 18))
      intro k
      calc dPert (k + 18) * (1 / 4 : ℝ) ^ (k + 18 + 1)
          ≤ 1 * (1 / 4 : ℝ) ^ (k + 18 + 1) := mul_le_mul_of_nonneg_right (dPert_bounds _).2 (by positivity)
        _ = (1 / 4 : ℝ) ^ 18 * (1 / 4 : ℝ) ^ (k + 1) := by
            rw [one_mul, show k + 18 + 1 = 18 + (k + 1) by omega, pow_add]
    have heval : (∑' k : ℕ, (1 / 4 : ℝ) ^ 18 * (1 / 4 : ℝ) ^ (k + 1)) = (1 / 4 : ℝ) ^ 18 * (1 / 3) := by
      rw [tsum_mul_left, tsum_geom4]
    linarith [show (1 / 4 : ℝ) ^ 18 * (1 / 3) < 1 / 100000 by norm_num]

lemma θ_irrational : Irrational θ := by
  rintro ⟨r, hr⟩
  set a : ℤ := r.num
  set b : ℕ := r.den
  have hb_pos : 0 < b := r.pos
  have hq : θ = (a : ℝ) / (b : ℝ) := by rw [← hr, Rat.cast_def]
  set q : ℕ := 63 * b
  have hq_pos : 0 < q := by positivity
  set m : ℕ := q + 2
  obtain ⟨K, hK⟩ : ∃ K : ℕ, K = 3 * (m + 3).factorial + 1 := ⟨_, rfl⟩
  obtain ⟨K', hK'⟩ : ∃ K' : ℕ, K' = 3 * (m + 4).factorial := ⟨_, rfl⟩
  have hKK' : K ≤ K' := by
    have h1 : (m + 4).factorial = (m + 4) * (m + 3).factorial := Nat.factorial_succ (m + 3)
    have h2 : 1 ≤ (m + 3).factorial := Nat.factorial_pos _
    rw [hK, hK']; nlinarith
  have hgap : q + 2 ≤ K' - K + 1 := by
    have h1 : (m + 4).factorial = (m + 4) * (m + 3).factorial := Nat.factorial_succ (m + 3)
    have h2 : 1 ≤ (m + 3).factorial := Nat.factorial_pos _
    have hm : m = q + 2 := rfl
    have h3 : q + 2 + K ≤ K' + 1 := by rw [hK, hK']; nlinarith
    omega
  have hsplit := summable_dPert.sum_add_tsum_nat_add K
  set Sfin := ∑ i ∈ Finset.range K, dPert i * (1 / 4 : ℝ) ^ (i + 1)
  set Stail := ∑' k : ℕ, dPert (k + K) * (1 / 4 : ℝ) ^ (k + K + 1)
  have hε : θ - 26 / 63 = Sfin + Stail := by rw [θ_sub_eq, ← hsplit]
  have hqε : ∃ p : ℤ, (q : ℝ) * (4 : ℝ) ^ K * (θ - 26 / 63) = (p : ℝ) := by
    refine ⟨(63 * a - 26 * (b : ℤ)) * 4 ^ K, ?_⟩
    rw [hq]
    have hbr : (b : ℝ) ≠ 0 := by positivity
    dsimp [q]; push_cast; field_simp
  have hfin_int : ∃ M : ℤ, (q : ℝ) * (4 : ℝ) ^ K * Sfin = (M : ℝ) := by
    have hterm : ∀ i ∈ Finset.range K, ∃ c : ℤ, (4 : ℝ) ^ K * (dPert i * (1 / 4 : ℝ) ^ (i + 1)) = (c : ℝ) := by
      intro i hi
      have hiK : i + 1 ≤ K := Finset.mem_range.mp hi
      have hpow : (4 : ℝ) ^ K * (1 / 4 : ℝ) ^ (i + 1) = (4 : ℝ) ^ (K - (i + 1)) := by
        have h1 : (4 : ℝ) ^ K = (4 : ℝ) ^ (K - (i + 1)) * (4 : ℝ) ^ (i + 1) := by
          rw [← pow_add, Nat.sub_add_cancel hiK]
        rw [h1, mul_assoc, ← mul_pow]; norm_num
      unfold dPert
      split_ifs
      · refine ⟨(4 ^ (K - (i + 1)) : ℕ), ?_⟩; rw [one_mul, hpow]; push_cast; rfl
      · refine ⟨0, ?_⟩; simp
    choose g hg using hterm
    refine ⟨(q : ℤ) * ∑ i ∈ Finset.range K, if hi : i ∈ Finset.range K then g i hi else 0, ?_⟩
    rw [mul_assoc, Finset.mul_sum]
    push_cast
    congr 1
    refine Finset.sum_congr rfl (fun i hi => ?_)
    rw [dif_pos hi]
    exact hg i hi
  have hsumK : Summable (fun k : ℕ => dPert (k + K) * (1 / 4 : ℝ) ^ (k + K + 1)) :=
    summable_dPert_shift K
  have htail_pos : 0 < Stail := by
    have hK'mem : dPert (K' - K + K) = 1 := by
      have : K' - K + K = K' := Nat.sub_add_cancel hKK'
      rw [this, hK']; unfold dPert; rw [if_pos ⟨m + 1, rfl⟩]
    have hterm_pos : (0 : ℝ) < dPert (K' - K + K) * (1 / 4 : ℝ) ^ (K' - K + K + 1) := by
      rw [hK'mem]; positivity
    have hle := Summable.le_tsum hsumK (K' - K)
      (fun k _ => mul_nonneg (dPert_bounds _).1 (by positivity))
    linarith
  have htail_ub : Stail ≤ (1 / 4 : ℝ) ^ K' * (1 / 3) := by
    have hsplit2 := hsumK.sum_add_tsum_nat_add (K' - K)
    have hzero : (∑ i ∈ Finset.range (K' - K), dPert (i + K) * (1 / 4 : ℝ) ^ (i + K + 1)) = 0 := by
      refine Finset.sum_eq_zero (fun i hi => ?_)
      have hi1 : i + K < K' := by have := Finset.mem_range.mp hi; omega
      have hno : ¬ ∃ r : ℕ, i + K = 3 * (r + 3).factorial := by
        rintro ⟨r, hr⟩
        by_cases hrm : r ≤ m
        · have hf : (r + 3).factorial ≤ (m + 3).factorial := Nat.factorial_le (by omega)
          rw [hK] at hr; omega
        · have hf : (m + 4).factorial ≤ (r + 3).factorial := Nat.factorial_le (by omega)
          rw [hK'] at hi1; omega
      have hd : dPert (i + K) = 0 := by unfold dPert; rw [if_neg hno]
      rw [hd, zero_mul]
    have hSt : Stail = ∑' k : ℕ, dPert (k + K') * (1 / 4 : ℝ) ^ (k + K' + 1) := by
      dsimp [Stail]
      rw [← hsplit2, hzero, zero_add]
      congr 1; funext k
      have hk : k + (K' - K) + K = k + K' := by omega
      rw [hk]
    rw [hSt]
    have hsum_sub : Summable (fun k : ℕ => dPert (k + K') * (1 / 4 : ℝ) ^ (k + K' + 1)) :=
      summable_dPert_shift K'
    calc (∑' k : ℕ, dPert (k + K') * (1 / 4 : ℝ) ^ (k + K' + 1))
        ≤ ∑' k : ℕ, (1 / 4 : ℝ) ^ K' * (1 / 4 : ℝ) ^ (k + 1) := by
          refine hsum_sub.tsum_le_tsum ?_ (summable_geom4.mul_left ((1 / 4 : ℝ) ^ K'))
          intro k
          have hexp : k + K' + 1 = K' + (k + 1) := by omega
          rw [hexp, pow_add]
          calc dPert (k + K') * ((1 / 4 : ℝ) ^ K' * (1 / 4 : ℝ) ^ (k + 1))
              ≤ 1 * ((1 / 4 : ℝ) ^ K' * (1 / 4 : ℝ) ^ (k + 1)) :=
                mul_le_mul_of_nonneg_right (dPert_bounds _).2 (by positivity)
            _ = (1 / 4 : ℝ) ^ K' * (1 / 4 : ℝ) ^ (k + 1) := one_mul _
      _ = (1 / 4 : ℝ) ^ K' * (1 / 3) := by rw [tsum_mul_left, tsum_geom4]
  have hprod_lt : (q : ℝ) * (4 : ℝ) ^ K * Stail < 1 := by
    have h1 : (4 : ℝ) ^ K * (1 / 4 : ℝ) ^ K' = (1 / 4 : ℝ) ^ (K' - K) := by
      have : (1 / 4 : ℝ) ^ K' = (1 / 4 : ℝ) ^ K * (1 / 4 : ℝ) ^ (K' - K) := by
        rw [← pow_add, Nat.add_sub_cancel' hKK']
      rw [this, ← mul_assoc, ← mul_pow]; norm_num
    have h2 : (q : ℝ) * (4 : ℝ) ^ K * Stail ≤ (q : ℝ) * (1 / 4 : ℝ) ^ (K' - K) * (1 / 3) := by
      calc (q : ℝ) * (4 : ℝ) ^ K * Stail
          ≤ (q : ℝ) * (4 : ℝ) ^ K * ((1 / 4 : ℝ) ^ K' * (1 / 3)) :=
            mul_le_mul_of_nonneg_left htail_ub (by positivity)
        _ = (q : ℝ) * ((4 : ℝ) ^ K * (1 / 4 : ℝ) ^ K') * (1 / 3) := by ring
        _ = (q : ℝ) * (1 / 4 : ℝ) ^ (K' - K) * (1 / 3) := by rw [h1]
    have h4pow : (q : ℝ) < (4 : ℝ) ^ (K' - K) := by
      have hnat : q < 4 ^ (K' - K) := by
        calc q < q + 1 := by omega
          _ ≤ K' - K := by omega
          _ < 2 ^ (K' - K) := Nat.lt_two_pow_self
          _ ≤ 4 ^ (K' - K) := Nat.pow_le_pow_left (by omega) _
      exact_mod_cast hnat
    have h3 : (q : ℝ) * (1 / 4 : ℝ) ^ (K' - K) < 1 := by
      rw [one_div, inv_pow, ← div_eq_mul_inv, div_lt_one (by positivity)]
      exact h4pow
    linarith
  have hprod_pos : 0 < (q : ℝ) * (4 : ℝ) ^ K * Stail := by positivity
  obtain ⟨p, hp⟩ := hqε
  obtain ⟨M, hM⟩ := hfin_int
  have hdiff : ((p - M : ℤ) : ℝ) = (q : ℝ) * (4 : ℝ) ^ K * Stail := by
    push_cast; rw [← hp, ← hM, hε]; ring
  have h0lt : (0 : ℤ) < p - M := by
    have : ((0 : ℤ) : ℝ) < ((p - M : ℤ) : ℝ) := by rw [hdiff]; simpa using hprod_pos
    exact_mod_cast this
  have hlt1 : p - M < (1 : ℤ) := by
    have : ((p - M : ℤ) : ℝ) < ((1 : ℤ) : ℝ) := by rw [hdiff]; simpa using hprod_lt
    exact_mod_cast this
  omega

-- Part 2: Large n (n ≥ 7)
lemma rotationWord_take (α x : ℝ) (a b : ℕ) (hab : a ≤ b) :
    (rotationWord α x b).take a = rotationWord α x a := by
  unfold rotationWord
  rw [← List.map_take, List.take_range, Nat.min_eq_left hab]

lemma rotationWord_drop (α x : ℝ) (h : ℕ) :
    (rotationWord α x (2 * h)).drop h = rotationWord α (x + (h : ℝ) * α) h := by
  unfold rotationWord
  rw [← List.map_drop]
  apply List.ext_getElem
  · simp; omega
  · intro i hi1 hi2
    simp only [List.getElem_map, List.getElem_drop, List.getElem_range]
    have e1 : x + ((h + i + 1 : ℕ) : ℝ) * α = x + (h : ℝ) * α + ((i + 1 : ℕ) : ℝ) * α := by
      push_cast; ring
    have e2 : x + ((h + i : ℕ) : ℝ) * α = x + (h : ℝ) * α + (i : ℝ) * α := by
      push_cast; ring
    rw [e1, e2]

lemma rotationWord_eq_imp_floor_eq (α a b : ℝ) (h : ℕ)
    (heq : rotationWord α a h = rotationWord α b h) :
    ∀ k ≤ h, Int.floor (Int.fract a + (k : ℝ) * α) = Int.floor (Int.fract b + (k : ℝ) * α) := by
  have hstep : ∀ j < h,
      Int.floor (a + ((j + 1 : ℕ) : ℝ) * α) - Int.floor (a + (j : ℝ) * α) =
      Int.floor (b + ((j + 1 : ℕ) : ℝ) * α) - Int.floor (b + (j : ℝ) * α) := by
    intro j hj
    have hg := congrArg (fun l : List ℤ => l[j]?) heq
    simp [rotationWord, hj] at hg
    simpa [Nat.cast_add] using hg
  have hdiff : ∀ k ≤ h, Int.floor (a + (k : ℝ) * α) - Int.floor a =
      Int.floor (b + (k : ℝ) * α) - Int.floor b := by
    intro k hk
    induction k with
    | zero => simp
    | succ k ih =>
      have hk' : k ≤ h := by omega
      have h1 := ih hk'
      have h2 := hstep k (by omega)
      omega
  intro k hk
  have ha : Int.fract a + (k : ℝ) * α = (a + (k : ℝ) * α) + ((-Int.floor a : ℤ) : ℝ) := by
    unfold Int.fract; push_cast; ring
  have hb : Int.fract b + (k : ℝ) * α = (b + (k : ℝ) * α) + ((-Int.floor b : ℤ) : ℝ) := by
    unfold Int.fract; push_cast; ring
  rw [ha, hb, Int.floor_add_intCast, Int.floor_add_intCast]
  have := hdiff k hk
  omega

lemma close_of_floor_eq (r s : ℝ) (hr : 0 ≤ r ∧ r < 1) (hs : 0 ≤ s ∧ s < 1)
    (h : ℕ) (hh : 63 ≤ h)
    (hfl : ∀ k ≤ h, Int.floor (r + (k : ℝ) * θ) = Int.floor (s + (k : ℝ) * θ)) :
    |r - s| < 1 / 12 := by
  have key : ∀ u v : ℝ, (0 ≤ u ∧ u < 1) → (0 ≤ v ∧ v < 1) →
      (∀ k ≤ h, Int.floor (u + (k : ℝ) * θ) = Int.floor (v + (k : ℝ) * θ)) →
      v - u < 1 / 12 := by
    intro u v hu hv hfv
    by_contra hge
    push Not at hge
    have hε := θ_approx
    set t : ℕ := (Int.floor (63 * u)).toNat + 2
    have hfl_nn : 0 ≤ Int.floor (63 * u) := Int.floor_nonneg.mpr (by linarith)
    have htr : ((Int.floor (63 * u)).toNat : ℝ) = (Int.floor (63 * u) : ℝ) := by
      exact_mod_cast Int.toNat_of_nonneg hfl_nn
    have htu1 : u + 1 / 63 < (t : ℝ) / 63 := by
      have : 63 * u < (Int.floor (63 * u) : ℝ) + 1 := Int.lt_floor_add_one _
      dsimp [t]; push_cast; rw [htr]; linarith
    have htu2 : (t : ℝ) / 63 ≤ u + 2 / 63 := by
      have : (Int.floor (63 * u) : ℝ) ≤ 63 * u := Int.floor_le _
      dsimp [t]; push_cast; rw [htr]; linarith
    set k : ℕ := (17 * (63 - t % 63)) % 63
    have hk : k < 63 := Nat.mod_lt _ (by omega)
    have hdiv : 63 ∣ (k * 26 + t) := by
      have h1 : (k * 26 + t) % 63 = 0 := by
        dsimp [k]
        have : t % 63 < 63 := Nat.mod_lt t (by omega)
        omega
      exact Nat.dvd_of_mod_eq_zero h1
    obtain ⟨N, hN⟩ := hdiv
    have hNr : (k : ℝ) * (26 / 63 : ℝ) + (t : ℝ) / 63 = (N : ℝ) := by
      have hN' : ((k * 26 + t : ℕ) : ℝ) = ((63 * N : ℕ) : ℝ) := by exact_mod_cast hN
      push_cast at hN'; linarith
    have hu_lt : u + (k : ℝ) * θ < (N : ℝ) := by
      have hkr : (k : ℝ) ≤ 63 := by exact_mod_cast hk.le
      nlinarith
    have hv_ge : (N : ℝ) ≤ v + (k : ℝ) * θ := by
      have hkr : (0 : ℝ) ≤ (k : ℝ) := by positivity
      nlinarith
    have hfl_u : Int.floor (u + (k : ℝ) * θ) < (N : ℤ) := Int.floor_lt.mpr hu_lt
    have hfl_v : (N : ℤ) ≤ Int.floor (v + (k : ℝ) * θ) := Int.le_floor.mpr hv_ge
    have heq := hfv k (by omega)
    omega
  rw [abs_lt]
  constructor
  · linarith [key r s hr hs hfl]
  · linarith [key s r hs hr (fun k hk => (hfl k hk).symm)]

lemma no_bad_large (n : ℕ) (hn : 7 ≤ n) : ¬ HasBadWord θ n := by
  rintro ⟨x, y, -, hy⟩
  set h : ℕ := 2 ^ (n - 1)
  have h2n : 2 ^ n = 2 * h := by
    dsimp [h]
    conv_lhs => rw [show n = (n - 1) + 1 by omega, pow_succ]
    ring
  have hh : 63 ≤ h := by
    have : 2 ^ 6 ≤ 2 ^ (n - 1) := Nat.pow_le_pow_right (by omega) (by omega)
    dsimp [h]; omega
  have h1 : rotationWord θ x h = rotationWord θ (y + (h : ℝ) * θ) h := by
    have ht := congrArg (List.drop h) hy
    rw [h2n] at ht
    rw [rotationWord_drop] at ht
    have hlen : ((rotationWord θ x (2 * h)).drop h).length = h := by
      simp [rotationWord]; omega
    rw [List.drop_append, hlen, Nat.sub_self, List.drop_zero,
      List.drop_of_length_le hlen.le, List.nil_append,
      rotationWord_take θ x h (2 * h) (by omega)] at ht
    exact ht.symm
  have h2 : rotationWord θ y h = rotationWord θ (x + (h : ℝ) * θ) h := by
    have ht := congrArg (List.take h) hy
    rw [h2n] at ht
    rw [rotationWord_take θ y h (2 * h) (by omega)] at ht
    have hlen : ((rotationWord θ x (2 * h)).drop h).length = h := by
      simp [rotationWord]; omega
    rw [List.take_append_of_le_length (by omega), List.take_of_length_le (by omega),
      rotationWord_drop] at ht
    exact ht
  have hc1 := close_of_floor_eq (Int.fract x) (Int.fract (y + (h : ℝ) * θ))
    ⟨Int.fract_nonneg _, Int.fract_lt_one _⟩ ⟨Int.fract_nonneg _, Int.fract_lt_one _⟩
    h hh (rotationWord_eq_imp_floor_eq θ x (y + (h : ℝ) * θ) h h1)
  have hc2 := close_of_floor_eq (Int.fract y) (Int.fract (x + (h : ℝ) * θ))
    ⟨Int.fract_nonneg _, Int.fract_lt_one _⟩ ⟨Int.fract_nonneg _, Int.fract_lt_one _⟩
    h hh (rotationWord_eq_imp_floor_eq θ y (x + (h : ℝ) * θ) h h2)
  set M : ℤ := Int.floor (y + (h : ℝ) * θ) + Int.floor (x + (h : ℝ) * θ) - Int.floor x - Int.floor y
  have hsum : (Int.fract x - Int.fract (y + (h : ℝ) * θ)) +
      (Int.fract y - Int.fract (x + (h : ℝ) * θ)) = -((2 : ℝ) ^ n * θ - (M : ℝ)) := by
    have h2nr : ((2 : ℝ) ^ n) = 2 * (h : ℝ) := by exact_mod_cast h2n
    have f1 := Int.self_sub_floor x
    have f2 := Int.self_sub_floor y
    have f3 := Int.self_sub_floor (x + (h : ℝ) * θ)
    have f4 := Int.self_sub_floor (y + (h : ℝ) * θ)
    dsimp [M]; push_cast; rw [h2nr]; linarith
  have hlt : |(2 : ℝ) ^ n * θ - (M : ℝ)| < 1 / 6 := by
    have habs : |(2 : ℝ) ^ n * θ - (M : ℝ)| =
        |(Int.fract x - Int.fract (y + (h : ℝ) * θ)) +
          (Int.fract y - Int.fract (x + (h : ℝ) * θ))| := by
      rw [hsum, abs_neg]
    rw [habs]
    calc |(Int.fract x - Int.fract (y + (h : ℝ) * θ)) +
            (Int.fract y - Int.fract (x + (h : ℝ) * θ))|
        ≤ |Int.fract x - Int.fract (y + (h : ℝ) * θ)| +
            |Int.fract y - Int.fract (x + (h : ℝ) * θ)| := abs_add_le _ _
      _ < 1 / 12 + 1 / 12 := add_lt_add hc1 hc2
      _ = 1 / 6 := by norm_num
  linarith [dist_pow_two_mul_θ n M]

-- Part 3: Small n (2 ≤ n ≤ 6)
def stdWord (L q : ℕ) : List ℤ :=
  (List.range L).map fun j => (((q + 26 * (j + 1)) / 63 : ℕ) : ℤ) - (((q + 26 * j) / 63 : ℕ) : ℤ)

def f62Val (j : ℕ) : ℤ := (((62 + 26 * j) / 63 : ℕ) : ℤ) + if j = 63 then 1 else 0
def extra62 (L : ℕ) : List ℤ := (List.range L).map fun j => f62Val (j + 1) - f62Val j

def f36Val (j : ℕ) : ℤ := (((36 + 26 * j) / 63 : ℕ) : ℤ) + if j = 64 then 1 else 0
def extra36 (L : ℕ) : List ℤ := (List.range L).map fun j => f36Val (j + 1) - f36Val j

def allWords (L : ℕ) : List (List ℤ) :=
  ((List.range 63).map (stdWord L) ++ [extra62 L, extra36 L]).eraseDups

lemma floor_formula_le61 (u : ℝ) (q j : ℕ) (_hq : q < 63) (hj : j ≤ 64)
    (hu1 : (q : ℝ) / 63 ≤ u) (hu2 : u < ((q + 1 : ℕ) : ℝ) / 63)
    (hmod : (q + 26 * j) % 63 ≤ 61) :
    Int.floor (u + (j : ℝ) * θ) = (((q + 26 * j) / 63 : ℕ) : ℤ) := by
  have hε := θ_approx
  rw [Int.floor_eq_iff, Int.cast_natCast]
  have hdiv := Nat.div_add_mod (q + 26 * j) 63
  have hdivr : (63 : ℝ) * (((q + 26 * j) / 63 : ℕ) : ℝ) + (((q + 26 * j) % 63 : ℕ) : ℝ) =
      (q : ℝ) + 26 * (j : ℝ) := by exact_mod_cast hdiv
  have hmodr : (((q + 26 * j) % 63 : ℕ) : ℝ) ≤ 61 := by exact_mod_cast hmod
  have hmodnn : (0 : ℝ) ≤ (((q + 26 * j) % 63 : ℕ) : ℝ) := by positivity
  have hjr : (j : ℝ) ≤ 64 := by exact_mod_cast hj
  have hjnn : (0 : ℝ) ≤ (j : ℝ) := by positivity
  have hu2' : u < ((q : ℝ) + 1) / 63 := by simpa using hu2
  constructor <;> nlinarith

lemma floor_formula_eq62_lt (u : ℝ) (q j : ℕ) (_hj : j ≤ 64)
    (hu1 : (q : ℝ) / 63 ≤ u)
    (hcut : u < ((q + 1 : ℕ) : ℝ) / 63 - (j : ℝ) * (θ - 26 / 63))
    (hmod : (q + 26 * j) % 63 = 62) :
    Int.floor (u + (j : ℝ) * θ) = (((q + 26 * j) / 63 : ℕ) : ℤ) := by
  have hε := θ_approx
  rw [Int.floor_eq_iff, Int.cast_natCast]
  have hdiv := Nat.div_add_mod (q + 26 * j) 63
  have hdivr : (63 : ℝ) * (((q + 26 * j) / 63 : ℕ) : ℝ) + 62 = (q : ℝ) + 26 * (j : ℝ) := by
    rw [hmod] at hdiv; exact_mod_cast hdiv
  have hjnn : (0 : ℝ) ≤ (j : ℝ) := by positivity
  have hcut' : u < ((q : ℝ) + 1) / 63 - (j : ℝ) * (θ - 26 / 63) := by simpa using hcut
  constructor <;> nlinarith

lemma floor_formula_eq62_ge (u : ℝ) (q j : ℕ) (hj : j ≤ 64)
    (hu2 : u < ((q + 1 : ℕ) : ℝ) / 63)
    (hcut : ((q + 1 : ℕ) : ℝ) / 63 - (j : ℝ) * (θ - 26 / 63) ≤ u)
    (hmod : (q + 26 * j) % 63 = 62) :
    Int.floor (u + (j : ℝ) * θ) = (((q + 26 * j) / 63 : ℕ) : ℤ) + 1 := by
  have hε := θ_approx
  rw [Int.floor_eq_iff, Int.cast_add, Int.cast_natCast, Int.cast_one]
  have hdiv := Nat.div_add_mod (q + 26 * j) 63
  have hdivr : (63 : ℝ) * (((q + 26 * j) / 63 : ℕ) : ℝ) + 62 = (q : ℝ) + 26 * (j : ℝ) := by
    rw [hmod] at hdiv; exact_mod_cast hdiv
  have hjr : (j : ℝ) ≤ 64 := by exact_mod_cast hj
  have hu2' : u < ((q : ℝ) + 1) / 63 := by simpa using hu2
  have hcut' : ((q : ℝ) + 1) / 63 - (j : ℝ) * (θ - 26 / 63) ≤ u := by simpa using hcut
  constructor <;> nlinarith

lemma rotationWord_eq_fract (α x : ℝ) (L : ℕ) :
    rotationWord α x L = rotationWord α (Int.fract x) L := by
  unfold rotationWord
  congr 1; funext j
  have e1 : Int.fract x + ((j + 1 : ℕ) : ℝ) * α =
      (x + ((j + 1 : ℕ) : ℝ) * α) + ((-Int.floor x : ℤ) : ℝ) := by
    simp only [Int.fract]; push_cast; ring
  have e2 : Int.fract x + (j : ℝ) * α =
      (x + (j : ℝ) * α) + ((-Int.floor x : ℤ) : ℝ) := by
    simp only [Int.fract]; push_cast; ring
  rw [e1, e2, Int.floor_add_intCast, Int.floor_add_intCast]
  ring

lemma rotationWord_mem_allWords (x : ℝ) (L : ℕ) (hL : L ≤ 64) :
    rotationWord θ x L ∈ allWords L := by
  rw [rotationWord_eq_fract]
  set u := Int.fract x
  have hu0 : 0 ≤ u := Int.fract_nonneg x
  have hu1 : u < 1 := Int.fract_lt_one x
  generalize hq_def : (Int.floor (63 * u)).toNat = q
  have hfl_nn : 0 ≤ Int.floor (63 * u) := Int.floor_nonneg.mpr (by linarith)
  have hqr : (q : ℝ) = (Int.floor (63 * u) : ℝ) := by
    rw [← hq_def]; exact_mod_cast Int.toNat_of_nonneg hfl_nn
  have hq_lt : q < 63 := by
    have : Int.floor (63 * u) < (63 : ℤ) := Int.floor_lt.mpr (by push_cast; linarith)
    omega
  have hu_lo : (q : ℝ) / 63 ≤ u := by
    have := Int.floor_le (63 * u); linarith
  have hu_hi : u < ((q + 1 : ℕ) : ℝ) / 63 := by
    have := Int.lt_floor_add_one (63 * u); push_cast; linarith
  have hε := θ_approx
  have hmem_std : ∀ q' < 63, stdWord L q' ∈ allWords L := by
    intro q' hq'
    rw [allWords, List.mem_eraseDups]
    exact List.mem_append_left _ (List.mem_map.mpr ⟨q', List.mem_range.mpr hq', rfl⟩)
  have hmem_62 : extra62 L ∈ allWords L := by
    rw [allWords, List.mem_eraseDups]; exact List.mem_append_right _ (by simp)
  have hmem_36 : extra36 L ∈ allWords L := by
    rw [allWords, List.mem_eraseDups]; exact List.mem_append_right _ (by simp)
  by_cases hq62 : q = 62
  · subst hq62
    by_cases hcut : u < ((62 + 1 : ℕ) : ℝ) / 63 - (63 : ℝ) * (θ - 26 / 63)
    · suffices rotationWord θ u L = stdWord L 62 by rw [this]; exact hmem_std 62 (by omega)
      unfold rotationWord stdWord
      have hfl : ∀ j : ℕ, j ≤ 64 → Int.floor (u + (j : ℝ) * θ) = (((62 + 26 * j) / 63 : ℕ) : ℤ) := by
        intro j hj
        by_cases hm : (62 + 26 * j) % 63 = 62
        · have hj063 : j = 0 ∨ j = 63 := by omega
          rcases hj063 with rfl | rfl
          · exact floor_formula_eq62_lt u 62 0 (by omega) hu_lo (by push_cast; linarith) hm
          · exact floor_formula_eq62_lt u 62 63 (by omega) hu_lo hcut hm
        · exact floor_formula_le61 u 62 j (by omega) hj hu_lo hu_hi (by omega)
      refine List.map_congr_left (fun j hj => ?_)
      have hjL : j < L := List.mem_range.mp hj
      rw [hfl (j + 1) (by omega), hfl j (by omega)]
    · push Not at hcut
      suffices rotationWord θ u L = extra62 L by rw [this]; exact hmem_62
      unfold rotationWord extra62
      have hfl : ∀ j : ℕ, j ≤ 64 → Int.floor (u + (j : ℝ) * θ) = f62Val j := by
        intro j hj
        unfold f62Val
        by_cases hm : (62 + 26 * j) % 63 = 62
        · have hj063 : j = 0 ∨ j = 63 := by omega
          rcases hj063 with rfl | rfl
          · simp only [show (0 : ℕ) ≠ 63 by omega, ↓reduceIte, add_zero]
            exact floor_formula_eq62_lt u 62 0 (by omega) hu_lo (by push_cast; linarith) hm
          · simp only [↓reduceIte]
            exact floor_formula_eq62_ge u 62 63 (by omega) hu_hi hcut hm
        · have hjne : j ≠ 63 := by intro h; subst h; omega
          simp only [hjne, ↓reduceIte, add_zero]
          exact floor_formula_le61 u 62 j (by omega) hj hu_lo hu_hi (by omega)
      refine List.map_congr_left (fun j hj => ?_)
      have hjL : j < L := List.mem_range.mp hj
      rw [hfl (j + 1) (by omega), hfl j (by omega)]
  · by_cases hq36 : q = 36
    · subst hq36
      by_cases hcut1 : u < ((36 + 1 : ℕ) : ℝ) / 63 - (64 : ℝ) * (θ - 26 / 63)
      · suffices rotationWord θ u L = stdWord L 36 by rw [this]; exact hmem_std 36 (by omega)
        unfold rotationWord stdWord
        have hfl : ∀ j : ℕ, j ≤ 64 → Int.floor (u + (j : ℝ) * θ) = (((36 + 26 * j) / 63 : ℕ) : ℤ) := by
          intro j hj
          by_cases hm : (36 + 26 * j) % 63 = 62
          · have hj164 : j = 1 ∨ j = 64 := by omega
            rcases hj164 with rfl | rfl
            · exact floor_formula_eq62_lt u 36 1 (by omega) hu_lo (by push_cast at hcut1 ⊢; nlinarith) hm
            · exact floor_formula_eq62_lt u 36 64 (by omega) hu_lo hcut1 hm
          · exact floor_formula_le61 u 36 j (by omega) hj hu_lo hu_hi (by omega)
        refine List.map_congr_left (fun j hj => ?_)
        have hjL : j < L := List.mem_range.mp hj
        rw [hfl (j + 1) (by omega), hfl j (by omega)]
      · push Not at hcut1
        by_cases hcut2 : u < ((36 + 1 : ℕ) : ℝ) / 63 - (1 : ℝ) * (θ - 26 / 63)
        · suffices rotationWord θ u L = extra36 L by rw [this]; exact hmem_36
          unfold rotationWord extra36
          have hfl : ∀ j : ℕ, j ≤ 64 → Int.floor (u + (j : ℝ) * θ) = f36Val j := by
            intro j hj
            unfold f36Val
            by_cases hm : (36 + 26 * j) % 63 = 62
            · have hj164 : j = 1 ∨ j = 64 := by omega
              rcases hj164 with rfl | rfl
              · simp only [show (1 : ℕ) ≠ 64 by omega, ↓reduceIte, add_zero]
                exact floor_formula_eq62_lt u 36 1 (by omega) hu_lo (by simpa using hcut2) hm
              · simp only [↓reduceIte]
                exact floor_formula_eq62_ge u 36 64 (by omega) hu_hi hcut1 hm
            · have hjne : j ≠ 64 := by intro h; subst h; omega
              simp only [hjne, ↓reduceIte, add_zero]
              exact floor_formula_le61 u 36 j (by omega) hj hu_lo hu_hi (by omega)
          refine List.map_congr_left (fun j hj => ?_)
          have hjL : j < L := List.mem_range.mp hj
          rw [hfl (j + 1) (by omega), hfl j (by omega)]
        · push Not at hcut2
          suffices rotationWord θ u L = stdWord L 37 by rw [this]; exact hmem_std 37 (by omega)
          unfold rotationWord stdWord
          have hfl : ∀ j : ℕ, j ≤ 64 → Int.floor (u + (j : ℝ) * θ) = (((37 + 26 * j) / 63 : ℕ) : ℤ) := by
            intro j hj
            by_cases hm : (36 + 26 * j) % 63 = 62
            · have hadd : (37 + 26 * j) / 63 = (36 + 26 * j) / 63 + 1 := by omega
              rw [hadd]; push_cast
              have hj164 : j = 1 ∨ j = 64 := by omega
              rcases hj164 with rfl | rfl
              · exact floor_formula_eq62_ge u 36 1 (by omega) hu_hi (by simpa using hcut2) hm
              · exact floor_formula_eq62_ge u 36 64 (by omega) hu_hi hcut1 hm
            · have hsame : (37 + 26 * j) / 63 = (36 + 26 * j) / 63 := by omega
              rw [hsame]
              exact floor_formula_le61 u 36 j (by omega) hj hu_lo hu_hi (by omega)
          refine List.map_congr_left (fun j hj => ?_)
          have hjL : j < L := List.mem_range.mp hj
          rw [hfl (j + 1) (by omega), hfl j (by omega)]
    · set j0 : ℕ := ((62 - q) * 17) % 63
      have hj0_range : 2 ≤ j0 ∧ j0 < 63 := by
        have hlt : j0 < 63 := Nat.mod_lt _ (by omega)
        have hne0 : j0 ≠ 0 := by dsimp [j0]; omega
        have hne1 : j0 ≠ 1 := by dsimp [j0]; omega
        omega
      have hj0_uniq : ∀ j : ℕ, j ≤ 64 → (q + 26 * j) % 63 = 62 → j = j0 := by
        intro j hj hm
        dsimp [j0]; omega
      by_cases hcut : u < ((q + 1 : ℕ) : ℝ) / 63 - (j0 : ℝ) * (θ - 26 / 63)
      · suffices rotationWord θ u L = stdWord L q by rw [this]; exact hmem_std q hq_lt
        unfold rotationWord stdWord
        have hfl : ∀ j : ℕ, j ≤ 64 → Int.floor (u + (j : ℝ) * θ) = (((q + 26 * j) / 63 : ℕ) : ℤ) := by
          intro j hj
          by_cases hm : (q + 26 * j) % 63 = 62
          · have rfl_j := hj0_uniq j hj hm
            subst rfl_j
            exact floor_formula_eq62_lt u q j0 hj hu_lo hcut hm
          · exact floor_formula_le61 u q j hq_lt hj hu_lo hu_hi (by omega)
        refine List.map_congr_left (fun j hj => ?_)
        have hjL : j < L := List.mem_range.mp hj
        rw [hfl (j + 1) (by omega), hfl j (by omega)]
      · push Not at hcut
        suffices rotationWord θ u L = stdWord L (q + 1) by
          rw [this]; exact hmem_std (q + 1) (by omega)
        unfold rotationWord stdWord
        have hfl : ∀ j : ℕ, j ≤ 64 → Int.floor (u + (j : ℝ) * θ) = (((q + 1 + 26 * j) / 63 : ℕ) : ℤ) := by
          intro j hj
          by_cases hm : (q + 26 * j) % 63 = 62
          · have hadd : (q + 1 + 26 * j) / 63 = (q + 26 * j) / 63 + 1 := by omega
            rw [hadd]; push_cast
            have rfl_j := hj0_uniq j hj hm
            subst rfl_j
            exact floor_formula_eq62_ge u q j0 hj hu_hi hcut hm
          · have hsame : (q + 1 + 26 * j) / 63 = (q + 26 * j) / 63 := by omega
            rw [hsame]
            exact floor_formula_le61 u q j hq_lt hj hu_lo hu_hi (by omega)
        refine List.map_congr_left (fun j hj => ?_)
        have hjL : j < L := List.mem_range.mp hj
        rw [hfl (j + 1) (by omega), hfl j (by omega)]

def checkNoBad (n : ℕ) : Bool :=
  let L := 2 ^ n
  let h := 2 ^ (n - 1)
  let ws := allWords L
  ws.all fun w => w.take h == w.drop h || !(ws.contains (w.drop h ++ w.take h))

lemma checkNoBad_2 : checkNoBad 2 = true := by decide
lemma checkNoBad_3 : checkNoBad 3 = true := by decide
lemma checkNoBad_4 : checkNoBad 4 = true := by decide
lemma checkNoBad_5 : checkNoBad 5 = true := by decide
lemma checkNoBad_6 : checkNoBad 6 = true := by decide

lemma no_bad_of_check (n : ℕ) (hL : 2 ^ n ≤ 64) (hchk : checkNoBad n = true) :
    ¬ HasBadWord θ n := by
  rintro ⟨x, y, hne, hy⟩
  have hx := rotationWord_mem_allWords x (2 ^ n) hL
  have hy_mem := rotationWord_mem_allWords y (2 ^ n) hL
  rw [hy] at hy_mem
  unfold checkNoBad at hchk
  simp only [List.all_eq_true, Bool.or_eq_true, beq_iff_eq, Bool.not_eq_true',
    List.contains_eq_mem, decide_eq_false_iff_not] at hchk
  rcases hchk (rotationWord θ x (2 ^ n)) hx with h1 | h2
  · exact hne h1
  · exact h2 hy_mem

lemma main_proof : ∃ θ : ℝ, Irrational θ ∧ 0 < θ ∧ θ < 1 ∧
    ∀ n : ℕ, 2 ≤ n → ¬ HasBadWord θ n := by
  refine ⟨θ, θ_irrational, θ_bounds.1, θ_bounds.2, fun n hn => ?_⟩
  by_cases h7 : 7 ≤ n
  · exact no_bad_large n h7
  · interval_cases n
    · exact no_bad_of_check 2 (by norm_num) checkNoBad_2
    · exact no_bad_of_check 3 (by norm_num) checkNoBad_3
    · exact no_bad_of_check 4 (by norm_num) checkNoBad_4
    · exact no_bad_of_check 5 (by norm_num) checkNoBad_5
    · exact no_bad_of_check 6 (by norm_num) checkNoBad_6

end OMA_Proof_235269

theorem OMA.solution : type_of% @OMA.S_mo_235269.main := OMA_Proof_235269.main_proof

