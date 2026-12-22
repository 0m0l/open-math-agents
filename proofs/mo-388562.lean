import OMAStatements.S_mo_388562

-- Problem: Uniform occupation outside a ball for an SDE with locally Lipschitz drift
-- Upstream: formal-conjectures statements/mo-388562.lean:0 (declaration OMA.S_mo_388562.main)
-- Credit: @catyeo18

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped NNReal ENNReal BigOperators

namespace Mo388562Proof

/-! ### Section 1: Dyadic Schauder functions and Parseval identity -/

/-- Dyadic average of the indicator of `[0, u]` on `[m / 2^N, (m + 1) / 2^N]`. -/
def dyadicAvg (N m : ℕ) (u : ℝ) : ℝ :=
  max 0 (min 1 ((2 : ℝ) ^ N * u - (m : ℝ)))

/-- L^2-normalized Schauder tent function supported on `[m / 2^j, (m + 1) / 2^j]`. -/
noncomputable def schauder (j m : ℕ) (u : ℝ) : ℝ :=
  (Real.sqrt ((2 : ℝ) ^ j))⁻¹ * max 0 ((1 / 2 : ℝ) - |((2 : ℝ) ^ j * u - (m : ℝ)) - 1 / 2|)

lemma dyadicAvg_nonneg (N m : ℕ) (u : ℝ) : 0 ≤ dyadicAvg N m u := le_max_left _ _

lemma dyadicAvg_le_one (N m : ℕ) (u : ℝ) : dyadicAvg N m u ≤ 1 := by
  unfold dyadicAvg
  exact max_le zero_le_one (min_le_left _ _)

lemma dyadicAvg_zero_of_le (N m : ℕ) {u : ℝ} (hu : (2 : ℝ) ^ N * u ≤ m) :
    dyadicAvg N m u = 0 := by
  unfold dyadicAvg
  have h1 : (2 : ℝ) ^ N * u - m ≤ 0 := by linarith
  have h2 : min (1 : ℝ) ((2 : ℝ) ^ N * u - m) ≤ 0 := le_trans (min_le_right _ _) h1
  exact max_eq_left h2

lemma dyadicAvg_one_of_ge (N m : ℕ) {u : ℝ} (hu : (m : ℝ) + 1 ≤ (2 : ℝ) ^ N * u) :
    dyadicAvg N m u = 1 := by
  unfold dyadicAvg
  have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ N * u - m := by linarith
  rw [min_eq_left h1]
  exact max_eq_right zero_le_one

lemma dyadicAvg_split_add (j m : ℕ) (u : ℝ) :
    (dyadicAvg (j + 1) (2 * m) u + dyadicAvg (j + 1) (2 * m + 1) u) / 2 =
      dyadicAvg j m u := by
  unfold dyadicAvg
  set z : ℝ := (2 : ℝ) ^ j * u - (m : ℝ)
  have h1 : (2 : ℝ) ^ (j + 1) * u - ((2 * m : ℕ) : ℝ) = 2 * z := by
    push_cast; simp only [z]; ring
  have h2 : (2 : ℝ) ^ (j + 1) * u - ((2 * m + 1 : ℕ) : ℝ) = 2 * z - 1 := by
    push_cast; simp only [z]; ring
  rw [h1, h2]
  by_cases hz0 : z ≤ 0
  · have a1 : min (1 : ℝ) (2 * z) = 2 * z := min_eq_right (by linarith)
    have a2 : min (1 : ℝ) (2 * z - 1) = 2 * z - 1 := min_eq_right (by linarith)
    have a3 : min (1 : ℝ) z = z := min_eq_right (by linarith)
    rw [a1, a2, a3, max_eq_left (by linarith), max_eq_left (by linarith), max_eq_left hz0]
    ring
  · push Not at hz0
    by_cases hz1 : z ≤ 1 / 2
    · have a1 : min (1 : ℝ) (2 * z) = 2 * z := min_eq_right (by linarith)
      have a2 : min (1 : ℝ) (2 * z - 1) = 2 * z - 1 := min_eq_right (by linarith)
      have a3 : min (1 : ℝ) z = z := min_eq_right (by linarith)
      rw [a1, a2, a3, max_eq_right (by linarith), max_eq_left (by linarith),
        max_eq_right (by linarith)]
      ring
    · push Not at hz1
      by_cases hz2 : z ≤ 1
      · have a1 : min (1 : ℝ) (2 * z) = 1 := min_eq_left (by linarith)
        have a2 : min (1 : ℝ) (2 * z - 1) = 2 * z - 1 := min_eq_right (by linarith)
        have a3 : min (1 : ℝ) z = z := min_eq_right hz2
        rw [a1, a2, a3, max_eq_right zero_le_one, max_eq_right (by linarith),
          max_eq_right (by linarith)]
        ring
      · push Not at hz2
        have a1 : min (1 : ℝ) (2 * z) = 1 := min_eq_left (by linarith)
        have a2 : min (1 : ℝ) (2 * z - 1) = 1 := min_eq_left (by linarith)
        have a3 : min (1 : ℝ) z = 1 := min_eq_left (by linarith)
        rw [a1, a2, a3, max_eq_right zero_le_one]
        ring

lemma dyadicAvg_split_sub (j m : ℕ) (u : ℝ) :
    (dyadicAvg (j + 1) (2 * m) u - dyadicAvg (j + 1) (2 * m + 1) u) / 2 =
      Real.sqrt ((2 : ℝ) ^ j) * schauder j m u := by
  unfold dyadicAvg schauder
  have hsq : Real.sqrt ((2 : ℝ) ^ j) ≠ 0 := by positivity
  rw [← mul_assoc, mul_inv_cancel₀ hsq, one_mul]
  set z : ℝ := (2 : ℝ) ^ j * u - (m : ℝ)
  have h1 : (2 : ℝ) ^ (j + 1) * u - ((2 * m : ℕ) : ℝ) = 2 * z := by
    push_cast; simp only [z]; ring
  have h2 : (2 : ℝ) ^ (j + 1) * u - ((2 * m + 1 : ℕ) : ℝ) = 2 * z - 1 := by
    push_cast; simp only [z]; ring
  rw [h1, h2]
  by_cases hz0 : z ≤ 0
  · have a1 : min (1 : ℝ) (2 * z) = 2 * z := min_eq_right (by linarith)
    have a2 : min (1 : ℝ) (2 * z - 1) = 2 * z - 1 := min_eq_right (by linarith)
    have habs : |z - 1 / 2| = 1 / 2 - z := by rw [abs_of_nonpos (by linarith)]; ring
    rw [a1, a2, max_eq_left (by linarith), max_eq_left (by linarith), habs, max_eq_left (by linarith)]
    ring
  · push Not at hz0
    by_cases hz1 : z ≤ 1 / 2
    · have a1 : min (1 : ℝ) (2 * z) = 2 * z := min_eq_right (by linarith)
      have a2 : min (1 : ℝ) (2 * z - 1) = 2 * z - 1 := min_eq_right (by linarith)
      have habs : |z - 1 / 2| = 1 / 2 - z := by rw [abs_of_nonpos (by linarith)]; ring
      rw [a1, a2, max_eq_right (by linarith), max_eq_left (by linarith), habs,
        max_eq_right (by linarith)]
      ring
    · push Not at hz1
      by_cases hz2 : z ≤ 1
      · have a1 : min (1 : ℝ) (2 * z) = 1 := min_eq_left (by linarith)
        have a2 : min (1 : ℝ) (2 * z - 1) = 2 * z - 1 := min_eq_right (by linarith)
        have habs : |z - 1 / 2| = z - 1 / 2 := abs_of_nonneg (by linarith)
        rw [a1, a2, max_eq_right zero_le_one, max_eq_right (by linarith), habs,
          max_eq_right (by linarith)]
        ring
      · push Not at hz2
        have a1 : min (1 : ℝ) (2 * z) = 1 := min_eq_left (by linarith)
        have a2 : min (1 : ℝ) (2 * z - 1) = 1 := min_eq_left (by linarith)
        have habs : |z - 1 / 2| = z - 1 / 2 := abs_of_nonneg (by linarith)
        rw [a1, a2, max_eq_right zero_le_one, habs, max_eq_left (by linarith)]
        ring

lemma sum_range_two_mul {α : Type*} [AddCommMonoid α] (f : ℕ → α) (n : ℕ) :
    ∑ k ∈ Finset.range (2 * n), f k = ∑ m ∈ Finset.range n, (f (2 * m) + f (2 * m + 1)) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h1 : 2 * (n + 1) = 2 * n + 1 + 1 := by omega
    rw [h1, Finset.sum_range_succ, Finset.sum_range_succ, ih, Finset.sum_range_succ, add_assoc]

lemma dyadic_inner_step (j : ℕ) (u v : ℝ) :
    ((2 : ℝ) ^ (j + 1))⁻¹ *
        ∑ k ∈ Finset.range (2 ^ (j + 1)), dyadicAvg (j + 1) k u * dyadicAvg (j + 1) k v -
      ((2 : ℝ) ^ j)⁻¹ *
        ∑ m ∈ Finset.range (2 ^ j), dyadicAvg j m u * dyadicAvg j m v =
      ∑ m ∈ Finset.range (2 ^ j), schauder j m u * schauder j m v := by
  have hpow : 2 ^ (j + 1) = 2 * 2 ^ j := by ring
  rw [hpow, sum_range_two_mul]
  have h2j : (0 : ℝ) < (2 : ℝ) ^ j := by positivity
  have hterm : ∀ m : ℕ,
      ((2 : ℝ) ^ (j + 1))⁻¹ *
          (dyadicAvg (j + 1) (2 * m) u * dyadicAvg (j + 1) (2 * m) v +
            dyadicAvg (j + 1) (2 * m + 1) u * dyadicAvg (j + 1) (2 * m + 1) v) -
        ((2 : ℝ) ^ j)⁻¹ * (dyadicAvg j m u * dyadicAvg j m v) =
      schauder j m u * schauder j m v := by
    intro m
    have hadd_u := dyadicAvg_split_add j m u
    have hadd_v := dyadicAvg_split_add j m v
    have hsub_u := dyadicAvg_split_sub j m u
    have hsub_v := dyadicAvg_split_sub j m v
    have hsq : Real.sqrt ((2 : ℝ) ^ j) * Real.sqrt ((2 : ℝ) ^ j) = (2 : ℝ) ^ j :=
      Real.mul_self_sqrt h2j.le
    have hpol :
        (dyadicAvg (j + 1) (2 * m) u * dyadicAvg (j + 1) (2 * m) v +
          dyadicAvg (j + 1) (2 * m + 1) u * dyadicAvg (j + 1) (2 * m + 1) v) / 2 -
        dyadicAvg j m u * dyadicAvg j m v =
        (2 : ℝ) ^ j * (schauder j m u * schauder j m v) := by
      rw [← hadd_u, ← hadd_v]
      have hsub_prod :
          ((dyadicAvg (j + 1) (2 * m) u - dyadicAvg (j + 1) (2 * m + 1) u) / 2) *
          ((dyadicAvg (j + 1) (2 * m) v - dyadicAvg (j + 1) (2 * m + 1) v) / 2) =
          (2 : ℝ) ^ j * (schauder j m u * schauder j m v) := by
        rw [hsub_u, hsub_v]
        calc Real.sqrt ((2 : ℝ) ^ j) * schauder j m u *
              (Real.sqrt ((2 : ℝ) ^ j) * schauder j m v)
            = (Real.sqrt ((2 : ℝ) ^ j) * Real.sqrt ((2 : ℝ) ^ j)) *
              (schauder j m u * schauder j m v) := by ring
          _ = (2 : ℝ) ^ j * (schauder j m u * schauder j m v) := by rw [hsq]
      linarith
    have hinv : ((2 : ℝ) ^ (j + 1))⁻¹ = ((2 : ℝ) ^ j)⁻¹ / 2 := by
      rw [pow_succ, mul_inv]; ring
    rw [hinv]
    calc ((2 : ℝ) ^ j)⁻¹ / 2 *
          (dyadicAvg (j + 1) (2 * m) u * dyadicAvg (j + 1) (2 * m) v +
            dyadicAvg (j + 1) (2 * m + 1) u * dyadicAvg (j + 1) (2 * m + 1) v) -
          ((2 : ℝ) ^ j)⁻¹ * (dyadicAvg j m u * dyadicAvg j m v)
        = ((2 : ℝ) ^ j)⁻¹ *
          ((dyadicAvg (j + 1) (2 * m) u * dyadicAvg (j + 1) (2 * m) v +
            dyadicAvg (j + 1) (2 * m + 1) u * dyadicAvg (j + 1) (2 * m + 1) v) / 2 -
            dyadicAvg j m u * dyadicAvg j m v) := by ring
      _ = ((2 : ℝ) ^ j)⁻¹ * ((2 : ℝ) ^ j * (schauder j m u * schauder j m v)) := by rw [hpol]
      _ = schauder j m u * schauder j m v := by
            rw [← mul_assoc, inv_mul_cancel₀ h2j.ne', one_mul]
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun m _ => hterm m

lemma parseval_partial (N : ℕ) {u v : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1)
    (hv0 : 0 ≤ v) (hv1 : v ≤ 1) :
    u * v + ∑ j ∈ Finset.range N, ∑ m ∈ Finset.range (2 ^ j), schauder j m u * schauder j m v =
      ((2 : ℝ) ^ N)⁻¹ * ∑ m ∈ Finset.range (2 ^ N), dyadicAvg N m u * dyadicAvg N m v := by
  induction N with
  | zero =>
    simp only [Finset.range_zero, Finset.sum_empty, add_zero, pow_zero, inv_one, one_mul,
      Finset.range_one, Finset.sum_singleton]
    unfold dyadicAvg
    simp only [pow_zero, one_mul, Nat.cast_zero, sub_zero, min_eq_right hu1, min_eq_right hv1,
      max_eq_right hu0, max_eq_right hv0]
  | succ N ih =>
    rw [Finset.sum_range_succ, ← add_assoc, ih]
    linarith [dyadic_inner_step N u v]

lemma parseval_tendsto {u v : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1)
    (hv0 : 0 ≤ v) (hv1 : v ≤ 1) :
    Tendsto (fun N => u * v +
        ∑ j ∈ Finset.range N, ∑ m ∈ Finset.range (2 ^ j), schauder j m u * schauder j m v)
      atTop (𝓝 (min u v)) := by
  suffices h : ∀ {a b : ℝ}, 0 ≤ a → a ≤ b → b ≤ 1 →
      Tendsto (fun N => a * b +
        ∑ j ∈ Finset.range N, ∑ m ∈ Finset.range (2 ^ j), schauder j m a * schauder j m b)
      atTop (𝓝 a) by
    rcases le_total u v with huv | hvu
    · rw [min_eq_left huv]; exact h hu0 huv hv1
    · rw [min_eq_right hvu]
      have hsymm := h hv0 hvu hu1
      refine hsymm.congr fun N => ?_
      congr 1
      · ring
      · refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun m _ => by ring
  intro a b ha0 hab hb1
  have h1 : ∀ N : ℕ,
      |a * b + ∑ j ∈ Finset.range N, ∑ m ∈ Finset.range (2 ^ j), schauder j m a * schauder j m b - a| ≤
        ((2 : ℝ) ^ N)⁻¹ := by
    intro N
    rw [parseval_partial N ha0 (hab.trans hb1) (ha0.trans hab) hb1]
    set k : ℕ := ⌊(2 : ℝ) ^ N * a⌋₊
    have h2N : (0 : ℝ) < (2 : ℝ) ^ N := by positivity
    have hk_le : (k : ℝ) ≤ (2 : ℝ) ^ N * a := Nat.floor_le (by positivity)
    have hlt_k1 : (2 : ℝ) ^ N * a < (k : ℝ) + 1 := Nat.lt_floor_add_one _
    have hk_bound : k ≤ 2 ^ N := by
      have : (k : ℝ) ≤ ((2 ^ N : ℕ) : ℝ) := by
        push_cast
        nlinarith [hab.trans hb1]
      exact_mod_cast this
    have hsum_ge : (k : ℝ) ≤ ∑ m ∈ Finset.range (2 ^ N), dyadicAvg N m a * dyadicAvg N m b := by
      have hsub : Finset.range k ⊆ Finset.range (2 ^ N) := Finset.range_mono hk_bound
      have hle := Finset.sum_le_sum_of_subset_of_nonneg hsub (fun m _ _ =>
        mul_nonneg (dyadicAvg_nonneg N m a) (dyadicAvg_nonneg N m b))
      have heq : ∑ m ∈ Finset.range k, dyadicAvg N m a * dyadicAvg N m b = (k : ℝ) := by
        have hterm : ∀ m ∈ Finset.range k, dyadicAvg N m a * dyadicAvg N m b = 1 := by
          intro m hm
          have hmk : m + 1 ≤ k := Finset.mem_range.mp hm
          have hmk' : (m : ℝ) + 1 ≤ (k : ℝ) := by exact_mod_cast hmk
          rw [dyadicAvg_one_of_ge N m (hmk'.trans hk_le),
            dyadicAvg_one_of_ge N m (hmk'.trans (hk_le.trans (by nlinarith)))]
          ring
        rw [Finset.sum_congr rfl hterm, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
      linarith
    have hsum_le : ∑ m ∈ Finset.range (2 ^ N), dyadicAvg N m a * dyadicAvg N m b ≤ (k : ℝ) + 1 := by
      have hterm : ∀ m ∈ Finset.range (2 ^ N),
          dyadicAvg N m a * dyadicAvg N m b ≤ if m < k + 1 then (1 : ℝ) else 0 := by
        intro m _
        split_ifs with hm
        · exact mul_le_one₀ (dyadicAvg_le_one N m a) (dyadicAvg_nonneg N m b) (dyadicAvg_le_one N m b)
        · push Not at hm
          have hm' : (k : ℝ) + 1 ≤ (m : ℝ) := by exact_mod_cast hm
          rw [dyadicAvg_zero_of_le N m (le_of_lt (hlt_k1.trans_le hm')), zero_mul]
      calc ∑ m ∈ Finset.range (2 ^ N), dyadicAvg N m a * dyadicAvg N m b
          ≤ ∑ m ∈ Finset.range (2 ^ N), if m < k + 1 then (1 : ℝ) else 0 :=
            Finset.sum_le_sum hterm
        _ ≤ ∑ m ∈ Finset.range (k + 1), (1 : ℝ) := by
            rw [← Finset.sum_filter]
            refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => zero_le_one)
            intro m hm
            exact Finset.mem_range.mpr (Finset.mem_filter.mp hm).2
        _ = (k : ℝ) + 1 := by
            rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]; push_cast; ring
    rw [abs_le]
    have hinv_pos : 0 < ((2 : ℝ) ^ N)⁻¹ := inv_pos.mpr h2N
    constructor
    · have : a - ((2 : ℝ) ^ N)⁻¹ ≤ ((2 : ℝ) ^ N)⁻¹ * (k : ℝ) := by
        rw [sub_le_iff_le_add]
        have := mul_le_mul_of_nonneg_left hlt_k1.le hinv_pos.le
        rw [inv_mul_cancel_left₀ h2N.ne', mul_add, mul_one] at this
        linarith
      nlinarith
    · have : ((2 : ℝ) ^ N)⁻¹ * ((k : ℝ) + 1) ≤ a + ((2 : ℝ) ^ N)⁻¹ := by
        have := mul_le_mul_of_nonneg_left hk_le hinv_pos.le
        rw [inv_mul_cancel_left₀ h2N.ne'] at this
        linarith
      nlinarith
  have hzero : Tendsto (fun N : ℕ => ((2 : ℝ) ^ N)⁻¹) atTop (𝓝 0) := by
    have : (fun N : ℕ => ((2 : ℝ) ^ N)⁻¹) = fun N => (1 / 2 : ℝ) ^ N := by
      ext N; rw [one_div, inv_pow]
    rw [this]
    exact tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) (by norm_num)
  have hsqz : Tendsto (fun N => a * b +
      ∑ j ∈ Finset.range N, ∑ m ∈ Finset.range (2 ^ j), schauder j m a * schauder j m b - a)
      atTop (𝓝 0) :=
    squeeze_zero_norm (fun N => by simpa [Real.norm_eq_abs] using h1 N) hzero
  have hadd := hsqz.add_const a
  rw [zero_add] at hadd
  exact hadd.congr (fun N => by ring)

lemma schauder_nonneg (j m : ℕ) (u : ℝ) : 0 ≤ schauder j m u :=
  mul_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _)) (le_max_left _ _)

lemma schauder_le (j m : ℕ) (u : ℝ) :
    schauder j m u ≤ (Real.sqrt ((2 : ℝ) ^ j))⁻¹ * (1 / 2) := by
  unfold schauder
  refine mul_le_mul_of_nonneg_left (max_le (by norm_num) ?_) (inv_nonneg.mpr (Real.sqrt_nonneg _))
  linarith [abs_nonneg (((2 : ℝ) ^ j * u - (m : ℝ)) - 1 / 2)]

lemma schauder_continuous (j m : ℕ) : Continuous (schauder j m) := by
  unfold schauder
  fun_prop

lemma schauder_eq_zero_of_le (j m : ℕ) {u : ℝ} (hu : (2 : ℝ) ^ j * u ≤ m) :
    schauder j m u = 0 := by
  unfold schauder
  have habs : (1 / 2 : ℝ) ≤ |((2 : ℝ) ^ j * u - (m : ℝ)) - 1 / 2| := by
    rw [abs_of_nonpos (by linarith)]; linarith
  rw [max_eq_left (by linarith), mul_zero]

lemma schauder_eq_zero_of_ge (j m : ℕ) {u : ℝ} (hu : (m : ℝ) + 1 ≤ (2 : ℝ) ^ j * u) :
    schauder j m u = 0 := by
  unfold schauder
  have habs : (1 / 2 : ℝ) ≤ |((2 : ℝ) ^ j * u - (m : ℝ)) - 1 / 2| := by
    rw [abs_of_nonneg (by linarith)]; linarith
  rw [max_eq_left (by linarith), mul_zero]

lemma schauder_at_zero (j m : ℕ) : schauder j m 0 = 0 :=
  schauder_eq_zero_of_le j m (by simp)

lemma schauder_at_one (j m : ℕ) (hm : m < 2 ^ j) : schauder j m 1 = 0 := by
  refine schauder_eq_zero_of_ge j m ?_
  have : m + 1 ≤ 2 ^ j := hm
  have h' : (m : ℝ) + 1 ≤ ((2 ^ j : ℕ) : ℝ) := by exact_mod_cast this
  simpa using h'

lemma schauder_unique_support (j : ℕ) (u : ℝ) {m₁ m₂ : ℕ}
    (h1 : schauder j m₁ u ≠ 0) (h2 : schauder j m₂ u ≠ 0) : m₁ = m₂ := by
  have hm1_lt : (m₁ : ℝ) < (2 : ℝ) ^ j * u := by
    by_contra hc; push Not at hc; exact h1 (schauder_eq_zero_of_le j m₁ hc)
  have hm1_gt : (2 : ℝ) ^ j * u < (m₁ : ℝ) + 1 := by
    by_contra hc; push Not at hc; exact h1 (schauder_eq_zero_of_ge j m₁ hc)
  have hm2_lt : (m₂ : ℝ) < (2 : ℝ) ^ j * u := by
    by_contra hc; push Not at hc; exact h2 (schauder_eq_zero_of_le j m₂ hc)
  have hm2_gt : (2 : ℝ) ^ j * u < (m₂ : ℝ) + 1 := by
    by_contra hc; push Not at hc; exact h2 (schauder_eq_zero_of_ge j m₂ hc)
  have h12 : (m₁ : ℝ) < (m₂ : ℝ) + 1 := hm1_lt.trans hm2_gt
  have h21 : (m₂ : ℝ) < (m₁ : ℝ) + 1 := hm2_lt.trans hm1_gt
  have h12' : m₁ < m₂ + 1 := by exact_mod_cast h12
  have h21' : m₂ < m₁ + 1 := by exact_mod_cast h21
  omega

lemma abs_sum_schauder_le (j : ℕ) (c : ℕ → ℝ) (M : ℝ) (hM : 0 ≤ M)
    (hc : ∀ m < 2 ^ j, |c m| ≤ M) (u : ℝ) :
    |∑ m ∈ Finset.range (2 ^ j), c m * schauder j m u| ≤
      M * ((Real.sqrt ((2 : ℝ) ^ j))⁻¹ * (1 / 2)) := by
  by_cases hex : ∃ m ∈ Finset.range (2 ^ j), schauder j m u ≠ 0
  · obtain ⟨m₀, hm₀, hne⟩ := hex
    have hsum : ∑ m ∈ Finset.range (2 ^ j), c m * schauder j m u = c m₀ * schauder j m₀ u := by
      refine Finset.sum_eq_single m₀ ?_ (fun h => absurd hm₀ h)
      intro m _ hne_m
      by_cases hs : schauder j m u = 0
      · simp [hs]
      · exact absurd (schauder_unique_support j u hs hne) hne_m
    rw [hsum, abs_mul, abs_of_nonneg (schauder_nonneg j m₀ u)]
    exact mul_le_mul (hc m₀ (Finset.mem_range.mp hm₀)) (schauder_le j m₀ u)
      (schauder_nonneg j m₀ u) hM
  · push Not at hex
    have hsum : ∑ m ∈ Finset.range (2 ^ j), c m * schauder j m u = 0 :=
      Finset.sum_eq_zero fun m hm => by rw [hex m hm, mul_zero]
    rw [hsum, abs_zero]
    positivity

/-! ### Section 2: Levy-Ciesielski construction of real Brownian motion -/

/-- Index type for independent standard Gaussians:
`(k, 0, 0)` is the linear increment on `[k, k+1]`,
`(k, j + 1, m)` (for `m < 2^j`) is the Schauder coefficient. -/
abbrev GIdx := ℕ × ℕ × ℕ

/-- Canonical probability space for Levy-Ciesielski Brownian motion. -/
abbrev LCΩ := GIdx → ℝ

/-- Infinite product of standard real Gaussian measures on `LCΩ`. -/
noncomputable def LCP : Measure LCΩ :=
  Measure.infinitePi (fun _ : GIdx => gaussianReal 0 1)

instance : IsProbabilityMeasure LCP := by
  unfold LCP
  infer_instance

lemma lc_eval_hasLaw (i : GIdx) :
    HasLaw (fun ω : LCΩ => ω i) (gaussianReal 0 1) LCP where
  aemeasurable := (measurable_pi_apply i).aemeasurable
  map_eq := by
    unfold LCP
    exact (measurePreserving_eval_infinitePi (fun _ : GIdx => gaussianReal 0 1) i).map_eq

lemma lc_eval_iIndepFun : iIndepFun (fun (i : GIdx) (ω : LCΩ) => ω i) LCP := by
  rw [iIndepFun_iff_map_fun_eq_infinitePi_map (fun i => measurable_pi_apply i)]
  have hmap : LCP.map (fun ω i => ω i) = LCP := Measure.map_id
  rw [hmap]
  unfold LCP
  congr 1
  funext i
  exact ((measurePreserving_eval_infinitePi (fun _ : GIdx => gaussianReal 0 1) i).map_eq).symm

/-- Tail bound for a standard Gaussian via its moment generating function. -/
lemma gaussianReal_abs_gt_le (r : ℝ) :
    gaussianReal 0 1 {x : ℝ | r < |x|} ≤ ENNReal.ofReal (2 * Real.exp (1 / 2) * Real.exp (-r)) := by
  have hsub : {x : ℝ | r < |x|} ⊆ {x : ℝ | Real.exp r ≤ Real.exp x} ∪
      {x : ℝ | Real.exp r ≤ Real.exp (-x)} := by
    intro x hx
    simp only [mem_ofPred_eq] at hx ⊢
    rcases lt_or_ge x 0 with hx0 | hx0
    · right
      rw [abs_of_neg hx0] at hx
      exact Real.exp_le_exp.mpr hx.le
    · left
      rw [abs_of_nonneg hx0] at hx
      exact Real.exp_le_exp.mpr hx.le
  have h1 : gaussianReal 0 1 {x : ℝ | Real.exp r ≤ Real.exp x} ≤
      ENNReal.ofReal (Real.exp (1 / 2) * Real.exp (-r)) := by
    have hmgf : ∫ x, Real.exp (1 * x) ∂(gaussianReal 0 1) = Real.exp (1 / 2) := by
      have := congrFun (mgf_id_gaussianReal (μ := (0 : ℝ)) (v := (1 : ℝ≥0))) 1
      simpa [mgf] using this
    have hint : Integrable (fun x => Real.exp (1 * x)) (gaussianReal 0 1) :=
      integrable_exp_mul_gaussianReal 1
    have hmarkov := mul_meas_ge_le_integral_of_nonneg
      (ae_of_all _ fun x => (Real.exp_pos (1 * x)).le) hint (Real.exp r)
    have hle : (gaussianReal 0 1).real {x : ℝ | Real.exp r ≤ Real.exp x} ≤
        Real.exp (1 / 2) * Real.exp (-r) := by
      have hset : {x : ℝ | Real.exp r ≤ Real.exp x} = {x : ℝ | Real.exp r ≤ Real.exp (1 * x)} := by
        ext x; simp
      rw [hset]
      have hpos : 0 < Real.exp r := Real.exp_pos r
      have h2 : Real.exp r * (gaussianReal 0 1).real {x | Real.exp r ≤ Real.exp (1 * x)} ≤
          Real.exp (1 / 2) := by
        linarith
      rw [Real.exp_neg]
      calc (gaussianReal 0 1).real {x | Real.exp r ≤ Real.exp (1 * x)}
          = (Real.exp r)⁻¹ * (Real.exp r *
              (gaussianReal 0 1).real {x | Real.exp r ≤ Real.exp (1 * x)}) := by
            field_simp [hpos.ne']
        _ ≤ (Real.exp r)⁻¹ * Real.exp (1 / 2) :=
            mul_le_mul_of_nonneg_left h2 (inv_nonneg.mpr hpos.le)
        _ = Real.exp (1 / 2) * (Real.exp r)⁻¹ := mul_comm _ _
    rw [← ENNReal.ofReal_toReal (measure_ne_top (gaussianReal 0 1) _)]
    exact ENNReal.ofReal_le_ofReal hle
  have h2 : gaussianReal 0 1 {x : ℝ | Real.exp r ≤ Real.exp (-x)} ≤
      ENNReal.ofReal (Real.exp (1 / 2) * Real.exp (-r)) := by
    have hmgf : ∫ x, Real.exp ((-1) * x) ∂(gaussianReal 0 1) = Real.exp (1 / 2) := by
      have := congrFun (mgf_id_gaussianReal (μ := (0 : ℝ)) (v := (1 : ℝ≥0))) (-1)
      simpa [mgf] using this
    have hint : Integrable (fun x => Real.exp ((-1) * x)) (gaussianReal 0 1) :=
      integrable_exp_mul_gaussianReal (-1)
    have hmarkov := mul_meas_ge_le_integral_of_nonneg
      (ae_of_all _ fun x => (Real.exp_pos ((-1) * x)).le) hint (Real.exp r)
    have hle : (gaussianReal 0 1).real {x : ℝ | Real.exp r ≤ Real.exp (-x)} ≤
        Real.exp (1 / 2) * Real.exp (-r) := by
      have hset : {x : ℝ | Real.exp r ≤ Real.exp (-x)} =
          {x : ℝ | Real.exp r ≤ Real.exp ((-1) * x)} := by
        ext x; simp
      rw [hset]
      have hpos : 0 < Real.exp r := Real.exp_pos r
      have h2' : Real.exp r * (gaussianReal 0 1).real {x | Real.exp r ≤ Real.exp ((-1) * x)} ≤
          Real.exp (1 / 2) := by
        linarith
      rw [Real.exp_neg]
      calc (gaussianReal 0 1).real {x | Real.exp r ≤ Real.exp ((-1) * x)}
          = (Real.exp r)⁻¹ * (Real.exp r *
              (gaussianReal 0 1).real {x | Real.exp r ≤ Real.exp ((-1) * x)}) := by
            field_simp [hpos.ne']
        _ ≤ (Real.exp r)⁻¹ * Real.exp (1 / 2) :=
            mul_le_mul_of_nonneg_left h2' (inv_nonneg.mpr hpos.le)
        _ = Real.exp (1 / 2) * (Real.exp r)⁻¹ := mul_comm _ _
    rw [← ENNReal.ofReal_toReal (measure_ne_top (gaussianReal 0 1) _)]
    exact ENNReal.ofReal_le_ofReal hle
  calc gaussianReal 0 1 {x : ℝ | r < |x|}
      ≤ gaussianReal 0 1 ({x : ℝ | Real.exp r ≤ Real.exp x} ∪
          {x : ℝ | Real.exp r ≤ Real.exp (-x)}) := measure_mono hsub
    _ ≤ gaussianReal 0 1 {x : ℝ | Real.exp r ≤ Real.exp x} +
          gaussianReal 0 1 {x : ℝ | Real.exp r ≤ Real.exp (-x)} := measure_union_le _ _
    _ ≤ ENNReal.ofReal (Real.exp (1 / 2) * Real.exp (-r)) +
          ENNReal.ofReal (Real.exp (1 / 2) * Real.exp (-r)) := add_le_add h1 h2
    _ = ENNReal.ofReal (2 * Real.exp (1 / 2) * Real.exp (-r)) := by
          rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
          congr 1; ring

/-- The full-measure event on which every block's Schauder coefficients grow at most linearly. -/
def LCGood : Set LCΩ :=
  {ω | ∀ k : ℕ, ∃ J : ℕ, ∀ j ≥ J, ∀ m < 2 ^ j, |ω (k, j + 1, m)| ≤ (j : ℝ)}

lemma lc_good_ae : ∀ᵐ ω ∂LCP, ω ∈ LCGood := by
  change ∀ᵐ ω ∂LCP, ∀ k : ℕ, ∃ J : ℕ, ∀ j ≥ J, ∀ m < 2 ^ j, |ω (k, j + 1, m)| ≤ (j : ℝ)
  rw [ae_all_iff]
  intro k
  let E : ℕ → Set LCΩ := fun j => ⋃ m ∈ Finset.range (2 ^ j), {ω | (j : ℝ) < |ω (k, j + 1, m)|}
  have hsum_ne_top : (∑' j : ℕ, LCP (E j)) ≠ ⊤ := by
    have hbound : ∀ j : ℕ, LCP (E j) ≤
        ENNReal.ofReal (2 * Real.exp (1 / 2) * (2 / Real.exp 1) ^ j) := by
      intro j
      calc LCP (E j)
          ≤ ∑ m ∈ Finset.range (2 ^ j), LCP {ω | (j : ℝ) < |ω (k, j + 1, m)|} :=
            measure_biUnion_finset_le _ _
        _ ≤ ∑ _m ∈ Finset.range (2 ^ j),
              ENNReal.ofReal (2 * Real.exp (1 / 2) * Real.exp (-(j : ℝ))) := by
            refine Finset.sum_le_sum fun m _ => ?_
            have hmp := (lc_eval_hasLaw (k, j + 1, m)).map_eq
            have hmeas : MeasurableSet {x : ℝ | (j : ℝ) < |x|} :=
              measurableSet_lt measurable_const continuous_abs.measurable
            have hmeas_eval : Measurable (fun ω : LCΩ => ω (k, j + 1, m)) :=
              measurable_pi_apply (k, j + 1, m)
            have heq : LCP {ω | (j : ℝ) < |ω (k, j + 1, m)|} =
                gaussianReal 0 1 {x : ℝ | (j : ℝ) < |x|} := by
              rw [← hmp, Measure.map_apply hmeas_eval hmeas]
              rfl
            rw [heq]
            exact gaussianReal_abs_gt_le (j : ℝ)
        _ = (2 ^ j : ℕ) * ENNReal.ofReal (2 * Real.exp (1 / 2) * Real.exp (-(j : ℝ))) := by
            rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        _ = ENNReal.ofReal (2 * Real.exp (1 / 2) * (2 / Real.exp 1) ^ j) := by
            rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity)]
            congr 1
            rw [Nat.cast_pow, Nat.cast_ofNat, div_pow, ← Real.exp_nat_mul, Real.exp_neg,
              mul_one]
            ring
    have hlt : 2 / Real.exp 1 < 1 := by
      have he : (2 : ℝ) < Real.exp 1 := by
        have := Real.exp_one_gt_d9
        linarith
      exact (div_lt_one (Real.exp_pos 1)).mpr he
    have hsumm : Summable (fun j : ℕ => 2 * Real.exp (1 / 2) * (2 / Real.exp 1) ^ j) :=
      (summable_geometric_of_lt_one (by positivity) hlt).mul_left _
    refine ne_top_of_le_ne_top ?_ (ENNReal.tsum_le_tsum hbound)
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun j => by positivity) hsumm]
    exact ENNReal.ofReal_ne_top
  have hbc := measure_limsup_atTop_eq_zero hsum_ne_top
  rw [ae_iff]
  refine measure_mono_null ?_ hbc
  intro ω hω
  simp only [mem_ofPred_eq, not_exists, not_forall, not_le] at hω
  rw [Filter.limsup_eq_iInf_iSup_of_nat]
  simp only [E, iInf_eq_iInter, iSup_eq_iUnion, mem_iInter, mem_iUnion]
  intro J
  obtain ⟨j, hj, m, hm, hgt⟩ := hω J
  exact ⟨j, hj, m, Finset.mem_range.mpr hm, hgt⟩

/-- Level-`j` Schauder contribution in block `k`. -/
noncomputable def schauderLayer (k j : ℕ) (ω : LCΩ) (u : ℝ) : ℝ :=
  ∑ m ∈ Finset.range (2 ^ j), ω (k, j + 1, m) * schauder j m u

/-- Partial sum of the Schauder bridge in block `k`. -/
noncomputable def bridgeApprox (k N : ℕ) (ω : LCΩ) (u : ℝ) : ℝ :=
  ∑ j ∈ Finset.range N, schauderLayer k j ω u

/-- Full Schauder bridge in block `k`. -/
noncomputable def bridge (k : ℕ) (ω : LCΩ) (u : ℝ) : ℝ :=
  ∑' j : ℕ, schauderLayer k j ω u

lemma sqrt_two_pow (j : ℕ) : Real.sqrt ((2 : ℝ) ^ j) = (Real.sqrt 2) ^ j := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [pow_succ, Real.sqrt_mul (by positivity), ih, pow_succ]

lemma bridge_summable_of_good {ω : LCΩ} (hω : ω ∈ LCGood) (k : ℕ) :
    ∃ (bound : ℕ → ℝ), Summable bound ∧ ∀ j u, ‖schauderLayer k j ω u‖ ≤ bound j := by
  obtain ⟨J, hJ⟩ := hω k
  let M_fin : ℕ → ℝ := fun j =>
    ∑ m ∈ Finset.range (2 ^ j), |ω (k, j + 1, m)|
  let r : ℝ := (Real.sqrt 2)⁻¹
  have hr0 : 0 ≤ r := by positivity
  have hr1 : r < 1 := by
    have : (1 : ℝ) < Real.sqrt 2 := by
      rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt zero_le_one (by norm_num)
    exact inv_lt_one_of_one_lt₀ this
  let bound : ℕ → ℝ := fun j =>
    (if j < J then M_fin j else (j : ℝ)) * (r ^ j * (1 / 2))
  refine ⟨bound, ?_, ?_⟩
  · have htail : Summable (fun j : ℕ => (j : ℝ) * (r ^ j * (1 / 2))) := by
      have h1 := summable_pow_mul_geometric_of_norm_lt_one 1 (r := r) (by simpa [abs_of_nonneg hr0])
      simpa [pow_one, mul_assoc] using h1.mul_right (1 / 2 : ℝ)
    refine htail.congr_cofinite ?_
    rw [Nat.cofinite_eq_atTop]
    filter_upwards [Filter.eventually_ge_atTop J] with j hj
    simp [bound, Nat.not_lt.mpr hj]
  · intro j u
    rw [Real.norm_eq_abs]
    have hrpow : (Real.sqrt ((2 : ℝ) ^ j))⁻¹ = r ^ j := by
      rw [sqrt_two_pow, inv_pow]
    have hcoeff : ∀ m < 2 ^ j, |ω (k, j + 1, m)| ≤ if j < J then M_fin j else (j : ℝ) := by
      intro m hm
      split_ifs with hlt
      · exact Finset.single_le_sum (f := fun m => |ω (k, j + 1, m)|)
          (fun _ _ => abs_nonneg _) (Finset.mem_range.mpr hm)
      · exact hJ j (Nat.not_lt.mp hlt) m hm
    have hMnonneg : 0 ≤ if j < J then M_fin j else (j : ℝ) := by
      split_ifs
      · exact Finset.sum_nonneg fun _ _ => abs_nonneg _
      · positivity
    have hle := abs_sum_schauder_le j (fun m => ω (k, j + 1, m)) _ hMnonneg hcoeff u
    simpa [schauderLayer, bound, hrpow] using hle

lemma bridge_continuous_of_good {ω : LCΩ} (hω : ω ∈ LCGood) (k : ℕ) :
    Continuous (bridge k ω) := by
  obtain ⟨bound, hsumm, hle⟩ := bridge_summable_of_good hω k
  refine continuous_tsum (fun j => ?_) hsumm hle
  unfold schauderLayer
  exact continuous_finsetSum _ fun m _ => continuous_const.mul (schauder_continuous j m)

lemma bridge_tendsto_of_good {ω : LCΩ} (hω : ω ∈ LCGood) (k : ℕ) (u : ℝ) :
    Tendsto (fun N => bridgeApprox k N ω u) atTop (𝓝 (bridge k ω u)) := by
  obtain ⟨bound, hsumm, hle⟩ := bridge_summable_of_good hω k
  have hs : Summable (fun j => schauderLayer k j ω u) :=
    Summable.of_norm_bounded hsumm fun j => hle j u
  exact hs.hasSum.tendsto_sum_nat

lemma bridge_at_zero (k : ℕ) (ω : LCΩ) : bridge k ω 0 = 0 := by
  unfold bridge schauderLayer
  simp [schauder_at_zero]

lemma bridge_at_one (k : ℕ) (ω : LCΩ) : bridge k ω 1 = 0 := by
  unfold bridge schauderLayer
  have : ∀ j : ℕ, ∑ m ∈ Finset.range (2 ^ j), ω (k, j + 1, m) * schauder j m 1 = 0 := fun j =>
    Finset.sum_eq_zero fun m hm => by rw [schauder_at_one j m (Finset.mem_range.mp hm), mul_zero]
  simp [this]

/-- Level-`N` approximation to Levy-Ciesielski Brownian motion on `ℝ≥0`. -/
noncomputable def lcBrownianApprox (N : ℕ) (t : ℝ≥0) (ω : LCΩ) : ℝ :=
  let k := ⌊(t : ℝ)⌋₊
  let u := (t : ℝ) - (k : ℝ)
  (∑ i ∈ Finset.range k, ω (i, 0, 0)) + u * ω (k, 0, 0) + bridgeApprox k N ω u

/-- Levy-Ciesielski Brownian motion on `ℝ≥0` (zero on the null set `LCGoodᶜ`). -/
noncomputable def lcBrownian (t : ℝ≥0) (ω : LCΩ) : ℝ := by
  classical
  exact if ω ∈ LCGood then
    let k := ⌊(t : ℝ)⌋₊
    let u := (t : ℝ) - (k : ℝ)
    (∑ i ∈ Finset.range k, ω (i, 0, 0)) + u * ω (k, 0, 0) + bridge k ω u
  else 0

lemma lcBrownian_tendsto_of_good {ω : LCΩ} (hω : ω ∈ LCGood) (t : ℝ≥0) :
    Tendsto (fun N => lcBrownianApprox N t ω) atTop (𝓝 (lcBrownian t ω)) := by
  simp only [lcBrownian, if_pos hω, lcBrownianApprox]
  exact tendsto_const_nhds.add (bridge_tendsto_of_good hω _ _)

lemma lcBrownian_eq_on_block {ω : LCΩ} (hω : ω ∈ LCGood) (k : ℕ) {t : ℝ≥0}
    (ht1 : (k : ℝ) ≤ (t : ℝ)) (ht2 : (t : ℝ) ≤ (k : ℝ) + 1) :
    lcBrownian t ω =
      (∑ i ∈ Finset.range k, ω (i, 0, 0)) + ((t : ℝ) - k) * ω (k, 0, 0) +
        bridge k ω ((t : ℝ) - k) := by
  simp only [lcBrownian, if_pos hω]
  by_cases hlt : (t : ℝ) < (k : ℝ) + 1
  · have hfl : ⌊(t : ℝ)⌋₊ = k := (Nat.floor_eq_iff (by positivity)).mpr ⟨ht1, hlt⟩
    rw [hfl]
  · have heq : (t : ℝ) = (k : ℝ) + 1 := le_antisymm ht2 (not_lt.mp hlt)
    have hfl : ⌊(t : ℝ)⌋₊ = k + 1 := by
      rw [heq]; exact_mod_cast Nat.floor_natCast (k + 1)
    rw [hfl, heq]
    have hsub1 : ((k : ℝ) + 1) - ((k + 1 : ℕ) : ℝ) = 0 := by push_cast; ring
    have hsub2 : ((k : ℝ) + 1) - (k : ℝ) = 1 := by ring
    rw [hsub1, hsub2, bridge_at_zero, bridge_at_one, Finset.sum_range_succ]
    ring

lemma lcBrownian_continuousOn_Iic {ω : LCΩ} (hω : ω ∈ LCGood) (K : ℕ) :
    ContinuousOn (fun t : ℝ≥0 => lcBrownian t ω) (Set.Iic (K : ℝ≥0)) := by
  induction K with
  | zero =>
    have hsub : Set.Iic ((0 : ℕ) : ℝ≥0) = {0} := by
      ext t; simp
    rw [hsub]
    exact continuousOn_singleton _ _
  | succ K ih =>
    have hunion : Set.Iic ((K + 1 : ℕ) : ℝ≥0) =
        Set.Iic (K : ℝ≥0) ∪ Set.Icc (K : ℝ≥0) ((K + 1 : ℕ) : ℝ≥0) := by
      ext t
      simp only [mem_Iic, mem_union, mem_Icc]
      constructor
      · intro ht
        rcases le_total t (K : ℝ≥0) with hle | hge
        · exact Or.inl hle
        · exact Or.inr ⟨hge, ht⟩
      · rintro (hle | ⟨_, ht⟩)
        · exact le_trans hle (by exact_mod_cast Nat.le_succ K)
        · exact ht
    rw [hunion]
    refine ContinuousOn.union_of_isClosed ih ?_ isClosed_Iic isClosed_Icc
    have hagree : Set.EqOn (fun t : ℝ≥0 => lcBrownian t ω)
        (fun t : ℝ≥0 => (∑ i ∈ Finset.range K, ω (i, 0, 0)) +
          ((t : ℝ) - (K : ℝ)) * ω (K, 0, 0) + bridge K ω ((t : ℝ) - (K : ℝ)))
        (Set.Icc (K : ℝ≥0) ((K + 1 : ℕ) : ℝ≥0)) := by
      intro t ht
      have ht1 : (K : ℝ) ≤ (t : ℝ) := by exact_mod_cast ht.1
      have ht2 : (t : ℝ) ≤ (K : ℝ) + 1 := by
        have h : (t : ℝ) ≤ ((K + 1 : ℕ) : ℝ) := by exact_mod_cast ht.2
        simpa using h
      exact lcBrownian_eq_on_block hω K ht1 ht2
    refine ContinuousOn.congr ?_ hagree
    have hc1 : Continuous (fun t : ℝ≥0 => (t : ℝ) - (K : ℝ)) :=
      NNReal.continuous_coe.sub continuous_const
    exact ((continuous_const.add (hc1.mul continuous_const)).add
      ((bridge_continuous_of_good hω K).comp hc1)).continuousOn

lemma lcBrownian_continuous (ω : LCΩ) : Continuous (fun t : ℝ≥0 => lcBrownian t ω) := by
  by_cases hω : ω ∈ LCGood
  · rw [continuous_iff_continuousAt]
    intro t₀
    let K : ℕ := ⌊(t₀ : ℝ)⌋₊ + 1
    have hlt : t₀ < (K : ℝ≥0) := by
      change (t₀ : ℝ) < ((⌊(t₀ : ℝ)⌋₊ + 1 : ℕ) : ℝ)
      push_cast
      exact Nat.lt_floor_add_one _
    have hball : Set.Iic (K : ℝ≥0) ∈ 𝓝 t₀ := Iic_mem_nhds hlt
    exact (lcBrownian_continuousOn_Iic hω K).continuousAt hball
  · have heq : (fun t : ℝ≥0 => lcBrownian t ω) = fun _ => 0 := by
      ext t; simp [lcBrownian, hω]
    rw [heq]
    exact continuous_const

/-! ### Section 2b: Finite-dimensional laws of Levy-Ciesielski Brownian motion -/

/-- Support of Gaussian indices used in `lcBrownianApprox N` for times with floor `< K`. -/
def lcSupport (K N : ℕ) : Finset GIdx :=
  Finset.range K ×ˢ (Finset.range (N + 1) ×ˢ Finset.range (2 ^ N))

/-- Deterministic coefficient of `ω idx` in `lcBrownianApprox N t ω`. -/
noncomputable def lcCoeff (N : ℕ) (t : ℝ≥0) (idx : GIdx) : ℝ :=
  let k := ⌊(t : ℝ)⌋₊
  let u := (t : ℝ) - (k : ℝ)
  if idx.2.1 = 0 ∧ idx.2.2 = 0 then
    if idx.1 < k then 1 else if idx.1 = k then u else 0
  else if idx.1 = k ∧ 1 ≤ idx.2.1 ∧ idx.2.1 ≤ N ∧ idx.2.2 < 2 ^ (idx.2.1 - 1) then
    schauder (idx.2.1 - 1) idx.2.2 u
  else 0

lemma lcBrownianApprox_eq_sum (K N : ℕ) (t : ℝ≥0) (ht : ⌊(t : ℝ)⌋₊ < K) (ω : LCΩ) :
    lcBrownianApprox N t ω = ∑ idx ∈ lcSupport K N, lcCoeff N t idx * ω idx := by
  unfold lcSupport
  rw [Finset.sum_product]
  simp_rw [Finset.sum_product]
  let k := ⌊(t : ℝ)⌋₊
  let u := (t : ℝ) - (k : ℝ)
  have h1 : ∀ i ∈ Finset.range K,
      ∑ r ∈ Finset.range (N + 1), ∑ m ∈ Finset.range (2 ^ N), lcCoeff N t (i, r, m) * ω (i, r, m) =
      (if i < k then ω (i, 0, 0) else if i = k then u * ω (k, 0, 0) + bridgeApprox k N ω u else 0) := by
    intro i _
    rw [Finset.sum_range_succ']
    have hzero_r : ∑ m ∈ Finset.range (2 ^ N), lcCoeff N t (i, 0, m) * ω (i, 0, m) =
        if i < k then ω (i, 0, 0) else if i = k then u * ω (k, 0, 0) else 0 := by
      have h0mem : 0 ∈ Finset.range (2 ^ N) := Finset.mem_range.mpr (by positivity)
      rw [Finset.sum_eq_single 0]
      · simp only [lcCoeff, k, u, and_self, ↓reduceIte]
        split_ifs with hlt heq
        · simp
        · subst heq; rfl
        · simp
      · intro m _ hm
        simp [lcCoeff, hm]
      · intro h; exact absurd h0mem h
    have hpos_r : ∑ j ∈ Finset.range N, ∑ m ∈ Finset.range (2 ^ N),
        lcCoeff N t (i, j + 1, m) * ω (i, j + 1, m) =
        if i = k then bridgeApprox k N ω u else 0 := by
      split_ifs with hik
      · subst hik
        unfold bridgeApprox schauderLayer
        refine Finset.sum_congr rfl fun j hj => ?_
        have hjlt : j < N := Finset.mem_range.mp hj
        have hsub : Finset.range (2 ^ j) ⊆ Finset.range (2 ^ N) :=
          Finset.range_mono (Nat.pow_le_pow_right (by norm_num) hjlt.le)
        rw [← Finset.sum_subset hsub]
        · refine Finset.sum_congr rfl fun m hm => ?_
          have hmlt : m < 2 ^ j := Finset.mem_range.mp hm
          simp only [lcCoeff, k, u, Nat.add_eq_zero_iff, one_ne_zero, and_false, false_and,
            ↓reduceIte, le_add_iff_nonneg_left, zero_le, Nat.add_sub_cancel, true_and,
            show j + 1 ≤ N by omega, hmlt]
          ring
        · intro m _ hm
          have hnge : ¬ (m < 2 ^ j) := by simpa [Finset.mem_range] using hm
          simp [lcCoeff, hnge]
      · refine Finset.sum_eq_zero fun j _ => Finset.sum_eq_zero fun m _ => ?_
        simp [lcCoeff, k, hik]
    rw [hzero_r, hpos_r]
    split_ifs <;> try omega
    all_goals ring
  rw [Finset.sum_congr rfl h1]
  have hk_mem : k ∈ Finset.range K := Finset.mem_range.mpr ht
  have hsplit : ∑ i ∈ Finset.range K,
      (if i < k then ω (i, 0, 0) else if i = k then u * ω (k, 0, 0) + bridgeApprox k N ω u else 0) =
      (∑ i ∈ Finset.range k, ω (i, 0, 0)) + (u * ω (k, 0, 0) + bridgeApprox k N ω u) := by
    have hsub : Finset.range k ⊆ Finset.range K := Finset.range_mono ht.le
    rw [← Finset.add_sum_erase _ _ hk_mem]
    have hkeq : (if k < k then ω (k, 0, 0) else if k = k then u * ω (k, 0, 0) + bridgeApprox k N ω u else 0) =
        u * ω (k, 0, 0) + bridgeApprox k N ω u := by simp
    rw [hkeq, add_comm]
    congr 1
    have hsub' : Finset.range k ⊆ (Finset.range K).erase k := by
      intro i hi
      exact Finset.mem_erase.mpr ⟨(Finset.mem_range.mp hi).ne, hsub hi⟩
    rw [← Finset.sum_subset hsub']
    · refine Finset.sum_congr rfl fun i hi => by simp [Finset.mem_range.mp hi]
    · intro i hi hni
      have hne : i ≠ k := (Finset.mem_erase.mp hi).1
      have hnl : ¬ i < k := by simpa [Finset.mem_range] using hni
      simp [hnl, hne]
  rw [hsplit]
  unfold lcBrownianApprox
  simp only [k, u]
  ring

lemma lcCoeff_inner_tendsto (K : ℕ) (s t : ℝ≥0) (hs : ⌊(s : ℝ)⌋₊ < K) (ht : ⌊(t : ℝ)⌋₊ < K) :
    Tendsto (fun N => ∑ idx ∈ lcSupport K N, lcCoeff N s idx * lcCoeff N t idx)
      atTop (𝓝 (min (s : ℝ) (t : ℝ))) := by
  suffices h : ∀ {a b : ℝ≥0}, a ≤ b → ⌊(a : ℝ)⌋₊ < K → ⌊(b : ℝ)⌋₊ < K →
      Tendsto (fun N => ∑ idx ∈ lcSupport K N, lcCoeff N a idx * lcCoeff N b idx)
        atTop (𝓝 (a : ℝ)) by
    rcases le_total s t with hst | hts
    · rw [min_eq_left (NNReal.coe_le_coe.mpr hst)]
      exact h hst hs ht
    · rw [min_eq_right (NNReal.coe_le_coe.mpr hts)]
      exact (h hts ht hs).congr fun N => Finset.sum_congr rfl fun idx _ => mul_comm _ _
  intro a b hab haK hbK
  let ka := ⌊(a : ℝ)⌋₊
  let ua := (a : ℝ) - (ka : ℝ)
  let kb := ⌊(b : ℝ)⌋₊
  let ub := (b : ℝ) - (kb : ℝ)
  have hka_le : ka ≤ kb := Nat.floor_mono (NNReal.coe_le_coe.mpr hab)
  have hua0 : 0 ≤ ua := sub_nonneg.mpr (Nat.floor_le a.2)
  have hua1 : ua ≤ 1 := by
    have := Nat.lt_floor_add_one (a : ℝ); linarith
  have hub0 : 0 ≤ ub := sub_nonneg.mpr (Nat.floor_le b.2)
  have hub1 : ub ≤ 1 := by
    have := Nat.lt_floor_add_one (b : ℝ); linarith
  have hcalc : ∀ N : ℕ, ∑ idx ∈ lcSupport K N, lcCoeff N a idx * lcCoeff N b idx =
      if ka = kb then
        (ka : ℝ) + (ua * ub + ∑ j ∈ Finset.range N, ∑ m ∈ Finset.range (2 ^ j),
          schauder j m ua * schauder j m ub)
      else (a : ℝ) := by
    intro N
    unfold lcSupport
    rw [Finset.sum_product]
    simp_rw [Finset.sum_product]
    have hterm : ∀ i ∈ Finset.range K,
        ∑ r ∈ Finset.range (N + 1), ∑ m ∈ Finset.range (2 ^ N),
          lcCoeff N a (i, r, m) * lcCoeff N b (i, r, m) =
        (if i < ka then 1
         else if i = ka then
           if ka = kb then
             ua * ub + ∑ j ∈ Finset.range N, ∑ m ∈ Finset.range (2 ^ j),
               schauder j m ua * schauder j m ub
           else ua
         else 0) := by
      intro i _
      rw [Finset.sum_range_succ']
      have h0 : ∑ m ∈ Finset.range (2 ^ N), lcCoeff N a (i, 0, m) * lcCoeff N b (i, 0, m) =
          if i < ka then 1 else if i = ka then (if ka = kb then ua * ub else ua) else 0 := by
        have h0mem : 0 ∈ Finset.range (2 ^ N) := Finset.mem_range.mpr (by positivity)
        rw [Finset.sum_eq_single 0]
        · simp only [lcCoeff, ka, ua, kb, ub, and_self, ↓reduceIte]
          split_ifs <;> try omega
          · simp
          · ring
          · simp
          · simp
          · simp
          · simp
        · intro m _ hm; simp [lcCoeff, hm]
        · intro h; exact absurd h0mem h
      have hpos : ∑ j ∈ Finset.range N, ∑ m ∈ Finset.range (2 ^ N),
          lcCoeff N a (i, j + 1, m) * lcCoeff N b (i, j + 1, m) =
          if i = ka ∧ ka = kb then
            ∑ j ∈ Finset.range N, ∑ m ∈ Finset.range (2 ^ j), schauder j m ua * schauder j m ub
          else 0 := by
        split_ifs with hik
        · rcases hik with ⟨rfl, hkk⟩
          refine Finset.sum_congr rfl fun j hj => ?_
          have hjlt : j < N := Finset.mem_range.mp hj
          have hsub : Finset.range (2 ^ j) ⊆ Finset.range (2 ^ N) :=
            Finset.range_mono (Nat.pow_le_pow_right (by norm_num) hjlt.le)
          rw [← Finset.sum_subset hsub]
          · refine Finset.sum_congr rfl fun m hm => ?_
            have hmlt : m < 2 ^ j := Finset.mem_range.mp hm
            simp only [lcCoeff, ka, ua, kb, ub, Nat.add_eq_zero_iff, one_ne_zero, and_false,
              false_and, ↓reduceIte, le_add_iff_nonneg_left, zero_le, Nat.add_sub_cancel, true_and,
              show j + 1 ≤ N by omega, hmlt, hkk]
          · intro m _ hm
            have hnge : ¬ (m < 2 ^ j) := by simpa [Finset.mem_range] using hm
            simp [lcCoeff, hnge]
        · refine Finset.sum_eq_zero fun j _ => Finset.sum_eq_zero fun m _ => ?_
          have hne : ¬ (i = ka ∧ i = kb) := fun ⟨h1, h2⟩ => hik ⟨h1, h1.symm.trans h2⟩
          by_cases hi1 : i = ka
          · have hi2 : i ≠ kb := fun h2 => hne ⟨hi1, h2⟩
            simp [lcCoeff, kb, hi2]
          · simp [lcCoeff, ka, hi1]
      rw [h0, hpos]
      split_ifs
      all_goals try simp_all
      all_goals try ring
    rw [Finset.sum_congr rfl hterm]
    have hka_mem : ka ∈ Finset.range K := Finset.mem_range.mpr haK
    rw [← Finset.add_sum_erase _ _ hka_mem]
    have hrest : ∑ i ∈ (Finset.range K).erase ka,
        (if i < ka then (1 : ℝ)
         else if i = ka then
           if ka = kb then
             ua * ub + ∑ j ∈ Finset.range N, ∑ m ∈ Finset.range (2 ^ j),
               schauder j m ua * schauder j m ub
           else ua
         else 0) = (ka : ℝ) := by
      have hsub : Finset.range ka ⊆ (Finset.range K).erase ka := by
        intro i hi
        exact Finset.mem_erase.mpr ⟨(Finset.mem_range.mp hi).ne,
          Finset.mem_range.mpr ((Finset.mem_range.mp hi).trans haK)⟩
      rw [← Finset.sum_subset hsub]
      · rw [Finset.sum_congr rfl (fun i hi => by rw [if_pos (Finset.mem_range.mp hi)])]
        simp
      · intro i hi hni
        have hne : i ≠ ka := (Finset.mem_erase.mp hi).1
        have hnl : ¬ i < ka := by simpa [Finset.mem_range] using hni
        simp [hnl, hne]
    rw [hrest]
    simp only [lt_irrefl, ↓reduceIte]
    split_ifs
    · ring
    · simp only [ua]; ring
  simp_rw [hcalc]
  split_ifs with hkk
  · have hmin : min ua ub = ua := min_eq_left (by
      have : (a : ℝ) ≤ (b : ℝ) := NNReal.coe_le_coe.mpr hab
      simp only [ua, ub, hkk]; linarith)
    have htend := (parseval_tendsto hua0 hua1 hub0 hub1).const_add (ka : ℝ)
    rw [hmin] at htend
    have haeq : (ka : ℝ) + ua = (a : ℝ) := by simp [ua]
    rwa [haeq] at htend
  · exact tendsto_const_nhds

/-- Characteristic function of a finite linear combination of the i.i.d. standard Gaussians. -/
lemma lc_charFun_finset_sum (S : Finset GIdx) (c : GIdx → ℝ) :
    ∫ ω : LCΩ, Complex.exp (((∑ idx ∈ S, c idx * ω idx : ℝ) : ℂ) * Complex.I) ∂LCP =
      Complex.exp (-(↑(∑ idx ∈ S, (c idx) ^ 2) : ℂ) / 2) := by
  have hexp : ∀ ω : LCΩ,
      Complex.exp (((∑ idx ∈ S, c idx * ω idx : ℝ) : ℂ) * Complex.I) =
      ∏ idx : S, Complex.exp (((c idx.1 * ω idx.1 : ℝ) : ℂ) * Complex.I) := by
    intro ω
    rw [Finset.prod_coe_sort S (fun idx => Complex.exp (((c idx * ω idx : ℝ) : ℂ) * Complex.I)),
      ← Complex.exp_sum]
    congr 1
    push_cast
    rw [Finset.sum_mul]
  simp_rw [hexp]
  have hind : iIndepFun (fun (idx : S) (ω : LCΩ) =>
      Complex.exp (((c idx.1 * ω idx.1 : ℝ) : ℂ) * Complex.I)) LCP := by
    have h1 : iIndepFun (fun (idx : S) (ω : LCΩ) => ω idx.1) LCP :=
      lc_eval_iIndepFun.precomp Subtype.val_injective
    refine h1.comp (fun idx x => Complex.exp (((c idx.1 * x : ℝ) : ℂ) * Complex.I)) (fun idx => ?_)
    fun_prop
  have hmeas : ∀ idx : S, AEStronglyMeasurable
      (fun ω : LCΩ => Complex.exp (((c idx.1 * ω idx.1 : ℝ) : ℂ) * Complex.I)) LCP := by
    intro idx
    have hcont : Continuous (fun x : ℝ => Complex.exp (((c idx.1 * x : ℝ) : ℂ) * Complex.I)) := by
      fun_prop
    exact (hcont.measurable.comp (measurable_pi_apply idx.1)).aestronglyMeasurable
  rw [hind.integral_fun_prod_eq_prod_integral hmeas]
  have hfactor : ∀ idx : S,
      ∫ ω : LCΩ, Complex.exp (((c idx.1 * ω idx.1 : ℝ) : ℂ) * Complex.I) ∂LCP =
      Complex.exp (-((c idx.1 : ℂ) ^ 2) / 2) := by
    intro idx
    have hlaw := lc_eval_hasLaw idx.1
    have hcf := charFun_gaussianReal (μ := (0 : ℝ)) (v := (1 : ℝ≥0)) (c idx.1)
    have h1 : ∫ ω : LCΩ, Complex.exp (((c idx.1 * ω idx.1 : ℝ) : ℂ) * Complex.I) ∂LCP =
        charFun (gaussianReal 0 1) (c idx.1) := by
      rw [← hlaw.map_eq, charFun_apply_real]
      rw [integral_map hlaw.aemeasurable (by fun_prop)]
      congr 1; ext ω; congr 1; push_cast; ring
    rw [h1, hcf]
    simp [neg_div]
  simp_rw [hfactor]
  rw [Finset.prod_coe_sort S (fun idx => Complex.exp (-((c idx : ℂ) ^ 2) / 2)),
    ← Complex.exp_sum]
  congr 1
  push_cast
  rw [neg_div, ← Finset.sum_div, Finset.sum_neg_distrib]
  simp [neg_div]

lemma lcBrownian_measurable (t : ℝ≥0) : Measurable (lcBrownian t) := by
  classical
  have hgood_meas : MeasurableSet LCGood := by
    unfold LCGood
    have : {ω : LCΩ | ∀ k : ℕ, ∃ J : ℕ, ∀ j ≥ J, ∀ m < 2 ^ j, |ω (k, j + 1, m)| ≤ (j : ℝ)} =
        ⋂ k : ℕ, ⋃ J : ℕ, ⋂ (j : ℕ) (_ : J ≤ j), ⋂ (m : ℕ) (_ : m < 2 ^ j),
          {ω : LCΩ | |ω (k, j + 1, m)| ≤ (j : ℝ)} := by
      ext ω; simp
    rw [this]
    refine MeasurableSet.iInter fun k => MeasurableSet.iUnion fun J =>
      MeasurableSet.iInter fun j => MeasurableSet.iInter fun _ =>
      MeasurableSet.iInter fun m => MeasurableSet.iInter fun _ => ?_
    exact measurableSet_le (continuous_abs.measurable.comp (measurable_pi_apply _)) measurable_const
  have happrox_meas : ∀ N : ℕ, Measurable (lcBrownianApprox N t) := by
    intro N
    have heq : lcBrownianApprox N t = fun ω =>
        ∑ idx ∈ lcSupport (⌊(t : ℝ)⌋₊ + 1) N, lcCoeff N t idx * ω idx := by
      ext ω; exact lcBrownianApprox_eq_sum (⌊(t : ℝ)⌋₊ + 1) N t (Nat.lt_succ_self _) ω
    rw [heq]
    exact Finset.measurable_sum _ fun idx _ =>
      measurable_const.mul (measurable_pi_apply idx)
  have hlim_meas : Measurable (fun ω =>
      if ω ∈ LCGood then lcBrownian t ω else 0) := by
    have hpt : ∀ ω, Tendsto (fun N => if ω ∈ LCGood then lcBrownianApprox N t ω else 0)
        atTop (𝓝 (if ω ∈ LCGood then lcBrownian t ω else 0)) := by
      intro ω
      by_cases hω : ω ∈ LCGood
      · simp only [if_pos hω]
        exact lcBrownian_tendsto_of_good hω t
      · simp only [if_neg hω]
        exact tendsto_const_nhds
    exact measurable_of_tendsto_metrizable
      (fun N => Measurable.ite hgood_meas (happrox_meas N) measurable_const)
      (tendsto_pi_nhds.mpr hpt)
  have hsame : lcBrownian t = fun ω => if ω ∈ LCGood then lcBrownian t ω else 0 := by
    ext ω
    by_cases hω : ω ∈ LCGood
    · simp [hω]
    · simp [lcBrownian, hω]
  rwa [hsame]

lemma lcBrownian_isPreBrownianReal : IsPreBrownianReal lcBrownian LCP where
  hasLaw I := by
    have hmeas_I : Measurable (fun ω : LCΩ => I.restrict (lcBrownian · ω)) :=
      measurable_pi_lambda _ fun t => lcBrownian_measurable t.1
    refine ⟨hmeas_I.aemeasurable, ?_⟩
    apply Measure.ext_of_charFunDual
    funext L
    let a : I → ℝ := fun t => L (Pi.single t 1)
    have hL_eq : ∀ v : I → ℝ, L v = ∑ t : I, a t * v t := by
      intro v
      have hv : v = ∑ t : I, v t • Pi.single t (1 : ℝ) := by
        ext s
        simp [Finset.sum_apply, Pi.single_apply]
      conv_lhs => rw [hv]
      rw [map_sum]
      refine Finset.sum_congr rfl fun t _ => ?_
      rw [map_smul, smul_eq_mul, mul_comm]
    let K : ℕ := I.sup (fun t => ⌊(t : ℝ)⌋₊) + 1
    have hltK : ∀ t : I, ⌊(t.1 : ℝ)⌋₊ < K := fun t =>
      Nat.lt_succ_of_le (Finset.le_sup (f := fun t : ℝ≥0 => ⌊(t : ℝ)⌋₊) t.2)
    -- Step 1: charFunDual of the approximation tends to charFunDual of the limit
    have hlim_lhs : Tendsto (fun N => ∫ ω : LCΩ,
        Complex.exp ((L (I.restrict (lcBrownianApprox N · ω)) : ℂ) * Complex.I) ∂LCP)
        atTop (𝓝 (charFunDual (LCP.map (fun ω => I.restrict (lcBrownian · ω))) L)) := by
      rw [charFunDual_apply, integral_map hmeas_I.aemeasurable (by fun_prop)]
      refine tendsto_integral_of_dominated_convergence (fun _ => (1 : ℝ)) ?_ (integrable_const 1) ?_ ?_
      · intro N
        have hmeasN : Measurable (fun ω : LCΩ => I.restrict (lcBrownianApprox N · ω)) := by
          refine measurable_pi_lambda _ fun t => ?_
          change Measurable (lcBrownianApprox N t.1)
          have heq : lcBrownianApprox N t.1 = fun ω =>
              ∑ idx ∈ lcSupport K N, lcCoeff N t.1 idx * ω idx := by
            ext ω; exact lcBrownianApprox_eq_sum K N t.1 (hltK t) ω
          rw [heq]
          exact Finset.measurable_sum _ fun idx _ => measurable_const.mul (measurable_pi_apply idx)
        have hcontL : Continuous (fun x : I → ℝ => Complex.exp ((L x : ℂ) * Complex.I)) := by
          fun_prop
        exact (hcontL.measurable.comp hmeasN).aestronglyMeasurable
      · intro N
        filter_upwards with ω
        rw [Complex.norm_exp_ofReal_mul_I]
      · filter_upwards [lc_good_ae] with ω hω
        have hpt : Tendsto (fun N => I.restrict (lcBrownianApprox N · ω))
            atTop (𝓝 (I.restrict (lcBrownian · ω))) :=
          tendsto_pi_nhds.mpr fun t => lcBrownian_tendsto_of_good hω t.1
        have hcont : Continuous (fun x : I → ℝ => Complex.exp ((L x : ℂ) * Complex.I)) := by
          fun_prop
        exact (hcont.tendsto _).comp hpt
    -- Step 2: compute exact charFunDual of the approximation and take its limit
    have hlim_rhs : Tendsto (fun N => ∫ ω : LCΩ,
        Complex.exp ((L (I.restrict (lcBrownianApprox N · ω)) : ℂ) * Complex.I) ∂LCP)
        atTop (𝓝 (Complex.exp (-(↑(∑ s : I, ∑ t : I, a s * a t * min (s.1 : ℝ) (t.1 : ℝ)) : ℂ) / 2))) := by
      have heval : ∀ N : ℕ,
          ∫ ω : LCΩ, Complex.exp ((L (I.restrict (lcBrownianApprox N · ω)) : ℂ) * Complex.I) ∂LCP =
          Complex.exp (-(↑(∑ s : I, ∑ t : I, a s * a t *
            (∑ idx ∈ lcSupport K N, lcCoeff N s.1 idx * lcCoeff N t.1 idx)) : ℂ) / 2) := by
        intro N
        let c : GIdx → ℝ := fun idx => ∑ t : I, a t * lcCoeff N t.1 idx
        have hlin : ∀ ω : LCΩ, L (I.restrict (lcBrownianApprox N · ω)) =
            ∑ idx ∈ lcSupport K N, c idx * ω idx := by
          intro ω
          rw [hL_eq]
          have h1 : ∀ t : I, a t * I.restrict (lcBrownianApprox N · ω) t =
              ∑ idx ∈ lcSupport K N, (a t * lcCoeff N t.1 idx) * ω idx := by
            intro t
            change a t * lcBrownianApprox N t.1 ω = _
            rw [lcBrownianApprox_eq_sum K N t.1 (hltK t) ω, Finset.mul_sum]
            refine Finset.sum_congr rfl fun idx _ => by ring
          simp_rw [h1]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun idx _ => ?_
          rw [← Finset.sum_mul]
        simp_rw [hlin]
        rw [lc_charFun_finset_sum]
        congr 3
        have hsq : ∑ idx ∈ lcSupport K N, (c idx) ^ 2 =
            ∑ s : I, ∑ t : I, a s * a t *
              (∑ idx ∈ lcSupport K N, lcCoeff N s.1 idx * lcCoeff N t.1 idx) := by
          simp_rw [c, sq, Finset.sum_mul, Finset.mul_sum]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun s _ => ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun t _ => ?_
          refine Finset.sum_congr rfl fun idx _ => by ring
        rw [hsq]
      simp_rw [heval]
      have hquad : Tendsto (fun N => ∑ s : I, ∑ t : I, a s * a t *
          (∑ idx ∈ lcSupport K N, lcCoeff N s.1 idx * lcCoeff N t.1 idx))
          atTop (𝓝 (∑ s : I, ∑ t : I, a s * a t * min (s.1 : ℝ) (t.1 : ℝ))) := by
        refine tendsto_finsetSum _ fun s _ => tendsto_finsetSum _ fun t _ => ?_
        exact (lcCoeff_inner_tendsto K s.1 t.1 (hltK s) (hltK t)).const_mul (a s * a t)
      have hcont : Continuous (fun r : ℝ => Complex.exp (-(r : ℂ) / 2)) := by fun_prop
      exact (hcont.tendsto _).comp hquad
    -- Step 3: charFunDual of BrownianReal.projectiveFamily I
    have hproj : charFunDual (BrownianReal.projectiveFamily I) L =
        Complex.exp (-(↑(∑ s : I, ∑ t : I, a s * a t * min (s.1 : ℝ) (t.1 : ℝ)) : ℂ) / 2) := by
      rw [IsGaussian.charFunDual_eq]
      have hmem2 : ∀ t : I, MemLp (fun x : I → ℝ => a t * x t) 2 (BrownianReal.projectiveFamily I) := by
        intro t
        have h1 : MemLp (fun x : I → ℝ => x t) 2 (BrownianReal.projectiveFamily I) :=
          (IsGaussian.hasGaussianLaw_id (μ := BrownianReal.projectiveFamily I) |>.eval t).memLp_two
        exact h1.const_mul (a t)
      have hint1 : ∀ t : I, Integrable (fun x : I → ℝ => a t * x t) (BrownianReal.projectiveFamily I) := by
        intro t
        exact (IsGaussian.hasGaussianLaw_id (μ := BrownianReal.projectiveFamily I) |>.eval t).integrable.const_mul (a t)
      have hmean : ∫ x, L x ∂(BrownianReal.projectiveFamily I) = 0 := by
        simp_rw [hL_eq]
        rw [integral_finsetSum _ (fun t _ => hint1 t)]
        refine Finset.sum_eq_zero fun t _ => ?_
        rw [integral_const_mul, BrownianReal.integral_eval_projectiveFamily, mul_zero]
      have hvar : Var[L; BrownianReal.projectiveFamily I] =
          ∑ s : I, ∑ t : I, a s * a t * min (s.1 : ℝ) (t.1 : ℝ) := by
        rw [← covariance_self (L.continuous.measurable.aemeasurable)]
        have hLfun : (L : (I → ℝ) → ℝ) = fun x => ∑ s : I, a s * x s := funext hL_eq
        rw [hLfun, covariance_fun_sum_left (fun s => hmem2 s)
          (memLp_finsetSum _ fun t _ => hmem2 t)]
        refine Finset.sum_congr rfl fun s _ => ?_
        rw [covariance_fun_sum_right (fun t => hmem2 t) (hmem2 s)]
        refine Finset.sum_congr rfl fun t _ => ?_
        rw [covariance_const_mul_left, covariance_const_mul_right,
          BrownianReal.covariance_eval_projectiveFamily, NNReal.coe_min]
        ring
      rw [integral_complex_ofReal, hmean, hvar]
      simp [neg_div]
    rw [hproj]
    exact tendsto_nhds_unique hlim_lhs hlim_rhs

lemma lcBrownian_isBrownianReal : IsBrownianReal lcBrownian LCP where
  toIsPreBrownianReal := lcBrownian_isPreBrownianReal
  cont := ae_of_all _ lcBrownian_continuous

lemma lcBrownian_zero (ω : LCΩ) : lcBrownian 0 ω = 0 := by
  classical
  unfold lcBrownian
  split_ifs
  · simp [bridge_at_zero]
  · rfl

/-! ### Section 3: Scalar 1D Euclidean space, cubic drift, and global pathwise ODE solution -/

/-- Continuous linear map embedding `ℝ` into `E 1`. -/
noncomputable def e1CLM : ℝ →L[ℝ] OMA.S_mo_388562.E 1 :=
  LinearMap.mkContinuous
    { toFun := fun r => WithLp.toLp 2 (fun _ : Fin 1 => r)
      map_add' := fun _ _ => by ext i; simp
      map_smul' := fun _ _ => by ext i; simp }
    1
    (fun r => by
      rw [one_mul, EuclideanSpace.norm_eq]
      simp [Real.norm_eq_abs, Real.sqrt_sq_eq_abs])

/-- Coordinate projection `E 1 →L[ℝ] ℝ`. -/
noncomputable def e1EvalCLM : OMA.S_mo_388562.E 1 →L[ℝ] ℝ :=
  EuclideanSpace.proj (0 : Fin 1)

@[simp] lemma e1CLM_apply (r : ℝ) (i : Fin 1) : e1CLM r i = r := rfl
@[simp] lemma e1EvalCLM_apply (v : OMA.S_mo_388562.E 1) : e1EvalCLM v = v 0 := rfl
@[simp] lemma e1EvalCLM_e1CLM (r : ℝ) : e1EvalCLM (e1CLM r) = r := rfl

lemma e1CLM_e1EvalCLM (v : OMA.S_mo_388562.E 1) : e1CLM (v 0) = v := by
  ext i
  rw [Fin.eq_zero i]
  rfl

lemma norm_e1 (v : OMA.S_mo_388562.E 1) : ‖v‖ = |v 0| := by
  rw [EuclideanSpace.norm_eq]
  simp [Real.norm_eq_abs, Real.sqrt_sq_eq_abs]

/-- 1D Brownian motion valued in `E 1`. -/
noncomputable def lcVecW (t : ℝ≥0) (ω : LCΩ) : OMA.S_mo_388562.E 1 :=
  e1CLM (lcBrownian t ω)

lemma lcVecW_isVectorBrownian : OMA.S_mo_388562.IsVectorBrownian LCP lcVecW := by
  refine ⟨fun i => ?_, iIndepFun.of_subsingleton⟩
  have heq : (fun t ω => lcVecW t ω i) = lcBrownian := rfl
  rw [heq]
  exact lcBrownian_isBrownianReal

/-- Dissipative cubic drift `b(x) = -x^3` in dimension 1. -/
noncomputable def cubicDrift (v : OMA.S_mo_388562.E 1) : OMA.S_mo_388562.E 1 :=
  e1CLM (-(v 0) ^ 3)

lemma cubicDrift_locallyLipschitz : LocallyLipschitz cubicDrift := by
  have hcd : ContDiff ℝ 1 cubicDrift := by
    have h0 : ContDiff ℝ 1 (fun v : OMA.S_mo_388562.E 1 => -(e1EvalCLM v) ^ 3) :=
      ((e1EvalCLM.contDiff).pow 3).neg
    exact e1CLM.contDiff.comp h0
  exact hcd.locallyLipschitz

/-- Clamping a real number to `[0, 1]`. -/
def cl01 (t : ℝ) : ℝ := max 0 (min 1 t)

lemma cl01_continuous : Continuous cl01 := by unfold cl01; fun_prop

lemma cl01_mem_Icc (t : ℝ) : cl01 t ∈ Set.Icc (0 : ℝ) 1 := by
  unfold cl01
  exact ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩

lemma cl01_eq_self {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) : cl01 t = t := by
  unfold cl01
  rw [min_eq_right ht.2, max_eq_right ht.1]

/-- Clamping a state value to `[-M, M]`. -/
def clamp (M u : ℝ) : ℝ := max (-M) (min M u)

lemma clamp_abs_le {M : ℝ} (hM : 0 ≤ M) (u : ℝ) : |clamp M u| ≤ M := by
  unfold clamp
  rw [abs_le]
  exact ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩

lemma clamp_eq_self {M u : ℝ} (hu : |u| ≤ M) : clamp M u = u := by
  unfold clamp
  rw [abs_le] at hu
  rw [min_eq_right hu.2, max_eq_right hu.1]

lemma clamp_lipschitz (M u v : ℝ) : |clamp M u - clamp M v| ≤ |u - v| := by
  unfold clamp
  have h1 : |max (-M) (min M u) - max (-M) (min M v)| ≤ |min M u - min M v| := by
    rw [max_comm (-M) (min M u), max_comm (-M) (min M v)]
    exact abs_max_sub_max_le_abs _ _ _
  have h2 : |min M u - min M v| ≤ |u - v| := by
    rcases le_total M u with hu | hu <;> rcases le_total M v with hv | hv
    · rw [min_eq_left hu, min_eq_left hv, sub_self, abs_zero]; exact abs_nonneg _
    · rw [min_eq_left hu, min_eq_right hv, abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]
      linarith
    · rw [min_eq_right hu, min_eq_left hv, abs_of_nonpos (by linarith), abs_of_nonpos (by linarith)]
      linarith
    · rw [min_eq_right hu, min_eq_right hv]
  exact h1.trans h2

/-- Clamped cubic ODE right-hand side. -/
def odeRHS (M : ℝ) (g : ℝ → ℝ) (s u : ℝ) : ℝ :=
  -(clamp M u + g s) ^ 3

lemma abs_odeRHS_le {M : ℝ} {g : ℝ → ℝ} (hM : 0 ≤ M)
    (hg : ∀ s ∈ Set.Icc (0 : ℝ) 1, |g s| ≤ M) {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) 1) (u : ℝ) :
    |odeRHS M g s u| ≤ 8 * M ^ 3 := by
  unfold odeRHS
  rw [abs_neg, abs_pow]
  have h1 : |clamp M u + g s| ≤ 2 * M := by
    calc |clamp M u + g s| ≤ |clamp M u| + |g s| := abs_add_le _ _
      _ ≤ M + M := add_le_add (clamp_abs_le hM u) (hg s hs)
      _ = 2 * M := by ring
  calc |clamp M u + g s| ^ 3 ≤ (2 * M) ^ 3 :=
        pow_le_pow_left₀ (abs_nonneg _) h1 3
    _ = 8 * M ^ 3 := by ring

lemma abs_odeRHS_sub_le {M : ℝ} {g : ℝ → ℝ} (hM : 0 ≤ M)
    (hg : ∀ s ∈ Set.Icc (0 : ℝ) 1, |g s| ≤ M) {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) 1) (u v : ℝ) :
    |odeRHS M g s u - odeRHS M g s v| ≤ 12 * M ^ 2 * |u - v| := by
  unfold odeRHS
  set a := clamp M u + g s
  set b := clamp M v + g s
  have ha : |a| ≤ 2 * M := by
    calc |a| ≤ |clamp M u| + |g s| := abs_add_le _ _
      _ ≤ M + M := add_le_add (clamp_abs_le hM u) (hg s hs)
      _ = 2 * M := by ring
  have hb : |b| ≤ 2 * M := by
    calc |b| ≤ |clamp M v| + |g s| := abs_add_le _ _
      _ ≤ M + M := add_le_add (clamp_abs_le hM v) (hg s hs)
      _ = 2 * M := by ring
  have hfac : -(a ^ 3) - -(b ^ 3) = (b - a) * (a ^ 2 + a * b + b ^ 2) := by ring
  rw [hfac, abs_mul]
  have hba : |b - a| ≤ |u - v| := by
    have : b - a = -(clamp M u - clamp M v) := by simp [a, b]
    rw [this, abs_neg]
    exact clamp_lipschitz M u v
  have hq : |a ^ 2 + a * b + b ^ 2| ≤ 12 * M ^ 2 := by
    calc |a ^ 2 + a * b + b ^ 2|
        ≤ |a ^ 2 + a * b| + |b ^ 2| := abs_add_le _ _
      _ ≤ |a ^ 2| + |a * b| + |b ^ 2| := add_le_add (abs_add_le _ _) le_rfl
      _ = |a| ^ 2 + |a| * |b| + |b| ^ 2 := by rw [abs_pow, abs_pow, abs_mul]
      _ ≤ (2 * M) ^ 2 + (2 * M) * (2 * M) + (2 * M) ^ 2 := by
            have h1 := pow_le_pow_left₀ (abs_nonneg a) ha 2
            have h2 := mul_le_mul ha hb (abs_nonneg b) (by linarith)
            have h3 := pow_le_pow_left₀ (abs_nonneg b) hb 2
            linarith
      _ = 12 * M ^ 2 := by ring
  calc |b - a| * |a ^ 2 + a * b + b ^ 2|
      ≤ |u - v| * (12 * M ^ 2) := mul_le_mul hba hq (abs_nonneg _) (abs_nonneg _)
    _ = 12 * M ^ 2 * |u - v| := mul_comm _ _

/-- Picard iterates for the clamped cubic ODE, extended continuously to all of `ℝ`. -/
noncomputable def picard (M : ℝ) (g : ℝ → ℝ) : ℕ → ℝ → ℝ
  | 0, _ => 0
  | k + 1, t => ∫ s in (0 : ℝ)..(cl01 t), odeRHS M g s (picard M g k s)

lemma picard_continuous (M : ℝ) {g : ℝ → ℝ} (hg : Continuous g) :
    ∀ k : ℕ, Continuous (picard M g k)
  | 0 => continuous_const
  | k + 1 => by
    have hih := picard_continuous M hg k
    have hcont : Continuous (fun s => odeRHS M g s (picard M g k s)) := by
      unfold odeRHS clamp
      fun_prop
    have hint_cont : Continuous (fun u : ℝ => ∫ s in (0 : ℝ)..u, odeRHS M g s (picard M g k s)) :=
      intervalIntegral.continuous_primitive (fun a b => hcont.intervalIntegrable a b) 0
    exact hint_cont.comp cl01_continuous

lemma picard_diff_le {M : ℝ} {g : ℝ → ℝ} (hM : 0 ≤ M) (hg_cont : Continuous g)
    (hg : ∀ s ∈ Set.Icc (0 : ℝ) 1, |g s| ≤ M) :
    ∀ (k : ℕ) (t : ℝ), t ∈ Set.Icc (0 : ℝ) 1 →
      |picard M g (k + 1) t - picard M g k t| ≤
        (8 * M ^ 3) * ((12 * M ^ 2) * t) ^ k / (k.factorial : ℝ)
  | 0, t, ht => by
    simp only [picard, cl01_eq_self ht, sub_zero, pow_zero, mul_one, Nat.factorial_zero,
      Nat.cast_one, div_one]
    have hcont : Continuous (fun s => odeRHS M g s 0) := by unfold odeRHS clamp; fun_prop
    calc |∫ s in (0 : ℝ)..t, odeRHS M g s 0|
        ≤ ∫ s in (0 : ℝ)..t, |odeRHS M g s 0| :=
          intervalIntegral.abs_integral_le_integral_abs ht.1
      _ ≤ ∫ _s in (0 : ℝ)..t, (8 * M ^ 3) := by
          refine intervalIntegral.integral_mono_on ht.1 (hcont.abs.intervalIntegrable _ _)
            intervalIntegrable_const fun s hs => abs_odeRHS_le hM hg ⟨hs.1, hs.2.trans ht.2⟩ 0
      _ = t * (8 * M ^ 3) := by simp; ring
      _ ≤ 1 * (8 * M ^ 3) := by nlinarith [ht.2, pow_nonneg hM 3]
      _ = 8 * M ^ 3 := one_mul _
  | k + 1, t, ht => by
    have hih := picard_diff_le hM hg_cont hg k
    have hcont1 : Continuous (fun s => odeRHS M g s (picard M g (k + 1) s)) := by
      have := picard_continuous M hg_cont (k + 1); unfold odeRHS clamp; fun_prop
    have hcont0 : Continuous (fun s => odeRHS M g s (picard M g k s)) := by
      have := picard_continuous M hg_cont k; unfold odeRHS clamp; fun_prop
    have hrew : picard M g (k + 2) t - picard M g (k + 1) t =
        (∫ s in (0 : ℝ)..t, odeRHS M g s (picard M g (k + 1) s)) -
          (∫ s in (0 : ℝ)..t, odeRHS M g s (picard M g k s)) := by
      rw [picard, picard, cl01_eq_self ht]
    rw [hrew, ← intervalIntegral.integral_sub (hcont1.intervalIntegrable _ _) (hcont0.intervalIntegrable _ _)]
    have hbound_cont : Continuous (fun s : ℝ =>
        (12 * M ^ 2) * ((8 * M ^ 3) * ((12 * M ^ 2) * s) ^ k / (k.factorial : ℝ))) := by
      fun_prop
    calc |∫ s in (0 : ℝ)..t, (odeRHS M g s (picard M g (k + 1) s) - odeRHS M g s (picard M g k s))|
        ≤ ∫ s in (0 : ℝ)..t, |odeRHS M g s (picard M g (k + 1) s) - odeRHS M g s (picard M g k s)| :=
          intervalIntegral.abs_integral_le_integral_abs ht.1
      _ ≤ ∫ s in (0 : ℝ)..t,
            (12 * M ^ 2) * ((8 * M ^ 3) * ((12 * M ^ 2) * s) ^ k / (k.factorial : ℝ)) := by
          refine intervalIntegral.integral_mono_on ht.1
            ((hcont1.sub hcont0).abs.intervalIntegrable _ _)
            (hbound_cont.intervalIntegrable _ _) fun s hs => ?_
          have hs01 : s ∈ Set.Icc (0 : ℝ) 1 := ⟨hs.1, hs.2.trans ht.2⟩
          exact (abs_odeRHS_sub_le hM hg hs01 _ _).trans
            (mul_le_mul_of_nonneg_left (hih s hs01) (by positivity))
      _ = (8 * M ^ 3) * ((12 * M ^ 2) ^ (k + 1) / (k.factorial : ℝ)) *
            ∫ s in (0 : ℝ)..t, s ^ k := by
          have heq : (fun s : ℝ => (12 * M ^ 2) * ((8 * M ^ 3) * ((12 * M ^ 2) * s) ^ k / (k.factorial : ℝ))) =
              fun s => ((8 * M ^ 3) * ((12 * M ^ 2) ^ (k + 1) / (k.factorial : ℝ))) * s ^ k := by
            ext s; rw [mul_pow, pow_succ]; ring
          rw [heq, intervalIntegral.integral_const_mul]
      _ = (8 * M ^ 3) * ((12 * M ^ 2) * t) ^ (k + 1) / ((k + 1).factorial : ℝ) := by
          rw [integral_pow, zero_pow (Nat.succ_ne_zero k), sub_zero, Nat.factorial_succ]
          push_cast
          rw [mul_pow]
          have hfk : (k.factorial : ℝ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero k
          have hk1 : ((k : ℝ) + 1) ≠ 0 := by positivity
          field_simp [hfk, hk1]
          ring

lemma picard_diff_le_all {M : ℝ} {g : ℝ → ℝ} (hM : 0 ≤ M) (hg_cont : Continuous g)
    (hg : ∀ s ∈ Set.Icc (0 : ℝ) 1, |g s| ≤ M) (k : ℕ) (t : ℝ) :
    |picard M g (k + 1) t - picard M g k t| ≤
      (8 * M ^ 3) * (12 * M ^ 2) ^ k / (k.factorial : ℝ) := by
  have hcl : picard M g (k + 1) t - picard M g k t =
      picard M g (k + 1) (cl01 t) - picard M g k (cl01 t) := by
    cases k with
    | zero => simp [picard, cl01_eq_self (cl01_mem_Icc t)]
    | succ k => simp [picard, cl01_eq_self (cl01_mem_Icc t)]
  rw [hcl]
  have h1 := picard_diff_le hM hg_cont hg k (cl01 t) (cl01_mem_Icc t)
  have ht1 : cl01 t ≤ 1 := (cl01_mem_Icc t).2
  have ht0 : 0 ≤ cl01 t := (cl01_mem_Icc t).1
  have hpow : (12 * M ^ 2 * cl01 t) ^ k ≤ (12 * M ^ 2) ^ k :=
    pow_le_pow_left₀ (by positivity) (by nlinarith [sq_nonneg M]) k
  refine h1.trans ?_
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hpow (by positivity)) (by positivity)

/-- Uniform limit of Picard iterates for the clamped cubic ODE. -/
noncomputable def odeSol (M : ℝ) (g : ℝ → ℝ) (t : ℝ) : ℝ :=
  ∑' k : ℕ, (picard M g (k + 1) t - picard M g k t)

lemma odeSol_summable_bound (M : ℝ) :
    Summable (fun k : ℕ => (8 * M ^ 3) * (12 * M ^ 2) ^ k / (k.factorial : ℝ)) := by
  have h := (Real.summable_pow_div_factorial (12 * M ^ 2)).mul_left (8 * M ^ 3)
  simpa [mul_div_assoc] using h

lemma odeSol_continuous {M : ℝ} {g : ℝ → ℝ} (hM : 0 ≤ M) (hg_cont : Continuous g)
    (hg : ∀ s ∈ Set.Icc (0 : ℝ) 1, |g s| ≤ M) :
    Continuous (odeSol M g) := by
  refine continuous_tsum (fun k => (picard_continuous M hg_cont (k + 1)).sub
    (picard_continuous M hg_cont k)) (odeSol_summable_bound M) (fun k t => ?_)
  rw [Real.norm_eq_abs]
  exact picard_diff_le_all hM hg_cont hg k t

lemma picard_tendsto_odeSol {M : ℝ} {g : ℝ → ℝ} (hM : 0 ≤ M) (hg_cont : Continuous g)
    (hg : ∀ s ∈ Set.Icc (0 : ℝ) 1, |g s| ≤ M) (t : ℝ) :
    Tendsto (fun k => picard M g k t) atTop (𝓝 (odeSol M g t)) := by
  have hs : Summable (fun k : ℕ => picard M g (k + 1) t - picard M g k t) :=
    Summable.of_norm_bounded (odeSol_summable_bound M) fun k => by
      rw [Real.norm_eq_abs]; exact picard_diff_le_all hM hg_cont hg k t
  have htel : ∀ k : ℕ, ∑ i ∈ Finset.range k, (picard M g (i + 1) t - picard M g i t) =
      picard M g k t := by
    intro k
    rw [Finset.sum_range_sub (fun i => picard M g i t) k]
    simp [picard]
  simpa [odeSol, htel] using hs.hasSum.tendsto_sum_nat

lemma odeSol_eq_integral {M : ℝ} {g : ℝ → ℝ} (hM : 0 ≤ M) (hg_cont : Continuous g)
    (hg : ∀ s ∈ Set.Icc (0 : ℝ) 1, |g s| ≤ M) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    odeSol M g t = ∫ s in (0 : ℝ)..t, odeRHS M g s (odeSol M g s) := by
  have hlhs : Tendsto (fun k => picard M g (k + 1) t) atTop (𝓝 (odeSol M g t)) :=
    (picard_tendsto_odeSol hM hg_cont hg t).comp (tendsto_add_atTop_nat 1)
  have hrhs : Tendsto (fun k => picard M g (k + 1) t) atTop
      (𝓝 (∫ s in (0 : ℝ)..t, odeRHS M g s (odeSol M g s))) := by
    simp only [picard, cl01_eq_self ht]
    refine intervalIntegral.tendsto_integral_filter_of_dominated_convergence
      (fun _ => 8 * M ^ 3) ?_ ?_ intervalIntegrable_const ?_
    · refine Eventually.of_forall fun k => ?_
      have hcont : Continuous (fun s => odeRHS M g s (picard M g k s)) := by
        have := picard_continuous M hg_cont k; unfold odeRHS clamp; fun_prop
      exact hcont.aestronglyMeasurable
    · refine Eventually.of_forall fun k => ?_
      filter_upwards with s hs
      rw [Set.uIoc_of_le ht.1] at hs
      rw [Real.norm_eq_abs]
      exact abs_odeRHS_le hM hg ⟨hs.1.le, hs.2.trans ht.2⟩ _
    · filter_upwards with s _
      have hcont : Continuous (fun u => odeRHS M g s u) := by unfold odeRHS clamp; fun_prop
      exact (hcont.tendsto _).comp (picard_tendsto_odeSol hM hg_cont hg s)
  exact tendsto_nhds_unique hlhs hrhs

lemma odeSol_zero {M : ℝ} {g : ℝ → ℝ} (hM : 0 ≤ M) (hg_cont : Continuous g)
    (hg : ∀ s ∈ Set.Icc (0 : ℝ) 1, |g s| ≤ M) : odeSol M g 0 = 0 := by
  rw [odeSol_eq_integral hM hg_cont hg ⟨le_rfl, zero_le_one⟩, intervalIntegral.integral_same]

/-- Inward barrier: if `|g s| + 1 ≤ M` on `[0, 1]`, then `|odeSol M g t| ≤ M` on `[0, 1]`. -/
lemma odeSol_abs_le {M : ℝ} {g : ℝ → ℝ} (hM : 1 ≤ M) (hg_cont : Continuous g)
    (hg : ∀ s ∈ Set.Icc (0 : ℝ) 1, |g s| + 1 ≤ M) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    |odeSol M g t| ≤ M := by
  have hM0 : 0 ≤ M := by linarith
  have hg' : ∀ s ∈ Set.Icc (0 : ℝ) 1, |g s| ≤ M := fun s hs => by linarith [hg s hs]
  have hy_cont : Continuous (odeSol M g) := odeSol_continuous hM0 hg_cont hg'
  have hrhs_cont : Continuous (fun s => odeRHS M g s (odeSol M g s)) := by
    unfold odeRHS clamp; fun_prop
  rw [abs_le]
  constructor
  · by_contra hlt
    push Not at hlt
    let S : Set ℝ := {s ∈ Set.Icc (0 : ℝ) t | -M ≤ odeSol M g s}
    have h0S : (0 : ℝ) ∈ S := ⟨⟨le_rfl, ht.1⟩, by rw [odeSol_zero hM0 hg_cont hg']; linarith⟩
    have hS_bdd : BddAbove S := ⟨t, fun s hs => hs.1.2⟩
    have hS_closed : IsClosed S := isClosed_Icc.inter (isClosed_le continuous_const hy_cont)
    let t₀ := sSup S
    have ht₀_S : t₀ ∈ S := hS_closed.csSup_mem ⟨0, h0S⟩ hS_bdd
    have ht₀_lt : t₀ < t := lt_of_le_of_ne ht₀_S.1.2 fun heq => by
      have := ht₀_S.2; rw [heq] at this; linarith
    have hgt : ∀ s ∈ Set.Ioc t₀ t, odeSol M g s < -M := by
      intro s hs
      by_contra hge; push Not at hge
      have hsS : s ∈ S := ⟨⟨ht₀_S.1.1.trans hs.1.le, hs.2⟩, hge⟩
      exact not_lt.mpr (le_csSup hS_bdd hsS) hs.1
    have ht₀_eq : odeSol M g t₀ = -M := by
      refine le_antisymm ?_ ht₀_S.2
      have hseq : Tendsto (fun n : ℕ => t₀ + (t - t₀) / ((n : ℝ) + 1)) atTop (𝓝 t₀) := by
        have h1 : Tendsto (fun n : ℕ => (t - t₀) / ((n : ℝ) + 1)) atTop (𝓝 0) :=
          tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
        simpa using h1.const_add t₀
      have hlim := (hy_cont.tendsto t₀).comp hseq
      refine le_of_tendsto hlim (Eventually.of_forall fun n => ?_)
      have hpos : (0 : ℝ) < (t - t₀) / ((n : ℝ) + 1) := by
        exact div_pos (sub_pos.mpr ht₀_lt) (by positivity)
      have hle : (t - t₀) / ((n : ℝ) + 1) ≤ t - t₀ :=
        div_le_self (sub_nonneg.mpr ht₀_lt.le) (by linarith)
      exact (hgt _ ⟨by linarith, by linarith⟩).le
    have hdiff : odeSol M g t - odeSol M g t₀ =
        ∫ s in t₀..t, odeRHS M g s (odeSol M g s) := by
      rw [odeSol_eq_integral hM0 hg_cont hg' ht,
        odeSol_eq_integral hM0 hg_cont hg' ⟨ht₀_S.1.1, ht₀_S.1.2.trans ht.2⟩,
        intervalIntegral.integral_interval_sub_left (hrhs_cont.intervalIntegrable _ _)
          (hrhs_cont.intervalIntegrable _ _)]
    have hnonneg : 0 ≤ ∫ s in t₀..t, odeRHS M g s (odeSol M g s) := by
      rw [intervalIntegral.integral_of_le ht₀_lt.le]
      refine setIntegral_nonneg measurableSet_Ioc fun s hs => ?_
      have hys : odeSol M g s < -M := hgt s hs
      have hcl : clamp M (odeSol M g s) = -M := by
        unfold clamp
        rw [min_eq_right (by linarith), max_eq_left hys.le]
      have hgs : |g s| + 1 ≤ M := hg s ⟨ht₀_S.1.1.trans hs.1.le, hs.2.trans ht.2⟩
      have hsum : clamp M (odeSol M g s) + g s ≤ -1 := by
        rw [hcl]; linarith [(abs_le.mp (by linarith : |g s| ≤ M - 1)).2]
      unfold odeRHS
      have : (clamp M (odeSol M g s) + g s) ^ 3 ≤ (-1 : ℝ) ^ 3 :=
        (Odd.pow_le_pow (by decide : Odd 3)).mpr hsum
      linarith
    linarith
  · by_contra hgt
    push Not at hgt
    let S : Set ℝ := {s ∈ Set.Icc (0 : ℝ) t | odeSol M g s ≤ M}
    have h0S : (0 : ℝ) ∈ S := ⟨⟨le_rfl, ht.1⟩, by rw [odeSol_zero hM0 hg_cont hg']; linarith⟩
    have hS_bdd : BddAbove S := ⟨t, fun s hs => hs.1.2⟩
    have hS_closed : IsClosed S := isClosed_Icc.inter (isClosed_le hy_cont continuous_const)
    let t₀ := sSup S
    have ht₀_S : t₀ ∈ S := hS_closed.csSup_mem ⟨0, h0S⟩ hS_bdd
    have ht₀_lt : t₀ < t := lt_of_le_of_ne ht₀_S.1.2 fun heq => by
      have := ht₀_S.2; rw [heq] at this; linarith
    have hgt' : ∀ s ∈ Set.Ioc t₀ t, M < odeSol M g s := by
      intro s hs
      by_contra hle; push Not at hle
      have hsS : s ∈ S := ⟨⟨ht₀_S.1.1.trans hs.1.le, hs.2⟩, hle⟩
      exact not_lt.mpr (le_csSup hS_bdd hsS) hs.1
    have ht₀_eq : odeSol M g t₀ = M := by
      refine le_antisymm ht₀_S.2 ?_
      have hseq : Tendsto (fun n : ℕ => t₀ + (t - t₀) / ((n : ℝ) + 1)) atTop (𝓝 t₀) := by
        have h1 : Tendsto (fun n : ℕ => (t - t₀) / ((n : ℝ) + 1)) atTop (𝓝 0) :=
          tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
        simpa using h1.const_add t₀
      have hlim := (hy_cont.tendsto t₀).comp hseq
      refine ge_of_tendsto hlim (Eventually.of_forall fun n => ?_)
      have hpos : (0 : ℝ) < (t - t₀) / ((n : ℝ) + 1) :=
        div_pos (sub_pos.mpr ht₀_lt) (by positivity)
      have hle : (t - t₀) / ((n : ℝ) + 1) ≤ t - t₀ :=
        div_le_self (sub_nonneg.mpr ht₀_lt.le) (by linarith)
      exact (hgt' _ ⟨by linarith, by linarith⟩).le
    have hdiff : odeSol M g t - odeSol M g t₀ =
        ∫ s in t₀..t, odeRHS M g s (odeSol M g s) := by
      rw [odeSol_eq_integral hM0 hg_cont hg' ht,
        odeSol_eq_integral hM0 hg_cont hg' ⟨ht₀_S.1.1, ht₀_S.1.2.trans ht.2⟩,
        intervalIntegral.integral_interval_sub_left (hrhs_cont.intervalIntegrable _ _)
          (hrhs_cont.intervalIntegrable _ _)]
    have hnonpos : ∫ s in t₀..t, odeRHS M g s (odeSol M g s) ≤ 0 := by
      rw [intervalIntegral.integral_of_le ht₀_lt.le]
      refine setIntegral_nonpos measurableSet_Ioc fun s hs => ?_
      have hys : M < odeSol M g s := hgt' s hs
      have hcl : clamp M (odeSol M g s) = M := by
        unfold clamp
        rw [min_eq_left hys.le, max_eq_right (by linarith)]
      have hgs : |g s| + 1 ≤ M := hg s ⟨ht₀_S.1.1.trans hs.1.le, hs.2.trans ht.2⟩
      have hsum : 1 ≤ clamp M (odeSol M g s) + g s := by
        rw [hcl]; linarith [(abs_le.mp (by linarith : |g s| ≤ M - 1)).1]
      unfold odeRHS
      have : (1 : ℝ) ^ 3 ≤ (clamp M (odeSol M g s) + g s) ^ 3 :=
        pow_le_pow_left₀ zero_le_one hsum 3
      linarith
    linarith

lemma odeSol_solves_cubic {M : ℝ} {g : ℝ → ℝ} (hM : 1 ≤ M) (hg_cont : Continuous g)
    (hg : ∀ s ∈ Set.Icc (0 : ℝ) 1, |g s| + 1 ≤ M) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    odeSol M g t = ∫ s in (0 : ℝ)..t, -(odeSol M g s + g s) ^ 3 := by
  have hM0 : 0 ≤ M := by linarith
  have hg' : ∀ s ∈ Set.Icc (0 : ℝ) 1, |g s| ≤ M := fun s hs => by linarith [hg s hs]
  rw [odeSol_eq_integral hM0 hg_cont hg' ht]
  refine intervalIntegral.integral_congr fun s hs => ?_
  rw [Set.uIcc_of_le ht.1] at hs
  unfold odeRHS
  rw [clamp_eq_self (odeSol_abs_le hM hg_cont hg ⟨hs.1, hs.2.trans ht.2⟩)]

lemma picard_measurable {M : LCΩ → ℝ} {g : LCΩ → ℝ → ℝ}
    (hM_meas : Measurable M) (hg_cont : ∀ ω, Continuous (g ω))
    (hg_meas : ∀ t, Measurable (fun ω => g ω t)) :
    ∀ k : ℕ, ∀ t : ℝ, Measurable (fun ω : LCΩ => picard (M ω) (g ω) k t)
  | 0, _ => measurable_const
  | k + 1, t => by
    have ih := picard_measurable hM_meas hg_cont hg_meas k
    have hu_cont : ∀ ω : LCΩ, Continuous (fun s => odeRHS (M ω) (g ω) s (picard (M ω) (g ω) k s)) := by
      intro ω
      have h1 := picard_continuous (M ω) (hg_cont ω) k
      have h2 := hg_cont ω
      unfold odeRHS clamp; fun_prop
    have hu_meas : ∀ s : ℝ, StronglyMeasurable (fun ω : LCΩ =>
        odeRHS (M ω) (g ω) s (picard (M ω) (g ω) k s)) := by
      intro s
      unfold odeRHS clamp
      have hmin : Measurable (fun ω => min (M ω) (picard (M ω) (g ω) k s)) := hM_meas.min (ih s)
      have hmax : Measurable (fun ω => max (-M ω) (min (M ω) (picard (M ω) (g ω) k s))) :=
        hM_meas.neg.max hmin
      exact (((hmax.add (hg_meas s)).pow_const 3).neg).stronglyMeasurable
    have hjoint : StronglyMeasurable (Function.uncurry fun (s : ℝ) (ω : LCΩ) =>
        odeRHS (M ω) (g ω) s (picard (M ω) (g ω) k s)) :=
      stronglyMeasurable_uncurry_of_continuous_of_stronglyMeasurable hu_cont hu_meas
    have hswap : StronglyMeasurable (fun p : LCΩ × ℝ =>
        odeRHS (M p.1) (g p.1) p.2 (picard (M p.1) (g p.1) k p.2)) :=
      hjoint.comp_measurable measurable_swap
    have hint_meas := hswap.integral_prod_right' (ν := volume.restrict (Set.Ioc (0 : ℝ) (cl01 t)))
    have heq : (fun ω : LCΩ => picard (M ω) (g ω) (k + 1) t) =
        fun ω : LCΩ => ∫ s in Set.Ioc (0 : ℝ) (cl01 t),
          odeRHS (M ω) (g ω) s (picard (M ω) (g ω) k s) := by
      ext ω
      simp only [picard]
      rw [intervalIntegral.integral_of_le (cl01_mem_Icc t).1]
    rw [heq]
    exact hint_meas.measurable

/-- Global existence of a jointly measurable solution for the 1D cubic drift and any smooth forcing. -/
lemma exists_isSolution_cubic (x : OMA.S_mo_388562.E 1) (f : ℝ → OMA.S_mo_388562.E 1)
    (hf : ContDiffOn ℝ ⊤ f (Set.Icc 0 1)) :
    ∃ X, OMA.S_mo_388562.IsSolution LCP lcVecW cubicDrift x f X := by
  let fExt : ℝ → ℝ := fun s => (f (cl01 s)) 0
  have hfExt_cont : Continuous fExt :=
    (e1EvalCLM.continuous.comp_continuousOn hf.continuousOn).comp_continuous
      cl01_continuous cl01_mem_Icc
  let Fint : ℝ → ℝ := fun t => ∫ s in (0 : ℝ)..t, fExt s
  have hFint_cont : Continuous Fint :=
    intervalIntegral.continuous_primitive (fun a b => hfExt_cont.intervalIntegrable a b) 0
  let g : LCΩ → ℝ → ℝ := fun ω t => x 0 + Fint t + lcBrownian t.toNNReal ω
  have hg_cont : ∀ ω : LCΩ, Continuous (g ω) := fun ω =>
    (continuous_const.add hFint_cont).add
      ((lcBrownian_continuous ω).comp continuous_real_toNNReal)
  have hg_meas : ∀ t : ℝ, Measurable (fun ω : LCΩ => g ω t) := fun t =>
    measurable_const.add (lcBrownian_measurable t.toNNReal)
  let M : LCΩ → ℝ := fun ω => 1 + ⨆ q : ℚ, |g ω (cl01 (q : ℝ))|
  have hM_meas : Measurable M := by
    refine measurable_const.add (Measurable.iSup fun q => ?_)
    exact continuous_abs.measurable.comp (hg_meas (cl01 (q : ℝ)))
  have hM_bdd : ∀ ω : LCΩ, BddAbove (Set.range fun q : ℚ => |g ω (cl01 (q : ℝ))|) := by
    intro ω
    obtain ⟨C, hC⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).exists_bound_of_continuousOn
      (hg_cont ω).continuousOn
    refine ⟨C, ?_⟩
    rintro _ ⟨q, rfl⟩
    simpa [Real.norm_eq_abs] using hC (cl01 (q : ℝ)) (cl01_mem_Icc _)
  have hM_ge_one : ∀ ω : LCΩ, 1 ≤ M ω := by
    intro ω
    have h0 : 0 ≤ ⨆ q : ℚ, |g ω (cl01 (q : ℝ))| :=
      le_ciSup_of_le (hM_bdd ω) 0 (abs_nonneg _)
    dsimp only [M]; linarith
  have hM_bound : ∀ (ω : LCΩ) (s : ℝ), s ∈ Set.Icc (0 : ℝ) 1 → |g ω s| + 1 ≤ M ω := by
    intro ω s hs
    have hcont : Continuous (fun r : ℝ => |g ω (cl01 r)|) :=
      continuous_abs.comp ((hg_cont ω).comp cl01_continuous)
    have hle : |g ω (cl01 s)| ≤ ⨆ q : ℚ, |g ω (cl01 (q : ℝ))| := by
      have hdense := (Rat.denseRange_cast (𝕜 := ℝ)).closure_eq
      have hmem : s ∈ closure (Set.range ((↑) : ℚ → ℝ)) := by rw [hdense]; trivial
      rw [mem_closure_iff_seq_limit] at hmem
      obtain ⟨u, hu_mem, hu_lim⟩ := hmem
      refine le_of_tendsto ((hcont.tendsto s).comp hu_lim) (Eventually.of_forall fun n => ?_)
      obtain ⟨q, hq⟩ := hu_mem n
      simp only [Function.comp_apply]
      rw [← hq]
      exact le_ciSup (hM_bdd ω) q
    rw [cl01_eq_self hs] at hle
    dsimp only [M]; linarith
  have hpic_meas : ∀ k : ℕ, ∀ t : ℝ, Measurable (fun ω : LCΩ => picard (M ω) (g ω) k t) :=
    picard_measurable hM_meas hg_cont hg_meas
  have hsol_meas : ∀ t : ℝ, Measurable (fun ω : LCΩ => odeSol (M ω) (g ω) t) := by
    intro t
    refine measurable_of_tendsto_metrizable (fun k => hpic_meas k t) (tendsto_pi_nhds.mpr fun ω => ?_)
    exact picard_tendsto_odeSol (by linarith [hM_ge_one ω]) (hg_cont ω)
      (fun s hs => by linarith [hM_bound ω s hs]) t
  let X : ℝ → LCΩ → OMA.S_mo_388562.E 1 := fun t ω => e1CLM (odeSol (M ω) (g ω) t + g ω t)
  refine ⟨X, ?_, ae_of_all _ fun ω => ⟨?_, ?_⟩⟩
  · have hX_cont : ∀ ω : LCΩ, Continuous (fun t => X t ω) := fun ω =>
      e1CLM.continuous.comp ((odeSol_continuous (by linarith [hM_ge_one ω]) (hg_cont ω)
        (fun s hs => by linarith [hM_bound ω s hs])).add (hg_cont ω))
    have hX_meas : ∀ t : ℝ, StronglyMeasurable (X t) := fun t =>
      (e1CLM.continuous.measurable.comp ((hsol_meas t).add (hg_meas t))).stronglyMeasurable
    exact (stronglyMeasurable_uncurry_of_continuous_of_stronglyMeasurable hX_cont hX_meas).measurable
  · exact (e1CLM.continuous.comp ((odeSol_continuous (by linarith [hM_ge_one ω]) (hg_cont ω)
      (fun s hs => by linarith [hM_bound ω s hs])).add (hg_cont ω))).continuousOn
  · intro t ht
    have hsol := odeSol_solves_cubic (hM_ge_one ω) (hg_cont ω) (hM_bound ω) ht
    have hdrift_int : ∫ s in (0 : ℝ)..t, cubicDrift (X s ω) =
        e1CLM (∫ s in (0 : ℝ)..t, -(odeSol (M ω) (g ω) s + g ω s) ^ 3) := by
      have hcont : Continuous (fun s => -(odeSol (M ω) (g ω) s + g ω s) ^ 3) :=
        (((odeSol_continuous (by linarith [hM_ge_one ω]) (hg_cont ω)
          (fun s hs => by linarith [hM_bound ω s hs])).add (hg_cont ω)).pow 3).neg
      have harg : (fun s => cubicDrift (X s ω)) =
          fun s => e1CLM (-(odeSol (M ω) (g ω) s + g ω s) ^ 3) := rfl
      rw [harg, ContinuousLinearMap.intervalIntegral_comp_comm e1CLM (hcont.intervalIntegrable 0 t)]
    have hf_int : ∫ s in (0 : ℝ)..t, f s = e1CLM (Fint t) := by
      have hcongr : ∫ s in (0 : ℝ)..t, f s = ∫ s in (0 : ℝ)..t, e1CLM (fExt s) := by
        refine intervalIntegral.integral_congr fun s hs => ?_
        rw [Set.uIcc_of_le ht.1] at hs
        have hs01 : s ∈ Set.Icc (0 : ℝ) 1 := ⟨hs.1, hs.2.trans ht.2⟩
        simp only [fExt, cl01_eq_self hs01]
        exact (e1CLM_e1EvalCLM (f s)).symm
      rw [hcongr, ContinuousLinearMap.intervalIntegral_comp_comm e1CLM
        (hfExt_cont.intervalIntegrable 0 t)]
    rw [hdrift_int, hf_int, ← hsol]
    change e1CLM (odeSol (M ω) (g ω) t + (x 0 + Fint t + lcBrownian t.toNNReal ω)) =
      x + e1CLM (odeSol (M ω) (g ω) t) + e1CLM (Fint t) + e1CLM (lcBrownian t.toNNReal ω)
    rw [← e1CLM_e1EvalCLM x]
    simp only [← map_add, e1CLM_apply]
    congr 1
    ring

/-! ### Section 4: Real-analytic rational pulse family and forcing -/

/-- Center of the `j`-th pulse in `[j/n, (j+1)/n]`. -/
noncomputable def pulseCenter (n j : ℕ) : ℝ :=
  ((j : ℝ) + 1 / 2) / (n : ℝ)

/-- Single rational pulse of height `n^2` and width `O(1/n^3)` centered at `pulseCenter n j`. -/
noncomputable def pulseTerm (n j : ℕ) (t : ℝ) : ℝ :=
  (n : ℝ) ^ 2 / (1 + ((n : ℝ) ^ 3 * (t - pulseCenter n j)) ^ 4)

/-- Explicit derivative of `pulseTerm n j`. -/
noncomputable def pulseTermDeriv (n j : ℕ) (t : ℝ) : ℝ :=
  -4 * (n : ℝ) ^ 5 * ((n : ℝ) ^ 3 * (t - pulseCenter n j)) ^ 3 /
    (1 + ((n : ℝ) ^ 3 * (t - pulseCenter n j)) ^ 4) ^ 2

/-- Sum of `n` real-analytic rational pulses on `[0, 1]`. -/
noncomputable def pulseSum (n : ℕ) (t : ℝ) : ℝ :=
  ∑ j ∈ Finset.range n, pulseTerm n j t

/-- Explicit derivative of `pulseSum n`. -/
noncomputable def pulseSumDeriv (n : ℕ) (t : ℝ) : ℝ :=
  ∑ j ∈ Finset.range n, pulseTermDeriv n j t

lemma pulse_denom_pos (n j : ℕ) (t : ℝ) :
    0 < 1 + ((n : ℝ) ^ 3 * (t - pulseCenter n j)) ^ 4 := by
  have h4 : 0 ≤ ((n : ℝ) ^ 3 * (t - pulseCenter n j)) ^ 4 := by
    have : ((n : ℝ) ^ 3 * (t - pulseCenter n j)) ^ 4 =
        (((n : ℝ) ^ 3 * (t - pulseCenter n j)) ^ 2) ^ 2 := by ring
    rw [this]; positivity
  linarith

lemma pulseTerm_nonneg (n j : ℕ) (t : ℝ) : 0 ≤ pulseTerm n j t :=
  div_nonneg (sq_nonneg _) (pulse_denom_pos n j t).le

lemma pulseSum_nonneg (n : ℕ) (t : ℝ) : 0 ≤ pulseSum n t :=
  Finset.sum_nonneg fun j _ => pulseTerm_nonneg n j t

lemma pulseTerm_hasDerivAt (n j : ℕ) (t : ℝ) :
    HasDerivAt (pulseTerm n j) (pulseTermDeriv n j t) t := by
  have hu : HasDerivAt (fun s : ℝ => (n : ℝ) ^ 3 * (s - pulseCenter n j)) ((n : ℝ) ^ 3) t := by
    have h1 := (hasDerivAt_id t).sub_const (pulseCenter n j)
    simpa using h1.const_mul ((n : ℝ) ^ 3)
  have hden : HasDerivAt (fun s : ℝ => 1 + ((n : ℝ) ^ 3 * (s - pulseCenter n j)) ^ 4)
      (4 * ((n : ℝ) ^ 3 * (t - pulseCenter n j)) ^ 3 * (n : ℝ) ^ 3) t := by
    have hp := hu.pow 4
    have ha := hp.const_add 1
    simpa using ha
  have hdiv := (hasDerivAt_const t ((n : ℝ) ^ 2)).div hden (pulse_denom_pos n j t).ne'
  refine hdiv.congr_deriv ?_
  unfold pulseTermDeriv
  ring

lemma pulseSum_hasDerivAt (n : ℕ) (t : ℝ) :
    HasDerivAt (pulseSum n) (pulseSumDeriv n t) t := by
  unfold pulseSum pulseSumDeriv
  exact HasDerivAt.fun_sum fun j _ => pulseTerm_hasDerivAt n j t

lemma pulseTerm_contDiff (n j : ℕ) : ContDiff ℝ ⊤ (pulseTerm n j) := by
  unfold pulseTerm
  have hu : ContDiff ℝ ⊤ (fun t : ℝ => (n : ℝ) ^ 3 * (t - pulseCenter n j)) :=
    contDiff_const.mul (contDiff_id.sub contDiff_const)
  exact contDiff_const.div (contDiff_const.add (hu.pow 4)) (fun t => (pulse_denom_pos n j t).ne')

lemma pulseTermDeriv_contDiff (n j : ℕ) : ContDiff ℝ ⊤ (pulseTermDeriv n j) := by
  unfold pulseTermDeriv
  have hu : ContDiff ℝ ⊤ (fun t : ℝ => (n : ℝ) ^ 3 * (t - pulseCenter n j)) :=
    contDiff_const.mul (contDiff_id.sub contDiff_const)
  exact (contDiff_const.mul (hu.pow 3)).div ((contDiff_const.add (hu.pow 4)).pow 2)
    (fun t => pow_ne_zero 2 (pulse_denom_pos n j t).ne')

lemma pulseSum_contDiff (n : ℕ) : ContDiff ℝ ⊤ (pulseSum n) :=
  ContDiff.sum fun j _ => pulseTerm_contDiff n j

lemma pulseSumDeriv_contDiff (n : ℕ) : ContDiff ℝ ⊤ (pulseSumDeriv n) :=
  ContDiff.sum fun j _ => pulseTermDeriv_contDiff n j

/-- Union of intervals `[pulseCenter n j - 1/(2n^2), pulseCenter n j + 1/(2n^2)]` of total measure `≤ 1/n`. -/
def pulseSupport (n : ℕ) : Set ℝ :=
  ⋃ j ∈ Finset.range n,
    Set.Icc (pulseCenter n j - 1 / (2 * (n : ℝ) ^ 2)) (pulseCenter n j + 1 / (2 * (n : ℝ) ^ 2))

lemma pulseSum_le_half_of_notMem {n : ℕ} (hn : 32 ≤ n) {t : ℝ} (ht : t ∉ pulseSupport n) :
    pulseSum n t ≤ 1 / 2 := by
  have hn0 : (0 : ℝ) < (n : ℝ) := by positivity
  have hn32 : (32 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  unfold pulseSum
  have hterm : ∀ j ∈ Finset.range n, pulseTerm n j t ≤ 16 / (n : ℝ) ^ 2 := by
    intro j hj
    have hnot : t ∉ Set.Icc (pulseCenter n j - 1 / (2 * (n : ℝ) ^ 2))
        (pulseCenter n j + 1 / (2 * (n : ℝ) ^ 2)) :=
      fun hmem => ht (mem_biUnion hj hmem)
    have hdist : 1 / (2 * (n : ℝ) ^ 2) ≤ |t - pulseCenter n j| := by
      simp only [mem_Icc, not_and_or, not_le] at hnot
      rcases hnot with hlt | hgt
      · rw [abs_of_neg (by linarith [show (0 : ℝ) < 1 / (2 * (n : ℝ) ^ 2) by positivity])]; linarith
      · rw [abs_of_pos (by linarith [show (0 : ℝ) < 1 / (2 * (n : ℝ) ^ 2) by positivity])]; linarith
    have hu_ge : (n : ℝ) / 2 ≤ |(n : ℝ) ^ 3 * (t - pulseCenter n j)| := by
      rw [abs_mul, abs_of_pos (pow_pos hn0 3)]
      have hmul := mul_le_mul_of_nonneg_left hdist (pow_nonneg hn0.le 3)
      have hsimp : (n : ℝ) ^ 3 * (1 / (2 * (n : ℝ) ^ 2)) = (n : ℝ) / 2 := by field_simp [hn0.ne']
      linarith
    have hden_ge : (n : ℝ) ^ 4 / 16 ≤ 1 + ((n : ℝ) ^ 3 * (t - pulseCenter n j)) ^ 4 := by
      have hpow : ((n : ℝ) / 2) ^ 4 ≤ |(n : ℝ) ^ 3 * (t - pulseCenter n j)| ^ 4 :=
        pow_le_pow_left₀ (by positivity) hu_ge 4
      have habs4 : |(n : ℝ) ^ 3 * (t - pulseCenter n j)| ^ 4 =
          ((n : ℝ) ^ 3 * (t - pulseCenter n j)) ^ 4 := by
        have h2 : |(n : ℝ) ^ 3 * (t - pulseCenter n j)| ^ 2 =
            ((n : ℝ) ^ 3 * (t - pulseCenter n j)) ^ 2 := sq_abs _
        calc |(n : ℝ) ^ 3 * (t - pulseCenter n j)| ^ 4
            = (|(n : ℝ) ^ 3 * (t - pulseCenter n j)| ^ 2) ^ 2 := by ring
          _ = (((n : ℝ) ^ 3 * (t - pulseCenter n j)) ^ 2) ^ 2 := by rw [h2]
          _ = ((n : ℝ) ^ 3 * (t - pulseCenter n j)) ^ 4 := by ring
      have hdiv4 : ((n : ℝ) / 2) ^ 4 = (n : ℝ) ^ 4 / 16 := by ring
      linarith
    unfold pulseTerm
    rw [div_le_div_iff₀ (pulse_denom_pos n j t) (pow_pos hn0 2)]
    have : (n : ℝ) ^ 2 * (n : ℝ) ^ 2 = 16 * ((n : ℝ) ^ 4 / 16) := by ring
    nlinarith
  calc ∑ j ∈ Finset.range n, pulseTerm n j t
      ≤ ∑ _j ∈ Finset.range n, (16 / (n : ℝ) ^ 2) := Finset.sum_le_sum hterm
    _ = (n : ℝ) * (16 / (n : ℝ) ^ 2) := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    _ = 16 / (n : ℝ) := by field_simp [hn0.ne']
    _ ≤ 1 / 2 := by
        rw [div_le_div_iff₀ hn0 zero_lt_two]; linarith

lemma pulseSum_ge_on_plateau {n j : ℕ} (hn : 2 ≤ n) (hj : j < n) {t : ℝ}
    (ht1 : pulseCenter n j - 1 / (n : ℝ) ^ 3 ≤ t)
    (ht2 : t ≤ pulseCenter n j + 1 / (n : ℝ) ^ 3) :
    (n : ℝ) ^ 2 / 2 ≤ pulseSum n t := by
  have hn0 : (0 : ℝ) < (n : ℝ) := by positivity
  have hu_le : |(n : ℝ) ^ 3 * (t - pulseCenter n j)| ≤ 1 := by
    rw [abs_mul, abs_of_pos (pow_pos hn0 3)]
    have habs : |t - pulseCenter n j| ≤ 1 / (n : ℝ) ^ 3 := by
      rw [abs_le]; constructor <;> linarith
    have hmul := mul_le_mul_of_nonneg_left habs (pow_nonneg hn0.le 3)
    have hsimp : (n : ℝ) ^ 3 * (1 / (n : ℝ) ^ 3) = 1 := by field_simp [hn0.ne']
    linarith
  have hu4_le : ((n : ℝ) ^ 3 * (t - pulseCenter n j)) ^ 4 ≤ 1 := by
    have hpow : |(n : ℝ) ^ 3 * (t - pulseCenter n j)| ^ 4 ≤ 1 ^ 4 :=
      pow_le_pow_left₀ (abs_nonneg _) hu_le 4
    have habs4 : |(n : ℝ) ^ 3 * (t - pulseCenter n j)| ^ 4 =
        ((n : ℝ) ^ 3 * (t - pulseCenter n j)) ^ 4 := by
      have h2 : |(n : ℝ) ^ 3 * (t - pulseCenter n j)| ^ 2 =
          ((n : ℝ) ^ 3 * (t - pulseCenter n j)) ^ 2 := sq_abs _
      calc |(n : ℝ) ^ 3 * (t - pulseCenter n j)| ^ 4
          = (|(n : ℝ) ^ 3 * (t - pulseCenter n j)| ^ 2) ^ 2 := by ring
        _ = (((n : ℝ) ^ 3 * (t - pulseCenter n j)) ^ 2) ^ 2 := by rw [h2]
        _ = ((n : ℝ) ^ 3 * (t - pulseCenter n j)) ^ 4 := by ring
    linarith
  have hterm_ge : (n : ℝ) ^ 2 / 2 ≤ pulseTerm n j t := by
    unfold pulseTerm
    rw [div_le_div_iff₀ zero_lt_two (pulse_denom_pos n j t)]
    nlinarith [sq_nonneg (n : ℝ)]
  exact hterm_ge.trans (Finset.single_le_sum (fun i _ => pulseTerm_nonneg n i t)
    (Finset.mem_range.mpr hj))

lemma volume_pulseSupport_le (n : ℕ) (hn : 1 ≤ n) :
    volume (pulseSupport n) ≤ ENNReal.ofReal (1 / (n : ℝ)) := by
  have hn0 : (0 : ℝ) < (n : ℝ) := by positivity
  unfold pulseSupport
  calc volume (⋃ j ∈ Finset.range n,
          Set.Icc (pulseCenter n j - 1 / (2 * (n : ℝ) ^ 2))
            (pulseCenter n j + 1 / (2 * (n : ℝ) ^ 2)))
      ≤ ∑ j ∈ Finset.range n,
          volume (Set.Icc (pulseCenter n j - 1 / (2 * (n : ℝ) ^ 2))
            (pulseCenter n j + 1 / (2 * (n : ℝ) ^ 2))) :=
        measure_biUnion_finset_le _ _
    _ = ∑ _j ∈ Finset.range n, ENNReal.ofReal (1 / (n : ℝ) ^ 2) := by
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [Real.volume_Icc]
        congr 1; ring
    _ = (n : ℕ) * ENNReal.ofReal (1 / (n : ℝ) ^ 2) := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    _ = ENNReal.ofReal (1 / (n : ℝ)) := by
        rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity)]
        congr 1
        field_simp [hn0.ne']

/-- Real-analytic deterministic forcing `f_n = m_n' + m_n^3` in `E 1`. -/
noncomputable def forcing (n : ℕ) (t : ℝ) : OMA.S_mo_388562.E 1 :=
  e1CLM (pulseSumDeriv n t + (pulseSum n t) ^ 3)

lemma forcing_contDiffOn (n : ℕ) : ContDiffOn ℝ ⊤ (forcing n) (Set.Icc 0 1) :=
  (e1CLM.contDiff.comp ((pulseSumDeriv_contDiff n).add ((pulseSum_contDiff n).pow 3))).contDiffOn

/-! ### Section 5: Variation-of-constants contraction and occupation time bound -/

lemma cubic_contraction {n : ℕ} (hn : 3 ≤ n) {x w : ℝ → ℝ}
    (hx_cont : ContinuousOn x (Set.Icc 0 1)) (hw_cont : Continuous w) (hw0 : w 0 = 0)
    (heq : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      x t = pulseSum n 0 + (∫ s in (0 : ℝ)..t, -(x s) ^ 3) +
        (∫ s in (0 : ℝ)..t, pulseSumDeriv n s + (pulseSum n s) ^ 3) + w t)
    {δ : ℝ} (hδ : 0 ≤ δ)
    (hmod : ∀ u ∈ Set.Icc (0 : ℝ) 1, ∀ v ∈ Set.Icc (0 : ℝ) 1,
      |u - v| ≤ 1 / (n : ℝ) → |w u - w v| ≤ δ) :
    ∀ t ∈ Set.Icc (0 : ℝ) 1, |x t - pulseSum n t| ≤ 6 * δ := by
  have hn0 : (0 : ℝ) < (n : ℝ) := by positivity
  have hn3 : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  let m := pulseSum n
  have hm_cont : Continuous m := (pulseSum_contDiff n).continuous
  have hmd_cont : Continuous (pulseSumDeriv n) := (pulseSumDeriv_contDiff n).continuous
  let Z : ℝ → ℝ := fun s => x s - m s
  let Zext : ℝ → ℝ := fun s => Z (cl01 s)
  have hZext_cont : Continuous Zext :=
    (hx_cont.sub hm_cont.continuousOn).comp_continuous cl01_continuous cl01_mem_Icc
  let A : ℝ → ℝ := fun s => (Zext s + (3 / 2 : ℝ) * m s) ^ 2 + (3 / 4 : ℝ) * (m s) ^ 2
  have hA_cont : Continuous A := by
    unfold A; fun_prop
  have hA_nonneg : ∀ s, 0 ≤ A s := fun s => by
    dsimp only [A]; positivity
  have hA_ge : ∀ s, (3 / 4 : ℝ) * (m s) ^ 2 ≤ A s := fun s => by
    dsimp only [A]; nlinarith [sq_nonneg (Zext s + (3 / 2 : ℝ) * m s)]
  let U : ℝ → ℝ := fun t => ∫ s in (0 : ℝ)..t, (-A s * Zext s)
  have hU_deriv : ∀ t, HasDerivAt U (-A t * Zext t) t := fun t =>
    intervalIntegral.integral_hasDerivAt_right
      ((hA_cont.neg.mul hZext_cont).intervalIntegrable 0 t)
      ((hA_cont.neg.mul hZext_cont).stronglyMeasurableAtFilter volume (𝓝 t))
      (hA_cont.neg.mul hZext_cont).continuousAt
  have hU_eq : ∀ t ∈ Set.Icc (0 : ℝ) 1, U t = Z t - w t := by
    intro t ht
    have h1 := heq t ht
    have hm_int : ∫ s in (0 : ℝ)..t, pulseSumDeriv n s = m t - m 0 :=
      intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ => pulseSum_hasDerivAt n s)
        (hmd_cont.intervalIntegrable 0 t)
    have hm3_int : IntervalIntegrable (fun s => (m s) ^ 3) volume 0 t :=
      (hm_cont.pow 3).intervalIntegrable 0 t
    have hsplit : ∫ s in (0 : ℝ)..t, (pulseSumDeriv n s + (m s) ^ 3) =
        (m t - m 0) + ∫ s in (0 : ℝ)..t, (m s) ^ 3 := by
      rw [intervalIntegral.integral_add (hmd_cont.intervalIntegrable 0 t) hm3_int, hm_int]
    have hx_int : IntervalIntegrable (fun s => -(x s) ^ 3) volume 0 t := by
      have hc : ContinuousOn (fun s => -(x s) ^ 3) (Set.uIcc 0 t) := by
        rw [Set.uIcc_of_le ht.1]
        exact ((hx_cont.mono (fun s (hs : s ∈ Set.Icc 0 t) => ⟨hs.1, hs.2.trans ht.2⟩)).pow 3).neg
      exact hc.intervalIntegrable
    have hcomb : (∫ s in (0 : ℝ)..t, -(x s) ^ 3) + (∫ s in (0 : ℝ)..t, (m s) ^ 3) = U t := by
      rw [← intervalIntegral.integral_add hx_int hm3_int]
      refine intervalIntegral.integral_congr fun s hs => ?_
      rw [Set.uIcc_of_le ht.1] at hs
      have hs01 : s ∈ Set.Icc (0 : ℝ) 1 := ⟨hs.1, hs.2.trans ht.2⟩
      have hZs : Zext s = x s - m s := by simp [Zext, Z, cl01_eq_self hs01]
      dsimp only [A]
      rw [hZs]
      ring
    dsimp only [Z]
    linarith
  have hZ0 : Z 0 = 0 := by
    have h := hU_eq 0 ⟨le_rfl, zero_le_one⟩
    have hU0 : U 0 = 0 := intervalIntegral.integral_same
    linarith
  -- Cell estimate: on `[j/n, (j+1)/n]`, `|Z t| ≤ E(t)⁻¹ * |Z t_j| + 2 * δ`
  have hcell : ∀ (j : ℕ) (_hj : j < n) (t : ℝ),
      (j : ℝ) / (n : ℝ) ≤ t → t ≤ ((j + 1 : ℕ) : ℝ) / (n : ℝ) →
      |Z t| ≤ Real.exp (-(∫ s in ((j : ℝ) / (n : ℝ))..t, A s)) * |Z ((j : ℝ) / (n : ℝ))| + 2 * δ := by
    intro j hj t ht1 ht2
    let tj : ℝ := (j : ℝ) / (n : ℝ)
    have htj01 : tj ∈ Set.Icc (0 : ℝ) 1 := by
      refine ⟨by positivity, ?_⟩
      rw [div_le_one hn0]
      exact_mod_cast hj.le
    have ht01 : t ∈ Set.Icc (0 : ℝ) 1 := by
      refine ⟨htj01.1.trans ht1, ht2.trans ?_⟩
      rw [div_le_one hn0]
      exact_mod_cast hj
    let E : ℝ → ℝ := fun r => Real.exp (∫ s in tj..r, A s)
    let V : ℝ → ℝ := fun r => U r + w tj
    have hE_deriv : ∀ r, HasDerivAt E (E r * A r) r := fun r => by
      have hI := intervalIntegral.integral_hasDerivAt_right
        (hA_cont.intervalIntegrable tj r) (hA_cont.stronglyMeasurableAtFilter volume (𝓝 r)) hA_cont.continuousAt
      exact hI.exp
    have hEV_deriv : ∀ r, HasDerivAt (fun r => E r * V r) (E r * A r * (V r - Zext r)) r := fun r => by
      have hV : HasDerivAt V (-A r * Zext r) r := (hU_deriv r).add_const (w tj)
      exact ((hE_deriv r).mul hV).congr_deriv (by ring)
    have hEV_cont : Continuous (fun r => E r * A r * (V r - Zext r)) := by
      have hE_cont : Continuous E := Real.continuous_exp.comp
        (intervalIntegral.continuous_primitive (fun a b => hA_cont.intervalIntegrable a b) tj)
      have hU_cont : Continuous U :=
        intervalIntegral.continuous_primitive (fun a b => (hA_cont.neg.mul hZext_cont).intervalIntegrable a b) 0
      have hV_cont : Continuous V := hU_cont.add continuous_const
      fun_prop
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun r _ => hEV_deriv r)
      (hEV_cont.intervalIntegrable tj t)
    have hEtj : E tj = 1 := by simp [E]
    have hVtj : V tj = Z tj := by
      dsimp only [V]; rw [hU_eq tj htj01]; ring
    have hVt : V t = Z t - (w t - w tj) := by
      dsimp only [V]; rw [hU_eq t ht01]; ring
    have hE_int : ∫ r in tj..t, E r * A r = E t - 1 := by
      have hE_cont' : Continuous (fun r => E r * A r) :=
        (Real.continuous_exp.comp
          (intervalIntegral.continuous_primitive (fun a b => hA_cont.intervalIntegrable a b) tj)).mul hA_cont
      have h := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun r _ => hE_deriv r)
        (hE_cont'.intervalIntegrable tj t)
      rw [hEtj] at h
      exact h
    have hbd : |E t * V t - Z tj| ≤ δ * (E t - 1) := by
      have hsub_eq : E t * V t - Z tj = ∫ r in tj..t, E r * A r * (V r - Zext r) := by
        rw [hftc, hEtj, one_mul, hVtj]
      rw [hsub_eq]
      calc |∫ r in tj..t, E r * A r * (V r - Zext r)|
          ≤ ∫ r in tj..t, |E r * A r * (V r - Zext r)| :=
            intervalIntegral.abs_integral_le_integral_abs ht1
        _ ≤ ∫ r in tj..t, δ * (E r * A r) := by
            have hE_cont' : Continuous (fun r => E r * A r) :=
              (Real.continuous_exp.comp
                (intervalIntegral.continuous_primitive (fun a b => hA_cont.intervalIntegrable a b) tj)).mul hA_cont
            refine intervalIntegral.integral_mono_on ht1
              (hEV_cont.abs.intervalIntegrable tj t)
              ((continuous_const.mul hE_cont').intervalIntegrable tj t) fun r hr => ?_
            have hr01 : r ∈ Set.Icc (0 : ℝ) 1 := ⟨htj01.1.trans hr.1, hr.2.trans ht01.2⟩
            have hdiff_r : |V r - Zext r| ≤ δ := by
              have hVr : V r - Zext r = w tj - w r := by
                dsimp only [V, Zext]
                rw [hU_eq r hr01, cl01_eq_self hr01]; ring
              rw [hVr]
              have hdist : |tj - r| ≤ 1 / (n : ℝ) := by
                rw [abs_of_nonpos (by linarith [hr.1])]
                have hlen : ((j + 1 : ℕ) : ℝ) / (n : ℝ) - tj = 1 / (n : ℝ) := by
                  dsimp only [tj]; push_cast; rw [← sub_div]; ring
                linarith [hr.2]
              exact hmod tj htj01 r hr01 hdist
            have hEA_nonneg : 0 ≤ E r * A r := mul_nonneg (Real.exp_pos _).le (hA_nonneg r)
            rw [abs_mul, abs_of_nonneg hEA_nonneg, mul_comm δ]
            exact mul_le_mul_of_nonneg_left hdiff_r hEA_nonneg
        _ = δ * ∫ r in tj..t, E r * A r := intervalIntegral.integral_const_mul δ _
        _ = δ * (E t - 1) := by rw [hE_int]
    have hEt_pos : 0 < E t := Real.exp_pos _
    have hVt_le : |V t| ≤ (E t)⁻¹ * |Z tj| + δ := by
      have htri : E t * |V t| ≤ |Z tj| + δ * (E t - 1) := by
        have h1 : |E t * V t| ≤ |E t * V t - Z tj| + |Z tj| := by
          have := abs_add_le (E t * V t - Z tj) (Z tj)
          simpa using this
        rw [abs_mul, abs_of_pos hEt_pos] at h1
        linarith
      have hmul := mul_le_mul_of_nonneg_left htri (inv_nonneg.mpr hEt_pos.le)
      rw [← mul_assoc, inv_mul_cancel₀ hEt_pos.ne', one_mul] at hmul
      have hsimp : (E t)⁻¹ * (|Z tj| + δ * (E t - 1)) =
          (E t)⁻¹ * |Z tj| + δ - (E t)⁻¹ * δ := by
        field_simp [hEt_pos.ne']; ring
      have hinv_nonneg : 0 ≤ (E t)⁻¹ * δ := by positivity
      linarith
    have hw_diff : |w t - w tj| ≤ δ := by
      have hdist : |t - tj| ≤ 1 / (n : ℝ) := by
        rw [abs_of_nonneg (by linarith)]
        have hlen : ((j + 1 : ℕ) : ℝ) / (n : ℝ) - tj = 1 / (n : ℝ) := by
          dsimp only [tj]; push_cast; rw [← sub_div]; ring
        linarith
      exact hmod t ht01 tj htj01 hdist
    have hZt_le : |Z t| ≤ |V t| + |w t - w tj| := by
      have : Z t = V t + (w t - w tj) := by linarith
      rw [this]
      exact abs_add_le _ _
    have hEinv : (E t)⁻¹ = Real.exp (-(∫ s in tj..t, A s)) := (Real.exp_neg _).symm
    rw [← hEinv]
    linarith
  -- Grid-point induction: `|Z (j/n)| ≤ 4 * δ` for all `j ≤ n`
  have hgrid : ∀ j : ℕ, j ≤ n → |Z ((j : ℝ) / (n : ℝ))| ≤ 4 * δ := by
    intro j
    induction j with
    | zero =>
      intro _
      simp only [Nat.cast_zero, zero_div, hZ0, abs_zero]
      linarith
    | succ j ih =>
      intro hj
      have hjlt : j < n := Nat.lt_of_succ_le hj
      have h1 := hcell j hjlt (((j + 1 : ℕ) : ℝ) / (n : ℝ)) (by
        exact div_le_div_of_nonneg_right (by exact_mod_cast Nat.le_succ j) hn0.le) le_rfl
      -- Lower bound the integral of A over the plateau `[pulseCenter n j - 1/n^3, pulseCenter n j + 1/n^3]`
      let tj := (j : ℝ) / (n : ℝ)
      let p1 := pulseCenter n j - 1 / (n : ℝ) ^ 3
      let p2 := pulseCenter n j + 1 / (n : ℝ) ^ 3
      let tj1 := ((j + 1 : ℕ) : ℝ) / (n : ℝ)
      have hinv_le : 1 / (n : ℝ) ^ 3 ≤ 1 / (2 * (n : ℝ)) := by
        rw [div_le_div_iff₀ (pow_pos hn0 3) (by positivity)]
        have hsq : (9 : ℝ) ≤ (n : ℝ) ^ 2 := by nlinarith
        have hcube : (n : ℝ) ^ 3 = (n : ℝ) ^ 2 * (n : ℝ) := by ring
        nlinarith
      have hcen_sub : pulseCenter n j - tj = 1 / (2 * (n : ℝ)) := by
        dsimp only [pulseCenter, tj]; field_simp [hn0.ne']; ring
      have hcen_add : tj1 - pulseCenter n j = 1 / (2 * (n : ℝ)) := by
        dsimp only [pulseCenter, tj1]; push_cast; field_simp [hn0.ne']; ring
      have hp1_ge : tj ≤ p1 := by dsimp only [p1]; linarith
      have hp1_le_p2 : p1 ≤ p2 := by
        dsimp only [p1, p2]; linarith [show (0 : ℝ) < 1 / (n : ℝ) ^ 3 by positivity]
      have hp2_le : p2 ≤ tj1 := by dsimp only [p2]; linarith
      have hint_ge : (1 : ℝ) ≤ ∫ s in tj..tj1, A s := by
        have hsplit1 := (intervalIntegral.integral_add_adjacent_intervals
          (hA_cont.intervalIntegrable (μ := volume) tj p1)
          (hA_cont.intervalIntegrable (μ := volume) p1 tj1)).symm
        have hsplit2 := (intervalIntegral.integral_add_adjacent_intervals
          (hA_cont.intervalIntegrable (μ := volume) p1 p2)
          (hA_cont.intervalIntegrable (μ := volume) p2 tj1)).symm
        have hnn1 : 0 ≤ ∫ s in tj..p1, A s :=
          intervalIntegral.integral_nonneg hp1_ge (fun s _ => hA_nonneg s)
        have hnn2 : 0 ≤ ∫ s in p2..tj1, A s :=
          intervalIntegral.integral_nonneg hp2_le (fun s _ => hA_nonneg s)
        have hplat : (3 / 8 : ℝ) * (n : ℝ) ≤ ∫ s in p1..p2, A s := by
          calc (3 / 8 : ℝ) * (n : ℝ)
              = (p2 - p1) * ((3 / 16 : ℝ) * (n : ℝ) ^ 4) := by
                dsimp only [p1, p2]; field_simp [hn0.ne']; ring
            _ = ∫ _s in p1..p2, ((3 / 16 : ℝ) * (n : ℝ) ^ 4) := by simp; ring
            _ ≤ ∫ s in p1..p2, A s := by
                refine intervalIntegral.integral_mono_on hp1_le_p2
                  ((continuous_const : Continuous fun _ : ℝ => (3 / 16 : ℝ) * (n : ℝ) ^ 4).intervalIntegrable p1 p2)
                  (hA_cont.intervalIntegrable p1 p2) fun s hs => ?_
                have hms : (n : ℝ) ^ 2 / 2 ≤ m s := pulseSum_ge_on_plateau (by omega) hjlt hs.1 hs.2
                have hge := hA_ge s
                have hsq : ((n : ℝ) ^ 2 / 2) ^ 2 ≤ (m s) ^ 2 :=
                  pow_le_pow_left₀ (by positivity) hms 2
                nlinarith
        linarith
      have hexp_le : Real.exp (-(∫ s in tj..tj1, A s)) ≤ 1 / 2 := by
        have h1' : Real.exp (-(∫ s in tj..tj1, A s)) ≤ Real.exp (-1) :=
          Real.exp_le_exp.mpr (by linarith)
        have he : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.exp_one_gt_d9]
        have h2' : Real.exp (-1) ≤ 1 / 2 := by
          rw [Real.exp_neg, one_div]
          exact inv_anti₀ zero_lt_two he
        exact h1'.trans h2'
      have hih_j := ih hjlt.le
      calc |Z tj1| ≤ Real.exp (-(∫ s in tj..tj1, A s)) * |Z tj| + 2 * δ := h1
        _ ≤ (1 / 2) * (4 * δ) + 2 * δ := by
            have := mul_le_mul hexp_le hih_j (abs_nonneg _) (by norm_num)
            linarith
        _ = 4 * δ := by ring
  -- Conclude for arbitrary `t ∈ [0, 1]`
  intro t ht
  by_cases ht1 : t = 1
  · subst ht1
    have h1 := hgrid n le_rfl
    rw [div_self hn0.ne'] at h1
    linarith
  · have htlt : t < 1 := lt_of_le_of_ne ht.2 ht1
    let j : ℕ := ⌊(n : ℝ) * t⌋₊
    have hnt0 : 0 ≤ (n : ℝ) * t := mul_nonneg hn0.le ht.1
    have hj_lt : j < n := by
      rw [Nat.floor_lt hnt0]
      nlinarith
    have htj1 : (j : ℝ) / (n : ℝ) ≤ t := by
      rw [div_le_iff₀ hn0]
      linarith [Nat.floor_le hnt0]
    have htj2 : t ≤ ((j + 1 : ℕ) : ℝ) / (n : ℝ) := by
      rw [le_div_iff₀ hn0]
      push_cast
      linarith [Nat.lt_floor_add_one ((n : ℝ) * t)]
    have hc := hcell j hj_lt t htj1 htj2
    have hexp_le1 : Real.exp (-(∫ s in ((j : ℝ) / (n : ℝ))..t, A s)) ≤ 1 := by
      rw [Real.exp_le_one_iff]
      have : 0 ≤ ∫ s in ((j : ℝ) / (n : ℝ))..t, A s :=
        intervalIntegral.integral_nonneg htj1 (fun s _ => hA_nonneg s)
      linarith
    have hgj := hgrid j hj_lt.le
    calc |Z t| ≤ Real.exp (-(∫ s in ((j : ℝ) / (n : ℝ))..t, A s)) * |Z ((j : ℝ) / (n : ℝ))| + 2 * δ := hc
      _ ≤ 1 * (4 * δ) + 2 * δ := by
          have := mul_le_mul hexp_le1 hgj (abs_nonneg _) zero_le_one
          linarith
      _ = 6 * δ := by ring

lemma occupation_le_of_small_deviation {n : ℕ} (hn : 32 ≤ n) {x : ℝ → ℝ}
    (hx_cont : ContinuousOn x (Set.Icc 0 1))
    (hdev : ∀ t ∈ Set.Icc (0 : ℝ) 1, |x t - pulseSum n t| ≤ 1 / 2) :
    (∫ t in (0 : ℝ)..1, if (1 : ℝ) < |x t| then (1 : ℝ) else 0) ≤ 1 / (n : ℝ) := by
  rw [intervalIntegral.integral_of_le zero_le_one]
  have hmeas_sup : MeasurableSet (pulseSupport n) :=
    MeasurableSet.biUnion (Finset.countable_toSet _) fun _ _ => measurableSet_Icc
  have hint_ind : IntegrableOn ((pulseSupport n).indicator (fun _ => (1 : ℝ))) (Set.Ioc 0 1) volume := by
    exact (integrableOn_const (hs := measure_Ioc_lt_top.ne)).indicator hmeas_sup
  have hmeas_x : AEMeasurable (fun t => |x t|) (volume.restrict (Set.Ioc 0 1)) := by
    have hcont : ContinuousOn (fun t => |x t|) (Set.Ioc 0 1) :=
      continuous_abs.comp_continuousOn (hx_cont.mono Set.Ioc_subset_Icc_self)
    exact (hcont.aestronglyMeasurable measurableSet_Ioc).aemeasurable
  have hint_lhs : IntegrableOn (fun t => if (1 : ℝ) < |x t| then (1 : ℝ) else 0) (Set.Ioc 0 1) volume := by
    refine Integrable.mono' (integrableOn_const (C := (1 : ℝ)) (hs := measure_Ioc_lt_top.ne)) ?_ ?_
    · have hsm : Measurable (fun t => if (1 : ℝ) < hmeas_x.mk (fun t => |x t|) t then (1 : ℝ) else 0) :=
        Measurable.ite (measurableSet_lt measurable_const hmeas_x.measurable_mk)
          measurable_const measurable_const
      refine hsm.aestronglyMeasurable.congr ?_
      filter_upwards [hmeas_x.ae_eq_mk] with t ht
      simp [ht]
    · filter_upwards with t
      split_ifs <;> simp
  have hle_pt : ∀ t ∈ Set.Ioc (0 : ℝ) 1,
      (if (1 : ℝ) < |x t| then (1 : ℝ) else 0) ≤ (pulseSupport n).indicator (fun _ => (1 : ℝ)) t := by
    intro t ht
    by_cases hmem : t ∈ pulseSupport n
    · rw [Set.indicator_of_mem hmem]
      split_ifs <;> norm_num
    · rw [Set.indicator_of_notMem hmem]
      have hm_le : pulseSum n t ≤ 1 / 2 := pulseSum_le_half_of_notMem hn hmem
      have hm_nn : 0 ≤ pulseSum n t := pulseSum_nonneg n t
      have hxt : |x t| ≤ 1 := by
        have h1 := hdev t ⟨ht.1.le, ht.2⟩
        have htri := abs_add_le (x t - pulseSum n t) (pulseSum n t)
        rw [sub_add_cancel, abs_of_nonneg hm_nn] at htri
        linarith
      rw [if_neg (not_lt.mpr hxt)]
  calc ∫ t in Set.Ioc (0 : ℝ) 1, (if (1 : ℝ) < |x t| then (1 : ℝ) else 0)
      ≤ ∫ t in Set.Ioc (0 : ℝ) 1, (pulseSupport n).indicator (fun _ => (1 : ℝ)) t :=
        setIntegral_mono_on hint_lhs hint_ind measurableSet_Ioc hle_pt
    _ = volume.real (pulseSupport n ∩ Set.Ioc 0 1) := by
        rw [setIntegral_indicator hmeas_sup, setIntegral_const, smul_eq_mul, mul_one,
          Set.inter_comm]
    _ ≤ volume.real (pulseSupport n) := by
        refine ENNReal.toReal_mono (ne_top_of_le_ne_top ENNReal.ofReal_ne_top (volume_pulseSupport_le n (by omega)))
          (measure_mono Set.inter_subset_left)
    _ ≤ 1 / (n : ℝ) := by
        have h := ENNReal.toReal_mono ENNReal.ofReal_ne_top (volume_pulseSupport_le n (by omega))
        rwa [ENNReal.toReal_ofReal (by positivity)] at h

/-- Event that the Brownian modulus of continuity on `[0, 1]` at rational scale `< 2 / (n + 1)`
exceeds `1 / 12`. -/
def BadMod (n : ℕ) : Set LCΩ :=
  ⋃ (p : ℚ) (_ : p ∈ Set.Icc (0 : ℚ) 1) (q : ℚ) (_ : q ∈ Set.Icc (0 : ℚ) 1)
    (_ : |(p : ℝ) - (q : ℝ)| < 2 / ((n : ℝ) + 1)),
    {ω : LCΩ | (1 / 12 : ℝ) < |lcBrownian (p : ℝ).toNNReal ω - lcBrownian (q : ℝ).toNNReal ω|}

lemma badMod_measurable (n : ℕ) : MeasurableSet (BadMod n) := by
  unfold BadMod
  refine MeasurableSet.iUnion fun p => MeasurableSet.iUnion fun _ =>
    MeasurableSet.iUnion fun q => MeasurableSet.iUnion fun _ =>
    MeasurableSet.iUnion fun _ => ?_
  exact measurableSet_lt measurable_const
    (continuous_abs.measurable.comp
      ((lcBrownian_measurable _).sub (lcBrownian_measurable _)))

lemma badMod_antitone : Antitone BadMod := by
  intro n m hnm ω hω
  unfold BadMod at hω ⊢
  simp only [mem_iUnion, mem_ofPred_eq] at hω ⊢
  obtain ⟨p, hp, q, hq, hdist, hgt⟩ := hω
  refine ⟨p, hp, q, hq, lt_of_lt_of_le hdist ?_, hgt⟩
  exact div_le_div_of_nonneg_left zero_le_two (by positivity) (by exact_mod_cast Nat.add_le_add_right hnm 1)

lemma badMod_iInter_empty : (⋂ n : ℕ, BadMod n) = ∅ := by
  ext ω
  simp only [mem_iInter, mem_empty_iff_false, iff_false, not_forall]
  have hcont : ContinuousOn (fun t : ℝ => lcBrownian t.toNNReal ω) (Set.Icc 0 1) :=
    ((lcBrownian_continuous ω).comp continuous_real_toNNReal).continuousOn
  have hunif := isCompact_Icc.uniformContinuousOn_of_continuous hcont
  rw [Metric.uniformContinuousOn_iff] at hunif
  obtain ⟨η, hη, hη_spec⟩ := hunif (1 / 12) (by norm_num)
  obtain ⟨n, hn⟩ := exists_nat_gt (2 / η)
  refine ⟨n, ?_⟩
  unfold BadMod
  simp only [mem_iUnion, mem_ofPred_eq, not_exists]
  intro p hp q hq hdist hgt
  have hpR : (p : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨by exact_mod_cast hp.1, by exact_mod_cast hp.2⟩
  have hqR : (q : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨by exact_mod_cast hq.1, by exact_mod_cast hq.2⟩
  have h2lt : 2 / ((n : ℝ) + 1) < η := by
    rw [div_lt_iff₀ (by positivity)]
    have hmul : 2 < (n : ℝ) * η := (div_lt_iff₀ hη).mp hn
    nlinarith
  have hlt := hη_spec (p : ℝ) hpR (q : ℝ) hqR (by rw [Real.dist_eq]; exact hdist.trans h2lt)
  rw [Real.dist_eq] at hlt
  linarith

lemma badMod_tendsto_zero : Tendsto (fun n : ℕ => (LCP (BadMod n)).toReal) atTop (𝓝 0) := by
  have h := tendsto_measure_iInter_atTop (fun n => (badMod_measurable n).nullMeasurableSet)
    badMod_antitone ⟨0, measure_ne_top LCP _⟩
  rw [badMod_iInter_empty, measure_empty] at h
  have hreal := (ENNReal.continuousAt_toReal (by simp)).tendsto.comp h
  simpa [Function.comp_def] using hreal

lemma mod_le_of_notMem_badMod {n : ℕ} {ω : LCΩ} (hω : ω ∉ BadMod n)
    {u v : ℝ} (hu : u ∈ Set.Icc (0 : ℝ) 1) (hv : v ∈ Set.Icc (0 : ℝ) 1)
    (hdist : |u - v| ≤ 1 / ((n : ℝ) + 1)) :
    |lcBrownian u.toNNReal ω - lcBrownian v.toNNReal ω| ≤ 1 / 12 := by
  have hcont : Continuous (fun t : ℝ => lcBrownian t.toNNReal ω) :=
    (lcBrownian_continuous ω).comp continuous_real_toNNReal
  have happrox : ∀ z ∈ Set.Icc (0 : ℝ) 1,
      ∃ seq : ℕ → ℚ, (∀ k, seq k ∈ Set.Icc (0 : ℚ) 1) ∧
        Tendsto (fun k => (seq k : ℝ)) atTop (𝓝 z) := by
    intro z hz
    have hmem : ∀ k : ℕ, ∃ q : ℚ, q ∈ Set.Icc (0 : ℚ) 1 ∧ |(q : ℝ) - z| < 1 / ((k : ℝ) + 1) := by
      intro k
      have heps : (0 : ℝ) < 1 / ((k : ℝ) + 1) := by positivity
      let a := max (0 : ℝ) (z - 1 / ((k : ℝ) + 1))
      let b := min (1 : ℝ) (z + 1 / ((k : ℝ) + 1))
      have hab : a < b := by
        dsimp only [a, b]
        rw [max_lt_iff, lt_min_iff, lt_min_iff]
        exact ⟨⟨zero_lt_one, by linarith [hz.1]⟩, ⟨by linarith [hz.2], by linarith⟩⟩
      obtain ⟨q, hqa, hqb⟩ := exists_rat_btwn hab
      have hq0 : (0 : ℚ) ≤ q := by
        have : (0 : ℝ) ≤ (q : ℝ) := (le_max_left _ _).trans hqa.le
        exact_mod_cast this
      have hq1 : q ≤ (1 : ℚ) := by
        have : (q : ℝ) ≤ (1 : ℝ) := hqb.le.trans (min_le_left _ _)
        exact_mod_cast this
      refine ⟨q, ⟨hq0, hq1⟩, ?_⟩
      rw [abs_lt]
      constructor
      · have : z - 1 / ((k : ℝ) + 1) < (q : ℝ) := (le_max_right _ _).trans_lt hqa
        linarith
      · have : (q : ℝ) < z + 1 / ((k : ℝ) + 1) := hqb.trans_le (min_le_right _ _)
        linarith
    choose seq hseq_mem hseq_dist using hmem
    refine ⟨seq, hseq_mem, ?_⟩
    have hzero : Tendsto (fun k : ℕ => 1 / ((k : ℝ) + 1)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    have hsqz : Tendsto (fun k : ℕ => (seq k : ℝ) - z) atTop (𝓝 0) :=
      squeeze_zero_norm (fun k => by rw [Real.norm_eq_abs]; exact (hseq_dist k).le) hzero
    have hadd := hsqz.add_const z
    rw [zero_add] at hadd
    exact hadd.congr fun k => by ring
  obtain ⟨pu, hpu_mem, hpu_lim⟩ := happrox u hu
  obtain ⟨pv, hpv_mem, hpv_lim⟩ := happrox v hv
  have hlim : Tendsto (fun k => |lcBrownian (pu k : ℝ).toNNReal ω - lcBrownian (pv k : ℝ).toNNReal ω|)
      atTop (𝓝 |lcBrownian u.toNNReal ω - lcBrownian v.toNNReal ω|) :=
    (((hcont.tendsto u).comp hpu_lim).sub ((hcont.tendsto v).comp hpv_lim)).abs
  have hdiff_lim : Tendsto (fun k => |(pu k : ℝ) - (pv k : ℝ)|) atTop (𝓝 |u - v|) :=
    (hpu_lim.sub hpv_lim).abs
  have hev_dist : ∀ᶠ k in atTop, |(pu k : ℝ) - (pv k : ℝ)| < 2 / ((n : ℝ) + 1) := by
    have hlt : |u - v| < 2 / ((n : ℝ) + 1) := by
      have hpos : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
      have h2 : 2 / ((n : ℝ) + 1) = 2 * (1 / ((n : ℝ) + 1)) := by ring
      linarith
    exact hdiff_lim.eventually (gt_mem_nhds hlt)
  refine le_of_tendsto hlim ?_
  filter_upwards [hev_dist] with k hk
  by_contra hgt
  push Not at hgt
  apply hω
  unfold BadMod
  simp only [mem_iUnion, mem_ofPred_eq]
  exact ⟨pu k, hpu_mem k, pv k, hpv_mem k, hk, hgt⟩

end Mo388562Proof

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_388562.main) := by
  intro hmain
  have h1 := hmain 1 zero_lt_one Mo388562Proof.LCΩ Mo388562Proof.LCP
    Mo388562Proof.lcVecW Mo388562Proof.cubicDrift
    Mo388562Proof.lcVecW_isVectorBrownian Mo388562Proof.cubicDrift_locallyLipschitz
    Mo388562Proof.exists_isSolution_cubic 1 zero_lt_one
  obtain ⟨a, b, ha, hb, hbound⟩ := h1
  have hev1 : ∀ᶠ n : ℕ in Filter.atTop, (Mo388562Proof.LCP (Mo388562Proof.BadMod n)).toReal < a :=
    Mo388562Proof.badMod_tendsto_zero.eventually (gt_mem_nhds ha)
  have hev2 : ∀ᶠ n : ℕ in Filter.atTop, 1 / ((n : ℝ) + 1) < b := by
    have h0 : Filter.Tendsto (fun n : ℕ => 1 / ((n : ℝ) + 1)) Filter.atTop (nhds 0) :=
      tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    exact h0.eventually (gt_mem_nhds hb)
  have hev3 : ∀ᶠ n : ℕ in Filter.atTop, 31 ≤ n := Filter.eventually_ge_atTop 31
  obtain ⟨n, hn1, hn2, hn3⟩ := (hev1.and (hev2.and hev3)).exists
  let m : ℕ := n + 1
  have hm32 : 32 ≤ m := by omega
  let x0 : OMA.S_mo_388562.E 1 := Mo388562Proof.e1CLM (Mo388562Proof.pulseSum m 0)
  obtain ⟨X, hX⟩ := Mo388562Proof.exists_isSolution_cubic x0 (Mo388562Proof.forcing m)
    (Mo388562Proof.forcing_contDiffOn m)
  have hlow := hbound x0 (Mo388562Proof.forcing m) (Mo388562Proof.forcing_contDiffOn m) X hX
  have hsub_ae : ∀ᵐ ω ∂Mo388562Proof.LCP,
      ω ∈ {ω | b ≤ ∫ t in (0 : ℝ)..1, if (1 : ℝ) < ‖X t ω‖ then (1 : ℝ) else 0} →
      ω ∈ Mo388562Proof.BadMod n := by
    filter_upwards [hX.2] with ω ⟨hcont, heq⟩ hmem
    by_contra hnotbad
    have hx_cont : ContinuousOn (fun t => (X t ω) 0) (Set.Icc 0 1) :=
      Mo388562Proof.e1EvalCLM.continuous.comp_continuousOn hcont
    have hx_eq : ∀ t ∈ Set.Icc (0 : ℝ) 1,
        (X t ω) 0 = Mo388562Proof.pulseSum m 0 + (∫ s in (0 : ℝ)..t, -((X s ω) 0) ^ 3) +
          (∫ s in (0 : ℝ)..t, Mo388562Proof.pulseSumDeriv m s + (Mo388562Proof.pulseSum m s) ^ 3) +
          Mo388562Proof.lcBrownian t.toNNReal ω := by
      intro t ht
      have ht_eq := congrArg Mo388562Proof.e1EvalCLM (heq t ht)
      have hdrift_int : ContinuousOn (fun s => Mo388562Proof.cubicDrift (X s ω)) (Set.uIcc 0 t) := by
        rw [Set.uIcc_of_le ht.1]
        have h0 := hx_cont.mono (fun s (hs : s ∈ Set.Icc 0 t) => ⟨hs.1, hs.2.trans ht.2⟩)
        exact Mo388562Proof.e1CLM.continuous.comp_continuousOn ((h0.pow 3).neg)
      have hf_int : ContinuousOn (Mo388562Proof.forcing m) (Set.uIcc 0 t) := by
        rw [Set.uIcc_of_le ht.1]
        exact (Mo388562Proof.forcing_contDiffOn m).continuousOn.mono
          (fun s (hs : s ∈ Set.Icc 0 t) => ⟨hs.1, hs.2.trans ht.2⟩)
      simp only [map_add] at ht_eq
      rw [← ContinuousLinearMap.intervalIntegral_comp_comm Mo388562Proof.e1EvalCLM
            hdrift_int.intervalIntegrable,
          ← ContinuousLinearMap.intervalIntegral_comp_comm Mo388562Proof.e1EvalCLM
            hf_int.intervalIntegrable] at ht_eq
      exact ht_eq
    have hmod : ∀ u ∈ Set.Icc (0 : ℝ) 1, ∀ v ∈ Set.Icc (0 : ℝ) 1,
        |u - v| ≤ 1 / (m : ℝ) →
        |Mo388562Proof.lcBrownian u.toNNReal ω - Mo388562Proof.lcBrownian v.toNNReal ω| ≤ 1 / 12 := by
      intro u hu v hv hdist
      have hdist' : |u - v| ≤ 1 / ((n : ℝ) + 1) := by
        simpa [m, Nat.cast_add, Nat.cast_one] using hdist
      exact Mo388562Proof.mod_le_of_notMem_badMod hnotbad hu hv hdist'
    have hdev : ∀ t ∈ Set.Icc (0 : ℝ) 1, |(X t ω) 0 - Mo388562Proof.pulseSum m t| ≤ 1 / 2 := by
      intro t ht
      have h := Mo388562Proof.cubic_contraction (by omega : 3 ≤ m) hx_cont
        ((Mo388562Proof.lcBrownian_continuous ω).comp continuous_real_toNNReal)
        (by simp [Mo388562Proof.lcBrownian_zero]) hx_eq (by norm_num) hmod t ht
      linarith
    have hocc := Mo388562Proof.occupation_le_of_small_deviation hm32 hx_cont hdev
    have hnorm_eq : (∫ t in (0 : ℝ)..1, if (1 : ℝ) < ‖X t ω‖ then (1 : ℝ) else 0) =
        ∫ t in (0 : ℝ)..1, if (1 : ℝ) < |(X t ω) 0| then (1 : ℝ) else 0 := by
      refine intervalIntegral.integral_congr fun t _ => ?_
      rw [Mo388562Proof.norm_e1]
    have hm_lt : 1 / (m : ℝ) < b := by
      simpa [m, Nat.cast_add, Nat.cast_one] using hn2
    have hmem' : b ≤ ∫ t in (0 : ℝ)..1, if (1 : ℝ) < ‖X t ω‖ then (1 : ℝ) else 0 := hmem
    linarith
  have hmeas_le : Mo388562Proof.LCP {ω | b ≤ ∫ t in (0 : ℝ)..1, if (1 : ℝ) < ‖X t ω‖ then (1 : ℝ) else 0} ≤
      Mo388562Proof.LCP (Mo388562Proof.BadMod n) :=
    MeasureTheory.measure_mono_ae hsub_ae
  have hreal_le : (Mo388562Proof.LCP {ω | b ≤ ∫ t in (0 : ℝ)..1, if (1 : ℝ) < ‖X t ω‖ then (1 : ℝ) else 0}).toReal ≤
      (Mo388562Proof.LCP (Mo388562Proof.BadMod n)).toReal :=
    ENNReal.toReal_mono (MeasureTheory.measure_ne_top _ _) hmeas_le
  linarith
