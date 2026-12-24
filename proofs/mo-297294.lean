import OMAStatements.S_mo_297294

/-!
# Disproof of mo-297294: Does Novikov condition imply BMO martingale?

Credit: @Andyi955

We construct a continuous uniformly integrable `L^2`-martingale `(X_t)` with `X_0 = 0` on a
complete probability space `(Ω, F, P)` (with trivial `F_0`) satisfying the global Novikov
condition `E[exp((1/2) * ⟨X⟩_∞)] < ∞` that is not a BMO martingale.

Specifically, we first construct a continuous Brownian motion `(W_t)_{t ∈ [0, 1]}` (stopped at
`t = 1`) via Paul Levy's Haar-Schauder series on an i.i.d. standard Gaussian sequence space
`(Ω₁, P₁)`. Taking two independent copies `(W^(1), W^(2))` on `Ω₀ = Ω₁ × Ω₁` with product measure
`P₀ = P₁ × P₁`, we define
  `X_t(ω₁, ω₂) = W_{t ∧ 1}(ω₁) + √|W_1(ω₁)| * W_{(t - 1)₊ ∧ 1}(ω₂)`,
  `Q_t(ω₁, ω₂) = (t ∧ 1) + |W_1(ω₁)| * ((t - 1)₊ ∧ 1)`,
and pass to the measure completion `(NullMeasurableSpace Ω₀ P₀, P₀.completion)`.
Then `⟨X⟩_∞ = 1 + |W_1(ω₁)|` satisfies `E[exp((1/2) * ⟨X⟩_∞)] < ∞` since `W_1 ~ N(0, 1)`,
whereas at the deterministic stopping time `τ ≡ 1`,
`E[|X_∞ - X_1| | F_1] = √|W_1(ω₁)| * E[|W_1|]` is essentially unbounded.
-/

namespace MO297294Disproof

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal

/-! ### Section 1: Schauder functions and the dyadic covariance identity -/

noncomputable def S0 (t : ℝ) : ℝ := min (max t 0) 1

noncomputable def dyadicLen (N j : ℕ) (t : ℝ) : ℝ :=
  min t (((j : ℝ) + 1) / (2 : ℝ) ^ N) - min t ((j : ℝ) / (2 : ℝ) ^ N)

noncomputable def schauder (n k : ℕ) (t : ℝ) : ℝ :=
  Real.sqrt ((2 : ℝ) ^ n) * (dyadicLen (n + 1) (2 * k) t - dyadicLen (n + 1) (2 * k + 1) t)

noncomputable def dyadicCov (N : ℕ) (s t : ℝ) : ℝ :=
  (2 : ℝ) ^ N * ∑ j ∈ Finset.range (2 ^ N), dyadicLen N j s * dyadicLen N j t

lemma S0_zero : S0 0 = 0 := by simp [S0]

lemma S0_of_nonneg {t : ℝ} (ht : 0 ≤ t) : S0 t = min t 1 := by
  simp [S0, max_eq_left ht]

lemma S0_of_one_le {t : ℝ} (ht : 1 ≤ t) : S0 t = 1 := by
  rw [S0_of_nonneg (by linarith), min_eq_right ht]

lemma continuous_S0 : Continuous S0 := by
  unfold S0; fun_prop

lemma continuous_dyadicLen (N j : ℕ) : Continuous (dyadicLen N j) := by
  unfold dyadicLen; fun_prop

lemma continuous_schauder (n k : ℕ) : Continuous (schauder n k) := by
  unfold schauder
  exact continuous_const.mul ((continuous_dyadicLen _ _).sub (continuous_dyadicLen _ _))

lemma dyadicLen_nonneg (N j : ℕ) (t : ℝ) : 0 ≤ dyadicLen N j t := by
  unfold dyadicLen
  have hle : (j : ℝ) / (2 : ℝ) ^ N ≤ ((j : ℝ) + 1) / (2 : ℝ) ^ N := by
    apply div_le_div_of_nonneg_right (by linarith) (by positivity)
  linarith [min_le_min_left t hle]

lemma dyadicLen_le (N j : ℕ) (t : ℝ) : dyadicLen N j t ≤ 1 / (2 : ℝ) ^ N := by
  unfold dyadicLen
  have h1 : min t (((j : ℝ) + 1) / (2 : ℝ) ^ N) - min t ((j : ℝ) / (2 : ℝ) ^ N) ≤
      (((j : ℝ) + 1) / (2 : ℝ) ^ N) - ((j : ℝ) / (2 : ℝ) ^ N) := by
    by_cases h : t ≤ (j : ℝ) / (2 : ℝ) ^ N
    · have h' : t ≤ ((j : ℝ) + 1) / (2 : ℝ) ^ N := by
        have : (j : ℝ) / (2 : ℝ) ^ N ≤ ((j : ℝ) + 1) / (2 : ℝ) ^ N :=
          div_le_div_of_nonneg_right (by linarith) (by positivity)
        linarith
      rw [min_eq_left h, min_eq_left h']
      have : 0 ≤ (((j : ℝ) + 1) / (2 : ℝ) ^ N) - ((j : ℝ) / (2 : ℝ) ^ N) := by
        have : (j : ℝ) / (2 : ℝ) ^ N ≤ ((j : ℝ) + 1) / (2 : ℝ) ^ N :=
          div_le_div_of_nonneg_right (by linarith) (by positivity)
        linarith
      linarith
    · push Not at h
      rw [min_eq_right h.le]
      linarith [min_le_right t (((j : ℝ) + 1) / (2 : ℝ) ^ N)]
  have h2 : (((j : ℝ) + 1) / (2 : ℝ) ^ N) - ((j : ℝ) / (2 : ℝ) ^ N) = 1 / (2 : ℝ) ^ N := by
    ring
  linarith

lemma dyadicLen_eq_zero_of_le {N j : ℕ} {t : ℝ} (ht : t ≤ (j : ℝ) / (2 : ℝ) ^ N) :
    dyadicLen N j t = 0 := by
  unfold dyadicLen
  have ht' : t ≤ ((j : ℝ) + 1) / (2 : ℝ) ^ N := by
    have : (j : ℝ) / (2 : ℝ) ^ N ≤ ((j : ℝ) + 1) / (2 : ℝ) ^ N :=
      div_le_div_of_nonneg_right (by linarith) (by positivity)
    linarith
  rw [min_eq_left ht, min_eq_left ht', sub_self]

lemma dyadicLen_eq_inv_of_ge {N j : ℕ} {t : ℝ} (ht : ((j : ℝ) + 1) / (2 : ℝ) ^ N ≤ t) :
    dyadicLen N j t = 1 / (2 : ℝ) ^ N := by
  unfold dyadicLen
  have ht' : (j : ℝ) / (2 : ℝ) ^ N ≤ t := by
    have : (j : ℝ) / (2 : ℝ) ^ N ≤ ((j : ℝ) + 1) / (2 : ℝ) ^ N :=
      div_le_div_of_nonneg_right (by linarith) (by positivity)
    linarith
  rw [min_eq_right ht, min_eq_right ht']
  ring

lemma dyadicLen_min_one {N j : ℕ} (hj : j < 2 ^ N) (t : ℝ) :
    dyadicLen N j (min t 1) = dyadicLen N j t := by
  unfold dyadicLen
  have h1 : ((j : ℝ) + 1) / (2 : ℝ) ^ N ≤ 1 := by
    rw [div_le_one (by positivity)]
    exact_mod_cast Nat.succ_le_of_lt hj
  have h0 : (j : ℝ) / (2 : ℝ) ^ N ≤ 1 := by
    have : (j : ℝ) / (2 : ℝ) ^ N ≤ ((j : ℝ) + 1) / (2 : ℝ) ^ N :=
      div_le_div_of_nonneg_right (by linarith) (by positivity)
    linarith
  rw [min_assoc, min_eq_right h1, min_assoc, min_eq_right h0]

lemma dyadicLen_children (N j : ℕ) (t : ℝ) :
    dyadicLen (N + 1) (2 * j) t + dyadicLen (N + 1) (2 * j + 1) t = dyadicLen N j t := by
  unfold dyadicLen
  have h1 : ((2 * j : ℕ) : ℝ) / (2 : ℝ) ^ (N + 1) = (j : ℝ) / (2 : ℝ) ^ N := by
    push_cast; rw [pow_succ]; ring
  have h2 : (((2 * j + 1 : ℕ) : ℝ) + 1) / (2 : ℝ) ^ (N + 1) = ((j : ℝ) + 1) / (2 : ℝ) ^ N := by
    push_cast; rw [pow_succ]; ring
  have h3 : (((2 * j : ℕ) : ℝ) + 1) / (2 : ℝ) ^ (N + 1) =
      ((2 * j + 1 : ℕ) : ℝ) / (2 : ℝ) ^ (N + 1) := by
    push_cast; ring
  rw [h1, h2, h3]
  ring

lemma schauder_eq_zero_of_le {n k : ℕ} {t : ℝ} (ht : t ≤ (k : ℝ) / (2 : ℝ) ^ n) :
    schauder n k t = 0 := by
  unfold schauder
  have h1 : t ≤ ((2 * k : ℕ) : ℝ) / (2 : ℝ) ^ (n + 1) := by
    have : ((2 * k : ℕ) : ℝ) / (2 : ℝ) ^ (n + 1) = (k : ℝ) / (2 : ℝ) ^ n := by
      push_cast; rw [pow_succ]; ring
    linarith
  have h2 : t ≤ ((2 * k + 1 : ℕ) : ℝ) / (2 : ℝ) ^ (n + 1) := by
    have : ((2 * k : ℕ) : ℝ) / (2 : ℝ) ^ (n + 1) ≤ ((2 * k + 1 : ℕ) : ℝ) / (2 : ℝ) ^ (n + 1) :=
      div_le_div_of_nonneg_right (by push_cast; linarith) (by positivity)
    linarith
  rw [dyadicLen_eq_zero_of_le h1, dyadicLen_eq_zero_of_le h2, sub_self, mul_zero]

lemma schauder_eq_zero_of_ge {n k : ℕ} {t : ℝ} (ht : ((k : ℝ) + 1) / (2 : ℝ) ^ n ≤ t) :
    schauder n k t = 0 := by
  unfold schauder
  have h2 : (((2 * k + 1 : ℕ) : ℝ) + 1) / (2 : ℝ) ^ (n + 1) ≤ t := by
    have : (((2 * k + 1 : ℕ) : ℝ) + 1) / (2 : ℝ) ^ (n + 1) = ((k : ℝ) + 1) / (2 : ℝ) ^ n := by
      push_cast; rw [pow_succ]; ring
    linarith
  have h1 : (((2 * k : ℕ) : ℝ) + 1) / (2 : ℝ) ^ (n + 1) ≤ t := by
    have : (((2 * k : ℕ) : ℝ) + 1) / (2 : ℝ) ^ (n + 1) ≤
        (((2 * k + 1 : ℕ) : ℝ) + 1) / (2 : ℝ) ^ (n + 1) :=
      div_le_div_of_nonneg_right (by push_cast; linarith) (by positivity)
    linarith
  rw [dyadicLen_eq_inv_of_ge h1, dyadicLen_eq_inv_of_ge h2, sub_self, mul_zero]

lemma schauder_zero (n k : ℕ) : schauder n k 0 = 0 :=
  schauder_eq_zero_of_le (by positivity)

lemma schauder_of_one_le {n k : ℕ} (hk : k < 2 ^ n) {t : ℝ} (ht : 1 ≤ t) :
    schauder n k t = 0 := by
  apply schauder_eq_zero_of_ge
  have h1 : ((k : ℝ) + 1) / (2 : ℝ) ^ n ≤ 1 := by
    rw [div_le_one (by positivity)]
    exact_mod_cast Nat.succ_le_of_lt hk
  linarith

lemma abs_schauder_le (n k : ℕ) (t : ℝ) :
    |schauder n k t| ≤ 1 / (2 * Real.sqrt ((2 : ℝ) ^ n)) := by
  unfold schauder
  rw [abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
  have h0a := dyadicLen_nonneg (n + 1) (2 * k) t
  have h0b := dyadicLen_nonneg (n + 1) (2 * k + 1) t
  have h1a := dyadicLen_le (n + 1) (2 * k) t
  have h1b := dyadicLen_le (n + 1) (2 * k + 1) t
  have hdiff : |dyadicLen (n + 1) (2 * k) t - dyadicLen (n + 1) (2 * k + 1) t| ≤
      1 / (2 : ℝ) ^ (n + 1) := by
    rw [abs_le]
    constructor <;> linarith
  have hsq : Real.sqrt ((2 : ℝ) ^ n) * (1 / (2 : ℝ) ^ (n + 1)) =
      1 / (2 * Real.sqrt ((2 : ℝ) ^ n)) := by
    have hpos : (0 : ℝ) < Real.sqrt ((2 : ℝ) ^ n) := Real.sqrt_pos.mpr (by positivity)
    have hsq2 : Real.sqrt ((2 : ℝ) ^ n) * Real.sqrt ((2 : ℝ) ^ n) = (2 : ℝ) ^ n :=
      Real.mul_self_sqrt (by positivity)
    rw [pow_succ]
    field_simp
    linarith
  calc Real.sqrt ((2 : ℝ) ^ n) * |dyadicLen (n + 1) (2 * k) t - dyadicLen (n + 1) (2 * k + 1) t|
      ≤ Real.sqrt ((2 : ℝ) ^ n) * (1 / (2 : ℝ) ^ (n + 1)) :=
        mul_le_mul_of_nonneg_left hdiff (Real.sqrt_nonneg _)
    _ = 1 / (2 * Real.sqrt ((2 : ℝ) ^ n)) := hsq

lemma schauder_disjoint {n k₁ k₂ : ℕ} {t : ℝ} (hne : k₁ ≠ k₂)
    (h1 : schauder n k₁ t ≠ 0) : schauder n k₂ t = 0 := by
  have ht1 : (k₁ : ℝ) / (2 : ℝ) ^ n < t := by
    by_contra h; push Not at h; exact h1 (schauder_eq_zero_of_le h)
  have ht2 : t < ((k₁ : ℝ) + 1) / (2 : ℝ) ^ n := by
    by_contra h; push Not at h; exact h1 (schauder_eq_zero_of_ge h)
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · apply schauder_eq_zero_of_le
    have hle : ((k₁ : ℝ) + 1) / (2 : ℝ) ^ n ≤ (k₂ : ℝ) / (2 : ℝ) ^ n := by
      apply div_le_div_of_nonneg_right _ (by positivity)
      exact_mod_cast Nat.succ_le_of_lt hlt
    linarith
  · apply schauder_eq_zero_of_ge
    have hle : ((k₂ : ℝ) + 1) / (2 : ℝ) ^ n ≤ (k₁ : ℝ) / (2 : ℝ) ^ n := by
      apply div_le_div_of_nonneg_right _ (by positivity)
      exact_mod_cast Nat.succ_le_of_lt hgt
    linarith

lemma abs_sum_schauder_le {n : ℕ} {z : Fin (2 ^ n) → ℝ} {B : ℝ} (hB : 0 ≤ B)
    (hz : ∀ k, |z k| ≤ B) (t : ℝ) :
    |∑ k : Fin (2 ^ n), z k * schauder n k.1 t| ≤ B / (2 * Real.sqrt ((2 : ℝ) ^ n)) := by
  by_cases h : ∃ k₀ : Fin (2 ^ n), schauder n k₀.1 t ≠ 0
  · rcases h with ⟨k₀, hk₀⟩
    have hsum : ∑ k : Fin (2 ^ n), z k * schauder n k.1 t = z k₀ * schauder n k₀.1 t := by
      refine Finset.sum_eq_single k₀ ?_ (by simp)
      intro k _ hk
      have hne : k₀.1 ≠ k.1 := fun heq => hk (Fin.ext heq.symm)
      rw [schauder_disjoint hne hk₀, mul_zero]
    rw [hsum, abs_mul]
    calc |z k₀| * |schauder n k₀.1 t|
        ≤ B * (1 / (2 * Real.sqrt ((2 : ℝ) ^ n))) :=
          mul_le_mul (hz k₀) (abs_schauder_le n k₀.1 t) (abs_nonneg _) hB
      _ = B / (2 * Real.sqrt ((2 : ℝ) ^ n)) := by ring
  · push Not at h
    have hsum : ∑ k : Fin (2 ^ n), z k * schauder n k.1 t = 0 :=
      Finset.sum_eq_zero fun k _ => by rw [h k, mul_zero]
    rw [hsum, abs_zero]
    positivity

lemma sum_range_two_mul (f : ℕ → ℝ) (m : ℕ) :
    ∑ j ∈ Finset.range (2 * m), f j = ∑ k ∈ Finset.range m, (f (2 * k) + f (2 * k + 1)) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Nat.mul_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, ih]
    ring

lemma dyadicCov_zero {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) :
    dyadicCov 0 s t = S0 s * S0 t := by
  unfold dyadicCov dyadicLen
  simp [S0_of_nonneg hs, S0_of_nonneg ht, min_eq_right hs, min_eq_right ht]

lemma dyadicCov_succ (N : ℕ) (s t : ℝ) :
    dyadicCov (N + 1) s t - dyadicCov N s t =
      ∑ k ∈ Finset.range (2 ^ N), schauder N k s * schauder N k t := by
  unfold dyadicCov
  have hsplit : ∑ j ∈ Finset.range (2 ^ (N + 1)), dyadicLen (N + 1) j s * dyadicLen (N + 1) j t =
      ∑ k ∈ Finset.range (2 ^ N),
        (dyadicLen (N + 1) (2 * k) s * dyadicLen (N + 1) (2 * k) t +
         dyadicLen (N + 1) (2 * k + 1) s * dyadicLen (N + 1) (2 * k + 1) t) := by
    rw [pow_succ', sum_range_two_mul]
  rw [hsplit, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [← dyadicLen_children N k s, ← dyadicLen_children N k t]
  unfold schauder
  have hsq : Real.sqrt ((2 : ℝ) ^ N) * Real.sqrt ((2 : ℝ) ^ N) = (2 : ℝ) ^ N :=
    Real.mul_self_sqrt (by positivity)
  set x := dyadicLen (N + 1) (2 * k) s
  set y := dyadicLen (N + 1) (2 * k + 1) s
  set u := dyadicLen (N + 1) (2 * k) t
  set v := dyadicLen (N + 1) (2 * k + 1) t
  calc (2 : ℝ) ^ (N + 1) * (x * u + y * v) - (2 : ℝ) ^ N * ((x + y) * (u + v))
      = (2 : ℝ) ^ N * ((x - y) * (u - v)) := by rw [pow_succ]; ring
    _ = (Real.sqrt ((2 : ℝ) ^ N) * Real.sqrt ((2 : ℝ) ^ N)) * ((x - y) * (u - v)) := by rw [hsq]
    _ = (Real.sqrt ((2 : ℝ) ^ N) * (x - y)) * (Real.sqrt ((2 : ℝ) ^ N) * (u - v)) := by ring

lemma dyadicCov_eq_sum (N : ℕ) {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) :
    dyadicCov N s t =
      S0 s * S0 t + ∑ n ∈ Finset.range N, ∑ k : Fin (2 ^ n), schauder n k.1 s * schauder n k.1 t := by
  induction N with
  | zero => simp [dyadicCov_zero hs ht]
  | succ N ih =>
    rw [Finset.sum_range_succ, ← add_assoc, ← ih]
    have h := dyadicCov_succ N s t
    rw [← Fin.sum_univ_eq_sum_range (fun k => schauder N k s * schauder N k t)] at h
    linarith

lemma sum_dyadicLen (N : ℕ) {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1) :
    ∑ j ∈ Finset.range (2 ^ N), dyadicLen N j s = s := by
  unfold dyadicLen
  have h := Finset.sum_range_sub (fun j : ℕ => min s ((j : ℝ) / (2 : ℝ) ^ N)) (2 ^ N)
  simp only [Nat.cast_add, Nat.cast_one, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_zero,
    zero_div] at h
  have hdiv : (2 : ℝ) ^ N / (2 : ℝ) ^ N = 1 := div_self (by positivity)
  rw [hdiv, min_eq_left hs1, min_eq_right hs0, sub_zero] at h
  exact h

lemma abs_dyadicCov_sub_min_le (N : ℕ) {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) :
    |dyadicCov N s t - min (min s 1) (min t 1)| ≤ 1 / (2 : ℝ) ^ N := by
  have hred : dyadicCov N s t = dyadicCov N (min s 1) (min t 1) := by
    unfold dyadicCov
    congr 1
    refine Finset.sum_congr rfl fun j hj => ?_
    rw [dyadicLen_min_one (Finset.mem_range.mp hj) s,
        dyadicLen_min_one (Finset.mem_range.mp hj) t]
  rw [hred]
  set s' := min s 1
  set t' := min t 1
  have hs0 : 0 ≤ s' := le_min hs zero_le_one
  have hs1 : s' ≤ 1 := min_le_right s 1
  have ht0 : 0 ≤ t' := le_min ht zero_le_one
  have ht1 : t' ≤ 1 := min_le_right t 1
  suffices hmain : ∀ a b : ℝ, 0 ≤ a → a ≤ b → b ≤ 1 →
      |dyadicCov N a b - a| ≤ 1 / (2 : ℝ) ^ N by
    rcases le_total s' t' with hle | hle
    · rw [min_eq_left hle]; exact hmain s' t' hs0 hle ht1
    · rw [min_eq_right hle]
      have hcomm : dyadicCov N s' t' = dyadicCov N t' s' := by
        unfold dyadicCov; congr 1; refine Finset.sum_congr rfl fun j _ => mul_comm _ _
      rw [hcomm]
      exact hmain t' s' ht0 hle hs1
  intro a b ha0 hab hb1
  have ha1 : a ≤ 1 := le_trans hab hb1
  have hsum_a : ∑ j ∈ Finset.range (2 ^ N), dyadicLen N j a = a := sum_dyadicLen N ha0 ha1
  have hdiff : dyadicCov N a b - a =
      ∑ j ∈ Finset.range (2 ^ N),
        ((2 : ℝ) ^ N * dyadicLen N j a * dyadicLen N j b - dyadicLen N j a) := by
    calc dyadicCov N a b - a
        = (2 : ℝ) ^ N * ∑ j ∈ Finset.range (2 ^ N), dyadicLen N j a * dyadicLen N j b -
            ∑ j ∈ Finset.range (2 ^ N), dyadicLen N j a := by rw [dyadicCov, hsum_a]
      _ = ∑ j ∈ Finset.range (2 ^ N),
            ((2 : ℝ) ^ N * dyadicLen N j a * dyadicLen N j b - dyadicLen N j a) := by
          rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun j _ => by ring
  rw [hdiff]
  by_cases hmid : ∃ j₀ ∈ Finset.range (2 ^ N),
      (j₀ : ℝ) / (2 : ℝ) ^ N < a ∧ a < ((j₀ : ℝ) + 1) / (2 : ℝ) ^ N
  · rcases hmid with ⟨j₀, hj₀, hlt1, hlt2⟩
    have hsingle :
        ∑ j ∈ Finset.range (2 ^ N),
          ((2 : ℝ) ^ N * dyadicLen N j a * dyadicLen N j b - dyadicLen N j a) =
        (2 : ℝ) ^ N * dyadicLen N j₀ a * dyadicLen N j₀ b - dyadicLen N j₀ a := by
      refine Finset.sum_eq_single j₀ ?_ (fun h => absurd hj₀ h)
      intro j _ hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have hle_a : ((j : ℝ) + 1) / (2 : ℝ) ^ N ≤ a := by
          have : ((j : ℝ) + 1) / (2 : ℝ) ^ N ≤ (j₀ : ℝ) / (2 : ℝ) ^ N := by
            apply div_le_div_of_nonneg_right _ (by positivity)
            exact_mod_cast Nat.succ_le_of_lt hlt
          linarith
        have hle_b : ((j : ℝ) + 1) / (2 : ℝ) ^ N ≤ b := le_trans hle_a hab
        rw [dyadicLen_eq_inv_of_ge hle_a, dyadicLen_eq_inv_of_ge hle_b]
        field_simp
        ring
      · have hge_a : a ≤ (j : ℝ) / (2 : ℝ) ^ N := by
          have : ((j₀ : ℝ) + 1) / (2 : ℝ) ^ N ≤ (j : ℝ) / (2 : ℝ) ^ N := by
            apply div_le_div_of_nonneg_right _ (by positivity)
            exact_mod_cast Nat.succ_le_of_lt hgt
          linarith
        rw [dyadicLen_eq_zero_of_le hge_a]
        ring
    rw [hsingle]
    have h0a := dyadicLen_nonneg N j₀ a
    have h1a := dyadicLen_le N j₀ a
    have h0b := dyadicLen_nonneg N j₀ b
    have h1b := dyadicLen_le N j₀ b
    have hprod_nn : 0 ≤ (2 : ℝ) ^ N * dyadicLen N j₀ a * dyadicLen N j₀ b := by positivity
    have hprod_le : (2 : ℝ) ^ N * dyadicLen N j₀ a * dyadicLen N j₀ b ≤ 1 / (2 : ℝ) ^ N := by
      calc (2 : ℝ) ^ N * dyadicLen N j₀ a * dyadicLen N j₀ b
          ≤ (2 : ℝ) ^ N * (1 / (2 : ℝ) ^ N) * (1 / (2 : ℝ) ^ N) := by
            gcongr
        _ = 1 / (2 : ℝ) ^ N := by field_simp
    rw [abs_le]
    constructor <;> linarith
  · push Not at hmid
    have hzero : ∑ j ∈ Finset.range (2 ^ N),
        ((2 : ℝ) ^ N * dyadicLen N j a * dyadicLen N j b - dyadicLen N j a) = 0 := by
      refine Finset.sum_eq_zero fun j hj => ?_
      by_cases hlt : (j : ℝ) / (2 : ℝ) ^ N < a
      · have hle_a : ((j : ℝ) + 1) / (2 : ℝ) ^ N ≤ a := hmid j hj hlt
        have hle_b : ((j : ℝ) + 1) / (2 : ℝ) ^ N ≤ b := le_trans hle_a hab
        rw [dyadicLen_eq_inv_of_ge hle_a, dyadicLen_eq_inv_of_ge hle_b]
        field_simp
        ring
      · push Not at hlt
        rw [dyadicLen_eq_zero_of_le hlt]
        ring
    rw [hzero, abs_zero]
    positivity

lemma tendsto_dyadicCov {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) :
    Tendsto (fun N => dyadicCov N s t) atTop (𝓝 (min (min s 1) (min t 1))) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨N₀, hN₀⟩ := exists_pow_lt_of_lt_one hε (show (1 / 2 : ℝ) < 1 by norm_num)
  refine ⟨N₀, fun N hN => ?_⟩
  rw [Real.dist_eq]
  calc |dyadicCov N s t - min (min s 1) (min t 1)|
      ≤ 1 / (2 : ℝ) ^ N := abs_dyadicCov_sub_min_le N hs ht
    _ = (1 / 2 : ℝ) ^ N := by rw [one_div_pow]
    _ ≤ (1 / 2 : ℝ) ^ N₀ := pow_le_pow_of_le_one (by norm_num) (by norm_num) hN
    _ < ε := hN₀

/-! ### Section 2: Paul Levy's Brownian motion on `[0, 1]` -/

abbrev Idx : Type := Option ((n : ℕ) × Fin (2 ^ n))

abbrev Ω₁ : Type := Idx → ℝ

noncomputable def P₁ : Measure Ω₁ :=
  Measure.infinitePi (fun _ : Idx => gaussianReal 0 1)

instance : IsProbabilityMeasure P₁ := by
  unfold P₁; infer_instance

lemma gaussianReal_abs_gt_le (r : ℝ) :
    gaussianReal 0 1 {x : ℝ | r < |x|} ≤ ENNReal.ofReal (2 * Real.exp (1 / 2) * Real.exp (-r)) := by
  have hsub : {x : ℝ | r < |x|} ⊆ {x : ℝ | ENNReal.ofReal (Real.exp r) ≤
      ENNReal.ofReal (Real.exp x + Real.exp (-x))} := by
    intro x hx
    change r < |x| at hx
    change ENNReal.ofReal (Real.exp r) ≤ ENNReal.ofReal (Real.exp x + Real.exp (-x))
    apply ENNReal.ofReal_le_ofReal
    have h1 : Real.exp r ≤ Real.exp |x| := Real.exp_le_exp.mpr hx.le
    have h2 : Real.exp |x| ≤ Real.exp x + Real.exp (-x) := by
      rcases le_total 0 x with h0 | h0
      · rw [abs_of_nonneg h0]; linarith [Real.exp_pos (-x)]
      · rw [abs_of_nonpos h0]; linarith [Real.exp_pos x]
    linarith
  have hmul : ENNReal.ofReal (Real.exp r) * gaussianReal 0 1 {x : ℝ | r < |x|} ≤
      ∫⁻ x, ENNReal.ofReal (Real.exp x + Real.exp (-x)) ∂gaussianReal 0 1 := by
    calc ENNReal.ofReal (Real.exp r) * gaussianReal 0 1 {x : ℝ | r < |x|}
        ≤ ENNReal.ofReal (Real.exp r) * gaussianReal 0 1 {x : ℝ | ENNReal.ofReal (Real.exp r) ≤
            ENNReal.ofReal (Real.exp x + Real.exp (-x))} := by
          gcongr
      _ ≤ ∫⁻ x, ENNReal.ofReal (Real.exp x + Real.exp (-x)) ∂gaussianReal 0 1 :=
          mul_meas_ge_le_lintegral₀ (by fun_prop) _
  have hint1 : Integrable (fun x : ℝ => Real.exp (1 * x)) (gaussianReal 0 1) :=
    integrable_exp_mul_gaussianReal 1
  have hint2 : Integrable (fun x : ℝ => Real.exp ((-1 : ℝ) * x)) (gaussianReal 0 1) :=
    integrable_exp_mul_gaussianReal (-1)
  have hint : Integrable (fun x : ℝ => Real.exp x + Real.exp (-x)) (gaussianReal 0 1) := by
    have hadd : Integrable (fun x : ℝ => Real.exp (1 * x) + Real.exp ((-1 : ℝ) * x)) (gaussianReal 0 1) :=
      hint1.add hint2
    simpa only [one_mul, neg_one_mul] using hadd
  have hlint : ∫⁻ x, ENNReal.ofReal (Real.exp x + Real.exp (-x)) ∂gaussianReal 0 1 =
      ENNReal.ofReal (2 * Real.exp (1 / 2)) := by
    rw [← ofReal_integral_eq_lintegral_ofReal hint
      (Filter.Eventually.of_forall fun x => by positivity)]
    congr 1
    have hpos1 : ∫ x, Real.exp (1 * x) ∂gaussianReal 0 1 = Real.exp (1 / 2) := by
      have hm := congr_fun (mgf_id_gaussianReal (μ := 0) (v := 1)) 1
      simpa [mgf] using hm
    have hneg1 : ∫ x, Real.exp ((-1 : ℝ) * x) ∂gaussianReal 0 1 = Real.exp (1 / 2) := by
      have hm := congr_fun (mgf_id_gaussianReal (μ := 0) (v := 1)) (-1)
      simpa [mgf] using hm
    calc ∫ x, (Real.exp x + Real.exp (-x)) ∂gaussianReal 0 1
        = ∫ x, (Real.exp (1 * x) + Real.exp ((-1 : ℝ) * x)) ∂gaussianReal 0 1 := by
          congr 1; ext x; simp
      _ = (∫ x, Real.exp (1 * x) ∂gaussianReal 0 1) +
          (∫ x, Real.exp ((-1 : ℝ) * x) ∂gaussianReal 0 1) := integral_add hint1 hint2
      _ = 2 * Real.exp (1 / 2) := by rw [hpos1, hneg1]; ring
  rw [hlint] at hmul
  calc gaussianReal 0 1 {x : ℝ | r < |x|}
      = ENNReal.ofReal (Real.exp (-r)) *
          (ENNReal.ofReal (Real.exp r) * gaussianReal 0 1 {x : ℝ | r < |x|}) := by
        rw [← mul_assoc, ← ENNReal.ofReal_mul (Real.exp_nonneg _), ← Real.exp_add,
          neg_add_cancel, Real.exp_zero, ENNReal.ofReal_one, one_mul]
    _ ≤ ENNReal.ofReal (Real.exp (-r)) * ENNReal.ofReal (2 * Real.exp (1 / 2)) := by gcongr
    _ = ENNReal.ofReal (2 * Real.exp (1 / 2) * Real.exp (-r)) := by
        rw [← ENNReal.ofReal_mul (Real.exp_nonneg _), mul_comm]

def Good : Set Ω₁ :=
  {ω | ∃ N₀ : ℕ, ∀ n ≥ N₀, ∀ k : Fin (2 ^ n), |ω (some ⟨n, k⟩)| ≤ 2 * ((n : ℝ) + 1)}

lemma measurableSet_Good : MeasurableSet Good := by
  have h : Good = ⋃ N₀ : ℕ, ⋂ n : ℕ, ⋂ (_ : N₀ ≤ n), ⋂ k : Fin (2 ^ n),
      {ω : Ω₁ | |ω (some ⟨n, k⟩)| ≤ 2 * ((n : ℝ) + 1)} := by
    ext ω; simp [Good]
  rw [h]
  refine MeasurableSet.iUnion fun N₀ => MeasurableSet.iInter fun n =>
    MeasurableSet.iInter fun _ => MeasurableSet.iInter fun k => ?_
  exact measurableSet_le (measurable_abs.comp (measurable_pi_apply _)) measurable_const

lemma ae_mem_Good : ∀ᵐ ω ∂P₁, ω ∈ Good := by
  let bad : ℕ → Set Ω₁ := fun n =>
    ⋃ k : Fin (2 ^ n), {ω : Ω₁ | 2 * ((n : ℝ) + 1) < |ω (some ⟨n, k⟩)|}
  have hbad_le : ∀ n : ℕ,
      P₁ (bad n) ≤ ENNReal.ofReal (2 * Real.exp (-(3 / 2 : ℝ)) * (2 * Real.exp (-2)) ^ n) := by
    intro n
    have h1 : P₁ (bad n) ≤ ∑ k : Fin (2 ^ n),
        P₁ {ω : Ω₁ | 2 * ((n : ℝ) + 1) < |ω (some ⟨n, k⟩)|} :=
      measure_iUnion_fintype_le P₁ _
    have h2 : ∀ k : Fin (2 ^ n),
        P₁ {ω : Ω₁ | 2 * ((n : ℝ) + 1) < |ω (some ⟨n, k⟩)|} ≤
          ENNReal.ofReal (2 * Real.exp (1 / 2) * Real.exp (-(2 * ((n : ℝ) + 1)))) := by
      intro k
      have hmap : P₁.map (fun ω => ω (some ⟨n, k⟩)) = gaussianReal 0 1 :=
        Measure.infinitePi_map_eval (fun _ : Idx => gaussianReal 0 1) (some ⟨n, k⟩)
      have hms : MeasurableSet {x : ℝ | 2 * ((n : ℝ) + 1) < |x|} :=
        measurableSet_lt measurable_const measurable_abs
      have hpre : P₁ {ω : Ω₁ | 2 * ((n : ℝ) + 1) < |ω (some ⟨n, k⟩)|} =
          gaussianReal 0 1 {x : ℝ | 2 * ((n : ℝ) + 1) < |x|} := by
        rw [← hmap, Measure.map_apply (by fun_prop : Measurable (fun ω : Ω₁ => ω (some ⟨n, k⟩))) hms]
        rfl
      rw [hpre]
      exact gaussianReal_abs_gt_le _
    calc P₁ (bad n)
        ≤ ∑ _k : Fin (2 ^ n),
            ENNReal.ofReal (2 * Real.exp (1 / 2) * Real.exp (-(2 * ((n : ℝ) + 1)))) :=
          h1.trans (Finset.sum_le_sum fun k _ => h2 k)
      _ = ENNReal.ofReal ((2 : ℝ) ^ n) *
            ENNReal.ofReal (2 * Real.exp (1 / 2) * Real.exp (-(2 * ((n : ℝ) + 1)))) := by
          simp [ENNReal.ofReal_pow (by norm_num : (0 : ℝ) ≤ 2)]
      _ = ENNReal.ofReal (2 * Real.exp (-(3 / 2 : ℝ)) * (2 * Real.exp (-2)) ^ n) := by
          rw [← ENNReal.ofReal_mul (by positivity)]
          congr 1
          rw [mul_pow, ← Real.exp_nat_mul]
          have hexp : Real.exp (1 / 2) * Real.exp (-(2 * ((n : ℝ) + 1))) =
              Real.exp (-(3 / 2 : ℝ)) * Real.exp ((n : ℝ) * (-2)) := by
            rw [← Real.exp_add, ← Real.exp_add]
            congr 1; ring
          calc (2 : ℝ) ^ n * (2 * Real.exp (1 / 2) * Real.exp (-(2 * ((n : ℝ) + 1))))
              = (2 : ℝ) ^ n * (2 * (Real.exp (1 / 2) * Real.exp (-(2 * ((n : ℝ) + 1))))) := by ring
            _ = (2 : ℝ) ^ n * (2 * (Real.exp (-(3 / 2 : ℝ)) * Real.exp ((n : ℝ) * (-2)))) := by
                rw [hexp]
            _ = 2 * Real.exp (-(3 / 2 : ℝ)) * ((2 : ℝ) ^ n * Real.exp ((n : ℝ) * (-2))) := by ring
  have hlt1 : 2 * Real.exp (-2) < 1 := by
    have he1 : (2 : ℝ) < Real.exp 1 := by linarith [Real.add_one_lt_exp (show (1 : ℝ) ≠ 0 by norm_num)]
    have he2 : (4 : ℝ) < Real.exp 2 := by
      have : Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
      nlinarith
    rw [Real.exp_neg, mul_inv_lt_iff₀ (Real.exp_pos 2)]
    linarith
  have hsum_real : Summable (fun n : ℕ => 2 * Real.exp (-(3 / 2 : ℝ)) * (2 * Real.exp (-2)) ^ n) :=
    (summable_geometric_of_lt_one (by positivity) hlt1).mul_left _
  have hsum_ne_top : (∑' n : ℕ, P₁ (bad n)) ≠ ∞ := by
    refine ne_top_of_le_ne_top ?_ (ENNReal.tsum_le_tsum hbad_le)
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun n => by positivity) hsum_real]
    exact ENNReal.ofReal_ne_top
  have hzero : P₁ (limsup bad atTop) = 0 := measure_limsup_atTop_eq_zero hsum_ne_top
  have hcompl : (limsup bad atTop)ᶜ ⊆ Good := by
    intro ω hω
    rw [Set.mem_compl_iff, limsup_eq_iInf_iSup_of_nat] at hω
    rw [Set.iInf_eq_iInter] at hω
    simp only [Set.iSup_eq_iUnion, Set.mem_iInter, Set.mem_iUnion, not_forall, not_exists] at hω
    rcases hω with ⟨N₀, hN₀⟩
    refine ⟨N₀, fun n hn k => ?_⟩
    have hnot : ω ∉ bad n := hN₀ n hn
    simp only [bad, Set.mem_iUnion, Set.mem_ofPred_eq, not_exists, not_lt] at hnot
    exact hnot k
  rw [ae_iff]
  have hsub : {ω : Ω₁ | ω ∉ Good} ⊆ limsup bad atTop := by
    intro ω hω
    by_contra hnot
    exact hω (hcompl hnot)
  exact measure_mono_null hsub hzero

noncomputable def W_approx (N : ℕ) (t : ℝ≥0) (ω : Ω₁) : ℝ :=
  ω none * S0 (t : ℝ) +
    ∑ n ∈ Finset.range N, ∑ k : Fin (2 ^ n), ω (some ⟨n, k⟩) * schauder n k.1 (t : ℝ)

noncomputable def W (t : ℝ≥0) (ω : Ω₁) : ℝ :=
  Good.indicator
    (fun ω => ω none * S0 (t : ℝ) +
      ∑' n : ℕ, ∑ k : Fin (2 ^ n), ω (some ⟨n, k⟩) * schauder n k.1 (t : ℝ)) ω

lemma W_zero (ω : Ω₁) : W 0 ω = 0 := by
  unfold W
  by_cases hω : ω ∈ Good
  · rw [Set.indicator_of_mem hω]
    simp [S0_zero, schauder_zero]
  · rw [Set.indicator_of_notMem hω]

lemma W_of_one_le {t : ℝ≥0} (ht : 1 ≤ t) (ω : Ω₁) : W t ω = W 1 ω := by
  unfold W
  by_cases hω : ω ∈ Good
  · rw [Set.indicator_of_mem hω, Set.indicator_of_mem hω]
    have htr : (1 : ℝ) ≤ (t : ℝ) := by exact_mod_cast ht
    simp only [S0_of_one_le htr, NNReal.coe_one, S0_of_one_le le_rfl]
    congr 1
    refine tsum_congr fun n => Finset.sum_congr rfl fun k _ => ?_
    rw [schauder_of_one_le k.2 htr, schauder_of_one_le k.2 le_rfl]
  · rw [Set.indicator_of_notMem hω, Set.indicator_of_notMem hω]

lemma sqrt_two_pow (m : ℕ) : Real.sqrt ((2 : ℝ) ^ m) = (Real.sqrt 2) ^ m := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [pow_succ, Real.sqrt_mul (by positivity), ih, pow_succ]

lemma summable_good_bound (N₀ : ℕ) (c : ℕ → ℝ) :
    Summable (fun n : ℕ =>
      if n < N₀ then c n else (2 * ((n : ℝ) + 1)) / (2 * Real.sqrt ((2 : ℝ) ^ n))) := by
  rw [← summable_nat_add_iff N₀]
  have heq : (fun n : ℕ =>
      if n + N₀ < N₀ then c (n + N₀)
      else (2 * (((n + N₀ : ℕ) : ℝ) + 1)) / (2 * Real.sqrt ((2 : ℝ) ^ (n + N₀)))) =
      (fun n : ℕ => (((n + N₀ : ℕ) : ℝ) + 1) * ((Real.sqrt 2)⁻¹) ^ (n + N₀)) := by
    ext n
    rw [if_neg (by omega), sqrt_two_pow, inv_pow]
    ring
  rw [heq]
  refine (summable_nat_add_iff (f := fun n : ℕ => ((n : ℝ) + 1) * ((Real.sqrt 2)⁻¹) ^ n) N₀).mpr ?_
  have hlt : ‖(Real.sqrt 2)⁻¹‖ < 1 := by
    rw [Real.norm_of_nonneg (by positivity), inv_lt_one_iff₀]
    right
    exact Real.lt_sqrt_of_sq_lt (by norm_num)
  have h1 : Summable (fun n : ℕ => (n : ℝ) ^ 1 * ((Real.sqrt 2)⁻¹) ^ n) :=
    summable_pow_mul_geometric_of_norm_lt_one 1 hlt
  have h2 : Summable (fun n : ℕ => ((Real.sqrt 2)⁻¹) ^ n) :=
    summable_geometric_of_norm_lt_one hlt
  have h12 : Summable (fun n : ℕ => (n : ℝ) ^ 1 * ((Real.sqrt 2)⁻¹) ^ n + ((Real.sqrt 2)⁻¹) ^ n) :=
    h1.add h2
  exact h12.congr fun n => by ring

lemma W_continuous (ω : Ω₁) : Continuous (fun t : ℝ≥0 => W t ω) := by
  unfold W
  by_cases hω : ω ∈ Good
  · simp_rw [Set.indicator_of_mem hω]
    rcases hω with ⟨N₀, hN₀⟩
    refine (continuous_const.mul (continuous_S0.comp NNReal.continuous_coe)).add ?_
    let u : ℕ → ℝ := fun n =>
      if n < N₀ then (∑ k : Fin (2 ^ n), |ω (some ⟨n, k⟩)|) / (2 * Real.sqrt ((2 : ℝ) ^ n))
      else (2 * ((n : ℝ) + 1)) / (2 * Real.sqrt ((2 : ℝ) ^ n))
    refine continuous_tsum (u := u) ?_ (summable_good_bound N₀ _) ?_
    · intro n
      refine continuous_finsetSum _ fun k _ => ?_
      exact continuous_const.mul ((continuous_schauder n k.1).comp NNReal.continuous_coe)
    · intro n t
      rw [Real.norm_eq_abs]
      dsimp only [u]
      split_ifs with hlt
      · calc |∑ k : Fin (2 ^ n), ω (some ⟨n, k⟩) * schauder n k.1 (t : ℝ)|
            ≤ ∑ k : Fin (2 ^ n), |ω (some ⟨n, k⟩) * schauder n k.1 (t : ℝ)| :=
              Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ k : Fin (2 ^ n), |ω (some ⟨n, k⟩)| * (1 / (2 * Real.sqrt ((2 : ℝ) ^ n))) := by
              refine Finset.sum_le_sum fun k _ => ?_
              rw [abs_mul]
              exact mul_le_mul_of_nonneg_left (abs_schauder_le n k.1 (t : ℝ)) (abs_nonneg _)
          _ = (∑ k : Fin (2 ^ n), |ω (some ⟨n, k⟩)|) / (2 * Real.sqrt ((2 : ℝ) ^ n)) := by
              rw [← Finset.sum_mul]; ring
      · push Not at hlt
        exact abs_sum_schauder_le (by positivity) (hN₀ n hlt) (t : ℝ)
  · simp_rw [Set.indicator_of_notMem hω]
    exact continuous_const

lemma W_approx_tendsto_of_good (t : ℝ≥0) {ω : Ω₁} (hω : ω ∈ Good) :
    Tendsto (fun N => W_approx N t ω) atTop (𝓝 (W t ω)) := by
  unfold W_approx W
  rw [Set.indicator_of_mem hω]
  rcases hω with ⟨N₀, hN₀⟩
  have hsum : Summable (fun n : ℕ => ∑ k : Fin (2 ^ n), ω (some ⟨n, k⟩) * schauder n k.1 (t : ℝ)) := by
    let c : ℕ → ℝ := fun n =>
      (∑ k : Fin (2 ^ n), |ω (some ⟨n, k⟩)|) / (2 * Real.sqrt ((2 : ℝ) ^ n))
    refine Summable.of_norm_bounded (summable_good_bound N₀ c) fun n => ?_
    rw [Real.norm_eq_abs]
    dsimp only [c]
    split_ifs with hlt
    · calc |∑ k : Fin (2 ^ n), ω (some ⟨n, k⟩) * schauder n k.1 (t : ℝ)|
          ≤ ∑ k : Fin (2 ^ n), |ω (some ⟨n, k⟩) * schauder n k.1 (t : ℝ)| :=
            Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ k : Fin (2 ^ n), |ω (some ⟨n, k⟩)| * (1 / (2 * Real.sqrt ((2 : ℝ) ^ n))) := by
            refine Finset.sum_le_sum fun k _ => ?_
            rw [abs_mul]
            exact mul_le_mul_of_nonneg_left (abs_schauder_le n k.1 (t : ℝ)) (abs_nonneg _)
        _ = (∑ k : Fin (2 ^ n), |ω (some ⟨n, k⟩)|) / (2 * Real.sqrt ((2 : ℝ) ^ n)) := by
            rw [← Finset.sum_mul]; ring
    · push Not at hlt
      exact abs_sum_schauder_le (by positivity) (hN₀ n hlt) (t : ℝ)
  exact tendsto_const_nhds.add hsum.hasSum.tendsto_sum_nat

lemma W_approx_measurable (N : ℕ) (t : ℝ≥0) : Measurable (W_approx N t) := by
  unfold W_approx
  refine ((measurable_pi_apply _).mul measurable_const).add ?_
  refine Finset.measurable_sum _ fun n _ => Finset.measurable_sum _ fun k _ => ?_
  exact (measurable_pi_apply _).mul measurable_const

lemma W_measurable (t : ℝ≥0) : Measurable (W t) := by
  refine measurable_of_tendsto_metrizable
    (f := fun N => Good.indicator (W_approx N t)) (fun N => ?_) ?_
  · exact (W_approx_measurable N t).indicator measurableSet_Good
  · rw [tendsto_pi_nhds]
    intro ω
    by_cases hω : ω ∈ Good
    · simp_rw [Set.indicator_of_mem hω]
      exact W_approx_tendsto_of_good t hω
    · simp_rw [Set.indicator_of_notMem hω, W, Set.indicator_of_notMem hω]
      exact tendsto_const_nhds

lemma charFun_infinitePi_linear (S : Finset Idx) (a : Idx → ℝ) (u : ℝ) :
    charFun (P₁.map (fun ω => ∑ i ∈ S, a i * ω i)) u =
      Complex.exp (-(↑u ^ 2 * ↑(∑ i ∈ S, (a i) ^ 2) / 2)) := by
  have hmeas_sum : Measurable (fun ω : Ω₁ => ∑ i ∈ S, a i * ω i) :=
    Finset.measurable_sum S fun i _ => measurable_const.mul (measurable_pi_apply i)
  rw [charFun_apply_real, integral_map hmeas_sum.aemeasurable (by fun_prop)]
  have hprod : (fun ω : Ω₁ => Complex.exp (↑u * ↑(∑ i ∈ S, a i * ω i) * Complex.I)) =
      fun ω : Ω₁ => ∏ i : S, Complex.exp (↑(u * a i.1 * ω i.1) * Complex.I) := by
    ext ω
    rw [← Complex.exp_sum]
    congr 1
    rw [← Finset.sum_mul, ← Complex.ofReal_sum, ← Complex.ofReal_mul, Finset.mul_sum]
    congr 1
    congr 1
    rw [← Finset.sum_attach S]
    refine Finset.sum_congr rfl fun i _ => by ring
  rw [hprod]
  have hindep : iIndepFun (fun (i : S) (ω : Ω₁) => ω i.1) P₁ :=
    (iIndepFun_infinitePi (X := fun _ (x : ℝ) => x) (fun _ => measurable_id)).precomp
      Subtype.val_injective
  have hint := hindep.integral_fun_prod_comp
    (f := fun (i : S) (x : ℝ) => Complex.exp (↑(u * a i.1 * x) * Complex.I))
    (fun i => (measurable_pi_apply i.1).aemeasurable)
    (fun i => by fun_prop)
  rw [hint]
  have hfac : ∀ i : S,
      ∫ ω, Complex.exp (↑(u * a i.1 * ω i.1) * Complex.I) ∂P₁ =
        Complex.exp (-(↑u ^ 2 * ↑((a i.1) ^ 2) / 2)) := by
    intro i
    have hmap : P₁.map (fun ω => ω i.1) = gaussianReal 0 1 :=
      Measure.infinitePi_map_eval (fun _ : Idx => gaussianReal 0 1) i.1
    have heq : ∫ ω, Complex.exp (↑(u * a i.1 * ω i.1) * Complex.I) ∂P₁ =
        charFun (gaussianReal 0 1) (u * a i.1) := by
      rw [charFun_apply_real, ← hmap,
        integral_map (measurable_pi_apply i.1).aemeasurable (by fun_prop)]
      congr 1; ext ω; simp [mul_assoc]
    rw [heq, charFun_gaussianReal]
    simp only [Complex.ofReal_zero, mul_zero, zero_mul, NNReal.coe_one, Complex.ofReal_one,
      one_mul, zero_sub, Complex.ofReal_mul, Complex.ofReal_pow]
    congr 1; ring
  simp_rw [hfac, ← Complex.exp_sum]
  congr 1
  rw [← Finset.sum_attach S (fun i => (a i) ^ 2)]
  simp only [Complex.ofReal_sum, Complex.ofReal_pow]
  rw [Finset.mul_sum, Finset.sum_div, ← Finset.sum_neg_distrib]
  rfl

noncomputable def idxFinset (N : ℕ) : Finset Idx :=
  insert none (Finset.univ.image (fun p : (n : Fin N) × Fin (2 ^ n.1) => some ⟨p.1.1, p.2⟩))

lemma sum_idxFinset (N : ℕ) (f : Idx → ℝ) :
    ∑ i ∈ idxFinset N, f i =
      f none + ∑ n ∈ Finset.range N, ∑ k : Fin (2 ^ n), f (some ⟨n, k⟩) := by
  unfold idxFinset
  have hnot : (none : Idx) ∉ Finset.univ.image
      (fun p : (n : Fin N) × Fin (2 ^ n.1) => (some ⟨p.1.1, p.2⟩ : Idx)) := by
    simp
  rw [Finset.sum_insert hnot]
  congr 1
  have hinj : Function.Injective (fun p : (n : Fin N) × Fin (2 ^ n.1) => (some ⟨p.1.1, p.2⟩ : Idx)) := by
    rintro ⟨⟨n₁, h₁⟩, k₁⟩ ⟨⟨n₂, h₂⟩, k₂⟩ heq
    have h1 : (⟨n₁, k₁⟩ : (n : ℕ) × Fin (2 ^ n)) = ⟨n₂, k₂⟩ := Option.some.inj heq
    cases h1
    rfl
  rw [Finset.sum_image (fun x _ y _ h => hinj h), Fintype.sum_sigma,
    Fin.sum_univ_eq_sum_range (fun n => ∑ k : Fin (2 ^ n), f (some ⟨n, k⟩))]

lemma W_linear_hasLaw {I : Type*} [Fintype I] (t : I → ℝ≥0) (c : I → ℝ) :
    ∃ (v : ℝ≥0), (v : ℝ) = ∑ j : I, ∑ l : I, c j * c l * min (min (t j : ℝ) 1) (min (t l : ℝ) 1) ∧
      P₁.map (fun ω => ∑ j : I, c j * W (t j) ω) = gaussianReal 0 v := by
  let v_approx : ℕ → ℝ := fun N =>
    ∑ j : I, ∑ l : I, c j * c l * dyadicCov N (t j : ℝ) (t l : ℝ)
  let v_real : ℝ :=
    ∑ j : I, ∑ l : I, c j * c l * min (min (t j : ℝ) 1) (min (t l : ℝ) 1)
  have hv_tendsto : Tendsto v_approx atTop (𝓝 v_real) := by
    refine tendsto_finsetSum _ fun j _ => tendsto_finsetSum _ fun l _ => ?_
    exact tendsto_const_nhds.mul (tendsto_dyadicCov (t j).2 (t l).2)
  let coeff : Idx → ℝ := fun i =>
    match i with
    | none => ∑ j : I, c j * S0 (t j : ℝ)
    | some ⟨n, k⟩ => ∑ j : I, c j * schauder n k.1 (t j : ℝ)
  have hY_approx : ∀ N ω, ∑ j : I, c j * W_approx N (t j) ω =
      ∑ i ∈ idxFinset N, coeff i * ω i := by
    intro N ω
    rw [sum_idxFinset]
    simp only [coeff, W_approx, mul_add, Finset.sum_add_distrib, Finset.sum_mul,
      Finset.mul_sum]
    congr 1
    · refine Finset.sum_congr rfl fun j _ => by ring
    · rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun n _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun k _ => ?_
      refine Finset.sum_congr rfl fun j _ => by ring
  have hsq_eq : ∀ N, ∑ i ∈ idxFinset N, (coeff i) ^ 2 = v_approx N := by
    intro N
    rw [sum_idxFinset]
    have h1 : (coeff none) ^ 2 =
        ∑ j : I, ∑ l : I, c j * c l * (S0 (t j : ℝ) * S0 (t l : ℝ)) := by
      simp only [coeff, sq, Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun l _ => by ring
    have h2 : ∑ n ∈ Finset.range N, ∑ k : Fin (2 ^ n), (coeff (some ⟨n, k⟩)) ^ 2 =
        ∑ j : I, ∑ l : I, c j * c l *
          (∑ n ∈ Finset.range N, ∑ k : Fin (2 ^ n), schauder n k.1 (t j : ℝ) * schauder n k.1 (t l : ℝ)) := by
      have hexp : ∀ n (k : Fin (2 ^ n)), (coeff (some ⟨n, k⟩)) ^ 2 =
          ∑ j : I, ∑ l : I, c j * c l * (schauder n k.1 (t j : ℝ) * schauder n k.1 (t l : ℝ)) := by
        intro n k
        simp only [coeff, sq, Finset.sum_mul, Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun l _ => by ring
      simp_rw [hexp]
      calc ∑ n ∈ Finset.range N, ∑ k : Fin (2 ^ n),
              ∑ j : I, ∑ l : I, c j * c l * (schauder n k.1 (t j : ℝ) * schauder n k.1 (t l : ℝ))
          = ∑ n ∈ Finset.range N, ∑ j : I, ∑ k : Fin (2 ^ n),
              ∑ l : I, c j * c l * (schauder n k.1 (t j : ℝ) * schauder n k.1 (t l : ℝ)) :=
            Finset.sum_congr rfl fun n _ => Finset.sum_comm
        _ = ∑ j : I, ∑ n ∈ Finset.range N, ∑ k : Fin (2 ^ n),
              ∑ l : I, c j * c l * (schauder n k.1 (t j : ℝ) * schauder n k.1 (t l : ℝ)) :=
            Finset.sum_comm
        _ = ∑ j : I, ∑ n ∈ Finset.range N, ∑ l : I, ∑ k : Fin (2 ^ n),
              c j * c l * (schauder n k.1 (t j : ℝ) * schauder n k.1 (t l : ℝ)) :=
            Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun n _ => Finset.sum_comm
        _ = ∑ j : I, ∑ l : I, ∑ n ∈ Finset.range N, ∑ k : Fin (2 ^ n),
              c j * c l * (schauder n k.1 (t j : ℝ) * schauder n k.1 (t l : ℝ)) :=
            Finset.sum_congr rfl fun j _ => Finset.sum_comm
        _ = ∑ j : I, ∑ l : I, c j * c l *
              (∑ n ∈ Finset.range N, ∑ k : Fin (2 ^ n),
                schauder n k.1 (t j : ℝ) * schauder n k.1 (t l : ℝ)) := by
            refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun l _ => ?_
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun n _ => by rw [Finset.mul_sum]
    rw [h1, h2, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun l _ => ?_
    have hcov := dyadicCov_eq_sum N (t j).coe_nonneg (t l).coe_nonneg
    rw [hcov, mul_add]
  have hv_nonneg : 0 ≤ v_real :=
    ge_of_tendsto hv_tendsto (Filter.Eventually.of_forall fun N => by
      rw [← hsq_eq N]; exact Finset.sum_nonneg fun _ _ => sq_nonneg _)
  let v : ℝ≥0 := ⟨v_real, hv_nonneg⟩
  refine ⟨v, rfl, ?_⟩
  have hmeas_Y : Measurable (fun ω => ∑ j : I, c j * W (t j) ω) :=
    Finset.measurable_sum _ fun j _ => measurable_const.mul (W_measurable (t j))
  have : IsProbabilityMeasure (P₁.map (fun ω => ∑ j : I, c j * W (t j) ω)) :=
    Measure.isProbabilityMeasure_map hmeas_Y.aemeasurable
  have : IsProbabilityMeasure (gaussianReal 0 v) := inferInstance
  refine Measure.ext_of_charFun ?_
  ext u
  rw [charFun_apply_real, integral_map hmeas_Y.aemeasurable (by fun_prop), charFun_gaussianReal]
  simp only [Complex.ofReal_zero, mul_zero, zero_mul, zero_sub]
  have htend_int : Tendsto
      (fun N => ∫ ω, Complex.exp (↑u * ↑(∑ j : I, c j * W_approx N (t j) ω) * Complex.I) ∂P₁)
      atTop (𝓝 (∫ ω, Complex.exp (↑u * ↑(∑ j : I, c j * W (t j) ω) * Complex.I) ∂P₁)) := by
    refine tendsto_integral_of_dominated_convergence (fun _ => (1 : ℝ)) ?_
      (integrable_const 1) ?_ ?_
    · intro N
      have hm : Measurable (fun ω => ∑ j : I, c j * W_approx N (t j) ω) :=
        Finset.measurable_sum _ fun j _ => measurable_const.mul (W_approx_measurable N (t j))
      exact ((by fun_prop : Continuous fun x : ℝ => Complex.exp (↑u * ↑x * Complex.I)).measurable.comp hm).aestronglyMeasurable
    · intro N
      filter_upwards with ω
      rw [← Complex.ofReal_mul, Complex.norm_exp_ofReal_mul_I]
    · filter_upwards [ae_mem_Good] with ω hω
      have hcont : Continuous (fun x : ℝ => Complex.exp (↑u * ↑x * Complex.I)) := by fun_prop
      refine (hcont.tendsto _).comp ?_
      refine tendsto_finsetSum _ fun j _ => ?_
      exact tendsto_const_nhds.mul (W_approx_tendsto_of_good (t j) hω)
  have htend_val : Tendsto
      (fun N => ∫ ω, Complex.exp (↑u * ↑(∑ j : I, c j * W_approx N (t j) ω) * Complex.I) ∂P₁)
      atTop (𝓝 (Complex.exp (-(↑u ^ 2 * ↑v_real / 2)))) := by
    have heq : ∀ N, ∫ ω, Complex.exp (↑u * ↑(∑ j : I, c j * W_approx N (t j) ω) * Complex.I) ∂P₁ =
        Complex.exp (-(↑u ^ 2 * ↑(v_approx N) / 2)) := by
      intro N
      simp_rw [hY_approx N]
      have hcf := charFun_infinitePi_linear (idxFinset N) coeff u
      have hmeas_lin : Measurable (fun ω : Ω₁ => ∑ i ∈ idxFinset N, coeff i * ω i) :=
        Finset.measurable_sum _ fun i _ => measurable_const.mul (measurable_pi_apply i)
      rw [charFun_apply_real, integral_map hmeas_lin.aemeasurable (by fun_prop), hsq_eq N] at hcf
      exact hcf
    simp_rw [heq]
    have hcont : Continuous (fun x : ℝ => Complex.exp (-(↑u ^ 2 * ↑x / 2))) := by fun_prop
    exact (hcont.tendsto v_real).comp hv_tendsto
  have huniq := tendsto_nhds_unique htend_int htend_val
  rw [huniq]
  have hv_coe : ((v : ℝ) : ℂ) = (v_real : ℂ) := rfl
  rw [hv_coe]
  congr 1; ring

lemma W_isGaussianProcess : IsGaussianProcess W P₁ where
  hasGaussianLaw I := by
    refine ⟨isGaussian_of_map_eq_gaussianReal fun L => ?_⟩
    have hmeas : Measurable (fun ω : Ω₁ => I.restrict (W · ω)) :=
      measurable_pi_lambda _ fun t => W_measurable t.1
    rw [Measure.map_map L.continuous.measurable hmeas]
    have hL : (⇑L ∘ fun ω => I.restrict (W · ω)) =
        fun ω => ∑ j : I, L (Pi.single j 1) * W j.1 ω := by
      ext ω
      simp only [Function.comp_apply]
      have hx : I.restrict (W · ω) = ∑ j : I, W j.1 ω • Pi.single j (1 : ℝ) := by
        ext k; simp [Finset.sum_apply, Pi.single_apply]
      conv_lhs => rw [hx]
      rw [map_sum]
      refine Finset.sum_congr rfl fun j _ => by
        rw [map_smul, smul_eq_mul, mul_comm]
    rw [hL]
    obtain ⟨v, _, hv⟩ := W_linear_hasLaw (fun j : I => j.1) (fun j : I => L (Pi.single j 1))
    exact ⟨0, v, hv⟩

lemma W_map (t : ℝ≥0) : P₁.map (W t) = gaussianReal 0 (min t 1) := by
  obtain ⟨v, hv, hmap⟩ := W_linear_hasLaw (I := Unit) (fun _ => t) (fun _ => 1)
  have heq : (fun ω => ∑ _ : Unit, (1 : ℝ) * W t ω) = W t := by ext ω; simp
  rw [heq] at hmap
  have hv_eq : v = min t 1 := by
    apply NNReal.eq
    simpa using hv
  rw [hv_eq] at hmap
  exact hmap

lemma W_hasLaw (t : ℝ≥0) : HasLaw (W t) (gaussianReal 0 (min t 1)) P₁ :=
  ⟨(W_measurable t).aemeasurable, W_map t⟩

lemma W_integral (t : ℝ≥0) : ∫ ω, W t ω ∂P₁ = 0 := by
  rw [(W_hasLaw t).integral_eq, integral_id_gaussianReal]

lemma W_integrable (t : ℝ≥0) : Integrable (W t) P₁ :=
  (W_isGaussianProcess.hasGaussianLaw_eval t).integrable

lemma W_memLp_two (t : ℝ≥0) : MemLp (W t) 2 P₁ :=
  (W_isGaussianProcess.hasGaussianLaw_eval t).memLp_two

lemma W_variance (t : ℝ≥0) : Var[W t; P₁] = min (t : ℝ) 1 := by
  rw [(W_hasLaw t).variance_eq, variance_id_gaussianReal]
  simp

lemma W_cov (s t : ℝ≥0) : cov[W s, W t; P₁] = min (min (s : ℝ) 1) (min (t : ℝ) 1) := by
  obtain ⟨v, hv, hmap⟩ := W_linear_hasLaw (I := Bool)
    (fun b => if b then s else t) (fun b => if b then 1 else -1)
  have hsub : (fun ω => ∑ b : Bool, (if b then (1 : ℝ) else -1) * W (if b then s else t) ω) =
      fun ω => W s ω - W t ω := by
    ext ω; simp; ring
  rw [hsub] at hmap
  have hlaw : HasLaw (fun ω => W s ω - W t ω) (gaussianReal 0 v) P₁ :=
    ⟨((W_measurable s).sub (W_measurable t)).aemeasurable, hmap⟩
  have hvar_sub : Var[fun ω => W s ω - W t ω; P₁] = (v : ℝ) := by
    rw [hlaw.variance_eq, variance_id_gaussianReal]
  have hv_calc : (v : ℝ) = min (s : ℝ) 1 + min (t : ℝ) 1 - 2 * min (min (s : ℝ) 1) (min (t : ℝ) 1) := by
    rw [hv]
    simp [min_comm]
    ring
  have hvar_expand := variance_fun_sub (W_memLp_two s) (W_memLp_two t)
  rw [W_variance s, W_variance t] at hvar_expand
  linarith

lemma W_indep_incr {s t : ℝ≥0} (hst : s ≤ t) :
    IndepFun (fun ω => W t ω - W s ω) (fun ω (u : Set.Iic s) => W u.1 ω) P₁ := by
  let Z : Unit ⊕ Set.Iic s → Ω₁ → ℝ :=
    Sum.elim (fun _ ω => W t ω - W s ω) (fun u ω => W u.1 ω)
  have hZ : IsGaussianProcess Z P₁ := by
    apply W_isGaussianProcess.of_isGaussianProcess
    rintro (_ | ⟨u, hu⟩)
    · refine ⟨{s, t},
        { toFun := fun x => x ⟨t, by simp⟩ - x ⟨s, by simp⟩
          map_add' := fun x y => by simp; ring
          map_smul' := fun c x => by simp; ring }, ?_⟩
      intro ω; simp [Z]
    · refine ⟨{u},
        { toFun := fun x => x ⟨u, by simp⟩
          map_add' := fun x y => by simp
          map_smul' := fun c x => by simp }, ?_⟩
      intro ω; simp [Z]
  have hind := hZ.indepFun_of_covariance_eq_zero
    (fun _ => ((W_measurable t).sub (W_measurable s)).aemeasurable)
    (fun u => (W_measurable u.1).aemeasurable)
    (fun _ ⟨u, hu⟩ => by
      dsimp only [Z, Sum.elim_inl, Sum.elim_inr]
      rw [covariance_fun_sub_left (W_memLp_two t) (W_memLp_two s) (W_memLp_two u),
        W_cov t u, W_cov s u]
      have hus : (u : ℝ) ≤ (s : ℝ) := by exact_mod_cast hu
      have hut : (u : ℝ) ≤ (t : ℝ) := le_trans hus (by exact_mod_cast hst)
      have h1 : min (u : ℝ) 1 ≤ min (s : ℝ) 1 := min_le_min_right 1 hus
      have h2 : min (u : ℝ) 1 ≤ min (t : ℝ) 1 := min_le_min_right 1 hut
      rw [min_eq_right h2, min_eq_right h1, sub_self])
  exact hind.comp (measurable_pi_apply ()) measurable_id

noncomputable def FW : Filtration ℝ≥0 (inferInstance : MeasurableSpace Ω₁) :=
  Filtration.natural W (fun t => (W_measurable t).stronglyMeasurable)

lemma W_condExp_sub {s t : ℝ≥0} (hst : s ≤ t) :
    condExp (FW s) P₁ (fun ω => W t ω - W s ω) =ᵐ[P₁] 0 := by
  have hind := W_indep_incr hst
  have hFW : FW s = MeasurableSpace.comap (fun ω (u : Set.Iic s) => W u.1 ω) inferInstance := by
    unfold FW
    exact Filtration.natural_eq_comap W (fun t => (W_measurable t).stronglyMeasurable) s
  have hce : condExp (FW s) P₁ (fun ω => W t ω - W s ω) =ᵐ[P₁]
      fun _ => ∫ ω, (W t ω - W s ω) ∂P₁ := by
    rw [hFW]
    exact condExp_indep_eq ((W_measurable t).sub (W_measurable s)).comap_le
      (by rw [← hFW]; exact FW.le s)
      (comap_measurable (fun ω => W t ω - W s ω)).stronglyMeasurable hind
  filter_upwards [hce] with ω hω
  rw [hω, integral_sub (W_integrable t) (W_integrable s), W_integral t, W_integral s, sub_self]
  rfl

lemma W_martingale : Martingale W FW P₁ := by
  refine ⟨fun t => ?_, fun s t hst => ?_⟩
  · exact Filtration.stronglyAdapted_natural (fun u => (W_measurable u).stronglyMeasurable) t
  · have heq : W t = W s + (W t - W s) := by ext ω; simp
    rw [heq]
    have hadd := condExp_add (W_integrable s) ((W_integrable t).sub (W_integrable s)) (FW s)
    have hself := condExp_of_stronglyMeasurable (FW.le s)
      (Filtration.stronglyAdapted_natural (fun u => (W_measurable u).stronglyMeasurable) s)
      (W_integrable s)
    filter_upwards [hadd, W_condExp_sub hst] with ω h1 h2
    rw [h1]
    simp only [Pi.add_apply, hself]
    have h2' : condExp (FW s) P₁ (W t - W s) ω = 0 := h2
    rw [h2', add_zero]

lemma W_sq_integrable (t : ℝ≥0) : Integrable (fun ω => (W t ω) ^ 2) P₁ :=
  (W_memLp_two t).integrable_sq

lemma W_sq_sub_martingale : Martingale (fun t ω => (W t ω) ^ 2 - min (t : ℝ) 1) FW P₁ := by
  have hadapt : StronglyAdapted FW (fun t ω => (W t ω) ^ 2 - min (t : ℝ) 1) := fun t => by
    have hWt := Filtration.stronglyAdapted_natural (fun u => (W_measurable u).stronglyMeasurable) t
    exact (hWt.pow 2).sub stronglyMeasurable_const
  refine ⟨hadapt, fun s t hst => ?_⟩
  dsimp only
  have hind := W_indep_incr hst
  have hFW : FW s = MeasurableSpace.comap (fun ω (u : Set.Iic s) => W u.1 ω) inferInstance := by
    unfold FW
    exact Filtration.natural_eq_comap W (fun t => (W_measurable t).stronglyMeasurable) s
  have hsub_int : Integrable (fun ω => W t ω - W s ω) P₁ :=
    (W_integrable t).sub (W_integrable s)
  have hsub_sq_int : Integrable (fun ω => (W t ω - W s ω) ^ 2) P₁ :=
    ((W_memLp_two t).sub (W_memLp_two s)).integrable_sq
  have hcross_int : Integrable (fun ω => (2 * W s ω) * (W t ω - W s ω)) P₁ := by
    have h1 : MemLp (fun ω => 2 * W s ω) 2 P₁ := (W_memLp_two s).const_mul 2
    have h2 : MemLp (fun ω => W t ω - W s ω) 2 P₁ := (W_memLp_two t).sub (W_memLp_two s)
    exact h1.integrable_mul h2
  let f1 : Ω₁ → ℝ := fun ω => (W s ω) ^ 2 - min (s : ℝ) 1
  let f2 : Ω₁ → ℝ := fun ω => (2 * W s ω) * (W t ω - W s ω)
  let f3 : Ω₁ → ℝ := fun ω => (W t ω - W s ω) ^ 2 - (min (t : ℝ) 1 - min (s : ℝ) 1)
  have hdecomp : (fun ω => (W t ω) ^ 2 - min (t : ℝ) 1) = f1 + (f2 + f3) := by
    ext ω; simp only [f1, f2, f3, Pi.add_apply]; ring
  rw [hdecomp]
  have h1_int : Integrable f1 P₁ := (W_sq_integrable s).sub (integrable_const _)
  have h3_int : Integrable f3 P₁ := hsub_sq_int.sub (integrable_const _)
  have hadd1 := condExp_add h1_int (hcross_int.add h3_int) (FW s)
  have hadd2 := condExp_add hcross_int h3_int (FW s)
  have hself : condExp (FW s) P₁ f1 = f1 :=
    condExp_of_stronglyMeasurable (FW.le s) (hadapt s) h1_int
  have hWs_sm : StronglyMeasurable[FW s] (fun ω => 2 * W s ω) :=
    stronglyMeasurable_const.mul
      (Filtration.stronglyAdapted_natural (fun u => (W_measurable u).stronglyMeasurable) s)
  have hcross_ce : condExp (FW s) P₁ f2 =ᵐ[P₁] 0 := by
    have hmul := condExp_mul_of_stronglyMeasurable_left hWs_sm hcross_int hsub_int
    filter_upwards [hmul, W_condExp_sub hst] with ω h1 h2
    have h1' : condExp (FW s) P₁ f2 ω =
        (2 * W s ω) * condExp (FW s) P₁ (fun ω => W t ω - W s ω) ω := h1
    have h2' : condExp (FW s) P₁ (fun ω => W t ω - W s ω) ω = 0 := h2
    rw [h1', h2', mul_zero]
    rfl
  have hsq_ce : condExp (FW s) P₁ (fun ω => (W t ω - W s ω) ^ 2) =ᵐ[P₁]
      fun _ => min (t : ℝ) 1 - min (s : ℝ) 1 := by
    have hind_sq : IndepFun (fun ω => (W t ω - W s ω) ^ 2) (fun ω (u : Set.Iic s) => W u.1 ω) P₁ :=
      hind.comp (measurable_id.pow_const 2) measurable_id
    have hce : condExp (FW s) P₁ (fun ω => (W t ω - W s ω) ^ 2) =ᵐ[P₁]
        fun _ => ∫ ω, (W t ω - W s ω) ^ 2 ∂P₁ := by
      rw [hFW]
      exact condExp_indep_eq (((W_measurable t).sub (W_measurable s)).pow_const 2).comap_le
        (by rw [← hFW]; exact FW.le s)
        (comap_measurable (fun ω => (W t ω - W s ω) ^ 2)).stronglyMeasurable hind_sq
    have hint_sq : ∫ ω, (W t ω - W s ω) ^ 2 ∂P₁ = min (t : ℝ) 1 - min (s : ℝ) 1 := by
      have hvar : Var[fun ω => W t ω - W s ω; P₁] =
          (∫ ω, (W t ω - W s ω) ^ 2 ∂P₁) - (∫ ω, (W t ω - W s ω) ∂P₁) ^ 2 :=
        variance_eq_sub ((W_memLp_two t).sub (W_memLp_two s))
      have hmean : ∫ ω, (W t ω - W s ω) ∂P₁ = 0 := by
        rw [integral_sub (W_integrable t) (W_integrable s), W_integral t, W_integral s, sub_self]
      have hvar2 := variance_fun_sub (W_memLp_two t) (W_memLp_two s)
      rw [W_variance t, W_variance s, W_cov t s] at hvar2
      have hle : min (s : ℝ) 1 ≤ min (t : ℝ) 1 := min_le_min_right 1 (by exact_mod_cast hst)
      rw [min_eq_right hle] at hvar2
      rw [hmean] at hvar
      linarith
    filter_upwards [hce] with ω hω
    rw [hω, hint_sq]
  have h3_ce : condExp (FW s) P₁ f3 =ᵐ[P₁] 0 := by
    have hsub := condExp_sub hsub_sq_int (integrable_const (min (t : ℝ) 1 - min (s : ℝ) 1)) (FW s)
    have hconst := condExp_const (FW.le s) (min (t : ℝ) 1 - min (s : ℝ) 1) (μ := P₁)
    filter_upwards [hsub, hsq_ce] with ω h1 h2
    have h1' : condExp (FW s) P₁ f3 ω =
        condExp (FW s) P₁ (fun ω => (W t ω - W s ω) ^ 2) ω -
          condExp (FW s) P₁ (fun _ => min (t : ℝ) 1 - min (s : ℝ) 1) ω := h1
    rw [h1', hconst, h2, sub_self]
    rfl
  filter_upwards [hadd1, hadd2, hcross_ce, h3_ce] with ω h1 h2 hc h3
  have h1' : condExp (FW s) P₁ (f1 + (f2 + f3)) ω =
      condExp (FW s) P₁ f1 ω + condExp (FW s) P₁ (f2 + f3) ω := h1
  have h2' : condExp (FW s) P₁ (f2 + f3) ω =
      condExp (FW s) P₁ f2 ω + condExp (FW s) P₁ f3 ω := h2
  have hc' : condExp (FW s) P₁ f2 ω = 0 := hc
  have h3' : condExp (FW s) P₁ f3 ω = 0 := h3
  rw [h1', h2', hself, hc', h3']
  simp [f1]

/-! ### Section 3: The counterexample on `Ω₀ = Ω₁ × Ω₁` and its completion -/

abbrev Ω₀ : Type := Ω₁ × Ω₁

noncomputable def P₀ : Measure Ω₀ := P₁.prod P₁

instance : IsProbabilityMeasure P₀ := by
  unfold P₀; infer_instance

noncomputable def F₀ : Filtration ℝ≥0 (inferInstance : MeasurableSpace Ω₀) where
  seq t := (FW (min t 1)).comap Prod.fst ⊔ (FW (t - 1)).comap Prod.snd
  mono' _ _ hst := sup_le_sup
    (MeasurableSpace.comap_mono (FW.mono (min_le_min_right 1 hst)))
    (MeasurableSpace.comap_mono (FW.mono (tsub_le_tsub_right hst 1)))
  le' _ := sup_le
    ((MeasurableSpace.comap_mono (FW.le _)).trans measurable_fst.comap_le)
    ((MeasurableSpace.comap_mono (FW.le _)).trans measurable_snd.comap_le)

noncomputable def X (t : ℝ≥0) (p : Ω₀) : ℝ :=
  W (min t 1) p.1 + Real.sqrt |W 1 p.1| * W (t - 1) p.2

noncomputable def Q (t : ℝ≥0) (p : Ω₀) : ℝ :=
  min (t : ℝ) 1 + |W 1 p.1| * min ((t - 1 : ℝ≥0) : ℝ) 1

noncomputable def X_inf (p : Ω₀) : ℝ :=
  W 1 p.1 + Real.sqrt |W 1 p.1| * W 1 p.2

noncomputable def Q_inf (p : Ω₀) : ℝ :=
  1 + |W 1 p.1|

lemma setIntegral_eq_of_rectangles (m₁ m₂ : MeasurableSpace Ω₁)
    (hm₁ : m₁ ≤ MeasurableSpace.pi)
    (hm₂ : m₂ ≤ MeasurableSpace.pi)
    {f g : Ω₀ → ℝ} (hf : Integrable f P₀) (hg : Integrable g P₀)
    (hrect : ∀ A B : Set Ω₁, MeasurableSet[m₁] A → MeasurableSet[m₂] B →
      ∫ p in A ×ˢ B, f p ∂P₀ = ∫ p in A ×ˢ B, g p ∂P₀) :
    ∀ S : Set Ω₀, MeasurableSet[m₁.comap Prod.fst ⊔ m₂.comap Prod.snd] S →
      ∫ p in S, f p ∂P₀ = ∫ p in S, g p ∂P₀ := by
  have hm_le : m₁.comap Prod.fst ⊔ m₂.comap Prod.snd ≤
      @Prod.instMeasurableSpace Ω₁ Ω₁ MeasurableSpace.pi MeasurableSpace.pi := sup_le
    ((MeasurableSpace.comap_mono hm₁).trans (@measurable_fst Ω₁ Ω₁ MeasurableSpace.pi MeasurableSpace.pi).comap_le)
    ((MeasurableSpace.comap_mono hm₂).trans (@measurable_snd Ω₁ Ω₁ MeasurableSpace.pi MeasurableSpace.pi).comap_le)
  let Rect : Set (Set Ω₀) := {S | ∃ A B, MeasurableSet[m₁] A ∧ MeasurableSet[m₂] B ∧ S = A ×ˢ B}
  have hpi : IsPiSystem Rect := by
    rintro S₁ ⟨A₁, B₁, hA₁, hB₁, rfl⟩ S₂ ⟨A₂, B₂, hA₂, hB₂, rfl⟩ _
    exact ⟨A₁ ∩ A₂, B₁ ∩ B₂, hA₁.inter hA₂, hB₁.inter hB₂, by rw [Set.prod_inter_prod]⟩
  have hgen : m₁.comap Prod.fst ⊔ m₂.comap Prod.snd = MeasurableSpace.generateFrom Rect := by
    refine le_antisymm ?_ (MeasurableSpace.generateFrom_le ?_)
    · refine sup_le ?_ ?_
      · rintro S ⟨A, hA, rfl⟩
        apply MeasurableSpace.measurableSet_generateFrom
        exact ⟨A, Set.univ, hA, MeasurableSet.univ, by ext p; simp⟩
      · rintro S ⟨B, hB, rfl⟩
        apply MeasurableSpace.measurableSet_generateFrom
        exact ⟨Set.univ, B, MeasurableSet.univ, hB, by ext p; simp⟩
    · rintro S ⟨A, B, hA, hB, rfl⟩
      have h1 : MeasurableSet[m₁.comap Prod.fst ⊔ m₂.comap Prod.snd] (Prod.fst ⁻¹' A) :=
        MeasurableSpace.le_def.mp le_sup_left _ ⟨A, hA, rfl⟩
      have h2 : MeasurableSet[m₁.comap Prod.fst ⊔ m₂.comap Prod.snd] (Prod.snd ⁻¹' B) :=
        MeasurableSpace.le_def.mp le_sup_right _ ⟨B, hB, rfl⟩
      have heq : A ×ˢ B = Prod.fst ⁻¹' A ∩ Prod.snd ⁻¹' B := rfl
      rw [heq]
      exact h1.inter h2
  have huniv : ∫ p, f p ∂P₀ = ∫ p, g p ∂P₀ := by
    have h := hrect Set.univ Set.univ MeasurableSet.univ MeasurableSet.univ
    simpa [Set.univ_prod_univ] using h
  refine MeasurableSpace.induction_on_inter (m := m₁.comap Prod.fst ⊔ m₂.comap Prod.snd)
    (C := fun S _ => ∫ p in S, f p ∂P₀ = ∫ p in S, g p ∂P₀)
    hgen hpi (by simp) ?_ ?_ ?_
  · rintro S ⟨A, B, hA, hB, rfl⟩
    exact hrect A B hA hB
  · intro S hS ih
    have hS0 : MeasurableSet[@Prod.instMeasurableSpace Ω₁ Ω₁ MeasurableSpace.pi MeasurableSpace.pi] S :=
      hm_le S hS
    have h1 := integral_add_compl (μ := P₀) hS0 hf
    have h2 := integral_add_compl (μ := P₀) hS0 hg
    linarith
  · intro S hdisj hSm ih
    have hS0 : ∀ n, MeasurableSet[@Prod.instMeasurableSpace Ω₁ Ω₁ MeasurableSpace.pi MeasurableSpace.pi] (S n) :=
      fun n => hm_le (S n) (hSm n)
    have hi1 := integral_iUnion (μ := P₀) hS0 hdisj hf.integrableOn
    have hi2 := integral_iUnion (μ := P₀) hS0 hdisj hg.integrableOn
    rw [hi1, hi2]
    exact tsum_congr ih

lemma measurable_sqrt_abs_W1 : Measurable (fun ω : Ω₁ => Real.sqrt |W 1 ω|) :=
  Real.continuous_sqrt.measurable.comp (measurable_abs.comp (W_measurable 1))

lemma integrable_sqrt_abs_W1 : Integrable (fun ω => Real.sqrt |W 1 ω|) P₁ := by
  have h1 : Integrable (fun ω => 1 + |W 1 ω|) P₁ :=
    (integrable_const 1).add (W_integrable 1).abs
  refine h1.mono' measurable_sqrt_abs_W1.aestronglyMeasurable ?_
  filter_upwards with ω
  rw [Real.norm_of_nonneg (Real.sqrt_nonneg _)]
  have hsq : Real.sqrt |W 1 ω| ^ 2 ≤ (1 + |W 1 ω|) ^ 2 := by
    rw [Real.sq_sqrt (abs_nonneg _)]
    nlinarith [abs_nonneg (W 1 ω)]
  nlinarith [Real.sqrt_nonneg |W 1 ω|, abs_nonneg (W 1 ω)]

lemma integrable_abs_W1 : Integrable (fun ω => |W 1 ω|) P₁ :=
  (W_integrable 1).abs

lemma integrable_W_mul_sqrt_abs_W1 (t : ℝ≥0) :
    Integrable (fun ω => 2 * W t ω * Real.sqrt |W 1 ω|) P₁ := by
  have hsq : MemLp (fun ω => Real.sqrt |W 1 ω|) 2 P₁ := by
    refine (memLp_two_iff_integrable_sq measurable_sqrt_abs_W1.aestronglyMeasurable).mpr ?_
    simpa [Real.sq_sqrt (abs_nonneg _)] using integrable_abs_W1
  have hprod : Integrable (fun ω => (2 * W t ω) * Real.sqrt |W 1 ω|) P₁ :=
    ((W_memLp_two t).const_mul 2).integrable_mul hsq
  exact hprod

lemma W_setIntegral_eq {s t : ℝ≥0} (hst : s ≤ t) {A : Set Ω₁} (hA : MeasurableSet[FW s] A) :
    ∫ ω in A, W t ω ∂P₁ = ∫ ω in A, W s ω ∂P₁ := by
  calc ∫ ω in A, W t ω ∂P₁
      = ∫ ω in A, condExp (FW s) P₁ (W t) ω ∂P₁ := (setIntegral_condExp (FW.le s) (W_integrable t) hA).symm
    _ = ∫ ω in A, W s ω ∂P₁ := setIntegral_congr_ae (FW.le s A hA) (by
        filter_upwards [W_martingale.2 s t hst] with ω hω _; exact hω)

lemma W_sq_sub_setIntegral_eq {s t : ℝ≥0} (hst : s ≤ t) {A : Set Ω₁} (hA : MeasurableSet[FW s] A) :
    ∫ ω in A, ((W t ω) ^ 2 - min (t : ℝ) 1) ∂P₁ =
      ∫ ω in A, ((W s ω) ^ 2 - min (s : ℝ) 1) ∂P₁ := by
  have hint : Integrable (fun ω => (W t ω) ^ 2 - min (t : ℝ) 1) P₁ :=
    (W_sq_integrable t).sub (integrable_const _)
  calc ∫ ω in A, ((W t ω) ^ 2 - min (t : ℝ) 1) ∂P₁
      = ∫ ω in A, condExp (FW s) P₁ (fun ω => (W t ω) ^ 2 - min (t : ℝ) 1) ω ∂P₁ :=
        (setIntegral_condExp (FW.le s) hint hA).symm
    _ = ∫ ω in A, ((W s ω) ^ 2 - min (s : ℝ) 1) ∂P₁ :=
        setIntegral_congr_ae (FW.le s A hA) (by
          filter_upwards [W_sq_sub_martingale.2 s t hst] with ω hω _; exact hω)

lemma X_integrable (t : ℝ≥0) : Integrable (X t) P₀ := by
  have h1 : Integrable (fun p : Ω₀ => W (min t 1) p.1) P₀ := by
    have h := Integrable.mul_prod (W_integrable (min t 1)) (integrable_const (1 : ℝ) (μ := P₁))
    simpa [P₀] using h
  have h2 : Integrable (fun p : Ω₀ => Real.sqrt |W 1 p.1| * W (t - 1) p.2) P₀ :=
    Integrable.mul_prod integrable_sqrt_abs_W1 (W_integrable (t - 1))
  exact h1.add h2

lemma X_inf_integrable : Integrable X_inf P₀ := by
  have h1 : Integrable (fun p : Ω₀ => W 1 p.1) P₀ := by
    have h := Integrable.mul_prod (W_integrable 1) (integrable_const (1 : ℝ) (μ := P₁))
    simpa [P₀] using h
  have h2 : Integrable (fun p : Ω₀ => Real.sqrt |W 1 p.1| * W 1 p.2) P₀ :=
    Integrable.mul_prod integrable_sqrt_abs_W1 (W_integrable 1)
  exact h1.add h2

lemma X_sq_sub_Q_integrable (t : ℝ≥0) : Integrable (fun p => (X t p) ^ 2 - Q t p) P₀ := by
  have heq : (fun p : Ω₀ => (X t p) ^ 2 - Q t p) =
      fun p => ((W (min t 1) p.1) ^ 2 - min (t : ℝ) 1) * (1 : ℝ) +
        (2 * W (min t 1) p.1 * Real.sqrt |W 1 p.1|) * W (t - 1) p.2 +
        |W 1 p.1| * ((W (t - 1) p.2) ^ 2 - min ((t - 1 : ℝ≥0) : ℝ) 1) := by
    ext p
    unfold X Q
    have hsq : Real.sqrt |W 1 p.1| ^ 2 = |W 1 p.1| := Real.sq_sqrt (abs_nonneg _)
    nlinarith
  rw [heq]
  have h1 : Integrable (fun p : Ω₀ => ((W (min t 1) p.1) ^ 2 - min (t : ℝ) 1) * (1 : ℝ)) P₀ :=
    Integrable.mul_prod ((W_sq_integrable (min t 1)).sub (integrable_const _)) (integrable_const 1)
  have h2 : Integrable (fun p : Ω₀ => (2 * W (min t 1) p.1 * Real.sqrt |W 1 p.1|) * W (t - 1) p.2) P₀ :=
    Integrable.mul_prod (integrable_W_mul_sqrt_abs_W1 (min t 1)) (W_integrable (t - 1))
  have h3 : Integrable (fun p : Ω₀ => |W 1 p.1| * ((W (t - 1) p.2) ^ 2 - min ((t - 1 : ℝ≥0) : ℝ) 1)) P₀ :=
    Integrable.mul_prod integrable_abs_W1 ((W_sq_integrable (t - 1)).sub (integrable_const _))
  exact (h1.add h2).add h3

lemma X_stronglyAdapted : StronglyAdapted F₀ X := by
  intro t
  unfold X
  have hW1 : StronglyMeasurable[F₀ t] (fun p : Ω₀ => W (min t 1) p.1) := by
    have hm : StronglyMeasurable[FW (min t 1)] (W (min t 1)) :=
      Filtration.stronglyAdapted_natural (fun u => (W_measurable u).stronglyMeasurable) (min t 1)
    exact (hm.comp_measurable (comap_measurable Prod.fst)).mono le_sup_left
  by_cases ht : t ≤ 1
  · have ht0 : t - 1 = 0 := tsub_eq_zero_of_le ht
    have heq : (fun p : Ω₀ => W (min t 1) p.1 + Real.sqrt |W 1 p.1| * W (t - 1) p.2) =
        fun p => W (min t 1) p.1 := by
      ext p; simp [ht0, W_zero]
    rw [heq]
    exact hW1
  · push Not at ht
    have hmin : min t 1 = 1 := min_eq_right ht.le
    have hW1' : StronglyMeasurable[F₀ t] (fun p : Ω₀ => W 1 p.1) := by
      rwa [hmin] at hW1
    have hsqrt : StronglyMeasurable[F₀ t] (fun p : Ω₀ => Real.sqrt |W 1 p.1|) :=
      (Real.continuous_sqrt.comp continuous_abs).comp_stronglyMeasurable hW1'
    have hW2 : StronglyMeasurable[F₀ t] (fun p : Ω₀ => W (t - 1) p.2) := by
      have hm : StronglyMeasurable[FW (t - 1)] (W (t - 1)) :=
        Filtration.stronglyAdapted_natural (fun u => (W_measurable u).stronglyMeasurable) (t - 1)
      exact (hm.comp_measurable (comap_measurable Prod.snd)).mono le_sup_right
    exact hW1.add (hsqrt.mul hW2)

lemma Q_stronglyAdapted : StronglyAdapted F₀ Q := by
  intro t
  unfold Q
  by_cases ht : t ≤ 1
  · have ht0 : t - 1 = 0 := tsub_eq_zero_of_le ht
    have heq : (fun p : Ω₀ => min (t : ℝ) 1 + |W 1 p.1| * min ((t - 1 : ℝ≥0) : ℝ) 1) =
        fun _ => min (t : ℝ) 1 := by
      ext p; simp [ht0]
    rw [heq]
    exact stronglyMeasurable_const
  · push Not at ht
    have hmin : min t 1 = 1 := min_eq_right ht.le
    have hW1 : StronglyMeasurable[F₀ t] (fun p : Ω₀ => W 1 p.1) := by
      have hm : StronglyMeasurable[FW 1] (W 1) :=
        Filtration.stronglyAdapted_natural (fun u => (W_measurable u).stronglyMeasurable) 1
      have hle : (FW 1).comap Prod.fst ≤ F₀ t := by
        show (FW 1).comap Prod.fst ≤ (FW (min t 1)).comap Prod.fst ⊔ (FW (t - 1)).comap Prod.snd
        rw [hmin]
        exact le_sup_left
      exact (hm.comp_measurable (comap_measurable Prod.fst)).mono hle
    exact stronglyMeasurable_const.add ((continuous_abs.comp_stronglyMeasurable hW1).mul stronglyMeasurable_const)

lemma X_martingale : Martingale X F₀ P₀ := by
  refine ⟨X_stronglyAdapted, fun s t hst => ?_⟩
  refine (ae_eq_condExp_of_forall_setIntegral_eq (F₀.le s) (X_integrable t)
    (fun _ _ _ => (X_integrable s).integrableOn) ?_
    (X_stronglyAdapted s).aestronglyMeasurable).symm
  intro S hS _
  refine (setIntegral_eq_of_rectangles (FW (min s 1)) (FW (s - 1)) (FW.le _) (FW.le _)
    (X_integrable t) (X_integrable s) (fun A B hA hB => ?_) S hS).symm
  unfold X
  have h1t : IntegrableOn (fun p : Ω₀ => W (min t 1) p.1) (A ×ˢ B) P₀ :=
    (Integrable.mul_prod (W_integrable (min t 1)) (integrable_const (1 : ℝ) (μ := P₁))).integrableOn.congr_fun
      (fun p _ => by simp) ((FW.le _ A hA).prod (FW.le _ B hB))
  have h2t : IntegrableOn (fun p : Ω₀ => Real.sqrt |W 1 p.1| * W (t - 1) p.2) (A ×ˢ B) P₀ :=
    (Integrable.mul_prod integrable_sqrt_abs_W1 (W_integrable (t - 1))).integrableOn
  have h1s : IntegrableOn (fun p : Ω₀ => W (min s 1) p.1) (A ×ˢ B) P₀ :=
    (Integrable.mul_prod (W_integrable (min s 1)) (integrable_const (1 : ℝ) (μ := P₁))).integrableOn.congr_fun
      (fun p _ => by simp) ((FW.le _ A hA).prod (FW.le _ B hB))
  have h2s : IntegrableOn (fun p : Ω₀ => Real.sqrt |W 1 p.1| * W (s - 1) p.2) (A ×ˢ B) P₀ :=
    (Integrable.mul_prod integrable_sqrt_abs_W1 (W_integrable (s - 1))).integrableOn
  rw [integral_add h1t h2t, integral_add h1s h2s]
  congr 1
  · have hr1 : ∫ p in A ×ˢ B, W (min t 1) p.1 ∂P₀ = (∫ ω in A, W (min t 1) ω ∂P₁) * (∫ _ in B, (1 : ℝ) ∂P₁) := by
      simpa [P₀] using setIntegral_prod_mul (W (min t 1)) (fun _ : Ω₁ => (1 : ℝ)) A B (μ := P₁) (ν := P₁)
    have hr2 : ∫ p in A ×ˢ B, W (min s 1) p.1 ∂P₀ = (∫ ω in A, W (min s 1) ω ∂P₁) * (∫ _ in B, (1 : ℝ) ∂P₁) := by
      simpa [P₀] using setIntegral_prod_mul (W (min s 1)) (fun _ : Ω₁ => (1 : ℝ)) A B (μ := P₁) (ν := P₁)
    rw [hr1, hr2, W_setIntegral_eq (min_le_min_right 1 hst) hA]
  · rw [show P₀ = P₁.prod P₁ from rfl,
      setIntegral_prod_mul (fun ω => Real.sqrt |W 1 ω|) (W (t - 1)) A B,
      setIntegral_prod_mul (fun ω => Real.sqrt |W 1 ω|) (W (s - 1)) A B,
      W_setIntegral_eq (tsub_le_tsub_right hst 1) hB]

lemma X_eq_X_inf_of_two_le {t : ℝ≥0} (ht : 2 ≤ t) (p : Ω₀) : X t p = X_inf p := by
  unfold X X_inf
  have h1 : min t 1 = 1 := min_eq_right (le_trans (by norm_num) ht)
  have h2 : 1 ≤ t - 1 := by
    rw [le_tsub_iff_right (le_trans (by norm_num) ht)]
    linarith [show (2 : ℝ≥0) = 1 + 1 by norm_num]
  rw [h1, W_of_one_le h2]

lemma X_closed (t : ℝ≥0) : condExp (F₀ t) P₀ X_inf =ᵐ[P₀] X t := by
  have heq : X_inf = X (max t 2) := by
    ext p; exact (X_eq_X_inf_of_two_le (le_max_right t 2) p).symm
  rw [heq]
  exact X_martingale.2 t (max t 2) (le_max_left t 2)

lemma X_sq_sub_Q_martingale : Martingale (fun t p => (X t p) ^ 2 - Q t p) F₀ P₀ := by
  have hadapt : StronglyAdapted F₀ (fun t p => (X t p) ^ 2 - Q t p) := fun t =>
    ((X_stronglyAdapted t).pow 2).sub (Q_stronglyAdapted t)
  refine ⟨hadapt, fun s t hst => ?_⟩
  refine (ae_eq_condExp_of_forall_setIntegral_eq (F₀.le s) (X_sq_sub_Q_integrable t)
    (fun _ _ _ => (X_sq_sub_Q_integrable s).integrableOn) ?_
    (hadapt s).aestronglyMeasurable).symm
  intro S hS _
  refine (setIntegral_eq_of_rectangles (FW (min s 1)) (FW (s - 1)) (FW.le _) (FW.le _)
    (X_sq_sub_Q_integrable t) (X_sq_sub_Q_integrable s) (fun A B hA hB => ?_) S hS).symm
  have hdecomp : ∀ u : ℝ≥0, (fun p : Ω₀ => (X u p) ^ 2 - Q u p) =
      fun p => (((W (min u 1) p.1) ^ 2 - min ((min u 1 : ℝ≥0) : ℝ) 1) * (1 : ℝ) +
        (2 * W (min u 1) p.1 * Real.sqrt |W 1 p.1|) * W (u - 1) p.2) +
        |W 1 p.1| * ((W (u - 1) p.2) ^ 2 - min ((u - 1 : ℝ≥0) : ℝ) 1) := by
    intro u; ext p; unfold X Q
    have hsq : Real.sqrt |W 1 p.1| ^ 2 = |W 1 p.1| := Real.sq_sqrt (abs_nonneg _)
    have hmin : min ((min u 1 : ℝ≥0) : ℝ) 1 = min (u : ℝ) 1 := by simp
    rw [hmin]
    nlinarith
  rw [hdecomp t, hdecomp s]
  have hint1 : ∀ u : ℝ≥0, IntegrableOn (fun p : Ω₀ => ((W (min u 1) p.1) ^ 2 - min ((min u 1 : ℝ≥0) : ℝ) 1) * (1 : ℝ)) (A ×ˢ B) P₀ := fun u =>
    (Integrable.mul_prod ((W_sq_integrable (min u 1)).sub (integrable_const _)) (integrable_const (1 : ℝ) (μ := P₁))).integrableOn
  have hint2 : ∀ u : ℝ≥0, IntegrableOn (fun p : Ω₀ => (2 * W (min u 1) p.1 * Real.sqrt |W 1 p.1|) * W (u - 1) p.2) (A ×ˢ B) P₀ := fun u =>
    (Integrable.mul_prod (integrable_W_mul_sqrt_abs_W1 (min u 1)) (W_integrable (u - 1))).integrableOn
  have hint12 : ∀ u : ℝ≥0, IntegrableOn (fun p : Ω₀ =>
      ((W (min u 1) p.1) ^ 2 - min ((min u 1 : ℝ≥0) : ℝ) 1) * (1 : ℝ) +
      (2 * W (min u 1) p.1 * Real.sqrt |W 1 p.1|) * W (u - 1) p.2) (A ×ˢ B) P₀ := fun u =>
    (hint1 u).add (hint2 u)
  have hint3 : ∀ u : ℝ≥0, IntegrableOn (fun p : Ω₀ => |W 1 p.1| * ((W (u - 1) p.2) ^ 2 - min ((u - 1 : ℝ≥0) : ℝ) 1)) (A ×ˢ B) P₀ := fun u =>
    (Integrable.mul_prod integrable_abs_W1 ((W_sq_integrable (u - 1)).sub (integrable_const _))).integrableOn
  rw [integral_add (hint12 t) (hint3 t), integral_add (hint1 t) (hint2 t),
      integral_add (hint12 s) (hint3 s), integral_add (hint1 s) (hint2 s)]
  congr 1
  · congr 1
    · rw [show P₀ = P₁.prod P₁ from rfl,
        setIntegral_prod_mul (fun ω => (W (min t 1) ω) ^ 2 - min ((min t 1 : ℝ≥0) : ℝ) 1) (fun _ => (1 : ℝ)) A B,
        setIntegral_prod_mul (fun ω => (W (min s 1) ω) ^ 2 - min ((min s 1 : ℝ≥0) : ℝ) 1) (fun _ => (1 : ℝ)) A B,
        W_sq_sub_setIntegral_eq (min_le_min_right 1 hst) hA]
    · rw [show P₀ = P₁.prod P₁ from rfl,
        setIntegral_prod_mul (fun ω => 2 * W (min t 1) ω * Real.sqrt |W 1 ω|) (W (t - 1)) A B,
        setIntegral_prod_mul (fun ω => 2 * W (min s 1) ω * Real.sqrt |W 1 ω|) (W (s - 1)) A B]
      by_cases hs1 : 1 ≤ s
      · have ht1 : 1 ≤ t := le_trans hs1 hst
        rw [min_eq_right ht1, min_eq_right hs1, W_setIntegral_eq (tsub_le_tsub_right hst 1) hB]
      · push Not at hs1
        have hs0 : s - 1 = 0 := tsub_eq_zero_of_le hs1.le
        have hB0 : MeasurableSet[FW 0] B := by rwa [hs0] at hB
        have hzero_t : ∫ ω in B, W (t - 1) ω ∂P₁ = 0 := by
          rw [W_setIntegral_eq bot_le hB0]
          simp [W_zero]
        have hzero_s : ∫ ω in B, W (s - 1) ω ∂P₁ = 0 := by
          rw [hs0]; simp [W_zero]
        rw [hzero_t, hzero_s, mul_zero, mul_zero]
  · rw [show P₀ = P₁.prod P₁ from rfl,
      setIntegral_prod_mul (fun ω => |W 1 ω|) (fun ω => (W (t - 1) ω) ^ 2 - min ((t - 1 : ℝ≥0) : ℝ) 1) A B,
      setIntegral_prod_mul (fun ω => |W 1 ω|) (fun ω => (W (s - 1) ω) ^ 2 - min ((s - 1 : ℝ≥0) : ℝ) 1) A B,
      W_sq_sub_setIntegral_eq (tsub_le_tsub_right hst 1) hB]

lemma novikov_P₀ : Integrable (fun p : Ω₀ => Real.exp ((1 / 2 : ℝ) * Q_inf p)) P₀ := by
  have h1 : Integrable (fun ω : Ω₁ => Real.exp ((1 / 2 : ℝ) * (1 + |W 1 ω|))) P₁ := by
    have hmap : P₁.map (W 1) = gaussianReal 0 1 := by simpa using W_map 1
    have hp : Integrable (fun ω : Ω₁ => Real.exp ((1 / 2 : ℝ) * W 1 ω)) P₁ := by
      have h := integrable_exp_mul_gaussianReal (μ := 0) (v := 1) (1 / 2)
      rw [← hmap] at h
      exact (integrable_map_measure (by fun_prop : Continuous fun x : ℝ => Real.exp ((1 / 2 : ℝ) * x)).aestronglyMeasurable (W_measurable 1).aemeasurable).mp h
    have hn : Integrable (fun ω : Ω₁ => Real.exp ((-(1 / 2 : ℝ)) * W 1 ω)) P₁ := by
      have h := integrable_exp_mul_gaussianReal (μ := 0) (v := 1) (-(1 / 2))
      rw [← hmap] at h
      exact (integrable_map_measure (by fun_prop : Continuous fun x : ℝ => Real.exp ((-(1 / 2 : ℝ)) * x)).aestronglyMeasurable (W_measurable 1).aemeasurable).mp h
    have hdom : Integrable (fun ω : Ω₁ => Real.exp (1 / 2) *
        (Real.exp ((1 / 2 : ℝ) * W 1 ω) + Real.exp ((-(1 / 2 : ℝ)) * W 1 ω))) P₁ :=
      (hp.add hn).const_mul _
    have hmeas : Measurable (fun ω : Ω₁ => Real.exp ((1 / 2 : ℝ) * (1 + |W 1 ω|))) :=
      Real.continuous_exp.measurable.comp
        (measurable_const.mul (measurable_const.add (measurable_abs.comp (W_measurable 1))))
    refine hdom.mono' hmeas.aestronglyMeasurable ?_
    filter_upwards with ω
    rw [Real.norm_of_nonneg (Real.exp_nonneg _)]
    have hexp : Real.exp ((1 / 2 : ℝ) * (1 + |W 1 ω|)) = Real.exp (1 / 2) * Real.exp ((1 / 2 : ℝ) * |W 1 ω|) := by
      rw [← Real.exp_add]; congr 1; ring
    rw [hexp]
    apply mul_le_mul_of_nonneg_left _ (Real.exp_nonneg _)
    rcases le_total 0 (W 1 ω) with h0 | h0
    · rw [abs_of_nonneg h0]; linarith [Real.exp_pos ((-(1 / 2 : ℝ)) * W 1 ω)]
    · rw [abs_of_nonpos h0]
      have : (1 / 2 : ℝ) * -W 1 ω = (-(1 / 2 : ℝ)) * W 1 ω := by ring
      rw [this]; linarith [Real.exp_pos ((1 / 2 : ℝ) * W 1 ω)]
  have hprod := Integrable.mul_prod h1 (integrable_const (1 : ℝ) (μ := P₁))
  simpa [P₀, Q_inf] using hprod

lemma pos_integral_abs_W1 : 0 < ∫ ω, |W 1 ω| ∂P₁ := by
  have hnn : 0 ≤ ∫ ω, |W 1 ω| ∂P₁ := integral_nonneg fun _ => abs_nonneg _
  rcases hnn.eq_or_lt with hzero | hpos
  · exfalso
    have hae : (fun ω => |W 1 ω|) =ᵐ[P₁] 0 :=
      (integral_eq_zero_iff_of_nonneg (fun _ => abs_nonneg _) (W_integrable 1).abs).mp hzero.symm
    have hW0 : W 1 =ᵐ[P₁] 0 := by
      filter_upwards [hae] with ω hω
      exact abs_eq_zero.mp hω
    have hvar0 : Var[W 1; P₁] = 0 := by
      rw [variance_congr hW0]
      simp
    have hvar1 : Var[W 1; P₁] = 1 := by
      simpa using W_variance 1
    linarith
  · exact hpos

lemma pos_measure_W1_ge (M : ℝ) : 0 < P₁ {ω : Ω₁ | M ≤ |W 1 ω|} := by
  have hsub : {ω : Ω₁ | max M 0 ≤ W 1 ω} ⊆ {ω : Ω₁ | M ≤ |W 1 ω|} := by
    intro ω hω
    have h1 : M ≤ W 1 ω := le_trans (le_max_left M 0) hω
    exact le_trans h1 (le_abs_self _)
  refine lt_of_lt_of_le ?_ (measure_mono hsub)
  have hmap : P₁.map (W 1) = gaussianReal 0 1 := by simpa using W_map 1
  have hms : MeasurableSet (Set.Ici (max M 0)) := measurableSet_Ici
  have heq : P₁ {ω : Ω₁ | max M 0 ≤ W 1 ω} = gaussianReal 0 1 (Set.Ici (max M 0)) := by
    rw [← hmap, Measure.map_apply (W_measurable 1) hms]
    rfl
  rw [heq, gaussianReal_apply 0 one_ne_zero (Set.Ici (max M 0))]
  rw [lintegral_pos_iff_support (measurable_gaussianPDF 0 1)]
  rw [support_gaussianPDF one_ne_zero]
  simp [Real.volume_Ici]

/-! ### Section 4: Lifting to the completed probability space and disproof -/

abbrev Ωc : Type := NullMeasurableSpace Ω₀ P₀

def toΩ₀ : Ωc → Ω₀ := fun p => p

noncomputable def Pc : Measure Ωc := P₀.completion

instance : IsProbabilityMeasure Pc where
  measure_univ := by
    change P₀ Set.univ = 1
    exact measure_univ

instance : Pc.IsComplete := Measure.completion.isComplete P₀

lemma measurable_toΩ₀ : Measurable toΩ₀ :=
  fun _ hs => hs.nullMeasurableSet

lemma measurePreserving_toΩ₀ : MeasurePreserving toΩ₀ Pc P₀ where
  measurable := measurable_toΩ₀
  map_eq := by
    ext s hs
    rw [Measure.map_apply measurable_toΩ₀ hs]
    rfl

noncomputable def Fc : Filtration ℝ≥0 (inferInstance : MeasurableSpace Ωc) where
  seq t := (F₀ t).comap toΩ₀
  mono' _ _ hst := MeasurableSpace.comap_mono (F₀.mono hst)
  le' t := (MeasurableSpace.comap_mono (F₀.le t)).trans measurable_toΩ₀.comap_le

noncomputable def Xc (t : ℝ≥0) (p : Ωc) : ℝ := X t (toΩ₀ p)
noncomputable def Qc (t : ℝ≥0) (p : Ωc) : ℝ := Q t (toΩ₀ p)
noncomputable def X_infc (p : Ωc) : ℝ := X_inf (toΩ₀ p)
noncomputable def Q_infc (p : Ωc) : ℝ := Q_inf (toΩ₀ p)

lemma integrable_comp_toΩ₀ {f : Ω₀ → ℝ} (hf : Integrable f P₀) :
    Integrable (fun p : Ωc => f (toΩ₀ p)) Pc := by
  have h : Integrable f (Pc.map toΩ₀) := by rwa [measurePreserving_toΩ₀.map_eq]
  exact (integrable_map_measure h.aestronglyMeasurable measurable_toΩ₀.aemeasurable).mp h

lemma setIntegral_comp_toΩ₀ {f : Ω₀ → ℝ} {S : Set Ω₀} (hS : MeasurableSet S)
    (hf : AEStronglyMeasurable f (P₀.restrict S)) :
    ∫ p in toΩ₀ ⁻¹' S, f (toΩ₀ p) ∂Pc = ∫ p in S, f p ∂P₀ := by
  have hmp : MeasurePreserving toΩ₀ (Pc.restrict (toΩ₀ ⁻¹' S)) (P₀.restrict S) :=
    measurePreserving_toΩ₀.restrict_preimage hS
  rw [← hmp.map_eq, integral_map measurable_toΩ₀.aemeasurable (by rwa [hmp.map_eq])]

lemma condExp_comp_toΩ₀ {f : Ω₀ → ℝ} (hf : Integrable f P₀) (t : ℝ≥0)
    {g : Ω₀ → ℝ} (hg : condExp (F₀ t) P₀ f =ᵐ[P₀] g)
    (hg_sm : StronglyMeasurable[F₀ t] g) (hg_int : Integrable g P₀) :
    condExp (Fc t) Pc (fun p => f (toΩ₀ p)) =ᵐ[Pc] (fun p => g (toΩ₀ p)) := by
  have hg_sm' : StronglyMeasurable[Fc t] (fun p => g (toΩ₀ p)) :=
    hg_sm.comp_measurable (comap_measurable toΩ₀)
  refine (ae_eq_condExp_of_forall_setIntegral_eq (Fc.le t)
    (integrable_comp_toΩ₀ hf)
    (fun _ _ _ => (integrable_comp_toΩ₀ hg_int).integrableOn) ?_
    hg_sm'.aestronglyMeasurable).symm
  rintro S ⟨S₀, hS₀, rfl⟩ _
  have hS₀_meas : MeasurableSet S₀ := F₀.le t S₀ hS₀
  rw [setIntegral_comp_toΩ₀ hS₀_meas hg_int.integrableOn.aestronglyMeasurable,
      setIntegral_comp_toΩ₀ hS₀_meas hf.integrableOn.aestronglyMeasurable]
  calc ∫ p in S₀, g p ∂P₀
      = ∫ p in S₀, condExp (F₀ t) P₀ f p ∂P₀ :=
        setIntegral_congr_ae hS₀_meas (by filter_upwards [hg] with p hp _; exact hp.symm)
    _ = ∫ p in S₀, f p ∂P₀ := setIntegral_condExp (F₀.le t) hf hS₀

lemma Xc_stronglyAdapted : StronglyAdapted Fc Xc := fun t =>
  (X_stronglyAdapted t).comp_measurable (comap_measurable toΩ₀)

lemma Qc_stronglyAdapted : StronglyAdapted Fc Qc := fun t =>
  (Q_stronglyAdapted t).comp_measurable (comap_measurable toΩ₀)

lemma counterexample_martingale :
    OMA.S_mo_297294.ContinuousQuadVarMartingale Pc Fc Xc Qc X_infc Q_infc where
  martingale := ⟨Xc_stronglyAdapted, fun s t hst =>
    condExp_comp_toΩ₀ (X_integrable t) s (X_martingale.2 s t hst)
      (X_stronglyAdapted s) (X_integrable s)⟩
  continuous_X p := by
    unfold Xc X
    exact ((W_continuous (toΩ₀ p).1).comp (continuous_id.min continuous_const)).add
      (continuous_const.mul ((W_continuous (toΩ₀ p).2).comp (continuous_id.sub continuous_const)))
  zero_X p := by
    simp [Xc, X, W_zero]
  integrable_X_inf := integrable_comp_toΩ₀ X_inf_integrable
  tendsto_X p := by
    refine tendsto_atTop_of_eventually_const (i₀ := (2 : ℝ≥0)) fun t ht => ?_
    exact X_eq_X_inf_of_two_le ht (toΩ₀ p)
  closed_X t := condExp_comp_toΩ₀ X_inf_integrable t (X_closed t)
    (X_stronglyAdapted t) (X_integrable t)
  adapted_Q := Qc_stronglyAdapted
  continuous_Q p := by
    unfold Qc Q
    have h1 : Continuous (fun t : ℝ≥0 => min (t : ℝ) 1) :=
      NNReal.continuous_coe.min continuous_const
    have h2 : Continuous (fun t : ℝ≥0 => min ((t - 1 : ℝ≥0) : ℝ) 1) :=
      (NNReal.continuous_coe.comp (continuous_id.sub continuous_const)).min continuous_const
    exact h1.add (continuous_const.mul h2)
  monotone_Q p s t hst := by
    unfold Qc Q
    have h1 : min (s : ℝ) 1 ≤ min (t : ℝ) 1 := min_le_min_right 1 (by exact_mod_cast hst)
    have h2 : min ((s - 1 : ℝ≥0) : ℝ) 1 ≤ min ((t - 1 : ℝ≥0) : ℝ) 1 :=
      min_le_min_right 1 (by exact_mod_cast tsub_le_tsub_right hst 1)
    have h3 : |W 1 (toΩ₀ p).1| * min ((s - 1 : ℝ≥0) : ℝ) 1 ≤ |W 1 (toΩ₀ p).1| * min ((t - 1 : ℝ≥0) : ℝ) 1 :=
      mul_le_mul_of_nonneg_left h2 (abs_nonneg _)
    linarith
  zero_Q p := by
    simp [Qc, Q]
  tendsto_Q p := by
    refine tendsto_atTop_of_eventually_const (i₀ := (2 : ℝ≥0)) fun t ht => ?_
    unfold Qc Q Q_infc Q_inf
    have h1 : (1 : ℝ) ≤ (t : ℝ) := by
      have : (1 : ℝ≥0) ≤ t := le_trans (by norm_num) ht
      exact_mod_cast this
    have h2 : (1 : ℝ) ≤ ((t - 1 : ℝ≥0) : ℝ) := by
      have : (1 : ℝ≥0) ≤ t - 1 := by
        rw [le_tsub_iff_right (le_trans (by norm_num) ht)]
        linarith [show (2 : ℝ≥0) = 1 + 1 by norm_num]
      exact_mod_cast this
    rw [min_eq_right h1, min_eq_right h2, mul_one]
  martingale_sq_sub_Q :=
    ⟨fun t => ((Xc_stronglyAdapted t).pow 2).sub (Qc_stronglyAdapted t), fun s t hst =>
      condExp_comp_toΩ₀ (X_sq_sub_Q_integrable t) s (X_sq_sub_Q_martingale.2 s t hst)
        (((X_stronglyAdapted s).pow 2).sub (Q_stronglyAdapted s))
        (X_sq_sub_Q_integrable s)⟩

lemma counterexample_novikov : OMA.S_mo_297294.SatisfiesNovikov Pc Q_infc :=
  integrable_comp_toΩ₀ novikov_P₀

lemma counterexample_not_bmo : ¬ OMA.S_mo_297294.IsBMOMartingale Pc Fc Xc X_infc := by
  rintro ⟨C, hC⟩
  have hτ : IsStoppingTime Fc (fun _ => ((1 : ℝ≥0) : WithTop ℝ≥0)) :=
    isStoppingTime_const Fc (1 : ℝ≥0)
  have hbound := hC (fun _ => (1 : ℝ≥0)) hτ
  have hmτ : hτ.measurableSpace = Fc 1 := IsStoppingTime.measurableSpace_const Fc (1 : ℝ≥0)
  rw [hmτ] at hbound
  have hdiff_eq : (fun p : Ω₀ => |X_inf p - X 1 p|) =
      fun p => Real.sqrt |W 1 p.1| * |W 1 p.2| := by
    ext p
    simp [X_inf, X, W_zero, abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
  have hdiff_int0 : Integrable (fun p : Ω₀ => |X_inf p - X 1 p|) P₀ := by
    rw [hdiff_eq]
    exact Integrable.mul_prod integrable_sqrt_abs_W1 integrable_abs_W1
  have hdiff_intc : Integrable (fun p : Ωc => |X_infc p - Xc 1 p|) Pc :=
    integrable_comp_toΩ₀ hdiff_int0
  set c₁ : ℝ := ∫ ω, |W 1 ω| ∂P₁
  have hc₁ : 0 < c₁ := pos_integral_abs_W1
  set M : ℝ := max (C / c₁ + 1) 1
  have hM_pos : 0 < M := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hMC : C < M * c₁ := by
    have h1 : C / c₁ + 1 ≤ M := le_max_left _ _
    have h2 : (C / c₁ + 1) * c₁ ≤ M * c₁ := mul_le_mul_of_nonneg_right h1 hc₁.le
    have h3 : (C / c₁ + 1) * c₁ = C + c₁ := by field_simp
    linarith
  let A : Set Ω₁ := {ω | M ^ 2 ≤ |W 1 ω|}
  have hA_FW : MeasurableSet[FW 1] A := by
    have hW1 : Measurable[FW 1] (W 1) :=
      (Filtration.stronglyAdapted_natural (fun u => (W_measurable u).stronglyMeasurable) 1).measurable
    exact measurableSet_le measurable_const (measurable_abs.comp hW1)
  have hA_meas : MeasurableSet A := FW.le 1 A hA_FW
  let S₀ : Set Ω₀ := A ×ˢ Set.univ
  have hS₀_F0 : MeasurableSet[F₀ 1] S₀ := by
    have h1 : MeasurableSet[(FW 1).comap Prod.fst] S₀ := ⟨A, hA_FW, by ext p; simp [S₀]⟩
    have hmin : min (1 : ℝ≥0) 1 = 1 := min_self 1
    show MeasurableSet[(FW (min 1 1)).comap Prod.fst ⊔ (FW (1 - 1)).comap Prod.snd] S₀
    rw [hmin]
    exact MeasurableSpace.le_def.mp le_sup_left S₀ h1
  have hS₀_meas : MeasurableSet S₀ := F₀.le 1 S₀ hS₀_F0
  let Sc : Set Ωc := toΩ₀ ⁻¹' S₀
  have hSc_Fc : MeasurableSet[Fc 1] Sc := ⟨S₀, hS₀_F0, rfl⟩
  have hP1A_pos : 0 < P₁ A := pos_measure_W1_ge (M ^ 2)
  have hP1A_toReal_pos : 0 < (P₁ A).toReal :=
    ENNReal.toReal_pos hP1A_pos.ne' (measure_ne_top P₁ A)
  have hPS_eq : Pc Sc = P₁ A := by
    change P₀ (A ×ˢ Set.univ) = P₁ A
    simp [P₀, Measure.prod_prod]
  have hle_int : ∫ p in Sc, condExp (Fc 1) Pc (fun p' => |X_infc p' - Xc 1 p'|) p ∂Pc ≤
      ∫ _ in Sc, C ∂Pc := by
    refine setIntegral_mono_ae_restrict integrable_condExp.integrableOn
      (integrable_const C).integrableOn ?_
    exact ae_restrict_of_ae hbound
  have hrhs : ∫ _ in Sc, C ∂Pc = (P₁ A).toReal * C := by
    rw [setIntegral_const, smul_eq_mul, Measure.real, hPS_eq]
  have hlhs : ∫ p in Sc, condExp (Fc 1) Pc (fun p' => |X_infc p' - Xc 1 p'|) p ∂Pc =
      (∫ ω in A, Real.sqrt |W 1 ω| ∂P₁) * c₁ := by
    rw [setIntegral_condExp (Fc.le 1) hdiff_intc hSc_Fc]
    change ∫ p in toΩ₀ ⁻¹' S₀, (fun q => |X_inf q - X 1 q|) (toΩ₀ p) ∂Pc = _
    rw [setIntegral_comp_toΩ₀ hS₀_meas hdiff_int0.integrableOn.aestronglyMeasurable, hdiff_eq]
    have h := setIntegral_prod_mul (fun ω => Real.sqrt |W 1 ω|) (fun ω => |W 1 ω|) A Set.univ
      (μ := P₁) (ν := P₁)
    simpa [P₀, S₀, c₁] using h
  have hlower : (P₁ A).toReal * M ≤ ∫ ω in A, Real.sqrt |W 1 ω| ∂P₁ := by
    have hconst : ∫ _ in A, M ∂P₁ = (P₁ A).toReal * M := by
      rw [setIntegral_const, smul_eq_mul, Measure.real]
    rw [← hconst]
    refine setIntegral_mono_on (integrable_const M).integrableOn
      integrable_sqrt_abs_W1.integrableOn hA_meas fun ω hω => ?_
    exact (Real.le_sqrt hM_pos.le (abs_nonneg _)).mpr hω
  have hcomb : (P₁ A).toReal * (M * c₁) ≤ (P₁ A).toReal * C := by
    calc (P₁ A).toReal * (M * c₁)
        = ((P₁ A).toReal * M) * c₁ := by ring
      _ ≤ (∫ ω in A, Real.sqrt |W 1 ω| ∂P₁) * c₁ :=
          mul_le_mul_of_nonneg_right hlower hc₁.le
      _ = ∫ p in Sc, condExp (Fc 1) Pc (fun p' => |X_infc p' - Xc 1 p'|) p ∂Pc := hlhs.symm
      _ ≤ ∫ _ in Sc, C ∂Pc := hle_int
      _ = (P₁ A).toReal * C := hrhs
  have hle_MC : M * c₁ ≤ C := le_of_mul_le_mul_left hcomb hP1A_toReal_pos
  linarith

end MO297294Disproof

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_297294.main) := by
  intro hmain
  exact MO297294Disproof.counterexample_not_bmo
    (hmain MO297294Disproof.Ωc inferInstance MO297294Disproof.Pc MO297294Disproof.Fc
      MO297294Disproof.Xc MO297294Disproof.Qc MO297294Disproof.X_infc MO297294Disproof.Q_infc
      MO297294Disproof.counterexample_martingale MO297294Disproof.counterexample_novikov)
