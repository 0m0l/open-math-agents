import OMAStatements.S_burdzy_concatenated_bounded_brownian_pieces
import Mathlib

/-!
Problem: https://lefttosolve.com/problem/burdzy-concatenated-bounded-brownian-pieces
Upstream: https://sites.math.washington.edu/~burdzy/open_mathjax.php
Credit: @agi2029

The answer is no: independent Brownian pieces of length between `1` and `4` can be glued to a path that is
not a two-sided Brownian motion seen from any random time, even on an extension of the probability space.

Credit for the idea: an AI-generated draft linked from the source page (`ConcatenatedBMs.pdf`, 28 October
2026) already claims a negative answer. The draft itself was not available here. This proof was written from
a short summary of it in a note by Air-crypto on the problem's board (30 November 2026). From that summary
come: two kinds of pieces used in a non-periodic order, a stopping rule that looks at the last unit of the
path, walkers that keep their order and their mean distance and so meet, and the conclusion that a two-sided
Brownian motion cannot contain such a chain. The stopping rule used here, the estimates and the way the
contradiction is reached are different and were worked out separately.

* **Pieces.** A constant piece has length `1`. An active piece started at time `s` ends at the first time
  `u ≥ s + 1` with `w u - w (u - 1) ≥ ℓ`, but not later than `s + 4` (`nxt`).
* **Merging.** Let two walkers read the same path and use the same list of rules. An active step keeps their
  order and, on average, their distance. With positive probability it brings them closer by `1` or together
  (`nxt_merge`). If each active step is followed by enough constant steps, the walkers read a fresh stretch
  of the path at each active step. A concave function of the distance then shows that they meet with
  probability close to `1` (`sep_bound`).
* **Few walkers.** Hence there are finite lists of rules such that the walkers started at all integers end in
  a given unit interval with probability at most `2 / G` (`Hit_small`).
* **Contradiction.** Such lists, for `G = 2, 4, 8, …`, are used one after the other towards time `-∞`.
  Infinitely often the first piece of a list ends where a piece started at an integer time of the recentred
  path would end, so a walker started at an integer reaches the origin of the glued path (`walker`). For a
  two-sided Brownian motion this has probability `0` by the Borel-Cantelli lemma (`two_sided`).
-/

/-! ## Gaussian series -/

namespace Burdzy
open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped BigOperators NNReal ENNReal

/-- tent function -/
noncomputable def tent (x : ℝ) : ℝ := max 0 (min x (1 - x))
noncomputable def clamp (x : ℝ) : ℝ := max 0 (min x 1)
/-- covariance of the Brownian bridge -/
noncomputable def brK (s t : ℝ) : ℝ := min (clamp s) (clamp t) - clamp s * clamp t

lemma brK_rec (s t : ℝ) :
    brK s t = tent s * tent t + (brK (2 * s) (2 * t) + brK (2 * s - 1) (2 * t - 1)) / 2 := by
  have h1 : ∀ x : ℝ, x ≤ 0 → clamp x = 0 := fun x h => by
    simp [clamp, h]
  have h2 : ∀ x : ℝ, 0 ≤ x → x ≤ 1 → clamp x = x := fun x h h' => by
    simp [clamp, h, h']
  have h3 : ∀ x : ℝ, 1 ≤ x → clamp x = 1 := fun x h => by
    simp [clamp, h]
  have t1 : ∀ x : ℝ, x ≤ 0 → tent x = 0 := fun x h => by
    simp [tent, h]
  have t2 : ∀ x : ℝ, 0 ≤ x → x ≤ 1/2 → tent x = x := fun x h h' => by
    rw [tent, min_eq_left (by linarith), max_eq_right h]
  have t3 : ∀ x : ℝ, 1/2 ≤ x → x ≤ 1 → tent x = 1 - x := fun x h h' => by
    rw [tent, min_eq_right (by linarith), max_eq_right (by linarith)]
  have t4 : ∀ x : ℝ, 1 ≤ x → tent x = 0 := fun x h => by
    rw [tent, min_eq_right (by linarith), max_eq_left (by linarith)]
  unfold brK
  rcases le_total s 0 with s0 | s0
  · rw [h1 s s0, h1 (2*s) (by linarith), h1 (2*s-1) (by linarith), t1 s s0]
    have : ∀ x, 0 ≤ clamp x := fun x => le_max_left _ _
    simp [this]
  rcases le_total t 0 with t0 | t0
  · rw [h1 t t0, h1 (2*t) (by linarith), h1 (2*t-1) (by linarith), t1 t t0]
    have : ∀ x, 0 ≤ clamp x := fun x => le_max_left _ _
    simp [this]
  rcases le_total 1 s with s1 | s1
  · rw [h3 s s1, h3 (2*s) (by linarith), h3 (2*s-1) (by linarith), t4 s s1]
    have : ∀ x, clamp x ≤ 1 := fun x => max_le zero_le_one (min_le_right _ _)
    simp [this]
  rcases le_total 1 t with t1' | t1'
  · rw [h3 t t1', h3 (2*t) (by linarith), h3 (2*t-1) (by linarith), t4 t t1']
    have : ∀ x, clamp x ≤ 1 := fun x => max_le zero_le_one (min_le_right _ _)
    simp [this]
  rw [h2 s s0 s1, h2 t t0 t1']
  rcases le_total s (1/2) with a | a <;> rcases le_total t (1/2) with b | b
  · rw [t2 s s0 a, t2 t t0 b, h2 (2*s) (by linarith) (by linarith), h2 (2*t) (by linarith) (by linarith),
      h1 (2*s-1) (by linarith), h1 (2*t-1) (by linarith)]
    rcases le_total s t with h | h
    · rw [min_eq_left h, min_eq_left (by linarith)]; simp; ring
    · rw [min_eq_right h, min_eq_right (by linarith)]; simp; ring
  · rw [t2 s s0 a, t3 t b t1', h2 (2*s) (by linarith) (by linarith), h3 (2*t) (by linarith),
      h1 (2*s-1) (by linarith), h2 (2*t-1) (by linarith) (by linarith), min_eq_left (by linarith),
      min_eq_left (by linarith), min_eq_left (by linarith)]; ring
  · rw [t3 s a s1, t2 t t0 b, h2 (2*t) (by linarith) (by linarith), h3 (2*s) (by linarith),
      h1 (2*t-1) (by linarith), h2 (2*s-1) (by linarith) (by linarith), min_eq_right (by linarith),
      min_eq_right (by linarith), min_eq_right (by linarith)]; ring
  · rw [t3 s a s1, t3 t b t1', h2 (2*s-1) (by linarith) (by linarith),
      h2 (2*t-1) (by linarith) (by linarith),
      h3 (2*s) (by linarith), h3 (2*t) (by linarith)]
    rcases le_total s t with h | h
    · rw [min_eq_left h, min_eq_left (by linarith : 2*s-1 ≤ 2*t-1)]; simp; ring
    · rw [min_eq_right h, min_eq_right (by linarith : 2*t-1 ≤ 2*s-1)]; simp; ring

lemma sum_range_two_mul (f : ℕ → ℝ) (M : ℕ) :
    ∑ k ∈ Finset.range (2 * M), f k = ∑ k ∈ Finset.range M, (f (2 * k) + f (2 * k + 1)) := by
  induction M with
  | zero => simp
  | succ M ih =>
    rw [show 2 * (M + 1) = 2 * M + 1 + 1 by ring, Finset.sum_range_succ, Finset.sum_range_succ, ih,
      Finset.sum_range_succ]; ring

/-- Schauder function -/
noncomputable def sch (p : ℕ × ℕ) (t : ℝ) : ℝ := (√2)⁻¹ ^ p.1 * tent (2 ^ p.1 * t - p.2)

lemma continuous_tent : Continuous tent := by unfold tent; fun_prop
lemma continuous_sch (p : ℕ × ℕ) : Continuous (sch p) := by
  unfold sch; exact continuous_const.mul (continuous_tent.comp (by fun_prop))

lemma brK_expand (s t : ℝ) (N : ℕ) :
    brK s t = ∑ n ∈ Finset.range N, ∑ k ∈ Finset.range (2 ^ n), sch (n, k) s * sch (n, k) t
      + (1/2) ^ N * ∑ k ∈ Finset.range (2 ^ N), brK (2 ^ N * s - k) (2 ^ N * t - k) := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Finset.sum_range_succ, ih, add_assoc]
    congr 1
    rw [pow_succ 2 N, mul_comm (2 ^ N) 2, sum_range_two_mul, Finset.mul_sum, Finset.mul_sum,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [brK_rec]
    have h2 : (√2)⁻¹ ^ N * (√2)⁻¹ ^ N = (1/2:ℝ) ^ N := by
      rw [← mul_pow, ← mul_inv, Real.mul_self_sqrt (by norm_num)]; norm_num
    have e : sch (N, k) s * sch (N, k) t =
        (1/2) ^ N * (tent (2 ^ N * s - k) * tent (2 ^ N * t - k)) := by
      rw [← h2]; simp only [sch]; ring
    rw [e]
    push_cast
    rw [show 2 ^ (N+1) * s - 2 * (k:ℝ) = 2 * (2 ^ N * s - k) by ring,
      show 2 ^ (N+1) * t - 2 * (k:ℝ) = 2 * (2 ^ N * t - k) by ring,
      show 2 ^ (N+1) * s - (2 * (k:ℝ) + 1) = 2 * (2 ^ N * s - k) - 1 by ring,
      show 2 ^ (N+1) * t - (2 * (k:ℝ) + 1) = 2 * (2 ^ N * t - k) - 1 by ring]
    ring

lemma clamp_mem (x : ℝ) : 0 ≤ clamp x ∧ clamp x ≤ 1 :=
  ⟨le_max_left _ _, max_le zero_le_one (min_le_right _ _)⟩

lemma tent_nonneg (x : ℝ) : 0 ≤ tent x := le_max_left _ _

lemma sum_tele (a : ℝ) (M : ℕ) :
    ∑ k ∈ Finset.range M, (clamp (a - k) - clamp (a - k - 1)) ≤ 1 := by
  have : ∑ k ∈ Finset.range M, (clamp (a - k) - clamp (a - k - 1)) = clamp a - clamp (a - M) := by
    induction M with
    | zero => simp
    | succ M ih => rw [Finset.sum_range_succ, ih]; push_cast; rw [sub_add_eq_sub_sub]; ring
  rw [this]; linarith [(clamp_mem a).2, (clamp_mem (a - M)).1]

lemma clamp_diff (y : ℝ) : tent y ≤ clamp y - clamp (y - 1) ∧
    clamp y * (1 - clamp y) ≤ clamp y - clamp (y - 1) := by
  unfold tent clamp
  rcases le_total y 0 with h | h
  · rw [min_eq_left (by linarith), min_eq_left (by linarith), min_eq_left (by linarith), max_eq_left h,
      max_eq_left (by linarith)]; simp
  rcases le_total y 1 with h1 | h1
  · rw [min_eq_left h1, min_eq_left (by linarith : y - 1 ≤ 1), max_eq_right h,
      max_eq_left (by linarith : y - 1 ≤ 0)]
    refine ⟨?_, by nlinarith⟩
    rw [sub_zero]; exact max_le h (min_le_left _ _)
  · rw [min_eq_right h1, min_eq_right (by linarith), max_eq_left (by linarith), max_eq_right zero_le_one]
    have : max 0 (min (y-1) 1) ≤ 1 := max_le zero_le_one (min_le_right _ _)
    constructor <;> linarith

lemma sum_tent_le (a : ℝ) (M : ℕ) : ∑ k ∈ Finset.range M, tent (a - k) ≤ 1 :=
  le_trans (Finset.sum_le_sum fun k _ => (clamp_diff (a - (k:ℝ))).1) (sum_tele a M)

lemma brK_bound (s t : ℝ) : 0 ≤ brK s t ∧ brK s t ≤ clamp s * (1 - clamp s) := by
  have hs := clamp_mem s
  have ht := clamp_mem t
  unfold brK
  rcases le_total (clamp s) (clamp t) with h | h
  · rw [min_eq_left h]; constructor <;> nlinarith
  · rw [min_eq_right h]; constructor <;> nlinarith

lemma cov_tendsto (s t : ℝ) :
    Tendsto (fun N => ∑ n ∈ Finset.range N, ∑ k ∈ Finset.range (2 ^ n), sch (n, k) s * sch (n, k) t)
      atTop (𝓝 (brK s t)) := by
  have h : Tendsto (fun N : ℕ => (1/2:ℝ) ^ N *
      ∑ k ∈ Finset.range (2 ^ N), brK (2 ^ N * s - k) (2 ^ N * t - k)) atTop (𝓝 0) := by
    refine squeeze_zero (fun N => ?_) (fun N => ?_)
      (tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1/2:ℝ)) (by norm_num) (by norm_num))
    · exact mul_nonneg (by positivity) (Finset.sum_nonneg fun k _ => (brK_bound _ _).1)
    · refine mul_le_of_le_one_right (by positivity) (le_trans (Finset.sum_le_sum fun k _ => ?_)
        (sum_tele (2 ^ N * s) (2 ^ N)))
      exact (brK_bound _ _).2.trans (clamp_diff _).2
  have := (tendsto_const_nhds (x := brK s t)).sub h
  rw [sub_zero] at this
  refine this.congr fun N => ?_
  rw [sub_eq_iff_eq_add]; exact brK_expand s t N

end Burdzy

/-! ## Interpolation expansion of Brownian motion -/

namespace Burdzy
open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped BigOperators NNReal ENNReal

abbrev Om1 := ℕ × ℕ → ℝ
noncomputable def P1 : Measure Om1 := Measure.infinitePi fun _ => gaussianReal 0 1
instance : IsProbabilityMeasure P1 := by unfold P1; infer_instance

lemma coord_law (p : ℕ × ℕ) : HasLaw (fun ω : Om1 => ω p) (gaussianReal 0 1) P1 :=
  (measurePreserving_eval_infinitePi (fun _ : ℕ × ℕ => gaussianReal 0 1) p).hasLaw

lemma comb_law (s : Finset (ℕ × ℕ)) (c : ℕ × ℕ → ℝ) :
    HasLaw (fun ω : Om1 => ∑ p ∈ s, c p * ω p) (gaussianReal 0 (∑ p ∈ s, c p ^ 2).toNNReal) P1 := by
  have hind : iIndepFun (fun (p : ℕ × ℕ) (ω : Om1) => c p * ω p) P1 :=
    iIndepFun_infinitePi (P := fun _ : ℕ × ℕ => gaussianReal 0 1) (X := fun p x => c p * x)
      (fun p => by fun_prop)
  have hg : ∀ p, HasGaussianLaw (fun ω : Om1 => c p * ω p) P1 := fun p =>
    (coord_law p).hasGaussianLaw.fun_smul (c p)
  have hmean : ∀ p, ∫ ω : Om1, c p * ω p ∂P1 = 0 := fun p => by
    rw [integral_const_mul, (coord_law p).integral_eq, integral_id_gaussianReal, mul_zero]
  have hvar : ∀ p, Var[fun ω : Om1 => c p * ω p; P1] = c p ^ 2 := fun p => by
    rw [variance_const_mul, (coord_law p).variance_eq, variance_id_gaussianReal]; simp
  have hG : HasGaussianLaw (fun ω : Om1 => ∑ p : s, c p * ω p) P1 :=
    iIndepFun.hasGaussianLaw_fun_sum (X := fun (p : s) (ω : Om1) => c p * ω p) (fun p => hg p)
      (hind.precomp Subtype.val_injective)
  have e : (fun ω : Om1 => ∑ p : s, c p * ω p) = fun ω => ∑ p ∈ s, c p * ω p := by
    funext ω; exact Finset.sum_coe_sort s (fun p => c p * ω p)
  rw [e] at hG
  refine ⟨hG.aemeasurable, ?_⟩
  rw [hG.map_eq_gaussianReal]
  have m : ∫ ω : Om1, ∑ p ∈ s, c p * ω p ∂P1 = 0 := by
    rw [integral_finsetSum _ fun p _ => (hg p).integrable]; simp [hmean]
  have v : Var[fun ω : Om1 => ∑ p ∈ s, c p * ω p; P1] = ∑ p ∈ s, c p ^ 2 := by
    have := IndepFun.variance_sum (μ := P1) (X := fun (p : ℕ × ℕ) (ω : Om1) => c p * ω p) (s := s)
      (fun p _ => (hg p).memLp_two) (fun p _ q _ hpq => hind.indepFun hpq)
    simp only [hvar] at this
    rw [← this]; congr 1; funext ω; simp
  rw [m, v]

lemma limit_law {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {Z : ℕ → Ω → ℝ} {Y : Ω → ℝ} {v : ℕ → ℝ} {w : ℝ}
    (h : ∀ N, HasLaw (Z N) (gaussianReal 0 (v N).toNNReal) P) (hv : Tendsto v atTop (𝓝 w))
    (hY : ∀ᵐ ω ∂P, Tendsto (fun N => Z N ω) atTop (𝓝 (Y ω))) :
    HasLaw Y (gaussianReal 0 w.toNNReal) P := by
  have hm : AEMeasurable Y P := aemeasurable_of_tendsto_metrizable_ae atTop (fun N => (h N).aemeasurable) hY
  refine ⟨hm, ?_⟩
  have := Measure.isProbabilityMeasure_map hm
  refine Measure.ext_of_charFun ?_
  funext t
  have c1 : ∀ N, charFun (P.map (Z N)) t = ∫ ω, Complex.exp (t * Z N ω * Complex.I) ∂P := fun N => by
    rw [charFun_apply_real, integral_map (h N).aemeasurable (by fun_prop)]
  have c2 : charFun (P.map Y) t = ∫ ω, Complex.exp (t * Y ω * Complex.I) ∂P := by
    rw [charFun_apply_real, integral_map hm (by fun_prop)]
  have l1 : Tendsto (fun N => charFun (P.map (Z N)) t) atTop (𝓝 (charFun (P.map Y) t)) := by
    simp only [c1, c2]
    refine tendsto_integral_of_dominated_convergence (fun _ => 1) (fun N => ?_) (integrable_const _)
      (fun N => ae_of_all _ fun ω => ?_) ?_
    · have := (h N).aemeasurable
      exact (AEMeasurable.cexp (by fun_prop)).aestronglyMeasurable
    · rw [← Complex.ofReal_mul, Complex.norm_exp_ofReal_mul_I]
    · filter_upwards [hY] with ω hω
      have hc : Continuous fun y : ℝ => Complex.exp (t * y * Complex.I) := by fun_prop
      exact (hc.tendsto _).comp hω
  have l2 : Tendsto (fun N => charFun (P.map (Z N)) t) atTop
      (𝓝 (charFun (gaussianReal 0 w.toNNReal) t)) := by
    simp only [(h _).map_eq, charFun_gaussianReal]
    have hc : Continuous fun y : ℝ =>
        Complex.exp (t * (0:ℝ) * Complex.I - ((y.toNNReal : ℝ) : ℂ) * t ^ 2 / 2) := by fun_prop
    exact (hc.tendsto _).comp hv
  exact tendsto_nhds_unique l1 l2

/-- level `n` of the Schauder expansion of the bridge -/
noncomputable def lev (n : ℕ) (ω : Om1) (t : ℝ) : ℝ :=
  ∑ k ∈ Finset.range (2 ^ n), sch (n, k) t * ω (n, k)

noncomputable def rr : ℝ := √√2
lemma rr_pos : 0 < rr := by unfold rr; positivity
lemma rr_sq : rr * rr = √2 := Real.mul_self_sqrt (by positivity)
lemma one_lt_rr : 1 < rr := by
  unfold rr; rw [Real.lt_sqrt zero_le_one, one_pow, Real.lt_sqrt zero_le_one]; norm_num

def Good (ω : Om1) : Prop := ∃ C : ℝ, ∀ n, ∀ k < 2 ^ n, |ω (n, k)| ≤ C * rr ^ n

lemma lev_bound {n : ℕ} {ω : Om1} {C : ℝ} (hC : 0 ≤ C) (h : ∀ k < 2 ^ n, |ω (n, k)| ≤ C * rr ^ n)
    (t : ℝ) : ‖lev n ω t‖ ≤ C * rr⁻¹ ^ n := by
  have e : ∀ k ∈ Finset.range (2 ^ n), ‖sch (n, k) t * ω (n, k)‖ ≤
      (C * rr⁻¹ ^ n) * tent (2 ^ n * t - k) := by
    intro k hk
    have h1 := h k (Finset.mem_range.1 hk)
    have h2 := tent_nonneg (2 ^ n * t - k)
    have h3 : (√2)⁻¹ ^ n * rr ^ n = rr⁻¹ ^ n := by
      rw [← rr_sq, ← mul_pow]; congr 1; have := rr_pos.ne'; field_simp
    simp only [sch]
    rw [norm_mul, norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg h2,
      abs_of_nonneg (by positivity : 0 ≤ (√2)⁻¹ ^ n)]
    calc _ ≤ (√2)⁻¹ ^ n * tent (2 ^ n * t - k) * (C * rr ^ n) := by gcongr
      _ = C * ((√2)⁻¹ ^ n * rr ^ n) * tent (2 ^ n * t - k) := by ring
      _ = _ := by rw [h3]
  refine (norm_sum_le _ _).trans ((Finset.sum_le_sum e).trans ?_)
  rw [← Finset.mul_sum]
  have := rr_pos
  exact mul_le_of_le_one_right (by positivity) (sum_tent_le _ _)

lemma continuous_lev (n : ℕ) (ω : Om1) : Continuous (lev n ω) := by
  unfold lev
  exact continuous_finsetSum _ fun k _ => (continuous_sch _).mul continuous_const

lemma summable_rr (C : ℝ) : Summable fun n : ℕ => C * rr⁻¹ ^ n :=
  (summable_geometric_of_lt_one (by have := rr_pos; positivity) (inv_lt_one_of_one_lt₀ one_lt_rr)).mul_left C

/-- the bridge -/
noncomputable def br (ω : Om1) (t : ℝ) : ℝ := ∑' n, lev n ω t

lemma Good.nonneg {ω : Om1} (h : Good ω) : ∃ C : ℝ, 0 ≤ C ∧ ∀ n, ∀ k < 2 ^ n, |ω (n, k)| ≤ C * rr ^ n := by
  obtain ⟨C, hC⟩ := h
  exact ⟨C, by simpa using (abs_nonneg _).trans (hC 0 0 (by simp)), hC⟩

lemma Good.cont {ω : Om1} (h : Good ω) : Continuous (br ω) := by
  obtain ⟨C, hC, h⟩ := h.nonneg
  exact continuous_tsum (continuous_lev · ω) (summable_rr C) fun n t => lev_bound hC (h n) t

lemma Good.tendsto {ω : Om1} (h : Good ω) (t : ℝ) :
    Tendsto (fun N => ∑ n ∈ Finset.range N, lev n ω t) atTop (𝓝 (br ω t)) := by
  obtain ⟨C, hC, h⟩ := h.nonneg
  exact ((summable_rr C).of_norm_bounded fun n => lev_bound hC (h n) t).hasSum.tendsto_sum_nat

lemma br_zero (ω : Om1) : br ω 0 = 0 := by
  have : ∀ n, lev n ω 0 = 0 := fun n => Finset.sum_eq_zero fun k _ => by
    have : tent (2 ^ n * 0 - k) = 0 := by
      rw [tent, max_eq_left]; exact (min_le_left _ _).trans (by simp)
    simp only [sch]; rw [this]; simp
  simp [br, this]

lemma ae_good : ∀ᵐ ω ∂P1, Good ω := by
  set C : ℝ≥0∞ := ∫⁻ x, ENNReal.ofReal (x ^ 8) ∂(gaussianReal 0 1) with hC
  have hCt : C ≠ ∞ := by
    have h : Integrable (fun x : ℝ => x ^ 8) (gaussianReal 0 1) := by
      have := (memLp_id_gaussianReal (μ := 0) (v := 1) 8).integrable_norm_pow (by norm_num)
      refine this.congr (ae_of_all _ fun x => ?_)
      simp only [id, Real.norm_eq_abs]; exact (by decide : Even 8).pow_abs x
    rw [hC, ← ofReal_integral_eq_lintegral_ofReal h (ae_of_all _ fun x => by positivity)]
    exact ENNReal.ofReal_ne_top
  have h1 : ∀ (n k : ℕ), P1 {ω | rr ^ n ≤ |ω (n, k)|} ≤ C / ENNReal.ofReal (4 ^ n) := by
    intro n k
    have e8 : (rr ^ n) ^ 8 = 4 ^ n := by
      have : rr ^ 8 = 4 := by
        have h2 : √2 * √2 = 2 := Real.mul_self_sqrt (by norm_num)
        calc rr ^ 8 = (rr * rr) * (rr * rr) * ((rr * rr) * (rr * rr)) := by ring
          _ = 4 := by rw [rr_sq, h2]; norm_num
      rw [← pow_mul, mul_comm, pow_mul, this]
    calc _ ≤ P1 {ω | ENNReal.ofReal (4 ^ n) ≤ ENNReal.ofReal (ω (n, k) ^ 8)} := by
          refine measure_mono fun ω hω => ENNReal.ofReal_le_ofReal ?_
          rw [← e8, ← (by decide : Even 8).pow_abs (ω (n, k))]
          exact pow_le_pow_left₀ (pow_pos rr_pos n).le hω 8
      _ ≤ (∫⁻ ω, ENNReal.ofReal (ω (n, k) ^ 8) ∂P1) / ENNReal.ofReal (4 ^ n) :=
          meas_ge_le_lintegral_div (Measurable.aemeasurable (by fun_prop)) (by simp) ENNReal.ofReal_ne_top
      _ = _ := by
          congr 1
          rw [hC, ← (coord_law (n, k)).map_eq, lintegral_map (by fun_prop) (by fun_prop)]
  have h2 : ∀ n : ℕ, P1 (⋃ k ∈ Finset.range (2 ^ n), {ω | rr ^ n ≤ |ω (n, k)|}) ≤
      C * ENNReal.ofReal ((1/2) ^ n) := by
    intro n
    refine (measure_biUnion_finset_le _ _).trans ((Finset.sum_le_sum fun k _ => h1 n k).trans ?_)
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, ENNReal.div_eq_inv_mul, ← mul_assoc, mul_comm C]
    gcongr
    rw [← ENNReal.ofReal_inv_of_pos (by positivity), ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity)]
    refine ENNReal.ofReal_le_ofReal (le_of_eq ?_)
    push_cast
    rw [← inv_pow, ← mul_pow]; norm_num
  have h3 : ∑' n, P1 (⋃ k ∈ Finset.range (2 ^ n), {ω | rr ^ n ≤ |ω (n, k)|}) ≠ ∞ := by
    refine ne_top_of_le_ne_top ?_ (ENNReal.tsum_le_tsum h2)
    rw [ENNReal.tsum_mul_left]
    refine ENNReal.mul_ne_top hCt ?_
    exact Summable.tsum_ofReal_ne_top (summable_geometric_of_lt_one (by norm_num) (by norm_num))
  filter_upwards [ae_eventually_notMem h3] with ω hω
  obtain ⟨N, hN⟩ := eventually_atTop.1 hω
  set S : Finset (ℕ × ℕ) := Finset.range N ×ˢ Finset.range (2 ^ N)
  refine ⟨1 + ∑ p ∈ S, |ω p|, fun n k hk => ?_⟩
  have hr : 1 ≤ rr ^ n := one_le_pow₀ one_lt_rr.le
  have hS : 0 ≤ ∑ p ∈ S, |ω p| := Finset.sum_nonneg fun _ _ => abs_nonneg _
  by_cases hn : N ≤ n
  · have := hN n hn
    simp only [mem_iUnion, Finset.mem_range, not_exists] at this
    have := this k hk
    simp only [mem_ofPred_eq, not_le] at this
    nlinarith
  · push Not at hn
    have : |ω (n, k)| ≤ ∑ p ∈ S, |ω p| :=
      Finset.single_le_sum (f := fun p => |ω p|) (fun _ _ => abs_nonneg _)
        (Finset.mem_product.2 ⟨Finset.mem_range.2 hn, Finset.mem_range.2
          (hk.trans_le (Nat.pow_le_pow_right (by norm_num) hn.le))⟩)
    nlinarith

/-- finite linear combinations of the bridge are centred Gaussian with the right variance -/
lemma comb_br {ι : Type*} (I : Finset ι) (c x : ι → ℝ) :
    HasLaw (fun ω => ∑ i ∈ I, c i * br ω (x i))
      (gaussianReal 0 (∑ i ∈ I, ∑ j ∈ I, c i * c j * brK (x i) (x j)).toNNReal) P1 := by
  let S : ℕ → Finset (ℕ × ℕ) := fun N => (Finset.range N).biUnion fun n =>
    (Finset.range (2 ^ n)).map ⟨fun k => (n, k), fun a b h => (Prod.mk.inj h).2⟩
  have hS : ∀ (N : ℕ) (f : ℕ × ℕ → ℝ), ∑ p ∈ S N, f p =
      ∑ n ∈ Finset.range N, ∑ k ∈ Finset.range (2 ^ n), f (n, k) := by
    intro N f
    rw [Finset.sum_biUnion]
    · exact Finset.sum_congr rfl fun n _ => Finset.sum_map _ _ _
    · intro a _ b _ hab
      simp only [Function.onFun, Finset.disjoint_left, Finset.mem_map]
      rintro p ⟨k, _, rfl⟩ ⟨k', _, h⟩
      exact hab (Prod.mk.inj h).1.symm
  refine limit_law (Z := fun N ω => ∑ p ∈ S N, (∑ i ∈ I, c i * sch p (x i)) * ω p)
    (v := fun N => ∑ p ∈ S N, (∑ i ∈ I, c i * sch p (x i)) ^ 2)
    (fun N => comb_law (S N) _) ?_ ?_
  · have h := tendsto_finsetSum (a := fun i => ∑ j ∈ I, c i * c j * brK (x i) (x j)) I fun i _ =>
      tendsto_finsetSum (a := fun j => c i * c j * brK (x i) (x j)) I fun j _ =>
        (cov_tendsto (x i) (x j)).const_mul (c i * c j)
    refine h.congr fun N => ?_
    have e : ∀ i j, ∑ n ∈ Finset.range N, ∑ k ∈ Finset.range (2 ^ n), sch (n, k) (x i) * sch (n, k) (x j)
        = ∑ p ∈ S N, sch p (x i) * sch p (x j) :=
      fun i j => (hS N (fun p => sch p (x i) * sch p (x j))).symm
    simp only [e, Finset.mul_sum]
    rw [Finset.sum_congr rfl fun i _ => Finset.sum_comm, Finset.sum_comm]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [sq, Finset.sum_mul_sum]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  · filter_upwards [ae_good] with ω hω
    have h := tendsto_finsetSum (a := fun i => c i * br ω (x i)) I fun i _ =>
      (hω.tendsto (x i)).const_mul (c i)
    refine h.congr fun N => ?_
    have e : ∀ i, ∑ n ∈ Finset.range N, lev n ω (x i) = ∑ p ∈ S N, sch p (x i) * ω p :=
      fun i => (hS N (fun p => sch p (x i) * ω p)).symm
    simp only [e, Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun i _ => by ring

end Burdzy

/-! ## Brownian motion with continuous paths -/

namespace Burdzy
open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped BigOperators NNReal ENNReal
noncomputable instance : DecidablePred Good := Classical.decPred _

/-- Brownian motion with everywhere continuous paths, started at `0`. -/
noncomputable def bm (t : ℝ≥0) (ω : Om1) : ℝ :=
  if Good ω then (1 + (t:ℝ)) * br ω (t / (1 + t)) else 0

lemma bm_cont (ω : Om1) : Continuous (bm · ω) := by
  unfold bm
  split_ifs with h
  · have h1 : Continuous fun t : ℝ≥0 => (t:ℝ) / (1 + t) :=
      Continuous.div (by fun_prop) (by fun_prop) fun t => by positivity
    exact (by fun_prop : Continuous fun t : ℝ≥0 => 1 + (t:ℝ)).mul (h.cont.comp h1)
  · exact continuous_const

lemma bm_zero (ω : Om1) : bm 0 ω = 0 := by
  unfold bm; split_ifs <;> simp [br_zero]

lemma measurableSet_good : MeasurableSet {ω | Good ω} := by
  have : {ω | Good ω} = ⋃ C : ℕ, ⋂ n : ℕ, ⋂ k ∈ Finset.range (2 ^ n), {ω : Om1 | |ω (n, k)| ≤ C * rr ^ n} := by
    ext ω
    simp only [mem_ofPred_eq, mem_iUnion, mem_iInter, Finset.mem_range]
    constructor
    · rintro ⟨C, hC⟩
      obtain ⟨N, hN⟩ := exists_nat_ge C
      exact ⟨N, fun n k hk => (hC n k hk).trans (by have := rr_pos; gcongr)⟩
    · rintro ⟨N, hN⟩; exact ⟨N, hN⟩
  rw [this]
  refine MeasurableSet.iUnion fun C => MeasurableSet.iInter fun n => Finset.measurableSet_biInter _ fun k _ => ?_
  exact measurableSet_le (by fun_prop) measurable_const

lemma measurable_lev (n : ℕ) (t : ℝ) : Measurable fun ω => lev n ω t := by
  unfold lev; exact Finset.measurable_sum _ fun k _ => by fun_prop

lemma measurable_bm (t : ℝ≥0) : Measurable (bm t) := by
  have h : ∀ N : ℕ, Measurable fun ω => if Good ω then
      (1 + (t:ℝ)) * ∑ n ∈ Finset.range N, lev n ω (t / (1 + t)) else 0 := fun N =>
    Measurable.ite measurableSet_good
      ((Finset.measurable_sum _ fun n _ => measurable_lev n _).const_mul _) measurable_const
  refine measurable_of_tendsto_metrizable h (tendsto_pi_nhds.2 fun ω => ?_)
  unfold bm
  split_ifs with hω
  · exact (hω.tendsto _).const_mul _
  · exact tendsto_const_nhds

lemma bm_comb (I : Finset ℝ≥0) (c : ℝ≥0 → ℝ) :
    HasLaw (fun ω => ∑ t ∈ I, c t * bm t ω)
      (gaussianReal 0 (∑ s ∈ I, ∑ t ∈ I, c s * c t * min (s:ℝ) t).toNNReal) P1 := by
  have h := comb_br I (fun t => c t * (1 + t)) (fun t => (t:ℝ) / (1 + t))
  have e : ∑ s ∈ I, ∑ t ∈ I, c s * c t * min (s:ℝ) t =
      ∑ s ∈ I, ∑ t ∈ I, (c s * (1 + s)) * (c t * (1 + t)) * brK ((s:ℝ) / (1 + s)) ((t:ℝ) / (1 + t)) := by
    refine Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun t _ => ?_
    have cl : ∀ r : ℝ≥0, clamp ((r:ℝ) / (1 + r)) = (r:ℝ) / (1 + r) := fun r => by
      have h0 : 0 ≤ (r:ℝ) / (1 + r) := by positivity
      have h1 : (r:ℝ) / (1 + r) ≤ 1 := by rw [div_le_one (by positivity)]; linarith
      rw [clamp, min_eq_left h1, max_eq_right h0]
    unfold brK
    rw [cl, cl]
    have hs : (0:ℝ) < 1 + s := by positivity
    have ht : (0:ℝ) < 1 + t := by positivity
    rcases le_total (s:ℝ) t with hst | hst
    · have : (s:ℝ) / (1 + s) ≤ t / (1 + t) := by
        rw [div_le_div_iff₀ hs ht]; nlinarith
      rw [min_eq_left hst, min_eq_left this]; field_simp; ring
    · have : (t:ℝ) / (1 + t) ≤ s / (1 + s) := by
        rw [div_le_div_iff₀ ht hs]; nlinarith
      rw [min_eq_right hst, min_eq_right this]; field_simp; ring
  rw [e]
  refine h.congr ?_
  filter_upwards [ae_good] with ω hω
  refine Finset.sum_congr rfl fun t _ => ?_
  simp only [bm, if_pos hω]; ring

theorem bm_pre : IsPreBrownianReal bm P1 := by
  have hl : ∀ t, HasLaw (bm t) (gaussianReal 0 t) P1 := fun t => by
    have := bm_comb {t} (fun _ => 1)
    simpa using this
  have h2 : ∀ s t, HasLaw (fun ω => bm s ω + bm t ω) (gaussianReal 0 (s + t + 2 * min s t)) P1 := by
    intro s t
    rcases eq_or_ne s t with rfl | hst
    · have := bm_comb {s} (fun _ => 2)
      simp only [Finset.sum_singleton, min_self] at this
      convert this using 1
      · funext ω; ring
      · congr 1
        rw [← NNReal.coe_inj, Real.coe_toNNReal _ (by positivity)]; push_cast; rw [min_self]; ring
    · have := bm_comb {s, t} (fun _ => 1)
      simp only [Finset.sum_pair hst, one_mul, min_self] at this
      convert this using 1
      congr 1
      rw [← NNReal.coe_inj, Real.coe_toNNReal _ (by positivity)]; push_cast
      rw [min_comm (t:ℝ) s]; ring
  refine IsGaussianProcess.isPreBrownianReal_of_covariance ⟨fun I => ⟨?_⟩⟩ (fun t => ?_) (fun s t hst => ?_)
  · have hm : Measurable fun ω => I.restrict (bm · ω) := measurable_pi_lambda _ fun i => measurable_bm _
    refine isGaussian_of_map_eq_gaussianReal fun L => ?_
    let c : ℝ≥0 → ℝ := fun t => if h : t ∈ I then L (Pi.single ⟨t, h⟩ 1) else 0
    have := bm_comb I c
    refine ⟨0, (∑ s ∈ I, ∑ t ∈ I, c s * c t * min (s:ℝ) t).toNNReal, ?_⟩
    rw [Measure.map_map L.measurable hm, ← this.map_eq]
    congr 1
    funext ω
    simp only [Function.comp]
    conv_lhs => rw [← Finset.univ_sum_single (I.restrict (bm · ω)), map_sum]
    rw [← Finset.sum_coe_sort I]
    refine Finset.sum_congr rfl fun t _ => ?_
    have : (Pi.single t (I.restrict (bm · ω) t) : I → ℝ) = (bm t ω) • Pi.single t 1 := by
      rw [← Pi.single_smul]; simp
    rw [this, map_smul, smul_eq_mul, mul_comm]
    simp [c]
  · rw [(hl t).integral_eq, integral_id_gaussianReal]
  · have v1 := variance_add (μ := P1) (X := bm s) (Y := bm t) (hl s).hasGaussianLaw.memLp_two
      (hl t).hasGaussianLaw.memLp_two
    have e1 : Var[bm s + bm t; P1] = _ := (h2 s t).variance_eq
    rw [e1, (hl s).variance_eq, (hl t).variance_eq, variance_id_gaussianReal, variance_id_gaussianReal,
      variance_id_gaussianReal, min_eq_left hst] at v1
    push_cast at v1; linarith

end Burdzy

/-! ## The stopping rule -/

namespace Glue
open Set Filter Topology MeasureTheory
open scoped NNReal ENNReal

/-- The increment of the path over the unit window ending at `u`. -/
def Y (w : ℝ → ℝ) (u : ℝ) : ℝ := w u - w (u - 1)

/-- Times at which an active piece started at `s` may stop. -/
def Z (ℓ : ℝ) (w : ℝ → ℝ) (s : ℝ) : Set ℝ := {u | s + 1 ≤ u ∧ ℓ ≤ Y w u} ∪ {s + 4}

/-- End of an active piece started at `s`: first time after `s + 1` at which the unit-window
increment is at least `ℓ`, but not later than `s + 4`. -/
noncomputable def nxt (ℓ : ℝ) (w : ℝ → ℝ) (s : ℝ) : ℝ := sInf (Z ℓ w s)

variable {ℓ : ℝ} {w w' : ℝ → ℝ} {s x y : ℝ}

lemma Z_ge {u : ℝ} (h : u ∈ Z ℓ w s) : s + 1 ≤ u := by
  rcases h with h | h
  · exact h.1
  · rw [mem_singleton_iff.1 h]; linarith

lemma Z_bdd : BddBelow (Z ℓ w s) := ⟨s + 1, fun _ h => Z_ge h⟩
lemma Z_four : s + 4 ∈ Z ℓ w s := Or.inr rfl
lemma nxt_le_of {u : ℝ} (h : u ∈ Z ℓ w s) : nxt ℓ w s ≤ u := csInf_le Z_bdd h
lemma nxt_ge : s + 1 ≤ nxt ℓ w s := le_csInf ⟨_, Z_four⟩ fun _ h => Z_ge h
lemma nxt_le : nxt ℓ w s ≤ s + 4 := nxt_le_of Z_four

lemma nxt_mono (h : x ≤ y) : nxt ℓ w x ≤ nxt ℓ w y := by
  refine le_csInf ⟨_, Z_four⟩ fun v hv => ?_
  rcases hv with hv | hv
  · exact nxt_le_of (Or.inl ⟨by linarith [hv.1], hv.2⟩)
  · rw [mem_singleton_iff.1 hv]; linarith [nxt_le (ℓ := ℓ) (w := w) (s := x)]

lemma cont_Y (hw : Continuous w) : Continuous (Y w) := by unfold Y; fun_prop

lemma nxt_mem (hw : Continuous w) : nxt ℓ w s ∈ Z ℓ w s := by
  refine IsClosed.csInf_mem ?_ ⟨_, Z_four⟩ Z_bdd
  refine IsClosed.union ?_ isClosed_singleton
  exact (isClosed_le continuous_const continuous_id).inter (isClosed_le continuous_const (cont_Y hw))

lemma nxt_hit (hw : Continuous w) (h : nxt ℓ w s < s + 4) : s + 1 ≤ nxt ℓ w s ∧ ℓ ≤ Y w (nxt ℓ w s) := by
  rcases nxt_mem (ℓ := ℓ) (s := s) hw with h' | h'
  · exact h'
  · exact absurd (mem_singleton_iff.1 h') h.ne

/-- Shift covariance. Only times after `s` matter. -/
lemma nxt_shift (a c : ℝ) (h : ∀ u, s ≤ u → w' u = w (a + u) - c) : nxt ℓ w' s = nxt ℓ w (a + s) - a := by
  have e : ∀ u, u ∈ Z ℓ w' s ↔ a + u ∈ Z ℓ w (a + s) := fun u => by
    unfold Z
    simp only [mem_union, mem_ofPred_eq, mem_singleton_iff]
    refine or_congr ⟨fun ⟨h1, h2⟩ => ⟨by linarith, ?_⟩, fun ⟨h1, h2⟩ => ⟨by linarith, ?_⟩⟩
      ⟨fun h => by linarith, fun h => by linarith⟩
    · unfold Y at h2 ⊢; rw [h _ (by linarith), h _ (by linarith)] at h2
      rw [show a + u - 1 = a + (u - 1) by ring]; linarith
    · unfold Y at h2 ⊢; rw [h _ (by linarith), h _ (by linarith)]
      rw [show a + u - 1 = a + (u - 1) by ring] at h2; linarith
  refine le_antisymm ?_ ?_
  · rw [le_sub_iff_add_le]
    refine le_csInf ⟨_, Z_four⟩ fun v hv => ?_
    have := nxt_le_of ((e (v - a)).2 (by rwa [add_sub_cancel]))
    linarith
  · refine le_csInf ⟨_, Z_four⟩ fun v hv => ?_
    have := nxt_le_of ((e v).1 hv); linarith

/-- The stopping time only depends on the path up to that time. -/
lemma nxt_local (hw : Continuous w) (h : ∀ u, s ≤ u → u ≤ nxt ℓ w s → w' u - w' s = w u - w s)
    (hw' : Continuous w') : nxt ℓ w' s = nxt ℓ w s := by
  have hY : ∀ u, s + 1 ≤ u → u ≤ nxt ℓ w s → Y w' u = Y w u := fun u h1 h2 => by
    unfold Y; linarith [h u (by linarith) h2, h (u - 1) (by linarith) (by linarith)]
  have a : nxt ℓ w' s ≤ nxt ℓ w s := by
    rcases nxt_mem (ℓ := ℓ) (s := s) hw with h' | h'
    · exact nxt_le_of (Or.inl ⟨h'.1, by rw [hY _ h'.1 le_rfl]; exact h'.2⟩)
    · rw [mem_singleton_iff.1 h']; exact nxt_le
  refine le_antisymm a ?_
  rcases nxt_mem (ℓ := ℓ) (s := s) hw' with h' | h'
  · exact nxt_le_of (Or.inl ⟨h'.1, by rw [← hY _ h'.1 a]; exact h'.2⟩)
  · rw [mem_singleton_iff.1 h']; exact nxt_le

/-- A piece that stops strictly between `s + 2` and `s + 4` ends where a piece started at an
integer time ends. -/
lemma nxt_int (hw : Continuous w) (h2 : s + 2 ≤ nxt ℓ w s) (h4 : nxt ℓ w s < s + 4) :
    nxt ℓ w (⌈s⌉ : ℤ) = nxt ℓ w s := by
  have c1 := Int.le_ceil s
  have c2 := Int.ceil_lt_add_one s
  refine le_antisymm ?_ (nxt_mono c1)
  exact nxt_le_of (Or.inl ⟨by linarith, (nxt_hit hw h4).2⟩)

/-- On the event below the distance of two walkers drops by one, or they meet. -/
lemma nxt_merge (hw : Continuous w) (hxy : x ≤ y) {n : ℕ} (hn : y - x + 1 ≤ n) (hn' : (n:ℝ) < y - x + 2)
    (hq : ∀ u, x + 1 ≤ u → u ≤ x + n → Y w u < ℓ) (hj : ℓ ≤ Y w (x + n + 1)) :
    nxt ℓ w y - nxt ℓ w x ≤ max (y - x - 1) 0 := by
  have h1 : nxt ℓ w y ≤ x + n + 1 := nxt_le_of (Or.inl ⟨by linarith, hj⟩)
  rcases nxt_mem (ℓ := ℓ) (s := x) hw with h' | h'
  · refine le_max_of_le_right (sub_nonpos.2 (nxt_le_of (Or.inl ⟨?_, h'.2⟩)))
    by_contra hc
    exact absurd h'.2 (not_le.2 (hq _ h'.1 (by linarith)))
  · rw [mem_singleton_iff.1 h']; exact le_max_of_le_left (by linarith)

end Glue

/-! ## Lists of rules, path space, measurability -/

namespace Glue
open Set Filter Topology MeasureTheory
open scoped NNReal ENNReal
variable {ℓ : ℝ} {w w' : ℝ → ℝ} {s x y : ℝ}

/-- Increments over unit windows are small if the path moves little during each unit piece. -/
lemma Y_small {n : ℕ} (h : ∀ i < n, ∀ t, 0 ≤ t → t ≤ 1 → |w (x + i + t) - w (x + i)| < ℓ / 3)
    {u : ℝ} (h1 : x + 1 ≤ u) (h2 : u ≤ x + n) : Y w u < ℓ := by
  obtain ⟨i, t, hi, t0, t1, rfl⟩ : ∃ (i : ℕ) (t : ℝ), i + 1 < n + 1 ∧ 0 ≤ t ∧ t ≤ 1 ∧ u = x + i + t := by
    have hn : 1 ≤ n := by
      have : (1:ℝ) ≤ n := by linarith
      exact_mod_cast this
    obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' hn
    push_cast at h2
    by_cases hc : u ≤ x + n
    · have h0 : 0 ≤ u - x := by linarith
      have hf := Nat.floor_le h0
      have hl := Nat.lt_floor_add_one (u - x)
      refine ⟨⌊u - x⌋₊, u - x - ⌊u - x⌋₊, ?_, by linarith, by linarith, by ring⟩
      have : (⌊u - x⌋₊ : ℝ) ≤ n := by linarith
      have : ⌊u - x⌋₊ ≤ n := by exact_mod_cast this
      omega
    · exact ⟨n, u - x - n, by omega, by linarith [not_le.1 hc], by linarith, by ring⟩
  rcases Nat.eq_zero_or_pos i with rfl | hi0
  · have ht : t = 1 := by push_cast at h1; linarith
    subst ht
    have a := h 0 (by omega) 1 zero_le_one le_rfl
    have b := abs_lt.1 a
    unfold Y
    rw [show x + ((0:ℕ):ℝ) + 1 - 1 = x + ((0:ℕ):ℝ) by ring]
    have pos : 0 < ℓ / 3 := (abs_nonneg _).trans_lt a
    have b2 := b.2
    generalize w (x + ((0:ℕ):ℝ) + 1) - w (x + ((0:ℕ):ℝ)) = z at b2 ⊢
    linarith
  · obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' hi0
    have a := abs_lt.1 (h (j + 1) (by omega) t t0 t1)
    have b := abs_lt.1 (h j (by omega) 1 zero_le_one le_rfl)
    have c := abs_lt.1 (h j (by omega) t t0 t1)
    unfold Y
    push_cast at a ⊢
    rw [show x + (j + 1) + t - 1 = x + (j:ℝ) + t by ring]
    rw [show x + (j:ℝ) + 1 = x + (j + 1) by ring] at b
    linarith

/-- One piece: active (`true`) or of constant length one (`false`). -/
noncomputable def step (ℓ : ℝ) (w : ℝ → ℝ) (s : ℝ) (b : Bool) : ℝ := if b then nxt ℓ w s else s + 1

/-- End point after the pieces listed in `l`. -/
noncomputable def run (ℓ : ℝ) (l : List Bool) (w : ℝ → ℝ) (s : ℝ) : ℝ := l.foldl (step ℓ w) s

lemma step_ge (b : Bool) : s + 1 ≤ step ℓ w s b := by
  unfold step; split_ifs
  · exact nxt_ge
  · exact le_rfl
lemma step_le (b : Bool) : step ℓ w s b ≤ s + 4 := by
  unfold step; split_ifs
  · exact nxt_le
  · linarith
lemma step_mono (b : Bool) (h : x ≤ y) : step ℓ w x b ≤ step ℓ w y b := by
  unfold step; split_ifs
  · exact nxt_mono h
  · linarith

@[simp] lemma run_nil : run ℓ [] w s = s := rfl
@[simp] lemma run_cons (b : Bool) (l : List Bool) : run ℓ (b :: l) w s = run ℓ l w (step ℓ w s b) := rfl
lemma run_append (l l' : List Bool) : run ℓ (l ++ l') w s = run ℓ l' w (run ℓ l w s) := by
  unfold run; rw [List.foldl_append]

lemma run_false (m : ℕ) : run ℓ (List.replicate m false) w s = s + m := by
  induction m generalizing s with
  | zero => simp
  | succ m ih => rw [List.replicate_succ, run_cons, ih]; simp [step]; ring

lemma run_ge (l : List Bool) : s + l.length ≤ run ℓ l w s := by
  induction l generalizing s with
  | nil => simp
  | cons b l ih =>
    rw [run_cons, List.length_cons]; push_cast
    linarith [ih (s := step ℓ w s b), step_ge (ℓ := ℓ) (w := w) (s := s) b]

lemma run_le (l : List Bool) : run ℓ l w s ≤ s + 4 * l.length := by
  induction l generalizing s with
  | nil => simp
  | cons b l ih =>
    rw [run_cons, List.length_cons]; push_cast
    linarith [ih (s := step ℓ w s b), step_le (ℓ := ℓ) (w := w) (s := s) b]

lemma run_mono (l : List Bool) (h : x ≤ y) : run ℓ l w x ≤ run ℓ l w y := by
  induction l generalizing x y with
  | nil => simpa
  | cons b l ih => exact ih (step_mono b h)

lemma step_shift {s₀ : ℝ} (a c : ℝ) (h : ∀ u, s₀ ≤ u → w' u = w (a + u) - c) (hs : s₀ ≤ s) (b : Bool) :
    step ℓ w' s b = step ℓ w (a + s) b - a := by
  unfold step; split_ifs
  · exact nxt_shift a c fun u hu => h u (hs.trans hu)
  · ring

lemma run_shift {s₀ : ℝ} (a c : ℝ) (h : ∀ u, s₀ ≤ u → w' u = w (a + u) - c) (hs : s₀ ≤ s) (l : List Bool) :
    run ℓ l w' s = run ℓ l w (a + s) - a := by
  induction l generalizing s with
  | nil => simp
  | cons b l ih =>
    rw [run_cons, run_cons, ih (by linarith [step_ge (ℓ := ℓ) (w := w') (s := s) b]),
      step_shift a c h hs b]
    congr 2; ring

/-- Continuous real paths on `[0, ∞)`. -/
abbrev P : Type := {w : ℝ≥0 → ℝ // Continuous w}

/-- Extension to the whole line, constant before `0`. -/
def ext (w : P) (t : ℝ) : ℝ := w.1 t.toNNReal
def shift (r : ℝ≥0) (w : P) : P :=
  ⟨fun u => w.1 (r + u) - w.1 r, (w.2.comp (by fun_prop)).sub continuous_const⟩
def stp (r : ℝ≥0) (w : P) : P := ⟨fun u => w.1 (min u r), w.2.comp (by fun_prop)⟩

lemma ext_cont (w : P) : Continuous (ext w) := w.2.comp continuous_real_toNNReal

lemma ext_shift (r : ℝ≥0) (w : P) (u : ℝ) (hu : 0 ≤ u) : ext (shift r w) u = ext w (r + u) - w.1 r := by
  show w.1 (r + u.toNNReal) - w.1 r = w.1 ((r:ℝ) + u).toNNReal - w.1 r
  rw [Real.toNNReal_add (NNReal.coe_nonneg r) hu, Real.toNNReal_coe]

lemma ext_stp (r : ℝ≥0) (w : P) (u : ℝ) (hu : u ≤ r) : ext (stp r w) u = ext w u := by
  show w.1 (min u.toNNReal r) = w.1 u.toNNReal
  rw [min_eq_left]; exact Real.toNNReal_le_iff_le_coe.2 hu

lemma measurable_P {Ω : Type*} [MeasurableSpace Ω] {f : Ω → P} (h : ∀ t, Measurable fun ω => (f ω).1 t) :
    Measurable f := Measurable.subtype_mk (h := fun ω => (f ω).2) (measurable_pi_lambda _ h)

lemma measurable_ev (t : ℝ≥0) : Measurable fun w : P => w.1 t :=
  (measurable_pi_apply t).comp measurable_subtype_coe

lemma measurable_shift (r : ℝ≥0) : Measurable (shift r) :=
  measurable_P fun _ => (measurable_ev _).sub (measurable_ev _)
lemma measurable_stp (r : ℝ≥0) : Measurable (stp r) := measurable_P fun _ => measurable_ev _

lemma measurable_ext : Measurable fun p : P × ℝ => ext p.1 p.2 := by
  have h : Measurable (Function.uncurry fun (t : ℝ) (w : P) => ext w t) :=
    measurable_uncurry_of_continuous_of_measurable (fun w => ext_cont w) fun t => measurable_ev _
  exact h.comp measurable_swap

lemma nxt_le_iff (hw : Continuous w) (c : ℝ) : nxt ℓ w s ≤ c ↔ s + 4 ≤ c ∨ (s + 1 ≤ c ∧ ∀ n : ℕ, ∃ q : ℚ,
    ℓ - 1 / ((n:ℝ) + 1) < Y w (s + 1 + max 0 (min (q:ℝ) 1) * (c - s - 1))) := by
  have hY := cont_Y hw
  constructor
  · intro h
    by_cases h4 : s + 4 ≤ c
    · exact Or.inl h4
    · refine Or.inr ⟨nxt_ge.trans h, fun n => ?_⟩
      obtain ⟨a, b⟩ := nxt_hit (ℓ := ℓ) (s := s) hw (by linarith)
      set v := nxt ℓ w s
      have hcont : Continuous fun q : ℝ => Y w (s + 1 + max 0 (min q 1) * (c - s - 1)) :=
        hY.comp (by fun_prop)
      have hopen := hcont.isOpen_preimage _ (isOpen_Ioi (a := ℓ - 1 / ((n:ℝ) + 1)))
      have hp : (0:ℝ) < 1 / ((n:ℝ) + 1) := by positivity
      obtain ⟨q, hq⟩ := Rat.denseRange_cast (𝕜 := ℝ) |>.exists_mem_open hopen
        ⟨(v - s - 1) / (c - s - 1), by
          rw [mem_preimage, mem_Ioi]
          have e : s + 1 + max 0 (min ((v - s - 1) / (c - s - 1)) 1) * (c - s - 1) = v := by
            rcases eq_or_lt_of_le (a.trans h) with h0 | h0
            · have : c - s - 1 = 0 := by linarith
              rw [this, mul_zero]; linarith
            · have h1 : 0 < c - s - 1 := by linarith
              rw [min_eq_left ((div_le_one h1).2 (by linarith)), max_eq_right (div_nonneg (by linarith) h1.le),
                div_mul_cancel₀ _ h1.ne']; ring
          rw [e]; linarith⟩
      exact ⟨q, hq⟩
  · rintro (h | ⟨h, H⟩)
    · exact nxt_le.trans h
    · obtain ⟨v, hv, hm⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.2 h) hY.continuousOn
      refine (nxt_le_of (Or.inl ⟨hv.1, ?_⟩)).trans hv.2
      refine le_of_forall_pos_lt_add fun ε hε => ?_
      obtain ⟨n, hn⟩ := exists_nat_one_div_lt hε
      obtain ⟨q, hq⟩ := H n
      have a : 0 ≤ max 0 (min (q:ℝ) 1) := le_max_left _ _
      have b : max 0 (min (q:ℝ) 1) ≤ 1 := max_le zero_le_one (min_le_right _ _)
      have := hm (show s + 1 + max 0 (min (q:ℝ) 1) * (c - s - 1) ∈ Icc (s + 1) c from
        ⟨by nlinarith, by nlinarith⟩)
      simp only [mem_ofPred_eq] at this
      linarith

lemma measurable_Y : Measurable fun p : P × ℝ => Y (ext p.1) p.2 := by
  unfold Y
  exact measurable_ext.sub (measurable_ext.comp (measurable_fst.prodMk (measurable_snd.sub_const 1)))

lemma measurable_nxt : Measurable fun p : P × ℝ => nxt ℓ (ext p.1) p.2 := by
  refine measurable_of_Iic fun c => ?_
  have e : (fun p : P × ℝ => nxt ℓ (ext p.1) p.2) ⁻¹' Iic c = {p | p.2 + 4 ≤ c} ∪ ({p | p.2 + 1 ≤ c} ∩
      ⋂ n : ℕ, ⋃ q : ℚ, {p | ℓ - 1 / ((n:ℝ) + 1) <
        Y (ext p.1) (p.2 + 1 + max 0 (min (q:ℝ) 1) * (c - p.2 - 1))}) := by
    ext p
    simp only [mem_preimage, mem_Iic, nxt_le_iff (ext_cont p.1), mem_union, mem_inter_iff, mem_ofPred_eq,
      mem_iInter, mem_iUnion]
  rw [e]
  refine (measurableSet_le (by fun_prop) measurable_const).union
    ((measurableSet_le (by fun_prop) measurable_const).inter (.iInter fun n => .iUnion fun q => ?_))
  have hm : Measurable fun p : P × ℝ => p.2 + 1 + max 0 (min (q:ℝ) 1) * (c - p.2 - 1) := by fun_prop
  exact measurableSet_lt measurable_const (measurable_Y.comp (measurable_fst.prodMk hm))

lemma measurable_step (b : Bool) : Measurable fun p : P × ℝ => step ℓ (ext p.1) p.2 b := by
  cases b
  · simpa [step] using measurable_snd.add_const (1:ℝ)
  · simpa [step] using measurable_nxt

lemma measurable_run (l : List Bool) : Measurable fun p : P × ℝ => run ℓ l (ext p.1) p.2 := by
  induction l with
  | nil => exact measurable_snd
  | cons b l ih => exact ih.comp (measurable_fst.prodMk (measurable_step b))
end Glue

/-! ## Wiener measure and the Markov property -/

namespace Glue
open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal
open Burdzy (Om1 P1 bm bm_pre bm_cont measurable_bm)

/-- Brownian motion as a random continuous path. -/
noncomputable def bmP (ω : Om1) : P := ⟨fun t => bm t ω, bm_cont ω⟩
lemma measurable_bmP : Measurable bmP := measurable_P measurable_bm

/-- Wiener measure. -/
noncomputable def ν : Measure P := P1.map bmP
instance : IsProbabilityMeasure ν := Measure.isProbabilityMeasure_map measurable_bmP.aemeasurable

lemma P_ext {μ μ' : Measure P} (h : μ.map (fun w : P => w.1) = μ'.map (fun w : P => w.1)) : μ = μ' := by
  ext A hA
  obtain ⟨B, hB, rfl⟩ := hA
  have := congrArg (fun m => m B) h
  simpa only [Measure.map_apply measurable_subtype_coe hB] using this

lemma law_of_pre {Ω : Type*} [MeasurableSpace Ω] {Q : Measure Ω} [IsProbabilityMeasure Q] {f : Ω → P}
    (hf : Measurable f) (h : IsPreBrownianReal (fun t ω => (f ω).1 t) Q) : Q.map f = ν := by
  have key : ∀ {Ω : Type _} [MeasurableSpace Ω] {Q : Measure Ω} [IsProbabilityMeasure Q] {f : Ω → P},
      Measurable f → IsPreBrownianReal (fun t ω => (f ω).1 t) Q →
      IsProjectiveLimit ((Q.map f).map (fun w : P => w.1)) BrownianReal.projectiveFamily := by
    intro Ω _ Q _ f hf h I
    rw [Measure.map_map (by fun_prop) measurable_subtype_coe, Measure.map_map (by fun_prop) hf]
    exact (h.hasLaw I).map_eq
  have key2 : IsProjectiveLimit (ν.map (fun w : P => w.1)) BrownianReal.projectiveFamily := by
    intro I
    unfold ν
    rw [Measure.map_map (by fun_prop) measurable_subtype_coe, Measure.map_map (by fun_prop) measurable_bmP]
    exact (bm_pre.hasLaw I).map_eq
  exact P_ext ((key hf h).unique key2)

lemma pre_ν : IsPreBrownianReal (fun t (w : P) => w.1 t) ν where
  hasLaw I := by
    have hm : Measurable fun w : P => I.restrict (fun t => w.1 t) :=
      (by fun_prop : Measurable (I.restrict (π := fun _ => ℝ))).comp measurable_subtype_coe
    refine ⟨hm.aemeasurable, ?_⟩
    unfold ν
    rw [Measure.map_map hm measurable_bmP]
    exact (bm_pre.hasLaw I).map_eq

lemma map_shift (r : ℝ≥0) : ν.map (shift r) = ν := law_of_pre (measurable_shift r) (pre_ν.shift r)

lemma indep_stp_shift (r : ℝ≥0) : IndepFun (stp r) (shift r) ν := by
  have h := (pre_ν.indepFun_shift r).symm
  rw [IndepFun_iff_Indep] at h ⊢
  refine indep_of_indep_of_le_left (indep_of_indep_of_le_right h ?_) ?_
  · refine measurable_iff_comap_le.1 (@measurable_P P (MeasurableSpace.comap _ _) _ fun t => ?_)
    exact (by fun_prop : Measurable fun f : ℝ≥0 → ℝ => f t).comp (comap_measurable _)
  · refine measurable_iff_comap_le.1 (@measurable_P P (MeasurableSpace.comap _ _) _ fun t => ?_)
    exact (by fun_prop : Measurable fun f : Iic r → ℝ => f ⟨min t r, min_le_right t r⟩).comp (comap_measurable _)

/-- The Markov property at a fixed time. -/
lemma markov (r : ℝ≥0) {f : P × P → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ w, f (stp r w, shift r w) ∂ν = ∫⁻ w, ∫⁻ w', f (stp r w, w') ∂ν ∂ν := by
  have h := (indepFun_iff_map_prod_eq_prod_map_map (measurable_stp r).aemeasurable
    (measurable_shift r).aemeasurable).1 (indep_stp_shift r)
  rw [map_shift] at h
  have h1 : ∫⁻ w, f (stp r w, shift r w) ∂ν = ∫⁻ p, f p ∂(ν.map fun w => (stp r w, shift r w)) :=
    (lintegral_map hf ((measurable_stp r).prodMk (measurable_shift r))).symm
  have : IsProbabilityMeasure (ν.map (stp r)) := Measure.isProbabilityMeasure_map (measurable_stp r).aemeasurable
  rw [h1, h, lintegral_prod _ hf.aemeasurable, lintegral_map hf.lintegral_prod_right' (measurable_stp r)]
end Glue

/-! ## Quiet stretches followed by a jump -/

namespace Glue
open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal

/-- Paths that stay close to their starting value during the first unit of time. -/
def Qs (ℓ : ℝ) : Set P := ⋂ q : ℚ, {w | |ext w (max 0 (min (q:ℝ) 1)) - ext w 0| ≤ ℓ / 4}
/-- Paths with a large increment over the first unit of time. -/
def Js (ℓ : ℝ) : Set P := {w | ℓ ≤ ext w 1 - ext w 0}

lemma measurable_ext' (t : ℝ) : Measurable fun w : P => ext w t := measurable_ev _

lemma meas_Qs (ℓ : ℝ) : MeasurableSet (Qs ℓ) := .iInter fun _ =>
  measurableSet_le ((measurable_ext' _).sub (measurable_ext' _)).abs measurable_const
lemma meas_Js (ℓ : ℝ) : MeasurableSet (Js ℓ) :=
  measurableSet_le measurable_const ((measurable_ext' _).sub (measurable_ext' _))

lemma Qs_spec {ℓ : ℝ} (hℓ : 0 < ℓ) {w : P} (h : w ∈ Qs ℓ) {t : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ 1) :
    |ext w t - ext w 0| < ℓ / 3 := by
  have hc : IsClosed {q : ℝ | |ext w (max 0 (min q 1)) - ext w 0| ≤ ℓ / 4} :=
    isClosed_le (((ext_cont w).comp (by fun_prop)).sub continuous_const).abs continuous_const
  have hr : range ((↑) : ℚ → ℝ) ⊆ {q : ℝ | |ext w (max 0 (min q 1)) - ext w 0| ≤ ℓ / 4} := by
    rintro _ ⟨q, rfl⟩; exact mem_iInter.1 h q
  have := hc.closure_subset_iff.2 hr (Rat.denseRange_cast (𝕜 := ℝ) t)
  rw [mem_ofPred_eq, min_eq_left h1, max_eq_right h0] at this
  linarith

lemma exists_level : ∃ ℓ : ℝ, 0 < ℓ ∧ ν (Qs ℓ) ≠ 0 := by
  by_contra! hc
  have h0 : ν (⋃ n : ℕ, Qs ((n:ℝ) + 1)) = 0 := measure_iUnion_null fun n => hc _ (by positivity)
  have : ⋃ n : ℕ, Qs ((n:ℝ) + 1) = univ := by
    refine eq_univ_of_forall fun w => mem_iUnion.2 ?_
    obtain ⟨C, hC⟩ := (isCompact_Icc (a := (0:ℝ)) (b := 1)).exists_bound_of_continuousOn
      (f := fun t => ext w t - ext w 0) ((ext_cont w).sub continuous_const).continuousOn
    obtain ⟨n, hn⟩ := exists_nat_ge (4 * C)
    refine ⟨n, mem_iInter.2 fun q => ?_⟩
    have := hC (max 0 (min (q:ℝ) 1)) ⟨le_max_left _ _, max_le zero_le_one (min_le_right _ _)⟩
    rw [Real.norm_eq_abs] at this
    rw [mem_ofPred_eq]
    linarith
  rw [this, measure_univ] at h0
  exact one_ne_zero h0

lemma Js_pos (ℓ : ℝ) : ν (Js ℓ) ≠ 0 := by
  have h := pre_ν.hasLaw_sub 1 0
  have e : Js ℓ = ((fun w : P => w.1 1) - fun w : P => w.1 0) ⁻¹' Ici ℓ := by
    ext w; simp [Js, ext]
  rw [e, ← Measure.map_apply_of_aemeasurable h.aemeasurable measurableSet_Ici, h.map_eq]
  intro h0
  have := gaussianReal_absolutelyContinuous' (0:ℝ) (v := nndist (((1:ℝ≥0)):ℝ) ((0:ℝ≥0):ℝ)) (by simp) h0
  simp at this

/-- `n` quiet unit pieces followed by a large increment. -/
def As (ℓ : ℝ) : ℕ → Set P
  | 0 => Js ℓ
  | n + 1 => Qs ℓ ∩ shift 1 ⁻¹' As ℓ n

lemma meas_As (ℓ : ℝ) (n : ℕ) : MeasurableSet (As ℓ n) := by
  induction n with
  | zero => exact meas_Js ℓ
  | succ n ih => exact (meas_Qs ℓ).inter (measurable_shift 1 ih)

lemma As_measure (ℓ : ℝ) (n : ℕ) : ν (As ℓ n) = ν (Qs ℓ) ^ n * ν (Js ℓ) := by
  induction n with
  | zero => simp [As]
  | succ n ih =>
    have e : Qs ℓ = stp 1 ⁻¹' Qs ℓ := by
      ext w
      simp only [Qs, mem_iInter, mem_ofPred_eq, mem_preimage]
      refine forall_congr' fun q => ?_
      rw [ext_stp 1 w _ (by push_cast; exact max_le zero_le_one (min_le_right _ _)), ext_stp 1 w _ (by simp)]
    have h1 : ν (shift 1 ⁻¹' As ℓ n) = ν (As ℓ n) := by
      rw [← Measure.map_apply (measurable_shift 1) (meas_As ℓ n), map_shift]
    show ν (Qs ℓ ∩ shift 1 ⁻¹' As ℓ n) = _
    conv_lhs => rw [e]
    rw [(indep_stp_shift 1).measure_inter_preimage_eq_mul _ _ (meas_Qs ℓ) (meas_As ℓ n), h1, ih, ← e]
    ring

lemma As_spec {ℓ : ℝ} (hℓ : 0 < ℓ) {n : ℕ} {w : P} (h : w ∈ As ℓ n) :
    (∀ i < n, ∀ t, 0 ≤ t → t ≤ 1 → |ext w (i + t) - ext w i| < ℓ / 3) ∧ ℓ ≤ ext w (n + 1) - ext w n := by
  induction n generalizing w with
  | zero => exact ⟨fun i hi => absurd hi (by omega), by have h' : ℓ ≤ ext w 1 - ext w 0 := h; simpa using h'⟩
  | succ n ih =>
    obtain ⟨h1, h2⟩ := h
    obtain ⟨a, b⟩ := ih h2
    constructor
    · intro i hi t t0 t1
      rcases Nat.eq_zero_or_pos i with rfl | hi0
      · simpa using Qs_spec hℓ h1 t0 t1
      · obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' hi0
        have := a j (by omega) t t0 t1
        rw [ext_shift 1 w _ (by positivity), ext_shift 1 w _ (by positivity)] at this
        push_cast at this ⊢
        rw [show (j:ℝ) + 1 + t = 1 + (j + t) by ring, show (j:ℝ) + 1 = 1 + j by ring]
        simpa using this
    · rw [ext_shift 1 w _ (by positivity), ext_shift 1 w _ (by positivity)] at b
      push_cast at b ⊢
      rw [show (n:ℝ) + 1 + 1 = 1 + (n + 1) by ring, show (n:ℝ) + 1 = 1 + n by ring] at *
      linarith

/-- the same from a later time -/
lemma As_shift {ℓ : ℝ} (hℓ : 0 < ℓ) {n : ℕ} {w : P} {x : ℝ≥0} (h : shift x w ∈ As ℓ n) :
    (∀ u, (x:ℝ) + 1 ≤ u → u ≤ x + n → Y (ext w) u < ℓ) ∧ ℓ ≤ Y (ext w) (x + n + 1) := by
  obtain ⟨a, b⟩ := As_spec hℓ h
  constructor
  · intro u h1 h2
    refine Y_small (n := n) (x := x) (fun i hi t t0 t1 => ?_) h1 h2
    have := a i hi t t0 t1
    rw [ext_shift x w _ (by positivity), ext_shift x w _ (by positivity)] at this
    rw [add_assoc]; simpa using this
  · rw [ext_shift x w _ (by positivity), ext_shift x w _ (by positivity)] at b
    unfold Y; rw [add_sub_cancel_right, add_assoc]; linarith
end Glue

/-! ## The mean potential of two walkers drops -/

namespace Glue
open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal

/-- The potential of a pair of walkers at distance `g`. -/
noncomputable def U (g : ℝ) : ℝ := √g + if 0 < g then 1 else 0

lemma U_nonneg (g : ℝ) : 0 ≤ U g := by unfold U; split_ifs <;> positivity
lemma measurable_U : Measurable U := by
  unfold U; exact (by fun_prop : Measurable fun g : ℝ => √g).add
    (Measurable.ite measurableSet_Ioi measurable_const measurable_const)

lemma U_le {g g' : ℝ} (hg : 0 < g) (hg' : 0 ≤ g') : U g' ≤ (g' + g) / (2 * √g) + 1 := by
  have a := Real.sqrt_pos.2 hg
  have h1 := Real.sq_sqrt hg.le
  have h2 := Real.sq_sqrt hg'
  have : √g' ≤ (g' + g) / (2 * √g) := by
    rw [le_div_iff₀ (by positivity)]; nlinarith [sq_nonneg (√g - √g')]
  unfold U; split_ifs <;> linarith

lemma U_le' {g g' H : ℝ} (hg : 0 < g) (hg' : 0 ≤ g') (hH : 1 ≤ H) (hgH : g ≤ H) (h : g' ≤ max (g - 1) 0) :
    U g' ≤ (g' + g) / (2 * √g) + 1 - 1 / (8 * H ^ 2) := by
  have a := Real.sqrt_pos.2 hg
  have hk : 1 / (8 * H ^ 2) ≤ 1 := by
    rw [div_le_one (by positivity)]; nlinarith
  rcases hg'.eq_or_lt with h0 | h0
  · subst h0
    have : U 0 = 0 := by simp [U]
    rw [this]
    have : 0 ≤ (0 + g) / (2 * √g) := by positivity
    linarith
  · have h' : g' ≤ g - 1 := by
      rcases le_max_iff.1 h with h | h
      · exact h
      · linarith
    have h1 := Real.sq_sqrt hg.le
    have h2 := Real.sq_sqrt hg'
    have b := Real.sqrt_pos.2 h0
    have hU : U g' = √g' + 1 := by simp [U, h0]
    rw [hU]
    set A := √g
    set B := √g'
    have hAB : B < A := by nlinarith
    have hA3 : A ^ 3 ≤ H ^ 2 := by
      have : A ≤ H := by nlinarith
      calc A ^ 3 = A * A ^ 2 := by ring
        _ ≤ H * H := by rw [h1]; gcongr
        _ = H ^ 2 := by ring
    have key : 1 / (8 * H ^ 2) ≤ (A - B) ^ 2 / (2 * A) := by
      have h3 : 1 ≤ (A - B) * (2 * A) := by nlinarith
      have h4 : 1 ≤ (A - B) ^ 2 * (4 * A ^ 2) := by nlinarith
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith [mul_le_mul_of_nonneg_left hA3 (by positivity : 0 ≤ 8 * (A - B) ^ 2),
        mul_le_mul_of_nonneg_right h4 (by positivity : 0 ≤ 2 * A)]
    have e : (g' + g) / (2 * A) = B + (A - B) ^ 2 / (2 * A) := by
      rw [← h1, ← h2]; field_simp; ring
    rw [e]; linarith

variable {ℓ : ℝ}

lemma measurable_nxt' (x : ℝ) : Measurable fun w : P => nxt ℓ (ext w) x := by
  have h : Measurable fun w : P => ((w, x) : P × ℝ) := by fun_prop
  have h' := (measurable_nxt (ℓ := ℓ)).comp h
  exact h'

lemma integrable_nxt (x : ℝ) : Integrable (fun w : P => nxt ℓ (ext w) x) ν := by
  refine Integrable.of_bound (measurable_nxt' x).aestronglyMeasurable (|x| + 4) (.of_forall fun w => ?_)
  have a := nxt_ge (ℓ := ℓ) (w := ext w) (s := x)
  have b := nxt_le (ℓ := ℓ) (w := ext w) (s := x)
  rw [Real.norm_eq_abs, abs_le]
  constructor <;> linarith [neg_abs_le x, le_abs_self x]

/-- The mean length of an active piece does not depend on where it starts. -/
lemma mean_nxt (x : ℝ≥0) : ∫ w, nxt ℓ (ext w) x ∂ν = x + ∫ w, nxt ℓ (ext w) 0 ∂ν := by
  have h : ∫ w, nxt ℓ (ext w) 0 ∂ν = ∫ w, nxt ℓ (ext (shift x w)) 0 ∂ν := by
    conv_lhs => rw [← map_shift x]
    exact integral_map (measurable_shift x).aemeasurable (measurable_nxt' 0).aestronglyMeasurable
  have e : ∀ w, nxt ℓ (ext (shift x w)) 0 = nxt ℓ (ext w) x - x := fun w => by
    rw [nxt_shift (x:ℝ) (w.1 x) fun u hu => ext_shift x w u hu, add_zero]
  rw [h]; simp only [e]
  rw [integral_sub (integrable_nxt _) (integrable_const _)]; simp

lemma mean_gap (x y : ℝ≥0) : ∫ w, (nxt ℓ (ext w) y - nxt ℓ (ext w) x) ∂ν = y - x := by
  rw [integral_sub (integrable_nxt _) (integrable_nxt _), mean_nxt, mean_nxt]; ring

lemma gap_bd {x y : ℝ} (h : x ≤ y) (w : P) : 0 ≤ nxt ℓ (ext w) y - nxt ℓ (ext w) x ∧
    nxt ℓ (ext w) y - nxt ℓ (ext w) x ≤ y - x + 3 := by
  have := nxt_mono (ℓ := ℓ) (w := ext w) h
  have a := nxt_ge (ℓ := ℓ) (w := ext w) (s := x)
  have b := nxt_le (ℓ := ℓ) (w := ext w) (s := y)
  constructor <;> linarith

lemma integrable_gap (x y : ℝ) : Integrable (fun w : P => nxt ℓ (ext w) y - nxt ℓ (ext w) x) ν :=
  (integrable_nxt _).sub (integrable_nxt _)

lemma integrable_U {x y : ℝ} (h : x ≤ y) :
    Integrable (fun w : P => U (nxt ℓ (ext w) y - nxt ℓ (ext w) x)) ν := by
  refine Integrable.of_bound (measurable_U.comp ((measurable_nxt' y).sub (measurable_nxt' x))).aestronglyMeasurable
    (√(y - x + 3) + 1) (.of_forall fun w => ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (U_nonneg _)]
  have := Real.sqrt_le_sqrt (gap_bd (ℓ := ℓ) h w).2
  unfold U; split_ifs <;> linarith

/-- One active step lowers the mean potential, by a fixed amount if the walkers are apart but not far. -/
theorem drop (hℓ : 0 < ℓ) (hQ : ν (Qs ℓ) ≠ 0) {H : ℝ} (hH : 1 ≤ H) : ∃ κ : ℝ, 0 < κ ∧ ∀ x y : ℝ≥0, x ≤ y →
    ∫ w, U (nxt ℓ (ext w) y - nxt ℓ (ext w) x) ∂ν + κ * (if 0 < (y:ℝ) - x ∧ (y:ℝ) - x ≤ H then 1 else 0)
      ≤ U (y - x) := by
  obtain ⟨N, hN⟩ := exists_nat_ge (H + 2)
  set p := ν.real (Qs ℓ) ^ N * ν.real (Js ℓ) with hp
  have p1 : 0 < ν.real (Qs ℓ) := by rw [measureReal_def]; exact ENNReal.toReal_pos hQ (measure_ne_top _ _)
  have p2 : 0 < ν.real (Js ℓ) := by rw [measureReal_def]; exact ENNReal.toReal_pos (Js_pos ℓ) (measure_ne_top _ _)
  have p0 : 0 < p := by positivity
  refine ⟨1 / (8 * H ^ 2) * p, by positivity, fun x y hxy => ?_⟩
  have hxy' : (x:ℝ) ≤ y := hxy
  rcases hxy'.eq_or_lt with h | h
  · have : x = y := NNReal.coe_injective h
    subst this; simp [U]
  have hg : (0:ℝ) < y - x := by linarith
  have a := Real.sqrt_pos.2 hg
  have i0 : Integrable (fun w : P => nxt ℓ (ext w) y - nxt ℓ (ext w) x + ((y:ℝ) - x)) ν :=
    (integrable_gap _ _).add (integrable_const _)
  have i1 : Integrable (fun w : P => (nxt ℓ (ext w) y - nxt ℓ (ext w) x + ((y:ℝ) - x)) / (2 * √((y:ℝ) - x))) ν :=
    i0.div_const _
  have hi : Integrable (fun w : P => (nxt ℓ (ext w) y - nxt ℓ (ext w) x + ((y:ℝ) - x)) / (2 * √((y:ℝ) - x)) + 1) ν :=
    i1.add (integrable_const _)
  have hI : ∫ w, ((nxt ℓ (ext w) y - nxt ℓ (ext w) x + (y - x)) / (2 * √((y:ℝ) - x)) + 1) ∂ν = U (y - x) := by
    rw [integral_add i1 (integrable_const _), integral_div,
      integral_add (integrable_gap _ _) (integrable_const _), mean_gap]
    simp only [integral_const, probReal_univ, one_smul, U, if_pos hg]
    have := Real.mul_self_sqrt hg.le
    congr 1
    rw [div_eq_iff (by positivity)]; linarith
  by_cases hh : (y:ℝ) - x ≤ H
  · rw [if_pos ⟨hg, hh⟩, mul_one]
    obtain ⟨n, hn, hn'⟩ : ∃ n : ℕ, (y:ℝ) - x + 1 ≤ n ∧ (n:ℝ) < y - x + 2 :=
      ⟨⌈(y:ℝ) - x + 1⌉₊, Nat.le_ceil _, by linarith [Nat.ceil_lt_add_one (by linarith : 0 ≤ (y:ℝ) - x + 1)]⟩
    set V := shift x ⁻¹' As ℓ n
    have mV : MeasurableSet V := measurable_shift x (meas_As ℓ n)
    have hV : p ≤ ν.real V := by
      have : ν V = ν (As ℓ n) := by rw [← Measure.map_apply (measurable_shift x) (meas_As ℓ n), map_shift]
      rw [measureReal_def, this, As_measure, ENNReal.toReal_mul, ENNReal.toReal_pow]
      have hnN : n ≤ N := by
        have : (n:ℝ) ≤ N := by linarith
        exact_mod_cast this
      exact mul_le_mul_of_nonneg_right (pow_le_pow_of_le_one p1.le measureReal_le_one hnN) p2.le
    have hle : ∀ w, U (nxt ℓ (ext w) y - nxt ℓ (ext w) x) ≤
        ((nxt ℓ (ext w) y - nxt ℓ (ext w) x + (y - x)) / (2 * √((y:ℝ) - x)) + 1)
          - V.indicator (fun _ => 1 / (8 * H ^ 2)) w := fun w => by
      by_cases hw : w ∈ V
      · rw [indicator_of_mem hw]
        obtain ⟨q1, q2⟩ := As_shift hℓ hw
        exact U_le' hg (gap_bd hxy' w).1 hH hh (nxt_merge (ext_cont w) hxy' hn hn' q1 q2)
      · rw [indicator_of_notMem hw, sub_zero]; exact U_le hg (gap_bd hxy' w).1
    have iV : Integrable (V.indicator (fun _ : P => 1 / (8 * H ^ 2))) ν := (integrable_const _).indicator mV
    have := integral_mono (integrable_U hxy') (hi.sub iV) hle
    have e : ∫ w, ((nxt ℓ (ext w) y - nxt ℓ (ext w) x + (y - x)) / (2 * √((y:ℝ) - x)) + 1
        - V.indicator (fun _ => 1 / (8 * H ^ 2)) w) ∂ν = U (y - x) - ν.real V * (1 / (8 * H ^ 2)) := by
      rw [integral_sub hi iV, integral_indicator_const _ mV, hI, smul_eq_mul]
    have := this.trans_eq e
    have h8 : (0:ℝ) < 1 / (8 * H ^ 2) := by positivity
    nlinarith
  · rw [if_neg (fun h => hh h.2), mul_zero, add_zero, ← hI]
    exact integral_mono (integrable_U hxy') hi fun w => U_le hg (gap_bd hxy' w).1
end Glue

/-! ## Two walkers meet -/

namespace Glue
open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal
variable {ℓ : ℝ}

/-- `L` active pieces, each followed by `m` pieces of length one. -/
def blk (m : ℕ) : ℕ → List Bool
  | 0 => []
  | L + 1 => true :: (List.replicate m false ++ blk m L)

/-- Not having met. -/
def Sep (ℓ : ℝ) (l : List Bool) (x y : ℝ) : Set P := {w | run ℓ l (ext w) x ≠ run ℓ l (ext w) y}

lemma meas_run {l : List Bool} {f : P → ℝ} (hf : Measurable f) : Measurable fun w : P => run ℓ l (ext w) (f w) := by
  have h : Measurable fun w : P => ((w, f w) : P × ℝ) := by fun_prop
  have h' := (measurable_run (ℓ := ℓ) l).comp h
  exact h'

lemma run_blk (m L : ℕ) (w : P) (x : ℝ≥0) (hx : (x:ℝ) + 4 ≤ m) : run ℓ (blk m (L + 1)) (ext w) x =
    run ℓ (blk m L) (ext (shift m w)) (nxt ℓ (ext (stp m w)) x) + m := by
  have e : nxt ℓ (ext (stp m w)) x = nxt ℓ (ext w) x := by
    refine nxt_local (ext_cont _) (fun u h1 h2 => ?_) (ext_cont _)
    have := nxt_le (ℓ := ℓ) (w := ext w) (s := x)
    rw [ext_stp _ _ _ (by push_cast; linarith), ext_stp _ _ _ (by push_cast; linarith)]
  have h0 : (0:ℝ) ≤ nxt ℓ (ext w) x := by linarith [nxt_ge (ℓ := ℓ) (w := ext w) (s := x), x.2, NNReal.coe_nonneg x]
  rw [e, run_shift (m:ℝ) (w.1 m) (fun u hu => by simpa using ext_shift m w u hu) h0]
  show run ℓ (List.replicate m false ++ blk m L) (ext w) (step ℓ (ext w) x true) = _
  rw [run_append, run_false]
  simp [step, add_comm]

lemma sep_rec (m L : ℕ) (x y : ℝ≥0) (hx : (x:ℝ) + 4 ≤ m) (hy : (y:ℝ) + 4 ≤ m) :
    ν (Sep ℓ (blk m (L + 1)) x y) =
      ∫⁻ w, ν (Sep ℓ (blk m L) (nxt ℓ (ext w) x) (nxt ℓ (ext w) y)) ∂ν := by
  set T : Set (P × P) := {p | run ℓ (blk m L) (ext p.2) (nxt ℓ (ext p.1) x) ≠
    run ℓ (blk m L) (ext p.2) (nxt ℓ (ext p.1) y)} with hT
  have hm : ∀ z : ℝ, Measurable fun p : P × P => run ℓ (blk m L) (ext p.2) (nxt ℓ (ext p.1) z) := fun z => by
    have h : Measurable fun p : P × P => ((p.2, nxt ℓ (ext p.1) z) : P × ℝ) :=
      measurable_snd.prodMk ((measurable_nxt' z).comp measurable_fst)
    have h' := (measurable_run (ℓ := ℓ) (blk m L)).comp h
    exact h'
  have mT : MeasurableSet T := (measurableSet_eq_fun (hm x) (hm y)).compl
  have hS : Sep ℓ (blk m (L + 1)) x y = (fun w => (stp m w, shift m w)) ⁻¹' T := by
    ext w
    simp only [Sep, mem_ofPred_eq, mem_preimage, hT, run_blk m L w x hx, run_blk m L w y hy, ne_eq, add_left_inj]
  have e : ∀ z : ℝ≥0, (z:ℝ) + 4 ≤ m → ∀ w, nxt ℓ (ext (stp m w)) z = nxt ℓ (ext w) z := fun z hz w => by
    refine nxt_local (ext_cont _) (fun u h1 h2 => ?_) (ext_cont _)
    have := nxt_le (ℓ := ℓ) (w := ext w) (s := z)
    rw [ext_stp _ _ _ (by push_cast; linarith), ext_stp _ _ _ (by push_cast; linarith)]
  have mm : Measurable fun w : P => (stp m w, shift m w) := (measurable_stp _).prodMk (measurable_shift _)
  rw [hS, ← lintegral_indicator_one (mm mT)]
  have := markov (m : ℝ≥0) (f := T.indicator 1) (measurable_one.indicator mT)
  refine Eq.trans ?_ (this.trans ?_)
  · rfl
  · refine lintegral_congr fun w => ?_
    have h1 : (fun w' : P => T.indicator (1 : P × P → ℝ≥0∞) (stp m w, w')) =
        (Sep ℓ (blk m L) (nxt ℓ (ext w) x) (nxt ℓ (ext w) y)).indicator 1 := by
      funext w'
      have : (stp m w, w') ∈ T ↔ w' ∈ Sep ℓ (blk m L) (nxt ℓ (ext w) x) (nxt ℓ (ext w) y) := by
        simp only [hT, Sep, mem_ofPred_eq, e x hx, e y hy]
      by_cases hc : w' ∈ Sep ℓ (blk m L) (nxt ℓ (ext w) x) (nxt ℓ (ext w) y)
      · rw [indicator_of_mem hc, indicator_of_mem (this.2 hc)]; rfl
      · rw [indicator_of_notMem hc, indicator_of_notMem (fun h => hc (this.1 h))]
    rw [h1, lintegral_indicator_one]
    exact (measurableSet_eq_fun (meas_run measurable_const) (meas_run measurable_const)).compl

/-- The chance that two walkers have not met after `L` active pieces. -/
theorem sep_bound {κ H : ℝ} (hκ : 0 < κ) (hH : 1 ≤ H) (hd : ∀ x y : ℝ≥0, x ≤ y →
    ∫ w, U (nxt ℓ (ext w) y - nxt ℓ (ext w) x) ∂ν + κ * (if 0 < (y:ℝ) - x ∧ (y:ℝ) - x ≤ H then 1 else 0)
      ≤ U (y - x)) (m L : ℕ) : ∀ x y : ℝ≥0, x ≤ y → (y:ℝ) + 4 * L ≤ m →
    κ * L * ν.real (Sep ℓ (blk m L) x y) ≤ U (y - x) + κ * L * ((y - x) / H) := by
  induction L with
  | zero => intro x y _ _; simpa using U_nonneg _
  | succ L ih =>
    intro x y hxy hm
    push_cast at hm ⊢
    have hxy' : (x:ℝ) ≤ y := hxy
    have hL : (0:ℝ) ≤ L := Nat.cast_nonneg _
    have hr := sep_rec (ℓ := ℓ) m L x y (by linarith) (by linarith)
    set F : P → ℝ := fun w => ν.real (Sep ℓ (blk m L) (nxt ℓ (ext w) x) (nxt ℓ (ext w) y)) with hF
    have hF0 : ∀ w, 0 ≤ F w := fun w => measureReal_nonneg
    have hmF : AEMeasurable (fun w => ν (Sep ℓ (blk m L) (nxt ℓ (ext w) x) (nxt ℓ (ext w) y))) ν := by
      have mT : MeasurableSet {p : P × P | run ℓ (blk m L) (ext p.2) (nxt ℓ (ext p.1) x) ≠
          run ℓ (blk m L) (ext p.2) (nxt ℓ (ext p.1) y)} := by
        have hm : ∀ z : ℝ, Measurable fun p : P × P => run ℓ (blk m L) (ext p.2) (nxt ℓ (ext p.1) z) := fun z => by
          have h : Measurable fun p : P × P => ((p.2, nxt ℓ (ext p.1) z) : P × ℝ) :=
            measurable_snd.prodMk ((measurable_nxt' z).comp measurable_fst)
          have h' := (measurable_run (ℓ := ℓ) (blk m L)).comp h
          exact h'
        exact (measurableSet_eq_fun (hm x) (hm y)).compl
      exact (measurable_measure_prodMk_left mT).aemeasurable
    have hS : ν.real (Sep ℓ (blk m (L + 1)) x y) = ∫ w, F w ∂ν := by
      rw [measureReal_def, hr]
      exact (integral_toReal hmF (.of_forall fun w => measure_lt_top _ _)).symm
    have iF : Integrable F ν := Integrable.of_bound hmF.ennreal_toReal.aestronglyMeasurable 1
      (.of_forall fun w => by rw [Real.norm_eq_abs, abs_of_nonneg (hF0 w)]; exact measureReal_le_one)
    have hpt : ∀ w, κ * L * F w ≤ U (nxt ℓ (ext w) y - nxt ℓ (ext w) x) +
        κ * L / H * (nxt ℓ (ext w) y - nxt ℓ (ext w) x) := fun w => by
      have a := nxt_ge (ℓ := ℓ) (w := ext w) (s := x)
      have a' := nxt_ge (ℓ := ℓ) (w := ext w) (s := y)
      have b := nxt_le (ℓ := ℓ) (w := ext w) (s := y)
      have c := nxt_mono (ℓ := ℓ) (w := ext w) hxy'
      have x0 := NNReal.coe_nonneg x
      have := ih ⟨nxt ℓ (ext w) x, by linarith⟩ ⟨nxt ℓ (ext w) y, by linarith⟩ c (by
        show nxt ℓ (ext w) y + 4 * (L:ℝ) ≤ m; linarith)
      refine this.trans (le_of_eq ?_)
      show U (nxt ℓ (ext w) y - nxt ℓ (ext w) x) + κ * L * ((nxt ℓ (ext w) y - nxt ℓ (ext w) x) / H) = _
      ring
    have hint := integral_mono (iF.const_mul (κ * L))
      ((integrable_U hxy').add ((integrable_gap x y).const_mul (κ * L / H))) hpt
    have e2 : ∫ w, (U (nxt ℓ (ext w) y - nxt ℓ (ext w) x) + κ * L / H * (nxt ℓ (ext w) y - nxt ℓ (ext w) x)) ∂ν
        = ∫ w, U (nxt ℓ (ext w) y - nxt ℓ (ext w) x) ∂ν + κ * L / H * (y - x) := by
      rw [integral_add (integrable_U hxy') ((integrable_gap _ _).const_mul _), integral_const_mul, mean_gap]
    have h3 := hint.trans_eq e2
    rw [integral_const_mul, ← hS] at h3
    have h4 : ν.real (Sep ℓ (blk m (L + 1)) x y) ≤
        (if 0 < (y:ℝ) - x ∧ (y:ℝ) - x ≤ H then 1 else 0) + (y - x) / H := by
      have hd0 : 0 ≤ ((y:ℝ) - x) / H := div_nonneg (by linarith) (by linarith)
      rcases hxy'.eq_or_lt with h | h
      · have : x = y := NNReal.coe_injective h
        subst this
        simp [Sep]
      · have hg : (0:ℝ) < y - x := by linarith
        split_ifs with hc
        · linarith [measureReal_le_one (μ := ν) (s := Sep ℓ (blk m (L + 1)) x y)]
        · have : H < y - x := by by_contra hh; exact hc ⟨hg, not_lt.1 hh⟩
          have : 1 ≤ ((y:ℝ) - x) / H := by rw [le_div_iff₀ (by linarith)]; linarith
          linarith [measureReal_le_one (μ := ν) (s := Sep ℓ (blk m (L + 1)) x y)]
    have h5 := hd x y hxy
    have h6 := mul_le_mul_of_nonneg_left h4 hκ.le
    have e3 : κ * L / H * (y - x) = κ * L * ((y - x) / H) := by ring
    rw [e3] at h3
    nlinarith

/-- For every `G` there is a finite list of rules after which the walkers started at `0` and `G` have met,
except with probability `1 / G`. -/
theorem exists_block (hℓ : 0 < ℓ) (hQ : ν (Qs ℓ) ≠ 0) (G : ℕ) (hG : 0 < G) :
    ∃ m L : ℕ, ν.real (Sep ℓ (blk m (L + 1)) 0 G) ≤ 1 / G := by
  have hG' : (1:ℝ) ≤ G := by exact_mod_cast hG
  have hH : (1:ℝ) ≤ 2 * G ^ 2 := by nlinarith
  obtain ⟨κ, hκ, hd⟩ := drop hℓ hQ hH
  obtain ⟨L, hL⟩ := exists_nat_ge (U G * (2 * G) / κ)
  refine ⟨G + 4 * (L + 1), L, ?_⟩
  have h := sep_bound hκ hH hd (G + 4 * (L + 1)) (L + 1) 0 G zero_le (by push_cast; linarith)
  push_cast at h
  rw [sub_zero] at h
  rw [div_le_iff₀ hκ] at hL
  have hc : (0:ℝ) < κ * (L + 1) := by positivity
  have e : (G:ℝ) / (2 * G ^ 2) = 1 / (2 * G) := by field_simp
  rw [e] at h
  have h1 : U G ≤ κ * (L + 1) * (1 / (2 * G)) := by
    rw [mul_one_div, le_div_iff₀ (by positivity)]; nlinarith
  have h2 : κ * (L + 1) * ν.real (Sep ℓ (blk (G + 4 * (L + 1)) (L + 1)) 0 G) ≤ κ * (L + 1) * (1 / G) := by
    have : (1:ℝ) / G = 1 / (2 * G) + 1 / (2 * G) := by field_simp; norm_num
    rw [this, mul_add]; linarith
  exact le_of_mul_le_mul_left h2 hc
end Glue

/-! ## Walkers started at the integers become rare -/

namespace Glue
open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal
variable {ℓ : ℝ}

/-- Some walker started at a nonnegative integer ends in `[z, z + 1)`. -/
def Hit (ℓ : ℝ) (l : List Bool) (z : ℤ) : Set P := {w | ∃ i : ℕ, ⌊run ℓ l (ext w) i⌋ = z}
/-- The same for the first `G` integers. -/
def HitG (ℓ : ℝ) (l : List Bool) (G : ℕ) (z : ℤ) : Set P := {w | ∃ i < G, ⌊run ℓ l (ext w) (i:ℕ)⌋ = z}

lemma meas_fl (l : List Bool) (i : ℕ) (z : ℤ) : MeasurableSet {w : P | ⌊run ℓ l (ext w) i⌋ = z} :=
  (Int.measurable_floor.comp (meas_run measurable_const)) (measurableSet_singleton z)

lemma meas_Hit (l : List Bool) (z : ℤ) : MeasurableSet (Hit ℓ l z) := by
  have : Hit ℓ l z = ⋃ i : ℕ, {w : P | ⌊run ℓ l (ext w) i⌋ = z} := by ext w; simp [Hit]
  rw [this]; exact .iUnion fun i => meas_fl l i z
lemma meas_HitG (l : List Bool) (G : ℕ) (z : ℤ) : MeasurableSet (HitG ℓ l G z) := by
  have : HitG ℓ l G z = ⋃ i ∈ Finset.range G, {w : P | ⌊run ℓ l (ext w) (i:ℕ)⌋ = z} := by ext w; simp [HitG]
  rw [this]; exact Finset.measurableSet_biUnion _ fun i _ => meas_fl l i z

lemma run_sh (l : List Bool) (r i : ℕ) (w : P) :
    run ℓ l (ext (shift r w)) i = run ℓ l (ext w) ((r + i : ℕ) : ℝ) - r := by
  rw [run_shift (r:ℝ) (w.1 r) (fun u hu => by simpa using ext_shift r w u hu) (Nat.cast_nonneg i)]
  push_cast; rfl

lemma fl_sh (l : List Bool) (r i : ℕ) (w : P) :
    ⌊run ℓ l (ext (shift r w)) i⌋ = ⌊run ℓ l (ext w) ((r + i : ℕ) : ℝ)⌋ - r := by
  rw [run_sh]; exact Int.floor_sub_natCast _ _

lemma pre_sh (r : ℝ≥0) {A : Set P} (hA : MeasurableSet A) : ν (shift r ⁻¹' A) = ν A := by
  rw [← Measure.map_apply (measurable_shift r) hA, map_shift]

lemma Hit_le (l : List Bool) (z : ℤ) (r : ℕ) : ν (Hit ℓ l z) ≤ ν (Hit ℓ l (z + r)) := by
  rw [← pre_sh r (meas_Hit l z)]
  refine measure_mono ?_
  rintro w ⟨i, hi⟩
  exact ⟨r + i, by rw [fl_sh] at hi; omega⟩

lemma Hit_le_tsum (l : List Bool) (z : ℤ) {G : ℕ} (hG : 0 < G) :
    ν (Hit ℓ l z) ≤ ∑' k : ℕ, ν (HitG ℓ l G (z - (k * G : ℕ))) := by
  have : Hit ℓ l z ⊆ ⋃ k : ℕ, shift ((k * G : ℕ) : ℝ≥0) ⁻¹' HitG ℓ l G (z - (k * G : ℕ)) := by
    rintro w ⟨i, hi⟩
    refine mem_iUnion.2 ⟨i / G, i % G, Nat.mod_lt _ hG, ?_⟩
    rw [fl_sh, show i / G * G + i % G = i from Nat.div_add_mod' i G, hi]
  refine (measure_mono this).trans ((measure_iUnion_le _).trans (le_of_eq ?_))
  exact tsum_congr fun k => pre_sh _ (meas_HitG _ _ _)

lemma tsum_fl {f : P → ℤ} (hf : Measurable f) {S : Set P} (hS : MeasurableSet S) :
    ∑' n : ℤ, ν (S ∩ {w | f w = n}) = ν S := by
  have h := measure_iUnion (μ := ν) (f := fun n : ℤ => S ∩ {w | f w = n}) (fun a b hab => disjoint_left.2 fun w h1 h2 => hab (h1.2.symm.trans h2.2))
    fun n => hS.inter (hf (measurableSet_singleton n))
  rw [← h]
  congr 1; ext w; simp

lemma tsum_HitG (B l : List Bool) (G : ℕ) :
    ∑' n : ℤ, ν (HitG ℓ (B ++ l) G n) ≤ 1 + G * ν (Sep ℓ B 0 G) := by
  set S := Sep ℓ B 0 G with hS
  have mS : MeasurableSet S := (measurableSet_eq_fun (meas_run measurable_const) (meas_run measurable_const)).compl
  have mf : ∀ i : ℕ, Measurable fun w : P => ⌊run ℓ (B ++ l) (ext w) i⌋ := fun i =>
    Int.measurable_floor.comp (meas_run measurable_const)
  have hle : ∀ n : ℤ, ν (HitG ℓ (B ++ l) G n) ≤ ν (univ ∩ {w | ⌊run ℓ (B ++ l) (ext w) (0:ℕ)⌋ = n}) +
      ∑ i ∈ Finset.range G, ν (S ∩ {w | ⌊run ℓ (B ++ l) (ext w) i⌋ = n}) := fun n => by
    refine (measure_mono (t := (univ ∩ {w | ⌊run ℓ (B ++ l) (ext w) (0:ℕ)⌋ = n}) ∪
      ⋃ i ∈ Finset.range G, (S ∩ {w | ⌊run ℓ (B ++ l) (ext w) i⌋ = n})) ?_).trans
      ((measure_union_le _ _).trans (by gcongr; exact measure_biUnion_finset_le _ _))
    rintro w ⟨i, hi, h⟩
    by_cases hw : w ∈ S
    · exact Or.inr (mem_biUnion (Finset.mem_coe.2 (Finset.mem_range.2 hi)) ⟨hw, h⟩)
    · refine Or.inl ⟨trivial, ?_⟩
      have h0 : run ℓ B (ext w) 0 = run ℓ B (ext w) G := by_contra fun hc => hw hc
      have hiG : (i:ℝ) ≤ G := by exact_mod_cast hi.le
      have a := run_mono (ℓ := ℓ) (w := ext w) B (Nat.cast_nonneg i)
      have b := run_mono (ℓ := ℓ) (w := ext w) B hiG
      have e : run ℓ B (ext w) i = run ℓ B (ext w) 0 := le_antisymm (h0 ▸ b) a
      rw [mem_ofPred_eq, Nat.cast_zero, run_append, ← e, ← run_append]; exact h
  refine (ENNReal.tsum_le_tsum hle).trans ?_
  rw [ENNReal.tsum_add, tsum_fl (mf 0) .univ, measure_univ, Summable.tsum_finsetSum fun i _ => ENNReal.summable]
  gcongr
  rw [Finset.sum_congr rfl fun i _ => tsum_fl (mf i) mS]
  simp

/-- After a good block, walkers started at the integers are rare. -/
theorem Hit_small {B l : List Bool} {G : ℕ} (hG : 0 < G) (h : ν.real (Sep ℓ B 0 G) ≤ 1 / G) (z : ℤ) :
    ν (Hit ℓ (B ++ l) z) ≤ 2 / G := by
  have hG0 : (G:ℝ≥0∞) ≠ 0 := by exact_mod_cast hG.ne'
  have hGt : (G:ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top G
  have h1 : (G:ℝ≥0∞) * ν (Hit ℓ (B ++ l) z) ≤ ∑' n : ℤ, ν (HitG ℓ (B ++ l) G n) := by
    have a : (G:ℝ≥0∞) * ν (Hit ℓ (B ++ l) z) = ∑ r : Fin G, ν (Hit ℓ (B ++ l) z) := by simp
    rw [a]
    calc ∑ r : Fin G, ν (Hit ℓ (B ++ l) z)
        ≤ ∑ r : Fin G, ∑' k : ℕ, ν (HitG ℓ (B ++ l) G (z + (r:ℕ) - (k * G : ℕ))) :=
          Finset.sum_le_sum fun r _ => (Hit_le _ z r).trans (Hit_le_tsum _ _ hG)
      _ = ∑' p : Fin G × ℕ, ν (HitG ℓ (B ++ l) G (z + (p.1:ℕ) - (p.2 * G : ℕ))) := by
          have := ENNReal.tsum_prod (f := fun (r : Fin G) (k : ℕ) => ν (HitG ℓ (B ++ l) G (z + (r:ℕ) - (k * G : ℕ))))
          exact (this.trans (tsum_fintype _)).symm
      _ ≤ _ := by
          refine ENNReal.tsum_comp_le_tsum_of_injective (f := fun p : Fin G × ℕ => z + (p.1:ℕ) - ((p.2 * G : ℕ) : ℤ)) ?_ _
          rintro ⟨r, k⟩ ⟨r', k'⟩ hh
          have hh : z + ((r:ℕ):ℤ) - ((k * G : ℕ) : ℤ) = z + ((r':ℕ):ℤ) - ((k' * G : ℕ) : ℤ) := hh
          have e : (r:ℕ) + k' * G = r' + k * G := by omega
          have e1 := congrArg (· % G) e
          simp only [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt r.2, Nat.mod_eq_of_lt r'.2] at e1
          have e2 : k' * G = k * G := by omega
          exact Prod.ext (Fin.ext e1) (Nat.eq_of_mul_eq_mul_right hG e2).symm
  have h2 : (G:ℝ≥0∞) * ν (Sep ℓ B 0 G) ≤ 1 := by
    have : ν (Sep ℓ B 0 G) ≤ ENNReal.ofReal (1 / G) := (ENNReal.le_ofReal_iff_toReal_le (measure_ne_top _ _) (by positivity)).2 h
    refine (mul_le_mul_right this _).trans (le_of_eq ?_)
    rw [ENNReal.ofReal_div_of_pos (by exact_mod_cast hG), ENNReal.ofReal_one, ENNReal.ofReal_natCast, one_div,
      ENNReal.mul_inv_cancel hG0 hGt]
  rw [ENNReal.le_div_iff_mul_le (Or.inl hG0) (Or.inl hGt), mul_comm]
  calc _ ≤ _ := h1
    _ ≤ _ := tsum_HitG B l G
    _ ≤ 1 + 1 := by gcongr
    _ = 2 := one_add_one_eq_two
end Glue

/-! ## Two-sided Brownian motion -/

namespace Glue
open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal

variable {Ω : Type*} [MeasurableSpace Ω] {Q : Measure Ω}

/-- The path of a two-sided Brownian motion seen from the time `-A`, in terms of the two halves. -/
lemma pre_two {F R : ℝ≥0 → Ω → ℝ} (hF : IsPreBrownianReal F Q) (hR : IsPreBrownianReal R Q)
    (hi : IndepFun (fun ω t => F t ω) (fun ω t => R t ω) Q) (A : ℝ≥0) :
    IsPreBrownianReal (fun t ω => F (t - A) ω + (R (A - t) ω - R A ω)) Q := by
  classical
  have gF := hF.isGaussianProcess
  have gR := hR.isGaussianProcess
  have : IsProbabilityMeasure Q := gF.isProbabilityMeasure
  have lF : ∀ t, MemLp (F t) 2 Q := fun t => (gF.hasGaussianLaw_eval t).memLp_two
  have lR : ∀ t, MemLp (R t) 2 Q := fun t => (gR.hasGaussianLaw_eval t).memLp_two
  have lD : ∀ t, MemLp (fun ω => R (A - t) ω - R A ω) 2 Q := fun t => (lR _).sub (lR _)
  have cr : ∀ s t, IndepFun (F s) (R t) Q := fun s t =>
    hi.comp (φ := fun f : ℝ≥0 → ℝ => f s) (ψ := fun f : ℝ≥0 → ℝ => f t) (measurable_pi_apply s) (measurable_pi_apply t)
  have c0 : ∀ s t, cov[fun ω => F s ω, fun ω => R t ω; Q] = 0 := fun s t =>
    (cr s t).covariance_eq_zero (lF s) (lR t)
  refine IsGaussianProcess.isPreBrownianReal_of_covariance ⟨fun I => ?_⟩ (fun t => ?_) (fun s t hst => ?_)
  · set JF : Finset ℝ≥0 := I.image (· - A)
    set JR : Finset ℝ≥0 := insert A (I.image (A - ·))
    have h1 := IndepFun.hasGaussianLaw (gF.hasGaussianLaw JF) (gR.hasGaussianLaw JR)
      (hi.comp (φ := fun f : ℝ≥0 → ℝ => JF.restrict f) (ψ := fun f : ℝ≥0 → ℝ => JR.restrict f)
        (by fun_prop) (by fun_prop))
    let L : (JF → ℝ) × (JR → ℝ) →L[ℝ] (I → ℝ) :=
      { toFun p i := p.1 ⟨i.1 - A, Finset.mem_image_of_mem _ i.2⟩ +
          (p.2 ⟨A - i.1, Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ i.2)⟩ - p.2 ⟨A, Finset.mem_insert_self _ _⟩)
        map_add' x y := by ext; simp; ring
        map_smul' c x := by ext; simp; ring
        cont := by fun_prop }
    exact h1.map L
  · show ∫ ω, (F (t - A) ω + (R (A - t) ω - R A ω)) ∂Q = 0
    have iD : Integrable (fun ω => R (A - t) ω - R A ω) Q := (hR.integrable_eval _).sub (hR.integrable_eval _)
    rw [integral_add (hF.integrable_eval _) iD, integral_sub (hR.integrable_eval _) (hR.integrable_eval _), hF.integral_eval, hR.integral_eval, hR.integral_eval]
    simp
  · show cov[fun ω => F (s - A) ω + (R (A - s) ω - R A ω), fun ω => F (t - A) ω + (R (A - t) ω - R A ω); Q] = s
    have k1 : cov[fun ω => F (s - A) ω + (R (A - s) ω - R A ω), fun ω => F (t - A) ω + (R (A - t) ω - R A ω); Q] =
        cov[F (s - A), fun ω => F (t - A) ω + (R (A - t) ω - R A ω); Q] +
        cov[fun ω => R (A - s) ω - R A ω, fun ω => F (t - A) ω + (R (A - t) ω - R A ω); Q] :=
      covariance_add_left (lF _) (lD _) ((lF _).add (lD _))
    have k2 : ∀ {Z : Ω → ℝ}, MemLp Z 2 Q → cov[Z, fun ω => F (t - A) ω + (R (A - t) ω - R A ω); Q] =
        cov[Z, F (t - A); Q] + cov[Z, fun ω => R (A - t) ω - R A ω; Q] := fun hZ =>
      covariance_add_right hZ (lF _) (lD _)
    have k3 : ∀ {Z : Ω → ℝ} (u : ℝ≥0), MemLp Z 2 Q → cov[Z, fun ω => R (A - u) ω - R A ω; Q] =
        cov[Z, R (A - u); Q] - cov[Z, R A; Q] := fun u hZ => covariance_sub_right hZ (lR _) (lR _)
    have c0 : ∀ s t, cov[F s, R t; Q] = 0 := c0
    rw [k1, k2 (lF _), k2 (lD _), k3 t (lF _), k3 t (lD _), c0, c0,
      covariance_comm (fun ω => R (A - s) ω - R A ω) (F _), k3 s (lF _), c0, c0,
      covariance_comm (fun ω => R (A - s) ω - R A ω) (R (A - t)), k3 s (lR _),
      covariance_comm (fun ω => R (A - s) ω - R A ω) (R A), k3 s (lR _),
      hF.covariance_eval, hR.covariance_eval, hR.covariance_eval, hR.covariance_eval, hR.covariance_eval]
    have hst' : s - A ≤ t - A := tsub_le_tsub_right hst A
    have h2 : A - t ≤ A - s := tsub_le_tsub_left hst A
    rw [min_eq_left hst', min_eq_left h2, min_eq_left tsub_le_self, min_eq_right tsub_le_self, min_self]
    rcases le_total s A with h | h
    · rw [tsub_eq_zero_of_le h, NNReal.coe_sub h]; push_cast; ring
    · rw [tsub_eq_zero_of_le h, NNReal.coe_sub h, tsub_eq_zero_of_le (h.trans hst)]; push_cast; ring

/-- Walkers started at integers are rare in a two-sided Brownian motion. -/
theorem two_sided {ℓ : ℝ} {W : ℝ → Ω → ℝ} (hc : ∀ ω, Continuous (W · ω)) (hm : ∀ t, Measurable (W t))
    (h0 : ∀ ω, W 0 ω = 0) (hF : IsPreBrownianReal (fun (t : ℝ≥0) ω => W t ω) Q)
    (hR : IsPreBrownianReal (fun (t : ℝ≥0) ω => W (-t) ω) Q)
    (hi : IndepFun (fun ω (t : ℝ≥0) => W t ω) (fun ω (t : ℝ≥0) => W (-t) ω) Q)
    (l : List Bool) {c : ℝ≥0∞} (hl : ∀ z, ν (Hit ℓ l z) ≤ c) (n : ℤ) :
    Q {ω | ∃ i : ℤ, ⌊run ℓ l (W · ω) i⌋ = n} ≤ c := by
  have : IsProbabilityMeasure Q := hF.isGaussianProcess.isProbabilityMeasure
  obtain ⟨A, hA⟩ : ∃ A : ℕ, 4 * (l.length : ℤ) - n ≤ A := ⟨(4 * (l.length : ℤ) - n).toNat, Int.self_le_toNat _⟩
  let b : Ω → P := fun ω => ⟨fun t => W (-(A:ℝ) + t) ω - W (-(A:ℝ)) ω,
    ((hc ω).comp (by fun_prop)).sub continuous_const⟩
  have mb : Measurable b := measurable_P fun t => (hm _).sub (hm _)
  have hb : IsPreBrownianReal (fun t ω => (b ω).1 t) Q := by
    have h := pre_two hF hR hi (A : ℝ≥0)
    refine h.congr fun t => .of_forall fun ω => ?_
    show W ((t - (A:ℝ≥0) : ℝ≥0) : ℝ) ω + (W (-(((A:ℝ≥0) - t : ℝ≥0) : ℝ)) ω - W (-((A:ℝ≥0):ℝ)) ω) =
      W (-(A:ℝ) + t) ω - W (-(A:ℝ)) ω
    rcases le_total t (A:ℝ≥0) with h | h
    · rw [tsub_eq_zero_of_le h, NNReal.coe_sub h, NNReal.coe_zero, h0, zero_add]
      push_cast; rw [neg_sub, sub_eq_neg_add (t:ℝ)]
    · rw [tsub_eq_zero_of_le h, NNReal.coe_sub h, NNReal.coe_zero, neg_zero, h0]
      push_cast; rw [zero_sub, sub_eq_neg_add]; ring
  have hlaw := law_of_pre mb hb
  refine le_trans ?_ (hl (n + A))
  rw [← hlaw, Measure.map_apply mb (meas_Hit l _)]
  refine measure_mono ?_
  rintro ω ⟨i, hi'⟩
  have h1 := run_le (ℓ := ℓ) (w := (W · ω)) (s := (i:ℝ)) l
  have h2 : (n:ℝ) ≤ run ℓ l (W · ω) i := by rw [← hi']; exact Int.floor_le _
  have h3 : (0:ℤ) ≤ i + A := by
    have : (n:ℝ) ≤ i + 4 * l.length := h2.trans h1
    have : n ≤ i + 4 * (l.length : ℤ) := by exact_mod_cast this
    omega
  refine ⟨(i + A).toNat, ?_⟩
  have e : (((i + A).toNat : ℕ) : ℝ) = i + A := by
    have : (((i + A).toNat : ℤ) : ℝ) = ((i + A : ℤ) : ℝ) := by rw [Int.toNat_of_nonneg h3]
    push_cast at this ⊢; exact this
  have hh : ∀ u, 0 ≤ u → ext (b ω) u = W (-(A:ℝ) + u) ω - W (-(A:ℝ)) ω := fun u hu => by
    show W (-(A:ℝ) + (u.toNNReal : ℝ)) ω - _ = _
    rw [Real.coe_toNNReal _ hu]
  rw [run_shift (w := (W · ω)) (-(A:ℝ)) (W (-(A:ℝ)) ω) hh (Nat.cast_nonneg _), e,
    show -(A:ℝ) + (i + A) = i by ring, sub_neg_eq_add, Int.floor_add_natCast, hi']
end Glue

/-! ## The order of the rules, and gluing -/

namespace Glue
open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal
variable {ℓ : ℝ}

/-- The rules used before time `0`: the blocks are written from right to left. -/
def wd (B : ℕ → List Bool) : ℕ → List Bool
  | 0 => []
  | j + 1 => B j ++ wd B j

/-- The rule of the piece with index `k`. -/
def rul (B : ℕ → List Bool) (k : ℤ) : Bool :=
  if k < 0 then (wd B (-k).toNat).reverse.getD (-k - 1).toNat false else false

section
variable {B : ℕ → List Bool} (hB : ∀ j, B j ≠ [])
include hB

lemma wd_len (j : ℕ) : j ≤ (wd B j).length := by
  induction j with
  | zero => exact Nat.zero_le _
  | succ j ih =>
    have := List.length_pos_iff.2 (hB j)
    simp only [wd, List.length_append]; omega

lemma wd_lt : StrictMono fun j => (wd B j).length := by
  refine strictMono_nat_of_lt_succ fun j => ?_
  have := List.length_pos_iff.2 (hB j)
  simp only [wd, List.length_append]; omega

omit hB in
lemma wd_prefix {i j : ℕ} (h : i ≤ j) : (wd B i).reverse <+: (wd B j).reverse := by
  induction j, h using Nat.le_induction with
  | base => exact List.prefix_rfl
  | succ j _ ih => refine ih.trans ?_; simp only [wd, List.reverse_append]; exact List.prefix_append _ _

lemma rul_eq (j : ℕ) (i : ℕ) (hi : i < (wd B j).length) :
    rul B (-((wd B j).length : ℤ) + i) = (wd B j)[i] := by
  set n := (wd B j).length with hn
  have h1 : (-(-(n:ℤ) + i)).toNat = n - i := by omega
  have h2 : (-(-(n:ℤ) + i) - 1).toNat = n - i - 1 := by omega
  unfold rul
  rw [if_pos (by omega), h1, h2]
  have h3 : n - i - 1 < (wd B (n - i)).reverse.length := by
    rw [List.length_reverse]; have := wd_len hB (n - i); omega
  have h4 : n - i - 1 < (wd B j).reverse.length := by rw [List.length_reverse]; omega
  rw [List.getD_eq_getElem _ _ h3]
  have key : (wd B (n - i)).reverse[n - i - 1] = (wd B j).reverse[n - i - 1] := by
    rcases le_total (n - i) j with h | h
    · exact (wd_prefix h).getElem h3
    · exact ((wd_prefix h).getElem h4).symm
  rw [key, List.getElem_reverse]
  congr 1; omega
end

/-- Following the rules listed in `l`. -/
lemma run_seq {w : ℝ → ℝ} {s : ℤ → ℝ} {a : ℤ → Bool} (hs : ∀ k, s (k + 1) = step ℓ w (s k) (a k))
    (l : List Bool) (k : ℤ) (h : ∀ i (hi : i < l.length), a (k + (i:ℕ)) = l[i]) :
    run ℓ l w (s k) = s (k + l.length) := by
  induction l generalizing k with
  | nil => simp
  | cons b l ih =>
    have h0 : a k = b := by
      have := h 0 (by simp)
      rw [Nat.cast_zero, add_zero] at this; exact this
    rw [run_cons, ← h0, ← hs, ih (k + 1) fun i hi => ?_]
    · congr 1; rw [List.length_cons]; push_cast; ring
    · have := h (i + 1) (by simpa using hi)
      rw [List.getElem_cons_succ] at this
      rw [← this]; congr 1; push_cast; ring

/-! ### Gluing -/

/-- Partial sums over the integers. -/
noncomputable def sg (τ : ℤ → ℝ) (k : ℤ) : ℝ := ∑ i ∈ Finset.Ico 0 k, τ i - ∑ i ∈ Finset.Ico k 0, τ i

lemma sg_zero (τ : ℤ → ℝ) : sg τ 0 = 0 := by simp [sg]
lemma sg_succ (τ : ℤ → ℝ) (k : ℤ) : sg τ (k + 1) = sg τ k + τ k := by
  unfold sg
  rcases le_or_gt 0 k with h | h
  · have e : Finset.Ico 0 (k + 1) = insert k (Finset.Ico 0 k) := by
      ext i; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
    rw [e, Finset.sum_insert (by simp), Finset.Ico_eq_empty (a := k + 1) (b := 0) (by omega),
      Finset.Ico_eq_empty (a := k) (b := 0) (by omega)]; simp [add_comm]
  · have e : Finset.Ico k 0 = insert k (Finset.Ico (k + 1) 0) := by
      ext i; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
    rw [e, Finset.sum_insert (by simp), Finset.Ico_eq_empty (a := 0) (b := k + 1) (by omega),
      Finset.Ico_eq_empty (a := 0) (b := k) (by omega)]; simp

variable {τ : ℤ → ℝ} (h1 : ∀ k, 1 ≤ τ k)
include h1

lemma sg_add (k : ℤ) (n : ℕ) : sg τ k + n ≤ sg τ (k + n) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have := sg_succ τ (k + n)
    push_cast; rw [← add_assoc, ← add_assoc, this]; linarith [h1 (k + n)]

lemma sg_lt {j k : ℤ} (h : j < k) : sg τ j + τ j ≤ sg τ k := by
  obtain ⟨n, hn⟩ := Int.eq_ofNat_of_zero_le (by omega : 0 ≤ k - (j + 1))
  have := sg_add h1 (j + 1) n
  rw [sg_succ, show j + 1 + (n:ℤ) = k by omega] at this
  linarith [Nat.cast_nonneg (α := ℝ) n]

lemma sg_nat (n : ℕ) : (n:ℝ) ≤ sg τ n := by simpa [sg_zero] using sg_add h1 0 n
lemma sg_neg (n : ℕ) : sg τ (-n) ≤ -n := by
  have := sg_add h1 (-(n:ℤ)) n
  rw [neg_add_cancel, sg_zero] at this; linarith
omit h1

variable (β : ℤ → P) (τ)

/-- The part of the glued path that comes from the piece `k`. -/
noncomputable def pc (k : ℤ) (t : ℝ) : ℝ := ext (β k) (min (t - sg τ k) (τ k))

noncomputable def XN (N : ℕ) (t : ℝ) : ℝ :=
  ∑ k ∈ Finset.Ico (-(N:ℤ)) N, pc τ β k t - ∑ k ∈ Finset.Ico (-(N:ℤ)) 0, ext (β k) (τ k)

/-- The glued path. -/
noncomputable def GX (t : ℝ) : ℝ := XN τ β ⌈|t|⌉₊ t

variable {β τ} (h0 : ∀ k, (β k).1 0 = 0)
include h1 h0

omit h1 in
lemma ext_neg {k : ℤ} {t : ℝ} (ht : t ≤ 0) : ext (β k) t = 0 := by
  show (β k).1 t.toNNReal = 0; rw [Real.toNNReal_of_nonpos ht, h0]

lemma pc_right {k : ℤ} {t : ℝ} (ht : t ≤ sg τ k) : pc τ β k t = 0 :=
  ext_neg h0 ((min_le_left _ _).trans (by linarith))
omit h0 h1 in
lemma pc_left {k : ℤ} {t : ℝ} (ht : sg τ k + τ k ≤ t) : pc τ β k t = ext (β k) (τ k) := by
  unfold pc; rw [min_eq_right (by linarith)]

lemma XN_succ {N : ℕ} {t : ℝ} (ht : |t| ≤ N) : XN τ β (N + 1) t = XN τ β N t := by
  obtain ⟨a, b⟩ := abs_le.1 ht
  unfold XN
  have e : Finset.Ico (-((N + 1 : ℕ):ℤ)) (N + 1 : ℕ) = insert (-(N:ℤ) - 1) (insert (N:ℤ) (Finset.Ico (-(N:ℤ)) N)) := by
    ext i; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
  have e' : Finset.Ico (-((N + 1 : ℕ):ℤ)) 0 = insert (-(N:ℤ) - 1) (Finset.Ico (-(N:ℤ)) 0) := by
    ext i; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
  rw [e, e', Finset.sum_insert (by simp only [Finset.mem_Ico, Finset.mem_insert]; omega), Finset.sum_insert (by simp),
    Finset.sum_insert (by simp), pc_right h1 h0 (b.trans (sg_nat h1 N)), pc_left]
  · ring
  · rw [← sg_succ]; exact (by simpa using sg_neg h1 N : sg τ (-(N:ℤ) - 1 + 1) ≤ -N).trans a

lemma XN_eq {N : ℕ} {t : ℝ} (ht : |t| ≤ N) : XN τ β N t = GX τ β t := by
  have : ⌈|t|⌉₊ ≤ N := Nat.ceil_le.2 ht
  unfold GX
  induction N, this using Nat.le_induction with
  | base => rfl
  | succ N hN ih => rw [XN_succ h1 h0 (Nat.ceil_le.1 hN), ih (Nat.ceil_le.1 hN)]

lemma GX_cont : Continuous (GX τ β) := by
  rw [continuous_iff_continuousAt]
  intro t
  obtain ⟨N, hN⟩ := exists_nat_gt |t|
  have hc : Continuous (XN τ β N) := by
    unfold XN
    refine (continuous_finsetSum _ fun k _ => ?_).sub continuous_const
    exact (ext_cont _).comp (by fun_prop)
  refine hc.continuousAt.congr ?_
  filter_upwards [continuous_abs.continuousAt.eventually_lt continuousAt_const hN] with u hu
  exact XN_eq h1 h0 hu.le

omit h1 h0 in
lemma GX_zero : GX τ β 0 = 0 := by simp [GX, XN]

/-- Inside the piece `k` the glued path moves like that piece. -/
lemma GX_piece (k : ℤ) {u : ℝ} (hu : 0 ≤ u) (hu' : u ≤ τ k) :
    GX τ β (sg τ k + u) - GX τ β (sg τ k) = ext (β k) u := by
  obtain ⟨N, hN⟩ := exists_nat_gt (max (max |sg τ k + u| |sg τ k|) |(k:ℝ)|)
  obtain ⟨hN, hk⟩ := max_lt_iff.1 hN
  obtain ⟨a, b⟩ := max_lt_iff.1 hN
  obtain ⟨k1, k2⟩ := abs_lt.1 hk
  have k1 : -(N:ℤ) < k := by exact_mod_cast k1
  have k2 : k < N := by exact_mod_cast k2
  rw [← XN_eq h1 h0 a.le, ← XN_eq h1 h0 b.le]
  unfold XN
  rw [sub_sub_sub_cancel_right, ← Finset.sum_sub_distrib, Finset.sum_eq_single k]
  · rw [pc_right h1 h0 le_rfl, sub_zero]
    unfold pc; rw [add_sub_cancel_left, min_eq_left hu']
  · intro j _ hj
    rcases lt_or_gt_of_ne hj with h | h
    · have := sg_lt h1 h
      rw [pc_left (by linarith), pc_left this, sub_self]
    · have := sg_lt h1 h
      rw [pc_right h1 h0 (by linarith), pc_right h1 h0 (by linarith [h1 k]), sub_self]
  · intro hk; exact absurd (Finset.mem_Ico.2 ⟨by omega, k2⟩) hk
end Glue

/-! ## The pieces satisfy the hypotheses -/

namespace Glue
open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal
open OMA.S_burdzy_concatenated_bounded_brownian_pieces

universe u
variable {Ω : Type u} [mΩ : MeasurableSpace Ω] {Q : Measure Ω} [IsProbabilityMeasure Q] {f : Ω → P} {ℓ : ℝ}

/-- What the path `f` tells up to time `t`. -/
abbrev Gs (f : Ω → P) (t : ℝ≥0) : MeasurableSpace Ω := MeasurableSpace.comap (fun ω => stp t (f ω)) inferInstance

lemma Gs_le (hf : Measurable f) (t : ℝ≥0) : Gs f t ≤ mΩ := ((measurable_stp t).comp hf).comap_le

lemma stp_stp {s t : ℝ≥0} (h : s ≤ t) (w : P) : stp s (stp t w) = stp s w := by
  apply Subtype.ext; funext u
  show w.1 (min (min u s) t) = w.1 (min u s)
  rw [min_eq_left ((min_le_right _ _).trans h)]

omit mΩ in
lemma Gs_mono {s t : ℝ≥0} (h : s ≤ t) : Gs f s ≤ Gs f t := by
  have e : (fun ω => stp s (f ω)) = stp s ∘ fun ω => stp t (f ω) := by
    funext ω; exact (stp_stp h _).symm
  unfold Gs; rw [e, ← MeasurableSpace.comap_comp]
  exact MeasurableSpace.comap_mono (measurable_stp s).comap_le

lemma shift_shift {s t : ℝ≥0} (w : P) : shift t (shift s w) = shift (s + t) w := by
  apply Subtype.ext; funext u
  show (w.1 (s + (t + u)) - w.1 s) - (w.1 (s + t) - w.1 s) = w.1 (s + t + u) - w.1 (s + t)
  rw [add_assoc]; ring

omit [IsProbabilityMeasure Q] in
lemma indep_f (hf : Measurable f) (hl : Q.map f = ν) (r : ℝ≥0) :
    Indep (Gs f r) (MeasurableSpace.comap (fun ω => shift r (f ω)) inferInstance) Q := by
  rw [Indep_iff]
  rintro _ _ ⟨A, hA, rfl⟩ ⟨B, hB, rfl⟩
  have h := (indep_stp_shift r).measure_inter_preimage_eq_mul A B hA hB
  rw [← hl, Measure.map_apply hf ((measurable_stp r hA).inter (measurable_shift r hB)),
    Measure.map_apply hf (measurable_stp r hA), Measure.map_apply hf (measurable_shift r hB)] at h
  exact h

variable (hc : ∀ s : Set Ω, Q s = 0 → MeasurableSet s)
include hc

/-- The filtration of `f` with all null sets added. -/
noncomputable def Es (hf : Measurable f) : Filtration ℝ≥0 mΩ where
  seq t := @eventuallyMeasurableSpace Ω (Gs f t) (ae Q) _
  mono' s t h := by
    rintro A ⟨B, hB, hAB⟩; exact ⟨B, Gs_mono h B hB, hAB⟩
  le' t := by
    have : Q.IsComplete := ⟨hc⟩
    rintro A ⟨B, hB, hAB⟩
    exact NullMeasurableSet.measurable_of_complete ⟨B, Gs_le hf t B hB, hAB⟩

omit [IsProbabilityMeasure Q] in
lemma Gs_le_rc (hf : Measurable f) (t : ℝ≥0) : Gs f t ≤ (Es hc hf).rightCont t :=
  fun A hA => (Es hc hf).le_rightCont t A ⟨A, hA, EventuallyEq.rfl⟩

omit [IsProbabilityMeasure Q] in
lemma rc_le (hf : Measurable f) {s t : ℝ≥0} (h : s < t) : (Es hc hf).rightCont s ≤ Es hc hf t := by
  rw [Filtration.rightCont_eq]; exact iInf₂_le t h

lemma indep_inc (hf : Measurable f) (hl : Q.map f = ν) {s t : ℝ≥0} (h : s ≤ t) :
    Indep ((Es hc hf).rightCont s) (MeasurableSpace.comap (fun ω => (f ω).1 t - (f ω).1 s) inferInstance) Q := by
  let r : ℕ → ℝ≥0 := fun n => s + 1 / ((n:ℝ≥0) + 1)
  let H : ℕ → MeasurableSpace Ω := fun n => MeasurableSpace.comap (fun ω => shift (r n) (f ω)) inferInstance
  have rs : ∀ n, s < r n := fun n => lt_add_of_pos_right _ (by positivity)
  have ra : Antitone r := fun a b hab => by
    show s + _ ≤ s + _
    gcongr
  have Hm : Monotone H := fun a b hab => by
    have e : (fun ω => shift (r a) (f ω)) = shift (r a - r b) ∘ fun ω => shift (r b) (f ω) := by
      funext ω; show _ = shift _ (shift _ _); rw [shift_shift, add_tsub_cancel_of_le (ra hab)]
    show MeasurableSpace.comap _ _ ≤ MeasurableSpace.comap _ _
    rw [e, ← MeasurableSpace.comap_comp]
    exact MeasurableSpace.comap_mono (measurable_shift _).comap_le
  have Hi : ∀ n, Indep (H n) ((Es hc hf).rightCont s) Q := fun n => by
    refine (indep_of_indep_of_le_left ?_ (rc_le hc hf (rs n))).symm
    have h0 := indep_f (Q := Q) hf hl (r n)
    rw [Indep_iff] at h0 ⊢
    rintro A B ⟨A', hA', hAA⟩ hB
    rw [measure_congr hAA, ← h0 A' B hA' hB]
    exact measure_congr (hAA.inter EventuallyEq.rfl)
  have key := indep_iSup_of_monotone Hi (fun n => ((measurable_shift _).comp hf).comap_le)
    ((Es hc hf).rightCont.le s) Hm
  refine (indep_of_indep_of_le_left key ?_).symm
  refine measurable_iff_comap_le.1 ?_
  have rt : Tendsto r atTop (𝓝 s) := by
    have : Tendsto (fun n : ℕ => s + 1 / ((n:ℝ≥0) + 1)) atTop (𝓝 (s + 0)) :=
      tendsto_const_nhds.add tendsto_one_div_add_atTop_nhds_zero_nat
    rwa [add_zero] at this
  refine @measurable_of_tendsto_metrizable _ _ (⨆ n, H n) _ _ _ _
    (fun n ω => (shift (r n) (f ω)).1 (t - r n)) _ (fun n => ?_) (tendsto_pi_nhds.2 fun ω => ?_)
  · exact ((measurable_ev _).comp (comap_measurable _)).mono (le_iSup H n) le_rfl
  · have e : ∀ n, (shift (r n) (f ω)).1 (t - r n) = (f ω).1 (max (r n) t) - (f ω).1 (r n) := fun n => by
      show (f ω).1 (r n + (t - r n)) - _ = _; rw [add_tsub_eq_max]
    simp only [e]
    have c1 : Tendsto (fun n => (f ω).1 (max (r n) t)) atTop (𝓝 ((f ω).1 (max s t))) :=
      ((f ω).2.tendsto _).comp (rt.max tendsto_const_nhds)
    rw [max_eq_right h] at c1
    exact c1.sub (((f ω).2.tendsto _).comp rt)

omit hc [IsProbabilityMeasure Q] in
lemma stop_iff (w : P) (i : ℝ≥0) : nxt ℓ (ext w) 0 ≤ i ↔ nxt ℓ (ext (stp i w)) 0 ≤ i := by
  constructor <;> intro h
  · rwa [nxt_local (ext_cont w) (fun u _ h2 => by rw [ext_stp _ _ _ (h2.trans h), ext_stp _ _ _ i.2]) (ext_cont _)]
  · rwa [nxt_local (ext_cont (stp i w)) (fun u _ h2 => by rw [ext_stp _ _ _ (h2.trans h), ext_stp _ _ _ i.2]) (ext_cont _)]

/-- Each piece, stopped by an active or by a constant rule, satisfies the hypotheses of the problem. -/
theorem piece (hf : Measurable f) (hpre : IsPreBrownianReal (fun t ω => (f ω).1 t) Q) (b : Bool) :
    BrownianPiece Q (fun t ω => (f ω).1 t) (fun ω => (step ℓ (ext (f ω)) 0 b).toNNReal) := by
  have hl := law_of_pre hf hpre
  refine ⟨⟨hpre, .of_forall fun ω => (f ω).2⟩, (Es hc hf).rightCont, inferInstance, fun s hs => ?_, fun t => ?_, fun i => ?_,
    fun s t h => indep_inc hc hf hl h⟩
  · exact (Es hc hf).le_rightCont 0 s ⟨∅, @MeasurableSet.empty _ (Gs f 0), ae_eq_empty.2 hs⟩
  · refine Measurable.stronglyMeasurable (Measurable.mono (ma := Gs f t) ?_ (Gs_le_rc hc hf t) le_rfl)
    have e : (fun ω => (f ω).1 t) = (fun w : P => w.1 t) ∘ fun ω => stp t (f ω) := by
      funext ω; show _ = (f ω).1 (min t t); rw [min_self]
    show Measurable[Gs f t] fun ω => (f ω).1 t
    rw [e]; exact (measurable_ev t).comp (comap_measurable _)
  · refine Gs_le_rc hc hf i _ ?_
    simp only [WithTop.coe_le_coe, Real.toNNReal_le_iff_le_coe]
    cases b
    · exact @MeasurableSet.const _ (Gs f i) ((0:ℝ) + 1 ≤ i)
    · have e : {ω | step ℓ (ext (f ω)) 0 true ≤ i} = (fun ω => stp i (f ω)) ⁻¹' {w | nxt ℓ (ext w) 0 ≤ i} := by
        ext ω; exact stop_iff (f ω) i
      rw [e]
      exact ⟨{w | nxt ℓ (ext w) 0 ≤ i}, measurableSet_le (measurable_nxt' 0) measurable_const, rfl⟩
end Glue

/-! ## Reading the rules off the glued path -/

namespace Glue
open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal
open Burdzy (Om1 P1 bm bm_pre bm_cont measurable_bm bm_zero)
variable {ℓ : ℝ}

/-- An active piece of this kind ends where a piece started at an integer time ends. -/
def Ds (ℓ : ℝ) : Set P := {w | 2 ≤ nxt ℓ (ext w) 0 ∧ nxt ℓ (ext w) 0 < 4}

lemma meas_Ds : MeasurableSet (Ds ℓ) :=
  (measurableSet_le measurable_const (measurable_nxt' 0)).inter (measurableSet_lt (measurable_nxt' 0) measurable_const)

lemma Ds_pos (hℓ : 0 < ℓ) (hQ : ν (Qs ℓ) ≠ 0) : ν (Ds ℓ) ≠ 0 := by
  have h : shift 0 ⁻¹' As ℓ 2 ⊆ Ds ℓ := fun w hw => by
    obtain ⟨a, b⟩ := As_shift hℓ hw
    simp only [NNReal.coe_zero, zero_add, Nat.cast_ofNat] at a b
    have h3 : nxt ℓ (ext w) 0 ≤ 2 + 1 := nxt_le_of (Or.inl ⟨by norm_num, b⟩)
    refine ⟨?_, by linarith⟩
    obtain ⟨c, d⟩ := nxt_hit (ℓ := ℓ) (s := 0) (ext_cont w) (by linarith)
    by_contra hh
    exact absurd d (not_le.2 (a _ (by linarith) (by linarith)))
  intro h0
  have := measure_mono_null h h0
  rw [pre_sh 0 (meas_As ℓ 2), As_measure] at this
  exact mul_ne_zero (pow_ne_zero _ hQ) (Js_pos ℓ) this

section path
variable {β : ℤ → P} {a : ℤ → Bool}

/-- Lengths of the pieces. -/
noncomputable def len (ℓ : ℝ) (a : ℤ → Bool) (β : ℤ → P) (k : ℤ) : ℝ := step ℓ (ext (β k)) 0 (a k)

lemma len_ge (k : ℤ) : 1 ≤ len ℓ a β k := by unfold len; simpa using step_ge (ℓ := ℓ) (w := ext (β k)) (s := 0) (a k)
lemma len_le (k : ℤ) : len ℓ a β k ≤ 4 := by unfold len; simpa using step_le (ℓ := ℓ) (w := ext (β k)) (s := 0) (a k)

/-- The rules can be read off from the glued path. -/
lemma sg_step (h0 : ∀ k, (β k).1 0 = 0) (k : ℤ) :
    sg (len ℓ a β) (k + 1) = step ℓ (GX (len ℓ a β) β) (sg (len ℓ a β) k) (a k) := by
  rw [sg_succ]
  set X := GX (len ℓ a β) β with hX
  set s := sg (len ℓ a β) k with hs
  cases hb : a k with
  | false => simp [len, step, hb]
  | true =>
    have hl : len ℓ a β k = nxt ℓ (ext (β k)) 0 := by simp [len, step, hb]
    have h1 : nxt ℓ (fun u => X (s + u) - X s) 0 = nxt ℓ X (s + 0) - s := nxt_shift s (X s) fun u _ => rfl
    have hXc : Continuous X := GX_cont len_ge h0
    have h2 : nxt ℓ (fun u => X (s + u) - X s) 0 = nxt ℓ (ext (β k)) 0 := by
      refine nxt_local (ext_cont _) (fun u hu hu' => ?_) ((hXc.comp (by fun_prop)).sub continuous_const)
      have := GX_piece len_ge h0 k hu (hl ▸ hu')
      have e0 : ext (β k) 0 = 0 := ext_neg h0 le_rfl
      simp only [add_zero, sub_self, sub_zero, e0]
      exact this
    show s + len ℓ a β k = nxt ℓ X s
    rw [hl, ← h2, h1, add_zero]; ring

/-- If the first of the pieces listed in `l` is of the good kind, a walker started at an integer time of the
recentred path ends where the glued path has its origin. -/
lemma walker (h0 : ∀ k, (β k).1 0 = 0) {l l' : List Bool} (hl : l = true :: l')
    (ha : ∀ i (hi : i < l.length), a (-(l.length : ℤ) + (i:ℕ)) = l[i]) (hd : β (-(l.length : ℤ)) ∈ Ds ℓ) (V : ℝ) :
    ∃ i : ℤ, run ℓ l (fun u => GX (len ℓ a β) β (V + u) - GX (len ℓ a β) β V) i = -V := by
  set X := GX (len ℓ a β) β with hX
  set k : ℤ := -(l.length : ℤ) with hk
  set W : ℝ → ℝ := fun u => X (V + u) - X V with hW
  have hXc : Continuous X := GX_cont len_ge h0
  have hWc : Continuous W := (hXc.comp (by fun_prop)).sub continuous_const
  have h1 := run_seq (ℓ := ℓ) (w := X) (s := sg (len ℓ a β)) (fun k => sg_step h0 k) l k ha
  rw [hk, neg_add_cancel, sg_zero, ← hk] at h1
  set s := sg (len ℓ a β) k with hs
  have hak : a k = true := by
    have := ha 0 (by rw [hl]; simp)
    rw [Nat.cast_zero, add_zero] at this
    rw [hk, this]; simp [hl]
  have hn : nxt ℓ X s = s + nxt ℓ (ext (β k)) 0 := by
    have := sg_step (ℓ := ℓ) (a := a) h0 k
    rw [sg_succ, hak] at this
    simpa [step, len, hak] using this.symm
  have hW1 : nxt ℓ W (s - V) = nxt ℓ X s - V := by
    have := nxt_shift (ℓ := ℓ) (w := X) (w' := W) (s := s - V) V (X V) fun u _ => rfl
    rwa [add_sub_cancel] at this
  have hi := nxt_int (ℓ := ℓ) (w := W) (s := s - V) hWc (by rw [hW1, hn]; linarith [hd.1]) (by rw [hW1, hn]; linarith [hd.2])
  refine ⟨⌈s - V⌉, ?_⟩
  have h2 : run ℓ l W (⌈s - V⌉ : ℤ) = run ℓ l W (s - V) := by
    rw [hl, run_cons, run_cons]
    show run ℓ l' W (nxt ℓ W _) = run ℓ l' W (nxt ℓ W _)
    rw [hi]
  have h3 := run_shift (ℓ := ℓ) (w := X) (w' := W) (s := s - V) (s₀ := s - V) V (X V) (fun u _ => rfl) le_rfl l
  rw [h2, h3, add_sub_cancel, h1, zero_sub]
end path

/-! ### Measurability of the glued path -/
section meas
variable {Ω : Type*} [MeasurableSpace Ω] {f : ℤ → Ω → P} (hf : ∀ k, Measurable (f k)) {a : ℤ → Bool}
include hf

lemma meas_ext_comp {k : ℤ} {g : Ω → ℝ} (hg : Measurable g) : Measurable fun ω => ext (f k ω) (g ω) := by
  have h := measurable_ext.comp ((hf k).prodMk hg)
  exact h

lemma meas_len (k : ℤ) : Measurable fun ω => len ℓ a (fun k => f k ω) k := by
  have h := (measurable_step (ℓ := ℓ) (a k)).comp ((hf k).prodMk (measurable_const (a := (0:ℝ))))
  exact h

lemma meas_sg (k : ℤ) : Measurable fun ω => sg (len ℓ a (fun k => f k ω)) k :=
  (Finset.measurable_sum _ fun i _ => meas_len hf i).sub (Finset.measurable_sum _ fun i _ => meas_len hf i)

lemma meas_GX (t : ℝ) : Measurable fun ω => GX (len ℓ a (fun k => f k ω)) (fun k => f k ω) t := by
  unfold GX XN pc
  refine (Finset.measurable_sum _ fun i _ => ?_).sub (Finset.measurable_sum _ fun i _ => ?_)
  · exact meas_ext_comp hf ((measurable_const.sub (meas_sg hf i)).min (meas_len hf i))
  · exact meas_ext_comp hf (meas_len hf i)
end meas
end Glue

/-! ## Conclusion -/

namespace Glue
open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal
open Burdzy (Om1 P1 bm bm_pre bm_cont measurable_bm bm_zero)
open OMA.S_burdzy_concatenated_bounded_brownian_pieces

universe u

/-! ### The probability space -/

abbrev Om0 : Type := ℤ → Om1
/-- Independent Brownian motions, one for each integer. -/
noncomputable def P0 : Measure Om0 := Measure.infinitePi fun _ => P1
instance : IsProbabilityMeasure P0 := by unfold P0; infer_instance

/-- The same space with all null sets measurable, in any universe. -/
abbrev Om : Type u := ULift.{u} (NullMeasurableSpace Om0 P0)
noncomputable def PQ : Measure Om.{u} := P0.completion.map ULift.up

def e0 (ω : Om.{u}) : Om0 := ω.down

lemma PQ_apply (s : Set Om.{u}) : PQ s = P0 (ULift.up ⁻¹' s) := by
  have h : PQ = P0.completion.map (MeasurableEquiv.ulift.{0, u} (α := NullMeasurableSpace Om0 P0)).symm := rfl
  rw [h, MeasurableEquiv.map_apply]; rfl

lemma measurable_e0 : Measurable e0.{u} := fun s hs => by
  have h : NullMeasurableSet s P0 := hs.nullMeasurableSet
  exact measurable_down (α := NullMeasurableSpace Om0 P0) h

lemma map_e0 : PQ.map e0.{u} = P0 := by
  ext s hs
  rw [Measure.map_apply measurable_e0 hs, PQ_apply]; rfl

instance : IsProbabilityMeasure PQ.{u} := ⟨by rw [PQ_apply]; exact measure_univ⟩

lemma complete (s : Set Om.{u}) (hs : PQ s = 0) : MeasurableSet s := by
  rw [PQ_apply] at hs
  have h : NullMeasurableSet (ULift.up ⁻¹' s : Set Om0) P0 := NullMeasurableSet.of_null hs
  exact measurable_down (α := NullMeasurableSpace Om0 P0) h

/-- The Brownian paths. -/
noncomputable def fk (k : ℤ) (ω : Om.{u}) : P := bmP (e0 ω k)

lemma measurable_fk (k : ℤ) : Measurable (fk.{u} k) :=
  measurable_bmP.comp ((measurable_pi_apply k).comp measurable_e0)

lemma fk_zero (k : ℤ) (ω : Om.{u}) : (fk k ω).1 0 = 0 := bm_zero _

lemma pre_fk (k : ℤ) : IsPreBrownianReal (fun t (ω : Om.{u}) => (fk k ω).1 t) PQ where
  hasLaw I := by
    have h1 : HasLaw (fun ω : Om0 => ω k) P1 P0 :=
      (measurePreserving_eval_infinitePi (fun _ : ℤ => P1) k).hasLaw
    have h2 : HasLaw e0.{u} P0 PQ := ⟨measurable_e0.aemeasurable, map_e0⟩
    exact (bm_pre.hasLaw I).comp (h1.comp h2)

lemma indep_fk : iIndepFun fk.{u} PQ := by
  have h : iIndepFun (fun (k : ℤ) (ω : Om0) => bmP (ω k)) P0 :=
    iIndepFun_infinitePi (P := fun _ : ℤ => P1) (X := fun _ => bmP) fun _ => measurable_bmP
  rw [iIndepFun_iff_measure_inter_preimage_eq_mul] at h ⊢
  intro S A hA
  have := h S hA
  have m : ∀ i, Measurable fun ω : Om0 => bmP (ω i) := fun i => measurable_bmP.comp (measurable_pi_apply i)
  rw [← map_e0.{u}, Measure.map_apply measurable_e0 (Finset.measurableSet_biInter _ fun i hi => m i (hA i hi))] at this
  refine Eq.trans ?_ (this.trans (Finset.prod_congr rfl fun i hi => ?_))
  · congr 1; ext ω; simp only [mem_iInter, mem_preimage]; rfl
  · rw [Measure.map_apply measurable_e0 (m i (hA i hi))]; rfl

/-- The answer to the question is no. -/
theorem glued : ¬ (∀ (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (B : ℤ → ℝ≥0 → Ω → ℝ) (T : ℤ → Ω → ℝ≥0) (S : ℤ → Ω → ℝ)
      (X : ℝ → Ω → ℝ) (c : ℝ),
      (∀ k, BrownianPiece P (B k) (T k)) →
      iIndepFun (fun k ω => (T k ω, fun t => B k (min t (T k ω)) ω)) P →
      (∀ t, AEMeasurable (X t) P) →
      (∀ᵐ ω ∂P, ∀ k, (T k ω : ℝ) < c) →
      (∀ᵐ ω ∂P, Concatenates B T S X ω) → HasBrownianOriginOnExtension P X) := by
  intro main
  obtain ⟨ℓ, hℓ, hQ⟩ := exists_level
  choose m L hmL using fun j : ℕ => exists_block hℓ hQ (2 ^ (j + 1)) (by positivity)
  let B : ℕ → List Bool := fun j => blk (m j) (L j + 1)
  have hB : ∀ j, B j ≠ [] := fun j => by simp [B, blk]
  let a : ℤ → Bool := rul B
  let β : Om.{u} → ℤ → P := fun ω k => fk k ω
  let X : ℝ → Om.{u} → ℝ := fun t ω => GX (len ℓ a (β ω)) (β ω) t
  have b0 : ∀ ω k, (β ω k).1 0 = 0 := fun ω k => fk_zero k ω
  have Xc : ∀ ω, Continuous (X · ω) := fun ω => GX_cont len_ge (b0 ω)
  have Xm : ∀ t, Measurable (X t) := fun t => meas_GX measurable_fk t
  have Tc : ∀ k ω, ((step ℓ (ext (fk k ω)) 0 (a k)).toNNReal : ℝ) = len ℓ a (β ω) k := fun k ω =>
    Real.coe_toNNReal _ (zero_le_one.trans (len_ge (ℓ := ℓ) (a := a) (β := β ω) k))
  have key := main Om PQ (fun k t ω => (fk k ω).1 t) (fun k ω => (step ℓ (ext (fk k ω)) 0 (a k)).toNNReal)
    (fun k ω => sg (len ℓ a (β ω)) k) X 5
    (fun k => piece complete (measurable_fk k) (pre_fk k) (a k)) ?_ (fun t => (Xm t).aemeasurable)
    (.of_forall fun ω k => ?_) (.of_forall fun ω => ⟨Xc ω, sg_zero _, GX_zero, ?_, ?_, fun k => ⟨?_, fun t ht => ?_⟩⟩)
  rotate_left
  · let Φ : ℤ → P → ℝ≥0 × (ℝ≥0 → ℝ) := fun k w =>
      ((step ℓ (ext w) 0 (a k)).toNNReal, fun t => w.1 (min t (step ℓ (ext w) 0 (a k)).toNNReal))
    have ms : ∀ k, Measurable fun w : P => step ℓ (ext w) 0 (a k) := fun k => by
      have h := (measurable_step (ℓ := ℓ) (a k)).comp ((measurable_id (α := P)).prodMk (measurable_const (a := (0:ℝ))))
      exact h
    have mΦ : ∀ k, Measurable (Φ k) := fun k => by
      refine (ms k).real_toNNReal.prodMk (measurable_pi_lambda _ fun t => ?_)
      have h1 : Measurable fun w : P => (((min t (step ℓ (ext w) 0 (a k)).toNNReal : ℝ≥0)) : ℝ) :=
        (measurable_const.min (ms k).real_toNNReal).coe_nnreal_real
      have h2 := measurable_ext.comp ((measurable_id (α := P)).prodMk h1)
      refine (show Measurable fun w : P => w.1 (min t (step ℓ (ext w) 0 (a k)).toNNReal) from ?_)
      convert h2 using 2 with w
      show _ = w.1 (Real.toNNReal _); rw [Real.toNNReal_coe]
    exact indep_fk.comp Φ mΦ
  · rw [Tc]; linarith [len_le (ℓ := ℓ) (a := a) (β := β ω) k]
  · exact tendsto_atTop_mono (fun n => sg_nat len_ge n) tendsto_natCast_atTop_atTop
  · exact tendsto_atBot_mono (fun n => sg_neg len_ge n) (tendsto_neg_atTop_atBot.comp tendsto_natCast_atTop_atTop)
  · show sg (len ℓ a (β ω)) (k + 1) - sg (len ℓ a (β ω)) k = ((step ℓ (ext (fk k ω)) 0 (a k)).toNNReal : ℝ)
    rw [Tc, sg_succ]; ring
  · have ht' : (t:ℝ) ≤ len ℓ a (β ω) k := by rw [← Tc]; exact_mod_cast ht.le
    refine (GX_piece len_ge (b0 ω) k t.2 ht').trans ?_
    show (fk k ω).1 (Real.toNNReal (t:ℝ)) = (fk k ω).1 t; rw [Real.toNNReal_coe]
  -- infinitely many of the leftmost pieces of the blocks are of the good kind
  let kk : ℕ → ℤ := fun j => -((wd B (j + 1)).length : ℤ)
  let E : ℕ → Set Om.{u} := fun j => fk (kk j) ⁻¹' Ds ℓ
  have mE : ∀ j, MeasurableSet (E j) := fun j => measurable_fk _ meas_Ds
  have hE : ∀ j, PQ (E j) = ν (Ds ℓ) := fun j => by
    rw [← law_of_pre (measurable_fk (kk j)) (pre_fk _), Measure.map_apply (measurable_fk _) meas_Ds]
  have hI : iIndepSet E PQ := by
    have inj : Function.Injective kk := fun i j h => by
      have : (wd B (i + 1)).length = (wd B (j + 1)).length := by simp only [kk] at h; omega
      have := (wd_lt hB).injective this; omega
    rw [iIndepSet_iff_meas_biInter mE]
    intro s
    exact (iIndepFun_iff_measure_inter_preimage_eq_mul.1 (indep_fk.precomp inj)) s (sets := fun _ => Ds ℓ)
      fun _ _ => meas_Ds
  have hlim : PQ (limsup E atTop) = 1 := measure_limsup_eq_one mE hI (by
    simp only [hE]; exact ENNReal.tsum_const_eq_top_of_ne_zero (Ds_pos hℓ hQ))
  -- a Brownian origin
  obtain ⟨Ω', _, P', _, π, mπ, hπ, U, mU, hF, hR, hi⟩ := key
  let U' : Ω' → ℝ := mU.mk U
  have mU' : Measurable U' := mU.measurable_mk
  have hU : U =ᵐ[P'] U' := mU.ae_eq_mk
  have Xj : Measurable fun p : ℝ × Om.{u} => X p.1 p.2 := by
    have h := measurable_uncurry_of_continuous_of_measurable (u := X) Xc Xm
    exact h
  let W : ℝ → Ω' → ℝ := fun t ω => X (U' ω + t) (π ω) - X (U' ω) (π ω)
  have Wm : ∀ t, Measurable (W t) := fun t => by
    have h1 := Xj.comp ((mU'.add_const t).prodMk mπ)
    have h2 := Xj.comp (mU'.prodMk mπ)
    exact h1.sub h2
  have Wc : ∀ ω, Continuous (W · ω) := fun ω => ((Xc _).comp (by fun_prop)).sub continuous_const
  have Fe : ∀ᵐ ω ∂P', (fun t : ℝ≥0 => X (U ω + (t:ℝ)) (π ω) - X (U ω) (π ω)) = fun t : ℝ≥0 => W t ω := by
    filter_upwards [hU] with ω h; funext t; simp only [W, h]
  have Re : ∀ᵐ ω ∂P', (fun t : ℝ≥0 => X (U ω - (t:ℝ)) (π ω) - X (U ω) (π ω)) = fun t : ℝ≥0 => W (-t) ω := by
    filter_upwards [hU] with ω h; funext t; simp only [W, h, sub_eq_add_neg]
  have rare : ∀ (j : ℕ) (n : ℤ), P' {ω | ∃ i : ℤ, ⌊run ℓ (wd B (j + 1)) (W · ω) i⌋ = n} ≤ 2 / ((2 ^ (j + 1) : ℕ) : ℝ≥0∞) :=
    fun j n => two_sided Wc Wm (fun ω => by simp [W]) (hF.toIsPreBrownianReal.congr fun t => Fe.mono fun ω h => congrFun h t)
      (hR.toIsPreBrownianReal.congr fun t => Re.mono fun ω h => congrFun h t) (hi.congr Fe Re) _
      (fun z => Hit_small (B := B j) (l := wd B j) (by positivity) (by exact_mod_cast hmL j) z) n
  have null : ∀ n : ℤ, P' (limsup (fun j => {ω | ∃ i : ℤ, ⌊run ℓ (wd B (j + 1)) (W · ω) i⌋ = n}) atTop) = 0 := fun n => by
    refine measure_limsup_atTop_eq_zero (ne_top_of_le_ne_top ?_ (ENNReal.tsum_le_tsum fun j => rare j n))
    have : ∀ j : ℕ, (2:ℝ≥0∞) / ((2 ^ (j + 1) : ℕ) : ℝ≥0∞) = 2⁻¹ ^ j := fun j => by
      push_cast
      rw [pow_succ, ENNReal.div_eq_inv_mul, ENNReal.mul_inv (Or.inr (by simp)) (Or.inr (by simp)), mul_assoc,
        ENNReal.inv_mul_cancel (by simp) (by simp), mul_one, ENNReal.inv_pow]
    simp only [this, ENNReal.tsum_geometric]
    simp
  have hsub : π ⁻¹' limsup E atTop ⊆ ⋃ n : ℤ, limsup (fun j => {ω | ∃ i : ℤ, ⌊run ℓ (wd B (j + 1)) (W · ω) i⌋ = n}) atTop := by
    intro ω hω
    refine mem_iUnion.2 ⟨⌊-U' ω⌋, ?_⟩
    rw [mem_preimage, mem_limsup_iff_frequently_mem] at hω
    rw [mem_limsup_iff_frequently_mem]
    refine hω.mono fun j hj => ?_
    obtain ⟨i, hi⟩ := walker (ℓ := ℓ) (a := a) (β := β (π ω)) (b0 _) (l := wd B (j + 1))
      (l' := List.replicate (m j) false ++ blk (m j) (L j) ++ wd B j) (by simp [wd, B, blk])
      (fun i hi => rul_eq hB (j + 1) i hi) hj (U' ω)
    exact ⟨i, congrArg Int.floor hi⟩
  have h1 : P' (π ⁻¹' limsup E atTop) = 1 := by
    rw [← Measure.map_apply mπ (MeasurableSet.measurableSet_limsup mE), hπ, hlim]
  have h2 := measure_mono_null hsub (measure_iUnion_null null)
  rw [h1] at h2; exact one_ne_zero h2
end Glue

theorem OMA.disproof : ¬ (type_of% @OMA.S_burdzy_concatenated_bounded_brownian_pieces.main) := @Glue.glued
