import OMAStatements.S_g_pl_gd_middle_stepsize_rate
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Positivity
import Mathlib.Topology.Order.IntermediateValue

/-!
# A two-dimensional counterexample in the middle regime

Problem: https://lefttosolve.com/cs/p/g-pl-gd-middle-stepsize-rate
Source for the question: https://arxiv.org/abs/2612.26582
Credit: @thatoneguy006

Take the Moreau envelope of u²/2 + (5/8 - u/2)v on a thin rectangle.
The mixed term allows a step from the top right to switch to the bottom
edge. All optimality and smoothness estimates are proved directly.
-/

noncomputable section
namespace MiddleStep

abbrev E := EuclideanSpace ℝ (Fin 2)

def clip (c t : ℝ) := max 0 (min t c)

lemma bounds {c : ℝ} (hc : 0 ≤ c) (t : ℝ) : clip c t ∈ Set.Icc 0 c :=
  ⟨le_max_left _ _, max_le hc (min_le_right _ _)⟩

lemma cases_clip {c : ℝ} (hc : 0 ≤ c) (t : ℝ) :
    (clip c t = 0 ∧ t ≤ 0) ∨ clip c t = t ∨ (clip c t = c ∧ c ≤ t) := by
  unfold clip
  rcases le_total t c with h | h
  · rw [min_eq_left h]
    rcases le_total t 0 with ht | ht
    · exact .inl ⟨max_eq_left ht, ht⟩
    · exact .inr (.inl (max_eq_right ht))
  · rw [min_eq_right h]
    exact .inr (.inr ⟨max_eq_right hc, h⟩)

structure Fits (x : E) (u v : ℝ) : Prop where
  first : u = clip 1 ((x 0 + v / 2) / 2)
  second : v = clip (1 / 256) (x 1 + u / 2 - 5 / 8)

lemma exists_fit (x : E) : ∃ u v, Fits x u v := by
  let b (u : ℝ) := clip (1 / 256) (x 1 + u / 2 - 5 / 8)
  let a (u : ℝ) := clip 1 ((x 0 + b u / 2) / 2)
  have hc : Continuous (fun u => a u - u) := by unfold a b clip; fun_prop
  obtain ⟨u, _, hu⟩ := intermediate_value_Icc' zero_le_one hc.continuousOn
    (show (0 : ℝ) ∈ Set.Icc (a 1 - 1) (a 0 - 0) from
      ⟨sub_nonpos.mpr (bounds zero_le_one _).2, sub_nonneg.mpr (bounds zero_le_one _).1⟩)
  exact ⟨u, b u, (sub_eq_zero.mp hu).symm, rfl⟩

def U (x : E) := (exists_fit x).choose
def V (x : E) := (exists_fit x).choose_spec.choose

lemma fit (x : E) : Fits x (U x) (V x) := (exists_fit x).choose_spec.choose_spec

def cost (x : E) (u v : ℝ) :=
  (u ^ 2 + (x 0 - u) ^ 2 + (x 1 - v) ^ 2) / 2 + (5 / 8 - u / 2) * v

def f (x : E) := cost x (U x) (V x)
def g (x : E) : E := !₂[x 0 - U x, x 1 - V x]

lemma sq (x : E) : ‖x‖ ^ 2 = (x 0) ^ 2 + (x 1) ^ 2 := by
  simp [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]

lemma dot (x y : E) : inner ℝ x y = x 0 * y 0 + x 1 * y 1 := by
  simp [PiLp.inner_apply, Fin.sum_univ_two, mul_comm]


variable {x y : E} {u v a b : ℝ}

lemma Fits.box (h : Fits x u v) : u ∈ Set.Icc (0 : ℝ) 1 ∧ v ∈ Set.Icc (0 : ℝ) (1/256) :=
  ⟨h.first.symm ▸ bounds zero_le_one _, h.second.symm ▸ bounds (by norm_num) _⟩

lemma clip_ineq {c t z : ℝ} (hz : z ∈ Set.Icc 0 c) :
    0 ≤ (clip c t - t) * (z - clip c t) := by
  rcases cases_clip (hz.1.trans hz.2) t with ⟨h, ht⟩ | h | ⟨h, ht⟩
  · rw [h]
    exact mul_nonneg (sub_nonneg.mpr ht) (sub_nonneg.mpr hz.1)
  · simp [h]
  · rw [h]
    exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr ht) (sub_nonpos.mpr hz.2)

lemma Fits.vi (h : Fits x u v) (k : Fits y a b) :
    0 ≤ (2*u-v/2-x 0)*(a-u) + (v+5/8-u/2-x 1)*(b-v) := by
  have s := clip_ineq (t := (x 0 + v/2)/2) k.box.1
  have t := clip_ineq (t := x 1 + u/2 - 5/8) k.box.2
  rw [← h.first] at s
  rw [← h.second] at t
  linarith

lemma Fits.control (h : Fits x u v) (k : Fits y a b) :
    (u-a)^2 + (v-b)^2 ≤ 2*((x 0-y 0)*(u-a) + (x 1-y 1)*(v-b)) := by
  nlinarith only [h.vi k, k.vi h, sq_nonneg (u-a), sq_nonneg (u-a-(v-b))]

lemma Fits.unique (h : Fits x u v) : U x = u ∧ V x = v := by
  have s := (fit x).control h
  simp only [sub_self, zero_mul, add_zero, mul_zero] at s
  constructor <;> apply sub_eq_zero.mp <;> apply eq_zero_of_pow_eq_zero (n := 2) <;>
    nlinarith only [s, sq_nonneg (U x-u), sq_nonneg (V x-v)]

lemma lip (x y : E) : ‖g x - g y‖ ≤ ‖x - y‖ := by
  apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [sq, sq]
  change ((x 0 - U x) - (y 0 - U y))^2 + ((x 1 - V x) - (y 1 - V y))^2 ≤
    (x 0-y 0)^2+(x 1-y 1)^2
  linarith only [(fit x).control (fit y)]

lemma upper (x y : E) : f y ≤ f x + inner ℝ (g x) (y-x) + ‖y-x‖^2/2 := by
  rw [dot, sq]
  change cost y (U y) (V y) ≤ cost x (U x) (V x) +
    ((x 0-U x)*(y 0-x 0)+(x 1-V x)*(y 1-x 1)) + ((y 0-x 0)^2+(y 1-x 1)^2)/2
  unfold cost
  nlinarith only [(fit y).vi (fit x), sq_nonneg (U x-U y),
    sq_nonneg (V x-V y), sq_nonneg (U x-U y-(V x-V y))]

lemma grad (x : E) : HasGradientAt f (g x) x := by
  rw [hasGradientAt_iff_hasFDerivAt, hasFDerivAt_iff_isLittleO, Asymptotics.isLittleO_iff]
  intro c hc
  apply Metric.eventually_nhds_iff.mpr
  refine ⟨c/2, half_pos hc, ?_⟩
  intro y hy
  rw [dist_eq_norm] at hy
  change ‖f y - f x - inner ℝ (g x) (y-x)‖ ≤ c * ‖y-x‖
  have h := upper y x
  rw [← neg_sub y x, inner_neg_right, norm_neg] at h
  have k := (le_abs_self _).trans ((abs_real_inner_le_norm (g x - g y) (y-x)).trans
    (mul_le_mul_of_nonneg_right (lip x y) (norm_nonneg _)))
  rw [inner_sub_left, norm_sub_rev x y] at k
  have e := mul_le_mul_of_nonneg_right hy.le (norm_nonneg (y-x))
  rw [Real.norm_eq_abs, abs_le]
  constructor <;> nlinarith only [h, k, e, upper x y, sq_nonneg ‖y-x‖]

lemma nonneg (x : E) : 0 ≤ f x := by
  obtain ⟨hu, hv⟩ := (fit x).box
  unfold f cost
  exact add_nonneg (by positivity)
    (mul_nonneg (by linarith [hu.2]) hv.1)

lemma at_zero : f 0 = 0 := by
  have h : Fits 0 0 0 := by constructor <;> norm_num [clip]
  rw [f, h.unique.1, h.unique.2]
  norm_num [cost]

lemma lower : BddBelow (Set.range f) := by
  refine ⟨0, ?_⟩
  rintro _ ⟨x, rfl⟩
  exact nonneg x

lemma infimum : (⨅ y, f y) = 0 := by
  exact le_antisymm ((ciInf_le lower (0 : E)).trans_eq at_zero) (le_ciInf nonneg)

lemma horiz (h : Fits x u v) : u^2-u*v ≤ (x 0-u)^2 := by
  have hv := h.box.2.2
  rcases cases_clip zero_le_one ((x 0+v/2)/2) with ⟨e, _⟩ | e | ⟨e, he⟩
  · rw [h.first.trans e]
    simpa using sq_nonneg (x 0)
  · have t := h.first.trans e
    rw [show x 0-u = u-v/2 by linarith]
    nlinarith [sq_nonneg v]
  · have t := h.first.trans e
    have s := mul_self_le_mul_self (show 0 ≤ u-v/2 by linarith)
      (show u-v/2 ≤ x 0-u by linarith)
    nlinarith [sq_nonneg v]

lemma vert (h : Fits x u v) : 5/4*v ≤ (x 1-v)^2 := by
  have hu := h.box.1.2
  have hv := h.box.2.2
  rcases cases_clip (show (0 : ℝ) ≤ 1/256 by norm_num) (x 1+u/2-5/8) with
    ⟨e, _⟩ | e | ⟨e, he⟩
  · rw [h.second.trans e]
    simpa using sq_nonneg (x 1)
  · have t := h.second.trans e
    nlinarith [sq_nonneg (x 1-v-1/8)]
  · have t := h.second.trans e
    nlinarith [sq_nonneg (x 1-v-1/8)]

lemma pl (x : E) : f x ≤ ‖g x‖^2 := by
  rw [sq]
  change cost x (U x) (V x) ≤ (x 0-U x)^2+(x 1-V x)^2
  unfold cost
  linarith only [horiz (fit x), vert (fit x)]

def start : E := !₂[1023/512, 33/256]
def finish : E := !₂[1025/1536, -29/768]

lemma start_fit : Fits start 1 (1/256) := by
  constructor <;> norm_num [start, clip]

lemma finish_fit : Fits finish (1025/3072) 0 := by
  constructor <;> norm_num [finish, clip]

lemma step : start - (4/3 : ℝ) • g start = finish := by
  unfold g
  rw [start_fit.unique.1, start_fit.unique.2]
  ext i
  fin_cases i <;> norm_num [start, finish]

lemma violation : (1/9 : ℝ) * f start < f finish := by
  unfold f
  rw [start_fit.unique.1, start_fit.unique.2, finish_fit.unique.1, finish_fit.unique.2]
  norm_num [cost, start, finish]

end MiddleStep

open MiddleStep in
theorem OMA.disproof : ¬ (type_of% @OMA.S_g_pl_gd_middle_stepsize_rate.main) := by
  intro claim
  have hg : gradient f = g := gradient_eq grad
  have h := claim 2 1 (1/2) (4/3) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) f (fun x => (grad x).differentiableAt) lower
  rw [hg, infimum] at h
  specialize h (by simpa using lip) (by intro x; norm_num; exact pl x) start
  rw [step] at h
  norm_num at h
  exact (not_le_of_gt violation) h

