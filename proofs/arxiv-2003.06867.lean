import OMAStatements.S_arxiv_2003_06867
import Mathlib
open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal NNReal Topology

namespace OMA.Aux2003

/-! ### tent functions and the covariance identity -/
noncomputable def cl (x : ℝ) : ℝ := max 0 (min x 1)
noncomputable def T (x : ℝ) : ℝ := max 0 (min x (1 - x))
noncomputable def K (x y : ℝ) : ℝ := cl (min x y) * (1 - cl (max x y))

lemma T_cont : Continuous T := by unfold T; fun_prop
lemma T_nonneg (x : ℝ) : 0 ≤ T x := le_max_left _ _
lemma T_le (x : ℝ) : T x ≤ 1 := by
  unfold T
  refine max_le (by norm_num) ?_
  rcases le_total x 1 with h | h
  · exact (min_le_left _ _).trans h
  · exact (min_le_right _ _).trans (by linarith)
lemma T_ne {x : ℝ} (h : T x ≠ 0) : 0 < x ∧ x < 1 := by
  by_contra hh
  apply h
  unfold T
  apply max_eq_left
  by_cases h0 : 0 < x
  · exact (min_le_right _ _).trans (by by_contra h2; exact hh ⟨h0, by linarith⟩)
  · exact (min_le_left _ _).trans (by linarith)
lemma cl0 {x : ℝ} (h : x ≤ 0) : cl x = 0 := max_eq_left ((min_le_left _ _).trans h)
lemma cl1 {x : ℝ} (h : 1 ≤ x) : cl x = 1 := by unfold cl; rw [min_eq_right h]; norm_num
lemma clm {x : ℝ} (h : 0 ≤ x) (h1 : x ≤ 1) : cl x = x := by unfold cl; rw [min_eq_left h1, max_eq_right h]
lemma cl_nonneg (x : ℝ) : 0 ≤ cl x := le_max_left _ _
lemma cl_le (x : ℝ) : cl x ≤ 1 := max_le (by norm_num) (min_le_right _ _)

lemma cases4 (x : ℝ) : (x ≤ 0 ∧ cl x = 0 ∧ cl (2*x) = 0 ∧ cl (2*x-1) = 0 ∧ T x = 0) ∨
    (0 ≤ x ∧ x ≤ 1/2 ∧ cl x = x ∧ cl (2*x) = 2*x ∧ cl (2*x-1) = 0 ∧ T x = x) ∨
    (1/2 ≤ x ∧ x ≤ 1 ∧ cl x = x ∧ cl (2*x) = 1 ∧ cl (2*x-1) = 2*x-1 ∧ T x = 1 - x) ∨
    (1 ≤ x ∧ cl x = 1 ∧ cl (2*x) = 1 ∧ cl (2*x-1) = 1 ∧ T x = 0) := by
  have hT : T x ≠ 0 → _ := T_ne (x := x)
  rcases le_total x 0 with h | h
  · refine Or.inl ⟨h, cl0 h, cl0 (by linarith), cl0 (by linarith), ?_⟩
    by_contra hh; linarith [(T_ne hh).1]
  rcases le_total x (1/2) with h2 | h2
  · refine Or.inr (Or.inl ⟨h, h2, clm h (by linarith), clm (by linarith) (by linarith), cl0 (by linarith), ?_⟩)
    unfold T; rw [min_eq_left (by linarith), max_eq_right h]
  rcases le_total x 1 with h3 | h3
  · refine Or.inr (Or.inr (Or.inl ⟨h2, h3, clm h h3, cl1 (by linarith), clm (by linarith) (by linarith), ?_⟩))
    unfold T; rw [min_eq_right (by linarith), max_eq_right (by linarith)]
  · refine Or.inr (Or.inr (Or.inr ⟨h3, cl1 h3, cl1 (by linarith), cl1 (by linarith), ?_⟩))
    by_contra hh; linarith [(T_ne hh).2]

lemma K_rec (x y : ℝ) : K x y = T x * T y + 1/2 * (K (2*x) (2*y) + K (2*x-1) (2*y-1)) := by
  wlog h : x ≤ y generalizing x y
  · have := this y x (le_of_not_ge h)
    unfold K at this ⊢
    simp only [min_comm y x, max_comm y x, min_comm (2*y) _, max_comm (2*y) _, min_comm (2*y-1) _,
      max_comm (2*y-1) _] at this
    linarith
  unfold K
  rw [min_eq_left h, max_eq_right h, min_eq_left (by linarith), max_eq_right (by linarith),
    min_eq_left (by linarith), max_eq_right (by linarith)]
  rcases cases4 x with ⟨a, e1, e2, e3, e4⟩ | ⟨a, a', e1, e2, e3, e4⟩ | ⟨a, a', e1, e2, e3, e4⟩ | ⟨a, e1, e2, e3, e4⟩ <;>
  rcases cases4 y with ⟨b, f1, f2, f3, f4⟩ | ⟨b, b', f1, f2, f3, f4⟩ | ⟨b, b', f1, f2, f3, f4⟩ | ⟨b, f1, f2, f3, f4⟩ <;>
  rw [e1, e2, e3, e4, f1, f2, f3, f4] <;> first
    | ring1
    | (exfalso; linarith)
    | (have h1 : x = 1/2 := by linarith
       have h2 : y = 1/2 := by linarith
       rw [h1, h2]; norm_num)
    | (have h1 : x = y := by linarith
       have h2 : y = 0 := by linarith
       rw [h1, h2]; norm_num)
    | (have h1 : x = y := by linarith
       have h2 : y = 1 := by linarith
       rw [h1, h2]; norm_num)

lemma sum_double (f : ℕ → ℝ) (n : ℕ) :
    ∑ k ∈ Finset.range (2*n), f k = ∑ k ∈ Finset.range n, (f (2*k) + f (2*k+1)) := by
  induction n with
  | zero => simp
  | succ n ih => rw [Finset.sum_range_succ, ← ih, show 2*(n+1) = 2*n+1+1 by ring,
      Finset.sum_range_succ, Finset.sum_range_succ]; ring

lemma K_iter (x y : ℝ) (J : ℕ) : K x y =
    (∑ j ∈ Finset.range J, (1/2:ℝ)^j * ∑ k ∈ Finset.range (2^j), T (2^j*x-k) * T (2^j*y-k)) +
      (1/2:ℝ)^J * ∑ k ∈ Finset.range (2^J), K (2^J*x-k) (2^J*y-k) := by
  induction J with
  | zero => simp
  | succ J ih =>
    rw [ih, Finset.sum_range_succ, add_assoc]
    congr 1
    rw [pow_succ' 2 J, sum_double, pow_succ, mul_assoc, ← mul_add]
    congr 1
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [K_rec]
    push_cast
    ring_nf

lemma one_term (f : ℕ → ℝ) (u : ℝ) (h : ∀ k, f k ≠ 0 → (k:ℝ) < u ∧ u < k + 1) (N : ℕ) :
    (∑ k ∈ Finset.range N, f k = 0) ∨ ∃ k ∈ Finset.range N, ∑ k ∈ Finset.range N, f k = f k := by
  by_cases hh : ∃ k ∈ Finset.range N, f k ≠ 0
  · obtain ⟨k, hk, hf⟩ := hh
    refine Or.inr ⟨k, hk, Finset.sum_eq_single_of_mem k hk fun l _ hl => ?_⟩
    by_contra hfl
    obtain ⟨a, b⟩ := h k hf
    obtain ⟨c, e⟩ := h l hfl
    apply hl
    have h1 : (k:ℝ) < l + 1 := by linarith
    have h2 : (l:ℝ) < k + 1 := by linarith
    norm_cast at h1 h2
    omega
  · push Not at hh
    exact Or.inl (Finset.sum_eq_zero hh)

lemma K_abs (x y : ℝ) : |K x y| ≤ 1 := by
  unfold K
  rw [abs_le]
  constructor <;> nlinarith [cl_nonneg (min x y), cl_le (min x y), cl_nonneg (max x y), cl_le (max x y)]

lemma K_ne {x y : ℝ} (h : K x y ≠ 0) : 0 < x ∧ x < 1 := by
  by_contra hh
  apply h
  unfold K
  by_cases h0 : 0 < x
  · rw [cl1 (x := max x y)]
    · ring
    · exact le_max_of_le_left (by by_contra h2; exact hh ⟨h0, by linarith⟩)
  · rw [cl0 ((min_le_left _ _).trans (by linarith))]; ring

lemma K_tendsto (x y : ℝ) : Tendsto (fun J : ℕ =>
    ∑ j ∈ Finset.range J, (1/2:ℝ)^j * ∑ k ∈ Finset.range (2^j), T (2^j*x-k) * T (2^j*y-k))
    atTop (𝓝 (K x y)) := by
  have hp : Tendsto (fun J : ℕ => (1/2:ℝ)^J) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero (fun _ => norm_nonneg _) (fun J => ?_) hp
  have h1 := K_iter x y J
  have h2 : |∑ k ∈ Finset.range (2^J), K (2^J*x-k) (2^J*y-k)| ≤ 1 := by
    rcases one_term (fun k => K (2^J*x-k) (2^J*y-k)) (2^J*x) (fun k hk => by
      obtain ⟨a, b⟩ := K_ne hk; constructor <;> linarith) (2^J) with h | ⟨k, _, h⟩
    · simp only [h]; norm_num
    · simp only [h]; exact K_abs _ _
  rw [Real.norm_eq_abs, abs_sub_comm, h1, add_sub_cancel_left, abs_mul, abs_of_nonneg (by positivity)]
  exact mul_le_of_le_one_right (by positivity) h2

/-- time change -/
noncomputable def xt (t : ℝ≥0) : ℝ := (t:ℝ) / (1 + t)

lemma xt_cont : Continuous xt := by
  unfold xt
  refine Continuous.div (by fun_prop) (by fun_prop) (fun t => by positivity)

lemma K_xt (s t : ℝ≥0) : (1 + (s:ℝ)) * (1 + t) * K (xt s) (xt t) = min (s:ℝ) t := by
  wlog h : s ≤ t generalizing s t
  · have := this t s (le_of_not_ge h)
    unfold K at this ⊢
    rw [min_comm, max_comm, mul_comm (1 + (s:ℝ)), this, min_comm]
  have h' : (s:ℝ) ≤ t := h
  have hs : (0:ℝ) ≤ s := s.2
  have ht : (0:ℝ) ≤ t := t.2
  have hx : xt s ≤ xt t := by
    unfold xt; rw [div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith
  unfold K
  rw [min_eq_left hx, max_eq_right hx, min_eq_left h']
  have a : ∀ u : ℝ≥0, cl (xt u) = xt u := fun u => by
    apply clm
    · unfold xt; positivity
    · unfold xt; rw [div_le_one (by positivity)]; linarith
  rw [a, a]; unfold xt
  field_simp
  ring

/-! ### Gaussian noise and the one-dimensional Brownian motion -/
universe u
abbrev Idx := ULift.{u} (Σ _ : ℕ, ℕ)
abbrev Noise := Idx.{u} → ℝ
noncomputable def noise : Measure Noise.{u} := Measure.infinitePi (fun _ : Idx.{u} => gaussianReal 0 1)

instance : IsProbabilityMeasure noise.{u} := by unfold noise; infer_instance

lemma noise_eval (p : Idx.{u}) : noise.{u}.map (fun ω => ω p) = gaussianReal 0 1 :=
  Measure.infinitePi_map_eval _ p

lemma lin_law (F : Finset Idx.{u}) (a : Idx.{u} → ℝ) :
    noise.map (fun ω => ∑ p ∈ F, a p * ω p) = gaussianReal 0 (Real.toNNReal (∑ p ∈ F, a p ^ 2)) := by
  classical
  have hind : iIndepFun (fun (p : Idx.{u}) (ω : Noise.{u}) => a p * ω p) noise :=
    iIndepFun_infinitePi (X := fun p (x : ℝ) => a p * x) (fun p => by fun_prop)
  have hm : ∀ p : Idx.{u}, Measurable (fun ω : Noise.{u} => a p * ω p) := fun p => by fun_prop
  induction F using Finset.induction_on with
  | empty => simp [gaussianReal_zero_var]
  | insert i s hi ih =>
    have h1 : noise.map (fun ω : Noise.{u} => a i * ω i) = gaussianReal 0 (Real.toNNReal (a i ^ 2)) := by
      have : (fun ω : Noise.{u} => a i * ω i) = (fun x => a i * x) ∘ (fun ω => ω i) := rfl
      rw [this, ← Measure.map_map (by fun_prop) (by fun_prop), noise_eval, gaussianReal_map_const_mul]
      congr 1
      · simp
      · ext; simp [Real.coe_toNNReal _ (sq_nonneg (a i))]
    have h2 := (hind.indepFun_finsetSum_of_notMem hm hi).symm
    have h3 := gaussianReal_add_gaussianReal_of_indepFun (P := noise.{u}) h2 h1 (by
      convert ih using 2; ext ω; simp)
    rw [Finset.sum_insert hi, Real.toNNReal_add (sq_nonneg _) (Finset.sum_nonneg fun _ _ => sq_nonneg _)]
    rw [add_zero] at h3
    rw [← h3]
    congr 1
    ext ω
    simp [Finset.sum_insert hi]

noncomputable def r : ℝ := √(1/2)
lemma r_sq : r ^ 2 = 1/2 := Real.sq_sqrt (by norm_num)
lemma r_pos : 0 < r := Real.sqrt_pos.2 (by norm_num)
lemma r_lt : r < 1 := by nlinarith [r_sq, r_pos]

/-- level j of the series -/
noncomputable def L (ω : Noise.{u}) (j : ℕ) (x : ℝ) : ℝ :=
  r ^ j * ∑ k ∈ Finset.range (2^j), ω ⟨⟨j, k⟩⟩ * T (2^j * x - k)

noncomputable def A (ω : Noise.{u}) (j : ℕ) : ℝ :=
  (2*r)^j + r^j * ∑ k ∈ Finset.range (2^j), ω ⟨⟨j, k⟩⟩ ^ 4

lemma A_nonneg (ω : Noise.{u}) (j : ℕ) : 0 ≤ A ω j := by
  have := r_pos
  unfold A; positivity

lemma L_cont (ω : Noise.{u}) (j : ℕ) : Continuous (L ω j) := by
  unfold L
  have := T_cont
  fun_prop

lemma L_meas (j : ℕ) (x : ℝ) : Measurable (fun ω : Noise.{u} => L ω j x) := by
  unfold L; fun_prop

lemma A_meas (j : ℕ) : Measurable (fun ω : Noise.{u} => A ω j) := by
  unfold A; fun_prop

lemma L_sq (ω : Noise.{u}) (j : ℕ) (x : ℝ) : L ω j x ^ 2 ≤ (1/2)^j * A ω j := by
  have hr := r_pos
  have hA := A_nonneg ω j
  unfold L
  rw [mul_pow, ← pow_mul, mul_comm j 2, pow_mul, r_sq]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  rcases one_term (fun k => ω ⟨⟨j, k⟩⟩ * T (2^j * x - k)) (2^j*x) (fun k hk => by
      obtain ⟨a, b⟩ := T_ne (right_ne_zero_of_mul hk); constructor <;> linarith) (2^j) with h | ⟨k, hk, h⟩
  · rw [h]; simpa using hA
  · rw [h, mul_pow]
    set z := ω ⟨⟨j, k⟩⟩
    have h1 : z ^ 4 ≤ ∑ k ∈ Finset.range (2^j), ω ⟨⟨j, k⟩⟩ ^ 4 :=
      Finset.single_le_sum (f := fun k => ω ⟨⟨j, k⟩⟩ ^ 4) (fun _ _ => by positivity) hk
    have h2 : T (2^j * x - k) ^ 2 ≤ 1 := by
      have := T_nonneg (2^j * x - k); have := T_le (2^j * x - k); nlinarith
    have h3 : (2*r)^j * r^j = 1 := by
      rw [← mul_pow, show 2*r*r = 2 * r^2 by ring, r_sq]; norm_num
    have h4 : z^2 ≤ (2*r)^j + r^j * z^4 := by
      have hp : 0 < (2*r)^j := by positivity
      have hq : 0 < r^j := by positivity
      have e : (2*r)^j * r^j * z^2 = z^2 := by rw [h3, one_mul]
      nlinarith [sq_nonneg ((2*r)^j - z^2), sq_nonneg z]
    calc z^2 * T (2^j * x - k) ^ 2 ≤ z^2 * 1 := by gcongr
      _ ≤ (2*r)^j + r^j * z^4 := by rw [mul_one]; exact h4
      _ ≤ A ω j := by unfold A; gcongr

noncomputable def g (ω : Noise.{u}) (j : ℕ) : ℝ := (j+1:ℝ)^2 * ((1/2)^j * A ω j)
noncomputable def G (ω : Noise.{u}) : ℝ≥0∞ := ∑' j, ENNReal.ofReal (g ω j)

lemma g_nonneg (ω : Noise.{u}) (j : ℕ) : 0 ≤ g ω j := by
  have := A_nonneg ω j
  unfold g; positivity

lemma g_meas (j : ℕ) : Measurable (fun ω : Noise.{u} => g ω j) := by
  have := A_meas.{u} j
  unfold g; fun_prop

lemma G_meas : Measurable (G.{u}) := by
  unfold G
  exact Measurable.ennreal_tsum fun j => (g_meas j).ennreal_ofReal

lemma int4 (p : Idx.{u}) : Integrable (fun ω : Noise.{u} => ω p ^ 4) noise ∧
    ∫ ω : Noise.{u}, ω p ^ 4 ∂noise = ∫ x, x ^ 4 ∂(gaussianReal 0 1) := by
  have hi : Integrable (fun x : ℝ => x ^ 4) (gaussianReal 0 1) := by
    have h := (memLp_id_gaussianReal (μ := 0) (v := 1) 4)
    have := h.integrable_norm_pow (p := 4) (by norm_num)
    refine this.congr (ae_of_all _ fun x => ?_)
    simp [Real.norm_eq_abs, Even.pow_abs (show Even 4 by decide)]
  constructor
  · rw [← noise_eval p] at hi
    exact hi.comp_measurable (by fun_prop)
  · rw [← noise_eval p, integral_map (measurable_pi_apply p).aemeasurable (by fun_prop)]

lemma G_int : ∫⁻ ω, G.{u} ω ∂noise ≠ ∞ := by
  unfold G
  rw [lintegral_tsum (fun j => (g_meas j).ennreal_ofReal.aemeasurable)]
  set m : ℝ := ∫ x, x ^ 4 ∂(gaussianReal 0 1) with hm
  have e : ∀ j : ℕ, ∫⁻ ω : Noise.{u}, ENNReal.ofReal (g ω j) ∂noise =
      ENNReal.ofReal ((1+m) * (j+1:ℝ)^2 * r^j) := by
    intro j
    have hs : Integrable (fun ω : Noise.{u} => ∑ k ∈ Finset.range (2^j), ω ⟨⟨j, k⟩⟩ ^ 4) noise :=
      integrable_finsetSum _ fun k _ => (int4 _).1
    have hA : Integrable (fun ω : Noise.{u} => A ω j) noise := by
      unfold A; exact (integrable_const _).add (hs.const_mul _)
    have hA2 : ∫ ω : Noise.{u}, A ω j ∂noise = (2*r)^j + r^j * (2^j * m) := by
      unfold A
      rw [integral_add (integrable_const _) (hs.const_mul _), integral_const_mul,
        integral_finsetSum _ (fun k _ => (int4 _).1)]
      simp [(int4 _).2, hm]
    have hg : Integrable (fun ω : Noise.{u} => g ω j) noise := by
      unfold g; exact (hA.const_mul _).const_mul _
    rw [← ofReal_integral_eq_lintegral_ofReal hg (ae_of_all _ fun ω => g_nonneg ω j)]
    congr 1
    unfold g
    rw [integral_const_mul, integral_const_mul, hA2]
    have : (1/2:ℝ)^j * 2^j = 1 := by rw [← mul_pow]; norm_num
    rw [mul_pow]
    linear_combination ((j+1:ℝ)^2 * r^j * (1+m)) * this
  simp_rw [e]
  have hmn : 0 ≤ m := integral_nonneg fun x => by positivity
  have hsum : Summable (fun j : ℕ => (1+m) * (j+1:ℝ)^2 * r^j) := by
    have hr : ‖r‖ < 1 := by rw [Real.norm_of_nonneg r_pos.le]; exact r_lt
    have h2 := summable_pow_mul_geometric_of_norm_lt_one 2 hr
    have h1 := summable_pow_mul_geometric_of_norm_lt_one 1 hr
    have h0 := summable_pow_mul_geometric_of_norm_lt_one 0 hr
    refine (((h2.add (h1.mul_left 2)).add h0).mul_left (1+m)).congr fun j => ?_
    ring
  exact hsum.tsum_ofReal_ne_top

noncomputable def c2 : ℝ := ∑' j : ℕ, 1/(j+1:ℝ)^2
lemma c2_sum : Summable (fun j : ℕ => 1/(j+1:ℝ)^2) := by
  have := (summable_nat_add_iff 1).2 (Real.summable_one_div_nat_pow.2 (show 1 < 2 by norm_num))
  refine this.congr fun j => by push_cast; rfl
lemma c2_nonneg : 0 ≤ c2 := tsum_nonneg fun j => by positivity

lemma good_sum {ω : Noise.{u}} (h : G ω ≠ ∞) : Summable (g ω) := by
  have := ENNReal.summable_toReal h
  refine this.congr fun j => ENNReal.toReal_ofReal (g_nonneg ω j)

lemma good_G {ω : Noise.{u}} (h : G ω ≠ ∞) : ENNReal.ofReal (∑' j, g ω j) = G ω := by
  unfold G
  exact ENNReal.ofReal_tsum_of_nonneg (g_nonneg ω) (good_sum h)

lemma L_abs (ω : Noise.{u}) (j : ℕ) (x : ℝ) : ‖L ω j x‖ ≤ 1/(j+1:ℝ)^2 + g ω j := by
  have h := L_sq ω j x
  have hp : 0 < (j+1:ℝ)^2 := by positivity
  have h1 : (j+1:ℝ)^2 * L ω j x ^ 2 ≤ g ω j := by unfold g; gcongr
  have h2 : 2 * |L ω j x| ≤ 1/(j+1:ℝ)^2 + (j+1:ℝ)^2 * L ω j x ^ 2 := by
    have e : 1/(j+1:ℝ)^2 + (j+1:ℝ)^2 * L ω j x ^ 2 - 2 * |L ω j x| =
      (1/(j+1:ℝ) - (j+1:ℝ) * |L ω j x|)^2 := by
      rw [← sq_abs (L ω j x)]; field_simp; ring
    nlinarith [sq_nonneg (1/(j+1:ℝ) - (j+1:ℝ) * |L ω j x|)]
  rw [Real.norm_eq_abs]
  have := abs_nonneg (L ω j x)
  linarith

lemma L_summable {ω : Noise.{u}} (h : G ω ≠ ∞) (x : ℝ) : Summable (fun j => L ω j x) :=
  Summable.of_norm_bounded (c2_sum.add (good_sum h)) (fun j => L_abs ω j x)

lemma L_tsum_sq {ω : Noise.{u}} (h : G ω ≠ ∞) (x : ℝ) : (∑' j, L ω j x)^2 ≤ c2 * ∑' j, g ω j := by
  refine le_of_tendsto (((L_summable h x).hasSum.tendsto_sum_nat).pow 2) (Eventually.of_forall fun n => ?_)
  have h1 := Finset.sum_mul_sq_le_sq_mul_sq (Finset.range n) (fun j : ℕ => 1/(j+1:ℝ))
    (fun j => (j+1:ℝ) * L ω j x)
  have e : ∀ j : ℕ, 1/(j+1:ℝ) * ((j+1:ℝ) * L ω j x) = L ω j x := fun j => by field_simp
  simp_rw [e] at h1
  refine h1.trans (mul_le_mul ?_ ?_ (Finset.sum_nonneg fun _ _ => sq_nonneg _) c2_nonneg)
  · simp_rw [div_pow, one_pow]
    exact c2_sum.sum_le_tsum _ (fun _ _ => by positivity)
  · refine (Finset.sum_le_sum fun j _ => ?_).trans ((good_sum h).sum_le_tsum _ (fun j _ => g_nonneg ω j))
    rw [mul_pow]; unfold g
    have := L_sq ω j x
    gcongr

open Classical in
noncomputable def W (t : ℝ≥0) (ω : Noise.{u}) : ℝ :=
  if G ω ≠ ∞ then (1 + (t:ℝ)) * ∑' j, L ω j (xt t) else 0

lemma W_good {ω : Noise.{u}} (h : G ω ≠ ∞) (t : ℝ≥0) :
    W t ω = (1 + (t:ℝ)) * ∑' j, L ω j (xt t) := if_pos h

lemma W_meas (t : ℝ≥0) : Measurable (W.{u} t) := by
  classical
  have hs : MeasurableSet {ω : Noise.{u} | G ω ≠ ∞} := (G_meas (measurableSet_singleton ∞)).compl
  refine measurable_of_tendsto_metrizable (f := fun n ω => if G ω ≠ ∞ then
    (1 + (t:ℝ)) * ∑ j ∈ Finset.range n, L ω j (xt t) else 0) (fun n => ?_) ?_
  · refine Measurable.ite hs ?_ measurable_const
    exact (Finset.measurable_sum _ fun j _ => L_meas j _).const_mul _
  · rw [tendsto_pi_nhds]
    intro ω
    unfold W
    by_cases h : G ω ≠ ∞
    · simp only [if_pos h]
      exact ((L_summable h _).hasSum.tendsto_sum_nat).const_mul _
    · simp only [if_neg h]; exact tendsto_const_nhds

lemma W_cont (ω : Noise.{u}) : Continuous (fun t => W t ω) := by
  unfold W
  by_cases h : G ω ≠ ∞
  · simp only [if_pos h]
    refine Continuous.mul (by fun_prop) ?_
    exact continuous_tsum (fun j => (L_cont ω j).comp xt_cont) (c2_sum.add (good_sum h))
      (fun j t => L_abs ω j _)
  · simp only [if_neg h]; exact continuous_const

lemma W_zero (ω : Noise.{u}) : W 0 ω = 0 := by
  unfold W
  split_ifs
  · have hx : xt 0 = 0 := by simp [xt]
    have : ∀ j, L ω j 0 = 0 := fun j => by
      unfold L
      rw [Finset.sum_eq_zero, mul_zero]
      intro k _
      by_contra hh
      have := (T_ne (right_ne_zero_of_mul hh)).1
      have hk : (0:ℝ) ≤ k := Nat.cast_nonneg k
      linarith
    simp [hx, this]
  · rfl

lemma W_bound (ω : Noise.{u}) (t : ℝ≥0) (ht : t ≤ 1) :
    ENNReal.ofReal (W t ω ^ 2) ≤ ENNReal.ofReal (4 * c2) * G ω := by
  by_cases h : G ω ≠ ∞
  · rw [W_good h, ← good_G h, ← ENNReal.ofReal_mul (by have := c2_nonneg; positivity)]
    apply ENNReal.ofReal_le_ofReal
    have h1 := L_tsum_sq h (xt t)
    have h2 : (t:ℝ) ≤ 1 := ht
    have h3 : (0:ℝ) ≤ t := t.2
    rw [mul_pow, mul_assoc]
    refine mul_le_mul (by nlinarith) h1 (sq_nonneg _) (by norm_num)
  · unfold W; simp [if_neg h]

lemma good_ae : ∀ᵐ ω : Noise.{u} ∂noise, G ω ≠ ∞ := by
  filter_upwards [ae_lt_top G_meas G_int] with ω h using h.ne

lemma map_gaussian_of_tendsto {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (X : ℕ → Ω → ℝ) (Y : Ω → ℝ) (v : ℕ → NNReal) (w : NNReal)
    (hX : ∀ n, Measurable (X n)) (hY : Measurable Y)
    (hg : ∀ n, μ.map (X n) = gaussianReal 0 (v n)) (hv : Tendsto v atTop (𝓝 w))
    (hl : ∀ᵐ ω ∂μ, Tendsto (fun n => X n ω) atTop (𝓝 (Y ω))) :
    μ.map Y = gaussianReal 0 w := by
  haveI : IsProbabilityMeasure (μ.map Y) := Measure.isProbabilityMeasure_map hY.aemeasurable
  apply Measure.ext_of_charFun
  funext t
  have h1 : ∀ n, ∫ ω, Complex.exp (t * X n ω * Complex.I) ∂μ = charFun (gaussianReal 0 (v n)) t := by
    intro n
    rw [← hg n, charFun_apply_real, integral_map (hX n).aemeasurable (by fun_prop)]
  have h2 : Tendsto (fun n => ∫ ω, Complex.exp (t * X n ω * Complex.I) ∂μ) atTop
      (𝓝 (∫ ω, Complex.exp (t * Y ω * Complex.I) ∂μ)) := by
    refine tendsto_integral_of_dominated_convergence (fun _ => 1) ?_ (integrable_const _) ?_ ?_
    · intro n; have := hX n; fun_prop
    · intro n; refine Eventually.of_forall fun ω => ?_
      rw [← Complex.ofReal_mul, Complex.norm_exp_ofReal_mul_I]
    · filter_upwards [hl] with ω h
      have hc : Continuous fun y : ℝ => Complex.exp (t * y * Complex.I) := by fun_prop
      exact (hc.tendsto _).comp h
  simp_rw [h1, charFun_gaussianReal] at h2
  have h3 : Tendsto (fun n => Complex.exp (t * (0:ℝ) * Complex.I - (v n : ℝ) * t ^ 2 / 2)) atTop
      (𝓝 (Complex.exp (t * (0:ℝ) * Complex.I - (w : ℝ) * t ^ 2 / 2))) := by
    have hc : Continuous fun y : NNReal => Complex.exp (t * (0:ℝ) * Complex.I - (y : ℝ) * t ^ 2 / 2) := by fun_prop
    exact (hc.tendsto w).comp hv
  rw [charFun_apply_real, integral_map hY.aemeasurable (by fun_prop), charFun_gaussianReal]
  exact tendsto_nhds_unique h2 h3

/-- law of a linear combination of values of W -/
lemma W_law {ι : Type*} [Fintype ι] (c : ι → ℝ) (τ : ι → ℝ≥0) :
    noise.{u}.map (fun ω => ∑ i, c i * W (τ i) ω) =
      gaussianReal 0 (Real.toNNReal (∑ i, ∑ i', c i * c i' * min (τ i : ℝ) (τ i'))) := by
  classical
  let F : ℕ → Finset Idx.{u} := fun J =>
    ((Finset.range J).sigma (fun j => Finset.range (2^j))).map Equiv.ulift.symm.toEmbedding
  let a : Idx.{u} → ℝ := fun p => ∑ i, c i * (1 + (τ i : ℝ)) * (r ^ p.down.1 * T (2^p.down.1 * xt (τ i) - p.down.2))
  have hF : ∀ J (f : Idx.{u} → ℝ), ∑ p ∈ F J, f p = ∑ j ∈ Finset.range J, ∑ k ∈ Finset.range (2^j), f ⟨⟨j,k⟩⟩ := by
    intro J f
    simp only [F, Finset.sum_map]
    rw [Finset.sum_sigma]
    rfl
  refine map_gaussian_of_tendsto noise (fun J ω => ∑ p ∈ F J, a p * ω p) _
    (fun J => Real.toNNReal (∑ p ∈ F J, a p ^ 2)) _ (fun J => by fun_prop)
    (Finset.measurable_sum _ fun i _ => (W_meas (τ i)).const_mul _) (fun J => lin_law _ _) ?_ ?_
  · refine (continuous_real_toNNReal.tendsto _).comp ?_
    have hJ : ∀ J, ∑ p ∈ F J, a p ^ 2 = ∑ i, ∑ i', c i * c i' * ((1 + (τ i:ℝ)) * (1 + τ i') *
        ∑ j ∈ Finset.range J, (1/2:ℝ)^j * ∑ k ∈ Finset.range (2^j), T (2^j*xt (τ i)-k) * T (2^j*xt (τ i')-k)) := by
      intro J
      simp only [a, sq, Finset.sum_mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i' _ => ?_
      rw [hF]
      simp only [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => ?_
      have hr : (1/2:ℝ)^j = r^j * r^j := by rw [← mul_pow, ← sq, r_sq]
      rw [hr]; ring
    simp_rw [hJ]
    refine tendsto_finsetSum _ fun i _ => tendsto_finsetSum _ fun i' _ => ?_
    rw [← K_xt]
    exact ((K_tendsto _ _).const_mul _).const_mul _
  · filter_upwards [good_ae] with ω h
    have hJ : ∀ J, ∑ p ∈ F J, a p * ω p = ∑ i, c i * ((1 + (τ i:ℝ)) * ∑ j ∈ Finset.range J, L ω j (xt (τ i))) := by
      intro J
      simp only [a, Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [hF]
      simp only [L, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => ?_
      ring
    simp_rw [hJ, W_good h]
    exact tendsto_finsetSum _ fun i _ => (((L_summable h _).hasSum.tendsto_sum_nat).const_mul _).const_mul _

lemma W_eval_law (t : ℝ≥0) : noise.{u}.map (W t) = gaussianReal 0 t := by
  have h := W_law.{u} (ι := Unit) (fun _ => 1) (fun _ => t)
  simpa using h

lemma W_sub_law (s t : ℝ≥0) (hst : s ≤ t) :
    noise.{u}.map (fun ω => W t ω - W s ω) = gaussianReal 0 (t - s) := by
  have h := W_law.{u} (ι := Fin 2) ![1, -1] ![t, s]
  have h' : (s:ℝ) ≤ t := hst
  simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, one_mul, neg_mul, mul_neg,
    neg_neg, min_self, min_eq_left h', min_eq_right h', ← sub_eq_add_neg] at h
  rw [h]
  congr 1
  ext
  rw [NNReal.coe_sub hst, Real.coe_toNNReal _ (by linarith)]
  ring

lemma W_gp : IsGaussianProcess W noise.{u} where
  hasGaussianLaw I := by
    refine ⟨isGaussian_of_map_eq_gaussianReal fun Λ => ?_⟩
    refine ⟨0, Real.toNNReal (∑ i : I, ∑ i' : I, Λ (Pi.single i 1) * Λ (Pi.single i' 1) *
      min ((i : ℝ≥0) : ℝ) (i' : ℝ≥0)), ?_⟩
    · have hm : Measurable (fun ω : Noise.{u} => I.restrict fun x => W x ω) :=
        measurable_pi_lambda _ fun i => W_meas _
      rw [Measure.map_map Λ.continuous.measurable hm]
      have e : (⇑Λ ∘ fun ω : Noise.{u} => I.restrict fun x => W x ω) =
          fun ω => ∑ i : I, Λ (Pi.single i 1) * W (i : ℝ≥0) ω := by
        funext ω
        have := LinearMap.pi_apply_eq_sum_univ Λ.toLinearMap (I.restrict fun x => W x ω)
        simp only [Function.comp_apply]
        refine this.trans (Finset.sum_congr rfl fun i _ => ?_)
        have e1 : (fun j => if i = j then (1:ℝ) else 0) = Pi.single i 1 := by
          funext j; simp [Pi.single_apply, eq_comm]
        rw [smul_eq_mul, mul_comm, e1]
        rfl
      rw [e]
      exact W_law _ _

lemma W_pre : IsPreBrownianReal W noise.{u} := by
  have hv : ∀ t, Var[W t; noise.{u}] = t := fun t => by
    have := variance_id_gaussianReal (μ := 0) (v := t)
    rw [← W_eval_law.{u} t, variance_map (by fun_prop) (W_meas t).aemeasurable] at this
    simpa using this
  refine W_gp.isPreBrownianReal_of_covariance (fun t => ?_) (fun s t hst => ?_)
  · have := integral_id_gaussianReal (μ := 0) (v := t)
    rw [← W_eval_law.{u} t, integral_map (W_meas t).aemeasurable (by fun_prop)] at this
    simpa using this
  · have h := variance_sub (W_gp.{u}.hasGaussianLaw_eval t).memLp_two (W_gp.{u}.hasGaussianLaw_eval s).memLp_two
    have h2 : Var[W t - W s; noise.{u}] = t - s := by
      have := variance_id_gaussianReal (μ := 0) (v := t - s)
      rw [← W_sub_law.{u} s t hst, variance_map (Y := fun ω : Noise.{u} => W t ω - W s ω) (by fun_prop)
        ((W_meas t).sub (W_meas s)).aemeasurable] at this
      rw [NNReal.coe_sub hst] at this
      exact this
    rw [h2, hv, hv] at h
    rw [covariance_comm]
    linarith

/-! ### d-dimensional Brownian motion -/
abbrev Om (d : ℕ) := Fin d → Noise.{u}
noncomputable def mu (d : ℕ) : Measure (Om.{u} d) := Measure.pi (fun _ => noise.{u})
instance (d : ℕ) : IsProbabilityMeasure (mu.{u} d) := by unfold mu; infer_instance

noncomputable def B (d : ℕ) (t : ℝ≥0) (ω : Om.{u} d) : Fin d → ℝ := fun i => W t (ω i)

lemma B_meas (d : ℕ) (t : ℝ≥0) : Measurable (B.{u} d t) :=
  measurable_pi_lambda _ fun i => (W_meas t).comp (measurable_pi_apply i)

lemma mu_eval (d : ℕ) (i : Fin d) : (mu.{u} d).map (fun ω => ω i) = noise :=
  (measurePreserving_eval (fun _ : Fin d => noise.{u}) i).map_eq

lemma B_law (d : ℕ) (t : ℝ≥0) : (mu.{u} d).map (B d t) = Measure.pi (fun _ => gaussianReal 0 t) := by
  unfold mu B
  have : ∀ _i : Fin d, SigmaFinite (noise.{u}.map (W t)) := fun _ => by rw [W_eval_law]; infer_instance
  rw [Measure.pi_map_pi (f := fun _ => W t) (fun _ => (W_meas t).aemeasurable)]
  simp_rw [W_eval_law]

lemma B_sub_law (d : ℕ) (s t : ℝ≥0) (hst : s ≤ t) :
    (mu.{u} d).map (fun ω => B d t ω - B d s ω) = Measure.pi (fun _ => gaussianReal 0 (t - s)) := by
  unfold mu B
  have : ∀ _i : Fin d, SigmaFinite (noise.{u}.map (fun ω => W t ω - W s ω)) := fun _ => by
    rw [W_sub_law s t hst]; infer_instance
  have := Measure.pi_map_pi (μ := fun _ : Fin d => noise.{u}) (f := fun _ ω => W t ω - W s ω)
    (fun _ => ((W_meas t).sub (W_meas s)).aemeasurable)
  simp_rw [W_sub_law s t hst] at this
  exact this

lemma B_indep (d m : ℕ) (t : Fin (m + 1) → ℝ≥0) (ht : StrictMono t) :
    iIndepFun (fun (i : Fin m) ω => B.{u} d (t i.succ) ω - B d (t i.castSucc) ω) (mu d) := by
  set D : Fin m → Noise.{u} → ℝ := fun m ω => W (t m.succ) ω - W (t m.castSucc) ω with hD
  have hDm : ∀ m, Measurable (D m) := fun m => (W_meas _).sub (W_meas _)
  have hDg : HasGaussianLaw (fun ω m => D m ω) noise := W_gp.{u}.hasGaussianLaw_increments
  have hDi : iIndepFun D noise := W_pre.{u}.hasIndepIncrements m t ht.monotone
  have hcoord : iIndepFun (fun (i : Fin d) (ω : Om.{u} d) => (fun m => D m (ω i))) (mu d) :=
    iIndepFun_pi (X := fun _ ω m => D m ω) (fun i => (measurable_pi_lambda _ hDm).aemeasurable)
  have hG : HasGaussianLaw (fun (ω : Om.{u} d) (i : Fin d) m => D m (ω i)) (mu d) := by
    refine hcoord.hasGaussianLaw fun i => ⟨?_⟩
    have := hDg.isGaussian_map
    rw [← mu_eval d i, Measure.map_map (measurable_pi_lambda _ hDm) (measurable_pi_apply i)] at this
    exact this
  have hG2 : HasGaussianLaw (fun (ω : Om.{u} d) (m : Fin m) (i : Fin d) => D m (ω i)) (mu d) :=
    hG.map_fun (ContinuousLinearMap.pi fun m' : Fin m => ContinuousLinearMap.pi fun i : Fin d =>
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin m => ℝ) m').comp
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin d => Fin m → ℝ) i))
  have hL2 : ∀ m' i, MemLp (fun ω : Om.{u} d => D m' (ω i)) 2 (mu d) := fun m' i =>
    ((hG2.eval m').eval i).memLp_two
  refine HasGaussianLaw.iIndepFun_of_covariance_eval (X := fun m' i (ω : Om.{u} d) => D m' (ω i)) hG2 ?_
  intro a b hab k l
  by_cases hkl : k = l
  · subst hkl
    have h0 := (hDi.indepFun hab).covariance_eq_zero (hDg.eval a).memLp_two (hDg.eval b).memLp_two
    rw [← mu_eval d k, covariance_map_fun (Z := fun ω : Om.{u} d => ω k) (hDm a).aestronglyMeasurable
      (hDm b).aestronglyMeasurable (measurable_pi_apply k).aemeasurable] at h0
    exact h0
  · refine IndepFun.covariance_eq_zero ?_ (hL2 a k) (hL2 b l)
    exact (hcoord.indepFun hkl).comp (measurable_pi_apply a) (measurable_pi_apply b)

section
open OMA.S_arxiv_2003_06867

lemma fderiv_coord_mul {d : ℕ} (u : Space d → ℝ) (hu : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) u) (i : Fin d) (x : Space d) :
    fderiv ℝ (fun y => y i * u y) x (Pi.single i 1) = u x + x i * fderiv ℝ u x (Pi.single i 1) := by
  have h1 : HasFDerivAt (fun y : Space d => y i) (ContinuousLinearMap.proj i) x :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin d => ℝ) i).hasFDerivAt
  have h2 : HasFDerivAt u (fderiv ℝ u x) x :=
    ((hu.differentiable (by simp)) x).hasFDerivAt
  rw [(h1.fun_mul h2).fderiv]
  simp
  ring

lemma ibp_coord {d : ℕ} (u : Space d → ℝ) (hu : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) u) (hc : HasCompactSupport u)
    (i : Fin d) :
    ∫ x, u x ^ 2 = -2 * ∫ x, x i * u x * fderiv ℝ u x (Pi.single i 1) := by
  have hdiff : Differentiable ℝ u := hu.differentiable (by simp)
  have hcont : Continuous u := hu.continuous
  have hcd : Continuous (fun x => fderiv ℝ u x (Pi.single i 1)) :=
    ((hu.continuous_fderiv (by simp)).clm_apply continuous_const)
  have key := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable (μ := volume)
    (f := fun y : Space d => y i * u y) (g := u) (v := Pi.single i 1) ?_ ?_ ?_ ?_ ?_
  · simp only [fderiv_coord_mul u hu i] at key
    have e1 : ∫ x, (u x + x i * fderiv ℝ u x (Pi.single i 1)) * u x
        = (∫ x, u x ^ 2) + ∫ x, x i * u x * fderiv ℝ u x (Pi.single i 1) := by
      have hA : Integrable (fun x => u x ^ 2) :=
        (hcont.pow 2).integrable_of_hasCompactSupport (by
          simpa [Pi.pow_apply, sq] using hc.mul_left (f' := u))
      have hB : Integrable (fun x : Space d => x i * u x * fderiv ℝ u x (Pi.single i 1)) :=
        ((continuous_apply i).mul hcont |>.mul hcd).integrable_of_hasCompactSupport
          (hc.mul_left.mul_right)
      rw [← integral_add hA hB]
      congr 1; funext x; ring
    rw [e1] at key
    linarith
  · simp only [fderiv_coord_mul u hu i]
    exact (((hcont.add ((continuous_apply i).mul hcd)).mul hcont)).integrable_of_hasCompactSupport
      hc.mul_left
  · exact ((continuous_apply i).mul hcont |>.mul hcd).integrable_of_hasCompactSupport
      (hc.mul_left.mul_right)
  · exact ((continuous_apply i).mul hcont |>.mul hcont).integrable_of_hasCompactSupport
      hc.mul_left
  · intro x _; exact ((differentiable_apply i).mul hdiff) x
  · intro x _; exact hdiff x



lemma rayleigh_ball {d : ℕ} (hd : 0 < d) (ρ : ℝ) (hρ : 0 < ρ) (u : Space d → ℝ) (hu : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) u)
    (hc : HasCompactSupport u) (hs : tsupport u ⊆ {x | ∑ i, x i ^ 2 < ρ}) :
    ((d : ℝ) ^ 2 / (4 * ρ)) * ∫ x, u x ^ 2 ≤ ∫ x, ∑ i : Fin d, (fderiv ℝ u x (Pi.single i 1)) ^ 2 := by
  have hcont : Continuous u := hu.continuous
  have hcd : ∀ i : Fin d, Continuous (fun x => fderiv ℝ u x (Pi.single i 1)) := fun i =>
    ((hu.continuous_fderiv (by simp)).clm_apply continuous_const)
  have hA : Integrable (fun x => u x ^ 2) :=
    (hcont.pow 2).integrable_of_hasCompactSupport (by
      simpa [Pi.pow_apply, sq] using hc.mul_left (f' := u))
  have hB : ∀ i : Fin d, Integrable (fun x : Space d => x i * u x * fderiv ℝ u x (Pi.single i 1)) :=
    fun i => ((continuous_apply i).mul hcont |>.mul (hcd i)).integrable_of_hasCompactSupport
      (hc.mul_left.mul_right)
  have hG : Integrable (fun x => ∑ i : Fin d, (fderiv ℝ u x (Pi.single i 1)) ^ 2) := by
    refine integrable_finsetSum _ (fun i _ => ?_)
    refine ((hcd i).pow 2).integrable_of_hasCompactSupport ?_
    have : HasCompactSupport (fun x => fderiv ℝ u x (Pi.single i 1)) := by
      apply (hc.fderiv (𝕜 := ℝ)).mono'
      intro x hx
      apply subset_tsupport
      intro h; apply hx; simp [h]
    simpa [Pi.pow_apply, sq] using this.mul_left (f' := fun x => fderiv ℝ u x (Pi.single i 1))
  set a : ℝ := (d : ℝ) / (2 * ρ) with ha
  have hapos : 0 < a := by positivity
  -- d ∫u² = -2 ∑ ∫ x_i u ∂_i u
  have hsum : (d : ℝ) * ∫ x, u x ^ 2 = ∫ x, ∑ i : Fin d, (-2) * (x i * u x * fderiv ℝ u x (Pi.single i 1)) := by
    rw [integral_finsetSum _ (fun i _ => (hB i).const_mul _)]
    simp_rw [integral_const_mul]
    rw [Finset.sum_congr rfl (fun i _ => (ibp_coord u hu hc i).symm)]
    simp
  have hpt : ∀ x, ∑ i : Fin d, (-2) * (x i * u x * fderiv ℝ u x (Pi.single i 1))
      ≤ a * (ρ * u x ^ 2) + a⁻¹ * ∑ i : Fin d, (fderiv ℝ u x (Pi.single i 1)) ^ 2 := by
    intro x
    have h1 : ∀ i : Fin d, (-2) * (x i * u x * fderiv ℝ u x (Pi.single i 1))
        ≤ a * (x i ^ 2 * u x ^ 2) + a⁻¹ * (fderiv ℝ u x (Pi.single i 1)) ^ 2 := by
      intro i
      have := sq_nonneg (a * x i * u x + fderiv ℝ u x (Pi.single i 1))
      rw [← sub_nonneg]
      have e : a * (x i ^ 2 * u x ^ 2) + a⁻¹ * fderiv ℝ u x (Pi.single i 1) ^ 2 -
          -2 * (x i * u x * fderiv ℝ u x (Pi.single i 1)) =
          a⁻¹ * (a * x i * u x + fderiv ℝ u x (Pi.single i 1)) ^ 2 := by
        field_simp; ring
      rw [e]; positivity
    refine (Finset.sum_le_sum (fun i _ => h1 i)).trans ?_
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.sum_mul]
    refine add_le_add (mul_le_mul_of_nonneg_left ?_ hapos.le) le_rfl
    by_cases hx : x ∈ tsupport u
    · have := hs hx
      simp only [Set.mem_ofPred_eq] at this
      nlinarith [sq_nonneg (u x)]
    · rw [image_eq_zero_of_notMem_tsupport hx]; simp
  have hL : Integrable (fun x : Space d => ∑ i : Fin d, (-2) * (x i * u x * fderiv ℝ u x (Pi.single i 1))) :=
    integrable_finsetSum _ (fun i _ => (hB i).const_mul _)
  have hR : Integrable (fun x : Space d => a * (ρ * u x ^ 2) + a⁻¹ * ∑ i : Fin d, (fderiv ℝ u x (Pi.single i 1)) ^ 2) :=
    ((hA.const_mul ρ).const_mul a).add (hG.const_mul a⁻¹)
  have hint := integral_mono hL hR hpt
  · rw [← hsum, integral_add ((hA.const_mul ρ).const_mul a) (hG.const_mul a⁻¹), integral_const_mul,
      integral_const_mul, integral_const_mul] at hint
    have hI : 0 ≤ ∫ x, u x ^ 2 := integral_nonneg (fun x => sq_nonneg _)
    have : (d : ℝ) / 2 * ∫ x, u x ^ 2 ≤ a⁻¹ * ∫ x, ∑ i : Fin d, (fderiv ℝ u x (Pi.single i 1)) ^ 2 := by
      have e : a * (ρ * ∫ x, u x ^ 2) = (d:ℝ) / 2 * ∫ x, u x ^ 2 := by rw [ha]; field_simp
      rw [e] at hint; linarith
    rw [ha, inv_div] at this
    have h2 : (0:ℝ) < 2 * ρ / d := by positivity
    calc (d : ℝ) ^ 2 / (4 * ρ) * ∫ x, u x ^ 2 = (d / (2 * ρ)) * ((d : ℝ) / 2 * ∫ x, u x ^ 2) := by
          field_simp; ring
      _ ≤ (d / (2 * ρ)) * (2 * ρ / d * ∫ x, ∑ i : Fin d, (fderiv ℝ u x (Pi.single i 1)) ^ 2) := by gcongr
      _ = _ := by field_simp

/-! ### ball -/
def ball (d : ℕ) (ρ : ℝ) : Set (Space d) := {x | ∑ i, x i ^ 2 < ρ}

lemma ball_open (d : ℕ) (ρ : ℝ) : IsOpen (ball d ρ) :=
  isOpen_lt (by fun_prop) continuous_const

lemma ball_dom (d : ℕ) {ρ : ℝ} (hρ : 0 < ρ) : IsSymmetricConvexDomain (ball d ρ) := by
  refine ⟨⟨0, by simpa [ball] using hρ⟩, ball_open d ρ, ?_, ?_, ?_⟩
  · refine (Metric.isBounded_closedBall (x := (0 : Space d)) (r := ρ + 1)).subset fun x hx => ?_
    rw [mem_closedBall_zero_iff, pi_norm_le_iff_of_nonneg (by linarith)]
    intro i
    have h1 : x i ^ 2 ≤ ∑ i, x i ^ 2 :=
      Finset.single_le_sum (f := fun i => x i ^ 2) (fun _ _ => sq_nonneg _) (Finset.mem_univ i)
    have h2 : ∑ i, x i ^ 2 < ρ := hx
    rw [Real.norm_eq_abs]
    apply abs_le_of_sq_le_sq _ (by linarith)
    nlinarith
  · intro x hx y hy a b ha hb hab
    have hx' : ∑ i, x i ^ 2 < ρ := hx
    have hy' : ∑ i, y i ^ 2 < ρ := hy
    show ∑ i, (a • x + b • y) i ^ 2 < ρ
    have h1 : ∑ i, (a • x + b • y) i ^ 2 ≤ a * ∑ i, x i ^ 2 + b * ∑ i, y i ^ 2 := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun i _ => ?_
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      have e : b = 1 - a := by linarith
      subst e
      nlinarith [mul_nonneg (mul_nonneg ha hb) (sq_nonneg (x i - y i))]
    rcases ha.eq_or_lt with h | h
    · subst h
      have : b = 1 := by linarith
      subst this; linarith
    · nlinarith
  · intro x hx i
    have hx' : ∑ i, x i ^ 2 < ρ := hx
    show ∑ j, (Function.update x i (-x i)) j ^ 2 < ρ
    refine lt_of_eq_of_lt (Finset.sum_congr rfl fun j _ => ?_) hx'
    by_cases h : j = i
    · subst h; simp
    · simp [h]

lemma eig_ball {d : ℕ} (hd : 0 < d) {ρ : ℝ} (hρ : 0 < ρ) :
    (d:ℝ)^2 / (4 * ρ) ≤ firstDirichletEigenvalue (ball d ρ) := by
  unfold firstDirichletEigenvalue
  have h0 : ball d ρ ∈ 𝓝 (0 : Space d) := (ball_open d ρ).mem_nhds (by simpa [ball] using hρ)
  refine le_csInf ?_ ?_
  · obtain ⟨f, hf1, hf2, hf3, _, hf5⟩ := exists_contDiff_tsupport_subset (n := (⊤ : ℕ∞)) h0
    refine ⟨_, f, ?_, hf3, hf2, hf1, rfl⟩
    intro h; rw [h] at hf5; simp at hf5
  · rintro q ⟨v, hv0, hv1, hv2, hv3, rfl⟩
    have hpos : 0 < ∫ x, v x ^ 2 := by
      have hc : Continuous fun x => v x ^ 2 := hv1.continuous.pow 2
      obtain ⟨x0, hx0⟩ := Function.ne_iff.1 hv0
      refine hc.integral_pos_of_hasCompactSupport_nonneg_nonzero ?_ (fun x => sq_nonneg _) (x := x0) ?_
      · have := HasCompactSupport.mul_left (f := v) (f' := v) hv2
        simp only [sq]; exact this
      · simpa using hx0
    rw [le_div_iff₀ hpos]
    exact rayleigh_ball hd ρ hρ v hv1 hv2 hv3

lemma H_int : ∃ C : ℝ, 0 < C ∧ ∫⁻ ω, (ENNReal.ofReal (4 * c2) * G.{u} ω) ∂noise ≤ ENNReal.ofReal C := by
  rw [lintegral_const_mul _ G_meas]
  set I := ENNReal.ofReal (4 * c2) * ∫⁻ ω, G.{u} ω ∂noise with hI
  have hf : I ≠ ∞ := ENNReal.mul_ne_top ENNReal.ofReal_ne_top G_int
  refine ⟨I.toReal + 1, by positivity, ?_⟩
  rw [← ENNReal.ofReal_toReal hf]
  apply ENNReal.ofReal_le_ofReal
  rw [ENNReal.toReal_ofReal ENNReal.toReal_nonneg]; linarith

lemma exit_ball {C : ℝ} (hC : 0 < C)
    (hI : ∫⁻ ω, (ENNReal.ofReal (4 * c2) * G.{u} ω) ∂noise ≤ ENNReal.ofReal C) {d : ℕ} (hd : 0 < d) :
    1/2 ≤ exitMoment (mu.{u} d) (B d) 1 (ball d (2 * d * C)) 0 := by
  set S : Om.{u} d → ℝ≥0∞ := fun ω => ∑ i, ENNReal.ofReal (4 * c2) * G (ω i) with hS
  have hd' : (0:ℝ) < d := by exact_mod_cast hd
  have hSm : Measurable S := Finset.measurable_sum _ fun i _ =>
    (G_meas.comp (measurable_pi_apply i)).const_mul _
  have hSi : ∫⁻ ω, S ω ∂(mu.{u} d) ≤ ENNReal.ofReal (d * C) := by
    show ∫⁻ ω : Om.{u} d, ∑ i, ENNReal.ofReal (4 * c2) * G (ω i) ∂(mu d) ≤ _
    rw [lintegral_finsetSum _ (f := fun (i : Fin d) (ω : Om.{u} d) => ENNReal.ofReal (4 * c2) * G (ω i)) (fun i _ => (G_meas.comp (measurable_pi_apply i)).const_mul _)]
    have : ∀ i : Fin d, ∫⁻ ω, ENNReal.ofReal (4 * c2) * G (ω i) ∂(mu.{u} d) ≤ ENNReal.ofReal C := by
      intro i
      rw [← mu_eval d i, lintegral_map (G_meas.const_mul _) (measurable_pi_apply i)] at hI
      exact hI
    refine (Finset.sum_le_sum fun i _ => this i).trans ?_
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_natCast]
  have hbad : mu.{u} d {ω | ENNReal.ofReal (2 * d * C) ≤ S ω} ≤ 1/2 := by
    refine (meas_ge_le_lintegral_div hSm.aemeasurable (ENNReal.ofReal_pos.2 (by positivity)).ne' ENNReal.ofReal_ne_top).trans ?_
    refine (ENNReal.div_le_div_right hSi _).trans ?_
    rw [← ENNReal.ofReal_div_of_pos (by positivity), show (1/2 : ℝ≥0∞) = ENNReal.ofReal (1/2) by
      rw [ENNReal.ofReal_div_of_pos (by norm_num)]; simp]
    apply ENNReal.ofReal_le_ofReal
    apply le_of_eq; field_simp
  have hms : MeasurableSet {ω | S ω < ENNReal.ofReal (2 * d * C)} := measurableSet_lt hSm measurable_const
  have hgood : 1/2 ≤ mu.{u} d {ω | S ω < ENNReal.ofReal (2 * d * C)} := by
    have h1 := prob_compl_eq_one_sub (μ := mu.{u} d) hms
    have h2 : {ω | S ω < ENNReal.ofReal (2 * d * C)}ᶜ = {ω | ENNReal.ofReal (2 * d * C) ≤ S ω} := by
      ext ω; simp
    rw [h2] at h1
    rw [h1] at hbad
    have h3 := tsub_le_iff_right.1 hbad
    have h4 : (1/2 : ℝ≥0∞) + 1/2 ≤ 1/2 + mu.{u} d {ω | S ω < ENNReal.ofReal (2 * d * C)} := by
      rw [ENNReal.add_halves]; exact h3
    exact (ENNReal.add_le_add_iff_left (by simp)).1 h4
  refine hgood.trans ?_
  rw [← lintegral_indicator_one hms]
  unfold exitMoment
  refine lintegral_mono fun ω => ?_
  show _ ≤ exitTime _ _ _ ^ (1:ℝ)
  rw [ENNReal.rpow_one]
  by_cases hω : S ω < ENNReal.ofReal (2 * d * C)
  · rw [Set.indicator_of_mem (by exact hω)]
    refine le_iInf fun t => ?_
    obtain ⟨t, ht⟩ := t
    by_contra hlt
    apply ht
    have ht1 : t ≤ 1 := by
      have : (t : ℝ≥0∞) < 1 := by simpa using hlt
      exact_mod_cast this.le
    show ∑ i, ((0 : Space d) + B d t ω) i ^ 2 < _
    rw [← ENNReal.ofReal_lt_ofReal_iff (by positivity)]
    refine lt_of_le_of_lt ?_ hω
    rw [ENNReal.ofReal_sum_of_nonneg (fun _ _ => sq_nonneg _)]
    refine Finset.sum_le_sum fun i _ => ?_
    simp only [zero_add, B]
    exact W_bound _ _ ht1
  · rw [Set.indicator_of_notMem (by exact hω)]; exact zero_le

/-! ### cube: eigenvalue -/
lemma eig_cube : ∃ κ : ℝ, 0 < κ ∧ ∀ d : ℕ, 0 < d → firstDirichletEigenvalue (cube d) ≤ κ * d := by
  classical
  obtain ⟨φ, hφ1, hφ2, hφ3, _, hφ5⟩ := exists_contDiff_tsupport_subset (n := (⊤ : ℕ∞))
    (Ioo_mem_nhds (show (-1:ℝ) < 0 by norm_num) (show (0:ℝ) < 1 by norm_num))
  set a := ∫ x, φ x ^ 2 with ha
  set b := ∫ x, deriv φ x ^ 2 with hb
  have hcφ := hφ3.continuous
  have hcd : Continuous (deriv φ) := hφ3.continuous_deriv (by simp)
  have hφ2' : HasCompactSupport (fun x => φ x ^ 2) := by
    have := HasCompactSupport.mul_left (f := φ) (f' := φ) hφ2
    simp only [sq]; exact this
  have hd2' : HasCompactSupport (fun x => deriv φ x ^ 2) := by
    have := HasCompactSupport.mul_left (f := deriv φ) (f' := deriv φ) hφ2.deriv
    simp only [sq]; exact this
  have hapos : 0 < a := (hcφ.pow 2).integral_pos_of_hasCompactSupport_nonneg_nonzero hφ2'
    (fun x => sq_nonneg _) (x := 0) (by simp [hφ5])
  have hb0 : 0 ≤ b := integral_nonneg fun x => sq_nonneg _
  refine ⟨b / a + 1, by positivity, fun d hd => ?_⟩
  set v : Space d → ℝ := fun x => ∏ i, φ (x i) with hv
  have hK : v.support ⊆ Set.univ.pi (fun _ : Fin d => tsupport φ) := by
    intro x hx i _
    exact subset_tsupport _ (Finset.prod_ne_zero_iff.1 hx i (Finset.mem_univ i))
  have hKc : IsCompact (Set.univ.pi (fun _ : Fin d => tsupport φ)) := isCompact_univ_pi fun _ => hφ2
  have hts : tsupport v ⊆ Set.univ.pi (fun _ : Fin d => tsupport φ) := closure_minimal hK hKc.isClosed
  have hder : ∀ x i, (fderiv ℝ v x (Pi.single i 1)) ^ 2 =
      ∏ j, (if j = i then deriv φ (x j) ^ 2 else φ (x j) ^ 2) := by
    intro x i
    have h1 : ∀ j ∈ Finset.univ, HasFDerivAt (fun y : Space d => φ (y j))
        (deriv φ (x j) • (ContinuousLinearMap.proj j : Space d →L[ℝ] ℝ)) x := fun j _ => by
      have e : HasDerivAt φ (deriv φ (x j)) (x j) := (hφ3.differentiable (by simp) _).hasDerivAt
      have e2 : HasFDerivAt (fun y : Space d => y j) (ContinuousLinearMap.proj j : Space d →L[ℝ] ℝ) x :=
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin d => ℝ) j).hasFDerivAt
      exact e.comp_hasFDerivAt x e2
    have h2 := HasFDerivAt.finsetProd h1
    have h3 : fderiv ℝ v x (Pi.single i 1) = (∏ j ∈ Finset.univ.erase i, φ (x j)) * deriv φ (x i) := by
      rw [show v = fun y => ∏ j, φ (y j) from rfl, h2.fderiv]
      simp only [ContinuousLinearMap.sum_apply, ContinuousLinearMap.smul_apply,
        ContinuousLinearMap.proj_apply, smul_eq_mul]
      rw [Finset.sum_eq_single i]
      · simp
      · intro j _ hj; simp [Pi.single_apply, hj]
      · simp
    rw [h3, ← Finset.mul_prod_erase _ _ (Finset.mem_univ i), mul_pow, ← Finset.prod_pow, if_pos rfl,
      mul_comm]
    congr 1
    exact Finset.prod_congr rfl fun j hj => by rw [if_neg (Finset.ne_of_mem_erase hj)]
  have hint : ∀ i, ∫ x : Space d, (fderiv ℝ v x (Pi.single i 1)) ^ 2 = b * a ^ (d - 1) := by
    intro i
    simp_rw [hder]
    rw [integral_fintype_prod_volume_eq_prod (fun j y => if j = i then deriv φ y ^ 2 else φ y ^ 2)]
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i)]
    simp only [if_true]
    congr 1
    rw [Finset.prod_congr rfl (g := fun _ => a) (fun j hj => by
      simp only [if_neg (Finset.ne_of_mem_erase hj)]; rfl)]
    simp
  have hintg : ∀ i, Integrable (fun x : Space d => (fderiv ℝ v x (Pi.single i 1)) ^ 2) := by
    intro i
    simp_rw [hder]
    refine Integrable.fintype_prod (f := fun j y => if j = i then deriv φ y ^ 2 else φ y ^ 2) fun j => ?_
    by_cases h : j = i
    · simp only [if_pos h]; exact (hcd.pow 2).integrable_of_hasCompactSupport hd2'
    · simp only [if_neg h]; exact (hcφ.pow 2).integrable_of_hasCompactSupport hφ2'
  have hden : ∫ x : Space d, v x ^ 2 = a ^ d := by
    simp_rw [hv, ← Finset.prod_pow]
    rw [integral_fintype_prod_volume_eq_pow (fun y => φ y ^ 2), Fintype.card_fin]
  have hval : (∫ x : Space d, ∑ i : Fin d, (fderiv ℝ v x (Pi.single i 1)) ^ 2) / (∫ x, v x ^ 2)
      = d * (b / a) := by
    rw [integral_finsetSum _ (fun i _ => hintg i), hden]
    simp_rw [hint]
    obtain ⟨n, rfl⟩ : ∃ n, d = n + 1 := ⟨d - 1, by omega⟩
    simp
    field_simp
    ring
  have hle : firstDirichletEigenvalue (cube d) ≤ d * (b / a) := by
    rw [← hval]
    unfold firstDirichletEigenvalue
    refine csInf_le ⟨0, ?_⟩ ⟨v, ?_, ?_, ?_, ?_, rfl⟩
    · rintro q ⟨w, _, _, _, _, rfl⟩
      refine div_nonneg (integral_nonneg fun x => Finset.sum_nonneg fun _ _ => sq_nonneg _)
        (integral_nonneg fun x => sq_nonneg _)
    · intro h
      have := congrFun h 0
      simp [hv, hφ5] at this
    · exact contDiff_prod fun i _ => hφ3.comp (contDiff_apply ℝ ℝ i)
    · exact hKc.of_isClosed_subset (isClosed_tsupport _) hts
    · intro x hx i
      have := hφ1 (hts hx i trivial)
      exact abs_lt.2 ⟨this.1, this.2⟩
  refine hle.trans ?_
  have : (0:ℝ) ≤ d := Nat.cast_nonneg d
  nlinarith

/-! ### cube: exit time -/
noncomputable def q (t : ℝ≥0) : ℝ≥0∞ := gaussianReal 0 t (Set.Ioo (-1) 1)

lemma q_lt {t : ℝ≥0} (ht : t ≠ 0) : (q t).toReal < 1 := by
  have h1 : q t ≤ 1 := prob_le_one
  have h2 : q t ≠ 1 := by
    intro h
    have h3 : gaussianReal 0 t (Set.Ioo (-1) 1)ᶜ = 0 :=
      (prob_compl_eq_zero_iff measurableSet_Ioo).2 h
    have h4 := gaussianReal_absolutelyContinuous' 0 ht h3
    have h5 : (volume : Measure ℝ) (Set.Ioo 1 2) ≤ 0 := by
      rw [← h4]; refine measure_mono fun x hx hx2 => ?_
      linarith [hx.1, hx2.2]
    rw [Real.volume_Ioo] at h5
    norm_num at h5
  have h3 : q t < 1 := lt_of_le_of_ne h1 h2
  rw [← ENNReal.toReal_one]
  exact (ENNReal.toReal_lt_toReal h3.ne_top (by simp)).2 h3

lemma q_le {t : ℝ≥0} (ht : t ≠ 0) : (q t).toReal ^ 2 ≤ 1 / t := by
  have htp : (0:ℝ) < t := by exact_mod_cast pos_iff_ne_zero.2 ht
  have h0 : (q t).toReal = ∫ x in Set.Ioo (-1:ℝ) 1, gaussianPDFReal 0 t x := by
    unfold q
    rw [gaussianReal_apply_eq_integral _ ht, ENNReal.toReal_ofReal]
    exact integral_nonneg fun x => gaussianPDFReal_nonneg _ _ _
  have h1 : ‖∫ x in Set.Ioo (-1:ℝ) 1, gaussianPDFReal 0 t x‖ ≤ (√(2 * Real.pi * t))⁻¹ * volume.real (Set.Ioo (-1:ℝ) 1) := by
    refine norm_setIntegral_le_of_norm_le_const (by simp) fun x _ => ?_
    rw [Real.norm_of_nonneg (gaussianPDFReal_nonneg _ _ _), gaussianPDFReal_def]
    refine mul_le_of_le_one_right (by positivity) ?_
    rw [Real.exp_le_one_iff]
    exact div_nonpos_of_nonpos_of_nonneg (by nlinarith [sq_nonneg (x - 0)]) (by positivity)
  rw [← h0, Real.norm_of_nonneg ENNReal.toReal_nonneg] at h1
  have h2 : volume.real (Set.Ioo (-1:ℝ) 1) = 2 := by simp [Measure.real]; norm_num
  rw [h2] at h1
  calc (q t).toReal ^ 2 ≤ ((√(2 * Real.pi * t))⁻¹ * 2) ^ 2 := by
        exact pow_le_pow_left₀ ENNReal.toReal_nonneg h1 2
    _ = 4 / (2 * Real.pi * t) := by
        rw [mul_pow, inv_pow, Real.sq_sqrt (by positivity)]; ring
    _ ≤ 1 / t := by
        rw [div_le_div_iff₀ (by positivity) htp]
        nlinarith [Real.pi_gt_three]

lemma q_sum {e : ℝ≥0} (he : e ≠ 0) : ∃ d0 : ℕ, ∀ d ≥ d0, ∑' n : ℕ, q ((n + 1 : ℕ) * e) ^ d ≤ 1 := by
  have hne : ∀ n : ℕ, ((n + 1 : ℕ) : ℝ≥0) * e ≠ 0 := fun n => mul_ne_zero (by positivity) he
  set f : ℕ → ℝ := fun n => (q ((n + 1 : ℕ) * e)).toReal with hf
  have hf0 : ∀ n, 0 ≤ f n := fun n => ENNReal.toReal_nonneg
  have hf1 : ∀ n, f n < 1 := fun n => q_lt (hne n)
  have hep : (0:ℝ) < e := by exact_mod_cast pos_iff_ne_zero.2 he
  have hb : ∀ n, f n ^ 4 ≤ 1 / (e:ℝ)^2 * (1 / (n+1:ℝ)^2) := fun n => by
    have h := q_le (hne n)
    calc f n ^ 4 = (f n ^ 2)^2 := by ring
      _ ≤ (1 / ((((n + 1 : ℕ) : ℝ≥0) * e : ℝ≥0) : ℝ))^2 := pow_le_pow_left₀ (sq_nonneg _) h 2
      _ = _ := by push_cast; field_simp
  have hsum : Summable (fun n : ℕ => 1 / (e:ℝ)^2 * (1 / (n+1:ℝ)^2)) := c2_sum.mul_left _
  have hbd : ∀ d ≥ 4, ∀ n, f n ^ d ≤ 1 / (e:ℝ)^2 * (1 / (n+1:ℝ)^2) := fun d hd n =>
    (pow_le_pow_of_le_one (hf0 n) (hf1 n).le hd).trans (hb n)
  have ht : Tendsto (fun d : ℕ => ∑' n, f n ^ d) atTop (𝓝 (∑' _n : ℕ, (0:ℝ))) := by
    refine tendsto_tsum_of_dominated_convergence hsum
      (fun n => tendsto_pow_atTop_nhds_zero_of_lt_one (hf0 n) (hf1 n)) ?_
    filter_upwards [eventually_ge_atTop 4] with d hd n
    rw [Real.norm_of_nonneg (pow_nonneg (hf0 n) _)]
    exact hbd d hd n
  rw [tsum_zero] at ht
  obtain ⟨d1, hd1⟩ := eventually_atTop.1 (ht.eventually (gt_mem_nhds (show (0:ℝ) < 1 by norm_num)))
  refine ⟨max d1 4, fun d hd => ?_⟩
  have h1 := hd1 d (le_trans (le_max_left _ _) hd)
  have hs : Summable (fun n => f n ^ d) := Summable.of_nonneg_of_le (fun n => pow_nonneg (hf0 n) _)
    (hbd d (le_trans (le_max_right _ _) hd)) hsum
  have e1 : ∀ n, q ((n + 1 : ℕ) * e) ^ d = ENNReal.ofReal (f n ^ d) := fun n => by
    rw [ENNReal.ofReal_pow (hf0 n), hf, ENNReal.ofReal_toReal]
    exact (prob_le_one.trans_lt ENNReal.one_lt_top).ne
  simp_rw [e1]
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun n => pow_nonneg (hf0 n) _) hs]
  exact ENNReal.ofReal_le_one.2 h1.le

lemma exit_le {d : ℕ} (D : Set (Space d)) (path : ℝ≥0 → Space d) {e : ℝ≥0} (he : e ≠ 0) :
    exitTime D 0 path ≤ e + ∑' n : ℕ, {p : Space d | p ∈ D}.indicator (fun _ => (e : ℝ≥0∞)) (path ((n + 1 : ℕ) * e)) := by
  classical
  by_cases h : ∃ n : ℕ, path ((n + 1 : ℕ) * e) ∉ D
  · set m := Nat.find h with hm
    have h1 : path ((m + 1 : ℕ) * e) ∉ D := Nat.find_spec h
    have h2 : exitTime D 0 path ≤ (((m + 1 : ℕ) * e : ℝ≥0) : ℝ≥0∞) :=
      iInf_le (fun s : {t : ℝ≥0 // 0 + path t ∉ D} => (s.val : ℝ≥0∞)) ⟨(m + 1 : ℕ) * e, by rwa [zero_add]⟩
    refine h2.trans ?_
    have h3 : (m : ℝ≥0∞) * e ≤ ∑' n : ℕ, {p : Space d | p ∈ D}.indicator (fun _ => (e : ℝ≥0∞)) (path ((n + 1 : ℕ) * e)) := by
      refine le_trans ?_ (ENNReal.sum_le_tsum (Finset.range m))
      rw [Finset.sum_congr rfl (g := fun _ => (e : ℝ≥0∞))]
      · simp
      · intro n hn
        rw [Set.indicator_of_mem]
        have := Nat.find_min h (Finset.mem_range.1 hn)
        simpa using this
    calc (((m + 1 : ℕ) * e : ℝ≥0) : ℝ≥0∞) = e + m * e := by push_cast; ring
      _ ≤ _ := by gcongr
  · push Not at h
    have : ∀ n : ℕ, {p : Space d | p ∈ D}.indicator (fun _ => (e : ℝ≥0∞)) (path ((n + 1 : ℕ) * e)) = e :=
      fun n => Set.indicator_of_mem (h n) _
    simp_rw [this]
    rw [ENNReal.tsum_const_eq_top_of_ne_zero (by simpa using he)]
    simp

lemma cube_meas (d : ℕ) : MeasurableSet (cube d) := by
  have : cube d = Set.univ.pi (fun _ => Set.Ioo (-1) 1) := by
    ext x; simp [cube, abs_lt]
  rw [this]
  exact MeasurableSet.univ_pi fun _ => measurableSet_Ioo

lemma exit_cube {e : ℝ≥0} (he : e ≠ 0) (d : ℕ) (hd : ∑' n : ℕ, q ((n + 1 : ℕ) * e) ^ d ≤ 1) :
    exitMoment (mu.{u} d) (B d) 1 (cube d) 0 ≤ 2 * e := by
  have h1 : exitMoment (mu.{u} d) (B d) 1 (cube d) 0 ≤ ∫⁻ ω, (e + ∑' n : ℕ,
      (cube d).indicator (fun _ => (e : ℝ≥0∞)) (B d ((n + 1 : ℕ) * e) ω)) ∂(mu.{u} d) := by
    unfold exitMoment
    refine lintegral_mono fun ω => ?_
    show exitTime _ _ _ ^ (1:ℝ) ≤ _
    rw [ENNReal.rpow_one]
    exact exit_le (cube d) _ he
  have hm : ∀ n : ℕ, Measurable fun ω : Om.{u} d => (cube d).indicator (fun _ => (e : ℝ≥0∞)) (B d ((n + 1 : ℕ) * e) ω) :=
    fun n => (measurable_const.indicator (cube_meas d)).comp (B_meas d _)
  refine h1.trans ?_
  rw [lintegral_add_left measurable_const, lintegral_const, measure_univ, mul_one,
    lintegral_tsum fun n => (hm n).aemeasurable]
  have h2 : ∀ n : ℕ, ∫⁻ ω, (cube d).indicator (fun _ => (e : ℝ≥0∞)) (B d ((n + 1 : ℕ) * e) ω) ∂(mu.{u} d)
      = e * q ((n + 1 : ℕ) * e) ^ d := by
    intro n
    rw [← lintegral_map (measurable_const.indicator (cube_meas d)) (B_meas d _), B_law,
      lintegral_indicator_const (cube_meas d)]
    congr 1
    have : cube d = Set.univ.pi (fun _ => Set.Ioo (-1) 1) := by
      ext x; simp [cube, abs_lt]
    rw [this, Measure.pi_pi]
    simp [q]
  simp_rw [h2]
  rw [ENNReal.tsum_mul_left, two_mul]
  gcongr
  exact mul_le_of_le_one_right (zero_le) hd

lemma B_bm (d : ℕ) : IsStandardBrownianMotion (mu.{u} d) (B d) := by
  refine ⟨inferInstance, B_meas d, ae_of_all _ fun ω => ⟨?_, ?_⟩, B_sub_law d, B_indep d⟩
  · ext i; exact W_zero _
  · exact continuous_pi fun i => W_cont _

theorem core : ¬ (∀ (d : ℕ), 2 ≤ d → ∀ p : ℝ, 0 < p →
    ∀ (Ω : Type u) [MeasurableSpace Ω] (μ : Measure Ω) (B : ℝ≥0 → Ω → Space d),
      IsStandardBrownianMotion μ B →
      (⨆ D : {D : Set (Space d) // IsSymmetricConvexDomain D},
        ENNReal.ofReal (Real.rpow (firstDirichletEigenvalue D.val) p) *
          (⨆ x : D.val, exitMoment μ B p D.val x.val)) =
      ENNReal.ofReal (Real.rpow (firstDirichletEigenvalue (cube d)) p) *
        exitMoment μ B p (cube d) 0) := by
  intro H
  obtain ⟨C, hC, hI⟩ := H_int.{u}
  obtain ⟨κ, hκ, hcube⟩ := eig_cube
  set e : ℝ≥0 := Real.toNNReal (1 / (64 * C * κ)) with he
  have hep : 0 < 1 / (64 * C * κ) := by positivity
  have he0 : e ≠ 0 := (Real.toNNReal_pos.2 hep).ne'
  have hee : (e:ℝ) = 1 / (64 * C * κ) := Real.coe_toNNReal _ hep.le
  obtain ⟨d0, hd0⟩ := q_sum he0
  obtain ⟨d, hd, hd2⟩ : ∃ d : ℕ, d0 ≤ d ∧ 2 ≤ d := ⟨max d0 2, le_max_left _ _, le_max_right _ _⟩
  have hdp : 0 < d := by omega
  have hdr : (0:ℝ) < d := by exact_mod_cast hdp
  have h := H d hd2 1 one_pos (Om.{u} d) (mu d) (B d) (B_bm d)
  have hρ : 0 < 2 * d * C := by positivity
  have hrp : ∀ x : ℝ, Real.rpow x 1 = x := Real.rpow_one
  simp only [hrp] at h
  have hl : ENNReal.ofReal ((d:ℝ)^2 / (4 * (2 * d * C))) * (1/2) ≤
      ENNReal.ofReal (firstDirichletEigenvalue (cube d)) * exitMoment (mu.{u} d) (B d) 1 (cube d) 0 := by
    rw [← h]
    refine le_trans ?_ (le_iSup _ ⟨ball d (2 * d * C), ball_dom d hρ⟩)
    refine mul_le_mul' (ENNReal.ofReal_le_ofReal (eig_ball hdp hρ)) ?_
    exact (exit_ball hC hI hdp).trans
      (le_iSup (fun x : ball d (2 * d * C) => exitMoment (mu.{u} d) (B d) 1 (ball d (2 * d * C)) x.val)
        ⟨0, by simpa [ball] using hρ⟩)
  have hu := hl.trans (mul_le_mul' (ENNReal.ofReal_le_ofReal (hcube d hdp)) (exit_cube he0 d (hd0 d hd)))
  have e1 : (1/2 : ℝ≥0∞) = ENNReal.ofReal (1/2) := by
    rw [ENNReal.ofReal_div_of_pos (by norm_num)]; simp
  have e2 : (2 * e : ℝ≥0∞) = ENNReal.ofReal (2 * e) := by
    rw [ENNReal.ofReal_mul (by norm_num)]; simp
  rw [e1, e2, ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
    ENNReal.ofReal_le_ofReal_iff (by positivity), hee] at hu
  have e3 : (d:ℝ)^2 / (4 * (2 * d * C)) * (1/2) = d / C * (1/16) := by field_simp; ring
  have e4 : κ * d * (2 * (1 / (64 * C * κ))) = d / C * (1/32) := by field_simp; ring
  rw [e3, e4] at hu
  have : 0 < (d:ℝ) / C := by positivity
  linarith

end

end OMA.Aux2003

theorem OMA.disproof : ¬ (type_of% @OMA.S_arxiv_2003_06867.main) := OMA.Aux2003.core
