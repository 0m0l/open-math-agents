import OMAStatements.S_mo_160383
import Mathlib

-- Problem: mo-160383
-- Upstream: https://mathoverflow.net/questions/160383
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



namespace OMA.Aux_mo_160383
open Real Filter Topology OMA.S_mo_160383

noncomputable def E (x : ℝ) := log (Gamma (x+1)) - x * log x

lemma step {x a : ℝ} (hx : 0 < x) (ha : 0 < a) :
    -a - a * ((a+1)/x) ≤ E (x+a) - E x ∧
    E (x+a) - E x ≤ -a + a * ((a+1)/x) := by
  let y := x+a
  have hy : 0 < y := by unfold y; positivity
  have h₁ := convexOn_log_Gamma.slope_mono_adjacent
    (Set.mem_Ioi.mpr hx) (Set.mem_Ioi.mpr (show 0 < y+1 by positivity))
    (show x < x+1 by linarith) (show x+1 < y+1 by unfold y; linarith)
  have h₂ := convexOn_log_Gamma.slope_mono_adjacent
    (Set.mem_Ioi.mpr (show 0 < x+1 by positivity)) (Set.mem_Ioi.mpr (show 0 < y+1+1 by positivity))
    (show x+1 < y+1 by unfold y; linarith) (show y+1 < y+1+1 by linarith)
  simp only [Function.comp_apply, show y+1-(x+1) = a by unfold y; ring,
    add_sub_cancel_left, div_one] at h₁ h₂
  rw [Gamma_add_one (show y+1 ≠ 0 by positivity), log_mul (by positivity)
    (Gamma_pos_of_pos (by positivity)).ne', add_sub_cancel_right] at h₂
  have h₃ : log (Gamma (x+1)) - log (Gamma x) = log x := by
    rw [Gamma_add_one hx.ne', log_mul hx.ne' (Gamma_pos_of_pos hx).ne', add_sub_cancel_right]
  rw [h₃] at h₁
  have lo := (le_div_iff₀ ha).mp h₁
  have hi := (div_le_iff₀ ha).mp h₂
  have aux (u v : ℝ) (hu : 0 < u) (hv : 0 < v) :
      v * (log u - log v) ≤ u - v := by
    have h := log_le_sub_one_of_pos (div_pos hu hv)
    rw [log_div hu.ne' hv.ne'] at h
    refine (mul_le_mul_of_nonneg_left h hv.le).trans (le_of_eq ?_)
    field_simp
  have b : log (y+1) - log x ≤ (a+1)/x := by
    apply (le_div_iff₀ hx).mpr
    linarith [aux (y+1) x (by positivity) hx, show y = x+a from rfl]
  have c := mul_le_mul_of_nonneg_left b ha.le
  have d := mul_le_mul_of_nonneg_left (log_le_log hy (show y ≤ y+1 by linarith)) ha.le
  have f := aux y x hy hx
  have g := aux x y hx hy
  unfold E
  unfold y at *
  constructor <;> linarith

lemma elim {a : ℝ} (ha : 0 < a) :
    Tendsto (fun n : ℕ => E (a*n) / n) atTop (𝓝 (-a)) := by
  let u := fun n : ℕ => E (a*n)
  have h : Tendsto (fun n : ℕ => a * ((a+1)/(a*n))) atTop (𝓝 0) := by
    simpa using (tendsto_const_nhds (x := a+1) |>.div_atTop
      (tendsto_natCast_atTop_atTop.const_mul_atTop ha)).const_mul a
  have t : Tendsto (fun n => u (n+1) - u n) atTop (𝓝 (-a)) := by
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le'
      (by simpa using h.const_sub (-a) : Tendsto (fun n : ℕ => -a - a*((a+1)/(a*n))) atTop (𝓝 (-a)))
      (by simpa using h.const_add (-a) : Tendsto (fun n : ℕ => -a + a*((a+1)/(a*n))) atTop (𝓝 (-a)))
    all_goals
      filter_upwards [eventually_gt_atTop 0] with n hn
      simp only [u, Nat.cast_add, Nat.cast_one, mul_add, mul_one]
    · exact (step (by positivity) ha).1
    · exact (step (by positivity) ha).2
  have z : u 0 = 0 := by simp [u, E]
  refine t.cesaro.congr' (Eventually.of_forall fun n => ?_)
  rw [Finset.sum_range_sub u, z, sub_zero, ← div_eq_inv_mul]

noncomputable def F (a : ℝ) (m n : ℕ) :=
  (log (Gamma (a*m+1)) - a*m * log n) / n

lemma scaled {m : ℕ → ℕ} {r a : ℝ} (ha : 0 < a)
    (h : Tendsto (fun n => (m n : ℝ)/n) atTop (𝓝 r))
    (hm : 0 < r ∨ ∀ n, m n = 0) :
    Tendsto (fun n => F a (m n) n) atTop (𝓝 (a*r * log (a*r) - a*r)) := by
  rcases hm with hr | hz
  · have ht : Tendsto m atTop atTop := by
      have hh : Tendsto (fun n => (m n : ℝ)) atTop atTop := by
        refine (h.pos_mul_atTop hr tendsto_natCast_atTop_atTop).congr' ?_
        filter_upwards [eventually_gt_atTop 0] with n hn
        exact div_mul_cancel₀ _ (by positivity)
      exact tendsto_natCast_atTop_iff.mp hh
    have t := ((elim ha).comp ht).mul h
    have s := continuous_mul_log.continuousAt.tendsto.comp (h.const_mul a)
    rw [sub_eq_add_neg, ← neg_mul]
    refine (s.add t).congr' ?_
    filter_upwards [eventually_gt_atTop 0, ht.eventually (eventually_gt_atTop 0)] with n hn hp
    simp only [Function.comp_apply, E, F, ← mul_div_assoc]
    rw [log_div (by positivity) (by positivity)]
    field_simp
    ring
  · have hr : r = 0 := tendsto_nhds_unique h (by simp [hz])
    simp [F, hz, hr]

lemma ratio {θ : ℝ} (hθ : 0 ≤ θ) :
    Tendsto (fun n : ℕ => (index n θ : ℝ)/n) atTop (𝓝 θ) := by
  have t : Tendsto (fun n : ℕ => (1:ℝ)/2/n) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le'
    (by simpa using t.const_sub θ : Tendsto (fun n : ℕ => θ - (1:ℝ)/2/n) atTop (𝓝 θ))
    (by simpa using t.const_add θ : Tendsto (fun n : ℕ => θ + (1:ℝ)/2/n) atTop (𝓝 θ))
  all_goals
    filter_upwards [eventually_gt_atTop 0] with n hn
    have h₁ : (n:ℝ)*θ+1/2 < (index n θ : ℝ)+1 := Nat.lt_floor_add_one _
    have h₂ : (index n θ : ℝ) ≤ (n:ℝ)*θ+1/2 := Nat.floor_le (by positivity)
    field_simp
    linarith

lemma binom {n k : ℕ} (hk : k ≤ n) :
    F 1 n n - F 1 k n - F 1 (n-k) n = log (n.choose k) / n := by
  have hc : 0 < (n.choose k : ℝ) := by exact_mod_cast Nat.choose_pos hk
  have hf (j : ℕ) : 0 < (j.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos j
  have e : (n.factorial : ℝ) = n.choose k * (k.factorial : ℝ) * (n-k).factorial := by
    exact_mod_cast (Nat.choose_mul_factorial_mul_factorial hk).symm
  simp only [F, one_mul, Gamma_nat_eq_factorial]
  rw [e, log_mul (mul_pos hc (hf k)).ne' (hf _).ne', log_mul hc.ne' (hf k).ne',
    Nat.cast_sub hk]
  ring

lemma ball {n k : ℕ} (hn : 0 < n) (hk : k ≤ n) {l : ℝ} (hl : 0 < l) :
    log (n.choose k) / n + (F (1/2) (n-k) n - F (1/2) n n) +
      (k:ℝ)/n * ((log π + log l)/2) = log (ballVolume l n k) / n := by
  have hc : 0 < (n.choose k : ℝ) := by exact_mod_cast Nat.choose_pos hk
  have hg (j : ℕ) : 0 < Gamma ((j:ℝ)/2+1) := Gamma_pos_of_pos (by positivity)
  have hv (j : ℕ) : 0 < unitBallVolume j := div_pos (by positivity) (hg j)
  rw [ballVolume, log_mul (mul_pos hc (div_pos (hv _) (hv _))).ne' (by positivity),
    log_mul hc.ne' (div_pos (hv _) (hv _)).ne', log_div (hv _).ne' (hv _).ne',
    log_pow, log_sqrt (by positivity), log_mul hl.ne' (by positivity)]
  unfold unitBallVolume F
  rw [log_div (by positivity) (hg n).ne', log_div (by positivity) (hg (n-k)).ne',
    log_pow, log_pow, log_sqrt pi_pos.le, Nat.cast_sub hk]
  ring

end OMA.Aux_mo_160383

open Real Filter Topology OMA.S_mo_160383 OMA.Aux_mo_160383

theorem OMA.solution : type_of% @OMA.S_mo_160383.main := by
  intro A l θ hA hl hθ hθ'
  let k := fun n => index n θ
  let m := fun n => n - k n
  have hk (n : ℕ) : k n ≤ n := by
    apply Nat.lt_succ_iff.mp
    apply (Nat.floor_lt (by positivity : 0 ≤ (n:ℝ)*θ+1/2)).mpr
    push_cast
    nlinarith
  have tk : Tendsto (fun n => (k n : ℝ)/n) atTop (𝓝 θ) := ratio hθ
  have tn : Tendsto (fun n : ℕ => (n:ℝ)/n) atTop (𝓝 1) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with n hn
    exact (div_self (by positivity)).symm
  have tm : Tendsto (fun n => (m n : ℝ)/n) atTop (𝓝 (1-θ)) := by
    simpa only [m, Nat.cast_sub (hk _), sub_div] using tn.sub tk
  have zk : 0 < θ ∨ ∀ n, k n = 0 := by
    rcases hθ.eq_or_lt with e|e
    · right
      intro n
      simp [k, index, ← e]
      norm_num
    exact Or.inl e
  have zm : 0 < 1-θ ∨ ∀ n, m n = 0 := by
    rcases hθ'.eq_or_lt with e|e
    · right
      intro n
      apply Nat.sub_eq_zero_of_le
      apply Nat.le_floor
      rw [e, mul_one]
      linarith
    exact Or.inl (by linarith)
  have zn : (0:ℝ) < 1 ∨ ∀ n : ℕ, n = 0 := Or.inl one_pos
  have tc : Tendsto (fun n : ℕ => log (n.choose (k n)) / n) atTop (𝓝 (entropy θ)) := by
    have t := ((scaled one_pos tn zn).sub (scaled one_pos tk zk)).sub (scaled one_pos tm zm)
    simp only [one_mul, log_one, m, binom (hk _)] at t
    convert t using 2
    unfold entropy
    ring
  constructor
  · refine (tc.add (tk.mul_const (log (2*A)))).congr' (Eventually.of_forall fun n => ?_)
    have hc : 0 < (n.choose (k n) : ℝ) := by exact_mod_cast Nat.choose_pos (hk n)
    change _ = log (cubeVolume A n (k n)) / n
    rw [cubeVolume, log_mul hc.ne' (by positivity), log_pow]
    ring
  · have hp : (0:ℝ) < 1/2 := by norm_num
    have t := (tc.add ((scaled hp tm zm).sub (scaled hp tn zn))).add
      (tk.mul_const ((log π + log l)/2))
    have eq : 1/2 * (1-θ) * log (1/2 * (1-θ)) =
        1/2 * (1-θ) * (log (1/2) + log (1-θ)) := by
      by_cases h : 1-θ = 0
      · simp [h]
      rw [log_mul hp.ne' h]
    rw [eq, mul_one, log_div one_ne_zero (by norm_num : (2:ℝ) ≠ 0), log_one] at t
    rw [log_mul (by positivity) hl.ne', log_mul (by positivity) (exp_pos _).ne',
      log_mul (by norm_num) pi_pos.ne', log_exp]
    convert t.congr' (f₂ := fun n : ℕ => log (ballVolume l n (k n)) / n)
      (by filter_upwards [eventually_gt_atTop 0] with n hn using ball hn (hk n) hl) using 2
    ring
