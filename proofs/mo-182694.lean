import OMAStatements.S_mo_182694
import Mathlib

open OMA.S_mo_182694

private lemma nsq_scale (d : ℕ) (r : ℝ) (v : Fin d → ℝ) :
    nsq d (fun i => r * v i) = r ^ 2 * nsq d v := by
  unfold nsq; rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => by ring

private lemma nsq_nonneg (d : ℕ) (v : Fin d → ℝ) : 0 ≤ nsq d v :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

private lemma exp_sq_eq (u : ℝ) : (Real.exp u) ^ 2 = Real.exp (2 * u) := by
  rw [sq, ← Real.exp_add]; congr 1; ring

private lemma width_bound {k m : ℕ} {a ε c T : ℝ} {x : Fin k → ℝ} {y : Fin m → ℝ}
    (hε : 0 < ε) (hac : a < c) (hT : 0 < T) (hmem : salamonNbr k m a ε c T x y) :
    (Real.exp (4 * T) - Real.exp (-4 * T)) * nsq k x ≤ ε + Real.exp (-4 * T) * (c - a) ∧
    nsq k x ≤ (ε + c - a) / (Real.exp (4 * T) - Real.exp (-4 * T)) := by
  obtain ⟨hlo, hhi⟩ := hmem
  unfold morseF negGradFlow at hlo; unfold morseF at hhi; dsimp only at hlo
  rw [nsq_scale, nsq_scale, exp_sq_eq, exp_sq_eq,
    show 2 * (2 * T) = 4 * T by ring, show 2 * (-2 * T) = -4 * T by ring] at hlo
  have hys : nsq m y ≤ c - a + nsq k x := by linarith
  have he_neg_pos : 0 < Real.exp (-4 * T) := Real.exp_pos _
  have he_neg_le : Real.exp (-4 * T) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
  have h1 : (Real.exp (4 * T) - Real.exp (-4 * T)) * nsq k x ≤
      ε + Real.exp (-4 * T) * (c - a) := by
    nlinarith [mul_le_mul_of_nonneg_left hys he_neg_pos.le]
  have hden_pos : 0 < Real.exp (4 * T) - Real.exp (-4 * T) := by
    have : Real.exp (-4 * T) < Real.exp (4 * T) := Real.exp_lt_exp.mpr (by linarith)
    linarith
  have h2 : nsq k x ≤ (ε + c - a) / (Real.exp (4 * T) - Real.exp (-4 * T)) := by
    rw [le_div_iff₀ hden_pos]; nlinarith
  exact ⟨h1, h2⟩

private lemma width_tendsto (ε c a : ℝ) :
    Filter.Tendsto (fun T : ℝ => (ε + c - a) / (Real.exp (4 * T) - Real.exp (-4 * T)))
      Filter.atTop (nhds 0) := by
  have he4 : Filter.Tendsto (fun T : ℝ => Real.exp (4 * T)) Filter.atTop Filter.atTop :=
    Real.tendsto_exp_atTop.comp (Filter.Tendsto.const_mul_atTop (by norm_num) Filter.tendsto_id)
  have hem4 : Filter.Tendsto (fun T : ℝ => Real.exp (-4 * T)) Filter.atTop (nhds 0) :=
    Real.tendsto_exp_atBot.comp (Filter.Tendsto.const_mul_atTop_of_neg (by norm_num) Filter.tendsto_id)
  have hden : Filter.Tendsto (fun T : ℝ => Real.exp (4 * T) - Real.exp (-4 * T))
      Filter.atTop Filter.atTop := by
    have := Filter.Tendsto.atTop_add he4 hem4.neg
    simpa [sub_eq_add_neg] using this
  have hinv := tendsto_inv_atTop_zero.comp hden
  simpa [Function.comp_def, div_eq_mul_inv] using hinv.const_mul (ε + c - a)

theorem OMA.solution : type_of% @OMA.S_mo_182694.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · -- (1) ODE and strict energy decay
    intro k m a t x y
    refine ⟨fun i => ?_, fun j => ?_, ?_, fun hne => ?_⟩
    · unfold negGradFlow; dsimp only
      have hin : HasDerivAt (fun s : ℝ => 2 * s) 2 t := by
        simpa using (hasDerivAt_id' t).const_mul (2 : ℝ)
      have h := hin.exp.mul_const (x i)
      have hv : Real.exp (2 * t) * 2 * x i = 2 * (Real.exp (2 * t) * x i) := by ring
      rwa [hv] at h
    · unfold negGradFlow; dsimp only
      have hin : HasDerivAt (fun s : ℝ => -2 * s) (-2) t := by
        simpa using (hasDerivAt_id' t).const_mul (-2 : ℝ)
      have h := hin.exp.mul_const (y j)
      have hv : Real.exp (-2 * t) * -2 * y j = -2 * (Real.exp (-2 * t) * y j) := by ring
      rwa [hv] at h
    · have hfn : (fun s => morseF k m a (negGradFlow k m s x y).1 (negGradFlow k m s x y).2) =
          fun s => -(Real.exp (4 * s) * nsq k x) + Real.exp (-4 * s) * nsq m y + a :=
        funext fun s => by
          unfold morseF negGradFlow; dsimp only
          rw [nsq_scale, nsq_scale, exp_sq_eq, exp_sq_eq,
            show 2 * (2 * s) = 4 * s by ring, show 2 * (-2 * s) = -4 * s by ring]
      rw [hfn]
      have h1 : HasDerivAt (fun s => -(Real.exp (4 * s) * nsq k x)) (-(4 * Real.exp (4 * t) * nsq k x)) t := by
        have hin : HasDerivAt (fun s : ℝ => 4 * s) 4 t := by
          simpa using (hasDerivAt_id' t).const_mul (4 : ℝ)
        have h := (hin.exp.mul_const (nsq k x)).fun_neg
        have hv : -(Real.exp (4 * t) * 4 * nsq k x) = -(4 * Real.exp (4 * t) * nsq k x) := by ring
        rwa [hv] at h
      have h2 : HasDerivAt (fun s => Real.exp (-4 * s) * nsq m y) (-4 * Real.exp (-4 * t) * nsq m y) t := by
        have hin : HasDerivAt (fun s : ℝ => -4 * s) (-4) t := by
          simpa using (hasDerivAt_id' t).const_mul (-4 : ℝ)
        have h := hin.exp.mul_const (nsq m y)
        have hv : Real.exp (-4 * t) * -4 * nsq m y = -4 * Real.exp (-4 * t) * nsq m y := by ring
        rwa [hv] at h
      have htot := (h1.fun_add h2).add_const a
      have hv : -(4 * Real.exp (4 * t) * nsq k x) + -4 * Real.exp (-4 * t) * nsq m y =
          -4 * (Real.exp (4 * t) * nsq k x + Real.exp (-4 * t) * nsq m y) := by ring
      rwa [hv] at htot
    · have hpos : 0 < Real.exp (4 * t) * nsq k x + Real.exp (-4 * t) * nsq m y := by
        rcases hne with hx | hy
        · have hex : ∃ i, x i ≠ 0 := by by_contra h; push Not at h; exact hx (funext h)
          obtain ⟨i₀, hi₀⟩ := hex
          have hpx : 0 < nsq k x := Finset.sum_pos' (fun _ _ => sq_nonneg _)
            ⟨i₀, Finset.mem_univ i₀, sq_pos_of_ne_zero hi₀⟩
          nlinarith [Real.exp_pos (4 * t), Real.exp_pos (-4 * t), nsq_nonneg m y]
        · have hex : ∃ j, y j ≠ 0 := by by_contra h; push Not at h; exact hy (funext h)
          obtain ⟨j₀, hj₀⟩ := hex
          have hpy : 0 < nsq m y := Finset.sum_pos' (fun _ _ => sq_nonneg _)
            ⟨j₀, Finset.mem_univ j₀, sq_pos_of_ne_zero hj₀⟩
          nlinarith [Real.exp_pos (4 * t), Real.exp_pos (-4 * t), nsq_nonneg k x]
      linarith
  · -- (2) Stable disk inclusion
    intro k m a ε c T y hε _ _ hy
    unfold salamonNbr morseF negGradFlow; dsimp only
    have h0 : nsq k (fun i => Real.exp (2 * T) * (0 : Fin k → ℝ) i) = 0 := by unfold nsq; simp
    have h0' : nsq k 0 = 0 := by unfold nsq; simp
    rw [h0, h0']
    exact ⟨by linarith [nsq_nonneg m (fun j => Real.exp (-2 * T) * y j)], by linarith⟩
  · -- (3) Uniform unstable width bound
    intro k m a ε c T x y hε hac hT hmem
    exact width_bound hε hac hT hmem
  · -- (4) Width tends to 0 as T → +∞
    intro ε c a _ _
    exact width_tendsto ε c a
  · -- (5) Exact intersection ⋂_{T>0} N_x(T) = W^s(x) ∩ {f ≤ c}
    intro k m a ε c x y hε hac hall
    have hx_le : nsq k x ≤ 0 :=
      ge_of_tendsto (width_tendsto ε c a)
        ((Filter.eventually_gt_atTop (0 : ℝ)).mono fun T hT => (width_bound hε hac hT (hall T hT)).2)
    have hx0 : nsq k x = 0 := le_antisymm hx_le (nsq_nonneg k x)
    have hx_eq : x = 0 := by
      funext i
      have hli : (x i) ^ 2 ≤ nsq k x := Finset.single_le_sum (f := fun i' : Fin k => (x i') ^ 2)
        (fun _ _ => sq_nonneg _) (Finset.mem_univ i)
      exact sq_eq_zero_iff.mp (le_antisymm (by linarith) (sq_nonneg _))
    refine ⟨hx_eq, ?_⟩
    have hhi := (hall 1 one_pos).2
    rw [hx_eq] at hhi; unfold morseF at hhi
    have h0 : nsq k 0 = 0 := by unfold nsq; simp
    linarith
