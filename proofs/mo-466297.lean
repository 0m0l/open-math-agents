import OMAStatements.S_mo_466297
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

theorem OMA.solution : type_of% @OMA.S_mo_466297.main := by
  open MeasureTheory in
  intro E _ _ _ r a b g hr ha hab hg hg_cont y z hy hz
  dsimp only
  set S : Set ℝ :=
    {L : ℝ | ∃ (γ γ' : ℝ → E),
      γ 0 = y ∧ γ 1 = z ∧
      (∀ t ∈ Set.Icc (0 : ℝ) 1, ‖γ t‖ < r) ∧
      (∀ t ∈ Set.Icc (0 : ℝ) 1, HasDerivAt γ (γ' t) t) ∧
      ContinuousOn γ' (Set.Icc 0 1) ∧
      ContinuousOn (fun t => Real.sqrt (g (γ t) (γ' t))) (Set.Icc 0 1) ∧
      L = ∫ t in (0 : ℝ)..1, Real.sqrt (g (γ t) (γ' t))}
  have h01 : (0 : ℝ) ≤ 1 := by norm_num
  -- Straight-line segment γ₀(t) = y + t • (z - y)
  let γ₀ : ℝ → E := fun t => y + t • (z - y)
  let γ₀' : ℝ → E := fun _ => z - y
  have hγ₀_ball : ∀ t ∈ Set.Icc (0 : ℝ) 1, ‖γ₀ t‖ < r := by
    intro t ht
    have hrew : γ₀ t = (1 - t) • y + t • z := by
      simp only [γ₀, sub_smul, one_smul, smul_sub]
      abel
    rw [hrew]
    calc
      ‖(1 - t) • y + t • z‖ ≤ ‖(1 - t) • y‖ + ‖t • z‖ := norm_add_le _ _
      _ = (1 - t) * ‖y‖ + t * ‖z‖ := by
            rw [norm_smul, norm_smul, Real.norm_of_nonneg (by linarith [ht.2]),
              Real.norm_of_nonneg ht.1]
      _ < (1 - t) * r + t * r := by
            rcases eq_or_lt_of_le ht.1 with rfl | ht0
            · simpa using hy
            · rcases eq_or_lt_of_le ht.2 with rfl | ht1
              · simpa using hz
              · exact add_lt_add (mul_lt_mul_of_pos_left hy (by linarith))
                  (mul_lt_mul_of_pos_left hz ht0)
      _ = r := by ring
  have hγ₀_deriv : ∀ t ∈ Set.Icc (0 : ℝ) 1, HasDerivAt γ₀ (γ₀' t) t := by
    intro t _
    have h1 : HasDerivAt (fun s : ℝ => s • (z - y)) ((1 : ℝ) • (z - y)) t :=
      (hasDerivAt_id t).smul_const (z - y)
    simpa [γ₀, γ₀'] using h1.const_add y
  have hγ₀_cont_speed : ContinuousOn (fun t => Real.sqrt (g (γ₀ t) (γ₀' t))) (Set.Icc 0 1) := by
    have hγ₀_cont : Continuous γ₀ :=
      continuous_const.add (continuous_id.smul continuous_const)
    have hg_comp : ContinuousOn (fun t => g (γ₀ t) (z - y)) (Set.Icc 0 1) :=
      (hg_cont (z - y)).comp hγ₀_cont.continuousOn (fun t ht => hγ₀_ball t ht)
    exact hg_comp.sqrt
  have hL₀_mem : (∫ t in (0 : ℝ)..1, Real.sqrt (g (γ₀ t) (γ₀' t))) ∈ S :=
    ⟨γ₀, γ₀', by simp [γ₀], by simp [γ₀], hγ₀_ball, hγ₀_deriv, continuousOn_const,
      hγ₀_cont_speed, rfl⟩
  have hS_nonempty : S.Nonempty := ⟨_, hL₀_mem⟩
  -- Lower bound for every L ∈ S
  have hS_lower : ∀ L ∈ S, a * ‖y - z‖ ≤ L := by
    rintro L ⟨γ, γ', hγ0, hγ1, hγ_ball, hγ_deriv, hγ'_cont, hspeed_cont, rfl⟩
    have hftc : ∫ t in (0 : ℝ)..1, γ' t = z - y := by
      have hc : ContinuousOn γ' (Set.uIcc 0 1) := by rwa [Set.uIcc_of_le h01]
      have h := intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun t ht => by rw [Set.uIcc_of_le h01] at ht; exact hγ_deriv t ht)
        hc.intervalIntegrable
      rwa [hγ0, hγ1] at h
    have hnorm_le : ‖y - z‖ ≤ ∫ t in (0 : ℝ)..1, ‖γ' t‖ := by
      rw [norm_sub_rev, ← hftc]
      exact intervalIntegral.norm_integral_le_integral_norm h01
    have hnorm_ii : IntervalIntegrable (fun t => ‖γ' t‖) volume 0 1 := by
      have hc : ContinuousOn (fun t => ‖γ' t‖) (Set.uIcc 0 1) := by
        rw [Set.uIcc_of_le h01]; exact hγ'_cont.norm
      exact hc.intervalIntegrable
    have hspeed_ii : IntervalIntegrable (fun t => Real.sqrt (g (γ t) (γ' t))) volume 0 1 := by
      have hc : ContinuousOn (fun t => Real.sqrt (g (γ t) (γ' t))) (Set.uIcc 0 1) := by
        rwa [Set.uIcc_of_le h01]
      exact hc.intervalIntegrable
    have hpw : ∀ t ∈ Set.Icc (0 : ℝ) 1, a * ‖γ' t‖ ≤ Real.sqrt (g (γ t) (γ' t)) := by
      intro t ht
      have h1 := (hg (γ t) (hγ_ball t ht) (γ' t)).1
      have h2 : a * ‖γ' t‖ = Real.sqrt (a ^ 2 * ‖γ' t‖ ^ 2) := by
        rw [← mul_pow, Real.sqrt_sq (by positivity)]
      rw [h2]
      exact Real.sqrt_le_sqrt h1
    calc
      a * ‖y - z‖ ≤ a * ∫ t in (0 : ℝ)..1, ‖γ' t‖ :=
            mul_le_mul_of_nonneg_left hnorm_le (le_of_lt ha)
      _ = ∫ t in (0 : ℝ)..1, a * ‖γ' t‖ := (intervalIntegral.integral_const_mul a _).symm
      _ ≤ ∫ t in (0 : ℝ)..1, Real.sqrt (g (γ t) (γ' t)) :=
            intervalIntegral.integral_mono_on h01 (hnorm_ii.const_mul a) hspeed_ii hpw
  have hS_bdd : BddBelow S := ⟨a * ‖y - z‖, hS_lower⟩
  -- Upper bound via γ₀
  have hL₀_le : ∫ t in (0 : ℝ)..1, Real.sqrt (g (γ₀ t) (γ₀' t)) ≤ b * ‖y - z‖ := by
    have hspeed_ii : IntervalIntegrable (fun t => Real.sqrt (g (γ₀ t) (γ₀' t))) volume 0 1 := by
      have hc : ContinuousOn (fun t => Real.sqrt (g (γ₀ t) (γ₀' t))) (Set.uIcc 0 1) := by
        rwa [Set.uIcc_of_le h01]
      exact hc.intervalIntegrable
    have hpw : ∀ t ∈ Set.Icc (0 : ℝ) 1, Real.sqrt (g (γ₀ t) (γ₀' t)) ≤ b * ‖y - z‖ := by
      intro t ht
      have h1 := (hg (γ₀ t) (hγ₀_ball t ht) (γ₀' t)).2
      have h2 : b * ‖z - y‖ = Real.sqrt (b ^ 2 * ‖z - y‖ ^ 2) := by
        have hb : 0 ≤ b := by linarith
        rw [← mul_pow, Real.sqrt_sq (by positivity)]
      rw [norm_sub_rev, h2]
      exact Real.sqrt_le_sqrt h1
    have hle := intervalIntegral.integral_mono_on h01 hspeed_ii intervalIntegrable_const hpw
    rw [intervalIntegral.integral_const, smul_eq_mul] at hle
    linarith
  exact ⟨le_csInf hS_nonempty hS_lower, le_trans (csInf_le hS_bdd hL₀_mem) hL₀_le⟩
