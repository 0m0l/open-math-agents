import OMAStatements.S_mo_298252
import Mathlib

theorem Y298252_abs (f : ℤ × ℤ → ℝ) (k : ℕ) : ∀ x,
    |OMA.S_mo_298252.walk f k x| ≤ OMA.S_mo_298252.walk (fun y => |f y|) k x := by
  induction k with
  | zero => intro x; simp [OMA.S_mo_298252.walk]
  | succ k ih =>
    rintro ⟨a, b⟩
    simp only [OMA.S_mo_298252.walk]
    rw [abs_div, abs_of_pos (by norm_num : (0:ℝ) < 4)]
    gcongr
    calc _ ≤ |OMA.S_mo_298252.walk f k (a + 1, b) + OMA.S_mo_298252.walk f k (a - 1, b) +
          OMA.S_mo_298252.walk f k (a, b + 1)| + |OMA.S_mo_298252.walk f k (a, b - 1)| :=
          abs_add_le _ _
      _ ≤ |OMA.S_mo_298252.walk f k (a + 1, b) + OMA.S_mo_298252.walk f k (a - 1, b)| +
          |OMA.S_mo_298252.walk f k (a, b + 1)| + |OMA.S_mo_298252.walk f k (a, b - 1)| := by
          gcongr; exact abs_add_le _ _
      _ ≤ |OMA.S_mo_298252.walk f k (a + 1, b)| + |OMA.S_mo_298252.walk f k (a - 1, b)| +
          |OMA.S_mo_298252.walk f k (a, b + 1)| + |OMA.S_mo_298252.walk f k (a, b - 1)| := by
          gcongr; exact abs_add_le _ _
      _ ≤ _ := by gcongr <;> exact ih _

theorem Y298252_bdd (f : ℤ × ℤ → ℝ) (C : ℝ) (hC : ∀ y, |f y| ≤ C) (k : ℕ) : ∀ x,
    OMA.S_mo_298252.walk (fun y => |f y|) k x ≤ C := by
  induction k with
  | zero => intro x; simp [OMA.S_mo_298252.walk, hC]
  | succ k ih =>
    rintro ⟨a, b⟩
    simp only [OMA.S_mo_298252.walk]
    have := ih (a + 1, b); have := ih (a - 1, b); have := ih (a, b + 1); have := ih (a, b - 1)
    rw [div_le_iff₀ (by norm_num)]
    linarith

theorem Y298252_part1 (f : ℤ × ℤ → ℝ) (x : ℤ × ℤ) (R : NNReal) (z : ℂ) (hz : ‖z‖ < (R : ℝ))
    (hs : Summable (fun k : ℕ => OMA.S_mo_298252.walk (fun y => |f y|) k x / k.factorial * (R : ℝ)^k)) :
    AnalyticAt ℂ (OMA.S_mo_298252.mean f x) z := by
  set c : ℕ → ℂ := fun k => ((OMA.S_mo_298252.walk f k x / k.factorial : ℝ) : ℂ) with hc
  set p := FormalMultilinearSeries.ofScalars ℂ c with hp
  have hnorm : ∀ k, ‖p k‖ * (R : ℝ) ^ k ≤
      OMA.S_mo_298252.walk (fun y => |f y|) k x / k.factorial * (R : ℝ)^k := by
    intro k
    rw [hp, FormalMultilinearSeries.ofScalars_norm]
    gcongr
    rw [hc]
    simp only [Complex.norm_real, Real.norm_eq_abs, abs_div, Nat.abs_cast]
    gcongr
    exact Y298252_abs f k x
  have hsum : Summable fun n => ‖p n‖ * (R : ℝ) ^ n :=
    Summable.of_nonneg_of_le (fun n => by positivity) hnorm hs
  have hrad : (R : ENNReal) ≤ p.radius := p.le_radius_of_summable_norm hsum
  have hzR : z ∈ Metric.eball (0 : ℂ) p.radius := by
    rw [Metric.mem_eball, edist_zero_right]
    refine lt_of_lt_of_le ?_ hrad
    rw [enorm_eq_nnnorm]
    exact_mod_cast hz
  have hpos : 0 < p.radius := lt_of_lt_of_le (by exact_mod_cast (lt_of_le_of_lt (norm_nonneg z) hz)) hrad
  have hball := p.hasFPowerSeriesOnBall hpos
  have heq : OMA.S_mo_298252.mean f x = fun w => Complex.exp (-w) * p.sum w := by
    funext w
    simp only [OMA.S_mo_298252.mean]
    congr 1
    have := FormalMultilinearSeries.ofScalars_sum_eq (E := ℂ) c w
    rw [FormalMultilinearSeries.ofScalarsSum] at this
    rw [← hp] at this
    rw [this]
    simp only [smul_eq_mul, hc]
  rw [heq]
  have h1 : AnalyticAt ℂ (fun w : ℂ => Complex.exp (-w)) z := by fun_prop
  exact h1.mul (hball.analyticAt_of_mem hzR)

theorem OMA.solution : type_of% @OMA.S_mo_298252.main := by
  refine ⟨fun f x R z hz hs => Y298252_part1 f x R z hz hs, ?_⟩
  rintro f ⟨C, hC⟩ x z
  have hC0 : 0 ≤ C := le_trans (abs_nonneg _) (hC (0, 0))
  set R : NNReal := ⟨‖z‖ + 1, by positivity⟩ with hR
  apply Y298252_part1 f x R z (by show ‖z‖ < ‖z‖ + 1; linarith)
  refine Summable.of_nonneg_of_le (fun k => by
      have : 0 ≤ OMA.S_mo_298252.walk (fun y => |f y|) k x :=
        le_trans (abs_nonneg _) (Y298252_abs f k x)
      positivity)
    (fun k => ?_) ((Real.summable_pow_div_factorial (R : ℝ)).mul_left C)
  rw [div_mul_eq_mul_div, mul_div_assoc]
  gcongr
  exact Y298252_bdd f C hC k x
