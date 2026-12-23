import OMAStatements.S_mo_181713
import Mathlib

theorem expsub_aux (x : ℝ) (_hx : 0 ≤ x) : Real.exp x - 1 ≤ x * Real.exp x := by
  have h := Real.add_one_le_exp (-x)
  have h2 : Real.exp (-x) * Real.exp x = 1 := by rw [← Real.exp_add]; simp
  have h3 : 0 ≤ Real.exp x := (Real.exp_pos x).le
  nlinarith [mul_le_mul_of_nonneg_right h h3]

theorem OMA.solution : type_of% @OMA.S_mo_181713.main := by
  intro g α hg hα s hs
  obtain ⟨C, hC⟩ := hg
  set σ := s.re with hσ
  have hb : Summable (fun n : ℕ => (n : ℝ) ^ (1 / 2 - σ)) :=
    Real.summable_nat_rpow.2 (by linarith)
  have hz : ∀ n : ℕ, 2 ≤ n → ∀ i : Fin (g n),
      ‖α n i * Complex.cpow (n : ℂ) (-s)‖ ≤ (n : ℝ) ^ (1 / 2 - σ) := by
    intro n hn i
    have hnpos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
    have h1 : ‖Complex.cpow (n : ℂ) (-s)‖ = (n : ℝ) ^ (-σ) := by
      have := Complex.norm_natCast_cpow_of_pos (by omega : 0 < n) (-s)
      simpa using this
    rw [norm_mul, h1]
    have h2 : (n : ℝ) ^ (1 / 2 - σ) = Real.sqrt n * (n : ℝ) ^ (-σ) := by
      rw [Real.sqrt_eq_rpow, sub_eq_add_neg, Real.rpow_add hnpos]
    rw [h2]
    exact mul_le_mul_of_nonneg_right (hα n hn i) (Real.rpow_nonneg hnpos.le _)
  constructor
  · refine Summable.of_nonneg_of_le (fun n => ?_) (fun n => ?_) (hb.mul_left (C : ℝ))
    · split_ifs <;> positivity
    · split_ifs with h
      · calc ∑ i : Fin (g n), ‖α n i * Complex.cpow (n : ℂ) (-s)‖
            ≤ ∑ _i : Fin (g n), (n : ℝ) ^ (1 / 2 - σ) := Finset.sum_le_sum (fun i _ => hz n h i)
          _ = (g n : ℝ) * (n : ℝ) ^ (1 / 2 - σ) := by simp
          _ ≤ (C : ℝ) * (n : ℝ) ^ (1 / 2 - σ) := by
            apply mul_le_mul_of_nonneg_right (by exact_mod_cast hC n) (by positivity)
      · positivity
  · -- multipliable
    have hlim : Filter.Tendsto (fun n : ℕ => (n : ℝ) ^ (1 / 2 - σ)) Filter.atTop (nhds 0) := by
      have := tendsto_rpow_neg_atTop (y := σ - 1 / 2) (by linarith)
      have h2 := this.comp tendsto_natCast_atTop_atTop
      refine h2.congr (fun n => ?_)
      simp [Function.comp, neg_sub]
    have hev : ∀ᶠ n : ℕ in Filter.atTop, 2 ≤ n ∧ (n : ℝ) ^ (1 / 2 - σ) ≤ 1 / 2 :=
      (Filter.eventually_ge_atTop 2).and (hlim.eventually (ge_mem_nhds (by norm_num : (0:ℝ) < 1 / 2)))
    have hsum : Summable (fun n : ℕ => ‖(if 2 ≤ n then ∏ i : Fin (g n),
        (1 - α n i * Complex.cpow (n : ℂ) (-s))⁻¹ else (1 : ℂ)) - 1‖) := by
      refine Summable.of_norm_bounded_eventually
        (g := fun n : ℕ => (2 * (C : ℝ) * Real.exp C) * (n : ℝ) ^ (1 / 2 - σ))
        (hb.mul_left _) ?_
      have hev' : ∀ᶠ n : ℕ in Filter.cofinite, 2 ≤ n ∧ (n : ℝ) ^ (1 / 2 - σ) ≤ 1 / 2 := by
        rw [Nat.cofinite_eq_atTop]; exact hev
      filter_upwards [hev'] with n ⟨hn2, hn⟩
      rw [if_pos hn2]
      set u : Fin (g n) → ℂ := fun i => α n i * Complex.cpow (n : ℂ) (-s) with hu
      have hu1 : ∀ i, ‖u i‖ ≤ (n : ℝ) ^ (1 / 2 - σ) := fun i => hz n hn2 i
      have hinv : ∀ i, (1 - u i)⁻¹ = 1 + (u i / (1 - u i)) := by
        intro i
        have : (1 - u i) ≠ 0 := by
          intro h0
          have : u i = 1 := by linear_combination -h0
          have := hu1 i
          rw [‹u i = 1›] at this
          simp at this
          linarith
        field_simp
        ring
      have hbd : ∀ i, ‖u i / (1 - u i)‖ ≤ 2 * ‖u i‖ := by
        intro i
        have h1 : 1 / 2 ≤ ‖1 - u i‖ := by
          have := norm_sub_norm_le (1 : ℂ) (u i)
          have := hu1 i
          simp at *
          linarith
        rw [norm_div]
        rw [div_le_iff₀ (by linarith)]
        nlinarith [norm_nonneg (u i)]
      have hrw : (∏ i : Fin (g n), (1 - α n i * Complex.cpow (n : ℂ) (-s))⁻¹) =
          ∏ i : Fin (g n), (1 + (u i / (1 - u i))) := by
        refine Finset.prod_congr rfl (fun i _ => ?_)
        rw [← hinv i]
      rw [hrw, norm_norm]
      refine (Finset.norm_prod_one_add_sub_one_le (Finset.univ : Finset (Fin (g n))) (fun i => u i / (1 - u i))).trans ?_
      have hS : ∑ i : Fin (g n), ‖u i / (1 - u i)‖ ≤ 2 * (C : ℝ) * (n : ℝ) ^ (1 / 2 - σ) := by
        calc ∑ i : Fin (g n), ‖u i / (1 - u i)‖
            ≤ ∑ _i : Fin (g n), 2 * (n : ℝ) ^ (1 / 2 - σ) :=
              Finset.sum_le_sum (fun i _ => (hbd i).trans (by linarith [hu1 i]))
          _ = (g n : ℝ) * (2 * (n : ℝ) ^ (1 / 2 - σ)) := by simp
          _ ≤ (C : ℝ) * (2 * (n : ℝ) ^ (1 / 2 - σ)) :=
            mul_le_mul_of_nonneg_right (by exact_mod_cast hC n) (by positivity)
          _ = 2 * (C : ℝ) * (n : ℝ) ^ (1 / 2 - σ) := by ring
      have hS0 : 0 ≤ ∑ i : Fin (g n), ‖u i / (1 - u i)‖ := Finset.sum_nonneg (fun i _ => norm_nonneg _)
      have hSC : ∑ i : Fin (g n), ‖u i / (1 - u i)‖ ≤ C := by
        have : (C : ℝ) * (n : ℝ) ^ (1 / 2 - σ) ≤ C * (1 / 2) :=
          mul_le_mul_of_nonneg_left hn (by positivity)
        linarith
      calc Real.exp (∑ i : Fin (g n), ‖u i / (1 - u i)‖) - 1
          ≤ (∑ i : Fin (g n), ‖u i / (1 - u i)‖) * Real.exp (∑ i : Fin (g n), ‖u i / (1 - u i)‖) :=
            expsub_aux _ hS0
        _ ≤ (2 * (C : ℝ) * (n : ℝ) ^ (1 / 2 - σ)) * Real.exp C :=
            mul_le_mul hS (Real.exp_le_exp.2 hSC) (Real.exp_pos _).le (by positivity)
        _ = (2 * (C : ℝ) * Real.exp C) * (n : ℝ) ^ (1 / 2 - σ) := by ring
    have := multipliable_one_add_of_summable (f := fun n : ℕ => (if 2 ≤ n then ∏ i : Fin (g n),
        (1 - α n i * Complex.cpow (n : ℂ) (-s))⁻¹ else (1 : ℂ)) - 1) hsum
    simpa using this
