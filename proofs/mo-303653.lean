import OMAStatements.S_mo_303653
import Mathlib

open Complex Set

lemma core (γ : Circle → ℂ) (hc : Continuous γ) (hi : Function.Injective γ) (ε : ℝ) (hε : 0 < ε) (t : ℝ)
    (hne : (γ (Circle.exp 0)).re ≠ (γ (Circle.exp t)).re)
    (hn : ∀ θ ∈ uIcc 0 t, dist (γ (Circle.exp θ)) (γ (Circle.exp 0)) < ε / 4) :
    ∃ γ' : Circle → ℂ, Continuous γ' ∧ Function.Injective γ' ∧ (∀ z, dist (γ' z) (γ z) < ε) ∧
      ∃ c u : ℂ, u ≠ 0 ∧ c + u ∈ range γ' ∧ c + I * u ∈ range γ' ∧
        c - u ∈ range γ' ∧ c - I * u ∈ range γ' := by
  have hb (θ) (h : θ ∈ uIcc 0 t) : |(γ (Circle.exp θ) - γ (Circle.exp 0)).re| < ε / 4 :=
    (abs_re_le_norm _).trans_lt (by rw [← dist_eq_norm]; exact hn θ h)
  have hb' (θ) (h : θ ∈ uIcc 0 t) : |(γ (Circle.exp θ) - γ (Circle.exp 0)).im| < ε / 4 :=
    (abs_im_le_norm _).trans_lt (by rw [← dist_eq_norm]; exact hn θ h)
  have hwb := abs_lt.1 (hb t right_mem_uIcc)
  simp only [sub_re] at hwb
  generalize ha : (γ (Circle.exp 0)).re = a at *
  obtain ⟨w, hw3⟩ : ∃ w, 3 * w = (γ (Circle.exp t)).re - a := ⟨_, mul_div_cancel₀ _ three_ne_zero⟩
  have hw : w ≠ 0 := fun h => hne (by linarith)
  choose θ hθ hx using fun k : Fin 4 => intermediate_value_uIcc (a := (0 : ℝ)) (b := t)
    (f := fun θ => (γ (Circle.exp θ)).re) (by fun_prop) (by
      show a + k * w ∈ uIcc (γ (Circle.exp 0)).re (γ (Circle.exp t)).re; rw [ha]
      have : (k : ℝ) ≤ 3 := by exact_mod_cast (show (k : ℕ) ≤ 3 by omega)
      have := (k : ℕ).cast_nonneg (α := ℝ)
      rw [mem_uIcc]; rcases le_total a (γ (Circle.exp t)).re with h | h <;> [left; right] <;>
        constructor <;> nlinarith)
  set y : Fin 4 → ℝ := ![-w / 2, 3 * w / 2, -3 * w / 2, w / 2]
  set d : Fin 4 → ℝ := fun k => (γ (Circle.exp 0)).im + y k - (γ (Circle.exp (θ k))).im
  have hd (k : Fin 4) : |d k| ≤ ε / 2 := by
    have h1 := abs_lt.1 (hb' _ (hθ k)); simp only [sub_im] at h1
    have h2 : |y k| ≤ ε / 4 := by fin_cases k <;> simp [y, abs_le] <;> constructor <;> linarith
    rw [abs_le] at h2 ⊢; simp only [d]; constructor <;> linarith
  set P := Lagrange.interpolate Finset.univ (fun k : Fin 4 => a + k * w) d
  have hP (k : Fin 4) : P.eval (a + k * w) = d k := Lagrange.eval_interpolate_at_node (v := fun k : Fin 4 => a + k * w) d
    (fun i _ j _ h => by simpa [hw, Fin.val_inj] using h) (Finset.mem_univ k)
  set f := fun x => max (-(ε / 2)) (min (ε / 2) (P.eval x))
  have hf (k : Fin 4) : f (a + k * w) = d k := by
    simp only [f, hP]; rw [min_eq_right (abs_le.1 (hd k)).2, max_eq_right (abs_le.1 (hd k)).1]
  have hv (k : Fin 4) : γ (Circle.exp (θ k)) + I * f (γ (Circle.exp (θ k))).re =
      ⟨a + k * w, (γ (Circle.exp 0)).im + y k⟩ := by
    apply Complex.ext <;> simp [hx, hf, d]
  refine ⟨fun z => γ z + I * f (γ z).re, by fun_prop, fun z z' h => ?_, fun z => ?_,
    ⟨a + 3 * w / 2, (γ (Circle.exp 0)).im⟩, ⟨3 * w / 2, w / 2⟩, by simp [Complex.ext_iff, hw],
    ⟨_, (hv 3).trans ?_⟩, ⟨_, (hv 1).trans ?_⟩, ⟨_, (hv 0).trans ?_⟩, ⟨_, (hv 2).trans ?_⟩⟩
  · have hr : (γ z).re = (γ z').re := by simpa using congrArg re h
    simp only [hr] at h
    exact hi (add_right_cancel h)
  · rw [dist_eq_norm, add_sub_cancel_left, norm_mul, norm_I, one_mul, norm_real, Real.norm_eq_abs]
    exact (abs_le.2 ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩).trans_lt (by linarith)
  all_goals apply Complex.ext <;> simp [y] <;> ring

theorem OMA.solution : type_of% @OMA.S_mo_303653.main := by
  intro γ hc hi ε hε
  obtain ⟨η, hη, h⟩ := Metric.continuous_iff.1 (hc.comp Circle.exp.continuous) 0 (ε / 4) (by linarith)
  have ht : 0 < min (η / 2) 1 := by positivity
  have hne : γ (Circle.exp 0) ≠ γ (Circle.exp (min (η / 2) 1)) := fun e => by
    obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 (hi e)
    have := min_le_right (η / 2) 1
    have := Real.pi_gt_three
    rcases le_or_gt m (-1) with h1 | h1
    · have : (m : ℝ) ≤ -1 := by exact_mod_cast h1
      nlinarith
    · have : (0 : ℝ) ≤ m := by exact_mod_cast (show (0 : ℤ) ≤ m by omega)
      nlinarith
  obtain ⟨ω, hω, hre⟩ : ∃ ω : ℂ, ‖ω‖ = 1 ∧ (ω * γ (Circle.exp 0)).re ≠ (ω * γ (Circle.exp (min (η / 2) 1))).re := by
    by_cases h : (γ (Circle.exp 0)).re = (γ (Circle.exp (min (η / 2) 1))).re
    · exact ⟨-I, by simp, by simpa using fun h' => hne (Complex.ext h h')⟩
    · exact ⟨1, by simp, by simpa using h⟩
  have hω0 : ω ≠ 0 := by rintro rfl; simp at hω
  obtain ⟨g, hgc, hgi, hgd, c, u, hu, h1, h2, h3, h4⟩ := core (fun z => ω * γ z) (by fun_prop)
    (fun x y e => hi (mul_left_cancel₀ hω0 e)) ε hε _ hre fun θ hθ => by
      rw [dist_eq_norm, ← mul_sub, norm_mul, hω, one_mul, ← dist_eq_norm]
      refine h θ ?_
      rw [uIcc_of_le ht.le] at hθ
      rw [Real.dist_eq, sub_zero, abs_of_nonneg hθ.1]
      exact hθ.2.trans_lt ((min_le_left _ _).trans_lt (by linarith))
  have key : ∀ p ∈ range g, ω⁻¹ * p ∈ range fun z => ω⁻¹ * g z := by rintro _ ⟨z, rfl⟩; exact ⟨z, rfl⟩
  refine ⟨fun z => ω⁻¹ * g z, by fun_prop, fun x y e => hgi (mul_left_cancel₀ (inv_ne_zero hω0) e), fun z => ?_,
    ω⁻¹ * c, ω⁻¹ * u, by simp [hω0, hu], ?_, ?_, ?_, ?_⟩
  · have := hgd z
    rwa [dist_eq_norm, show g z - ω * γ z = ω * (ω⁻¹ * g z - γ z) by field_simp, norm_mul, hω, one_mul,
      ← dist_eq_norm] at this
  · convert key _ h1 using 1; ring
  · convert key _ h2 using 1; ring
  · convert key _ h3 using 1; ring
  · convert key _ h4 using 1; ring
