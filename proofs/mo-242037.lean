import OMAStatements.S_mo_242037
import Mathlib

open OMA.S_mo_242037 Real

noncomputable def L {n : ℕ} (v : Fin n → ℝ) : (Fin n → ℝ) →L[ℝ] ℝ :=
  ∑ k, v k • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => ℝ) k

lemma P {n : ℕ} (v : Fin n → ℝ) (c p : ℝ) (k : Fin n) (x : Fin n → ℝ) :
    partialDeriv k (fun y => c * sin (L v y + p)) x = c * v k * sin (L v x + (p + π / 2)) := by
  have hf := (((L v).hasFDerivAt (x := x) |>.add_const p).sin).const_mul c
  rw [partialDeriv, hf.differentiableAt.lineDeriv_eq_fderiv, hf.fderiv]
  simp [L, Pi.single_apply, ← add_assoc, sin_add_pi_div_two]
  ring

lemma P2 {n : ℕ} (v : Fin n → ℝ) (c p : ℝ) (k m : Fin n) (x : Fin n → ℝ) :
    partialDeriv m (partialDeriv k (fun y => c * sin (L v y + p))) x = -(c * v k * v m) * sin (L v x + p) := by
  rw [funext (P v c p k), P, show L v x + (p + π / 2 + π / 2) = L v x + p + π by ring, sin_add_pi]
  ring

theorem OMA.solution : type_of% @OMA.S_mo_242037.main := by
  intro n i j C₀ C₁ h₀ h₁ hij
  obtain ⟨v, hS, he⟩ : ∃ v : Fin n → ℝ, 0 < ∑ k, v k ^ 2 ∧ (∑ k, v k ^ 2) ^ 2 = -(C₀ * C₁) * (v i * v j) := by
    by_cases h : i = j
    · subst h
      have hc : 0 < -(C₀ * C₁) := by linarith [hij rfl]
      exact ⟨√(-(C₀ * C₁)) • Pi.single i 1, by simp [Pi.single_apply, hc], by
        simp [Pi.single_apply, Real.sq_sqrt hc.le, Real.mul_self_sqrt hc.le]; ring⟩
    obtain ⟨t, t0, ht⟩ : ∃ t : ℝ, 0 < t ∧ 4 * t ^ 2 = |C₀ * C₁| :=
      ⟨√|C₀ * C₁| / 2, by positivity, by rw [div_pow, Real.sq_sqrt (abs_nonneg _)]; ring⟩
    obtain ⟨e, he, hm⟩ : ∃ e : ℝ, e ^ 2 = 1 ∧ -(C₀ * C₁) * e = |C₀ * C₁| := by
      rcases lt_or_gt_of_ne (mul_ne_zero h₀ h₁) with h' | h'
      · exact ⟨1, by norm_num, by simp [abs_of_neg h']⟩
      · exact ⟨-1, by norm_num, by simp [abs_of_pos h']⟩
    refine ⟨Pi.single i t + Pi.single j (e * t), ?_, ?_⟩ <;>
      simp [Pi.single_apply, add_sq, Finset.sum_add_distrib, Ne.symm h]
    · positivity
    · linear_combination t ^ 4 * (e ^ 2 + 3) * he + t ^ 2 * ht - t ^ 2 * hm
  refine ⟨Set.univ, fun y => 1 * sin (L v y + 0), fun y => -(∑ k, v k ^ 2) / C₀ * sin (L v y + 0),
    isOpen_univ, Set.univ_nonempty, convex_univ, ⟨fun _ => 1, contDiff_const, by simp, by simp, by simp⟩,
    by fun_prop, by fun_prop, ⟨(π / 2 / ∑ k, v k ^ 2) • v, trivial, ?_⟩, ⟨(π / 2 / ∑ k, v k ^ 2) • v, trivial, ?_⟩,
    by simp, fun x _ => ?_, fun x _ => ?_⟩
  · simp [L, ← sq, hS.ne']
  · simp [L, ← sq, hS.ne', h₀]
  · simp only [laplacian, P2, ← Finset.sum_mul, ← Finset.mul_sum, ← sq, Finset.sum_neg_distrib, mul_assoc]
    field_simp
    linear_combination (sin (L v x + 0)) * he
  · simp only [laplacian, P2, ← Finset.sum_mul, ← Finset.mul_sum, ← sq, Finset.sum_neg_distrib, mul_assoc]
    field_simp
