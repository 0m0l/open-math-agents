import OMAStatements.S_mo_426112
import Mathlib

-- Problem: mo-426112
-- Upstream: https://mathoverflow.net/questions/426112
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



theorem OMA.solution : type_of% @OMA.S_mo_426112.main := by
  intro K m C B T f hC hB hf hs hb ht
  refine ⟨?_, ?_⟩
  · intro φ hφ
    have hz : (fun x => f x * φ x) = 0 := by
      funext x
      by_cases hx : x ∈ K
      · simp [hφ x hx]
      · simp [hs x hx]
    rw [hz, map_zero]
  suffices h : ∀ (φ : ℝ → ℂ) (M : ℝ), 0 ≤ M → ContDiff ℝ (⊤ : ℕ∞) φ →
      (∀ k ≤ m, ∀ x ∈ K, ‖iteratedDeriv k φ x‖ ≤ M) →
      ‖T (fun x => f x * φ x)‖ ≤ C * 2 ^ m * B * M by
    refine ⟨h, fun ξ => ?_⟩
    let g := fun x : ℝ => Complex.exp (-Complex.I * ((x : ℂ) * (ξ : ℂ)))
    have hg : ContDiff ℝ (⊤ : ℕ∞) g :=
      (contDiff_const.mul (Complex.ofRealCLM.contDiff.mul contDiff_const)).cexp
    apply h g _ (by positivity) hg
    intro k hk x _
    have hd : deriv g = fun y => g y * (-Complex.I * (ξ : ℂ)) := by
      funext y
      have hy : HasDerivAt (fun z : ℝ => (z : ℂ)) 1 y := by
        simpa using! Complex.ofRealCLM.hasDerivAt (x := y)
      simpa [g] using ((hy.mul_const (ξ : ℂ)).const_mul (-Complex.I)).cexp.deriv
    have hn : ‖iteratedDeriv k g x‖ = |ξ| ^ k := by
      clear hk
      induction k with
      | zero => simp [g, Complex.norm_exp, Complex.mul_re, Complex.mul_im]
      | succ k ih =>
        rw [iteratedDeriv_succ', hd, iteratedDeriv_mul_const_field, norm_mul, ih, pow_succ]
        simp
    rw [hn]
    exact (pow_le_pow_left₀ (abs_nonneg ξ) (by linarith : |ξ| ≤ 1 + |ξ|) k).trans
      (pow_le_pow_right₀ (by simp) hk)
  intro φ M hM hφ hm
  rw [mul_assoc C, mul_assoc C]
  apply ht _ _ (by positivity) (hf.mul hφ) (fun x hx => by simp [hs x hx])
  intro k hk x hx
  have hle : (k : WithTop ℕ∞) ≤ ↑(⊤ : ℕ∞) := by exact_mod_cast (le_top : (k : ℕ∞) ≤ ⊤)
  change ‖iteratedDeriv k (f * φ) x‖ ≤ _
  rw [iteratedDeriv_mul (hf.of_le hle).contDiffAt (hφ.of_le hle).contDiffAt]
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ i ∈ Finset.range (k + 1), (k.choose i : ℝ) * B * M := by
      apply Finset.sum_le_sum
      intro i hi
      have hi' := Finset.mem_range.mp hi
      rw [norm_mul, norm_mul, Complex.norm_natCast]
      exact mul_le_mul (mul_le_mul_of_nonneg_left (hb i (by omega) x hx) (by positivity))
        (hm _ (by omega) x hx) (norm_nonneg _) (by positivity)
    _ = (2 : ℝ) ^ k * B * M := by
      rw [← Finset.sum_mul, ← Finset.sum_mul, ← Nat.cast_sum, Nat.sum_range_choose]
      simp
    _ ≤ _ := by gcongr; norm_num
