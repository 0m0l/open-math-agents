import OMAStatements.S_mo_426112
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Data.Nat.Choose.Sum

open OMA.S_mo_426112
open scoped BigOperators

namespace OMA.P_mo_426112

lemma product_bound (K : Set ℝ) (m : ℕ) (f g : ℝ → ℂ) (B M : ℝ)
    (hB : 0 ≤ B) (hM : 0 ≤ M)
    (hf : ContDiff ℝ (⊤ : ℕ∞) f) (hg : ContDiff ℝ (⊤ : ℕ∞) g)
    (bf : ∀ k ≤ m, ∀ x ∈ K, ‖iteratedDeriv k f x‖ ≤ B)
    (bg : ∀ k ≤ m, ∀ x ∈ K, ‖iteratedDeriv k g x‖ ≤ M)
    (k : ℕ) (hk : k ≤ m) (x : ℝ) (hx : x ∈ K) :
    ‖iteratedDeriv k (fun x => f x * g x) x‖ ≤ 2 ^ m * B * M := by
  have hf' : ContDiffAt ℝ k f x := (hf.of_le (WithTop.coe_le_coe.mpr le_top)).contDiffAt
  have hg' : ContDiffAt ℝ k g x := (hg.of_le (WithTop.coe_le_coe.mpr le_top)).contDiffAt
  rw [iteratedDeriv_fun_mul hf' hg']
  calc
    _ ≤ ∑ i ∈ Finset.range (k + 1),
        ‖(k.choose i : ℂ) * iteratedDeriv i f x * iteratedDeriv (k - i) g x‖ :=
      norm_sum_le _ _
    _ ≤ ∑ i ∈ Finset.range (k + 1), (k.choose i : ℝ) * B * M := by
      apply Finset.sum_le_sum
      intro i hi
      have hik : i ≤ k := Nat.le_of_lt_succ (Finset.mem_range.mp hi)
      simp only [norm_mul, Complex.norm_natCast]
      gcongr
      · exact bf i (hik.trans hk) x hx
      · exact bg (k - i) ((Nat.sub_le k i).trans hk) x hx
    _ = (2 : ℝ) ^ k * B * M := by
      simp only [← Finset.sum_mul, ← Nat.cast_sum, Nat.sum_range_choose,
        Nat.cast_pow, Nat.cast_ofNat]
    _ ≤ _ := by
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hk) hB) hM

lemma exponential_derivative (c : ℂ) (k : ℕ) :
    iteratedDeriv k (fun x : ℝ => Complex.exp (c * x)) =
      fun x : ℝ => c ^ k * Complex.exp (c * (x : ℂ)) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [iteratedDeriv_succ, ih]
    funext x
    have hd : HasDerivAt (fun y : ℝ => c * (y : ℂ)) c x := by
      exact (hasDerivAt_const_mul c (x := (x : ℂ))).comp_ofReal
    convert (hd.cexp.const_mul (c ^ k)).deriv using 1 <;> ring

end OMA.P_mo_426112

open OMA.P_mo_426112

theorem OMA.solution : type_of% @OMA.S_mo_426112.main := by
  intro K m C B T f hC hB hf hz bf hT
  have hprod : ∀ (g : ℝ → ℂ) (M : ℝ), 0 ≤ M →
      ContDiff ℝ (⊤ : ℕ∞) g →
      (∀ k ≤ m, ∀ x ∈ K, ‖iteratedDeriv k g x‖ ≤ M) →
      ‖T (fun x => f x * g x)‖ ≤ (C * 2 ^ m * B) * M := by
    intro g M hM hg bg
    have hb := product_bound K m f g B M hB hM hf hg bf bg
    have ht := hT (fun x => f x * g x) (2 ^ m * B * M) (by positivity)
      (hf.mul hg) (fun x hx => by rw [hz x hx, zero_mul]) hb
    calc
      _ ≤ C * (2 ^ m * B * M) := ht
      _ = _ := by ring
  refine ⟨?_, hprod, ?_⟩
  · intro g hg
    have he : (fun x => f x * g x) = 0 := by
      funext x
      by_cases hx : x ∈ K
      · simp [hg x hx]
      · simp [hz x hx]
    rw [he, map_zero]
  · intro ξ
    let c : ℂ := (-Complex.I) * (ξ : ℂ)
    have he (x : ℝ) : -Complex.I * ((x : ℂ) * (ξ : ℂ)) = c * (x : ℂ) := by
      dsimp [c]
      ring
    simp only [he]
    have hg : ContDiff ℝ (⊤ : ℕ∞) (fun x : ℝ => Complex.exp (c * x)) := by
      exact (Complex.contDiff_exp (𝕜 := ℝ)).comp
        (contDiff_const.mul Complex.ofRealCLM.contDiff)
    apply hprod _ ((1 + |ξ|) ^ m) (by positivity) hg
    intro k hk x _
    rw [exponential_derivative, norm_mul, norm_pow]
    have hc : ‖c‖ = |ξ| := by
      simp [c, norm_mul, Complex.norm_real, Real.norm_eq_abs]
    have hunit : ‖Complex.exp (c * (x : ℂ))‖ = 1 := by
      have he' : c * (x : ℂ) = ((-(ξ * x) : ℝ) : ℂ) * Complex.I := by
        push_cast
        dsimp [c]
        ring
      rw [he', Complex.norm_exp_ofReal_mul_I]
    rw [hc, hunit, mul_one]
    exact (pow_le_pow_left₀ (abs_nonneg ξ) (by linarith : |ξ| ≤ 1 + |ξ|) k).trans
      (pow_le_pow_right₀ (by linarith [abs_nonneg ξ]) hk)
