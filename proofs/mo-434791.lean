import OMAStatements.S_mo_434791
import Mathlib

-- Problem: mo-434791
-- Upstream: https://mathoverflow.net/questions/434791
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)

open scoped ContDiff MatrixGroups
open CongruenceSubgroup UpperHalfPlane


namespace OMA.Aux_mo_434791
open MeasureTheory FourierTransform OMA.S_mo_434791

noncomputable def phase (x t : ℝ) :=
  Complex.exp ((↑(2 * Real.pi * inner ℝ t x) : ℂ) * Complex.I)

lemma estimate (g : SchwartzMap ℝ ℂ) (d : ℕ → ℂ) (x : ℕ → ℝ)
    (hd : Summable d) (K : ℝ)
    (h : ∀ t, ‖∑' n, d n * phase (x n) t‖ ≤ K) :
    ‖∑' n, d n * g (x n)‖ ≤ K * ∫ t, ‖𝓕 g t‖ := by
  let G := 𝓕 g
  have hi : Integrable (⇑G) := G.integrable
  let F := fun (n : ℕ) (t : ℝ) => d n * (phase (x n) t * G t)
  have hF : ∀ n, Integrable (F n) := by
    intro n
    apply Integrable.const_mul
    apply hi.bdd_mul (c := 1)
    · apply Continuous.aestronglyMeasurable
      unfold phase
      fun_prop
    · exact Filter.Eventually.of_forall fun t => (Complex.norm_exp_ofReal_mul_I _).le
  have hs : Summable (fun n => ∫ t, ‖F n t‖) := by
    simpa only [F, phase, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul,
      integral_const_mul] using hd.norm.mul_right (∫ t, ‖G t‖)
  have he (n : ℕ) : d n * g (x n) = ∫ t, F n t := by
    unfold F
    rw [integral_const_mul]
    have heq : 𝓕⁻ (⇑G) = ⇑g := by
      rw [← SchwartzMap.fourierInv_coe]
      exact congrArg DFunLike.coe (fourierInv_fourier_eq g)
    rw [← heq, Real.fourierInv_eq']
    rfl
  simp_rw [he]
  rw [integral_tsum_of_summable_integral_norm hF hs, ← integral_const_mul]
  apply norm_integral_le_of_norm_le (hi.norm.const_mul K)
  apply Filter.Eventually.of_forall
  intro t
  simp only [F, ← mul_assoc, tsum_mul_right, norm_mul]
  exact mul_le_mul_of_nonneg_right (h t) (norm_nonneg _)

end OMA.Aux_mo_434791

open OMA.Aux_mo_434791 OMA.S_mo_434791 FourierTransform MeasureTheory

theorem OMA.solution : type_of% @OMA.S_mo_434791.main := by
  intro N hN χ f _ c hc w hw hs
  let : NeZero N := ⟨hN.ne'⟩
  obtain ⟨A, hA⟩ := CuspFormClass.exists_bound f
  let u := fun x : ℝ => Complex.exp (2 * Real.pi * (x : ℂ)) * w x
  have hu : HasCompactSupport u := HasCompactSupport.mul_left (f := fun x : ℝ =>
    Complex.exp (2 * Real.pi * (x : ℂ))) hs
  have hu' : ContDiff ℝ ∞ u := by
    exact (contDiff_const.mul Complex.ofRealCLM.contDiff).cexp.mul hw
  let g := hu.toSchwartzMap hu'
  refine ⟨|A| * (∫ t, ‖𝓕 g t‖), mul_nonneg (abs_nonneg _) (integral_nonneg
    fun t => norm_nonneg _), ?_⟩
  intro B hB a q _
  have hpos : 0 < B := by linarith
  let z := fun t : ℝ => (⟨-(a : ℂ) / q + (t : ℂ) / B + (↑B)⁻¹ * Complex.I, by
    simp [← Complex.ofReal_intCast, ← Complex.ofReal_natCast, ← Complex.ofReal_div,
      ← Complex.ofReal_neg, ← Complex.ofReal_inv, inv_pos.mpr hpos]⟩ : ℍ)
  let d := fun n : ℕ => c (n+1) * e (((n : ℂ)+1) * (z 0 : ℂ))
  let x := fun n : ℕ => ((n : ℝ)+1) / B
  have hd : Summable d := (hc (z 0)).summable
  have ht (t : ℝ) : ‖∑' n, d n * phase (x n) t‖ ≤ |A| * Real.sqrt B := by
    have he (n : ℕ) : d n * phase (x n) t =
        c (n+1) * e (((n : ℂ)+1) * (z t : ℂ)) := by
      unfold d e phase x
      rw [mul_assoc, ← Complex.exp_add]
      congr 2
      simp only [z, Real.inner_apply]
      push_cast
      ring
    simp_rw [he]
    rw [(hc (z t)).tsum_eq]
    have hz : (z t).im = B⁻¹ := by
      simp [z, UpperHalfPlane.im, ← Complex.ofReal_intCast, ← Complex.ofReal_natCast,
        ← Complex.ofReal_div, ← Complex.ofReal_neg, ← Complex.ofReal_inv]
    apply (hA (z t)).trans
    rw [hz, Int.cast_one, ← Real.sqrt_eq_rpow, Real.sqrt_inv, div_inv_eq_mul]
    exact mul_le_mul_of_nonneg_right (le_abs_self _) (Real.sqrt_nonneg _)
  have he (n : ℕ) : c (n+1) * e (-(a : ℂ) / q * ((n : ℂ)+1)) * w (x n) =
      d n * g (x n) := by
    change _ = d n * (Complex.exp (2 * Real.pi * (x n : ℂ)) * w (x n))
    unfold d e
    rw [← mul_assoc (c _ * _) _ _]
    congr 1
    rw [mul_assoc (c _) _ _, ← Complex.exp_add]
    congr 2
    simp only [x, z]
    push_cast
    ring_nf
    simp [Complex.I_sq]
    ring
  change ‖∑' n, c (n+1) * e (-(a : ℂ) / q * ((n : ℂ)+1)) * w (x n)‖ ≤ _
  simp_rw [he]
  exact (estimate g d x hd _ ht).trans (by apply le_of_eq; ring)
