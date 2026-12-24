import OMAStatements.S_mo_428069
import Mathlib

namespace OMA_H_S
open OMA.S_mo_428069 MeasureTheory Complex Real

lemma mk2 (x y : Fin 2 → ℝ) : mink 1 x y = -(x 0 * y 0) + x 1 * y 1 := by
  simp [mink]

lemma bm (η : ℝ) (x y : Fin 2 → ℝ) : mink 1 (boost11 η x) (boost11 η y) = mink 1 x y := by
  simp [mk2, boost11]
  linear_combination (x 1 * y 1 - x 0 * y 0) * Real.cosh_sq_sub_sinh_sq η

lemma binv (η : ℝ) (x : Fin 2 → ℝ) : boost11 η (boost11 (-η) x) = x := by
  ext i
  fin_cases i
  · simp [boost11]
    linear_combination (x 0) * Real.cosh_sq_sub_sinh_sq η
  · simp [boost11]
    linear_combination (x 1) * Real.cosh_sq_sub_sinh_sq η

lemma bc (η : ℝ) : Continuous (boost11 η) := by
  unfold boost11
  refine continuous_pi fun i => ?_
  fin_cases i <;> simp <;> fun_prop

noncomputable def bh (η : ℝ) : (Fin 2 → ℝ) ≃ₜ (Fin 2 → ℝ) where
  toFun := boost11 (-η)
  invFun := boost11 η
  left_inv := binv η
  right_inv x := by simpa using binv (-η) x
  continuous_toFun := bc _
  continuous_invFun := bc _

lemma bmp (η : ℝ) : MeasurePreserving (boost11 (-η)) volume volume := by
  let L := Matrix.toLin' !![Real.cosh (-η), Real.sinh (-η); Real.sinh (-η), Real.cosh (-η)]
  have hL : boost11 (-η) = L := by
    funext x
    ext i
    fin_cases i <;> simp [L, boost11, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  have hd : LinearMap.det L = 1 := by
    simp only [L, LinearMap.det_toLin', Matrix.det_fin_two_of]
    linear_combination Real.cosh_sq_sub_sinh_sq (-η)
  refine ⟨(bc _).measurable, ?_⟩
  rw [hL, Real.map_linearMap_volume_pi_eq_smul_volume_pi (by rw [hd]; exact one_ne_zero), hd]
  simp

noncomputable def ph (m η ξ : ℝ) : ℝ := Real.sinh η * Real.sqrt (ξ ^ 2 + m ^ 2) + Real.cosh η * ξ

lemma sq' (m η ξ : ℝ) (hm : 0 < m) : Real.sqrt (ph m η ξ ^ 2 + m ^ 2)
    = Real.cosh η * Real.sqrt (ξ ^ 2 + m ^ 2) + Real.sinh η * ξ := by
  have h0 : 0 < ξ^2 + m^2 := by positivity
  have hs := Real.sq_sqrt h0.le
  have h1 : |ξ| ≤ Real.sqrt (ξ ^ 2 + m ^ 2) := Real.abs_le_sqrt (by nlinarith)
  have h2 : |Real.sinh η| ≤ Real.cosh η := by
    rw [abs_le]
    have a := Real.sinh_lt_cosh η
    have b := Real.sinh_lt_cosh (-η)
    rw [Real.sinh_neg, Real.cosh_neg] at b
    constructor <;> linarith
  have h3 : 0 ≤ Real.cosh η * Real.sqrt (ξ ^ 2 + m ^ 2) + Real.sinh η * ξ := by
    have : |Real.sinh η * ξ| ≤ Real.cosh η * Real.sqrt (ξ ^ 2 + m ^ 2) := by
      rw [abs_mul]
      exact mul_le_mul h2 h1 (abs_nonneg _) (Real.cosh_pos η).le
    linarith [(abs_le.1 this).1]
  rw [Real.sqrt_eq_iff_eq_sq (by positivity) h3]
  unfold ph
  linear_combination (Real.sinh η ^ 2 - Real.cosh η ^ 2) * hs
    - (ξ^2 + m^2) * Real.cosh_sq_sub_sinh_sq η + ξ^2 * Real.cosh_sq_sub_sinh_sq η

lemma pinv (m η ξ : ℝ) (hm : 0 < m) : ph m (-η) (ph m η ξ) = ξ := by
  unfold ph
  rw [show Real.sinh η * Real.sqrt (ξ ^ 2 + m ^ 2) + Real.cosh η * ξ = ph m η ξ from rfl,
    sq' m η ξ hm, Real.sinh_neg, Real.cosh_neg]
  unfold ph
  linear_combination ξ * Real.cosh_sq_sub_sinh_sq η

lemma inv3 (m η : ℝ) (hm : 0 < m) (F : ℝ → ℂ) :
    ∫ ξ : ℝ, ((m / Real.sqrt (ξ ^ 2 + m ^ 2) : ℝ) : ℂ) * F (ph m η ξ) =
    ∫ ξ : ℝ, ((m / Real.sqrt (ξ ^ 2 + m ^ 2) : ℝ) : ℂ) * F ξ := by
  have hd : ∀ x ∈ (Set.univ : Set ℝ), HasDerivWithinAt (ph m η)
      (Real.sqrt (ph m η x ^ 2 + m ^ 2) / Real.sqrt (x^2+m^2)) Set.univ x := by
    intro x _
    have h0 : 0 < x^2 + m^2 := by positivity
    have hs : Real.sqrt (x^2+m^2) ≠ 0 := (Real.sqrt_pos.2 h0).ne'
    have := ((((hasDerivAt_pow 2 x).add_const (m^2)).sqrt h0.ne').const_mul (Real.sinh η)).add
      ((hasDerivAt_id x).const_mul (Real.cosh η))
    refine (this.congr_deriv ?_).hasDerivWithinAt
    rw [sq' m η x hm]
    push_cast
    field_simp
    ring
  have hi : Set.InjOn (ph m η) Set.univ := by
    intro a _ b _ h
    rw [← pinv m η a hm, ← pinv m η b hm, h]
  have him : ph m η '' Set.univ = Set.univ := by
    rw [Set.image_univ]
    refine Function.Surjective.range_eq fun y => ⟨ph m (-η) y, ?_⟩
    simpa using pinv m (-η) y hm
  have := integral_image_eq_integral_abs_deriv_smul MeasurableSet.univ hd hi
    (fun ξ => ((m / Real.sqrt (ξ ^ 2 + m ^ 2) : ℝ) : ℂ) * F ξ)
  rw [him, setIntegral_univ, setIntegral_univ] at this
  rw [this]
  congr 1; funext x
  have h0 : 0 < x^2 + m^2 := by positivity
  have h1 : 0 < ph m η x ^ 2 + m^2 := by positivity
  have a := (Real.sqrt_pos.2 h0).ne'
  have b := (Real.sqrt_pos.2 h1).ne'
  rw [abs_of_nonneg (by positivity), Complex.real_smul, ← mul_assoc, ← Complex.ofReal_mul]
  congr 2
  field_simp

end OMA_H_S

theorem OMA.solution : type_of% @OMA.S_mo_428069.main := by
  open OMA.S_mo_428069 OMA_H_S MeasureTheory Complex Real in
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro d m hm
    refine ⟨fun p => ?_, fun q hq h0 => ?_⟩
    · have h : 0 < (∑ i : Fin d, (p i) ^ 2) + m ^ 2 := by positivity
      refine ⟨?_, by simpa [shellParam] using Real.sqrt_pos.2 h⟩
      simp only [mink, shellParam, Fin.cons_zero, Fin.cons_succ, ← sq]
      rw [Real.sq_sqrt h.le]; ring
    · refine ⟨fun i => q i.succ, ?_, fun p hp => ?_⟩
      · have : Real.sqrt ((∑ i : Fin d, (q i.succ) ^ 2) + m ^ 2) = q 0 := by
          simp only [mink, ← sq] at hq
          rw [show (∑ i : Fin d, (q i.succ) ^ 2) + m ^ 2 = q 0 ^ 2 by linarith, Real.sqrt_sq h0.le]
        show shellParam d m (fun i => q i.succ) = q
        unfold shellParam
        rw [this]
        exact Fin.cons_self_tail q
      · funext i
        rw [← hp]; simp [shellParam]
  · intro d m p hm s g
    have hs : 0 < s := by
      have : 0 ≤ ∑ i : Fin d, (p i) ^ 2 := by positivity
      simp only [s]; positivity
    have hg : g ⬝ᵥ g = (∑ i : Fin d, (p i) ^ 2) / s := by
      simp only [dotProduct, g, Finset.sum_div]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [div_mul_div_comm, Real.mul_self_sqrt hs.le, sq]
    have hM : Matrix.of (fun i j => g i * g j)
        = Matrix.replicateCol Unit g * Matrix.replicateRow Unit g := by
      ext i j; simp [Matrix.mul_apply]
    have hN : -(Matrix.replicateCol Unit g * Matrix.replicateRow Unit g)
        = Matrix.replicateCol Unit (-g) * Matrix.replicateRow Unit g := by
      ext i j; simp [Matrix.mul_apply]
    have e : s = (∑ i : Fin d, (p i) ^ 2) + m ^ 2 := rfl
    refine ⟨?_, ?_, fun hp => ?_⟩
    · rw [hM, sub_eq_add_neg, hN, Matrix.det_one_add_replicateCol_mul_replicateRow,
        dotProduct_neg, hg]
      field_simp
      rw [e]; ring
    · rw [hM, Matrix.det_one_add_replicateCol_mul_replicateRow, hg]
      field_simp
      rw [e]; ring
    · have hp' : 0 < ∑ i : Fin d, (p i) ^ 2 := by
        obtain ⟨i, hi⟩ := Function.ne_iff.1 hp
        exact Finset.sum_pos' (fun _ _ => sq_nonneg _)
          ⟨i, Finset.mem_univ _, by simp at hi; positivity⟩
      have : m / Real.sqrt s = Real.sqrt (m^2 / s) := by
        rw [Real.sqrt_div (sq_nonneg _), Real.sqrt_sq hm.le]
      rw [this]
      apply Real.sqrt_lt_sqrt (by positivity)
      gcongr
      linarith
  · intro η m hm
    exact ⟨bm η, fun F _ => inv3 m η hm F⟩
  · intro f p η
    constructor
    · unfold lorFT11
      rw [← integral_conj]
      congr 1; funext x
      rw [map_mul, Complex.conj_conj, ← Complex.exp_conj]
      congr 2
      simp [map_ofNat]
    · unfold lorFT11
      conv_rhs => rw [← (bmp η).integral_comp (bh η).measurableEmbedding]
      simp only [bm]
  · intro m F hm
    have : shellInner11 m F F = ((∫ ξ : ℝ, m / Real.sqrt (ξ ^ 2 + m ^ 2) *
        Complex.normSq (F (shellParam 1 m (fun _ => ξ))) : ℝ) : ℂ) := by
      unfold shellInner11
      rw [← integral_complex_ofReal]
      congr 1; funext ξ
      rw [mul_assoc, Complex.mul_conj, ← Complex.ofReal_mul]
    rw [this]
    refine ⟨Complex.ofReal_im _, ?_⟩
    rw [Complex.ofReal_re]
    exact integral_nonneg fun ξ => mul_nonneg (by positivity) (Complex.normSq_nonneg _)
  · intro m p x hp e
    have key : ∀ (a b t : ℂ), deriv (fun s : ℝ => Complex.exp (a * s + b)) = fun s : ℝ => a * Complex.exp (a * s + b) := by
      intro a b _
      funext s
      have := (((hasDerivAt_id (s:ℂ)).const_mul a).add_const b).cexp.comp_ofReal
      simpa [mul_comm] using this.deriv
    have d2 : ∀ (a b : ℂ) (t : ℝ), deriv (fun t => deriv (fun s : ℝ => Complex.exp (a * s + b)) t) t
        = a * (a * Complex.exp (a * t + b)) := by
      intro a b t
      rw [key a b 0, deriv_const_mul_field, key a b 0]
    have h1 : ∀ s : ℝ, e ![s, x 1] = Complex.exp ((2 * Real.pi * Complex.I * p 0) * s
        + -(2 * Real.pi * Complex.I * (p 1 * x 1))) := by
      intro s; simp only [e, mk2]; congr 1; simp; ring
    have h2 : ∀ s : ℝ, e ![x 0, s] = Complex.exp ((-(2 * Real.pi * Complex.I * p 1)) * s
        + 2 * Real.pi * Complex.I * (p 0 * x 0)) := by
      intro s; simp only [e, mk2]; congr 1; simp; ring
    have hx : x = ![x 0, x 1] := by
      ext i; fin_cases i <;> rfl
    have h3 := h1 (x 0)
    have h4 := h2 (x 1)
    rw [← hx] at h3 h4
    simp only [h1, h2, d2]
    rw [← h3, ← h4]
    rw [mk2] at hp
    have hp' : (p 0 : ℂ)^2 = (p 1 : ℂ)^2 + (m:ℂ)^2 := by
      have : p 0 ^ 2 = p 1 ^ 2 + m^2 := by nlinarith
      exact_mod_cast this
    push_cast
    linear_combination (-(4 * (Real.pi:ℂ)^2 * Complex.I^2 * e x)) * hp'
      - (4 * (Real.pi:ℂ)^2 * (m:ℂ)^2 * e x) * Complex.I_sq
