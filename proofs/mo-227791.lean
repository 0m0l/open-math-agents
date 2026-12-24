import OMAStatements.S_mo_227791
import Mathlib
-- Credit: @pankajarm
open scoped Matrix.Norms.L2Operator

namespace OMA.S_mo_227791x
open OMA.S_mo_227791

open Matrix

lemma exK {n : ℕ} (hn : 3 ≤ n) (C B : Matrix (Fin n) (Fin n) ℂ) (hC : star C = -C) :
    ∃ K : Matrix (Fin n) (Fin n) ℂ, star K = -K ∧ trace K = 0 ∧ K * C = C * K ∧
      (trace (K * B)).re = 0 ∧ (trace (K * K)).re ≠ 0 := by
  have hH : (Complex.I • C).IsHermitian := by
    unfold Matrix.IsHermitian
    rw [Matrix.conjTranspose_smul]
    change star Complex.I • star C = _
    rw [hC, Complex.star_def, Complex.conj_I, smul_neg, neg_smul, neg_neg]
  set W : Matrix (Fin n) (Fin n) ℂ := (hH.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℂ) with hWdef
  have hW1 : star W * W = 1 := Unitary.star_mul_self_of_mem hH.eigenvectorUnitary.2
  have hW2 : W * star W = 1 := Unitary.mul_star_self_of_mem hH.eigenvectorUnitary.2
  set Dg : Matrix (Fin n) (Fin n) ℂ := diagonal (RCLike.ofReal ∘ hH.eigenvalues) with hDg
  have hspec : Complex.I • C = W * Dg * star W := by
    have := hH.spectral_theorem
    rw [this]; rfl
  set f : Fin n → ℝ := fun i => (Complex.I * (star W * B * W) i i).re with hf
  let φ : (Fin n → ℝ) →ₗ[ℝ] ℝ × ℝ :=
    { toFun := fun a => (∑ i, a i, ∑ i, a i * f i)
      map_add' := by intro a b; simp [Finset.sum_add_distrib, add_mul]
      map_smul' := by intro r a; simp [Finset.mul_sum, mul_assoc] }
  have hker : LinearMap.ker φ ≠ ⊥ := LinearMap.ker_ne_bot_of_finrank_lt (by simp; omega)
  obtain ⟨a, ha, ha0⟩ := (Submodule.ne_bot_iff _).1 hker
  have hsum : ∑ i, a i = 0 := congrArg Prod.fst ha
  have hsumf : ∑ i, a i * f i = 0 := congrArg Prod.snd ha
  set Dk : Matrix (Fin n) (Fin n) ℂ := diagonal (fun i => Complex.I * (a i : ℂ)) with hDk
  refine ⟨W * Dk * star W, ?_, ?_, ?_, ?_, ?_⟩
  · have hsD : star Dk = -Dk := by
      rw [hDk, Matrix.star_eq_conjTranspose, Matrix.diagonal_conjTranspose]
      ext i j
      simp [Matrix.diagonal_apply]
      split_ifs <;> simp
    rw [star_mul, star_mul, star_star, hsD]; simp [mul_assoc]
  · rw [Matrix.trace_mul_cycle, hW1, one_mul, hDk, Matrix.trace_diagonal]
    rw [← Finset.mul_sum, ← Complex.ofReal_sum, hsum]; simp
  · have hC' : C = (-Complex.I) • (W * Dg * star W) := by
      rw [← hspec, smul_smul]; simp
    rw [hC']
    simp only [Matrix.mul_smul, Matrix.smul_mul]
    congr 1
    have : Dk * Dg = Dg * Dk := by
      rw [hDk, hDg, Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal]
      congr 1; ext i; ring
    calc W * Dk * star W * (W * Dg * star W) = W * (Dk * (star W * W) * Dg) * star W := by
          simp only [mul_assoc]
      _ = W * (Dg * (star W * W) * Dk) * star W := by rw [hW1, mul_one, mul_one, this]
      _ = _ := by simp only [mul_assoc]
  · have : trace (W * Dk * star W * B) = trace (Dk * (star W * B * W)) := by
      rw [show W * Dk * star W * B = W * (Dk * (star W * B)) by simp only [mul_assoc]]
      rw [Matrix.trace_mul_comm]; simp only [mul_assoc]
    rw [this, Matrix.trace]
    simp only [Matrix.diag, hDk, Matrix.diagonal_mul, Complex.re_sum]
    rw [← hsumf]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [hf]
    rw [show Complex.I * (a i : ℂ) * (star W * B * W) i i = (a i : ℂ) * (Complex.I * (star W * B * W) i i) by ring]
    rw [Complex.re_ofReal_mul]
  · have : trace (W * Dk * star W * (W * Dk * star W)) = trace (Dk * Dk) := by
      rw [show W * Dk * star W * (W * Dk * star W) = W * (Dk * (star W * W) * Dk * star W) by simp only [mul_assoc]]
      rw [Matrix.trace_mul_comm, hW1, mul_one]
      rw [show Dk * Dk * star W * W = Dk * Dk * (star W * W) by simp only [mul_assoc], hW1, mul_one]
    rw [this, hDk, Matrix.diagonal_mul_diagonal, Matrix.trace_diagonal, Complex.re_sum]
    have hpos : 0 < ∑ i, a i ^ 2 := by
      obtain ⟨i, hi⟩ : ∃ i, a i ≠ 0 := by
        by_contra h; push Not at h; exact ha0 (funext h)
      exact lt_of_lt_of_le (by positivity) (Finset.single_le_sum (f := fun i => a i ^ 2)
        (fun j _ => sq_nonneg (a j)) (Finset.mem_univ i))
    have : ∀ i, (Complex.I * (a i : ℂ) * (Complex.I * (a i : ℂ))).re = -(a i ^ 2) := by
      intro i
      rw [show Complex.I * (a i : ℂ) * (Complex.I * (a i : ℂ)) = -((a i ^ 2 : ℝ) : ℂ) by
        push_cast; ring_nf; rw [Complex.I_sq]; ring]
      rw [Complex.neg_re, Complex.ofReal_re]
    simp only [this, Finset.sum_neg_distrib]
    linarith


lemma unitFacts {n : ℕ} (hn : 0 < n) {G : M n} (h : G ∈ Matrix.specialUnitaryGroup (Fin n) ℂ) :
    star G * G = 1 ∧ G * star G = 1 ∧ ‖G‖ ≤ 1 ∧ ‖star G‖ ≤ 1 := by
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  have h1 : G ∈ unitary (M n) := (Matrix.mem_specialUnitaryGroup_iff.1 h).1
  have hn1 : ‖G‖ = 1 := CStarRing.norm_of_mem_unitary h1
  refine ⟨Unitary.star_mul_self_of_mem h1, Unitary.mul_star_self_of_mem h1, hn1.le, ?_⟩
  rw [norm_star, hn1]

lemma mvt {n : ℕ} {f f' : ℝ → M n} {T K : ℝ}
    (hf : ∀ t ∈ Set.Icc 0 T, HasDerivWithinAt f (f' t) (Set.Icc 0 T) t)
    (hb : ∀ t ∈ Set.Icc 0 T, ‖f' t‖ ≤ K) : ∀ t ∈ Set.Icc 0 T, ‖f t - f 0‖ ≤ K * t := by
  intro t ht
  have := norm_image_sub_le_of_norm_deriv_le_segment' hf
    (fun x hx => hb x (Set.Ico_subset_Icc_self hx)) t ht
  simpa using this

lemma keyLemma {n : ℕ} (hn : 3 ≤ n) {T : ℝ} (hT : 0 < T) (A B : M n)
    (hA : star A = -A) (hB : star B = -B)
    (U : Controls T → ℝ → M n) (h0 : ∀ w, U w 0 = 1)
    (hSU : ∀ w t, t ∈ Set.Icc 0 T → U w t ∈ Matrix.specialUnitaryGroup (Fin n) ℂ)
    (hD : ∀ w t (ht : t ∈ Set.Icc 0 T),
          HasDerivWithinAt (U w) ((A + w ⟨t, ht⟩ • B) * U w t) (Set.Icc 0 T) t)
    (c : ℝ) :
    DifferentiableAt ℝ (fun w => U w T) (ContinuousMap.const _ c) ∧
      Singular (fun w => U w T) (ContinuousMap.const _ c) := by
  have hn0 : 0 < n := by omega
  set I : Set ℝ := Set.Icc 0 T with hI
  set cc : Controls T := ContinuousMap.const _ c with hcc
  set u : ℝ → M n := U cc with hu_def
  set C : M n := A + c • B with hCdef
  have hC : star C = -C := by
    rw [hCdef, star_add, star_smul, hA, hB, star_trivial, smul_neg, neg_add]
  have hu : ∀ t (ht : t ∈ I), HasDerivWithinAt u (C * u t) I t := by
    intro t ht; have := hD cc t ht; simpa [hcc] using this
  have huU : ∀ t ∈ I, star (u t) * u t = 1 ∧ u t * star (u t) = 1 ∧ ‖u t‖ ≤ 1 ∧ ‖star (u t)‖ ≤ 1 :=
    fun t ht => unitFacts hn0 (hSU cc t ht)
  have hucont : ContinuousOn u I := fun t ht => (hu t ht).continuousWithinAt
  set G : I → M n := fun p => star (u p) * B * u p with hG_def
  have hGc : Continuous G := by
    have : Continuous (fun p : I => u p) := continuousOn_iff_continuous_domRestrict.1 hucont
    exact ((continuous_star.comp this).mul continuous_const).mul this
  have hGb : ∀ p, ‖G p‖ ≤ ‖B‖ := by
    intro p
    obtain ⟨-, -, h1, h2⟩ := huU p p.2
    calc ‖G p‖ ≤ ‖star (u p)‖ * ‖B‖ * ‖u p‖ := by
          simp only [hG_def]; exact (norm_mul_le _ _).trans
            (mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _))
      _ ≤ 1 * ‖B‖ * 1 := by gcongr
      _ = ‖B‖ := by ring
  set pr : ℝ → I := Set.projIcc 0 T hT.le with hpr
  set F : Controls T → ℝ → M n := fun v s => v (pr s) • G (pr s) with hF_def
  have hFc : ∀ v, Continuous (F v) := fun v =>
    (v.continuous.comp continuous_projIcc).smul (hGc.comp continuous_projIcc)
  have hFb : ∀ v s, ‖F v s‖ ≤ ‖v‖ * ‖B‖ := by
    intro v s
    simp only [hF_def]
    rw [norm_smul]
    exact mul_le_mul (v.norm_coe_le_norm _) (hGb _) (norm_nonneg _) (norm_nonneg _)
  let L0 : Controls T →ₗ[ℝ] M n :=
    { toFun := fun v => u T * ∫ s in (0)..T, F v s
      map_add' := by
        intro v1 v2
        rw [← mul_add, ← intervalIntegral.integral_add ((hFc v1).intervalIntegrable _ _)
          ((hFc v2).intervalIntegrable _ _)]
        congr 2; funext s; simp [hF_def, add_smul]
      map_smul' := by
        intro r v
        rw [RingHom.id_apply, ← mul_smul_comm, ← intervalIntegral.integral_smul]
        congr 2; funext s; simp [hF_def, smul_smul] }
  let L : Controls T →L[ℝ] M n := L0.mkContinuous (‖B‖ * T) (by
    intro v
    change ‖u T * ∫ s in (0)..T, F v s‖ ≤ _
    obtain ⟨-, -, h1, -⟩ := huU T ⟨hT.le, le_rfl⟩
    calc ‖u T * ∫ s in (0)..T, F v s‖ ≤ ‖u T‖ * ‖∫ s in (0)..T, F v s‖ := norm_mul_le _ _
      _ ≤ 1 * ((‖v‖ * ‖B‖) * |T - 0|) := by
          gcongr
          exact intervalIntegral.norm_integral_le_of_norm_le_const (fun s _ => hFb v s)
      _ = ‖B‖ * T * ‖v‖ := by rw [sub_zero, abs_of_pos hT]; ring)
  have hLapp : ∀ v, L v = u T * ∫ s in (0)..T, F v s := fun v => rfl
  have hest : ∀ w : Controls T, ‖U w T - U cc T - L (w - cc)‖ ≤ (‖B‖ * T) ^ 2 * ‖w - cc‖ ^ 2 := by
    intro w
    set v := w - cc with hv
    have hvt : ∀ t, w (pr t) - c = v (pr t) := by
      intro t; simp [hv, hcc]
    have hvb : ∀ t, |w (pr t) - c| ≤ ‖v‖ := by
      intro t; rw [hvt t]; exact v.norm_coe_le_norm _
    have hprt : ∀ t (ht : t ∈ I), pr t = ⟨t, ht⟩ := fun t ht => Set.projIcc_of_mem hT.le ht
    set D : ℝ → M n := fun t => star (u t) * U w t with hD_def
    have hDd : ∀ t (ht : t ∈ I), HasDerivWithinAt D
        ((w (pr t) - c) • (star (u t) * B * U w t)) I t := by
      intro t ht
      have h1 := (hu t ht).star
      have h2 := hD w t ht
      refine (h1.fun_mul h2).congr_deriv ?_
      rw [star_mul, hC, hprt t ht]
      rw [show A + w ⟨t, ht⟩ • B = C + (w ⟨t, ht⟩ - c) • B by rw [hCdef, sub_smul]; abel]
      simp only [neg_mul, mul_neg, add_mul, mul_add, smul_mul_assoc, mul_smul_comm, mul_assoc]
      abel
    have hD0 : D 0 = 1 := by simp [hD_def, hu_def, h0]
    have hDb : ∀ t ∈ I, ‖D t - 1‖ ≤ ‖v‖ * ‖B‖ * t := by
      intro t ht
      have := mvt (f := D) (K := ‖v‖ * ‖B‖) (fun t ht => hDd t ht) (by
        intro t ht
        obtain ⟨-, -, -, h2⟩ := huU t ht
        obtain ⟨-, -, h3, -⟩ := unitFacts hn0 (hSU w t ht)
        rw [norm_smul]
        refine mul_le_mul (hvb t) ?_ (norm_nonneg _) (norm_nonneg _)
        calc ‖star (u t) * B * U w t‖ ≤ ‖star (u t)‖ * ‖B‖ * ‖U w t‖ :=
              (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _))
          _ ≤ 1 * ‖B‖ * 1 := by gcongr
          _ = ‖B‖ := by ring) t ht
      rwa [hD0] at this
    have hdiff : ∀ t ∈ I, ‖U w t - u t‖ ≤ ‖v‖ * ‖B‖ * T := by
      intro t ht
      obtain ⟨-, h1, h2, -⟩ := huU t ht
      have : U w t - u t = u t * (D t - 1) := by
        rw [mul_sub, mul_one, hD_def]; simp only; rw [← mul_assoc, h1, one_mul]
      rw [this]
      calc ‖u t * (D t - 1)‖ ≤ ‖u t‖ * ‖D t - 1‖ := norm_mul_le _ _
        _ ≤ 1 * (‖v‖ * ‖B‖ * t) := by gcongr; exact hDb t ht
        _ ≤ ‖v‖ * ‖B‖ * T := by rw [one_mul]; gcongr; exact ht.2
    set Φ : ℝ → M n := fun t => ∫ s in (0)..t, F v s with hΦ
    set E : ℝ → M n := fun t => D t - 1 - Φ t with hE
    have hFv : ∀ t (ht : t ∈ I), F v t = (w (pr t) - c) • (star (u t) * B * u t) := by
      intro t ht
      show v (pr t) • G (pr t) = _
      rw [← hvt t, hprt t ht]
    have hEd : ∀ t (ht : t ∈ I), HasDerivWithinAt E
        ((w (pr t) - c) • (star (u t) * B * (U w t - u t))) I t := by
      intro t ht
      have h1 := ((hFc v).integral_hasStrictDerivAt 0 t).hasDerivAt.hasDerivWithinAt (s := I)
      refine (((hDd t ht).sub_const 1).sub h1).congr_deriv ?_
      rw [hFv t ht, ← smul_sub, mul_sub]
    have hE0 : E 0 = 0 := by simp [hE, hD0, hΦ]
    have hEb := mvt (f := E) (K := ‖v‖ * (‖B‖ * (‖v‖ * ‖B‖ * T))) (fun t ht => hEd t ht) (by
        intro t ht
        obtain ⟨-, -, -, h2⟩ := huU t ht
        rw [norm_smul]
        refine mul_le_mul (hvb t) ?_ (norm_nonneg _) (norm_nonneg _)
        calc ‖star (u t) * B * (U w t - u t)‖ ≤ ‖star (u t)‖ * ‖B‖ * ‖U w t - u t‖ :=
              (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _))
          _ ≤ 1 * ‖B‖ * (‖v‖ * ‖B‖ * T) := by gcongr; exact hdiff t ht
          _ = ‖B‖ * (‖v‖ * ‖B‖ * T) := by ring) T ⟨hT.le, le_rfl⟩
    rw [hE0, sub_zero] at hEb
    obtain ⟨-, h1, h2, -⟩ := huU T ⟨hT.le, le_rfl⟩
    have : U w T - U cc T - L v = u T * E T := by
      rw [hLapp, hE]; simp only [hD_def, hΦ]
      rw [mul_sub, mul_sub, mul_one, ← mul_assoc, h1, one_mul]
    rw [this]
    calc ‖u T * E T‖ ≤ ‖u T‖ * ‖E T‖ := norm_mul_le _ _
      _ ≤ 1 * (‖v‖ * (‖B‖ * (‖v‖ * ‖B‖ * T)) * T) := by gcongr
      _ = (‖B‖ * T) ^ 2 * ‖v‖ ^ 2 := by ring
  have hFD : HasFDerivAt (fun w => U w T) L cc := by
    refine HasFDerivAt.of_isLittleO ?_
    refine Asymptotics.IsBigO.trans_isLittleO ?_ (Asymptotics.isLittleO_pow_sub_sub cc one_lt_two)
    refine Asymptotics.IsBigO.of_bound ((‖B‖ * T) ^ 2) (Filter.Eventually.of_forall fun w => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    exact hest w
  refine ⟨hFD.differentiableAt, ?_⟩
  obtain ⟨K, hKs, hKt, hKC, hKB, hKK⟩ := exK hn C B hC
  refine ⟨K, ⟨hKs, hKt⟩, fun v hv => ?_⟩
  rw [hFD.fderiv, hLapp] at hv
  obtain ⟨hT1, -, -, -⟩ := huU T ⟨hT.le, le_rfl⟩
  have hint : ∫ s in (0)..T, F v s = K := by
    have := congrArg (fun X => star (u T) * X) hv
    simp only [← mul_assoc] at this
    rwa [hT1, one_mul, one_mul] at this
  have hP : ∀ t ∈ I, star (u t) * K * u t = K := by
    have hPd : ∀ t ∈ I, HasDerivWithinAt (fun t => star (u t) * K * u t) (0 : M n) I t := by
      intro t ht
      have h1 := (((hu t ht).star).fun_mul (hasDerivWithinAt_const t I K)).fun_mul (hu t ht)
      refine h1.congr_deriv ?_
      rw [star_mul, hC]
      simp only [mul_zero, add_zero, neg_mul, mul_neg, mul_assoc]
      rw [← mul_assoc K C, hKC, mul_assoc C]; abel
    intro t ht
    have := mvt (f := fun t => star (u t) * K * u t) (K := 0) (fun t ht => hPd t ht)
      (fun t _ => by simp) t ht
    simp only [zero_mul, norm_le_zero_iff, sub_eq_zero] at this
    rw [this, hu_def, h0]; simp
  have hcomm : ∀ t ∈ I, (Matrix.trace (K * (star (u t) * B * u t))).re = 0 := by
    intro t ht
    obtain ⟨h1, h2, -, -⟩ := huU t ht
    have hK' : u t * K * star (u t) = K := by
      calc u t * K * star (u t) = u t * (star (u t) * K * u t) * star (u t) := by rw [hP t ht]
        _ = (u t * star (u t)) * K * (u t * star (u t)) := by simp only [mul_assoc]
        _ = K := by rw [h2, one_mul, mul_one]
    rw [show K * (star (u t) * B * u t) = (K * star (u t) * B) * u t by simp only [mul_assoc],
      Matrix.trace_mul_comm, show u t * (K * star (u t) * B) = (u t * K * star (u t)) * B by
        simp only [mul_assoc], hK']
    exact hKB
  let ℓ : M n →ₗ[ℝ] ℝ :=
    { toFun := fun Y => (Matrix.trace (K * Y)).re
      map_add' := by intro X Y; simp [mul_add, Matrix.trace_add]
      map_smul' := by intro r Y; simp [Matrix.trace_smul] }
  let ℓc : M n →L[ℝ] ℝ := LinearMap.toContinuousLinearMap ℓ
  have h1 : ℓc (∫ s in (0)..T, F v s) = ∫ s in (0)..T, ℓc (F v s) :=
    (ℓc.intervalIntegral_comp_comm ((hFc v).intervalIntegrable 0 T)).symm
  have h2 : ∀ s, ℓc (F v s) = 0 := by
    intro s
    change ℓ (v (pr s) • G (pr s)) = 0
    rw [map_smul, smul_eq_mul]
    change v (pr s) * (Matrix.trace (K * (star (u (pr s)) * B * u (pr s)))).re = 0
    rw [hcomm _ (pr s).2, mul_zero]
  simp only [h2, intervalIntegral.integral_zero, hint] at h1
  exact hKK h1

end OMA.S_mo_227791x

theorem OMA.solution : type_of% @OMA.S_mo_227791.main := by
  intro n hn T hT A B hA hB _ U h0 hSU hD _ c
  obtain ⟨h1, h2⟩ := OMA.S_mo_227791x.keyLemma hn hT A B hA.1 hB.1 U h0 hSU hD c
  refine ⟨h1, h2, fun ε hε => ⟨ContinuousMap.const _ (c + ε / 2), ?_, ?_,
    (OMA.S_mo_227791x.keyLemma hn hT A B hA.1 hB.1 U h0 hSU hD (c + ε / 2)).2⟩⟩
  · refine dist_pos.2 fun h => ?_
    have := congrArg (fun f : C(Set.Icc (0 : ℝ) T, ℝ) => f ⟨0, le_rfl, hT.le⟩) h
    simp at this
    linarith
  · refine lt_of_le_of_lt ((ContinuousMap.dist_le (by positivity)).2 fun x => ?_) (by linarith : ε / 2 < ε)
    simp [abs_of_pos hε]
