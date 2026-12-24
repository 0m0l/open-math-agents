import OMAStatements.S_march_young_kinetic_energy_upper_bound
import Mathlib
open MeasureTheory OMA.S_march_young_kinetic_energy_upper_bound

namespace OMA_Helpers
open scoped ContDiff RealInnerProductSpace
noncomputable section
abbrev v : E3 := EuclideanSpace.single 0 1

open scoped Convolution

lemma sqint {F : Type} [NormedAddCommGroup F] {f : E3 → F} (hf : MemLp f 2) :
    Integrable (fun x => ‖f x‖ ^ 2) :=
  MemLp.integrable_norm_pow (p := 2) (by simpa using hf) (by decide)

lemma test_bound {f : E3 → ℂ} {g : Fin 3 → E3 → ℂ}
    (hf : MemLp f 2) (hg : MemLp (g 0) 2) (hw : IsWeakGrad f g)
    {ψ : E3 → ℝ} (hc : HasCompactSupport ψ) (hd : ContDiff ℝ 1 ψ) :
    ‖∫ x, (f (v - x) - f (0 - x)) * (ψ x : ℂ)‖ ≤
      ((∫ x, ‖g 0 x‖ ^ 2) + ∫ x, ‖ψ x‖ ^ 2) / 2 := by
  let L : ℂ →L[ℝ] ℝ →L[ℝ] ℂ := (ContinuousLinearMap.lsmul ℝ ℝ).flip
  have hL (a : ℂ) (b : ℝ) : L a b = a * b := by
    change b • a = _
    rw [Complex.real_smul, mul_comm]
  have hloc := hf.locallyIntegrable (by norm_num)
  let F := (f ⋆[L, volume] ψ)
  have D (t : ℝ) : HasDerivAt (fun s : ℝ => F (s • v))
      (∫ x, g 0 x * (ψ (t • v - x) : ℂ)) t := by
    let z := t • v
    have H := (hc.hasFDerivAt_convolution_right L hloc hd z).comp_hasDerivAt t
      (show HasDerivAt (fun s : ℝ => s • v) v t by simpa using (hasDerivAt_id' t).smul_const v)
    convert H using 1 <;> try rfl
    change _ = (∫ x, L.precompR E3 (f x) (fderiv ℝ ψ (z - x))) v
    rw [ContinuousLinearMap.integral_apply
      ((hc.fderiv ℝ).convolutionExists_right (L.precompR E3) hloc
        (hd.continuous_fderiv (by simp)) z)]
    have w := hw (fun x => ψ (z - x)) (hd.comp (contDiff_const.sub contDiff_id))
      (hc.comp_homeomorph (Homeomorph.subLeft z)) 0
    have hder (x : E3) : fderiv ℝ (fun y => ψ (z - y)) x v = -fderiv ℝ ψ (z - x) v := by
      have hh := (hd.differentiable (by simp) (z - x)).hasFDerivAt.comp x
        ((hasFDerivAt_const z x (𝕜 := ℝ)).sub (hasFDerivAt_id x))
      rw [show fderiv ℝ (fun y => ψ (z - y)) x = _ from hh.fderiv]
      simp
    simp only [← show v = EuclideanSpace.single (0 : Fin 3) (1 : ℝ) from rfl, hder,
      Complex.ofReal_neg, mul_neg, integral_neg, neg_inj] at w
    rw [← w]
    exact integral_congr_ae (Filter.Eventually.of_forall fun x => (hL _ _).symm)
  have hp := hd.continuous.memLp_of_hasCompactSupport (μ := volume) (p := 2) hc
  have B (t : ℝ) : ‖∫ x, g 0 x * (ψ (t • v - x) : ℂ)‖ ≤
      ((∫ x, ‖g 0 x‖ ^ 2) + ∫ x, ‖ψ x‖ ^ 2) / 2 := by
    let z := t • v
    have hi := sqint (hp.comp_measurePreserving (volume.measurePreserving_sub_left z))
    simp only [Function.comp_apply] at hi
    rw [← integral_sub_left_eq_self (fun x => ‖ψ x‖ ^ 2) volume z,
        ← integral_add (sqint hg) hi, ← integral_div]
    refine (norm_integral_le_integral_norm _).trans ?_
    refine integral_mono ?_ (((sqint hg).add hi).div_const 2) ?_
    swap
    · intro x
      simp only [norm_mul, Complex.norm_real]
      nlinarith [sq_nonneg (‖g 0 x‖ - ‖ψ (z - x)‖)]
    · exact (hg.integrable_mul (MemLp.ofReal (K := ℂ)
        (hp.comp_measurePreserving (volume.measurePreserving_sub_left z)))).norm
  have hm := norm_image_sub_le_of_norm_deriv_le_segment'
    (a := 0) (b := 1) (fun t _ => (D t).hasDerivWithinAt) (fun t _ => B t) 1 (by simp)
  simp only [one_smul, zero_smul, sub_zero, mul_one] at hm
  have eq (z : E3) : F z = ∫ x, f (z - x) * (ψ x : ℂ) := by
    rw [← integral_sub_left_eq_self (fun x => f (z - x) * (ψ x : ℂ)) volume z]
    simp only [F, convolution, hL, sub_sub_cancel]
  have hi (z : E3) : Integrable (fun x => f (z - x) * (ψ x : ℂ)) :=
    (hf.comp_measurePreserving (volume.measurePreserving_sub_left z)).integrable_mul
      (MemLp.ofReal (K := ℂ) hp)
  simp only [sub_mul, integral_sub (hi v) (hi 0)]
  rwa [eq, eq] at hm

def diff (f : E3 → ℂ) (x : E3) := f (v - x) - f (0 - x)

lemma diff_mem {f : E3 → ℂ} (hf : MemLp f 2) : MemLp (diff f) 2 :=
  (hf.comp_measurePreserving (volume.measurePreserving_sub_left v)).sub
    (hf.comp_measurePreserving (volume.measurePreserving_sub_left 0))

lemma part_bound {f : E3 → ℂ} {g : Fin 3 → E3 → ℂ}
    (hf : MemLp f 2) (hg : MemLp (g 0) 2) (hw : IsWeakGrad f g)
    (P : ℂ →L[ℝ] ℝ) (hp : ∀ z, |P z| ≤ ‖z‖) :
    (∫ x, ‖P (diff f x)‖ ^ 2) ≤ ∫ x, ‖g 0 x‖ ^ 2 := by
  let u := (P.comp_memLp' (diff_mem hf)).toLp _
  let C := ∫ x, ‖g 0 x‖ ^ 2
  have B : ∀ w : Lp ℝ 2 (volume : Measure E3), ⟪u, w⟫ ≤ (C + ⟪w, w⟫) / 2 := by
    intro w
    have d := Lp.dense_hasCompactSupport_contDiff (F := ℝ) (μ := (volume : Measure E3))
      (p := 2) (by norm_num)
    refine closure_minimal ?_ (isClosed_le (continuous_const.inner continuous_id)
      ((continuous_const.add (continuous_id.inner continuous_id)).div_const (2 : ℝ))) (d w)
    rintro y ⟨ψ, hy, hc, hd⟩
    change ⟪u, y⟫ ≤ (C + ⟪y, y⟫) / 2
    have hd' := hd.of_le (show (1 : WithTop ℕ∞) ≤ ∞ by simp)
    have A : ⟪u, y⟫ = P (∫ x, diff f x * (ψ x : ℂ)) := by
      have hI : Integrable (fun x => diff f x * (ψ x : ℂ)) :=
        (diff_mem hf).integrable_mul (MemLp.ofReal (K := ℂ)
          (hd.continuous.memLp_of_hasCompactSupport (p := 2) hc))
      rw [L2.inner_def, ← P.integral_comp_comm hI]
      apply integral_congr_ae
      filter_upwards [(P.comp_memLp' (diff_mem hf)).coeFn_toLp, hy] with x hx hxy
      change u x = P (diff f x) at hx
      rw [hx, hxy, mul_comm, ← Complex.real_smul, map_smul]
      simp
    have R : ⟪y, y⟫ = ∫ x, ‖ψ x‖ ^ 2 := by
      rw [L2.inner_def]
      apply integral_congr_ae
      filter_upwards [hy] with x hx
      rw [hx, real_inner_self_eq_norm_sq]
    rw [A, R]
    exact (le_abs_self _).trans ((hp _).trans (test_bound hf hg hw hc hd'))
  have A : ⟪u, u⟫ = ∫ x, ‖P (diff f x)‖ ^ 2 := by
    rw [L2.inner_def]
    apply integral_congr_ae
    filter_upwards [(P.comp_memLp' (diff_mem hf)).coeFn_toLp] with x hx
    change u x = P (diff f x) at hx
    rw [hx, real_inner_self_eq_norm_sq]
  rw [← A]
  change _ ≤ C
  linarith [B u]

lemma diff_bound {f : E3 → ℂ} (h : H1 f) :
    (∫ x, ‖diff f x‖ ^ 2) ≤ 2 * dirichlet f := by
  obtain ⟨hf, g, hg, hw⟩ := h
  rw [← div_le_iff₀' (by norm_num : (0 : ℝ) < 2)]
  apply le_csInf
  · exact ⟨_, g, hg, hw, rfl⟩
  rintro e ⟨k, hk, hkw, rfl⟩
  refine le_trans ?_ (Finset.single_le_sum
    (f := fun a => ∫ x, ‖k a x‖ ^ 2) (fun i _ => integral_nonneg fun x => sq_nonneg _)
      (Finset.mem_univ (0 : Fin 3)))
  have eq : (∫ x, ‖diff f x‖ ^ 2) =
      (∫ x, ‖Complex.reCLM (diff f x)‖ ^ 2) + ∫ x, ‖Complex.imCLM (diff f x)‖ ^ 2 := by
    have hi (P : ℂ →L[ℝ] ℝ) : Integrable (fun x => ‖P (diff f x)‖ ^ 2) :=
      sqint (P.comp_memLp' (diff_mem hf))
    rw [← integral_add (hi _) (hi _)]
    simp [Complex.sq_norm, Complex.normSq_apply, ← sq]
  rw [eq]
  linarith [part_bound hf (hk 0) hkw Complex.reCLM Complex.abs_re_le_norm,
    part_bound hf (hk 0) hkw Complex.imCLM Complex.abs_im_le_norm]

lemma one_bound {f : E3 → ℂ} (h : H1 f) (s : Set E3) :
    (∫ x in s, ‖f (0 - x)‖ ^ 2) - 2 * (∫ x in s, ‖f (v - x)‖ ^ 2) ≤ 4 * dirichlet f := by
  have int (z : E3) : IntegrableOn (fun x => ‖f (z - x)‖ ^ 2) s :=
    (sqint (h.1.comp_measurePreserving (volume.measurePreserving_sub_left z))).integrableOn
  have hi := sqint (diff_mem h.1)
  calc
    _ ≤ 2 * (∫ x in s, ‖diff f x‖ ^ 2) := by
      rw [← integral_const_mul, ← integral_sub (int 0) ((int v).const_mul 2),
        ← integral_const_mul]
      refine integral_mono ((int 0).sub ((int v).const_mul _)) (hi.integrableOn.const_mul _) ?_
      intro x
      simp only [diff]
      have h' := norm_sub_norm_le (f (0 - x)) (f (v - x))
      rw [norm_sub_rev] at h'
      nlinarith [sq_nonneg (‖f (v - x)‖ - ‖f (v - x) - f (0 - x)‖),
        norm_nonneg (f (0 - x)), norm_nonneg (f (v - x)), norm_nonneg (f (v - x) - f (0 - x))]
    _ ≤ _ := by
      have hh := setIntegral_le_integral (s := s) hi
        (Filter.Eventually.of_forall fun x => sq_nonneg _)
      linarith [diff_bound h]

lemma mass_sum {ρ : E3 → ℝ} (hi : Integrable ρ) (s : Set E3) (hs : MeasurableSet s)
    (z : E3) (hz : ∀ x ∈ s, 0 < ρ (z - x)) {l : ℕ → ℝ} {φ : ℕ → E3 → ℂ}
    (hl : ∀ j, 0 ≤ l j ∧ l j ≤ 1) (hf : ∀ j, H1 (φ j))
    (hr : ∀ᵐ x, ρ x = ∑' j, l j * ‖φ j x‖ ^ 2) :
    HasSum (fun j => l j * ∫ x in s, ‖φ j (z - x)‖ ^ 2) (∫ x in s, ρ (z - x)) := by
  let F (j : ℕ) (x : E3) := l j * ‖φ j (z - x)‖ ^ 2
  have mp := (volume : Measure E3).measurePreserving_sub_left z
  have H : ∀ᵐ x ∂volume.restrict s, HasSum (fun j => F j x) (ρ (z - x)) := by
    filter_upwards [ae_restrict_mem hs, ae_restrict_of_ae (mp.quasiMeasurePreserving.ae hr)]
      with x hx he
    change ρ (z - x) = ∑' j, F j x at he
    rw [he]
    apply Summable.hasSum
    by_contra hn
    exact (hz x hx).ne' (he.trans (tsum_eq_zero_of_not_summable hn))
  simp_rw [← integral_const_mul]
  refine hasSum_integral_of_dominated_convergence F ?_ ?_ ?_ ?_ H
  · intro j
    exact (((sqint ((hf j).1.comp_measurePreserving mp)).const_mul (l j)).integrableOn).1
  · intro j
    exact Filter.Eventually.of_forall fun x => le_of_eq (Real.norm_of_nonneg
      (mul_nonneg (hl j).1 (sq_nonneg _)))
  · exact H.mono fun _ h => h.summable
  · exact (mp.integrable_comp_of_integrable hi).integrableOn.congr (H.mono fun x h => h.tsum_eq.symm)

lemma smooth_H1 {b : E3 → ℝ} (hd : ContDiff ℝ 1 b) (hc : HasCompactSupport b) :
    H1 (fun x => (b x : ℂ)) := by
  refine ⟨MemLp.ofReal (hd.continuous.memLp_of_hasCompactSupport hc),
    fun a x => ↑(fderiv ℝ b x (EuclideanSpace.single a 1)), ?_, ?_⟩
  · intro a
    exact MemLp.ofReal (((hd.continuous_fderiv (by simp)).clm_apply continuous_const
      ).memLp_of_hasCompactSupport (hc.fderiv_apply ℝ _))
  intro φ hφ hcφ a
  let w : E3 := EuclideanSpace.single a 1
  have H := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable (μ := volume)
    (f := b) (g := φ) (v := w)
    ((((hd.continuous_fderiv (by simp)).clm_apply continuous_const).mul hφ.continuous
      ).integrable_of_hasCompactSupport hcφ.mul_left)
    ((hd.continuous.mul ((hφ.continuous_fderiv (by simp)).clm_apply continuous_const)
      ).integrable_of_hasCompactSupport hc.mul_right)
    ((hd.continuous.mul hφ.continuous).integrable_of_hasCompactSupport hc.mul_right)
    (fun x _ => hd.differentiable (by simp) x)
    (fun x _ => hφ.differentiable (by simp) x)
  simp only [← Complex.ofReal_mul, integral_complex_ofReal, ← Complex.ofReal_neg]
  exact congrArg Complex.ofReal H

lemma nv : ‖v‖ = 1 := by simp [v]

lemma sq_pos {f : E3 → ℝ} (hd : Continuous f) (hc : HasCompactSupport f)
    (h : f 0 = 2) : 0 < ∫ x, f x ^ 2 := by
  refine Continuous.integral_pos_of_hasCompactSupport_nonneg_nonzero
    (f := fun x => f x ^ 2) (x := 0) (hd.pow 2) ?_ (fun x => sq_nonneg (f x)) ?_
  · simp only [sq]
    exact hc.mul_right (f' := f)
  · norm_num [h]

lemma shape : ∃ b : E3 → ℝ, ContDiff ℝ 1 b ∧ HasCompactSupport b ∧
    (∀ x, 0 ≤ b x) ∧ (∀ x, b x ≠ 0 → ‖x‖ < 2) ∧
    (∫ x, b x ^ 2) = 1 ∧ 0 < b v ∧ 2 * b v ^ 2 < b 0 ^ 2 := by
  let B : ContDiffBump (0 : E3) := ⟨1, 2, by norm_num, by norm_num⟩
  let f (x : E3) := B x * (1 + ‖x - v‖ ^ 2)
  have hd : ContDiff ℝ 1 f := B.contDiff.mul (contDiff_const.add
    ((contDiff_id.sub contDiff_const).norm_sq ℝ))
  have hc : HasCompactSupport f := B.hasCompactSupport.mul_right
  have hn (x : E3) : 0 ≤ f x := mul_nonneg (B.nonneg) (by positivity)
  have h0 : f 0 = 2 := by
    have H : B 0 = 1 := B.one_of_mem_closedBall (by simp [Metric.mem_closedBall, B])
    norm_num [f, nv, H]
  have hv : f v = 1 := by
    have H : B v = 1 := B.one_of_mem_closedBall (by simp [Metric.mem_closedBall, B])
    simp [f, H]
  let M := ∫ x, f x ^ 2
  have hm : 0 < M := sq_pos hd.continuous hc h0
  have hs := Real.sqrt_pos.2 hm
  refine ⟨fun x => f x / Real.sqrt M, hd.div_const _, hc.comp_left (g := fun a : ℝ => a / Real.sqrt M) (by simp),
    fun x => div_nonneg (hn _) hs.le, ?_, ?_, ?_, ?_⟩
  · intro x hx
    by_contra! h
    have hx' : B x = 0 := B.zero_of_le_dist (by simpa [B] using h)
    simp [f, hx'] at hx
  · simp only [div_pow, integral_div, Real.sq_sqrt hm.le]
    exact div_self hm.ne'
  · dsimp only
    rw [hv]
    positivity
  · dsimp only
    rw [hv, h0, div_pow, div_pow, ← mul_div_assoc]
    exact div_lt_div_of_pos_right (by norm_num) (by positivity)

lemma trial {b : E3 → ℝ} (hd : ContDiff ℝ 1 b) (hc : HasCompactSupport b)
    (hs : ∀ x, b x ≠ 0 → ‖x‖ < 2) (hm : (∫ x, b x ^ 2) = 1) :
    ∃ φ : ℕ → E3 → ℂ, (∀ j, H1 (φ j)) ∧
      (∀ i j, inner2 (φ i) (φ j) = if i = j then 1 else 0) ∧
      ∀ x, ‖φ 0 x‖ ^ 2 = b x ^ 2 := by
  let z (j : ℕ) := (4 * (j : ℝ)) • v
  refine ⟨fun j x => ↑(b (x - z j)), ?_, ?_, ?_⟩
  · intro j
    exact smooth_H1 (b := fun x => b (x - z j)) (hd.comp (contDiff_id.sub contDiff_const))
      (hc.comp_homeomorph (Homeomorph.subRight (z j)))
  · intro i j
    unfold inner2
    dsimp only
    split_ifs with hij
    · subst j
      simp only [Complex.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul,
        integral_complex_ofReal]
      simp only [← sq]
      rw [integral_sub_right_eq_self (fun x => b x ^ 2) (z i), hm, Complex.ofReal_one]
    have sep : 4 ≤ ‖z i - z j‖ := by
      rw [show z i - z j = (4 * i - 4 * (j : ℝ)) • v from (sub_smul _ _ _).symm,
        norm_smul, nv, mul_one, Real.norm_eq_abs]
      rcases lt_or_gt_of_ne hij with h|h
      · have : (i : ℝ) + 1 ≤ j := by exact_mod_cast h
        exact le_trans (by linarith) (neg_le_abs _)
      · have : (j : ℝ) + 1 ≤ i := by exact_mod_cast h
        exact le_trans (by linarith) (le_abs_self _)
    have hz (x : E3) : b (x - z i) = 0 ∨ b (x - z j) = 0 := by
      by_contra! h
      have hh := norm_sub_le (x - z j) (x - z i)
      rw [sub_sub_sub_cancel_left] at hh
      linarith [hs _ h.1, hs _ h.2]
    apply integral_eq_zero_of_ae
    filter_upwards with x
    rcases hz x with h|h <;> simp [h]
  · intro x
    simp [z, Complex.norm_real]

lemma lower {b : E3 → ℝ} (hd : ContDiff ℝ 1 b) (hc : HasCompactSupport b)
    (hs : ∀ x, b x ≠ 0 → ‖x‖ < 2) (hm : (∫ x, b x ^ 2) = 1)
    (hv : 0 < b v) (h0 : 2 * b v ^ 2 < b 0 ^ 2) :
    ∃ C : ℝ, 0 < C ∧ ∀ t : ℝ, 0 < t → t ≤ 1 →
      t * C ≤ 4 * kineticMin (fun x => t * b x ^ 2) := by
  let A (z x : E3) := b (z - x) ^ 2
  have ha (z : E3) : Continuous (A z) :=
    (hd.continuous.comp (continuous_const.sub continuous_id)).pow 2
  have hi : Integrable (fun x => b x ^ 2) := by
    simp only [sq]
    exact (hd.continuous.mul hd.continuous).integrable_of_hasCompactSupport
      (hc.mul_right (f' := b))
  have hi' (z : E3) : Integrable (A z) :=
    (volume.measurePreserving_sub_left z).integrable_comp_of_integrable hi
  let s := {x | 0 < A v x} ∩ {x | 2 * A v x < A 0 x}
  have ho : IsOpen s := (isOpen_lt continuous_const (ha v)).inter
    (isOpen_lt (continuous_const.mul (ha v)) (ha 0))
  have hn : s.Nonempty := ⟨0, by simpa [s, A] using And.intro (pow_pos hv 2) h0⟩
  let C := (∫ x in s, A 0 x) - 2 * (∫ x in s, A v x)
  refine ⟨C, ?_, ?_⟩
  · have hh : ∀ x ∈ s, 0 < A 0 x - 2 * A v x := fun x hx => sub_pos.mpr hx.2
    unfold C
    rw [← integral_const_mul, ← integral_sub (hi' 0).integrableOn
      ((hi' v).integrableOn.const_mul 2)]
    refine (setIntegral_pos_iff_support_of_nonneg_ae ?_
      ((hi' 0).integrableOn.sub ((hi' v).integrableOn.const_mul 2))).2 ?_
    · exact (ae_restrict_mem ho.measurableSet).mono fun x hx => (hh x hx).le
    · exact (ho.measure_pos volume hn).trans_le (measure_mono fun x hx => ⟨(hh x hx).ne', hx⟩)
  intro t ht ht'
  let ρ (x : E3) := t * b x ^ 2
  have hiρ : Integrable ρ := hi.const_mul _
  rw [← div_le_iff₀' (by norm_num : (0 : ℝ) < 4)]
  apply le_csInf
  · obtain ⟨φ, hφ, hor, hφ0⟩ := trial hd hc hs hm
    let l (j : ℕ) := if j = 0 then t else 0
    refine ⟨_, l, φ, ?_, hφ, hor, ?_, ?_, rfl⟩
    · intro j
      simp only [l]
      split <;> simp [ht.le, ht']
    · filter_upwards with x
      rw [tsum_eq_single 0 (fun j hj => by simp [l, hj]), hφ0]
      simp [l]
    · exact summable_of_ne_finset_zero (s := {0}) (by simp [l]; intros; grind)
  rintro e ⟨l, φ, hl, hf, -, hr, he, rfl⟩
  have h1 := mass_sum hiρ s ho.measurableSet 0
    (fun x hx => mul_pos ht (show 0 < A 0 x from lt_trans (mul_pos (by norm_num) hx.1) hx.2))
    hl hf hr
  have h2 := mass_sum hiρ s ho.measurableSet v (fun x hx => mul_pos ht hx.1) hl hf hr
  have H := hasSum_le (fun j => show
      l j * (∫ x in s, ‖φ j (0 - x)‖ ^ 2) - 2 * (l j * ∫ x in s, ‖φ j (v - x)‖ ^ 2)
        ≤ 4 * (l j * dirichlet (φ j)) from by
          linarith only [mul_le_mul_of_nonneg_left (one_bound (hf j) s) (hl j).1])
    (h1.sub (h2.mul_left 2)) (he.hasSum.mul_left 4)
  change t * C / 4 ≤ _
  rw [div_le_iff₀' (by norm_num : (0 : ℝ) < 4)]
  change (∫ x in s, t * A 0 x) - 2 * (∫ x in s, t * A v x) ≤ _ at H
  rw [integral_const_mul, integral_const_mul] at H
  unfold C
  linarith only [H]

-- The formal statement places the constant gradient correction inside the integral.
lemma add_const_bound {f : E3 → ℝ} (hf : Integrable f) (hn : ∀ x, 0 ≤ f x) (c : ℝ) :
    (∫ x, f x + c) ≤ ∫ x, f x := by
  by_cases h : Integrable (fun x => f x + c)
  · have hc : Integrable (fun _ : E3 => c) := by
      exact (h.sub hf).congr (Filter.Eventually.of_forall fun x => add_sub_cancel_left _ _)
    rw [integral_add hf hc, integral_const]
    simp [Measure.real]
  · rw [integral_undef h]
    exact integral_nonneg hn

open Filter Topology

lemma small (C K : ℝ) (hC : 0 < C) :
    ∃ t : ℝ, 0 < t ∧ t ≤ 1 ∧ t ^ (5 / 3 : ℝ) * K < t * C := by
  have H : Continuous (fun t : ℝ => t ^ (2 / 3 : ℝ) * K) :=
    (Real.continuous_rpow_const (by norm_num : (0 : ℝ) ≤ 2 / 3)).mul continuous_const
  have h : ∀ᶠ t : ℝ in 𝓝[>] 0, t ^ (2 / 3 : ℝ) * K < C :=
    (H.continuousWithinAt (x := 0) (s := Set.Ioi 0)).eventually
      (gt_mem_nhds (by simpa [Real.zero_rpow (by norm_num : (2 / 3 : ℝ) ≠ 0)] using hC))
  have h1 : ∀ᶠ t : ℝ in 𝓝[>] 0, t < 1 :=
    (gt_mem_nhds (by norm_num : (0 : ℝ) < 1)).filter_mono nhdsWithin_le_nhds
  obtain ⟨t, ht, h', hk⟩ := ((show ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t from
    self_mem_nhdsWithin).and (h1.and h)).exists
  refine ⟨t, ht, h'.le, ?_⟩
  rw [show (5 / 3 : ℝ) = 1 + 2 / 3 by norm_num, Real.rpow_add ht, Real.rpow_one, mul_assoc]
  exact mul_lt_mul_of_pos_left hk ht

end
end OMA_Helpers

open OMA_Helpers

theorem OMA.disproof : ¬ (type_of% @OMA.S_march_young_kinetic_energy_upper_bound.main) := by
  rintro ⟨κ, hκ⟩
  obtain ⟨b, hd, hc, hn, hs, hm, hv, h0⟩ := shape
  obtain ⟨C, hC, hlow⟩ := lower hd hc hs hm hv h0
  let F (x : E3) := (b x ^ 2) ^ (5 / 3 : ℝ)
  obtain ⟨t, ht, ht', hsmall⟩ := small C (4 * cTF * ∫ x, F x) hC
  let ρ (x : E3) := t * b x ^ 2
  have hρ (x : E3) : 0 ≤ ρ x := mul_nonneg ht.le (sq_nonneg _)
  have hcρ : HasCompactSupport ρ :=
    hc.comp_left (g := fun a : ℝ => t * a ^ 2) (by simp)
  have hdρ : Continuous ρ := continuous_const.mul (hd.continuous.pow 2)
  have hH : H1 (fun x => (Real.sqrt (ρ x) : ℂ)) := by
    have e : (fun x => Real.sqrt (ρ x)) = fun x => Real.sqrt t * b x := by
      funext x
      exact (Real.sqrt_mul ht.le _).trans (by rw [Real.sqrt_sq (hn x)])
    change H1 (fun x => ↑((fun y => Real.sqrt (ρ y)) x))
    rw [e]
    exact smooth_H1 (contDiff_const.mul hd) hc.mul_left
  have hI : Integrable (fun x => ρ x ^ (5 / 3 : ℝ)) :=
    (hdρ.rpow_const (fun _ => Or.inr (by norm_num))).integrable_of_hasCompactSupport
      (hcρ.comp_left (g := fun a : ℝ => a ^ (5 / 3 : ℝ)) (Real.zero_rpow (by norm_num)))
  have hT : kineticMin ρ ≤ cTF * (∫ x, ρ x ^ (5 / 3 : ℝ)) :=
    (hκ ρ hρ (hdρ.integrable_of_hasCompactSupport hcρ) hH).trans
      (mul_le_mul_of_nonneg_left (add_const_bound hI
        (fun x => Real.rpow_nonneg (hρ x) _) _) (by unfold cTF; positivity))
  have eq : (∫ x, ρ x ^ (5 / 3 : ℝ)) = t ^ (5 / 3 : ℝ) * ∫ x, F x := by
    rw [← integral_const_mul]
    exact integral_congr_ae (Filter.Eventually.of_forall fun x =>
      Real.mul_rpow ht.le (sq_nonneg (b x)))
  rw [eq] at hT
  have hL : t * C ≤ 4 * kineticMin ρ := hlow t ht ht'
  linarith only [hL, hT, hsmall]
