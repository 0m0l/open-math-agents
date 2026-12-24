import OMAStatements.S_arxiv_2109_10564
import Mathlib

namespace OMA.ARXIV210910564

open OMA.S_arxiv_2109_10564

open OMA.S_arxiv_2109_10564

open MeasureTheory

theorem opnorm_lb {d : ℕ} (p q : ENNReal) [Fact (1 ≤ p)] [Fact (1 ≤ q)] (f : (Fin d → ℝ) → ℂ)
    (hfp : MemLp f p volume) (c : ℂ) (hpos : 0 < (eLpNorm f p volume).toReal)
    (R : Lp ℂ p volume →L[ℂ] Lp ℂ q volume)
    (hR : ((R (hfp.toLp f) : Lp ℂ q volume) : (Fin d → ℝ) → ℂ) =ᵐ[volume] (fun x => c * f x)) :
    ‖R‖ ≥ ‖c‖ * ((eLpNorm f q volume).toReal / (eLpNorm f p volume).toReal) := by
  have h1 : ‖R (hfp.toLp f)‖ ≤ ‖R‖ * ‖hfp.toLp f‖ := R.le_opNorm _
  rw [Lp.norm_toLp] at h1
  have h2 : ‖R (hfp.toLp f)‖ = ‖c‖ * (eLpNorm f q volume).toReal := by
    rw [Lp.norm_def, eLpNorm_congr_ae hR]
    have h3 : (fun x => c * f x) = c • f := rfl
    rw [h3, eLpNorm_const_smul, ENNReal.toReal_mul, toReal_enorm]
  rw [h2] at h1
  rw [ge_iff_le, ← mul_div_assoc, div_le_iff₀ hpos]
  exact h1

noncomputable def gauss (d : ℕ) (x : Fin d → ℝ) : ℂ := ((Real.exp (-(1 / 2) * ∑ j, (x j) ^ 2) : ℝ) : ℂ)

theorem hd1 (c s : ℝ) : HasDerivAt (fun y : ℝ => Real.exp (-(1 / 2) * (y ^ 2 + c)))
    (-s * Real.exp (-(1 / 2) * (s ^ 2 + c))) s := by
  have h := (((hasDerivAt_pow 2 s).add_const c).const_mul (-(1 / 2 : ℝ))).exp
  refine h.congr_deriv ?_
  have e : (2 : ℕ) - 1 = 1 := rfl
  rw [e, pow_one]
  push_cast
  ring

theorem hd2 (c s : ℝ) : HasDerivAt (fun t : ℝ => -t * Real.exp (-(1 / 2) * (t ^ 2 + c)))
    ((s ^ 2 - 1) * Real.exp (-(1 / 2) * (s ^ 2 + c))) s := by
  have h := (hasDerivAt_neg' s).mul (hd1 c s)
  refine h.congr_deriv ?_
  ring

theorem upd (d : ℕ) (x : Fin d → ℝ) (i : Fin d) (s : ℝ) :
    ∑ j, (Function.update x i s j) ^ 2 = s ^ 2 + ∑ j ∈ Finset.univ.erase i, (x j) ^ 2 := by
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i), Function.update_self]
  congr 1
  exact Finset.sum_congr rfl (fun j hj => by rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)])

theorem second (d : ℕ) (x : Fin d → ℝ) (i : Fin d) :
    deriv (fun t : ℝ => deriv (fun s : ℝ => gauss d (Function.update x i s)) t) (x i)
      = (((x i) ^ 2 - 1 : ℝ) : ℂ) * gauss d x := by
  have hfun : (fun s : ℝ => gauss d (Function.update x i s)) =
      fun s : ℝ => ((Real.exp (-(1 / 2) * (s ^ 2 + ∑ j ∈ Finset.univ.erase i, (x j) ^ 2)) : ℝ) : ℂ) :=
    funext fun s => by unfold gauss; rw [upd]
  rw [hfun]
  have h1 : deriv (fun s : ℝ => ((Real.exp (-(1 / 2) * (s ^ 2 + ∑ j ∈ Finset.univ.erase i, (x j) ^ 2)) : ℝ) : ℂ))
      = fun t : ℝ => ((-t * Real.exp (-(1 / 2) * (t ^ 2 + ∑ j ∈ Finset.univ.erase i, (x j) ^ 2)) : ℝ) : ℂ) :=
    funext fun t => (hd1 _ t).ofReal_comp.deriv
  rw [h1, (hd2 _ (x i)).ofReal_comp.deriv]
  unfold gauss
  rw [← Finset.add_sum_erase Finset.univ (fun j => (x j) ^ 2) (Finset.mem_univ i)]
  push_cast
  ring

theorem gauss_eigen (d : ℕ) : hermiteOp (gauss d) = (d : ℂ) • gauss d := by
  funext x
  show -(∑ i : Fin d, deriv (fun t : ℝ => deriv (fun s : ℝ => gauss d (Function.update x i s)) t) (x i)) +
    ((∑ i : Fin d, (x i) ^ 2 : ℝ) : ℂ) * gauss d x = (d : ℂ) * gauss d x
  simp_rw [second]
  rw [← Finset.sum_mul]
  push_cast
  simp [Finset.sum_sub_distrib]
  ring

theorem gauss_norm (d : ℕ) (x : Fin d → ℝ) : ‖gauss d x‖ = Real.exp (-(1 / 2) * ∑ j, (x j) ^ 2) := by
  unfold gauss
  rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]

theorem gauss_cont (d : ℕ) : Continuous (gauss d) := by
  unfold gauss
  fun_prop

theorem gauss_memLp (d : ℕ) (p : ENNReal) [hp : Fact (1 ≤ p)] (hpt : p ≠ ⊤) : MemLp (gauss d) p volume := by
  have hp0 : p ≠ 0 := fun h => by
    have := hp.out
    rw [h] at this
    simp at this
  have hr : 0 < p.toReal := ENNReal.toReal_pos hp0 hpt
  rw [← integrable_norm_rpow_iff (gauss_cont d).aestronglyMeasurable hp0 hpt]
  have hb : 0 < ((p.toReal / 2 : ℝ) : ℂ).re := by
    rw [Complex.ofReal_re]
    positivity
  have h := (GaussianFourier.integrable_cexp_neg_mul_sum_add (ι := Fin d) hb (fun _ => 0)).norm
  refine h.congr (Filter.Eventually.of_forall fun x => ?_)
  have h2 : (-((p.toReal / 2 : ℝ) : ℂ) * ∑ i, ((x i : ℝ) : ℂ) ^ 2 + ∑ i, (0 : ℂ) * ((x i : ℝ) : ℂ))
      = ((-(p.toReal / 2) * ∑ i, (x i) ^ 2 : ℝ) : ℂ) := by
    push_cast
    simp
  show ‖Complex.exp (-((p.toReal / 2 : ℝ) : ℂ) * ∑ i, ((x i : ℝ) : ℂ) ^ 2 + ∑ i, (0 : ℂ) * ((x i : ℝ) : ℂ))‖
    = ‖gauss d x‖ ^ p.toReal
  rw [h2, Complex.norm_exp_ofReal, gauss_norm, ← Real.exp_mul]
  congr 1
  ring

theorem gauss_pos (d : ℕ) (p : ENNReal) [hp : Fact (1 ≤ p)] (hpt : p ≠ ⊤) :
    0 < (eLpNorm (gauss d) p volume).toReal := by
  have hp0 : p ≠ 0 := fun h => by
    have := hp.out
    rw [h] at this
    simp at this
  refine ENNReal.toReal_pos ?_ (gauss_memLp d p hpt).eLpNorm_ne_top
  intro h0
  rw [eLpNorm_eq_zero_iff (gauss_cont d).aestronglyMeasurable hp0] at h0
  obtain ⟨x, hx⟩ := h0.exists
  have h1 := gauss_norm d x
  rw [hx] at h1
  simp at h1
  exact absurd h1.symm (Real.exp_pos _).ne'

theorem main' : 
    ∀ (d : ℕ) (_ : 1 ≤ d)
      (p q : ENNReal) [Fact (1 ≤ p)] [Fact (1 ≤ q)] (_ : p ≠ ⊤) (_ : q ≠ ⊤)
      (m : ℕ) (_ : 1 ≤ m),
      (∀ (k : ℕ) (z : ℂ) (_ : z ≠ ((2 * k + d : ℕ) : ℂ))
        (f : (Fin d → ℝ) → ℂ) (hfp : MemLp f p volume) (hfq : MemLp f q volume),
        0 < (eLpNorm f p volume).toReal →
        hermiteOp f = ((2 * k + d : ℕ) : ℂ) • f →
        ∀ (R : Lp ℂ p volume →L[ℂ] Lp ℂ q volume),
          ((R (hfp.toLp f) : Lp ℂ q volume) : (Fin d → ℝ) → ℂ) =ᵐ[volume]
            (fun x => ((((2 * k + d : ℕ) : ℂ) - z) ^ m)⁻¹ * f x) →
          ‖R‖ ≥ (‖((2 * k + d : ℕ) : ℂ) - z‖ ^ m)⁻¹ *
            ((eLpNorm f q volume).toReal / (eLpNorm f p volume).toReal)) ∧
      (∃ (f₀ : (Fin d → ℝ) → ℂ) (hf0p : MemLp f₀ p volume) (hf0q : MemLp f₀ q volume),
        hermiteOp f₀ = (d : ℂ) • f₀ ∧
        0 < (eLpNorm f₀ p volume).toReal ∧
        0 < (eLpNorm f₀ q volume).toReal ∧
        ∀ C : ℝ, ∃ z : ℂ, z.im = 0 ∧ (∀ k : ℕ, z ≠ ((2 * k + d : ℕ) : ℂ)) ∧
          ∀ (R : Lp ℂ p volume →L[ℂ] Lp ℂ q volume),
            ((R (hf0p.toLp f₀) : Lp ℂ q volume) : (Fin d → ℝ) → ℂ) =ᵐ[volume]
              (fun x => ((((d : ℂ) - z) ^ m)⁻¹) * f₀ x) →
            C < ‖R‖)
    := by
  intro d _ p q _ _ hp hq m hm
  refine ⟨?_, ?_⟩
  · intro k z _ f hfp hfq hpos _ R hR
    have h := opnorm_lb p q f hfp _ hpos R hR
    rw [norm_inv, norm_pow] at h
    exact h
  · refine ⟨gauss d, gauss_memLp d p hp, gauss_memLp d q hq, gauss_eigen d, gauss_pos d p hp, gauss_pos d q hq, ?_⟩
    intro C
    have hNp := gauss_pos d p hp
    have hNq := gauss_pos d q hq
    have hA : 0 < (eLpNorm (gauss d) q volume).toReal / (eLpNorm (gauss d) p volume).toReal := div_pos hNq hNp
    obtain ⟨A, hAdef⟩ : ∃ A : ℝ, A = (eLpNorm (gauss d) q volume).toReal / (eLpNorm (gauss d) p volume).toReal := ⟨_, rfl⟩
    rw [← hAdef] at hA
    have hden : 0 < |C| + 1 + A := by positivity
    have hε0 : 0 < A / (|C| + 1 + A) := div_pos hA hden
    have hε1 : A / (|C| + 1 + A) < 1 := by
      rw [div_lt_one hden]
      have := abs_nonneg C
      linarith
    refine ⟨((d - A / (|C| + 1 + A) : ℝ) : ℂ), Complex.ofReal_im _, ?_, ?_⟩
    · intro k hk
      have h1 : ((d - A / (|C| + 1 + A) : ℝ) : ℂ) = (((2 * k + d : ℕ) : ℝ) : ℂ) := by
        rw [hk]
        push_cast
        ring
      have h2 := Complex.ofReal_injective h1
      push_cast at h2
      have h3 : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
      linarith
    · intro R hR
      have h := opnorm_lb p q (gauss d) (gauss_memLp d p hp) _ hNp R hR
      have hz : (d : ℂ) - ((d - A / (|C| + 1 + A) : ℝ) : ℂ) = ((A / (|C| + 1 + A) : ℝ) : ℂ) := by
        push_cast
        ring
      rw [hz, norm_inv, norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hε0, ← hAdef] at h
      have hpow : (A / (|C| + 1 + A)) ^ m ≤ A / (|C| + 1 + A) := pow_le_of_le_one hε0.le hε1.le (by omega)
      have hinv : (A / (|C| + 1 + A))⁻¹ ≤ ((A / (|C| + 1 + A)) ^ m)⁻¹ := inv_anti₀ (pow_pos hε0 m) hpow
      have he : (A / (|C| + 1 + A))⁻¹ * A = |C| + 1 + A := by
        rw [inv_div, div_mul_cancel₀ _ hA.ne']
      have h4 : (A / (|C| + 1 + A))⁻¹ * A ≤ ((A / (|C| + 1 + A)) ^ m)⁻¹ * A :=
        mul_le_mul_of_nonneg_right hinv hA.le
      have h5 := le_abs_self C
      linarith

end OMA.ARXIV210910564

theorem OMA.solution : type_of% @OMA.S_arxiv_2109_10564.main := by
  exact OMA.ARXIV210910564.main'
