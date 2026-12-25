import OMAStatements.S_mo_233735
import Mathlib

open OMA.S_mo_233735

theorem OMA.solution : type_of% @OMA.S_mo_233735.main := by
  refine ⟨?_, ?_, ?_⟩
  · -- (1) ℂ*-invariance of null Sasaki η-Einstein moduli condition
    intro m Q c α hsym
    have hlin : ∀ (a b : ℝ) (u v : Fin m → ℝ),
        Q (fun i => a * u i + b * v i) = a • Q u + b • Q v := fun a b u v => by
      change Q (a • u + b • v) = a • Q u + b • Q v
      rw [map_add, map_smul, map_smul]
    have hlin_s : ∀ (a b : ℝ) (u v : Fin m → ℝ),
        Q (fun i => a * u i - b * v i) = a • Q u - b • Q v := fun a b u v => by
      change Q (a • u - b • v) = a • Q u - b • Q v
      rw [map_sub, map_smul, map_smul]
    have hlin_r : ∀ (w : Fin m → ℝ) (a b : ℝ) (u v : Fin m → ℝ),
        Q w (fun i => a * u i + b * v i) = a * Q w u + b * Q w v := fun w a b u v => by
      change Q w (a • u + b • v) = a * Q w u + b * Q w v
      rw [map_add, map_smul, map_smul]; rfl
    have hlin_rs : ∀ (w : Fin m → ℝ) (a b : ℝ) (u v : Fin m → ℝ),
        Q w (fun i => a * u i - b * v i) = a * Q w u - b * Q w v := fun w a b u v => by
      change Q w (a • u - b • v) = a * Q w u - b * Q w v
      rw [map_sub, map_smul, map_smul]; rfl
    have hQ1 : cplxBil m Q (fun i => c * α i) (fun i => c * α i) = c ^ 2 * cplxBil m Q α α := by
      unfold cplxBil
      have hre : (fun i => (c * α i).re) = fun i => c.re * (α i).re - c.im * (α i).im :=
        funext fun i => by simp [Complex.mul_re]
      have him : (fun i => (c * α i).im) = fun i => c.re * (α i).im + c.im * (α i).re :=
        funext fun i => by simp [Complex.mul_im]
      rw [hre, him, hlin_s, hlin]
      simp only [LinearMap.add_apply, LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul,
        hlin_r, hlin_rs]
      rw [hsym (fun i => (α i).im) (fun i => (α i).re)]
      apply Complex.ext <;> simp [pow_two, Complex.mul_re, Complex.mul_im] <;> ring
    have hQ2 : cplxBil m Q (fun i => c * α i) (fun i => star (c * α i)) =
        ((Complex.normSq c : ℝ) : ℂ) * cplxBil m Q α (fun i => star (α i)) := by
      unfold cplxBil
      have hre : (fun i => (c * α i).re) = fun i => c.re * (α i).re - c.im * (α i).im :=
        funext fun i => by simp [Complex.mul_re]
      have him : (fun i => (c * α i).im) = fun i => c.re * (α i).im + c.im * (α i).re :=
        funext fun i => by simp [Complex.mul_im]
      have hres : (fun i => (star (c * α i)).re) = fun i => c.re * (α i).re - c.im * (α i).im :=
        funext fun i => by simp [Complex.conj_re, Complex.mul_re]
      have hims : (fun i => (star (c * α i)).im) = fun i => (-c.re) * (α i).im - c.im * (α i).re :=
        funext fun i => by simp [Complex.conj_im, Complex.mul_im]; ring
      have hre0 : (fun i => (star (α i)).re) = fun i => (α i).re := funext fun i => by simp
      have him0 : (fun i => (star (α i)).im) = fun i => -(α i).im := funext fun i => by simp
      change _ = ((Complex.normSq c : ℝ) : ℂ) *
        (((Q (fun i => (α i).re) (fun i => (star (α i)).re) - Q (fun i => (α i).im) (fun i => (star (α i)).im)) : ℂ) +
        Complex.I * ((Q (fun i => (α i).re) (fun i => (star (α i)).im) + Q (fun i => (α i).im) (fun i => (star (α i)).re)) : ℂ))
      rw [hre, him, hres, hims, hre0, him0,
        show (fun i => -(α i).im) = -(fun i => (α i).im) from rfl, hlin_s, hlin]
      simp only [LinearMap.add_apply, LinearMap.sub_apply, LinearMap.smul_apply, map_neg,
        smul_eq_mul, hlin_rs]
      rw [hsym (fun i => (α i).im) (fun i => (α i).re)]
      apply Complex.ext <;> simp [Complex.normSq_apply, Complex.mul_re, Complex.mul_im] <;> ring
    have hnorm : ‖cplxBil m Q (fun i => c * α i) (fun i => c * α i)‖ +
        ‖cplxBil m Q (fun i => c * α i) (fun i => star (c * α i))‖ =
        ‖c‖ ^ 2 * (‖cplxBil m Q α α‖ + ‖cplxBil m Q α (fun i => star (α i))‖) := by
      rw [hQ1, hQ2, norm_mul, norm_mul, norm_pow, Complex.norm_real,
        Real.norm_of_nonneg (Complex.normSq_nonneg c), Complex.normSq_eq_norm_sq]
      ring
    refine ⟨hQ1, hQ2, hnorm, fun hc => ?_⟩
    rw [hnorm]
    have hc2 : 0 < ‖c‖ ^ 2 := pow_pos (norm_pos_iff.mpr hc) 2
    exact ⟨fun h => pos_of_mul_pos_right h hc2.le, fun h => mul_pos hc2 h⟩
  · -- (2) Real/imaginary formula for Qℂ(α, ᾱ) and positive-definite characterization
    intro m Q α hsym
    have hreal : cplxBil m Q α (fun i => star (α i)) =
        ((Q (fun i => (α i).re) (fun i => (α i).re) + Q (fun i => (α i).im) (fun i => (α i).im)) : ℂ) := by
      unfold cplxBil
      have hre0 : (fun i => (star (α i)).re) = fun i => (α i).re := funext fun i => by simp
      have him0 : (fun i => (star (α i)).im) = fun i => -(α i).im := funext fun i => by simp
      rw [hre0, him0, show (fun i => -(α i).im) = -(fun i => (α i).im) from rfl, map_neg, map_neg]
      rw [hsym (fun i => (α i).im) (fun i => (α i).re)]
      simp
    refine ⟨hreal, fun hpd => ?_⟩
    constructor
    · intro hpos h0
      subst h0
      have hz : cplxBil m Q 0 0 = 0 := by
        unfold cplxBil
        simp only [Pi.zero_apply, Complex.zero_re, Complex.zero_im,
          show (fun _ : Fin m => (0 : ℝ)) = 0 from rfl, map_zero, LinearMap.zero_apply,
          sub_zero, add_zero, Complex.ofReal_zero, mul_zero]
      have hz2 : cplxBil m Q 0 (fun i => star ((0 : Fin m → ℂ) i)) = 0 := by
        unfold cplxBil
        simp only [Pi.zero_apply, star_zero, Complex.zero_re, Complex.zero_im,
          show (fun _ : Fin m => (0 : ℝ)) = 0 from rfl, map_zero, LinearMap.zero_apply,
          sub_zero, add_zero, Complex.ofReal_zero, mul_zero]
      change 0 < ‖cplxBil m Q 0 0‖ + ‖cplxBil m Q 0 (fun i => star ((0 : Fin m → ℂ) i))‖ at hpos
      rw [hz, hz2] at hpos; simp at hpos
    · intro hne
      have hnn1 : 0 ≤ Q (fun i => (α i).re) (fun i => (α i).re) := by
        by_cases hr : (fun i => (α i).re) = 0
        · simp [hr]
        · exact (hpd _ hr).le
      have hnn2 : 0 ≤ Q (fun i => (α i).im) (fun i => (α i).im) := by
        by_cases hi : (fun i => (α i).im) = 0
        · simp [hi]
        · exact (hpd _ hi).le
      have hsum_pos : 0 < Q (fun i => (α i).re) (fun i => (α i).re) +
          Q (fun i => (α i).im) (fun i => (α i).im) := by
        by_cases hr : (fun i => (α i).re) = 0
        · have hi : (fun i => (α i).im) ≠ 0 := by
            intro hi0; apply hne; funext i
            exact Complex.ext (congr_fun hr i) (congr_fun hi0 i)
          linarith [hpd _ hi]
        · linarith [hpd _ hr]
      have hn_pos : 0 < ‖cplxBil m Q α (fun i => star (α i))‖ := by
        rw [hreal, ← Complex.ofReal_add, Complex.norm_real, Real.norm_of_nonneg hsum_pos.le]
        exact hsum_pos
      change 0 < ‖cplxBil m Q α α‖ + ‖cplxBil m Q α (fun i => star (α i))‖
      linarith [norm_nonneg (cplxBil m Q α α)]
  · -- (3) Indefinite signature (1, 1) isotropic separation
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · unfold cplxBil hypBil; simp
    · unfold cplxBil hypBil; simp
    · unfold cplxBil hypBil; simp; norm_num
    · unfold cplxBil hypBil; simp
    · have h1 : cplxBil 2 hypBil ![1, Complex.I] ![1, Complex.I] = 2 := by
        unfold cplxBil hypBil; simp; norm_num
      have h2 : cplxBil 2 hypBil ![1, Complex.I] (fun i => star ((![1, Complex.I] : Fin 2 → ℂ) i)) = 0 := by
        unfold cplxBil hypBil; simp
      rw [h1, h2]; norm_num
