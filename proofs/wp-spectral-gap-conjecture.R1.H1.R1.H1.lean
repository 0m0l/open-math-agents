import OMAReductions.R_wp_spectral_gap_conjecture_R1_H1_R1
import Mathlib

open Filter MeasureTheory OMA.S_wp_spectral_gap_conjecture
open scoped Matrix

noncomputable section

local instance : MeasurableSpace SU2 := borel SU2

local instance : BorelSpace SU2 := ⟨rfl⟩

local instance : IsTopologicalGroup SU2 where
  continuous_inv := continuous_induced_rng.mpr continuous_subtype_val.star

private def g1Mat : Matrix (Fin 2) (Fin 2) ℂ :=
  !![(1 + 2 * Complex.I) / Real.sqrt 5, 0;
     0, (1 - 2 * Complex.I) / Real.sqrt 5]

private def g2Mat : Matrix (Fin 2) (Fin 2) ℂ :=
  !![(1 : ℂ) / Real.sqrt 5, (2 : ℂ) / Real.sqrt 5;
     -(2 : ℂ) / Real.sqrt 5, (1 : ℂ) / Real.sqrt 5]

private lemma sqrt5_sq_complex : ((Real.sqrt 5 : ℂ) ^ 2) = 5 := by
  have h : (Real.sqrt 5) ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  exact_mod_cast h

private lemma g1Mat_mem_SU2 : g1Mat ∈ SU2 := by
  rw [Matrix.mem_specialUnitaryGroup_iff, Matrix.mem_unitaryGroup_iff]
  have h5 : ((Real.sqrt 5 : ℂ) ^ 2) = 5 := sqrt5_sq_complex
  constructor
  · ext i j
    fin_cases i <;> fin_cases j <;>
      dsimp [g1Mat, Matrix.mul_apply, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_apply,
        Fin.sum_univ_two, Matrix.one_apply] <;>
      simp [Complex.conj_I, Complex.conj_ofReal, map_ofNat]
    · ring_nf
      rw [Complex.I_sq, inv_pow, h5]
      norm_num
    · ring_nf
      rw [Complex.I_sq, inv_pow, h5]
      norm_num
  · rw [Matrix.det_fin_two]
    dsimp [g1Mat]
    rw [mul_zero, sub_zero]
    calc
      ((1 + 2 * Complex.I) / (Real.sqrt 5 : ℂ)) * ((1 - 2 * Complex.I) / (Real.sqrt 5 : ℂ))
          = (1 - 4 * (Complex.I ^ 2)) / ((Real.sqrt 5 : ℂ) ^ 2) := by ring
      _ = 1 := by rw [Complex.I_sq, h5]; norm_num

private lemma g2Mat_mem_SU2 : g2Mat ∈ SU2 := by
  rw [Matrix.mem_specialUnitaryGroup_iff, Matrix.mem_unitaryGroup_iff]
  have h5 : ((Real.sqrt 5 : ℂ) ^ 2) = 5 := sqrt5_sq_complex
  constructor
  · ext i j
    fin_cases i <;> fin_cases j <;>
      dsimp [g2Mat, Matrix.mul_apply, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_apply,
        Fin.sum_univ_two, Matrix.one_apply] <;>
      simp [Complex.conj_ofReal, map_ofNat]
    · ring_nf
      rw [inv_pow, h5]
      norm_num
    · ring
    · ring
    · ring_nf
      rw [inv_pow, h5]
      norm_num
  · rw [Matrix.det_fin_two]
    dsimp [g2Mat]
    calc
      ((1 : ℂ) / (Real.sqrt 5 : ℂ)) * ((1 : ℂ) / (Real.sqrt 5 : ℂ)) -
          ((2 : ℂ) / (Real.sqrt 5 : ℂ)) * (-(2 : ℂ) / (Real.sqrt 5 : ℂ))
          = 5 / ((Real.sqrt 5 : ℂ) ^ 2) := by ring
      _ = 1 := by rw [h5]; norm_num

private def g1 : SU2 := ⟨g1Mat, g1Mat_mem_SU2⟩

private def g2 : SU2 := ⟨g2Mat, g2Mat_mem_SU2⟩

private lemma g1_mul_g2_ne : g1 * g2 ≠ g2 * g1 := by
  intro h
  have h01 : ((g1 * g2 : SU2) : Matrix (Fin 2) (Fin 2) ℂ) 0 1 =
      ((g2 * g1 : SU2) : Matrix (Fin 2) (Fin 2) ℂ) 0 1 :=
    congrArg (fun M : SU2 => (M : Matrix (Fin 2) (Fin 2) ℂ) 0 1) h
  simp only [Submonoid.coe_mul, g1, g2, g1Mat, g2Mat,
    Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one] at h01
  have him := congrArg Complex.im h01
  have hsqrt_pos : (0 : ℝ) < Real.sqrt 5 := Real.sqrt_pos.mpr (by norm_num)
  have h5_ne : Real.sqrt 5 ≠ 0 := hsqrt_pos.ne'
  simp [Complex.add_im, Complex.mul_im, Complex.div_ofReal_im, Complex.div_ofReal_re] at him
  have hsq : Real.sqrt 5 * Real.sqrt 5 = 5 := Real.mul_self_sqrt (by norm_num)
  nlinarith

theorem OMA.solution : OMA.R_wp_spectral_gap_conjecture_R1_H1_R1.H1 := by
  refine ⟨fun i => if i = 0 then g1 else g2, ?_, ?_, ?_, ?_⟩
  · simpa using g1_mul_g2_ne
  · simp [g1, g1Mat]
  · simp [g2, g2Mat]
  · intro μ hHaar hProb O hO hU₀
    have : μ.IsHaarMeasure := hHaar
    have : IsProbabilityMeasure μ := hProb
    have : μ.IsOpenPosMeasure := inferInstance
    rw [isOpen_pi_iff] at hO
    obtain ⟨I, t, ht_open_mem, ht_sub⟩ := hO _ hU₀
    let s : Fin 2 → Set SU2 := fun i => if i ∈ I then t i else Set.univ
    have hs_open : ∀ i, IsOpen (s i) := fun i => by
      by_cases hi : i ∈ I
      · simp [s, hi, (ht_open_mem i hi).1]
      · simp [s, hi]
    have hs_mem : ∀ i, (if i = 0 then g1 else g2) ∈ s i := fun i => by
      by_cases hi : i ∈ I
      · simp [s, hi, (ht_open_mem i hi).2]
      · simp [s, hi]
    have hs_sub : Set.univ.pi s ⊆ O := by
      intro x hx
      apply ht_sub
      intro i hi
      have hi' : i ∈ I := hi
      simpa [s, hi'] using hx i (Set.mem_univ i)
    have hne_prod : ∏ i : Fin 2, μ (s i) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun i _ => ((hs_open i).measure_pos μ ⟨_, hs_mem i⟩).ne'
    have hpi : (Measure.pi (fun _ : Fin 2 => μ)) (Set.univ.pi s) = ∏ i : Fin 2, μ (s i) :=
      Measure.pi_pi (fun _ : Fin 2 => μ) s
    exact lt_of_lt_of_le (hpi ▸ pos_iff_ne_zero.mpr hne_prod) (measure_mono hs_sub)

end
