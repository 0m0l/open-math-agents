import OMAReductions.R_arxiv_2009_08622_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1
import Mathlib

-- Credit: @bigdegenenergy

open Polynomial

namespace OMA.P_arxiv_2009_08622_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2

-- The splitting field of the product of the X^2 - y is finite and Galois (char 0),
-- and each factor has a nonzero root there.
theorem kummer_step : ∀ (K : Type) [Field K] [CharZero K] (F : Finset Kˣ),
    ∃ (E : Type) (_ : Field E) (_ : Algebra K E),
      FiniteDimensional K E ∧ IsGalois K E ∧
      ∀ y ∈ F, IsSquare (Units.map (algebraMap K E).toMonoidHom y) := by
  intro K _ _ F
  let p : K[X] := ∏ y ∈ F, (X ^ 2 - C (y : K))
  refine ⟨SplittingField p, inferInstance, inferInstance, inferInstance, ?_, ?_⟩
  · exact isGalois_iff.mpr ⟨inferInstance, Normal.of_isSplittingField p⟩
  · intro y hy
    have hs : (p.map (algebraMap K (SplittingField p))).Splits := SplittingField.splits p
    have hp0 : p.map (algebraMap K (SplittingField p)) ≠ 0 := by
      rw [Polynomial.map_ne_zero_iff (algebraMap K _).injective]
      refine Finset.prod_ne_zero_iff.mpr fun z _ => ?_
      exact (monic_X_pow_sub_C (z : K) (by norm_num)).ne_zero
    have hdvd : (X ^ 2 - C (algebraMap K (SplittingField p) y)) ∣
        p.map (algebraMap K (SplittingField p)) := by
      have h1 : (X ^ 2 - C (y : K)) ∣ p := Finset.dvd_prod_of_mem _ hy
      have h2 := Polynomial.map_dvd (algebraMap K (SplittingField p)) h1
      simpa using h2
    have hq := hs.of_dvd hp0 hdvd
    obtain ⟨r, hr⟩ := hq.exists_eval_eq_zero (by
      rw [degree_X_pow_sub_C (by norm_num)]; norm_num)
    have hr' : r ^ 2 = algebraMap K (SplittingField p) y := by
      simp only [eval_sub, eval_pow, eval_X, eval_C] at hr
      exact sub_eq_zero.mp hr
    have hr0 : r ≠ 0 := by
      intro h; rw [h] at hr'
      have : (algebraMap K (SplittingField p)) (y : K) = 0 := by rw [← hr']; ring
      exact y.ne_zero ((map_eq_zero _).mp this)
    refine ⟨Units.mk0 r hr0, Units.ext ?_⟩
    simp only [Units.coe_map, Units.val_mul, Units.val_mk0]
    rw [← pow_two, hr']
    rfl

end OMA.P_arxiv_2009_08622_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2

theorem OMA.solution : OMA.R_arxiv_2009_08622_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.H2 := OMA.P_arxiv_2009_08622_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2.kummer_step
