import OMAStatements.S_mo_157508
import Mathlib
open OMA.S_mo_157508 in
theorem OMA.solution : type_of% @OMA.S_mo_157508.main := by
  intro n A eig v hA heig hv hAv x t hx
  have hAvi : ∀ i, ∑ j, A i j * v j = eig * v i := by
    intro i
    have := congrFun hAv i
    simpa [Matrix.mulVec, dotProduct] using this
  have hder : ∀ i, HasDerivAt (fun s => scaledProfile eig v x s i)
      (∑ j, mixingRate A v i j * (scaledProfile eig v x t j - scaledProfile eig v x t i)) t := by
    intro i
    have h1 : HasDerivAt (fun s => Real.exp (-eig * s)) (Real.exp (-eig * t) * (-eig)) t := by
      have := ((hasDerivAt_id t).const_mul (-eig)).exp
      simpa using this
    have h2 := (h1.mul (hx i)).div_const (v i)
    refine h2.congr_deriv ?_
    have hvi : v i ≠ 0 := (hv i).ne'
    have hterm : ∀ j, mixingRate A v i j *
        (scaledProfile eig v x t j - scaledProfile eig v x t i) =
        A i j * x t j * (Real.exp (-eig * t) / v i) -
          A i j * v j * (Real.exp (-eig * t) * x t i / v i ^ 2) := by
      intro j
      have hvj : v j ≠ 0 := (hv j).ne'
      unfold mixingRate scaledProfile
      field_simp
    rw [Finset.sum_congr rfl (fun j _ => hterm j), Finset.sum_sub_distrib, ← Finset.sum_mul,
      ← Finset.sum_mul, hAvi i]
    simp only [Matrix.mulVec, dotProduct]
    field_simp
    ring
  refine ⟨hder, fun i hmax => ?_, fun i hmin => ?_⟩
  · rw [(hder i).deriv]
    apply Finset.sum_nonpos
    intro j _
    by_cases hij : i = j
    · subst hij; simp
    · apply mul_nonpos_of_nonneg_of_nonpos
      · unfold mixingRate
        exact div_nonneg (mul_nonneg (hA i j hij) (hv j).le) (hv i).le
      · linarith [hmax j]
  · rw [(hder i).deriv]
    apply Finset.sum_nonneg
    intro j _
    by_cases hij : i = j
    · subst hij; simp
    · apply mul_nonneg
      · unfold mixingRate
        exact div_nonneg (mul_nonneg (hA i j hij) (hv j).le) (hv i).le
      · linarith [hmin j]
