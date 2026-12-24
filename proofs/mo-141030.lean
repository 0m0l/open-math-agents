-- Credit: @zhibuzhibu
import OMAStatements.S_mo_141030

open Polynomial OMA.S_mo_141030 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_141030.main) := by
  intro h
  let A := PowerSeries ℚ
  let t : A := PowerSeries.X
  let q : A[X] := 1 - C t * X
  have hc : C ((1 : A[X]).discr ^ 2 * t) ∣ q - 1 := by
    rw [show (1 : A[X]).discr = 1 by simpa only [C_1] using discr_C (1 : A)]
    simp only [one_pow, one_mul]
    exact ⟨-X, by dsimp [q]; ring⟩
  obtain ⟨e⟩ := h.2 ℚ 1 q hc
  have h1 : (1 : Q (1 : A[X])) = 0 :=
    Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Set.mem_singleton 1))
  have hq : (1 : Q q) = 0 := by simpa using congrArg e h1
  have hu : IsUnit q := isUnit_iff_dvd_one.mpr
    (Ideal.mem_span_singleton.mp (Ideal.Quotient.eq_zero_iff_mem.mp hq))
  obtain ⟨r, _, hr⟩ := Polynomial.isUnit_iff.mp hu
  have he := congrArg (fun p : A[X] => p.coeff 1) hr
  exact PowerSeries.X_ne_zero (by simpa [q, t, coeff_sub, coeff_C_mul, coeff_one] using he.symm)
