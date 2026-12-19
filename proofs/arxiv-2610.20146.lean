import OMAStatements.S_arxiv_2610_20146
import Mathlib

namespace OMA.P_arxiv_2610_20146
open MvPolynomial OMA.S_arxiv_2610_20146

theorem zeta3 : ζ ^ 3 = 1 := by
  unfold ζ
  rw [← Complex.exp_nat_mul]
  have : ((3 : ℕ) : ℂ) * (2 * Real.pi * Complex.I / 3) = 2 * Real.pi * Complex.I := by
    push_cast; ring
  rw [this, Complex.exp_two_pi_mul_I]

variable (k : Type) [CommRing k] [Algebra ℂ k]

theorem z3 : z k ^ 3 = 1 := by
  unfold z; rw [← map_pow, zeta3, map_one]

theorem inMu_C (c : k) : inMu k (C c) = algebraMap k (Amu k) c := by
  rw [IsScalarTower.algebraMap_apply k (MvPolynomial (Fin 2) k) (Amu k), MvPolynomial.algebraMap_eq]

theorem inNu_C (c : k) : inNu k (C c) = algebraMap k (Anu k) c := by
  rw [IsScalarTower.algebraMap_apply k (MvPolynomial (Fin 2) k) (Anu k), MvPolynomial.algebraMap_eq]

theorem unitMu (p : MvPolynomial (Fin 2) k) (h : p ∣ fMu k) : IsUnit (inMu k p) :=
  IsLocalization.Away.isUnit_of_dvd (fMu k) h

theorem unitNu (p : MvPolynomial (Fin 2) k) (h : p ∣ fNu k) : IsUnit (inNu k p) :=
  IsLocalization.Away.isUnit_of_dvd (fNu k) h

theorem dMu1 : thetaMu k ∣ fMu k := by
  unfold fMu; exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_right _ _) _) _
theorem dMu2 : (1 + X 1 * C (z k ^ 2 - 1)) ∣ fMu k := by
  unfold fMu; exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_left _ _) _) _
theorem dMu3 : (C (2 * z k + 1) * X 1 - 1) ∣ fMu k := by
  unfold fMu; exact dvd_mul_of_dvd_left (dvd_mul_left _ _) _
theorem dMu4 : (C (z k + 2) * X 1 - 2) ∣ fMu k := by
  unfold fMu; exact dvd_mul_left _ _
theorem dNu1 : thetaNu k ∣ fNu k := by
  unfold fNu; exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_right _ _) _) _
theorem dNu2 : (1 + X 1 * C (z k - 1)) ∣ fNu k := by
  unfold fNu; exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_left _ _) _) _
theorem dNu3 : (C 3 * X 1 - 1) ∣ fNu k := by
  unfold fNu; exact dvd_mul_of_dvd_left (dvd_mul_left _ _) _
theorem dNu4 : (C 3 * X 1 - 2) ∣ fNu k := by
  unfold fNu; exact dvd_mul_left _ _

noncomputable def tMu : Amu k := ((unitMu k (thetaMu k) (dMu1 k)).unit⁻¹ : (Amu k)ˣ)
noncomputable def tNu : Anu k := ((unitNu k (thetaNu k) (dNu1 k)).unit⁻¹ : (Anu k)ˣ)

theorem htMu : inMu k (thetaMu k) * tMu k = 1 := IsUnit.mul_val_inv _
theorem htNu : inNu k (thetaNu k) * tNu k = 1 := IsUnit.mul_val_inv _

/-- The forward map on polynomials. -/
noncomputable def psi : MvPolynomial (Fin 2) k →ₐ[k] Amu k :=
  aeval ![inMu k (C (z k ^ 2) * X 0 * thetaMu k), inMu k (C (z k) * X 1) * tMu k]

/-- The backward map on polynomials. -/
noncomputable def chi : MvPolynomial (Fin 2) k →ₐ[k] Anu k :=
  aeval ![inNu k (C (z k) * X 0 * thetaNu k), inNu k (C (z k ^ 2) * X 1) * tNu k]

theorem psi_X0 : psi k (X 0) = inMu k (C (z k ^ 2) * X 0 * thetaMu k) := by
  simp [psi]
theorem psi_X1 : psi k (X 1) = inMu k (C (z k) * X 1) * tMu k := by
  simp [psi]
theorem chi_X0 : chi k (X 0) = inNu k (C (z k) * X 0 * thetaNu k) := by
  simp [chi]
theorem chi_X1 : chi k (X 1) = inNu k (C (z k ^ 2) * X 1) * tNu k := by
  simp [chi]

theorem psi_C (c : k) : psi k (C c) = algebraMap k (Amu k) c := by simp [psi]
theorem chi_C (c : k) : chi k (C c) = algebraMap k (Anu k) c := by simp [chi]

theorem ZMu3 : (algebraMap k (Amu k) (z k)) ^ 3 = 1 := by rw [← map_pow, z3, map_one]
theorem ZNu3 : (algebraMap k (Anu k) (z k)) ^ 3 = 1 := by rw [← map_pow, z3, map_one]

theorem htMu' : (1 + inMu k (X 1) * (algebraMap k (Amu k) (z k) - 1)) * tMu k = 1 := by
  have h := htMu k
  simp only [thetaMu, map_add, map_mul, map_one, inMu_C, map_sub] at h
  exact h

theorem htNu' : (1 + inNu k (X 1) * ((algebraMap k (Anu k) (z k)) ^ 2 - 1)) * tNu k = 1 := by
  have h := htNu k
  simp only [thetaNu, map_add, map_mul, map_one, inNu_C, map_sub, map_pow] at h
  exact h

theorem psi_f1 : psi k (thetaNu k) = tMu k := by
  have hZ := ZMu3 k
  have ht := htMu' k
  simp only [thetaNu, map_add, map_mul, map_one, psi_X1, psi_C, inMu_C, map_sub, map_pow]
  set Z := algebraMap k (Amu k) (z k)
  set m := inMu k (X 1)
  set t := tMu k
  linear_combination (m * t) * hZ - ht

theorem psi_f2 : psi k (1 + X 1 * C (z k - 1)) = tMu k * inMu k (1 + X 1 * C (z k ^ 2 - 1)) := by
  have hZ := ZMu3 k
  have ht := htMu' k
  simp only [map_add, map_mul, map_one, psi_X1, psi_C, inMu_C, map_sub, map_pow]
  set Z := algebraMap k (Amu k) (z k)
  set m := inMu k (X 1)
  set t := tMu k
  linear_combination (-1 : Amu k) * ht

theorem psi_f3 : psi k (C 3 * X 1 - 1) = tMu k * inMu k (C (2 * z k + 1) * X 1 - 1) := by
  have ht := htMu' k
  simp only [map_add, map_mul, map_one, psi_X1, psi_C, inMu_C, map_sub, map_pow, map_ofNat]
  set Z := algebraMap k (Amu k) (z k)
  set m := inMu k (X 1)
  set t := tMu k
  linear_combination ht

theorem psi_f4 : psi k (C 3 * X 1 - 2) = tMu k * inMu k (C (z k + 2) * X 1 - 2) := by
  have ht := htMu' k
  simp only [map_add, map_mul, map_one, psi_X1, psi_C, inMu_C, map_sub, map_pow, map_ofNat]
  set Z := algebraMap k (Amu k) (z k)
  set m := inMu k (X 1)
  set t := tMu k
  linear_combination (2 : Amu k) * ht

theorem chi_f1 : chi k (thetaMu k) = tNu k := by
  have hW := ZNu3 k
  have hs := htNu' k
  simp only [thetaMu, map_add, map_mul, map_one, chi_X1, chi_C, inNu_C, map_sub, map_pow]
  set W := algebraMap k (Anu k) (z k)
  set m := inNu k (X 1)
  set s := tNu k
  linear_combination (m * s) * hW - hs

theorem chi_f2 : chi k (1 + X 1 * C (z k ^ 2 - 1)) = tNu k * inNu k (1 + X 1 * C (z k - 1)) := by
  have hW := ZNu3 k
  have hs := htNu' k
  simp only [map_add, map_mul, map_one, chi_X1, chi_C, inNu_C, map_sub, map_pow]
  set W := algebraMap k (Anu k) (z k)
  set m := inNu k (X 1)
  set s := tNu k
  linear_combination (m * s * W) * hW - hs

theorem chi_f3 : chi k (C (2 * z k + 1) * X 1 - 1) = tNu k * inNu k (C 3 * X 1 - 1) := by
  have hW := ZNu3 k
  have hs := htNu' k
  simp only [map_add, map_mul, map_one, chi_X1, chi_C, inNu_C, map_sub, map_pow, map_ofNat]
  set W := algebraMap k (Anu k) (z k)
  set m := inNu k (X 1)
  set s := tNu k
  linear_combination (2 * m * s) * hW + hs

theorem chi_f4 : chi k (C (z k + 2) * X 1 - 2) = tNu k * inNu k (C 3 * X 1 - 2) := by
  have hW := ZNu3 k
  have hs := htNu' k
  simp only [map_add, map_mul, map_one, chi_X1, chi_C, inNu_C, map_sub, map_pow, map_ofNat]
  set W := algebraMap k (Anu k) (z k)
  set m := inNu k (X 1)
  set s := tNu k
  linear_combination (m * s) * hW + (2 : Anu k) * hs

theorem tMu_unit : IsUnit (tMu k) := Units.isUnit _
theorem tNu_unit : IsUnit (tNu k) := Units.isUnit _

theorem psi_unit : IsUnit (psi k (fNu k)) := by
  unfold fNu
  rw [map_mul, map_mul, map_mul, psi_f1, psi_f2, psi_f3, psi_f4]
  exact (((tMu_unit k).mul ((tMu_unit k).mul (unitMu k _ (dMu2 k)))).mul
    ((tMu_unit k).mul (unitMu k _ (dMu3 k)))).mul ((tMu_unit k).mul (unitMu k _ (dMu4 k)))

theorem chi_unit : IsUnit (chi k (fMu k)) := by
  unfold fMu
  rw [map_mul, map_mul, map_mul, chi_f1, chi_f2, chi_f3, chi_f4]
  exact (((tNu_unit k).mul ((tNu_unit k).mul (unitNu k _ (dNu2 k)))).mul
    ((tNu_unit k).mul (unitNu k _ (dNu3 k)))).mul ((tNu_unit k).mul (unitNu k _ (dNu4 k)))

noncomputable def Phi : Anu k →ₐ[k] Amu k :=
  IsLocalization.Away.liftAlgHom (fNu k) (f := psi k) (psi_unit k)

noncomputable def Chi : Amu k →ₐ[k] Anu k :=
  IsLocalization.Away.liftAlgHom (fMu k) (f := chi k) (chi_unit k)

theorem Phi_in (p : MvPolynomial (Fin 2) k) : Phi k (inNu k p) = psi k p := by
  rw [Phi, IsLocalization.Away.liftAlgHom_apply, IsLocalization.Away.lift_eq]
  rfl

theorem Chi_in (p : MvPolynomial (Fin 2) k) : Chi k (inMu k p) = chi k p := by
  rw [Chi, IsLocalization.Away.liftAlgHom_apply, IsLocalization.Away.lift_eq]
  rfl

theorem Chi_tMu : Chi k (tMu k) = inNu k (thetaNu k) := by
  have h1 : Chi k (inMu k (thetaMu k) * tMu k) = 1 := by rw [htMu, map_one]
  rw [map_mul, Chi_in, chi_f1] at h1
  have h2 := htNu k
  linear_combination (inNu k (thetaNu k)) * h1 - (Chi k (tMu k)) * h2

theorem Phi_tNu : Phi k (tNu k) = inMu k (thetaMu k) := by
  have h1 : Phi k (inNu k (thetaNu k) * tNu k) = 1 := by rw [htNu, map_one]
  rw [map_mul, Phi_in, psi_f1] at h1
  have h2 := htMu k
  linear_combination (inMu k (thetaMu k)) * h1 - (Phi k (tNu k)) * h2

theorem comp1 : (Chi k).comp (Phi k) = AlgHom.id k (Anu k) := by
  apply IsLocalization.algHom_ext (Submonoid.powers (fNu k))
  apply MvPolynomial.algHom_ext
  intro i
  show Chi k (Phi k (inNu k (X i))) = inNu k (X i)
  have hW := ZNu3 k
  have hs := htNu k
  fin_cases i
  · simp only [Fin.zero_eta]
    rw [Phi_in, psi_X0, Chi_in, map_mul, map_mul, chi_C, chi_X0, chi_f1]
    simp only [map_mul, inNu_C, map_pow]
    linear_combination (inNu k (X 0) * inNu k (thetaNu k) * tNu k) * hW + (inNu k (X 0)) * hs
  · simp only [Fin.mk_one]
    rw [Phi_in, psi_X1, map_mul, Chi_in, Chi_tMu, map_mul, chi_C, chi_X1]
    simp only [map_mul, inNu_C, map_pow]
    linear_combination (inNu k (X 1) * inNu k (thetaNu k) * tNu k) * hW + (inNu k (X 1)) * hs

theorem comp2 : (Phi k).comp (Chi k) = AlgHom.id k (Amu k) := by
  apply IsLocalization.algHom_ext (Submonoid.powers (fMu k))
  apply MvPolynomial.algHom_ext
  intro i
  show Phi k (Chi k (inMu k (X i))) = inMu k (X i)
  have hZ := ZMu3 k
  have ht := htMu k
  fin_cases i
  · simp only [Fin.zero_eta]
    rw [Chi_in, chi_X0, Phi_in, map_mul, map_mul, psi_C, psi_X0, psi_f1]
    simp only [map_mul, inMu_C, map_pow]
    linear_combination (inMu k (X 0) * inMu k (thetaMu k) * tMu k) * hZ + (inMu k (X 0)) * ht
  · simp only [Fin.mk_one]
    rw [Chi_in, chi_X1, map_mul, Phi_in, Phi_tNu, map_mul, psi_C, psi_X1]
    simp only [map_mul, inMu_C, map_pow]
    linear_combination (inMu k (X 1) * inMu k (thetaMu k) * tMu k) * hZ + (inMu k (X 1)) * ht

end OMA.P_arxiv_2610_20146

open MvPolynomial OMA.S_arxiv_2610_20146 OMA.P_arxiv_2610_20146 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2610_20146.main := by
  intro k _ _
  refine ⟨AlgEquiv.ofAlgHom (Phi k) (Chi k) (comp2 k) (comp1 k), ?_, ?_, ?_, ?_, ?_, ?_⟩
  · show Phi k (inNu k (X 0)) = _
    rw [Phi_in, psi_X0]
  · show Phi k (inNu k (X 1)) * _ = _
    rw [Phi_in, psi_X1]
    linear_combination (inMu k (C (z k) * X 1)) * htMu k
  · show Phi k (inNu k (thetaNu k)) * _ = _
    rw [Phi_in, psi_f1, mul_comm]
    exact htMu k
  · show Chi k (inMu k (X 0)) = _
    rw [Chi_in, chi_X0]
  · show Chi k (inMu k (X 1)) * _ = _
    rw [Chi_in, chi_X1]
    linear_combination (inNu k (C (z k ^ 2) * X 1)) * htNu k
  · show Chi k (inMu k (thetaMu k)) * _ = _
    rw [Chi_in, chi_f1, mul_comm]
    exact htNu k
