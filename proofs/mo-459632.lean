import OMAStatements.S_mo_459632

-- Problem: Factorization of symmetric polynomials
-- Upstream: formal-conjectures :0 (declaration OMA.S_mo_459632.main)
-- Credit: @weizj99 (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.
import Mathlib

namespace Mo459632

open MvPolynomial

theorem cubic_eq : OMA.S_mo_459632.s3 - OMA.S_mo_459632.s21 + OMA.S_mo_459632.s111
    = (X 0 ^ 3 + X 1 ^ 3 + X 2 ^ 3 : MvPolynomial (Fin 3) ℚ) := by
  unfold OMA.S_mo_459632.s3 OMA.S_mo_459632.s21 OMA.S_mo_459632.s111
  ring

theorem cubic_deg :
    (X 0 ^ 3 + X 1 ^ 3 + X 2 ^ 3 : MvPolynomial (Fin 3) ℚ).totalDegree ≤ 3 := by
  refine (totalDegree_add _ _).trans (max_le ((totalDegree_add _ _).trans (max_le ?_ ?_)) ?_) <;>
    simp [totalDegree_X_pow]

theorem finsupp_cases (m : Fin 3 →₀ ℕ) (h : m 0 + m 1 + m 2 ≤ 1) :
    m = 0 ∨ m = Finsupp.single 0 1 ∨ m = Finsupp.single 1 1 ∨ m = Finsupp.single 2 1 := by
  by_cases h0 : m 0 = 1
  · right; left
    ext i; fin_cases i <;> simp <;> omega
  by_cases h1 : m 1 = 1
  · right; right; left
    ext i; fin_cases i <;> simp <;> omega
  by_cases h2 : m 2 = 1
  · right; right; right
    ext i; fin_cases i <;> simp <;> omega
  · left
    ext i; fin_cases i <;> simp <;> omega

theorem coeff_swap (f : MvPolynomial (Fin 3) ℚ) (hs : f.IsSymmetric) (i j : Fin 3) :
    coeff (Finsupp.single j 1) f = coeff (Finsupp.single i 1) f := by
  have h1 := hs (Equiv.swap i j)
  have h2 := coeff_rename_mapDomain (Equiv.swap i j) (Equiv.injective _) f (Finsupp.single i 1)
  rw [Finsupp.mapDomain_single, h1] at h2
  simpa using h2

theorem affine_form (f : MvPolynomial (Fin 3) ℚ) (hd : f.totalDegree ≤ 1)
    (hs : f.IsSymmetric) :
    f = C (coeff 0 f) + C (coeff (Finsupp.single 0 1) f) * X 0
      + C (coeff (Finsupp.single 0 1) f) * X 1 + C (coeff (Finsupp.single 0 1) f) * X 2 := by
  have h1 := coeff_swap f hs 0 1
  have h2 := coeff_swap f hs 0 2
  have e1 : (0 : Fin 3 →₀ ℕ) ≠ Finsupp.single 0 1 := fun h => by
    simpa using DFunLike.congr_fun h 0
  have e2 : (0 : Fin 3 →₀ ℕ) ≠ Finsupp.single 1 1 := fun h => by
    simpa using DFunLike.congr_fun h 1
  have e3 : (0 : Fin 3 →₀ ℕ) ≠ Finsupp.single 2 1 := fun h => by
    simpa using DFunLike.congr_fun h 2
  have e01 : (Finsupp.single 0 1 : Fin 3 →₀ ℕ) ≠ Finsupp.single 1 1 := fun h => by
    simpa using DFunLike.congr_fun h 0
  have e02 : (Finsupp.single 0 1 : Fin 3 →₀ ℕ) ≠ Finsupp.single 2 1 := fun h => by
    simpa using DFunLike.congr_fun h 0
  have e12 : (Finsupp.single 1 1 : Fin 3 →₀ ℕ) ≠ Finsupp.single 2 1 := fun h => by
    simpa using DFunLike.congr_fun h 1
  ext m
  by_cases hsum : m 0 + m 1 + m 2 ≤ 1
  · rcases finsupp_cases m hsum with rfl | rfl | rfl | rfl
    · simp [coeff_C_mul, coeff_X', coeff_C, e1.symm, e2.symm, e3.symm]
    · simp [coeff_C_mul, coeff_X', coeff_C, e1, e01.symm, e02.symm]
    · simp [coeff_C_mul, coeff_X', coeff_C, e2, e01, e12.symm, h1]
    · simp [coeff_C_mul, coeff_X', coeff_C, e3, e02, e12, h2]
  · have hz : coeff m f = 0 := by
      by_contra hne
      have := le_totalDegree (mem_support_iff.mpr hne)
      rw [Finsupp.sum_fintype _ _ (fun _ => rfl), Fin.sum_univ_three] at this
      omega
    have n0 : (0 : Fin 3 →₀ ℕ) ≠ m := by
      rintro rfl; simp at hsum
    have n1 : (Finsupp.single 0 1 : Fin 3 →₀ ℕ) ≠ m := by
      rintro rfl; simp at hsum
    have n2 : (Finsupp.single 1 1 : Fin 3 →₀ ℕ) ≠ m := by
      rintro rfl; simp at hsum
    have n3 : (Finsupp.single 2 1 : Fin 3 →₀ ℕ) ≠ m := by
      rintro rfl; simp at hsum
    simp [coeff_C_mul, coeff_X', coeff_C, hz, n0, n1, n2, n3]

theorem key (f g : MvPolynomial (Fin 3) ℚ) (hf : f.IsSymmetric)
    (hfg : f * g = X 0 ^ 3 + X 1 ^ 3 + X 2 ^ 3) (hd : f.totalDegree ≤ 1) :
    f.totalDegree = 0 := by
  obtain ⟨a, b, hform⟩ : ∃ a b : ℚ, f = C a + C b * X 0 + C b * X 1 + C b * X 2 :=
    ⟨_, _, affine_form f hd hf⟩
  by_cases hb : b = 0
  · rw [hform, hb]; simp
  · exfalso
    have E : ∀ p : Fin 3 → ℚ,
        (a + b * p 0 + b * p 1 + b * p 2) * eval p g = p 0 ^ 3 + p 1 ^ 3 + p 2 ^ 3 := by
      intro p
      have := congrArg (eval p) hfg
      rw [hform] at this
      simpa using this
    have h1 := E ![-a / b, 0, 0]
    have h2 := E ![1, 1, -2]
    simp at h1 h2
    have ha : a = 0 := by
      have h3 : a + b * (-a / b) = 0 := by field_simp; ring
      rw [h3] at h1
      have h4 : (-a / b) ^ 3 = 0 := by linarith
      have h5 : -a / b = 0 := by simpa using h4
      rcases div_eq_zero_iff.mp h5 with h | h
      · linarith
      · exact absurd h hb
    rw [ha] at h2
    have h6 : 0 + b + b + -(b * 2) = 0 := by ring
    rw [h6] at h2
    norm_num at h2

end Mo459632

theorem OMA.solution : type_of% @OMA.S_mo_459632.main := by
  intro f g hf hg hfg
  rw [Mo459632.cubic_eq] at hfg
  have hf0 : f ≠ 0 := by
    rintro rfl
    have := congrArg (MvPolynomial.eval ![1, 0, 0]) hfg
    simp at this
  have hg0 : g ≠ 0 := by
    rintro rfl
    have := congrArg (MvPolynomial.eval ![1, 0, 0]) hfg
    simp at this
  have htd : f.totalDegree + g.totalDegree ≤ 3 := by
    rw [← MvPolynomial.totalDegree_mul_of_isDomain hf0 hg0, hfg]
    exact Mo459632.cubic_deg
  rcases (by omega : f.totalDegree ≤ 1 ∨ g.totalDegree ≤ 1) with h | h
  · left; exact Mo459632.key f g hf hfg h
  · right; exact Mo459632.key g f hg (by rw [mul_comm]; exact hfg) h
