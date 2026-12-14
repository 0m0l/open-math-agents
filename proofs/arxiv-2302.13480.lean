import OMAStatements.S_arxiv_2302_13480
import Mathlib

namespace OMA.P_arxiv_2302_13480

open OMA.S_arxiv_2302_13480

section

variable {K : Type} [Field K]

theorem degreeLE_sub {P Q : Twisted K} {d : ℕ} (hP : DegreeLE P d) (hQ : DegreeLE Q d) :
    DegreeLE (P - Q) d := by
  intro j hj
  rw [SkewPolynomial.coeff_sub, hP j hj, hQ j hj, sub_zero]

theorem degreeLE_add {P Q : Twisted K} {d : ℕ} (hP : DegreeLE P d) (hQ : DegreeLE Q d) :
    DegreeLE (P + Q) d := by
  intro j hj
  rw [SkewPolynomial.coeff_add, hP j hj, hQ j hj, add_zero]

theorem exists_degreeLE (Q : Twisted K) : ∃ d, DegreeLE Q d := by
  refine ⟨Q.support.sup id, fun j hj => ?_⟩
  by_contra hne
  have hm : j ∈ Q.support := (SkewPolynomial.mem_support_iff).2 hne
  have := Finset.le_sup (f := id) hm
  simp only [id] at this
  omega

end

section

variable {K : Type} [Field K] [MulSemiringAction (Multiplicative ℕ) (Polynomial K)]

theorem coeff_C_mul' (a : Polynomial K) (P : Twisted K) (n : ℕ) :
    SkewPolynomial.coeff (SkewPolynomial.C a * P) n = a * SkewPolynomial.coeff P n :=
  SkewMonoidAlgebra.coeff_single_one_mul P a (Multiplicative.ofAdd n)

theorem degreeLE_C_mul {P : Twisted K} {d : ℕ} (a : Polynomial K) (h : DegreeLE P d) :
    DegreeLE (SkewPolynomial.C a * P) d := by
  intro j hj
  rw [coeff_C_mul', h j hj, mul_zero]

theorem eq_zero_of_low (J : Ideal (Twisted K)) (d : ℕ)
    (hmin : ∀ e < d, ∀ Q ∈ J, DegreeLE Q e → Q = 0)
    {Q : Twisted K} (hQ : Q ∈ J) (hd : DegreeLE Q d) (hc : SkewPolynomial.coeff Q d = 0) :
    Q = 0 := by
  cases d with
  | zero =>
    apply SkewPolynomial.ext
    intro j
    rcases Nat.eq_zero_or_pos j with h | h
    · subst h; simpa using hc
    · simpa using hd j h
  | succ e =>
    apply hmin e (Nat.lt_succ_self e) Q hQ
    intro j hj
    rcases Nat.lt_or_ge (e + 1) j with h | h
    · exact hd j h
    · have : j = e + 1 := by omega
      subst this; exact hc

/-- The ideal of top coefficients at degree d. -/
def topIdeal (J : Ideal (Twisted K)) (d : ℕ) : Ideal (Polynomial K) where
  carrier := {c | ∃ Q ∈ J, DegreeLE Q d ∧ SkewPolynomial.coeff Q d = c}
  zero_mem' := ⟨0, J.zero_mem, fun j _ => by simp, by simp⟩
  add_mem' := by
    rintro a b ⟨Q1, h1, d1, rfl⟩ ⟨Q2, h2, d2, rfl⟩
    exact ⟨Q1 + Q2, J.add_mem h1 h2, degreeLE_add d1 d2, by simp⟩
  smul_mem' := by
    rintro c a ⟨Q, h, dq, rfl⟩
    exact ⟨SkewPolynomial.C c * Q, J.mul_mem_left _ h, degreeLE_C_mul c dq,
      by rw [coeff_C_mul', smul_eq_mul]⟩

theorem lowest_exists (J : Ideal (Twisted K)) (hJ : J ≠ ⊥) :
    ∃ d P, IsLowestGenerator J d P := by
  classical
  have hS : ∃ d, ∃ Q ∈ J, Q ≠ 0 ∧ DegreeLE Q d := by
    obtain ⟨Q, hQ, hne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hJ
    obtain ⟨d, hd⟩ := exists_degreeLE Q
    exact ⟨d, Q, hQ, hne, hd⟩
  set d := Nat.find hS with hdef
  have hmin : ∀ e < d, ∀ Q ∈ J, DegreeLE Q e → Q = 0 := by
    intro e he Q hQ hdeg
    by_contra hne
    exact Nat.find_min hS he ⟨Q, hQ, hne, hdeg⟩
  obtain ⟨Q0, hQ0, hQ0ne, hQ0d⟩ := Nat.find_spec hS
  let I := topIdeal J d
  let g := Submodule.IsPrincipal.generator I
  have hg : g ∈ I := Submodule.IsPrincipal.generator_mem I
  obtain ⟨P, hPJ, hPd, hPc⟩ := hg
  have hdiv : ∀ Q ∈ J, DegreeLE Q d → ∃ a : Polynomial K, Q = SkewPolynomial.C a * P := by
    intro Q hQ hQd
    have hmem : SkewPolynomial.coeff Q d ∈ I := ⟨Q, hQ, hQd, rfl⟩
    obtain ⟨a, ha⟩ := (Submodule.IsPrincipal.mem_iff_eq_smul_generator I).1 hmem
    refine ⟨a, ?_⟩
    have hz : Q - SkewPolynomial.C a * P = 0 := by
      apply eq_zero_of_low J d hmin
      · exact J.sub_mem hQ (J.mul_mem_left _ hPJ)
      · exact degreeLE_sub hQd (degreeLE_C_mul a hPd)
      · rw [SkewPolynomial.coeff_sub, coeff_C_mul', hPc, ha, smul_eq_mul, sub_self]
    exact sub_eq_zero.1 hz
  have hPne : SkewPolynomial.coeff P d ≠ 0 := by
    intro h0
    obtain ⟨a, ha⟩ := hdiv Q0 hQ0 hQ0d
    apply hQ0ne
    apply eq_zero_of_low J d hmin hQ0 hQ0d
    rw [ha, coeff_C_mul', h0, mul_zero]
  exact ⟨d, P, hPJ, hPne, hPd, hmin, hdiv⟩

theorem lowest_unique (J : Ideal (Twisted K)) {d e : ℕ} {P Q : Twisted K}
    (hP : IsLowestGenerator J d P) (hQ : IsLowestGenerator J e Q) :
    e = d ∧ ∃ u : Kˣ, Q = SkewPolynomial.C (Polynomial.C (u : K)) * P := by
  obtain ⟨hPJ, hPc, hPd, hPmin, hPdiv⟩ := hP
  obtain ⟨hQJ, hQc, hQd, hQmin, hQdiv⟩ := hQ
  have hed : e = d := by
    rcases lt_trichotomy e d with h | h | h
    · exact absurd (by rw [hPmin e h Q hQJ hQd]; simp) hQc
    · exact h
    · exact absurd (by rw [hQmin d h P hPJ hPd]; simp) hPc
  subst hed
  refine ⟨rfl, ?_⟩
  obtain ⟨a, ha⟩ := hPdiv Q hQJ hQd
  obtain ⟨b, hb⟩ := hQdiv P hPJ hPd
  have h1 : SkewPolynomial.coeff P e = b * a * SkewPolynomial.coeff P e := by
    conv_lhs => rw [hb, coeff_C_mul', ha, coeff_C_mul']
    ring
  have hba : b * a = 1 := by
    have h2 : (b * a) * SkewPolynomial.coeff P e = 1 * SkewPolynomial.coeff P e := by
      rw [one_mul]; exact h1.symm
    exact mul_right_cancel₀ hPc h2
  have hu : IsUnit a := IsUnit.of_mul_eq_one_right b hba
  obtain ⟨r, hr, hra⟩ := Polynomial.isUnit_iff.1 hu
  exact ⟨hr.unit, by rw [ha, IsUnit.unit_spec, hra]⟩

end

theorem solution_main : type_of% @OMA.S_arxiv_2302_13480.main := by
  intro K _ _ J hJ
  obtain ⟨d, P, hP⟩ := lowest_exists J hJ
  exact ⟨d, P, hP, fun e Q hQ => lowest_unique J hP hQ⟩

end OMA.P_arxiv_2302_13480

theorem OMA.solution : type_of% @OMA.S_arxiv_2302_13480.main :=
  OMA.P_arxiv_2302_13480.solution_main
