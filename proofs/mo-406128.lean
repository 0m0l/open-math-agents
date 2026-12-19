import OMAStatements.S_mo_406128
import Mathlib.Algebra.MvPolynomial.Equiv
import Mathlib.RingTheory.Localization.Away.Basic
import Mathlib.Data.Rat.Defs
import Mathlib.Tactic.NormNum

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_406128.main) := by
  intro hmain
  rcases hmain ℚ (by norm_num) 2 (by norm_num) with ⟨g, hg0, hno⟩
  let fpoly : MvPolynomial (Fin 2) ℚ := 1 + MvPolynomial.X 0
  let h : MvPolynomial (Fin 2) ℚ := g * fpoly
  have hf0 : MvPolynomial.eval 0 fpoly = 1 := by
    simp [fpoly]
  have hh0 : MvPolynomial.eval 0 h ≠ 0 := by
    rw [map_mul, hf0, mul_one]
    exact hg0
  have hh_ne : h ≠ 0 := by
    intro h0
    rw [h0, map_zero] at hh0
    exact hh0 rfl
  have hle : Submonoid.powers h ≤ nonZeroDivisors (MvPolynomial (Fin 2) ℚ) := by
    intro x hx
    rcases hx with ⟨m, rfl⟩
    rw [mem_nonZeroDivisors_iff_ne_zero]
    exact pow_ne_zero m hh_ne
  have : IsDomain (Localization.Away h) :=
    IsLocalization.isDomain_localization hle
  let f : Localization.Away h := algebraMap (MvPolynomial (Fin 2) ℚ) (Localization.Away h) fpoly
  have hf_unit : IsUnit f := by
    have hunit_h : IsUnit (algebraMap (MvPolynomial (Fin 2) ℚ) (Localization.Away h) h) :=
      IsLocalization.Away.algebraMap_isUnit h
    have hmul : algebraMap (MvPolynomial (Fin 2) ℚ) (Localization.Away h) g * f =
        algebraMap (MvPolynomial (Fin 2) ℚ) (Localization.Away h) h := by
      simp [h, f, map_mul]
    rw [← hmul] at hunit_h
    exact isUnit_of_mul_isUnit_right hunit_h
  have hnot_dom := hno h hh0 (dvd_mul_right g fpoly) f hf_unit
  apply hnot_dom
  have hinj : Function.Injective (algebraMap (MvPolynomial (Fin 2) ℚ) (Localization.Away h)) :=
    IsLocalization.injective (Localization.Away h) hle
  have hnosq : ∀ (a b : Localization.Away h), a ^ 2 = f * b ^ 2 → a = 0 ∧ b = 0 := by
    intro a b hab
    rcases IsLocalization.surj (Submonoid.powers h) a with ⟨⟨p₁, s₁⟩, ha⟩
    rcases IsLocalization.surj (Submonoid.powers h) b with ⟨⟨p₂, s₂⟩, hb⟩
    let s : Submonoid.powers h := s₁ * s₂
    let p : MvPolynomial (Fin 2) ℚ := p₁ * s₂.1
    let q : MvPolynomial (Fin 2) ℚ := p₂ * s₁.1
    have hap : a * algebraMap _ (Localization.Away h) s.1 = algebraMap _ _ p := by
      calc a * algebraMap _ (Localization.Away h) (s₁.1 * s₂.1)
          = (a * algebraMap _ _ s₁.1) * algebraMap _ _ s₂.1 := by rw [map_mul, mul_assoc]
        _ = algebraMap _ _ p₁ * algebraMap _ _ s₂.1 := by rw [ha]
        _ = algebraMap _ _ p := by rw [← map_mul]
    have hbq : b * algebraMap _ (Localization.Away h) s.1 = algebraMap _ _ q := by
      calc b * algebraMap _ (Localization.Away h) (s₁.1 * s₂.1)
          = (b * algebraMap _ _ s₂.1) * algebraMap _ _ s₁.1 := by rw [map_mul]; ring
        _ = algebraMap _ _ p₂ * algebraMap _ _ s₁.1 := by rw [hb]
        _ = algebraMap _ _ q := by rw [← map_mul]
    have hpeq : p ^ 2 = fpoly * q ^ 2 := by
      apply hinj
      calc algebraMap _ (Localization.Away h) (p ^ 2)
          = (algebraMap _ (Localization.Away h) p) ^ 2 := by rw [map_pow]
        _ = (a * algebraMap _ _ s.1) ^ 2 := by rw [hap]
        _ = a ^ 2 * (algebraMap _ _ s.1) ^ 2 := by ring
        _ = (f * b ^ 2) * (algebraMap _ _ s.1) ^ 2 := by rw [hab]
        _ = f * (b * algebraMap _ _ s.1) ^ 2 := by ring
        _ = f * (algebraMap _ _ q) ^ 2 := by rw [hbq]
        _ = algebraMap _ (Localization.Away h) (fpoly * q ^ 2) := by
              simp [f, map_mul, map_pow]
    have hq0 : q = 0 := by
      by_contra hqne
      let e := MvPolynomial.finSuccEquiv ℚ 1
      let P : Polynomial (MvPolynomial (Fin 1) ℚ) := e p
      let Q : Polynomial (MvPolynomial (Fin 1) ℚ) := e q
      have hQne : Q ≠ 0 := by
        intro hQ0
        exact hqne (e.injective (by simpa [Q] using hQ0))
      have he_fpoly : e fpoly = Polynomial.C 1 + Polynomial.X := by
        simp [e, fpoly, map_add, map_one, MvPolynomial.finSuccEquiv_X_zero]
      have hPQ : P ^ 2 = (Polynomial.C 1 + Polynomial.X) * Q ^ 2 := by
        have h1 := congrArg e hpeq
        simpa [P, Q, he_fpoly, map_mul, map_pow] using h1
      have hlin_ne : (Polynomial.C (1 : MvPolynomial (Fin 1) ℚ) + Polynomial.X) ≠ 0 := by
        intro h0
        have hcoeff := congrArg (fun r => r.coeff 1) h0
        simp [Polynomial.coeff_one] at hcoeff
      have hPne : P ≠ 0 := by
        intro hP0
        rw [hP0, zero_pow (by norm_num)] at hPQ
        have hmul0 := mul_eq_zero.mp hPQ.symm
        rcases hmul0 with h1 | h2
        · exact hlin_ne h1
        · exact hQne ((mul_eq_zero.mp (by simpa [sq] using h2)).elim id id)
      have hdeg_lin : (Polynomial.C (1 : MvPolynomial (Fin 1) ℚ) + Polynomial.X).natDegree = 1 := by
        rw [add_comm]
        exact Polynomial.natDegree_X_add_C 1
      have hdeg_lhs : (P ^ 2).natDegree = 2 * P.natDegree := by
        rw [Polynomial.natDegree_pow]
      have hdeg_rhs : ((Polynomial.C (1 : MvPolynomial (Fin 1) ℚ) + Polynomial.X) * Q ^ 2).natDegree =
          1 + 2 * Q.natDegree := by
        rw [Polynomial.natDegree_mul hlin_ne (pow_ne_zero 2 hQne), hdeg_lin, Polynomial.natDegree_pow]
      have hdeg_eq : 2 * P.natDegree = 1 + 2 * Q.natDegree := by
        rw [← hdeg_lhs, ← hdeg_rhs, hPQ]
      omega
    have hp0 : p = 0 := by
      rw [hq0, zero_pow (by norm_num), mul_zero] at hpeq
      exact (mul_eq_zero.mp (by simpa [sq] using hpeq)).elim id id
    have hs_unit : IsUnit (algebraMap (MvPolynomial (Fin 2) ℚ) (Localization.Away h) s.1) :=
      IsLocalization.map_units (Localization.Away h) s
    have ha0 : a = 0 := by
      rw [hp0, map_zero] at hap
      exact (hs_unit.mul_left_eq_zero).mp hap
    have hb0 : b = 0 := by
      rw [hq0, map_zero] at hbq
      exact (hs_unit.mul_left_eq_zero).mp hbq
    exact ⟨ha0, hb0⟩
  have : Nontrivial (OMA.S_mo_406128.QuadCover (Localization.Away h) f) := by
    refine ⟨⟨⟨0, 0⟩, ⟨1, 0⟩, ?_⟩⟩
    intro h01
    have hre := congrArg OMA.S_mo_406128.QuadCover.re h01
    exact zero_ne_one hre
  have : NoZeroDivisors (OMA.S_mo_406128.QuadCover (Localization.Away h) f) := by
    constructor
    intro x y hxy
    by_contra hne
    push Not at hne
    rcases hne with ⟨hx, hy⟩
    let N : OMA.S_mo_406128.QuadCover (Localization.Away h) f → Localization.Away h :=
      fun z => z.re ^ 2 - f * z.im ^ 2
    have hN_mul : N (x * y) = N x * N y := by
      change (x.re * y.re + f * x.im * y.im) ^ 2 - f * (x.re * y.im + x.im * y.re) ^ 2 =
        (x.re ^ 2 - f * x.im ^ 2) * (y.re ^ 2 - f * y.im ^ 2)
      ring
    have hN_ne : ∀ z : OMA.S_mo_406128.QuadCover (Localization.Away h) f, z ≠ 0 → N z ≠ 0 := by
      intro z hz hNz
      have heq : z.re ^ 2 = f * z.im ^ 2 := sub_eq_zero.mp hNz
      rcases hnosq z.re z.im heq with ⟨hre, him⟩
      apply hz
      cases z
      simp only at hre him
      subst hre; subst him; rfl
    have hNxy : N (x * y) = 0 := by
      rw [hxy]
      change (0 : Localization.Away h) ^ 2 - f * 0 ^ 2 = 0
      ring
    rw [hN_mul] at hNxy
    rcases mul_eq_zero.mp hNxy with hNx | hNy
    · exact hN_ne x hx hNx
    · exact hN_ne y hy hNy
  exact NoZeroDivisors.to_isDomain _
