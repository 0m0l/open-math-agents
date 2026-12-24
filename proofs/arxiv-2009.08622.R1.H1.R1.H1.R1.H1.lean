import OMAReductions.R_arxiv_2009_08622_R1_H1_R1_H1_R1
import Mathlib

-- Credit: @bigdegenenergy

namespace OMA.P_arxiv_2009_08622_R1_H1_R1_H1_R1_H1

open Polynomial WeierstrassCurve.Affine

variable {F : Type*} [Field F]

theorem adjoin_repr (A B : F) (s : AdjoinRoot (X ^ 3 + C A * X + C B : F[X])) :
    ∃ a b c : F, s = AdjoinRoot.mk (X ^ 3 + C A * X + C B : F[X]) (C a + C b * X + C c * X ^ 2) := by
  obtain ⟨p, rfl⟩ := AdjoinRoot.mk_surjective s
  have hg : (X ^ 3 + C A * X + C B : F[X]).Monic := by monicity!
  have hdeg : (X ^ 3 + C A * X + C B : F[X]).degree = 3 := by compute_degree!
  set q := p %ₘ (X ^ 3 + C A * X + C B : F[X]) with hqdef
  have hq : AdjoinRoot.mk (X ^ 3 + C A * X + C B : F[X]) p =
      AdjoinRoot.mk (X ^ 3 + C A * X + C B : F[X]) q := by
    rw [AdjoinRoot.mk_eq_mk, hqdef, modByMonic_eq_sub_mul_div p (X ^ 3 + C A * X + C B : F[X])]
    exact ⟨p /ₘ (X ^ 3 + C A * X + C B : F[X]), by ring⟩
  have hqd : q.degree < 3 := hdeg ▸ degree_modByMonic_lt p hg
  refine ⟨q.coeff 0, q.coeff 1, q.coeff 2, ?_⟩
  rw [hq]
  congr 1
  ext n
  rcases n with _ | _ | _ | n
  · simp
  · simp
  · simp [coeff_X]
  · have h3 : q.coeff (n + 3) = 0 := by
      apply coeff_eq_zero_of_degree_lt
      refine lt_of_lt_of_le hqd ?_
      exact_mod_cast (by omega : 3 ≤ n + 3)
    simp only [show n + 1 + 1 + 1 = n + 3 by omega, h3]
    simp [coeff_X, coeff_C, coeff_X_pow]

theorem sq_coeffs (A B x a b c : F)
    (h : AdjoinRoot.mk (X ^ 3 + C A * X + C B : F[X]) (C x - X) =
      AdjoinRoot.mk (X ^ 3 + C A * X + C B : F[X]) ((C a + C b * X + C c * X ^ 2) ^ 2)) :
    a ^ 2 - 2 * B * b * c = x ∧ 2 * a * b - 2 * A * b * c - B * c ^ 2 = -1 ∧
      b ^ 2 + 2 * a * c - A * c ^ 2 = 0 := by
  rw [AdjoinRoot.mk_eq_mk] at h
  set r : F[X] := C (b ^ 2 + 2 * a * c - A * c ^ 2) * X ^ 2 +
    C (2 * a * b - 2 * A * b * c - B * c ^ 2 + 1) * X + C (a ^ 2 - 2 * B * b * c - x) with hrdef
  have hr : (C x - X) - (C a + C b * X + C c * X ^ 2) ^ 2 =
      -((X ^ 3 + C A * X + C B) * (C (c ^ 2) * X + C (2 * b * c)) + r) := by
    simp only [hrdef, map_add, map_sub, map_mul, map_pow, map_ofNat, map_one]
    ring
  rw [hr, dvd_neg] at h
  have h2 : (X ^ 3 + C A * X + C B : F[X]) ∣ r := (dvd_add_right (dvd_mul_right _ _)).mp h
  have hr0 : r = 0 := by
    apply Polynomial.eq_zero_of_dvd_of_natDegree_lt h2
    have h4 : r.natDegree ≤ 2 := by rw [hrdef]; compute_degree
    have h5 : (X ^ 3 + C A * X + C B : F[X]).natDegree = 3 := by compute_degree!
    omega
  have e0 := congrArg (coeff · 0) hr0
  have e1 := congrArg (coeff · 1) hr0
  have e2 := congrArg (coeff · 2) hr0
  simp only [hrdef, coeff_add, coeff_C_mul, coeff_X_pow, coeff_X, coeff_C, coeff_zero] at e0 e1 e2
  norm_num at e0 e1 e2
  exact ⟨by linear_combination e0, by linear_combination e1, by linear_combination e2⟩

theorem halve [DecidableEq F] (W : WeierstrassCurve.Affine F) (ha1 : W.a₁ = 0) (ha2 : W.a₂ = 0)
    (ha3 : W.a₃ = 0) (hΔ : W.Δ ≠ 0) (h2 : (2 : F) ≠ 0)
    (x y : F) (h : W.Nonsingular x y)
    (s : AdjoinRoot (X ^ 3 + C W.a₄ * X + C W.a₆ : F[X]))
    (hs : AdjoinRoot.of _ x - AdjoinRoot.root _ = s ^ 2) :
    ∃ Q : W.Point, 2 • Q = Point.some x y h := by
  obtain ⟨a, b, c, rfl⟩ := adjoin_repr _ _ s
  have hs' : AdjoinRoot.mk (X ^ 3 + C W.a₄ * X + C W.a₆ : F[X]) (C x - X) =
      AdjoinRoot.mk (X ^ 3 + C W.a₄ * X + C W.a₆ : F[X]) ((C a + C b * X + C c * X ^ 2) ^ 2) := by
    rw [map_sub, AdjoinRoot.mk_X, map_pow]
    exact hs
  obtain ⟨E0, E1, E2⟩ := sq_coeffs _ _ _ _ _ _ hs'
  have hc : c ≠ 0 := by
    intro hc
    subst hc
    have hb2 : b ^ 2 = 0 := by linear_combination E2
    have hb : b = 0 := pow_eq_zero_iff (by norm_num) |>.mp hb2
    subst hb
    norm_num at E1
  have hA : W.a₄ = (b ^ 2 + 2 * a * c) / c ^ 2 := by
    rw [eq_div_iff (pow_ne_zero 2 hc)]; linear_combination -E2
  have hB : W.a₆ = (2 * a * b - 2 * W.a₄ * b * c + 1) / c ^ 2 := by
    rw [eq_div_iff (pow_ne_zero 2 hc)]; linear_combination -E1
  subst E0
  have hQe : W.Equation (b / c) (-1 / c) := by
    rw [equation_iff, ha1, ha2, ha3, hB, hA]
    field_simp
    ring
  have hQ : W.Nonsingular (b / c) (-1 / c) := (equation_iff_nonsingular_of_Δ_ne_zero hΔ).mp hQe
  have hyne : (-1 / c) ≠ W.negY (b / c) (-1 / c) := by
    intro hh
    rw [negY, ha1, ha3] at hh
    have h3 : (2 : F) * (1 / c) = 0 := by linear_combination -hh
    rcases mul_eq_zero.mp h3 with h4 | h4
    · exact h2 h4
    · exact one_div_ne_zero hc h4
  have hX : W.addX (b / c) (b / c) (W.slope (b / c) (b / c) (-1 / c) (-1 / c)) =
      a ^ 2 - 2 * W.a₆ * b * c := by
    rw [slope_of_Y_ne rfl hyne]
    simp only [addX, negY, ha1, ha2, ha3]
    have h4 : (4 : F) ≠ 0 := by
      have h22 := mul_ne_zero h2 h2
      norm_num at h22
      exact h22
    rw [hB, hA]
    field_simp
    have h4' : (4 : F)⁻¹ * 4 = 1 := inv_mul_cancel₀ h4
    linear_combination (4 * b ^ 2 * c * a + 4 * b ^ 4 + c ^ 2 * a ^ 2) * h4'
  have hadd := nonsingular_add hQ hQ (fun hxy => hyne hxy.right)
  have key : 2 • Point.some _ _ hQ = Point.some _ _ hadd := by
    rw [two_nsmul, Point.add_self_of_Y_ne hyne]
  rcases Y_eq_of_X_eq hadd.1 h.1 hX with hY | hY
  · refine ⟨Point.some _ _ hQ, ?_⟩
    rw [key]
    simp only [Point.some.injEq]
    exact ⟨hX, hY⟩
  · refine ⟨-Point.some _ _ hQ, ?_⟩
    rw [smul_neg, key, Point.neg_some]
    simp only [Point.some.injEq]
    refine ⟨hX, ?_⟩
    rw [hY, hX, negY_negY]

theorem unit_of_eq (W : WeierstrassCurve.Affine F) (ha1 : W.a₁ = 0) (ha2 : W.a₂ = 0)
    (ha3 : W.a₃ = 0) (x y : F) (h : W.Equation x y) (hy : y ≠ 0) :
    IsUnit (AdjoinRoot.of (X ^ 3 + C W.a₄ * X + C W.a₆ : F[X]) x -
      AdjoinRoot.root (X ^ 3 + C W.a₄ * X + C W.a₆ : F[X])) := by
  obtain ⟨q, hq⟩ := X_sub_C_dvd_sub_C_eval (a := x) (p := (X ^ 3 + C W.a₄ * X + C W.a₆ : F[X]))
  have hm := congrArg (AdjoinRoot.mk (X ^ 3 + C W.a₄ * X + C W.a₆ : F[X])) hq
  rw [map_sub, AdjoinRoot.mk_self, map_mul, map_sub, AdjoinRoot.mk_X] at hm
  have he : (X ^ 3 + C W.a₄ * X + C W.a₆ : F[X]).eval x = y ^ 2 := by
    rw [equation_iff, ha1, ha2, ha3] at h
    simp only [eval_add, eval_mul, eval_pow, eval_X, eval_C]
    linear_combination -h
  rw [he] at hm
  have hu : IsUnit (AdjoinRoot.of (X ^ 3 + C W.a₄ * X + C W.a₆ : F[X]) (y ^ 2)) :=
    (Ne.isUnit (pow_ne_zero 2 hy)).map _
  have hm' : (AdjoinRoot.of (X ^ 3 + C W.a₄ * X + C W.a₆ : F[X]) x -
      AdjoinRoot.root (X ^ 3 + C W.a₄ * X + C W.a₆ : F[X])) *
        AdjoinRoot.mk (X ^ 3 + C W.a₄ * X + C W.a₆ : F[X]) q =
      AdjoinRoot.of (X ^ 3 + C W.a₄ * X + C W.a₆ : F[X]) (y ^ 2) := by
    simp only [AdjoinRoot.mk_C] at hm
    linear_combination hm
  rw [← hm'] at hu
  exact isUnit_of_mul_isUnit_left hu

theorem sum_sq [DecidableEq F] (W : WeierstrassCurve.Affine F) (ha1 : W.a₁ = 0) (ha2 : W.a₂ = 0)
    (ha3 : W.a₃ = 0) (x₁ y₁ x₂ y₂ : F) (h₁ : W.Equation x₁ y₁) (h₂ : W.Equation x₂ y₂)
    (hy₁ : y₁ ≠ 0) (hy₂ : y₂ ≠ 0) (hxy : ¬(x₁ = x₂ ∧ y₁ = W.negY x₂ y₂))
    (w : AdjoinRoot (X ^ 3 + C W.a₄ * X + C W.a₆ : F[X]))
    (hw : AdjoinRoot.of _ x₁ - AdjoinRoot.root _ = (AdjoinRoot.of _ x₂ - AdjoinRoot.root _) * w ^ 2) :
    ∃ s : AdjoinRoot (X ^ 3 + C W.a₄ * X + C W.a₆ : F[X]),
      AdjoinRoot.of _ (W.addX x₁ x₂ (W.slope x₁ x₂ y₁ y₂)) - AdjoinRoot.root _ = s ^ 2 := by
  have hp := addPolynomial_slope h₁ h₂ hxy
  have hl : W.addPolynomial x₁ y₁ (W.slope x₁ x₂ y₁ y₂) =
      (linePolynomial x₁ y₁ (W.slope x₁ x₂ y₁ y₂)) ^ 2 - (X ^ 3 + C W.a₄ * X + C W.a₆ : F[X]) := by
    rw [addPolynomial, WeierstrassCurve.Affine.polynomial, ha1, ha2, ha3]
    simp only [eval_add, eval_sub, eval_mul, eval_pow, eval_X, eval_C, map_zero]
    ring
  rw [hl] at hp
  have hm := congrArg (AdjoinRoot.mk (X ^ 3 + C W.a₄ * X + C W.a₆ : F[X])) hp
  simp only [map_sub, map_neg, map_mul, map_pow, AdjoinRoot.mk_self, AdjoinRoot.mk_X,
    AdjoinRoot.mk_C] at hm
  have hu₁ := unit_of_eq W ha1 ha2 ha3 x₁ y₁ h₁ hy₁
  have hu₂ := unit_of_eq W ha1 ha2 ha3 x₂ y₂ h₂ hy₂
  rw [hw] at hu₁
  have hw2 : IsUnit (w ^ 2) := isUnit_of_mul_isUnit_right hu₁
  have hwu : IsUnit w := (isUnit_pow_iff (by norm_num)).mp hw2
  obtain ⟨v, hv⟩ := (hu₂.mul hwu).exists_right_inv
  refine ⟨AdjoinRoot.mk _ (linePolynomial x₁ y₁ (W.slope x₁ x₂ y₁ y₂)) * v, ?_⟩
  set θ := AdjoinRoot.root (X ^ 3 + C W.a₄ * X + C W.a₆ : F[X])
  set φ := AdjoinRoot.of (X ^ 3 + C W.a₄ * X + C W.a₆ : F[X])
  set x₃ := W.addX x₁ x₂ (W.slope x₁ x₂ y₁ y₂)
  linear_combination (-v ^ 2) * hm - v ^ 2 * (φ x₂ - θ) * (φ x₃ - θ) * hw -
    (φ x₃ - θ) * ((φ x₂ - θ) * w * v + 1) * hv

end OMA.P_arxiv_2009_08622_R1_H1_R1_H1_R1_H1

open Polynomial in
open Classical in
theorem OMA.solution : OMA.R_arxiv_2009_08622_R1_H1_R1_H1_R1.H1 := by
  intro P hP g x₁ y₁ h₁ x₂ y₂ h₂ hy₁ hy₂ hw
  obtain ⟨w, hw⟩ := hw
  have ha1 : (OMA.S_arxiv_2009_08622.genericCurve P).a₁ = 0 := rfl
  have ha2 : (OMA.S_arxiv_2009_08622.genericCurve P).a₂ = 0 := rfl
  have ha3 : (OMA.S_arxiv_2009_08622.genericCurve P).a₃ = 0 := rfl
  have h2 : (2 : RatFunc ℚ) ≠ 0 := two_ne_zero
  by_cases hxy : x₁ = x₂ ∧ y₁ = (OMA.S_arxiv_2009_08622.genericCurve P).negY x₂ y₂
  · refine ⟨-(WeierstrassCurve.Affine.Point.some x₂ y₂ h₂), ?_⟩
    have hneg : (WeierstrassCurve.Affine.Point.some x₁ y₁ h₁ :
        (OMA.S_arxiv_2009_08622.genericCurve P).Point) =
        -(WeierstrassCurve.Affine.Point.some x₂ y₂ h₂) := by
      rw [WeierstrassCurve.Affine.Point.neg_some]
      simp only [WeierstrassCurve.Affine.Point.some.injEq]
      exact hxy
    rw [hneg]
    abel
  · have hsum := WeierstrassCurve.Affine.Point.add_some hxy (h₁ := h₁) (h₂ := h₂)
    obtain ⟨s, hs⟩ := OMA.P_arxiv_2009_08622_R1_H1_R1_H1_R1_H1.sum_sq _ ha1 ha2 ha3
      x₁ y₁ x₂ y₂ h₁.1 h₂.1 hy₁ hy₂ hxy w hw
    obtain ⟨Q, hQ⟩ := OMA.P_arxiv_2009_08622_R1_H1_R1_H1_R1_H1.halve _ ha1 ha2 ha3 hP h2 _ _
      (WeierstrassCurve.Affine.nonsingular_add h₁ h₂ hxy) s hs
    refine ⟨Q - WeierstrassCurve.Affine.Point.some x₂ y₂ h₂, ?_⟩
    have hQ' := hQ.trans hsum.symm
    rw [eq_sub_of_add_eq hQ'.symm]
    abel
