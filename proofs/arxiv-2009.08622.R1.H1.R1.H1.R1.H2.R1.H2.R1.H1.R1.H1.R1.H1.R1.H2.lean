import OMAReductions.R_arxiv_2009_08622_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1
import Mathlib

-- Credit: @bigdegenenergy

namespace OMA.P_arxiv_2009_08622_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2

open Polynomial

theorem clear_int (f : ℚ[X]) : ∃ d : ℤ, d ≠ 0 ∧ ∃ F : ℤ[X], F.map (Int.castRingHom ℚ) = C (d : ℚ) * f := by
  induction f using Polynomial.induction_on' with
  | add p q hp hq =>
    obtain ⟨d1, hd1, F1, h1⟩ := hp
    obtain ⟨d2, hd2, F2, h2⟩ := hq
    refine ⟨d1 * d2, mul_ne_zero hd1 hd2, C d2 * F1 + C d1 * F2, ?_⟩
    simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_C, h1, h2,
      Int.coe_castRingHom, Int.cast_mul, C_mul]
    ring
  | monomial n a =>
    refine ⟨a.den, by exact_mod_cast a.den_nz, monomial n a.num, ?_⟩
    rw [Polynomial.map_monomial, C_mul_monomial]
    congr 1
    simp only [eq_intCast, Int.cast_natCast]
    rw [mul_comm]; exact (Rat.mul_den_eq_num a).symm

noncomputable def ι : ℤ[X] →+* RatFunc ℚ :=
  (algebraMap ℚ[X] (RatFunc ℚ)).comp (Polynomial.mapRingHom (Int.castRingHom ℚ))

theorem clear_ratfunc (r : RatFunc ℚ) : ∃ b F : ℤ[X], b ≠ 0 ∧ ι b * r = ι F := by
  obtain ⟨d1, hd1, F1, h1⟩ := clear_int r.num
  obtain ⟨d2, hd2, D, h2⟩ := clear_int r.denom
  have hD : D ≠ 0 := by
    rintro rfl
    simp only [Polynomial.map_zero] at h2
    have := h2.symm
    rw [mul_eq_zero] at this
    rcases this with h | h
    · exact hd2 (by exact_mod_cast C_eq_zero.mp h)
    · exact r.denom_ne_zero h
  refine ⟨C d1 * D, C d2 * F1, mul_ne_zero (by simpa using hd1) hD, ?_⟩
  have hden : algebraMap ℚ[X] (RatFunc ℚ) r.denom ≠ 0 :=
    (map_ne_zero_iff _ (RatFunc.algebraMap_injective ℚ)).mpr r.denom_ne_zero
  simp only [ι, RingHom.coe_comp, Function.comp_apply, Polynomial.coe_mapRingHom,
    Polynomial.map_mul, Polynomial.map_C, h1, h2, map_mul, Int.coe_castRingHom]
  have key : r * algebraMap ℚ[X] (RatFunc ℚ) r.denom = algebraMap ℚ[X] (RatFunc ℚ) r.num := by
    nth_rw 1 [← RatFunc.num_div_denom r]
    exact div_mul_cancel₀ _ hden
  linear_combination (algebraMap ℚ[X] (RatFunc ℚ) (C (d1 : ℚ)) *
    algebraMap ℚ[X] (RatFunc ℚ) (C (d2 : ℚ))) * key


theorem int_elem (A B : ℤ[X]) (g : (RatFunc ℚ)[X]) (hg : g = X ^ 3 + C (ι A) * X + C (ι B))
    (φ : ℤ[X] →+* AdjoinRoot g) (hφ : φ = (AdjoinRoot.of g).comp ι) (t : AdjoinRoot g) :
    ∃ b : ℤ[X], b ≠ 0 ∧ φ.IsIntegralElem (φ b * t) := by
  let : Algebra ℤ[X] (AdjoinRoot g) := φ.toAlgebra
  have hroot : IsIntegral ℤ[X] (AdjoinRoot.root g) := by
    refine ⟨X ^ 3 + C A * X + C B, by monicity!, ?_⟩
    have h0 : eval₂ (AdjoinRoot.of g) (AdjoinRoot.root g) (X ^ 3 + C (ι A) * X + C (ι B)) = 0 := by
      rw [← hg]; exact AdjoinRoot.eval₂_root g
    show eval₂ φ (AdjoinRoot.root g) (X ^ 3 + C A * X + C B) = 0
    rw [hφ]
    simp only [eval₂_add, eval₂_mul, eval₂_pow, eval₂_X, eval₂_C, RingHom.coe_comp,
      Function.comp_apply] at h0 ⊢
    exact h0
  have halg : ∀ F : ℤ[X], IsIntegral ℤ[X] (φ F) := fun F => isIntegral_algebraMap
  show ∃ b : ℤ[X], b ≠ 0 ∧ IsIntegral ℤ[X] (φ b * t)
  induction t using AdjoinRoot.induction_on with
  | ih q =>
    induction q using Polynomial.induction_on' with
    | add p q hp hq =>
      obtain ⟨b1, hb1, h1⟩ := hp
      obtain ⟨b2, hb2, h2⟩ := hq
      refine ⟨b1 * b2, mul_ne_zero hb1 hb2, ?_⟩
      have : φ (b1 * b2) * AdjoinRoot.mk g (p + q) =
          φ b2 * (φ b1 * AdjoinRoot.mk g p) + φ b1 * (φ b2 * AdjoinRoot.mk g q) := by
        rw [map_add, map_mul]; ring
      rw [this]
      exact ((halg b2).mul h1).add ((halg b1).mul h2)
    | monomial n r =>
      obtain ⟨b, F, hb, hbF⟩ := clear_ratfunc r
      refine ⟨b, hb, ?_⟩
      have : φ b * AdjoinRoot.mk g (monomial n r) = φ F * AdjoinRoot.root g ^ n := by
        rw [← C_mul_X_pow_eq_monomial, map_mul, map_pow, AdjoinRoot.mk_C, AdjoinRoot.mk_X,
          ← mul_assoc]
        congr 1
        simp only [hφ, RingHom.coe_comp, Function.comp_apply, ← map_mul, hbF]
      rw [this]
      exact (halg F).mul (hroot.pow n)


end OMA.P_arxiv_2009_08622_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2

open Polynomial

theorem OMA.solution : OMA.R_arxiv_2009_08622_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.H2 := by
  intro P _ g φ s hs
  obtain ⟨s', hss'⟩ := hs.exists_right_inv
  obtain ⟨b1, hb1, h1⟩ := OMA.P_arxiv_2009_08622_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2.int_elem
    P.1 P.2 g rfl φ rfl s
  obtain ⟨b2, hb2, h2⟩ := OMA.P_arxiv_2009_08622_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2.int_elem
    P.1 P.2 g rfl φ rfl s'
  have hb : b1 * b2 ≠ 0 := mul_ne_zero hb1 hb2
  refine ⟨(b1 * b2).leadingCoeff.natAbs,
    Int.natAbs_pos.mpr (leadingCoeff_ne_zero.mpr hb), ?_⟩
  intro p hp hpN
  haveI : Fact p.Prime := ⟨hp⟩
  let _ : Algebra ℤ[X] (AdjoinRoot g) := φ.toAlgebra
  have halg : ∀ F : ℤ[X], IsIntegral ℤ[X] (φ F) := fun F => isIntegral_algebraMap
  refine ⟨s', b1 * b2, hss', ?_, ?_, ?_⟩
  · intro h
    have h' := congrArg (fun q => Polynomial.coeff q (b1 * b2).natDegree) h
    simp only [coeff_map, coeff_natDegree, coeff_zero, eq_intCast] at h'
    rw [ZMod.intCast_zmod_eq_zero_iff_dvd] at h'
    exact hpN (Int.natCast_dvd.mp h')
  · have : IsIntegral ℤ[X] (φ b2 * (φ b1 * s)) := (halg b2).mul h1
    rw [map_mul, mul_comm (φ b1), mul_assoc]
    exact this
  · have : IsIntegral ℤ[X] (φ b1 * (φ b2 * s')) := (halg b1).mul h2
    rw [map_mul, mul_assoc]
    exact this
