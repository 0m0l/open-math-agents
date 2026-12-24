import OMAReductions.R_arxiv_1804_06328_R1_H2_R1
import Mathlib

/-!
# Multiplication of differences by units

Write the formal duality equation as a polynomial relation in a
primitive N-th root. Its integer coefficients make the relation valid
at every primitive N-th root via the cyclotomic minimal polynomial.
This gives the same multiplicity after scaling by a unit.
-/

namespace DualUnits
open OMA.S_arxiv_1804_06328 OMA.R_arxiv_1804_06328_R1 Polynomial

private lemma transfer {N : ℕ} [NeZero N] {z : ℂ} (h : IsPrimitiveRoot z N)
    (u : (ZMod N)ˣ) (f : ℤ[X]) (hf : aeval z f = 0) :
    aeval (z ^ (u : ZMod N).val) f = 0 := by
  have pos := NeZero.pos N
  have same := h.pow_of_coprime _ (ZMod.val_coe_unit_coprime u)
  apply aeval_eq_zero_of_dvd_aeval_eq_zero (minpoly.isIntegrallyClosed_dvd (h.isIntegral pos) hf)
  rw [← cyclotomic_eq_minpoly h pos,cyclotomic_eq_minpoly same pos]
  exact minpoly.aeval _ _

theorem solve : ∀ (N : ℕ) [NeZero N] (S T : Finset (ZMod N)), IsFormallyDual S T →
    ∀ (u : (ZMod N)ˣ) (y : ZMod N), nu T (↑u*y) = nu T y := by
  intro N _ S T dual u y
  let z := Complex.exp (2*Real.pi*Complex.I/(N:ℂ))
  let p : ℤ[X] := (T.card : ℤ[X]) *
    (∑ x : ZMod N, (nu S x : ℤ[X]) * X^(x.val*y.val)) - (S.card:ℤ[X])^2 * nu T y
  have hz : IsPrimitiveRoot z N := Complex.isPrimitiveRoot_exp N (NeZero.ne N)
  have he (x : ZMod N) : z^(x.val*y.val) = chi N y x := by
    unfold z chi
    rw [← Complex.exp_nat_mul]
    congr 1
    ring
  have eval (w : ℂ) (v : ZMod N)
      (hw : ∀ x : ZMod N, w^(x.val*y.val) = chi N v x) :
      aeval w p = (S.card:ℂ)^2 * nu T v - (S.card:ℂ)^2 * nu T y := by
    dsimp only [p]
    simp only [map_sub,map_mul,map_natCast,map_sum,map_pow,aeval_X,hw]
    rw [← norm_sq_sum_chi_eq]
    congr 1
    exact_mod_cast dual.2.2 v
  have vanish : aeval z p = 0 := by rw [eval z y he,sub_self]
  have vanish' := transfer hz u p vanish
  have hw (x : ZMod N) :
      (z^(u : ZMod N).val)^(x.val*y.val) = chi N (↑u*y) x := by
    rw [← pow_mul,mul_comm (u : ZMod N).val,pow_mul,he,← chi_nsmul_left,
        nsmul_eq_mul,ZMod.natCast_zmod_val]
  rw [eval _ _ hw,sub_eq_zero] at vanish'
  have nz : (S.card:ℂ) ≠ 0 := Nat.cast_ne_zero.mpr dual.1.card_pos.ne'
  exact_mod_cast mul_left_cancel₀ (pow_ne_zero 2 nz) vanish'

end DualUnits

theorem OMA.solution : OMA.R_arxiv_1804_06328_R1_H2_R1.H2 := DualUnits.solve
