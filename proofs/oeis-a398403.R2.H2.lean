import OMAReductions.R_oeis_a398403_R2
import Mathlib

namespace OMA.A398403aux

open Polynomial

theorem irr_of_comp (p g q : ℚ[X]) (c : ℚ) (hc : c ≠ 0) (hq : q.natDegree = 1)
    (hg : Irreducible g) (h : g = C c * p.comp q) : Irreducible p := by
  have hp0 : p ≠ 0 := by
    rintro rfl
    rw [zero_comp, mul_zero] at h
    exact hg.ne_zero h
  have unit_of (a : ℚ[X]) (ha0 : a ≠ 0) (hd : a.natDegree = 0) : IsUnit a := by
    have hne : a.coeff 0 ≠ 0 := by
      intro h0
      apply ha0
      rw [eq_C_of_natDegree_eq_zero hd, h0, C_0]
    rw [eq_C_of_natDegree_eq_zero hd]
    exact isUnit_C.mpr (IsUnit.mk0 _ hne)
  rw [irreducible_iff]
  refine ⟨?_, ?_⟩
  · intro hu
    have hd : p.natDegree = 0 := natDegree_eq_zero_of_isUnit hu
    have hne : p.coeff 0 ≠ 0 := by
      intro h0
      apply hp0
      rw [eq_C_of_natDegree_eq_zero hd, h0, C_0]
    apply hg.not_isUnit
    rw [h, eq_C_of_natDegree_eq_zero hd, C_comp, ← C_mul]
    exact isUnit_C.mpr (IsUnit.mk0 _ (mul_ne_zero hc hne))
  · intro a b hab
    have ha0 : a ≠ 0 := by rintro rfl; rw [zero_mul] at hab; exact hp0 hab
    have hb0 : b ≠ 0 := by rintro rfl; rw [mul_zero] at hab; exact hp0 hab
    have h2 : g = (C c * a.comp q) * (b.comp q) := by rw [h, hab, mul_comp, mul_assoc]
    rcases hg.isUnit_or_isUnit h2 with hu | hu
    · left
      have hd := natDegree_eq_zero_of_isUnit hu
      rw [natDegree_C_mul hc, natDegree_comp, hq, mul_one] at hd
      exact unit_of a ha0 hd
    · right
      have hd := natDegree_eq_zero_of_isUnit hu
      rw [natDegree_comp, hq, mul_one] at hd
      exact unit_of b hb0 hd

/-- The quartic with the given integer coefficients. -/
noncomputable def quart (a b c d e : ℤ) : ℤ[X] :=
  C a * X ^ 4 + C b * X ^ 3 + C c * X ^ 2 + C d * X + C e

section
variable (a b c d e : ℤ)

theorem q_c0 : (quart a b c d e).coeff 0 = e := by
  simp only [quart, coeff_add, coeff_C_mul, coeff_X_pow, coeff_X, coeff_C]
  norm_num
theorem q_c1 : (quart a b c d e).coeff 1 = d := by
  simp only [quart, coeff_add, coeff_C_mul, coeff_X_pow, coeff_X, coeff_C]
  norm_num
theorem q_c2 : (quart a b c d e).coeff 2 = c := by
  simp only [quart, coeff_add, coeff_C_mul, coeff_X_pow, coeff_X, coeff_C]
  norm_num
theorem q_c3 : (quart a b c d e).coeff 3 = b := by
  simp only [quart, coeff_add, coeff_C_mul, coeff_X_pow, coeff_X, coeff_C]
  norm_num
theorem q_c4 : (quart a b c d e).coeff 4 = a := by
  simp only [quart, coeff_add, coeff_C_mul, coeff_X_pow, coeff_X, coeff_C]
  norm_num

theorem q_deg (ha : a ≠ 0) : (quart a b c d e).natDegree = 4 := by
  unfold quart
  compute_degree!

theorem q_prim (u v : ℤ) (huv : u * a + v * e = 1) : (quart a b c d e).IsPrimitive := by
  rw [isPrimitive_iff_isUnit_of_C_dvd]
  intro r hr
  rw [C_dvd_iff_dvd_coeff] at hr
  have h4 := hr 4
  have h0 := hr 0
  rw [q_c4] at h4
  rw [q_c0] at h0
  apply isUnit_of_dvd_one
  rw [← huv]
  exact dvd_add (Dvd.dvd.mul_left h4 u) (Dvd.dvd.mul_left h0 v)

theorem q_irr (u v : ℤ) (huv : u * a + v * e = 1) (ha : a % 2 = 1) (hb : b % 2 = 0)
    (hc : c % 2 = 0) (hd : d % 2 = 0) (he : e % 4 = 2) :
    Irreducible (quart a b c d e) := by
  have ha0 : a ≠ 0 := by omega
  have hdeg := q_deg a b c d e ha0
  have hne : quart a b c d e ≠ 0 := by
    intro h0
    rw [h0, natDegree_zero] at hdeg
    omega
  have hdeg' : (quart a b c d e).degree = 4 := by
    rw [degree_eq_natDegree hne, hdeg]
    rfl
  apply irreducible_of_eisenstein_criterion (P := Ideal.span {(2 : ℤ)})
  · exact (Ideal.span_singleton_prime (by norm_num)).mpr Int.prime_two
  · rw [leadingCoeff, hdeg, q_c4, Ideal.mem_span_singleton]
    omega
  · intro n hn
    rw [hdeg'] at hn
    have hn4 : n < 4 := by exact_mod_cast hn
    rw [Ideal.mem_span_singleton]
    interval_cases n
    · rw [q_c0]; omega
    · rw [q_c1]; omega
    · rw [q_c2]; omega
    · rw [q_c3]; omega
  · rw [hdeg']; norm_num
  · rw [q_c0, Ideal.span_singleton_pow, Ideal.mem_span_singleton]
    norm_num
    omega
  · exact q_prim a b c d e u v huv

theorem q_irrQ (u v : ℤ) (huv : u * a + v * e = 1) (ha : a % 2 = 1) (hb : b % 2 = 0)
    (hc : c % 2 = 0) (hd : d % 2 = 0) (he : e % 4 = 2) :
    Irreducible ((quart a b c d e).map (Int.castRingHom ℚ)) :=
  (IsPrimitive.Int.irreducible_iff_irreducible_map_cast (q_prim a b c d e u v huv)).mp
    (q_irr a b c d e u v huv ha hb hc hd he)

end

theorem f3 : Irreducible
    ((1 + 12 * X + 180 * X ^ 2 + 1296 * X ^ 3 + 5832 * X ^ 4 : ℕ[X]).map (Nat.castRingHom ℚ)) := by
  apply irr_of_comp _ ((quart 9 12 10 4 2).map (Int.castRingHom ℚ)) (C (1 / 6) * X) 2
    (by norm_num) (natDegree_C_mul_X _ (by norm_num))
    (q_irrQ 9 12 10 4 2 1 (-4) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num))
  apply Polynomial.funext
  intro x
  simp [quart]
  ring

theorem f4 : Irreducible
    ((1 + 8 * X + 120 * X ^ 2 + 864 * X ^ 3 + 3888 * X ^ 4 : ℕ[X]).map (Nat.castRingHom ℚ)) := by
  apply irr_of_comp _ ((quart 243 1080 1812 1360 386).map (Int.castRingHom ℚ))
    (C (1 / 2) * X + C (1 / 2)) 1
    (by norm_num) (natDegree_linear (by norm_num))
    (q_irrQ 243 1080 1812 1360 386 (-27) 17 (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num))
  apply Polynomial.funext
  intro x
  simp [quart]
  ring

theorem f0 : Irreducible ((1 + 18 * X : ℕ[X]).map (Nat.castRingHom ℚ)) := by
  have h : (1 + 18 * X : ℕ[X]).map (Nat.castRingHom ℚ) = C (18 : ℚ) * X + C 1 := by
    apply Polynomial.funext
    intro x
    simp
    ring
  rw [h]
  exact irreducible_of_degree_eq_one (degree_linear (by norm_num))

theorem quad_irr (a b c : ℚ) (ha : a ≠ 0) (hpos : ∀ x : ℚ, a * x ^ 2 + b * x + c ≠ 0) :
    Irreducible (C a * X ^ 2 + C b * X + C c) := by
  have hdeg : (C a * X ^ 2 + C b * X + C c).natDegree = 2 := natDegree_quadratic ha
  rw [irreducible_iff_roots_eq_zero_of_degree_le_three (by rw [hdeg]) (by rw [hdeg]; norm_num)]
  apply Multiset.eq_zero_of_forall_notMem
  intro x hx
  have hr := isRoot_of_mem_roots hx
  rw [IsRoot.def] at hr
  simp at hr
  exact hpos x hr

theorem f1 : Irreducible ((1 + 12 * X + 108 * X ^ 2 : ℕ[X]).map (Nat.castRingHom ℚ)) := by
  have h : (1 + 12 * X + 108 * X ^ 2 : ℕ[X]).map (Nat.castRingHom ℚ)
      = C (108 : ℚ) * X ^ 2 + C 12 * X + C 1 := by
    apply Polynomial.funext
    intro x
    simp
    ring
  rw [h]
  apply quad_irr _ _ _ (by norm_num)
  intro x hx
  nlinarith [sq_nonneg (18 * x + 1)]

theorem f2 : Irreducible ((1 + 18 * X + 162 * X ^ 2 : ℕ[X]).map (Nat.castRingHom ℚ)) := by
  have h : (1 + 18 * X + 162 * X ^ 2 : ℕ[X]).map (Nat.castRingHom ℚ)
      = C (162 : ℚ) * X ^ 2 + C 18 * X + C 1 := by
    apply Polynomial.funext
    intro x
    simp
    ring
  rw [h]
  apply quad_irr _ _ _ (by norm_num)
  intro x hx
  nlinarith [sq_nonneg (18 * x + 1)]

end OMA.A398403aux

open Polynomial OMA.A398403aux in
theorem OMA.solution : OMA.R_oeis_a398403_R2.H2 := by
  intro i
  fin_cases i
  · exact f0
  · exact f1
  · exact f2
  · exact f3
  · exact f4
