import OMAReductions.R_HasseWeil_exists_hasAnalyticContinuation_rat_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R1
import Mathlib

/-!
# Unbounded inert primes for a negative discriminant

No analytic density theorem is necessary. The Jacobi symbol of the discriminant
over 8 |d| b! − 1 equals −1 by reciprocity, and every prime factor exceeds b.
-/

namespace ElementaryInert
open NumberTheorySymbols

private lemma reciprocity (m : ℕ) (hm : m % 8 = 7) (n : ℕ) (hn : 0 < n)
    (h : n ∣ m + 1) : J((n : ℤ) | m) = 1 := by
  have hm2 : m % 2 = 1 := by omega
  have hm4 : m % 4 = 3 := by omega
  have oddm : Odd m := Nat.odd_iff.mpr hm2
  induction n using Nat.strong_induction_on with
  | h n ih =>
    rcases Nat.even_or_odd n with he | ho
    · obtain ⟨k, rfl⟩ := even_iff_two_dvd.mp he
      have hk := ih k (by omega) (by omega) ((dvd_mul_left k 2).trans h)
      rw [Nat.cast_mul, Nat.cast_two, jacobiSym.mul_left, jacobiSym.at_two oddm,
        ZMod.χ₈_nat_eq_if_mod_eight, hk]
      simp [hm2, hm]
    have hcon : -1 ≡ (m : ℤ) [ZMOD (n : ℤ)] := by
      rw [Int.modEq_iff_dvd, sub_neg_eq_add]
      exact_mod_cast h
    have he : J((m : ℤ) | n) = J(-1 | n) := jacobiSym.mod_left' hcon.symm
    have hn2 := Nat.odd_iff.mp ho
    rcases Nat.odd_mod_four_iff.mp hn2 with hn1 | hn3
    · rw [jacobiSym.quadratic_reciprocity_one_mod_four hn1 oddm,
        he, jacobiSym.at_neg_one ho, ZMod.χ₄_nat_one_mod_four hn1]
    · rw [jacobiSym.quadratic_reciprocity_three_mod_four hn3 hm4,
        he, jacobiSym.at_neg_one ho, ZMod.χ₄_nat_three_mod_four hn3, neg_neg]

theorem unbounded (d : ℤ) (hd : d < 0) (b : ℕ) :
    ∃ ℓ : ℕ, b < ℓ ∧ ℓ.Prime ∧ ¬ IsSquare (d : ZMod ℓ) := by
  let n := d.natAbs
  have hn : 0 < n := Int.natAbs_pos.mpr hd.ne
  let m := 8 * (n * b.factorial) - 1
  have pos : 0 < n * b.factorial := Nat.mul_pos hn (Nat.factorial_pos _)
  have hm : m % 8 = 7 := by unfold m; omega
  have hm4 : m % 4 = 3 := by omega
  have oddm : Odd m := Nat.odd_iff.mpr (by omega)
  have hn' : n * b.factorial ∣ m + 1 := by
    rw [show m + 1 = 8 * (n * b.factorial) by unfold m; omega]
    exact dvd_mul_left _ _
  have hj : J(d | m) = -1 := by
    rw [show d = -(n : ℤ) by unfold n; omega, jacobiSym.neg _ oddm,
      ZMod.χ₄_nat_three_mod_four hm4, reciprocity m hm n hn ((dvd_mul_right _ _).trans hn'), mul_one]
  obtain ⟨ℓ, hp, hdiv, hs⟩ := jacobiSym.eq_neg_one_at_prime_divisor_of_eq_neg_one hj
  refine ⟨ℓ, ?_, hp, ZMod.nonsquare_of_jacobiSym_eq_neg_one hs⟩
  by_contra! le
  have hf : ℓ ∣ m + 1 := (Nat.dvd_factorial hp.pos le).trans ((dvd_mul_left _ _).trans hn')
  exact hp.not_dvd_one ((Nat.dvd_add_right hdiv).mp hf)

end ElementaryInert

/-
# Unbounded inert primes for arbitrary nonsquare discriminants

For positive discriminants choose a nontrivial quadratic character component.
Dirichlet supplies primes where that component is negative and all others
are positive. The negative case follows from an elementary Jacobi argument.
-/

namespace ElementaryInert
open NumberTheorySymbols

private lemma oddComponent (q m : ℕ) (hq : q.Prime) (ho : Odd q) (hm : 0 < m)
    (hc : q.Coprime m) (b : ℕ) :
    ∃ ℓ : ℕ, b < ℓ ∧ ℓ.Prime ∧ J(((q*m : ℕ) : ℤ) | ℓ) = -1 := by
  have : Fact q.Prime := ⟨hq⟩
  obtain ⟨x, hx⟩ := FiniteField.exists_nonsquare (F := ZMod q) (by
    rw [ZMod.ringChar_zmod_n]
    have := hq.odd_iff.mp ho
    omega)
  have hc4 : q.Coprime (4*m) := (show q.Coprime 4 by
    simpa using ho.coprime_two_right.pow_right 2).mul_right hc
  obtain ⟨a, h₁, h₂⟩ := Nat.chineseRemainder hc4 x.val 1
  have hxq : (a : ZMod q) = x :=
    ((ZMod.natCast_eq_natCast_iff _ _ _).mpr h₁).trans (ZMod.natCast_zmod_val x)
  have ha : a.Coprime q := by
    apply Nat.Coprime.symm
    apply hq.coprime_iff_not_dvd.mpr
    intro h
    exact hx (by rw [← hxq, (CharP.cast_eq_zero_iff (ZMod q) q a).mpr h]; exact IsSquare.zero)
  have hb : a.Coprime (4*m) := Nat.coprime_of_mul_modEq_one 1 (by simpa using h₂)
  obtain ⟨ℓ, hlb, hl, hlm⟩ :=
    Nat.forall_exists_prime_gt_and_modEq b (mul_ne_zero hq.ne_zero (by positivity)) (ha.mul_right hb)
  have lq := (hlm.of_dvd (dvd_mul_right q (4*m)))
  have lm := (hlm.of_dvd (dvd_mul_left (4*m) q)).trans h₂
  have lm' : ℓ % (4*m) = 1 := by
    exact (show ℓ % (4*m) = 1 % (4*m) from lm).trans (Nat.mod_eq_of_lt (by omega))
  have l4 : ℓ % 4 = 1 := lm.of_dvd (dvd_mul_right 4 m)
  have ol : Odd ℓ := Nat.odd_iff.mpr (by omega)
  have hj : J((ℓ : ℤ) | q) = -1 := by
    apply ZMod.nonsquare_iff_jacobiSym_eq_neg_one.mpr
    simpa only [Int.cast_natCast, (ZMod.natCast_eq_natCast_iff _ _ _).mpr lq, hxq] using hx
  refine ⟨ℓ, hlb, hl, ?_⟩
  rw [Nat.cast_mul, jacobiSym.mul_left, jacobiSym.quadratic_reciprocity_one_mod_four' ho l4,
    hj, jacobiSym.mod_right' m ol, lm', jacobiSym.one_right, mul_one]

private lemma sqfree (a : ℕ) (ha : 0 < a) (ne : a ≠ 1) (sf : Squarefree a) (b : ℕ) :
    ∃ ℓ : ℕ, b < ℓ ∧ ℓ.Prime ∧ J((a : ℤ) | ℓ) = -1 := by
  by_cases e : a = 2
  · obtain ⟨ℓ, hlb, hl, hm⟩ := Nat.forall_exists_prime_gt_and_modEq b
      (q := 8) (a := 5) (by decide) (by decide)
    have he : ℓ % 8 = 5 := hm
    have ho : Odd ℓ := Nat.odd_iff.mpr (by omega)
    refine ⟨ℓ, hlb, hl, ?_⟩
    rw [e, Nat.cast_two, jacobiSym.at_two ho, ZMod.χ₈_nat_eq_if_mod_eight]
    simp [he, Nat.odd_iff.mp ho]
  have ex : ∃ q, q.Prime ∧ Odd q ∧ q ∣ a := by
    rcases Nat.even_or_odd a with h | h
    · obtain ⟨m, hm⟩ := even_iff_two_dvd.mp h
      obtain ⟨q, hq, hqm⟩ := Nat.exists_prime_and_dvd (show m ≠ 1 by omega)
      rw [hm] at sf ⊢
      refine ⟨q, hq, hq.odd_of_ne_two ?_, dvd_mul_of_dvd_right hqm _⟩
      rintro rfl
      exact (Nat.prime_two.coprime_iff_not_dvd.mp (Nat.coprime_of_squarefree_mul sf)) hqm
    · obtain ⟨q, hq, hqa⟩ := Nat.exists_prime_and_dvd ne
      refine ⟨q, hq, hq.odd_of_ne_two ?_, hqa⟩
      rintro rfl
      exact (Nat.prime_two.coprime_iff_not_dvd.mp h.coprime_two_left) hqa
  obtain ⟨q, hq, ho, m, rfl⟩ := ex
  exact oddComponent q m hq ho (Nat.pos_of_ne_zero (by rintro rfl; simp at ha))
    (Nat.coprime_of_squarefree_mul sf) b

theorem unboundedGeneral (d : ℤ) (hd : ¬ IsSquare d) (b : ℕ) :
    ∃ ℓ : ℕ, b < ℓ ∧ ℓ.Prime ∧ ¬ IsSquare (d : ZMod ℓ) := by
  by_cases h : d < 0
  · exact unbounded d h b
  have hd0 : d ≠ 0 := by rintro rfl; exact hd IsSquare.zero
  obtain ⟨a, t, ha, ht, he, hs⟩ := Nat.sq_mul_squarefree_of_pos (Int.natAbs_pos.mpr hd0)
  have eq : d = ((t^2 * a : ℕ) : ℤ) := by rw [he]; omega
  have ne : a ≠ 1 := by
    rintro rfl
    exact hd ⟨(t : ℤ), by simpa [pow_two] using eq⟩
  obtain ⟨ℓ, hlb, hl, hj⟩ := sqfree a ha ne hs (b+t)
  have hc : t.Coprime ℓ := (hl.coprime_iff_not_dvd.mpr
    (fun hh => (Nat.not_le.mpr (show t < ℓ by omega)) (Nat.le_of_dvd ht hh))).symm
  refine ⟨ℓ, by omega, hl, ZMod.nonsquare_of_jacobiSym_eq_neg_one ?_⟩
  rw [eq, Nat.cast_mul, Nat.cast_pow, jacobiSym.mul_left, jacobiSym.sq_one' (by simpa using hc.gcd_eq_one),
    hj, one_mul]

end ElementaryInert

theorem OMA.solution : OMA.R_HasseWeil_exists_hasAnalyticContinuation_rat_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R1.H2 :=
  ElementaryInert.unboundedGeneral
