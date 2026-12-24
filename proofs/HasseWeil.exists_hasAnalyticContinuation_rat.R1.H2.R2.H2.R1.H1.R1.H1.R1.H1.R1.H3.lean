import OMAReductions.R_HasseWeil_exists_hasAnalyticContinuation_rat_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R1
import Mathlib

/-!
# Nonsquare characteristic discriminant from a point count

Each abscissa has at most two ordinates. This gives the bound |a| < p+1.
A square discriminant would give factors of p with sum a, a contradiction.
-/

namespace SemistablePointCount
open scoped Classical
open WeierstrassCurve

private lemma count {k : Type} [Field k] [Finite k] (W : Affine k) :
    0 < Nat.card W.Point ∧ Nat.card W.Point ≤ 2 * Nat.card k + 1 := by
  let y₀ : k → k := fun x =>
    if h : ∃ y, W.Nonsingular x y then h.choose else 0
  have hy₀ (x y : k) (h : W.Nonsingular x y) : W.Nonsingular x (y₀ x) := by
    have he : ∃ z, W.Nonsingular x z := ⟨y,h⟩
    simp only [y₀, dif_pos he]
    exact he.choose_spec
  have alt (x y : k) (h : W.Nonsingular x y) (ne : y ≠ y₀ x) :
      y = W.negY x (y₀ x) := by
    by_contra nh
    exact ne (Affine.Y_eq_of_Y_ne h.1 (hy₀ x y h).1 rfl nh)
  let code : W.Point → Option (k × Bool)
    | .zero => none
    | .some x y _ => some (x, decide (y = y₀ x))
  have inj : Function.Injective code := by
    rintro (_ | ⟨x,y,h⟩) (_ | ⟨z,w,g⟩) e
    · rfl
    · cases e
    · cases e
    have hp : (x, decide (y = y₀ x)) = (z, decide (w = y₀ z)) := Option.some.inj e
    obtain ⟨rfl,he⟩ := Prod.mk.inj hp
    have hyw : y = w := by
      by_cases hy : y = y₀ x <;> by_cases hw : w = y₀ x
      · exact hy.trans hw.symm
      · simp [hy,hw] at he
      · simp [hy,hw] at he
      · exact (alt x y h hy).trans (alt x w g hw).symm
    subst w
    rfl
  let _ : Finite W.Point := Finite.of_injective code inj
  let _ := Fintype.ofFinite k
  refine ⟨Nat.card_pos, (Nat.card_le_card_of_injective code inj).trans ?_⟩
  simp [Nat.card_eq_fintype_card, Nat.mul_comm]

private lemma sum_factors (p : ℕ) (hp : p.Prime) (k l : ℤ) (h : k*l = p) :
    |k+l| = (p:ℤ)+1 := by
  have he : p = k.natAbs*l.natAbs := by
    simpa [Int.natAbs_mul] using congrArg Int.natAbs h.symm
  rw [he, Nat.prime_mul_iff] at hp
  rcases hp with ⟨_,hl⟩ | ⟨_,hk⟩
  · rcases (show l = 1 ∨ l = -1 by omega) with rfl | rfl <;>
      simp only [mul_one,mul_neg_one] at h <;> rw [abs_eq_max_neg] <;> omega
  · rcases (show k = 1 ∨ k = -1 by omega) with rfl | rfl <;>
      simp only [one_mul,neg_one_mul] at h <;> rw [abs_eq_max_neg] <;> omega

private lemma nonsquare_of_bound (p : ℕ) (hp : p.Prime) (a : ℤ) (ha : |a| < (p:ℤ)+1) :
    ¬ IsSquare (a^2 - 4*(p:ℤ)) := by
  rintro ⟨b,hb⟩
  have h2 : (2:ℤ) ∣ a-b := by
    apply Int.prime_two.dvd_of_dvd_pow (n := 2)
    exact ⟨2*p - a*b + b^2, by linear_combination hb⟩
  obtain ⟨k,hk⟩ := h2
  have eq : k*(a-k) = p := by
    have e : b = a - 2*k := by omega
    rw [e] at hb
    nlinarith
  have hi := sum_factors p hp k (a-k) eq
  rw [show k+(a-k) = a by ring] at hi
  exact ha.ne hi

theorem nonsquare : OMA.R_HasseWeil_exists_hasAnalyticContinuation_rat_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R1.H3 := by
  intro p hp W
  obtain ⟨lo, hi⟩ := count W.toAffine
  rw [Nat.card_zmod] at hi
  apply nonsquare_of_bound p hp.out
  rw [abs_lt]
  omega

end SemistablePointCount

theorem OMA.solution : OMA.R_HasseWeil_exists_hasAnalyticContinuation_rat_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R1.H3 :=
  SemistablePointCount.nonsquare
