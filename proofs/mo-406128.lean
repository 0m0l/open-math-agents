import OMAStatements.S_mo_406128
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.Algebra.CharZero.Infinite
import Mathlib.Algebra.Order.Ring.Unbundled.Basic
import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Tactic.NormNum

open OMA.S_mo_406128

namespace OMA.P_mo_406128

theorem poly_squares {σ : Type} {p q : MvPolynomial σ ℚ}
    (h : p * p + q * q = 0) : p = 0 ∧ q = 0 := by
  have at_point (x : σ → ℚ) :
      MvPolynomial.eval x p = 0 ∧ MvPolynomial.eval x q = 0 := by
    apply mul_self_add_mul_self_eq_zero.mp
    simpa only [map_add, map_mul, map_zero] using congrArg (MvPolynomial.eval x) h
  exact ⟨MvPolynomial.funext fun x => by simpa using (at_point x).1,
    MvPolynomial.funext fun x => by simpa using (at_point x).2⟩

theorem away_squares {σ : Type} (g : MvPolynomial σ ℚ) (hg : g ≠ 0)
    {a b : Localization.Away g} (h : a * a + b * b = 0) : a = 0 ∧ b = 0 := by
  let R := MvPolynomial σ ℚ
  let A := Localization.Away g
  letI : IsDomain A := IsLocalization.Away.isDomain A hg
  let m : R →+* A := algebraMap R A
  have inj : Function.Injective m :=
    IsLocalization.injective A (powers_le_nonZeroDivisors_of_noZeroDivisors hg)
  obtain ⟨p, q, d, hp, hq⟩ := IsLocalization.surj₂ (Submonoid.powers g) A a b
  change a * m d = m p at hp
  change b * m d = m q at hq
  have hd : m d ≠ 0 := (IsLocalization.map_units A d).ne_zero
  have hpq : p * p + q * q = 0 := by
    apply inj
    rw [map_add, map_mul, map_mul, map_zero, ← hp, ← hq]
    calc
      a * m d * (a * m d) + b * m d * (b * m d) =
          (a * a + b * b) * (m d * m d) := by ring
      _ = 0 := by rw [h, zero_mul]
  obtain ⟨rfl, rfl⟩ := poly_squares hpq
  exact ⟨(mul_eq_zero.mp (hp.trans m.map_zero)).resolve_right hd,
    (mul_eq_zero.mp (hq.trans m.map_zero)).resolve_right hd⟩

theorem quad_domain {A : Type} [CommRing A] [IsDomain A]
    (squares : ∀ a b : A, a * a + b * b = 0 → a = 0 ∧ b = 0) :
    IsDomain (QuadCover A (-1)) := by
  rw [isDomain_iff_noZeroDivisors_and_nontrivial]
  constructor
  · constructor
    intro x y hxy
    let z : QuadCover A (-1) := ⟨x.re, -x.im⟩
    let norm := x.re * x.re + x.im * x.im
    have hz : z * x = QuadCover.mk (f := (-1 : A)) norm 0 := by
      change QuadCover.mk (x.re * x.re + (-1 : A) * (-x.im) * x.im)
        (x.re * x.im + (-x.im) * x.re) = QuadCover.mk norm 0
      dsimp [norm]
      congr 1 <;> ring
    have hzy : (z * x) * y = 0 := by rw [mul_assoc, hxy, mul_zero]
    rw [hz] at hzy
    have hr : norm * y.re = 0 := by
      have he := congrArg QuadCover.re hzy
      change norm * y.re + (-1 : A) * 0 * y.im = 0 at he
      simpa using he
    have hi : norm * y.im = 0 := by
      have he := congrArg QuadCover.im hzy
      change norm * y.im + 0 * y.re = 0 at he
      simpa using he
    by_cases hn : norm = 0
    · obtain ⟨hx, hxi⟩ := squares x.re x.im hn
      left
      cases x
      change QuadCover.mk _ _ = QuadCover.mk 0 0
      congr
    · have hy := (mul_eq_zero.mp hr).resolve_left hn
      have hyi := (mul_eq_zero.mp hi).resolve_left hn
      right
      cases y
      change QuadCover.mk _ _ = QuadCover.mk 0 0
      congr
  · refine ⟨⟨0, 1, fun h => ?_⟩⟩
    exact zero_ne_one (congrArg QuadCover.re h)

end OMA.P_mo_406128

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_406128.main) := by
  intro h
  obtain ⟨g, hg, H⟩ := h ℚ (by norm_num) 2 (by decide)
  have hg' : g ≠ 0 := fun e => hg (by rw [e, map_zero])
  letI : IsDomain (Localization.Away g) := IsLocalization.Away.isDomain _ hg'
  exact H g hg (dvd_refl g) (-1) (isUnit_one.neg)
    (OMA.P_mo_406128.quad_domain fun _ _ => OMA.P_mo_406128.away_squares g hg')
