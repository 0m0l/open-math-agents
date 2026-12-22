import OMAStatements.S_mo_275852
import Mathlib

/-!
# Gaussian Frobenius presentation for the curve y² = x³ − x

The two geometric inputs are the Gaussian-module presentation for split
primes and the point-count formula for primes of the form a²+1. The
reduction proves that the presentation has the required invariant factors.

Eduardo R. Duarte gives the point count. Felipe Voloch identifies the
Frobenius element in comment 681716 on the original question. The cyclic
module presentation is the n = 1 case of H. W. Lenstra Jr., Complex
Multiplication Structure of Elliptic Curves, Theorem 1.

Source: https://mathoverflow.net/questions/275852#comment681716_275852
Formalization: @manolosake
-/

namespace OMA.R_mo_275852_R1

open OMA.S_mo_275852 (E)

/-- A Gaussian Frobenius element presents the group of rational points. -/
def H1 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime], p % 8 = 1 →
    ∃ π : GaussianInt, π.norm = (p : ℤ) ∧
      (π - 1).norm = (Nat.card (E p).toAffine.Point : ℤ) ∧
      ∃ f : GaussianInt →+ (E p).toAffine.Point,
        Function.Surjective f ∧ ∀ z : GaussianInt, f z = 0 ↔ π - 1 ∣ z

/-- The point-count formula appearing in the original question. -/
def H2 : Prop :=
  ∀ (p a : ℕ) [Fact p.Prime], p % 8 = 1 → p = a ^ 2 + 1 →
    Nat.card (E p).toAffine.Point = a ^ 2

private def coordinates (a : ℕ) : GaussianInt →+ ZMod a × ZMod a where
  toFun z := ((z.re : ZMod a), (z.im : ZMod a))
  map_zero' := by simp
  map_add' z w := by simp

private theorem coordinates_onto (a : ℕ) : Function.Surjective (coordinates a) := by
  rintro ⟨x, y⟩
  obtain ⟨u, hu⟩ := ZMod.intCast_surjective x
  obtain ⟨v, hv⟩ := ZMod.intCast_surjective y
  exact ⟨⟨u,v⟩, Prod.ext hu hv⟩

/-- Multiplication by bi sends (u,v) to (−bv,bu). -/
private theorem imag_dvd (b : ℤ) (z : GaussianInt) :
    (⟨0,b⟩ : GaussianInt) ∣ z ↔ b ∣ z.re ∧ b ∣ z.im := by
  constructor
  · rintro ⟨w, rfl⟩
    refine ⟨⟨-w.im, ?_⟩, ⟨w.re, ?_⟩⟩
    · change 0 * w.re + (-1) * b * w.im = b * -w.im
      ring
    · change 0 * w.im + b * w.re = b * w.re
      ring
  · rintro ⟨⟨u,hu⟩,⟨v,hv⟩⟩
    refine ⟨⟨v,-u⟩, Zsqrtd.ext ?_ ?_⟩
    · change z.re = 0 * v + (-1) * b * -u
      rw [hu]
      ring
    · change z.im = 0 * -u + b * v
      rw [hv]
      ring

private theorem shifted_frobenius (π : GaussianInt) (a : ℕ)
    (hp : π.norm = (a : ℤ)^2 + 1) (hc : (π - 1).norm = (a : ℤ)^2) :
    (π - 1 = ⟨0,(a : ℤ)⟩) ∨ (π - 1 = ⟨0,-(a : ℤ)⟩) := by
  simp only [Zsqrtd.norm, Zsqrtd.re_sub, Zsqrtd.im_sub, Zsqrtd.re_one,
    Zsqrtd.im_one, sub_zero] at hp hc
  have hr : π.re = 1 := by nlinarith [hp,hc]
  have hi : π.im ^ 2 = (a : ℤ)^2 := by rw [hr] at hp; nlinarith
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp hi with same | opposite
  · left
    exact Zsqrtd.ext (by simp [hr]) (by simpa using same)
  · right
    exact Zsqrtd.ext (by simp [hr]) (by simpa using opposite)

theorem main : H1 → H2 → type_of% @OMA.S_mo_275852.main := by
  intro hcm hcount p a _ h8 hshape
  obtain ⟨π, hnorm, hshift, f, honto, hker⟩ := hcm p h8
  have hp : π.norm = (a : ℤ)^2 + 1 := by rw [hnorm, hshape]; norm_cast
  have hc : (π - 1).norm = (a : ℤ)^2 := by
    rw [hshift, hcount p a h8 hshape]
    norm_cast
  have shape := shifted_frobenius π a hp hc
  have kernels : f.ker = (coordinates a).ker := by
    ext z
    change f z = 0 ↔ ((z.re : ZMod a), (z.im : ZMod a)) = 0
    rw [hker]
    have hz : ((z.re : ZMod a), (z.im : ZMod a)) = 0 ↔
        (a : ℤ) ∣ z.re ∧ (a : ℤ) ∣ z.im := by
      change (_, _) = ((0 : ZMod a), (0 : ZMod a)) ↔ _
      rw [Prod.mk.injEq, ZMod.intCast_zmod_eq_zero_iff_dvd,
        ZMod.intCast_zmod_eq_zero_iff_dvd]
    rw [hz]
    rcases shape with hs | hs
    · rw [hs, imag_dvd]
    · rw [hs, imag_dvd]
      simp
  exact ⟨((QuotientAddGroup.quotientKerEquivOfSurjective f honto).symm.trans
    (QuotientAddGroup.quotientAddEquivOfEq kernels)).trans
    (QuotientAddGroup.quotientKerEquivOfSurjective _ (coordinates_onto a))⟩

end OMA.R_mo_275852_R1
