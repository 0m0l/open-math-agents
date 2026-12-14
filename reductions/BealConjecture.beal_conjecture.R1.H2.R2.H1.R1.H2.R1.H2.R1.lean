import OMAReductions.R_BealConjecture_beal_conjecture_R1_H2_R2_H1_R1_H2_R1
import Mathlib

/-!
Beal's Conjecture `(r, s, 4)` Difference Branch Decomposition (`x^r ≠ y^s + w^4`, `2 < r, s` primes):

Separates the equal-exponent Darmon-Merel `(r, r, 4)` difference wall (`r = s`) from the distinct
odd-prime `(r, s, 4)` difference wall (`r ≠ s`), and supplies the exact Darmon-Merel difference
Frey-Hellegouarch elliptic curve `E : Y^2 = X^3 - 2*w^2*X^2 + x^r*X` with exact discriminant
`Δ(E) = -2^6 * (x^r)^2 * y^r` when `x^r = y^r + w^4`.
-/

namespace OMA.R_BealConjecture_beal_conjecture_R1_H2_R2_H1_R1_H2_R1_H2_R1

/-- Darmon-Merel `(r, r, 4)` difference Frey-Hellegouarch curve `Y^2 = X^3 - 2*w^2*X^2 + Xr*X`. -/
private def darmonMerel4DiffCurve (Xr w : ℤ) : WeierstrassCurve ℤ :=
  ⟨0, -(2 * w ^ 2), 0, Xr, 0⟩

/-- Exact discriminant identity `Δ(E) = -(2^6 * Xr^2 * Yr)` whenever `Xr = Yr + w^4`. -/
private theorem darmonMerel4DiffCurve_Δ {Xr Yr w : ℤ} (hEq : Xr = Yr + w ^ 4) :
    (darmonMerel4DiffCurve Xr w).Δ = -(2 ^ 6 * Xr ^ 2 * Yr) := by
  simp only [darmonMerel4DiffCurve, WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄,
    WeierstrassCurve.b₆, WeierstrassCurve.b₈]
  rw [hEq]
  ring

/-- The origin `(0, 0)` is a rational 2-torsion point on `darmonMerel4DiffCurve Xr w`. -/
private theorem darmonMerel4DiffCurve_origin_mem (Xr w : ℤ) :
    (darmonMerel4DiffCurve Xr w).toAffine.Equation 0 0 := by
  simp [darmonMerel4DiffCurve, WeierstrassCurve.Affine.equation_iff]

/-- Equal-exponent Darmon-Merel `(r, r, 4)` difference wall (`x^r ≠ y^r + w^4`, `r` odd prime). -/
def H1 : Prop :=
  ∀ {r x y w : ℕ},
    r.Prime → 2 < r →
    2 ≤ x → 0 < y → 0 < w →
    x.Coprime y → x.Coprime w → y.Coprime w →
    ((2 ∣ x ∧ y % 2 = 1 ∧ w % 2 = 1 ∧ y % 8 = 7 ∧ 8 ∣ x ^ r) ∨
     (2 ∣ y ∧ x % 2 = 1 ∧ w % 2 = 1 ∧ x % 8 = 1 ∧ 9 ≤ x ∧ 8 ∣ y ^ r) ∨
     (2 ∣ w ∧ x % 2 = 1 ∧ y % 2 = 1 ∧ x % 8 = y % 8 ∧ 16 ∣ w ^ 4)) →
    x ^ r ≠ y ^ r + w ^ 4

/-- Distinct odd-prime `(r, s, 4)` difference wall (`x^r ≠ y^s + w^4`, `r ≠ s` odd primes). -/
def H2 : Prop :=
  ∀ {r s x y w : ℕ},
    r.Prime → s.Prime → 2 < r → 2 < s → r ≠ s →
    2 ≤ x → 0 < y → 0 < w →
    x.Coprime y → x.Coprime w → y.Coprime w →
    ((2 ∣ x ∧ y % 2 = 1 ∧ w % 2 = 1 ∧ y % 8 = 7 ∧ 8 ∣ x ^ r) ∨
     (2 ∣ y ∧ x % 2 = 1 ∧ w % 2 = 1 ∧ x % 8 = 1 ∧ 9 ≤ x ∧ 8 ∣ y ^ s) ∨
     (2 ∣ w ∧ x % 2 = 1 ∧ y % 2 = 1 ∧ x % 8 = y % 8 ∧ 16 ∣ w ^ 4)) →
    x ^ r ≠ y ^ s + w ^ 4

theorem main : H1 → H2 →
    OMA.R_BealConjecture_beal_conjecture_R1_H2_R2_H1_R1_H2_R1.H2 := by
  intro h1 h2 r s x y w hr hs hr2 hs2 hx hy hw hxy hxw hyw hwall
  by_cases hrs : r = s
  · subst hrs
    exact h1 hr hr2 hx hy hw hxy hxw hyw hwall
  · exact h2 hr hs hr2 hs2 hrs hx hy hw hxy hxw hyw hwall

end OMA.R_BealConjecture_beal_conjecture_R1_H2_R2_H1_R1_H2_R1_H2_R1
