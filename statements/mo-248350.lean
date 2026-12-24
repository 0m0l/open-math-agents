import Mathlib.Algebra.Group.Hom.Basic
import Mathlib.Algebra.Group.Basic

/-!
Source: https://mathoverflow.net/questions/248350
Credit: @Kay0k1

Reduction of the finite complex question to a sphere calculation for
mod-two Moore spaces M with bottom cell in dimension n at least seven.
Use the contravariant Puppe sequence: L is pi_(n+1), R is pi_n,
E is [M,-], p is pullback along the pinch and i restriction to the
bottom cell. The source and target indices stand for S^6 and S^3.
The input includes the classical Moore doubling formula
2 id_M = inclusion followed in composition order by eta and pinch,
so twice a class is pinch pullback of its restriction composed with eta.

Under these explicit topological inputs the image on M has exponent
dividing two iff every order-dividing-two bottom class composed with
eta and then nu prime is divisible by two in the target sphere group.
Failure produces a class with image of exact order four. No homotopy
group tables, Moore identity or general sphere exponent bound are proved.
-/

namespace OMA.S_mo_248350

structure Moore (L E R : Type) [AddCommGroup L] [AddCommGroup E] [AddCommGroup R] where
  p : L →+ E
  i : E →+ R
  eta : R →+ L
  pinch : ∀ x, p x = 0 ↔ ∃ y, x = y + y
  restrict : ∀ x, x + x = 0 ↔ ∃ y, i y = x
  double : ∀ y, y + y = p (eta (i y))

theorem main :
    ∀ (L E R L' E' R' : Type)
      [AddCommGroup L] [AddCommGroup E] [AddCommGroup R]
      [AddCommGroup L'] [AddCommGroup E'] [AddCommGroup R']
      (S : Moore L E R) (T : Moore L' E' R')
      (nuL : L →+ L') (nuE : E →+ E'),
      (∀ z, nuE (S.p z) = T.p (nuL z)) →
      ((∀ y, nuE y + nuE y = 0) ↔
        ∀ x, x + x = 0 → ∃ z, nuL (S.eta x) = z + z) ∧
      (∀ x, x + x = 0 → (¬ ∃ z, nuL (S.eta x) = z + z) →
        ∃ y, S.i y = x ∧ nuE y + nuE y ≠ 0 ∧
          (nuE y + nuE y) + (nuE y + nuE y) = 0) := by
  sorry

end OMA.S_mo_248350
