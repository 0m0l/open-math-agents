import Mathlib

/-!
# Values of nonclassical polynomials over a prime field lie in a group of exponent p^m
Source: https://mathoverflow.net/questions/226227
The asker wonders to what extent the target group of a nonclassical polynomial (Tao-Ziegler)
needs to be R/Z, and whether an arbitrary abelian group gives anything beyond R/Z.
A function `f` from `F_p^k` to an arbitrary abelian group `G` is a polynomial of degree at most `d`
when all `(d+1)`-fold directional derivatives vanish identically (`Vanish (d+1) f`).
Claim: for every such `f` and every `x`, `f x - f 0` is killed by `p ^ m` with
`m = ceil(d/(p-1))` (written `(d + p - 2)/(p - 1)` in natural-number division).
So the values of `f - f 0` always lie in the finite subgroup `G[p^m]` of bounded exponent,
for any target group `G`; this is the known Tao-Ziegler bound on the range, here proved for arbitrary
abelian `G` (no embedding into R/Z assumed).
-/

namespace OMA.S_mo_226227

/-- `Vanish n f`: all `n`-fold directional derivatives of `f` vanish identically. -/
def Vanish {V G : Type} [Add V] [AddCommGroup G] : ℕ → (V → G) → Prop
  | 0, f => ∀ x, f x = 0
  | n + 1, f => ∀ h, Vanish n (fun x => f (x + h) - f x)

theorem main : ∀ (p : ℕ) [Fact p.Prime] (k d : ℕ) (G : Type) [AddCommGroup G]
    (f : (Fin k → ZMod p) → G), Vanish (d + 1) f →
    ∀ x : Fin k → ZMod p, (p ^ ((d + p - 2) / (p - 1))) • (f x - f 0) = 0 := by
  sorry

end OMA.S_mo_226227
