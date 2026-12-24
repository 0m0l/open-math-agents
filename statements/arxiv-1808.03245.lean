import Mathlib

/-!
# Character orthogonality for the mod-prime intersection pairing

Lothar Göttsche and Martijn Kool, *Refined SU(3) Vafa-Witten invariants and modularity*,
the first identity of Proposition 4.2 (Labastida-Lozano).
https://arxiv.org/abs/1808.03245

In a basis, the mod-r reduction of the rank-b₂ unimodular intersection lattice is
a vector space over ZMod r with a nondegenerate symmetric pairing. The sum of the
standard complex additive character evaluated on the pairing with a fixed class
is r raised to the rank for the zero class, and zero for all other classes.
-/

namespace OMA.S_arxiv_1808_03245

open scoped BigOperators

theorem main :
    ∀ (r n : ℕ) [Fact r.Prime], 2 < r →
      ∀ (B : LinearMap.BilinForm (ZMod r) (Fin n → ZMod r)),
        B.IsSymm → B.Nondegenerate →
        ∀ c : Fin n → ZMod r,
          (∑ x : Fin n → ZMod r, ZMod.stdAddChar (B c x)) =
            if c = 0 then (r : ℂ) ^ n else 0 := by
  sorry

end OMA.S_arxiv_1808_03245
