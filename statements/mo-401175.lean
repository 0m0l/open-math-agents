import Mathlib

/-!
# Q_p contains negative integers that are squares, so no ordered field contains Q_p

Source: https://mathoverflow.net/questions/401175 ("C*-algebras over an extension of Q_p?"),
first comment on the question (score 2). The comment argues that Aut(L/Q_p) has no involution:
by Artin-Schreier its fixed field would be real closed, "but such a field cannot contain Q_p,
since the latter contains negative integers which are squares (1-p for p>2, -7 for p=2)".

Stated here, for the field `ℚ_[p]` of p-adic numbers of Mathlib:
1. for every odd prime p, 1 - p is a square in `ℚ_[p]`;
2. -7 is a square in `ℚ_[2]`;
3. the consequence the comment draws: for every prime p there is no ring homomorphism from
   `ℚ_[p]` to a linearly ordered field (`Field K`, `LinearOrder K`, `IsStrictOrderedRing K`;
   a real closed field is in particular such a field, and a field containing `ℚ_[p]` receives
   such a homomorphism).

Credit: @yhay81

Not stated: the question itself (whether a theory of p-adic C*-algebras is possible, and the
choice of a maximally complete extension of Q_p), and the Artin-Schreier step of the comment.
-/

namespace OMA.S_mo_401175

theorem main :
    (∀ (p : ℕ) [Fact p.Prime], p ≠ 2 → ∃ x : ℚ_[p], x ^ 2 = 1 - (p : ℚ_[p])) ∧
    (∃ x : ℚ_[2], x ^ 2 = -7) ∧
    (∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [LinearOrder K] [IsStrictOrderedRing K],
      ∀ f : ℚ_[p] →+* K, False) := by
  sorry

end OMA.S_mo_401175
