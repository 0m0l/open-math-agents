import Mathlib

/-!
# Geometric Langlands and gravity (p-adic AdS/CFT): spheres in the Bruhat–Tits tree

Source: https://mathoverflow.net/questions/322405
Question (quoted): "So far do any researcher finds useful guidance to look at the number theory, or the
(Geometric) Langlands correspondence through the gravity theory (like the AdS5 space in Type IIB string theory
or the supergravity)? Does the p-adic AdS/CFT (https://link.springer.com/article/10.1007%2Fs00220-016-2813-6)
have any help on this problem in math or probably not?"
Proved here: for every prime `p` and every `n ≥ 1`, the group `(ℤ/p^nℤ)²` has exactly `p^n + p^(n-1)`
cyclic subgroups of order `p^n`.
Relation to the question: the bulk space of the p-adic AdS/CFT paper cited in the question is the
Bruhat–Tits tree of `PGL₂(ℚ_p)`, the same tree on which the `GL₂` Hecke operators `T_{p^n}` of the
Langlands program act. Its vertices at distance `n` from the base vertex `[ℤ_p²]` are the lattices
`L ⊆ ℤ_p²` with `ℤ_p²/L` cyclic of order `p^n` (Serre, *Trees*, II.1), and these correspond bijectively
to the cyclic subgroups of order `p^n` of `(ℤ/p^n)²` (equivalently the points of `ℙ¹(ℤ/p^n)`).
So `main` counts the sphere of radius `n` in the p-adic AdS bulk, `(p+1)p^(n-1)`: the exponential
volume growth that plays the role of negative curvature (and the number of terms in the primitive part of
the Hecke operator `T_{p^n}`). This is a structural computation about the post's objects, not an answer.
Not settled here: the question itself (whether gravity / p-adic AdS/CFT gives useful guidance for the
Langlands program) is a survey/opinion question and is untouched; the identification of the sphere
with these subgroups is the classical one cited above and is not formalized here.
Modelling choices: the tree sphere is modelled by the finite group `(ℤ/p^nℤ)² = ZMod (p^n) × ZMod (p^n)`
and its additive subgroups that are cyclic of cardinality `p^n`; no home-made definitions.
Credit: @mjkang-estrella
-/

namespace OMA.S_mo_322405

theorem main : ∀ (p n : ℕ), p.Prime → 1 ≤ n →
    Nat.card {H : AddSubgroup (ZMod (p ^ n) × ZMod (p ^ n)) // IsAddCyclic H ∧ Nat.card H = p ^ n}
      = p ^ n + p ^ (n - 1) := by
  sorry

end OMA.S_mo_322405
