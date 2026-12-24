import Mathlib

/-!
# Geometric vs genuine fixed points: finite C_p-sets have two independent invariants

Source: https://mathoverflow.net/questions/355139
Question (quoted): "This seems to say that $X^N \simeq \big(\widetilde{E\mathscr{F}[N]}\otimes X\big)^N
\in \text{Sp}^{G/N}$ (which of course shouldn't be true), since both sides are just constructions that keep
the fixed points data below the orbit $G/N$ by the arguments above. What went wrong?"
Proved here: let `G` be a group of prime order `p`. (1) Two finite `G`-sets `X`, `Y` are isomorphic as
`G`-sets (there is a bijection `e : X ≃ Y` with `e (g • x) = g • e x`) if and only if `|X| = |Y|` and
`|X^G| = |Y^G|`. (2) A pair `(a, b)` of natural numbers is `(|X|, |X^G|)` for some finite `G`-set `X`
if and only if `b ≤ a` and `b ≡ a [MOD p]`.
Relation to the question: this is the finite (pi_0-level) core of the standard counterexample to the
claimed equivalence, for `G = N = C_p` and `X` the sphere spectrum. The objects of `O_G^⊔` (the input of
the effective Burnside category in the post) are finite `G`-sets; the theorem says that their isomorphism
classes form the rank-two monoid `{(a, b) : b ≤ a, b ≡ a mod p}`, so the Burnside ring `A(C_p)` (which is
`π_0` of the genuine fixed points `S^{C_p}`) has rank two, while the fixed-point count `|X^G|` alone, the only
invariant that survives killing the free `G`-sets (the images of transfers from the trivial subgroup, i.e.
the Brauer quotient the asker mentions), is one integer, matching `π_0 Φ^{C_p} S = ℤ`.
Not settled here: the spectrum-level statements are not formalized: the identification
`π_0 (S^G) = A(G)`, `π_0 Φ^G S = ℤ`, and the analysis of the fixed-point formula for `E~F[N] ⊗ X`
(Nardin's Lemma A.18) that the asker uses. The question itself
("what went wrong?") is therefore not answered in Lean; only this finite ingredient is.
Modelling choices: a finite `G`-set is a type with `MulAction G` and `Finite`; `X^G` is Mathlib's
`MulAction.fixedPoints G X`; cardinalities are `Nat.card`; isomorphism of `G`-sets is an `Equiv`
commuting with the actions. `G` is any group with `Nat.card G = p` prime (so `G ≅ C_p`).
Credit: @mjkang-estrella
-/

namespace OMA.S_mo_355139

theorem main : ∀ (G : Type) [Group G] (p : ℕ), p.Prime → Nat.card G = p →
    (∀ (X Y : Type) [MulAction G X] [MulAction G Y] [Finite X] [Finite Y],
      (∃ e : X ≃ Y, ∀ (g : G) (x : X), e (g • x) = g • e x) ↔
        (Nat.card X = Nat.card Y ∧
          Nat.card (MulAction.fixedPoints G X) = Nat.card (MulAction.fixedPoints G Y))) ∧
    (∀ a b : ℕ,
      (∃ (X : Type) (_ : MulAction G X) (_ : Finite X),
          Nat.card X = a ∧ Nat.card (MulAction.fixedPoints G X) = b) ↔
        (b ≤ a ∧ b ≡ a [MOD p])) := by sorry

end OMA.S_mo_355139
