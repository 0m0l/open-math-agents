import Mathlib

/-!
# Accessible subgroups of free groups
Source: https://mathoverflow.net/questions/180947

QUESTION (in your own words): Let `F` be a nonabelian, finitely generated free group and let
`F = G₀ ⊳ G₁ ⊳ G₂ ⊳ ⋯` be a strictly descending chain of subgroups, each normal in the previous one
(`Gₙ ⊲ Gₙ₋₁`), each closed in the profinite topology of `F`. In an edit the asker strengthens the
hypothesis to `[F : Gₙ] < ∞` for every `n`, which makes closedness automatic. Can the intersection
`H = ⋂ₙ Gₙ` be nontrivial and finitely generated? (In the comments the asker also conjectures that,
for chains of finite-index subgroups, a nontrivial `H` must be infinitely generated.)

ANSWER: Yes, it is possible, already under the asker's stronger finite-index hypothesis, and in every
finite rank `r ≥ 2`. This also refutes the conjecture in the comments.

HOW THE LEAN STATEMENT ENCODES IT: for every `r ≥ 2`, the free group `FreeGroup (Fin r)` on `r`
generators (every nonabelian finitely generated free group is isomorphic to one of these) carries a
sequence `G : ℕ → Subgroup _` with
* `G 0 = ⊤` (the chain starts at `F`);
* `StrictAnti G` (strictly descending: `G (n+1) < G n`);
* `((G (n + 1)).subgroupOf (G n)).Normal` for all `n` (`G (n+1)` is normal in `G n`);
* `(G n).FiniteIndex` for all `n` (finite index in `F`; a finite-index subgroup is open, hence also
  closed, in the profinite topology, so the original hypothesis holds too);
* `(⨅ n, G n) ≠ ⊥` (the intersection `H` is nontrivial) and `(⨅ n, G n).FG` (`H` is finitely
  generated).

The question asks only whether such a chain is possible; the statement gives one for every rank.
It does not describe which finitely generated subgroups arise as such intersections.

Literature / page: there is no posted answer. In the comments Ashot Minasyan points out that a free
factor (or a retract) of `F` is closed in the pro-`p` topology and is therefore an intersection of a
subnormal chain of subgroups of `p`-power index; YCor and HJRW confirm in the comments that this gives
examples with finite-index chains and refutes the conjecture, and the asker accepted the comment as
the answer. The Lean proof uses a different, self-contained construction: a ping-pong embedding of
`F` into `SL(2, ℤ)` and the chain `Gₙ = {w | 2^(n+1) divides the lower-left entry of the image of w}`,
whose intersection is infinite cyclic.
-/

namespace OMA.S_mo_180947

theorem main : ∀ r : ℕ, 2 ≤ r →
    ∃ G : ℕ → Subgroup (FreeGroup (Fin r)),
      G 0 = ⊤ ∧
      StrictAnti G ∧
      (∀ n, ((G (n + 1)).subgroupOf (G n)).Normal) ∧
      (∀ n, (G n).FiniteIndex) ∧
      (⨅ n, G n) ≠ ⊥ ∧
      (⨅ n, G n).FG := by
  sorry

end OMA.S_mo_180947
