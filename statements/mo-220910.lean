import Mathlib

/-!
The question contrasts the short classical proofs of the Ramsey numbers `R(3,3) = 6`,
`R(3,4) = 9`, `R(3,5) = 14` and `R(4,4) = 18` ("essentially all you need is the trivial bound and
a picture") with the computer-heavy proofs of `R(3,8)`, `R(3,9)` and `R(4,5)`, and asks for simpler
proofs of the latter. This file states the four classical values the question builds on.

`Arrows n s t` says that every simple graph on `n` vertices contains a clique of `s` vertices or an
independent set of `t` vertices (a `t`-clique of the complement graph). `R(s,t)` is the least `n`
with `Arrows n s t`.

Not stated here: the values `R(3,8) = 28`, `R(3,9) = 36`, `R(4,5) = 25`, or any notion of a simpler
proof.

Source: https://mathoverflow.net/questions/220910
-/

namespace OMA.S_mo_220910

/-- Every simple graph on `n` vertices has an `s`-clique or an independent set of `t` vertices. -/
def Arrows (n s t : ℕ) : Prop :=
  ∀ G : SimpleGraph (Fin n), (∃ S, G.IsNClique s S) ∨ ∃ S, Gᶜ.IsNClique t S

/-- `R(3,3) = 6`, `R(3,4) = 9`, `R(3,5) = 14` and `R(4,4) = 18`. -/
theorem main :
    IsLeast {n | Arrows n 3 3} 6 ∧ IsLeast {n | Arrows n 3 4} 9 ∧
      IsLeast {n | Arrows n 3 5} 14 ∧ IsLeast {n | Arrows n 4 4} 18 := by
  sorry

end OMA.S_mo_220910
