import Mathlib.RingTheory.Flat.FaithfullyFlat.Basic
import Mathlib.RingTheory.Algebraic.Basic
import Mathlib.RingTheory.Finiteness.Subalgebra

/-!
# G-torsor whose ring of regular functions is a field.

Source: https://mathoverflow.net/questions/104584

In the top comment answering negatively over any field `k`, Brian Conrad reduces the problem
to the following purely algebraic theorem: if a field extension `F / k` is exhausted by a
family of finitely generated `k`-subalgebras `A_i ⊆ F` over each of which `F` is faithfully
flat, then each `A_i` is a field (finite over `k` by Zariski's lemma), and consequently `F`
is algebraic over `k` (hence has transcendence degree `0`).
-/

namespace OMA.S_mo_104584

/-- If a field extension `F / k` is exhausted by finitely generated `k`-subalgebras `A_i`
such that `F` is faithfully flat over each `A_i`, then every `A_i` is a field and `F / k`
is algebraic. -/
theorem main :
    ∀ (k F ι : Type) [Field k] [Field F] [Algebra k F] (A : ι → Subalgebra k F),
      (∀ i, (A i).FG) →
      (∀ i, Module.FaithfullyFlat (A i) F) →
      (∀ x : F, ∃ i, x ∈ A i) →
      (∀ i, IsField (A i)) ∧ Algebra.IsAlgebraic k F := by
  sorry

end OMA.S_mo_104584
