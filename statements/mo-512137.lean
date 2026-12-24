import Mathlib

/-!
https://mathoverflow.net/questions/512137

The question asks how the kernel description in the proof of Linton's
Lemma 4.2 gives a free-by-solvable group in the torsion case. The starting
data are the supplied map to a solvable group and an isomorphism of its
kernel with a free product of cyclic groups. The conclusion is that some
ordinary derived subgroup is free, which is equivalent to being
free-by-solvable. The indexed factors need not be finite or finitely
many, so the free factor in Linton's kernel description can be split into
infinite cyclic factors. This formalizes the missing implication using
the supplied homomorphism.
Already answered at the source, in a comment: there is no posted answer, but
the asker sketches a Kurosh argument and a comment confirms that this approach
works, noting that the kernel, a free product of cyclic groups, maps to Z/n
with free kernel by the Kurosh subgroup theorem. Lemma 2.5 of arXiv:2606.13933
also verifies the implication. This pair is a checked proof of it.
Credit: @mjkang-estrella
-/

namespace OMA.S_mo_512137

universe u

theorem main : ∀ {G Q ι : Type u} [Group G] [Group Q] [Group.IsSolvable Q]
    (φ : G →* Q) (C : ι → Type u) [∀ i, Group (C i)],
    (∀ i, IsCyclic (C i)) →
      (φ.ker ≃* Monoid.CoprodI C) → ∃ n : ℕ, IsFreeGroup (derivedSeries G n) := by
  sorry

end OMA.S_mo_512137
