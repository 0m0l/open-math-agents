import Mathlib

/-!
# Cayley's theorem: every group embeds in its permutation group

The question recalls that Cayley's theorem holds in ZF, with a uniform choice of embedding for every
group structure on a set `X`, and asks for size bounds on embeddings of abelian groups into smaller
symmetric groups without choice. Formalized here: Cayley's theorem itself, the fact the question starts
from: every group `G` has an injective group homomorphism into the permutations of `G`.

Source: https://mathoverflow.net/questions/511678
-/

namespace OMA.S_mo_511678

theorem main : ∀ (G : Type) [Group G], ∃ f : G →* Equiv.Perm G, Function.Injective f := by
  sorry

end OMA.S_mo_511678
