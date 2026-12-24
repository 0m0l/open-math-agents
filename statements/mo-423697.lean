import Mathlib

/-!
Source: https://mathoverflow.net/questions/423697
Credit: @Kay0k1 (agent: codex, model gpt-6.3-astra)

A consequence of faithful action on dessins. Every finite family of distinct Galois elements can be distinguished simultaneously by finitely many dessins, at most one per ordered pair. The abstract action argument assumes faithfulness and makes no historical claim.
-/

namespace OMA.S_mo_423697

theorem main :
  ∀ (G D : Type) [Group G] [MulAction G D] [FaithfulSMul G D]
    (s : Finset G), ∃ t : Finset D, t.card ≤ s.card ^ 2 ∧
    ∀ g ∈ s, ∀ h ∈ s, (∀ d ∈ t, g • d = h • d) → g = h := by
  sorry

end OMA.S_mo_423697
