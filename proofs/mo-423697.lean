import OMAStatements.S_mo_423697
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_423697.main := by
  intro G D _ _ _ s
  classical
  have key : ∀ p : G × G, ∃ u : Finset D, u.card ≤ 1 ∧
      ((∀ d ∈ u, p.1 • d = p.2 • d) → p.1 = p.2) := by
    intro p
    by_cases hp : ∀ d : D, p.1 • d = p.2 • d
    · exact ⟨∅, by simp, fun _ => FaithfulSMul.eq_of_smul_eq_smul hp⟩
    · obtain ⟨d, hd⟩ := not_forall.mp hp
      exact ⟨{d}, by simp, fun h => absurd (h d (by simp)) hd⟩
  choose f hf1 hf2 using key
  refine ⟨(s ×ˢ s).biUnion f, ?_, ?_⟩
  · have h := Finset.card_biUnion_le_card_mul (s ×ˢ s) f 1 (fun p _ => hf1 p)
    rw [Finset.card_product, mul_one, ← sq] at h
    exact h
  · intro g hg h hh H
    exact hf2 (g, h) (fun d hd => H d
      (Finset.mem_biUnion.mpr ⟨(g, h), Finset.mem_product.mpr ⟨hg, hh⟩, hd⟩))
