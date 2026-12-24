import OMAStatements.S_mo_373221
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_373221.main := by
  intro Γ G F I _ _ _ _ _ _ T _ _ x hcomm htr hind
  have key : ∀ f : ∀ i, T i → F, (∀ i, OMA.S_mo_373221.Descends Γ G F (T i) (f i)) →
      OMA.S_mo_373221.ConstantSection Γ G F ∨
      ((∀ i, OMA.S_mo_373221.Small Γ G F (f i (x i))) ∧
        ∀ i j, i ≠ j → ∀ g : G, f i (x i) ≠ g • f j (x j)) := by
    intro f hf
    by_cases h : ∃ i j, i ≠ j ∧ ∃ g : G, f i (x i) = g • f j (x j)
    · left
      obtain ⟨i, j, hij, g, he⟩ := h
      have fix : ∀ k : G, k • f i (x i) = f i (x i) := by
        intro k
        obtain ⟨σ, h1, h2⟩ := hind i j hij k
        have a : σ • f i (x i) = k • f i (x i) := by
          rw [← (hf i).2, h1, (hf i).1]
        have b : σ • f i (x i) = f i (x i) := by
          rw [he, hcomm, ← (hf j).2, h2]
        rw [← a, b]
      refine ⟨f i (x i), fix, fun σ => ?_⟩
      obtain ⟨t, ht⟩ := htr i (σ • x i)
      rw [← (hf i).2, ht, (hf i).1, fix]
    · right
      refine ⟨fun i σ => ?_, fun i j hij g he => h ⟨i, j, hij, g, he⟩⟩
      obtain ⟨g, hg⟩ := htr i (σ • x i)
      exact ⟨g, by rw [← (hf i).2, hg, (hf i).1]⟩
  refine ⟨key, fun hfin => ⟨fun hd => ?_, fun hc i => ?_⟩⟩
  · choose f hf using hd
    rcases key f hf with hc | ⟨hs, hne⟩
    · exact hc
    · have : Function.Injective (fun i => (⟨f i (x i), hs i⟩ : {z : F // OMA.S_mo_373221.Small Γ G F z})) := by
        intro i j hij
        by_contra hn
        apply hne i j hn 1
        rw [one_smul]
        exact congrArg Subtype.val hij
      have := Finite.of_injective _ this
      exact (not_finite I).elim
  · obtain ⟨z, hg, hσ⟩ := hc
    exact ⟨fun _ => z, fun g _ => (hg g).symm, fun σ _ => (hσ σ).symm⟩
