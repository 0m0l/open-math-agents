import OMAStatements.S_mo_294987
import Mathlib

open CategoryTheory

open OMA.S_mo_294987 in
theorem OMA.solution : type_of% @OMA.S_mo_294987.main := by
  refine ⟨?_, ?_⟩
  · intro C _ J Q A
    constructor
    · rintro ⟨S, hS, hQ⟩
      choose T hT hT' using hQ
      refine ⟨Sieve.bind S.arrows T, J.bind_covering hS hT, ?_⟩
      rintro B h ⟨Y, g, f, H, hg, rfl⟩
      exact hT' f H g hg
    · rintro ⟨S, hS, hQ⟩
      exact ⟨S, hS, fun B f hf => ⟨⊤, J.top_mem B, fun B' g _ => hQ (g ≫ f) (S.downward_closed hf g)⟩⟩
  · refine ⟨Discrete PUnit, inferInstance, ⊥, ⟨⟨PUnit.unit⟩⟩,
      fun A => ⟨⊤, GrothendieckTopology.top_mem _ A, fun _ _ _ => trivial⟩, ?_⟩
    rintro hP
    obtain ⟨B, -, X, t, e, -, he⟩ := hP ⟨PUnit.unit⟩
    have hne : (⊥ : Sieve B) ≠ ⊤ := by
      intro h
      have : (⊤ : Sieve B) (𝟙 B) := trivial
      rw [← h] at this
      exact this
    have hsieve : ∀ S : Sieve B, S = ⊥ ∨ S = ⊤ := by
      intro S
      by_cases h : S (𝟙 B)
      · exact Or.inr ((Sieve.id_mem_iff_eq_top).mp h)
      · left
        ext Y f
        obtain ⟨⟨⟩⟩ := Y
        obtain ⟨⟨⟩⟩ := B
        have : f = 𝟙 _ := Subsingleton.elim _ _
        subst this
        simp only [Sieve.bot_apply, iff_false]
        exact h
    have hbot : ¬ (⊥ : Sieve B) ∈ (⊥ : GrothendieckTopology (Discrete PUnit)) B := by
      rw [GrothendieckTopology.bot_covering]; exact hne
    rcases isEmpty_or_nonempty X with hX | ⟨⟨x⟩⟩
    · apply hbot
      rw [he]
      intro y
      exact isEmptyElim y
    · let s0 : @OpenSieve X t := ⟨∅, fun _ _ _ h => h⟩
      let s1 : @OpenSieve X t := ⟨{⊥}, fun U V hUV hV => by
        simp only [Set.mem_singleton_iff] at hV ⊢
        subst hV; exact le_bot_iff.mp hUV⟩
      let s2 : @OpenSieve X t := ⟨Set.univ, fun _ _ _ _ => trivial⟩
      have h01 : s0 ≠ s1 := by
        intro h
        have : (⊥ : TopologicalSpace.Opens X) ∈ s1.val := rfl
        rw [← h] at this
        exact this
      have h02 : s0 ≠ s2 := by
        intro h
        have : (⊥ : TopologicalSpace.Opens X) ∈ s2.val := trivial
        rw [← h] at this
        exact this
      have h12 : s1 ≠ s2 := by
        intro h
        have : (⊤ : TopologicalSpace.Opens X) ∈ s2.val := trivial
        rw [← h] at this
        have hx : x ∈ (⊤ : TopologicalSpace.Opens X) := trivial
        rw [show (⊤ : TopologicalSpace.Opens X) = ⊥ from this] at hx
        exact hx
      have inj := e.symm.injective
      rcases hsieve (e.symm s0) with a | a <;> rcases hsieve (e.symm s1) with b | b <;>
        rcases hsieve (e.symm s2) with c | c
      all_goals first
        | exact h01 (inj (a.trans b.symm))
        | exact h02 (inj (a.trans c.symm))
        | exact h12 (inj (b.trans c.symm))
