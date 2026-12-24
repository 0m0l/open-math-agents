import OMAStatements.S_mo_427358

namespace OMA.Mo427358

open OMA.S_mo_427358

theorem u_two (n : ℕ) : u 2 n = 2 ^ n := by
  have hL : IsLeast {k | ∃ P : Finset (Fin n → Fin 2), P.card = k ∧ Avoiding 2 n P} (2 ^ n) := by
    constructor
    · refine ⟨Finset.univ, by simp, ?_⟩
      intro r
      refine ⟨fun i => r i + 1, Finset.mem_univ _, ?_⟩
      intro i
      have : ∀ a : Fin 2, a ≠ a + 1 := by decide
      exact this (r i)
    · rintro k ⟨P, rfl, hP⟩
      have hsub : (Finset.univ : Finset (Fin n → Fin 2)) ⊆ P := by
        intro q _
        obtain ⟨p, hp, hpq⟩ := hP (fun i => q i + 1)
        have : p = q := by
          funext i
          have h2 : ∀ a b : Fin 2, a + 1 ≠ b → b = a := by decide
          exact h2 _ _ (hpq i)
        subst this; exact hp
      have := Finset.card_le_card hsub
      simpa using this
  exact hL.csInf_eq

theorem u_big (m n : ℕ) (h : n < m) : u m n = n + 1 := by
  have hL : IsLeast {k | ∃ P : Finset (Fin n → Fin m), P.card = k ∧ Avoiding m n P} (n + 1) := by
    constructor
    · -- constant words on the letters 0..n
      let c : Fin (n + 1) → (Fin n → Fin m) := fun a _ => ⟨a.val, by omega⟩
      by_cases hn : n = 0
      · subst hn
        refine ⟨{fun i => i.elim0}, by simp, ?_⟩
        intro r
        exact ⟨fun i => i.elim0, by simp, fun i => i.elim0⟩
      · have hc : Function.Injective c := by
          intro a b hab
          have h0 : (⟨0, Nat.pos_of_ne_zero hn⟩ : Fin n) = ⟨0, Nat.pos_of_ne_zero hn⟩ := rfl
          have := congrFun hab ⟨0, Nat.pos_of_ne_zero hn⟩
          simp only [c, Fin.mk.injEq] at this
          exact Fin.ext this
        refine ⟨Finset.univ.image c, by rw [Finset.card_image_of_injective _ hc]; simp, ?_⟩
        intro r
        -- some letter among 0..n is not used by r
        have hnot : ∃ a : Fin (n + 1), ∀ i, r i ≠ ⟨a.val, by omega⟩ := by
          by_contra hcon
          push_neg at hcon
          choose f hf using hcon
          have hinj : Function.Injective f := by
            intro a b hab
            have h1 := hf a
            have h2 := hf b
            rw [hab] at h1
            have : (⟨a.val, by omega⟩ : Fin m) = ⟨b.val, by omega⟩ := h1.symm.trans h2
            exact Fin.ext (Fin.mk.inj this)
          have := Fintype.card_le_of_injective f hinj
          simp at this
        obtain ⟨a, ha⟩ := hnot
        exact ⟨c a, Finset.mem_image_of_mem _ (Finset.mem_univ _), fun i => ha i⟩
    · rintro k ⟨P, rfl, hP⟩
      by_contra hlt
      push_neg at hlt
      have hle : Fintype.card P ≤ Fintype.card (Fin n) := by simp; omega
      obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le hle
      have hm : 0 < m := by omega
      let r : Fin n → Fin m := fun i =>
        if hh : ∃ p : P, e p = i then (Classical.choose hh).1 i else ⟨0, hm⟩
      obtain ⟨p, hp, hpr⟩ := hP r
      have : r (e ⟨p, hp⟩) = p (e ⟨p, hp⟩) := by
        have hh : ∃ q : P, e q = e ⟨p, hp⟩ := ⟨_, rfl⟩
        simp only [r, dif_pos hh]
        have := e.injective (Classical.choose_spec hh)
        rw [this]
      exact hpr _ this
  exact hL.csInf_eq

end OMA.Mo427358

theorem OMA.solution : type_of% @OMA.S_mo_427358.main :=
  ⟨OMA.Mo427358.u_two, fun m n h => OMA.Mo427358.u_big m n h⟩
