import OMAStatements.S_mo_9996

namespace OMA.P_mo_9996

lemma single_inj {S : Type} [DecidableEq S] {b d : S}
    (h : (Pi.single b (1 : ZMod 3) : S → ZMod 3) = Pi.single d 1) : b = d := by
  by_contra hne
  have := congrFun h b
  simp [Pi.single_apply, hne] at this

lemma pair_mem {S : Type} [DecidableEq S] {a b c d : S}
    (h : (Pi.single a (1 : ZMod 3) : S → ZMod 3) + Pi.single b 1 =
      Pi.single c 1 + Pi.single d 1) : a = c ∨ a = d := by
  by_contra hne
  push_neg at hne
  have := congrFun h a
  simp only [Pi.add_apply, Pi.single_apply, if_neg hne.1, if_neg hne.2] at this
  by_cases hab : a = b
  · subst hab
    simp at this
    revert this
    decide
  · simp [hab] at this

lemma pair_eq {S : Type} [DecidableEq S] {a b c d : S}
    (h : (Pi.single a (1 : ZMod 3) : S → ZMod 3) + Pi.single b 1 =
      Pi.single c 1 + Pi.single d 1) : (a = c ∧ b = d) ∨ (a = d ∧ b = c) := by
  rcases pair_mem h with hac | had
  · subst hac
    left
    exact ⟨rfl, single_inj (add_left_cancel h)⟩
  · subst had
    right
    refine ⟨rfl, single_inj ?_⟩
    rw [add_comm (Pi.single c 1)] at h
    exact add_left_cancel h

end OMA.P_mo_9996

theorem OMA.solution : type_of% @OMA.S_mo_9996.main := by
  intro S _ _ _ f
  constructor
  · rintro ⟨G, _, _, g, h, hf⟩ x y
    rw [hf, hf, add_comm]
  · intro hsym
    classical
    let g : S → (S → ZMod 3) := fun x => Pi.single x 1
    let h : (S → ZMod 3) → S := fun v =>
      if hv : ∃ p : S × S, g p.1 + g p.2 = v then f hv.choose.1 hv.choose.2
      else Classical.arbitrary S
    refine ⟨S → ZMod 3, inferInstance, inferInstance, g, h, ?_⟩
    intro x y
    have hv : ∃ p : S × S, g p.1 + g p.2 = g x + g y := ⟨(x, y), rfl⟩
    simp only [h, dif_pos hv]
    have hc := hv.choose_spec
    rcases OMA.P_mo_9996.pair_eq hc with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [h1, h2]
    · rw [h1, h2, hsym]
