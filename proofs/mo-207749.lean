import OMAStatements.S_mo_207749
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_207749.main := by
  let C : (α : Type) → PartialOrder α → Prop := fun α _ =>
    IsEmpty α ∨ (∃ t : α, ∀ x, x ≤ t) ∨ (∃ t : α, ∀ x, t ≤ x) ∨
      ∃ p : α → Prop, (∃ x, p x) ∧ (∃ x, ¬ p x) ∧ ∀ x y, x ≤ y → (p x ↔ p y)
  have hiso : ∀ (α β : Type) [PartialOrder α] [PartialOrder β], (α ≃o β) →
      C α inferInstance → C β inferInstance := by
    rintro α β _ _ e (h | ⟨t, ht⟩ | ⟨t, ht⟩ | ⟨p, ⟨s, hs⟩, ⟨u, hu⟩, hp⟩)
    · exact Or.inl e.symm.isEmpty
    · exact Or.inr (Or.inl ⟨e t, fun x => by simpa using e.monotone (ht (e.symm x))⟩)
    · exact Or.inr (Or.inr (Or.inl ⟨e t, fun x => by simpa using e.monotone (ht (e.symm x))⟩))
    · exact Or.inr (Or.inr (Or.inr ⟨p ∘ e.symm, ⟨e s, by simpa⟩, ⟨e u, by simpa⟩,
        fun x y h => hp _ _ (e.symm.monotone h)⟩))
  refine ⟨C, fun _ _ h => Or.inl h, hiso, fun α β _ _ hα hβ => ?_,
    fun _ _ _ => Or.inr (Or.inl ⟨⊤, fun _ => le_top⟩),
    fun _ _ _ => Or.inr (Or.inr (Or.inl ⟨⊥, fun _ => bot_le⟩)), ?_, ?_⟩
  · rcases isEmpty_or_nonempty α with ha | hneα
    · exact hiso β (α ⊕ β) ⟨(Equiv.emptySum α β).symm, by intro x y; simp⟩ hβ
    rcases isEmpty_or_nonempty β with hb | hneβ
    · exact hiso α (α ⊕ β) ⟨(Equiv.sumEmpty α β).symm, by intro x y; simp⟩ hα
    obtain ⟨a⟩ := hneα; obtain ⟨b⟩ := hneβ
    exact Or.inr (Or.inr (Or.inr ⟨fun z : α ⊕ β => z.isLeft = true, ⟨.inl a, rfl⟩, ⟨.inr b, by simp⟩, by
      rintro (x | x) (y | y) h <;> simp at h ⊢⟩))
  · rintro α _ a b c d hab hac had hbc hbd hcd hcov hle (h | ⟨t, ht⟩ | ⟨t, ht⟩ | ⟨p, ⟨s, hs⟩, ⟨u, hu⟩, hp⟩)
    · exact h.false a
    · have h1 := (hle c t).mp (ht c); have h2 := (hle d t).mp (ht d)
      rcases h1 with _ | ⟨_ | _, -⟩ <;> rcases h2 with _ | ⟨_ | _, -⟩ <;> simp_all
    · have h1 := (hle t a).mp (ht a); have h2 := (hle t b).mp (ht b)
      rcases h1 with _ | ⟨-, _ | _⟩ <;> rcases h2 with _ | ⟨-, _ | _⟩ <;> simp_all
    · have ha := hp a c ((hle a c).2 (Or.inr ⟨Or.inl rfl, Or.inl rfl⟩))
      have hb := hp b c ((hle b c).2 (Or.inr ⟨Or.inr rfl, Or.inl rfl⟩))
      have hd := hp a d ((hle a d).2 (Or.inr ⟨Or.inl rfl, Or.inr rfl⟩))
      have all : ∀ x, p x ↔ p c := fun x => by
        rcases hcov x with rfl | rfl | rfl | rfl <;> tauto
      exact hu ((all u).2 ((all s).1 hs))
  · rintro α _ a b c d hab hac had hbc hbd hcd hcov hle (h | ⟨t, ht⟩ | ⟨t, ht⟩ | ⟨p, ⟨s, hs⟩, ⟨u, hu⟩, hp⟩)
    · exact h.false a
    · have h1 := (hle a t).mp (ht a); have h2 := (hle d t).mp (ht d)
      rcases h1 with _ | _ | _ | _ <;> rcases h2 with _ | _ | _ | _ <;> simp_all
    · have h1 := (hle t a).mp (ht a); have h2 := (hle t d).mp (ht d)
      rcases h1 with _ | _ | _ | _ <;> rcases h2 with _ | _ | _ | _ <;> simp_all
    · have ha := hp a b ((hle a b).2 (Or.inr (Or.inl ⟨rfl, rfl⟩)))
      have hc := hp c b ((hle c b).2 (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))))
      have hd := hp c d ((hle c d).2 (Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩))))
      have all : ∀ x, p x ↔ p b := fun x => by
        rcases hcov x with rfl | rfl | rfl | rfl <;> tauto
      exact hu ((all u).2 ((all s).1 hs))
