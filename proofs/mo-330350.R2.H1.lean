import OMAReductions.R_mo_330350_R2

theorem OMA.solution : OMA.R_mo_330350_R2.H1 := by
  intro k V _ _ C hk hcard hinter ⟨p, hp⟩
  classical
  let f0 : Fin k := ⟨0, Nat.zero_lt_of_lt hk⟩
  have hext (i : Fin k) :
      ∃ g : C i ≃ (Finset.univ : Finset (Fin k)),
        ∀ x : C i, (x : V) = p → (g x : Fin k) = f0 := by
    let s : Set (C i) := {x | (x : V) = p}
    have hm : Set.MapsTo (fun _ : C i => f0) s (Finset.univ : Finset (Fin k)) :=
      fun _ _ => Finset.mem_univ _
    have hi : Set.InjOn (fun _ : C i => f0) s := by
      intro a ha b hb _
      exact Subtype.ext (ha.trans hb.symm)
    exact hm.exists_equiv_extend_of_card_eq (by simp [hcard i]) hi
  choose g hg using hext
  let c (v : V) : Fin k :=
    if h : ∃ i, v ∈ C i then (g h.choose ⟨v, h.choose_spec⟩ : Fin k)
    else f0
  have hagree (i : Fin k) (v : V) (hv : v ∈ C i) :
      c v = (g i ⟨v, hv⟩ : Fin k) := by
    have h : ∃ j, v ∈ C j := ⟨i, hv⟩
    dsimp only [c]
    rw [dif_pos h]
    by_cases hij : h.choose = i
    · revert hv
      rw [← hij]
      intro hv
      rfl
    · have hvp : v = p :=
        Finset.card_le_one.mp (hinter h.choose i hij)
          v (Finset.mem_inter.mpr ⟨h.choose_spec, hv⟩)
          p (Finset.mem_inter.mpr ⟨hp h.choose, hp i⟩)
      rw [hg h.choose _ hvp, hg i _ hvp]
  refine ⟨c, ?_⟩
  intro i u hu v hv huv
  rw [hagree i u hu, hagree i v hv] at huv
  exact congrArg Subtype.val ((g i).injective (Subtype.ext huv))
