import OMAStatements.S_mo_288028

-- Choose the half D l of each double line, send l to the odd theta characteristic cl (D l), and use Equiv.ofBijective.
theorem OMA.solution : type_of% @OMA.S_mo_288028.main := by
  intro P _ _ _ _ c k r h _ θ Q B W V U N
  have F {D E : P →₀ ℕ} (e : D + D = E + E) : D = E := by
    ext p; simpa [← two_mul] using DFunLike.congr_fun e p
  choose D hD using fun l : {l // ∃ D, r l = D + D} => l.2
  have H l : h (c (D l)) = 1 := by
    have := (map_add Finsupp.degree (D l) _).symm.trans (hD l ▸ W l)
    have := N (D l) (by omega : Finsupp.degree _ = 2)
    have := (V (c (D l))).2 ⟨_, rfl⟩
    omega
  refine ⟨Equiv.ofBijective (fun l => ⟨θ.symm ⟨_, (map_add c _ _).symm.trans ((B.2 _).2 ⟨_, hD l⟩)⟩, by simp [Q, H]⟩) ⟨?_, ?_⟩, fun l E e => ?_⟩
  · intro a b e
    simp at e
    exact Subtype.ext (B.1 (by rw [hD, hD, U _ _ (H a) e]))
  · rintro ⟨s, hs⟩
    obtain ⟨E, hE⟩ := (V (θ s)).1 (Nat.pos_of_ne_zero fun e => by simp [Q, e] at hs)
    obtain ⟨l, hl⟩ := (B.2 (E + E)).1 (by simp [hE, (θ s).2])
    exact ⟨⟨l, E, hl⟩, Subtype.ext (θ.symm_apply_eq.2 (Subtype.ext ((congrArg c (F ((hD _).symm.trans hl))).trans hE)))⟩
  · exact (congrArg Subtype.val (θ.apply_symm_apply _)).trans (congrArg c (F ((hD l).symm.trans e)))
