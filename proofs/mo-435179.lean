import OMAStatements.S_mo_435179
open OMA.S_mo_435179

theorem OMA.solution : type_of% @OMA.S_mo_435179.main := by
  intro L _ w
  constructor
  · intro h a
    let v := (aᶜ ⇨ w) ⊓ (aᶜᶜ ⇨ w)
    have hw : w ≤ v := le_inf (le_himp_iff.mpr inf_le_left) (le_himp_iff.mpr inf_le_left)
    have he : v ⊓ (aᶜ ⊔ aᶜᶜ) ≤ w := by
      rw [inf_sup_left]
      exact sup_le (le_himp_iff.mp (show v ≤ aᶜ ⇨ w from inf_le_left))
        (le_himp_iff.mp (show v ≤ aᶜᶜ ⇨ w from inf_le_right))
    have hh := h v hw (by
      refine ⟨[aᶜ], by simp, ?_⟩
      simp only [List.foldr_cons, List.foldr_nil, inf_top_eq]
      exact le_antisymm (le_inf he inf_le_right) (inf_le_inf_right _ hw))
    exact hh.le
  · intro h v hw
    rintro ⟨us, hu, he⟩
    have cancel : ∀ (ds : List L), (∀ u ∈ ds, uᶜᶜ = u) → ∀ x : L,
        x ⊓ ds.foldr (fun u d => (u ⊔ uᶜ) ⊓ d) ⊤ ≤ w → x ≤ w := by
      intro ds
      induction ds with
      | nil => simp
      | cons u ds ih =>
        intro hr x hx
        have hr' : uᶜᶜ = u := hr u (by simp)
        have hs : x ⊓ (u ⊔ uᶜ) ≤ w := ih (fun z hz => hr z (by simp [hz])) _ (by simpa [inf_assoc] using hx)
        rw [inf_sup_left, sup_le_iff] at hs
        apply le_trans _ (h u)
        exact le_inf (le_himp_iff.mpr hs.2) (le_himp_iff.mpr (by simpa only [hr'] using hs.1))
    exact le_antisymm (cancel us hu v (he.trans_le inf_le_left)) hw
