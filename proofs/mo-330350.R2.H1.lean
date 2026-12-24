import OMAReductions.R_mo_330350_R2

/- Credit: @bigdegenenergy. -/

theorem OMA.solution : OMA.R_mo_330350_R2.H1 := by
  classical
  intro k V _ _ C hk hcard hinter hcommon
  obtain ⟨p, hp⟩ := hcommon
  let zero : Fin k := ⟨0, hk⟩
  -- Relabel each clique's colours so that its centre gets the same colour.
  let e (i : Fin k) : (C i : Type) ≃ Fin k := (C i).equivFinOfCardEq (hcard i)
  let g (i : Fin k) : (C i : Type) ≃ Fin k :=
    (e i).trans (Equiv.swap (e i ⟨p, hp i⟩) zero)
  have hg (i : Fin k) : g i ⟨p, hp i⟩ = zero :=
    Equiv.swap_apply_left _ _
  let f (v : V) : Fin k :=
    if h : ∃ i, v ∈ C i then g h.choose ⟨v, h.choose_spec⟩ else zero
  -- The chosen clique does not matter: different cliques intersect only at p.
  have hf (i : Fin k) (v : V) (hv : v ∈ C i) : f v = g i ⟨v, hv⟩ := by
    have h : ∃ j, v ∈ C j := ⟨i, hv⟩
    dsimp only [f]
    rw [dif_pos h]
    by_cases hij : h.choose = i
    · cases hij
      rfl
    · have hvp : v = p :=
        Finset.card_le_one_iff.mp (hinter _ _ hij)
          (Finset.mem_inter.mpr ⟨h.choose_spec, hv⟩)
          (Finset.mem_inter.mpr ⟨hp _, hp i⟩)
      subst v
      rw [hg, hg]
  refine ⟨f, ?_⟩
  intro i u hu v hv huv
  change u ∈ C i at hu
  change v ∈ C i at hv
  rw [hf i u hu, hf i v hv] at huv
  exact congrArg Subtype.val ((g i).injective huv)
