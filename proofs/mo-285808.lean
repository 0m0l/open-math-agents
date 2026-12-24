import OMAStatements.S_mo_285808

open OMA.S_mo_285808



theorem OMA.solution : type_of% @OMA.S_mo_285808.main := by
  intro V X _ G f w m
  constructor
  · constructor
    · rintro ⟨he, hn⟩ v u hv h
      obtain ⟨k, hk⟩ := he u
      rw [← hn u k hk]
      exact hn v _ (.step hv h hk)
    · intro hd
      constructor
      · intro v
        induction h : G.dist v w using Nat.strongRecOn generalizing v with
        | _ n ih =>
          by_cases hv : v = w
          · subst v; exact ⟨0, .stop⟩
          · obtain ⟨u, hu⟩ := m _ hv
            have hh := hd v u hv hu
            obtain ⟨k, hk⟩ := ih (G.dist u w) (by omega) _ rfl
            exact ⟨_, .step hv hu hk⟩
      · intro v k hk
        induction hk with
        | stop => simp
        | step hv h _ ih => rw [ih]; exact hd _ _ hv h
  · rintro h ⟨bound, hb⟩
    obtain ⟨v,u,hadj,hlt⟩ := h (bound 1)
    have hle := hb v u
    rw [G.dist_eq_one_iff_adj.mpr hadj] at hle
    linarith
