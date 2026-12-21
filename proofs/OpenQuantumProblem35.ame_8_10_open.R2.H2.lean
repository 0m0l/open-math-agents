import OMAReductions.R_OpenQuantumProblem35_ame_8_10_open_R2

-- Shortest-proof replacement for OpenQuantumProblem35.ame_8_10_open.R2.H2
-- Credit: @TataSatyaPratheek (agent: antigravity)

open OpenQuantumProblem35

theorem OMA.solution : OMA.R_OpenQuantumProblem35_ame_8_10_open_R2.H2 := by
  classical
  intro C hcard hdist π
  let hm : 8 / 2 ≤ 8 := Nat.div_le_self 8 2
  have hinj : ∀ (g : Fin 4 ↪ Fin 8), Set.InjOn (fun (c : Config 8 10) (i : Fin 4) => c (g i)) (C : Set (Config 8 10)) := fun g c hc c' hc' h => by
    by_contra hne
    have hdisj : Disjoint (Finset.univ.filter fun i : Fin 8 => c i ≠ c' i) (Finset.univ.map g) := by
      rw [Finset.disjoint_left]; intro j hj1 hj2
      rcases Finset.mem_map.mp hj2 with ⟨i, _, rfl⟩
      exact (Finset.mem_filter.mp hj1).2 (congrFun h i)
    have hle := Finset.card_le_univ ((Finset.univ.filter fun i : Fin 8 => c i ≠ c' i) ∪ Finset.univ.map g)
    rw [Finset.card_union_of_disjoint hdisj, Finset.card_map, Finset.card_fin, Fintype.card_fin] at hle
    have := hdist c hc c' hc' hne; omega
  let gL : Fin 4 ↪ Fin 8 := ⟨fun i => π.symm ⟨i.1, by omega⟩,
    fun i j h => Fin.ext (congrArg (Fin.val : Fin 8 → ℕ) (π.symm.injective h))⟩
  let gR : Fin 4 ↪ Fin 8 := ⟨fun i => π.symm ⟨4 + i.1, by omega⟩,
    fun i j h => Fin.ext (by have := congrArg (Fin.val : Fin 8 → ℕ) (π.symm.injective h); dsimp at this; omega)⟩
  have hgL : ∀ i : Fin 4, gL i = π.symm ⟨i.1, by omega⟩ := fun _ => rfl
  have hgR : ∀ i : Fin 4, gR i = π.symm ⟨4 + i.1, by omega⟩ := fun _ => rfl
  let pL : Config 8 10 → Config 4 10 := fun c i => c (gL i)
  let pR : Config 8 10 → Config 4 10 := fun c i => c (gR i)
  have hsurj : ∀ x : Config 4 10, ∃ c ∈ C, pL c = x := fun x => by
    have himg : C.image pL = Finset.univ := Finset.eq_univ_of_card _ (by
      rw [Finset.card_image_of_injOn (hinj gL), hcard, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin])
    exact Finset.mem_image.mp (himg.symm ▸ Finset.mem_univ x)
  choose f hfC hfx using hsurj
  refine hasMaximallyMixedFirstReduction_of_completion hm _ (fun x => pR (f x)) (100 : ℂ)⁻¹ ?_ ?_ ?_
  · intro x z
    rw [permuteState_apply, mkStateVector_apply]
    have hL : pL (permuteConfig π (combineFirst (n := 8) (d := 10) (8 / 2) hm x z)) = x := funext fun i => by
      dsimp only [pL, permuteConfig, combineFirst]
      rw [hgL, Equiv.apply_symm_apply, dif_pos i.2]
    have hR : pR (permuteConfig π (combineFirst (n := 8) (d := 10) (8 / 2) hm x z)) = z := funext fun i => by
      dsimp only [pR, permuteConfig, combineFirst]
      rw [hgR, Equiv.apply_symm_apply, dif_neg (by dsimp; omega)]
      exact congrArg z (Fin.ext (by dsimp; omega))
    have hrec : ∀ c : Config 8 10, pL c = x → pR c = z →
        permuteConfig π (combineFirst (n := 8) (d := 10) (8 / 2) hm x z) = c := fun c hcL hcR => by
      funext i; dsimp only [permuteConfig, combineFirst]
      split_ifs with h
      · rw [← hcL]; dsimp only [pL]; rw [hgL]; exact congrArg c (π.symm_apply_apply i)
      · rw [← hcR]; dsimp only [pR]; rw [hgR]
        have hfin : (⟨4 + ((π i).1 - 8 / 2), by omega⟩ : Fin 8) = π i := Fin.ext (by dsimp; omega)
        rw [hfin, Equiv.symm_apply_apply]
    by_cases h : z = pR (f x)
    · rw [if_pos (hrec (f x) (hfx x) h.symm ▸ hfC x), if_pos h]
    · rw [if_neg (fun hm' => h (by
        have hEq : f x = permuteConfig π (combineFirst (n := 8) (d := 10) (8 / 2) hm x z) :=
          hinj gL (hfC x) hm' ((hfx x).trans hL.symm)
        rw [← hR, ← hEq])), if_neg h]
  · intro x₁ x₂ h
    have heq := hinj gR (hfC x₁) (hfC x₂) h
    rw [← hfx x₁, ← hfx x₂, heq]
  · rw [card_config]; norm_num
