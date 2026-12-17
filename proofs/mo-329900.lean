import OMAStatements.S_mo_329900

theorem OMA.solution : type_of% @OMA.S_mo_329900.main := by
  intro K _ _ n hn
  classical
  let J : Submodule K (Fin n → K) → Ideal (TrivSqZeroExt K (Fin n → K)) := fun W =>
    { carrier := {x | x.fst = 0 ∧ x.snd ∈ W}
      add_mem' := by
        rintro x y ⟨hx1, hx2⟩ ⟨hy1, hy2⟩
        exact ⟨by simp [hx1, hy1], by simpa using W.add_mem hx2 hy2⟩
      zero_mem' := ⟨by simp, by simp⟩
      smul_mem' := by
        rintro c x ⟨hx1, hx2⟩
        refine ⟨by simp [hx1], ?_⟩
        simpa [hx1] using W.smul_mem c.fst hx2 }
  have hJ : ∀ W x, x ∈ J W ↔ x.fst = 0 ∧ x.snd ∈ W := fun W x => Iff.rfl
  let Wof : Ideal (TrivSqZeroExt K (Fin n → K)) → Submodule K (Fin n → K) := fun I =>
    (I.restrictScalars K).comap (TrivSqZeroExt.inrHom K (Fin n → K))
  have hW : ∀ I v, v ∈ Wof I ↔ TrivSqZeroExt.inr v ∈ I := fun I v => Iff.rfl
  have hunit : ∀ I : Ideal (TrivSqZeroExt K (Fin n → K)), I ≠ ⊤ → ∀ x ∈ I, x.fst = 0 := by
    intro I hI x hx
    by_contra h
    exact hI (Ideal.eq_top_of_isUnit_mem I hx
      (TrivSqZeroExt.isUnit_iff_isUnit_fst.2 (isUnit_iff_ne_zero.2 h)))
  have hinr : ∀ x : TrivSqZeroExt K (Fin n → K), x.fst = 0 → TrivSqZeroExt.inr x.snd = x := by
    intro x hx
    ext <;> simp [hx]
  have hJne : ∀ W, W ≠ ⊥ → J W ≠ ⊥ := by
    intro W hW0 hJ0
    obtain ⟨w, hw, hw0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hW0
    have h1 : TrivSqZeroExt.inr w ∈ J W := ⟨by simp, by simpa using hw⟩
    rw [hJ0, Ideal.mem_bot] at h1
    exact hw0 (by simpa using congrArg TrivSqZeroExt.snd h1)
  have hJtop : ∀ W, J W ≠ ⊤ := by
    intro W h
    have h1 : (1 : TrivSqZeroExt K (Fin n → K)) ∈ J W := h ▸ Submodule.mem_top
    simpa using h1.1
  have hWJ : ∀ W, Wof (J W) = W := by
    intro W
    ext v
    rw [hW, hJ]
    simp
  have hJW : ∀ I : Ideal (TrivSqZeroExt K (Fin n → K)), I ≠ ⊤ → J (Wof I) = I := by
    intro I hI
    ext x
    rw [hJ, hW]
    constructor
    · rintro ⟨h1, h2⟩
      rwa [hinr x h1] at h2
    · intro hx
      exact ⟨hunit I hI x hx, by rwa [hinr x (hunit I hI x hx)]⟩
  have hWne : ∀ I : Ideal (TrivSqZeroExt K (Fin n → K)), I ≠ ⊥ → I ≠ ⊤ → Wof I ≠ ⊥ := by
    intro I hI0 hIt h
    apply hI0
    rw [← hJW I hIt, h]
    ext x
    rw [hJ, Ideal.mem_bot, Submodule.mem_bot]
    constructor
    · rintro ⟨h1, h2⟩
      ext <;> simp [h1, h2]
    · rintro rfl
      simp
  refine Nat.card_congr
    { toFun := fun I => if I.1 = ⊤ then ⊥ else Wof I.1
      invFun := fun W => if h : W = ⊥ then ⟨⊤, top_ne_bot⟩ else ⟨J W, hJne W h⟩
      left_inv := ?_
      right_inv := ?_ }
  · rintro ⟨I, hI⟩
    by_cases hIt : I = ⊤
    · subst hIt
      simp
    · simp only [hIt, ↓reduceIte]
      rw [dif_neg (hWne I hI hIt)]
      exact Subtype.ext (hJW I hIt)
  · intro W
    by_cases hW0 : W = ⊥
    · subst hW0
      simp
    · simp only [dif_neg hW0]
      rw [if_neg (hJtop W)]
      exact hWJ W
