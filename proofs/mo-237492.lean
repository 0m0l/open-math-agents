import OMAStatements.S_mo_237492

open OMA.S_mo_237492

theorem OMA.solution : type_of% @OMA.S_mo_237492.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro K _ A
    constructor
    · intro h
      obtain ⟨d, hd⟩ := h 1
      have he := congrFun hd (1 : Fin 2)
      simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_two] using he
    · intro h c
      refine ⟨A 0 0 * c, ?_⟩
      funext i
      fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, h]
  · intro K _ u w huw F E
    have hdiag (A : Matrix (Fin 2) (Fin 2) K) :
        A ∈ E ↔ A 0 1 = 0 ∧ A 1 0 = 0 := by
      change (A * F = F * A ∧ A 1 0 = 0) ↔ _
      constructor
      · rintro ⟨hc, hz⟩
        refine ⟨?_, hz⟩
        have he : A 0 1 * w = u * A 0 1 := by
          simpa [F, Matrix.mul_apply, Fin.sum_univ_two] using
            congrArg (fun M : Matrix (Fin 2) (Fin 2) K => M 0 1) hc
        by_contra hn
        exact huw (mul_right_cancel₀ hn (he.symm.trans (mul_comm (A 0 1) w)))
      · rintro ⟨h01, h10⟩
        refine ⟨?_, h10⟩
        ext i j
        fin_cases i <;> fin_cases j <;>
          simp [F, Matrix.mul_apply, Fin.sum_univ_two, h01, h10, mul_comm]
    refine ⟨hdiag, ?_⟩
    let f : E →ₗ[K] (Fin 2 → K) :=
      { toFun := fun A i => A.val i i
        map_add' := by intros; rfl
        map_smul' := by intros; rfl }
    have hinj : Function.Injective f := by
      intro A B h
      have ha := (hdiag A.val).mp A.property
      have hb := (hdiag B.val).mp B.property
      apply Subtype.ext
      ext i j
      fin_cases i <;> fin_cases j
      · exact congrFun h 0
      · exact ha.1.trans hb.1.symm
      · exact ha.2.trans hb.2.symm
      · exact congrFun h 1
    have hsurj : Function.Surjective f := by
      intro v
      refine ⟨⟨Matrix.diagonal v, (hdiag _).mpr ⟨by simp, by simp⟩⟩, ?_⟩
      funext i
      change Matrix.diagonal v i i = v i
      simp
    rw [LinearEquiv.finrank_eq (LinearEquiv.ofBijective f ⟨hinj, hsurj⟩)]
    simp
  · intro K _ a d D
    constructor
    · rintro ⟨l, hl⟩
      have ha : a = l := by
        simpa [D, Matrix.mulVec, dotProduct, Fin.sum_univ_two] using congrFun hl (0 : Fin 2)
      have hd : d = l := by
        simpa [D, Matrix.mulVec, dotProduct, Fin.sum_univ_two] using congrFun hl (1 : Fin 2)
      exact ha.trans hd.symm
    · intro h
      refine ⟨a, ?_⟩
      funext i
      fin_cases i <;> simp [D, Matrix.mulVec, dotProduct, Fin.sum_univ_two, h]
  · intro K V _ _ _ F W A B hA hB
    have ha (x : V) : A (F x) = F (A x) := LinearMap.congr_fun hA.1 x
    have hb (x : V) : B (F x) = F (B x) := LinearMap.congr_fun hB.1 x
    refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
    · ext x
      change A (F x) + B (F x) = F (A x + B x)
      rw [map_add, ha, hb]
    · intro x hx
      exact W.add_mem (hA.2 x hx) (hB.2 x hx)
    · ext x
      change A (B (F x)) = F (A (B x))
      rw [hb, ha]
    · intro x hx
      exact hA.2 _ (hB.2 x hx)
