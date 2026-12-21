import OMAStatements.S_mo_507723
import Mathlib

-- Problem: mo-507723
-- Upstream: https://mathoverflow.net/questions/507723
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



theorem OMA.solution : type_of% @OMA.S_mo_507723.main := by
  intro m n k hmn
  have h1 : ∀ x : ZMod (m * n), (ZMod.chineseRemainder hmn x).1
      = ZMod.castHom (dvd_mul_right m n) (ZMod m) x := by
    intro x
    show (ZMod.cast x : ZMod m × ZMod n).1 = _
    rw [Prod.fst_zmod_cast, ZMod.castHom_apply]
  have h2 : ∀ x : ZMod (m * n), (ZMod.chineseRemainder hmn x).2
      = ZMod.castHom (dvd_mul_left n m) (ZMod n) x := by
    intro x
    show (ZMod.cast x : ZMod m × ZMod n).2 = _
    rw [Prod.snd_zmod_cast, ZMod.castHom_apply]
  have hinj : ∀ X Y : Matrix (Fin k ⊕ Fin k) (Fin k ⊕ Fin k) (ZMod (m * n)),
      OMA.S_mo_507723.redL m n k X = OMA.S_mo_507723.redL m n k Y →
      OMA.S_mo_507723.redR m n k X = OMA.S_mo_507723.redR m n k Y → X = Y := by
    intro X Y hL hR
    ext i j
    have hl := congrFun (congrFun hL i) j
    have hr := congrFun (congrFun hR i) j
    simp only [OMA.S_mo_507723.redL, OMA.S_mo_507723.redR, Matrix.map_apply] at hl hr
    apply (ZMod.chineseRemainder hmn).injective
    apply Prod.ext
    · rw [h1, h1, hl]
    · rw [h2, h2, hr]
  refine ⟨fun A B => ⟨Matrix.map_mul, Matrix.map_mul⟩,
    fun A hA => ⟨SymplecticGroup.map_mem hA _, SymplecticGroup.map_mem hA _⟩, ?_⟩
  intro B hB C hC
  have hL : OMA.S_mo_507723.redL m n k
      (Matrix.of fun i j => (ZMod.chineseRemainder hmn).symm (B i j, C i j)) = B := by
    ext i j
    simp only [OMA.S_mo_507723.redL, Matrix.map_apply, Matrix.of_apply]
    rw [← h1, RingEquiv.apply_symm_apply]
  have hR : OMA.S_mo_507723.redR m n k
      (Matrix.of fun i j => (ZMod.chineseRemainder hmn).symm (B i j, C i j)) = C := by
    ext i j
    simp only [OMA.S_mo_507723.redR, Matrix.map_apply, Matrix.of_apply]
    rw [← h2, RingEquiv.apply_symm_apply]
  obtain ⟨A, hAL, hAR⟩ : ∃ A : Matrix (Fin k ⊕ Fin k) (Fin k ⊕ Fin k) (ZMod (m * n)),
      OMA.S_mo_507723.redL m n k A = B ∧ OMA.S_mo_507723.redR m n k A = C := ⟨_, hL, hR⟩
  clear hL hR
  refine ⟨A, ⟨?_, hAL, hAR⟩, ?_⟩
  · rw [SymplecticGroup.mem_iff]
    rw [SymplecticGroup.mem_iff] at hB hC
    apply hinj
    · simp only [OMA.S_mo_507723.redL] at hAL ⊢
      rw [Matrix.map_mul, Matrix.map_mul, Matrix.transpose_map, hAL, Matrix.map_J, hB]
    · simp only [OMA.S_mo_507723.redR] at hAR ⊢
      rw [Matrix.map_mul, Matrix.map_mul, Matrix.transpose_map, hAR, Matrix.map_J, hC]
  · rintro A' ⟨-, hA'L, hA'R⟩
    exact hinj _ _ (hA'L.trans hAL.symm) (hA'R.trans hAR.symm)
