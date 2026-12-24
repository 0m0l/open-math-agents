import OMAStatements.S_mo_207051
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_207051.main := by
  intro R F M I _ _ _ _ _ _ _ _ D U f g
  have hm : ∀ x y : Fˣ, OMA.S_mo_207051.dl D (x*y) = OMA.S_mo_207051.dl D x + OMA.S_mo_207051.dl D y := by
    intro x y
    unfold OMA.S_mo_207051.dl
    rw [Units.val_mul, D.leibniz, smul_add, smul_smul, smul_smul, add_comm]
    have hx : (x:F) ≠ 0 := x.ne_zero
    have hy : (y:F) ≠ 0 := y.ne_zero
    congr 2 <;> field_simp
  have hd : ∀ x y : Fˣ, OMA.S_mo_207051.dl D (x/y) = OMA.S_mo_207051.dl D x - OMA.S_mo_207051.dl D y := by
    intro x y
    have := hm (x/y) y
    rw [div_mul_cancel] at this
    rw [this]; abel
  have hc : ∀ (h : I → Fˣ) i j, OMA.S_mo_207051.cl D h i j = OMA.S_mo_207051.dl D (h i) - OMA.S_mo_207051.dl D (h j) :=
    fun h i j => hd _ _
  have hfg : ∀ i j, OMA.S_mo_207051.cl D (f*g) i j = OMA.S_mo_207051.cl D f i j + OMA.S_mo_207051.cl D g i j := by
    intro i j
    simp only [hc, Pi.mul_apply, hm]; abel
  refine ⟨?_, hfg, ?_, ?_⟩
  · intro i j k
    simp only [hc]; abel
  · intro h
    refine ⟨fun i => OMA.S_mo_207051.dl D (g i), h, fun i j => ?_⟩
    rw [hfg, hc g]; abel
  · constructor
    · rintro ⟨s, hs, h⟩
      obtain ⟨i0⟩ := ‹Nonempty I›
      refine ⟨OMA.S_mo_207051.dl D (f i0) - OMA.S_mo_207051.dl D (g i0) - s i0, fun i => ?_⟩
      have e := h i i0
      rw [hc, hc] at e
      have : OMA.S_mo_207051.dl D (f i) - OMA.S_mo_207051.dl D (g i) - (OMA.S_mo_207051.dl D (f i0) - OMA.S_mo_207051.dl D (g i0) - s i0) = s i := by
        rw [← sub_eq_zero]
        rw [← sub_eq_zero] at e
        rw [← e]; abel
      rw [this]; exact hs i
    · rintro ⟨ω, h⟩
      refine ⟨_, h, fun i j => ?_⟩
      rw [hc, hc]; abel
