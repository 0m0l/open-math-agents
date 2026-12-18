import OMAStatements.S_mo_314853
import Mathlib

open Polynomial

theorem OMA.solution : type_of% @OMA.S_mo_314853.main := by
  intro k hk
  have hk0 : 0 < k := hk
  let R := (nthRootsFinset k (1 : ℂ))
  have mem : ∀ z : ℂ, z ∈ R ↔ z ^ k = 1 := fun z => mem_nthRootsFinset hk0 1
  have ne0 : ∀ z : ℂ, z ^ k = 1 → z ≠ 0 := by
    rintro z hz rfl
    rw [zero_pow (by omega)] at hz
    exact zero_ne_one hz
  let e : {g : Matrix.SpecialLinearGroup (Fin 2) ℂ //
      (g : Matrix (Fin 2) (Fin 2) ℂ) 0 0 ^ k = 1 ∧ (g : Matrix (Fin 2) (Fin 2) ℂ) 1 0 ^ k = 1 ∧
        (g : Matrix (Fin 2) (Fin 2) ℂ) 1 1 ^ k = 1} ≃ (R × R × R) :=
    { toFun := fun g => (⟨_, (mem _).2 g.2.1⟩, ⟨_, (mem _).2 g.2.2.1⟩, ⟨_, (mem _).2 g.2.2.2⟩)
      invFun := fun x =>
        ⟨⟨!![x.1.1, (x.1.1 * x.2.2.1 - 1) / x.2.1.1; x.2.1.1, x.2.2.1], by
          have hc := ne0 _ ((mem _).1 x.2.1.2)
          rw [Matrix.det_fin_two_of]
          field_simp
          ring⟩,
          by simpa using (mem _).1 x.1.2, by simpa using (mem _).1 x.2.1.2,
          by simpa using (mem _).1 x.2.2.2⟩
      left_inv := by
        rintro ⟨g, h1, h2, h3⟩
        apply Subtype.ext
        ext i j
        have hc := ne0 _ h2
        have hdet := g.2
        rw [Matrix.det_fin_two] at hdet
        fin_cases i <;> fin_cases j <;> simp
        field_simp
        linear_combination hdet
      right_inv := by
        rintro ⟨⟨a, ha⟩, ⟨c, hc⟩, ⟨d, hd⟩⟩
        rfl }
  rw [Nat.card_congr e, Nat.card_prod, Nat.card_prod, Nat.card_eq_fintype_card,
    Fintype.card_coe]
  have hR : R.card = k := (Complex.isPrimitiveRoot_exp k (by omega)).card_nthRootsFinset
  rw [hR]
  ring
