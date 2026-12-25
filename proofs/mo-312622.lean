import OMAStatements.S_mo_312622
import Mathlib

namespace OMA.P_mo_312622

open OMA.S_mo_312622

private lemma sym2_identity (h : ℚ) (h6 : h ≠ -6) (h12 : h ≠ -12) :
    deligneDim h * (deligneDim h + 1) / 2 = 1 + deligneY2Dim h + deligneY2StarDim h := by
  unfold deligneDim deligneY2Dim deligneY2StarDim
  have h1 : h + 6 ≠ 0 := fun he => h6 (by linarith)
  have h2 : h + 12 ≠ 0 := fun he => h12 (by linarith)
  field_simp [h1, h2]
  ring

private lemma integrality_iff (h : ℕ) :
    ((h : ℤ) + 6) ∣ (2 * ((h : ℤ) + 1) * (5 * (h : ℤ) - 6)) ↔ (h + 6) ∣ 360 := by
  have hpoly : 2 * ((h : ℤ) + 1) * (5 * (h : ℤ) - 6) =
      ((h : ℤ) + 6) * (10 * (h : ℤ) - 62) + 360 := by ring
  rw [hpoly]
  have hd : ((h : ℤ) + 6) ∣ ((h : ℤ) + 6) * (10 * (h : ℤ) - 62) + 360 ↔
      ((h : ℤ) + 6) ∣ (360 : ℤ) := by
    constructor
    · intro hdiv
      have := dvd_sub hdiv (dvd_mul_right ((h : ℤ) + 6) (10 * (h : ℤ) - 62))
      simpa using this
    · intro hdiv
      exact dvd_add (dvd_mul_right _ _) hdiv
  rw [hd]
  exact_mod_cast Iff.rfl

private lemma cartanD4_aut_iff (π : Equiv.Perm (Fin 4)) :
    (∀ i j : Fin 4, cartanD4 (π i) (π j) = cartanD4 i j) ↔ π 0 = 0 := by
  constructor
  · intro h
    by_contra hne
    have h01 : cartanD4 (π 0) (π 1) = -1 := by simpa [cartanD4] using h 0 1
    have h02 : cartanD4 (π 0) (π 2) = -1 := by simpa [cartanD4] using h 0 2
    have h03 : cartanD4 (π 0) (π 3) = -1 := by simpa [cartanD4] using h 0 3
    have hcnt : ∀ x : Fin 4, x ≠ 0 →
        ∀ y₁ y₂ : Fin 4, y₁ ≠ y₂ → cartanD4 x y₁ = -1 → cartanD4 x y₂ = -1 → False := by
      intro x hx y₁ y₂ hy h1 h2
      fin_cases x <;> fin_cases y₁ <;> fin_cases y₂ <;> simp_all [cartanD4]
    have h12 : π 1 ≠ π 2 := fun he => by
      have := congrArg Fin.val (π.injective he); simp at this
    exact hcnt (π 0) hne (π 1) (π 2) h12 h01 h02
  · intro h0 i j
    have hi0 : i = 0 ↔ π i = 0 := by
      constructor
      · rintro rfl; exact h0
      · intro hp; exact π.injective (hp.trans h0.symm)
    have hj0 : j = 0 ↔ π j = 0 := by
      constructor
      · rintro rfl; exact h0
      · intro hp; exact π.injective (hp.trans h0.symm)
    have hentry : ∀ a b : Fin 4,
        cartanD4 a b = if a = b then 2 else if (a = 0 ∨ b = 0) then -1 else 0 := by
      intro a b
      fin_cases a <;> fin_cases b <;> decide
    rw [hentry (π i) (π j), hentry i j]
    simp only [Equiv.apply_eq_iff_eq, hi0, hj0]

private lemma cartanD4_aut_card :
    Nat.card {π : Equiv.Perm (Fin 4) // ∀ i j : Fin 4, cartanD4 (π i) (π j) = cartanD4 i j} = 6 := by
  have heq : Nat.card {π : Equiv.Perm (Fin 4) // ∀ i j : Fin 4, cartanD4 (π i) (π j) = cartanD4 i j} =
      Nat.card {π : Equiv.Perm (Fin 4) // π 0 = 0} :=
    Nat.card_congr (Equiv.subtypeEquivRight cartanD4_aut_iff)
  rw [heq]
  have e : {π : Equiv.Perm (Fin 4) // π 0 = 0} ≃ Equiv.Perm (Fin 3) :=
    { toFun := fun ⟨π, h0⟩ =>
        { toFun := fun i => (π i.succ).pred (fun hp => by
            have := π.injective (hp.trans h0.symm)
            exact Fin.succ_ne_zero i this)
          invFun := fun i => (π.symm i.succ).pred (fun hp => by
            have := congrArg π hp
            simp [h0] at this)
          left_inv := fun i => by
            ext; simp [Fin.succ_pred]
          right_inv := fun i => by
            ext; simp [Fin.succ_pred] }
      invFun := fun σ =>
        ⟨{ toFun := Fin.cases 0 (fun i => (σ i).succ)
           invFun := Fin.cases 0 (fun i => (σ.symm i).succ)
           left_inv := fun x => by cases x using Fin.cases <;> simp
           right_inv := fun x => by cases x using Fin.cases <;> simp }, rfl⟩
      left_inv := fun ⟨π, h0⟩ => by
        apply Subtype.ext; ext x
        cases x using Fin.cases
        · simp [h0]
        · simp [Fin.succ_pred]
      right_inv := fun σ => by
        ext i; simp }
  rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_perm, Fintype.card_fin]
  decide

end OMA.P_mo_312622

open OMA.P_mo_312622 OMA.S_mo_312622 in
theorem OMA.solution : type_of% @OMA.S_mo_312622.main := by
  refine ⟨sym2_identity, ?_, ?_, ?_, integrality_iff, ?_, cartanD4_aut_iff, cartanD4_aut_card,
    ?_, ?_, ?_, ?_⟩
  · norm_num [deligneDim]
  · norm_num [deligneY2Dim, deligneY2StarDim]
  · norm_num [deligneDim]
  · rw [Matrix.det_succ_row_zero]
    simp only [Fin.sum_univ_four, Fin.val_zero, Fin.val_one, Fin.val_two,
      Matrix.det_fin_three, Matrix.submatrix_apply, cartanD4,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three,
      Matrix.head_cons, Matrix.tail_cons]
    decide
  · intro i j
    fin_cases i <;> fin_cases j <;>
      simp [foldedEntry, cartanD4, cartanG2, Finset.sum_insert, Finset.sum_singleton] <;>
      norm_num
  · unfold cartanG2; exact (Matrix.det_fin_two _).trans (by norm_num)
  · intro i j
    fin_cases i <;> fin_cases j <;>
      simp [foldedEntry, cartanD4, cartanB3, Finset.sum_insert, Finset.sum_singleton] <;>
      norm_num
  · unfold cartanB3; exact (Matrix.det_fin_three _).trans (by decide)
