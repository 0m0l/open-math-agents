import OMAReductions.R_OeisA228624_conjecture_1_R1

-- Reduction OeisA228624.conjecture_1.R1.H2.R1 of step OeisA228624.conjecture_1.R1.H2
-- Credit: @MacChan1203

namespace OMA.R_OeisA228624_conjecture_1_R1_H2_R1

open Matrix
noncomputable section
open scoped Classical

/-- The core retains exactly the residual indices of the first 4m+1 rows.
The eliminated triples are independent of the final zero to three rows. -/
def H1 : Prop := ∀ n : ℕ, 89 ≤ n → OeisA228624.a ((n-1)/4) ≠ 0 →
  let m := (n-1)/4
  let S (i : Fin n) := ∃ k : Fin m,
    i.val = 4*k.val+2 ∨ i.val = 4*k.val+3 ∨ i.val = 4*k.val+4
  let R (i : Fin n) := ¬ S i
  let T : Matrix (Fin n) (Fin n) ℚ := fun i j =>
    let t := i.val+j.val+2
    if t.sqrt^2 = t then 1 else 0
  let D := (T.toBlock R R - T.toBlock R S * (T.toBlock S S)⁻¹ * T.toBlock S R)
  let C (i : Subtype R) := i.val.val < 4*m+1
  (D.toBlock C C).det ≠ 0

/-- Only a nonempty border needs a test after the core has been eliminated. -/
def H2 : Prop := ∀ n : ℕ, 89 ≤ n → OeisA228624.a ((n-1)/4) ≠ 0 →
  let m := (n-1)/4
  let S (i : Fin n) := ∃ k : Fin m,
    i.val = 4*k.val+2 ∨ i.val = 4*k.val+3 ∨ i.val = 4*k.val+4
  let R (i : Fin n) := ¬ S i
  let T : Matrix (Fin n) (Fin n) ℚ := fun i j =>
    let t := i.val+j.val+2
    if t.sqrt^2 = t then 1 else 0
  let D := (T.toBlock R R - T.toBlock R S * (T.toBlock S S)⁻¹ * T.toBlock S R)
  let C (i : Subtype R) := i.val.val < 4*m+1
  let B (i : Subtype R) := ¬ C i
  Nonempty (Subtype B) → Fintype.card (Subtype B) ≤ 3 →
    (D.toBlock C C).det ≠ 0 →
    (D.toBlock B B - D.toBlock B C * (D.toBlock C C)⁻¹ * D.toBlock C B).det ≠ 0

theorem main : H1 → H2 → OMA.R_OeisA228624_conjecture_1_R1.H2 := by
  intro core border n hn hm
  let m := (n-1)/4
  let S (i : Fin n) := ∃ k : Fin m,
    i.val = 4*k.val+2 ∨ i.val = 4*k.val+3 ∨ i.val = 4*k.val+4
  let R (i : Fin n) := ¬ S i
  let T : Matrix (Fin n) (Fin n) ℚ := fun i j =>
    let t := i.val+j.val+2
    if t.sqrt^2 = t then 1 else 0
  let D := (T.toBlock R R - T.toBlock R S * (T.toBlock S S)⁻¹ * T.toBlock S R)
  let C (i : Subtype R) := i.val.val < 4*m+1
  let B (i : Subtype R) := ¬ C i
  change D.det ≠ 0
  have hc : (D.toBlock C C).det ≠ 0 := core n hn hm
  have small : Fintype.card (Subtype B) ≤ 3 := by
    let f : Subtype B → Fin 3 := fun i =>
      ⟨i.val.val.val - (4*m+1), by
        have hi := i.val.val.isLt
        dsimp [m]
        omega⟩
    have inj : Function.Injective f := by
      intro i j hij
      have hi : ¬ i.val.val.val < 4*m+1 := i.property
      have hj : ¬ j.val.val.val < 4*m+1 := j.property
      have he := congrArg Fin.val hij
      change i.val.val.val - (4*m+1) = j.val.val.val - (4*m+1) at he
      apply Subtype.ext
      apply Subtype.ext
      apply Fin.ext
      omega
    simpa using Fintype.card_le_of_injective f inj
  have hb : (D.toBlock B B - D.toBlock B C * (D.toBlock C C)⁻¹ *
      D.toBlock C B).det ≠ 0 := by
    by_cases h : Nonempty (Subtype B)
    · exact border n hn hm h small hc
    · letI : IsEmpty (Subtype B) := ⟨fun x => h ⟨x⟩⟩
      rw [det_isEmpty]
      exact one_ne_zero
  let e := Equiv.sumCompl C
  have blocks : D.submatrix e e =
      fromBlocks (D.toBlock C C) (D.toBlock C B) (D.toBlock B C) (D.toBlock B B) := by
    ext (i|i) (j|j) <;> rfl
  let := invertibleOfIsUnitDet (D.toBlock C C) (isUnit_iff_ne_zero.mpr hc)
  have hd : (D.submatrix e e).det ≠ 0 := by
    rw [blocks, det_fromBlocks₁₁, invOf_eq_nonsing_inv]
    exact mul_ne_zero hc hb
  rw [det_submatrix_equiv_self] at hd
  exact hd

end
end OMA.R_OeisA228624_conjecture_1_R1_H2_R1
