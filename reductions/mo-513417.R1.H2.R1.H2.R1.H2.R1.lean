import OMAReductions.R_mo_513417_R1_H2_R1_H2_R1
import Mathlib

-- Reduction mo-513417.R1.H2.R1.H2.R1.H2.R1 of step mo-513417.R1.H2.R1.H2.R1.H2
-- Credit: @thread3d

namespace OMA.R_mo_513417_R1_H2_R1_H2_R1_H2_R1

/-- Exactly two nonzero slices in the remaining odd-support range. -/
def H1 : Prop :=
  let R := AddMonoidAlgebra (ZMod 2) (Fin 3 → ℤ)
  let D := fun (i : Fin 4) (x : Fin 3 → ℤ) (k : Fin 3) ↦
    if i = 0 ∨ i.val = k.val + 1 then x k else -x k
  let B : Fin 4 → Fin 3 → ℤ := ![![0, 0, 0], ![1, 0, 0], ![0, 1, 1], ![1, 1, 1]]
  ∀ f : Fin 4 → R,
    (∀ i x, x ∈ (f i).coeff.support → ∀ k, x k % 2 = B i k) →
    Odd (∑ i, (f i).coeff.support.card) →
    11 ≤ ∑ i, (f i).coeff.support.card →
    (∑ i, (f i).coeff.support.card) ≤ 20 →
    (∑ i, min 1 (f i).coeff.support.card) = 2 →
    let M := Matrix.of (fun i j ↦ AddMonoidAlgebra.mapDomain (D i) (f (i ^^^ j)))
    M.det.coeff.support.card ≠ 1

/-- Exactly three nonzero slices in the remaining odd-support range. -/
def H2 : Prop :=
  let R := AddMonoidAlgebra (ZMod 2) (Fin 3 → ℤ)
  let D := fun (i : Fin 4) (x : Fin 3 → ℤ) (k : Fin 3) ↦
    if i = 0 ∨ i.val = k.val + 1 then x k else -x k
  let B : Fin 4 → Fin 3 → ℤ := ![![0, 0, 0], ![1, 0, 0], ![0, 1, 1], ![1, 1, 1]]
  ∀ f : Fin 4 → R,
    (∀ i x, x ∈ (f i).coeff.support → ∀ k, x k % 2 = B i k) →
    Odd (∑ i, (f i).coeff.support.card) →
    11 ≤ ∑ i, (f i).coeff.support.card →
    (∑ i, (f i).coeff.support.card) ≤ 20 →
    (∑ i, min 1 (f i).coeff.support.card) = 3 →
    let M := Matrix.of (fun i j ↦ AddMonoidAlgebra.mapDomain (D i) (f (i ^^^ j)))
    M.det.coeff.support.card ≠ 1

/-- Exactly four nonzero slices in the remaining odd-support range. -/
def H3 : Prop :=
  let R := AddMonoidAlgebra (ZMod 2) (Fin 3 → ℤ)
  let D := fun (i : Fin 4) (x : Fin 3 → ℤ) (k : Fin 3) ↦
    if i = 0 ∨ i.val = k.val + 1 then x k else -x k
  let B : Fin 4 → Fin 3 → ℤ := ![![0, 0, 0], ![1, 0, 0], ![0, 1, 1], ![1, 1, 1]]
  ∀ f : Fin 4 → R,
    (∀ i x, x ∈ (f i).coeff.support → ∀ k, x k % 2 = B i k) →
    Odd (∑ i, (f i).coeff.support.card) →
    11 ≤ ∑ i, (f i).coeff.support.card →
    (∑ i, (f i).coeff.support.card) ≤ 20 →
    (∑ i, min 1 (f i).coeff.support.card) = 4 →
    let M := Matrix.of (fun i j ↦ AddMonoidAlgebra.mapDomain (D i) (f (i ^^^ j)))
    M.det.coeff.support.card ≠ 1

theorem main : H1 → H2 → H3 → OMA.R_mo_513417_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 h3 f hpar
  dsimp only
  intro hodd h11 h20 hnz
  have hnz_le : (∑ i : Fin 4, min 1 (f i).coeff.support.card) ≤ 4 := by
    calc
      (∑ i : Fin 4, min 1 (f i).coeff.support.card) ≤ ∑ _i : Fin 4, (1 : ℕ) := by
        refine Finset.sum_le_sum ?_
        intro i _
        exact min_le_left 1 (f i).coeff.support.card
      _ = 4 := by simp
  have hcases : (∑ i : Fin 4, min 1 (f i).coeff.support.card) = 2 ∨
      (∑ i : Fin 4, min 1 (f i).coeff.support.card) = 3 ∨
      (∑ i : Fin 4, min 1 (f i).coeff.support.card) = 4 := by omega
  rcases hcases with h2 | h3 | h4
  · exact h1 f hpar hodd h11 h20 h2
  · exact h2 f hpar hodd h11 h20 h3
  · exact h3 f hpar hodd h11 h20 h4

end OMA.R_mo_513417_R1_H2_R1_H2_R1_H2_R1
