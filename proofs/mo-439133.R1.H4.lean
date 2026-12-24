import OMAReductions.R_mo_439133_R1
import Mathlib

/-!
Both sides are signed sums of indicator terms `if L = p then c else 0`, where every list `L`
that occurs is a partition of `4` (the Jacobi-Trudi entries of `[3, 1]` and `[2, 1, 1]`, and
`normPart (p1 ++ p2)` for `p1, p2 ∈ partsOf 2 = {[1, 1], [2]}`). For `p` outside the five
partitions of `4` both sides vanish (`schur_zero`, `symMul_zero`, whose side conditions are
finite checks over `Perm (Fin k)`, `k ≤ 3`). For each of the five partitions both sides are
closed integers and are compared by `decide` (both equal `h_{211} - h_{22}`).
-/


namespace OMA.Mo439133Aux

open OMA.S_mo_439133

theorem partsOf_two : partsOf 2 = {[1, 1], [2]} := by
  have h : partsLe 2 2 = [[1, 1], [2]] := by
    simp [partsLe, insertSorted]
  rw [partsOf, h]
  decide

/-- A Schur function vanishes at every list outside a set containing all its terms. -/
theorem schur_zero (lam : List ℕ) (T : Finset (List ℕ))
    (hT : ∀ σ : Equiv.Perm (Fin lam.length),
      (∀ i : Fin lam.length, (i : Int) ≤ (lam.get i : Int) + (σ i : Int)) →
      normPart (List.ofFn (fun i : Fin lam.length =>
          ((lam.get i : Int) + (σ i : Int) - (i : Int)).toNat)) ∈ T)
    (q : List ℕ) (hq : q ∉ T) : schur lam q = 0 := by
  unfold schur
  apply Finset.sum_eq_zero
  intro σ _
  by_cases h1 : ∀ i : Fin lam.length, (i : Int) ≤ (lam.get i : Int) + (σ i : Int)
  · rw [if_pos h1, if_neg]
    intro h2
    exact hq (h2 ▸ hT σ h1)
  · rw [if_neg h1]

/-- The partitions of `4`. -/
def P4 : Finset (List ℕ) := {[1, 1, 1, 1], [1, 1, 2], [2, 2], [1, 3], [4]}

theorem symMul_zero (f g : List ℕ → ℤ) (q : List ℕ) (hq : q ∉ P4) : symMul 2 2 f g q = 0 := by
  unfold symMul
  rw [partsOf_two]
  have hT : ∀ p1 ∈ ({[1, 1], [2]} : Finset (List ℕ)), ∀ p2 ∈ ({[1, 1], [2]} : Finset (List ℕ)),
      normPart (p1 ++ p2) ∈ P4 := by decide
  apply Finset.sum_eq_zero
  intro p1 hp1
  apply Finset.sum_eq_zero
  intro p2 hp2
  rw [if_neg]
  intro h
  exact hq (h ▸ hT p1 hp1 p2 hp2)

end OMA.Mo439133Aux

open OMA.S_mo_439133 OMA.Mo439133Aux in
theorem OMA.solution : OMA.R_mo_439133_R1.H4 := by
  intro p
  by_cases hp : p ∈ P4
  · simp only [P4, Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl <;>
    · rw [symMul, partsOf_two]
      decide
  · rw [symMul_zero _ _ p hp, schur_zero [3, 1] P4 (by decide) p hp,
      schur_zero [2, 1, 1] P4 (by decide) p hp]
    norm_num
