import OMAStatements.S_mo_490539
import Mathlib

/-!
Source: https://mathoverflow.net/questions/490539
Credit: @Kay0k1

Fiberwise obstruction in any degree: if g>d and all g coordinate normalization hyperplanes occur in one fiber, their degree-d symmetric powers span the entire monomial space. No assertion that these branches occur globally or that a bundle extends.
-/

theorem OMA.solution : type_of% @OMA.S_mo_490539.main := by
  classical
  intro g d hd M B h
  have hz : ∀ a : M, ∃ i, a.val i = 0 := by
    intro a
    by_contra! hn
    have le := Finset.sum_le_sum (s := Finset.univ) (f := fun _ : Fin g => 1)
      (g := a.val) (fun i _ => Nat.one_le_iff_ne_zero.mpr (hn i))
    rw [a.property] at le
    simp at le
    omega
  let pick := fun a : M => Classical.choose (hz a)
  apply top_unique
  intro v _
  let w := fun (i : Fin g) (a : M) => if pick a = i then v a else 0
  have eq : (∑ i, w i) = v := by
    funext a
    simp [Finset.sum_apply, w]
  rw [← eq]
  apply Submodule.sum_mem
  intro i _
  apply h i
  intro a hn
  exact if_neg (show pick a ≠ i from fun he => hn (he ▸ (Classical.choose_spec (hz a) : a.val (pick a) = 0)))
