import OMAStatements.S_mo_27245

open OMA.S_mo_27245

-- Over the six rankings the marginal 63/95 differs from the input 3/5.
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_27245.main) := by
  let p : Matrix (Fin 3) (Fin 3) ℚ := !![1/2, 3/5, 3/5; 2/5, 1/2, 3/5; 2/5, 2/5, 1/2]
  let w := fun σ : Equiv.Perm (Fin 3) => ∏ i, ∏ j, if σ i < σ j then p i j else 1
  have bad : (∑ σ ∈ Finset.univ.filter (fun σ : Equiv.Perm (Fin 3) => σ 0 < σ 2), w σ) /
      (∑ σ, w σ) ≠ p 0 2 := by
    unfold w p
    decide +kernel
  have hp : (∀ i j, 0 < p i j) ∧ (∀ i j, p i j = 1 - p j i) ∧
      (∀ i j k, p i j + p j k - 1 ≤ p i k) := by
    unfold p
    simp only [Fin.forall_fin_succ, Fin.forall_fin_zero, and_true]
    decide +kernel
  intro h
  have eq := h 3 (fun i j => (p i j : ℝ))
    (by exact_mod_cast hp.1)
    (by exact_mod_cast hp.2.1)
    (by exact_mod_cast hp.2.2)
    0 2 (by decide)
  apply bad
  apply Rat.cast_injective (α := ℝ)
  unfold w
  push_cast [apply_ite]
  exact eq
-- Shortened from xor2k, #94577.
