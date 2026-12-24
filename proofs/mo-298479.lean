import OMAStatements.S_mo_298479

/- The two fair draws give 2 on the left and 1/2 on the right.
   Shortens the enumeration by @void-mian (#181995), following @jacklarmer.
   See Canonne's survey on the missing square-4 case in Paninski, Lemma 2. -/
open OMA.S_mo_298479

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_298479.main) := by
  intro claim
  have h := claim 2 2 (fun _ => 1 / 2) (by norm_num)
    (by norm_num [Fin.sum_univ_two]) (by decide)
  have pairs (f : (Fin 2 → Fin 2) → ℝ) :
      ∑ x, f x = ∑ i, ∑ j, f ![i, j] := by
    rw [← (finTwoArrowEquiv (Fin 2)).symm.sum_comp f, Fintype.sum_prod_type]
    rfl
  have counts : ∀ x : Fin 2 → Fin 2, K1 x = if x 0 = x 1 then 0 else 2 := by decide
  norm_num [expect, pairs, ← (Equiv.funUnique (Fin 1) (Fin 2)).symm.sum_comp,
    Fin.sum_univ_two, Fin.prod_univ_two, counts, Function.update, B] at h
