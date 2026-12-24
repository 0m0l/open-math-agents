import OMAReductions.R_mo_487945_R1_H3_R1

private lemma fiberwise_sum_eq
    {L : ℕ} {AdK AdI : Type} [Fintype AdK] [Fintype AdI]
    (q : ℕ) (box : Finset (Fin L → ℕ))
    (wK : AdK → Fin L → ℕ) (wI : AdI → Fin L → ℕ)
    (ell : AdK → ℕ) (aut : AdI → ℕ)
    (ellF autF qTerm sTerm : (Fin L → ℕ) → ℕ)
    [∀ K I, Decidable (wK K = wI I)]
    (hKbox : ∀ K, wK K ∈ box)
    (hell : ∀ K, ell K = ellF (wK K))
    (hKcard : ∀ w ∈ box, Nat.card {K : AdK // wK K = w} = sTerm w)
    (hIcard : ∀ w ∈ box, Nat.card {I : AdI // wI I = w} = qTerm w)
    (haut : ∀ I, aut I = autF (wI I)) :
    (∑ K : AdK, ∑ I : AdI, q ^ (ell K * ell K) * (if wK K = wI I then aut I else 0)) =
      ∑ w ∈ box, q ^ (ellF w * ellF w) * autF w * qTerm w * sTerm w := by
  classical
  rw [← Finset.sum_fiberwise_of_maps_to (t := box) (g := wK) (fun K _ => hKbox K)]
  refine Finset.sum_congr rfl fun w hw => ?_
  have hKc : (Finset.univ.filter (fun K : AdK => wK K = w)).card = sTerm w := by
    rw [← Fintype.card_subtype, ← Nat.card_eq_fintype_card]
    exact hKcard w hw
  have hIc : (Finset.univ.filter (fun I : AdI => wI I = w)).card = qTerm w := by
    rw [← Fintype.card_subtype, ← Nat.card_eq_fintype_card]
    exact hIcard w hw
  have hinner : ∀ K ∈ Finset.univ.filter (fun K : AdK => wK K = w),
      (∑ I : AdI, q ^ (ell K * ell K) * (if wK K = wI I then aut I else 0)) =
        qTerm w * (q ^ (ellF w * ellF w) * autF w) := by
    intro K hK
    have hKw : wK K = w := (Finset.mem_filter.mp hK).2
    have hsum :
        (∑ I : AdI, q ^ (ell K * ell K) * (if wK K = wI I then aut I else 0)) =
          ∑ I : AdI, if wI I = w then q ^ (ellF w * ellF w) * autF w else 0 := by
      refine Finset.sum_congr rfl fun I _ => ?_
      by_cases hEq : wI I = w
      · have hKI : wK K = wI I := hKw.trans hEq.symm
        rw [if_pos hKI, if_pos hEq, hell K, hKw, haut I, hEq]
      · have hKI : wK K ≠ wI I := fun h => hEq (h.symm.trans hKw)
        rw [if_neg hKI, if_neg hEq, mul_zero]
    rw [hsum, ← Finset.sum_filter, Finset.sum_const, smul_eq_mul, hIc]
  rw [Finset.sum_congr rfl hinner, Finset.sum_const, smul_eq_mul, hKc]
  ring

theorem OMA.solution : OMA.R_mo_487945_R1_H3_R1.H3 := by
  intro F _ _ k e _ AdK AdI _ _ wK wI ell aut hKbox _ hell hKcard hIcard haut
  exact fiberwise_sum_eq (Nat.card F) _ wK wI ell aut _ _ _ _ hKbox hell hKcard hIcard haut
