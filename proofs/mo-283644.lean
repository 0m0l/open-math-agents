import OMAStatements.S_mo_283644

/-!
Source: https://mathoverflow.net/questions/283644
Credit: @Kay0k1

Sharp conditional hierarchy bound. For the traces of levels on the
power set of K assume the usual level-size estimate and that every
subset occurs at some height of cardinality at most max(kappa,mu).
Then max(kappa,mu) successor suffices and no height below kappa
successor suffices. For mu at most kappa this gives the exact cutoff
and GCH at kappa. The small-height hypothesis is the condensation
input, not a proof of condensation for Mitchell models.
-/

open OMA.S_mo_283644

theorem OMA.solution : type_of% @OMA.S_mo_283644.main := by
  intro K μ L mono size small
  have upper : CoversAll L (Order.succ (max (Cardinal.mk K) μ)).ord := by
    intro X
    obtain ⟨a,ha,hs⟩ := small X
    exact mono (Cardinal.lt_ord.mpr (Order.lt_succ_iff.mpr hs)).le ha
  have big (a : Ordinal.{0}) (h : CoversAll L a) :
      2 ^ Cardinal.mk K ≤ max (Cardinal.mk K) a.card := by
    have full : L a = Set.univ := Set.eq_univ_of_forall h
    have hs := size a
    rw [full, Cardinal.mk_univ, Cardinal.mk_set] at hs
    exact hs
  have lower (a : Ordinal.{0}) (h : CoversAll L a) :
      (Order.succ (Cardinal.mk K)).ord ≤ a := by
    apply Cardinal.ord_le.mpr
    apply Order.succ_le_iff.mpr
    by_contra! hle
    exact (Cardinal.cantor (Cardinal.mk K)).not_ge ((big a h).trans (max_le le_rfl hle))
  refine ⟨upper, lower, ?_⟩
  intro hμ
  rw [max_eq_left hμ] at upper
  refine ⟨⟨upper,fun a ha => lower a ha⟩,le_antisymm ?_ (Order.succ_le_iff.mpr (Cardinal.cantor _))⟩
  have h := big _ upper
  rw [Cardinal.card_ord, max_eq_right (Order.le_succ _)] at h
  exact h
