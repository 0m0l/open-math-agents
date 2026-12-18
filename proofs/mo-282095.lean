import OMAStatements.S_mo_282095
import Mathlib

open OMA.S_mo_282095 in
theorem OMA.win_iff {V : Type} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] :
    ∀ n, ∀ R : Finset V, R.card = n → (Winning G R ↔ nimber G R ≠ 0) := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro R hR
  have hlt : ∀ v : R, (afterMove G R v).card < n := fun v =>
    hR ▸ lt_of_le_of_lt (Finset.card_filter_le ..) (Finset.card_erase_lt_of_mem v.property)
  rw [Winning, nimber, mex, Ne, Nat.find_eq_zero]
  simp only [not_not, Finset.mem_image, Finset.mem_attach, true_and]
  constructor
  · rintro ⟨v, hv⟩
    refine ⟨v, ?_⟩
    have := ih _ (hlt v) _ rfl
    by_contra h
    exact hv (this.mpr h)
  · rintro ⟨v, hv⟩
    refine ⟨v, ?_⟩
    have := ih _ (hlt v) _ rfl
    intro h
    exact (this.mp h) hv

open OMA.S_mo_282095 in
theorem OMA.solution : type_of% @OMA.S_mo_282095.main := by
  intro V _ _ G _
  refine ⟨?_, ?_⟩
  · intro chosen v _
    ext w
    simp only [available, afterMove, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_insert, Finset.mem_erase, forall_eq_or_imp, not_or]
    tauto
  · intro chosen
    exact OMA.win_iff G _ _ rfl
