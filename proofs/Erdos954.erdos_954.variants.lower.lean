import FormalConjectures.ErdosProblems.«954»

/-! If there were fewer than `x` solutions, each `a_j` with `1 ≤ j ≤ x` would be at most `x` by
its defining `sInf`, so the `x` pairs `(0, j)` would already be solutions.

Shortened from the proof on main (same argument): the stage-`k` lemma is proved by induction on `k`
alone with `simp_all`, and the final counting steps are chained instead of applied one by one. -/
open Erdos954 Finset

theorem OMA.solution : type_of% @Erdos954.erdos_954.variants.lower := by
  have s (k i) (h : i ≤ k + 1) : rosenAux k i = rosen i := by
    induction k with
    | zero => interval_cases i <;> rfl
    | succ k => by_cases i = k + 2 <;> simp_all [rosen, rosenAux]; grind
  intro x
  by_contra! h
  refine h.not_ge (.trans (by simp) (card_le_card_of_injOn (s := Icc 1 x) (0, ·) (fun j u => ?_) (by simp [Set.InjOn])))
  simp [rosen_zero] at u ⊢
  refine ⟨by grind, u.1, ?_⟩
  obtain _ | _ | k := j
  · grind
  · exact u.2
  rw [← s (k + 1) _ le_rfl]
  simp only [rosenAux, if_pos]
  refine Nat.sInf_le ((card_le_card fun p _ => ?_).trans_lt h)
  simp_all
  grind
