import OMAStatements.S_arxiv_2310_15359
import Mathlib
open scoped BigOperators
open OMA

lemma smoothAbs_hasDerivAt (ν x : ℝ) (hν : 0 < ν) :
    HasDerivAt (fun y : ℝ => OMA.S_arxiv_2310_15359.smoothAbs ν y)
      (OMA.S_arxiv_2310_15359.smoothSlope ν x) x := by
  unfold OMA.S_arxiv_2310_15359.smoothAbs OMA.S_arxiv_2310_15359.smoothSlope
  have hp : 0 < x ^ 2 + ν ^ 2 := by positivity
  have h := ((hasDerivAt_id x).pow 2).add_const (ν ^ 2)
  have hs := h.sqrt (ne_of_gt hp)
  convert hs using 1
  · rfl
  · dsimp
    field_simp
    unfold OMA.S_arxiv_2310_15359.smoothAbs
    field_simp [ne_of_gt (Real.sqrt_pos.2 hp)]

 theorem OMA.solution : type_of% @OMA.S_arxiv_2310_15359.main := by
  intro R _ _ n ν hν u r₀ k hk
  unfold OMA.S_arxiv_2310_15359.totalVariation
  have hterm : ∀ r j, HasDerivAt
      (fun t : ℝ => OMA.S_arxiv_2310_15359.smoothAbs ν
        ((u r (j + 1) + if r = r₀ ∧ j + 1 = k then t else 0) -
         (u r j + if r = r₀ ∧ j = k then t else 0)))
      ((if r = r₀ ∧ j + 1 = k then OMA.S_arxiv_2310_15359.smoothSlope ν
          (u r (j + 1) - u r j) else 0) -
       (if r = r₀ ∧ j = k then OMA.S_arxiv_2310_15359.smoothSlope ν
          (u r (j + 1) - u r j) else 0)) 0 := by
    intro r j
    have hd (i : ℕ) : HasDerivAt (fun t : ℝ => u r i + if r = r₀ ∧ i = k then t else 0) (if r = r₀ ∧ i = k then 1 else 0) 0 := by
      split_ifs with h
      · exact (hasDerivAt_id 0).const_add _
      · exact hasDerivAt_const _ _
    have d := (hd (j+1)).fun_sub (hd j)
    have c := (smoothAbs_hasDerivAt ν _ hν).comp 0 d
    simp only [ite_self, add_zero, Function.comp_def] at c
    split_ifs at * <;> simpa using c
  convert HasDerivAt.fun_sum (u := Finset.univ) (fun r _ => HasDerivAt.fun_sum (u := Finset.range n) (fun j _ => hterm r j)) using 1
  all_goals try rfl
  simp only [Finset.sum_sub_distrib]
  have sw (f : R → ℕ → ℝ) := Finset.sum_comm (s := (Finset.univ : Finset R)) (t := Finset.range n) (f := f)
  rw [sw, sw]
  simp only [ite_and, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  cases k with
  | zero => simp
  | succ k => simp [Nat.succ_eq_add_one, Finset.mem_range, show k < n by omega]
