import OMAStatements.S_mo_252055
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

open MeasureTheory Filter OMA.S_mo_252055
open scoped Topology

theorem OMA.solution : type_of% @OMA.S_mo_252055.main := by
  intro R c hc
  constructor
  · intro Ω _ P _ n a G prob
    have hn : (0 : ℝ) < n := by exact_mod_cast (Nat.zero_le a.val).trans_lt a.isLt
    have per (m : ℕ) : P.real (hit G a m) ≤ ((m : ℝ)+1)*c^(m+1) / n := by
      unfold hit
      refine (measureReal_iUnion_fintype_le _).trans ?_
      calc
        _ ≤ ∑ _v : Fin m → Fin n, ∑ _j : Fin (m+1), (c / (n:ℝ))^(m+1) := by
          apply Finset.sum_le_sum
          intro v _
          apply (measureReal_iUnion_fintype_le _).trans
          apply Finset.sum_le_sum
          intro j _
          by_cases h : (edges a v j).card = m+1
          · simpa only [h,true_and] using prob (edges a v j)
          · simp only [h, false_and, Set.ofPred_false, measureReal_empty]
            positivity
        _ = _ := by
          simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,Fintype.card_fun,
            nsmul_eq_mul,Nat.cast_add,Nat.cast_one,Nat.cast_pow,div_pow,pow_succ]
          field_simp
    apply (measureReal_biUnion_finset_le _ _).trans
    unfold cost
    simp only [div_eq_mul_inv, Finset.sum_mul]
    simp only [← div_eq_mul_inv]
    exact Finset.sum_le_sum fun m _ => per m
  · exact tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
