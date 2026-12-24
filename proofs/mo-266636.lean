import OMAStatements.S_mo_266636
import Mathlib.Tactic.Abel

open OMA.S_mo_266636

namespace BarHelpers

variable {p : ℕ} (n : ℤ) (e : Fin (p + 1) → ℤ)

private lemma dropMiddle (j : Fin p) :
    (Fin.cons n e : Fin (p + 2) → ℤ) ∘ j.succ.succ.succAbove =
      Fin.cons n (e ∘ j.succ.succAbove) := by
  funext i
  cases i using Fin.cases with
  | zero => simp
  | succ i =>
    rcases le_or_gt i j with h | h
    · simp [Fin.succAbove_succ_of_le _ _ h,
        Fin.succAbove_succ_of_le _ _ (Fin.succ_le_succ_iff.mpr h), Fin.castSucc_succ]
    · simp [Fin.succAbove_succ_of_lt _ _ h,
        Fin.succAbove_succ_of_lt _ _ (Fin.succ_lt_succ_iff.mpr h)]

private lemma contract {k : Type*} [CommRing k] (f : (Fin (p + 1) → ℤ) → k) :
    barDiff n (p + 1) f (Fin.cons n e) +
      barDiff n p (fun t => f (Fin.cons n t)) e = f e := by
  have last : (Fin.cons n e : Fin (p + 2) → ℤ) ∘ Fin.castSucc =
      Fin.cons n (e ∘ Fin.castSucc) := by
    funext i
    cases i using Fin.cases <;> simp [Fin.castSucc_succ]
  have first :
      (if n = e 0 then f (Fin.cons n e ∘ (0 : Fin (p + 1)).succ.succAbove) else 0) =
      (if e 0 = n then f (Fin.cons n (e ∘ Fin.succ)) else 0) := by
    by_cases h : n = e 0
    · rw [if_pos h, if_pos h.symm]
      congr 1
      funext i
      cases i using Fin.cases with
      | zero => simp
      | succ i => simp [Fin.succAbove_succ_of_lt _ _ (Fin.succ_pos i), h]
    · rw [if_neg h, if_neg (Ne.symm h)]
  unfold barDiff
  rw [Fin.sum_univ_succ, last, ← Fin.succ_last]
  simp only [Fin.cons_zero, Fin.cons_comp_succ, if_true, Fin.castSucc_zero,
    Fin.castSucc_succ, Fin.cons_succ, first, dropMiddle, Fin.val_zero,
    Fin.val_succ, pow_succ, pow_zero, mul_neg, mul_one, one_mul, neg_mul,
    Finset.sum_neg_distrib]
  abel

end BarHelpers

theorem OMA.solution : type_of% @OMA.S_mo_266636.main := by
  intro k _ n hn
  refine ⟨?_, ?_, ?_⟩
  · intro f hf
    funext e
    have h := congrFun hf (fun _ => n)
    have he : (fun _ : Fin 0 => n) = e := Subsingleton.elim _ _
    simpa [barDiff, hn, Function.comp_def, he] using h
  · intro p f
    funext e
    exact BarHelpers.contract n e f
  · intro p f hf
    refine ⟨fun t => f (Fin.cons n t), ?_⟩
    funext e
    simpa only [hf, Pi.zero_apply, zero_add] using BarHelpers.contract n e f
