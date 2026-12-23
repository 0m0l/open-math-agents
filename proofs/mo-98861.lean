import OMAStatements.S_mo_98861
import Mathlib

namespace OMA.P_mo_98861

open Combinatorics

lemma line_sum {k : ℕ} {ι : Type} [Fintype ι] (l : Line (Fin k) ι) (x : Fin k) :
    ∑ i, (l x i).val = ∑ i, (l.idxFun i).elim 0 Fin.val
      + (Finset.univ.filter (fun i => l.idxFun i = none)).card * x.val := by
  have h : ∀ i, (l x i).val = (l.idxFun i).elim 0 Fin.val
      + (if l.idxFun i = none then x.val else 0) := by
    intro i
    rw [Line.coe_apply]
    cases l.idxFun i <;> simp
  rw [Finset.sum_congr rfl (fun i _ => h i), Finset.sum_add_distrib, ← Finset.sum_filter,
    Finset.sum_const, smul_eq_mul]

end OMA.P_mo_98861

open OMA.S_mo_98861 Combinatorics in
theorem OMA.solution : type_of% @OMA.S_mo_98861.main := by
  intro k t hk _
  obtain ⟨ι, _, h⟩ := Line.exists_mono_in_high_dimension (Fin k) Bool
  refine ⟨1 + Fintype.card ι * k, ?_⟩
  intro N color b hno
  by_cases hN : N ≤ 1 + Fintype.card ι * k
  · calc (starts N t color b).card ≤ (Finset.Icc 1 N).card := Finset.card_filter_le _ _
      _ = N := by simp
      _ ≤ _ := hN
  · exfalso
    apply hno
    obtain ⟨l, c, hl⟩ := h (fun f => color (1 + ∑ i, (f i).val))
    obtain ⟨i0, hi0⟩ := l.proper
    have hm : 1 ≤ (Finset.univ.filter (fun i => l.idxFun i = none)).card :=
      Finset.card_pos.mpr ⟨i0, by simp [hi0]⟩
    refine ⟨fun x => 1 + ∑ i, (l x i).val,
      (Finset.univ.filter (fun i => l.idxFun i = none)).card, c, ?_, ?_, ?_⟩
    · intro x y hxy
      simp only [OMA.P_mo_98861.line_sum]
      have : x.val < y.val := hxy
      have := Nat.mul_lt_mul_of_pos_left this (Nat.lt_of_lt_of_le Nat.zero_lt_one hm)
      omega
    · intro x
      dsimp only
      refine ⟨by omega, ?_, hl x⟩
      have : ∑ i, (l x i).val ≤ ∑ _i : ι, k :=
        Finset.sum_le_sum (fun i _ => (l x i).isLt.le)
      simp only [Finset.sum_const, Finset.card_univ, smul_eq_mul] at this
      omega
    · intro i j hij
      right
      simp only [OMA.P_mo_98861.line_sum, hij]
      rw [Nat.mul_succ]
      omega
