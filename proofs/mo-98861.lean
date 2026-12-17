import OMAStatements.S_mo_98861
import Mathlib
open OMA.S_mo_98861

namespace OMA.P98861

lemma key (k : ℕ) (hk : 1 ≤ k) : ∃ M, ∀ N color, M ≤ N → HasMonoWAP k N color := by
  haveI : Nonempty (Fin k) := ⟨⟨0, hk⟩⟩
  obtain ⟨ι, _, h⟩ := Combinatorics.Line.exists_mono_in_high_dimension (Fin k) Bool
  refine ⟨1 + Fintype.card ι * k, fun N color hN => ?_⟩
  obtain ⟨l, c, hc⟩ := h (fun v => color (1 + ∑ i, (v i).val))
  classical
  set m := (Finset.univ.filter (fun i => l.idxFun i = none)).card with hm
  set S := ∑ i, ((l.idxFun i).elim 0 Fin.val) with hS
  have hpos : 0 < m := by
    obtain ⟨i, hi⟩ := l.proper
    exact Finset.card_pos.2 ⟨i, by simp [hi]⟩
  have hsum : ∀ a : Fin k, ∑ i, (l a i).val = S + a.val * m := by
    intro a
    have : ∀ i, (l a i).val = (l.idxFun i).elim 0 Fin.val + (if l.idxFun i = none then a.val else 0) := by
      intro i
      show ((l.idxFun i).getD a).val = _
      cases h : l.idxFun i <;> simp
    simp only [this, Finset.sum_add_distrib, ← hS]
    rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, smul_eq_mul, mul_comm]
  have hle : ∀ a : Fin k, ∑ i, (l a i).val ≤ Fintype.card ι * k := by
    intro a
    calc ∑ i, (l a i).val ≤ ∑ _i : ι, k := Finset.sum_le_sum fun i _ => (l a i).isLt.le
      _ = _ := by simp
  refine ⟨fun a => 1 + (S + a.val * m), m, c, ?_, ?_, ?_⟩
  · intro a b hab
    have : a.val < b.val := hab
    simp only
    nlinarith
  · intro a
    refine ⟨by simp only; omega, ?_, ?_⟩
    · have := hle a; rw [hsum] at this; simp only; omega
    · have := hc a
      simp only at this
      rw [hsum] at this
      exact this
  · intro i j hij
    right
    simp only [hij]
    have : (1 + (S + (i.val + 1) * m)) = (1 + (S + i.val * m)) + m := by ring
    omega

theorem sol : ∀ k t : ℕ, 1 ≤ k → t ≤ (k - 1) / 2 →
    ∃ B : ℕ, ∀ (N : ℕ) (color : ℕ → Bool) (b : Bool),
      ¬ HasMonoWAP k N color → (starts N t color b).card ≤ B := by
  intro k t hk _
  obtain ⟨M, hM⟩ := key k hk
  refine ⟨M, fun N color b hN => ?_⟩
  have : N ≤ M := by
    by_contra h
    exact hN (hM N color (by omega))
  calc (starts N t color b).card ≤ (Finset.Icc 1 N).card := Finset.card_le_card (Finset.filter_subset _ _)
    _ = N := by simp
    _ ≤ M := this

end OMA.P98861

theorem OMA.solution : type_of% @OMA.S_mo_98861.main := OMA.P98861.sol
