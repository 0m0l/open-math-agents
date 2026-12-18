import OMAStatements.S_mo_271766
import Mathlib

open OMA.S_mo_271766

private lemma col {n : ℕ} (c : Fin (n + 1) → ℝ) (k : ℕ) (hk : k < n) :
    (C c).mulVec (Pi.single ⟨k, by omega⟩ 1) = Pi.single ⟨k + 1, by omega⟩ 1 := by
  funext i
  simp only [Matrix.mulVec, dotProduct, Pi.single_apply, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq', Finset.mem_univ, if_true]
  have hne : (⟨k, by omega⟩ : Fin (n + 1)) ≠ Fin.last n := by
    intro h; have := congrArg Fin.val h; simp at this; omega
  simp [C, Fin.ext_iff]
  omega

private lemma inner1 (n : ℕ) (j : Fin n) :
    ∑ i : Fin (n + 1), (if (i : ℕ) = (j : ℕ) + 1 then (1 : ℝ) else 0) = 1 := by
  have : ∀ i : Fin (n + 1), ((i : ℕ) = (j : ℕ) + 1) ↔ i = j.succ := by
    intro i; simp [Fin.ext_iff]
  simp only [this]
  simp

theorem OMA.solution : type_of% @OMA.S_mo_271766.main := by
  intro n c
  refine ⟨fun k hk => ?_, ?_⟩
  · induction k with
    | zero => rw [pow_zero, Matrix.one_mulVec]; rfl
    | succ k ih =>
      rw [pow_succ', ← Matrix.mulVec_mulVec, ih (by omega), col c k (by omega)]
  · simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.transpose_apply]
    rw [Fin.sum_univ_castSucc]
    have hl : ∀ i, C c i (Fin.last n) = c i := fun i => by simp [C]
    have hc : ∀ i (j : Fin n), C c i j.castSucc = if (i : ℕ) = (j : ℕ) + 1 then 1 else 0 := by
      intro i j
      have : j.castSucc ≠ Fin.last n := Fin.castSucc_ne_last j
      simp [C, this]
    simp only [hl, hc]
    have : ∀ (i : Fin (n + 1)) (j : Fin n),
        (if (i : ℕ) = (j : ℕ) + 1 then (1 : ℝ) else 0) * (if (i : ℕ) = (j : ℕ) + 1 then 1 else 0) =
          if (i : ℕ) = (j : ℕ) + 1 then 1 else 0 := by
      intro i j; split_ifs <;> simp
    simp only [this, inner1, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      mul_one, sq]
