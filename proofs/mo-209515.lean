import OMAStatements.S_mo_209515
import Mathlib

-- Problem: mo-209515
-- Upstream: https://mathoverflow.net/questions/209515
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)


namespace OMA.Aux209515
open OMA.S_mo_209515

theorem parity (n : ℕ) (hn : 2 ≤ n) (C : Matrix (Fin n) (Fin n) ℤ) (hC : IsConferenceMatrix C) :
    Even n := by
  obtain ⟨hd, hpm, hmul⟩ := hC
  set i0 : Fin n := ⟨0, by omega⟩
  set i1 : Fin n := ⟨1, by omega⟩
  have hne : i0 ≠ i1 := by simp [i0, i1, Fin.ext_iff]
  have h01 := congrFun (congrFun hmul i0) i1
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.smul_apply,
    Matrix.one_apply_ne hne, smul_zero] at h01
  have hcast := congrArg (Int.cast : ℤ → ZMod 2) h01
  push_cast at hcast
  have hterm : ∀ k, ((C i0 k * C i1 k : ℤ) : ZMod 2) = if k = i0 ∨ k = i1 then 0 else 1 := by
    intro k
    split_ifs with hk
    · rcases hk with rfl | rfl
      · rw [hd]; simp
      · rw [hd]; simp
    · have hk1 : k ≠ i0 := fun e => hk (Or.inl e)
      have hk2 : k ≠ i1 := fun e => hk (Or.inr e)
      rcases hpm i0 k (Ne.symm hk1) with h | h <;> rcases hpm i1 k (Ne.symm hk2) with h' | h' <;>
        rw [h, h'] <;> decide
  simp only [← Int.cast_mul] at hcast
  rw [Finset.sum_congr rfl (fun k _ => hterm k), Finset.sum_ite, Finset.sum_const_zero,
    zero_add, Finset.sum_const, nsmul_eq_mul, mul_one] at hcast
  have hcard : (Finset.univ.filter fun k : Fin n => ¬ (k = i0 ∨ k = i1)).card = n - 2 := by
    have : (Finset.univ.filter fun k : Fin n => ¬ (k = i0 ∨ k = i1)) =
        ({i0, i1} : Finset (Fin n))ᶜ := by ext k; simp
    rw [this, Finset.card_compl, Fintype.card_fin, Finset.card_pair hne]
  rw [hcard] at hcast
  have := (ZMod.natCast_eq_zero_iff_even).1 hcast
  have h2 : n = (n - 2) + 2 := by omega
  rw [h2]; exact this.add (by decide)

end OMA.Aux209515

open OMA.Aux209515 OMA.S_mo_209515 in
theorem OMA.solution : type_of% @OMA.S_mo_209515.main := by
  refine ⟨parity, ?_, ?_, ?_, ?_⟩
  · intro n C s σ hC hs
    obtain ⟨hd, hpm, hmul⟩ := hC
    have hs2 : ∀ i, s i * s i = 1 := by intro i; rcases hs i with h | h <;> rw [h] <;> norm_num
    refine ⟨fun i => by simp [hd], fun i j hij => ?_, ?_⟩
    · have := hpm (σ i) (σ j) (σ.injective.ne hij)
      simp only [Matrix.of_apply]
      rcases hs i with h | h <;> rcases hs j with h' | h' <;> rcases this with h'' | h'' <;>
        rw [h, h', h''] <;> norm_num
    · ext i j
      have key := congrFun (congrFun hmul (σ i)) (σ j)
      simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply, Matrix.smul_apply,
        smul_eq_mul] at key ⊢
      have e : ∀ k, s i * s k * C (σ i) (σ k) * (s j * s k * C (σ j) (σ k)) =
          s i * s j * (C (σ i) (σ k) * C (σ j) (σ k)) := by
        intro k; have := hs2 k; linear_combination (s i * s j * C (σ i) (σ k) * C (σ j) (σ k)) * this
      rw [Finset.sum_congr rfl (fun k _ => e k), ← Finset.mul_sum,
        Equiv.sum_comp σ (fun k => C (σ i) k * C (σ j) k), key]
      by_cases hij : i = j
      · subst hij; simp [hs2]
      · have : σ i ≠ σ j := σ.injective.ne hij
        simp [Matrix.one_apply, hij, this]
  · exact ⟨!![0, 1; 1, 0], by
      refine ⟨by decide, fun i j hij => ?_, ?_⟩
      · fin_cases i <;> fin_cases j <;>
          first | exact absurd rfl hij | (left; rfl) | (right; rfl)
      ext i j; revert i j; decide +kernel⟩
  · exact ⟨!![0, 1, 1, 1; -1, 0, 1, -1; -1, -1, 0, 1; -1, 1, -1, 0],
      by
      refine ⟨by decide, fun i j hij => ?_, ?_⟩
      · fin_cases i <;> fin_cases j <;>
          first | exact absurd rfl hij | (left; rfl) | (right; rfl)
      ext i j; revert i j; decide +kernel⟩
  · exact ⟨!![0, 1, 1, 1, 1, 1; 1, 0, 1, -1, -1, 1; 1, 1, 0, 1, -1, -1; 1, -1, 1, 0, 1, -1;
      1, -1, -1, 1, 0, 1; 1, 1, -1, -1, 1, 0], by
      refine ⟨by decide, fun i j hij => ?_, ?_⟩
      · fin_cases i <;> fin_cases j <;>
          first | exact absurd rfl hij | (left; rfl) | (right; rfl)
      ext i j; revert i j; decide +kernel⟩
