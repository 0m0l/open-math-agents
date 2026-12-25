import OMAReductions.R_oeis_a257882_R2_H3_R1
import Mathlib

-- Credit: @pankajarm. Counting forces a large positive step.
-- Uses @Brean0’s lemmas in @hafidh561’s reduction #162411.

open OMA.S_oeis_a257882
open OMA.R_oeis_a257882_R2.Kimberling

open Finset in
theorem OMA.solution : OMA.R_oeis_a257882_R2_H3_R1.H3 := by
  intro a k m ha hm hk hb hd
  obtain ⟨_, hy, hn, _, hz⟩ := basics a 0 ha
  by_contra! hf
  have down (j : ℕ) (hj : k ≤ j) (h : y a 0 (j+1) ≤ 0) : y a 0 (j+1) < -(k : ℤ) := by
    by_contra! he
    have hh := hd (-y a 0 (j+1)).toNat (by omega)
    have := hy (show y a 0 (-y a 0 (j+1)).toNat = y a 0 (j+1) by omega)
    omega
  have growth (i j : ℕ) (hi : k ≤ i) (hij : i ≤ j) (hj : j ≤ k+m) :
      x a 0 j ≤ x a 0 i + ((j:ℤ)-i)*m := by
    induction j, hij using Nat.le_induction with
    | base => simp
    | succ j hij ih =>
      have := ih (by omega)
      rw [x_add]
      push_cast
      have := hf j (by omega) (by omega)
      linarith
  have unique (i j : ℕ) (hi : k ≤ i) (hj : j ≤ k + m)
      (hij : i < j) (h1 : y a 0 (i+1) ≤ 0) (h2 : y a 0 (j+1) ≤ 0) : False := by
    have hu := growth k i le_rfl hi (by omega)
    have hv := growth (i+1) j (by omega) hij hj
    have h1' := down i hi h1
    have h2' := down j (by omega) h2
    have hp := hn (j+1)
    rw [x_add] at hv hp
    push_cast at hv
    have ht : (j : ℤ) - k ≤ m := by omega
    nlinarith [mul_le_mul_of_nonneg_right ht (Int.natCast_nonneg m)]
  let g (i : ℕ) := max 0 (y a 0 (i+1))
  have inj : Set.InjOn g ↑(Icc k (k+m)) := by
    intro i hi j hj he
    obtain ⟨il, iu⟩ := mem_Icc.mp hi
    obtain ⟨jl, ju⟩ := mem_Icc.mp hj
    change max 0 (y a 0 (i+1)) = max 0 (y a 0 (j+1)) at he
    by_cases e : y a 0 (i+1) = y a 0 (j+1)
    · have := hy e
      omega
    rcases lt_trichotomy i j with h|h|h
    · exact (unique i j il ju h (by omega) (by omega)).elim
    · exact h
    · exact (unique j i jl iu h (by omega) (by omega)).elim
  have hsub : (Icc k (k+m)).image g ⊆ Ico (0:ℤ) m := by
    intro z h
    obtain ⟨i, hi, rfl⟩ := mem_image.mp h
    obtain ⟨hl,hu⟩ := mem_Icc.mp hi
    have := hf i hl hu
    apply mem_Ico.mpr
    unfold g
    omega
  have hc := card_le_card hsub
  rw [card_image_of_injOn inj, Nat.card_Icc, Int.card_Ico] at hc
  omega
