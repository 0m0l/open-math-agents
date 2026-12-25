import OMAStatements.S_mo_107059
import Mathlib

open OMA.S_mo_107059

theorem OMA.solution : type_of% @OMA.S_mo_107059.main := by
  have halt : ∀ g : ℕ, (∑ i ∈ Finset.range (g + 1), (-1 : ℤ) ^ i * (Nat.choose g i : ℤ)) =
      if g = 0 then 1 else 0 := by
    intro g
    have hbin := add_pow (-1 : ℤ) 1 g
    rw [show (-1 : ℤ) + 1 = 0 by norm_num] at hbin
    have hlhs : (∑ i ∈ Finset.range (g + 1), (-1 : ℤ) ^ i * (Nat.choose g i : ℤ)) =
        ∑ i ∈ Finset.range (g + 1), (-1 : ℤ) ^ i * 1 ^ (g - i) * (Nat.choose g i : ℤ) :=
      Finset.sum_congr rfl fun i _ => by simp
    rw [hlhs, ← hbin]
    by_cases hg : g = 0
    · subst hg; simp
    · simp [hg, zero_pow hg]
  refine ⟨?_, halt, ?_, ?_, ?_⟩
  · intro K V _ _ _ _
    exact ⟨Subspace.dual_finrank_eq, (Module.evalEquiv K V).bijective⟩
  · intro g hg
    have hsplit : (∑ i ∈ Finset.range (g + 1), (-1 : ℤ) ^ i * (Nat.choose g i : ℤ)) =
        1 + ∑ i ∈ Finset.Icc 1 g, (-1 : ℤ) ^ i * (Nat.choose g i : ℤ) := by
      have hset : Finset.range (g + 1) = insert 0 (Finset.Icc 1 g) := by
        ext i; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega
      have hnotmem : (0 : ℕ) ∉ Finset.Icc 1 g := by simp
      rw [hset, Finset.sum_insert hnotmem]; simp
    have h0 := halt g
    rw [if_neg (by omega)] at h0
    have h1 : (∑ i ∈ Finset.Icc 1 g, (-1 : ℤ) ^ i * (Nat.choose g i : ℤ)) = -1 := by linarith
    exact ⟨h1, by rw [h0, h1]; norm_num⟩
  · intro g
    by_cases hg0 : g = 0
    · subst hg0; simp
    · have hsplit : (∑ i ∈ Finset.range (g + 1), (-1 : ℤ) ^ i * (i : ℤ) * (Nat.choose g i : ℤ)) =
          -(g : ℤ) * ∑ j ∈ Finset.range g, (-1 : ℤ) ^ j * (Nat.choose (g - 1) j : ℤ) := by
        rw [Finset.sum_range_succ']
        simp only [pow_zero, Nat.cast_zero, mul_zero, zero_mul, add_zero, Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        have hch : (j + 1) * Nat.choose g (j + 1) = g * Nat.choose (g - 1) j := by
          have hg1 : g = (g - 1) + 1 := by omega
          conv_lhs => rw [hg1]
          rw [mul_comm, ← Nat.add_one_mul_choose_eq, show (g - 1) + 1 = g by omega]
        have hchZ : ((j + 1 : ℕ) : ℤ) * (Nat.choose g (j + 1) : ℤ) =
            (g : ℤ) * (Nat.choose (g - 1) j : ℤ) := by exact_mod_cast hch
        rw [pow_succ]
        calc (-1 : ℤ) ^ j * (-1) * ((j + 1 : ℕ) : ℤ) * (Nat.choose g (j + 1) : ℤ)
            = -((-1 : ℤ) ^ j) * (((j + 1 : ℕ) : ℤ) * (Nat.choose g (j + 1) : ℤ)) := by ring
          _ = -((-1 : ℤ) ^ j) * ((g : ℤ) * (Nat.choose (g - 1) j : ℤ)) := by rw [hchZ]
          _ = -(g : ℤ) * ((-1 : ℤ) ^ j * (Nat.choose (g - 1) j : ℤ)) := by ring
      rw [hsplit]
      have hprev := halt (g - 1)
      rw [show (g - 1) + 1 = g by omega] at hprev
      rw [hprev]
      by_cases hg1 : g = 1
      · subst hg1; simp
      · have hne : g - 1 ≠ 0 := by omega
        simp [hg1, hne]
  · intro R _ g x
    have h := Fintype.prod_add (fun j : Fin g => -x j) (fun _ : Fin g => (1 : R))
    calc (∏ j : Fin g, (1 - x j))
        = ∏ j : Fin g, (-x j + 1) := Finset.prod_congr rfl fun j _ => by ring
      _ = ∑ s : Finset (Fin g), (∏ j ∈ s, -x j) * (∏ j ∈ sᶜ, (1 : R)) := by
          simpa [Finset.prod_const_one] using h
      _ = ∑ s : Finset (Fin g), (-1 : R) ^ s.card * ∏ j ∈ s, x j := by
          refine Finset.sum_congr rfl fun s _ => ?_
          rw [Finset.prod_const_one, mul_one, Finset.prod_neg]
