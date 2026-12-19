import OMAReductions.R_Green64_green_64_variants_p_sub_one_R1

-- Reduction Green64.green_64.variants.p_sub_one.R1.H2.R1 of step Green64.green_64.variants.p_sub_one.R1.H2
-- Credit: @Alewawa

/-! A prime-count comparison and a Liouville sum on dyadic intervals. -/

namespace OMA.R_Green64_green_64_variants_p_sub_one_R1_H2_R1

open ArithmeticFunction
open scoped ArithmeticFunction.Omega BigOperators

private def primesInClass (modulus residue x : ℕ) : Finset ℕ :=
  (Finset.Ico x (2 * x)).filter fun p => p.Prime ∧ p % modulus = residue

def H1 : Prop :=
  ∃ X : ℕ, ∀ x ≥ X,
    (primesInClass 4 3 x).card ≤ 3 * (primesInClass 12 7 x).card

def H2 : Prop :=
  {q : ℕ | q.Prime ∧ (2 * q + 1).Prime}.Infinite →
    ∀ N : ℕ, ∃ q : ℕ, N < q ∧ q.Prime ∧ (2 * q + 1).Prime ∧
      4 * (∑ p ∈ primesInClass 12 7 (2 * q + 1), (-1 : ℤ) ^ Ω (p - 1)) ≤
        ((primesInClass 4 3 (2 * q + 1)).card : ℤ)

theorem main : H1 → H2 → OMA.R_Green64_green_64_variants_p_sub_one_R1.H2 := by
  intro hcount hbias hsg
  obtain ⟨X, hcount⟩ := hcount
  apply Set.infinite_of_forall_exists_gt
  intro N
  obtain ⟨q, hq, hqPrime, hpPrime, hbiasAt⟩ := hbias hsg (max N (max X 2))
  have hqTwo : 2 < q := by omega
  let x := 2 * q + 1
  have hxN : N < x := by
    dsimp [x]
    omega
  have hxX : X ≤ x := by
    dsimp [x]
    omega
  have hxMod : x % 4 = 3 := by
    obtain ⟨k, hk⟩ := hqPrime.odd_of_ne_two hqTwo.ne'
    dsimp [x]
    omega
  have hxMem : x ∈ primesInClass 4 3 x := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨le_rfl, ?_⟩, hpPrime, hxMod⟩
    dsimp [x]
    omega
  by_contra hnone
  have heven : ∀ p ∈ primesInClass 12 7 x, Even (Ω (p - 1)) := by
    intro p hp
    obtain ⟨hpInterval, hpIsPrime, _⟩ := Finset.mem_filter.mp hp
    apply Nat.not_odd_iff_even.mp
    intro hpOdd
    exact hnone ⟨p, ⟨hpIsPrime, hpOdd⟩, hxN.trans_le (Finset.mem_Ico.mp hpInterval).1⟩
  have hsum :
      (∑ p ∈ primesInClass 12 7 x, (-1 : ℤ) ^ Ω (p - 1)) =
        ((primesInClass 12 7 x).card : ℤ) := by
    calc
      _ = ∑ _p ∈ primesInClass 12 7 x, (1 : ℤ) := by
        apply Finset.sum_congr rfl
        intro p hp
        exact (heven p hp).neg_one_pow
      _ = _ := by simp
  change 4 * (∑ p ∈ primesInClass 12 7 x, (-1 : ℤ) ^ Ω (p - 1)) ≤
    ((primesInClass 4 3 x).card : ℤ) at hbiasAt
  rw [hsum] at hbiasAt
  have hpos := Finset.card_pos.mpr ⟨x, hxMem⟩
  have hcountAt := hcount x hxX
  omega

end OMA.R_Green64_green_64_variants_p_sub_one_R1_H2_R1
