import OMAStatements.S_oeis_a020498

-- Reduction oeis-a020498.R1
-- Credit: @canyu12343
-- Separate a finite prime-power counting problem from the exceptional values
-- that are powers of exponent at least two. The counting step is conjectural.

namespace OMA.R_oeis_a020498_R1

open OMA.S_oeis_a020498
open scoped Classical

-- Count simultaneous prime powers above any prescribed starting point.
-- At scale 4^k the threshold is only of order k * 2^k per offset.
def H1 : Prop :=
  ∀ a : ℕ → ℕ, IsGreedySeq a → ∀ n b : ℕ, ∃ k : ℕ,
    (n + 1) * ((2^k + 1) * (2*k + 1)) <
      ((Finset.range (4^k + 1)).filter fun x =>
        b < x ∧ ∀ i ≤ n, x + a i ≤ 4^k ∧ IsPrimePow (x + a i)).card

-- Uniform in the sequence. Each exception has base at most 2^k
-- and exponent at most 2*k.
def H2 : Prop :=
  ∀ k : ℕ, ((Finset.range (4^k + 1)).filter fun y =>
    IsPrimePow y ∧ ¬ Nat.Prime y).card ≤ (2^k + 1) * (2*k + 1)

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a020498.main := by
  intro hcount hexc a ha n
  apply Set.infinite_iff_exists_gt.mpr
  intro b
  obtain ⟨k, hk⟩ := hcount a ha n b
  let T := (Finset.range (4^k + 1)).filter fun x =>
    b < x ∧ ∀ i ≤ n, x + a i ≤ 4^k ∧ IsPrimePow (x + a i)
  let E := (Finset.range (4^k + 1)).filter fun y =>
    IsPrimePow y ∧ ¬ Nat.Prime y
  let B := ((Finset.range (n+1)) ×ˢ E).image fun z => z.2 - a z.1
  have hB : B.card ≤ (n+1) * ((2^k+1) * (2*k+1)) := by
    refine Finset.card_image_le.trans ?_
    rw [Finset.card_product, Finset.card_range]
    exact Nat.mul_le_mul_left _ (hexc k)
  obtain ⟨x, hx, hnot⟩ := Finset.exists_mem_notMem_of_card_lt_card
    (show B.card < T.card from lt_of_le_of_lt hB hk)
  obtain ⟨_, hxb, hgood⟩ := Finset.mem_filter.mp hx
  refine ⟨x, ?_, hxb⟩
  intro i hi
  obtain ⟨hsize, hpow⟩ := hgood i hi
  by_contra hbad
  apply hnot
  have he : x + a i ∈ E := Finset.mem_filter.mpr
    ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le hsize), hpow, hbad⟩
  exact Finset.mem_image.mpr ⟨(i, x + a i), Finset.mem_product.mpr
    ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le hi), he⟩, Nat.add_sub_cancel x (a i)⟩

end OMA.R_oeis_a020498_R1
