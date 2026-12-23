import OMAReductions.R_Arxiv_2501_03234_conjecture_1_1_R3

-- Reduction Arxiv.2501.03234.conjecture_1_1.R3.H1.R1 of step Arxiv.2501.03234.conjecture_1_1.R3.H1
-- Credit: @BeiningWu
-- SPDX-License-Identifier: Apache-2.0

/-!
# Lower half of the denominator sum via symmetric product residues

Write p = 2n+1 and A(s) for the alternating row of length s-1 in the
parent step. Pairing odd and even indices gives the exact identity

    p A(s) = 4 sum_{i=1}^n (2is mod p) + s - p^2.

The finite task uses the full residue matrix. The second task retains
one strict triangle with multiplicity two and the diagonal with multiplicity
one. Both tests are exact. The cutoff is the endpoint of a separate numerical
scan of the two denominator sums. No numerical evidence is used in this proof.
-/

open Finset
open OMA.R_Arxiv_2501_03234_conjecture_1_1_R3 (denom_expand split_rows refl_aux)
namespace OMA.R_Arxiv_2501_03234_conjecture_1_1_R3_H1_R1

/-- Finite matrix test. The threshold is strict, including at p = 3. -/
def H1 : Prop := ∀ n : ℕ, (2*n+1).Prime → 2*n+1 < 250000 →
    (n:ℤ)^2 * (4*((2*n+1:ℕ):ℤ)+1) <
      8 * ∑ s ∈ Ico 1 (n+1), ∑ i ∈ Ico 1 (n+1), ((2*i*s%(2*n+1) : ℕ) : ℤ)

/-- The remaining range, with off-diagonal pairs counted just once. -/
def H2 : Prop := ∀ n : ℕ, (2*n+1).Prime → 250000 ≤ 2*n+1 →
    (n:ℤ)^2 * (4*((2*n+1:ℕ):ℤ)+1) <
      8 * (∑ s ∈ Ico 1 (n+1), ((2*s*s%(2*n+1) : ℕ) : ℤ)) +
      16 * ∑ s ∈ Ico 1 (n+1), ∑ i ∈ Ico 1 s, ((2*i*s%(2*n+1) : ℕ) : ℤ)

lemma lower_half_floor {n s : ℕ} (hp : (2*n+1).Prime) (hs : s ∈ Ico 1 (n+1)) :
    (∑ j ∈ Ico 1 s, (-1 : ℤ)^((2*n+1)*j/s)) = ((2*n+1 : ℕ) : ℤ) * ((s:ℤ)-1) -
      4 * ∑ i ∈ Ico 1 (n+1), ((2*i*s/(2*n+1) : ℕ) : ℤ) := by
  obtain ⟨hs₀,hs₁⟩ := mem_Ico.mp hs
  let p := 2*n+1
  let f (i : ℕ) : ℤ := ((2*i*s/p : ℕ) : ℤ)
  rw [denom_expand hp (show Odd (2*n+1) from ⟨n,rfl⟩) hs₀ (by omega), split_rows]
  have odd : (∑ k ∈ range n, (-1:ℤ)^(2*k+1)*(((2*k+1)*s/(2*n+1) : ℕ):ℤ)) =
      ∑ i ∈ Ico 1 (n+1), (f i + 1 - s) := by
    refine sum_bij' (fun k _ => n-k) (fun i _ => n-i) ?_ ?_ ?_ ?_ ?_
    · intro k hk; have := mem_range.mp hk; rw [mem_Ico]; omega
    · intro i hi; have := mem_Ico.mp hi; rw [mem_range]; omega
    · intro k hk; have := mem_range.mp hk; omega
    · intro i hi; have := mem_Ico.mp hi; omega
    · intro k hk
      have := mem_range.mp hk
      have e := refl_aux (2*n+1) (2*k+1) s hp (by omega) (by omega) hs₀ (by omega)
      rw [show 2*n+1-(2*k+1)=2*(n-k) by omega] at e
      dsimp only [f,p]
      rw [(show Odd (2*k+1) from ⟨k,rfl⟩).neg_one_pow, neg_one_mul]
      omega
  have even : (∑ k ∈ range n, (-1:ℤ)^(2*k+2)*(((2*k+2)*s/(2*n+1) : ℕ):ℤ)) =
      ∑ i ∈ Ico 1 (n+1), f i := by
    rw [sum_Ico_eq_sum_range, Nat.add_sub_cancel]
    apply sum_congr rfl
    intro i _
    rw [(show Even (2*i+2) from ⟨i+1,by omega⟩).neg_one_pow, one_mul]
    dsimp only [f,p]
    rw [show 2*i+2=2*(1+i) by ring]
  rw [odd,even,sum_sub_distrib,sum_add_distrib,sum_const,sum_const,Nat.card_Ico,
    Nat.add_sub_cancel]
  change (s:ℤ)-1-2*((∑ i ∈ Ico 1 (n+1), f i) + n • (1:ℤ) - n • (s:ℤ) +
    ∑ i ∈ Ico 1 (n+1), f i) = ((2*n+1:ℕ):ℤ)*((s:ℤ)-1) - 4 * ∑ i ∈ Ico 1 (n+1), f i
  rw [nsmul_eq_mul, nsmul_eq_mul]
  push_cast
  ring

lemma nat_total (n : ℕ) : 2 * (∑ i ∈ Ico 1 (n+1), (i:ℤ)) = n * ((n:ℤ)+1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_Ico_succ_top (by omega : 1 ≤ n+1)]
    push_cast
    linarith

lemma row_residue {n s : ℕ} (hp : (2*n+1).Prime) (hs : s ∈ Ico 1 (n+1)) :
    ((2*n+1 : ℕ):ℤ) * (∑ j ∈ Ico 1 s, (-1 : ℤ)^((2*n+1)*j/s)) = 4 * (∑ i ∈ Ico 1 (n+1), ((2*i*s%(2*n+1) : ℕ) : ℤ)) + s - ((2*n+1 : ℕ):ℤ)^2 := by
  have pair : ((2*n+1:ℕ):ℤ)*(∑ i ∈ Ico 1 (n+1), ((2*i*s/(2*n+1):ℕ):ℤ)) +
      (∑ i ∈ Ico 1 (n+1), ((2*i*s%(2*n+1) : ℕ) : ℤ)) = (2 * ∑ i ∈ Ico 1 (n+1), (i:ℤ)) * s := by
    rw [mul_sum, ← sum_add_distrib, mul_sum, sum_mul]
    apply sum_congr rfl
    intro i _
    exact_mod_cast Nat.div_add_mod (2*i*s) (2*n+1)
  rw [nat_total] at pair
  rw [lower_half_floor hp hs]
  push_cast at pair ⊢
  linear_combination -4 * pair

lemma total_residue {n : ℕ} (hp : (2*n+1).Prime) (D : Finset ℕ)
    (hd : D ⊆ Ico 1 (n+1)) :
    ((2*n+1:ℕ):ℤ) * (∑ s ∈ D, (∑ j ∈ Ico 1 s, (-1 : ℤ)^((2*n+1)*j/s))) =
      4 * (∑ s ∈ D, (∑ i ∈ Ico 1 (n+1), ((2*i*s%(2*n+1) : ℕ) : ℤ))) + (∑ s ∈ D, (s:ℤ)) - D.card * ((2*n+1:ℕ):ℤ)^2 := by
  rw [mul_sum, sum_congr rfl (fun s hs => row_residue hp (hd hs)), sum_sub_distrib,
    sum_add_distrib, ← mul_sum, sum_const, nsmul_eq_mul]

lemma all_residue {n : ℕ} (hp : (2*n+1).Prime) :
    ((2*n+1:ℕ):ℤ) * (2 * (∑ s ∈ Ico 1 (n+1), (∑ j ∈ Ico 1 s, (-1 : ℤ)^((2*n+1)*j/s))) + n) =
      8 * (∑ s ∈ Ico 1 (n+1), (∑ i ∈ Ico 1 (n+1), ((2*i*s%(2*n+1) : ℕ) : ℤ))) - (n:ℤ)^2 * (4*((2*n+1:ℕ):ℤ)+1) := by
  have t := total_residue hp _ (Subset.refl _)
  rw [Nat.card_Ico,Nat.add_sub_cancel] at t
  push_cast at t ⊢
  linear_combination 2*t + nat_total n

/-- Pair the two off-diagonal entries of each unordered index pair. -/
lemma fold_square (f : ℕ → ℕ → ℤ) (sym : ∀ i s, f i s = f s i) (n : ℕ) :
    (∑ s ∈ Ico 1 (n+1), ∑ i ∈ Ico 1 (n+1), f i s) =
      (∑ s ∈ Ico 1 (n+1), f s s) + 2 * ∑ s ∈ Ico 1 (n+1), ∑ i ∈ Ico 1 s, f i s := by
  induction n with
  | zero => simp
  | succ n ih =>
    have trans : (∑ s ∈ Ico 1 (n+1), f (n+1) s) =
        ∑ s ∈ Ico 1 (n+1), f s (n+1) := sum_congr rfl (fun s _ => sym _ s)
    simp only [sum_Ico_succ_top (show 1 ≤ n+1 by omega), sum_add_distrib]
    rw [ih, trans]
    ring

lemma matrix_bound (h₁ : H1) (h₂ : H2) (n : ℕ) (hp : (2*n+1).Prime) :
    (n:ℤ)^2 * (4*((2*n+1:ℕ):ℤ)+1) <
      8 * ∑ s ∈ Ico 1 (n+1), ∑ i ∈ Ico 1 (n+1), ((2*i*s%(2*n+1) : ℕ) : ℤ) := by
  rcases lt_or_ge (2*n+1) 250000 with small | large
  · exact h₁ n hp small
  · have f := fold_square (fun i s => ((2*i*s%(2*n+1) : ℕ) : ℤ))
      (fun i s => by rw [show 2*i*s = 2*s*i by ring]) n
    rw [f, mul_add (8:ℤ), ← mul_assoc (8:ℤ) 2, show (8:ℤ)*2 = 16 by norm_num]
    exact h₂ n hp large

theorem main : H1 → H2 → OMA.R_Arxiv_2501_03234_conjecture_1_1_R3.H1 := by
  intro h₁ h₂ n hp
  have e := all_residue hp
  have hpos : (0:ℤ) < ((2*n+1:ℕ):ℤ) := by positivity
  have h := sub_pos.mpr (matrix_bound h₁ h₂ n hp)
  rw [← e, mul_pos_iff_of_pos_left hpos] at h
  omega

end OMA.R_Arxiv_2501_03234_conjecture_1_1_R3_H1_R1
