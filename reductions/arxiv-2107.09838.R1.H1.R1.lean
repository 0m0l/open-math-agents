import OMAReductions.R_arxiv_2107_09838_R1

-- Reduction arxiv-2107.09838.R1.H1.R1 of step arxiv-2107.09838.R1.H1
-- Credit: @TheBeems
-- Source: Lieb and Sahi, On the extension of the FKG inequality to n functions,
-- arXiv:2107.09838, equation (1.1) and the two-dimensional result.

namespace OMA.R_arxiv_2107_09838_R1_H1_R1

open OMA.S_arxiv_2107_09838
open scoped BigOperators

private lemma one_event {d : ℕ} (f : Fin 1 → (Fin d → Bool) → ℝ)
    (hn : ∀ i b, 0 ≤ f i b) :
    0 ≤ ∑ σ : Equiv.Perm (Fin 1), (-1 : ℝ) ^ ((cycles σ).card - 1) *
      ∏ c ∈ cycles σ, (∑ b, ∏ i ∈ c, f i b) / (2 : ℝ) ^ d := by
  apply Finset.sum_nonneg
  intro σ _
  have hc : (cycles σ).card ≤ 1 := by
    unfold cycles
    simpa using (Finset.card_image_le (s := (Finset.univ : Finset (Fin 1)))
      (f := fun i => Finset.univ.filter fun j => σ.SameCycle i j))
  rw [Nat.sub_eq_zero_of_le hc, pow_zero, one_mul]
  exact Finset.prod_nonneg fun c _ => div_nonneg
    (Finset.sum_nonneg fun b _ => Finset.prod_nonneg fun i _ => hn i b) (by positivity)

private lemma identity_ne_swap : (1 : Equiv.Perm (Fin 2)) ≠ Equiv.swap 0 1 := by
  intro h
  have h0 := congrArg (fun σ : Equiv.Perm (Fin 2) => σ 0) h
  exact (by decide : (0 : Fin 2) ≠ 1) (by simpa [Equiv.swap_apply_left] using h0)

private lemma permutations_two : (Finset.univ : Finset (Equiv.Perm (Fin 2))) =
    {1, Equiv.swap 0 1} := by
  classical
  symm
  apply Finset.eq_of_subset_of_card_le (Finset.subset_univ _)
  norm_num [Fintype.card_perm, Nat.factorial, Finset.card_pair identity_ne_swap]

private lemma identity_cycles : cycles (1 : Equiv.Perm (Fin 2)) =
    {({0} : Finset (Fin 2)), {1}} := by
  classical
  have hs (i : Fin 2) : (Finset.univ.filter fun j => (1 : Equiv.Perm (Fin 2)).SameCycle i j) =
      {i} := by
    ext j
    simp [Equiv.Perm.sameCycle_one, eq_comm]
  have hFin : (Finset.univ : Finset (Fin 2)) = {0, 1} := by decide
  unfold cycles
  simp_rw [hs]
  simp [hFin]

private lemma swap_cycles : cycles (Equiv.swap (0 : Fin 2) 1) = {Finset.univ} := by
  classical
  have hs (i j : Fin 2) : (Equiv.swap (0 : Fin 2) 1).SameCycle i j := by
    fin_cases i <;> fin_cases j <;> first
    | exact Equiv.Perm.SameCycle.rfl
    | exact ⟨1, by simp [Equiv.swap_apply_def]⟩
  ext c
  simp [cycles, hs, eq_comm]

private lemma two_events {d : ℕ} (f : Fin 2 → (Fin d → Bool) → ℝ)
    (hn : ∀ i b, 0 ≤ f i b) (hf : ∀ i, Antitone (f i)) :
    0 ≤ ∑ σ : Equiv.Perm (Fin 2), (-1 : ℝ) ^ ((cycles σ).card - 1) *
      ∏ c ∈ cycles σ, (∑ b, ∏ i ∈ c, f i b) / (2 : ℝ) ^ d := by
  classical
  have hfour := four_functions_theorem_univ (f 0) (f 1) (fun b => f 0 b * f 1 b)
    (fun _ => 1) (hn 0) (hn 1) (fun b => mul_nonneg (hn 0 b) (hn 1 b))
    (fun _ => zero_le_one) (fun a b => by
      simpa only [mul_one] using
        mul_le_mul (hf 0 inf_le_left) (hf 1 inf_le_right) (hn 1 b) (hn 0 (a ⊓ b)))
  have hsize : (∑ b : Fin d → Bool, (1 : ℝ)) = 2 ^ d := by
    simp [Fintype.card_fun]
  rw [hsize] at hfour
  have hden : 0 < (2 : ℝ) ^ d := by positivity
  have hprob : (∑ b, f 0 b) / (2 : ℝ) ^ d * ((∑ b, f 1 b) / (2 : ℝ) ^ d) ≤
      (∑ b, f 0 b * f 1 b) / (2 : ℝ) ^ d := by
    rw [div_mul_div_comm, div_le_div_iff₀ (mul_pos hden hden) hden]
    simpa only [mul_assoc] using mul_le_mul_of_nonneg_right hfour hden.le
  have hsneq : ({(0 : Fin 2)} : Finset (Fin 2)) ≠ {1} := by decide
  rw [permutations_two, Finset.sum_pair identity_ne_swap, identity_cycles, swap_cycles]
  norm_num [Finset.card_pair hsneq, Finset.prod_pair hsneq, Fin.prod_univ_two]
  linarith only [hprob]

/-- Three or more indicators on a fair-bit cube of dimension at most two. -/
def H1 : Prop := by
  classical
  exact ∀ (d n : ℕ) (A : Fin n → Set (Fin d → Bool)), d ≤ 2 → 3 ≤ n →
    (∀ i, IsLowerSet (A i)) →
    0 ≤ ∑ σ : Equiv.Perm (Fin n), (-1 : ℝ) ^ ((cycles σ).card - 1) *
      ∏ c ∈ cycles σ, (∑ b : Fin d → Bool, ∏ i ∈ c, (A i).indicator (fun _ => (1 : ℝ)) b) /
        (2 : ℝ) ^ d

/-- The higher-dimensional, three-or-more-function part. -/
def H2 : Prop := by
  classical
  exact ∀ (d n : ℕ) (A : Fin n → Set (Fin d → Bool)), 3 ≤ d → 3 ≤ n →
    (∀ i, IsLowerSet (A i)) →
    0 ≤ ∑ σ : Equiv.Perm (Fin n), (-1 : ℝ) ^ ((cycles σ).card - 1) *
      ∏ c ∈ cycles σ, (∑ b : Fin d → Bool, ∏ i ∈ c, (A i).indicator (fun _ => (1 : ℝ)) b) /
        (2 : ℝ) ^ d

theorem main : H1 → H2 → OMA.R_arxiv_2107_09838_R1.H1 := by
  classical
  intro lowDim highDim d n A hn hA
  let f (i : Fin n) (b : Fin d → Bool) := (A i).indicator (fun _ => (1 : ℝ)) b
  have h0 (i b) : 0 ≤ f i b := by
    by_cases hb : b ∈ A i <;> simp [f, hb]
  have hf (i) : Antitone (f i) := by
    intro a b hab
    by_cases hb : b ∈ A i
    · simp [f, hb, hA i hab hb]
    · simpa [f, hb] using h0 i a
  by_cases hn' : 3 ≤ n
  · by_cases hd : d ≤ 2
    · exact lowDim d n A hd hn' hA
    · exact highDim d n A (by omega) hn' hA
  obtain rfl | rfl : n = 1 ∨ n = 2 := by omega
  · exact one_event f h0
  · exact two_events f h0 hf

end OMA.R_arxiv_2107_09838_R1_H1_R1
