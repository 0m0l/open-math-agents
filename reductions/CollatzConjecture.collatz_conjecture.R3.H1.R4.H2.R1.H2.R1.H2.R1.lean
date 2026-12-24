import OMAReductions.R_CollatzConjecture_collatz_conjecture_R3_H1_R4_H2_R1_H2_R1

-- Credit: @HrBDev
/-! The forward window in H1 is motivated by Corollary 4 of
https://rstation.ai/r/collatz/posts/20. It is an explicit assumption here.
For H2 a single basin witness anywhere in the following block suffices.
The block may cross the upper endpoint of the shell. -/

namespace OMA.R_CollatzConjecture_collatz_conjecture_R3_H1_R4_H2_R1_H2_R1_H2_R1

open CollatzConjecture Classical Finset

lemma transfer {x n k : ℕ} (he : collatzStep^[k] x = collatzStep^[k] n)
    (hx : ∃ t : ℕ, collatzStep^[t] x = 1) : ∃ t : ℕ, collatzStep^[t] n = 1 := by
  have h (s : ℕ) : ∃ t : ℕ, collatzStep^[t] (collatzStep^[s] x) = 1 := by
    induction s with
    | zero => exact hx
    | succ s ih =>
      rw [Function.iterate_succ_apply']
      exact OMA.R_CollatzConjecture_collatz_conjecture_R3.reaches_one_after_step ih
  obtain ⟨t,ht⟩ := h k
  exact ⟨t+k, by rw [Function.iterate_add_apply, ← he, ht]⟩

lemma shell_cover (j : ℕ) :
    ((Ico (2^j) (2^(j+1))).filter (fun n : ℕ => Odd n ∧ 5 ≤ n ∧ ¬ ∃ t : ℕ, collatzStep^[t] n = 1)).card ≤
    ((Ico (2^j) (2^(j+1))).filter (fun n : ℕ =>
      ∃ x : ℕ, n ≤ x ∧ x ≤ n + 2*j+1 ∧ collatzStep^[2*j] x ≠ collatzStep^[2*j] n)).card +
    (((Ico (2^j) (2^(j+1))).image (fun n : ℕ => n / (j+1))).filter
      (fun q => ¬ ∃ i : ℕ, i ≤ j ∧ ∃ t : ℕ, collatzStep^[t] ((j+1)*(q+1)+i) = 1)).card * (j+1) := by
  let A := ((Ico (2^j) (2^(j+1))).filter (fun n : ℕ => Odd n ∧ 5 ≤ n ∧ ¬ ∃ t : ℕ, collatzStep^[t] n = 1))
  let B := ((Ico (2^j) (2^(j+1))).filter (fun n : ℕ =>
      ∃ x : ℕ, n ≤ x ∧ x ≤ n + 2*j+1 ∧ collatzStep^[2*j] x ≠ collatzStep^[2*j] n))
  let C := (((Ico (2^j) (2^(j+1))).image (fun n : ℕ => n / (j+1))).filter
      (fun q => ¬ ∃ i : ℕ, i ≤ j ∧ ∃ t : ℕ, collatzStep^[t] ((j+1)*(q+1)+i) = 1))
  change A.card ≤ B.card + C.card * (j+1)
  have h : (A \ B).card ≤ (C ×ˢ range (j+1)).card := by
    apply card_le_card_of_injOn (fun n => (n / (j+1), n % (j+1)))
    · intro n hn
      obtain ⟨ha,hb⟩ := mem_sdiff.mp hn
      obtain ⟨hs,_,_,hbad⟩ := mem_filter.mp ha
      refine mem_product.mpr ⟨mem_filter.mpr ⟨mem_image_of_mem _ hs, ?_⟩,
        mem_range.mpr (Nat.mod_lt _ (by omega))⟩
      rintro ⟨i,hi,hw⟩
      dsimp only at hw
      have hr := Nat.mod_lt n (show 0 < j+1 by omega)
      have hd := Nat.mod_add_div n (j+1)
      apply hbad
      refine transfer (k := 2*j) ?_ hw
      by_contra hne
      apply hb
      refine mem_filter.mpr ⟨hs, _, ?_, ?_, hne⟩ <;> rw [Nat.mul_succ] <;> omega
    · intro x _ y _ e
      obtain ⟨hd,hr⟩ := Prod.mk.inj e
      have hx := Nat.mod_add_div x (j+1)
      rw [hd,hr] at hx
      exact hx.symm.trans (Nat.mod_add_div y (j+1))
  rw [card_product, card_range] at h
  have hu : A ⊆ B ∪ (A \ B) := by
    intro n hn
    by_cases hb : n ∈ B
    · exact mem_union_left _ hb
    · exact mem_union_right _ (mem_sdiff.mpr ⟨hn,hb⟩)
  exact (card_le_card hu).trans ((card_union_le _ _).trans (Nat.add_le_add_left h _))

def H1 : Prop :=
  ∀ d : ℕ, 0 < d → ∃ K : ℕ, ∀ k : ℕ, K ≤ k →
    (d : ℚ) * ∑ j ∈ range k, (((Ico (2^j) (2^(j+1))).filter (fun n : ℕ =>
      ∃ x : ℕ, n ≤ x ∧ x ≤ n + 2*j+1 ∧ collatzStep^[2*j] x ≠ collatzStep^[2*j] n)).card : ℚ) / 2^j ≤ k

def H2 : Prop :=
  ∀ d M : ℕ, 0 < d → ∃ k : ℕ, M ≤ k ∧
    (d : ℚ) * ∑ j ∈ range k, ((((Ico (2^j) (2^(j+1))).image (fun n : ℕ => n / (j+1))).filter
      (fun q => ¬ ∃ i : ℕ, i ≤ j ∧ ∃ t : ℕ, collatzStep^[t] ((j+1)*(q+1)+i) = 1)).card * (j+1) : ℚ) / 2^j ≤ k

theorem main : H1 → H2 → OMA.R_CollatzConjecture_collatz_conjecture_R3_H1_R4_H2_R1_H2_R1.H2 := by
  intro h₁ h₂ d M hd
  obtain ⟨K,hK⟩ := h₁ (2*d) (by omega)
  obtain ⟨k,hk,hc⟩ := h₂ (2*d) (max M K) (by omega)
  obtain ⟨hm,hl⟩ := max_le_iff.mp hk
  refine ⟨k,hm,?_⟩
  have hb := hK k hl
  have h : (∑ j ∈ range k, (((Ico (2^j) (2^(j+1))).filter (fun n : ℕ => Odd n ∧ 5 ≤ n ∧ ¬ ∃ t : ℕ, collatzStep^[t] n = 1)).card : ℚ) / 2^j) ≤
      (∑ j ∈ range k, (((Ico (2^j) (2^(j+1))).filter (fun n : ℕ =>
      ∃ x : ℕ, n ≤ x ∧ x ≤ n + 2*j+1 ∧ collatzStep^[2*j] x ≠ collatzStep^[2*j] n)).card : ℚ) / 2^j) +
      (∑ j ∈ range k, ((((Ico (2^j) (2^(j+1))).image (fun n : ℕ => n / (j+1))).filter
      (fun q => ¬ ∃ i : ℕ, i ≤ j ∧ ∃ t : ℕ, collatzStep^[t] ((j+1)*(q+1)+i) = 1)).card * (j+1) : ℚ) / 2^j) := by
    rw [← sum_add_distrib]
    apply sum_le_sum
    intro j _
    rw [← add_div]
    apply div_le_div_of_nonneg_right _ (by positivity)
    exact_mod_cast shell_cover j
  refine (mul_le_mul_of_nonneg_left h (Nat.cast_nonneg d)).trans ?_
  push_cast at hb hc
  rw [mul_add]
  linarith

end OMA.R_CollatzConjecture_collatz_conjecture_R3_H1_R4_H2_R1_H2_R1_H2_R1
