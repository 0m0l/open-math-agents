import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H3_R2_H3_R3_H3_R1

-- Reduction Erdos470.erdos_470.variants.odd_weird_10_pow_21.R1.H1.R2.H3.R1.H3.R2.H3.R3.H3.R1.H1.R2 of step Erdos470.erdos_470.variants.odd_weird_10_pow_21.R1.H1.R2.H3.R1.H3.R2.H3.R3.H3.R1.H1
-- Credit: @bravehon8690

namespace OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H3_R2_H3_R3_H3_R1_H1_R2


def H1 : Prop := ∀ n : ℕ, n < 10 ^ 21 → Odd n → n.Abundant →
    (∀ d ∈ n.properDivisors, d.Deficient) → 3 ∣ n → n.primeFactors.card = 8 →
    n.factorization 3 = 1 → ¬ 5 ∣ n → 7 ∣ n →
    let A := n.properDivisors.filter (· ≤ 1000)
    ∀ t : ℕ, 47 ≤ t → t + 47 ≤ ∑ d ∈ A, d → ∃ B ⊆ A, ∑ d ∈ B, d = t

def H2 : Prop := ∀ n : ℕ, n < 10 ^ 21 → Odd n → n.Abundant →
    (∀ d ∈ n.properDivisors, d.Deficient) → 3 ∣ n → n.primeFactors.card = 8 →
    n.factorization 3 = 1 → ¬ 5 ∣ n → 7 ∣ n →
    ∀ d ∈ n.properDivisors, 1000 < d →
      d + 93 ≤ ∑ x ∈ n.properDivisors.filter (· < d), x

def H3 : Prop := ∀ n : ℕ, n < 10 ^ 21 → Odd n → n.Abundant →
    (∀ d ∈ n.properDivisors, d.Deficient) → 3 ∣ n → n.primeFactors.card = 8 →
    n.factorization 3 = 1 → ¬ 5 ∣ n → 7 ∣ n →
    n + 47 ≤ ∑ d ∈ n.properDivisors, d

lemma propagate (D : Finset ℕ)
    (seed : ∀ t : ℕ, 47 ≤ t → t + 47 ≤ ∑ d ∈ D.filter (· ≤ 1000), d →
      ∃ B ⊆ D.filter (· ≤ 1000), ∑ d ∈ B, d = t)
    (gap : ∀ d ∈ D, 1000 < d → d + 93 ≤ ∑ x ∈ D.filter (· < d), x)
    (k : ℕ) (hk : 1000 ≤ k) :
    ∀ t : ℕ, 47 ≤ t → t + 47 ≤ ∑ d ∈ D.filter (· ≤ k), d →
      ∃ B ⊆ D.filter (· ≤ k), ∑ d ∈ B, d = t := by
  induction k, hk using Nat.le_induction with
  | base => exact seed
  | succ k hk ih =>
    by_cases he : k+1 ∈ D
    · let A := D.filter (· ≤ k)
      have ha : k+1 ∉ A := by simp [A]
      have hu : D.filter (· ≤ k+1) = insert (k+1) A := by
        ext x
        simp only [A, Finset.mem_insert, Finset.mem_filter]
        by_cases h : x = k+1
        · simp [h, he]
        · simp [h, show x ≤ k+1 ↔ x ≤ k by omega]
      have hg := gap _ he (by omega)
      simp only [Nat.lt_succ_iff] at hg
      change k+1+93 ≤ ∑ x ∈ A, x at hg
      rw [hu, Finset.sum_insert ha]
      intro t ht hs
      by_cases h : t + 47 ≤ ∑ x ∈ A, x
      · obtain ⟨B,hB,e⟩ := ih t ht h
        exact ⟨B, hB.trans (Finset.subset_insert _ _), e⟩
      · obtain ⟨B,hB,e⟩ := ih (t-(k+1)) (by omega) (by change _ ≤ ∑ x ∈ A, x; omega)
        refine ⟨insert (k+1) B, Finset.insert_subset_insert _ hB, ?_⟩
        rw [Finset.sum_insert (fun hmem => ha (hB hmem)), e]
        omega
    · have hu : D.filter (· ≤ k+1) = D.filter (· ≤ k) := by
        ext x
        simp only [Finset.mem_filter]
        by_cases h : x = k+1
        · simp [h, he]
        · simp [show x ≤ k+1 ↔ x ≤ k by omega]
      rw [hu]
      exact ih

theorem main : H1 → H2 → H3 → OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H3_R2_H3_R3_H3_R1.H1 := by
  intro h₁ h₂ h₃ n hn ho ha hd h3 hc hv h5 h7
  have hs := h₁ n hn ho ha hd h3 hc hv h5 h7
  have hg := h₂ n hn ho ha hd h3 hc hv h5 h7
  have ht := h₃ n hn ho ha hd h3 hc hv h5 h7
  have hlow : 47 ≤ n := by
    by_contra! h
    obtain ⟨a,ha'⟩ := ho
    have hn' : n = 21 := by omega
    have e : (21 : ℕ).properDivisors = {1, 3, 7} := by
      ext d
      rw [Nat.mem_properDivisors]
      by_cases h : d < 21
      · interval_cases d <;> decide
      · simp only [Finset.mem_insert, Finset.mem_singleton]
        omega
    rw [hn', e] at ht
    norm_num at ht
  have h := propagate n.properDivisors hs hg (n+1000) (by omega)
  have e : n.properDivisors.filter (· ≤ n+1000) = n.properDivisors := by
    apply Finset.filter_true_of_mem
    intro d hmem
    have := (Nat.mem_properDivisors.mp hmem).2
    omega
  rw [e] at h
  exact ⟨by omega, h n hlow ht⟩

end OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H3_R2_H3_R3_H3_R1_H1_R2
