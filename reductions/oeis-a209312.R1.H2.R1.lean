import OMAReductions.R_oeis_a209312_R1

namespace OMA.R_oeis_a209312_R1_H2_R1

open OMA.S_oeis_a209312

/-- A practical divisor m supplies the explicit symmetric witness p = m whenever
the cofactor is between two and the sum of the divisors of m. -/
def H1 : Prop := ∀ m t : ℕ, Practical m → 2 ≤ t → t ≤ ∑ d ∈ m.divisors, d → P (m*t) m

/-- Only those integers for which every proper practical divisor has divisor
sum smaller than its cofactor still need a witness. -/
def H2 : Prop := ∀ n : ℕ, 3000 < n →
    (∀ m : ℕ, Practical m → m ∣ n → m < n → (∑ d ∈ m.divisors, d) < n / m) →
    ∃ p : ℕ, P n p

theorem main : H1 → H2 → OMA.R_oeis_a209312_R1.H2 := by
  intro family residual n hn
  unfold a
  apply (Set.ncard_pos ((Set.finite_Iio n).subset (fun x hx => hx.2.1))).mpr
  by_cases found : ∃ m t : ℕ, Practical m ∧ 2 ≤ t ∧ t ≤ (∑ d ∈ m.divisors, d) ∧ n = m*t
  · obtain ⟨m,t,hm,lo,hi,rfl⟩ := found
    exact ⟨m, family m t hm lo hi⟩
  · apply residual n hn
    intro m hm div small
    obtain ⟨t, rfl⟩ := div
    have ht : 2 ≤ t := by
      by_contra! h
      interval_cases t <;> simp at small
    by_contra! bound
    apply found
    exact ⟨m,t,hm,ht,by simpa only [Nat.mul_div_cancel_left t hm.1] using bound,rfl⟩

end OMA.R_oeis_a209312_R1_H2_R1
