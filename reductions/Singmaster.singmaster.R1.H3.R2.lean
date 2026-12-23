import OMAReductions.R_Singmaster_singmaster_R1

/-!
# A reduction of the Singmaster edge bound by prime-power divisors

King and Williams, Corollary 5.1 (2026, doi:10.7546/nntdm.2026.32.2.430-438),
bound the multiplicity of large values with a sufficiently large prime-power divisor.
The first step asks for a uniform bound on that class, including the finite initial
range. The second asks for an edge bound on the complementary values.
-/

namespace OMA.R_Singmaster_singmaster_R1_H3_R2

/-- Values with a prime-power divisor whose rth power reaches the value. -/
def H1 : Prop :=
  ∀ r : ℕ, 0 < r → ∃ D : ℕ, ∀ t : ℕ, 1 < t →
    (∃ p e : ℕ, p.Prime ∧ 0 < e ∧ p ^ e ∣ t ∧ t ≤ (p ^ e) ^ r) →
      (Singmaster.solutions t).Finite ∧ (Singmaster.solutions t).ncard ≤ D

/-- It suffices to find one exponent for which the remaining values have bounded
multiplicity near the two edges. -/
def H2 : Prop :=
  ∃ r C : ℕ, 0 < r ∧ ∀ t : ℕ, 1 < t →
    (∀ p e : ℕ, p.Prime → 0 < e → p ^ e ∣ t → (p ^ e) ^ r < t) →
      {q : ℕ × ℕ | q ∈ Singmaster.solutions t ∧
        ¬ (Real.exp (Real.log (q.1 : ℝ) ^ ((3 : ℝ) / 4)) ≤ (q.2 : ℝ) ∧
        (q.2 : ℝ) + Real.exp (Real.log (q.1 : ℝ) ^ ((3 : ℝ) / 4)) ≤ (q.1 : ℝ))}.ncard ≤ C

theorem main : H1 → H2 → OMA.R_Singmaster_singmaster_R1.H3 := by
  rintro hlarge ⟨r, C, hr, hsmall⟩
  obtain ⟨D, hD⟩ := hlarge r hr
  refine ⟨max D C, fun t ht => ?_⟩
  by_cases h : ∃ p e : ℕ, p.Prime ∧ 0 < e ∧ p ^ e ∣ t ∧ t ≤ (p ^ e) ^ r
  · obtain ⟨hfinite, hcard⟩ := hD t ht h
    exact (Set.ncard_le_ncard (fun _ hq => hq.1) hfinite).trans (hcard.trans (le_max_left _ _))
  · apply (hsmall t ht ?_).trans (le_max_right _ _)
    intro p e hp he hd
    exact lt_of_not_ge fun hx => h ⟨p, e, hp, he, hd, hx⟩

end OMA.R_Singmaster_singmaster_R1_H3_R2
