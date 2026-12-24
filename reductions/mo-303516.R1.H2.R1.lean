import OMAReductions.R_mo_303516_R1

/-!
# The even inputs in Sun's totient congruence
Credit: @Topgrace
Source: https://mathoverflow.net/questions/303516

The first case closes the interval m < 4φ(m) for even m.
The second retains all original divisor tests on the other side.
-/

namespace OMA.R_mo_303516_R1_H2_R1

def H1 : Prop := ∀ m : ℕ, 42 < m → Even m → m < 4*m.totient →
    (∀ p ∈ (m + m.totient).primeFactors, (p-1) * m.totient ≤ m) →
    (∀ k : ℕ, (2*k+1).Prime → 2*k+1 ∣ 2*m+m.totient → k*m.totient ≤ m) →
    ((4 * m.totient - m).primeFactors.erase 2).card ≤ 1 →
    (∀ d : ℕ, d ∣ m → d ∣ d.totient * m.totient → d.totient * m.totient ≤ m) →
    (∀ s : ℕ, s ∣ m.totient * (m + 1) → m < s → ¬ (s - m).Prime) →
    ∃ n : ℕ, 0 < n ∧ ¬ n.Prime ∧ (m+n) ∣ m.totient * n.totient

def H2 : Prop := ∀ m : ℕ, 42 < m → Even m → 4*m.totient ≤ m →
    (∀ p ∈ (m + m.totient).primeFactors, (p-1) * m.totient ≤ m) →
    (∀ k : ℕ, (2*k+1).Prime → 2*k+1 ∣ 2*m+m.totient → k*m.totient ≤ m) →
    (∀ d : ℕ, d ∣ m → d ∣ d.totient * m.totient → d.totient * m.totient ≤ m) →
    (∀ s : ℕ, s ∣ m.totient * (m + 1) → m < s → ¬ (s - m).Prime) →
    ∃ n : ℕ, 0 < n ∧ ¬ n.Prime ∧ (m+n) ∣ m.totient * n.totient

theorem main : H1 → H2 → OMA.R_mo_303516_R1.H2 := by
  intro small large m hm he h₁ h₂ h₄ hd hs
  rcases lt_or_ge m (4*m.totient) with lt | ge
  · exact small m hm he lt h₁ h₂ (h₄ lt) hd hs
  · exact large m hm he ge h₁ h₂ hd hs

end OMA.R_mo_303516_R1_H2_R1
