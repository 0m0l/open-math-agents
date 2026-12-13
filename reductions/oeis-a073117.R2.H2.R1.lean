import OMAReductions.R_oeis_a073117_R2

-- Reduction oeis-a073117.R2.H2.R1 of step oeis-a073117.R2.H2
-- Credit: @EN1AK

namespace OMA.R_oeis_a073117_R2_H2_R1

open OMA.S_oeis_a073117

/-- Uniform quadratic density at one sample in every backward dyadic interval. -/
def H1 : Prop := ∀ a u : ℤ, 0 ≤ a →
  (∃ N : ℕ, ∀ n ≥ N, (n : ℤ) ^ 2 ≤ 288 * ((n.log2 : ℤ) + 1) * b a u n) →
    ∃ C N : ℕ, 0 < C ∧ ∀ n ≥ N, ∃ r : ℕ,
      r ≤ n ∧ n ≤ 2 * r ∧ (r : ℤ) ^ 2 ≤ (C : ℤ) * b a u r

/-- Eventual monotonicity of the orbit. -/
def H2 : Prop := ∀ a u : ℤ, 0 ≤ a → ∃ N : ℕ,
  ∀ i j : ℕ, N ≤ i → i ≤ j → b a u i ≤ b a u j

theorem main : H1 → H2 → OMA.R_oeis_a073117_R2.H2 := by
  intro samples eventualMono a u ha hlog
  obtain ⟨C, N, hC, hsamples⟩ := samples a u ha hlog
  obtain ⟨M, hmono⟩ := eventualMono a u ha
  refine ⟨4 * C, max N (2 * M), by omega, ?_⟩
  intro n hn
  have hnN : N ≤ n := (le_max_left N (2 * M)).trans hn
  have hnM : 2 * M ≤ n := (le_max_right N (2 * M)).trans hn
  obtain ⟨r, hrn, hnr, hr⟩ := hsamples n hnN
  have hrM : M ≤ r := by omega
  have hbr : b a u r ≤ b a u n := hmono r n hrM hrn
  have hnr' : (n : ℤ) ≤ 2 * (r : ℤ) := by exact_mod_cast hnr
  have hsquare : (n : ℤ) ^ 2 ≤ 4 * (r : ℤ) ^ 2 := by
    have hnonneg : 0 ≤ (n : ℤ) := by positivity
    have hprod : 0 ≤ (2 * (r : ℤ) - n) * (2 * (r : ℤ) + n) :=
      mul_nonneg (by omega) (by positivity)
    nlinarith
  calc
    (n : ℤ) ^ 2 ≤ 4 * (r : ℤ) ^ 2 := hsquare
    _ ≤ 4 * ((C : ℤ) * b a u r) := by gcongr
    _ ≤ 4 * ((C : ℤ) * b a u n) := by gcongr
    _ = ((4 * C : ℕ) : ℤ) * b a u n := by push_cast; ring

end OMA.R_oeis_a073117_R2_H2_R1
