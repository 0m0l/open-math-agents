import OMAReductions.R_oeis_a058887_R1
import Mathlib.Data.Nat.ModEq

/-! The residue of the prime multiplier modulo three determines
the only possible parity of an exponent producing a prime.
The multipliers below 37 have explicit rejecting witnesses. -/
namespace OMA.R_oeis_a058887_R1_H2_R1

open OMA.S_oeis_a058887

private def term (p k : ℕ) : ℕ := p*2^k+1

private theorem power_mod (k : ℕ) : 2^k%3=if k%2=0 then 1 else 2 := by
  induction k with
  | zero => decide
  | succ k ih =>
    rw [pow_succ, Nat.mul_mod (2^k) 2 3, ih]
    by_cases h : k%2=0
    · have odd : (k+1)%2≠0 := by omega
      simp [h,odd]
    · have even : (k+1)%2=0 := by omega
      simp [h,even]

theorem exponent_parity {p k : ℕ} (lo : 3<p) (residue : p%3≠0)
    (prime : (term p k).Prime) : k%2=p%3-1 := by
  have termLarge : 3<term p k := by
    have h := Nat.le_mul_of_pos_right p (by positivity : 0<(2:ℕ)^k)
    unfold term; omega
  have excludes : term p k%3≠0 := by
    intro mod
    exact Nat.not_prime_of_dvd_of_lt (Nat.dvd_of_mod_eq_zero mod) (by decide) termLarge prime
  have formula : term p k%3 = ((p%3)*(2^k%3)+1)%3 := by
    have a : p ≡ p%3 [MOD 3] := by simp [Nat.ModEq]
    have b : 2^k ≡ 2^k%3 [MOD 3] := by simp [Nat.ModEq]
    exact (a.mul b).add (Nat.ModEq.refl 1)
  rw [formula,power_mod] at excludes
  have rs : p%3=1 ∨ p%3=2 := by omega
  rcases rs with h | h <;> by_cases parity : k%2=0 <;> simp_all <;> omega

private theorem small {p : ℕ} (hi : p≤36) (prime : p.Prime) : ¬IsSierpinski p := by
  intro hs
  have lower := prime.two_le
  interval_cases p <;> norm_num at prime
  · exact hs.2 1 (by decide) (by norm_num)
  · exact hs.2 1 (by decide) (by norm_num)
  · exact hs.2 1 (by decide) (by norm_num)
  · exact hs.2 2 (by decide) (by norm_num)
  · exact hs.2 1 (by decide) (by norm_num)
  · exact hs.2 2 (by decide) (by norm_num)
  · exact hs.2 3 (by decide) (by norm_num)
  · exact hs.2 6 (by decide) (by norm_num)
  · exact hs.2 1 (by decide) (by norm_num)
  · exact hs.2 1 (by decide) (by norm_num)
  · exact hs.2 8 (by decide) (by norm_num)

private def FirstTestsFail (p : ℕ) : Prop := ∀ k : ℕ, 1≤k → k≤8 → ¬(term p k).Prime

def H1 : Prop := ∀ p : ℕ, 37≤p → p<271129 → p.Prime → p%3=1 → FirstTestsFail p →
  ∃ k : ℕ, 9≤k ∧ Even k ∧ (term p k).Prime
def H2 : Prop := ∀ p : ℕ, 37≤p → p<271129 → p.Prime → p%3=2 → FirstTestsFail p →
  ∃ k : ℕ, 9≤k ∧ Odd k ∧ (term p k).Prime

theorem main : H1 → H2 → OMA.R_oeis_a058887_R1.H2 := by
  intro even odd p prime hs
  by_contra! bound
  by_cases h : p≤36
  · exact small h prime hs
  have noThree : p%3≠0 := by
    intro mod
    exact Nat.not_prime_of_dvd_of_lt (Nat.dvd_of_mod_eq_zero mod) (by decide) (by omega) prime
  have tests : FirstTestsFail p := fun k hk _ => hs.2 k hk
  by_cases residue : p%3=1
  · obtain ⟨k,lo,_,works⟩ := even p (by omega) bound prime residue tests
    exact hs.2 k (by omega) works
  · obtain ⟨k,lo,_,works⟩ := odd p (by omega) bound prime (by omega) tests
    exact hs.2 k (by omega) works

end OMA.R_oeis_a058887_R1_H2_R1
