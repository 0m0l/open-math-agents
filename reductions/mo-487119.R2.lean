import OMAStatements.S_mo_487119
import Mathlib

/-! Credit: @bigdegenenergy. -/

namespace OMA.R_mo_487119_R2

open OMA.S_mo_487119 (finalB)

/-- The entire trajectory on odd prime triples, with the jump at update `(k+1)/2`. -/
def H1 : Prop :=
  ∀ k : ℕ, k % 2 = 1 → k.Prime → (2 * k - 1).Prime → (3 * k - 2).Prime →
    ∀ j : ℕ, j ≤ k - 1 →
      (List.range j).foldl
        (fun s t =>
          let i := t + 1
          (s.1 + Nat.gcd (s.1 + s.2) (s.1 - k + i),
           s.2 + Nat.gcd (s.1 + k - i) (s.2 + i - 1))) (k, 1) =
        (if j < (k + 1) / 2 then k + j else 2 * k + j - 1, j + 1)

/-- The remaining converse for odd inputs other than 1 and 5. -/
def H2 : Prop :=
  ∀ k : ℕ, k % 2 = 1 → k ≠ 1 → k ≠ 5 → finalB k = k →
    k.Prime ∧ (2 * k - 1).Prime ∧ (3 * k - 2).Prime

theorem prime_gcd_of_lt {p t : ℕ} (hp : p.Prime) (ht : 0 < t) (hlt : t < p) :
    Nat.gcd p t = 1 :=
  (hp.coprime_iff_not_dvd).mpr (fun h => (Nat.not_le_of_lt hlt) (Nat.le_of_dvd ht h))

theorem prime_jump_trajectory : H1 := by
  intro k hk hp hq hr j
  have hk2 := hp.two_le
  induction j with
  | zero =>
    intro _
    have hz : 0 < (k + 1) / 2 := by omega
    simp [hz]
  | succ j ih =>
    intro hj
    have hj' : j ≤ k - 1 := by omega
    rw [List.range_succ, List.foldl_append, ih hj']
    simp only [List.foldl_cons, List.foldl_nil]
    by_cases hpre : j < (k + 1) / 2
    · rw [if_pos hpre]
      have hA₁ : k + j + (j + 1) = k + (2 * j + 1) := by omega
      have hA₂ : k + j - k + (j + 1) = 2 * j + 1 := by omega
      have hB₁ : k + j + k - (j + 1) = 2 * k - 1 := by omega
      have hB₂ : j + 1 + (j + 1) - 1 = 2 * j + 1 := by omega
      rw [hA₁, hA₂, hB₁, hB₂, Nat.gcd_add_self_left,
        prime_gcd_of_lt hq (by omega) (by omega)]
      by_cases hhit : j + 1 = (k + 1) / 2
      · have he : 2 * j + 1 = k := by omega
        rw [if_neg (by omega), he, Nat.gcd_self]
        congr 1 <;> omega
      · rw [if_pos (by omega), prime_gcd_of_lt hp (by omega) (by omega)]
        congr 1 <;> omega
    · rw [if_neg hpre, if_neg (show ¬ j + 1 < (k + 1) / 2 by omega)]
      have hA₁ : 2 * k + j - 1 + (j + 1) = k + (2 * j + k) := by omega
      have hA₂ : 2 * k + j - 1 - k + (j + 1) = 2 * j + k := by omega
      have hB₁ : 2 * k + j - 1 + k - (j + 1) = 3 * k - 2 := by omega
      have hB₂ : j + 1 + (j + 1) - 1 = 2 * j + 1 := by omega
      have hn : ¬ k ∣ 2 * j := by
        intro hd
        rcases hp.dvd_mul.mp hd with h | h
        · have := Nat.le_of_dvd (by decide : 0 < (2 : ℕ)) h
          omega
        · have := Nat.le_of_dvd (show 0 < j by omega) h
          omega
      have hg : Nat.gcd k (2 * j) = 1 := hp.coprime_iff_not_dvd.mpr hn
      rw [hA₁, hA₂, hB₁, hB₂, Nat.gcd_add_self_left, Nat.gcd_add_self_right,
        hg, prime_gcd_of_lt hr (by omega) (by omega)]
      congr 1 <;> omega

theorem main : H1 → H2 → type_of% @OMA.S_mo_487119.main := by
  intro h1 h2 k hk
  constructor
  · rintro ⟨hp, hq, hr⟩
    have hk2 := hp.two_le
    refine ⟨by omega, ?_, ?_⟩
    · intro h
      subst k
      exact (by decide : ¬ (9 : ℕ).Prime) hq
    · unfold finalB
      rw [h1 k hk hp hq hr (k - 1) (Nat.le_refl _)]
      change k - 1 + 1 = k
      omega
  · rintro ⟨h1ne, h5ne, hb⟩
    exact h2 k hk h1ne h5ne hb

end OMA.R_mo_487119_R2
