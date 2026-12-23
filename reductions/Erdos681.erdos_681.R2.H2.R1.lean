import OMAReductions.R_Erdos681_erdos_681_R2
import Mathlib

/-!
For the 2 mod 3 branch, shift 2 settles every composite p+2 whose least
prime factor exceeds 9, with no upper bound on that factor. Shifts 6 and
8 then settle their entire corresponding rough-composite classes. Their
complements split into the twin-prime branch and the two small-factor
branches, where a witness must use a later shift.
-/

namespace OMA.R_Erdos681_erdos_681_R2_H2_R1

private theorem quartic_bound {n h : ℕ} (hc : n.Composite) (hr : (h + 1) ^ 2 < n.minFac) :
    (h + 1) ^ 4 < n := by
  have hn : 0 < n := lt_of_lt_of_le (by decide : 0 < 2) hc.1
  have hsq := Nat.minFac_sq_le_self hn hc.2
  have hpow : ((h + 1) ^ 2) ^ 2 < n.minFac ^ 2 := Nat.pow_lt_pow_left hr (by decide)
  rw [← pow_mul] at hpow
  exact hpow.trans_le hsq

private theorem small_factor {p : ℕ} (hp : p.Prime) (hp2 : 2 < p)
    (hp3 : p % 3 = 2) (h : (p + 2).minFac ≤ 9) :
    5 ∣ p + 2 ∨ 7 ∣ p + 2 := by
  have hm := Nat.minFac_prime (show p + 2 ≠ 1 by omega)
  have he : ¬ 2 ∣ p + 2 := by
    obtain ⟨a, ha⟩ := hp.odd_of_ne_two hp2.ne'
    rw [Nat.dvd_iff_mod_eq_zero]
    omega
  have ht : ¬ 3 ∣ p + 2 := by
    rw [Nat.dvd_iff_mod_eq_zero]
    omega
  have hbound : ∀ q : Fin 10, q.val.Prime →
      q.val = 2 ∨ q.val = 3 ∨ q.val = 5 ∨ q.val = 7 := by decide
  have hd := Nat.minFac_dvd (p + 2)
  have hcases : (p + 2).minFac = 2 ∨ (p + 2).minFac = 3 ∨
      (p + 2).minFac = 5 ∨ (p + 2).minFac = 7 :=
    hbound ⟨(p + 2).minFac, Nat.lt_succ_iff.mpr h⟩ hm
  rcases hcases with h2 | h3 | h5 | h7
  · rw [h2] at hd
    exact (he hd).elim
  · rw [h3] at hd
    exact (ht hd).elim
  · rw [h5] at hd
    exact Or.inl hd
  · rw [h7] at hd
    exact Or.inr hd

/-- Twin primes after removal of the rough composites at shifts 6 and 8. -/
def H1 : Prop := ∃ B : ℕ, ∀ p : ℕ, B < p → p.Prime → p % 3 = 2 → (p + 2).Prime →
  ((p + 6).Prime ∨ (p + 6).minFac ≤ 49) →
  ((p + 8).Prime ∨ (p + 8).minFac ≤ 81) →
  ∃ h : ℕ, 12 ≤ h ∧ h % 2 = 0 ∧ (p + h).Composite ∧ (h + 1) ^ 2 < (p + h).minFac

/-- The branch where 5 divides p+2. -/
def H2 : Prop := ∃ B : ℕ, ∀ p : ℕ, B < p → p.Prime → p % 3 = 2 → 5 ∣ p + 2 →
  ((p + 6).Prime ∨ (p + 6).minFac ≤ 49) →
  ((p + 8).Prime ∨ (p + 8).minFac ≤ 81) →
  ∃ h : ℕ, 12 ≤ h ∧ h % 2 = 0 ∧ (p + h).Composite ∧ (h + 1) ^ 2 < (p + h).minFac

/-- The branch where 7 divides p+2 but 5 does not. -/
def H3 : Prop := ∃ B : ℕ, ∀ p : ℕ, B < p → p.Prime → p % 3 = 2 → 7 ∣ p + 2 → ¬ 5 ∣ p + 2 →
  ((p + 6).Prime ∨ (p + 6).minFac ≤ 49) →
  ((p + 8).Prime ∨ (p + 8).minFac ≤ 81) →
  ∃ h : ℕ, 12 ≤ h ∧ h % 2 = 0 ∧ (p + h).Composite ∧ (h + 1) ^ 2 < (p + h).minFac

theorem main : H1 → H2 → H3 → OMA.R_Erdos681_erdos_681_R2.H2 := by
  rintro ⟨B1, h1⟩ ⟨B2, h2⟩ ⟨B3, h3⟩
  refine ⟨max 2 (max B1 (max B2 B3)), ?_⟩
  intro p hpB hp hp3 _
  have hp2 : 2 < p := by omega
  suffices hh : ∃ h : ℕ, 2 ≤ h ∧ h % 2 = 0 ∧
      (p + h).Composite ∧ (h + 1) ^ 2 < (p + h).minFac by
    obtain ⟨h, hlo, he, hc, hr⟩ := hh
    exact ⟨h, hlo, he, quartic_bound hc hr, hc, hr⟩
  by_cases h6 : (p + 6).Prime ∨ (p + 6).minFac ≤ 49
  · by_cases h8 : (p + 8).Prime ∨ (p + 8).minFac ≤ 81
    · by_cases htp : (p + 2).Prime
      · obtain ⟨h, hlo, he, hc, hr⟩ := h1 p (by omega) hp hp3 htp h6 h8
        exact ⟨h, by omega, he, hc, hr⟩
      · by_cases hrough : 9 < (p + 2).minFac
        · exact ⟨2, by decide, by decide, ⟨by omega, htp⟩, hrough⟩
        · have hlater : ∃ h : ℕ, 12 ≤ h ∧ h % 2 = 0 ∧
              (p + h).Composite ∧ (h + 1) ^ 2 < (p + h).minFac := by
            rcases small_factor hp hp2 hp3 (by omega) with h5 | h7
            · exact h2 p (by omega) hp hp3 h5 h6 h8
            · by_cases h5 : 5 ∣ p + 2
              · exact h2 p (by omega) hp hp3 h5 h6 h8
              · exact h3 p (by omega) hp hp3 h7 h5 h6 h8
          obtain ⟨h, hlo, he, hc, hr⟩ := hlater
          exact ⟨h, by omega, he, hc, hr⟩
    · push Not at h8
      exact ⟨8, by decide, by decide, ⟨by omega, h8.1⟩, h8.2⟩
  · push Not at h6
    exact ⟨6, by decide, by decide, ⟨by omega, h6.1⟩, h6.2⟩

end OMA.R_Erdos681_erdos_681_R2_H2_R1
