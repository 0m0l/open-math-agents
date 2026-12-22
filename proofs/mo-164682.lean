import OMAStatements.S_mo_164682
import Mathlib

namespace OMA.MO164682

open OMA.S_mo_164682

open OMA.S_mo_164682

theorem main' : 
    ∀ (p α t : Nat) (a b c : Int),
    ¬ (2 ∣ a ∧ 2 ∣ c) →
    a^(p+1) + 2^(α+1)*b^(p+1) + c^(p+1) = 0 →
    (t = 0 ∨ t = 1 ∨ t = 3 ∨ t = 5) →
    (t ≤ 3 ↔ (4 : Int) ∣ 2^(α+1)*b^(p+1)) →
    (t = 5 ↔ α = 0 ∧ ¬ 2 ∣ a*b*c) ∧
    ((∃ u : Nat, u ≤ t ∧ 0 < genusX0Pow2 u) ↔ α = 0 ∧ ¬ 2 ∣ a*b*c)
    := by
  intro p α t a b c hac heq ht hiff
  have P2 : Prime (2 : Int) := Int.prime_two
  have toC : (2 : Int) ∣ a → (2 : Int) ∣ c := by
    intro h
    have e : c ^ (p + 1) = -(a ^ (p + 1) + 2 ^ (α + 1) * b ^ (p + 1)) := by linarith
    have h1 : (2 : Int) ∣ a ^ (p + 1) := dvd_pow h (Nat.succ_ne_zero p)
    have h2 : (2 : Int) ∣ 2 ^ (α + 1) * b ^ (p + 1) := dvd_mul_of_dvd_left (dvd_pow_self 2 (Nat.succ_ne_zero α)) _
    have h3 : (2 : Int) ∣ c ^ (p + 1) := by
      rw [e]
      exact dvd_neg.mpr (dvd_add h1 h2)
    exact P2.dvd_of_dvd_pow h3
  have toA : (2 : Int) ∣ c → (2 : Int) ∣ a := by
    intro h
    have e : a ^ (p + 1) = -(c ^ (p + 1) + 2 ^ (α + 1) * b ^ (p + 1)) := by linarith
    have h1 : (2 : Int) ∣ c ^ (p + 1) := dvd_pow h (Nat.succ_ne_zero p)
    have h2 : (2 : Int) ∣ 2 ^ (α + 1) * b ^ (p + 1) := dvd_mul_of_dvd_left (dvd_pow_self 2 (Nat.succ_ne_zero α)) _
    have h3 : (2 : Int) ∣ a ^ (p + 1) := by
      rw [e]
      exact dvd_neg.mpr (dvd_add h1 h2)
    exact P2.dvd_of_dvd_pow h3
  have ha : ¬ (2 : Int) ∣ a := fun h => hac ⟨h, toC h⟩
  have hc : ¬ (2 : Int) ∣ c := fun h => hac ⟨toA h, h⟩
  have hb : (2 : Int) ∣ a * b * c ↔ (2 : Int) ∣ b := by
    constructor
    · intro h
      rcases P2.dvd_mul.mp h with h' | h'
      · rcases P2.dvd_mul.mp h' with h'' | h''
        · exact absurd h'' ha
        · exact h''
      · exact absurd h' hc
    · intro h
      exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right h a) c
  have four : (4 : Int) ∣ 2 ^ (α + 1) * b ^ (p + 1) ↔ ¬ (α = 0 ∧ ¬ (2 : Int) ∣ b) := by
    constructor
    · rintro h ⟨h0, hb2⟩
      subst h0
      rw [show (4 : Int) = 2 * 2 by norm_num, show (2 : Int) ^ (0 + 1) = 2 by norm_num] at h
      exact hb2 (P2.dvd_of_dvd_pow ((mul_dvd_mul_iff_left (by norm_num : (2 : Int) ≠ 0)).mp h))
    · intro h
      rw [show (4 : Int) = 2 * 2 by norm_num]
      by_cases h0 : α = 0
      · have hb2 : (2 : Int) ∣ b := by
          by_contra hn
          exact h ⟨h0, hn⟩
        exact mul_dvd_mul (dvd_pow_self 2 (Nat.succ_ne_zero α)) (dvd_pow hb2 (Nat.succ_ne_zero p))
      · obtain ⟨k, rfl⟩ : ∃ k, α = k + 1 := ⟨α - 1, by omega⟩
        exact dvd_mul_of_dvd_left ⟨2 ^ k, by ring⟩ _
  have main1 : t = 5 ↔ α = 0 ∧ ¬ (2 : Int) ∣ a * b * c := by
    rw [hb]
    constructor
    · intro h5
      by_contra hn
      have h3 := hiff.mpr (four.mpr hn)
      omega
    · intro h
      by_contra h5
      have h3 : t ≤ 3 := by omega
      exact (four.mp (hiff.mp h3)) h
  have g0 : ∀ u : Nat, u ≤ 3 → ¬ 0 < OMA.S_mo_164682.genusX0Pow2 u := by
    intro u hu
    interval_cases u <;> decide
  have g5 : 0 < OMA.S_mo_164682.genusX0Pow2 5 := by decide
  refine ⟨main1, ?_⟩
  rw [← main1]
  constructor
  · rintro ⟨u, hu, hg⟩
    by_contra h5
    exact g0 u (by omega) hg
  · intro h5
    exact ⟨5, by omega, g5⟩

end OMA.MO164682

theorem OMA.solution : type_of% @OMA.S_mo_164682.main := by
  exact OMA.MO164682.main'
