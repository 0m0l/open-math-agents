import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R3_H2_R3_H2_R1_H2_R1_H1_R4
import Mathlib

namespace CardLeAux

theorem X : ∀ a c : ℕ, ∀ S : Finset ℕ, 0 < a → Odd c → (∀ s ∈ S, s.Prime ∧ ¬ s ∣ 2 ^ a * c) → ∀ u : ℕ, u * (∏ s ∈ S, (1 + s)) = (2 * (2 ^ a * c)) * ∏ s ∈ S, s → S.card ≤ a + 1 := by
  intro a c S ha hc hS u hu
  have hodd : ∀ s ∈ S, Odd s := by
    intro s hs
    rcases (hS s hs).1.eq_two_or_odd' with h | h
    · exact absurd (h ▸ dvd_mul_of_dvd_left (dvd_pow_self 2 ha.ne') c) (hS s hs).2
    · exact h
  have h2 : 2 ^ S.card ∣ ∏ s ∈ S, (1 + s) := by
    rw [← Finset.prod_const]
    apply Finset.prod_dvd_prod_of_dvd
    intro s hs
    obtain ⟨k, hk⟩ := hodd s hs
    exact ⟨k + 1, by omega⟩
  have hoddP : Odd (c * ∏ s ∈ S, s) :=
    hc.mul (Finset.prod_induction _ Odd (fun _ _ => Odd.mul) odd_one hodd)
  have h3 : 2 ^ S.card ∣ 2 ^ (a + 1) * (c * ∏ s ∈ S, s) := by
    have h4 := Dvd.dvd.mul_left h2 u
    rw [hu] at h4
    have e : 2 ^ (a + 1) * (c * ∏ s ∈ S, s) = (2 * (2 ^ a * c)) * ∏ s ∈ S, s := by ring
    rw [e]
    exact h4
  have h5 : 2 ^ S.card ∣ 2 ^ (a + 1) :=
    (Nat.Coprime.pow_left _ (Nat.coprime_two_left.mpr hoddP)).dvd_of_dvd_mul_right h3
  exact (Nat.pow_dvd_pow_iff_le_right (by norm_num)).mp h5

end CardLeAux

open CardLeAux in
theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H2_R3_H2_R1_H2_R1_H1_R4.H1 := by
  exact X
