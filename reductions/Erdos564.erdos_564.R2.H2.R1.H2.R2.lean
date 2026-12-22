import OMAReductions.R_Erdos564_erdos_564_R2_H2_R1

open Filter
open OMA.R_Erdos564_erdos_564_R2_H2_R1
  (ramsey3_mono trim_monochromatic)

namespace OMA.R_Erdos564_erdos_564_R2_H2_R1_H2_R2

def H1 : Prop :=
  ∃ a : ℕ, 0 < a ∧ ∀ᶠ t : ℕ in atTop,
    ∃ f : Finset (Fin (2 ^ (2 ^ t))) → Fin 3,
      ¬ ∃ S : Finset (Fin (2 ^ (2 ^ t))), S.card = a * t ∧
        ∃ i : Fin 3, ∀ e : Finset (Fin (2 ^ (2 ^ t))),
          e ⊆ S → e.card = 3 → f e = i

def H2 : Prop :=
  ∃ b : ℕ, 0 < b ∧ ∀ᶠ l : ℕ in atTop,
    ∀ f : Finset (Fin (2 ^ (2 ^ (b * l)))) → Fin 4,
      ∃ S : Finset (Fin (2 ^ (2 ^ (b * l)))), S.card = l ∧
        ∃ i : Fin 4, ∀ e : Finset (Fin (2 ^ (2 ^ (b * l)))),
          e ⊆ S → e.card = 3 → f e = i

theorem main : H1 → H2 → OMA.R_Erdos564_erdos_564_R2_H2_R1.H2 := by
  rintro ⟨a, ha, hlow⟩ ⟨b, hb, hupp⟩
  obtain ⟨t₀, hlow_at⟩ := eventually_atTop.1 hlow
  obtain ⟨l₀, hupp_at⟩ := eventually_atTop.1 hupp
  let d : ℕ := a * b
  have hd : 0 < d := Nat.mul_pos ha hb
  have hd_real : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd
  have hden : (0 : ℝ) < 2 * (d : ℝ) := mul_pos (by norm_num) hd_real
  refine ⟨(2 * (d : ℝ))⁻¹, inv_pos.mpr hden,
    eventually_atTop.2 ⟨(t₀ + l₀ + 1) * d, ?_⟩⟩
  intro k hk m hforce
  let l : ℕ := k / d
  have hl : t₀ + l₀ + 1 ≤ l := (Nat.le_div_iff_mul_le hd).2 hk
  have hl_pos : 1 ≤ l := by omega
  have hl_upp : l₀ ≤ l := by omega
  have hbl : l ≤ b * l := by
    simpa only [Nat.one_mul] using
      Nat.mul_le_mul_right l (show 1 ≤ b by omega)
  have ht_low : t₀ ≤ b * l := (show t₀ ≤ l by omega).trans hbl
  have hk_div : k % d + d * l = k := Nat.mod_add_div k d
  have htrim : a * (b * l) ≤ k := by
    rw [← Nat.mul_assoc]
    change d * l ≤ k
    omega
  let N : ℕ := 2 ^ (2 ^ (b * l))
  obtain ⟨bad, hbad⟩ := hlow_at (b * l) ht_low
  have hN : N ≤ m := by
    by_contra h
    have hmN : m ≤ N := by omega
    obtain ⟨S, hS, i, hmono⟩ := ramsey3_mono hmN hforce bad
    have hsize : a * (b * l) ≤ S.card := by
      rw [hS]
      exact htrim
    obtain ⟨T, hT, hTmono⟩ := trim_monochromatic hsize hmono
    exact hbad ⟨T, hT, i, hTmono⟩
  have hd_le : d ≤ d * l := by
    simpa only [Nat.mul_one] using Nat.mul_le_mul_left d hl_pos
  have hk_double : k ≤ 2 * (d * l) := by
    have hrem : k % d < d := Nat.mod_lt k hd
    omega
  have hk_real : (k : ℝ) ≤ 2 * ((d : ℝ) * (l : ℝ)) := by
    exact_mod_cast hk_double
  refine ⟨l, ?_, ?_⟩
  · rw [mul_comm ((2 * (d : ℝ))⁻¹), ← div_eq_mul_inv]
    apply (div_le_iff₀ hden).2
    calc
      (k : ℝ) ≤ 2 * ((d : ℝ) * (l : ℝ)) := hk_real
      _ = (l : ℝ) * (2 * (d : ℝ)) := by ring
  · intro f
    obtain ⟨S, hS, i, hmono⟩ := ramsey3_mono hN (hupp_at l hl_upp) f
    exact ⟨S, le_of_eq hS.symm, i, hmono⟩

end OMA.R_Erdos564_erdos_564_R2_H2_R1_H2_R2
