import OMAReductions.R_ReedOmegaDeltaChi_reed_omega_delta_chi_conjecture_R1_H2_R1
import Mathlib

theorem OMA.solution : OMA.R_ReedOmegaDeltaChi_reed_omega_delta_chi_conjecture_R1_H2_R1.H1 := by
  intro h V G hlt
  cases hd : G.emaxDegree with
  | top => simp
  | coe d =>
    rw [hd] at hlt
    obtain ⟨ω, hω⟩ : ∃ ω : ℕ, G.ecliqueNum = ω :=
      ⟨G.ecliqueNum.toNat, (ENat.coe_toNat (ne_top_of_lt hlt)).symm⟩
    rw [hω] at hlt ⊢
    have hc := h G ω d hω hd (by exact_mod_cast hlt)
    have h1 := hc.chromaticNumber_le
    calc 2 * G.chromaticNumber ≤ 2 * (((ω + d + 2) / 2 : ℕ) : ℕ∞) := by gcongr
      _ = ((2 * ((ω + d + 2) / 2) : ℕ) : ℕ∞) := by push_cast; ring
      _ ≤ ((ω + d + 2 : ℕ) : ℕ∞) := by exact_mod_cast Nat.mul_div_le (ω + d + 2) 2
      _ = (ω : ℕ∞) + d + 2 := by push_cast; ring
