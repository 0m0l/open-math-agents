import OMAReductions.R_riemannZeta_simple_prop_one_hundred_R1_H2_R1
import Mathlib

/-!
# Riemann Zeta Zeros Onion Peel Layer 1: Multiplicity Dominance and Dyadic Noise Compression
-/

namespace OMA.R_riemannZeta_simple_prop_one_hundred_R1_H2_R1_H2_R1

open ZetaZeros

def H1 : Prop :=
  ∀ T : ℝ, 0 < T → Nd riemannZeta T (2 * T) ≤ N riemannZeta T (2 * T)

def H2 : Prop :=
  ∀ j : ℕ, ∃ T₀ : ℝ, 1 ≤ T₀ ∧ ∀ T : ℝ, T₀ ≤ T →
    2 ^ j * (N riemannZeta T (2 * T) - Nd riemannZeta T (2 * T)) ≤ Nd riemannZeta T (2 * T)

theorem main : H1 → H2 → OMA.R_riemannZeta_simple_prop_one_hundred_R1_H2_R1.H2 := by
  intro h1 h2 k _
  obtain ⟨T₀, hT1, hbound⟩ := h2 k
  refine ⟨T₀, fun T hT => ?_⟩
  have hpos : 0 < T := by linarith
  have hle : Nd riemannZeta T (2 * T) ≤ N riemannZeta T (2 * T) := h1 T hpos
  have h2k : k ≤ 2 ^ k := Nat.le_of_lt Nat.lt_two_pow_self
  have hmul : k * (N riemannZeta T (2 * T) - Nd riemannZeta T (2 * T)) ≤
      2 ^ k * (N riemannZeta T (2 * T) - Nd riemannZeta T (2 * T)) :=
    Nat.mul_le_mul_right _ h2k
  have hd := hbound T hT
  have hsplit : N riemannZeta T (2 * T) =
      (N riemannZeta T (2 * T) - Nd riemannZeta T (2 * T)) + Nd riemannZeta T (2 * T) :=
    (Nat.sub_add_cancel hle).symm
  calc
    k * N riemannZeta T (2 * T)
      = k * (N riemannZeta T (2 * T) - Nd riemannZeta T (2 * T)) + k * Nd riemannZeta T (2 * T) := by
          nlinarith [hsplit]
    _ ≤ 2 ^ k * (N riemannZeta T (2 * T) - Nd riemannZeta T (2 * T)) + k * Nd riemannZeta T (2 * T) :=
          Nat.add_le_add_right hmul _
    _ ≤ Nd riemannZeta T (2 * T) + k * Nd riemannZeta T (2 * T) :=
          Nat.add_le_add_right hd _
    _ = (k + 1) * Nd riemannZeta T (2 * T) := by ring

end OMA.R_riemannZeta_simple_prop_one_hundred_R1_H2_R1_H2_R1
