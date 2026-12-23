import OMAReductions.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1
import Mathlib

/-!
Reduction of Erdos 114 step R1.H2.R1.H4.R2.H4.R1.H2.R1.H2.R1.H2.R1.H3.R1.H2.R1.H1.R1.H2.R1.H2 (the universal length bound `prop:new-mass`:
a monic polynomial of degree `n ≥ 16` with all critical values on the unit circle has lemniscate
length at most `U_n = 2π - 2π Γ(-1/n) / Γ((1 - 1/n)/2)^2`).
Follows Zhang (arXiv:2611.12830), Proposition `prop:new-mass`, in the form of the Lean development
`EHP` (`mobius_boundary_mass_bound`, `exists_global_mobius_polynomial_flow`). A centered monic `q`
of degree `n` with critical values on the unit circle is the time-0 member of a Möbius polynomial
flow `F` on the unit disk (each `F β` monic, centered, of degree `n`, with coefficient velocity
`(F β)^2 mod (F β)'`). For `r < 1` and `|ξ| = 1`, `N(r, ξ)` is the renormalized length deficit.
- H1 (`exists_global_mobius_polynomial_flow`): the flow exists for every centered monic polynomial
  of degree `n ≥ 2` with critical values in the closed unit disk.
- H2 (`mobius_boundary_mass_bound`, first excess term only): `length(F 0)` plus the first
  coefficient excess plus the mean boundary deficit is at most `U_n`.
`main` centres `q` by a Taylor shift (critical values and length are unchanged), takes the flow of
the centred polynomial, and drops the two nonnegative extra terms of H2.
-/

namespace OMA.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1

open Polynomial MeasureTheory Filter Metric Set
open scoped ENNReal

/-- The Möbius polynomial flow (Zhang `exists_global_mobius_polynomial_flow`). -/
def H1 : Prop :=
  ∀ n : ℕ, 2 ≤ n → ∀ p : ℂ[X], p.Monic → p.natDegree = n → p.coeff (n-1) = 0 →
    (∀ z : ℂ, p.derivative.IsRoot z → ‖p.eval z‖ ≤ 1) →
    ∃ F : ℂ → ℂ[X], F 0 = p ∧
      (∀ β ∈ ball (0:ℂ) 1, (F β).Monic ∧ (F β).natDegree = n ∧ (F β).coeff (n-1) = 0) ∧
      ∀ j : ℕ, ∀ β ∈ ball (0:ℂ) 1, HasDerivAt (fun t => (F t).coeff j)
        (((F β) ^ 2 % (F β).derivative).coeff j) β

/-- Boundary mass bound along the flow, keeping the first coefficient excess
(Zhang `mobius_boundary_mass_bound`). -/
def H2 : Prop :=
  ∀ n : ℕ, 2 ≤ n → ∀ F : ℂ → ℂ[X],
    (∀ β ∈ ball (0:ℂ) 1, (F β).Monic ∧ (F β).natDegree = n ∧ (F β).coeff (n-1) = 0) →
    (∀ j : ℕ, ∀ β ∈ ball (0:ℂ) 1, HasDerivAt (fun t => (F t).coeff j)
      (((F β) ^ 2 % (F β).derivative).coeff j) β) →
    (∀ z : ℂ, (F 0).derivative.IsRoot z → ‖(F 0).eval z‖ = 1) →
    ∀ N : ℝ → ℂ → ℝ, (∀ r ξ, N r ξ = (1 - r ^ 2) ^ (-(n:ℝ)⁻¹) *
      ((Erdos114.lemniscateLength (X ^ n - 1)).toReal - (Erdos114.lemniscateLength
        (C ((((1 - ‖(r:ℂ) * ξ‖ ^ 2) ^ (n:ℝ)⁻¹ : ℝ) : ℂ)⁻¹ ^ (F ((r:ℂ) * ξ)).natDegree)⁻¹ *
          (F ((r:ℂ) * ξ)).comp (C (((1 - ‖(r:ℂ) * ξ‖ ^ 2) ^ (n:ℝ)⁻¹ : ℝ) : ℂ)⁻¹ * X + C 0) -
          C (star ((r:ℂ) * ξ)))).toReal)) →
    Erdos114.lemniscateLength (F 0) +
        ENNReal.ofReal ((∫⁻ z in Erdos114.lemniscate (F 0), ENNReal.ofReal
          (‖(C (1 / 2 : ℂ) * ((F 0) ^ 2 / (F 0).derivative).derivative).eval z‖ ^ 2)
          ∂(μH[1] : Measure ℂ)).toReal - 2 * Real.pi * (((n : ℝ) + 1) / (2 * n)) ^ 2) +
        ∫⁻ ξ, liminf (fun k : ℕ => ENNReal.ofReal (N (1 - 1 / ((k:ℝ) + 2)) ξ)) atTop
          ∂((ENNReal.ofReal (2 * Real.pi))⁻¹ • (μH[1] : Measure ℂ).restrict (sphere (0:ℂ) 1)) ≤
      ENNReal.ofReal (2 * Real.pi - 2 * Real.pi * Real.Gamma (-(1 / (n : ℝ))) /
        Real.Gamma ((1 - 1 / (n : ℝ)) / 2) ^ 2)

theorem main : H1 → H2 → OMA.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1.H2 := by
  intro h1 h2 n hn q hq hd hu _
  have hn2 : 2 ≤ n := by omega
  -- Centre `q` by a Taylor shift.
  obtain ⟨a, ha⟩ : ∃ a : ℂ, (taylor a q).coeff (n - 1) = 0 := by
    have hdeg : (hasseDeriv (n - 1) q).natDegree = 1 := by
      rw [natDegree_hasseDeriv, hd]; omega
    have hne : hasseDeriv (n - 1) q ≠ 0 := by
      intro h; rw [h, natDegree_zero] at hdeg; exact zero_ne_one hdeg
    obtain ⟨a, ha⟩ := IsAlgClosed.exists_root (hasseDeriv (n - 1) q)
      (by rw [degree_eq_natDegree hne, hdeg]; exact one_ne_zero)
    exact ⟨a, by rw [taylor_coeff]; exact ha⟩
  set p := taylor a q with hpdef
  have hpd : p.natDegree = n := by rw [hpdef, natDegree_taylor, hd]
  have hpm : p.Monic := by
    rw [Monic, hpdef, leadingCoeff_taylor]; exact hq
  have heval : ∀ z, p.eval z = q.eval (z + a) := by
    intro z; rw [hpdef, taylor_eval]
  have hder : ∀ z, p.derivative.IsRoot z ↔ q.derivative.IsRoot (z + a) := by
    intro z
    rw [hpdef, taylor_apply, derivative_comp, IsRoot.def, IsRoot.def, eval_mul, eval_comp]
    simp
  have hlenp : Erdos114.lemniscateLength p = Erdos114.lemniscateLength q := by
    have hset : Erdos114.lemniscate p =
        (IsometryEquiv.addRight a) ⁻¹' Erdos114.lemniscate q := by
      ext z
      simp [Erdos114.lemniscate, heval]
    rw [Erdos114.lemniscateLength, Erdos114.lemniscateLength, hset,
      IsometryEquiv.hausdorffMeasure_preimage]
  have hup : ∀ z : ℂ, p.derivative.IsRoot z → ‖p.eval z‖ = 1 := fun z hz => by
    rw [heval]; exact hu _ ((hder z).1 hz)
  obtain ⟨F, hF0, hF, hflow⟩ := h1 n hn2 p hpm hpd ha (fun z hz => (hup z hz).le)
  have hu0 : ∀ z : ℂ, (F 0).derivative.IsRoot z → ‖(F 0).eval z‖ = 1 := by
    rw [hF0]; exact hup
  have Hmass := h2 n hn2 F hF hflow hu0 _ (fun _ _ => rfl)
  rw [← hlenp, ← hF0]
  exact (le_add_right le_rfl : Erdos114.lemniscateLength (F 0) ≤ _ + _).trans
    ((le_add_right le_rfl).trans Hmass)

end OMA.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1
