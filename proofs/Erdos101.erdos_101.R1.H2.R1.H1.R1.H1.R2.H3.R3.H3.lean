import OMAReductions.R_Erdos101_erdos_101_R1_H2_R1_H1_R1_H1_R2_H3_R3
import Mathlib.Algebra.MvPolynomial.PDeriv

/-!
# Reusable geometry & algebraic-curve lemmas for Wave-6A Erdos101 Targets 1, 2, 3
-/

namespace Scratch101W6A1

open EuclideanGeometry MvPolynomial
open scoped Classical Polynomial BigOperators

-- ============================================================================
-- Target 1: Erdos101.erdos_101.R1.H1.R1.H1.R1.H2.R1.H2 (.R2, .R3)
-- ============================================================================
-- ============================================================================
-- Target 2: Erdos101.erdos_101.R1.H2.R1.H1.R1.H1.R1.H2 (.R1, .R2, .R3)
-- ============================================================================
theorem t2_curve_deg_pderiv :
    ∀ F : MvPolynomial (Fin 2) ℝ, (pderiv 1 F).totalDegree ≤ F.totalDegree := by
  intro F
  rw [MvPolynomial.totalDegree]
  apply Finset.sup_le
  intro s hs
  rw [MvPolynomial.mem_support_iff, MvPolynomial.coeff_pderiv] at hs
  have hne : MvPolynomial.coeff (s + Finsupp.single 1 1) F ≠ 0 := by
    intro h0; rw [h0] at hs; simp at hs
  have hmem : s + Finsupp.single 1 1 ∈ F.support := MvPolynomial.mem_support_iff.mpr hne
  have hle : (s + Finsupp.single 1 1).sum (fun _ e => e) ≤ F.totalDegree :=
    Finset.le_sup (f := fun m : Fin 2 →₀ ℕ => m.sum fun _ e => e) hmem
  have hsum : (s + Finsupp.single 1 1).sum (fun _ e => e) = s.sum (fun _ e => e) + 1 := by
    rw [Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl), Finsupp.sum_single_index rfl]
  omega

-- ============================================================================
-- Target 3: Erdos101.erdos_101.R2.H1.R1.H1.R1.H1.R1.H2 (.R1, .R2, .R3)
-- ============================================================================
end Scratch101W6A1

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R1_H2_R1_H1_R1_H1_R2_H3_R3.H3 := Scratch101W6A1.t2_curve_deg_pderiv
