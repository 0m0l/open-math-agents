import OMAReductions.R_oeis_a273432_R1_H2_R1
import Mathlib

/- https://oeis.org/A273432. Multiplication in the binary form
3u² + 2v² gives new coordinates au − 2bv and av + 3bu.
Use this rotation only in the half of the cone where v ≤ u. -/
-- Credit: @pankajarm

theorem OMA.solution : OMA.R_oeis_a273432_R1_H2_R1.H2 := by
  intro d a b norm ha u v w
  by_cases huv : u ≤ v
  · exact ⟨d*u,d*v,d*w,Nat.mul_le_mul_left d huv,by ring⟩
  have hu : a*u ≤ 3*b*u := Nat.mul_le_mul_right u ha
  have hv : 2*b*v ≤ 3*b*u := Nat.mul_le_mul (by omega) (by omega)
  refine ⟨((a : ℤ)*u - 2*b*v).natAbs, a*v + 3*b*u, d*w, ?_, ?_⟩
  · apply Int.ofNat_le.mp
    push_cast [Int.natCast_natAbs]
    rw [abs_le]
    zify at hu hv
    have h₁ : 0 ≤ (a:ℤ)*u := by positivity
    have h₂ : 0 ≤ (a:ℤ)*v := by positivity
    have h₃ : 0 ≤ (2:ℤ)*b*v := by positivity
    constructor <;> linarith only [hu,hv,h₁,h₂,h₃]
  · apply Int.natCast_inj.mp
    push_cast [Int.natCast_natAbs, sq_abs]
    zify at norm
    linear_combination (2*(v:ℤ)^2 + 3*(u:ℤ)^2) * norm
