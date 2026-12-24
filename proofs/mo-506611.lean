import OMAStatements.S_mo_506611
import Mathlib

open OMA.S_mo_506611

namespace OMA.P_mo_506611

theorem central {K A : Type} [Field K] [Ring A] [Algebra K A]
    (f : A →ₗ[K] K) (a : A) :
    leftActBilin a (comul f) = rightActBilin (comul f) a := by
  ext x y
  change f ((x * a) * y) = f (x * (a * y))
  rw [mul_assoc]

variable {K : Type} [Field K]

@[simp] theorem mul_re (x y : DualNum K) : (x * y).re = x.re * y.re := rfl
@[simp] theorem mul_eps (x y : DualNum K) :
    (x * y).eps = x.re * y.eps + x.eps * y.re := rfl
@[simp] theorem one_re : (1 : DualNum K).re = 1 := rfl
@[simp] theorem one_eps : (1 : DualNum K).eps = 0 := rfl

theorem phi_eval (c : BarMid K) (x y : DualNum K) :
    phiDualNum c x y =
      (c 1 1 0 - c 0 1 1) * x.re * y.re +
        c 1 1 1 * (x.re * y.eps - x.eps * y.re) := by
  simp only [phiDualNum, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul]
  simp [phiTermLin, dualBasisLin, epsPow]
  <;> ring

theorem kernel_coords (c : BarMid K) (h : phiDualNum c = 0) :
    c 1 1 0 = c 0 1 1 ∧ c 1 1 1 = 0 := by
  have hh (x y : DualNum K) := congrArg (fun B : DualNum K →ₗ[K] DualNum K →ₗ[K] K => B x y) h
  have h1 := hh ⟨1, 0⟩ ⟨1, 0⟩
  have h2 := hh ⟨1, 0⟩ ⟨0, 1⟩
  simp [phi_eval] at h1 h2
  exact ⟨sub_eq_zero.mp h1, h2⟩

theorem kernel_of_coords (c : BarMid K) (h : c 1 1 0 = c 0 1 1)
    (h' : c 1 1 1 = 0) : phiDualNum c = 0 := by
  ext x y
  simp [phi_eval, h, h']

end OMA.P_mo_506611

open OMA.P_mo_506611

theorem OMA.solution : type_of% @OMA.S_mo_506611.main := by
  refine ⟨?_, ?_, ?_⟩
  · exact central
  · intro K A M _ _ _ _ _ _ _ φ hl hr f ω hω
    refine ⟨?_, ?_, ?_⟩
    · intro a
      rw [map_sub, hl, hr, hω, central, sub_self]
    · intro a b
      rw [smul_sub, smul_sub, mul_smul, MulOpposite.op_mul, mul_smul, smul_comm a (MulOpposite.op b)]
      abel
    · constructor
      · rintro ⟨η, hη, he⟩
        refine ⟨ω - η, by rw [map_sub, hω, hη]; exact sub_zero (comul f), ?_⟩
        intro a
        apply sub_eq_zero.mp
        rw [smul_sub, smul_sub]
        calc
          _ = (a • ω - MulOpposite.op a • ω) - (a • η - MulOpposite.op a • η) := by abel
          _ = 0 := by rw [he a, sub_self]
      · rintro ⟨ω', hω', hc⟩
        refine ⟨ω - ω', by rw [map_sub, hω, hω', sub_self], ?_⟩
        intro a
        rw [smul_sub, smul_sub, hc a]
        abel
  · intro K _
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro a c
      constructor
      · ext x y
        change phiDualNum (leftActBar a c) x y = phiDualNum c (x * a) y
        simp [phi_eval, leftActBar]
        ring
      · ext x y
        change phiDualNum (rightActBar c a) x y = phiDualNum c x (a * y)
        simp [phi_eval, rightActBar]
        ring
    · intro c
      refine ⟨?_, ?_, ?_, ?_⟩
      · rintro ⟨h000, h001, h100, h101, h111, he⟩
        refine ⟨kernel_of_coords c he h111, ?_⟩
        intro a
        simp [InTauSub, leftActBar, rightActBar, h000, h001, h100, h101, h111, he]
      · rintro ⟨h010, h011, h110, h111⟩
        refine ⟨kernel_of_coords c (h110.trans h011.symm) h111, ?_⟩
        intro a
        simp [InInjSub, leftActBar, rightActBar, h010, h011, h110, h111]
      · rintro ⟨h000, h001, h100, h101, h111, he⟩ ⟨h010, h011, h110, _⟩
        funext i j l
        fin_cases i <;> fin_cases j <;> fin_cases l <;> assumption
      · intro h
        obtain ⟨he, h111⟩ := kernel_coords c h
        refine ⟨tauMap ⟨c 1 1 0, c 0 1 0⟩, fun i j l => if j = 0 then c i j l else 0, ?_, ?_, ?_⟩
        · simp [InTauSub, tauMap]
        · simp [InInjSub]
        · funext i j l
          fin_cases i <;> fin_cases j <;> fin_cases l <;> simp [tauMap, he, h111]
    · refine ⟨?_, ?_, ?_, ?_⟩
      · intro x y h
        have h1 := congrFun (congrFun (congrFun h 0) 1) 0
        have h2 := congrFun (congrFun (congrFun h 1) 1) 0
        simp [tauMap] at h1 h2
        cases x; cases y; congr
      · intro x
        simp [InTauSub, tauMap]
      · intro c h
        obtain ⟨h000, h001, h100, h101, h111, he⟩ := h
        refine ⟨⟨c 1 1 0, c 0 1 0⟩, ?_⟩
        funext i j l
        fin_cases i <;> fin_cases j <;> fin_cases l <;> simp [tauMap, h000, h001, h100, h101, h111, he]
      · intro a x
        constructor <;> funext i j l <;> fin_cases i <;> fin_cases j <;> fin_cases l <;>
          simp [tauMap, leftActBar, rightActBar] <;> ring
    · refine ⟨?_, rfl, ?_, ?_, ?_, ?_⟩
      · change (1 : K) ≠ 0
        exact one_ne_zero
      · ext x y
        change phiDualNum omegaDualNum x y = (x * y).re
        simp [phi_eval, omegaDualNum]
      · intro a
        simp [InTauSub, leftActBar, rightActBar, omegaDualNum]
      · intro h
        have hh := congrFun (congrFun (congrFun h 0) 1) 0
        simp [leftActBar, rightActBar, omegaDualNum] at hh
      · rintro ⟨η, hη, he⟩
        obtain ⟨hc, _⟩ := kernel_coords η hη
        have hh := congrFun (congrFun (congrFun (he ⟨0, 1⟩) 0) 1) 0
        simp [leftActBar, rightActBar, omegaDualNum, hc] at hh
