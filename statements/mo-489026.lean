import Mathlib

/-! # A class of curves in SO(3)
https://mathoverflow.net/questions/489026

An explicit entrywise ODE. Use the three-mode form of Rodrigues' formula:
the three constant coefficient matrices multiply exp(-iαt), 1, exp(iαt).
Allowing arbitrary coefficient matrices gives the same annihilator.
-/
namespace OMA.S_mo_489026
open scoped BigOperators
abbrev M := Matrix (Fin 3) (Fin 3) ℂ
noncomputable def wave (a t : ℝ) := Complex.exp ((a : ℂ) * Complex.I * t)
noncomputable def freqs : List ℝ → List ℝ
  | [] => [0]
  | a :: l => (freqs l).map (fun b => -a+b) ++ freqs l ++ (freqs l).map (fun b => a+b)
noncomputable def curve : List (ℝ × M × M × M) → ℝ → M
  | [], _ => 1
  | (a,A,B,C) :: l, t => (wave (-a) t • A + B + wave a t • C) * curve l t
noncomputable def ode : List ℝ → (ℝ → ℂ) → ℝ → ℂ
  | [], f => f
  | a :: l, f => ode l (fun t => deriv f t - (a : ℂ) * Complex.I * f t)
abbrev RMat := Matrix (Fin 3) (Fin 3) ℝ
abbrev Axis := {u : Fin 3 → ℝ // ∑ i, u i ^ 2 = 1}
noncomputable def skew (u : Axis) : RMat := !![0, -u.val 2, u.val 1; u.val 2, 0, -u.val 0; -u.val 1, u.val 0, 0]
noncomputable def projection (u : Axis) : RMat := fun i j => u.val i * u.val j
noncomputable def rot (u : Axis) (x : ℝ) : RMat := projection u + Real.cos x • (1 - projection u) + Real.sin x • skew u
noncomputable def rotations : List (ℝ × Axis) → ℝ → RMat
  | [], _ => 1
  | (a,u)::l,t => rot u (a*t) * rotations l t
theorem main : ∀ (l : List (ℝ × Axis)) (i j : Fin 3),
    ode (freqs (l.map Prod.fst)) (fun t => ((rotations l t i j : ℝ) : ℂ)) = 0 := by sorry
end OMA.S_mo_489026
