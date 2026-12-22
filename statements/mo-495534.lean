import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Tactic

/-!
# A Morse height function with a degenerate restriction to a torus fiber

Source: https://mathoverflow.net/questions/495534/height-function-on-fibre-of-a-fibration

Use angular coordinates on the three-torus with the bundle projection onto the
last circle. The periodic formulation uses the covering by real angular coordinates,
so the usual derivative and Hessian tests apply in its local coordinates.
The finite set condition verifies the regular-level hypothesis at each height.
On the fiber above angle zero there is a whole circle of degenerate critical points.
-/

noncomputable section


namespace OMA.S_mo_495534
open Real Set
open scoped ContDiff

def dx (h : ℝ → ℝ → ℝ → ℝ) (x y t : ℝ) := deriv (fun a => h a y t) x
def dy (h : ℝ → ℝ → ℝ → ℝ) (x y t : ℝ) := deriv (fun a => h x a t) y
def dt (h : ℝ → ℝ → ℝ → ℝ) (x y t : ℝ) := deriv (h x y) t

def Critical (h : ℝ → ℝ → ℝ → ℝ) (x y t : ℝ) : Prop :=
  dx h x y t = 0 ∧ dy h x y t = 0 ∧ dt h x y t = 0

def Hessian (h : ℝ → ℝ → ℝ → ℝ) (x y t : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  !![dx (dx h) x y t, dy (dx h) x y t, dt (dx h) x y t;
     dx (dy h) x y t, dy (dy h) x y t, dt (dy h) x y t;
     dx (dt h) x y t, dy (dt h) x y t, dt (dt h) x y t]

def IsRegularSlice (h : ℝ → ℝ → ℝ → ℝ) (s t : ℝ) : Prop :=
  ∀ x y, h x y t = s → dx h x y t ≠ 0 ∨ dy h x y t ≠ 0

theorem main : ∃ h : ℝ → ℝ → ℝ → ℝ,
    ContDiff ℝ ∞ (fun p : ℝ × ℝ × ℝ => h p.1 p.2.1 p.2.2) ∧
    (∀ y t, Function.Periodic (fun x => h x y t) (2 * π)) ∧
    (∀ x t, Function.Periodic (fun y => h x y t) (2 * π)) ∧
    (∀ x y, Function.Periodic (h x y) (2 * π)) ∧
    (∀ x y t, Critical h x y t → (Hessian h x y t).det ≠ 0) ∧
    (∀ s, {t ∈ Icc (-(π / 2)) (3 * π / 2) | ¬ IsRegularSlice h s t}.Finite) ∧
    (∀ y, dx h 0 y 0 = 0 ∧ dy h 0 y 0 = 0 ∧
      dy (dy h) 0 y 0 = 0 ∧ dx (dy h) 0 y 0 = 0) := by
  sorry

end OMA.S_mo_495534
