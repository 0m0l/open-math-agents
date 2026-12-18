import Mathlib

/-!
# Constructing Thompson conjugators for a two-qubit Hamiltonian

Source: https://mathoverflow.net/questions/218279

Use the ordered even and odd parity bases (00,11) and (01,10).
On parity e = ±1 the four tensors XX, XY, ZZ, ZI in the question act
as X, eY, eI, Z respectively. The real quaternion units correspond to
−iX, −iY, −iZ, so unit quaternions act as special unitary two-by-two
matrices. A block is represented by its central complex phase and its
unit quaternion factor, acting on the same two coordinates. The direct
sum of the two pairs of conjugators is special unitary in dimension four.

The construction uses scalar trigonometric functions, square roots and
one bracketed scalar equation per block. Its endpoints bracket the target
even when the sizes of the generators exceed a full turn. Any root works,
so ordinary interval bisection suffices. No logarithm of a matrix is needed.
-/

namespace OMA.S_mo_218279
open NormedSpace
noncomputable section
abbrev H := Quaternion ℝ

def axis (r t : ℝ) : H := ⟨0, r * Real.cos t, r * Real.sin t, 0⟩

def gen (e Jx Jy w : ℝ) : H := ⟨0, -Jx, -(e * Jy), -w⟩

def spin (p : H) : H :=
  (Real.cos ‖p‖ : ℝ) + (Real.sin ‖p‖ / ‖p‖) • p

def phase (s : ℝ) (p : H) : ℂ × H :=
  (Complex.exp (s * Complex.I), exp p)

def pole : H := ⟨0,1,0,0⟩
def perpendicular (p : H) : H := ⟨0,-p.imJ,p.imI,0⟩

def rawTurn (p q : H) : H := by
  classical
  exact if p.im + q.im ≠ 0 then p.im + q.im
  else if p.imI = 0 ∧ p.imJ = 0 then pole
  else perpendicular p

def turn (p q : H) : H := ‖rawTurn p q‖⁻¹ • rawTurn p q

def candidate (p q : H) (t : ℝ) : H :=
  axis ‖p‖ 0 + axis ‖q‖ t

def target (p q : H) : H := spin p * spin q

def traceAt (p q : H) (t : ℝ) : ℝ :=
  Real.cos (Real.sqrt (‖p‖ ^ 2 + ‖q‖ ^ 2 + 2 * ‖p‖ * ‖q‖ * Real.cos t))

def leftTurn (p q : H) (t : ℝ) : H :=
  turn (spin (candidate p q t)) (target p q) * turn p (axis ‖p‖ 0)

def rightTurn (p q : H) (t : ℝ) : H :=
  turn (spin (candidate p q t)) (target p q) * turn q (axis ‖q‖ t)

theorem main :
    ∀ (Jx Jy Jz w₁ w₂ : ℝ), Jx ≠ 0 → Jy ≠ 0 → Jz ≠ 0 →
      ∀ e : ℝ, (e = 1 ∨ e = -1) →
      let p := gen e Jx Jy w₁
      let q := gen e Jx Jy w₂
      (∃ t ∈ Set.Icc (0 : ℝ) Real.pi, traceAt p q t = (target p q).re) ∧
      ∀ t : ℝ, traceAt p q t = (target p q).re →
        let U := leftTurn p q t
        let V := rightTurn p q t
        ‖U‖ = 1 ∧ ‖V‖ = 1 ∧
        phase (e * Jz) p * phase (e * Jz) q =
          phase (2 * (e * Jz)) (U * p * U⁻¹ + V * q * V⁻¹) := by
  sorry

end
end OMA.S_mo_218279
