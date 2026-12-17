import Mathlib

/-!
# Singularity can destroy the closest vector for real structured channels
Source: https://mathoverflow.net/questions/89035 by Alexander Chervov, CC BY-SA 3.0.
License: https://creativecommons.org/licenses/by-sa/3.0/
Credit: @thomasharvey94

The unrestricted integer formulation presupposes attainment. These explicit
real Toeplitz and circulant matrices have positive squared residual for every
integer input, yet achieve residuals arbitrarily close to zero.
-/
namespace OMA.S_mo_89035
open Matrix Finset
noncomputable section
def t : ℝ := (Real.sqrt 5-1)/2
def toe : Matrix (Fin 2) (Fin 2) ℝ := !![t,t^2;1,t]
def pent : Fin 5 → ℝ := ![2,t,-1-t,-1-t,t]
def circ := Matrix.circulant pent
def target {n} (H : Matrix (Fin (n+1)) (Fin (n+1)) ℝ) (i) := H i 0/3
def imageInt {n} (H : Matrix (Fin n) (Fin n) ℝ) (I : Fin n → ℤ) :=
  H *ᵥ (fun i => (I i : ℝ))
def err {n} (H : Matrix (Fin n) (Fin n) ℝ) (v : Fin n → ℝ) (I : Fin n → ℤ) :=
  ∑ i, (v i-imageInt H I i)^2
def unattained {n} (H : Matrix (Fin n) (Fin n) ℝ) (v : Fin n → ℝ) :=
  (∀ I, 0<err H v I) ∧ ∀ ε : ℝ, 0<ε → ∃ I, err H v I<ε

theorem main : (∀ i j k l : Fin 2,
    (i.val:ℤ)-j.val=(k.val:ℤ)-l.val → toe i j=toe k l) ∧
    unattained toe (target toe) ∧ unattained circ (target circ) := by
  sorry
end
end OMA.S_mo_89035
