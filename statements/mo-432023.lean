import Mathlib

/-!
# Slope bounds in the Schur support of products and plethysms

Source: https://mathoverflow.net/questions/432023
Credit: @romechenko

Symmetric functions are given by finitely supported integral Schur
expansions and computed over the rationals in power-sum coordinates.
Expansion is tested in all sufficiently large sets of variables.
The zero symmetric function has support slope zero.
A power-sum index starts at one, while its polynomial variable starts
at zero. Plethysm sends the kth power sum to the kth Adams operation
on the inner function.
-/

open Filter

namespace OMA.S_mo_432023

abbrev Partition := (d : ℕ) × Nat.Partition d

abbrev PowerSums := MvPolynomial ℕ ℚ
abbrev SchurCoeffs := Partition →₀ ℤ

noncomputable def hpoly (n : ℕ) (d : ℤ) : MvPolynomial (Fin n) ℚ :=
  if d < 0 then 0 else
    ∑ a ∈ Finset.univ.filter (fun a : Fin n → Fin (d.toNat + 1) =>
        (∑ i, (a i).val) = d.toNat),
      ∏ i : Fin n, MvPolynomial.X i ^ (a i).val

noncomputable def schur (n : ℕ) (shape : Partition) : MvPolynomial (Fin n) ℚ :=
  let parts := shape.2.parts.sort (fun a b => b ≤ a)
  Matrix.det (Matrix.of fun i j : Fin parts.length =>
    hpoly n ((parts.get i : ℤ) - (i.val : ℤ) + (j.val : ℤ)))

noncomputable def inVariables (n : ℕ) (f : PowerSums) : MvPolynomial (Fin n) ℚ :=
  MvPolynomial.aeval (fun k : ℕ => ∑ i : Fin n, MvPolynomial.X i ^ (k + 1)) f

noncomputable def plethysm (f g : PowerSums) : PowerSums :=
  MvPolynomial.aeval (fun k : ℕ =>
    MvPolynomial.rename (fun j : ℕ => (k + 1) * (j + 1) - 1) g) f

def Expands (f : PowerSums) (c : SchurCoeffs) : Prop :=
  ∀ᶠ n in atTop, inVariables n f = c.sum (fun shape a => (a : MvPolynomial (Fin n) ℚ) * schur n shape)

noncomputable def slope (shape : Partition) : ℝ :=
  (shape.2.parts.card : ℝ) / (shape.1 : ℝ)

noncomputable def supportSlope (c : SchurCoeffs) : ℝ :=
  sSup (insert 0 (slope '' (c.support : Set Partition)))

theorem main :
    ∀ a b : SchurCoeffs, ∃ f g : PowerSums, Expands f a ∧ Expands g b ∧
      ∃ product composed : SchurCoeffs,
        Expands (f * g) product ∧ Expands (plethysm f g) composed ∧
        supportSlope product ≤ max (supportSlope a) (supportSlope b) ∧
        supportSlope composed ≤ supportSlope b := by
  sorry

end OMA.S_mo_432023
