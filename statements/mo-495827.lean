import Mathlib

/-!
The standard Stein cover of F = {z₁ = 0} in CP², in Laurent coordinates.
On z₂ ≠ 0 put x = z₃/z₂, u = z₁/z₂. On z₃ ≠ 0 the coordinates
are y = 1/x, v = u/x. The normal transition is already linear in u.
We use normalized Čech cohomology of this two-open cover, weight by weight
as in the question. In weight n the sections are homogeneous functions of
fiber degree n, i.e. sections of Symⁿ(N*). The circle pulls u back to λu.

On the overlap a section is (∑ aᵢ xⁱ) uⁿ. We use convergent Laurent series
on ℂ* (at every nonzero x), not just Laurent polynomials. On each chart the
exponent of its base coordinate must be nonnegative. In the second chart
xⁱ uⁿ = y^(-n-i) vⁿ. Both restriction maps are thus inclusions in the
same Laurent space. The equalizer is the intersection and the image of
the Čech difference is the sum. There are no higher normalized cochains.
-/

namespace OMA.S_mo_495827
noncomputable section
namespace FixedLine
open PowerSeries

def overlap : Submodule ℂ (ℤ → ℂ) where
  carrier := {a | ∀ x : ℂ, x ≠ 0 → Summable (fun i : ℤ => a i * x ^ i)}
  zero_mem' := by intro x _; simp
  add_mem' := by
    intro a b ha hb x hx
    simpa only [Pi.add_apply, add_mul] using (ha x hx).add (hb x hx)
  smul_mem' := by
    intro c a ha x hx
    simpa only [Pi.smul_apply, smul_eq_mul, mul_assoc] using (ha x hx).mul_left c

def chartSections (exponent : ℤ → ℤ) : Submodule ℂ overlap where
  carrier := {a | ∀ i, exponent i < 0 → a.val i = 0}
  zero_mem' := by intro i _; rfl
  add_mem' := by
    intro a b ha hb i hi
    change a.val i + b.val i = 0
    rw [ha i hi, hb i hi, add_zero]
  smul_mem' := by
    intro c a ha i hi
    change c * a.val i = 0
    rw [ha i hi, mul_zero]

def U := chartSections id
abbrev secondExponent (n : ℕ) (i : ℤ) : ℤ := -(n : ℤ) - i
def V (n : ℕ) := chartSections (secondExponent n)
def matching (n : ℕ) := U ⊓ V n
def boundaries (n : ℕ) := U ⊔ V n
abbrev H0 (n : ℕ) := ↥(matching n)
abbrev H1 (n : ℕ) := ↥overlap ⧸ boundaries n

def pull (n : ℕ) (z : ℂ) (E : Type) [AddCommGroup E] [Module ℂ E] : E →ₗ[ℂ] E :=
  z ^ n • LinearMap.id

def character (E : ℕ → Type) [∀ n, AddCommGroup (E n)] [∀ n, Module ℂ (E n)] :
    PowerSeries ℂ :=
  PowerSeries.mk fun n => LinearMap.trace ℂ (E n) (pull n 1 (E n))

end FixedLine
open FixedLine PowerSeries

/-- Direct computation for a nontrivial normal bundle, and correction of
the proposed t coefficient. The last two comparisons clear (1-X)². -/
theorem main :
    (∀ a b c : ℂ, b ≠ 0 → c ≠ 0 →
      b / c = (c / b)⁻¹ ∧ a / c = (a / b) / (c / b)) ∧
    (∀ (n : ℕ) (i : ℤ) (x u z : ℂ), x ≠ 0 →
      x ^ i * u ^ n = (x⁻¹) ^ secondExponent n i * (u / x) ^ n ∧
      x ^ i * (z * u) ^ n = pull n z ℂ (x ^ i * u ^ n)) ∧
    (∀ (n : ℕ),
      Nonempty (H0 n ≃ₗ[ℂ] (Fin (if n = 0 then 1 else 0) → ℂ)) ∧
      Nonempty (H1 n ≃ₗ[ℂ] (Fin (n - 1) → ℂ)) ∧
      ∀ z : ℂ,
        LinearMap.trace ℂ (H0 n) (pull n z (H0 n)) = (if n = 0 then 1 else 0) ∧
        LinearMap.trace ℂ (H1 n) (pull n z (H1 n)) = z ^ n * ((n - 1 : ℕ) : ℂ)) ∧
    character H0 = 1 ∧
    character H1 * (1 - X)^2 = X^2 ∧
    character H1 * (1 - X)^2 ≠ X^2 + X * (1 - X) := by sorry

end
end OMA.S_mo_495827
