import Mathlib

/-!
# Computing a generating set of the kernel of a module

Source: https://mathoverflow.net/questions/74632
Credit: @marcusbuffett
-/

namespace OMA.S_mo_74632

open scoped BigOperators
open Submodule

/-- Coordinatewise reduction from integer vectors to vectors modulo k. -/
def reduceVector (k m : ℕ) : (Fin m → ℤ) →ₗ[ℤ] (Fin m → ZMod k) where
  toFun x i := x i
  map_add' x y := by ext i; simp
  map_smul' r x := by ext i; simp [zsmul_eq_mul]

/-- Lift the matrix of generators to the integers and take a basis of the lattice whose image is divisible by the modulus. Reducing this basis modulo the modulus generates the requested orthogonal submodule. -/
theorem main : ∀ (k m n : ℕ) (A : Matrix (Fin m) (Fin n) ℤ), 0 < k →
    let G : Fin m → Fin n → ZMod k := fun i j => A i j
    let M := span (ZMod k) (Set.range G)
    let L := LinearMap.ker ((reduceVector k m).comp A.mulVecLin)
    (∃ r : ℕ, Nonempty (Module.Basis (Fin r) ℤ L)) ∧
    ∀ (r : ℕ) (b : Module.Basis (Fin r) ℤ L) (u : Fin n → ZMod k),
      (∀ v ∈ M, ∑ j, v j * u j = 0) ↔
        u ∈ span (ZMod k) (Set.range fun i => reduceVector k n (b i).val) := by sorry

end OMA.S_mo_74632
