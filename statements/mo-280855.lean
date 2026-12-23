import Mathlib.Combinatorics.Young.YoungDiagram
import Mathlib.Data.Complex.Basic
import Mathlib.LinearAlgebra.LinearIndependent.Lemmas
import Mathlib.LinearAlgebra.Pi
import Mathlib.GroupTheory.Perm.Sign

/-!
# A basis for trace-free Schur tensors

Source: https://mathoverflow.net/questions/280855 (Mischa)
Credit: @samuelkahessay

Use tensor coordinates indexed by fillings of the Young diagram. Each
column of the Young symmetrizer first alternates columns and then
symmetrizes rows. Their span is the Schur module in this convention.

In an orthonormal basis for the symmetric bilinear form Q, contraction
sums the entries with two specified slots set to the same index. Index
each scalar equation by a pair of distinct cells and a filling of the
other slots. Keeping the two overwritten slots in the index just repeats
equations. This also handles diagrams with fewer than two cells.

Eliminate along each contraction equation, discarding the pivot. Then
eliminate along tensor coordinates, retaining each pivot for the basis.
The algorithm uses finite searches and field operations on rational
entries embedded in ℂ. No independence test or basis oracle is needed.
-/

namespace OMA.S_mo_280855

open Submodule
open scoped Classical
noncomputable section

abbrev Box (μ : YoungDiagram) := ↥μ.cells
abbrev Word (μ : YoungDiagram) (n : ℕ) := Box μ → Fin n
abbrev Tensor (μ : YoungDiagram) (n : ℕ) := Word μ n → ℂ
abbrev Constraint (μ : YoungDiagram) (n : ℕ) :=
  {p : Box μ × Box μ // p.1 ≠ p.2} × Word μ n

def young (μ : YoungDiagram) (n : ℕ) (v w : Word μ n) : ℂ :=
  ∑ ρ : Equiv.Perm (Box μ) with ∀ c, (ρ c).val.1 = c.val.1,
    ∑ σ : Equiv.Perm (Box μ) with ∀ c, (σ c).val.2 = c.val.2,
      if w = v ∘ σ ∘ ρ then ((Equiv.Perm.sign σ : ℤ) : ℂ) else 0

def traceEq (μ : YoungDiagram) (n : ℕ) (c : Constraint μ n) : Tensor μ n →ₗ[ℂ] ℂ :=
  ∑ k : Fin n, LinearMap.proj
    (Function.update (Function.update c.2 c.1.val.1 k) c.1.val.2 k)

variable {I : Type} [Fintype I]

def pivot (f : (I → ℂ) →ₗ[ℂ] ℂ) (v : I → I → ℂ) : Option I :=
  Finset.univ.toList.find? fun j => decide (f (v j) ≠ 0)

def clearAt (f : (I → ℂ) →ₗ[ℂ] ℂ) (p : I → ℂ) : (I → ℂ) →ₗ[ℂ] (I → ℂ) :=
  LinearMap.id - f.smulRight ((f p)⁻¹ • p)

def cut (v : I → I → ℂ) (f : (I → ℂ) →ₗ[ℂ] ℂ) : I → I → ℂ :=
  match pivot f v with
  | none => v
  | some j => clearAt f (v j) ∘ v

def collect : List I → (I → I → ℂ) → Finset (I → ℂ)
  | [], _ => ∅
  | i :: l, v =>
    let f : (I → ℂ) →ₗ[ℂ] ℂ := LinearMap.proj i
    match pivot f v with
    | none => collect l v
    | some j => insert (v j) (collect l (clearAt f (v j) ∘ v))

def output (μ : YoungDiagram) (n : ℕ) : Finset (Tensor μ n) :=
  let equations := (Finset.univ : Finset (Constraint μ n)).toList.map (traceEq μ n)
  collect Finset.univ.toList (equations.foldl cut (young μ n))

theorem main :
    ∀ (n : ℕ) (μ : YoungDiagram), (∀ c ∈ μ.cells, c.1 < n / 2) →
    LinearIndepOn ℂ id (output μ n : Set (Tensor μ n)) ∧
      span ℂ (output μ n : Set (Tensor μ n)) =
        span ℂ (Set.range (young μ n)) ⊓ ⨅ c, LinearMap.ker (traceEq μ n c) := by
  sorry

end

end OMA.S_mo_280855
