import Mathlib.Analysis.Normed.Module.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Defs
import Mathlib.NumberTheory.Padics.PadicIntegers
import Mathlib.Topology.ContinuousMap.Basic

/-!
# Generators of the Principal Unit Group in Local Fields of Characteristic 0

Source: https://mathoverflow.net/questions/36575

For a prime $p$ and a finite totally ramified extension $L/\mathbb{Q}_p$,
fix any uniformizer $\pi$ and write $e=v_L(p)=[L:\mathbb{Q}_p]$.
The norm extends the $p$-adic norm. Discreteness with uniformizer $\pi$
is expressed by saying every nonzero norm is an integral power of $\|\pi\|$.
The residue field is $\mathbb F_p$, expressed by the representatives
$0,\ldots,p-1$ for the elements of norm at most one.

An explicit generating set is $1+\pi^j$ for $1\le j\le m$, where
$m=e+\lfloor e/(p-1)\rfloor$. Since $v_L(\pi)=1$, the set of
$v_L(g-1)$ for these generators is exactly $\{1,\ldots,m\}$.
The continuous maps extending natural powers express the canonical
$\mathbb Z_p$-exponentiation. Every principal unit is a finite product
of the specified generators raised to such exponents.
-/

namespace OMA.S_mo_36575

open scoped BigOperators

/-- Explicit generators and their maximum normalized valuation. -/
theorem main : ∀ (p : ℕ) [Fact p.Prime] (L : Type*) [NormedField L]
    [NormedAlgebra ℚ_[p] L] [FiniteDimensional ℚ_[p] L]
    (π : L) (hπpos : 0 < ‖π‖) (hπlt : ‖π‖ < 1)
    (hdiscrete : ∀ x : L, x ≠ 0 → ∃ k : ℤ, ‖x‖ = ‖π‖ ^ k)
    (hresidue : ∀ x : L, ‖x‖ ≤ 1 → ∃ c : ℕ, c < p ∧ ‖x - (c : L)‖ < 1)
    (hRamified : ‖(p : L)‖ = ‖π‖ ^ Module.finrank ℚ_[p] L),
    let e := Module.finrank ℚ_[p] L
    let m := e + e / (p - 1)
    let g : Fin m → L := fun i ↦ 1 + π ^ (i.val + 1)
    (∀ i, ‖g i - 1‖ < 1) ∧
    (∀ n : ℕ, (∃ i, ‖g i - 1‖ = ‖π‖ ^ n) ↔ 1 ≤ n ∧ n ≤ m) ∧
    ∃ power : Fin m → C(ℤ_[p], L),
      (∀ i (n : ℕ), power i (n : ℤ_[p]) = g i ^ n) ∧
      ∀ u : L, ‖u - 1‖ < 1 → ∃ a : Fin m → ℤ_[p], (∏ i, power i (a i)) = u := by
  sorry

end OMA.S_mo_36575
