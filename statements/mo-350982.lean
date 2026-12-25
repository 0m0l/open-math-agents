/-
Derived manifolds and real virtual dimension versus complex virtual dimension

Source: https://mathoverflow.net/questions/350982
The question asks what it means for a derived manifold structure on a complex
analytic space to have real virtual dimension equal to the complex virtual
dimension of an original derived scheme over C, and specifically what it means
for such a derived manifold to have an odd real virtual dimension.

We formalize the exact virtual-dimension, realification, and real-slice
arithmetic for finite-dimensional tangent-obstruction complexes:
1. Realification of complex vector spaces (and virtual dimensions):
   For any finite-dimensional complex vector space V,
     Module.finrank R V = 2 * Module.finrank C V.
   Hence for ANY 2-term complex tangent-obstruction complex [T^0 -> T^1]
   over C with complex virtual dimension vdim_C = dim_C T^0 - dim_C T^1:
   - the underlying REAL virtual dimension is ALWAYS EVEN:
     vdim_R = dim_R T^0 - dim_R T^1 = 2 * vdim_C!
   - Therefore, NO underlying real derived structure of a derived C-scheme
     can ever have an odd real virtual dimension!
2. Half-dimensional real virtual dimension from a real structure / involution
   (e.g. (-1)-shifted symplectic / DT4 real virtual class / anti-holomorphic involution):
   If a complex vector space V of dimension n carries a conjugate-linear
   involution sigma : V -> V (sigma^2 = id, sigma(c • v) = conj(c) • sigma(v)),
   then V splits over R into its (+1)-eigenspace V^+ and (-1)-eigenspace V^-
   with V^- = i • V^+, so
     dim_R V^+ = dim_R V^- = (1/2) * dim_R V = dim_C V!
   Hence a real tangent-obstruction complex [T^{0,+} -> T^{1,+}] extracted by
   a real structure (or maximal positive subbundle of an SO(n, C) bundle) has
     vdim_R = dim_C T^0 - dim_C T^1 = vdim_C,
   which CAN be odd (for instance, dim_C T^0 = 1, dim_C T^1 = 0 gives vdim_R = 1,
   e.g. a smooth real 1-manifold inside C, or a real curve/5-fold!).
3. Exact DT4 / (-1)-shifted symplectic halving identity:
   For a self-dual 3-term complex [T^0 -> E -> (T^0)^*] with symmetric/quadratic
   middle bundle E (rank e) and dim_C T^0 = t:
   - the full complex virtual dimension is t - e + t = 2 * t - e;
   - the half-virtual dimension (real virtual class of Borisov-Joyce / Oh-Thomas!)
     is t - e / 2 (when e is even), which satisfies
       2 * (t - e / 2) = 2 * t - e,
     and is ODD whenever t - e / 2 is odd (e.g. t = 1, e = 0 => vdim_C = 2,
     real virtual dim = 1; or t = 2, e = 2 => vdim_C = 2, real virtual dim = 1!).
4. Complex-orientation parity check:
   For every d in Z, 2 * d is even and NEVER equal to 2 * k + 1.

Not formalized: Borisov-Joyce derived differential geometry construction of
virtual fundamental classes for (-1)-shifted symplectic derived schemes.

Conventions: vector spaces live in Type; virtual dimensions live in Z.
Credit: @yhay81
-/
import Mathlib

namespace OMA.S_mo_350982

/-- Complex virtual dimension of a 2-term complex [T0 -> T1]. -/
def vdim2 (d0 d1 : ℕ) : ℤ := (d0 : ℤ) - (d1 : ℤ)

/-- Complex-conjugate fixed-point subspace V^+ = {v in V | sigma v = v} over R. -/
def fixedSub {V : Type} [AddCommGroup V] [Module ℂ V]
    (σ : V →ₗ[ℝ] V) : Submodule ℝ V where
  carrier := {v | σ v = v}
  add_mem' := fun {a b} ha hb => by change σ (a + b) = a + b; rw [map_add, ha, hb]
  zero_mem' := map_zero σ
  smul_mem' := fun c {a} ha => by change σ (c • a) = c • a; rw [map_smul, ha]

theorem main : (∀ (V : Type) [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V], Module.finrank ℝ V = 2 * Module.finrank ℂ V) ∧ (∀ (T0 T1 : Type) [AddCommGroup T0] [Module ℂ T0] [FiniteDimensional ℂ T0] [AddCommGroup T1] [Module ℂ T1] [FiniteDimensional ℂ T1], ((Module.finrank ℝ T0 : ℤ) - (Module.finrank ℝ T1 : ℤ)) = 2 * vdim2 (Module.finrank ℂ T0) (Module.finrank ℂ T1) ∧ Even ((Module.finrank ℝ T0 : ℤ) - (Module.finrank ℝ T1 : ℤ))) ∧ (∀ (V : Type) [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V] (σ : V →ₗ[ℝ] V), (∀ v : V, σ (σ v) = v) → (∀ (c : ℂ) (v : V), σ (c • v) = (starRingEnd ℂ c) • σ v) → 2 * Module.finrank ℝ (fixedSub σ) = Module.finrank ℝ V ∧ Module.finrank ℝ (fixedSub σ) = Module.finrank ℂ V) ∧ (∀ (t e : ℕ), Even e → 2 * ((t : ℤ) - ((e / 2 : ℕ) : ℤ)) = 2 * (t : ℤ) - (e : ℤ) ∧ (t = 1 ∧ e = 0 → (t : ℤ) - ((e / 2 : ℕ) : ℤ) = 1 ∧ Odd ((t : ℤ) - ((e / 2 : ℕ) : ℤ)))) ∧ (∀ d k : ℤ, 2 * d ≠ 2 * k + 1) := by sorry

end OMA.S_mo_350982
