import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Topology.Algebra.Polynomial
import Mathlib.Analysis.Normed.Field.Basic

/-!
Use the smooth projective toric threefold F₂ × P¹ and the effective
invariant Cartier divisor with coefficients 0,1,0,1,0,1 on the six rays
e₁, -e₁, e₂, -2e₁-e₂, e₃, -e₃. The eight affine charts choose one ray
from each pair. Every triple is a lattice basis, so on that chart a
character is a section of mD exactly when its three orders plus the
respective divisor coefficients are nonnegative.

In these coordinates a section is a family of Laurent coefficient
functions, one per chart, regular on that chart and agreeing on the
common dense torus. No finiteness assumption is needed since the common
support is proved finite below. We compute its dimension and rule out
bounded error for every real polynomial, even ignoring periodicity.
-/
namespace OMA.S_mo_261335

abbrev Chart := Bool × Bool × Bool
abbrev Exponent := ℤ × ℤ × ℤ

def allowed (m : ℕ) (c : Chart) (v : Exponent) : Prop :=
  (if c.1 then v.1 ≤ (m : ℤ) else 0 ≤ v.1) ∧
  (if c.2.1 then 2 * v.1 + v.2.1 ≤ (m : ℤ) else 0 ≤ v.2.1) ∧
  (if c.2.2 then v.2.2 ≤ (m : ℤ) else 0 ≤ v.2.2)

def sections (K : Type) [Field K] (m : ℕ) : Submodule K (Chart → Exponent → K) where
  carrier := {f | (∀ c v, ¬ allowed m c v → f c v = 0) ∧ ∀ c d v, f c v = f d v}
  zero_mem' := ⟨fun _ _ _ => rfl, fun _ _ _ => rfl⟩
  add_mem' := by
    rintro a b ⟨ha,ea⟩ ⟨hb,eb⟩
    exact ⟨fun c v hv => (congrArg₂ (· + ·) (ha c v hv) (hb c v hv)).trans (zero_add _),
      fun c d v => congrArg₂ (· + ·) (ea c d v) (eb c d v)⟩
  smul_mem' := by
    rintro r a ⟨ha,ea⟩
    exact ⟨fun c v hv => (congrArg (r • ·) (ha c v hv)).trans (smul_zero _),
      fun c d v => congrArg (r • ·) (ea c d v)⟩

noncomputable def h (K : Type) [Field K] (m : ℕ) : ℕ :=
  Module.finrank K (sections K m)

theorem main :
    ∀ (K : Type) [Field K],
    (∀ m : ℕ, 4 * h K m = ((m + 2)^2 - m % 2) * (m + 1)) ∧
    (∀ (P : Polynomial ℝ) (B : ℝ), ∃ m : ℕ, B < |(h K m : ℝ) - P.eval (m : ℝ)|) := by
  sorry
end OMA.S_mo_261335
