import Mathlib

/-!
# De Rham-style cohomology for spinor fields

Source: https://mathoverflow.net/questions/209604
Cross-post with the construction: https://physics.stackexchange.com/questions/190222

The question asks whether the flat operator Γ · ∂ on spinor fields can play the role of
the exterior derivative in cohomology. The author specifies a Minkowski Clifford action
in the comments. Here the spinors are smooth sections of the trivial complex spinor
bundle on Minkowski space, with constant gamma matrices in orthonormal coordinates.
We use the stated normalization ΓᵢΓⱼ + ΓⱼΓᵢ = gⁱʲ I and time sign +1.

The claim is that Γ · ∂ is a complex-linear endomorphism D of these fields whose square
is nonzero, so D cannot be the differential on all fields. But on ker(D²) the same
operator restricts to a differential δ, with im(δ) ⊆ ker(δ). Its cohomology is the
complex vector space ker(δ) / im(δ). This is the construction on the zero modes of D²
from the cross-post, and does not require a replacement operator.
-/

namespace OMA.S_mo_209604

open scoped BigOperators ContDiff

abbrev Spacetime (n : ℕ) := Fin (n + 1) → ℝ
abbrev Spinor (r : ℕ) := Fin (r + 1) → ℂ

def smoothFields (n r : ℕ) : Submodule ℂ (Spacetime n → Spinor r) where
  carrier := {f | ContDiff ℝ ∞ f}
  zero_mem' := by
    change ContDiff ℝ ∞ (fun _ : Spacetime n => (0 : Spinor r))
    exact contDiff_const
  add_mem' := by
    intro f g hf hg
    change ContDiff ℝ ∞ f at hf
    change ContDiff ℝ ∞ g at hg
    change ContDiff ℝ ∞ (fun x => f x + g x)
    exact hf.add hg
  smul_mem' := by
    intro c f hf
    change ContDiff ℝ ∞ f at hf
    change ContDiff ℝ ∞ (fun x => c • f x)
    exact (contDiff_const (c := c)).smul hf

def metric {n : ℕ} (i j : Fin (n + 1)) : ℂ :=
  if i = j then if i = 0 then 1 else -1 else 0

def axis {n : ℕ} (i : Fin (n + 1)) : Spacetime n :=
  fun j => if j = i then 1 else 0

def CliffordRelations {n r : ℕ} (gamma : Fin (n + 1) → Spinor r →L[ℂ] Spinor r) :
    Prop :=
  ∀ i j v, gamma i (gamma j v) + gamma j (gamma i v) = metric i j • v

noncomputable def diracValue {n r : ℕ} (gamma : Fin (n + 1) → Spinor r →L[ℂ] Spinor r)
    (f : Spacetime n → Spinor r) (x : Spacetime n) : Spinor r :=
  ∑ i, gamma i (fderiv ℝ f x (axis i))

theorem main :
    ∀ (n r : ℕ) (gamma : Fin (n + 1) → Spinor r →L[ℂ] Spinor r),
    CliffordRelations gamma →
    ∃ D : (smoothFields n r) →ₗ[ℂ] (smoothFields n r),
      (∀ f x, (D f).val x = diracValue gamma f.val x) ∧
      (∃ f, D (D f) ≠ 0) ∧
      ∃ δ : LinearMap.ker (D.comp D) →ₗ[ℂ] LinearMap.ker (D.comp D),
        (∀ f, (δ f).val = D f.val) ∧ LinearMap.range δ ≤ LinearMap.ker δ := by sorry

end OMA.S_mo_209604
