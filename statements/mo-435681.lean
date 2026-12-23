import Mathlib

/-!
# Explicit cochain for Shapiro's lemma with trivial coefficients

Source: https://mathoverflow.net/questions/435681
Credit: @marcusbuffett

A normalized transversal r of the left cosets gives the value
c(r(gx)⁻¹ g r(x)) on the arrow from x to gx. In the convention for
inhomogeneous cochains valued in functions on cosets, this is the value
at gx of the cochain at g. The formula is a cocycle, recovers c at the
identity coset, and agrees up to coboundary with every cocycle having
that restriction. This applies also to subgroups of infinite index.
-/

namespace OMA.S_mo_435681

def IsCocycle {G : Type*} [Group G] {H : Subgroup G} (f : G → G ⧸ H → ℤ) : Prop :=
  ∀ g h x, f (g * h) x = f g (h • x) + f h x

def factor {G : Type*} [Group G] {H : Subgroup G} (r : G ⧸ H → G)
    (hr : ∀ x, (r x : G ⧸ H) = x) (g : G) (x : G ⧸ H) : H :=
  ⟨(r (g • x))⁻¹ * (g * r x), QuotientGroup.eq.mp (by
    rw [hr, ← smul_eq_mul, ← MulAction.Quotient.smul_mk, hr])⟩

theorem main : ∀ {G : Type*} [Group G] (H : Subgroup G)
    (r : G ⧸ H → G) (hr : ∀ x, (r x : G ⧸ H) = x),
    r ((1 : G) : G ⧸ H) = 1 → ∀ (c : H →* Multiplicative ℤ),
    let f := fun g x ↦ Multiplicative.toAdd (c (factor r hr g x))
    IsCocycle f ∧
    (∀ h : H, f h ((1 : G) : G ⧸ H) = Multiplicative.toAdd (c h)) ∧
    (∀ F : G → G ⧸ H → ℤ, IsCocycle F →
      (∀ h : H, F h ((1 : G) : G ⧸ H) = Multiplicative.toAdd (c h)) →
      ∃ b : G ⧸ H → ℤ, ∀ g x, F g x = f g x + b (g • x) - b x) := by
  sorry

end OMA.S_mo_435681
