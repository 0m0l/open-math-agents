import Mathlib

namespace OMA.S_mo_405605

open CategoryTheory

universe u

variable (p : ℕ) (A : Type u) [AddCommGroup A]

def cover : Submodule ℤ (ℕ → A) where
  carrier := {x | ∀ n, p • x (n + 1) = x n}
  zero_mem' := fun _ => smul_zero p
  add_mem' := by
    intro x y hx hy n
    exact (smul_add p (x (n + 1)) (y (n + 1))).trans (congrArg₂ (· + ·) (hx n) (hy n))
  smul_mem' := by
    intro a x hx n
    exact (smul_comm p a (x (n + 1))).trans (congrArg (a • ·) (hx n))

-- On compatible sequences, x 0 = 0 means precisely that p ^ n kills x n for all n.
def tate : Submodule ℤ (cover p A) :=
  LinearMap.ker ((LinearMap.proj 0 : (ℕ → A) →ₗ[ℤ] A).comp (cover p A).subtype)

variable (G : CommRingCat.{u} ⥤ AddCommGrpCat.{u})

-- On rings where p is nilpotent, the affine points are the union of the
-- finite-level point groups. No uniform bound on the levels is assumed.
def affineLevels : Prop :=
  ∀ R : CommRingCat.{u}, IsNilpotent (p : R) →
    ∃ L : ℕ → AddSubgroup (G.obj R), Monotone L ∧
      (∀ n, ∀ x ∈ L n, p ^ n • x = 0) ∧ ∀ x, ∃ n, x ∈ L n

def reduction (R : CommRingCat.{u}) (n : ℕ) :=
  G.map (CommRingCat.ofHom (Ideal.Quotient.mk (Ideal.span {(p : R)} ^ n)))

theorem main : ∀ (p : ℕ) [Fact p.Prime] (G : CommRingCat.{u} ⥤ AddCommGrpCat.{u}),
    affineLevels p G →
    ∀ R : CommRingCat.{u},
      (IsAdicComplete (Ideal.span {(p : R)}) R →
        ∀ x : G.obj R, ∀ n : ℕ, ∀ᶠ m : ℕ in Filter.atTop,
          reduction p G R n (p ^ m • x) = 0) ∧
      (IsNilpotent (p : R) →
        IsLocalizedModule (Submonoid.powers (p : ℤ)) (tate p (G.obj R)).subtype) := by sorry

end OMA.S_mo_405605
