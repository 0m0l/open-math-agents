import Mathlib.GroupTheory.Nilpotent
import Mathlib.Tactic.Group
import Mathlib.GroupTheory.FreeGroup.Basic

/-!
# Conjugation in the free pro-p group

Source: https://mathoverflow.net/questions/209304/pro-p-topology-on-a-free-group

For each prime, construct two compatible systems of residues in all finite
p-group quotients of the free group on two generators. The accompanying
sequence starts at the identity pair and improves by one ordinary lower
central layer at each stage. Its residues stabilize to the desired solution.

The convention for conjugation is u * b * u⁻¹, so the inverses of the
constructed elements are the conjugators in the post's convention.
-/

open scoped commutatorElement

namespace OMA.S_mo_209304

def target {G : Type*} [Group G] (x y : G) : G := x * y ^ 2
def firstWord {G : Type*} [Group G] (x y : G) : G := x ^ (-2 : ℤ) * y ^ (-3 : ℤ)
def secondWord {G : Type*} [Group G] (x y : G) : G := x ^ (-2 : ℤ) * (x * y) ^ 5

abbrev lower {G : Type*} [Group G] (n : ℕ) : Subgroup G :=
  (⊤ : Subgroup G).lowerCentralSeries n

def conjugateProduct {G : Type*} [Group G] (b₁ b₂ u v : G) : G :=
  (u * b₁ * u⁻¹) * (v * b₂ * v⁻¹)

abbrev F := FreeGroup Bool
def x : F := FreeGroup.of false
def y : F := FreeGroup.of true

structure FinitePQuotient (p : ℕ) where
  kernel : Subgroup F
  normal : kernel.Normal
  finite : Finite (F ⧸ kernel)
  pGroup : IsPGroup p (F ⧸ kernel)

instance {p : ℕ} (I : FinitePQuotient p) : I.kernel.Normal := I.normal

def FinitePQuotient.project {p : ℕ} (I : FinitePQuotient p) : F →* F ⧸ I.kernel :=
  QuotientGroup.mk' I.kernel

def FinitePQuotient.transition {p : ℕ} (I J : FinitePQuotient p)
    (h : I.kernel ≤ J.kernel) : (F ⧸ I.kernel) →* F ⧸ J.kernel :=
  QuotientGroup.map I.kernel J.kernel (MonoidHom.id F) (by simpa)

def ProPElement (p : ℕ) := {u : (I : FinitePQuotient p) → F ⧸ I.kernel //
  ∀ (I J : FinitePQuotient p) (h : I.kernel ≤ J.kernel), I.transition J h (u I) = u J}

theorem main :
    ∀ p : ℕ, p.Prime →
    ∃ (S : ℕ → F × F) (u v : ProPElement p),
      S 0 = (1, 1) ∧
      (∀ n, target x y *
          (conjugateProduct (firstWord x y) (secondWord x y) (S n).1 (S n).2)⁻¹ ∈
        lower (n + 1)) ∧
      (∀ n, (S (n + 1)).1 * (S n).1⁻¹ ∈ lower n ∧
        (S (n + 1)).2 * (S n).2⁻¹ ∈ lower n) ∧
      ∀ I : FinitePQuotient p,
        I.project (target x y) =
          conjugateProduct (I.project (firstWord x y)) (I.project (secondWord x y))
            (u.val I) (v.val I) ∧
        ∃ N : ℕ, ∀ m ≥ N, I.project (S m).1 = u.val I ∧ I.project (S m).2 = v.val I := by
  sorry

end OMA.S_mo_209304
