import Mathlib

/-!
# What is the chain cut out by a sublevel set?

Source: https://mathoverflow.net/questions/470913
Credit: @samuelkahessay

Duistermaat and van der Kallen, Constant terms in powers of a Laurent
polynomial, p. 228 (Lemma 8), specify a further compatible subdivision.
Use the existence of that triangulation as external input. X is the
inverse image of the original interval, and f is the real parameter.
Index the oriented simplices of the subdivided triangulation in the
three relevant degrees by A,B,C, with one orientation chosen per
simplex. Chains are finite integer coefficient vectors. D and d are
their incidence maps. Only the face property of D and dD = 0 are needed.

The notation for intersection does not tell us how to cut arbitrary
singular simplices into chains. In this triangulation the relative
interior of a simplex meeting the new fiber lies in it. Connectedness
therefore permits a coefficient restriction. Keep the multiplicities,
including signs. Lower-dimensional traces on discarded simplices are
not new top-dimensional simplices.

Write c = Δ, z = Γ₀, w = Γ at the upper endpoint. For any allocation
l of the lower part, the trace y = D l + z is a cycle supported on
the exact level. Its signs follow from the two displayed boundary
identities. More generally two cuts are homologous in their intervening
closed strip. Taking the same level twice proves independence in the
fiber of how one distributes simplices lying in it. The endpoint zero
needs no product decomposition through a singular fiber.
-/

namespace OMA.S_mo_470913

open Set Topology
noncomputable section
universe u v
variable {X : Type u} [TopologicalSpace X] {A B : Type v}

/-- The carrier U a of an oriented cell is its relative interior.
Only cells with nonzero net coefficient matter. -/
def Inside (U : A → Set X) (c : A →₀ ℤ) (s : Set X) : Prop :=
  ∀ a, c a ≠ 0 → U a ⊆ s

/-- Incidence condition on a single generator, independent of orientation
conventions. Every incident face lies in the closure of its simplex. -/
def Faces (U : A → Set X) (V : B → Set X) (D : (A →₀ ℤ) →+ (B →₀ ℤ)) : Prop :=
  ∀ a b, D (Finsupp.single a 1) b ≠ 0 → V b ⊆ closure (U a)

/-- If the cut is a subcomplex, any open simplex meeting it lies in it. -/
def Adapted (U : A → Set X) (f : X → ℝ) (t : ℝ) : Prop :=
  ∀ a, IsPreconnected (U a) ∧
    ((∃ x ∈ U a, f x = t) → ∀ y ∈ U a, f y = t)

open Classical in
/-- Retain coefficients and orientations on the lower side. Assign
any whole simplex on the level itself to this side as well. -/
def lowerCut (U : A → Set X) (f : X → ℝ) (t : ℝ) (c : A →₀ ℤ) : A →₀ ℤ :=
  c.filter fun a => U a ⊆ {x | f x ≤ t}

def Splits (U : A → Set X) (f : X → ℝ) (t : ℝ) (c l : A →₀ ℤ) : Prop :=
  Inside U l {x | f x ≤ t} ∧ Inside U (c - l) {x | t ≤ f x}

theorem main :
    ∀ (X : Type u) [TopologicalSpace X] (A B C : Type v)
      (U : A → Set X) (V : B → Set X)
      (D : (A →₀ ℤ) →+ (B →₀ ℤ)) (d : (B →₀ ℤ) →+ (C →₀ ℤ))
      (f : X → ℝ) (T t : ℝ) (c : A →₀ ℤ) (z w : B →₀ ℤ),
    Continuous f → 0 ≤ t → t ≤ T → Adapted U f t → Faces U V D →
    (∀ a, d (D a) = 0) → D c = w - z → d z = 0 →
    Inside V z {x | f x = 0} → Inside V w {x | f x = T} →
    Splits U f t c (lowerCut U f t c) ∧
    (∀ l, Splits U f t c l →
      let y := D l + z
      Inside V y {x | f x = t} ∧ d y = 0 ∧ D l = y - z ∧ D (c - l) = w - y) ∧
    (∀ (s : ℝ) (l r : A →₀ ℤ), s ≤ t → Splits U f s c l → Splits U f t c r →
      Inside U (r - l) {x | s ≤ f x ∧ f x ≤ t} ∧
      D (r - l) = (D r + z) - (D l + z)) := by
  sorry

end
end OMA.S_mo_470913

