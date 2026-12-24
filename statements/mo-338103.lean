import Mathlib.Data.Complex.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.LinearAlgebra.Dimension.Free

namespace OMA.S_mo_338103

open Module

/-!
# MO 338103, Question 2. A strict example at d = 3

Over ℂ take four vertices 0 → 1 → 2 → 3 with TWO arrows A,B at
each step. Impose AA = BB = 0 and AB = BA at both possible starts.
All paths of length three vanish. We use representations with maps in
the direction of the arrows. The algebra is not monomial.

For i = 0,1,2 let Mᵢ(t) be ℂ at i and i+1, with arrows 1,t, zero
elsewhere. We prove Ω Mᵢ(t) = Mᵢ₊₁(−t) for i = 0,1. Indeed the path
projective Pᵢ has basis the empty path, A and B, and AB in successive
degrees (the relations in degree two identify AB with BA and kill
the other two paths). Thus its nonzero arrows are the inclusions
a,b followed by the projections A,B below. We verify the relations
and the universal property of this projective: a map into any
representation is uniquely determined by the image of the generator.

The cover Pᵢ → Mᵢ(t) is identity at i, the row (1,t) at i+1 and
zero at i+2. We compute the entire kernel including both arrow maps.
The kernel lies in positive path degrees, giving minimality. The
endomorphism calculation shows the thin modules have scalar
endomorphisms and distinct parameters give no nonzero maps. Thus
Ω² M₀(t) = M₂(t) and Ω M₀(t) = M₁(−t) each supply infinitely many
pairwise nonisomorphic indecomposables.

For the upper bound we retain only the vertex equations of minimal
covers. In a bound quiver the radical of a projective is generated
by nonempty paths, so at a vertex it is the sum of the images of
the incoming arrows. The projective cover criterion is that its
kernel be contained in this radical. No decomposition or finiteness
of syzygies is assumed. We even allow arbitrary additive maps with
these kernel conditions. Three steps force support at vertex 3,
where a basis gives a direct sum of copies of the single sink simple.
-/

noncomputable section

def a : ℂ × ℂ := (1,0)
def b : ℂ × ℂ := (0,1)
def A : ℂ × ℂ →ₗ[ℂ] ℂ := LinearMap.snd ℂ ℂ ℂ
def B : ℂ × ℂ →ₗ[ℂ] ℂ := LinearMap.fst ℂ ℂ ℂ
def row (t : ℂ) : ℂ × ℂ →ₗ[ℂ] ℂ := B + t • A
def col (t : ℂ) : ℂ →ₗ[ℂ] ℂ × ℂ :=
  ((-t) • (LinearMap.id : ℂ →ₗ[ℂ] ℂ)).prod LinearMap.id

/-- The universal arrow equations from Pᵢ to a representation whose
first two arrows take the chosen generator to u,v. -/
def PathProjective : Prop :=
  A a = 0 ∧ B b = 0 ∧ A b = B a ∧ A b = 1 ∧
  ∀ (V W : Type) [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
    (f g : V →ₗ[ℂ] W) (u v : V),
    f u = 0 → g v = 0 → f v = g u →
    ∃! h : (ℂ × ℂ →ₗ[ℂ] V) × (ℂ →ₗ[ℂ] W),
      h.1 a = u ∧ h.1 b = v ∧
      (∀ x, f (h.1 x) = h.2 (A x)) ∧ ∀ x, g (h.1 x) = h.2 (B x)

/-- All nontrivial coordinates in 0 → Mᵢ₊₁(−t) → Pᵢ → Mᵢ(t) → 0. -/
def Cover (t : ℂ) : Prop :=
  row t a = 1 ∧ row t b = t ∧ Function.Surjective (row t) ∧
  Function.Injective (col t) ∧
  (∀ x, row t x = 0 ↔ ∃ z, col t z = x) ∧
  (∀ z, A (col t z) = z ∧ B (col t z) = -t * z)

/-- Morphisms between the two consecutive one-dimensional spaces. -/
def ThinHom (s t : ℂ) (h j : ℂ →ₗ[ℂ] ℂ) : Prop :=
  (∀ x, j x = h x) ∧ ∀ x, j (s * x) = t * h x

structure Step (X Y : ℕ → Type) [∀ i, AddCommGroup (X i)] [∀ i, AddCommGroup (Y i)] where
  P : ℕ → Type
  [addP : ∀ i, AddCommGroup (P i)]
  left : ∀ i, P i →+ P (i+1)
  right : ∀ i, P i →+ P (i+1)
  out : ∀ i, P i →+ X i
  inc : ∀ i, Y i →+ P i
  inj : ∀ i, Function.Injective (inc i)
  zero : ∀ i y, out i (inc i y) = 0
  first : ∀ p, out 0 p = 0 → p = 0
  radical : ∀ i p, out (i+1) p = 0 → ∃ u v, p = left i u + right i v

def Starts (X : ℕ → Type) (n : ℕ) : Prop := ∀ i, i < n → Subsingleton (X i)

theorem main :
    PathProjective ∧
    (∀ t : ℂ, Cover t ∧ Cover (-t) ∧ -(-t) = t) ∧
    (∀ (s t : ℂ) (h j : ℂ →ₗ[ℂ] ℂ), ThinHom s t h j →
      (h = 0 ∧ j = 0) ∨
      (s = t ∧ ∃ c : ℂ, c ≠ 0 ∧ ∀ x, h x = x*c ∧ j x = x*c)) ∧
    (∀ (X Y Z W : ℕ → Type) [∀ i, AddCommGroup (X i)] [∀ i, AddCommGroup (Y i)]
      [∀ i, AddCommGroup (Z i)] [∀ i, AddCommGroup (W i)]
      [Module ℂ (W 3)] [FiniteDimensional ℂ (W 3)],
      Step X Y → Step Y Z → Step Z W →
      Starts W 3 ∧ Nonempty (W 3 ≃ₗ[ℂ] (Fin (finrank ℂ (W 3)) → ℂ))) := by
  sorry

end
end OMA.S_mo_338103
