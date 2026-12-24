import Mathlib

/-!
# A Kähler surface with the topology of a twisted plane bundle

Source: https://mathoverflow.net/questions/397661
Credit: @pankajarm

The question. Let the group of order two act on the product of the two-sphere
with the real plane by the antipodal map on the sphere and a reflection on the
plane, and call the quotient the twisted bundle over the real projective plane.
Likewise let it act on the product of the two-torus with the real plane by the
deck involution of the double cover of the Klein bottle by the torus and a
reflection on the plane, and call the quotient the twisted bundle over the Klein
bottle. Is there a Kähler surface homeomorphic to one of these two spaces?

Answer formalized here: yes. Some Kähler surface is homeomorphic to one of the
two twisted bundles (in fact to the one over the Klein bottle).

Reading choices.
* Coordinates for the Klein bottle case. A point of the real four-space is a
  pair (b, f), the base point b = (x, y) and the fiber point f = (s, t). The
  torus is the plane modulo the lattice spanned by (1, 0) and (0, 2), its deck
  involution is (x, y) to (-x, y + 1), whose quotient is the Klein bottle, and
  the fiber reflection is (s, t) to (-s, t). The lattice translations and the
  involution together generate the maps
  (x, y, s, t) to ((-1)^n x + m, y + n, (-1)^n s, t) for integers m, n, and the
  twisted bundle is the four-space modulo these maps, in one step. This agrees
  with dividing first by the lattice and then by the involution, since a
  composite of quotient maps is a quotient map.
* The sphere case uses the unit sphere of Euclidean three-space and the
  reflection (s, t) to (-s, t) of the fiber.
* A Kähler surface is a Hausdorff, second countable, connected space with an
  atlas of charts onto open subsets of the complex plane squared, one chart
  around each point, with complex differentiable transition maps, together with
  a Kähler form written in every chart: a smooth field of real bilinear forms
  that are skew, invariant under multiplication by i, positive in the sense that
  the form evaluated on (u, i u) is positive for every nonzero u, closed (the
  coordinate formula for the exterior derivative vanishes), and compatible with
  the transition maps (the form in one chart pulls back to the form in the
  other).
-/

namespace OMA.S_mo_397661

open Set
open scoped ContDiff

/-! ## The twisted bundle over the real projective plane -/

/-- The unit sphere of Euclidean three-space. -/
abbrev UnitSphere := Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1

/-- Antipodal map on the sphere and reflection of the fiber plane. -/
def antipodeReflect (p : UnitSphere × (ℝ × ℝ)) : UnitSphere × (ℝ × ℝ) :=
  (⟨-(p.1 : EuclideanSpace ℝ (Fin 3)), by simp⟩, (-p.2.1, p.2.2))

/-- Two points are identified when they agree or differ by the involution. -/
def projRel : Setoid (UnitSphere × (ℝ × ℝ)) where
  r p q := q = p ∨ q = antipodeReflect p
  iseqv := by
    have antipodeReflect_invol (p : UnitSphere × (ℝ × ℝ)) :
        antipodeReflect (antipodeReflect p) = p := by
      obtain ⟨⟨x, hx⟩, s, t⟩ := p
      simp [antipodeReflect]
    refine ⟨fun p => Or.inl rfl, ?_, ?_⟩
    · rintro p q (rfl | rfl)
      · exact Or.inl rfl
      · exact Or.inr (antipodeReflect_invol p).symm
    · rintro p q r (rfl | rfl) (rfl | rfl)
      · exact Or.inl rfl
      · exact Or.inr rfl
      · exact Or.inr rfl
      · exact Or.inl (antipodeReflect_invol p)

/-- The twisted plane bundle over the real projective plane. -/
abbrev TwistedOverRP2 := Quotient projRel

/-! ## The twisted bundle over the Klein bottle -/

/-- Real four-space as base coordinates times fiber coordinates. -/
abbrev BaseFiber := (ℝ × ℝ) × (ℝ × ℝ)

/-- The sign (-1)^n of an integer n, as an integer. -/
def parity (n : ℤ) : ℤ := if Even n then 1 else -1

/-- The deck group element indexed by (m, n):
(x, y, s, t) to ((-1)^n x + m, y + n, (-1)^n s, t). -/
def deck (m n : ℤ) (p : BaseFiber) : BaseFiber :=
  ((parity n * p.1.1 + m, p.1.2 + n), (parity n * p.2.1, p.2.2))

/-- Two points are identified when one is the image of the other under the deck group. -/
def kleinRel : Setoid BaseFiber where
  r p q := ∃ m n : ℤ, q = deck m n p
  iseqv := by
    have parity_add (n n' : ℤ) : parity (n + n') = parity n * parity n' := by
      unfold parity
      by_cases h : Even n <;> by_cases h' : Even n' <;> simp [h, h', Int.even_add]
    have deck_deck (m n m' n' : ℤ) (p : BaseFiber) :
        deck m' n' (deck m n p) = deck (parity n' * m + m') (n + n') p := by
      simp only [deck, parity_add, Prod.mk.injEq, Int.cast_add, Int.cast_mul]
      refine ⟨⟨?_, ?_⟩, ?_, trivial⟩ <;> ring
    have deck_zero (p : BaseFiber) : deck 0 0 p = p := by
      simp [deck, parity]
    refine ⟨fun p => ⟨0, 0, (deck_zero p).symm⟩, ?_, ?_⟩
    · rintro p q ⟨m, n, rfl⟩
      refine ⟨-(parity (-n) * m), -n, ?_⟩
      rw [deck_deck, add_neg_cancel, add_neg_cancel, deck_zero]
    · rintro p q r ⟨m, n, rfl⟩ ⟨m', n', rfl⟩
      exact ⟨_, _, deck_deck m n m' n' p⟩

/-- The twisted plane bundle over the Klein bottle. -/
abbrev TwistedOverKlein := Quotient kleinRel

/-! ## Kähler surfaces -/

/-- The model space, complex two-space. -/
abbrev C2 := ℂ × ℂ

/-- Real bilinear forms on the model space. -/
abbrev RealBiform := C2 →ₗ[ℝ] C2 →ₗ[ℝ] ℝ

/-- The domain of the transition from chart φ to chart ψ, in the coordinates of φ. -/
def transDom {M : Type} [TopologicalSpace M] (φ ψ : OpenPartialHomeomorph M C2) : Set C2 :=
  φ.target ∩ φ.symm ⁻¹' ψ.source

/-- A Kähler structure: holomorphic charts and a Kähler form written in each chart. -/
structure KahlerData (M : Type) [TopologicalSpace M] where
  chartAt : M → OpenPartialHomeomorph M C2
  mem_chartAt : ∀ p, p ∈ (chartAt p).source
  trans_holo : ∀ p q,
    DifferentiableOn ℂ (chartAt q ∘ (chartAt p).symm) (transDom (chartAt p) (chartAt q))
  kform : M → C2 → RealBiform
  kform_smooth : ∀ p, ContDiffOn ℝ ∞
    (fun z : C2 × C2 × C2 => kform p z.1 z.2.1 z.2.2) ((chartAt p).target ×ˢ univ)
  kform_skew : ∀ p, ∀ x ∈ (chartAt p).target, ∀ u v, kform p x u v = -kform p x v u
  kform_J : ∀ p, ∀ x ∈ (chartAt p).target, ∀ u v,
    kform p x (Complex.I • u) (Complex.I • v) = kform p x u v
  kform_pos : ∀ p, ∀ x ∈ (chartAt p).target, ∀ u, u ≠ 0 → 0 < kform p x u (Complex.I • u)
  kform_closed : ∀ p, ∀ x ∈ (chartAt p).target, ∀ u v w,
    fderiv ℝ (fun y => kform p y v w) x u - fderiv ℝ (fun y => kform p y u w) x v +
      fderiv ℝ (fun y => kform p y u v) x w = 0
  kform_pullback : ∀ p q, ∀ x ∈ transDom (chartAt p) (chartAt q), ∀ u v,
    kform q ((chartAt q ∘ (chartAt p).symm) x)
      (fderiv ℝ (chartAt q ∘ (chartAt p).symm) x u)
      (fderiv ℝ (chartAt q ∘ (chartAt p).symm) x v) = kform p x u v

/-- A Kähler surface: a connected, Hausdorff, second countable space with a Kähler structure. -/
def IsKahlerSurface (M : Type) [TopologicalSpace M] : Prop :=
  T2Space M ∧ SecondCountableTopology M ∧ ConnectedSpace M ∧ Nonempty (KahlerData M)

/-- Some Kähler surface is homeomorphic to one of the two twisted plane bundles. -/
theorem main : ∃ (M : Type) (_ : TopologicalSpace M), IsKahlerSurface M ∧
    (Nonempty (M ≃ₜ TwistedOverRP2) ∨ Nonempty (M ≃ₜ TwistedOverKlein)) := by
  sorry

end OMA.S_mo_397661
