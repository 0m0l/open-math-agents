import Mathlib

/-!
# Recovering infinite-rank bundles from their sections

Source: https://mathoverflow.net/questions/366891
Credit: @samuelkahessay

There are two issues in the question by Man-Ho Ho.

* For ordinary topological complex vector bundles we use continuous sections
  with the compact-open topology as topological C(X,ℂ)-modules. The theorem
  covers every Hausdorff topological vector space as local model, so in
  particular Fréchet and Hilbert spaces. No finite generation is assumed.
  The base can be any compact Hausdorff space, including a compact smooth
  manifold. We use the local coordinate description so the model need not
  be normable.
* In the comments the author specifies the smaller structure group Diff(Z,E)
  for a family of compact manifolds with a bundle on the fibers. We also ask
  if the smooth section module remembers this extra structure. For a negative
  answer we exhibit the circle family below, with compact fiber two circles
  and the trivial complex line. It has infinite-dimensional space of smooth
  fiber sections. We use smooth functions on covering coordinates, so
  smoothness on the seam is included.
-/

namespace OMA.S_mo_366891

open Topology Set
universe u

/-- The total space of a complex vector bundle, with its projection and
fiber operations. Only combinations over a common base point are used. -/
structure BundleData (X : TopCat.{u}) where
  space : TopCat.{u}
  haus : T2Space space
  pr : C(space, X)
  zero : C(X, space)
  pr_zero : ∀ x, pr (zero x) = x
  mix : ℂ → ℂ → space → space → space
  pr_mix : ∀ a b p q, pr p = pr q → pr (mix a b p q) = pr p
  mix_left : ∀ p q, pr p = pr q → mix 1 0 p q = p
  mix_right : ∀ p q, pr p = pr q → mix 0 1 p q = q
  mix_same : ∀ a p, mix a (1-a) p p = p
  mix_cont : ∀ (W : TopCat.{u}) (r s : C(W, ℂ)) (v w : C(W, space)),
    (∀ y, pr (v y) = pr (w y)) → Continuous (fun y => mix (r y) (s y) (v y) (w y))

variable {X : TopCat.{u}}

/-- Local linear product charts. The coordinate functions need only be
continuous over O. The decoder at zero is extended by the zero section. -/
def IsBundle (P : BundleData X) : Prop :=
  ∃ (V : Type u) (_ : TopologicalSpace V) (_ : AddCommGroup V) (_ : Module ℂ V)
    (_ : IsTopologicalAddGroup V) (_ : ContinuousSMul ℂ V) (_ : T2Space V),
    ∀ x : X, ∃ (O : Set X) (e : P.space → V) (d : X × V → P.space),
      IsOpen O ∧ x ∈ O ∧ ContinuousOn e (P.pr ⁻¹' O) ∧
      ContinuousOn d (O ×ˢ univ) ∧
      (∀ y, d (y, 0) = P.zero y) ∧
      (∀ y ∈ O, ∀ v, P.pr (d (y,v)) = y ∧ e (d (y,v)) = v) ∧
      (∀ p, P.pr p ∈ O → d (P.pr p, e p) = p) ∧
      ∀ p q, P.pr p ∈ O → P.pr p = P.pr q → ∀ a b, e (P.mix a b p q) = a • e p + b • e q

/-- Continuous sections with their compact-open subspace topology. -/
abbrev Sec (P : BundleData X) :=
  {s : C(X, P.space) // ∀ x, P.pr (s x) = x}

noncomputable def blend (P : BundleData X) (a b : C(X, ℂ)) (s t : Sec P) : Sec P :=
  ⟨⟨fun x => P.mix (a x) (b x) (s.val x) (t.val x),
    P.mix_cont X a b s.val t.val (fun y => (s.property y).trans (t.property y).symm)⟩,
    fun x => (P.pr_mix _ _ _ _ ((s.property x).trans (t.property x).symm)).trans (s.property x)⟩

def SectionLinear {P Q : BundleData X} (f : Sec P → Sec Q) : Prop :=
  ∀ a b s t, f (blend P a b s t) = blend Q a b (f s) (f t)

def SectionIso (P Q : BundleData X) : Prop :=
  ∃ h : Sec P ≃ₜ Sec Q, SectionLinear (P := P) (Q := Q) h

def BundleIso (P Q : BundleData X) : Prop :=
  ∃ h : P.space ≃ₜ Q.space, (∀ p, Q.pr (h p) = P.pr p) ∧
    ∀ p q, P.pr p = P.pr q → ∀ a b, h (P.mix a b p q) = Q.mix a b (h p) (h q)

open scoped ContDiff

/-- In covering coordinates t for the base and x for a fiber circle, an
ordinary family has no twist. The other family swaps the two components
at t+1. The line coordinate is unchanged in both gluings. -/
abbrev Raw := Bool → ℝ × ℝ → ℂ

def SmoothSection (twist : Bool) (s : Raw) : Prop :=
  (∀ i, ContDiff ℝ ∞ (s i)) ∧
  (∀ i t x, s i (t,x+1) = s i (t,x)) ∧
  ∀ i t x, s i (t+1,x) = s (if twist then !i else i) (t,x)

/-- We require a bijection on all pairs of functions which restricts
to a bijection on smooth sections. It commutes with pointwise addition
and scalar multiplication by functions of the base, in particular by
every smooth periodic function. -/
def SameSmoothModule : Prop :=
  ∃ L : Raw ≃ Raw, (∀ s, SmoothSection false s ↔ SmoothSection true (L s)) ∧
    ∀ (a : ℝ → ℂ) (s t : Raw),
      L (fun i p => s i p + a p.1 * t i p) = fun i p => L s i p + a p.1 * L t i p

/-- Even a continuous map of the underlying families over the circle
would lift in the base coordinate to a map satisfying this condition.
Any isomorphism for Diff(Z,E) would induce such a map on Z. -/
def FamilyMap : Prop :=
  ∃ f : C(ℝ × (Bool × Circle), Bool × Circle),
    ∀ t z, f (t+1,z) = (!(f (t,z)).1, (f (t,z)).2)

/-- Arbitrarily many independent smooth functions on a fiber circle,
witnessed by diagonal evaluation matrices with nonzero diagonal. -/
def InfiniteFiber : Prop :=
  ∀ n : ℕ, ∃ (p : Fin n → ℝ) (f : Fin n → ℝ → ℂ),
    (∀ i, ContDiff ℝ ∞ (f i) ∧ Function.Periodic (f i) 1) ∧
    ∀ i j, f i (p j) = 0 ↔ i ≠ j

theorem main :
    (∀ (X : TopCat.{u}) [CompactSpace X] [T2Space X] (P Q : BundleData X),
      IsBundle P → IsBundle Q → (BundleIso P Q ↔ SectionIso P Q)) ∧
    (InfiniteFiber ∧ SameSmoothModule ∧ ¬ FamilyMap) := by
  sorry

end OMA.S_mo_366891
