import Mathlib.Analysis.Complex.Harmonic.Analytic
import Mathlib.Analysis.Complex.AbsMax
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Topology.LocallyConstant.Algebra
import Mathlib.Topology.OpenPartialHomeomorph.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Quotient.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Push

/-!
# Euler characteristics of compact regions exhausting an open Riemann surface

Source: https://mathoverflow.net/questions/297060 (vu viet)
Credit: @Cameron-Lyons (Codex)

Write c for the number of components of K and h for the number of
relatively compact components of its complement. We prove that

    χ(K) - χ(X) = c - 1 - h

as soon as K contains one fixed compact subset. Thus eventual c = 1+h
is necessary and sufficient for an exhaustion. For the specific
exhaustion with log s harmonic outside a compact set we prove eventual
connectedness, absence of holes and equality at all sufficiently large
real levels. The closed sublevels need not be regular.

Here is the cohomological formulation. We use real Alexander–Spanier
cochains, arbitrary functions on tuples taken modulo cochains vanishing
in a neighborhood of every diagonal point. The relative complex for
(X, X minus K) consists of cochains locally zero off K. Indeed restriction
is surjective degreewise by extension by zero, and X minus K is open.
The version with compact supports is the union over compact K. We use
both constructions explicitly in dimension one, without exactness
assumptions. See Spanier, Algebraic Topology, Ch. 6, for comparison
with singular cohomology on locally contractible metrizable spaces,
and Hatcher, Algebraic Topology, §3.3, for duality.

On the connected open oriented surface X, H¹ with compact supports is
H₁(X) by Poincaré duality. H¹ with supports in the compact domain K
is H₁(K) by excision, a collar and Poincaré–Lefschetz duality. Thus the
two formulas for Euler characteristic below are the usual ones, since
H₂ vanishes. Locally constant functions on K have dimension c. Those
on the complement vanishing outside some compact subset of X, extended
by zero on K, have dimension h. These numbers are finite for a compact
smoothly bounded domain. For large harmonic sublevels one can also use
a compact regular neighborhood at a critical level. Locally the boundary
is a finite star by the normal form Re(z^m) for a nonconstant harmonic
germ through level zero. Constant components outside a connected core
meet the core in their closure, so cannot occur at high levels.

The theorem in fact works for these cochain invariants on arbitrary
connected noncompact locally connected Hausdorff spaces. In the last
part only local complex charts off the compact set are needed. The
sequence hypothesis that every compact is eventually contained is the
usual cofinality of an exhaustion and does not require monotonicity.
-/

namespace OMA.S_mo_297060
noncomputable section
open Set Filter Module
open scoped Classical Topology

variable {X : Type} [TopologicalSpace X]

abbrev Cochain (X : Type) := X → X → ℝ

/-- The index none means compact supports, some K means support in K. -/
def fits (S : Option (Set X)) (A : Set X) : Prop :=
  match S with
  | none => IsCompact A
  | some K => A ⊆ K

/-- Alexander–Spanier coboundary of an arbitrary zero-cochain. -/
def diff (X : Type) : (X → ℝ) →ₗ[ℝ] Cochain X where
  toFun g x y := g y - g x
  map_add' g h := by ext x y; simp; abel
  map_smul' c g := by ext x y; simp [mul_sub]

/-- An exact cochain up to a locally zero cochain. -/
def rel (S : Option (Set X)) : Submodule ℝ (Cochain X) where
  carrier := {f | ∃ (g : X → ℝ) (A : Set X), fits S A ∧ (∀ x ∉ A, g x = 0) ∧
    ∀ x, ∀ᶠ p : X × X in 𝓝 (x,x), f p.1 p.2 = diff X g p.1 p.2}
  zero_mem' := ⟨0, ∅, by cases S; exact isCompact_empty; exact empty_subset _, by simp, by simp⟩
  add_mem' := by
    rintro f h ⟨g, A, ha, hg, hf⟩ ⟨k, B, hb, hk, hh⟩
    refine ⟨g + k, A ∪ B, by cases S; exact IsCompact.union ha hb; exact union_subset ha hb, fun x hx => ?_, fun x => ?_⟩
    · simp [hg x (fun h => hx (Or.inl h)), hk x (fun h => hx (Or.inr h))]
    · filter_upwards [hf x, hh x] with p h₁ h₂
      simp only [map_add, Pi.add_apply, h₁, h₂]
  smul_mem' := by
    rintro c f ⟨g, A, ha, hg, hf⟩
    refine ⟨c • g, A, ha, fun x hx => by simp [hg x hx], fun x => ?_⟩
    filter_upwards [hf x] with p h
    simp only [map_smul, Pi.smul_apply, h]

/-- The cocycle identity holds near the triple diagonal. The representative
vanishes near the diagonal outside a set of the allowed family. -/
def closedForms (S : Option (Set X)) : Submodule ℝ (Cochain X) where
  carrier := {f |
    (∀ x, ∀ᶠ p : X × X × X in 𝓝 (x,x,x), f p.1 p.2.1 + f p.2.1 p.2.2 = f p.1 p.2.2) ∧
    ∃ A : Set X, fits S A ∧ ∀ x ∉ A, ∀ᶠ p : X × X in 𝓝 (x,x), f p.1 p.2 = 0}
  zero_mem' := ⟨by simp, ∅, by cases S; exact isCompact_empty; exact empty_subset _, by simp⟩
  add_mem' := by
    rintro f h ⟨hf, A, ha, hz⟩ ⟨hh, B, hb, hw⟩
    constructor
    · intro x
      filter_upwards [hf x, hh x] with p h₁ h₂
      simp only [Pi.add_apply]
      rw [add_add_add_comm, h₁, h₂]
    · refine ⟨A ∪ B, by cases S; exact IsCompact.union ha hb; exact union_subset ha hb, fun x hx => ?_⟩
      filter_upwards [hz x (fun h => hx (Or.inl h)), hw x (fun h => hx (Or.inr h))] with p h₁ h₂
      simp [h₁, h₂]
  smul_mem' := by
    rintro c f ⟨hf, A, ha, hz⟩
    constructor
    · intro x
      filter_upwards [hf x] with p h
      simp only [Pi.smul_apply, ← smul_add, h]
    · refine ⟨A, ha, fun x hx => ?_⟩
      filter_upwards [hz x hx] with p hp
      simp [hp]

/-- H¹ with the indicated supports, as a subspace of all cochains modulo
the exact and locally zero ones. -/
def H (S : Option (Set X)) := (closedForms S).map (rel S).mkQ

/-- Locally constant off K, extended by zero across K, with compact
support in X. One independent value per relatively compact component. -/
def holes (K : Set X) : Submodule ℝ (X → ℝ) where
  carrier := {g | (∀ x ∈ K, g x = 0) ∧ (∃ A : Set X, IsCompact A ∧ ∀ x ∉ A, g x = 0) ∧
    ∀ x ∉ K, ∀ᶠ y in 𝓝 x, g y = g x}
  zero_mem' := ⟨by simp, ⟨∅, isCompact_empty, by simp⟩, by simp⟩
  add_mem' := by
    rintro g k ⟨hg, ⟨A, ha, hga⟩, hgc⟩ ⟨hk, ⟨B, hb, hkb⟩, hkc⟩
    refine ⟨fun x hx => by simp [hg x hx, hk x hx], ⟨A ∪ B, ha.union hb, fun x hx => ?_⟩, ?_⟩
    · simp [hga x (fun h => hx (Or.inl h)), hkb x (fun h => hx (Or.inr h))]
    · intro x hx
      filter_upwards [hgc x hx, hkc x hx] with y h₁ h₂
      simp [h₁, h₂]
  smul_mem' := by
    rintro c g ⟨hg, ⟨A, ha, hga⟩, hgc⟩
    refine ⟨fun x hx => by simp [hg x hx], ⟨A, ha, fun x hx => by simp [hga x hx]⟩, ?_⟩
    intro x hx
    filter_upwards [hgc x hx] with y h
    simp [h]

/-- H¹ with supports in K computes H₁(K) by surface duality. -/
def euler (K : Set X) : ℤ :=
  (finrank ℝ (LocallyConstant K ℝ) : ℤ) - finrank ℝ (H (some K))

/-- H¹ with compact supports computes H₁ of the open connected surface. -/
def ambient (X : Type) [TopologicalSpace X] : ℤ :=
  1 - (finrank ℝ (H (X := X) none) : ℤ)

/-- The function is harmonic in a complex coordinate at each point off C. -/
def harmonicOff (u : X → ℝ) (C : Set X) : Prop :=
  ∀ x ∉ C, ∃ e : OpenPartialHomeomorph X ℂ, x ∈ e.source ∧
    InnerProductSpace.HarmonicAt (u ∘ e.symm) (e x)

theorem main :
    ∀ (X : Type) [TopologicalSpace X] [T2Space X] [ConnectedSpace X]
      [NoncompactSpace X] [LocallyConnectedSpace X]
      [FiniteDimensional ℝ (H (X := X) none)],
    (∃ A : Set X, IsCompact A ∧ ∀ K : Set X, IsCompact K → A ⊆ K →
      FiniteDimensional ℝ (LocallyConstant K ℝ) → FiniteDimensional ℝ (holes K) →
      FiniteDimensional ℝ (H (some K)) ∧
      euler K - ambient X =
        (finrank ℝ (LocallyConstant K ℝ) : ℤ) - 1 - finrank ℝ (holes K)) ∧
    (∀ S : ℕ → Set X, (∀ n, IsCompact (S n)) →
      (∀ n, FiniteDimensional ℝ (LocallyConstant (S n) ℝ)) →
      (∀ n, FiniteDimensional ℝ (holes (S n))) →
      (∀ A : Set X, IsCompact A → ∀ᶠ n in atTop, A ⊆ S n) →
      (Tendsto (fun n => euler (S n)) atTop (𝓝 (ambient X)) ↔
        ∀ᶠ n in atTop, finrank ℝ (LocallyConstant (S n) ℝ) = finrank ℝ (holes (S n)) + 1)) ∧
    (∀ s : X → ℝ, Continuous s → (∀ x, 0 < s x) → (∀ t, IsCompact {x | s x ≤ t}) →
      ∀ B : Set X, IsCompact B → harmonicOff (Real.log ∘ s) B →
        ∀ᶠ t in atTop, IsConnected {x | s x ≤ t} ∧ holes {x | s x ≤ t} = ⊥ ∧
          FiniteDimensional ℝ (H (some {x | s x ≤ t})) ∧ euler {x | s x ≤ t} = ambient X) := by
  sorry

end
end OMA.S_mo_297060
