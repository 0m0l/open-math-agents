import Mathlib

/-!
# Action of Weyl group on regions of Shi arrangement

Source: https://mathoverflow.net/questions/370892, asked by Sam Hopkins.

Does the Weyl group act on the Shi regions so that its action agrees with
geometric translation whenever the translated minimal alcove is again a
minimal alcove, and the resulting W-set is isomorphic to Q/(h+1)Q?

The question identifies the region count with the cardinality of Q/(h+1)Q
for a single Coxeter number h and cites Shi's count for indecomposable affine
Weyl groups. Accordingly Φ is a nonempty irreducible finite reduced
crystallographic root system spanning its real Euclidean space. The Coxeter
number is computed as the number of roots divided by the rank. Rank one is
included. The positive roots in the question are specified by a regular
vector, which realizes any choice of positive system.

The question defines H at levels 0 and 1 for Shi regions and at all integer
levels for alcoves. Both use the stated inner product with the root. For the
minimal alcove, we use the affine Weyl group length proposed in the question.
It counts the separating affine hyperplanes from the fundamental alcove,
where every positive-root coordinate lies in (0,1). Shi's uniqueness of the
shortest alcove per region identifies the predicate below with min(R).
On the torus, each Weyl element acts by its linear map on the integral span
Q of the roots, passed to the quotient by (h+1)Q.

Not stated here: the proposed identification with the Athanasiadis–Linusson
bijection, which the post attributes to the earlier type A question.

Controls: in the post's types A₂ and B₂ we enumerated feasible integer
strips up to affine length 8 by exact rational clipping. The 16 and 25 Shi
regions each had a unique shortest alcove within that bound. The geometric
partial orbit sizes were [1, 3, 3, 3, 6] and [1, 4, 4, 4, 4, 8], respectively.
We matched them to the orbits on the root lattice modulo h+1 and verified
equivariance for all 64 and 129 Weyl translates that stayed minimal.

Thiel's From Anderson to Zeta, Theorems 15.2 and 15.3, gives the floor-based
correspondence underlying the extension. Its finite torus uses the coroot
lattice. With long roots normalized to squared length 2, the inclusion of
the coroot lattice into the root lattice induces a W-equivariant isomorphism
modulo h+1, since its cokernel is killed by the lacing number, which is
coprime to h+1. https://arxiv.org/abs/1504.07363
-/

namespace OMA.S_mo_370892

open scoped Pointwise

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V]

noncomputable def rootReflection (α : V) : V ≃ₗ[ℝ] V :=
  (Submodule.span ℝ {α})ᗮ.reflectionLinearEquiv

structure RootSystem (V : Type*) [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] where
  roots : Finset V
  nonempty : roots.Nonempty
  root_ne_zero : ∀ α ∈ roots, α ≠ 0
  spans : Submodule.span ℝ (roots : Set V) = ⊤
  reflects : ∀ α ∈ roots, ∀ β ∈ roots, rootReflection α β ∈ roots
  reduced : ∀ α ∈ roots, ∀ c : ℝ, c • α ∈ roots → c = 1 ∨ c = -1
  crystallographic : ∀ α ∈ roots, ∀ β ∈ roots, ∃ n : ℤ,
    2 * inner ℝ β α = (n : ℝ) * inner ℝ α α
  irreducible : ∀ S : Set V, S ⊆ (roots : Set V) → S.Nonempty →
    (∀ α ∈ S, ∀ β ∈ (roots : Set V) \ S, inner ℝ α β = 0) → S = (roots : Set V)
  positiveDirection : V
  regular : ∀ α ∈ roots, inner ℝ positiveDirection α ≠ 0

variable (Φ : RootSystem V)

def positiveRoots : Set V := {α | α ∈ Φ.roots ∧ 0 < inner ℝ Φ.positiveDirection α}

def weylGroup : Subgroup (V ≃ₗ[ℝ] V) :=
  Subgroup.closure (rootReflection '' (Φ.roots : Set V))

def arrangementComplement (levels : Set ℤ) : Set V :=
  {v | ∀ α ∈ positiveRoots Φ, ∀ k ∈ levels, inner ℝ v α ≠ (k : ℝ)}

def regions (levels : Set ℤ) : Set (Set V) :=
  connectedComponentIn (arrangementComplement Φ levels) '' arrangementComplement Φ levels

abbrev ShiRegion := ↥(regions Φ ({0, 1} : Set ℤ))

abbrev Alcove := ↥(regions Φ (Set.univ : Set ℤ))

noncomputable def alcoveLength (A : Alcove Φ) : ℕ :=
  {p : V × ℤ | p.1 ∈ positiveRoots Φ ∧
    ((p.2 ≤ 0 ∧ ∀ v ∈ (A : Set V), inner ℝ v p.1 < (p.2 : ℝ)) ∨
     (1 ≤ p.2 ∧ ∀ v ∈ (A : Set V), (p.2 : ℝ) < inner ℝ v p.1))}.ncard

def IsMinimalAlcove (R : ShiRegion Φ) (A : Alcove Φ) : Prop :=
  (A : Set V) ⊆ (R : Set V) ∧
    ∀ B : Alcove Φ, (B : Set V) ⊆ (R : Set V) → alcoveLength Φ A ≤ alcoveLength Φ B

noncomputable def coxeterNumber : ℕ := Φ.roots.card / Module.finrank ℝ V

def rootLattice : Submodule ℤ V := Submodule.span ℤ (Φ.roots : Set V)

def rootLatticeMap (w : weylGroup Φ) : rootLattice Φ →ₗ[ℤ] rootLattice Φ := by
  let f := w.val.toLinearMap.restrictScalars ℤ
  refine f.restrict (fun x hx => ?_)
  have hw : w.val ∈ MulAction.stabilizer (V ≃ₗ[ℝ] V) (Φ.roots : Set V) := by
    refine (Subgroup.closure_le (K := MulAction.stabilizer (V ≃ₗ[ℝ] V)
        (Φ.roots : Set V))).mpr ?_ w.property
    rintro _ ⟨α, hα, rfl⟩
    apply MulAction.mem_stabilizer_iff.mpr
    change rootReflection α '' (Φ.roots : Set V) = (Φ.roots : Set V)
    apply Set.Subset.antisymm
    · rintro _ ⟨β, hβ, rfl⟩
      exact Φ.reflects α hα β hβ
    · intro β hβ
      refine ⟨rootReflection α β, Φ.reflects α hα β hβ, ?_⟩
      exact (Submodule.reflection_involutive (Submodule.span ℝ {α})ᗮ β)
  have hspan : rootLattice Φ ≤ (rootLattice Φ).comap f := by
    apply Submodule.span_le.mpr
    intro β hβ
    apply Submodule.subset_span
    have image_eq : w.val '' (Φ.roots : Set V) = (Φ.roots : Set V) :=
      MulAction.mem_stabilizer_iff.mp hw
    rw [← image_eq]
    exact ⟨β, hβ, rfl⟩
  exact hspan hx

noncomputable def modulusLattice : Submodule ℤ (rootLattice Φ) :=
  LinearMap.range (((coxeterNumber Φ + 1 : ℕ) : ℤ) • LinearMap.id)

noncomputable abbrev RootTorus := rootLattice Φ ⧸ modulusLattice Φ

noncomputable def torusTranslate (w : weylGroup Φ) : RootTorus Φ →ₗ[ℤ] RootTorus Φ :=
  (modulusLattice Φ).mapQ (modulusLattice Φ) (rootLatticeMap Φ w) (by
    rintro _ ⟨q, rfl⟩
    exact ⟨rootLatticeMap Φ w q, by simp⟩)

theorem main : ∀ (Φ : RootSystem V),
    ∃ action : MulAction (weylGroup Φ) (ShiRegion Φ),
      ∃ e : ShiRegion Φ ≃ RootTorus Φ,
        (∀ (w : weylGroup Φ) (R R' : ShiRegion Φ) (A A' : Alcove Φ),
          IsMinimalAlcove Φ R A → IsMinimalAlcove Φ R' A' →
          w.val '' (A : Set V) = (A' : Set V) → action.smul w R = R') ∧
        (∀ (w : weylGroup Φ) (R : ShiRegion Φ),
          e (action.smul w R) = torusTranslate Φ w (e R)) := by
  sorry

end OMA.S_mo_370892
