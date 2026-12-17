import Mathlib

/-!
# Is pulling back vector bundles to the projective space bundle conservative and essentially injective?

MathOverflow question by John C. Baez.
https://mathoverflow.net/questions/497866
Credit: @evnsnclr

Part 1 asks whether a morphism of vector bundles over M is an isomorphism if its
pullback along the projection of the projective bundle of E is an isomorphism.
Baez gives a local-section argument in https://mathoverflow.net/posts/comments/1296660.

Not stated here: Part 2 asks about essential injectivity, a separate property.
The last sentence also offers the flag bundle as an alternative to the projective bundle.

The sentence beginning In all of the above specifies a paracompact Hausdorff
base, topological bundles, and nonzero fiber dimension for E. We use the usual
finite-dimensional real and complex conventions for topological vector bundles,
consistent with Baez's comment referring to real- or complex-valued functions.
The rank is local, so it may vary across disconnected parts of the base.
The first sentence describes the fiber of PE as the projective space of E at
that point. We take lines in each fiber, with the quotient topology from the
complement of the zero section in the total space of E.
The wording a map of vector bundles over M means a continuous fiberwise linear
map over the identity of M. Such a map is an isomorphism exactly when its
total-space map is a homeomorphism, since the inverse is then fiberwise linear.

Numerical controls used trivial real bundles over one point and over two
discrete points. Exact determinants of the fiber matrices were compared before
pullback and at sampled projective lines represented by nonzero vectors.
The checks covered an invertible map with E of rank one, a singular map with
E of rank two, different ranks of E over two points with one singular fiber
map, and the map between zero-rank X and Y.
-/

namespace OMA.S_mo_497866

/-- The unit type is only the phantom model parameter of Bundle.TotalSpace.
A chart at each point has its own finite-dimensional model fiber. -/
abbrev Total {M : Type*} (E : M → Type*) := Bundle.TotalSpace Unit E

def IsTopologicalVectorBundle (𝕜 : Type*) [RCLike 𝕜] {M : Type*} [TopologicalSpace M]
    (E : M → Type*) [∀ x, AddCommGroup (E x)] [∀ x, Module 𝕜 (E x)]
    [TopologicalSpace (Total E)] : Prop :=
  ∀ x : M, ∃ (n : ℕ) (e : Bundle.Trivialization (Fin n → 𝕜)
      (Bundle.TotalSpace.proj : Total E → M)),
    x ∈ e.baseSet ∧
      ∀ b ∈ e.baseSet, IsLinearMap 𝕜 (fun v : E b => (e ⟨b, v⟩).2)

def ProjectiveBundle (𝕜 : Type*) [RCLike 𝕜] {M : Type*}
    (E : M → Type*) [∀ x, AddCommGroup (E x)] [∀ x, Module 𝕜 (E x)] :=
  Σ x : M, Projectivization 𝕜 (E x)

def projectivize (𝕜 : Type*) [RCLike 𝕜] {M : Type*}
    (E : M → Type*) [∀ x, AddCommGroup (E x)] [∀ x, Module 𝕜 (E x)] :
    {v : Total E // v.snd ≠ 0} → ProjectiveBundle 𝕜 E :=
  fun v => ⟨v.val.proj, Projectivization.mk 𝕜 v.val.snd v.property⟩

instance (𝕜 : Type*) [RCLike 𝕜] {M : Type*}
    (E : M → Type*) [∀ x, AddCommGroup (E x)] [∀ x, Module 𝕜 (E x)]
    [TopologicalSpace (Total E)] : TopologicalSpace (ProjectiveBundle 𝕜 E) :=
  TopologicalSpace.coinduced (projectivize 𝕜 E) inferInstance

def projectiveProjection {𝕜 : Type*} [RCLike 𝕜] {M : Type*}
    {E : M → Type*} [∀ x, AddCommGroup (E x)] [∀ x, Module 𝕜 (E x)] :
    ProjectiveBundle 𝕜 E → M :=
  Sigma.fst

section Maps

variable {𝕜 M : Type*} [RCLike 𝕜] {X Y : M → Type*}
variable [∀ x, AddCommGroup (X x)] [∀ x, Module 𝕜 (X x)]
variable [∀ x, AddCommGroup (Y x)] [∀ x, Module 𝕜 (Y x)]

def totalMap (f : ∀ x, X x →ₗ[𝕜] Y x) : Total X → Total Y :=
  fun z => ⟨z.proj, f z.proj z.snd⟩

/-- The total-space map of the pullback morphism, with the Mathlib pullback bundles
as its source and target. -/
def pullbackTotalMap {B : Type*} (q : B → M) (f : ∀ x, X x →ₗ[𝕜] Y x) :
    Total (Bundle.Pullback q X) → Total (Bundle.Pullback q Y) :=
  fun z => ⟨z.proj, f (q z.proj) z.snd⟩

end Maps

/-- Pullback along the projective bundle projection reflects isomorphisms. -/
theorem main :
    ∀ {𝕜 M : Type*} [RCLike 𝕜] [TopologicalSpace M] [ParacompactSpace M] [T2Space M]
    (E X Y : M → Type*)
    [∀ x, AddCommGroup (E x)] [∀ x, Module 𝕜 (E x)] [TopologicalSpace (Total E)]
    [∀ x, AddCommGroup (X x)] [∀ x, Module 𝕜 (X x)] [TopologicalSpace (Total X)]
    [∀ x, AddCommGroup (Y x)] [∀ x, Module 𝕜 (Y x)] [TopologicalSpace (Total Y)]
    (hE : IsTopologicalVectorBundle 𝕜 E) (hX : IsTopologicalVectorBundle 𝕜 X)
    (hY : IsTopologicalVectorBundle 𝕜 Y) (hEpos : ∀ x, Nontrivial (E x))
    (f : ∀ x, X x →ₗ[𝕜] Y x) (hf : Continuous (totalMap f)),
    IsHomeomorph (pullbackTotalMap (projectiveProjection (𝕜 := 𝕜) (E := E)) f) →
      IsHomeomorph (totalMap f) := by
  sorry

end OMA.S_mo_497866
