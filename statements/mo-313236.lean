import Mathlib

/-!
# Inclusion Prespectra Are Not Closed Under Pushouts

Source: https://mathoverflow.net/questions/313236

An inclusion prespectrum (in compactly generated weak Hausdorff spaces, in particular
compact Hausdorff spaces) is a sequence of pointed spaces `(E_n, *_n)` with pointed
continuous adjoint structure maps `σ_n : E_n → Ω E_{n+1}` that are closed embeddings.
As shown in the accepted answer, the full subcategory of inclusion prespectra is not
closed under colimits (specifically pushouts) in the category of prespectra: taking
the pushout of `0 ← S' → S` where `S'` agrees with `S` in degrees `n ≥ 1` and is a point
in degree `0` yields a prespectrum whose degree-`0` space has two points while its
degree-`1` space is a point, so its degree-`0` adjoint structure map is not injective.
-/

namespace OMA.S_mo_313236

/-- The based loop space `Ω X` of a pointed topological space `(X, x₀)`, equipped with
the subspace topology from the compact-open topology on `C(I, X)`. -/
def LoopSpace (X : Type*) [TopologicalSpace X] (x₀ : X) : Type _ :=
  { γ : C(unitInterval, X) // γ 0 = x₀ ∧ γ 1 = x₀ }

instance instTopologicalSpaceLoopSpace {X : Type*} [TopologicalSpace X] {x₀ : X} :
    TopologicalSpace (LoopSpace X x₀) :=
  instTopologicalSpaceSubtype

/-- The constant loop at the basepoint `x₀`. -/
def constLoop {X : Type*} [TopologicalSpace X] (x₀ : X) : LoopSpace X x₀ :=
  ⟨ContinuousMap.const unitInterval x₀, rfl, rfl⟩

/-- The induced map on loop spaces `Ω f : Ω X → Ω Y` for a pointed continuous map `f`. -/
def mapLoop {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {x₀ : X} {y₀ : Y} (f : C(X, Y)) (hf : f x₀ = y₀) (γ : LoopSpace X x₀) :
    LoopSpace Y y₀ :=
  ⟨f.comp γ.1, by simp [hf, γ.2.1], by simp [hf, γ.2.2]⟩

/-- A sequential prespectrum of pointed compact Hausdorff (hence CGWH) spaces, given by
its adjoint structure maps `E_n → Ω E_{n+1}`. -/
structure Prespectrum where
  space : ℕ → Type
  top : ∀ n, TopologicalSpace (space n)
  compact : ∀ n, @CompactSpace (space n) (top n)
  t2 : ∀ n, @T2Space (space n) (top n)
  base : ∀ n, space n
  adj : ∀ n, @ContinuousMap (space n) (@LoopSpace (space (n + 1)) (top (n + 1)) (base (n + 1)))
    (top n) (@instTopologicalSpaceLoopSpace (space (n + 1)) (top (n + 1)) (base (n + 1)))
  adj_base : ∀ n, adj n (base n) = @constLoop (space (n + 1)) (top (n + 1)) (base (n + 1))

instance (E : Prespectrum) (n : ℕ) : TopologicalSpace (E.space n) := E.top n
instance (E : Prespectrum) (n : ℕ) : CompactSpace (E.space n) := E.compact n
instance (E : Prespectrum) (n : ℕ) : T2Space (E.space n) := E.t2 n

/-- A prespectrum is an inclusion prespectrum if every adjoint structure map is a closed
embedding. -/
def IsInclusionPrespectrum (E : Prespectrum) : Prop :=
  ∀ n, Topology.IsClosedEmbedding (E.adj n)

/-- A morphism of prespectra: levelwise pointed continuous maps commuting with the adjoint
structure maps. -/
structure PrespectrumHom (E F : Prespectrum) where
  level : ∀ n, C(E.space n, F.space n)
  map_base : ∀ n, level n (E.base n) = F.base n
  comm_adj : ∀ n x, F.adj n (level n x) = mapLoop (level (n + 1)) (map_base (n + 1)) (E.adj n x)

/-- Composition of prespectrum morphisms. -/
def PrespectrumHom.comp {E F G : Prespectrum}
    (g : PrespectrumHom F G) (f : PrespectrumHom E F) : PrespectrumHom E G where
  level n := (g.level n).comp (f.level n)
  map_base n := by simp [f.map_base n, g.map_base n]
  comm_adj n x := by
    apply Subtype.ext
    ext t
    have h1 := congrArg (fun γ => γ.1 t) (g.comm_adj n (f.level n x))
    have h2 := congrArg (fun γ => γ.1 t) (f.comm_adj n x)
    simp only [mapLoop, ContinuousMap.comp_apply] at h1 h2 ⊢
    rw [h1, h2]

/-- `P` with legs `iB, iC` is a pushout of `B ← A → C` in the category of prespectra. -/
def IsPushout {A B C : Prespectrum} (f : PrespectrumHom A B) (g : PrespectrumHom A C)
    (P : Prespectrum) (iB : PrespectrumHom B P) (iC : PrespectrumHom C P) : Prop :=
  iB.comp f = iC.comp g ∧
  ∀ (Z : Prespectrum) (uB : PrespectrumHom B Z) (uC : PrespectrumHom C Z),
    uB.comp f = uC.comp g →
    ∃! h : PrespectrumHom P Z, h.comp iB = uB ∧ h.comp iC = uC

theorem main :
    ∃ (A B C P : Prespectrum)
      (f : PrespectrumHom A B) (g : PrespectrumHom A C)
      (iB : PrespectrumHom B P) (iC : PrespectrumHom C P),
      IsInclusionPrespectrum A ∧
      IsInclusionPrespectrum B ∧
      IsInclusionPrespectrum C ∧
      IsPushout f g P iB iC ∧
      ¬ IsInclusionPrespectrum P := by
  sorry

end OMA.S_mo_313236
