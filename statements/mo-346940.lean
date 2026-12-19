import Mathlib

namespace OMA.S_mo_346940

open scoped Manifold ContDiff
open AlgebraicTopology CategoryTheory

abbrev E (n : ℕ) := EuclideanSpace ℝ (Fin n)
noncomputable abbrev model (n : ℕ) := 𝓘(ℝ, E n)

variable {n : ℕ} {M : Type} [TopologicalSpace M] [ChartedSpace (E n) M]

abbrev Diff (n : ℕ) (M : Type) [TopologicalSpace M] [ChartedSpace (E n) M] :=
  M ≃ₘ⟮model n, model n⟯ M

def IsSubgroupOfDiff (G : Set (Diff n M)) : Prop :=
  Diffeomorph.refl (model n) M ∞ ∈ G ∧
  (∀ f ∈ G, f.symm ∈ G) ∧ ∀ f ∈ G, ∀ h ∈ G, f.trans h ∈ G

-- By de Rham and universal coefficients, real cohomology is naturally
-- dual to real singular homology in each degree.
noncomputable def homology (k : ℕ) :=
  (singularHomologyFunctor (ModuleCat.{0} ℝ) k).obj (ModuleCat.of ℝ ℝ)

noncomputable def pullback (f : Diff n M) :=
  fun (k : ℕ) (α : (homology k).obj (TopCat.of M) ⟶ ModuleCat.of ℝ ℝ) =>
    (homology k).map (TopCat.ofHom (⟨f, f.continuous⟩ : C(M, M))) ≫ α

variable [IsManifold (model n) ∞ M]

def Preserves (g : Bundle.ContMDiffRiemannianMetric (model n) ∞ (E n)
    (TangentSpace (model n) : M → Type)) (f : Diff n M) : Prop :=
  ∀ (x : M) (v w : TangentSpace (model n) x),
    g.inner (f x) (mfderiv (model n) (model n) f x v)
      (mfderiv (model n) (model n) f x w) = g.inner x v w

theorem main :
    ∃ (n : ℕ) (M : Type) (_ : TopologicalSpace M) (_ : T2Space M)
      (_ : CompactSpace M) (_ : ChartedSpace (E n) M) (_ : IsManifold (model n) ∞ M)
      (g : Bundle.ContMDiffRiemannianMetric (model n) ∞ (E n)
        (TangentSpace (model n) : M → Type)) (G : Set (Diff n M)),
      IsSubgroupOfDiff G ∧ (pullback '' G).Finite ∧
      ¬ ∃ H : Set (Diff n M), IsSubgroupOfDiff H ∧
        (∀ f ∈ H, Preserves g f) ∧ pullback '' H = pullback '' G := by sorry

end OMA.S_mo_346940
