import Mathlib

/-!
# Schwartz kernel theorem for restricted operators

Source: https://mathoverflow.net/questions/450710
Credit: @bufoproover

Let `(M, g)` be a finite-dimensional, Hausdorff, second-countable smooth
Riemannian manifold without boundary. Work with real-valued functions.
The Schwartz kernel theorem assigns to a continuous linear operator
`A : C_c^∞(M) → C^∞(M)` a distribution on `M × M` whose value on
`h ⊗ f` is the integral of `A(f) h` against the Riemannian volume of `g`.

Let `S` be a `C^∞(M)`-submodule of `C^∞(M)` and let
`S_c = S ∩ C_c^∞(M)`. The restricted question asks under which assumptions
on `S` there is an analogous kernel representation for continuous linear
operators `A : S_c → S`. For existence of representatives, no further
assumption on `S` is needed: there is a real linear subspace of the
distributions on `M × M` in which every such operator has a representative.
The subspace need not be proper or canonical, and the representative need
not be unique.

Use the compact-open smooth topology on `C^∞`, given in charts by uniform
control of derivatives of every order, including order zero, on compact
subsets of chart targets. Use the locally convex inductive-limit topology on
`C_c^∞`, taken over all compact support bounds with the induced smooth
topologies, and give `S` and `S_c` their respective subspace topologies.
A distribution is a continuous real linear functional on the test space.
In the identity, `f` ranges over `S_c` and `h` over all of `C_c^∞(M)`;
`(h ⊗ f)(x, y) = h(x) f(y)`. The Riemannian volume is specified by its
coordinate density, the square root of the determinant of the metric
matrix. Only the scalar-valued question is stated.
-/

namespace OMA.S_mo_450710

open Manifold MeasureTheory
open scoped Manifold ContDiff

variable {E H X : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] [TopologicalSpace X] [ChartedSpace H X] [T2Space X]
  (I : ModelWithCorners ℝ E H)

abbrev Smooth := ContMDiffMap I 𝓘(ℝ, ℝ) X ℝ ∞

def testSubmodule : Submodule ℝ (Smooth (X := X) I) where
  carrier := {f | HasCompactSupport (f : X → ℝ)}
  zero_mem' := by
    change HasCompactSupport (fun _ : X => (0 : ℝ))
    simp [HasCompactSupport, tsupport, Function.support]
  add_mem' := by
    intro f h hf hh
    change IsCompact (tsupport (f : X → ℝ)) at hf
    change IsCompact (tsupport (h : X → ℝ)) at hh
    change IsCompact (closure (Function.support (fun x : X => f x + h x)))
    refine (hf.union hh).of_isClosed_subset isClosed_closure
      (closure_minimal ?_ (hf.isClosed.union hh.isClosed))
    intro x hx
    change f x + h x ≠ 0 at hx
    by_contra hn
    have hf₀ : f x = 0 := by
      by_contra hne
      exact hn (Or.inl (subset_tsupport (f : X → ℝ) hne))
    have hh₀ : h x = 0 := by
      by_contra hne
      exact hn (Or.inr (subset_tsupport (h : X → ℝ) hne))
    exact hx (by simp [hf₀, hh₀])
  smul_mem' := by
    intro a f hf
    change IsCompact (tsupport (f : X → ℝ)) at hf
    change IsCompact (closure (Function.support (fun x : X => a * f x)))
    refine hf.of_isClosed_subset isClosed_closure (closure_minimal ?_ hf.isClosed)
    intro x hx
    change a * f x ≠ 0 at hx
    by_contra hn
    have hf₀ : f x = 0 := by
      by_contra hne
      exact hn (subset_tsupport (f : X → ℝ) hne)
    exact hx (by simp [hf₀])

abbrev Test := ↥(testSubmodule (X := X) I)

noncomputable def smoothTopology : TopologicalSpace (Smooth (X := X) I) :=
  TopologicalSpace.generateFrom
    {U | ∃ (x : X) (C : Set E) (j : ℕ) (c : Smooth (X := X) I) (ε : ℝ),
      IsCompact C ∧ C ⊆ (extChartAt I x).target ∧ 0 < ε ∧
        U = {f | ∀ y ∈ C,
          ‖iteratedFDerivWithin ℝ j
            (fun z => (f - c) ((extChartAt I x).symm z))
            (extChartAt I x).target y‖ < ε}}

noncomputable def testTopology : TopologicalSpace (Test (X := X) I) :=
  TopologicalSpace.generateFrom
    {U | ∃ (p : Seminorm ℝ (Test (X := X) I)) (c : Test (X := X) I) (ε : ℝ),
      (∀ C : Set X, IsCompact C →
        @Continuous {f : Test (X := X) I // tsupport (f.val : X → ℝ) ⊆ C} ℝ
          (TopologicalSpace.induced (fun f => f.val.val) (smoothTopology (X := X) I))
          inferInstance (fun f => p f.val)) ∧
      0 < ε ∧ U = {f | p (f - c) < ε}}

noncomputable def tensorTest [IsManifold I ∞ X] (h f : Test (X := X) I) :
    Test (X := X × X) (I.prod I) := by
  refine ⟨⟨fun z : X × X => h.val z.1 * f.val z.2, ?_⟩, ?_⟩
  · exact (h.val.contMDiff.comp contMDiff_fst).mul
      (f.val.contMDiff.comp contMDiff_snd)
  · have hh : IsCompact (tsupport (h.val : X → ℝ)) := h.property
    have hf : IsCompact (tsupport (f.val : X → ℝ)) := f.property
    change IsCompact (closure (Function.support (fun z : X × X => h.val z.1 * f.val z.2)))
    refine (hh.prod hf).of_isClosed_subset isClosed_closure
      (closure_minimal ?_ (hh.isClosed.prod hf.isClosed))
    intro z hz
    change h.val z.1 * f.val z.2 ≠ 0 at hz
    exact ⟨subset_tsupport _ (fun h₀ => hz (by rw [h₀, zero_mul])),
      subset_tsupport _ (fun f₀ => hz (by rw [f₀, mul_zero]))⟩

abbrev Euclidean (n : ℕ) := EuclideanSpace ℝ (Fin n)

def IsRiemannianVolume {n : ℕ} {M : Type*} [TopologicalSpace M]
    [ChartedSpace (Euclidean n) M] [IsManifold (𝓡 n) ∞ M]
    [MeasurableSpace M]
    (g : Bundle.ContMDiffRiemannianMetric (𝓡 n) ∞ (Euclidean n)
      (fun x : M => TangentSpace (𝓡 n) x))
    (μ : Measure M) : Prop :=
  ∀ x : M,
    let e := chartAt (Euclidean n) x
    let density : Euclidean n → ENNReal := fun y =>
      let d := mfderiv (𝓡 n) (𝓡 n) (e.symm : Euclidean n → M) y
      let b := EuclideanSpace.basisFun (Fin n) ℝ
      let G : Matrix (Fin n) (Fin n) ℝ :=
        fun i j => g.inner (e.symm y) (d (b i)) (d (b j))
      ENNReal.ofReal (Real.sqrt G.det)
    Measure.map (e : M → Euclidean n) (μ.restrict e.source) =
      ((volume : Measure (Euclidean n)).restrict e.target).withDensity density

theorem main :
    ∀ (n : ℕ) (M : Type*) [TopologicalSpace M] [T2Space M]
      [SecondCountableTopology M] [ChartedSpace (Euclidean n) M]
      [IsManifold (𝓡 n) ∞ M] [MeasurableSpace M] [BorelSpace M]
      (g : Bundle.ContMDiffRiemannianMetric (𝓡 n) ∞ (Euclidean n)
        (fun x : M => TangentSpace (𝓡 n) x))
      (μ : Measure M), IsRiemannianVolume g μ →
      ∀ S : Ideal (Smooth (X := M) (𝓡 n)),
        let J := 𝓡 n
        let Sreal : Submodule ℝ (Smooth (X := M) J) := S.restrictScalars ℝ
        let Sc := Sreal ⊓ testSubmodule (X := M) J
        letI : TopologicalSpace ↥Sreal :=
          TopologicalSpace.induced Subtype.val (smoothTopology (X := M) J)
        letI : TopologicalSpace ↥Sc :=
          TopologicalSpace.induced
            (fun f : ↥Sc => (⟨f.val, f.property.2⟩ : Test (X := M) J))
            (testTopology (X := M) J)
        letI : TopologicalSpace (Test (X := M × M) (J.prod J)) :=
          testTopology (X := M × M) (J.prod J)
        ∃ V : Submodule ℝ (Test (X := M × M) (J.prod J) →L[ℝ] ℝ),
          ∀ A : ↥Sc →L[ℝ] ↥Sreal,
            ∃ K ∈ V, ∀ (f : ↥Sc) (h : Test (X := M) J),
              (∫ x, (A f).val x * h.val x ∂μ) =
                K (tensorTest J h ⟨f.val, f.property.2⟩) := by
  sorry

end OMA.S_mo_450710
