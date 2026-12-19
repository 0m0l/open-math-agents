import Mathlib

/-!
# Multiplicativity of the zeta-regularized determinant

Source: https://mathoverflow.net/questions/263086
Asker: asv

For commuting selfadjoint elliptic differential operators on a compact
manifold, does the zeta-regularized determinant of their product equal
the product of their zeta-regularized determinants?

The opening sentence places the operators on a compact manifold. We use the
usual closed smooth manifold convention, since it specifies no boundary
conditions. Operators act on smooth sections of a finite rank complex vector
bundle, with scalar operators given by the trivial line bundle and real
operators read after complexification. Selfadjointness in the question refers
to the closures in the same L² space, formed using a smooth positive density
and a smooth Hermitian metric. Commutation and the product are taken on smooth
sections, the common domain for the differential expressions.

The opening paragraph invokes zeta-function regularization. We sum the
principal complex powers of the eigenvalues with multiplicities
computed in the smooth eigenspaces, and exponentiate the negative derivative of the meromorphic continuation at zero.
A connected half-plane containing zero and the convergence half-plane suffices
to specify that germ. Negative eigenvalues use argument +π. The comment cites
Kontsevich and Vishik. Section 2 defines the spectral zeta determinant for
invertible elliptic operators of positive order on closed manifolds.
We express invertibility on smooth sections by bijectivity.
https://mathoverflow.net/questions/263086#comment649155_263086
https://arxiv.org/pdf/hep-th/9404046#page=12

Numerical controls. Principal-log determinants agreed with ordinary
multiplicativity for the commuting diagonal matrices with entries
`(-2,-3)` and `(3,-5)`, giving `-90`.

On the flat square two-torus of period 2π, let L be the nonnegative
Laplacian, A = L + 1, and B = 2(L + 2). The spectrum is read from the Fourier
modes. I used the two-dimensional lattice zeta function and its theta
integral to subtract the constant and linear terms in the shifts of the
eigenvalues. Truncating the remaining lattice sums at coordinate bounds
32, 128, and 256 gave determinant ratios of 2.970686424 at the displayed
precision, agreeing with `2^(π/2)`. At bound 256, the two sides in
logarithms were 1.794383689 and 0.705590643, respectively.
-/

namespace OMA.S_mo_263086

open Bundle MeasureTheory Set
open scoped Manifold ContDiff BigOperators InnerProductSpace

abbrev Coordinates (d : ℕ) := Fin d → ℝ

variable {d : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (Coordinates d) M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]
  {V : M → Type*} [∀ x, NormedAddCommGroup (V x)] [∀ x, InnerProductSpace ℂ (V x)]
  [TopologicalSpace (TotalSpace F V)] [FiberBundle F V] [VectorBundle ℂ F V]

def IsSmoothBundle (d : ℕ) {M : Type*} [TopologicalSpace M]
    [ChartedSpace (Coordinates d) M] (F : Type*) [NormedAddCommGroup F] [NormedSpace ℂ F]
    (V : M → Type*) [∀ x, NormedAddCommGroup (V x)] [∀ x, InnerProductSpace ℂ (V x)]
    [TopologicalSpace (TotalSpace F V)] [FiberBundle F V] [VectorBundle ℂ F V] : Prop :=
  ∀ (e e' : Trivialization F (π F V)) [MemTrivializationAtlas e] [MemTrivializationAtlas e'],
    ContMDiffOn (𝓘(ℝ, Coordinates d)) (𝓘(ℝ, F →L[ℂ] F)) ∞
      (fun x ↦ (e.coordChangeL ℂ e' x : F →L[ℂ] F)) (e.baseSet ∩ e'.baseSet)

def SmoothSections (d : ℕ) {M : Type*} [TopologicalSpace M]
    [ChartedSpace (Coordinates d) M] (F : Type*) [NormedAddCommGroup F] [NormedSpace ℂ F]
    (V : M → Type*) [∀ x, NormedAddCommGroup (V x)] [∀ x, InnerProductSpace ℂ (V x)]
    [TopologicalSpace (TotalSpace F V)] [FiberBundle F V] [VectorBundle ℂ F V] :
    Submodule ℂ (∀ x, V x) where
  carrier := {u | ∀ x : M,
    let e := chartAt (Coordinates d) x
    let t := trivializationAt F V x
    ContDiffOn ℝ ∞ (fun y ↦ t.linearMapAt ℂ (e.symm y) (u (e.symm y)))
      (e.target ∩ e.symm ⁻¹' t.baseSet)}
  zero_mem' := by
    intro x
    simpa only [Pi.zero_apply, map_zero] using contDiffOn_const (c := (0 : F))
  add_mem' := by
    intro u v hu hv x
    simpa only [Pi.add_apply, map_add] using (hu x).add (hv x)
  smul_mem' := by
    intro c u hu x
    simpa only [Pi.smul_apply, map_smul] using (hu x).const_smul c

/-- A local differential expression of order `m` with invertible principal
symbol at every nonzero cotangent vector. The common factor `I^m` in the
symbol can be dropped for the invertibility test. -/
def IsEllipticDifferential (D : Module.End ℂ (SmoothSections d F V)) : Prop :=
  ∃ m : ℕ, 0 < m ∧ ∀ x : M,
    let e := chartAt (Coordinates d) x
    let t := trivializationAt F V x
    let U := e.target ∩ e.symm ⁻¹' t.baseSet
    ∃ a : (k : Fin (m + 1)) → (Fin k.val → Fin d) → Coordinates d → (F →L[ℂ] F),
      (∀ k i, ContDiffOn ℝ ∞ (a k i) U) ∧
      (∀ y ∈ U, ∀ u : SmoothSections d F V,
        let localSection := fun z : Coordinates d ↦
          t.linearMapAt ℂ (e.symm z) (u.val (e.symm z))
        t.linearMapAt ℂ (e.symm y) ((D u).val (e.symm y)) =
          ∑ k : Fin (m + 1), ∑ i : Fin k.val → Fin d,
            a k i y (iteratedFDeriv ℝ k.val localSection y (fun j ↦ Pi.single (i j) 1))) ∧
      (∀ y ∈ U, ∀ ξ : Coordinates d, ξ ≠ 0 →
        Function.Bijective (⇑(∑ i : Fin m → Fin d,
          ((∏ j : Fin m, (ξ (i j) : ℂ)) • a (Fin.last m) i y))))

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

def IsL2Realization [MeasurableSpace M]
    (μ : Measure M) (j : SmoothSections d F V →ₗ[ℂ] H) : Prop :=
  Function.Injective j ∧ DenseRange j ∧
    (∀ x : M,
      let e := chartAt (Coordinates d) x
      ∃ ρ : Coordinates d → ℝ, ContDiffOn ℝ ∞ ρ e.target ∧
        (∀ y ∈ e.target, 0 < ρ y) ∧
        Measure.map e (μ.restrict e.source) =
          (volume.withDensity (fun y ↦ ENNReal.ofReal (ρ y))).restrict e.target) ∧
    (∀ (x : M) (u v : F),
      let e := chartAt (Coordinates d) x
      let t := trivializationAt F V x
      ContDiffOn ℝ ∞ (fun y ↦
        ⟪t.symmₗ ℂ (e.symm y) u, t.symmₗ ℂ (e.symm y) v⟫_ℂ)
        (e.target ∩ e.symm ⁻¹' t.baseSet)) ∧
    (∀ u v : SmoothSections d F V, ⟪j u, j v⟫_ℂ = ∫ x, ⟪u.val x, v.val x⟫_ℂ ∂μ)

/-- The closure of the graph on smooth sections equals the adjoint graph. -/
def HasSelfAdjointClosure (j : SmoothSections d F V →ₗ[ℂ] H)
    (D : Module.End ℂ (SmoothSections d F V)) : Prop :=
  ∀ u v : H, (u, v) ∈ closure (Set.range (fun f ↦ (j f, j (D f)))) ↔
    ∀ f : SmoothSections d F V, ⟪j (D f), u⟫_ℂ = ⟪j f, v⟫_ℂ

def HasZetaDeterminant {S : Type*} [AddCommGroup S] [Module ℂ S]
    (D : Module.End ℂ S) (value : ℂ) : Prop :=
  Function.Bijective D ∧
  (∀ eig : ℝ, FiniteDimensional ℂ (D.eigenspace (eig : ℂ))) ∧
  ∃ (ζ : ℂ → ℂ) (ε R : ℝ), 0 < ε ∧ 0 < R ∧
    MeromorphicOn ζ {s | -ε < s.re} ∧ AnalyticAt ℂ ζ 0 ∧
    (∀ s : ℂ, R < s.re →
      HasSum (fun eig : {r : ℝ // r ≠ 0} ↦
        (Module.finrank ℂ (D.eigenspace (eig.val : ℂ)) : ℂ) *
          (eig.val : ℂ) ^ (-s)) (ζ s)) ∧
    value = Complex.exp (-deriv ζ 0)

theorem main :
    ∀ [T2Space M] [CompactSpace M] [IsManifold (𝓘(ℝ, Coordinates d)) ∞ M]
      [FiniteDimensional ℂ F] [MeasurableSpace M] [BorelSpace M] [CompleteSpace H],
      IsSmoothBundle d F V →
      ∀ (μ : Measure M) (j : SmoothSections d F V →ₗ[ℂ] H)
        (A B : Module.End ℂ (SmoothSections d F V)),
        IsL2Realization μ j →
        IsEllipticDifferential A → IsEllipticDifferential B →
        HasSelfAdjointClosure j A → HasSelfAdjointClosure j B →
        Commute A B →
        ∀ a b ab : ℂ, HasZetaDeterminant A a → HasZetaDeterminant B b →
          HasZetaDeterminant (A * B) ab → ab = a * b := by
  sorry

end OMA.S_mo_263086
