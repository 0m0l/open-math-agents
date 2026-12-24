import Mathlib

namespace OMA.S_mo_371161
open scoped Manifold ContDiff
open Topology

abbrev E (n : ℕ) := Fin n → ℂ

/-- Four times the Levi form on the diagonal, written using real derivatives. -/
noncomputable def leviQuad {n : ℕ} (φ : E n → ℝ) (z v : E n) : ℝ :=
  fderiv ℝ (fderiv ℝ φ) z v v +
  fderiv ℝ (fderiv ℝ φ) z (Complex.I • v) (Complex.I • v)

/-- Local potential characterization on a complex manifold. The potentials are
smooth and strictly plurisubharmonic near each center. Their Levi forms agree
on overlaps after the coordinate change (diagonal equality suffices by
polarization), so they define a global positive closed (1,1)-form. -/
def HasKahlerMetric (n : ℕ) (M : Type) [TopologicalSpace M] [ChartedSpace (E n) M] : Prop :=
  ∃ (U : M → Set M) (φ : M → E n → ℝ),
    (∀ x, IsOpen (U x) ∧ x ∈ U x ∧ U x ⊆ (chartAt (E n) x).source) ∧
    (∀ x, ∀ p ∈ U x, ∀ k : ℕ, ContDiffAt ℝ k (φ x) (chartAt (E n) x p)) ∧
    (∀ x, ∀ p ∈ U x, ∀ v : E n, v ≠ 0 → 0 < leviQuad (φ x) (chartAt (E n) x p) v) ∧
    (∀ x y, ∀ p ∈ U x, p ∈ U y → ∀ v : E n,
      leviQuad (φ x) (chartAt (E n) x p) v =
      leviQuad (φ y) (chartAt (E n) y p)
        (fderiv ℂ (fun z => chartAt (E n) y ((chartAt (E n) x).symm z))
          (chartAt (E n) x p) v))

/-- A presentation with one nonidentity relator, up to group isomorphism. -/
def OneRelator (G : Type) [Group G] : Prop :=
  ∃ (A : Type) (r : FreeGroup A), r ≠ 1 ∧ Nonempty (PresentedGroup {r} ≃* G)

/-- Holomorphic embedding into projective space via homogeneous representatives.
Minors separate points. Local affine ratios are analytic with injective derivative.
Compactness makes this an embedding. Projectivity characterizes algebraicity
for compact Kähler manifolds. -/
def ProjectiveComplex (n : ℕ) (M : Type) [TopologicalSpace M] [ChartedSpace (E n) M] : Prop :=
  ∃ (N : ℕ) (s : M → E (N+1)),
    (∀ x y, (∀ i j, s x i * s y j = s y i * s x j) → x = y) ∧
    ∀ x : M, ∃ i : Fin (N+1), (∀ᶠ y in 𝓝 x, s y i ≠ 0) ∧
      let c := chartAt (E n) x
      let r := fun z : E n => fun j => s (c.symm z) j / s (c.symm z) i
      AnalyticAt ℂ r (c x) ∧ Function.Injective (fderiv ℂ r (c x))

/-- Disk homotopy lifting in all dimensions, including zero. -/
def SerreMap {M B : Type} [TopologicalSpace M] [TopologicalSpace B] (p : M → B) : Prop :=
  Continuous p ∧ ∀ k : ℕ,
    let D := ↥(Metric.closedBall (0 : EuclideanSpace ℝ (Fin k)) 1)
    ∀ (f : D → M) (H : D × unitInterval → B),
      Continuous f → Continuous H → (∀ z, H (z, 0) = p (f z)) →
      ∃ L : D × unitInterval → M, Continuous L ∧
        (∀ z, L (z, 0) = f z) ∧ ∀ w, p (L w) = H w

/-- Real dimension m. Any CW subspace, including the whole space, is allowed.
No connectivity of the base or surjectivity is specified in the question. -/
def PrimitiveSpace (m : ℕ) (M : Type) [TopologicalSpace M] : Prop :=
  ¬ ∃ (B : Type) (_ : TopologicalSpace B) (_ : T2Space B) (S : Set B)
      (c : CWComplex S) (d : ℕ), 0 < d ∧ d < m ∧ Nonempty (c.cell d) ∧
      (∀ j, d < j → IsEmpty (c.cell j)) ∧ ∃ p : M → S, SerreMap p

def RealizedBy (G : Type) [Group G]
    (P : ∀ (n : ℕ) (M : Type) [TopologicalSpace M] [ChartedSpace (E n) M], Prop) : Prop :=
  ∃ (n : ℕ) (M : Type) (_ : TopologicalSpace M) (_ : T2Space M)
    (_ : CompactSpace M) (_ : ConnectedSpace M) (_ : ChartedSpace (E n) M)
    (_ : IsManifold 𝓘(ℂ, E n) ω M) (x : M),
    HasKahlerMetric n M ∧ Nonempty (FundamentalGroup M x ≃* G) ∧ P n M

def KahlerGroup (G : Type) [Group G] : Prop :=
  RealizedBy G (fun n M _ _ => HasKahlerMetric n M)

def RequestedRealization (G : Type) [Group G] : Prop :=
  RealizedBy G (fun n M _ _ => PrimitiveSpace (2*n) M ∧ ¬ ProjectiveComplex n M)

/-- Does either universal assertion hold? A disproof refutes both. -/
theorem main :
    (∀ (G : Type) [Group G], KahlerGroup G → RequestedRealization G) ∨
    (∀ (G : Type) [Group G], KahlerGroup G → OneRelator G → RequestedRealization G) := by sorry

end OMA.S_mo_371161
