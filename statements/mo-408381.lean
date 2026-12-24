import Mathlib

/-!
# Local horospherical product for a real split element

Source: https://mathoverflow.net/questions/408381
Credit: @dzako

In the special linear group the statement treats every positive diagonal
element, including repeated entries. Convergence is taken in the ordinary
matrix topology. The three arrays record the entries belonging to the
centralizer and to the forward and backward contracting subgroups. The
ambient product chart and its inverse are real analytic. The product
restricts to determinant one.

The positive generalization uses exponential coordinates in a basis in
which conjugation has positive real eigenvalues. The eigenvalues less
than one contract forward for the convention in the question. An
arbitrary maximal torus need not satisfy this hypothesis. The quarter
turn in the maximal rotation circle of the real special linear group
in dimension two is a counterexample.

Paul Levy gave the split-root argument and the compact obstruction in
https://mathoverflow.net/questions/408381#comment1049384_408381 .
-/
noncomputable section
namespace OMA.S_mo_408381
open Filter Topology Set
open scoped ContDiff
variable {ι : Type*} [Fintype ι]

abbrev V (ι : Type*) := ι → ℝ

structure Coordinates (ι G : Type*) [Fintype ι] [Group G] [TopologicalSpace G] where
  exp : V ι → G
  log : G → V ι
  exp_zero : exp 0=1
  log_one : log 1=0
  exp_cont : ContinuousAt exp 0
  log_cont : ContinuousAt log 1
  log_exp : ∀ᶠ x in 𝓝 0, log (exp x)=x
  exp_log : ∀ᶠ g in 𝓝 1, exp (log g)=g
  smooth_mul : ContDiffAt ℝ ω (fun xy : V ι × V ι => log (exp xy.1 * exp xy.2)) (0,0)

def project (p : ι → Prop) [DecidablePred p] : V ι →L[ℝ] V ι :=
  ContinuousLinearMap.pi fun i => if p i then ContinuousLinearMap.proj i else 0
end OMA.S_mo_408381
end

noncomputable section
namespace OMA.S_mo_408381
open Filter Topology Set
open scoped ContDiff
variable {ι : Type*} [Fintype ι]

def centerP (r : ι → ℝ) := project (fun i => r i=1)

def plusP (r : ι → ℝ) := project (fun i => r i<1)

def minusP (r : ι → ℝ) := project (fun i => 1<r i)

def LocalAnalyticInverse (F : V ι → V ι) : Prop :=
  F 0=0 ∧ ContDiffAt ℝ ω F 0 ∧ ∃ g : V ι → V ι,
    g 0=0 ∧ ContDiffAt ℝ ω g 0 ∧ (∀ᶠ x in 𝓝 0, g (F x)=x) ∧ (∀ᶠ y in 𝓝 0, F (g y)=y)
end OMA.S_mo_408381
end

noncomputable section
namespace OMA.S_mo_408381
open Filter Topology Set
variable {ι : Type*} [Fintype ι] {G : Type*} [Group G] [TopologicalSpace G]

def scales (a : G) (c : Coordinates ι G) (r : ι → ℝ) : Prop :=
  ∀ x : V ι, a⁻¹ * c.exp x * a = c.exp (fun i => r i * x i)

def contractedBy (a g : G) : Prop := Tendsto (fun n : ℕ => (a^n)⁻¹*g*a^n) atTop (𝓝 1)
end OMA.S_mo_408381
end

noncomputable section
namespace OMA.S_mo_408381
open Filter Topology Set
open scoped ContDiff
variable {ι : Type*} [Fintype ι] {G : Type*} [Group G] [TopologicalSpace G] [ContinuousMul G]

def groupProduct (c : Coordinates ι G) (r : ι → ℝ) (x : V ι) :=
  c.exp (centerP r x) * c.exp (plusP r x) * c.exp (minusP r x)

def SplitConclusion (c : Coordinates ι G) (a : G) (r : ι → ℝ) : Prop :=
  LocalAnalyticInverse (fun x => c.log (groupProduct c r x)) ∧
  (∀ x, Commute a (c.exp (centerP r x)) ∧ contractedBy a (c.exp (plusP r x)) ∧
    contractedBy a⁻¹ (c.exp (minusP r x))) ∧
  ∀ᶠ g in 𝓝 (1:G), ∃ x, groupProduct c r x = g
end OMA.S_mo_408381
end

noncomputable section
namespace OMA.S_mo_408381
open Matrix Filter Topology Set
open scoped ContDiff
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

abbrev Mat (ι : Type*) := Matrix ι ι ℝ

def offset (x : V (ι × ι)) : Mat ι := 1 + Matrix.of (fun i j => x (i,j))

def entries (A : Mat ι) : V (ι × ι) := fun ij => (A-1) ij.1 ij.2

def ratios (d : ι → ℝ) (ij : ι × ι) : ℝ := d ij.2 / d ij.1

def matrixProduct (d : ι → ℝ) (x : V (ι × ι)) : Mat ι :=
  offset (centerP (ratios d) x) * offset (plusP (ratios d) x) * offset (minusP (ratios d) x)
end OMA.S_mo_408381
end

noncomputable section
namespace OMA.S_mo_408381
open Matrix Filter Topology Set
open scoped ContDiff
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

abbrev SL (ι : Type*) [Fintype ι] [DecidableEq ι] := SpecialLinearGroup ι ℝ

def slContracts (a u : SL ι) : Prop :=
  Tendsto (fun n : ℕ => (((a^n)⁻¹*u*a^n).1 : Mat ι)) atTop (𝓝 1)

def MatrixConclusion (d : ι → ℝ) (a : SL ι) : Prop :=
  LocalAnalyticInverse (fun x => entries (matrixProduct d x)) ∧
  (∀ g : SL ι, (Commute a g ↔ centerP (ratios d) (entries g.1)=entries g.1) ∧
    (slContracts a g ↔ plusP (ratios d) (entries g.1)=entries g.1) ∧
    (slContracts a⁻¹ g ↔ minusP (ratios d) (entries g.1)=entries g.1)) ∧
  ∃ W ∈ 𝓝 (1:Mat ι), ∀ g : SL ι, g.1 ∈ W →
    ∃ z p m : SL ι, Commute a z ∧ slContracts a p ∧ slContracts a⁻¹ m ∧ g=z*p*m
end OMA.S_mo_408381
end

noncomputable section
namespace OMA.S_mo_408381
open Filter Topology Matrix

abbrev G := SpecialLinearGroup (Fin 2) ℝ

abbrev M := Matrix (Fin 2) (Fin 2) ℝ

def rotation : G := ⟨!![0,-1;1,0],by norm_num [det_fin_two_of]⟩
end OMA.S_mo_408381
end

noncomputable section
namespace OMA.S_mo_408381
open Filter Topology Matrix Set

def contracts (a g : G) : Prop :=
  Tendsto (fun n : ℕ => (((a^n)⁻¹*g*a^n).1 : M)) atTop (𝓝 (1:M))

def productNear (a : G) : Prop :=
  ∃ V ∈ 𝓝 (1:M), ∀ g : G, g.1 ∈ V →
    ∃ z p m : G, z*a=a*z ∧ contracts a p ∧ contracts a⁻¹ m ∧ g=z*p*m
end OMA.S_mo_408381
end

namespace OMA.S_mo_408381
open Matrix Filter Topology Set
theorem main :
    (∀ (ι : Type*) [Fintype ι] [DecidableEq ι] (d : ι → ℝ), (∀ i, 0 < d i) →
      ∀ a : SL ι, a.1 = diagonal d → MatrixConclusion d a) ∧
    (∀ (ι K : Type*) [Fintype ι] [Group K] [TopologicalSpace K] [IsTopologicalGroup K]
      (c : Coordinates ι K) (a : K) (r : ι → ℝ), (∀ i, 0 < r i) →
      scales a c r → SplitConclusion c a r) ∧
    (∃ R : Circle →* G, Function.Injective R ∧ Continuous (fun q => (R q).1) ∧
      rotation ∈ R.range ∧ (∀ H : Subgroup G, R.range ≤ H →
        (∀ x ∈ H, ∀ y ∈ H, Commute x y) → H = R.range) ∧ ¬productNear rotation) := by
  sorry
end OMA.S_mo_408381
