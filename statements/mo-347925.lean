import Mathlib

/-!
# Unitary representations of Kähler groups deformable to one another as complex representations

Source: https://mathoverflow.net/questions/347925
Credit: @qadmium
The question uses the ordinary analytic topology, as in the second revision.
Representations sit in the product of matrix spaces without taking a quotient.
Evaluation on a finite generating set gives the same topology: every other
evaluation is a word in those entries and their inverses on GL. See
https://arxiv.org/pdf/1412.5668#page=2 §2. Two connected subsets that meet
one connected component are contained in it, so one point from each suffices.
-/

namespace OMA.S_mo_347925

open scoped ContDiff

abbrev Coordinate (n : ℕ) := Fin n → ℂ
abbrev Atlas (n : ℕ) (X : Type) [TopologicalSpace X] :=
  X → OpenPartialHomeomorph X (Coordinate n)
abbrev RealTwoForm (n : ℕ) :=
  ContinuousAlternatingMap ℝ (Coordinate n) ℝ (Fin 2)

variable {n : ℕ} {X : Type} [TopologicalSpace X]

def ComplexAtlas (A : Atlas n X) : Prop :=
  (∀ a, a ∈ (A a).source) ∧
    ∀ a b x, x ∈ (A a).source → x ∈ (A b).source →
      DifferentiableAt ℂ (fun u => A b ((A a).symm u)) (A a x)

def HasKahlerForm (B : Atlas n X) : Prop :=
  ∃ F : X → Coordinate n → RealTwoForm n,
    (∀ a, ContDiffOn ℝ ∞ (F a) (B a).target) ∧
    (∀ a b x, x ∈ (B a).source → x ∈ (B b).source →
      let T := fun u => B b ((B a).symm u)
      F a (B a x) = (F b (B b x)).compContinuousLinearMap (fderiv ℝ T (B a x))) ∧
    ∀ a, ∀ u ∈ (B a).target,
      extDeriv (F a) u = 0 ∧
      (∀ v w, F a u ![Complex.I • v, Complex.I • w] = F a u ![v, w]) ∧
      ∀ v, v ≠ 0 → 0 < F a u ![v, Complex.I • v]

abbrev Rep (Γ : Type) (r : ℕ) := Γ → Matrix (Fin r) (Fin r) ℂ

def LinearReps (Γ : Type) [Group Γ] (r : ℕ) : Set (Rep Γ r) :=
  {ρ | ρ 1 = 1 ∧ (∀ a b, ρ (a * b) = ρ a * ρ b) ∧ ∀ a, (ρ a).det ≠ 0}

def UnitaryReps (Γ : Type) [Group Γ] (r : ℕ) : Set (Rep Γ r) :=
  {ρ ∈ LinearReps Γ r | ∀ g, (ρ g).conjTranspose * ρ g = 1}

theorem main :
    ∃ (d : ℕ) (M : Type) (_ : TopologicalSpace M) (_ : T2Space M)
      (_ : SecondCountableTopology M) (_ : CompactSpace M) (_ : ConnectedSpace M)
      (A : Atlas d M) (x : M) (r : ℕ),
      ComplexAtlas A ∧ HasKahlerForm A ∧
      ∃ ρ σ : Rep (FundamentalGroup M x) r,
        ρ ∈ UnitaryReps (FundamentalGroup M x) r ∧
        σ ∈ UnitaryReps (FundamentalGroup M x) r ∧
        σ ∉ connectedComponentIn (UnitaryReps (FundamentalGroup M x) r) ρ ∧
        σ ∈ connectedComponentIn (LinearReps (FundamentalGroup M x) r) ρ := by
  sorry

end OMA.S_mo_347925
