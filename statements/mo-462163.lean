import Mathlib

/-!
# On the conditions for Artin-Schelter Gorenstein algebras

Source: https://mathoverflow.net/questions/462163
Credit: @qadmium
Conventions: Use graded injective dimension and M[l]ⱼ = Mⱼ₊ₗ (Rigal–Zadunaisky, arXiv:1902.07675, §§2.1, 2.6). Only A₀ = k and nonnegative grading are imposed. In a minimal graded injective resolution, each kernel meets every nonzero graded cyclic submodule. Thus each differential kills every shift of the simple module k, and the homogeneous socles compute graded Ext. A single one-dimensional piece in degree −l automatically has the trivial action of A in positive degrees.
-/

namespace OMA.S_mo_462163

variable {k A : Type} [Field k] [Ring A] [Algebra k A]

structure GrModule (𝒜 : ℤ → Submodule k A) where
  V : ModuleCat.{0} A
  part : ℤ → AddSubgroup V
  decomp : DirectSum.Decomposition part
  action : SetLike.GradedSMul 𝒜 part

variable {𝒜 : ℤ → Submodule k A}

def DegreeZero (M N : GrModule 𝒜) (f : M.V →ₗ[A] N.V) : Prop :=
  ∀ j, ∀ x ∈ M.part j, f x ∈ N.part j

def GrInjective (I : GrModule 𝒜) : Prop :=
  ∀ (M N : GrModule 𝒜) (u : M.V →ₗ[A] N.V) (f : M.V →ₗ[A] I.V),
    DegreeZero M N u → Function.Injective u →
    DegreeZero M I f →
    ∃ g : N.V →ₗ[A] I.V, DegreeZero N I g ∧ g.comp u = f

structure MinimalResolution (𝒜 : ℤ → Submodule k A) where
  I : ℕ → GrModule 𝒜
  inj : ∀ i, GrInjective (I i)
  start : A →ₗ[A] (I 0).V
  mono : Function.Injective start
  start_gr : ∀ j, ∀ x ∈ 𝒜 j, start x ∈ (I 0).part j
  δ : ∀ i, (I i).V →ₗ[A] (I (i + 1)).V
  graded : ∀ i, DegreeZero (I i) (I (i + 1)) (δ i)
  exact₀ : LinearMap.range start = LinearMap.ker (δ 0)
  exact' : ∀ i, LinearMap.range (δ i) = LinearMap.ker (δ (i + 1))
  essential : ∀ i j, ∀ x ∈ (I i).part j, x ≠ 0 →
    ∃ a : A, a • x ≠ 0 ∧ δ i (a • x) = 0

def InSocle (M : GrModule 𝒜) (j : ℤ) (x : M.V) : Prop :=
  x ∈ M.part j ∧ ∀ n : ℤ, 0 < n → ∀ a ∈ 𝒜 n, a • x = 0

def ExtPattern (E : MinimalResolution 𝒜) (d : ℕ) (l : ℤ) : Prop :=
  (∀ i j, i ≠ d ∨ j ≠ -l → ∀ x, InSocle (E.I i) j x → x = 0) ∧
  ∃ x, InSocle (E.I d) (-l) x ∧ x ≠ 0 ∧
    ∀ y, InSocle (E.I d) (-l) y → ∃ c : k, y = algebraMap k A c • x

def HasLength (E : MinimalResolution 𝒜) (d : ℕ) : Prop :=
  Nontrivial (E.I d).V ∧ ∀ i, d < i → Subsingleton (E.I i).V

def opposite (𝒜 : ℤ → Submodule k A) (j : ℤ) : Submodule k Aᵐᵒᵖ :=
  (𝒜 j).comap (MulOpposite.opLinearEquiv k (M := A)).symm.toLinearMap

theorem main :
    ∀ (k A : Type) [Field k] [Ring A] [Nontrivial A] [Algebra k A]
      (𝒜 : ℤ → Submodule k A) [GradedAlgebra 𝒜],
      (∀ j, j < 0 → 𝒜 j = ⊥) → 𝒜 0 = LinearMap.range (Algebra.linearMap k A) →
      ∀ (d : ℕ) (l : ℤ) (L : MinimalResolution 𝒜) (R : MinimalResolution (opposite 𝒜)),
        ExtPattern L d l → ExtPattern R d l → HasLength L d ∧ HasLength R d := by
  sorry

end OMA.S_mo_462163
