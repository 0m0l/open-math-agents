import Mathlib.Algebra.Homology.ShortComplex.ShortExact
import Mathlib.RepresentationTheory.Homological.GroupCohomology.Basic

/-!
# Modules with finitely generated cohomology

Source: David J. Benson and John Greenlees, *Modules with finitely generated
cohomology, and singularities of C*BG*, Conjecture 1.2,
https://doi.org/10.1016/j.jpaa.2024.107667.

In positive degrees, ordinary cohomology agrees with Tate cohomology.
By Definition 2.2 and Remark 2.7, vanishing in all positive degrees also
characterizes the no-cohomology objects of the stable module category.

In the stable category of modules over a finite group algebra, morphisms
are taken modulo maps through projectives and distinguished triangles
are induced by short exact sequences. Thick subcategories therefore
correspond to classes containing the projectives and closed under stable
retracts and the two-out-of-three property for short exact sequences.
See Benson, Iyengar, and Krause, *Module categories for finite group algebras*,
Section 2, https://arxiv.org/abs/1102.2621.
-/

namespace OMA.S_arxiv_2305_08580

open CategoryTheory
open scoped BigOperators

universe u

noncomputable section

variable {k G : Type u} [Field k] [Group G]

abbrev Cochain (M : Rep k G) (n : ℕ) := (Fin n → G) → M

def IsCocycle (M : Rep k G) (n : ℕ) (c : Cochain M n) : Prop :=
  inhomogeneousCochains.d M n c = 0

def IsCoboundary (M : Rep k G) (n : ℕ) (c : Cochain M n) : Prop :=
  match n with
  | 0 => c = 0
  | i + 1 => ∃ b : Cochain M i, inhomogeneousCochains.d M i b = c

/-- Left cup product of a scalar cochain and a cochain with coefficients
in `M`, written in total degree `n`. The scalar cochain uses the first
`n - j` arguments and their product acts on the value of the second cochain. -/
def cup (M : Rep k G) (n j : ℕ) (hj : j ≤ n)
    (a : (Fin (n - j) → G) → k) (b : Cochain M j) : Cochain M n :=
  fun x =>
    let firstArgs : Fin (n - j) → G := fun i => x ⟨i.val, by omega⟩
    let lastArgs : Fin j → G := fun i => x ⟨n - j + i.val, by omega⟩
    a firstArgs • M.ρ (List.ofFn firstArgs).prod (b lastArgs)

/-- Positive-degree cohomology is finitely generated over the ordinary
cohomology ring if finitely many homogeneous cocycles generate every
positive-degree cocycle, modulo coboundaries, by cup products. -/
def HasFiniteCohomologyGenerators (M : Rep k G) : Prop :=
  ∃ (m : ℕ) (degree : Fin m → ℕ) (gen : ∀ i, Cochain M (degree i)),
    (∀ i, 0 < degree i ∧ IsCocycle M (degree i) (gen i)) ∧
    ∀ (n : ℕ) (c : Cochain M n), 0 < n → IsCocycle M n c →
      ∃ a : ∀ i : Fin m, (Fin (n - degree i) → G) → k,
        (∀ i, IsCocycle (Rep.trivial k G k) (n - degree i) (a i)) ∧
        IsCoboundary M n
          (c - ∑ i : Fin m, if h : degree i ≤ n then cup M n (degree i) h (a i) (gen i) else 0)

def HasNoTateCohomology (M : Rep k G) : Prop :=
  ∀ (n : ℕ) (c : Cochain M n), 0 < n → IsCocycle M n c → IsCoboundary M n c

/-- A stable retract has splitting maps whose composite is the identity
modulo a map factoring through a projective representation. -/
def IsStableRetract (A B : Rep k G) : Prop :=
  ∃ (f : A ⟶ B) (g : B ⟶ A) (P : Rep k G) (_ : Projective P)
    (i : A ⟶ P) (j : P ⟶ A), (f ≫ g) - 𝟙 A = i ≫ j

def IsStableThickClass (T : Rep k G → Prop) : Prop :=
  (∀ P : Rep k G, Projective P → T P) ∧
  (∀ A B : Rep k G, IsStableRetract A B → T B → T A) ∧
  ∀ S : ShortComplex (Rep k G), S.ShortExact →
    ((T S.X₁ ∧ T S.X₂) → T S.X₃) ∧
    ((T S.X₁ ∧ T S.X₃) → T S.X₂) ∧
    ((T S.X₂ ∧ T S.X₃) → T S.X₁)

/-- For finite `G`, `Module.Finite k N` expresses finite generation
over the finite-dimensional group algebra `kG`. -/
def InGeneratedStableThickClass (M : Rep k G) : Prop :=
  ∀ T : Rep k G → Prop, IsStableThickClass T →
    (∀ N : Rep k G, Module.Finite k N → T N) →
    (∀ N : Rep k G, HasNoTateCohomology N → T N) →
    T M

theorem main :
    ∀ (p : ℕ), p.Prime → ∀ (k G : Type u) [Field k] [CharP k p] [Group G] [Finite G]
      (M : Rep k G), HasFiniteCohomologyGenerators M ↔ InGeneratedStableThickClass M := by
  sorry

end

end OMA.S_arxiv_2305_08580
