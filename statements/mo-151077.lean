import Mathlib

/-!
# A single symmetric power and short stabilizer cosets for the Fano spaces

Source: https://mathoverflow.net/questions/151077 (Luke Oeding)
Credit: @asternberg

Let L be any linear space and G any linear group over ℂ. We use the
ordinary projective Zariski closure, tested by homogeneous equations
on nonzero representatives. The method does not require reductivity.
It works for the connected algebraic groups in the question.

In degree d, ann is a subspace of Sym^d(V*), the forms restricting
to zero on a given set. Its dual description uses the span of the
corresponding Veronese images. Choose letters from G generating it
as a monoid (generators and inverses, or simply all elements of G).

For all sufficiently large d, start with L and its annihilator. Append
one translate at a time, obtained by applying one letter to a translate
already chosen, whenever this strictly decreases the common annihilator.
The resulting list has at most 1 + dim ann(L) entries, in distinct cosets
modulo the stabilizer of L. Its words have length at most dim ann(L).
No search over the prospective subspaces U is needed to get the list.

This single finite list works for ALL U of ALL dimensions. Restrict
its common forms to U. Vanishing identically is necessary and sufficient.
This is finite linear algebra in symmetric powers. The initial degree
can be taken at least the degrees of homogeneous defining generators.
-/

namespace OMA.S_mo_151077
open MvPolynomial
noncomputable section
abbrev V (n : ℕ) := Fin n → ℂ
abbrev GroupV (n : ℕ) := V n ≃ₗ[ℂ] V n
abbrev Poly (n : ℕ) := MvPolynomial (Fin n) ℂ
abbrev Form (n d : ℕ) := ↥(homogeneousSubmodule (Fin n) ℂ d)
variable {n : ℕ}

def ann (d : ℕ) (S : Set (V n)) : Submodule ℂ (Form n d) where
  carrier := {f | ∀ x ∈ S, eval x f.val = 0}
  zero_mem' := by simp
  add_mem' := by
    intro f g hf hg x hx
    simp only [Submodule.coe_add,map_add,hf x hx,hg x hx,add_zero]
  smul_mem' := by
    intro a f hf x hx
    change eval x (a • (f.val : Poly n)) = 0
    rw [Algebra.smul_def,map_mul,hf x hx,mul_zero]

def contained (S U : Set (V n)) :=
  ∀ x ∈ U, x ≠ 0 → ∀ d : ℕ, ∀ p : Poly n, p.IsHomogeneous d →
    (∀ y ∈ S, eval y p = 0) → eval x p = 0

variable {G : Subgroup (GroupV n)}
def plane (L : Submodule ℂ (V n)) (g : G) : Set (V n) :=
  {y | ∃ x ∈ L, g.val x = y}
def sweep (L : Submodule ℂ (V n)) (F : Set G) : Set (V n) :=
  {y | ∃ g ∈ F, y ∈ plane L g}
def cost (L : Submodule ℂ (V n)) (d : ℕ) := Module.finrank ℂ (ann d (L:Set (V n)))
def word (S : Set G) (g : G) (m : ℕ) :=
  ∃ w : List G, (∀ a ∈ w, a ∈ S) ∧ w.prod = g ∧ w.length ≤ m
def finished (L : Submodule ℂ (V n)) (S : Set G) (d : ℕ) (F : Finset G) :=
  ∀ a ∈ S, ∀ g ∈ F, ann d (sweep L (F:Set G)) ≤ ann d (plane L (a*g))

theorem main :
    ∀ (n : ℕ) (G : Subgroup (GroupV n)) (L : Submodule ℂ (V n)),
    ∃ D : ℕ, 0 < D ∧ ∀ d ≥ D,
    ∀ S : Set G, (∀ g, ∃ m, word S g m) →
    (∃ F : Finset G, 1 ∈ F ∧ finished L S d F ∧
      (∀ g ∈ F, ∀ h ∈ F, plane L g = plane L h → g = h) ∧
      (∀ g ∈ F, word S g (cost L d)) ∧
      F.card + Module.finrank ℂ (ann d (sweep L (F:Set G))) ≤ cost L d + 1) ∧
    ∀ F : Finset G, 1 ∈ F → finished L S d F →
      ∀ U : Submodule ℂ (V n),
      contained (sweep L (Set.univ : Set G)) (U:Set (V n)) ↔
        ann d (sweep L (F:Set G)) ≤ ann d (U:Set (V n)) := by
  sorry
end
end OMA.S_mo_151077
