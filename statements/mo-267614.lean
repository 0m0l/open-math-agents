import Mathlib
/-! # Ring of invariants and Borel subgroup
https://mathoverflow.net/questions/267614

Over an arbitrary ground field we test algebraic invariance after scalar extension
on geometric points: an element of the original algebra is invariant when its
scalar extension is fixed. The groups are described by their base changes to
the algebraic closure; the assertion does not even need descent data for them.
Parabolicity is completeness of the homogeneous space in closed-projection form:
pull closed sets on the product back to closed right-coset-saturated sets upstairs.
Geometric Borels are the minimal parabolic subgroups.
-/
namespace OMA.S_mo_267614
abbrev MatrixGroup (k : Type) [Field k] (d : ℕ) := (Matrix (Fin d) (Fin d) k)ˣ
noncomputable def coords (k : Type) [Field k] (d : ℕ) : Subalgebra k (MatrixGroup k d → k) :=
  Algebra.adjoin k {f | ∃ i j : Fin d, f = (fun g => g.val i j) ∨ f = (fun g => g.inv i j)}
noncomputable def regular {k : Type} [Field k] {d : ℕ} (G : Subgroup (MatrixGroup k d)) : Subalgebra k (G → k) :=
  (coords k d).map (Pi.algHom k _ (fun g : G => Pi.evalAlgHom k _ g.val))
def parabolic {k : Type} [Field k] {d : ℕ} {G : Subgroup (MatrixGroup k d)} (B : Subgroup G) : Prop :=
  (∃ E : Set (regular G), ∀ g, g ∈ B ↔ ∀ f ∈ E, f.val g = 0) ∧
  ∀ (n : ℕ) (F : Set (MvPolynomial (Fin n) (regular G))),
    let Z := fun (g : G) (x : Fin n → k) => ∀ p ∈ F,
      MvPolynomial.eval₂ ((Pi.evalRingHom _ g).comp (regular G).val.toRingHom) x p = 0
    (∀ (g : G) (b : B) x, Z g x ↔ Z (g * b.val) x) →
    ∃ Q : Set (MvPolynomial (Fin n) k), ∀ x, (∃ g, Z g x) ↔ ∀ q ∈ Q, MvPolynomial.eval x q = 0
open scoped TensorProduct

theorem main : ∀ (k : Type) [Field k] (A : Type) [CommRing A] [Algebra k A],
    let K := AlgebraicClosure k
    let V := K ⊗[k] A
    ∀ (d : ℕ) (G : Subgroup (MatrixGroup K d)),
    (∃ E : Set (coords K d), ∀ g, g ∈ G ↔ ∀ f ∈ E, f.val g = 0) →
    IsDomain (regular G) → ∀ (B : Subgroup G), parabolic B →
    (∀ H : Subgroup G, parabolic H → H ≤ B → H = B) →
    ∀ (ρ : G →* (V ≃ₐ[K] V)),
    (∀ (v : V) (l : V →ₗ[K] K), (fun g => l (ρ g v)) ∈ regular G) →
    {a : A | ∀ g, ρ g ((1 : K) ⊗ₜ[k] a) = (1 : K) ⊗ₜ[k] a} =
    {a : A | ∀ b : B, ρ b.val ((1 : K) ⊗ₜ[k] a) = (1 : K) ⊗ₜ[k] a} := by sorry
end OMA.S_mo_267614
