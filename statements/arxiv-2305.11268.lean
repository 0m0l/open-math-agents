import Mathlib

/-!
# Concordance to Boundary Links and the Solvable Filtration: Derived Series and Metabolic Forms

Source: https://arxiv.org/abs/2305.11268
(Christopher W. Davis, Shelly Harvey, and JungHwan Park, "Concordance to boundary links and the
solvable filtration": the remark on the derived series `G^{(0)} = G`, `G^{(n+1)} = [G^{(n)}, G^{(n)}]`
in Section 2, and the algebraic metabolic linking-form properties underlying Theorem
`thm: metabolic C-cplx implies 0.5-sol` and Proposition `prop: metabolic implies 0.5 solvable`.)

Conventions mapped to Mathlib:
- The derived series is defined recursively using Mathlib's subgroup commutator `⁅H, H⁆` (from
  `open scoped commutatorElement`).
- A metabolic symmetric bilinear form over a field `K` (or `ℝ`) is a nondegenerate symmetric
  bilinear map `B : V →ₗ[K] V →ₗ[K] K` on a `2 * g`-dimensional space `V` admitting a submodule
  `L ≤ V` of dimension `g` with `∀ x ∈ L, ∀ y ∈ L, B x y = 0`.
- An explicit hyperbolic metabolic form on `Fin (2 * g) → ℝ` is constructed to witness both
  nondegeneracy and the existence of a `g`-dimensional metabolizer.

Not stated:
- Links, C-complexes, fusion surfaces, Seifert forms, Blanchfield pairings, 4-dimensional
  `n`-solutions, `n`-solve-equivalence, Theorem `thm: n=0`, Theorem `thm: main`, and Theorem
  `thm: HBL = BL`.

Credit: @yhay81
-/

namespace OMA.S_arxiv_2305_11268

def derived {G : Type} [Group G] : ℕ → Subgroup G
  | 0 => ⊤
  | n + 1 => ⁅derived (G := G) n, derived (G := G) n⁆

def hypForm (g : ℕ) : (Fin (2 * g) → ℝ) →ₗ[ℝ] (Fin (2 * g) → ℝ) →ₗ[ℝ] ℝ where
  toFun x :=
    { toFun := fun y =>
        ∑ i : Fin g,
          (x ⟨2 * i.val, by omega⟩ * y ⟨2 * i.val + 1, by omega⟩ +
           x ⟨2 * i.val + 1, by omega⟩ * y ⟨2 * i.val, by omega⟩)
      map_add' := fun y₁ y₂ => by
        simp only [Pi.add_apply, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun i _ => by ring
      map_smul' := fun c y => by
        simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
        exact Finset.sum_congr rfl fun i _ => by ring }
  map_add' x₁ x₂ := by
    apply LinearMap.ext; intro y
    simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.add_apply, Pi.add_apply,
      ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring
  map_smul' c x := by
    apply LinearMap.ext; intro y
    simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.smul_apply, Pi.smul_apply,
      smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by ring

def MainClaim : Prop :=
  (∀ (G : Type) [Group G],
    (∀ n : ℕ, (derived (G := G) n).Normal) ∧
    (∀ n : ℕ, derived (G := G) (n + 1) ≤ derived (G := G) n) ∧
    (∀ (m n : ℕ), m ≤ n → derived (G := G) n ≤ derived (G := G) m) ∧
    (∀ (e : G ≃* G) (n : ℕ), (derived (G := G) n).map e.toMonoidHom = derived (G := G) n) ∧
    (∀ (H : Type) [Group H] (f : G →* H) (n : ℕ),
      (derived (G := G) n).map f ≤ derived (G := H) n)) ∧
  (∀ (G : Type) [CommGroup G], derived (G := G) 1 = ⊥) ∧
  (∀ (K : Type) [Field K] (V : Type) [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    (g : ℕ) (B : V →ₗ[K] V →ₗ[K] K) (L : Submodule K V),
    Module.finrank K V = 2 * g →
    (∀ x y : V, B x y = B y x) →
    (∀ x : V, (∀ y : V, B x y = 0) → x = 0) →
    (∀ x ∈ L, ∀ y ∈ L, B x y = 0) →
    Module.finrank K L = g →
    (∀ v : V, (∀ w ∈ L, B v w = 0) ↔ v ∈ L) ∧
    (∀ P : Submodule K V, (∀ x ∈ P, x ≠ 0 → B x x ≠ 0) → Module.finrank K P ≤ g)) ∧
  (∀ (g : ℕ),
    (∀ x y : Fin (2 * g) → ℝ, hypForm g x y = hypForm g y x) ∧
    (∀ x : Fin (2 * g) → ℝ, (∀ y : Fin (2 * g) → ℝ, hypForm g x y = 0) → x = 0) ∧
    ∃ L : Submodule ℝ (Fin (2 * g) → ℝ),
      (∀ x ∈ L, ∀ y ∈ L, hypForm g x y = 0) ∧ Module.finrank ℝ L = g)

theorem main : MainClaim := by sorry

end OMA.S_arxiv_2305_11268
