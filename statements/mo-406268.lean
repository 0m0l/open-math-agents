import Mathlib.Topology.Homeomorph.Defs
import Mathlib.Logic.Function.Iterate

/-!
Independent question about genuine combinatorial symmetries, not formal
permutations of gluing equations. They do give knot symmetries.
T is the disjoint union of the ideal tetrahedra, q the gluing map onto
the complement M. A simplicial permutation has finite order because it
permutes the finitely many ordered tetrahedra. Distinct flags have distinct
interior test points after gluing (use barycentric coordinates 1,2,3,4
divided by 10, ordered by the flag).

Background theorems for a finite-volume hyperbolic knot complement:
equivariant geometrization conjugates a periodic PL action to an isometric
one. Mostow uniqueness makes a homotopically trivial isometry trivial.
Meridian recognition (Gordon–Luecke) and solid torus filling realize
complement homeomorphisms by symmetries of the pair up to isotopy.
K indexes those pair symmetries, realizes is restriction up to isotopy,
trivial means isotopic to the identity. Only functoriality of restriction
and conjugation on homotopy classes is required in addition.
-/
namespace OMA.S_mo_406268


theorem main :
    ∀ {T M F K : Type} [TopologicalSpace T] [TopologicalSpace M]
      (q : T → M), Topology.IsQuotientMap q →
    ∀ (a : T ≃ₜ T), (∀ x y, q x = q y ↔ q (a x) = q (a y)) →
    ∀ n : Nat, 0 < n → (∀ x, (⇑a)^[n] x = x) →
    ∀ (flag : F → T), Function.Injective (q ∘ flag) →
    ∀ i j, i ≠ j → a (flag i) = flag j →
    ∀ (pl iso null : (M ≃ₜ M) → Prop)
      (realizes : K → (M ≃ₜ M) → Prop) (trivial : K → Prop),
    (∀ g : M ≃ₜ M, (∀ x, g (q x) = q (a x)) → pl g) →
    (∀ g : M ≃ₜ M, pl g → (∃ m : Nat, 0 < m ∧ ∀ y, (⇑g)^[m] y = y) →
      ∃ b h : M ≃ₜ M, iso h ∧ ∀ y, b (g y) = h (b y)) →
    (∀ g b h : M ≃ₜ M, null g → (∀ y, b (g y) = h (b y)) → null h) →
    (∀ h : M ≃ₜ M, iso h → null h → ∀ y, h y = y) →
    (∀ g, ∃ k, realizes k g) →
    (∀ k g, realizes k g → trivial k → null g) →
    ∃ (g : M ≃ₜ M) (k : K), (∀ x, g (q x) = q (a x)) ∧
      (∀ y, (⇑g)^[n] y = y) ∧ ¬ null g ∧ realizes k g ∧ ¬ trivial k := by
  sorry

end OMA.S_mo_406268
