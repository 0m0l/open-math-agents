import Mathlib

/-!
# Residue Sequence in Logarithmic TC: Replete Bar Construction and Weight Fibers

Source: https://arxiv.org/abs/2506.14545
(Tommy Lundemo, "On the residue sequence in Logarithmic Topological Cyclic Homology":
Section 3, the replete bar construction pullback `B^{rep}(M)`, the levelwise isomorphism
`eq:repiso` (`M ⊕ B_q M^{gp} ≅ B^{rep}_q(M)`), the commuting diagram `eq:repsquare`, and
the weight-`j` fibers of `B^{cyc}(ℕ) → B^{rep}(ℕ) → B^{cyc}(ℤ)`.)

Conventions mapped to Mathlib:
- Given a commutative monoid `M`, a commutative group `G`, and a monoid homomorphism
  `γ : M →* G` (modeling the group completion `M → M^{gp}`), we define:
  - `cycBar q M := Fin (q + 1) → M` with augmentation `aug (m) = ∏ i, m i`,
  - `repBar q γ := {p : M × (Fin (q + 1) → G) // γ p.1 = ∏ i, p.2 i}` (the pullback in
    Section 3 of the augmentation `B^{cyc}_q(G) → G` along `γ`).
- We formalize the explicit levelwise monoid isomorphism `eq:repiso`:
  `M × (Fin q → G) ≃* repBar q γ`, sending
  `(m, g₁, ..., g_q) ↦ (m, γ(m) * (∏ i, g_i)⁻¹, g₁, ..., g_q)`.
- We formalize the commuting diagram `eq:repsquare`, injectivity of both horizontal maps
  when `γ` is injective, preservation of the augmentation under cyclic rotation
  `Fin (q + 1)` on `cycBar` and `repBar`, and for `M = ℕ` (`γ = Int.ofNat`):
  the weight-`0` fiber of `B^{cyc}_q(ℕ)` is a singleton whereas the weight-`0` fiber of
  `B^{rep}_q(ℕ)` is equivalent to `Fin q → ℤ`, and for any `j : ℕ`, the weight-`j` fiber
  of `B^{cyc}_q(ℕ)` has cardinality `Nat.choose (j + q) q`.

Not stated:
- Cyclotomic spectra, `THH`, `TC`, graded cyclotomic bar realizations, `S^1`-homotopy
  orbits/fixed points, the residue equivalence (Theorem `thm:mainthmspec`), and Rognes'
  conjecture relating logarithmic `TC` to localization sequences in algebraic `K`-theory.

Credit: @yhay81
-/

namespace OMA.S_arxiv_2506_14545

def cycAug {M : Type} [CommMonoid M] (q : ℕ) (m : Fin (q + 1) → M) : M :=
  ∏ i : Fin (q + 1), m i

def repBar {M G : Type} [CommMonoid M] [CommGroup G] (q : ℕ) (γ : M →* G) :
    Submonoid (M × (Fin (q + 1) → G)) where
  carrier := {p | γ p.1 = ∏ i : Fin (q + 1), p.2 i}
  one_mem' := by simp
  mul_mem' := fun ha hb => by
    change γ (_ * _) = ∏ i, _ * _
    rw [map_mul, ha, hb, Finset.prod_mul_distrib]

def cycToRep {M G : Type} [CommMonoid M] [CommGroup G] (q : ℕ) (γ : M →* G) :
    (Fin (q + 1) → M) →* repBar q γ where
  toFun m := ⟨(cycAug q m, fun i => γ (m i)), by
    change γ (∏ i, m i) = ∏ i, γ (m i)
    exact map_prod γ m Finset.univ⟩
  map_one' := by ext <;> simp [cycAug]
  map_mul' m₁ m₂ := by
    ext
    · simp [cycAug, Finset.prod_mul_distrib]
    · simp [map_mul]

def repToCyc {M G : Type} [CommMonoid M] [CommGroup G] (q : ℕ) (γ : M →* G) :
    repBar q γ →* (Fin (q + 1) → G) where
  toFun p := p.1.2
  map_one' := rfl
  map_mul' _ _ := rfl

def repIsoMap {M G : Type} [CommMonoid M] [CommGroup G] (q : ℕ) (γ : M →* G)
    (x : M × (Fin q → G)) : repBar q γ :=
  ⟨(x.1, Fin.cons (γ x.1 * (∏ i : Fin q, x.2 i)⁻¹) x.2), by
    change γ x.1 = ∏ i : Fin (q + 1), Fin.cons (γ x.1 * (∏ j : Fin q, x.2 j)⁻¹) x.2 i
    rw [Fin.prod_univ_succ]
    simp only [Fin.cons_zero, Fin.cons_succ]
    rw [mul_assoc, inv_mul_cancel, mul_one]⟩

def cycRot {A : Type} (q : ℕ) (f : Fin (q + 1) → A) : Fin (q + 1) → A :=
  fun i => f (i + 1)

def MainClaim : Prop :=
  (∀ (M G : Type) [CommMonoid M] [CommGroup G] (q : ℕ) (γ : M →* G),
    (∃ e : (M × (Fin q → G)) ≃* repBar q γ, ∀ x, e x = repIsoMap q γ x) ∧
    (∀ m : Fin (q + 1) → M,
      (cycToRep q γ m).1.1 = cycAug q m ∧
      γ (cycToRep q γ m).1.1 = cycAug q (repToCyc q γ (cycToRep q γ m))) ∧
    (Function.Injective γ →
      Function.Injective (cycToRep q γ) ∧
      Function.Injective (repToCyc q γ)) ∧
    (∀ m : Fin (q + 1) → M, cycAug q (cycRot q m) = cycAug q m) ∧
    (∀ p : repBar q γ, γ p.1.1 = ∏ i : Fin (q + 1), cycRot q p.1.2 i)) ∧
  (∀ q : ℕ,
    let γ : Multiplicative ℕ →* Multiplicative ℤ :=
      { toFun := fun n => Multiplicative.ofAdd (Int.ofNat (Multiplicative.toAdd n))
        map_one' := rfl
        map_mul' := fun a b => by
          change Multiplicative.ofAdd (Int.ofNat (Multiplicative.toAdd a + Multiplicative.toAdd b)) =
            Multiplicative.ofAdd (Int.ofNat (Multiplicative.toAdd a) +
              Int.ofNat (Multiplicative.toAdd b))
          congr 1 }
    (∃! m : Fin (q + 1) → ℕ, ∑ i : Fin (q + 1), m i = 0) ∧
    Nonempty ({p : repBar q γ // p.1.1 = 1} ≃ (Fin q → ℤ)) ∧
    (∀ j : ℕ,
      Nat.card {m : Fin (q + 1) → ℕ // ∑ i : Fin (q + 1), m i = j} =
        Nat.choose (j + q) q))

theorem main : MainClaim := by sorry

end OMA.S_arxiv_2506_14545
