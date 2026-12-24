import Mathlib.Data.Fintype.Prod
import Mathlib.Algebra.Field.Basic

namespace OMA.S_mo_175779

/-- Homogeneous scaling relation on nonzero pairs in `K × K`, defining `ℙ¹(K)`. -/
def p1Rel (K : Type*) [Field K] (u v : { t : K × K // t ≠ (0, 0) }) : Prop :=
  ∃ c : K, c ≠ 0 ∧ c * u.1.1 = v.1.1 ∧ c * u.1.2 = v.1.2

/-- The setoid on `(K × K) \ {(0, 0)}` whose quotient is the projective line `ℙ¹(K)`. -/
def p1Setoid (K : Type*) [Field K] : Setoid { t : K × K // t ≠ (0, 0) } where
  r := p1Rel K
  iseqv := {
    refl := fun _ => ⟨1, one_ne_zero, one_mul _, one_mul _⟩
    symm := by
      rintro u v ⟨c, hc, h1, h2⟩
      refine ⟨c⁻¹, inv_ne_zero hc, ?_, ?_⟩
      · rw [← h1, ← mul_assoc, inv_mul_cancel₀ hc, one_mul]
      · rw [← h2, ← mul_assoc, inv_mul_cancel₀ hc, one_mul]
    trans := by
      rintro u v w ⟨c1, hc1, h11, h12⟩ ⟨c2, hc2, h21, h22⟩
      refine ⟨c2 * c1, mul_ne_zero hc2 hc1, ?_, ?_⟩
      · rw [mul_assoc, h11, h21]
      · rw [mul_assoc, h12, h22]
  }

/-- The projective line `ℙ¹(K)` over a field `K`. -/
abbrev P1 (K : Type*) [Field K] : Type _ := Quotient (p1Setoid K)

/-- Incidence relation defining the zero locus `D' ⊆ X × ℙ¹(K)` of a global section
`t₀ s₀(x) + t₁ s₁(x)` of `p₁^* 𝒪(D) ⊗ p₂^* 𝒪(1)`. -/
def inPencilGraph {K X : Type*} [Field K] (s0 s1 : X → K) (x : X) (p : P1 K) : Prop :=
  Quotient.liftOn p (fun t => t.1.1 * s0 x + t.1.2 * s1 x = 0) (by
    rintro u v ⟨c, hc, h1, h2⟩
    apply propext
    constructor
    · intro hu
      rw [← h1, ← h2]
      calc c * u.1.1 * s0 x + c * u.1.2 * s1 x
          = c * (u.1.1 * s0 x + u.1.2 * s1 x) := by rw [mul_add, mul_assoc, mul_assoc]
        _ = c * 0 := by rw [hu]
        _ = 0 := mul_zero c
    · intro hv
      have hmul : c * (u.1.1 * s0 x + u.1.2 * s1 x) = 0 := by
        calc c * (u.1.1 * s0 x + u.1.2 * s1 x)
            = c * u.1.1 * s0 x + c * u.1.2 * s1 x := by rw [mul_add, mul_assoc, mul_assoc]
          _ = v.1.1 * s0 x + v.1.2 * s1 x := by rw [h1, h2]
          _ = 0 := hv
      exact (mul_eq_zero.mp hmul).resolve_left hc)

/-- The base locus `B = {x ∈ X | s₀(x) = 0 ∧ s₁(x) = 0}` of the pencil spanned by `s₀, s₁`. -/
abbrev BaseLocus {K X : Type*} [Field K] (s0 s1 : X → K) : Type _ :=
  { x : X // s0 x = 0 ∧ s1 x = 0 }

/-- The incidence divisor `D' = {(x, [t₀ : t₁]) ∈ X × ℙ¹(K) | t₀ s₀(x) + t₁ s₁(x) = 0}`,
which is the blow-up `Bl_B(X)` of `X` along the base locus `B`. -/
abbrev PencilGraph {K X : Type*} [Field K] (s0 s1 : X → K) : Type _ :=
  { z : X × P1 K // inPencilGraph s0 s1 z.1 z.2 }

/-- Non-vanishing of the Jacobian differential
`d(t₀ s₀ + t₁ s₁)(v, u₀, u₁) = t₀ ds₀(v) + t₁ ds₁(v) + u₀ s₀(x) + u₁ s₁(x)`
at a point `(x, [t₀ : t₁])`. -/
def pencilJacobianNonzero {K V : Type*} [Field K]
    (s0x s1x : K) (ds0 ds1 : V → K) (t0 t1 : K) : Prop :=
  ¬ ∀ (v : V) (u0 u1 : K), t0 * ds0 v + t1 * ds1 v + u0 * s0x + u1 * s1x = 0

/--
The zero locus `D' ⊆ X × ℙ¹` of a global section `t₀ s₀(x) + t₁ s₁(x)` of
`p₁^* 𝒪(D) ⊗ p₂^* 𝒪(1)` is the graph of the pencil spanned by `s₀, s₁`, i.e.,
the blow-up `Bl_B(X)` of `X` along the base locus `B = {s₀ = s₁ = 0}`:

1. **Blow-up projection `π₁ : D' → X`**: `π₁` is a bijection outside `B` (each `x ∉ B`
   has a unique point in `D'` above it), and every `x ∈ B` has full exceptional fiber `ℙ¹`.
2. **Pencil fibration `π₂ : D' → ℙ¹`**: every fiber contains `B`, and any point lying in
   two distinct fibers of `π₂` belongs to `B`.
3. **Smoothness / transversality criterion**: the Jacobian differential of `D'` is
   automatically non-vanishing away from `B`, and over `x ∈ B` it is non-vanishing along
   the entire exceptional fiber `ℙ¹` if and only if `ds₀` and `ds₁` are linearly independent
   (transverse intersection of the two divisors at `x`).
4. **Finite-field blow-up point count**: over any finite field `K` and finite `X`,
   `|ℙ¹(K)| = |K| + 1` and `|D'| = |X| + |K| · |B|`.
-/
theorem main :
    (∀ (K X : Type) [Field K] (s0 s1 : X → K),
      (∀ x : X, (s0 x ≠ 0 ∨ s1 x ≠ 0) → ∃! p : P1 K, inPencilGraph s0 s1 x p) ∧
      (∀ x : X, (s0 x = 0 ∧ s1 x = 0) → ∀ p : P1 K, inPencilGraph s0 s1 x p)) ∧
    (∀ (K X : Type) [Field K] (s0 s1 : X → K),
      (∀ x : X, (s0 x = 0 ∧ s1 x = 0) → ∀ p : P1 K, inPencilGraph s0 s1 x p) ∧
      (∀ (x : X) (p1 p2 : P1 K),
        p1 ≠ p2 → inPencilGraph s0 s1 x p1 → inPencilGraph s0 s1 x p2 →
        s0 x = 0 ∧ s1 x = 0)) ∧
    (∀ (K V : Type) [Field K] [DecidableEq K] [Nonempty V]
        (s0x s1x : K) (ds0 ds1 : V → K),
      ((s0x ≠ 0 ∨ s1x ≠ 0) →
        ∀ t0 t1 : K, (t0, t1) ≠ (0, 0) →
          pencilJacobianNonzero s0x s1x ds0 ds1 t0 t1) ∧
      ((s0x = 0 ∧ s1x = 0) →
        ((∀ t0 t1 : K, (t0, t1) ≠ (0, 0) →
            pencilJacobianNonzero s0x s1x ds0 ds1 t0 t1) ↔
          (∀ a b : K, (∀ v : V, a * ds0 v + b * ds1 v = 0) → a = 0 ∧ b = 0)))) ∧
    (∀ (K X : Type) [Field K] [Fintype K] [DecidableEq K] [Fintype X] [DecidableEq X]
        (s0 s1 : X → K),
      ∃ (instP1 : Fintype (P1 K))
        (instD : Fintype (PencilGraph s0 s1))
        (instB : Fintype (BaseLocus s0 s1)),
        @Fintype.card (P1 K) instP1 = Fintype.card K + 1 ∧
        @Fintype.card (PencilGraph s0 s1) instD =
          Fintype.card X + Fintype.card K * @Fintype.card (BaseLocus s0 s1) instB) := by
  sorry

end OMA.S_mo_175779
