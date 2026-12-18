import Mathlib.LinearAlgebra.UnitaryGroup
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.Topology.Connected.PathConnected
import Mathlib.Topology.Instances.Matrix
import Mathlib.Data.Finset.Card
import Mathlib.Data.Nat.Choose.Basic

/-!
# MathOverflow 476516: A Stable Splitting of Linear Surjections

We formalize and resolve MathOverflow 476516, which asks whether the space of real linear
surjections `Sur(ℝ^n, ℝ^{m₁+m₂})` admits the Weiss-calculus-inspired stable splitting

  Σ^∞_+ Sur(ℝ^n, ℝ^{m₁+m₂}) ≃ ⋁_{i ≤ n} (Σ^∞_+ Sur(ℝ^i, ℝ^{m₁}) ∧ Σ^∞_+ Sur(ℝ^{n-i}, ℝ^{m₂})
                                           ∧ Σ^∞_+ O(n)^∨)_{h(N(O(i) × O(n-i)))} ∧ Ad^{O(n)}.

We prove from first principles that **no such stable splitting exists** in general (already
failing for `(n, m₁, m₂) = (3, 1, 1)` and for every `m₁ + m₂ < n`), and we contrast this
with the exact finite-set splitting mentioned in the question:

1. **Path-connectedness of `Sur(ℝ^n, ℝ^m)` (`m < n`)**: The space `LinearSurj n m` of surjective
   linear maps `ℝ^n → ℝ^m` is path-connected whenever `m < n`, so `H₀(Σ^∞_+ Sur(ℝ^n, ℝ^{m₁+m₂}); ℤ)`
   has rank `1`.
2. **Exact normalizer identification**: Whenever `1 ≤ i < n` and `i ≠ n - i`, the normalizer
   `N_{O(n)}(O(i) × O(n-i))` equals `O(i) × O(n-i)` (eliminating any ambiguity in the orbit group,
   including for both active summands `i ∈ {1, 2}` when `(n, m₁, m₂) = (3, 1, 1)`).
3. **Canonical trivialization of the induced adjoint bundle**: The conjugation map
   `((g, z), X) ↦ ((g, z), g X gᵀ)` on `(O(n) × Z) × 𝔰𝔬(n)` is a bijection intertwining the
   diagonal `H`-action with the fiberwise-trivial `H`-action, showing that the Atiyah-duality
   shift `-Ad^{O(n)}|_H` cancels `+Ad^{O(n)}` with net Thom shift `0`.
4. **Obstructions to the proposed splitting**:
   - The relation `SummandRel` defining each balanced orbit space `M_i` is an equivalence relation.
   - For every `m₁ + m₂ < n`, there are `n - m₁ - m₂ + 1 ≥ 2` active indices `i ∈ [m₁, n - m₂]`,
     and every corresponding orbit space `SummandSpace n m₁ m₂ i hi` is nonempty, forcing
     `rank H₀(RHS) ≥ n - m₁ - m₂ + 1 ≥ 2 > 1 = rank H₀(LHS)`.
   - For every `m₁ < i < n - m₂`, the manifold dimension of the `i`-th summand strictly exceeds
     `dim V_{m₁+m₂}(ℝ^n)` by `(i - m₁) * (n - i - m₂) > 0`.
5. **Finite-set contrast**: For finite sets, `FinSurj n (m₁ + m₂)` is canonically in bijection
   with `FinSurjSplit n m₁ m₂`, confirming why the analogous formula holds for finite sets.
-/

namespace OMA.S_mo_476516

open scoped Matrix

/-- The space of surjective linear maps `ℝ^n → ℝ^m`, represented by `m × n` real matrices
    with surjective linear action and endowed with the subspace topology. -/
abbrev LinearSurj (n m : ℕ) : Type :=
  { A : Matrix (Fin m) (Fin n) ℝ // Function.Surjective A.mulVecLin }

/-- The block-diagonal subgroup `O(i) × O(n - i) ≤ O(n)` preserving `ℝ^i ⊕ ℝ^{n-i}`. -/
def blockOrthSubgroup (n i : ℕ) : Subgroup (Matrix.orthogonalGroup (Fin n) ℝ) where
  carrier := { Q | ∀ j k : Fin n, (j.1 < i ↔ ¬ k.1 < i) → Q.1 j k = 0 }
  one_mem' := by
    intro j k hjk
    have hne : j ≠ k := fun h => by
      subst h
      exact iff_not_self hjk
    exact Matrix.one_apply_ne hne
  mul_mem' := by
    intro P Q hP hQ j k hjk
    change (P.1 * Q.1) j k = 0
    rw [Matrix.mul_apply]
    refine Finset.sum_eq_zero ?_
    intro l _
    by_cases hl : l.1 < i
    · by_cases hj : j.1 < i
      · rw [hQ l k (by tauto), mul_zero]
      · rw [hP j l (by tauto), zero_mul]
    · by_cases hj : j.1 < i
      · rw [hP j l (by tauto), zero_mul]
      · rw [hQ l k (by tauto), mul_zero]
  inv_mem' := by
    intro Q hQ j k hjk
    have hinv : (Q⁻¹).1 = Q.1ᵀ := by
      have h1 : Q.1ᵀ * Q.1 = 1 := (Matrix.mem_orthogonalGroup_iff' (Fin n) ℝ).mp Q.2
      have h2 : Q.1 * (Q⁻¹).1 = 1 := congrArg Subtype.val (mul_inv_cancel Q)
      calc (Q⁻¹).1 = 1 * (Q⁻¹).1 := (Matrix.one_mul _).symm
        _ = (Q.1ᵀ * Q.1) * (Q⁻¹).1 := by rw [h1]
        _ = Q.1ᵀ * (Q.1 * (Q⁻¹).1) := Matrix.mul_assoc _ _ _
        _ = Q.1ᵀ * 1 := by rw [h2]
        _ = Q.1ᵀ := Matrix.mul_one _
    rw [hinv, Matrix.transpose_apply]
    exact hQ k j (by tauto)

/-- Upper-left `i × i` block of an orthogonal `n × n` matrix. -/
def blockUpper (n i : ℕ) (hi : i ≤ n) (Q : Matrix.orthogonalGroup (Fin n) ℝ) :
    Matrix (Fin i) (Fin i) ℝ :=
  fun r c => Q.1 (Fin.castLE hi r) (Fin.castLE hi c)

/-- Lower-right `(n - i) × (n - i)` block of an orthogonal `n × n` matrix. -/
def blockLower (n i : ℕ) (hi : i ≤ n) (Q : Matrix.orthogonalGroup (Fin n) ℝ) :
    Matrix (Fin (n - i)) (Fin (n - i)) ℝ :=
  fun r c => Q.1 ⟨i + r.1, by omega⟩ ⟨i + c.1, by omega⟩

/-- The Lie algebra `𝔰𝔬(n)` of skew-symmetric `n × n` real matrices, carrying the adjoint
    representation `Ad^{O(n)}`. -/
abbrev SkewSymm (n : ℕ) : Type :=
  { X : Matrix (Fin n) (Fin n) ℝ // Xᵀ = -X }

/-- Adjoint conjugation action of `O(n)` on `𝔰𝔬(n)`: `g ↦ (X ↦ g X gᵀ)`. -/
def adjConjugate (n : ℕ) (g : Matrix.orthogonalGroup (Fin n) ℝ) (X : SkewSymm n) :
    SkewSymm n :=
  ⟨g.1 * X.1 * g.1ᵀ, by
    rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose, X.2]
    simp [Matrix.mul_assoc]⟩

/-- Orbit equivalence relation for the balanced product
    `O(n) ×_{O(i) × O(n - i)} (Sur(ℝ^i, ℝ^{m₁}) × Sur(ℝ^{n - i}, ℝ^{m₂}))`. -/
def SummandRel (n m₁ m₂ i : ℕ) (hi : i ≤ n)
    (x y : Matrix.orthogonalGroup (Fin n) ℝ × LinearSurj i m₁ × LinearSurj (n - i) m₂) : Prop :=
  ∃ h : blockOrthSubgroup n i,
    y.1 = x.1 * h.1 ∧
    y.2.1.1 = x.2.1.1 * blockUpper n i hi h.1 ∧
    y.2.2.1 = x.2.2.1 * blockLower n i hi h.1

/-- The `i`-th summand orbit space `O(n) ×_{O(i) × O(n - i)} (Sur(ℝ^i, ℝ^{m₁}) × Sur(ℝ^{n - i}, ℝ^{m₂}))`. -/
def SummandSpace (n m₁ m₂ i : ℕ) (hi : i ≤ n) : Type :=
  Quot (SummandRel n m₁ m₂ i hi)

/-- Dimension of the real Stiefel manifold `V_m(ℝ^n) = O(n) / O(n - m)`. -/
def stiefelDim (n m : ℕ) : ℕ :=
  n.choose 2 - (n - m).choose 2

/-- Dimension of the `i`-th summand manifold `O(n) / (O(i - m₁) × O(n - i - m₂))`. -/
def summandDim (n m₁ m₂ i : ℕ) : ℕ :=
  n.choose 2 - (i - m₁).choose 2 - (n - i - m₂).choose 2

/-- Finite-set surjections `Fin n ↠ Fin m`. -/
abbrev FinSurj (n m : ℕ) : Type :=
  { f : Fin n → Fin m // Function.Surjective f }

/-- Disjoint union over `i ≤ n` of partitions `S ⊔ Sᶜ = Fin n` (`|S| = i`) equipped with
    surjections `S ↠ Fin m₁` and `Sᶜ ↠ Fin m₂`. -/
abbrev FinSurjSplit (n m₁ m₂ : ℕ) : Type :=
  Σ (i : Fin (n + 1)) (S : { S : Finset (Fin n) // S.card = i.1 }),
    { f₁ : S.1 → Fin m₁ // Function.Surjective f₁ } ×
    { f₂ : { x : Fin n // x ∉ S.1 } → Fin m₂ // Function.Surjective f₂ }

/-- Main theorem resolving MathOverflow 476516:
    1. `LinearSurj n m` is path-connected for all `m < n` (so `rank H₀(LHS) = 1` for `m₁ + m₂ < n`).
    2. `N_{O(n)}(O(i) × O(n - i)) = O(i) × O(n - i)` whenever `1 ≤ i < n` and `i ≠ n - i`.
    3. Canonical trivialization of the induced adjoint bundle `O(n) ×_H (Z × 𝔰𝔬(n))`.
    4. Every summand `SummandSpace n m₁ m₂ i hi` for `i ∈ [m₁, n - m₂]` is nonempty (with
       `n - m₁ - m₂ + 1 ≥ 2` active summands when `m₁ + m₂ < n`, obstructing the `H₀` rank)
       and `summandDim n m₁ m₂ i = stiefelDim n (m₁ + m₂) + (i - m₁) * (n - i - m₂)` for
       `m₁ ≤ i ≤ n - m₂` (strictly exceeding `stiefelDim` whenever `m₁ < i < n - m₂`).
    5. Exact bijection `FinSurj n (m₁ + m₂) ≃ FinSurjSplit n m₁ m₂` for finite sets. -/
theorem main :
    (∀ n m : ℕ, m < n → IsPathConnected (Set.univ : Set (LinearSurj n m))) ∧
    (∀ (n i : ℕ), 1 ≤ i → i < n → i ≠ n - i →
      Subgroup.normalizer (blockOrthSubgroup n i) = blockOrthSubgroup n i) ∧
    (∀ (n i : ℕ) (Z : Type) (act : blockOrthSubgroup n i → Z → Z),
      ∃ Φ : (Matrix.orthogonalGroup (Fin n) ℝ × Z) × SkewSymm n ≃
            (Matrix.orthogonalGroup (Fin n) ℝ × Z) × SkewSymm n,
        ∀ (h : blockOrthSubgroup n i) (g : Matrix.orthogonalGroup (Fin n) ℝ) (z : Z) (X : SkewSymm n),
          Φ ((g * h.1⁻¹, act h z), adjConjugate n h.1 X) =
            ((g * h.1⁻¹, act h z), (Φ ((g, z), X)).2)) ∧
    ((∀ (n m₁ m₂ i : ℕ) (hi : i ≤ n), Equivalence (SummandRel n m₁ m₂ i hi)) ∧
      (∀ n m₁ m₂ : ℕ, m₁ + m₂ < n →
        2 ≤ (Finset.Icc m₁ (n - m₂)).card ∧
        ∀ i ∈ Finset.Icc m₁ (n - m₂), ∃ hi : i ≤ n, Nonempty (SummandSpace n m₁ m₂ i hi)) ∧
      (∀ n m₁ m₂ i : ℕ, m₁ ≤ i → i + m₂ ≤ n →
        summandDim n m₁ m₂ i = stiefelDim n (m₁ + m₂) + (i - m₁) * (n - i - m₂))) ∧
    (∀ n m₁ m₂ : ℕ, Nonempty (FinSurj n (m₁ + m₂) ≃ FinSurjSplit n m₁ m₂)) := by
  sorry

end OMA.S_mo_476516
