import Mathlib

open scoped Matrix

/-!
# Galois action on odd-degree irreducible characters of `Sym_n(2) ⋊ U_n(2)`

Source: https://arxiv.org/abs/2010.14837 (Lemma `\label{lemmaHR}` in Section
"Action of Galois automorphisms in the local case", `main.tex`).

In the paper, `Sym_n(2)` is the additive group of symmetric `n × n` matrices over
`𝔽₂`, `U_n(2) ≤ GL_n(2)` is the group of upper triangular unipotent matrices over
`𝔽₂`, and `R ≅ Sym_n(2) ⋊ U_n(2)` (with `x · s = x s xᵀ`) is a Sylow 2-subgroup
of `Sp_{2n}(2)`. The lemma asserts that Galois automorphisms in `H` act trivially
on `Irr_{2'}(R)`, proved by showing `R / R' ≅ (C₂)^(n+1)`, so every linear
character takes values in `{1, -1} ⊆ ℤ`.

Conventions mapped to Mathlib:
- `SymMat2 n` models `Sym_n(𝔽₂)` as `{ S : Matrix (Fin n) (Fin n) (ZMod 2) // Sᵀ = S }`.
- `Unitri2 n` models `U_n(𝔽₂)` as upper triangular matrices over `ZMod 2` with `1`
  on the diagonal; `unitriInv` computes the explicit inverse by finite Neumann series
  `∑_{k < n} (X - 1)^k` (since `(X - 1)^n = 0` and `char = 2`).
- `RGroup n` models the semidirect product `Sym_n(𝔽₂) ⋊ U_n(𝔽₂)` with multiplication
  `(S₁, X₁) * (S₂, X₂) = (S₁ + X₁ S₂ X₁ᵀ, X₁ X₂)`.
- `Irr_{2'}(R)` is represented by irreducible finite-dimensional complex
  representations `ρ : Representation ℂ (RGroup n) V` of odd dimension
  `Odd (Module.finrank ℂ V)` and their characters `ρ.character`.
- The theorem asserts both the abelianization isomorphism
  `Abelianization (RGroup n) ≃* (Fin (n + 1) → Multiplicative (ZMod 2))` for `n ≥ 2`
  and that every ring automorphism `σ : ℂ ≃+* ℂ` (in particular every element of
  `H ⊆ Gal(ℚ^ab/ℚ)` extended to `ℂ`) fixes `ρ.character g` for all `g : RGroup n`.

Honest note: we do not formalize the identification of `RGroup n` with a Sylow
2-subgroup of `B_n(2)` / `Sp_{2n}(2)`; we formalize the semidirect product
`Sym_n(2) ⋊ U_n(2)` used in the proof of Lemma `lemmaHR`. Also, the statement proves
invariance under all field automorphisms of `ℂ`, which is slightly stronger than
restriction to `H`.

Credit: @yhay81
-/

namespace OMA.S_arxiv_2010_14837

/-- Symmetric `n × n` matrices over `𝔽₂`. -/
abbrev SymMat2 (n : ℕ) : Type :=
  { S : Matrix (Fin n) (Fin n) (ZMod 2) // Sᵀ = S }

/-- Upper unitriangular `n × n` matrices over `𝔽₂`. -/
abbrev Unitri2 (n : ℕ) : Type :=
  { X : Matrix (Fin n) (Fin n) (ZMod 2) //
      (∀ i : Fin n, X i i = 1) ∧ (∀ i j : Fin n, j < i → X i j = 0) }

/-- Explicit inverse of an upper unitriangular matrix over `𝔽₂` via finite Neumann series. -/
def unitriInv {n : ℕ} (X : Unitri2 n) : Matrix (Fin n) (Fin n) (ZMod 2) :=
  ∑ k ∈ Finset.range n, (X.1 - 1) ^ k

/-- The group `R_n = Sym_n(𝔽₂) ⋊ U_n(𝔽₂)` with multiplication
`(S₁, X₁) * (S₂, X₂) = (S₁ + X₁ S₂ X₁ᵀ, X₁ X₂)`. -/
abbrev RGroup (n : ℕ) : Type :=
  SymMat2 n × Unitri2 n

/-- Group structure on `RGroup n`. -/
def rGroupInstance (n : ℕ) : Group (RGroup n) where
  mul a b :=
    (⟨a.1.1 + a.2.1 * b.1.1 * a.2.1ᵀ, by
        rw [Matrix.transpose_add, Matrix.transpose_mul, Matrix.transpose_mul,
            Matrix.transpose_transpose, a.1.2, b.1.2, Matrix.mul_assoc]⟩,
     ⟨a.2.1 * b.2.1, by
        constructor
        · intro i
          rw [Matrix.mul_apply, Finset.sum_eq_single i]
          · rw [a.2.2.1 i, b.2.2.1 i, mul_one]
          · intro k _ hki
            rcases lt_or_gt_of_ne hki with hlt | hgt
            · rw [a.2.2.2 i k hlt, zero_mul]
            · rw [b.2.2.2 k i hgt, mul_zero]
          · intro h; exact (h (Finset.mem_univ i)).elim
        · intro i j hji
          rw [Matrix.mul_apply]
          apply Finset.sum_eq_zero
          intro k _
          by_cases hk : k < i
          · rw [a.2.2.2 i k hk, zero_mul]
          · rw [b.2.2.2 k j (lt_of_lt_of_le hji (not_lt.mp hk)), mul_zero]⟩)
  one :=
    (⟨0, Matrix.transpose_zero⟩,
     ⟨1, fun i => Matrix.one_apply_eq i, fun i j h => Matrix.one_apply_ne (ne_of_gt h)⟩)
  inv a :=
    let N := a.2.1 - 1
    let hN : ∀ i j : Fin n, j ≤ i → N i j = 0 := fun i j hji => by
      change a.2.1 i j - (1 : Matrix (Fin n) (Fin n) (ZMod 2)) i j = 0
      rcases lt_or_eq_of_le hji with hlt | rfl
      · rw [a.2.2.2 i j hlt, Matrix.one_apply_ne (ne_of_gt hlt), sub_self]
      · rw [a.2.2.1 j, Matrix.one_apply_eq, sub_self]
    let hpow : ∀ (k : ℕ) (i j : Fin n), j.1 < i.1 + k → (N ^ k) i j = 0 := fun k => by
      induction k with
      | zero =>
        intro i j hij
        rw [pow_zero, Matrix.one_apply_ne (ne_of_gt (Fin.lt_def.mpr (by omega)))]
      | succ k ih =>
        intro i j hij
        cases k with
        | zero =>
          rw [pow_one]
          exact hN i j (Fin.le_def.mpr (by omega))
        | succ k' =>
          rw [pow_succ, Matrix.mul_apply]
          apply Finset.sum_eq_zero
          intro t _
          by_cases ht : t.1 < i.1 + (k' + 1)
          · rw [ih i t ht, zero_mul]
          · rw [hN t j (Fin.le_def.mpr (by omega)), mul_zero]
    let Xi := unitriInv a.2
    (⟨Xi * a.1.1 * Xiᵀ, by
        rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
            a.1.2, Matrix.mul_assoc]⟩,
     ⟨Xi, by
        constructor
        · intro i
          dsimp [Xi, unitriInv]
          rw [Matrix.sum_apply, Finset.sum_eq_single 0]
          · simp
          · intro k _ hk0
            exact hpow k i i (by omega)
          · intro h
            have hn : n = 0 := by
              by_contra hne
              exact h (Finset.mem_range.mpr (Nat.pos_of_ne_zero hne))
            exact Fin.elim0 (hn ▸ i)
        · intro i j hji
          dsimp [Xi, unitriInv]
          rw [Matrix.sum_apply]
          apply Finset.sum_eq_zero
          intro k _
          exact hpow k i j (by omega)⟩)
  mul_assoc a b c := by
    apply Prod.ext <;> apply Subtype.ext
    · change (a.1.1 + a.2.1 * b.1.1 * a.2.1ᵀ) + (a.2.1 * b.2.1) * c.1.1 * (a.2.1 * b.2.1)ᵀ =
        a.1.1 + a.2.1 * (b.1.1 + b.2.1 * c.1.1 * b.2.1ᵀ) * a.2.1ᵀ
      rw [Matrix.transpose_mul, Matrix.mul_add, Matrix.add_mul, add_assoc]
      simp only [Matrix.mul_assoc]
    · exact Matrix.mul_assoc a.2.1 b.2.1 c.2.1
  one_mul a := by
    apply Prod.ext <;> apply Subtype.ext
    · change 0 + 1 * a.1.1 * (1 : Matrix (Fin n) (Fin n) (ZMod 2))ᵀ = a.1.1
      simp
    · exact Matrix.one_mul a.2.1
  mul_one a := by
    apply Prod.ext <;> apply Subtype.ext
    · change a.1.1 + a.2.1 * 0 * a.2.1ᵀ = a.1.1
      simp
    · exact Matrix.mul_one a.2.1
  inv_mul_cancel a := by
    apply Prod.ext <;> apply Subtype.ext
    · change unitriInv a.2 * a.1.1 * (unitriInv a.2)ᵀ +
        unitriInv a.2 * a.1.1 * (unitriInv a.2)ᵀ = 0
      ext i j
      have : ∀ x : ZMod 2, x + x = 0 := by decide
      exact this _
    · change (∑ k ∈ Finset.range n, (a.2.1 - 1) ^ k) * a.2.1 = 1
      set N := a.2.1 - 1
      have hN : ∀ i j : Fin n, j ≤ i → N i j = 0 := fun i j hji => by
        change a.2.1 i j - (1 : Matrix (Fin n) (Fin n) (ZMod 2)) i j = 0
        rcases lt_or_eq_of_le hji with hlt | rfl
        · rw [a.2.2.2 i j hlt, Matrix.one_apply_ne (ne_of_gt hlt), sub_self]
        · rw [a.2.2.1 j, Matrix.one_apply_eq, sub_self]
      have hpow : ∀ (k : ℕ) (i j : Fin n), j.1 < i.1 + k → (N ^ k) i j = 0 := fun k => by
        induction k with
        | zero =>
          intro i j hij
          rw [pow_zero, Matrix.one_apply_ne (ne_of_gt (Fin.lt_def.mpr (by omega)))]
        | succ k ih =>
          intro i j hij
          cases k with
          | zero =>
            rw [pow_one]
            exact hN i j (Fin.le_def.mpr (by omega))
          | succ k' =>
            rw [pow_succ, Matrix.mul_apply]
            apply Finset.sum_eq_zero
            intro t _
            by_cases ht : t.1 < i.1 + (k' + 1)
            · rw [ih i t ht, zero_mul]
            · rw [hN t j (Fin.le_def.mpr (by omega)), mul_zero]
      have hpow0 : N ^ n = 0 := by
        ext i j; exact hpow n i j (by omega)
      have hXeq : a.2.1 = 1 + N := by
        ext i j; simp [N]
      have hgeom : ∀ m : ℕ, (∑ k ∈ Finset.range m, N ^ k) * (1 + N) = 1 + N ^ m := by
        intro m
        induction m with
        | zero =>
          simp only [Finset.range_zero, Finset.sum_empty, zero_mul, pow_zero]
          ext i j
          simp only [Matrix.zero_apply, Matrix.add_apply]
          have : ∀ x : ZMod 2, 0 = x + x := by decide
          exact this _
        | succ m ih =>
          rw [Finset.sum_range_succ, add_mul, ih, mul_add, mul_one, ← pow_succ, add_assoc]
          have hself : N ^ m + N ^ m = 0 := by
            ext i j
            have : ∀ x : ZMod 2, x + x = 0 := by decide
            exact this ((N ^ m) i j)
          rw [← add_assoc (N ^ m), hself, zero_add]
      rw [hXeq, hgeom n, hpow0, add_zero]

/-- Lemma `lemmaHR` of arXiv:2010.14837:
For `R_n = Sym_n(𝔽₂) ⋊ U_n(𝔽₂)` with `n ≥ 2`:
1. `R_n / R_n' ≅ (ℤ/2ℤ)^(n+1)`.
2. Every ring automorphism `σ : ℂ ≃+* ℂ` (in particular every element of `H ⊆ Gal(ℚ^ab/ℚ)`
   extended to `ℂ`) fixes the character of every odd-degree irreducible complex
   representation of `R_n`. -/
theorem main :
    ∀ (n : ℕ), 2 ≤ n →
      let _ : Group (RGroup n) := rGroupInstance n
      Nonempty (Abelianization (RGroup n) ≃* (Fin (n + 1) → Multiplicative (ZMod 2))) ∧
      ∀ (V : Type) [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
        (ρ : Representation ℂ (RGroup n) V)
        [Representation.IsIrreducible ρ],
        Odd (Module.finrank ℂ V) →
        ∀ (σ : ℂ ≃+* ℂ) (g : RGroup n),
          σ (ρ.character g) = ρ.character g := by
  sorry

end OMA.S_arxiv_2010_14837
