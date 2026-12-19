import Mathlib.NumberTheory.Padics.PadicIntegers
import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup

/-!
# Embeddings Between `p`-adic Special Linear Groups (MO 7291)

For a prime `p` and integers `n < m`, we formalize canonical families of embeddings
`SL(n, ℤ_[p]) →* SL(m, ℤ_[p])` that carry `SL(n, ℤ)` into `SL(m, ℤ)`, together with their
`GL(m, ℤ_[p])`-conjugacy invariants (where `GL(m, ℤ_[p]) = (Matrix (Fin m) (Fin m) ℤ_[p])ˣ`):

1. **Canonical integral inclusion & upper-left block embedding**: The canonical homomorphism
   `SL(n, ℤ) →* SL(n, ℤ_[p])` is injective, and the upper-left block embedding
   `A ↦ diag(A, I_{m-n})` is an injective homomorphism `SL(n, ℤ_[p]) →* SL(m, ℤ_[p])` carrying
   `SL(n, ℤ)` into `SL(m, ℤ)`.
2. **Contragredient block embedding & `n = 2` vs. `n ≥ 3` conjugacy dichotomy**: The
   contragredient block embedding `A ↦ diag((A⁻¹)ᵀ, I_{m-n})` is an injective homomorphism
   `SL(n, ℤ_[p]) →* SL(m, ℤ_[p])` carrying `SL(n, ℤ)` into `SL(m, ℤ)`. When `n = 2 < m`, it is
   conjugate to the standard block embedding by an element of `SL(m, ℤ)`; when `3 ≤ n < m`, it is
   not conjugate to the standard block embedding in `GL(m, ℤ_[p])`.
3. **Conjugation closure**: Conjugating any embedding `SL(n, ℤ_[p]) →* SL(m, ℤ_[p])` by any
   `g ∈ GL(m, ℤ_[p])` yields another embedding; when `g` lies in `SL(m, ℤ)` and the original
   embedding preserves `SL(n, ℤ) → SL(m, ℤ)`, so does the conjugate.
4. **Multi-block direct-sum embedding & trace non-conjugacy**: When `2 ≤ n` and `2 * n ≤ m`, the
   double-block embedding `A ↦ diag(A, A, I_{m-2n})` is an injective homomorphism
   `SL(n, ℤ_[p]) →* SL(m, ℤ_[p])` carrying `SL(n, ℤ)` into `SL(m, ℤ)` that is not conjugate in
   `GL(m, ℤ_[p])` to the single-block embedding.
-/

namespace OMA.S_mo_7291

theorem main :
    (∀ (p : ℕ) [Fact p.Prime] (n : ℕ),
      Function.Injective
        (Matrix.SpecialLinearGroup.map (n := Fin n) (Int.castRingHom ℤ_[p]))) ∧
    (∀ (p : ℕ) [Fact p.Prime] (n m : ℕ), n < m →
      ∃ (φ φ_dual : Matrix.SpecialLinearGroup (Fin n) ℤ_[p] →*
            Matrix.SpecialLinearGroup (Fin m) ℤ_[p]),
        Function.Injective φ ∧
        Function.Injective φ_dual ∧
        (∀ (A : Matrix.SpecialLinearGroup (Fin n) ℤ_[p]) (i j : Fin m),
          (φ A : Matrix (Fin m) (Fin m) ℤ_[p]) i j =
            if hi : i.val < n then
              if hj : j.val < n then
                (A : Matrix (Fin n) (Fin n) ℤ_[p]) ⟨i.val, hi⟩ ⟨j.val, hj⟩
              else 0
            else if i = j then 1 else 0) ∧
        (∀ (A : Matrix.SpecialLinearGroup (Fin n) ℤ_[p]) (i j : Fin m),
          (φ_dual A : Matrix (Fin m) (Fin m) ℤ_[p]) i j =
            if hi : i.val < n then
              if hj : j.val < n then
                (A⁻¹ : Matrix.SpecialLinearGroup (Fin n) ℤ_[p]) ⟨j.val, hj⟩ ⟨i.val, hi⟩
              else 0
            else if i = j then 1 else 0) ∧
        (∃ φZ : Matrix.SpecialLinearGroup (Fin n) ℤ →* Matrix.SpecialLinearGroup (Fin m) ℤ,
          Function.Injective φZ ∧
          ∀ A : Matrix.SpecialLinearGroup (Fin n) ℤ,
            φ (Matrix.SpecialLinearGroup.map (Int.castRingHom ℤ_[p]) A) =
              Matrix.SpecialLinearGroup.map (Int.castRingHom ℤ_[p]) (φZ A)) ∧
        (∃ φZ_dual : Matrix.SpecialLinearGroup (Fin n) ℤ →* Matrix.SpecialLinearGroup (Fin m) ℤ,
          Function.Injective φZ_dual ∧
          ∀ A : Matrix.SpecialLinearGroup (Fin n) ℤ,
            φ_dual (Matrix.SpecialLinearGroup.map (Int.castRingHom ℤ_[p]) A) =
              Matrix.SpecialLinearGroup.map (Int.castRingHom ℤ_[p]) (φZ_dual A)) ∧
        (3 ≤ n → ¬ ∃ g : (Matrix (Fin m) (Fin m) ℤ_[p])ˣ,
          ∀ A : Matrix.SpecialLinearGroup (Fin n) ℤ_[p],
            (g : Matrix (Fin m) (Fin m) ℤ_[p]) * (φ A : Matrix (Fin m) (Fin m) ℤ_[p]) *
              ((g⁻¹ : (Matrix (Fin m) (Fin m) ℤ_[p])ˣ) : Matrix (Fin m) (Fin m) ℤ_[p]) =
                (φ_dual A : Matrix (Fin m) (Fin m) ℤ_[p])) ∧
        (n = 2 → ∃ g : Matrix.SpecialLinearGroup (Fin m) ℤ,
          ∀ A : Matrix.SpecialLinearGroup (Fin n) ℤ_[p],
            Matrix.SpecialLinearGroup.map (Int.castRingHom ℤ_[p]) g * φ A *
              (Matrix.SpecialLinearGroup.map (Int.castRingHom ℤ_[p]) g)⁻¹ = φ_dual A)) ∧
    (∀ (p : ℕ) [Fact p.Prime] (n m : ℕ)
      (φ : Matrix.SpecialLinearGroup (Fin n) ℤ_[p] →* Matrix.SpecialLinearGroup (Fin m) ℤ_[p]),
      Function.Injective φ →
      (∀ g : (Matrix (Fin m) (Fin m) ℤ_[p])ˣ,
        ∃ φ' : Matrix.SpecialLinearGroup (Fin n) ℤ_[p] →* Matrix.SpecialLinearGroup (Fin m) ℤ_[p],
          Function.Injective φ' ∧
          ∀ A : Matrix.SpecialLinearGroup (Fin n) ℤ_[p],
            (φ' A : Matrix (Fin m) (Fin m) ℤ_[p]) =
              (g : Matrix (Fin m) (Fin m) ℤ_[p]) * (φ A : Matrix (Fin m) (Fin m) ℤ_[p]) *
                ((g⁻¹ : (Matrix (Fin m) (Fin m) ℤ_[p])ˣ) : Matrix (Fin m) (Fin m) ℤ_[p])) ∧
      (∀ (φZ : Matrix.SpecialLinearGroup (Fin n) ℤ →* Matrix.SpecialLinearGroup (Fin m) ℤ),
        (∀ A : Matrix.SpecialLinearGroup (Fin n) ℤ,
          φ (Matrix.SpecialLinearGroup.map (Int.castRingHom ℤ_[p]) A) =
            Matrix.SpecialLinearGroup.map (Int.castRingHom ℤ_[p]) (φZ A)) →
        ∀ g : Matrix.SpecialLinearGroup (Fin m) ℤ,
          ∃ (φ' : Matrix.SpecialLinearGroup (Fin n) ℤ_[p] →*
              Matrix.SpecialLinearGroup (Fin m) ℤ_[p])
            (φZ' : Matrix.SpecialLinearGroup (Fin n) ℤ →*
              Matrix.SpecialLinearGroup (Fin m) ℤ),
            Function.Injective φ' ∧
            (∀ A : Matrix.SpecialLinearGroup (Fin n) ℤ_[p],
              φ' A = Matrix.SpecialLinearGroup.map (Int.castRingHom ℤ_[p]) g * φ A *
                (Matrix.SpecialLinearGroup.map (Int.castRingHom ℤ_[p]) g)⁻¹) ∧
            (∀ A : Matrix.SpecialLinearGroup (Fin n) ℤ,
              φ' (Matrix.SpecialLinearGroup.map (Int.castRingHom ℤ_[p]) A) =
                Matrix.SpecialLinearGroup.map (Int.castRingHom ℤ_[p]) (φZ' A)))) ∧
    (∀ (p : ℕ) [Fact p.Prime] (n m : ℕ), 2 ≤ n → 2 * n ≤ m →
      ∃ (φ ψ : Matrix.SpecialLinearGroup (Fin n) ℤ_[p] →*
            Matrix.SpecialLinearGroup (Fin m) ℤ_[p]),
        Function.Injective φ ∧
        Function.Injective ψ ∧
        (∀ (A : Matrix.SpecialLinearGroup (Fin n) ℤ_[p]) (i j : Fin m),
          (φ A : Matrix (Fin m) (Fin m) ℤ_[p]) i j =
            if hi : i.val < n then
              if hj : j.val < n then
                (A : Matrix (Fin n) (Fin n) ℤ_[p]) ⟨i.val, hi⟩ ⟨j.val, hj⟩
              else 0
            else if i = j then 1 else 0) ∧
        (∀ (A : Matrix.SpecialLinearGroup (Fin n) ℤ_[p]) (i j : Fin m),
          (ψ A : Matrix (Fin m) (Fin m) ℤ_[p]) i j =
            if hi1 : i.val < n then
              if hj1 : j.val < n then
                (A : Matrix (Fin n) (Fin n) ℤ_[p]) ⟨i.val, hi1⟩ ⟨j.val, hj1⟩
              else 0
            else if hi2 : i.val < 2 * n then
              if hj2 : n ≤ j.val ∧ j.val < 2 * n then
                (A : Matrix (Fin n) (Fin n) ℤ_[p]) ⟨i.val - n, by omega⟩ ⟨j.val - n, by omega⟩
              else 0
            else if i = j then 1 else 0) ∧
        (∃ ψZ : Matrix.SpecialLinearGroup (Fin n) ℤ →* Matrix.SpecialLinearGroup (Fin m) ℤ,
          Function.Injective ψZ ∧
          ∀ A : Matrix.SpecialLinearGroup (Fin n) ℤ,
            ψ (Matrix.SpecialLinearGroup.map (Int.castRingHom ℤ_[p]) A) =
              Matrix.SpecialLinearGroup.map (Int.castRingHom ℤ_[p]) (ψZ A)) ∧
        (¬ ∃ g : (Matrix (Fin m) (Fin m) ℤ_[p])ˣ,
          ∀ A : Matrix.SpecialLinearGroup (Fin n) ℤ_[p],
            (g : Matrix (Fin m) (Fin m) ℤ_[p]) * (φ A : Matrix (Fin m) (Fin m) ℤ_[p]) *
              ((g⁻¹ : (Matrix (Fin m) (Fin m) ℤ_[p])ˣ) : Matrix (Fin m) (Fin m) ℤ_[p]) =
                (ψ A : Matrix (Fin m) (Fin m) ℤ_[p]))) := by
  sorry

end OMA.S_mo_7291
