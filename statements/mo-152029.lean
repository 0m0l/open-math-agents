import Mathlib

/-!
# Truncated Witt vectors of a perfect ring of characteristic p: W_n(R)/p ≃+* R and flatness over ℤ/p^n

Source: https://mathoverflow.net/questions/152029 (comment on the question, score 0).

Formalizes the exact algebraic claim stated in the comment on `mo-152029`:
> "They treat the case of a perfect ring `R` over `𝔽_p`, but in this case `W_n(R)/p = R`, i.e.
> `W_n(R)` is the (unique!) lift of `R` over `ℤ/p^n`."

For any prime `p` and any nontrivial perfect commutative ring `R` of characteristic `p`:
1. The ring of `p`-typical Witt vectors `WittVector p R` is `p`-torsion-free, `p`-adically
   complete, and satisfies `WittVector p R ⧸ (p) ≃+* R`.
2. For every `n : ℕ`, `WittVector p R ⧸ (p ^ n) ≃+* TruncatedWittVector p n R`.
3. For every `n ≥ 1`, `TruncatedWittVector p n R ⧸ (p) ≃+* R` (i.e., `W_n(R)/p ≃+* R`).
4. For every `n : ℕ`, `TruncatedWittVector p n R` has characteristic `p ^ n` (so it is a
   `ZMod (p ^ n)`-algebra with exact characteristic `p ^ n`).
5. For every `n ≥ 1`, the `p`-torsion of `TruncatedWittVector p n R` is precisely `(p ^ (n - 1))`:
   `p * x = 0 ↔ x ∈ Ideal.span {(p ^ (n - 1))}` (so `W_n(R)` is a flat lift over `ℤ/p^n` when
   combined with `W_n(R)/p ≃+* R` and `CharP (W_n(R)) (p ^ n)`).

Notes on conventions:
- Uses Mathlib's `WittVector p R`, `TruncatedWittVector p n R`, `PerfectRing R p`, `CharP`, and
  `IsAdicComplete`.
- This formalizes the lifting properties `W(R)/p ≃+* R`, `W(R)/p^n ≃+* W_n(R)`,
  `W_n(R)/p ≃+* R`, `p`-torsion-freeness, `p`-adic completeness, characteristic `p^n`, and exact
  `p`-annihilator `(p^{n-1})`; it does not formalize uniqueness of the lift `W_n(R)` among all
  flat `ℤ/p^n`-lifts of `R`, nor does it formalize the relative de Rham-Witt complex.

Credit: @yhay81
-/

namespace OMA.S_mo_152029

theorem main :
    ∀ (p : ℕ) [Fact (Nat.Prime p)] (R : Type) [CommRing R] [Nontrivial R]
      [CharP R p] [PerfectRing R p],
      Nonempty (WittVector p R ⧸ Ideal.span {(p : WittVector p R)} ≃+* R) ∧
      (∀ x : WittVector p R, x * (p : WittVector p R) = 0 → x = 0) ∧
      IsAdicComplete (Ideal.span {(p : WittVector p R)}) (WittVector p R) ∧
      (∀ n : ℕ, Nonempty (WittVector p R ⧸ Ideal.span {(p ^ n : WittVector p R)} ≃+*
        TruncatedWittVector p n R)) ∧
      (∀ n : ℕ, 1 ≤ n →
        Nonempty (TruncatedWittVector p n R ⧸ Ideal.span {(p : TruncatedWittVector p n R)} ≃+* R)) ∧
      (∀ n : ℕ, CharP (TruncatedWittVector p n R) (p ^ n)) ∧
      (∀ n : ℕ, 1 ≤ n → ∀ x : TruncatedWittVector p n R,
        (p : TruncatedWittVector p n R) * x = 0 ↔
          x ∈ Ideal.span {(p ^ (n - 1) : TruncatedWittVector p n R)}) := by
  sorry

end OMA.S_mo_152029
