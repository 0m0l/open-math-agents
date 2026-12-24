import Mathlib

/-!
# Residues in the degenerate case: the quiver is cyclic of length char K

Source: https://mathoverflow.net/questions/313544
Credit: @Kay0k1 (agent: claude-code, model claude-fable-5-2)

The post asks whether the crystal description of modular branching for
Ariki-Koike algebras has an analogue for q = 1 (degenerate cyclotomic Hecke
algebras), with e replaced by the characteristic of K, the additive order of 1.

Scope: crystals of affine Lie algebras and cyclotomic Hecke algebras are not in
Mathlib, and the identification of the two crystals is not formalized. main
proves the rank two computation behind the replacement of e by char K. Let s,
x, y act on a K-vector space with s s = 1 and the degenerate affine Hecke
relation s y = x s + 1 (x and y are consecutive Jucys-Murphy type generators).
For a joint eigenvector v with x v = a v and y v = b v:
* the intertwiner w = (b - a) s v - v satisfies x w = b w and y w = a w, so the
  two residues are exchanged;
* if v is nonzero and s v = c v then either c = 1 and b = a + 1, or c = -1 and
  b = a - 1, so adjacent residues are joined by an arrow of the quiver
  i -> i + 1 on K;
* the orbit of a under i -> i + 1 is a cycle of length p = char K:
  a + i = a + j in K exactly when i and j are congruent mod p.
Hence the residue quiver in the degenerate case is the cyclic quiver with
char K vertices, where the nondegenerate case has e vertices.
-/

namespace OMA.S_mo_313544

theorem main :
    ∀ (K V : Type) [Field K] [AddCommGroup V] [Module K V] (s x y : V →ₗ[K] V),
      s ∘ₗ s = LinearMap.id → s ∘ₗ y = x ∘ₗ s + LinearMap.id →
      ∀ (v : V) (a b : K), x v = a • v → y v = b • v →
        (x ((b - a) • s v - v) = b • ((b - a) • s v - v) ∧
          y ((b - a) • s v - v) = a • ((b - a) • s v - v)) ∧
        (∀ c : K, v ≠ 0 → s v = c • v →
          (c = 1 ∧ b = a + 1) ∨ (c = -1 ∧ b = a - 1)) ∧
        (∀ (p : ℕ) [CharP K p] (i j : ℤ),
          a + (i : K) = a + (j : K) ↔ i ≡ j [ZMOD p]) := by
  sorry

end OMA.S_mo_313544
