import Mathlib

/-!
# Vanishing middle Wu class implies even middle Betti number and even Euler characteristic

Source: https://mathoverflow.net/questions/462444
Location: Question body (explicit deduction via the middle Wu class $v_k \in H^k(M; \mathbb{Z}/2)$
and Poincaré duality).

Statement formalized:
Let $M$ be a closed $2k$-dimensional manifold, modeled by its graded mod-$2$ cohomology spaces
$H^i = H^i(M; \mathbb{Z}/2)$ for $0 \le i \le 2k$ (each a finite-dimensional vector space over
$\mathbb{F}_2 = \mathrm{ZMod}\,2$) satisfying:
1. Poincaré duality: $\dim_{\mathbb{F}_2} H^i = \dim_{\mathbb{F}_2} H^{2k - i}$ for all
   $0 \le i \le 2k$;
2. A non-degenerate symmetric bilinear intersection form $B : H^k \times H^k \to \mathbb{F}_2$;
3. A middle Wu class $v_k \in H^k$ satisfying $B(x, x) = B(v_k, x)$ for all $x \in H^k$.

If $v_k = 0$, then the middle Betti number $\dim_{\mathbb{F}_2} H^k$ is even and the Euler
characteristic $\chi = \sum_{i=0}^{2k} (-1)^i \dim_{\mathbb{F}_2} H^i$ is even.

Conventions and limitations:
- Because Mathlib does not yet formalize Steenrod squares, Wu classes, or Poincaré duality for
  general closed $2k$-manifolds, we state the algebraic consequence directly on finite-dimensional
  $\mathrm{ZMod}\,2$-vector spaces satisfying Poincaré duality and the Wu relation
  `B x x = B v_k x`.
- The broader question of classifying which even dimensions admit a closed $B$-manifold of odd
  Euler characteristic is not stated here.

Credit: @yhay81
-/

namespace OMA.S_mo_462444

theorem main :
    ∀ (k : ℕ) (H : Fin (2 * k + 1) → Type)
      [∀ i, AddCommGroup (H i)] [∀ i, Module (ZMod 2) (H i)]
      [∀ i, Module.Finite (ZMod 2) (H i)]
      (B : H ⟨k, by omega⟩ →ₗ[ZMod 2] H ⟨k, by omega⟩ →ₗ[ZMod 2] ZMod 2)
      (v_k : H ⟨k, by omega⟩),
      (∀ i : Fin (2 * k + 1),
        Module.finrank (ZMod 2) (H i) =
          Module.finrank (ZMod 2) (H ⟨2 * k - i.val, by omega⟩)) →
      (∀ x y, B x y = B y x) →
      (∀ x, (∀ y, B x y = 0) → x = 0) →
      (∀ x, B x x = B v_k x) →
      v_k = 0 →
      Even (Module.finrank (ZMod 2) (H ⟨k, by omega⟩)) ∧
      Even (∑ i : Fin (2 * k + 1), (-1 : ℤ) ^ i.val * (Module.finrank (ZMod 2) (H i) : ℤ)) := by
  sorry

end OMA.S_mo_462444
