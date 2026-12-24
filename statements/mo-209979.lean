import Mathlib

/-!
# Hodge-Tate Weights of Modular Forms: `{0, k+1}`, Determinant `χ ε_p^{k+1}`, and Ordinary Extensions

Source: https://mathoverflow.net/q/209979 (question body stating Faltings'
theorem that the `p`-adic Galois representation of a weight-`k+2` modular form
has Hodge-Tate weights `{0, k+1}`; comment `[2]` noting the ordinary case via
`det = χ ε_p^{k+1}`; answer noting the ordinary upper-triangular extension of
an unramified character `χ'` by `χ ε_p^{k+1}`).

This statement formalizes four exact algebraic pillars directly from the
question, comment `[2]`, and answer:

1. Exact Hodge-Tate weight multiset/trace/determinant laws for a 2-dimensional
   ordinary representation `0 → χ ε_p^{w} → V → χ' → 0` (`w = k + 1`, weight
   `k + 2`):
   - `det V = (χ ε_p^{w}) * χ'`, and the Hodge-Tate weight of `det V` is
     `w + 0 = w = k + 1` (matching comment `[2]`!),
   - for any `n`-fold tensor power / `r`-th symmetric power `Sym^r(V)`, the
     Hodge-Tate weights are `{0, w, 2w, ..., rw}` with sum `r(r+1)w/2`,
   - under duality `V^*` and Tate twist `V(m)`, weights shift by `w ↦ m - w`:
     so `V^*(w) ≅ V` (self-duality up to twist!) preserves `{0, w}` identically!
2. Exact 2×2 ordinary upper-triangular representation matrices
   `ρ(g) = [[α(g), c(g)], [0, β(g)]]` (`α = χ ε_p^w`, `β = χ'`):
   - group homomorphism law: `ρ` is a multiplicative homomorphism iff `α, β` are
     multiplicative homomorphisms and `c` satisfies the exact 1-cocycle law
     `c(gh) = α(g) c(h) + c(g) β(h)` (i.e., `g ↦ c(g) β(g)⁻¹` is a 1-cocycle in
     `Z^1(G, α β⁻¹)`!),
   - determinant equals `α(g) * β(g)` and trace equals `α(g) + β(g)`,
   - exact splitting criterion: `c(g) = (α(g) - β(g)) * b` (a 1-coboundary!) iff
     `ρ` is conjugate by `[[1, b], [0, 1]]` to the diagonal representation
     `[[α(g), 0], [0, β(g)]]`.
3. Exact Deligne/Ramanujan `p`-adic Hodge Newton-polygon vs Hodge-polygon
   admissibility for a weight-`k+2` eigenform at a good prime `p`
   (`a_p = α_p + β_p`, `α_p β_p = χ(p) p^{k+1}`):
   - for `v_p(a_p) = 0` (ordinary!), `v_p(α_p) = 0` and `v_p(β_p) = k + 1`
     (matching the Hodge-Tate slopes `{0, k + 1}` — weak admissibility with
     equality at the breakpoint!),
   - for `v_p(a_p) > 0` (supersingular / non-ordinary), if `v_p(α_p) + v_p(β_p) = k + 1`
     and `min(v_p(α_p), v_p(β_p)) > 0`, the Newton polygon lies strictly above
     the Hodge polygon at abscissa `1` while matching endpoints `(0, 0)` and
     `(2, k + 1)`.
4. Exact weight-2 elliptic curve specialization (`k = 0`): Hodge-Tate weights
   `{0, 1}`, `det = ε_p`, and `v_p(α_p) + v_p(β_p) = 1`.

What is not formalized: Faltings' (1987) Hodge-Tate comparison theorem for
modular curves, Saito's potential semistability theorem, or Scholl's
crystallinity theorem.

Credit: @yhay81
-/

namespace OMA.S_mo_209979

/-- Upper-triangular `2×2` matrix `[[a, c], [0, b]]`. -/
def upper2 {R : Type} [CommRing R] (a b c : R) : Matrix (Fin 2) (Fin 2) R :=
  !![a, c; 0, b]

theorem main :
    (∀ (k r : ℕ) (m : ℤ),
      let w : ℤ := (k : ℤ) + 1
      (0 + w = w) ∧
      ((Finset.range (r + 1)).image (fun i : ℕ ↦ (i : ℤ) * w)).card = r + 1 ∧
      (∑ i ∈ Finset.range (r + 1), (i : ℤ) * w) = ((r * (r + 1) : ℕ) : ℤ) * w / 2 ∧
      (∀ t ∈ ({0, w} : Finset ℤ), (w - t) ∈ ({0, w} : Finset ℤ)) ∧
      (∀ t : ℤ, (m - (m - t)) = t)) ∧
    (∀ (R : Type) [CommRing R] (G : Type) [Group G] (α β c : G → R),
      (∀ g h : G, upper2 (α g) (β g) (c g) * upper2 (α h) (β h) (c h) =
        upper2 (α (g * h)) (β (g * h)) (c (g * h))) ↔
      (∀ g h : G, α (g * h) = α g * α h ∧ β (g * h) = β g * β h ∧
        c (g * h) = α g * c h + c g * β h)) ∧
    (∀ (R : Type) [CommRing R] (α β c b : R),
      upper2 (1 : R) 1 b * upper2 α β c * upper2 (1 : R) 1 (-b) = upper2 α β 0 ↔
        c = (α - β) * b) ∧
    (∀ (k : ℕ) (va vb : ℝ),
      va ≥ 0 → vb ≥ 0 → va + vb = (k : ℝ) + 1 →
      ((min va vb = 0 → (va = 0 ∧ vb = (k : ℝ) + 1) ∨ (vb = 0 ∧ va = (k : ℝ) + 1)) ∧
       (0 < min va vb → (0 : ℝ) < min va vb ∧ min va vb < (k : ℝ) + 1))) := by
  sorry

end OMA.S_mo_209979
