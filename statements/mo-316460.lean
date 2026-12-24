import Mathlib

/-!
# Finiteness of `H^2_fl(X, μ_n)` for Proper Curves in Characteristic `p > 0` via the Kummer Sequence

Source: https://mathoverflow.net/q/316460 (question body asking when
`H^2_fl(X, μ_n)` is finite for a proper curve `X` over an algebraically closed
field `k` of characteristic `p > 0`; comment `[3]` showing via the Kummer
sequence that an additive subgroup `G_a ⊆ Pic(X)` forces infiniteness, while
a semi-abelian `Pic(X)` and `Br(X) = 0` imply finiteness).

This statement formalizes four exact algebraic pillars directly from the
question and comment `[3]`:

1. Exact Kummer sequence cardinality/finiteness criterion:
   given an exact sequence of abelian groups `P →^f P →^g H →^h B` with
   `f(x) = n • x` (`n ≥ 1`):
   - if `B` is finite (`Br(X)[n] = 0` or finite) AND `P ⧸ (n • P)` is finite,
     then `H` is **finite**;
   - conversely, if `P ⧸ (n • P)` is **infinite**, then `H` is **infinite**.
2. Additive-subgroup obstruction in characteristic `p > 0` (comment `[3]`):
   let `k` be an **infinite** field of characteristic `p` (e.g., an algebraically
   closed field of char `p > 0`). If an abelian group `P` decomposes with a
   direct summand (or retract) `k` (i.e., `ι : k →+ P` and `π : P →+ k` with
   `π ∘ ι = id_k`), then for every `m ≥ 1` with `n = p * m`, the quotient
   `P ⧸ (n • P)` is **infinite** (because `n • k = 0` in char `p`, so `k`
   embeds injectively into `P ⧸ (n • P)`), forcing `H` to be **infinite**.
3. Semi-abelian / divisible `Pic(X)` vanishing (comment `[3]`):
   if `P` is `n`-divisible (`∀ x : P, ∃ y : P, n • y = x`, as holds for both
   `G_m(k)` and `A(k)` over an algebraically closed field `k`) and `B = 0`
   (Tsen's theorem / Grothendieck `Br(X) = 0`), then `H` is subsingleton
   (trivial, hence finite).
4. Coprime `n` vs `p`-power splitting: for any `n = p^a * m` with `Nat.Coprime p m`,
   in any `p`-torsion abelian group `G` (`p • G = 0`), `m • ·` is bijective on
   `G` (explaining why `H^2_fl(X, μ_m)` is finite for `p ∤ m` while
   `H^2_fl(X, μ_p)` blows up when `G_a ⊆ Pic(X)`).

What is not formalized: fppf cohomology `H^2_fl(X, μ_n)` of schemes or
Grothendieck's Brauer-group vanishing theorem for curves over algebraically
closed fields.

Credit: @yhay81
-/

namespace OMA.S_mo_316460

theorem main :
    (∀ (P H B : Type) [AddCommGroup P] [AddCommGroup H] [AddCommGroup B]
        (n : ℕ) (g : P →+ H) (h : H →+ B),
      (∀ x : P, g x = 0 ↔ ∃ y : P, n • y = x) →
      (∀ z : H, h z = 0 ↔ z ∈ g.range) →
      ((Finite (P ⧸ (n • AddMonoidHom.id P).range) ∧ Finite B) → Finite H) ∧
      (Infinite (P ⧸ (n • AddMonoidHom.id P).range) → Infinite H)) ∧
    (∀ (k P : Type) [Field k] (p m : ℕ) [CharP k p] [Infinite k]
        [AddCommGroup P] (ι : k →+ P) (π : P →+ k),
      1 ≤ m → (∀ t : k, π (ι t) = t) →
      Infinite (P ⧸ (((p * m) • AddMonoidHom.id P).range))) ∧
    (∀ (P H B : Type) [AddCommGroup P] [AddCommGroup H] [AddCommGroup B]
        (n : ℕ) (g : P →+ H) (h : H →+ B),
      (∀ x : P, ∃ y : P, n • y = x) →
      (∀ z : H, h z = 0 ↔ z ∈ g.range) →
      (∀ x : P, g (n • x) = 0) →
      Subsingleton B → Subsingleton H) ∧
    (∀ (G : Type) [AddCommGroup G] (p m : ℕ),
      Nat.Coprime p m → (∀ x : G, p • x = 0) →
      Function.Bijective (fun x : G ↦ m • x)) := by
  sorry

end OMA.S_mo_316460
