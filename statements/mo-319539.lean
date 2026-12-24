import Mathlib

/-!
# Unique `n`-Divisibility of `ker(Pic(V) → Pic(X))` via the Snake Lemma and Hensel Lifting

Source: https://mathoverflow.net/q/319539 (question body asking why
`ker(Pic(V) → Pic(X))` is uniquely divisible by `n` when `n` is prime to
`char(k)`, for a regular proper relative curve `V → Spec(O)` over a Henselian
DVR `O = k{t}` with closed fiber `X`; comment `[0]` noting that this follows
from proper base change and the surjectivity of `Pic(V) → Pic(X)`).

This statement formalizes four exact algebraic pillars directly from the
question and comment `[0]`:

1. Exact Snake-Lemma criterion for unique `n`-divisibility of `K = ker π`:
   given a surjective group homomorphism `π : P →+ Q` such that:
   - `P` is `n`-divisible (`∀ x : P, ∃ y : P, n • y = x`),
   - `π` restricts to a **bijection** between `n`-torsion subgroups `P[n]` and `Q[n]`
     (injective: `∀ x : P, n • x = 0 → π x = 0 → x = 0`, and surjective:
     `∀ q : Q, n • q = 0 → ∃ x : P, n • x = 0 ∧ π x = q`),
   then multiplication by `n` on `π.ker` is **bijective** (unique `n`-divisibility:
   `∀ x ∈ π.ker, ∃! y ∈ π.ker, n • y = x`).
2. Coprime `n` vs `char(k) = p` obstruction:
   in any nonzero `p`-torsion group `G` (modeling `1 + 𝔪` / `G_a` layers in
   characteristic `p`), multiplication by `p` is NOT injective (fails unique
   `p`-divisibility!), whereas multiplication by any `n` coprime to `p` IS
   bijective (uniquely `n`-divisible!).
3. Exact `p`-adic/Henselian simple-root derivative criterion for `f(X) = X^n - u`:
   over any field `k` of characteristic `p` with `p ∤ n`, the derivative
   `f'(1) = (n : k)` is nonzero (`IsUnit (n : k)`), so Hensel's lemma lifts the
   root `1` of `X^n - u` uniquely for every `u ≡ 1 (mod 𝔪)`; conversely, if
   `p ∣ n`, `f'(1) = 0` (Hensel smoothness fails!).
4. Unique `n`-th root cancellation on any uniquely `n`-divisible group:
   if `y ↦ n • y` is bijective on `K`, then `K` has trivial `n`-torsion and
   `K ⧸ (n • K)` is subsingleton.

What is not formalized: proper base change in étale cohomology for schemes
over Henselian DVRs or surjectivity of `Pic(V) → Pic(X)`.

Credit: @yhay81
-/

namespace OMA.S_mo_319539

theorem main :
    (∀ (P Q : Type) [AddCommGroup P] [AddCommGroup Q] (π : P →+ Q) (n : ℕ),
      (∀ x : P, ∃ y : P, n • y = x) →
      (∀ x : P, n • x = 0 → π x = 0 → x = 0) →
      (∀ q : Q, n • q = 0 → ∃ x : P, n • x = 0 ∧ π x = q) →
      Function.Bijective (fun x : π.ker ↦ (⟨n • x.1, by rw [AddMonoidHom.mem_ker, map_nsmul, show π x.1 = 0 from x.2, smul_zero]⟩ : π.ker))) ∧
    (∀ (k : Type) [Field k] (p n : ℕ) [CharP k p],
      (p ∣ n → (Polynomial.X ^ n - 1 : Polynomial k).derivative.eval 1 = 0) ∧
      (¬ p ∣ n → (Polynomial.X ^ n - 1 : Polynomial k).derivative.eval 1 ≠ 0)) ∧
    (∀ (G : Type) [AddCommGroup G] (p : ℕ),
      (∀ x : G, p • x = 0) →
      (∀ n : ℕ, Nat.Coprime p n → Function.Bijective (fun x : G ↦ n • x)) ∧
      ((∃ x : G, x ≠ 0) → ¬ Function.Injective (fun x : G ↦ p • x))) ∧
    (∀ (K : Type) [AddCommGroup K] (n : ℕ),
      Function.Bijective (fun x : K ↦ n • x) →
      (∀ x : K, n • x = 0 → x = 0) ∧
      Subsingleton (K ⧸ (n • AddMonoidHom.id K).range)) := by
  sorry

end OMA.S_mo_319539
