import Mathlib.Algebra.MvPolynomial.Equiv
import Mathlib.RingTheory.Localization.FractionRing

/-!
# Cremona Groups over Finite and General Fields (MathOverflow 279254)

Formalization of MathOverflow 279254:
https://mathoverflow.net/questions/279254/plane-cremona-groups-over-finite-fields

For any field $k$ and dimension $d \in \mathbb{N}$, the Cremona group
$\mathrm{Cr}_d(k) = \operatorname{Aut}_k(k(X_1, \ldots, X_d))$ is the group of $k$-algebra
automorphisms of the rational function field `FractionRing (MvPolynomial (Fin d) k)`.

We establish core structural properties of $\mathrm{Cr}_d(k)$ over finite and general fields,
highlighting both what persists over finite fields (especially in dimension $d = 2$) and what
strictly separates finite fields from uncountable fields such as $\mathbb{C}$:
1. **Standard Cremona Involution ($d \ge 1$)**:
   For every field $k$ and $d \ge 1$, there is an element $\sigma \in \mathrm{Cr}_d(k)$ of order
   $2$ ($\sigma \neq 1$, $\sigma^2 = 1$) inverting every coordinate generator $X_i \mapsto X_i^{-1}$.
2. **de Jonquières Subgroup, Infinite-Order Monomial Shears, and Non-Abelianness ($d \ge 2$)**:
   For every field $k$ (including finite fields $\mathbb{F}_q$) and every $d \ge 2$ (in particular
   the plane Cremona group $\mathrm{Cr}_2(k)$):
   - There is an injective group homomorphism
     $\phi : \mathrm{Additive}(k[T]) \hookrightarrow \mathrm{Cr}_d(k)$ sending $f \in k[T]$ to the
     triangular de Jonquières automorphism $X_0 \mapsto X_0 + f(X_1)$, $X_i \mapsto X_i$ ($i \ge 1$);
     hence $\mathrm{Cr}_d(k)$ is infinite even when $k$ is finite.
   - If $\operatorname{char}(k) = p > 0$ (which holds for every finite field), every nontrivial
     element in the image of $\phi$ has order $p$, whereas in characteristic $0$ every nontrivial
     element in the image of $\phi$ has infinite order.
   - Even over finite fields of positive characteristic, $\mathrm{Cr}_d(k)$ is non-abelian and
     contains elements of infinite order (witnessed by the monomial shears
     $(X_0, X_1) \mapsto (X_0 X_1, X_1)$ and $(X_0, X_1) \mapsto (X_0, X_0 X_1)$).
3. **Cardinality Separation (Finite/Countable vs. Uncountable Fields)**:
   - Whenever $k$ is countable (in particular, whenever $k$ is finite), $\mathrm{Cr}_d(k)$ is
     countable for every $d \in \mathbb{N}$ (hence countably infinite for all $d \ge 2$, including
     $\mathrm{Cr}_2(\mathbb{F}_q)$).
   - For every field $k$ and $d \ge 1$, there is an injection $k \hookrightarrow \mathrm{Cr}_d(k)$
     given by translations $X_0 \mapsto X_0 + c$; hence whenever $k$ is uncountable (such as
     $k = \mathbb{C}$), $\mathrm{Cr}_d(k)$ is uncountable.
-/

namespace OMA.S_mo_279254

/-- The $d$-dimensional Cremona group $\mathrm{Cr}_d(k) = \operatorname{Aut}_k(k(X_1, \ldots, X_d))$
over a field $k$. -/
abbrev CremonaGroup (k : Type*) [Field k] (d : ℕ) : Type _ :=
  FractionRing (MvPolynomial (Fin d) k) ≃ₐ[k] FractionRing (MvPolynomial (Fin d) k)

/-- The canonical coordinate generator $X_i \in k(X_1, \ldots, X_d)$. -/
noncomputable abbrev coordGen (k : Type*) [Field k] {d : ℕ} (i : Fin d) :
    FractionRing (MvPolynomial (Fin d) k) :=
  algebraMap (MvPolynomial (Fin d) k) (FractionRing (MvPolynomial (Fin d) k)) (MvPolynomial.X i)

/-- Main theorem for MathOverflow 279254 on Cremona groups over finite and general fields. -/
theorem main :
    (∀ (k : Type*) [Field k] (d : ℕ), 1 ≤ d →
      ∃ σ : CremonaGroup k d,
        σ ≠ 1 ∧ σ * σ = 1 ∧
        ∀ i : Fin d, σ (coordGen k i) = (coordGen k i)⁻¹) ∧
    (∀ (k : Type*) [Field k] (d : ℕ), 2 ≤ d →
      (∃ φ : Multiplicative (Polynomial k) →* CremonaGroup k d,
        Function.Injective φ ∧
        (∀ p : ℕ, CharP k p → ∀ f : Multiplicative (Polynomial k), φ f ^ p = 1) ∧
        (CharZero k →
          ∀ f : Multiplicative (Polynomial k), f ≠ 1 → ∀ m : ℕ, m ≠ 0 → φ f ^ m ≠ 1)) ∧
      Infinite (CremonaGroup k d) ∧
      ∃ α β : CremonaGroup k d,
        (∀ m : ℕ, m ≠ 0 → α ^ m ≠ 1) ∧ α * β ≠ β * α) ∧
    (∀ (k : Type*) [Field k] (d : ℕ),
      (Countable k → Countable (CremonaGroup k d)) ∧
      (1 ≤ d → ∃ ι : k → CremonaGroup k d, Function.Injective ι) ∧
      (1 ≤ d → ¬ Countable k → ¬ Countable (CremonaGroup k d))) := by
  sorry

end OMA.S_mo_279254
