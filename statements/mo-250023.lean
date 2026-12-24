import Mathlib

/-!
# Brauer group of $\mathbb{P}^1_K \times_K \mathbb{P}^1_K$ and triviality over finite fields

Source: https://mathoverflow.net/questions/250023
Location: Comment [7] (for any field $K$, the pullback $\mathrm{Br}(K) \to \mathrm{Br}(\mathbb{P}^1_K)$
is an isomorphism, hence $\mathrm{Br}(K) \to \mathrm{Br}(\mathbb{P}^1_K \times_K \mathbb{P}^1_K)$
is an isomorphism, and by Wedderburn's theorem $\mathrm{Br}(\mathbb{P}^1_K \times_K \mathbb{P}^1_K)$
is trivial for finite fields $K$) and comment [1] (the explicit pullback/purity diagram chase
deducing $\mathrm{Br}(\mathbb{P}^1_K) \xrightarrow{\sim} \mathrm{Br}(\mathbb{P}^1_K \times_K \mathbb{P}^1_K)$
from injectivity of $\mathrm{Br}(\mathbb{P}^1_K \times_K \mathbb{P}^1_K) \to \mathrm{Br}(\mathbb{P}^1_L)$
and $\mathrm{Br}(L) \xrightarrow{\sim} \mathrm{Br}(\mathbb{P}^1_L)$).

Statement formalized:
1. (Diagram chase of comment [1] and comment [7]) Given abelian groups `BrK`, `BrP1`, `BrL`,
   `BrP1L`, `BrX` (representing $\mathrm{Br}(K)$, $\mathrm{Br}(\mathbb{P}^1_K)$, $\mathrm{Br}(L)$,
   $\mathrm{Br}(\mathbb{P}^1_L)$, $\mathrm{Br}(\mathbb{P}^1_K \times_K \mathbb{P}^1_K)$) and
   pullback homomorphisms `fK : BrK →+ BrP1`, `fL : BrL →+ BrP1L`, `p2 : BrP1 →+ BrX`,
   `r : BrX →+ BrP1` (restriction to $\{[0,1]\} \times \mathbb{P}^1_K$), `i : BrX →+ BrP1L`
   (restriction to the generic fiber $\mathbb{P}^1_L$), `g : BrP1 →+ BrL` (restriction to the
   generic point $\operatorname{Spec} L$), and `s : BrP1L →+ BrL` (restriction to
   $\{[0,1]\} \times \operatorname{Spec} L$), assuming `fK` and `fL` are bijective, `i` is
   injective, and the geometric functoriality identities `r ∘ p2 = id`, `i ∘ p2 = fL ∘ g`,
   `s ∘ fL = id`, and `s ∘ i = g ∘ r` hold:
   - `p2 : BrP1 →+ BrX` is bijective;
   - `p2.comp fK : BrK →+ BrX` is a group isomorphism (`AddEquiv`);
   - if `BrK` is trivial (`Subsingleton BrK`), then `BrX` is trivial (`Subsingleton BrX`).
2. (Wedderburn's theorem on central division algebras over finite fields) For every finite field
   `K` and every central division algebra `D` over `K` (a `DivisionRing` with `[Algebra K D]`
   such that every element commuting with `D` lies in the image of `algebraMap K D`, and
   `Module.Finite K D`), the structure map `algebraMap K D : K →ₐ[K] D` is a `K`-algebra
   isomorphism (so every class in the classical Brauer group of `K` is trivial).

Conventions and limitations:
- Models the scheme-theoretic Brauer groups and pullback maps axiomatically via abelian groups
  and homomorphisms satisfying the functoriality and purity hypotheses stated in comment [1],
  since étale/Azumaya Brauer groups of schemes are not yet developed in Mathlib.
- The finite-field triviality of central division algebras is proved unconditionally in Mathlib
  using Wedderburn's little theorem (`CommRing` instance / `mul_comm` for finite division rings).
- The étale-cohomology computation for a general product of higher-genus curves $C_1 \times C_2$
  in the answer is not stated here.

Credit: @yhay81
-/

namespace OMA.S_mo_250023

theorem main :
    (∀ (BrK BrP1 BrL BrP1L BrX : Type)
      [AddCommGroup BrK] [AddCommGroup BrP1] [AddCommGroup BrL]
      [AddCommGroup BrP1L] [AddCommGroup BrX]
      (fK : BrK →+ BrP1) (fL : BrL →+ BrP1L)
      (p2 : BrP1 →+ BrX) (r : BrX →+ BrP1) (i : BrX →+ BrP1L)
      (g : BrP1 →+ BrL) (s : BrP1L →+ BrL),
      Function.Bijective fK →
      Function.Bijective fL →
      Function.Injective i →
      (∀ b : BrP1, r (p2 b) = b) →
      (∀ b : BrP1, i (p2 b) = fL (g b)) →
      (∀ c : BrL, s (fL c) = c) →
      (∀ a : BrX, s (i a) = g (r a)) →
      Function.Bijective p2 ∧
      (∃ e : BrK ≃+ BrX, ∀ x : BrK, e x = p2 (fK x)) ∧
      (Subsingleton BrK → Subsingleton BrX)) ∧
    (∀ (K D : Type) [Field K] [Finite K] [DivisionRing D] [Algebra K D] [Module.Finite K D],
      (∀ x : D, (∀ y : D, x * y = y * x) → x ∈ Set.range (algebraMap K D)) →
      Function.Bijective (algebraMap K D)) := by
  sorry

end OMA.S_mo_250023
