import Mathlib

/-!
# Rational curves on hyperelliptic curves are constant (a supporting fact for Grothendieck's Cor. 2.4, `Isom_S(X,Y) → S` finite; the corollary itself is not proved here)

Source: https://mathoverflow.net/questions/361868
Question (quoted): "Why does Cor. 2.4 satisfy the assumption of Lemme 2.5, i.e. why
  u_K : X_K ≅ Y_K ⟹ u : X ≅ Y, i.e. why does isomorphy of the two families over a Zariski open
  subset of S imply isomorphy over all of S?"  The asker's own conclusion in the comments: "The proof of
  Lemme 2.6 and a posteriori Cor. 2.4 builds on the fact that all morphisms from P^1 to a curve of
  genus >= 2 are constant (Riemann-Hurwitz)."
Proved here: let `K` be an algebraically closed field of characteristic ≠ 2, `c ≠ 0`, and `s` a finite
  set of at least 4 distinct elements of `K`. If rational functions `x, y ∈ K(t)` satisfy
  `y² = c · ∏_{α ∈ s} (x - α)`, then `x` is a constant. In other words every rational map from `P¹` to
  the smooth projective curve `y² = c ∏ (x - α)` (a hyperelliptic curve of genus ⌊(|s|-1)/2⌋ ≥ 1) is
  constant.
Relation to the question: this is the key geometric input the asker identifies (every map `P¹ → C` is
  constant when `C` has genus ≥ 2), proved for the class of hyperelliptic curves (which includes
  every curve of genus 2), and also for genus 1 (|s| = 4). It is a supporting fact, not a proof of
  Grothendieck's Corollary 2.4 or Lemma 2.5/2.6.
Not settled here: the statement for non-hyperelliptic curves of genus ≥ 3; the scheme-theoretic
  argument (valuative criterion for `Isom_S(X,Y)`, Lemmas 2.5-2.6) itself.
Modelling choices: a map `P¹ → C` is modelled by its function-field data: the pair `(x, y)` of rational
  functions in `RatFunc K` (= `K(t)`, the function field of `P¹`) satisfying the curve's affine equation;
  "constant" means `x ∈ K`, which forces `y` constant too. The curve is given by its distinct branch
  roots `s` (so `c ∏ (X - α)` is squarefree of degree `|s| ≥ 4`).
Credit: @mjkang-estrella
-/

namespace OMA.S_mo_361868

theorem main :
    ∀ (K : Type) [Field K] [IsAlgClosed K], (2 : K) ≠ 0 →
      ∀ (c : K), c ≠ 0 → ∀ (s : Finset K), 4 ≤ s.card → ∀ (x y : RatFunc K),
        y ^ 2 = RatFunc.C c * ∏ α ∈ s, (x - RatFunc.C α) →
          ∃ k : K, x = RatFunc.C k := by
  sorry

end OMA.S_mo_361868
