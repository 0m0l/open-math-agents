import Mathlib

/-!
# Countable fields have first-countable absolute Galois groups (ftcriterion+)

Source: https://arxiv.org/abs/2405.06612, Theorem `ftcriterion+` (the
self-contained Galois-theory sentence: if the field `k` is countable, then its
absolute Galois group `G_k = Gal(k^{sep}/k)` is first-countable).

Conventions mapped to Mathlib:
- `k^{sep}` is represented as `separableClosure k (AlgebraicClosure k)`.
- `Gal(k^{sep}/k)` carries Mathlib's `krullTopology` instance
  (open subgroups `E.fixingSubgroup` for finite subextensions `E/k` form a
  neighborhood basis of `1`).
- First-countability is `FirstCountableTopology`.

Not stated here:
- The motivic-homotopy implication that the étale site `(Sm/k)_{ét}` is of
  finite type (Conjecture `conjecture`) when `G_k` is first-countable.

Credit: @yhay81
-/

namespace OMA.S_arxiv_2405_06612

theorem main :
    ∀ (k : Type) [Field k] [Countable k],
      FirstCountableTopology
        (separableClosure k (AlgebraicClosure k) ≃ₐ[k]
          separableClosure k (AlgebraicClosure k)) := by
  sorry

end OMA.S_arxiv_2405_06612
