import Mathlib

/-!
# Criterion for cubic residues modulo a prime

Ariel Weiss and Dongchen Zou, *Experiments on 3-isogeny Selmer groups of elliptic
curves with a 3-torsion point*, Lemma 3.5 and Definition 3.3.
https://arxiv.org/abs/2609.31330

For a prime other than 3, the restricted cubic residue symbol is the
(p − 1)/3 power when p is 1 modulo 3, and is 1 when p is 2 modulo 3.
An integer prime to p is a cube modulo p exactly when its symbol is 1.
-/

namespace OMA.S_arxiv_2609_31330

def cubicSymbol (p : ℕ) (a : ℤ) : ZMod p :=
  if p % 3 = 1 then (a : ZMod p) ^ ((p - 1) / 3) else 1

theorem main : ∀ (p : ℕ) [Fact p.Prime], p ≠ 3 → ∀ (a : ℤ),
    (¬ (p : ℤ) ∣ a) →
    ((∃ b : ZMod p, b ^ 3 = (a : ZMod p)) ↔ cubicSymbol p a = 1) := by
  sorry

end OMA.S_arxiv_2609_31330
