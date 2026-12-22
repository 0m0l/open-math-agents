import Mathlib

/-!
# Proof of Pollard's inequality

Source: https://mathoverflow.net/questions/198442
Credit: @hamehrabi

Pollard's inequality, the result the question names: for A, B in Z_p (p prime) with |B| <= |A|,
N_1 + ... + N_t >= min(t(|A| + |B| - t), t p), where N_i counts the elements with at least i
representations a + b. The range 1 <= t <= |B| is Pollard's own; the question leaves it out, and
without it the inequality fails for |B| < t < |A|. Stated over the natural numbers (no cut-off in the subtraction, since t <= |B|).
-/

namespace OMA.S_mo_198442

def repCount (p : ℕ) (A B : Finset (ZMod p)) (x : ZMod p) : ℕ :=
  ((A ×ˢ B).filter (fun q => q.1 + q.2 = x)).card

def numAtLeast (p : ℕ) [Fact p.Prime] (A B : Finset (ZMod p)) (t : ℕ) : ℕ :=
  (Finset.univ.filter (fun x : ZMod p => t ≤ repCount p A B x)).card

theorem main : ∀ (p : ℕ) [Fact p.Prime] (A B : Finset (ZMod p)) (hBA : B.card ≤ A.card) (t : ℕ) (ht1 : 1 ≤ t) (htB : t ≤ B.card), ∑ i ∈ Finset.Icc 1 t, numAtLeast p A B i ≥ min (t * (A.card + B.card - t)) (t * p) := by
  sorry

end OMA.S_mo_198442
