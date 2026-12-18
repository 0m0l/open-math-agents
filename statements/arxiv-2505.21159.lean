import Mathlib

/-!
# Ladders of segments: the spar/supp criterion and connectedness

Source: https://arxiv.org/abs/2505.21159, equivalence (2.4.10) and Lemma 2.4.2 (Matheus Brito
and Adriano Moura, "Imaginary modules arising from tensor products of snake modules")

Let h = N + 1. For half-integers i ≤ j the paper puts [i, j] = {k ∈ ℚ : i ≤ k ≤ j} and calls it a
segment if j - i ≤ h; its support is supp = j - i and its spectral parameter is spar = i + j. Two
segments overlap if they meet and neither of them equals their union. A segment s₂ covers s₁ if
they overlap, their union is a segment and spar(s₂) > spar(s₁). A sequence of segments
s_k = [i_k, j_k], 1 ≤ k ≤ l, is a ladder if i_1 < ... < i_l and j_1 < ... < j_l, and a connected
ladder if moreover s_{k+1} covers s_k for all k.

The theorem states two results of Section 2.4 for a sequence of segments:
* (2.4.10): it is a ladder if and only if
  spar(s_{k₂}) - spar(s_{k₁}) > |supp(s_{k₂}) - supp(s_{k₁})| for all k₁ < k₂;
* Lemma 2.4.2: if it is a ladder and s_l covers s_1, then it is a connected ladder.

Modelling notes. A segment is recorded by its pair of endpoints (i, j) in ℚ × ℚ, and its
underlying set is taken literally from the displayed definition, as the interval of rationals
from i to j. As in the text, a segment only needs half-integer endpoints with 0 ≤ j - i ≤ h; no
integrality of j - i is imposed. The sequence is indexed by Fin l, so s_1 is the entry 0 and s_l
the entry l - 1. The representation-theoretic results of the paper are not stated here.
-/

namespace OMA.S_arxiv_2505_21159

/-- The underlying set of the pair of endpoints `p = (i, j)`: the rationals `k` with
`i ≤ k ≤ j`. -/
def pts (p : ℚ × ℚ) : Set ℚ := Set.Icc p.1 p.2

/-- `p = (i, j)` is a segment for the Coxeter number `h`: the endpoints are half-integers,
`i ≤ j` and `j - i ≤ h`. -/
def IsSeg (h : ℕ) (p : ℚ × ℚ) : Prop :=
  (∃ a : ℤ, 2 * p.1 = a) ∧ (∃ b : ℤ, 2 * p.2 = b) ∧ p.1 ≤ p.2 ∧ p.2 - p.1 ≤ h

/-- The support `j - i` of `[i, j]`. -/
def supp (p : ℚ × ℚ) : ℚ := p.2 - p.1

/-- The spectral parameter `i + j` of `[i, j]`. -/
def spar (p : ℚ × ℚ) : ℚ := p.1 + p.2

/-- (2.4.1): the two segments meet and neither of them is equal to their union. -/
def Overlap (p q : ℚ × ℚ) : Prop :=
  (pts p ∩ pts q).Nonempty ∧ pts p ≠ pts p ∪ pts q ∧ pts q ≠ pts p ∪ pts q

/-- (2.4.2): `q` covers `p`: they overlap, their union is a segment and
`spar q > spar p`. -/
def Covers (h : ℕ) (q p : ℚ × ℚ) : Prop :=
  Overlap p q ∧ (∃ t : ℚ × ℚ, IsSeg h t ∧ pts t = pts p ∪ pts q) ∧ spar p < spar q

/-- (2.4.8): the left endpoints and the right endpoints are both strictly increasing. -/
def IsLadder {l : ℕ} (s : Fin l → ℚ × ℚ) : Prop :=
  StrictMono (fun k => (s k).1) ∧ StrictMono (fun k => (s k).2)

theorem main : ∀ (N l : ℕ) (s : Fin l → ℚ × ℚ), (∀ k, IsSeg (N + 1) (s k)) →
    (IsLadder s ↔
      ∀ k₁ k₂ : Fin l, k₁ < k₂ →
        |supp (s k₂) - supp (s k₁)| < spar (s k₂) - spar (s k₁)) ∧
    (IsLadder s → ∀ hl : 0 < l,
      Covers (N + 1) (s ⟨l - 1, Nat.sub_lt hl Nat.one_pos⟩) (s ⟨0, hl⟩) →
      ∀ (k : ℕ) (hk : k + 1 < l),
        Covers (N + 1) (s ⟨k + 1, hk⟩) (s ⟨k, Nat.lt_of_succ_lt hk⟩)) := by
  sorry

end OMA.S_arxiv_2505_21159
