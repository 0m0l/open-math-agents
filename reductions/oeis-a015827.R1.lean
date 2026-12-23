import OMAStatements.S_oeis_a015827
import Mathlib

/-!
# A015827: three prime-pair families and a converse

Sources: https://oeis.org/A015827 and https://oeis.org/A015849
Robert Israel notes the families k = 6p and k = p in those entries.

Write k = cp and k+9 = dq with p,q primes occurring to the first power.
Then q-1 must divide sigma(c) times the distance from c+d to 9.
Above this explicit threshold we must have c+d = 9, and cancellation
leaves exactly three possibilities. This classifies all solutions in
the indicated range, including when the cofactors vary.

H2 asks for unbounded prime pairs on the union of three lines.
It is a sufficient condition for the conjecture and remains open.
-/

namespace OMA.R_oeis_a015827_R1
open ArithmeticFunction

/-- Exact classification when the possible nonzero remainder is too small. -/
def H1 : Prop := ∀ c d p q : ℕ, 0 < c → 0 < d → p.Prime → q.Prime →
    c.Coprime p → d.Coprime q → c * p + 9 = d * q →
    sigma 1 c * Nat.dist (c + d) 9 < q - 1 →
    (Nat.totient (c * p + 9) ∣ sigma 1 (c * p) ↔
      (c = 1 ∧ d = 8) ∨ (c = 3 ∧ d = 6) ∨ (c = 6 ∧ d = 3))

/-- The two primes may come from any one of the three families at each bound. -/
def H2 : Prop := ∀ N : ℕ, ∃ p q : ℕ, N < p ∧ N < q ∧ p.Prime ∧ q.Prime ∧
    (p + 9 = 8 * q ∨ p + 3 = 2 * q ∨ 2 * p + 3 = q)

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a015827.main := by
  intro classify pairs
  apply Set.infinite_of_forall_exists_gt
  intro N
  obtain ⟨p,q,hp,hq,pp,pq,h⟩ := pairs (N + 8)
  have make (c d : ℕ) (hcd : (c = 1 ∧ d = 8) ∨ (c = 3 ∧ d = 6) ∨ (c = 6 ∧ d = 3))
      (heq : c * p + 9 = d * q) :
      ∃ k ∈ {k : ℕ | k ≥ 1 ∧ Nat.totient (k + 9) ∣ sigma 1 k}, N < k := by
    have hc : 0 < c := by omega
    have hd : 0 < d := by omega
    have hbig := hp.trans_le (Nat.le_mul_of_pos_left p hc)
    refine ⟨c * p, ⟨by omega, ?_⟩, by omega⟩
    apply (classify c d p q hc hd pp pq
      (Nat.coprime_of_lt_prime hc.ne' (by omega) pp).symm
      (Nat.coprime_of_lt_prime hd.ne' (by omega) pq).symm heq ?_).mpr hcd
    rw [show c + d = 9 by omega, Nat.dist_self, mul_zero]
    omega
  rcases h with h | h | h
  · exact make 1 8 (by decide) (by omega)
  · exact make 3 6 (by decide) (by omega)
  · exact make 6 3 (by decide) (by omega)

end OMA.R_oeis_a015827_R1
