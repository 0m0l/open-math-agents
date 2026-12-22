import Mathlib

/-! # A weighted combinatorial sum over paths
Source: https://mathoverflow.net/questions/265979

For a finite vertex set and semiring edge weights, matrix powers are sums
of ordered walk weights. `Prefixes V n` records the n vertices preceding
the terminal vertex. The Kronecker delta in the empty case enforces the
specified initial vertex. Thus zero-length walks have weight one exactly
when their endpoints agree. No commutativity of multiplication is needed.
-/
universe u v
namespace OMA.S_mo_265979

def Prefixes (V : Type u) : ℕ → Type u
  | 0 => PUnit
  | n + 1 => Prefixes V n × V

instance {V : Type u} [Fintype V] (n : ℕ) : Fintype (Prefixes V n) := by
  induction n with
  | zero => exact inferInstanceAs (Fintype PUnit)
  | succ n ih => exact @instFintypeProd _ _ ih inferInstance

def walkWeight {V : Type u} {R : Type v} [DecidableEq V] [Semiring R]
    (A : Matrix V V R) : (n : ℕ) → V → V → Prefixes V n → R
  | 0, i, j, _ => if i = j then 1 else 0
  | n + 1, i, j, p => walkWeight A n i p.2 p.1 * A p.2 j

theorem main : ∀ (V : Type u) (R : Type v) [Fintype V] [DecidableEq V] [Semiring R]
    (A : Matrix V V R) (n : ℕ) (i j : V),
    (A ^ n) i j = ∑ p : Prefixes V n, walkWeight A n i j p := by
  sorry
end OMA.S_mo_265979
