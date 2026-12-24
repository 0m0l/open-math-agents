import OMAStatements.S_oeis_a188820

namespace OMA.P_oeis_a188820

open OMA.S_oeis_a188820 Finset

-- The order-4 recurrence holds for every state u: the kernel checks the first instance,
-- and summing over the allowed next rows carries it from one height to the next.
theorem rec_all : ∀ k, ∀ u ∈ range 32, continuations (k + 6) u =
    2 * continuations (k + 5) u - 2 * continuations (k + 3) u + continuations (k + 2) u
  | 0 => by decide +kernel
  | k + 1 => fun u _ => (sum_congr rfl fun v hv => rec_all k v (mem_filter.1 hv).1).trans
    (by simp [sum_add_distrib, ← mul_sum]; rfl)

-- Closed form from height 2 on (the square is written as (n+1+1)^2 so that it matches the
-- statement's square after the case split n = m+1+1 in the main proof).
theorem cf : ∀ n, continuations (n + 2) 31 = 64 * (n + 1 + 1) ^ 2 - 48 * n - 87 - n % 2 * 9
  | 0 | 1 | 2 | 3 => by decide
  | k + 4 => by
    simp [rec_all, cf (k + 3), cf (k + 1), cf k]
    ring_nf
    omega

end OMA.P_oeis_a188820

open OMA.S_oeis_a188820 OMA.P_oeis_a188820 in
theorem OMA.solution : type_of% @OMA.S_oeis_a188820.main := by
  refine ⟨?_, ?_, fun
    | 0 | 1 | 2 | 3 | 4 | 5 => by decide
    | k + 6 => by simp [arrays, delayed, numerator, rec_all]; ring⟩ <;>
  rintro (_ | _ | m) h ⟨r, e⟩ <;> simp [arrays, cf] <;> omega
