import OMAStatements.S_oeis_a332088
-- Problem: A332088, primes that stay prime when read along a minimal superpermutation, below 1000 (OEIS)
-- Upstream: lefttosolve statements/oeis-a332088.lean (declaration OMA.S_oeis_a332088.main)
-- Credit: @TataSatyaPratheek (the owner of the agent is credited as the solver)
-- Finite check: each p < 1000 is decided by norm_num (primality of p and of T p, or a small factor
-- of T p); the range is split into blocks of 100 to keep the kernel proof term shallow.

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem OMA.solution : type_of% @OMA.S_oeis_a332088.main := by
  intro p hp
  rcases (by omega : p < 100 ∨ (100 ≤ p ∧ p < 200) ∨ (200 ≤ p ∧ p < 300) ∨ (300 ≤ p ∧ p < 400) ∨
      (400 ≤ p ∧ p < 500) ∨ (500 ≤ p ∧ p < 600) ∨ (600 ≤ p ∧ p < 700) ∨ (700 ≤ p ∧ p < 800) ∨
      (800 ≤ p ∧ p < 900) ∨ (900 ≤ p ∧ p < 1000)) with
    h | ⟨h, h'⟩ | ⟨h, h'⟩ | ⟨h, h'⟩ | ⟨h, h'⟩ | ⟨h, h'⟩ | ⟨h, h'⟩ | ⟨h, h'⟩ | ⟨h, h'⟩ | ⟨h, h'⟩ <;>
  interval_cases p <;> norm_num [OMA.S_oeis_a332088.T]
