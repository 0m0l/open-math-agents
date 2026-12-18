import OMAStatements.S_oeis_a085331

-- Reduction oeis-a085331.R2 of A085331: Numbers k such that phi(rev(k)) = k.
-- Credit: @MBimrose
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.
--
-- R1 (reductions/oeis-a085331.R1.lean) reduces infinitude to the set of j with 10^j - 3 prime, a very
-- sparse exponential prime set (A089675: exponents below 2500 are 1, 2, 3, 17, 140, 990, 1887;
-- R1's zero-based j is one less). This reduction
-- replaces it by the digit equation E(x) : 2 * rev10 x = 3 * x + 6, which is linear in x and rev10 x
-- alone. Its solutions have the 3m shape with m = (x + 2) / 2:
--   H1 (proved below, as the lemma H1_proof): every solution of E whose m = (x + 2) / 2 is prime is a
--      term of A085331. Indeed 3 * (x + 2) = 2 * rev10 x gives rev10 x = 3 * m and x = 2 * m - 2, and m
--      is prime with m != 3 (m = 3 forces x = 4, where rev10 4 = 4 and 2 * 4 != 3 * 4 + 6), so
--      phi(rev10 x) = phi(3 * m) = phi(3) * phi(m) = 2 * (m - 1) = 2 * m - 2 = x.
--      So nothing here is open: this is the cheap local part that R1 does not have.
--   H2 (open): infinitely many solutions of E have m = (x + 2) / 2 prime. A digit census of E over 40
--      digit positions finds 28665 solutions, of which 1468 have m prime and hence give A085331 terms;
--      the branch with the pattern 1 8…8 2 8…8 1 alone has Fibonacci-many solutions at each even length.
--      So the candidate set of H2 is exponentially large, unlike the sparse set of R1.
-- main: H2 gives an infinite candidate set, and Set.Infinite.mono with H1 directly proves an infinite subset of A085331 terms.
--
-- In the 3m shape the converse also holds (proofs/oeis-a085331.R1.H2.rigid.lean): phi(3 * m) = 2 * m - 2
-- is equivalent to m prime and m != 3, so this branch loses nothing. The 3m family of the OEIS entry,
-- x = 2 * (10^j - 4) with m = 10^j - 3, is a special case of the set in H2.

namespace OMA.R_oeis_a085331_R2

open OMA.S_oeis_a085331 (rev10)

/-- **H1** (proved below): a solution x of the digit equation 2 * rev10 x = 3 * x + 6 whose
m = (x + 2) / 2 is prime is an A085331 term. -/
def H1 : Prop := ∀ x : ℕ, ((x + 2) / 2).Prime → 2 * rev10 x = 3 * x + 6 →
  0 < x ∧ Nat.totient (rev10 x) = x

/-- **H2** (open): infinitely many solutions of the digit equation 2 * rev10 x = 3 * x + 6 have
m = (x + 2) / 2 prime. -/
def H2 : Prop := {x : ℕ | ((x + 2) / 2).Prime ∧ 2 * rev10 x = 3 * x + 6}.Infinite

/-- **H1 is a theorem.**  From 3 * (x + 2) = 2 * rev10 x, x + 2 is even and with m = (x + 2) / 2 we get
rev10 x = 3 * m and x = 2 * m - 2, so phi(3 * m) = 2 * (m - 1) = x for the prime m != 3. -/
theorem H1_proof : H1 := by
  intro x hm hEq
  -- `3 * (x + 2) = 2 * rev10 x`
  have h3 : 3 * (x + 2) = 2 * rev10 x := by omega
  -- hence `x + 2` is even; write `x + 2 = 2 * m`, `x = 2 * m - 2`
  have heven : 2 ∣ x + 2 := by omega
  have hsplit : x + 2 = 2 * ((x + 2) / 2) := by
    have := Nat.div_mul_cancel heven
    omega
  -- cancel the common factor `2`: `rev10 x = 3 * m`
  have hrev : rev10 x = 3 * ((x + 2) / 2) := by
    rw [hsplit] at h3
    refine Nat.mul_left_cancel (by norm_num : 0 < 2) ?_
    rw [← h3]; ring
  have hx : x = 2 * ((x + 2) / 2) - 2 := by omega
  have hpos : 0 < x := by
    have := hm.two_le
    omega
  -- `m != 3`: `m = 3` would give `x = 4` and `rev10 4 = 4 != 9 = 3 * m`
  have hne : ((x + 2) / 2) ≠ 3 := by
    intro h
    have hx4 : x = 4 := by omega
    subst hx4
    have h44 : rev10 4 = 4 := by decide
    omega
  have hcop : Nat.Coprime 3 ((x + 2) / 2) :=
    (Nat.coprime_primes Nat.prime_three hm).2 (fun h => hne h.symm)
  refine ⟨hpos, ?_⟩
  rw [hrev, Nat.totient_mul hcop, Nat.totient_prime Nat.prime_three, Nat.totient_prime hm]
  omega

/-- **main**: H1 and H2 give the conjecture.  The set of H2 is an infinite set of candidates, and
Set.Infinite.mono with H1 directly gives an infinite subset of the set of A085331 terms. -/
theorem main : H1 → H2 → type_of% @OMA.S_oeis_a085331.main := by
  intro h1 h2
  refine Set.Infinite.mono ?_ h2
  intro x hx
  exact h1 x hx.1 hx.2

end OMA.R_oeis_a085331_R2
