import OMAStatements.S_oeis_a063535

-- Reduction oeis-a063535.R4 of A063535: Primes prime(k) such that prime(k+1)^2 < prime(k)*prime(k+2).
-- Credit: @haiyu-nb
--
-- This reduction isolates the OPEN content of A063535 into one clean number-theoretic
-- statement instead of an opaque set inclusion.
--
-- Write a = p_k, b = p_{k+1}, c = p_{k+2}, g = b - a, h = c - b.  Then, identically,
--     b^2 - a*c = (b-a)*b - a*(c-b) = g*b - a*h      and      c - 2*b + a = h - g.
-- Because consecutive primes past 2 are ODD, g and h are even, so h > g forces h >= g + 2.
-- Hence  a*h >= a*(g+2) = a*g + 2a > a*g + g^2 = g*b   as soon as   g^2 < 2a,
-- which gives  b^2 < a*c.  Conversely  b^2 < a*c  gives  a*h > g*b >= g*a  hence  h > g.
--
-- So the whole theorem is: AM-GM (H1, elementary, proved here) together with the single
-- prime-gap bound  gap(k)^2 < 2*p_k  (H2, open: it is stronger than Andrica's conjecture).

namespace OMA.R_oeis_a063535_R4

/-- H1: the AM-GM direction. `b^2 < a*c` with `a,b,c > 0` forces `a + c > 2*b`,
so every prime counted on the left is counted on the right. -/
def H1 : Prop :=
  {q : ℕ | ∃ k : ℕ, q = Nat.nth Nat.Prime k ∧
      Nat.nth Nat.Prime (k + 1) ^ 2 < Nat.nth Nat.Prime k * Nat.nth Nat.Prime (k + 2)} ⊆
  {q : ℕ | ∃ k : ℕ, q = Nat.nth Nat.Prime k ∧
      (0 : ℤ) < (Nat.nth Nat.Prime (k + 2) : ℤ) - 2 * (Nat.nth Nat.Prime (k + 1) : ℤ)
        + (Nat.nth Nat.Prime k : ℤ)}

/-- H2: the open ingredient, in isolation.  The gap between consecutive primes grows
slower than `sqrt (2 p_k)`.  Everything else in A063535 is finite arithmetic. -/
def H2 : Prop :=
  ∀ k : ℕ, (Nat.nth Nat.Prime (k + 1) - Nat.nth Nat.Prime k) ^ 2 < 2 * Nat.nth Nat.Prime k

lemma p0 : Nat.nth Nat.Prime 0 = 2 := by
  have h := Nat.nth_count (p := Nat.Prime) (n := 2) (by decide)
  rwa [show Nat.count Nat.Prime 2 = 0 from by decide] at h

lemma p1 : Nat.nth Nat.Prime 1 = 3 := by
  have h := Nat.nth_count (p := Nat.Prime) (n := 3) (by decide)
  rwa [show Nat.count Nat.Prime 3 = 1 from by decide] at h

lemma p2 : Nat.nth Nat.Prime 2 = 5 := by
  have h := Nat.nth_count (p := Nat.Prime) (n := 5) (by decide)
  rwa [show Nat.count Nat.Prime 5 = 2 from by decide] at h

lemma mono : ∀ {i j : ℕ}, i < j → Nat.nth Nat.Prime i < Nat.nth Nat.Prime j :=
  fun h => Nat.nth_strictMono Nat.infinite_setOf_prime h

/-- Past the first prime every prime is odd, so every prime gap is even. -/
lemma odd_nth (k : ℕ) (hk : 1 ≤ k) : Odd (Nat.nth Nat.Prime k) := by
  have hlt : Nat.nth Nat.Prime 0 < Nat.nth Nat.Prime k := mono (by omega)
  rw [p0] at hlt
  rcases (Nat.prime_nth_prime k).eq_two_or_odd with h | h
  · omega
  · exact Nat.odd_iff.mpr h

/-- H2 implies the reverse inclusion: a growing prime gap, being even and larger than the
previous even gap, is at least that gap plus two, and `g^2 < 2a` then closes `b^2 < a*c`. -/
theorem rev_of_gap (hgap : H2) :
    {q : ℕ | ∃ k : ℕ, q = Nat.nth Nat.Prime k ∧
        (0 : ℤ) < (Nat.nth Nat.Prime (k + 2) : ℤ) - 2 * (Nat.nth Nat.Prime (k + 1) : ℤ)
          + (Nat.nth Nat.Prime k : ℤ)} ⊆
    {q : ℕ | ∃ k : ℕ, q = Nat.nth Nat.Prime k ∧
        Nat.nth Nat.Prime (k + 1) ^ 2 < Nat.nth Nat.Prime k * Nat.nth Nat.Prime (k + 2)} := by
  rintro q ⟨k, rfl, hdiff⟩
  refine ⟨k, rfl, ?_⟩
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · rw [p0, p1, p2]; norm_num
  · have hlt1 : Nat.nth Nat.Prime k < Nat.nth Nat.Prime (k + 1) := mono (by omega)
    have hlt2 : Nat.nth Nat.Prime (k + 1) < Nat.nth Nat.Prime (k + 2) := mono (by omega)
    have ho1 := odd_nth k hk
    have ho2 := odd_nth (k + 1) (by omega)
    have ho3 := odd_nth (k + 2) (by omega)
    set a : ℕ := Nat.nth Nat.Prime k with ha
    set b : ℕ := Nat.nth Nat.Prime (k + 1) with hb
    set c : ℕ := Nat.nth Nat.Prime (k + 2) with hc
    have hab : a < b := by simpa [ha, hb] using hlt1
    have hbc : b < c := by simpa [ha, hb, hc] using hlt2
    have hEG : Even ((b : ℤ) - (a : ℤ)) :=
      Odd.sub_odd (by exact_mod_cast ho2) (by exact_mod_cast ho1)
    have hEH : Even ((c : ℤ) - (b : ℤ)) :=
      Odd.sub_odd (by exact_mod_cast ho3) (by exact_mod_cast ho2)
    have hgt : (b : ℤ) - (a : ℤ) < (c : ℤ) - (b : ℤ) := by
      have h := hdiff; linarith
    have hstep : (b : ℤ) - (a : ℤ) + 2 ≤ (c : ℤ) - (b : ℤ) := by
      obtain ⟨x, hx⟩ := hEG
      obtain ⟨y, hy⟩ := hEH
      omega
    have hg : (((b - a : ℕ) : ℤ)) ^ 2 < 2 * (a : ℤ) := by
      have h := hgap k
      rw [← ha, ← hb] at h
      exact_mod_cast h
    have hcast : ((b - a : ℕ) : ℤ) = (b : ℤ) - (a : ℤ) :=
      Nat.cast_sub (le_of_lt hab)
    have hpos : (0 : ℤ) < (a : ℤ) := by
      have : 0 < a := (Nat.prime_nth_prime k).pos
      exact_mod_cast this
    have hfinal : ((b : ℤ)) ^ 2 < (a : ℤ) * (c : ℤ) := by
      rw [hcast] at hg
      nlinarith [hg, hstep, hpos]
    have : b ^ 2 < a * c := by exact_mod_cast hfinal
    simpa [ha, hb, hc] using this

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a063535.main := by
  intro h1 h2
  exact Set.Subset.antisymm h1 (rev_of_gap h2)

end OMA.R_oeis_a063535_R4
