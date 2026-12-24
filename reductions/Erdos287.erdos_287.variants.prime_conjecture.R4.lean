import FormalConjectures.ErdosProblems.«287»

/-!
# Erdős Problem 287 — prime conjecture: an infinitude-plus-gap reduction

Credit: @xiaoxiaohu1453

Call a prime `p` good when `(p + 1) / 2` is prime as well. The target asks for a good
prime in every interval `[N, 2*N]` once `N` is large. The two hypotheses below split
that statement into an unboundedness half and a gap half:

* `H1` says only that good primes are unbounded — no density, no interval control.
* `H2` says that from some point on, consecutive good primes differ by a factor at
  most two, with an additive slack of two.

Both are consequences of the target: `H1` is the target with the interval information
dropped, and `H2` follows by applying the target at `N = q + 1` to a gap `p > 2 * q + 2`,
which forces a good prime strictly between the consecutive pair `q < p`.

Neither half alone gives the target: `H1` has no locality, and `H2` says nothing about
where the good primes are. Together they force a good prime into every `[N, 2*N]` past
the start: the least good prime above `2*N` and the largest good prime below it differ
by at most a factor two, so the latter sits above `N`; being below the least one above
`2*N`, it is at most `2*N`.
-/

namespace OMA.R_Erdos287_erdos_287_variants_prime_conjecture_R4

/-- Good primes are unbounded. -/
def H1 : Prop :=
  ∀ B : ℕ, ∃ p : ℕ, B ≤ p ∧ p.Prime ∧ ((p + 1) / 2).Prime

/-- Past some start, consecutive good primes are within a factor of two, plus two. -/
def H2 : Prop :=
  ∃ Q : ℕ, ∀ q p : ℕ, Q ≤ q → q.Prime → ((q + 1) / 2).Prime →
    p.Prime → ((p + 1) / 2).Prime → q < p →
    (∀ r : ℕ, r.Prime → ((r + 1) / 2).Prime → q < r → r < p → False) → p ≤ 2 * q + 2

theorem main : H1 → H2 → type_of% @Erdos287.erdos_287.variants.prime_conjecture := by
  intro h1 h2
  obtain ⟨Q, hQ⟩ := h2
  -- a good prime at or above the start of `H2`
  obtain ⟨G, hGQ, hGp, hGh⟩ := h1 Q
  refine ⟨max G 100, ?_⟩
  intro N hN
  classical
  have hGN : G ≤ N := le_trans (le_max_left _ _) hN
  -- the least good prime above `2 * N`
  have hex : ∃ p : ℕ, 2 * N < p ∧ p.Prime ∧ ((p + 1) / 2).Prime := by
    obtain ⟨p, hp, hpp, hph⟩ := h1 (2 * N + 1)
    exact ⟨p, by omega, hpp, hph⟩
  let p := Nat.find hex
  have hpP : 2 * N < p ∧ p.Prime ∧ ((p + 1) / 2).Prime := Nat.find_spec hex
  have hpmin : ∀ m : ℕ, 2 * N < m → m.Prime → ((m + 1) / 2).Prime → p ≤ m :=
    fun m hm hpr hph => Nat.find_min' hex ⟨hm, hpr, hph⟩
  -- `G` is good and lies below `p`, so the largest good prime below `p` is at least `G`
  have hGle : 3 ≤ p - 1 := by have := hpP.1; omega
  let q := Nat.findGreatest (fun r : ℕ => r.Prime ∧ ((r + 1) / 2).Prime) (p - 1)
  have hGp1 : G ≤ p - 1 := by omega
  have hqgood : q.Prime ∧ ((q + 1) / 2).Prime :=
    Nat.findGreatest_spec (P := fun r : ℕ => r.Prime ∧ ((r + 1) / 2).Prime) hGp1 ⟨hGp, hGh⟩
  have hqle : q ≤ p - 1 := Nat.findGreatest_le _
  have hqlt : q < p := by omega
  have hqG : G ≤ q := Nat.le_findGreatest hGp1 ⟨hGp, hGh⟩
  have hbetween : ∀ r : ℕ, r.Prime → ((r + 1) / 2).Prime → q < r → r < p → False := by
    intro r hr hrh hqr hrp
    have hrle : r ≤ p - 1 := by omega
    have : r ≤ q := Nat.le_findGreatest hrle ⟨hr, hrh⟩
    omega
  have hp2q : p ≤ 2 * q + 2 :=
    hQ q p (by omega) hqgood.1 hqgood.2 hpP.2.1 hpP.2.2 hqlt hbetween
  -- `q` lies where the target wants it
  have hqgeN : N ≤ q := by have := hpP.1; omega
  have hqle2N : q ≤ 2 * N := by
    by_contra! h
    have : p ≤ q := hpmin q h hqgood.1 hqgood.2
    omega
  exact ⟨q, hqgood.1, hqgeN, hqle2N, hqgood.2⟩

end OMA.R_Erdos287_erdos_287_variants_prime_conjecture_R4
