import OMAStatements.S_oeis_a182134

/-!
# Tracking primes at the upper endpoint of an A182134 window

Write U_n = p_n^(1+1/n). Once U_n is increasing, a window containing at
least three primes already supplies two for the next index. The only step
needing a new prime is when precisely two are present: p_(n+3) must enter
between U_n (included) and U_(n+1) (excluded). These critical indices form
OEIS A246782. We verify the initial counts through 16 by integer powers.

Credit: @perturbedmuffin
-/
namespace OMA.R_oeis_a182134_R1
open OMA.S_oeis_a182134

/-- Monotonicity of the upper endpoints, after clearing rational exponents. -/
def H1 : Prop :=
  ∀ n : ℕ, 16 ≤ n →
    nthPrime n ^ ((n+1)*(n+1)) ≤ nthPrime (n+1) ^ ((n+2)*n)

/-- If exactly two successor primes fit at n, a new prime enters by n+1. -/
def H2 : Prop :=
  ∀ n : ℕ, 16 ≤ n →
    nthPrime (n+2)^n < nthPrime n^(n+1) →
    nthPrime n^(n+1) ≤ nthPrime (n+3)^n →
    nthPrime (n+3)^(n+1) < nthPrime (n+1)^(n+2)

lemma nthPrime_gap {n : ℕ} (hn : 1 ≤ n) :
    nthPrime n < nthPrime (n+1) := by
  exact Nat.nth_strictMono Nat.infinite_setOfPred_prime
    (show n-1 < n+1-1 by omega)

lemma nthPrime_succ_le {n p : ℕ} (hn : 1 ≤ n) (hp : p.Prime)
    (h : nthPrime n < p) : nthPrime (n+1) ≤ p := by
  obtain ⟨i,rfl⟩ := Nat.subset_range_nth (show p ∈ Set.ofPred Nat.Prime from hp)
  have hs := Nat.nth_strictMono Nat.infinite_setOfPred_prime
  have hi : n-1 < i := hs.lt_iff_lt.mp h
  exact hs.monotone (show n+1-1 ≤ i by omega)

lemma window_one_iff {n : ℕ} (hn : 1 ≤ n) :
    a182134 n = 1 ↔
      nthPrime (n+1)^n < nthPrime n^(n+1) ∧ nthPrime n^(n+1) ≤ nthPrime (n+2)^n := by
  classical
  let W := (Finset.Icc (nthPrime n + 1) (nthPrime n ^ (n + 1))).filter
    (fun p => primeInWindow n p)
  have hmem (p : ℕ) : p ∈ W ↔ primeInWindow n p := by
    constructor
    · intro h
      exact (Finset.mem_filter.mp h).2
    · intro h
      obtain ⟨hlo, hprime, hpow⟩ := h
      have hle := le_self_pow₀ hprime.one_le (by omega : n ≠ 0)
      exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hlo, hle.trans hpow.le⟩, hlo,hprime,hpow⟩
  have h1 := nthPrime_gap hn
  have h2 := nthPrime_gap (show 1 ≤ n+1 by omega)
  have hp1 : (nthPrime (n+1)).Prime := Nat.prime_nth_prime _
  have hp2 : (nthPrime (n+2)).Prime := Nat.prime_nth_prime _
  change W.card = 1 ↔ _
  constructor
  · intro h
    obtain ⟨q,hq⟩ := Finset.card_eq_one.mp h
    have hqin : q ∈ W := hq ▸ Finset.mem_singleton_self q
    obtain ⟨hqlo,hqprime,hqpow⟩ := (hmem q).mp hqin
    have hfirst : nthPrime (n+1)^n < nthPrime n^(n+1) :=
      (Nat.pow_le_pow_left (nthPrime_succ_le hn hqprime hqlo) n).trans_lt hqpow
    refine ⟨hfirst, ?_⟩
    by_contra! hbad
    have ha := (hmem _).mpr ⟨h1,hp1,hfirst⟩
    have hb := (hmem _).mpr ⟨h1.trans h2,hp2,hbad⟩
    rw [hq,Finset.mem_singleton] at ha hb
    omega
  · rintro ⟨hl,hu⟩
    apply Finset.card_eq_one.mpr
    refine ⟨nthPrime (n+1), Finset.ext (fun p => ?_)⟩
    rw [Finset.mem_singleton, hmem]
    constructor
    · rintro ⟨hlo, hp, hw⟩
      have hmin := nthPrime_succ_le hn hp hlo
      by_contra! hne
      have hnext := nthPrime_succ_le (show 1 ≤ n+1 by omega) hp
        (show nthPrime (n+1) < p by omega)
      exact (not_lt_of_ge (hu.trans (Nat.pow_le_pow_left hnext n))) hw
    · rintro rfl
      exact ⟨h1,hp1,hl⟩

lemma first_sixteen
    (window_one_iff : ∀ n : ℕ, 1 ≤ n → (a182134 n = 1 ↔
      nthPrime (n+1)^n < nthPrime n^(n+1) ∧ nthPrime n^(n+1) ≤ nthPrime (n+2)^n))
    (n : ℕ) (hn : 1 ≤ n) (hn' : n ≤ 16) :
    a182134 n = 1 ↔ n = 1 ∨ n = 2 ∨ n = 3 ∨ n = 4 ∨ n = 8 := by
  let p (i : ℕ) := ([0,2,3,5,7,11,13,17,19,23,29,31,37,41,43,47,53,59,61] : List ℕ)[i]?.getD 0
  have certificate : ∀ i : Fin 19, 0 < i.val →
      (p i.val).Prime ∧ Nat.count Nat.Prime (p i.val) = i.val - 1 := by
    dsimp [p]
    decide +kernel
  have hprime (i : ℕ) (hi : 0 < i) (hi' : i < 19) : nthPrime i = p i := by
    obtain ⟨hp,hc⟩ := certificate ⟨i, hi'⟩ hi
    unfold nthPrime
    rw [← show Nat.count Nat.Prime (p i) = i-1 from hc]
    exact Nat.nth_count hp
  have arithmetic : ∀ j : Fin 17, 0 < j.val →
      (p (j.val+1)^j.val < p j.val^(j.val+1) ∧ p j.val^(j.val+1) ≤ p (j.val+2)^j.val ↔
      j.val = 1 ∨ j.val = 2 ∨ j.val = 3 ∨ j.val = 4 ∨ j.val = 8) := by
    dsimp [p]
    decide +kernel
  rw [window_one_iff n hn, hprime n hn (by omega), hprime (n+1) (by omega) (by omega),
    hprime (n+2) (by omega) (by omega)]
  exact arithmetic ⟨n, by omega⟩ hn

lemma seed : nthPrime 18 ^ 16 < nthPrime 16 ^ 17 := by
  have at_index (n p : ℕ) (hp : p.Prime) (h : Nat.count Nat.Prime p = n-1) :
      nthPrime n = p := by
    unfold nthPrime
    rw [← h]
    exact Nat.nth_count hp
  rw [at_index 18 61 (by decide) (by decide +kernel), at_index 16 53 (by decide) (by decide +kernel)]
  decide +kernel

lemma two_primes (h1 : H1) (h2 : H2) (n : ℕ) (hn : 16 ≤ n) :
    nthPrime (n+2)^n < nthPrime n^(n+1) := by
  induction n, hn using Nat.le_induction with
  | base => exact seed
  | succ n hn ih =>
    by_cases hin : nthPrime (n+3)^n < nthPrime n^(n+1)
    · have hs := Nat.pow_lt_pow_left hin (by omega : n+1 ≠ 0)
      rw [← pow_mul, ← pow_mul] at hs
      have hh := hs.trans_le (h1 n hn)
      rw [Nat.mul_comm n (n+1), pow_mul, pow_mul] at hh
      exact lt_of_not_ge (fun h => (not_le_of_gt hh) (Nat.pow_le_pow_left h n))
    · exact h2 n hn ih (le_of_not_gt hin)

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a182134.main := by
  intro h1 h2 n hn
  by_cases hsmall : n ≤ 16
  · exact first_sixteen (fun _ h => window_one_iff h) n hn hsmall
  · have htail := two_primes h1 h2 n (by omega)
    constructor
    · intro heq
      exact ((not_le_of_gt htail) ((window_one_iff hn).mp heq).2).elim
    · omega

end OMA.R_oeis_a182134_R1
