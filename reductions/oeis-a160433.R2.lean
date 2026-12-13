import OMAStatements.S_oeis_a160433

/-!
# A160433 via prime counts at factored offsets

Source: https://oeis.org/A160433, formalized by Sudharsan Rajendiran.

Dirichlet's theorem prevents the empty-set default for the least bad rank.
At that rank every prime factor of the offset exceeds n. Thus the semiprime
case starts at (n+1)^2, and the remaining case only at (n+1)^3. We ask for
counts strictly before these candidate primes, without any nth-prime, infimum
or limiting operation in the two subproblems.
-/

namespace OMA.R_oeis_a160433_R2

open OMA.S_oeis_a160433 Filter

/-- Count the preceding primes for a product of two primes, including squares. -/
def H1 : Prop :=
  ∀ n p q : ℕ, p.Prime → q.Prime → n < p → p ≤ q →
    (Nat.factorial n + p * q).Prime →
    let k := Nat.count (fun t : ℕ => t.Prime ∧ Nat.factorial n + 1 < t)
      (Nat.factorial n + p * q) + 1
    2 ≤ k ∧ (2 ≤ n → 3 ≤ k) ∧
      Real.log ((n : ℝ) + 1) * Real.sqrt ((n : ℝ) + 1) / 2 < (k : ℝ)

/-- Count the preceding primes for offsets with at least three factors. -/
def H2 : Prop :=
  ∀ n p q r : ℕ, p.Prime → q.Prime → n < p → p ≤ q → q ≤ r →
    (Nat.factorial n + p * (q * r)).Prime →
    let k := Nat.count (fun t : ℕ => t.Prime ∧ Nat.factorial n + 1 < t)
      (Nat.factorial n + p * (q * r)) + 1
    2 ≤ k ∧ (2 ≤ n → 3 ≤ k) ∧
      Real.log ((n : ℝ) + 1) * Real.sqrt ((n : ℝ) + 1) / 2 < (k : ℝ)

-- A prime above n is coprime to n!, so Dirichlet gives a prime p
-- whose difference from n! has that prime as a proper divisor.
lemma exists_bad (n : ℕ) : ∃ k : ℕ, 1 ≤ k ∧ ¬ (primeAfter n k - Nat.factorial n).Prime := by
  obtain ⟨q, hnq, hq⟩ := Nat.exists_infinite_primes (n + 1)
  have hc : (Nat.factorial n).Coprime q :=
    (hq.coprime_factorial_of_lt (show n < q from hnq)).symm
  obtain ⟨p, hlarge, hp, hmod⟩ :=
    Nat.forall_exists_prime_gt_and_modEq (Nat.factorial n + q) hq.ne_zero hc
  let P : ℕ → Prop := fun r => r.Prime ∧ Nat.factorial n + 1 < r
  have hP : P p := ⟨hp, by have := hq.two_le; omega⟩
  classical
  refine ⟨Nat.count P p + 1, Nat.succ_pos _, ?_⟩
  have he : primeAfter n (Nat.count P p + 1) = p := by
    rw [primeAfter, Nat.add_sub_cancel]
    exact Nat.nth_count hP
  rw [he]
  intro h
  have := (Nat.dvd_prime_two_le h hq.two_le).mp hmod.symm.dvd'
  omega

lemma growth (h : ∀ n : ℕ, Real.log ((n : ℝ) + 1) * Real.sqrt ((n : ℝ) + 1) / 2 < (a n : ℝ)) :
    Filter.Tendsto a Filter.atTop Filter.atTop := by
  have hn : Tendsto (fun n : ℕ => (n : ℝ) + 1) atTop atTop :=
    tendsto_atTop_add_const_right atTop (1 : ℝ) tendsto_natCast_atTop_atTop
  apply (tendsto_natCast_atTop_iff (R := ℝ)).mp
  refine tendsto_atTop_mono (fun n => (h n).le) ?_
  exact ((Real.tendsto_log_atTop.comp hn).atTop_mul_atTop₀
    (Real.tendsto_sqrt_atTop.comp hn)).atTop_div_const zero_lt_two

lemma split_factor {d : ℕ} (hd : 2 ≤ d) (hc : ¬ d.Prime) :
    ∃ r : ℕ, d.minFac ≤ r ∧ d = d.minFac * r :=
  ⟨d / d.minFac, Nat.minFac_le_div (by omega) hc,
    (Nat.mul_div_cancel' (Nat.minFac_dvd d)).symm⟩

lemma at_offset (hs : H1) (ht : H2) (n d : ℕ) (hd : 2 ≤ d) (hc : ¬ d.Prime)
    (hu : (Nat.factorial n + d).Prime) :
    let k := Nat.count (fun t : ℕ => t.Prime ∧ Nat.factorial n + 1 < t)
      (Nat.factorial n + d) + 1
    2 ≤ k ∧ (2 ≤ n → 3 ≤ k) ∧
      Real.log ((n : ℝ) + 1) * Real.sqrt ((n : ℝ) + 1) / 2 < (k : ℝ) := by
  have hp : d.minFac.Prime := Nat.minFac_prime (by omega)
  have hn : n < d.minFac := by
    by_contra! h
    have hv := dvd_add (hp.dvd_factorial.mpr h) (Nat.minFac_dvd d)
    have he := (Nat.dvd_prime_two_le hu hp.two_le).mp hv
    have := Nat.minFac_le (show 0 < d by omega)
    have := Nat.factorial_pos n
    omega
  obtain ⟨s, hps, he⟩ := split_factor hd hc
  by_cases hs' : s.Prime
  · rw [he] at hu ⊢
    exact hs n _ _ hp hs' hn hps hu
  have h2 : 2 ≤ s := hp.two_le.trans hps
  have hq : s.minFac.Prime := Nat.minFac_prime (by omega)
  have hpq : d.minFac ≤ s.minFac :=
    Nat.minFac_le_of_dvd hq.two_le ((Nat.minFac_dvd s).trans ⟨d.minFac, he.trans (Nat.mul_comm _ _)⟩)
  obtain ⟨r, hr, er⟩ := split_factor h2 hs'
  rw [he, er] at hu ⊢
  exact ht n _ _ _ hp hq hn hpq hr hu

lemma at_rank (hs : H1) (ht : H2) (n : ℕ) :
    2 ≤ a n ∧ (2 ≤ n → 3 ≤ a n) ∧
      Real.log ((n : ℝ) + 1) * Real.sqrt ((n : ℝ) + 1) / 2 < (a n : ℝ) := by
  have hbad : 1 ≤ a n ∧ ¬ (primeAfter n (a n) - Nat.factorial n).Prime :=
    Nat.sInf_mem (s := {k | 1 ≤ k ∧ ¬ (primeAfter n k - Nat.factorial n).Prime})
      (exists_bad n)
  have hinf : (Set.ofPred (fun t : ℕ => t.Prime ∧ Nat.factorial n + 1 < t)).Infinite := by
    apply Set.infinite_of_forall_exists_gt
    intro b
    obtain ⟨p, hp, hp'⟩ := Nat.exists_infinite_primes (b + Nat.factorial n + 2)
    exact ⟨p, ⟨hp', by omega⟩, by omega⟩
  let u := primeAfter n (a n)
  have hu : u.Prime ∧ Nat.factorial n + 1 < u := Nat.nth_mem_of_infinite hinf (a n - 1)
  have hk : Nat.count (fun t : ℕ => t.Prime ∧ Nat.factorial n + 1 < t) u + 1 = a n := by
    rw [show u = Nat.nth (fun t : ℕ => t.Prime ∧ Nat.factorial n + 1 < t) (a n - 1) from rfl,
      Nat.count_nth_of_infinite hinf]
    omega
  have he : Nat.factorial n + (u - Nat.factorial n) = u := by omega
  have h := at_offset hs ht n (u - Nat.factorial n) (by omega) hbad.2 (he.symm ▸ hu.1)
  dsimp only at h
  rw [he, hk] at h
  exact h

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a160433.main := by
  intro hs ht
  have h := at_rank hs ht
  have hlog := fun n => (h n).2.2
  exact ⟨⟨fun n => (h n).1, fun n => (h n).2.1⟩, growth hlog, hlog⟩

end OMA.R_oeis_a160433_R2
