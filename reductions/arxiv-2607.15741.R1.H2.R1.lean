import OMAReductions.R_arxiv_2607_15741_R1

/-!
# Wild primes in the torsion intersection quotient

The local method differs at the two small primes and at larger primes.
For a prime dividing the exponent N, either local bound is strong enough
to show the corresponding part of the ring cardinality divides N^(3N).
-/

-- Reduction arxiv-2607.15741.R1.H2.R1 of step arxiv-2607.15741.R1.H2
-- Credit: @pRizz

open Filter
open OMA.S_arxiv_2607_15741

open OMA.R_arxiv_2607_15741_R1

namespace OMA.R_arxiv_2607_15741_R1_H2_R1

/-- At 2 and 3 use the coefficient basis of the ramified cyclotomic extension
and the special mod-p² identities for signed sums of three tame roots. -/
def H1 : Prop :=
  ∀ N : ℕ, 0 < N → 6 ∣ N → ∀ p : ℕ, p.Prime → p < 5 → p ∣ N →
    (Nat.card (RingAt N)).factorization p ≤ (N.factorization p + 2) * N

/-- At p ≥ 5 use the sparsity of the ramified polynomial and count the tame
exceptions to the mod-p² bound by their distinct residue classes. -/
def H2 : Prop :=
  ∀ N : ℕ, 0 < N → 6 ∣ N → ∀ p : ℕ, p.Prime → 5 ≤ p → p ∣ N →
    (Nat.card (RingAt N)).factorization p ≤ (N.factorization p + 2) * N

/-- A wild divisor satisfying the local valuation bound divides a single power of the exponent. -/
theorem wild_dvd_pow_of_local {N n d : ℕ} (hN : 0 < N) (hn : 0 < n)
    (hd : d ∣ n) (hsupported : ∀ p : ℕ, p.Prime → p ∣ d → p ∣ N)
    (hbound : ∀ p : ℕ, p.Prime → p ∣ N →
      n.factorization p ≤ (3 * N) * N.factorization p) :
    d ∣ N ^ (3 * N) := by
  have hd0 := (Nat.pos_of_dvd_of_pos hd hn).ne'
  apply (Nat.factorization_le_iff_dvd hd0 (pow_ne_zero _ hN.ne')).mp
  intro p
  rw [Nat.factorization_pow]
  simp only [Finsupp.smul_apply, nsmul_eq_mul]
  by_cases hp0 : d.factorization p = 0
  · rw [hp0]
    exact Nat.zero_le _
  · have hp : p.Prime := by
      by_contra h
      exact hp0 (Nat.factorization_eq_zero_of_not_prime d h)
    have hpd := Nat.dvd_of_factorization_pos hp0
    exact ((Nat.factorization_le_iff_dvd hd0 hn.ne').mpr hd p).trans
      (hbound p hp (hsupported p hp hpd))

/-- The uniform factorization bound at primes dividing the exponent implies H2. -/
theorem H2_of_local_factorization_bound
    (hbound : ∀ N : ℕ, 0 < N → 6 ∣ N → ∀ p : ℕ, p.Prime → p ∣ N →
      (Nat.card (RingAt N)).factorization p ≤ (3 * N) * N.factorization p) : OMA.R_arxiv_2607_15741_R1.H2 := by
  intro ε hε
  have hlog : ∀ᶠ x : ℝ in atTop, ‖Real.log x‖ ≤ (ε / 3) * ‖x‖ :=
    Real.isLittleO_log_id_atTop.bound (by positivity)
  obtain ⟨N₀, hN₀⟩ := Filter.eventually_atTop.mp hlog.natCast_atTop
  refine ⟨max N₀ 1, fun N hN h6 d hd hs => ?_⟩
  have hNp : 0 < N := lt_of_lt_of_le Nat.zero_lt_one ((le_max_right N₀ 1).trans hN)
  let := finite_ringAt hNp
  have hcard : 0 < Nat.card (RingAt N) := Nat.card_pos
  have hpow := wild_dvd_pow_of_local hNp hcard hd hs (hbound N hNp h6)
  have hdpos : 0 < d := Nat.pos_of_dvd_of_pos hd hcard
  have hlogd : Real.log (d : ℝ) ≤ Real.log ((N : ℝ) ^ (3 * N)) := by
    apply Real.log_le_log (by exact_mod_cast hdpos)
    exact_mod_cast Nat.le_of_dvd (pow_pos hNp _) hpow
  have hNnonneg : (0 : ℝ) ≤ N := Nat.cast_nonneg N
  have hlogN : Real.log (N : ℝ) ≤ (ε / 3) * (N : ℝ) := by
    have h := hN₀ N ((le_max_left N₀ 1).trans hN)
    rw [Real.norm_of_nonneg hNnonneg] at h
    exact (Real.le_norm_self _).trans h
  calc
    Real.log (d : ℝ) ≤ Real.log ((N : ℝ) ^ (3 * N)) := hlogd
    _ = (3 * (N : ℝ)) * Real.log (N : ℝ) := by rw [Real.log_pow]; push_cast; ring
    _ ≤ (3 * (N : ℝ)) * ((ε / 3) * (N : ℝ)) :=
      mul_le_mul_of_nonneg_left hlogN (by positivity)
    _ = ε * (N : ℝ) ^ 2 := by ring

theorem main : H1 → H2 → OMA.R_arxiv_2607_15741_R1.H2 := by
  intro hsmall hlarge
  apply H2_of_local_factorization_bound
  intro N hN h6 p hp hpd
  have hlocal : (Nat.card (RingAt N)).factorization p ≤ (N.factorization p + 2) * N := by
    by_cases h : p < 5
    · exact hsmall N hN h6 p hp h hpd
    · exact hlarge N hN h6 p hp (by omega) hpd
  have hk := hp.factorization_pos_of_dvd hN.ne' hpd
  calc
    _ ≤ (N.factorization p + 2) * N := hlocal
    _ ≤ (3 * N.factorization p) * N := Nat.mul_le_mul_right N (by omega)
    _ = (3 * N) * N.factorization p := by ring

end OMA.R_arxiv_2607_15741_R1_H2_R1
