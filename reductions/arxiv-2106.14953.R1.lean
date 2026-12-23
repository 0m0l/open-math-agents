import OMAStatements.S_arxiv_2106_14953

/-!
# Reduction of powerfree sums of proper divisors to k = 2, 3 and k ≥ 4

For `k ≥ 2`, `Powerfree k` is monotone in `k`, holds at `1` and at every prime `p` (where
`s p = 1`, so `Powerfree k p ↔ Powerfree k (s p)` holds unconditionally for all primes), and
fails at `0` (`s 0 = 0`). Splitting `k ≥ 2` at the paper's known threshold (`k ≥ 4` vs `k ∈ {2, 3}`)
reduces `OMA.S_arxiv_2106_14953.main` to:
* `H1`: the open density-1 statement for `k = 2` and `k = 3`;
* `H2`: the density-1 statement for `4 ≤ k`.
-/

namespace OMA.R_arxiv_2106_14953_R1

open Filter Topology OMA.S_arxiv_2106_14953

private lemma powerfree_mono {k₁ k₂ n : ℕ} (hk : k₁ ≤ k₂) (h : Powerfree k₁ n) :
    Powerfree k₂ n := by
  refine ⟨h.1, fun p hp hd => h.2 p hp ?_⟩
  exact Nat.pow_dvd_pow p hk |>.trans hd

private lemma powerfree_one {k : ℕ} (hk : 1 ≤ k) : Powerfree k 1 := by
  refine ⟨one_ne_zero, fun p hp hd => ?_⟩
  have h1 : p ^ k = 1 := Nat.eq_one_of_dvd_one hd
  have h2 : 1 < p ^ k := one_lt_pow₀ hp.one_lt (by omega)
  omega

private lemma powerfree_prime {k p : ℕ} (hk : 2 ≤ k) (hp : p.Prime) : Powerfree k p := by
  refine ⟨hp.ne_zero, fun q hq hd => ?_⟩
  have hqp : q ∣ p := (dvd_pow_self q (by omega)).trans hd
  rcases hp.eq_one_or_self_of_dvd q hqp with h1 | rfl
  · exact absurd h1 hq.ne_one
  · have hle : q ^ k ≤ q := Nat.le_of_dvd hq.pos hd
    have hsq : q ^ 2 ≤ q ^ k := Nat.pow_le_pow_right hq.pos hk
    nlinarith [hq.two_le]

private lemma s_prime {p : ℕ} (hp : p.Prime) : s p = 1 := by
  simp [s, hp.properDivisors]

private lemma equiv_at_prime {k p : ℕ} (hk : 2 ≤ k) (hp : p.Prime) :
    Powerfree k p ↔ Powerfree k (s p) := by
  rw [s_prime hp]
  exact iff_of_true (powerfree_prime hk hp) (powerfree_one (by omega))

/-- Density-1 powerfree equivalence for `k = 2` and `k = 3`. -/
def H1 : Prop :=
  ∀ k : ℕ, (k = 2 ∨ k = 3) →
    Filter.Tendsto
      (fun N : ℕ => (({n : ℕ | n < N ∧ (Powerfree k n ↔ Powerfree k (s n))}).ncard : ℝ) / N)
      Filter.atTop (nhds 1)

/-- Density-1 powerfree equivalence for `4 ≤ k`. -/
def H2 : Prop :=
  ∀ k : ℕ, 4 ≤ k →
    Filter.Tendsto
      (fun N : ℕ => (({n : ℕ | n < N ∧ (Powerfree k n ↔ Powerfree k (s n))}).ncard : ℝ) / N)
      Filter.atTop (nhds 1)

theorem main : H1 → H2 → type_of% @OMA.S_arxiv_2106_14953.main := by
  intro hH1 hH2 k hk
  by_cases h4 : 4 ≤ k
  · exact hH2 k h4
  · have hk23 : k = 2 ∨ k = 3 := by omega
    exact hH1 k hk23

end OMA.R_arxiv_2106_14953_R1
