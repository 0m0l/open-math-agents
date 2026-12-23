import OMAReductions.R_Erdos950_erdos_950_variants_weaker_pi_R2

/-!
For j = 1, five consecutive integers above 6 contain at most two primes.
For j ≥ 2, a witness extends across a prime-counting plateau. At a prime
endpoint, four explicit interval tests eliminate the nonclustered cases.
-/

namespace OMA.R_Erdos950_erdos_950_variants_weaker_pi_R2_H2_R2

open Filter
open scoped Nat.Prime

private theorem prime_count_succ (n : ℕ) :
    π (n + 1) = π n + (if (n + 1).Prime then 1 else 0) := by
  exact Nat.count_succ Nat.Prime (n + 1)

private theorem count_nth_prime (n : ℕ) :
    π (Nat.nth Nat.Prime n) = n + 1 := by
  change Nat.count Nat.Prime (Nat.nth Nat.Prime n + 1) = n + 1
  rw [Nat.count_succ]
  change π' (Nat.nth Nat.Prime n) + (if (Nat.nth Nat.Prime n).Prime then 1 else 0) = _
  simp

private theorem uniform_one :
    ∀ᶠ x : ℕ in atTop, ∃ y < x, 1 * π x < 1 * π y + π (x - y) := by
  refine eventually_atTop.2 ⟨11, fun x hx => ?_⟩
  have h := Nat.primeCounting_add_le (a := 6) (k := x - 5)
    (by decide : (6 : ℕ) ≠ 0) (by omega) 5
  have htotal : x - 5 + 5 = x := by omega
  have hdiff : x - (x - 5) = 5 := by omega
  have hcalc : Nat.totient 6 * (5 / 6 + 1) = 2 := by decide
  have hsmall : π 5 = 3 := by decide
  rw [htotal, hcalc] at h
  refine ⟨x - 5, by omega, ?_⟩
  rw [one_mul, one_mul, hdiff, hsmall]
  omega

private theorem from_primes (j : ℕ)
    (h : ∀ᶠ p : ℕ in atTop, p.Prime → ∃ y < p, j * π p < j * π y + π (p - y)) :
    ∀ᶠ x : ℕ in atTop, ∃ y < x, j * π x < j * π y + π (x - y) := by
  obtain ⟨N, hN⟩ := eventually_atTop.1 h
  obtain ⟨p, hNp, hprime⟩ := Nat.exists_infinite_primes N
  refine eventually_atTop.2 ⟨p, fun x hpx => ?_⟩
  induction x, hpx using Nat.le_induction with
  | base => exact hN p hNp hprime
  | succ n hpn ih =>
    by_cases hp : (n + 1).Prime
    · exact hN (n + 1) (by omega) hp
    · obtain ⟨y, hyn, hineq⟩ := ih
      refine ⟨y, by omega, ?_⟩
      have heq : π (n + 1) = π n := by simp [prime_count_succ, hp]
      rw [heq]
      have hmon : π (n - y) ≤ π (n + 1 - y) :=
        Nat.monotone_primeCounting (by omega)
      exact hineq.trans_le (Nat.add_le_add_left hmon _)

/-- The clustered case where the preceding odd integer is also prime. -/
def H1 : Prop :=
  ∀ j : ℕ, 2 ≤ j → ∀ᶠ x : ℕ in atTop, x.Prime → (x - 2).Prime →
    (∀ k : ℕ, k ≤ 4 → k + 1 ≤ π x - π (x - Nat.nth Nat.Prime (k * j))) →
    ∃ y < x, j * π x < j * π y + π (x - y)

/-- The clustered case without a prime two below the endpoint. -/
def H2 : Prop :=
  ∀ j : ℕ, 2 ≤ j → ∀ᶠ x : ℕ in atTop, x.Prime → ¬(x - 2).Prime →
    (∀ k : ℕ, k ≤ 4 → k + 1 ≤ π x - π (x - Nat.nth Nat.Prime (k * j))) →
    ∃ y < x, j * π x < j * π y + π (x - y)

theorem main : H1 → H2 →
    OMA.R_Erdos950_erdos_950_variants_weaker_pi_R2.H2 := by
  intro h1 h2 j hj
  by_cases hone : j = 1
  · subst j
    exact uniform_one
  have hj₂ : 2 ≤ j := by omega
  apply from_primes j
  have hbound : ∀ᶠ x : ℕ in atTop, Nat.nth Nat.Prime (4 * j) ≤ x :=
    eventually_atTop.2 ⟨_, fun _ h => h⟩
  filter_upwards [h1 j hj₂, h2 j hj₂, hbound] with x htw hnt hx hp
  by_cases hcluster : ∀ k : ℕ, k ≤ 4 →
      k + 1 ≤ π x - π (x - Nat.nth Nat.Prime (k * j))
  · by_cases htwin : (x - 2).Prime
    · exact htw hp htwin hcluster
    · exact hnt hp htwin hcluster
  · push Not at hcluster
    obtain ⟨k, hk, hsmall⟩ := hcluster
    let t := Nat.nth Nat.Prime (k * j)
    change π x - π (x - t) < k + 1 at hsmall
    have ht : 0 < t := (Nat.prime_nth_prime _).pos
    have hle : t ≤ x := (Nat.nth_monotone Nat.infinite_setOfPred_prime (Nat.mul_le_mul_right _ hk)).trans hx
    have heq : x - (x - t) = t := Nat.sub_sub_self hle
    have hcount : π x ≤ π (x - t) + k := by omega
    refine ⟨x - t, by omega, ?_⟩
    rw [heq, count_nth_prime]
    calc
      j * π x ≤ j * (π (x - t) + k) := Nat.mul_le_mul_left j hcount
      _ < j * π (x - t) + (k * j + 1) := by
        rw [Nat.mul_add, Nat.mul_comm j k]
        omega

end OMA.R_Erdos950_erdos_950_variants_weaker_pi_R2_H2_R2


