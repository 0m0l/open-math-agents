import OMAReductions.R_Erdos368_erdos_368_upper_bound_R2

/-!
At scale X = 3^(k^j + 1), use the smoothness cutoff y = k^(2j+1).
The usual smooth-number density exponent 1 - j/(2j+1) exceeds 1/2.
Separate this one-variable estimate from a lower bound for the shift-one
correlation. The latter allows a factor k loss and an additive error.
-/

namespace OMA.R_Erdos368_erdos_368_upper_bound_R2_H2_R1

/-- The number of smooth integers eventually exceeds the square root of X. -/
def H1 : Prop :=
  ∀ j : ℕ, 1 ≤ j → ∃ K : ℕ, ∀ k ≥ K,
    let X := 3 ^ (k ^ j + 1)
    let S := (Finset.Ioc X (2 * X)).filter (fun n : ℕ => n.maxPrimeFac ≤ k ^ (2 * j + 1))
    X < S.card ^ 2

/-- Along unbounded scales the pair count is at least
the independent prediction divided by k, with error at most 1/k. -/
def H2 : Prop :=
  ∀ j : ℕ, 1 ≤ j → ∀ K : ℕ, ∃ k ≥ K,
    let X := 3 ^ (k ^ j + 1)
    let S := (Finset.Ioc X (2 * X)).filter (fun n : ℕ => n.maxPrimeFac ≤ k ^ (2 * j + 1))
    S.card ^ 2 ≤ X * (1 + k * (S.filter (fun n => n + 1 ∈ S)).card)

theorem main : H1 → H2 → OMA.R_Erdos368_erdos_368_upper_bound_R2.H2 := by
  intro density corr j hj N
  obtain ⟨K, hK⟩ := density j hj
  obtain ⟨k, hk, hc⟩ := corr j hj (max K (N + 2))
  have hd := hK k (by omega)
  let X : ℕ := 3 ^ (k ^ j + 1)
  let S := (Finset.Ioc X (2 * X)).filter (fun n : ℕ => n.maxPrimeFac ≤ k ^ (2 * j + 1))
  change S.card ^ 2 ≤ X * (1 + k * (S.filter (fun n => n + 1 ∈ S)).card) at hc
  have hp : 0 < (S.filter (fun n => n + 1 ∈ S)).card := by
    by_contra! hz
    rw [Nat.eq_zero_of_le_zero hz, mul_zero, add_zero, mul_one] at hc
    exact hd.not_ge hc
  obtain ⟨n, hn⟩ := Finset.card_pos.mp hp
  obtain ⟨ha, hb⟩ := Finset.mem_filter.mp hn
  obtain ⟨hi, hna⟩ := Finset.mem_filter.mp ha
  have hnb := (Finset.mem_filter.mp hb).2
  have hx : 3 ^ (k ^ j + 1) < n := (Finset.mem_Ioc.mp hi).1
  have hk' : k ≤ k ^ j := Nat.le_self_pow (by omega) k
  have hbig : k ^ j + 1 < 3 ^ (k ^ j + 1) := Nat.lt_pow_self (by decide)
  refine ⟨n, by omega, ?_⟩
  have hprod : 1 < n * (n + 1) := by nlinarith
  have prime := Nat.prime_maxPrimeFac_of_one_lt _ hprod
  have bound : Erdos368.F n ≤ k ^ (2 * j + 1) := by
    rcases prime.dvd_mul.mp Nat.maxPrimeFac_dvd with h | h
    · exact (Nat.le_maxPrimeFac (by omega) prime h).trans hna
    · exact (Nat.le_maxPrimeFac (by omega) prime h).trans hnb
  have hl : k ^ j + 1 ≤ Nat.log 3 n := Nat.le_log_of_pow_le (by decide) hx.le
  calc
    Erdos368.F n ^ j ≤ (k ^ (2 * j + 1)) ^ j := Nat.pow_le_pow_left bound _
    _ = (k ^ j) ^ (2 * j + 1) := by rw [← pow_mul, ← pow_mul, mul_comm]
    _ < (Nat.log 3 n) ^ (2 * j + 1) := Nat.pow_lt_pow_left (by omega) (by omega)

end OMA.R_Erdos368_erdos_368_upper_bound_R2_H2_R1
