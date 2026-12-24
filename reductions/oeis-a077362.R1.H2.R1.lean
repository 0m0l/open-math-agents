import OMAReductions.R_oeis_a077362_R1

namespace OMA.R_oeis_a077362_R1_H2_R1

open OMA.S_oeis_a077362

/-- A qualifying prime with leading digit nine exists in the bounded range. -/
def H1 : Prop :=
  ∀ n : ℕ, 2 < n → n ≤ 30 → ∃ p : ℕ, isGoodPrime n p ∧ 9 * 10 ^ (n - 1) ≤ p

/-- The same existence assertion beyond the bounded range. -/
def H2 : Prop :=
  ∀ n : ℕ, 30 < n → ∃ p : ℕ, isGoodPrime n p ∧ 9 * 10 ^ (n - 1) ≤ p

private theorem units_of_prime_nineties {r : ℕ} (hr : r < 10) (hp : (90 + r).Prime) : r = 7 := by
  have checked : ∀ s : Fin 10, (90 + s.val).Prime → s.val = 7 := by decide +kernel
  exact checked ⟨r, hr⟩ hp

/-- A leading-nine witness forces the largest qualifying prime to have leading digit nine. -/
theorem end_seven_of_witness {n p : ℕ} (hn : 2 < n) (hp : isGoodPrime n p)
    (hlead : 9 * 10 ^ (n - 1) ≤ p) : a n % 10 = 7 := by
  let candidates : Set ℕ := {q | isGoodPrime n q}
  have bounded : BddAbove candidates := ⟨10 ^ n, fun _ h => (h.2.2.1).le⟩
  have hp_mem : p ∈ candidates := hp
  have hsup : p ≤ a n := le_csSup bounded hp_mem
  have top : isGoodPrime n (a n) := Nat.sSup_mem ⟨p, hp_mem⟩ bounded
  have pos : 0 < (10 : ℕ) ^ (n - 1) := by positivity
  have lower : 9 ≤ a n / 10 ^ (n - 1) :=
    (Nat.le_div_iff_mul_le pos).mpr (hlead.trans hsup)
  have ht : (10 : ℕ) ^ n = 10 * 10 ^ (n - 1) := by
    calc
      (10 : ℕ) ^ n = 10 ^ (n - 1 + 1) := by congr 1 <;> omega
      _ = 10 * 10 ^ (n - 1) := by rw [pow_succ, Nat.mul_comm]
  have upper : a n / 10 ^ (n - 1) < 10 :=
    (Nat.div_lt_iff_lt_mul pos).mpr (ht ▸ top.2.2.1)
  have hdigit : a n / 10 ^ (n - 1) = 9 := by omega
  apply units_of_prime_nineties (Nat.mod_lt _ (by decide))
  simpa [hdigit] using top.2.2.2.1

theorem main : H1 → H2 → OMA.R_oeis_a077362_R1.H2 := by
  intro finite tail n hn
  obtain ⟨p, hp, hlead⟩ := if h : n ≤ 30 then finite n hn h else tail n (by omega)
  exact end_seven_of_witness hn hp hlead

end OMA.R_oeis_a077362_R1_H2_R1
