import OMAReductions.R_Erdos677_erdos_677_R2_H2_R1_H2_R2_H2_R2_H3_R1_H3_R1

-- Reduction Erdos677.erdos_677.R2.H2.R1.H2.R2.H2.R2.H3.R1.H3.R1.H3.R1 of step Erdos677.erdos_677.R2.H2.R1.H2.R2.H2.R2.H3.R1.H3.R1.H3
-- Credit: @Ethan-prog-netizen (AI-assisted formalization for Ethan Cheung Wang)
-- Each H becomes its own step once this file is accepted. Proving all of them closes the parent step.

/-!
# Erdős 677 (`8016 ≤ k`, `2 ^ 32 < n`): Nagura reduction (`h_large_k_large_n_nagura_split`)

Splits `Erdos677.erdos_677.R2.H2.R1.H2.R2.H2.R2.H3.R1.H3.R1.H3` (`8016 ≤ k`, `2 ^ 32 < n`, `m ≥ n + k`)
into:
* `H1`: Nagura's prime-in-interval theorem (`∀ m ≥ 25, ∃ p prime, m < p ∧ 5 * p ≤ 6 * m`).
* `H2`: Remaining regime `5 * k < m`.

When `m ≤ 5 * k`, Nagura's theorem gives a prime `p` with `m < p ≤ m + k`, which divides
`Finset.lcmInterval m k` but cannot divide any element of `(n, n + k] ⊆ (0, m]`.
-/

namespace OMA.R_Erdos677_erdos_677_R2_H2_R1_H2_R2_H2_R2_H3_R1_H3_R1_H3_R1

open Finset

/-- Nagura's prime-in-interval theorem for `m ≥ 25`. -/
def H1 : Prop :=
  ∀ m : ℕ, 25 ≤ m → ∃ p : ℕ, p.Prime ∧ m < p ∧ 5 * p ≤ 6 * m

/-- Remaining large-`k`, large-`n` regime with `5 * k < m`. -/
def H2 : Prop :=
  ∀ m n k : ℕ, 8016 ≤ k → 2 ^ 32 < n → m ≥ n + k → 5 * k < m →
    Finset.lcmInterval m k ≠ Finset.lcmInterval n k

lemma prime_in_interval_separates_lcmInterval {m n k p : ℕ}
    (hp : p.Prime) (hmn : m ≥ n + k) (hm_lt : m < p) (hp_le : p ≤ m + k) :
    Finset.lcmInterval m k ≠ Finset.lcmInterval n k := by
  intro heq
  have hdvd_m : p ∣ Finset.lcmInterval m k :=
    Finset.dvd_lcm (Finset.mem_Ioc.mpr ⟨hm_lt, hp_le⟩)
  rw [heq] at hdvd_m
  have hmem_dvd : ∀ S : Finset ℕ, p ∣ S.lcm id → ∃ x ∈ S, p ∣ x := by
    intro S
    induction S using Finset.induction_on with
    | empty =>
      intro h
      simp only [Finset.lcm_empty] at h
      have := hp.two_le
      have := Nat.le_of_dvd (by decide) h
      omega
    | @insert a S _ ih =>
      intro h
      rw [Finset.lcm_insert, id_eq] at h
      have hlcm_eq : GCDMonoid.lcm a (S.lcm id) = Nat.lcm a (S.lcm id) :=
        Nat.dvd_antisymm
          (lcm_dvd (Nat.dvd_lcm_left _ _) (Nat.dvd_lcm_right _ _))
          (Nat.lcm_dvd (dvd_lcm_left _ _) (dvd_lcm_right _ _))
      rw [hlcm_eq] at h
      have hdvd_mul : p ∣ a * S.lcm id := dvd_trans h (Nat.lcm_dvd_mul a (S.lcm id))
      rcases hp.dvd_mul.mp hdvd_mul with ha | hS
      · exact ⟨a, Finset.mem_insert_self a S, ha⟩
      · rcases ih hS with ⟨x, hx, hpx⟩
        exact ⟨x, Finset.mem_insert_of_mem hx, hpx⟩
  rcases hmem_dvd (Finset.Ioc n (n + k)) (by simpa only [Finset.lcmInterval] using hdvd_m) with
    ⟨x, hx, hpx⟩
  simp only [Finset.mem_Ioc] at hx
  have := Nat.le_of_dvd (by omega) hpx
  omega

theorem main : H1 → H2 → OMA.R_Erdos677_erdos_677_R2_H2_R1_H2_R2_H2_R2_H3_R1_H3_R1.H3 := by
  intro h1 h2 m n k hk hn hmn
  by_cases hm : 5 * k < m
  · exact h2 m n k hk hn hmn hm
  · rcases h1 m (by omega) with ⟨p, hp, hm_lt, hp_le⟩
    exact prime_in_interval_separates_lcmInterval hp hmn hm_lt (by omega)

end OMA.R_Erdos677_erdos_677_R2_H2_R1_H2_R2_H2_R2_H3_R1_H3_R1_H3_R1
