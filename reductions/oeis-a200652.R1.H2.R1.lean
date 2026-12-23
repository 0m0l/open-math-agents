import OMAReductions.R_oeis_a200652_R1

-- Reduction oeis-a200652.R1.H2.R1 of step oeis-a200652.R1.H2
-- Credit: @Alewawa

namespace OMA.R_oeis_a200652_R1_H2_R1

private def IsTwinStart (p : ℕ) : Prop := p.Prime ∧ (p + 2).Prime

/-- The finite range, expressed using the upper member of each twin pair. -/
def H1 : Prop :=
  ∀ n : ℕ, 560 < n → n ≤ 1000000 →
    ∃ p : ℕ, n * (n + 1) ≤ p + 2 ∧ p + 2 < (n + 1) * (n + 2) ∧ IsTwinStart p

/-- The starts of twin-prime pairs are unbounded. -/
def H2 : Prop :=
  ∀ x : ℕ, ∃ p : ℕ, x < p ∧ IsTwinStart p

/-- A square-root bound on gaps between consecutive starts above the cutoff. -/
def H3 : Prop :=
  ∀ p q : ℕ, 10^12 ≤ p → p < q → IsTwinStart p → IsTwinStart q →
    (∀ r : ℕ, p < r → r < q → ¬ IsTwinStart r) →
    q ≤ p + 2 * p.sqrt + 2

theorem main : H1 → H2 → H3 → OMA.R_oeis_a200652_R1.H2 := by
  classical
  intro hFinite hUnbounded hGaps
  change ∀ n : ℕ, 560 < n → 433 < n →
    ∃ m : ℕ, n * (n + 1) ≤ m + 2 ∧ m < n * (n + 1) + 2 * n ∧
      m.Prime ∧ (m + 2).Prime
  intro n hn _
  have hstep : (n + 1) * (n + 2) = n * (n + 1) + 2 * n + 2 := by ring
  by_cases hsmall : n ≤ 1000000
  · obtain ⟨p, hlo, hhi, hp⟩ := hFinite n hn hsmall
    exact ⟨p, hlo, by omega, hp.1, hp.2⟩
  · obtain ⟨a, halo, hahi, ha⟩ := hFinite 1000000 (by decide) (by decide)
    have hnlarge : 1000001 ≤ n := by omega
    have hbase : 1000001 * 1000002 ≤ n * (n + 1) :=
      Nat.mul_le_mul hnlarge (by omega)
    have habound : a ≤ n * (n + 1) - 3 := by omega
    let p := Nat.findGreatest IsTwinStart (n * (n + 1) - 3)
    have hp : IsTwinStart p := Nat.findGreatest_spec habound ha
    have hap : a ≤ p := Nat.le_findGreatest habound ha
    have hpbound : p ≤ n * (n + 1) - 3 := Nat.findGreatest_le _
    have hpcut : 10^12 ≤ p := by omega
    have hnext : ∃ q : ℕ, p < q ∧ IsTwinStart q := hUnbounded p
    let q := Nat.find hnext
    have hq : p < q ∧ IsTwinStart q := Nat.find_spec hnext
    have hconsecutive (r : ℕ) (hpr : p < r) (hrq : r < q) : ¬ IsTwinStart r :=
      fun hr => Nat.find_min hnext hrq ⟨hpr, hr⟩
    have hqlo : n * (n + 1) ≤ q + 2 := by
      by_contra! h
      have hqbound : q ≤ n * (n + 1) - 3 := by omega
      have hqp : q ≤ p := Nat.le_findGreatest hqbound hq.2
      exact (not_lt_of_ge hqp) hq.1
    have hsqrt : p.sqrt ≤ n := by
      apply Nat.lt_succ_iff.mp
      apply Nat.sqrt_lt.mpr
      calc
        p < n * (n + 1) := by omega
        _ ≤ (n + 1) * (n + 1) := Nat.mul_le_mul_right _ (by omega)
    have hgap := hGaps p q hpcut hq.1 hp hq.2 hconsecutive
    exact ⟨q, hqlo, by omega, hq.2.1, hq.2.2⟩

end OMA.R_oeis_a200652_R1_H2_R1
