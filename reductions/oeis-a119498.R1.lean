import OMAStatements.S_oeis_a119498

-- Credit: @TheBeems
namespace OMA.R_oeis_a119498_R1
open OMA.S_oeis_a119498

def H1 : Prop :=
  ∀ B : ℤ, ∃ n : ℕ,
    B < ∑ i ∈ Finset.range n, ((2 : ℤ) * (a (i + 1) : ℤ) - 1)

def H2 : Prop :=
  ∀ B : ℤ, ∃ n : ℕ,
    (∑ i ∈ Finset.range n, ((2 : ℤ) * (a (i + 1) : ℤ) - 1)) < B

private theorem bounded_of_periodic_steps
    (d s : ℕ → ℤ) (N p : ℕ) (hp : 0 < p)
    (step : ∀ n, d (n + 1) = d n + s n)
    (periodic : ∀ n, N ≤ n → s (n + p) = s n) :
    (∃ B : ℤ, ∀ n, B ≤ d n) ∨ (∃ B : ℤ, ∀ n, d n ≤ B) := by
  let c := d (N + p) - d N
  have driftFrom (k : ℕ) : d (N + k + p) - d (N + k) = c := by
    induction k with
    | zero => simp [c]
    | succ k ih =>
      change d (N + (k + 1) + p) - d (N + (k + 1)) = c
      rw [show N + (k + 1) + p = (N + k + p) + 1 by omega,
        step (N + k + p), show N + (k + 1) = N + k + 1 by omega, step (N + k), periodic (N + k) (by omega)]
      omega
  have drift (n : ℕ) (hn : N ≤ n) : d (n + p) - d n = c := by
    have h : N + (n - N) = n := by omega
    simpa only [h] using driftFrom (n - N)
  have upper (f : ℕ → ℤ)
      (hmono : ∀ n, N ≤ n → f (n + p) ≤ f n) :
      ∃ B : ℤ, ∀ n, f n ≤ B := by
    have hbase : (Finset.Iic (N + p)).Nonempty :=
      ⟨0, Finset.mem_Iic.mpr (Nat.zero_le _)⟩
    obtain ⟨m, _, hm⟩ :=
      Finset.exists_max_image (Finset.Iic (N + p)) f hbase
    refine ⟨f m, ?_⟩
    intro n
    induction n using Nat.strongRecOn
    rename_i n ih
    by_cases hn : n ≤ N + p
    · exact hm n (Finset.mem_Iic.mpr hn)
    · have hprev : N ≤ n - p := by omega
      have hlt : n - p < n := by omega
      have hadd : n - p + p = n := by omega
      calc
        f n = f (n - p + p) := congrArg f hadd.symm
        _ ≤ f (n - p) := hmono (n - p) hprev
        _ ≤ f m := ih (n - p) hlt
  by_cases hc : 0 ≤ c
  · obtain ⟨B, hB⟩ := upper (fun n => -d n) (by
      intro n hn
      change -d (n + p) ≤ -d n
      have h := drift n hn
      omega)
    refine Or.inl ⟨-B, ?_⟩
    intro n
    have h : -d n ≤ B := hB n
    omega
  · exact Or.inr (upper d (by
      intro n hn
      have h := drift n hn
      omega))

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a119498.main := by
  intro hu hl hperiod
  obtain ⟨N, p, hp, hperiod⟩ := hperiod
  let s (n : ℕ) : ℤ := (2 : ℤ) * (a (n + 1) : ℤ) - 1
  let d (n : ℕ) : ℤ := ∑ i ∈ Finset.range n, s i
  change ∀ B : ℤ, ∃ n : ℕ, B < d n at hu
  change ∀ B : ℤ, ∃ n : ℕ, d n < B at hl
  have step (n : ℕ) : d (n + 1) = d n + s n := by
    exact Finset.sum_range_succ s n
  have periodic (n : ℕ) (hn : N ≤ n) : s (n + p) = s n := by
    have hnext : N ≤ n + 1 := by omega
    simp only [s, show n + p + 1 = n + 1 + p by omega,
      hperiod (n + 1) hnext]
  rcases bounded_of_periodic_steps d s N p hp step periodic with
    ⟨B, hB⟩ | ⟨B, hB⟩
  · obtain ⟨n, hn⟩ := hl B
    exact (not_lt_of_ge (hB n)) hn
  · obtain ⟨n, hn⟩ := hu B
    exact (not_lt_of_ge (hB n)) hn

end OMA.R_oeis_a119498_R1
