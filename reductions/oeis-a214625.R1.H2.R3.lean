import OMAReductions.R_oeis_a214625_R1

/-!
# Reduction oeis-a214625.R1.H2.R3: split by initial Fermi-Dirac factor count

For every `n ≥ 2`, `fdCount n ≥ 1`. If `fdCount n = 1`, the claim holds immediately at `i = 0`.
The remaining tail `n > 100` is partitioned into three disjoint cases by the initial value
of `k = fdCount n`, which governs the initial step size `g(n) - n = k - 1`:

* `H1`: `fdCount n = 2` (initial step `+1`).
* `H2`: `fdCount n = 3` (initial step `+2`, preserving parity).
* `H3`: `4 ≤ fdCount n` (initial step `≥ +3`).
-/

namespace OMA.R_oeis_a214625_R1_H2_R3

open OMA.S_oeis_a214625

/-- Tail `n > 100` starting with exactly 2 Fermi-Dirac factors (`g(n) = n + 1`). -/
def H1 : Prop := ∀ n : ℕ, 100 < n → fdCount n = 2 → ∃ i : ℕ, fdCount (g^[i] n) = 1

/-- Tail `n > 100` starting with exactly 3 Fermi-Dirac factors (`g(n) = n + 2`). -/
def H2 : Prop := ∀ n : ℕ, 100 < n → fdCount n = 3 → ∃ i : ℕ, fdCount (g^[i] n) = 1

/-- Tail `n > 100` starting with at least 4 Fermi-Dirac factors (`g(n) ≥ n + 3`). -/
def H3 : Prop := ∀ n : ℕ, 100 < n → 4 ≤ fdCount n → ∃ i : ℕ, fdCount (g^[i] n) = 1

theorem main : H1 → H2 → H3 → OMA.R_oeis_a214625_R1.H2 := by
  intro h1 h2 h3 n hn h2n
  have hpos : 1 ≤ fdCount n := by
    have hne : n.primeFactors.Nonempty := by
      have hmin : (Nat.minFac n).Prime := Nat.minFac_prime (by omega)
      exact ⟨Nat.minFac n, Nat.mem_primeFactors.mpr ⟨hmin, Nat.minFac_dvd n, by omega⟩⟩
    obtain ⟨p, hp⟩ := hne
    have hfac : n.factorization p ≠ 0 := Finsupp.mem_support_iff.mp hp
    have hd_pos : 1 ≤ (Nat.digits 2 (n.factorization p)).sum :=
      List.sum_pos_iff_exists_pos_nat.mpr
        ⟨_, List.getLast_mem (Nat.digits_ne_nil_iff_ne_zero.mpr hfac),
          Nat.pos_of_ne_zero (Nat.getLast_digit_ne_zero 2 hfac)⟩
    unfold fdCount
    exact le_trans hd_pos
      (Finset.single_le_sum (f := fun q => (Nat.digits 2 (n.factorization q)).sum)
        (fun _ _ => Nat.zero_le _) hp)
  match hk : fdCount n with
  | 0 => omega
  | 1 => exact ⟨0, by simpa using hk⟩
  | 2 => exact h1 n hn hk
  | 3 => exact h2 n hn hk
  | k + 4 => exact h3 n hn (by omega)

end OMA.R_oeis_a214625_R1_H2_R3
