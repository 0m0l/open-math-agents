import OMAReductions.R_oeis_a292570_R1_H2_R2
import Mathlib

/-!
Reduction of step oeis-a292570.R1.H2.R2.H1 (at most four distinct low digits) by the leading digit `N / 10^9 % 10` of the ten low
digits of `N` and the number of distinct low digits. The low digit set is `(Finset.range 10).image (fun i => N / 10^i % 10)`.
-/

namespace OMA.R_oeis_a292570_R1_H2_R2_H1_R1

open OMA.S_oeis_a292570

-- At most three distinct low digits.
def H1 : Prop :=
  ∀ N : ℕ, 10^10 ≤ N → N < 10^22 → IsPandigital N →
    ((Finset.range 10).image (fun i => N / 10^i % 10)).card ≤ 3 →
    ∃ M : ℕ, IsPandigital M ∧ M < 10^10 ∧ IsPandigital (N + M)

-- Four distinct low digits, leading low digit at most 7.
def H2 : Prop :=
  ∀ N : ℕ, 10^10 ≤ N → N < 10^22 → IsPandigital N →
    ((Finset.range 10).image (fun i => N / 10^i % 10)).card = 4 ∧ N / 10^9 % 10 ≤ 7 →
    ∃ M : ℕ, IsPandigital M ∧ M < 10^10 ∧ IsPandigital (N + M)

-- Four distinct low digits, leading low digit 8.
def H3 : Prop :=
  ∀ N : ℕ, 10^10 ≤ N → N < 10^22 → IsPandigital N →
    ((Finset.range 10).image (fun i => N / 10^i % 10)).card = 4 ∧ N / 10^9 % 10 = 8 →
    ∃ M : ℕ, IsPandigital M ∧ M < 10^10 ∧ IsPandigital (N + M)

-- Four distinct low digits, leading low digit 9.
def H4 : Prop :=
  ∀ N : ℕ, 10^10 ≤ N → N < 10^22 → IsPandigital N →
    ((Finset.range 10).image (fun i => N / 10^i % 10)).card = 4 ∧ N / 10^9 % 10 = 9 →
    ∃ M : ℕ, IsPandigital M ∧ M < 10^10 ∧ IsPandigital (N + M)

theorem main : H1 → H2 → H3 → H4 → OMA.R_oeis_a292570_R1_H2_R2.H1 := by
  intro h1 h2 h3 h4 N hlo hhi hp hc
  have hl : N / 10^9 % 10 < 10 := Nat.mod_lt _ (by norm_num)
  rcases Nat.lt_or_ge ((Finset.range 10).image (fun i => N / 10^i % 10)).card 4 with h | h
  · exact h1 N hlo hhi hp (by omega)
  · rcases Nat.lt_or_ge (N / 10^9 % 10) 8 with h' | h'
    · exact h2 N hlo hhi hp ⟨by omega, by omega⟩
    · rcases Nat.lt_or_ge (N / 10^9 % 10) 9 with h'' | h''
      · exact h3 N hlo hhi hp ⟨by omega, by omega⟩
      · exact h4 N hlo hhi hp ⟨by omega, by omega⟩

end OMA.R_oeis_a292570_R1_H2_R2_H1_R1
