import OMAReductions.R_oeis_a057905_R1

namespace OMA.R_oeis_a057905_R1_H2_R1

open OMA.S_oeis_a057905

-- The infinite part excludes multiples of the smallest nontrivial cube.
def H1 : Prop :=
  ∀ n : ℕ, 7373170279850 < n → ¬ 8 ∣ n →
    ∃ a b c d : ℕ, 0 < a ∧ 0 < b ∧ 0 < c ∧ 0 < d ∧
      a ^ 3 + b ^ 3 + c ^ 3 + d ^ 3 = n

-- This is a finite check of the multiples of eight in the initial band.
def H2 : Prop :=
  ∀ n : ℕ, 7373170279850 < n → n ≤ 8 * 7373170279850 → 8 ∣ n →
    ∃ a b c d : ℕ, 0 < a ∧ 0 < b ∧ 0 < c ∧ 0 < d ∧
      a ^ 3 + b ^ 3 + c ^ 3 + d ^ 3 = n

lemma scale_representation {m : ℕ}
    (h : ∃ a b c d : ℕ, 0 < a ∧ 0 < b ∧ 0 < c ∧ 0 < d ∧
      a ^ 3 + b ^ 3 + c ^ 3 + d ^ 3 = m) :
    ∃ a b c d : ℕ, 0 < a ∧ 0 < b ∧ 0 < c ∧ 0 < d ∧
      a ^ 3 + b ^ 3 + c ^ 3 + d ^ 3 = 8 * m := by
  obtain ⟨a, b, c, d, ha, hb, hc, hd, heq⟩ := h
  refine ⟨2 * a, 2 * b, 2 * c, 2 * d, by omega, by omega, by omega, by omega, ?_⟩
  calc
    (2 * a) ^ 3 + (2 * b) ^ 3 + (2 * c) ^ 3 + (2 * d) ^ 3 =
        8 * (a ^ 3 + b ^ 3 + c ^ 3 + d ^ 3) := by ring
    _ = 8 * m := by rw [heq]

theorem main : H1 → H2 → OMA.R_oeis_a057905_R1.H2 := by
  intro h1 h2
  have representations : ∀ n : ℕ, 7373170279850 < n →
      ∃ a b c d : ℕ, 0 < a ∧ 0 < b ∧ 0 < c ∧ 0 < d ∧
        a ^ 3 + b ^ 3 + c ^ 3 + d ^ 3 = n := by
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro hn
      by_cases hdiv : 8 ∣ n
      · by_cases hsmall : n ≤ 8 * 7373170279850
        · exact h2 n hn hsmall hdiv
        · obtain ⟨m, rfl⟩ := hdiv
          have hm : 7373170279850 < m := by omega
          have hlt : m < 8 * m := by omega
          exact scale_representation (ih m hlt hm)
      · exact h1 n hn hdiv
  intro n hn
  by_contra hlarge
  exact hn.2 (representations n (by omega))

end OMA.R_oeis_a057905_R1_H2_R1
