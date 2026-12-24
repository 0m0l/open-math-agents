import OMAReductions.R_OeisA238585_conjecture_2_R1

-- Credit: @Alewawa

namespace OMA.R_OeisA238585_conjecture_2_R1_H2_R1

private noncomputable def offset (n : ℕ) : ℕ :=
  Nat.nth Nat.Prime (n - 1) - 1

private def witness (n p : ℕ) : Prop :=
  p ∈ Finset.Ico 1 n ∧ p.Prime ∧
    Nat.Prime (Nat.nth Nat.Prime (p - 1) ^ 2 + offset n ^ 2)

def H1 : Prop :=
  ∀ n : ℕ, 7 ≤ n → n ≤ 44 →
    n ∉ ({4, 5, 7, 10, 11, 12, 19, 21, 22, 31, 42, 44} : Set ℕ) →
    2 ≤ OeisA238585.a n

def H2 : Prop :=
  ∀ n : ℕ, 44 < n →
    ((Nat.Prime (9 + offset n ^ 2) ∧ ¬ Nat.Prime (25 + offset n ^ 2)) ∨
      (Nat.Prime (25 + offset n ^ 2) ∧ ¬ Nat.Prime (9 + offset n ^ 2))) →
    ∃ p : ℕ, 5 ≤ p ∧ witness n p

def H3 : Prop :=
  ∀ n p : ℕ, 44 < n →
    ¬ Nat.Prime (9 + offset n ^ 2) → ¬ Nat.Prime (25 + offset n ^ 2) →
    5 ≤ p → witness n p → (∀ q : ℕ, 5 ≤ q → q < p → ¬ witness n q) →
    ∃ q : ℕ, p < q ∧ witness n q

private theorem count_eq_one_iff (n : ℕ) :
    OeisA238585.a n = 1 ↔ ∃! p : ℕ, witness n p := by
  rw [OeisA238585.a, Finset.sum_boole]
  simp [Finset.card_eq_one_iff_existsUnique, witness, offset]

private theorem count_six : OeisA238585.a 6 = 0 := by
  have h13 : Nat.nth Nat.Prime 5 = 13 := by
    have hp : Nat.Prime 13 := by decide
    have hc : Nat.count Nat.Prime 13 = 5 := by decide
    rw [← hc, Nat.nth_count hp]
  have hrange : Finset.Ico 1 6 = ({1, 2, 3, 4, 5} : Finset ℕ) := by decide
  norm_num [OeisA238585.a, hrange, Finset.sum_insert, h13]

theorem main : H1 → H2 → H3 → OMA.R_OeisA238585_conjecture_2_R1.H2 := by
  intro h1 h2 h3
  change ∀ n : ℕ, 0 < n → OeisA238585.a n = 1 →
    n ∈ ({4, 5, 7, 10, 11, 12, 19, 21, 22, 31, 42, 44} : Set ℕ)
  intro n hn hcount
  by_contra hListed
  by_cases hbound : n ≤ 44
  · by_cases hseven : 7 ≤ n
    · have htwo := h1 n hseven hbound hListed
      omega
    · have hsix : n ≤ 6 := by omega
      interval_cases n <;>
        simp_all [OeisA238585.a_1, OeisA238585.a_2, OeisA238585.a_3,
          count_six, Set.mem_insert_iff, Set.mem_singleton_iff]
  have htail : 44 < n := by omega
  obtain ⟨p, hp, hUnique⟩ := (count_eq_one_iff n).mp hcount
  have hAtTwo : witness n 2 ↔ Nat.Prime (9 + offset n ^ 2) := by
    simp [witness, Finset.mem_Ico, Nat.prime_two, show 2 < n by omega]
  have hAtThree : witness n 3 ↔ Nat.Prime (25 + offset n ^ 2) := by
    simp [witness, Finset.mem_Ico, Nat.prime_three, show 3 < n by omega]
  have hnotBoth : ¬ (Nat.Prime (9 + offset n ^ 2) ∧ Nat.Prime (25 + offset n ^ 2)) := by
    rintro ⟨ha, hb⟩
    have ha' := hUnique 2 (hAtTwo.mpr ha)
    have hb' := hUnique 3 (hAtThree.mpr hb)
    omega
  by_cases hsmall : Nat.Prime (9 + offset n ^ 2) ∨ Nat.Prime (25 + offset n ^ 2)
  · obtain ⟨q, hqfive, hq⟩ := h2 n htail (by tauto)
    have hqp := hUnique q hq
    rcases hsmall with ha | hb
    · have ht := hUnique 2 (hAtTwo.mpr ha)
      omega
    · have ht := hUnique 3 (hAtThree.mpr hb)
      omega
  · have ha : ¬ Nat.Prime (9 + offset n ^ 2) := fun h => hsmall (Or.inl h)
    have hb : ¬ Nat.Prime (25 + offset n ^ 2) := fun h => hsmall (Or.inr h)
    have hpTwo : p ≠ 2 := by
      rintro rfl
      exact ha (hAtTwo.mp hp)
    have hpThree : p ≠ 3 := by
      rintro rfl
      exact hb (hAtThree.mp hp)
    have hpPrime := hp.2.1
    have hpFour : p ≠ 4 := by
      rintro rfl
      exact (by decide : ¬ Nat.Prime 4) hpPrime
    have hpLower : 2 ≤ p := hpPrime.two_le
    have hpFive : 5 ≤ p := by omega
    have hpFirst : ∀ q : ℕ, 5 ≤ q → q < p → ¬ witness n q := by
      intro q _ hqp hq
      have := hUnique q hq
      omega
    obtain ⟨q, hpq, hq⟩ := h3 n p htail ha hb hpFive hp hpFirst
    have := hUnique q hq
    omega

end OMA.R_OeisA238585_conjecture_2_R1_H2_R1
