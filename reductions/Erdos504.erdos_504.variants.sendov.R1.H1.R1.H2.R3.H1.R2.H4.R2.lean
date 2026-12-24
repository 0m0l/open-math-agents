import OMAReductions.R_Erdos504_erdos_504_variants_sendov_R1_H1_R1_H2_R3_H1_R2

/-!
# Nine line classes in the weighted Sendov inequality

Split off the first value of n where the remaining prime case applies.
At K = 9 we prove the bound for all configurations by replacing the
weights with binary copies, then packing the possible incident directions.
The second case retains the prime and no-gap hypotheses for n ≥ 6.
-/

namespace OMA.R_Erdos504_erdos_504_variants_sendov_R1_H1_R1_H2_R3_H1_R2_H4_R2

/-- The nine-class inequality also applies to configurations with modules. -/
def H1 : Prop :=
  ∀ {N : ℕ}, ∀ (d : Fin N → Fin N → ℕ) (P : Finset (Fin N)), 2 ≤ P.card →
  (∀ x ∈ P, ∀ y ∈ P, d x y < 2 * 9) →
  (∀ x ∈ P, ∀ y ∈ P, x ≠ y → d y x + 9 = d x y ∨ d x y + 9 = d y x) →
  (∀ x ∈ P, ∀ y ∈ P, ∀ z ∈ P, x ≠ y → y ≠ z → x ≠ z →
  let a := (d y z + 2 * 9 - d x y) % (2 * 9); let b := (d z x + 2 * 9 - d y z) % (2 * 9); let c := (d x y + 2 * 9 - d z x) % (2 * 9);
  (2 ≤ a ∧ a ≤ 9 ∧ 2 ≤ b ∧ b ≤ 9 ∧ 2 ≤ c ∧ c ≤ 9) ∨
  (9 ≤ a ∧ a + 2 ≤ 2 * 9 ∧ 9 ≤ b ∧ b + 2 ≤ 2 * 9 ∧ 9 ≤ c ∧ c + 2 ≤ 2 * 9)) →
  (∑ v ∈ P, 2 ^ ((((Finset.range 9).filter (fun i => ∀ w ∈ P, w ≠ v →
  2 ≤ min ((i + 9 - d v w % 9) % 9) ((d v w % 9 + 9 - i) % 9))).powerset.filter
  (fun X => ∀ i ∈ X, ∀ j ∈ X, i ≠ j → 2 ≤ min ((i + 9 - j) % 9) ((j + 9 - i) % 9))).sup
  Finset.card)) ≤ 20

/-- The remaining larger configurations. -/
def H2 : Prop :=
  ∀ {n N K : ℕ}, K = 2 * n - 1 → 6 ≤ n → ∀ (d : Fin N → Fin N → ℕ) (P : Finset (Fin N)), 2 ≤ P.card →
  (∀ x ∈ P, ∀ y ∈ P, d x y < 2 * K) →
  (∀ x ∈ P, ∀ y ∈ P, x ≠ y → d y x + K = d x y ∨ d x y + K = d y x) →
  (∀ x ∈ P, ∀ y ∈ P, ∀ z ∈ P, x ≠ y → y ≠ z → x ≠ z →
  let a := (d y z + 2 * K - d x y) % (2 * K); let b := (d z x + 2 * K - d y z) % (2 * K); let c := (d x y + 2 * K - d z x) % (2 * K);
  (2 ≤ a ∧ a ≤ K ∧ 2 ≤ b ∧ b ≤ K ∧ 2 ≤ c ∧ c ≤ K) ∨
  (K ≤ a ∧ a + 2 ≤ 2 * K ∧ K ≤ b ∧ b + 2 ≤ 2 * K ∧ K ≤ c ∧ c + 2 ≤ 2 * K)) →
  (∀ T ⊆ P, 2 ≤ T.card → T.card < P.card →
  ∃ z ∈ P, z ∉ T ∧ ∃ t ∈ T, ∃ t' ∈ T, d t z ≠ d t' z) →
  ¬ (∃ c < K, ∀ v ∈ P, ∀ w ∈ P, v ≠ w →
  d v w % K ≠ c ∧ d v w % K ≠ (c + 1) % K ∧ d v w % K ≠ (c + 2) % K) →
  (∑ v ∈ P, 2 ^ ((((Finset.range K).filter (fun i => ∀ w ∈ P, w ≠ v →
  2 ≤ min ((i + K - d v w % K) % K) ((d v w % K + K - i) % K))).powerset.filter
  (fun X => ∀ i ∈ X, ∀ j ∈ X, i ≠ j → 2 ≤ min ((i + K - j) % K) ((j + K - i) % K))).sup
  Finset.card)) ≤ 2 ^ (n - 1) + 2 ^ (n - 3)

theorem main : H1 → H2 → OMA.R_Erdos504_erdos_504_variants_sendov_R1_H1_R1_H2_R3_H1_R2.H4 := by
  intro small large n N K hk hn d P size bd rev tri prime gap
  by_cases h : n = 5
  · subst n
    subst K
    exact small d P size bd rev tri
  · exact large hk (by omega) d P size bd rev tri prime gap

end OMA.R_Erdos504_erdos_504_variants_sendov_R1_H1_R1_H2_R3_H1_R2_H4_R2
