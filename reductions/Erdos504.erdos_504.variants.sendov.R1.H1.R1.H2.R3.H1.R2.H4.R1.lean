import OMAReductions.R_Erdos504_erdos_504_variants_sendov_R1_H1_R1_H2_R3_H1_R2

/-!
# Concentration of large weights in the prime case of the Sendov reduction

For each spare line class, reserve that tick and its successor. At a
vertex of weight 2^(n-2) only three ticks remain, forcing every pair
of incident classes to be equal or adjacent. The turns there are
therefore within one tick of a half turn.

If two such vertices x and y exist, every third centre gives the same
two directions back to x and y. Hence the complement of the pair is
a module. Also no third vertex can itself have such large weight.
For a prime configuration with at least four centres there is thus
at most one large weight. This settles all cases up to four centres
and leaves only a sparse set of large weights for the larger cases.
-/

namespace OMA.R_Erdos504_erdos_504_variants_sendov_R1_H1_R1_H2_R3_H1_R2_H4_R1

/-- A local packing bound and the angular restriction at maximum weight. -/
def H1 : Prop :=
  ∀ {n N K : ℕ}, K = 2 * n - 1 → 5 ≤ n → ∀ (d : Fin N → Fin N → ℕ) (P : Finset (Fin N)), 2 ≤ P.card →
  (∀ x ∈ P, ∀ y ∈ P, d x y < 2 * K) →
  (∀ x ∈ P, ∀ y ∈ P, x ≠ y → d y x + K = d x y ∨ d x y + K = d y x) →
  ∀ v ∈ P, let r := ((((Finset.range K).filter (fun i => ∀ w ∈ P, w ≠ v →
  2 ≤ min ((i + K - d v w % K) % K) ((d v w % K + K - i) % K))).powerset.filter
  (fun X => ∀ i ∈ X, ∀ j ∈ X, i ≠ j → 2 ≤ min ((i + K - j) % K) ((j + K - i) % K))).sup
  Finset.card)
  r ≤ n-2 ∧ (n-2 ≤ r →
    ∀ y ∈ P, ∀ z ∈ P, v ≠ y → v ≠ z →
      let a := (d v z + 2*K - d y v) % (2*K)
      2 ≤ a → a+2 ≤ 2*K → K ≤ a+1 ∧ a ≤ K+1)

/-- Two centres with only near-half turns force a module. -/
def H2 : Prop :=
  ∀ {N K : ℕ}, 9 ≤ K → ∀ (d : Fin N → Fin N → ℕ) (P : Finset (Fin N)),
  (∀ x ∈ P, ∀ y ∈ P, d x y < 2 * K) →
  (∀ x ∈ P, ∀ y ∈ P, x ≠ y → d y x + K = d x y ∨ d x y + K = d y x) →
  (∀ x ∈ P, ∀ y ∈ P, ∀ z ∈ P, x ≠ y → y ≠ z → x ≠ z →
  let a := (d y z + 2 * K - d x y) % (2 * K); let b := (d z x + 2 * K - d y z) % (2 * K); let c := (d x y + 2 * K - d z x) % (2 * K);
  (2 ≤ a ∧ a ≤ K ∧ 2 ≤ b ∧ b ≤ K ∧ 2 ≤ c ∧ c ≤ K) ∨
  (K ≤ a ∧ a + 2 ≤ 2 * K ∧ K ≤ b ∧ b + 2 ≤ 2 * K ∧ K ≤ c ∧ c + 2 ≤ 2 * K)) →
  (∀ T ⊆ P, 2 ≤ T.card → T.card < P.card →
  ∃ z ∈ P, z ∉ T ∧ ∃ t ∈ T, ∃ t' ∈ T, d t z ≠ d t' z) →
  ∀ T ⊆ P, (∀ x ∈ T, ∀ y ∈ P, ∀ z ∈ P, x ≠ y → x ≠ z → y ≠ z →
    let a := (d x z + 2*K - d y x) % (2*K)
    K ≤ a+1 ∧ a ≤ K+1) →
  T.card ≤ 2 ∧ (4 ≤ P.card → T.card ≤ 1)

/-- Only five or more centres with at most one maximum weight remain. -/
def H3 : Prop :=
  ∀ {n N K : ℕ}, K = 2 * n - 1 → 5 ≤ n → ∀ (d : Fin N → Fin N → ℕ) (P : Finset (Fin N)), 5 ≤ P.card →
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
  let r (v : Fin N) := ((((Finset.range K).filter (fun i => ∀ w ∈ P, w ≠ v →
  2 ≤ min ((i + K - d v w % K) % K) ((d v w % K + K - i) % K))).powerset.filter
  (fun X => ∀ i ∈ X, ∀ j ∈ X, i ≠ j → 2 ≤ min ((i + K - j) % K) ((j + K - i) % K))).sup
  Finset.card)
  (∀ v ∈ P, r v ≤ n-2) →
  (P.filter (fun v => n-2 ≤ r v)).card ≤ 1 →
  (∑ v ∈ P, 2 ^ r v) ≤ 2 ^ (n - 1) + 2 ^ (n - 3)

theorem main : H1 → H2 → H3 → OMA.R_Erdos504_erdos_504_variants_sendov_R1_H1_R1_H2_R3_H1_R2.H4 := by
  intro pack near rest n N K e hn d P size bd opp tri prime gap
  let r (v : Fin N) := ((((Finset.range K).filter (fun i => ∀ w ∈ P, w ≠ v →
  2 ≤ min ((i + K - d v w % K) % K) ((d v w % K + K - i) % K))).powerset.filter
  (fun X => ∀ i ∈ X, ∀ j ∈ X, i ≠ j → 2 ≤ min ((i + K - j) % K) ((j + K - i) % K))).sup
  Finset.card)
  let T := P.filter (fun v => n-2 ≤ r v)
  have bound (v) (hv : v ∈ P) : r v ≤ n-2 := (pack e hn d P size bd opp v hv).1
  have tight : ∀ x ∈ T, ∀ y ∈ P, ∀ z ∈ P, x ≠ y → x ≠ z → y ≠ z →
    let a := (d x z + 2*K - d y x) % (2*K)
    K ≤ a+1 ∧ a ≤ K+1 := by
    intro x hx y hy z hz xy xz yz
    obtain ⟨px,high⟩ := Finset.mem_filter.mp hx
    have h := tri y hy x px z hz xy.symm xz yz
    apply (pack e hn d P size bd opp x px).2 high y hy z hz xy xz
    · rcases h with h | h <;> omega
    · rcases h with h | h <;> omega
  obtain ⟨few,one⟩ := near (by omega : 9 ≤ K) d P bd opp tri prime T
    (Finset.filter_subset _ _) tight
  by_cases many : 5 ≤ P.card
  · exact rest e hn d P many bd opp tri prime gap bound (one (by omega))
  have small : P.card + T.card ≤ 5 := by
    by_cases h : 4 ≤ P.card
    · have := one h; omega
    · omega
  let L : ℕ := 2^(n-3)
  have large : 2^(n-2) = L + L := by
    rw [show n-2 = n-3+1 by omega, pow_succ]
    dsimp [L]; omega
  change (∑ v ∈ P, 2 ^ r v) ≤ _
  calc
    _ ≤ ∑ v ∈ P, (L + if n-2 ≤ r v then L else 0) := by
      apply Finset.sum_le_sum
      intro v hv
      split
      · rw [← large]; exact Nat.pow_le_pow_right (by decide) (bound v hv)
      · rw [add_zero]; exact Nat.pow_le_pow_right (by decide) (show r v ≤ n-3 by omega)
    _ = (P.card + T.card) * L := by
      rw [Finset.sum_add_distrib, ← Finset.sum_filter, Finset.sum_const, Finset.sum_const]
      simp only [smul_eq_mul, add_mul, T]
    _ ≤ 5 * L := Nat.mul_le_mul_right L small
    _ = 2 ^ (n-1) + 2 ^ (n-3) := by
      dsimp [L]
      rw [show n-1 = n-3+2 by omega, pow_add]; ring

end OMA.R_Erdos504_erdos_504_variants_sendov_R1_H1_R1_H2_R3_H1_R2_H4_R1
