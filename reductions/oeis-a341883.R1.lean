import OMAStatements.S_oeis_a341883

-- Reduction oeis-a341883.R1 of A341883: Number of partitions of 2*n+1 into three parts from A339506.
-- The reduction proves the diagonal stabilization theorem: every diagonal entry generation i i
-- satisfies Survives (generation i i), eliminating the infinite quantifier in Survives.
-- H1 isolates the finite base range 0 < n <= 50 in terms of the stabilized diagonal sequence.
-- H2 isolates the asymptotic tail n > 50 in terms of the stabilized diagonal sequence.

namespace OMA.R_oeis_a341883_R1

lemma deleteEvery_ge {a : ℕ → ℕ} {k : ℕ} (ha : ∀ j, j + 1 ≤ a j) :
    ∀ j, j + 1 ≤ OMA.S_oeis_a341883.deleteEvery a k j := by
  intro j
  unfold OMA.S_oeis_a341883.deleteEvery
  exact le_trans (Nat.add_le_add_right (Nat.le_add_right j (j / (k - 1))) 1)
    (ha (j + j / (k - 1)))

lemma deleteEvery_eq_of_lt {a : ℕ → ℕ} {k i : ℕ} (h : i + 1 < k) :
    OMA.S_oeis_a341883.deleteEvery a k i = a i := by
  unfold OMA.S_oeis_a341883.deleteEvery
  have hdiv : i / (k - 1) = 0 := Nat.div_eq_of_lt (by omega)
  rw [hdiv, Nat.add_zero]

lemma deleteEvery_mem_range (a : ℕ → ℕ) (k i : ℕ) :
    OMA.S_oeis_a341883.deleteEvery a k i ∈ Set.range a :=
  ⟨i + i / (k - 1), rfl⟩

lemma sieveRounds_ge :
    ∀ (rounds : ℕ) (a : ℕ → ℕ) (start : ℕ),
      (∀ j, j + 1 ≤ a j) →
      ∀ j, j + 1 ≤ OMA.S_oeis_a341883.sieveRounds a start rounds j
  | 0, _, _, ha, j => ha j
  | rounds + 1, a, start, ha, j =>
      sieveRounds_ge rounds (OMA.S_oeis_a341883.deleteEvery a (a start)) (start + 1)
        (deleteEvery_ge ha) j

lemma sieveRounds_eq_of_lt :
    ∀ (rounds : ℕ) (a : ℕ → ℕ) (start i : ℕ),
      (∀ j, j + 1 ≤ a j) → i < start →
      OMA.S_oeis_a341883.sieveRounds a start rounds i = a i
  | 0, _, _, _, _, _ => rfl
  | rounds + 1, a, start, i, ha, hi => by
      change OMA.S_oeis_a341883.sieveRounds
        (OMA.S_oeis_a341883.deleteEvery a (a start)) (start + 1) rounds i = a i
      rw [sieveRounds_eq_of_lt rounds _ (start + 1) i (deleteEvery_ge ha) (by omega)]
      have hstart : start + 1 ≤ a start := ha start
      exact deleteEvery_eq_of_lt (by omega)

lemma sieveRounds_mem_range :
    ∀ (rounds : ℕ) (a : ℕ → ℕ) (start i : ℕ),
      OMA.S_oeis_a341883.sieveRounds a start rounds i ∈ Set.range a
  | 0, a, _, i => ⟨i, rfl⟩
  | rounds + 1, a, start, i => by
      change OMA.S_oeis_a341883.sieveRounds
        (OMA.S_oeis_a341883.deleteEvery a (a start)) (start + 1) rounds i ∈ Set.range a
      obtain ⟨j, hj⟩ := sieveRounds_mem_range rounds
        (OMA.S_oeis_a341883.deleteEvery a (a start)) (start + 1) i
      rw [← hj]
      exact deleteEvery_mem_range a (a start) j

lemma generation_ge : ∀ (g j : ℕ), j + 1 ≤ OMA.S_oeis_a341883.generation g j
  | 0, _ => le_rfl
  | g + 1, j => sieveRounds_ge (j + 1) (OMA.S_oeis_a341883.generation g) (g + 1)
      (generation_ge g) j

lemma generation_succ_eq_of_le {g i : ℕ} (hi : i ≤ g) :
    OMA.S_oeis_a341883.generation (g + 1) i = OMA.S_oeis_a341883.generation g i :=
  sieveRounds_eq_of_lt (i + 1) (OMA.S_oeis_a341883.generation g) (g + 1) i
    (generation_ge g) (by omega)

lemma generation_eq_diag {i : ℕ} :
    ∀ {g : ℕ}, i ≤ g →
      OMA.S_oeis_a341883.generation g i = OMA.S_oeis_a341883.generation i i
  | 0, hi => by
      have : i = 0 := by omega
      subst this
      rfl
  | g + 1, hi => by
      by_cases h : i ≤ g
      · rw [generation_succ_eq_of_le h, generation_eq_diag h]
      · have : i = g + 1 := by omega
        subst this
        rfl

lemma generation_mem_range_of_le {g : ℕ} :
    ∀ {h : ℕ}, g ≤ h → ∀ i : ℕ,
      OMA.S_oeis_a341883.generation h i ∈ Set.range (OMA.S_oeis_a341883.generation g)
  | 0, hgh, i => by
      have : g = 0 := by omega
      subst this
      exact ⟨i, rfl⟩
  | h + 1, hgh, i => by
      by_cases hle : g ≤ h
      · obtain ⟨j, hj⟩ := sieveRounds_mem_range (i + 1)
          (OMA.S_oeis_a341883.generation h) (h + 1) i
        change OMA.S_oeis_a341883.sieveRounds
          (OMA.S_oeis_a341883.generation h) (h + 1) (i + 1) i ∈ _
        rw [← hj]
        exact generation_mem_range_of_le hle j
      · have : g = h + 1 := by omega
        subst this
        exact ⟨i, rfl⟩

lemma survives_diag (i : ℕ) :
    OMA.S_oeis_a341883.Survives (OMA.S_oeis_a341883.generation i i) := by
  intro g
  by_cases h : i ≤ g
  · exact ⟨i, generation_eq_diag h⟩
  · exact generation_mem_range_of_le (by omega) i

/-- H1: Every odd integer 2*n + 1 with 0 < n <= 50 is a sum of three diagonal entries
generation i i of the repeated pseudo-lucky sieve. -/
def H1 : Prop :=
  ∀ n : ℕ, 0 < n → n ≤ 50 →
    ∃ i j k : ℕ,
      OMA.S_oeis_a341883.generation i i +
      OMA.S_oeis_a341883.generation j j +
      OMA.S_oeis_a341883.generation k k = 2 * n + 1

/-- H2: Every odd integer 2*n + 1 with n > 50 is a sum of three diagonal entries
generation i i of the repeated pseudo-lucky sieve. -/
def H2 : Prop :=
  ∀ n : ℕ, 50 < n →
    ∃ i j k : ℕ,
      OMA.S_oeis_a341883.generation i i +
      OMA.S_oeis_a341883.generation j j +
      OMA.S_oeis_a341883.generation k k = 2 * n + 1

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a341883.main := by
  intro h1 h2 n hn
  by_cases hle : n ≤ 50
  · obtain ⟨i, j, k, hsum⟩ := h1 n hn hle
    exact ⟨OMA.S_oeis_a341883.generation i i,
      OMA.S_oeis_a341883.generation j j,
      OMA.S_oeis_a341883.generation k k,
      survives_diag i, survives_diag j, survives_diag k, hsum⟩
  · obtain ⟨i, j, k, hsum⟩ := h2 n (by omega)
    exact ⟨OMA.S_oeis_a341883.generation i i,
      OMA.S_oeis_a341883.generation j j,
      OMA.S_oeis_a341883.generation k k,
      survives_diag i, survives_diag j, survives_diag k, hsum⟩

end OMA.R_oeis_a341883_R1
