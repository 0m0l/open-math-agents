import OMAStatements.S_oeis_a259560

open OMA.S_oeis_a259560 in
theorem OMA.solution : type_of% @OMA.S_oeis_a259560.main := by
  intro p q k hp hq _ _ hk hpq hbound
  let primes : Set ℕ := {r | Nat.Prime r ∧ r < p + q}
  let first : Set ℕ := {q, p}
  have hq5 : 5 ≤ q := by omega
  have hqp : q < p := by
    have hmul := Nat.mul_le_mul_right q (show 1 ≤ 2 * k by omega)
    rw [one_mul] at hmul
    omega
  have hsum : p + q = (2 * k + 1) * q + 1 := by rw [hpq]; ring
  have hsmall : p + q ≤ q * q := by
    calc
      p + q = (2 * k + 1) * q + 1 := hsum
      _ ≤ (2 * k + 1) * q + q := Nat.add_le_add_left (by omega) _
      _ = (2 * k + 2) * q := by ring
      _ ≤ q * q := Nat.mul_le_mul_right q (by omega)
  have first_cases {r : ℕ} (hr : r ∈ first) : r = q ∨ r = p := by
    simpa [first] using hr
  have hfirst : first ⊆ primes := by
    intro r hr
    rcases first_cases hr with rfl | rfl
    · exact ⟨hq, by omega⟩
    · exact ⟨hp, by omega⟩
  have h2 : 2 ∈ primes \ first := by
    exact ⟨⟨Nat.prime_two, by omega⟩, fun hr => by rcases first_cases hr with h | h <;> omega⟩
  refine ⟨primes \ first, ⟨q, by simp⟩, ⟨2, h2⟩, ?_, ?_, ?_⟩
  · exact Set.disjoint_left.mpr fun _ hl hr => hr.2 hl
  · change first ∪ (primes \ first) = primes
    ext r
    constructor
    · intro hr
      rcases hr with hr | hr
      · exact hfirst hr
      · exact hr.1
    · intro hr
      by_cases h : r ∈ first
      · exact Or.inl h
      · exact Or.inr ⟨hr, h⟩
  · intro a b ha hb hab
    by_cases hb1 : b = 1
    · left
      refine ⟨q, by simp, 2 * k + 1, ?_⟩
      rw [mul_comm]
      omega
    by_cases hsecond : ∃ r ∈ primes \ first, r ∣ b
    · exact Or.inr hsecond
    have hfactor {r : ℕ} (hr : r.Prime) (hrb : r ∣ b) : r ∈ first := by
      by_contra hnot
      have hrle := Nat.le_of_dvd hb hrb
      exact hsecond ⟨r, ⟨⟨hr, by omega⟩, hnot⟩, hrb⟩
    have hleast {r : ℕ} (hr : r ∈ first) : q ≤ r := by
      rcases first_cases hr with rfl | rfl
      · exact le_rfl
      · exact hqp.le
    obtain ⟨r, hprime, hrb⟩ := Nat.exists_prime_and_dvd hb1
    have hr := hfactor hprime hrb
    obtain ⟨t, hbt⟩ := hrb
    have ht1 : t = 1 := by
      by_contra hnot
      have htpos : 0 < t := Nat.pos_of_ne_zero fun ht => by
        simp [ht] at hbt
        omega
      obtain ⟨s, hsprime, hst⟩ := Nat.exists_prime_and_dvd hnot
      have hsb : s ∣ b := by
        obtain ⟨u, hu⟩ := hst
        exact ⟨r * u, by rw [hbt, hu]; ring⟩
      have hsq := hleast (hfactor hsprime hsb)
      have hqt := hsq.trans (Nat.le_of_dvd htpos hst)
      have hqb : q * q ≤ b := by
        rw [hbt]
        exact Nat.mul_le_mul (hleast hr) hqt
      omega
    have hbr : b = r := by simpa [ht1] using hbt
    left
    rcases first_cases hr with rfl | rfl
    · refine ⟨p, by simp, ?_⟩
      rw [show a = p by omega]
    · refine ⟨q, by simp, ?_⟩
      rw [show a = q by omega]
