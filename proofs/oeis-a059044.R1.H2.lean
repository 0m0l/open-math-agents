import OMAReductions.R_oeis_a059044_R1

-- Step oeis-a059044.R1.H2: hypothesis H2 of reduction oeis-a059044.R1
-- Credit: @mkahugu
-- H2 := ∀ L : ℕ, 11 ≤ L → ∃ a M : ℕ, 0 < M ∧     (∀ q : ℕ, q.Prime → q ≤ L → q ∣ M) ∧     (∀ q : ℕ, q.Prime → q ∣ M → ∀ i < L, ¬ q ∣ a + i * L.factorial) ∧     (∀ j ≤ (L - 1) * L.factorial, ¬ L.factorial ∣ j →       ∃ q : ℕ, q.Prime ∧ q ∣ M ∧ q ∣ a + j)

namespace OMA.H2Proof

/-- A large prime `q` dividing `(q - n) + x` with `x ≠ n`, `n < q`, `x < q` is impossible. -/
lemma not_dvd_shift {q n x : ℕ} (hn : n < q) (hx : x < q) (hne : x ≠ n) :
    ¬ q ∣ (q - n) + x := by
  rintro ⟨c, hc⟩
  rcases Nat.lt_or_ge c 2 with h | h
  · interval_cases c <;> omega
  · have : q * 2 ≤ q * c := Nat.mul_le_mul_left q h
    omega

lemma step (L : ℕ) : ∀ n : ℕ, ∃ a M : ℕ, 0 < M ∧
    (∀ q : ℕ, q.Prime → q ≤ L → q ∣ M) ∧
    (∀ q : ℕ, q.Prime → q ∣ M → ∀ i < L, ¬ q ∣ a + i * L.factorial) ∧
    (∀ j < n, j ≤ (L - 1) * L.factorial → ¬ L.factorial ∣ j →
      ∃ q : ℕ, q.Prime ∧ q ∣ M ∧ q ∣ a + j) := by
  intro n
  induction n with
  | zero =>
    refine ⟨1, L.factorial, Nat.factorial_pos L, ?_, ?_, ?_⟩
    · intro q hq hqL
      exact (Nat.Prime.dvd_factorial hq).mpr hqL
    · intro q hq hqM i _ hdvd
      have h1 : q ∣ 1 := (Nat.dvd_add_left (dvd_mul_of_dvd_right hqM i)).mp hdvd
      exact hq.one_lt.ne' (Nat.dvd_one.mp h1)
    · intro j hj
      omega
  | succ n ih =>
    obtain ⟨a, M, hM, hsmall, hmod, hcov⟩ := ih
    by_cases hskip : n ≤ (L - 1) * L.factorial ∧ ¬ L.factorial ∣ n
    · obtain ⟨hnB, hnF⟩ := hskip
      obtain ⟨q, hqge, hq⟩ := Nat.exists_infinite_primes (M + (L - 1) * L.factorial + 1)
      have hqM : ¬ q ∣ M := fun h => by
        have := Nat.le_of_dvd hM h
        omega
      have hco : M.Coprime q := (Nat.coprime_comm).mp ((Nat.Prime.coprime_iff_not_dvd hq).mpr hqM)
      obtain ⟨a', ha1, ha2⟩ := Nat.chineseRemainder hco a (q - n)
      have hnq : n < q := by omega
      refine ⟨a', M * q, Nat.mul_pos hM hq.pos, ?_, ?_, ?_⟩
      · intro p hp hpL
        exact dvd_mul_of_dvd_left (hsmall p hp hpL) q
      · intro p hp hpMq i hi
        rcases (Nat.Prime.dvd_mul hp).mp hpMq with hpM | hpq
        · rw [((ha1.add_right (i * L.factorial)).dvd_iff hpM)]
          exact hmod p hp hpM i hi
        · have hpq' : p = q := (Nat.prime_dvd_prime_iff_eq hp hq).mp hpq
          subst hpq'
          rw [((ha2.add_right (i * L.factorial)).dvd_iff (dvd_refl p))]
          have hiB : i * L.factorial ≤ (L - 1) * L.factorial :=
            Nat.mul_le_mul_right _ (by omega)
          refine not_dvd_shift hnq (by omega) ?_
          intro he
          exact hnF ⟨i, by rw [← he, Nat.mul_comm]⟩
      · intro j hj hjB hjF
        rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hjn | hjn
        · obtain ⟨p, hp, hpM, hpa⟩ := hcov j hjn hjB hjF
          refine ⟨p, hp, dvd_mul_of_dvd_left hpM q, ?_⟩
          rw [((ha1.add_right j).dvd_iff hpM)]
          exact hpa
        · subst hjn
          refine ⟨q, hq, dvd_mul_left q M, ?_⟩
          rw [((ha2.add_right j).dvd_iff (dvd_refl q))]
          rw [Nat.sub_add_cancel hnq.le]
    · refine ⟨a, M, hM, hsmall, hmod, ?_⟩
      intro j hj hjB hjF
      rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hjn | hjn
      · exact hcov j hjn hjB hjF
      · subst hjn
        exact absurd ⟨hjB, hjF⟩ hskip

end OMA.H2Proof

theorem OMA.solution : OMA.R_oeis_a059044_R1.H2 := by
  intro L _
  obtain ⟨a, M, hM, hsmall, hmod, hcov⟩ := OMA.H2Proof.step L ((L - 1) * L.factorial + 1)
  exact ⟨a, M, hM, hsmall, hmod, fun j hj hjF => hcov j (Nat.lt_succ_of_le hj) hj hjF⟩
