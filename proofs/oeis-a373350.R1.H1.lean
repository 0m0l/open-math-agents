import OMAReductions.R_oeis_a373350_R1

-- Step oeis-a373350.R1.H1: hypothesis H1 of reduction oeis-a373350.R1
-- Credit: @erubboli
-- H1 := Function.Injective a

namespace OMA.H1A373350Aux

open OMA.S_oeis_a373350

/-- For every bound `B` and positive `M` there is a number `k > B`
with exactly `M` distinct prime factors. -/
private lemma exists_big_omega : ∀ (M B : ℕ), 0 < M → ∃ k, B < k ∧ k.primeFactors.card = M := by
  intro M
  induction M with
  | zero => intro B hM; exact absurd hM (by omega)
  | succ m ih =>
    intro B hM
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · obtain ⟨p, hp, hpp⟩ := Nat.exists_infinite_primes (B + 1)
      exact ⟨p, hp, by rw [hpp.primeFactors]; simp⟩
    · obtain ⟨k, hkB, hcard⟩ := ih B hm
      obtain ⟨p, hp, hpp⟩ := Nat.exists_infinite_primes (k + 1)
      have hp0 : p ≠ 0 := by omega
      have hk0 : k ≠ 0 := by omega
      have hnew : p ∉ k.primeFactors := by
        intro hmem
        obtain ⟨hpp2, hdvd, hkne⟩ := Nat.mem_primeFactors.mp hmem
        have hle := Nat.le_of_dvd (Nat.pos_of_ne_zero hkne) hdvd
        omega
      refine ⟨p * k, ?_, ?_⟩
      · have hp2 : 2 ≤ p := hpp.two_le
        have hle := Nat.mul_le_mul_left k hp2
        calc B < k := hkB
          _ < k * 2 := by omega
          _ ≤ k * p := hle
          _ = p * k := Nat.mul_comm _ _
      · rw [Nat.primeFactors_mul hp0 hk0, hpp.primeFactors, Finset.singleton_union,
          Finset.card_insert_of_notMem hnew]
        omega

/-- The set of candidates for `a n` (for `n ≥ 2`) is nonempty. -/
private lemma S_nonempty (n : ℕ) (hn : 2 ≤ n) :
    {k : ℕ | 0 < k ∧ (∀ i : Fin n, k ≠ a i.val) ∧
      primeCount k ≠ primeCount (a (n - 1)) ∧ primeCount k ≠ primeCount (a (n - 2))}.Nonempty := by
  have himg : (Finset.image (fun i : Fin n => a i.val) (Finset.univ : Finset (Fin n))).Nonempty :=
    ⟨a (⟨0, show 0 < n from by omega⟩ : Fin n),
      Finset.mem_image_of_mem _ (Finset.mem_univ _)⟩
  set S := Finset.image (fun i : Fin n => a i.val) (Finset.univ : Finset (Fin n)) with hS
  set B := S.max' himg + 1 with hB
  set u := primeCount (a (n - 1)) with hu
  set v := primeCount (a (n - 2)) with hv
  obtain ⟨k, hkB, hcard⟩ := exists_big_omega (u + v + 2) B (by omega)
  refine ⟨k, by omega, ?_, ?_, ?_⟩
  · intro i
    have hle := Finset.le_max' S (a i.val) (Finset.mem_image_of_mem _ (Finset.mem_univ i))
    omega
  · show k.primeFactors.card ≠ u
    omega
  · show k.primeFactors.card ≠ v
    omega

/-- For `j ≥ 2` the greedy definition of `a j` is attained. -/
private lemma a_mem (j : ℕ) (hj : 2 ≤ j) :
    a j ∈ {k : ℕ | 0 < k ∧ (∀ i : Fin j, k ≠ a i.val) ∧
      primeCount k ≠ primeCount (a (j - 1)) ∧ primeCount k ≠ primeCount (a (j - 2))} := by
  rw [a.eq_def j, dif_neg (by omega : ¬ j < 2)]
  exact Nat.sInf_mem (S_nonempty j hj)

end OMA.H1A373350Aux

theorem OMA.solution : OMA.R_oeis_a373350_R1.H1 := by
  open OMA.S_oeis_a373350 OMA.H1A373350Aux in
  intro i j hij
  rcases Nat.lt_trichotomy i j with h | h | h
  · rcases Nat.lt_or_ge j 2 with hj2 | hj2
    · have hi0 : i = 0 := by omega
      have hj1 : j = 1 := by omega
      subst hi0; subst hj1
      rw [show a 0 = 1 from by simp [a], show a 1 = 2 from by simp [a]] at hij
      exact absurd hij (by omega)
    · have hm : (⟨i, h⟩ : Fin j).val = i := rfl
      have hcon := (a_mem j hj2).2.1 ⟨i, h⟩
      rw [hm, hij] at hcon
      exact absurd rfl hcon
  · exact h
  · rcases Nat.lt_or_ge i 2 with hi2 | hi2
    · have hj0 : j = 0 := by omega
      have hi1 : i = 1 := by omega
      subst hj0; subst hi1
      rw [show a 0 = 1 from by simp [a], show a 1 = 2 from by simp [a]] at hij
      exact absurd hij (by omega)
    · have hm : (⟨j, h⟩ : Fin i).val = j := rfl
      have hcon := (a_mem i hi2).2.1 ⟨j, h⟩
      rw [hm, ← hij] at hcon
      exact absurd rfl hcon
