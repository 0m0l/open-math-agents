import OMAReductions.R_Erdos141_erdos_141_R1_H2_R2
import Mathlib.Data.Nat.ChineseRemainder
import Mathlib.NumberTheory.PrimeCounting

-- Step Erdos141.erdos_141.R1.H2.R2.H2: hypothesis H2 of reduction Erdos141.erdos_141.R1.H2.R2
-- Credit: @DTitovAI

/-! A Chinese remainder construction for fixed divisors in the progression gaps. -/

open scoped BigOperators

theorem OMA.solution : OMA.R_Erdos141_erdos_141_R1_H2_R2.H2 := by
  classical
  intro k hk
  let P := primorial k
  have hP : 0 < P := primorial_pos k
  have hPk : P ≤ k * P := by
    simpa using Nat.mul_le_mul_right P (show 1 ≤ k by omega)
  -- The nonzero residues modulo P are the offsets strictly between progression terms.
  let gaps := (Finset.range (k * P)).filter fun j => j % P ≠ 0
  let indices := insert 0 gaps
  let q (j : ℕ) := Nat.nth Nat.Prime (k * P + j)
  have hq (j : ℕ) : (q j).Prime := Nat.prime_nth_prime _
  have hlarge (j : ℕ) : k * P + j < q j := by
    have hbound : k * P + j + 2 ≤ q j := Nat.add_two_le_nth_prime _
    omega
  have hq_inj : Function.Injective q := by
    intro i j h
    exact Nat.add_left_cancel ((Nat.nth_strictMono Nat.infinite_setOfPred_prime).injective h)
  let modulus (j : ℕ) := if j = 0 then P else q j
  let residue (j : ℕ) := if j = 0 then 1 else q j - j
  have hpos (j : ℕ) : 0 < modulus j := by
    by_cases hj : j = 0
    · simpa [modulus, hj] using hP
    · simpa [modulus, hj] using (hq j).pos
  have hPq (j : ℕ) : P.Coprime (q j) := by
    apply Nat.Coprime.symm
    apply (hq j).coprime_iff_not_dvd.mpr
    intro hd
    have hle := Nat.le_of_dvd hP hd
    have := hlarge j
    omega
  have hpair : Set.Pairwise (indices : Set ℕ)
      (fun i j => (modulus i).Coprime (modulus j)) := by
    intro i _ j _ hij
    by_cases hi : i = 0
    · have hj : j ≠ 0 := by omega
      simpa [modulus, hi, hj] using hPq j
    · by_cases hj : j = 0
      · simpa [modulus, hi, hj] using (hPq i).symm
      · simpa [modulus, hi, hj] using
          (Nat.coprime_primes (hq i) (hq j)).mpr (fun h => hij (hq_inj h))
  obtain ⟨a, ha⟩ :=
    Nat.chineseRemainderOfFinset residue modulus indices (fun j _ => (hpos j).ne') hpair
  have hzero : 0 ∈ indices := Finset.mem_insert_self _ _
  have haP : a ≡ 1 [MOD P] := by simpa [modulus, residue] using ha 0 hzero
  have hgap (j : ℕ) (hj : j ∈ gaps) : q j ∣ a + j := by
    have hj0 : j ≠ 0 := by
      intro hz
      exact (Finset.mem_filter.mp hj).2 (by simp [hz])
    have haj : a ≡ q j - j [MOD q j] := by
      simpa [modulus, residue, hj0] using ha j (Finset.mem_insert_of_mem hj)
    have hj_le : j ≤ q j := by have := hlarge j; omega
    have h := haj.add_right j
    rw [Nat.sub_add_cancel hj_le] at h
    exact Nat.modEq_zero_iff_dvd.mp (h.trans (Nat.modEq_zero_iff_dvd.mpr dvd_rfl))
  refine ⟨a, ∏ j ∈ indices, modulus j, Finset.prod_pos (fun j _ => hpos j), ?_, ?_, ?_⟩
  · simpa [modulus] using Finset.dvd_prod_of_mem modulus hzero
  · intro i hi
    apply Nat.coprime_prod_right_iff.mpr
    intro j hj
    by_cases hj0 : j = 0
    · subst j
      have hc : a.Coprime P := Nat.coprime_of_mul_modEq_one 1 (by simpa using haP)
      change (a + i * P).Coprime (modulus 0)
      rw [show modulus 0 = P by simp [modulus]]
      exact (Nat.coprime_add_mul_right_left a P i).mpr hc
    · have hjg := (Finset.mem_insert.mp hj).resolve_left hj0
      simp only [modulus, if_neg hj0]
      refine ((hq j).coprime_iff_not_dvd.mpr ?_).symm
      intro hd
      have heqmod : i * P ≡ j [MOD q j] :=
        Nat.ModEq.add_left_cancel' a
          ((Nat.modEq_zero_iff_dvd.mpr hd).trans (Nat.modEq_zero_iff_dvd.mpr (hgap j hjg)).symm)
      have hiq : i * P < q j := by
        have := Nat.mul_lt_mul_of_pos_right hi hP
        have := hlarge j
        omega
      have hjq : j < q j := by have := hlarge j; omega
      have heq : i * P = j := by
        simpa [Nat.ModEq, Nat.mod_eq_of_lt hiq, Nat.mod_eq_of_lt hjq] using heqmod
      exact (Finset.mem_filter.mp hjg).2 (by rw [← heq]; simp)
  · intro i hi r hrpos hr
    let j := i * P + r
    have hj0 : j ≠ 0 := by dsimp [j]; omega
    have hjg : j ∈ gaps := by
      apply Finset.mem_filter.mpr
      constructor
      · apply Finset.mem_range.mpr
        calc
          j < (i + 1) * P := by
            rw [Nat.add_mul, one_mul]
            exact Nat.add_lt_add_left hr _
          _ ≤ k * P := Nat.mul_le_mul_right P (Nat.le_of_lt hi)
      · change (i * P + r) % P ≠ 0
        rw [Nat.add_mod, Nat.mul_mod_left, zero_add, Nat.mod_mod, Nat.mod_eq_of_lt hr]
        exact hrpos.ne'
    refine ⟨q j, hq j, ?_, ?_⟩
    · simpa [modulus, hj0] using
        Finset.dvd_prod_of_mem modulus (Finset.mem_insert_of_mem hjg : j ∈ indices)
    · simpa [j, Nat.add_assoc] using hgap j hjg
