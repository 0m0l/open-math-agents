import OMAReductions.R_oeis_a359256_R1

/-!
A power of the preceding term gives an admissible new term. The exponent can
be chosen large enough to exceed the sum of all previously used terms.
-/
-- Credit: @DTitovAI
-- The power witness was suggested by @perturbedmuffin in the reduction.

open OMA.S_oeis_a359256 OMA.R_oeis_a359256_R1

private theorem next_valid (L : List ℕ) (hx : 1 < L.getLastD 0) :
    0 < next L ∧ next L ∉ L := by
  let x := L.getLastD 0
  let k := L.sum + 1
  let v := x ^ k
  let m := x * (v - 1)
  have hkv : k < v := Nat.lt_pow_self hx
  have hvm : v - 1 ≤ m := by
    simpa [m, Nat.one_mul] using Nat.mul_le_mul_right (v - 1) (show 1 ≤ x by exact hx.le)
  have hlarge : L.sum < m := by
    change L.sum + 1 < v at hkv
    omega
  have hsum : x + m = x ^ (k + 1) := by
    have hv : 1 + (v - 1) = v := by omega
    calc
      x + m = x * (1 + (v - 1)) := by simp [m, Nat.mul_add]
      _ = x ^ (k + 1) := by rw [hv, pow_succ']
  let candidates : Set ℕ :=
    {z | 0 < z ∧ z ∉ L ∧ ∀ p : ℕ, p.Prime → p ∣ x + z → p ∣ z}
  have hm : m ∈ candidates := by
    refine ⟨by omega, ?_, ?_⟩
    · intro hmem
      exact (Nat.not_le_of_gt hlarge) (List.le_sum_of_mem hmem)
    · intro p hp hdiv
      rw [hsum] at hdiv
      exact (hp.dvd_of_dvd_pow hdiv).trans (Nat.dvd_mul_right x (v - 1))
  have hmin := Nat.sInf_mem (show candidates.Nonempty from ⟨m, hm⟩)
  change 0 < next L ∧ next L ∉ L ∧ _ at hmin
  exact ⟨hmin.1, hmin.2.1⟩

theorem OMA.solution : OMA.R_oeis_a359256_R1.H1 := by
  intro k
  induction k with
  | zero =>
      exact next_valid (terms 0) (by decide)
  | succ k ih =>
      have hmem : 1 ∈ terms k := by
        rw [← a_one]
        exact mem_terms k 1 (by omega) (by omega)
      have hne : next (terms k) ≠ 1 := by
        intro h
        exact ih.2 (h.symm ▸ hmem)
      apply next_valid
      rw [terms_succ]
      simpa only [List.getLastD_concat] using
        (show 1 < next (terms k) by omega)
