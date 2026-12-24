import OMAStatements.S_mo_73617
import Mathlib

private lemma commute_natCast_r {R : Type} [Ring R] (a : R) (c : ℕ) : Commute a (c : R) := by
  induction c with
  | zero => simp
  | succ m ih => simpa [Nat.cast_succ] using ih.add_right (Commute.one_right a)

theorem OMA.solution : type_of% @OMA.S_mo_73617.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · -- 1. Explicit Neumann series inverse for T^m and IsUnit T
    intro R _ T m n hm hnil N invTm
    have hTm : T ^ m = 1 + N := by simp [N]
    have hright : (1 + N) * invTm = 1 := by
      have hgeom : ∀ r : ℕ, (1 + N) * ∑ j ∈ Finset.range r, (-1 : R) ^ j * N ^ j =
          1 - (-1 : R) ^ r * N ^ r := by
        intro r
        induction r with
        | zero => simp
        | succ r ih =>
          rw [Finset.sum_range_succ, mul_add, ih]
          have hpow : (1 + N) * ((-1 : R) ^ r * N ^ r) =
              (-1 : R) ^ r * N ^ r - (-1 : R) ^ (r + 1) * N ^ (r + 1) := by
            rw [add_mul, one_mul, pow_succ (-1 : R) r, pow_succ N r]
            have hcomm : N * ((-1 : R) ^ r * N ^ r) = (-1 : R) ^ r * (N ^ r * N) := by
              rw [← mul_assoc, ((Commute.neg_one_left N).pow_left r).symm.eq, mul_assoc]
              congr 1; exact (Commute.pow_self N r).symm.eq
            rw [hcomm]; noncomm_ring
          rw [hpow]; abel
      have h := hgeom n
      rw [hnil, mul_zero, sub_zero] at h
      exact h
    have hcomm_inv : Commute invTm (1 + N) := by
      refine Commute.sum_left _ _ _ fun j _ ↦ ?_
      exact (Commute.add_right (Commute.one_right _)
        ((Commute.mul_left ((Commute.neg_one_left N).pow_left j) (Commute.pow_self N j))))
    have hleft : invTm * (1 + N) = 1 := by rw [hcomm_inv.eq, hright]
    refine ⟨by rwa [hTm], by rwa [hTm], ?_⟩
    have hm_sub : T ^ (m - 1) * T = T ^ m := by
      rw [← pow_succ, show m - 1 + 1 = m by omega]
    have hm_sub' : T * T ^ (m - 1) = T ^ m := by
      rw [← pow_succ', show m - 1 + 1 = m by omega]
    refine ⟨⟨T, T ^ (m - 1) * invTm, ?_, ?_⟩, rfl⟩
    · rw [← mul_assoc, hm_sub', hTm, hright]
    · have hcommT : Commute T invTm := by
        refine Commute.sum_right _ _ _ fun j _ ↦ ?_
        have hTN : Commute T N := by
          simp only [N]
          exact Commute.sub_right (Commute.pow_self T m).symm (Commute.one_right T)
        exact Commute.mul_right ((Commute.neg_one_right T).pow_right j) (hTN.pow_right j)
      rw [mul_assoc, hcommT.symm.eq, ← mul_assoc, hm_sub, hTm, hright]
  · -- 2. Every eigenvalue λ of a quasi-unipotent endomorphism satisfies λ^m = 1
    intro K V _ _ _ T m n lam v hv hnil heig
    have hpow : ∀ k : ℕ, (T ^ k) v = lam ^ k • v := by
      intro k
      induction k with
      | zero => simp
      | succ k ih =>
        rw [pow_succ', Module.End.mul_apply, ih, map_smul, heig, smul_smul, pow_succ]
    have hN : (T ^ m - 1) v = (lam ^ m - 1) • v := by
      rw [LinearMap.sub_apply, hpow m, Module.End.one_apply, sub_smul, one_smul]
    have hNpow : ∀ k : ℕ, ((T ^ m - 1) ^ k) v = (lam ^ m - 1) ^ k • v := by
      intro k
      induction k with
      | zero => simp
      | succ k ih =>
        rw [pow_succ', Module.End.mul_apply, ih, map_smul, hN, smul_smul, pow_succ]
    have h0 : (lam ^ m - 1) ^ n • v = 0 := by
      rw [← hNpow n, hnil, LinearMap.zero_apply]
    have hsc : (lam ^ m - 1) ^ n = 0 := (smul_eq_zero.mp h0).resolve_right hv
    exact sub_eq_zero.mp (eq_zero_of_pow_eq_zero hsc)
  · -- 3. Converse: ζ(1 + N) with ζ^m = 1 and N^n = 0 is quasi-unipotent
    intro K A _ _ _ ζ N m n hζ hnil
    rw [smul_pow, hζ, one_smul]
    have hcomm : Commute (1 : A) N := Commute.one_left N
    rw [hcomm.add_pow]
    have hsplit : (∑ i ∈ Finset.range (m + 1), (1 : A) ^ i * N ^ (m - i) * (Nat.choose m i : A)) - 1 =
        N * ∑ i ∈ Finset.range m, N ^ (m - 1 - i) * (Nat.choose m i : A) := by
      rw [Finset.sum_range_succ, Nat.sub_self, pow_zero, one_pow, Nat.choose_self, Nat.cast_one,
        mul_one, mul_one, add_sub_cancel_right, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      have him : i < m := Finset.mem_range.mp hi
      rw [one_pow, one_mul, ← mul_assoc, ← pow_succ', show m - 1 - i + 1 = m - i by omega]
    set S : A := ∑ i ∈ Finset.range m, N ^ (m - 1 - i) * (Nat.choose m i : A)
    have hcommNS : Commute N S :=
      Commute.sum_right _ _ _ fun i _ ↦
        Commute.mul_right (Commute.pow_self N _).symm (commute_natCast_r N _)
    rw [hsplit, hcommNS.mul_pow, hnil, zero_mul]
  · -- 4. Truncated binomial expansion T^(k*m) = ∑_{j<n} C(k, j) (T^m - 1)^j
    intro R _ T m n k hnil
    set N : R := T ^ m - 1
    have hTm : T ^ m = 1 + N := by simp [N]
    rw [pow_mul', hTm, (Commute.one_left N).add_pow]
    have heq : ∑ i ∈ Finset.range (k + 1), (1 : R) ^ i * N ^ (k - i) * (Nat.choose k i : R) =
        ∑ j ∈ Finset.range (k + 1), (Nat.choose k j : R) * N ^ j := by
      rw [← Finset.sum_range_reflect (fun j ↦ (Nat.choose k j : R) * N ^ j) (k + 1)]
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      have hik : i ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
      simp only [one_pow, one_mul, show k + 1 - 1 - i = k - i by omega,
        Nat.choose_symm hik]
      exact (commute_natCast_r (N ^ (k - i)) (Nat.choose k i)).eq
    rw [heq]
    by_cases hkn : k < n
    · refine Finset.sum_subset (Finset.range_mono (by omega : k + 1 ≤ n)) fun j _ hj ↦ ?_
      have hgt : k < j := by
        simp only [Finset.mem_range, not_lt] at hj; omega
      rw [Nat.choose_eq_zero_of_lt hgt, Nat.cast_zero, zero_mul]
    · symm
      refine Finset.sum_subset (Finset.range_mono (by omega : n ≤ k + 1)) fun j _ hj ↦ ?_
      have hge : n ≤ j := by
        simp only [Finset.mem_range, not_lt] at hj; exact hj
      have hNj : N ^ j = 0 := by
        rw [show j = n + (j - n) by omega, pow_add, hnil, zero_mul]
      rw [hNj, mul_zero]
