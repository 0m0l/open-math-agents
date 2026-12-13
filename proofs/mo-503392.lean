import OMAStatements.S_mo_503392

namespace OMA.P503392

open scoped TensorProduct
open OMA.S_mo_503392

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]

theorem rs_zero (F : V →ₗ[K] V) (v : V) (m : ℕ) : rootString F v m 0 = v := rfl

theorem rs_succ (F : V →ₗ[K] V) (v : V) (m j : ℕ) :
    rootString F v m (j + 1) =
      (((j : K) + 1) * ((m : K) - (j : K)))⁻¹ • F (rootString F v m j) := rfl

theorem rs_H (F H : V →ₗ[K] V) (v : V) (m : ℕ) (hHv : H v = (m : K) • v)
    (hHF : H.comp F - F.comp H = (-2 : K) • F) (l : ℕ) :
    H (rootString F v m l) = ((m : K) - 2 * (l : K)) • rootString F v m l := by
  have key : ∀ x, H (F x) = F (H x) + (-2 : K) • F x := by
    intro x
    have h := LinearMap.congr_fun hHF x
    simp only [LinearMap.sub_apply, LinearMap.comp_apply, LinearMap.smul_apply] at h
    rw [← h]; abel
  induction l with
  | zero => simp [rs_zero, hHv]
  | succ l ih =>
    rw [rs_succ, map_smul, key, ih, map_smul]
    push_cast
    module

theorem rs_Ej (F : V →ₗ[K] V) (v : V) (m : ℕ) (A : V →ₗ[K] V) (hAv : A v = 0)
    (hAF : A.comp F = F.comp A) (l : ℕ) : A (rootString F v m l) = 0 := by
  induction l with
  | zero => simpa [rs_zero] using hAv
  | succ l ih =>
    rw [rs_succ, map_smul]
    have h := LinearMap.congr_fun hAF (rootString F v m l)
    simp only [LinearMap.comp_apply] at h
    rw [h, ih, map_zero, smul_zero]

theorem rs_EF (F H A : V →ₗ[K] V) (v : V) (m : ℕ) (hAv : A v = 0) (hHv : H v = (m : K) • v)
    (hAFH : A.comp F - F.comp A = H)
    (hHF : H.comp F - F.comp H = (-2 : K) • F) (l : ℕ) :
    A (F (rootString F v m l)) = (((l : K) + 1) * ((m : K) - (l : K))) • rootString F v m l := by
  have key : ∀ x, A (F x) = F (A x) + H x := by
    intro x
    have h := LinearMap.congr_fun hAFH x
    simp only [LinearMap.sub_apply, LinearMap.comp_apply] at h
    rw [← h]; abel
  induction l with
  | zero => simp [rs_zero, key, hAv, hHv]
  | succ l ih =>
    rw [key, rs_H F H v m hHv hHF (l + 1), rs_succ]
    simp only [map_smul, ih]
    push_cast
    module

theorem rs_E_lower [CharZero K] (F H A : V →ₗ[K] V) (v : V) (m : ℕ) (hAv : A v = 0)
    (hHv : H v = (m : K) • v) (hAFH : A.comp F - F.comp A = H)
    (hHF : H.comp F - F.comp H = (-2 : K) • F) (l : ℕ) (hl : l < m) :
    A (rootString F v m (l + 1)) = rootString F v m l := by
  rw [rs_succ, map_smul, rs_EF F H A v m hAv hHv hAFH hHF l, smul_smul, inv_mul_cancel₀,
    one_smul]
  apply mul_ne_zero
  · exact_mod_cast Nat.succ_ne_zero l
  · rw [sub_ne_zero]
    exact_mod_cast (show m ≠ l by omega)

theorem mapR [CharZero K] (F H A : V →ₗ[K] V) (v : V) (m : ℕ) (hAv : A v = 0)
    (hHv : H v = (m : K) • v) (hAFH : A.comp F - F.comp A = H)
    (hHF : H.comp F - F.comp H = (-2 : K) • F) (k : ℕ) (hk : k + 1 ≤ m) :
    TensorProduct.map LinearMap.id A (tensorVector F v m (k + 1)) = tensorVector F v m k := by
  unfold tensorVector
  rw [map_sum, Finset.sum_range_succ]
  have hlast : TensorProduct.map LinearMap.id A ((-1 : K) ^ (k + 1) •
      (rootString F v m (k + 1) ⊗ₜ[K] rootString F v m (k + 1 - (k + 1)))) = 0 := by
    rw [Nat.sub_self, map_smul, TensorProduct.map_tmul, rs_zero, hAv, TensorProduct.tmul_zero,
      smul_zero]
  rw [hlast, add_zero]
  apply Finset.sum_congr rfl
  intro j hj
  have hj' : j ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  have hsub : k + 1 - j = (k - j) + 1 := by omega
  rw [map_smul, TensorProduct.map_tmul, LinearMap.id_apply, hsub,
    rs_E_lower F H A v m hAv hHv hAFH hHF (k - j) (by omega)]

theorem mapL [CharZero K] (F H A : V →ₗ[K] V) (v : V) (m : ℕ) (hAv : A v = 0)
    (hHv : H v = (m : K) • v) (hAFH : A.comp F - F.comp A = H)
    (hHF : H.comp F - F.comp H = (-2 : K) • F) (k : ℕ) (hk : k + 1 ≤ m) :
    TensorProduct.map A LinearMap.id (tensorVector F v m (k + 1)) = -tensorVector F v m k := by
  unfold tensorVector
  rw [map_sum, Finset.sum_range_succ', ← Finset.sum_neg_distrib]
  have hfirst : TensorProduct.map A LinearMap.id ((-1 : K) ^ 0 •
      (rootString F v m 0 ⊗ₜ[K] rootString F v m (k + 1 - 0))) = 0 := by
    rw [map_smul, TensorProduct.map_tmul, rs_zero, hAv, TensorProduct.zero_tmul, smul_zero]
  rw [hfirst, add_zero]
  apply Finset.sum_congr rfl
  intro j hj
  have hj' : j ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  have hsub : k + 1 - (j + 1) = k - j := by omega
  rw [map_smul, TensorProduct.map_tmul, LinearMap.id_apply, hsub,
    rs_E_lower F H A v m hAv hHv hAFH hHF j (by omega), pow_succ, mul_neg_one, neg_smul]

theorem diagE_main [CharZero K] (F H A : V →ₗ[K] V) (v : V) (m : ℕ) (hAv : A v = 0)
    (hHv : H v = (m : K) • v) (hAFH : A.comp F - F.comp A = H)
    (hHF : H.comp F - F.comp H = (-2 : K) • F) (k : ℕ) (hk : k ≤ m) :
    diagonalAction A (tensorVector F v m k) = 0 := by
  unfold diagonalAction
  rw [LinearMap.add_apply]
  cases k with
  | zero =>
    simp [tensorVector, rs_zero, hAv]
  | succ k =>
    rw [mapL F H A v m hAv hHv hAFH hHF k hk, mapR F H A v m hAv hHv hAFH hHF k hk,
      neg_add_cancel]

theorem diag_other (F A : V →ₗ[K] V) (v : V) (m : ℕ) (hAv : A v = 0)
    (hAF : A.comp F = F.comp A) (k : ℕ) :
    diagonalAction A (tensorVector F v m k) = 0 := by
  unfold diagonalAction tensorVector
  rw [map_sum]
  apply Finset.sum_eq_zero
  intro j _
  simp [rs_Ej F v m A hAv hAF]

theorem diag_H (F H : V →ₗ[K] V) (v : V) (m : ℕ) (hHv : H v = (m : K) • v)
    (hHF : H.comp F - F.comp H = (-2 : K) • F) (k : ℕ) :
    diagonalAction H (tensorVector F v m k) =
      (2 * (m : K) - 2 * (k : K)) • tensorVector F v m k := by
  unfold diagonalAction tensorVector
  rw [map_sum, Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro j hj
  have hj' : j ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  rw [map_smul, LinearMap.add_apply, TensorProduct.map_tmul, TensorProduct.map_tmul,
    LinearMap.id_apply, LinearMap.id_apply, rs_H F H v m hHv hHF, rs_H F H v m hHv hHF,
    ← TensorProduct.smul_tmul', TensorProduct.tmul_smul, Nat.cast_sub hj']
  module

theorem neg_one_pow_sub (j k : ℕ) (hj : j ≤ k) :
    (-1 : K) ^ (k - j) = (-1 : K) ^ k * (-1 : K) ^ j := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hj
  have h1 : ((-1 : K) ^ j) * (-1 : K) ^ j = 1 := by
    rw [← mul_pow]; simp
  rw [Nat.add_sub_cancel_left, pow_add]
  linear_combination (-((-1 : K) ^ d)) * h1

theorem swap_w (F : V →ₗ[K] V) (v : V) (m k : ℕ) :
    TensorProduct.comm K V V (tensorVector F v m k) = ((-1 : K) ^ k) • tensorVector F v m k := by
  unfold tensorVector
  rw [map_sum, Finset.smul_sum]
  conv_lhs => rw [← Finset.sum_range_reflect]
  apply Finset.sum_congr rfl
  intro j hj
  have hj' : j ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  have e1 : k + 1 - 1 - j = k - j := by omega
  have e2 : k - (k - j) = j := by omega
  rw [e1, e2, map_smul, TensorProduct.comm_tmul, smul_smul, neg_one_pow_sub j k hj']

theorem tmul_self_ne (v : V) (hv : v ≠ 0) : v ⊗ₜ[K] v ≠ 0 := by
  have h1 : ¬ ∀ φ : Module.Dual K V, φ v = 0 :=
    fun h => hv ((Module.forall_dual_apply_eq_zero_iff K v).mp h)
  obtain ⟨φ, hφ⟩ := not_forall.mp h1
  intro h0
  have h2 := congrArg (TensorProduct.lift ((LinearMap.mul K K).compl₁₂ φ φ)) h0
  simp only [TensorProduct.lift.tmul, LinearMap.compl₁₂_apply, LinearMap.mul_apply',
    map_zero] at h2
  exact hφ (mul_self_eq_zero.mp h2)

theorem w_ne [CharZero K] (F H A : V →ₗ[K] V) (v : V) (m : ℕ) (hAv : A v = 0)
    (hHv : H v = (m : K) • v) (hAFH : A.comp F - F.comp A = H)
    (hHF : H.comp F - F.comp H = (-2 : K) • F) (hv : v ≠ 0) (k : ℕ) (hk : k ≤ m) :
    tensorVector F v m k ≠ 0 := by
  induction k with
  | zero =>
    simpa [tensorVector, rs_zero] using tmul_self_ne v hv
  | succ k ih =>
    intro h0
    apply ih (by omega)
    rw [← mapR F H A v m hAv hHv hAFH hHF k hk, h0, map_zero]

end OMA.P503392

theorem OMA.solution : type_of% @OMA.S_mo_503392.main := by
  intro K V I _ _ _ _ E i F H v m hv hEv hHv hEF hHF hcomm k hk w
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact OMA.P503392.w_ne F H (E i) v m (hEv i) hHv hEF hHF hv k hk
  · intro j
    by_cases hj : j = i
    · subst hj
      exact OMA.P503392.diagE_main F H (E j) v m (hEv j) hHv hEF hHF k hk
    · exact OMA.P503392.diag_other F (E j) v m (hEv j) (hcomm j hj) k
  · exact OMA.P503392.diag_H F H v m hHv hHF k
  · exact OMA.P503392.swap_w F v m k
