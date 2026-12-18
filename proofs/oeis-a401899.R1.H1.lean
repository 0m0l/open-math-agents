import OMAReductions.R_oeis_a401899_R1

namespace OMA_Proof_a401899_H1

open Matrix BigOperators
open OMA.S_oeis_a401899

private lemma fibStr_mem : ∀ k : ℕ, ∀ x ∈ fibStr k, x = 0 ∨ x = 1
  | 0, x, hx => by
      simp [fibStr] at hx
      exact Or.inl hx
  | 1, x, hx => by
      simp [fibStr] at hx
      exact hx
  | k + 2, x, hx => by
      simp only [fibStr, List.mem_append] at hx
      rcases hx with h | h
      · exact fibStr_mem (k + 1) x h
      · exact fibStr_mem k x h

private lemma fibWord_eq_zero_or_one (i : ℕ) : fibWord i = 0 ∨ fibWord i = 1 := by
  unfold fibWord
  by_cases hi : i < (fibStr (i + 2)).length
  · rw [List.getD_eq_getElem _ _ hi]
    exact fibStr_mem (i + 2) _ (List.getElem_mem hi)
  · rw [List.getD_eq_default _ _ (Nat.le_of_not_lt hi)]
    exact Or.inl rfl

private noncomputable def w (j : ℕ) : ℝ := ((1 + fibWord j : ℕ) : ℝ)

private noncomputable def s (j : ℕ) : ℝ := if fibWord j = 0 then 1 else 1 / 2

private lemma w_mul_s (j : ℕ) : w j * s j = 1 := by
  unfold w s
  rcases fibWord_eq_zero_or_one j with h | h
  · simp [h]
  · simp [h]

private noncomputable def stepMat (j : ℕ) (r : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![1 - s j * r, s j; -r, 1]

private noncomputable def D (n : ℕ) (r : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  ((List.range n).map fun j => stepMat j r).reverse.prod

private lemma D_zero (r : ℝ) : D 0 r = 1 := by
  simp [D]

private lemma D_succ (n : ℕ) (r : ℝ) : D (n + 1) r = stepMat n r * D n r := by
  simp [D, List.range_succ]

private noncomputable def state (r : ℝ) (v : Fin 2 → ℝ) (k : ℕ) : Fin 2 → ℝ :=
  (D k r).mulVec v

private lemma state_zero (r : ℝ) (v : Fin 2 → ℝ) : state r v 0 = v := by
  simp [state, D_zero]

private lemma state_succ (r : ℝ) (v : Fin 2 → ℝ) (k : ℕ) :
    state r v (k + 1) = (stepMat k r).mulVec (state r v k) := by
  unfold state
  rw [D_succ, Matrix.mulVec_mulVec]

private lemma state_succ_0 (r : ℝ) (v : Fin 2 → ℝ) (k : ℕ) :
    state r v (k + 1) 0 = (1 - s k * r) * state r v k 0 + s k * state r v k 1 := by
  rw [state_succ]
  simp [stepMat, Matrix.mulVec, dotProduct, Fin.sum_univ_two]

private lemma state_succ_1 (r : ℝ) (v : Fin 2 → ℝ) (k : ℕ) :
    state r v (k + 1) 1 = -r * state r v k 0 + state r v k 1 := by
  rw [state_succ]
  simp [stepMat, Matrix.mulVec, dotProduct, Fin.sum_univ_two]

private lemma w_mul_state_diff (r : ℝ) (v : Fin 2 → ℝ) (k : ℕ) :
    w k * (state r v (k + 1) 0 - state r v k 0) = state r v (k + 1) 1 := by
  rw [state_succ_0, state_succ_1]
  have h1 : (1 - s k * r) * state r v k 0 + s k * state r v k 1 - state r v k 0 =
      s k * (-r * state r v k 0 + state r v k 1) := by ring
  rw [h1, ← mul_assoc, w_mul_s, one_mul]

private lemma state_lap_eq (r : ℝ) (v : Fin 2 → ℝ) (k : ℕ) :
    w k * (state r v k 0 - state r v (k + 1) 0) + state r v k 1 = r * state r v k 0 := by
  have h1 : w k * (state r v k 0 - state r v (k + 1) 0) = -state r v (k + 1) 1 := by
    have := w_mul_state_diff r v k
    linarith
  rw [h1, state_succ_1]
  ring

private lemma lap_isHermitian (n : ℕ) : (lap n).IsHermitian := by
  rw [Matrix.IsHermitian]
  ext a b
  simp [lap, Matrix.conjTranspose_apply, Matrix.sum_apply, Matrix.vecMulVec_apply, mul_comm]

private lemma finRotate_val_of_lt {n : ℕ} (hn : 3 ≤ n) (i : Fin n) (hi : i.val + 1 < n) :
    (finRotate n i).val = i.val + 1 := by
  have : NeZero n := ⟨by omega⟩
  rw [finRotate_apply]
  have h1 : (1 : Fin n).val = 1 := by
    change 1 % n = 1
    exact Nat.mod_eq_of_lt (by omega)
  rw [Fin.val_add, h1, Nat.mod_eq_of_lt hi]

private lemma finRotate_val_last {n : ℕ} (hn : 3 ≤ n) :
    (finRotate n ⟨n - 1, by omega⟩).val = 0 := by
  have : NeZero n := ⟨by omega⟩
  rw [finRotate_apply]
  have h1 : (1 : Fin n).val = 1 := by
    change 1 % n = 1
    exact Nat.mod_eq_of_lt (by omega)
  rw [Fin.val_add, h1]
  dsimp
  have : n - 1 + 1 = n := by omega
  rw [this, Nat.mod_self]

private lemma finRotate_symm_val_zero {n : ℕ} (hn : 3 ≤ n) :
    ((finRotate n).symm ⟨0, by omega⟩).val = n - 1 := by
  have h : finRotate n ⟨n - 1, by omega⟩ = ⟨0, by omega⟩ := by
    ext
    exact finRotate_val_last hn
  have h' : (finRotate n).symm ⟨0, by omega⟩ = ⟨n - 1, by omega⟩ :=
    (finRotate n).symm_apply_eq.mpr h.symm
  rw [h']

private lemma finRotate_symm_val_pos {n : ℕ} (hn : 3 ≤ n) (i : Fin n) (hi : 0 < i.val) :
    ((finRotate n).symm i).val = i.val - 1 := by
  have h : finRotate n ⟨i.val - 1, by omega⟩ = i := by
    ext
    rw [finRotate_val_of_lt hn ⟨i.val - 1, by omega⟩ (by dsimp; omega)]
    dsimp
    omega
  have h' : (finRotate n).symm i = ⟨i.val - 1, by omega⟩ :=
    (finRotate n).symm_apply_eq.mpr h.symm
  rw [h']

private lemma lap_mulVec_apply {n : ℕ} (u : Fin n → ℝ) (i : Fin n) :
    (lap n).mulVec u i =
      w i.val * (u i - u (finRotate n i)) +
      w ((finRotate n).symm i).val * (u i - u ((finRotate n).symm i)) := by
  unfold lap w
  rw [Matrix.sum_mulVec]
  simp only [Finset.sum_apply, Matrix.smul_mulVec, Pi.smul_apply, smul_eq_mul]
  have hterm : ∀ j : Fin n,
      (Matrix.vecMulVec ((Pi.single j 1 : Fin n → ℝ) - Pi.single (finRotate n j) 1)
        ((Pi.single j 1 : Fin n → ℝ) - Pi.single (finRotate n j) 1)).mulVec u i =
      ((if i = j then (1 : ℝ) else 0) - (if i = finRotate n j then 1 else 0)) *
        (u j - u (finRotate n j)) := by
    intro j
    simp only [Matrix.mulVec, dotProduct, Matrix.vecMulVec_apply, Pi.sub_apply, Pi.single_apply,
      mul_assoc, ← Finset.mul_sum, sub_mul, Finset.sum_sub_distrib]
    have hs1 : ∑ k : Fin n, (if k = j then (1 : ℝ) else 0) * u k = u j := by simp
    have hs2 : ∑ k : Fin n, (if k = finRotate n j then (1 : ℝ) else 0) * u k = u (finRotate n j) := by simp
    rw [hs1, hs2]
  simp_rw [hterm]
  have hsplit : ∀ j : Fin n,
      ((1 + fibWord j.val : ℕ) : ℝ) *
        (((if i = j then (1 : ℝ) else 0) - (if i = finRotate n j then 1 else 0)) *
          (u j - u (finRotate n j))) =
      (if i = j then ((1 + fibWord j.val : ℕ) : ℝ) * (u j - u (finRotate n j)) else 0) -
      (if i = finRotate n j then ((1 + fibWord j.val : ℕ) : ℝ) * (u j - u (finRotate n j)) else 0) := by
    intro j
    split_ifs <;> ring
  simp_rw [hsplit, Finset.sum_sub_distrib]
  have h1 : ∑ j : Fin n, (if i = j then ((1 + fibWord j.val : ℕ) : ℝ) * (u j - u (finRotate n j)) else 0) =
      ((1 + fibWord i.val : ℕ) : ℝ) * (u i - u (finRotate n i)) := by
    simp
  have h2 : ∑ j : Fin n, (if i = finRotate n j then ((1 + fibWord j.val : ℕ) : ℝ) * (u j - u (finRotate n j)) else 0) =
      ((1 + fibWord ((finRotate n).symm i).val : ℕ) : ℝ) * (u ((finRotate n).symm i) - u i) := by
    have heq : ∀ j : Fin n, (i = finRotate n j) ↔ (j = (finRotate n).symm i) := fun j =>
      eq_comm.trans ((finRotate n).eq_symm_apply).symm
    simp_rw [heq]
    rw [Finset.sum_ite_eq']
    simp only [Finset.mem_univ, ↓reduceIte, Equiv.apply_symm_apply]
  rw [h1, h2]
  ring

private noncomputable def toKerVec {n : ℕ} (hn : 3 ≤ n) (u : Fin n → ℝ) : Fin 2 → ℝ :=
  ![u ⟨0, by omega⟩, w (n - 1) * (u ⟨0, by omega⟩ - u ⟨n - 1, by omega⟩)]

private noncomputable def fromKerVec {n : ℕ} (r : ℝ) (v : Fin 2 → ℝ) : Fin n → ℝ :=
  fun i => state r v i.val 0

private lemma state_of_lap_ker {n : ℕ} (hn : 3 ≤ n) (r : ℝ) (u : Fin n → ℝ)
    (hu : (lap n - r • (1 : Matrix (Fin n) (Fin n) ℝ)).mulVec u = 0) :
    (∀ k (hk : k < n),
      state r (toKerVec hn u) k 0 = u ⟨k, hk⟩ ∧
      state r (toKerVec hn u) k 1 =
        if _h0 : k = 0 then w (n - 1) * (u ⟨0, by omega⟩ - u ⟨n - 1, by omega⟩)
        else w (k - 1) * (u ⟨k, hk⟩ - u ⟨k - 1, by omega⟩)) ∧
    state r (toKerVec hn u) n = toKerVec hn u := by
  have hlap : ∀ i : Fin n, (lap n).mulVec u i = r * u i := by
    intro i
    have h0 := congrFun hu i
    simp [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec] at h0
    linarith
  have hrec : ∀ k (hk : k < n),
      state r (toKerVec hn u) k 0 = u ⟨k, hk⟩ ∧
      state r (toKerVec hn u) k 1 =
        if _h0 : k = 0 then w (n - 1) * (u ⟨0, by omega⟩ - u ⟨n - 1, by omega⟩)
        else w (k - 1) * (u ⟨k, hk⟩ - u ⟨k - 1, by omega⟩) := by
    intro k
    induction k with
    | zero =>
      intro hk
      simp [state_zero, toKerVec]
    | succ k ih =>
      intro hk
      obtain ⟨h0, h1⟩ := ih (by omega)
      have hli := hlap ⟨k, by omega⟩
      rw [lap_mulVec_apply] at hli
      have hrot : finRotate n ⟨k, by omega⟩ = ⟨k + 1, hk⟩ := by
        ext
        exact finRotate_val_of_lt hn ⟨k, by omega⟩ hk
      have hprev : w ((finRotate n).symm ⟨k, by omega⟩).val *
          (u ⟨k, by omega⟩ - u ((finRotate n).symm ⟨k, by omega⟩)) =
          state r (toKerVec hn u) k 1 := by
        rw [h1]
        by_cases hk0 : k = 0
        · subst hk0
          have hs : (finRotate n).symm ⟨0, by omega⟩ = ⟨n - 1, by omega⟩ := by
            ext; exact finRotate_symm_val_zero hn
          simp [hs]
        · have hs : (finRotate n).symm ⟨k, by omega⟩ = ⟨k - 1, by omega⟩ := by
            ext; exact finRotate_symm_val_pos hn ⟨k, by omega⟩ (by dsimp; omega)
          simp [hk0, hs]
      rw [hrot, hprev] at hli
      have hp1 : state r (toKerVec hn u) (k + 1) 1 = w k * (u ⟨k + 1, hk⟩ - u ⟨k, by omega⟩) := by
        rw [state_succ_1, h0]
        linarith
      have hu1 : state r (toKerVec hn u) (k + 1) 0 = u ⟨k + 1, hk⟩ := by
        have hd := w_mul_state_diff r (toKerVec hn u) k
        rw [hp1, h0] at hd
        have hw : w k ≠ 0 := by
          intro h
          have := w_mul_s k
          rw [h, zero_mul] at this
          norm_num at this
        have hsub : state r (toKerVec hn u) (k + 1) 0 - u ⟨k, by omega⟩ =
            u ⟨k + 1, hk⟩ - u ⟨k, by omega⟩ := mul_left_cancel₀ hw hd
        linarith
      refine ⟨hu1, ?_⟩
      simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceDIte, Nat.add_sub_cancel]
      exact hp1
  refine ⟨hrec, ?_⟩
  obtain ⟨h0, h1⟩ := hrec (n - 1) (by omega)
  have hli := hlap ⟨n - 1, by omega⟩
  rw [lap_mulVec_apply] at hli
  have hrot : finRotate n ⟨n - 1, by omega⟩ = ⟨0, by omega⟩ := by
    ext; exact finRotate_val_last hn
  have hprev : w ((finRotate n).symm ⟨n - 1, by omega⟩).val *
      (u ⟨n - 1, by omega⟩ - u ((finRotate n).symm ⟨n - 1, by omega⟩)) =
      state r (toKerVec hn u) (n - 1) 1 := by
    rw [h1]
    have hne : n - 1 ≠ 0 := by omega
    have hs : (finRotate n).symm ⟨n - 1, by omega⟩ = ⟨n - 1 - 1, by omega⟩ := by
      ext; exact finRotate_symm_val_pos hn ⟨n - 1, by omega⟩ (by dsimp; omega)
    simp [hne, hs]
  rw [hrot, hprev] at hli
  have hn_eq : (n - 1) + 1 = n := by omega
  have hp_n : state r (toKerVec hn u) n 1 = w (n - 1) * (u ⟨0, by omega⟩ - u ⟨n - 1, by omega⟩) := by
    have hstep := state_succ_1 r (toKerVec hn u) (n - 1)
    rw [hn_eq, h0] at hstep
    linarith
  have hu_n : state r (toKerVec hn u) n 0 = u ⟨0, by omega⟩ := by
    have hd := w_mul_state_diff r (toKerVec hn u) (n - 1)
    rw [hn_eq, hp_n, h0] at hd
    have hw : w (n - 1) ≠ 0 := by
      intro h
      have := w_mul_s (n - 1)
      rw [h, zero_mul] at this
      norm_num at this
    have hsub : state r (toKerVec hn u) n 0 - u ⟨n - 1, by omega⟩ =
        u ⟨0, by omega⟩ - u ⟨n - 1, by omega⟩ := mul_left_cancel₀ hw hd
    linarith
  ext j
  fin_cases j
  · exact hu_n
  · exact hp_n

private lemma lap_of_D_ker {n : ℕ} (hn : 3 ≤ n) (r : ℝ) (v : Fin 2 → ℝ)
    (hv : (D n r - 1).mulVec v = 0) :
    (lap n - r • (1 : Matrix (Fin n) (Fin n) ℝ)).mulVec (fromKerVec r v) = 0 ∧
    toKerVec hn (fromKerVec r v) = v := by
  have hDn : state r v n = v := by
    have h0 : (D n r).mulVec v - v = 0 := by
      simpa [Matrix.sub_mulVec, Matrix.one_mulVec] using hv
    exact sub_eq_zero.mp h0
  have hDn0 : state r v n 0 = state r v 0 0 := by rw [hDn, state_zero]
  have hDn1 : state r v n 1 = state r v 0 1 := by rw [hDn, state_zero]
  have hn_eq : (n - 1) + 1 = n := by omega
  constructor
  · ext i
    simp only [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, Pi.sub_apply,
      Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
    rw [lap_mulVec_apply]
    by_cases hi0 : i.val = 0
    · have hi_eq : i = ⟨0, by omega⟩ := Fin.ext hi0
      rw [hi_eq]
      have hrot : finRotate n ⟨0, by omega⟩ = ⟨1, by omega⟩ := by
        ext; exact finRotate_val_of_lt hn ⟨0, by omega⟩ (by dsimp; omega)
      have hsymm : (finRotate n).symm ⟨0, by omega⟩ = ⟨n - 1, by omega⟩ := by
        ext; exact finRotate_symm_val_zero hn
      rw [hrot, hsymm]
      simp only [fromKerVec]
      have hlast : w (n - 1) * (state r v 0 0 - state r v (n - 1) 0) = state r v 0 1 := by
        have hd := w_mul_state_diff r v (n - 1)
        rw [hn_eq, hDn0, hDn1] at hd
        exact hd
      rw [hlast]
      have := state_lap_eq r v 0
      linarith
    · by_cases hilast : i.val + 1 < n
      · have hrot : finRotate n i = ⟨i.val + 1, hilast⟩ := by
          ext; exact finRotate_val_of_lt hn i hilast
        have hsymm : (finRotate n).symm i = ⟨i.val - 1, by omega⟩ := by
          ext; exact finRotate_symm_val_pos hn i (by omega)
        rw [hrot, hsymm]
        simp only [fromKerVec]
        have hprev : w (i.val - 1) * (state r v i.val 0 - state r v (i.val - 1) 0) =
            state r v i.val 1 := by
          have hd := w_mul_state_diff r v (i.val - 1)
          have he : i.val - 1 + 1 = i.val := by omega
          rwa [he] at hd
        rw [hprev]
        have := state_lap_eq r v i.val
        linarith
      · have hi_eq : i = ⟨n - 1, by omega⟩ := Fin.ext (by have := i.isLt; dsimp; omega)
        rw [hi_eq]
        have hrot : finRotate n ⟨n - 1, by omega⟩ = ⟨0, by omega⟩ := by
          ext; exact finRotate_val_last hn
        have hsymm : (finRotate n).symm ⟨n - 1, by omega⟩ = ⟨n - 1 - 1, by omega⟩ := by
          ext; exact finRotate_symm_val_pos hn ⟨n - 1, by omega⟩ (by dsimp; omega)
        rw [hrot, hsymm]
        simp only [fromKerVec]
        have hprev : w (n - 1 - 1) * (state r v (n - 1) 0 - state r v (n - 1 - 1) 0) =
            state r v (n - 1) 1 := by
          have hd := w_mul_state_diff r v (n - 1 - 1)
          have he : n - 1 - 1 + 1 = n - 1 := by omega
          rwa [he] at hd
        rw [hprev, ← hDn0]
        have hlap_last := state_lap_eq r v (n - 1)
        rw [hn_eq] at hlap_last
        linarith
  · ext j
    fin_cases j
    · simp [toKerVec, fromKerVec, state_zero]
    · change w (n - 1) * (state r v 0 0 - state r v (n - 1) 0) = v 1
      have hd := w_mul_state_diff r v (n - 1)
      rw [hn_eq, hDn0, hDn] at hd
      exact hd

private noncomputable def kerEquiv {n : ℕ} (hn : 3 ≤ n) (r : ℝ) :
    LinearMap.ker (lap n - r • (1 : Matrix (Fin n) (Fin n) ℝ)).mulVecLin ≃ₗ[ℝ]
      LinearMap.ker (D n r - 1).mulVecLin where
  toFun u :=
    ⟨toKerVec hn u.1, by
      rw [LinearMap.mem_ker, Matrix.mulVecLin_apply, Matrix.sub_mulVec, Matrix.one_mulVec]
      have h := (state_of_lap_ker hn r u.1 u.2).2
      exact sub_eq_zero.mpr h⟩
  map_add' u v := by
    ext j
    fin_cases j
    · simp [toKerVec]
    · simp [toKerVec]; ring
  map_smul' c u := by
    ext j
    fin_cases j
    · simp [toKerVec]
    · simp [toKerVec]; ring
  invFun v :=
    ⟨fromKerVec r v.1, (lap_of_D_ker hn r v.1 v.2).1⟩
  left_inv u := by
    ext i
    exact (state_of_lap_ker hn r u.1 u.2).1 i.val i.isLt |>.1
  right_inv v := by
    ext j
    exact congrFun (lap_of_D_ker hn r v.1 v.2).2 j

private lemma finrank_ker_lap {n : ℕ} (r : ℝ) :
    Module.finrank ℝ (LinearMap.ker (lap n - r • (1 : Matrix (Fin n) (Fin n) ℝ)).mulVecLin) =
      (Finset.univ.filter fun i : Fin n => (lap_isHermitian n).eigenvalues i = r).card := by
  set hA := lap_isHermitian n
  set U := hA.eigenvectorUnitary
  have hdiag : lap n - r • (1 : Matrix (Fin n) (Fin n) ℝ) =
      Unitary.conjStarAlgAut ℝ _ U (Matrix.diagonal fun i => hA.eigenvalues i - r) := by
    have h1 : r • (1 : Matrix (Fin n) (Fin n) ℝ) =
        Unitary.conjStarAlgAut ℝ _ U (Matrix.diagonal fun _ => r) := by
      have : (Matrix.diagonal (fun _ : Fin n => r)) = r • (1 : Matrix (Fin n) (Fin n) ℝ) := by
        ext i j; by_cases h : i = j <;> simp [h]
      rw [this, map_smul, map_one]
    have h2 : lap n = Unitary.conjStarAlgAut ℝ _ U (Matrix.diagonal hA.eigenvalues) := by
      simpa using hA.spectral_theorem
    conv_lhs => rw [h2, h1]
    rw [← map_sub]
    congr 1
    ext i j
    by_cases h : i = j <;> simp [h]
  have hrank : (lap n - r • (1 : Matrix (Fin n) (Fin n) ℝ)).rank =
      Fintype.card {i : Fin n // hA.eigenvalues i ≠ r} := by
    have hU : IsUnit (U : Matrix (Fin n) (Fin n) ℝ).det :=
      Matrix.isUnit_det_of_left_inverse (Unitary.coe_star_mul_self U)
    have hUs : IsUnit ((star U : unitaryGroup (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ).det :=
      Matrix.isUnit_det_of_left_inverse (Unitary.coe_mul_star_self U)
    rw [hdiag, Unitary.conjStarAlgAut_apply, ← Unitary.coe_star,
      Matrix.rank_mul_eq_left_of_isUnit_det _ _ hUs,
      Matrix.rank_mul_eq_right_of_isUnit_det _ _ hU, Matrix.rank_diagonal]
    refine Fintype.card_congr (Equiv.subtypeEquivRight fun i => ?_)
    exact sub_ne_zero
  have hrn := LinearMap.finrank_range_add_finrank_ker
    (lap n - r • (1 : Matrix (Fin n) (Fin n) ℝ)).mulVecLin
  rw [Module.finrank_fin_fun] at hrn
  have hrg : Module.finrank ℝ (LinearMap.range (lap n - r • (1 : Matrix (Fin n) (Fin n) ℝ)).mulVecLin) =
      (lap n - r • (1 : Matrix (Fin n) (Fin n) ℝ)).rank := rfl
  rw [hrg, hrank] at hrn
  have hcard : Fintype.card {i : Fin n // hA.eigenvalues i ≠ r} +
      (Finset.univ.filter fun i : Fin n => hA.eigenvalues i = r).card = n := by
    rw [Fintype.card_subtype]
    have hsum := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin n)))
      (p := fun i => hA.eigenvalues i = r)
    simpa [Finset.card_univ, Fintype.card_fin, add_comm] using hsum
  omega

private lemma det_lap_eq_zero_iff {n : ℕ} (r : ℝ) :
    (lap n - r • (1 : Matrix (Fin n) (Fin n) ℝ)).det = 0 ↔
      ∃ i : Fin n, (lap_isHermitian n).eigenvalues i = r := by
  set hA := lap_isHermitian n
  set U := hA.eigenvectorUnitary
  have hdiag : lap n - r • (1 : Matrix (Fin n) (Fin n) ℝ) =
      Unitary.conjStarAlgAut ℝ _ U (Matrix.diagonal fun i => hA.eigenvalues i - r) := by
    have h1 : r • (1 : Matrix (Fin n) (Fin n) ℝ) =
        Unitary.conjStarAlgAut ℝ _ U (Matrix.diagonal fun _ => r) := by
      have : (Matrix.diagonal (fun _ : Fin n => r)) = r • (1 : Matrix (Fin n) (Fin n) ℝ) := by
        ext i j; by_cases h : i = j <;> simp [h]
      rw [this, map_smul, map_one]
    have h2 : lap n = Unitary.conjStarAlgAut ℝ _ U (Matrix.diagonal hA.eigenvalues) := by
      simpa using hA.spectral_theorem
    conv_lhs => rw [h2, h1]
    rw [← map_sub]
    congr 1
    ext i j
    by_cases h : i = j <;> simp [h]
  rw [hdiag, Unitary.conjStarAlgAut_apply, Matrix.det_mul, Matrix.det_mul,
    mul_right_comm, ← Matrix.det_mul]
  have hUU : (U : Matrix (Fin n) (Fin n) ℝ) * (star U : Matrix (Fin n) (Fin n) ℝ) = 1 :=
    Unitary.coe_mul_star_self U
  rw [hUU, Matrix.det_one, one_mul, Matrix.det_diagonal, Finset.prod_eq_zero_iff]
  simp [sub_eq_zero]

private lemma finrank_ker_D_eq_two_iff {n : ℕ} (r : ℝ) :
    Module.finrank ℝ (LinearMap.ker (D n r - 1).mulVecLin) = 2 ↔ D n r = 1 := by
  constructor
  · intro h
    have htop : LinearMap.ker (D n r - 1).mulVecLin = ⊤ := by
      apply Submodule.eq_top_of_finrank_eq
      simpa [Module.finrank_fin_fun] using h
    have hall : ∀ v : Fin 2 → ℝ, (D n r - 1).mulVec v = 0 := by
      intro v
      have hv : v ∈ LinearMap.ker (D n r - 1).mulVecLin := by rw [htop]; trivial
      exact hv
    have hzero : D n r - 1 = 0 := by
      ext i j
      have := congrFun (hall (Pi.single j 1)) i
      simpa [Matrix.mulVec_single] using this
    exact sub_eq_zero.mp hzero
  · intro h
    rw [h, sub_self]
    have htop : LinearMap.ker (0 : Matrix (Fin 2) (Fin 2) ℝ).mulVecLin = ⊤ := by
      ext v
      simp
    rw [htop, finrank_top, Module.finrank_fin_fun]

private lemma main_H1 : OMA.R_oeis_a401899_R1.H1 := by
  intro n hn
  change a n + {r : ℝ | D n r = 1}.ncard = n
  set hA := lap_isHermitian n
  set S : Finset ℝ := Finset.univ.image hA.eigenvalues
  have ha : a n = S.card := by
    unfold a
    have hset : {r : ℝ | (lap n - r • (1 : Matrix (Fin n) (Fin n) ℝ)).det = 0} = (S : Set ℝ) := by
      ext r
      simp [S, det_lap_eq_zero_iff]
    rw [hset, Set.ncard_coe_finset]
  have hDset : {r : ℝ | D n r = 1} = ((S.filter fun r => D n r = 1) : Set ℝ) := by
    ext r
    simp only [Set.mem_ofPred_eq, Finset.coe_filter, S, Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · intro hr
      refine ⟨?_, hr⟩
      have hfr : Module.finrank ℝ (LinearMap.ker (D n r - 1).mulVecLin) = 2 :=
        (finrank_ker_D_eq_two_iff r).mpr hr
      have hcard : (Finset.univ.filter fun i : Fin n => hA.eigenvalues i = r).card = 2 := by
        rw [← finrank_ker_lap r, (kerEquiv hn r).finrank_eq, hfr]
      have hne : (Finset.univ.filter fun i : Fin n => hA.eigenvalues i = r).Nonempty :=
        Finset.card_pos.mp (by omega)
      obtain ⟨i, hi⟩ := hne
      exact ⟨i, (Finset.mem_filter.mp hi).2⟩
    · exact And.right
  rw [ha, hDset, Set.ncard_coe_finset]
  have hsum : ∑ r ∈ S, (Finset.univ.filter fun i : Fin n => hA.eigenvalues i = r).card = n := by
    have := Finset.card_eq_sum_card_fiberwise (f := hA.eigenvalues)
      (s := (Finset.univ : Finset (Fin n))) (t := S) (fun i _ => Finset.mem_image_of_mem _ (Finset.mem_univ i))
    simpa [Finset.card_univ, Fintype.card_fin] using this.symm
  have hterm : ∀ r ∈ S,
      (Finset.univ.filter fun i : Fin n => hA.eigenvalues i = r).card =
        1 + if D n r = 1 then 1 else 0 := by
    intro r hr
    have heq : (Finset.univ.filter fun i : Fin n => hA.eigenvalues i = r).card =
        Module.finrank ℝ (LinearMap.ker (D n r - 1).mulVecLin) := by
      rw [← finrank_ker_lap r, (kerEquiv hn r).finrank_eq]
    rw [heq]
    have hle : Module.finrank ℝ (LinearMap.ker (D n r - 1).mulVecLin) ≤ 2 := by
      calc Module.finrank ℝ (LinearMap.ker (D n r - 1).mulVecLin)
          ≤ Module.finrank ℝ (Fin 2 → ℝ) := Submodule.finrank_le _
        _ = 2 := Module.finrank_fin_fun ℝ
    have hpos : 0 < Module.finrank ℝ (LinearMap.ker (D n r - 1).mulVecLin) := by
      rw [← heq]
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hr
      exact Finset.card_pos.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, rfl⟩⟩
    by_cases hD : D n r = 1
    · rw [if_pos hD, (finrank_ker_D_eq_two_iff r).mpr hD]
    · rw [if_neg hD]
      have hne2 : Module.finrank ℝ (LinearMap.ker (D n r - 1).mulVecLin) ≠ 2 :=
        fun h => hD ((finrank_ker_D_eq_two_iff r).mp h)
      omega
  have htotal : S.card + (S.filter fun r => D n r = 1).card = n := by
    calc S.card + (S.filter fun r => D n r = 1).card
        = ∑ r ∈ S, (1 + if D n r = 1 then 1 else 0) := by
            rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, mul_one,
              Finset.sum_boole, Nat.cast_id]
      _ = ∑ r ∈ S, (Finset.univ.filter fun i : Fin n => hA.eigenvalues i = r).card :=
            Finset.sum_congr rfl fun r hr => (hterm r hr).symm
      _ = n := hsum
  exact htotal

end OMA_Proof_a401899_H1

theorem OMA.solution : OMA.R_oeis_a401899_R1.H1 :=
  OMA_Proof_a401899_H1.main_H1
