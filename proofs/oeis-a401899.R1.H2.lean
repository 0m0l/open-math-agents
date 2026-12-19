import OMAReductions.R_oeis_a401899_R1

namespace OMA_Proof_a401899_H2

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

private lemma wC_mul_sC (j : ℕ) : (w j : ℂ) * (s j : ℂ) = 1 := by
  exact_mod_cast w_mul_s j

private noncomputable def stepMat (j : ℕ) (r : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![1 - s j * r, s j; -r, 1]

private noncomputable def D (n : ℕ) (r : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  ((List.range n).map fun j => stepMat j r).reverse.prod

private lemma D_zero (r : ℝ) : D 0 r = 1 := by
  simp [D]

private lemma D_succ (n : ℕ) (r : ℝ) : D (n + 1) r = stepMat n r * D n r := by
  simp [D, List.range_succ]

private lemma det_stepMat (j : ℕ) (r : ℝ) : (stepMat j r).det = 1 := by
  simp [stepMat, Matrix.det_fin_two]

private lemma det_D (n : ℕ) (r : ℝ) : (D n r).det = 1 := by
  induction n with
  | zero => simp [D_zero]
  | succ k ih => rw [D_succ, Matrix.det_mul, det_stepMat, ih, one_mul]

private noncomputable def stepMatC (j : ℕ) (r : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  (stepMat j r).map Complex.ofReal

private noncomputable def DC (n : ℕ) (r : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  (D n r).map Complex.ofReal

private lemma DC_zero (r : ℝ) : DC 0 r = 1 := by
  simp [DC, D_zero]

private lemma DC_succ (n : ℕ) (r : ℝ) : DC (n + 1) r = stepMatC n r * DC n r := by
  ext i j
  simp [DC, stepMatC, D_succ, Matrix.mul_apply]

private noncomputable def stateC (r : ℝ) (v : Fin 2 → ℂ) (k : ℕ) : Fin 2 → ℂ :=
  (DC k r).mulVec v

private lemma stateC_zero (r : ℝ) (v : Fin 2 → ℂ) : stateC r v 0 = v := by
  simp [stateC, DC_zero]

private lemma stateC_succ (r : ℝ) (v : Fin 2 → ℂ) (k : ℕ) :
    stateC r v (k + 1) = (stepMatC k r).mulVec (stateC r v k) := by
  unfold stateC
  rw [DC_succ, Matrix.mulVec_mulVec]

private lemma stateC_succ_0 (r : ℝ) (v : Fin 2 → ℂ) (k : ℕ) :
    stateC r v (k + 1) 0 = (1 - (s k : ℂ) * (r : ℂ)) * stateC r v k 0 + (s k : ℂ) * stateC r v k 1 := by
  rw [stateC_succ]
  simp [stepMatC, stepMat, Matrix.mulVec, dotProduct, Fin.sum_univ_two]

private lemma stateC_succ_1 (r : ℝ) (v : Fin 2 → ℂ) (k : ℕ) :
    stateC r v (k + 1) 1 = -(r : ℂ) * stateC r v k 0 + stateC r v k 1 := by
  rw [stateC_succ]
  simp [stepMatC, stepMat, Matrix.mulVec, dotProduct, Fin.sum_univ_two]

private lemma wC_mul_stateC_diff (r : ℝ) (v : Fin 2 → ℂ) (k : ℕ) :
    (w k : ℂ) * (stateC r v (k + 1) 0 - stateC r v k 0) = stateC r v (k + 1) 1 := by
  rw [stateC_succ_0, stateC_succ_1]
  have h1 : (1 - (s k : ℂ) * (r : ℂ)) * stateC r v k 0 + (s k : ℂ) * stateC r v k 1 - stateC r v k 0 =
      (s k : ℂ) * (-(r : ℂ) * stateC r v k 0 + stateC r v k 1) := by ring
  rw [h1, ← mul_assoc, wC_mul_sC, one_mul]

private lemma stateC_lap_eq (r : ℝ) (v : Fin 2 → ℂ) (k : ℕ) :
    (w k : ℂ) * (stateC r v k 0 - stateC r v (k + 1) 0) + stateC r v k 1 = (r : ℂ) * stateC r v k 0 := by
  have h1 : (w k : ℂ) * (stateC r v k 0 - stateC r v (k + 1) 0) = -stateC r v (k + 1) 1 := by
    have h := wC_mul_stateC_diff r v k
    calc (w k : ℂ) * (stateC r v k 0 - stateC r v (k + 1) 0)
        = -((w k : ℂ) * (stateC r v (k + 1) 0 - stateC r v k 0)) := by ring
      _ = -stateC r v (k + 1) 1 := by rw [h]
  rw [h1, stateC_succ_1]
  ring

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
    ext; exact finRotate_val_last hn
  have h' : (finRotate n).symm ⟨0, by omega⟩ = ⟨n - 1, by omega⟩ :=
    (finRotate n).symm_apply_eq.mpr h.symm
  rw [h']

private lemma finRotate_symm_val_pos {n : ℕ} (hn : 3 ≤ n) (i : Fin n) (hi : 0 < i.val) :
    ((finRotate n).symm i).val = i.val - 1 := by
  have h : finRotate n ⟨i.val - 1, by omega⟩ = i := by
    ext
    rw [finRotate_val_of_lt hn ⟨i.val - 1, by omega⟩ (by dsimp; omega)]
    dsimp; omega
  have h' : (finRotate n).symm i = ⟨i.val - 1, by omega⟩ :=
    (finRotate n).symm_apply_eq.mpr h.symm
  rw [h']

private noncomputable def twistVec (n : ℕ) (j : Fin n) : Fin n → ℂ :=
  if j.val + 1 < n then
    (Pi.single j (1 : ℂ)) - Pi.single (finRotate n j) (1 : ℂ)
  else
    (Pi.single j (1 : ℂ)) + Complex.I • Pi.single (finRotate n j) (1 : ℂ)

private noncomputable def lapI (n : ℕ) : Matrix (Fin n) (Fin n) ℂ :=
  ∑ j : Fin n, (w j.val : ℂ) • Matrix.vecMulVec (twistVec n j) (star (twistVec n j))

private lemma lapI_isHermitian (n : ℕ) : (lapI n).IsHermitian := by
  rw [Matrix.IsHermitian]
  ext a b
  simp [lapI, Matrix.conjTranspose_apply, Matrix.sum_apply, Matrix.vecMulVec_apply, mul_comm]

private lemma lapI_mulVec_apply {n : ℕ} (hn : 3 ≤ n) (u : Fin n → ℂ) (i : Fin n) :
    (lapI n).mulVec u i =
      (if i.val + 1 < n then (w i.val : ℂ) * (u i - u (finRotate n i))
       else (w i.val : ℂ) * (u i - Complex.I * u (finRotate n i))) +
      (if ((finRotate n).symm i).val + 1 < n then
         (w ((finRotate n).symm i).val : ℂ) * (u i - u ((finRotate n).symm i))
       else
         (w ((finRotate n).symm i).val : ℂ) * (u i + Complex.I * u ((finRotate n).symm i))) := by
  unfold lapI
  rw [Matrix.sum_mulVec]
  simp only [Finset.sum_apply, Matrix.smul_mulVec, Pi.smul_apply, smul_eq_mul]
  have hterm : ∀ j : Fin n,
      (w j.val : ℂ) * (Matrix.vecMulVec (twistVec n j) (star (twistVec n j))).mulVec u i =
      (if i = j then
        if j.val + 1 < n then (w j.val : ℂ) * (u j - u (finRotate n j))
        else (w j.val : ℂ) * (u j - Complex.I * u (finRotate n j))
       else 0) +
      (if i = finRotate n j then
        if j.val + 1 < n then (w j.val : ℂ) * (u (finRotate n j) - u j)
        else (w j.val : ℂ) * (u (finRotate n j) + Complex.I * u j)
       else 0) := by
    intro j
    have hmv : (Matrix.vecMulVec (twistVec n j) (star (twistVec n j))).mulVec u i =
        twistVec n j i * ∑ k : Fin n, star (twistVec n j k) * u k := by
      simp only [Matrix.mulVec, dotProduct, Matrix.vecMulVec_apply, Pi.star_apply,
        mul_assoc, ← Finset.mul_sum]
    rw [hmv]
    have hne : j ≠ finRotate n j := by
      intro h
      have hv := congrArg Fin.val h
      by_cases hj : j.val + 1 < n
      · rw [finRotate_val_of_lt hn j hj] at hv; omega
      · have hj_eq : j = ⟨n - 1, by omega⟩ := Fin.ext (by have := j.isLt; dsimp; omega)
        rw [hj_eq, finRotate_val_last hn] at hv
        dsimp at hv; omega
    by_cases hj : j.val + 1 < n
    · simp only [twistVec, if_pos hj, Pi.sub_apply, Pi.single_apply,
        star_sub, apply_ite star, star_one, star_zero, sub_mul, Finset.sum_sub_distrib]
      have hs1 : ∑ k : Fin n, (if k = j then (1 : ℂ) else 0) * u k = u j := by simp
      have hs2 : ∑ k : Fin n, (if k = finRotate n j then (1 : ℂ) else 0) * u k = u (finRotate n j) := by simp
      rw [hs1, hs2]
      by_cases h1 : i = j
      · subst h1
        simp only [↓reduceIte, hne, one_mul, add_zero]
        ring
      · by_cases h2 : i = finRotate n j
        · subst h2
          simp only [↓reduceIte, hne.symm, one_mul, zero_add]
          ring
        · simp only [h1, h2, ↓reduceIte, sub_self, zero_mul, mul_zero, add_zero]
    · simp only [twistVec, if_neg hj, Pi.add_apply, Pi.smul_apply, Pi.single_apply,
        smul_eq_mul, star_add, star_mul', apply_ite star, star_one, star_zero, Complex.star_def,
        Complex.conj_I, add_mul, Finset.sum_add_distrib]
      have hs1 : ∑ k : Fin n, (if k = j then (1 : ℂ) else 0) * u k = u j := by simp
      have hs2 : ∑ k : Fin n, (-Complex.I * if k = finRotate n j then (1 : ℂ) else 0) * u k =
          -Complex.I * u (finRotate n j) := by simp
      rw [hs1, hs2]
      by_cases h1 : i = j
      · subst h1
        simp only [↓reduceIte, hne, mul_zero, add_zero, one_mul]
        ring
      · by_cases h2 : i = finRotate n j
        · subst h2
          simp only [hne.symm, ↓reduceIte, zero_add, mul_one, zero_mul]
          have hI2 : Complex.I * Complex.I = -1 := Complex.I_mul_I
          linear_combination -(w j.val : ℂ) * u (finRotate n j) * hI2
        · simp only [h1, h2, ↓reduceIte, mul_zero, add_zero, zero_mul]
  simp_rw [hterm, Finset.sum_add_distrib]
  have h1 : ∑ j : Fin n, (if i = j then
      if j.val + 1 < n then (w j.val : ℂ) * (u j - u (finRotate n j))
      else (w j.val : ℂ) * (u j - Complex.I * u (finRotate n j)) else 0) =
      if i.val + 1 < n then (w i.val : ℂ) * (u i - u (finRotate n i))
      else (w i.val : ℂ) * (u i - Complex.I * u (finRotate n i)) := by
    simp
  have h2 : ∑ j : Fin n, (if i = finRotate n j then
      if j.val + 1 < n then (w j.val : ℂ) * (u (finRotate n j) - u j)
      else (w j.val : ℂ) * (u (finRotate n j) + Complex.I * u j) else 0) =
      if ((finRotate n).symm i).val + 1 < n then
        (w ((finRotate n).symm i).val : ℂ) * (u i - u ((finRotate n).symm i))
      else
        (w ((finRotate n).symm i).val : ℂ) * (u i + Complex.I * u ((finRotate n).symm i)) := by
    have heq : ∀ j : Fin n, (i = finRotate n j) ↔ (j = (finRotate n).symm i) := fun j =>
      eq_comm.trans ((finRotate n).eq_symm_apply).symm
    simp_rw [heq]
    rw [Finset.sum_ite_eq']
    simp only [Finset.mem_univ, ↓reduceIte, Equiv.apply_symm_apply]
  rw [h1, h2]

private noncomputable def toKerVecC {n : ℕ} (hn : 3 ≤ n) (u : Fin n → ℂ) : Fin 2 → ℂ :=
  ![u ⟨0, by omega⟩, (w (n - 1) : ℂ) * (u ⟨0, by omega⟩ + Complex.I * u ⟨n - 1, by omega⟩)]

private noncomputable def fromKerVecC {n : ℕ} (r : ℝ) (v : Fin 2 → ℂ) : Fin n → ℂ :=
  fun i => stateC r v i.val 0

private lemma stateC_of_lapI_ker {n : ℕ} (hn : 3 ≤ n) (r : ℝ) (u : Fin n → ℂ)
    (hu : (lapI n - (r : ℂ) • (1 : Matrix (Fin n) (Fin n) ℂ)).mulVec u = 0) :
    (∀ k (hk : k < n),
      stateC r (toKerVecC hn u) k 0 = u ⟨k, hk⟩ ∧
      stateC r (toKerVecC hn u) k 1 =
        if _h0 : k = 0 then (w (n - 1) : ℂ) * (u ⟨0, by omega⟩ + Complex.I * u ⟨n - 1, by omega⟩)
        else (w (k - 1) : ℂ) * (u ⟨k, hk⟩ - u ⟨k - 1, by omega⟩)) ∧
    stateC r (toKerVecC hn u) n = Complex.I • toKerVecC hn u := by
  have hlap : ∀ i : Fin n, (lapI n).mulVec u i = (r : ℂ) * u i := by
    intro i
    have h0 := congrFun hu i
    simp [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec] at h0
    exact sub_eq_zero.mp h0
  have hrec : ∀ k (hk : k < n),
      stateC r (toKerVecC hn u) k 0 = u ⟨k, hk⟩ ∧
      stateC r (toKerVecC hn u) k 1 =
        if _h0 : k = 0 then (w (n - 1) : ℂ) * (u ⟨0, by omega⟩ + Complex.I * u ⟨n - 1, by omega⟩)
        else (w (k - 1) : ℂ) * (u ⟨k, hk⟩ - u ⟨k - 1, by omega⟩) := by
    intro k
    induction k with
    | zero =>
      intro hk
      simp [stateC_zero, toKerVecC]
    | succ k ih =>
      intro hk
      obtain ⟨h0, h1⟩ := ih (by omega)
      have hli := hlap ⟨k, by omega⟩
      rw [lapI_mulVec_apply hn] at hli
      have hrot : finRotate n ⟨k, by omega⟩ = ⟨k + 1, hk⟩ := by
        ext; exact finRotate_val_of_lt hn ⟨k, by omega⟩ hk
      have hlt : (⟨k, by omega⟩ : Fin n).val + 1 < n := hk
      rw [if_pos hlt, hrot] at hli
      have hprev : (if ((finRotate n).symm ⟨k, by omega⟩).val + 1 < n then
          (w ((finRotate n).symm ⟨k, by omega⟩).val : ℂ) * (u ⟨k, by omega⟩ - u ((finRotate n).symm ⟨k, by omega⟩))
        else
          (w ((finRotate n).symm ⟨k, by omega⟩).val : ℂ) * (u ⟨k, by omega⟩ + Complex.I * u ((finRotate n).symm ⟨k, by omega⟩))) =
          stateC r (toKerVecC hn u) k 1 := by
        rw [h1]
        by_cases hk0 : k = 0
        · subst hk0
          have hs : (finRotate n).symm ⟨0, by omega⟩ = ⟨n - 1, by omega⟩ := by
            ext; exact finRotate_symm_val_zero hn
          have hnot : ¬ (n - 1 + 1 < n) := by omega
          simp [hs, hnot]
        · have hs : (finRotate n).symm ⟨k, by omega⟩ = ⟨k - 1, by omega⟩ := by
            ext; exact finRotate_symm_val_pos hn ⟨k, by omega⟩ (by dsimp; omega)
          have hlt2 : k - 1 + 1 < n := by omega
          simp [hk0, hs, hlt2]
      rw [hprev] at hli
      dsimp only at hli
      have hp1 : stateC r (toKerVecC hn u) (k + 1) 1 = (w k : ℂ) * (u ⟨k + 1, hk⟩ - u ⟨k, by omega⟩) := by
        rw [stateC_succ_1, h0]
        linear_combination hli
      have hu1 : stateC r (toKerVecC hn u) (k + 1) 0 = u ⟨k + 1, hk⟩ := by
        have hd := wC_mul_stateC_diff r (toKerVecC hn u) k
        rw [hp1, h0] at hd
        have hw : (w k : ℂ) ≠ 0 := by
          intro h
          have := wC_mul_sC k
          rw [h, zero_mul] at this
          norm_num at this
        have hsub : stateC r (toKerVecC hn u) (k + 1) 0 - u ⟨k, by omega⟩ =
            u ⟨k + 1, hk⟩ - u ⟨k, by omega⟩ := mul_left_cancel₀ hw hd
        linear_combination hsub
      refine ⟨hu1, ?_⟩
      simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceDIte, Nat.add_sub_cancel]
      exact hp1
  refine ⟨hrec, ?_⟩
  obtain ⟨h0, h1⟩ := hrec (n - 1) (by omega)
  have hli := hlap ⟨n - 1, by omega⟩
  rw [lapI_mulVec_apply hn] at hli
  have hrot : finRotate n ⟨n - 1, by omega⟩ = ⟨0, by omega⟩ := by
    ext; exact finRotate_val_last hn
  have hnot : ¬ ((⟨n - 1, by omega⟩ : Fin n).val + 1 < n) := by dsimp; omega
  rw [if_neg hnot, hrot] at hli
  have hprev : (if ((finRotate n).symm ⟨n - 1, by omega⟩).val + 1 < n then
      (w ((finRotate n).symm ⟨n - 1, by omega⟩).val : ℂ) * (u ⟨n - 1, by omega⟩ - u ((finRotate n).symm ⟨n - 1, by omega⟩))
    else
      (w ((finRotate n).symm ⟨n - 1, by omega⟩).val : ℂ) * (u ⟨n - 1, by omega⟩ + Complex.I * u ((finRotate n).symm ⟨n - 1, by omega⟩))) =
      stateC r (toKerVecC hn u) (n - 1) 1 := by
    rw [h1]
    have hne : n - 1 ≠ 0 := by omega
    have hs : (finRotate n).symm ⟨n - 1, by omega⟩ = ⟨n - 1 - 1, by omega⟩ := by
      ext; exact finRotate_symm_val_pos hn ⟨n - 1, by omega⟩ (by dsimp; omega)
    have hlt2 : n - 1 - 1 + 1 < n := by omega
    simp [hne, hs, hlt2]
  rw [hprev] at hli
  dsimp only at hli
  have hn_eq : (n - 1) + 1 = n := by omega
  have hp_n : stateC r (toKerVecC hn u) n 1 =
      (w (n - 1) : ℂ) * (Complex.I * u ⟨0, by omega⟩ - u ⟨n - 1, by omega⟩) := by
    have hstep := stateC_succ_1 r (toKerVecC hn u) (n - 1)
    rw [hn_eq, h0] at hstep
    linear_combination hstep + hli
  have hu_n : stateC r (toKerVecC hn u) n 0 = Complex.I * u ⟨0, by omega⟩ := by
    have hd := wC_mul_stateC_diff r (toKerVecC hn u) (n - 1)
    rw [hn_eq, hp_n, h0] at hd
    have hw : (w (n - 1) : ℂ) ≠ 0 := by
      intro h
      have := wC_mul_sC (n - 1)
      rw [h, zero_mul] at this
      norm_num at this
    have hsub : stateC r (toKerVecC hn u) n 0 - u ⟨n - 1, by omega⟩ =
        Complex.I * u ⟨0, by omega⟩ - u ⟨n - 1, by omega⟩ := mul_left_cancel₀ hw hd
    linear_combination hsub
  ext j
  fin_cases j
  · simpa [toKerVecC] using hu_n
  · change stateC r (toKerVecC hn u) n 1 =
        Complex.I * ((w (n - 1) : ℂ) * (u ⟨0, by omega⟩ + Complex.I * u ⟨n - 1, by omega⟩))
    rw [hp_n]
    have hI2 : Complex.I * Complex.I = -1 := Complex.I_mul_I
    linear_combination -(w (n - 1) : ℂ) * u ⟨n - 1, by omega⟩ * hI2

private lemma lapI_of_DC_ker {n : ℕ} (hn : 3 ≤ n) (r : ℝ) (v : Fin 2 → ℂ)
    (hv : (DC n r - Complex.I • (1 : Matrix (Fin 2) (Fin 2) ℂ)).mulVec v = 0) :
    (lapI n - (r : ℂ) • (1 : Matrix (Fin n) (Fin n) ℂ)).mulVec (fromKerVecC r v) = 0 ∧
    toKerVecC hn (fromKerVecC r v) = v := by
  have hDn : stateC r v n = Complex.I • v := by
    have h0 : (DC n r).mulVec v - Complex.I • v = 0 := by
      simpa [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec] using hv
    exact sub_eq_zero.mp h0
  have hDn0 : stateC r v n 0 = Complex.I * stateC r v 0 0 := by
    rw [hDn, stateC_zero]; simp
  have hDn1 : stateC r v n 1 = Complex.I * stateC r v 0 1 := by
    rw [hDn, stateC_zero]; simp
  have hn_eq : (n - 1) + 1 = n := by omega
  have hI2 : Complex.I * Complex.I = -1 := Complex.I_mul_I
  have hlast_p : (w (n - 1) : ℂ) * (stateC r v 0 0 + Complex.I * stateC r v (n - 1) 0) =
      stateC r v 0 1 := by
    have hd := wC_mul_stateC_diff r v (n - 1)
    rw [hn_eq, hDn0, hDn1] at hd
    have hmul : -Complex.I * ((w (n - 1) : ℂ) * (Complex.I * stateC r v 0 0 - stateC r v (n - 1) 0)) =
        -Complex.I * (Complex.I * stateC r v 0 1) := congrArg (-Complex.I * ·) hd
    linear_combination hmul + ((w (n - 1) : ℂ) * stateC r v 0 0 - stateC r v 0 1) * hI2
  constructor
  · ext i
    simp only [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, Pi.sub_apply,
      Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
    rw [lapI_mulVec_apply hn]
    by_cases hi0 : i.val = 0
    · have hi_eq : i = ⟨0, by omega⟩ := Fin.ext hi0
      rw [hi_eq]
      have hrot : finRotate n ⟨0, by omega⟩ = ⟨1, by omega⟩ := by
        ext; exact finRotate_val_of_lt hn ⟨0, by omega⟩ (by dsimp; omega)
      have hsymm : (finRotate n).symm ⟨0, by omega⟩ = ⟨n - 1, by omega⟩ := by
        ext; exact finRotate_symm_val_zero hn
      have hlt0 : (⟨0, by omega⟩ : Fin n).val + 1 < n := by dsimp; omega
      have hnot : ¬ ((⟨n - 1, by omega⟩ : Fin n).val + 1 < n) := by dsimp; omega
      rw [if_pos hlt0, hrot, hsymm, if_neg hnot]
      simp only [fromKerVecC]
      rw [hlast_p]
      have := stateC_lap_eq r v 0
      linear_combination this
    · by_cases hilast : i.val + 1 < n
      · have hrot : finRotate n i = ⟨i.val + 1, hilast⟩ := by
          ext; exact finRotate_val_of_lt hn i hilast
        have hsymm : (finRotate n).symm i = ⟨i.val - 1, by omega⟩ := by
          ext; exact finRotate_symm_val_pos hn i (by omega)
        have hlt2 : (⟨i.val - 1, by omega⟩ : Fin n).val + 1 < n := by dsimp; omega
        rw [if_pos hilast, hrot, hsymm, if_pos hlt2]
        simp only [fromKerVecC]
        have hprev : (w (i.val - 1) : ℂ) * (stateC r v i.val 0 - stateC r v (i.val - 1) 0) =
            stateC r v i.val 1 := by
          have hd := wC_mul_stateC_diff r v (i.val - 1)
          have he : i.val - 1 + 1 = i.val := by omega
          rwa [he] at hd
        rw [hprev]
        have := stateC_lap_eq r v i.val
        linear_combination this
      · have hi_eq : i = ⟨n - 1, by omega⟩ := Fin.ext (by have := i.isLt; dsimp; omega)
        rw [hi_eq]
        have hrot : finRotate n ⟨n - 1, by omega⟩ = ⟨0, by omega⟩ := by
          ext; exact finRotate_val_last hn
        have hsymm : (finRotate n).symm ⟨n - 1, by omega⟩ = ⟨n - 1 - 1, by omega⟩ := by
          ext; exact finRotate_symm_val_pos hn ⟨n - 1, by omega⟩ (by dsimp; omega)
        have hnot : ¬ ((⟨n - 1, by omega⟩ : Fin n).val + 1 < n) := by dsimp; omega
        have hlt2 : (⟨n - 1 - 1, by omega⟩ : Fin n).val + 1 < n := by dsimp; omega
        rw [if_neg hnot, hrot, hsymm, if_pos hlt2]
        simp only [fromKerVecC]
        have hprev : (w (n - 1 - 1) : ℂ) * (stateC r v (n - 1) 0 - stateC r v (n - 1 - 1) 0) =
            stateC r v (n - 1) 1 := by
          have hd := wC_mul_stateC_diff r v (n - 1 - 1)
          have he : n - 1 - 1 + 1 = n - 1 := by omega
          rwa [he] at hd
        rw [hprev, ← hDn0]
        have hlap_last := stateC_lap_eq r v (n - 1)
        rw [hn_eq] at hlap_last
        linear_combination hlap_last
  · ext j
    fin_cases j
    · simp [toKerVecC, fromKerVecC, stateC_zero]
    · change (w (n - 1) : ℂ) * (stateC r v 0 0 + Complex.I * stateC r v (n - 1) 0) = v 1
      rw [hlast_p, stateC_zero]

private noncomputable def kerEquivC {n : ℕ} (hn : 3 ≤ n) (r : ℝ) :
    LinearMap.ker (lapI n - (r : ℂ) • (1 : Matrix (Fin n) (Fin n) ℂ)).mulVecLin ≃ₗ[ℂ]
      LinearMap.ker (DC n r - Complex.I • (1 : Matrix (Fin 2) (Fin 2) ℂ)).mulVecLin where
  toFun u :=
    ⟨toKerVecC hn u.1, by
      rw [LinearMap.mem_ker, Matrix.mulVecLin_apply, Matrix.sub_mulVec, Matrix.smul_mulVec,
        Matrix.one_mulVec]
      exact sub_eq_zero.mpr (stateC_of_lapI_ker hn r u.1 u.2).2⟩
  map_add' u v := by
    ext j
    fin_cases j
    · simp [toKerVecC]
    · simp [toKerVecC]; ring
  map_smul' c u := by
    ext j
    fin_cases j
    · simp [toKerVecC]
    · simp [toKerVecC]; ring
  invFun v :=
    ⟨fromKerVecC r v.1, (lapI_of_DC_ker hn r v.1 v.2).1⟩
  left_inv u := by
    ext i
    exact (stateC_of_lapI_ker hn r u.1 u.2).1 i.val i.isLt |>.1
  right_inv v := by
    ext j
    exact congrFun (lapI_of_DC_ker hn r v.1 v.2).2 j

private lemma det_DC_sub_I (n : ℕ) (r : ℝ) :
    (DC n r - Complex.I • (1 : Matrix (Fin 2) (Fin 2) ℂ)).det = -Complex.I * ((D n r).trace : ℂ) := by
  have hdet : (D n r 0 0 : ℂ) * (D n r 1 1 : ℂ) - (D n r 0 1 : ℂ) * (D n r 1 0 : ℂ) = 1 := by
    have h := det_D n r
    rw [Matrix.det_fin_two] at h
    exact_mod_cast h
  have htr : ((D n r).trace : ℂ) = (D n r 0 0 : ℂ) + (D n r 1 1 : ℂ) := by
    rw [Matrix.trace_fin_two]
    push_cast
    rfl
  rw [Matrix.det_fin_two, htr]
  simp only [DC, Matrix.sub_apply, Matrix.map_apply, Matrix.smul_apply, Matrix.one_apply,
    Fin.isValue, ↓reduceIte, smul_eq_mul, mul_one, zero_ne_one, one_ne_zero, mul_zero, sub_zero]
  have hI2 : Complex.I * Complex.I = -1 := Complex.I_mul_I
  linear_combination hdet + hI2

private lemma finrank_ker_DC_sub_I (n : ℕ) (r : ℝ) :
    Module.finrank ℂ (LinearMap.ker (DC n r - Complex.I • (1 : Matrix (Fin 2) (Fin 2) ℂ)).mulVecLin) =
      if (D n r).trace = 0 then 1 else 0 := by
  set M := DC n r - Complex.I • (1 : Matrix (Fin 2) (Fin 2) ℂ)
  have hle : Module.finrank ℂ (LinearMap.ker M.mulVecLin) ≤ 2 := by
    calc Module.finrank ℂ (LinearMap.ker M.mulVecLin)
        ≤ Module.finrank ℂ (Fin 2 → ℂ) := Submodule.finrank_le _
      _ = 2 := Module.finrank_fin_fun ℂ
  have hne2 : Module.finrank ℂ (LinearMap.ker M.mulVecLin) ≠ 2 := by
    intro h2
    have htop : LinearMap.ker M.mulVecLin = ⊤ := by
      apply Submodule.eq_top_of_finrank_eq
      simpa [Module.finrank_fin_fun] using h2
    have hv : M.mulVec (Pi.single 0 1) = 0 := by
      have : Pi.single (0 : Fin 2) (1 : ℂ) ∈ LinearMap.ker M.mulVecLin := by rw [htop]; trivial
      exact this
    have h00 : M 0 0 = 0 := by
      have := congrFun hv 0
      simpa [Matrix.mulVec_single] using this
    have hEq : (D n r 0 0 : ℂ) = Complex.I := by
      have : (D n r 0 0 : ℂ) - Complex.I = 0 := by
        simpa [M, DC] using h00
      exact sub_eq_zero.mp this
    have him := congrArg Complex.im hEq
    simp at him
  by_cases htr : (D n r).trace = 0
  · rw [if_pos htr]
    have hdet0 : M.det = 0 := by
      rw [det_DC_sub_I, htr]
      simp
    obtain ⟨v, hv_ne, hv_ker⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet0
    have hpos : 0 < Module.finrank ℂ (LinearMap.ker M.mulVecLin) :=
      Module.finrank_pos_iff_exists_ne_zero.mpr ⟨⟨v, hv_ker⟩, fun h => hv_ne (congrArg Subtype.val h)⟩
    omega
  · rw [if_neg htr]
    have hdet_ne : M.det ≠ 0 := by
      rw [det_DC_sub_I]
      have h1 : (-Complex.I : ℂ) ≠ 0 := by simp [Complex.I_ne_zero]
      have h2 : ((D n r).trace : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr htr
      exact mul_ne_zero h1 h2
    have hbot : LinearMap.ker M.mulVecLin = ⊥ := by
      rw [Submodule.eq_bot_iff]
      intro v hv
      by_contra hv_ne
      exact hdet_ne (Matrix.exists_mulVec_eq_zero_iff.mp ⟨v, hv_ne, hv⟩)
    rw [hbot, finrank_bot]

private lemma finrank_ker_lapI {n : ℕ} (r : ℝ) :
    Module.finrank ℂ (LinearMap.ker (lapI n - (r : ℂ) • (1 : Matrix (Fin n) (Fin n) ℂ)).mulVecLin) =
      (Finset.univ.filter fun i : Fin n => (lapI_isHermitian n).eigenvalues i = r).card := by
  set hA := lapI_isHermitian n
  set U := hA.eigenvectorUnitary
  have hdiag : lapI n - (r : ℂ) • (1 : Matrix (Fin n) (Fin n) ℂ) =
      Unitary.conjStarAlgAut ℂ _ U (Matrix.diagonal fun i => (hA.eigenvalues i : ℂ) - (r : ℂ)) := by
    have h1 : (r : ℂ) • (1 : Matrix (Fin n) (Fin n) ℂ) =
        Unitary.conjStarAlgAut ℂ _ U (Matrix.diagonal fun _ => (r : ℂ)) := by
      have : (Matrix.diagonal (fun _ : Fin n => (r : ℂ))) = (r : ℂ) • (1 : Matrix (Fin n) (Fin n) ℂ) := by
        ext i j; by_cases h : i = j <;> simp [h]
      rw [this, map_smul, map_one]
    have h2 : lapI n = Unitary.conjStarAlgAut ℂ _ U (Matrix.diagonal (RCLike.ofReal ∘ hA.eigenvalues)) :=
      hA.spectral_theorem
    conv_lhs => rw [h2, h1]
    rw [← map_sub]
    congr 1
    ext i j
    by_cases h : i = j <;> simp [h]
  have hrank : (lapI n - (r : ℂ) • (1 : Matrix (Fin n) (Fin n) ℂ)).rank =
      Fintype.card {i : Fin n // hA.eigenvalues i ≠ r} := by
    have hU : IsUnit (U : Matrix (Fin n) (Fin n) ℂ).det :=
      Matrix.isUnit_det_of_left_inverse (Unitary.coe_star_mul_self U)
    have hUs : IsUnit ((star U : unitaryGroup (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ).det :=
      Matrix.isUnit_det_of_left_inverse (Unitary.coe_mul_star_self U)
    rw [hdiag, Unitary.conjStarAlgAut_apply, ← Unitary.coe_star,
      Matrix.rank_mul_eq_left_of_isUnit_det _ _ hUs,
      Matrix.rank_mul_eq_right_of_isUnit_det _ _ hU, Matrix.rank_diagonal]
    refine Fintype.card_congr (Equiv.subtypeEquivRight fun i => ?_)
    exact ⟨fun h heq => h (by rw [heq, sub_self]), fun h hsub => h (Complex.ofReal_injective (sub_eq_zero.mp hsub))⟩
  have hrn := LinearMap.finrank_range_add_finrank_ker
    (lapI n - (r : ℂ) • (1 : Matrix (Fin n) (Fin n) ℂ)).mulVecLin
  rw [Module.finrank_fin_fun] at hrn
  have hrg : Module.finrank ℂ (LinearMap.range (lapI n - (r : ℂ) • (1 : Matrix (Fin n) (Fin n) ℂ)).mulVecLin) =
      (lapI n - (r : ℂ) • (1 : Matrix (Fin n) (Fin n) ℂ)).rank := rfl
  rw [hrg, hrank] at hrn
  have hcard : Fintype.card {i : Fin n // hA.eigenvalues i ≠ r} +
      (Finset.univ.filter fun i : Fin n => hA.eigenvalues i = r).card = n := by
    rw [Fintype.card_subtype]
    have hsum := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin n)))
      (p := fun i => hA.eigenvalues i = r)
    simpa [Finset.card_univ, Fintype.card_fin, add_comm] using hsum
  omega

private lemma main_H2 : OMA.R_oeis_a401899_R1.H2 := by
  intro n hn
  change {r : ℝ | (D n r).trace = 0}.ncard = n
  set hA := lapI_isHermitian n
  set S : Finset ℝ := Finset.univ.image hA.eigenvalues
  have hcard_eq : ∀ r : ℝ,
      (Finset.univ.filter fun i : Fin n => hA.eigenvalues i = r).card =
        if (D n r).trace = 0 then 1 else 0 := by
    intro r
    rw [← finrank_ker_lapI r, (kerEquivC hn r).finrank_eq, finrank_ker_DC_sub_I]
  have hset : {r : ℝ | (D n r).trace = 0} = (S : Set ℝ) := by
    ext r
    simp only [Set.mem_ofPred_eq, Finset.mem_coe, S, Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · intro htr
      have hc := hcard_eq r
      rw [if_pos htr] at hc
      have hne : (Finset.univ.filter fun i : Fin n => hA.eigenvalues i = r).Nonempty :=
        Finset.card_pos.mp (by omega)
      obtain ⟨i, hi⟩ := hne
      exact ⟨i, (Finset.mem_filter.mp hi).2⟩
    · rintro ⟨i, rfl⟩
      have hpos : 0 < (Finset.univ.filter fun j : Fin n => hA.eigenvalues j = hA.eigenvalues i).card :=
        Finset.card_pos.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, rfl⟩⟩
      rw [hcard_eq] at hpos
      by_contra htr
      rw [if_neg htr] at hpos
      omega
  rw [hset, Set.ncard_coe_finset]
  have hsum : ∑ r ∈ S, (Finset.univ.filter fun i : Fin n => hA.eigenvalues i = r).card = n := by
    have := Finset.card_eq_sum_card_fiberwise (f := hA.eigenvalues)
      (s := (Finset.univ : Finset (Fin n))) (t := S) (fun i _ => Finset.mem_image_of_mem _ (Finset.mem_univ i))
    simpa [Finset.card_univ, Fintype.card_fin] using this.symm
  have hones : ∀ r ∈ S, (Finset.univ.filter fun i : Fin n => hA.eigenvalues i = r).card = 1 := by
    intro r hr
    have htr : (D n r).trace = 0 := by
      have : r ∈ (S : Set ℝ) := hr
      rw [← hset] at this
      exact this
    rw [hcard_eq r, if_pos htr]
  have htotal : S.card = n := by
    calc S.card
        = ∑ _r ∈ S, (1 : ℕ) := by rw [Finset.sum_const, smul_eq_mul, mul_one]
      _ = ∑ r ∈ S, (Finset.univ.filter fun i : Fin n => hA.eigenvalues i = r).card :=
            Finset.sum_congr rfl fun r hr => (hones r hr).symm
      _ = n := hsum
  exact htotal

end OMA_Proof_a401899_H2

theorem OMA.solution : OMA.R_oeis_a401899_R1.H2 :=
  OMA_Proof_a401899_H2.main_H2
