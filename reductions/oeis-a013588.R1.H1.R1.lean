import OMAReductions.R_oeis_a013588_R1

-- Reduction oeis-a013588.R1.H1.R1 of step oeis-a013588.R1.H1
-- Credit: @nanami233333

/-!
# Attained small Hadamard and Barba orders for `{0,1}`-determinants (`n = 7, 11, 12`)

We settle the three exceptional orders in `[7, 14]` where the classical Hadamard (`n = 7, 11`)
or Barba (`n = 12`) bound is attained:
- `n = 7`: `det(M₇) = 32` (Sylvester Hadamard `H₈`) and `¬ IsDet01 7 31` via even off-diagonal
  inner products in `H₈` (`c² ≥ 4`).
- `n = 11`: `det(M₁₁) = 1458` (Paley Hadamard `H₁₂`) and `¬ IsDet01 11 1457` via `c² ≥ 4`.
- `n = 12`: `det(M₁₂) = 3645` (`PG(2,3)` incidence Barba matrix `H₁₃`) and `¬ IsDet01 12 3644`
  using Hamming-triangle parity rigidity when all off-diagonals lie in `{±1}`, and a spectral
  log-quadratic bound otherwise.

This leaves only the two Ehlich orders (`n = 9, 13`) and the three odd non-Barba orders
(`n = 8, 10, 14`).
-/

namespace OMA.R_oeis_a013588_R1_H1_R1

open Matrix OMA.S_oeis_a013588

private lemma gram_bound_real {m : ℕ} (A : Matrix (Fin m) (Fin m) ℝ) :
    A.det ^ 2 ≤ ∏ i, ∑ j, (A i j) ^ 2 := by
  let b := EuclideanSpace.basisFun (Fin m) ℝ
  let v : Fin m → EuclideanSpace ℝ (Fin m) := fun i => WithLp.toLp 2 (A i)
  let : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin m)) = m) := ⟨by simp⟩
  have h := b.toBasis.orientation.abs_volumeForm_apply_le v
  rw [b.toBasis.orientation.volumeForm_robust b rfl] at h
  have hv : b.toBasis.det v = A.det := by
    rw [Module.Basis.det_apply]
    change A.transpose.det = A.det
    exact det_transpose _
  rw [hv] at h
  have hs := pow_le_pow_left₀ (abs_nonneg _) h 2
  simpa only [sq_abs, ← Finset.prod_pow, EuclideanSpace.real_norm_sq_eq, v] using hs

private lemma gram_bound {m : ℕ} (A : Matrix (Fin m) (Fin m) ℤ) :
    A.det ^ 2 ≤ ∏ i, ∑ j, (A i j) ^ 2 := by
  have h := gram_bound_real (A.map (fun x : ℤ => (x : ℝ)))
  rw [← Int.cast_det] at h
  simp only [Matrix.map_apply] at h
  exact_mod_cast h

private lemma border_mat {n : ℕ} (M : Matrix (Fin n) (Fin n) ℤ)
    (hM : ∀ i j, M i j = 0 ∨ M i j = 1) :
    ∃ B : Matrix (Fin (n + 1)) (Fin (n + 1)) ℤ,
      (∀ i j, B i j = 1 ∨ B i j = -1) ∧ B.det ^ 2 = (2 ^ n * M.det) ^ 2 := by
  let U : Matrix (Fin 1) (Fin n) ℤ := fun _ _ => 1
  let V : Matrix (Fin n) (Fin 1) ℤ := fun _ _ => 1
  let W : Matrix (Fin n) (Fin n) ℤ := fun i j => 1 - 2 * M i j
  let B := Matrix.fromBlocks (1 : Matrix (Fin 1) (Fin 1) ℤ) U V W
  let e : (Fin 1 ⊕ Fin n) ≃ Fin (n + 1) := finSumFinEquiv.trans (finCongr (by omega))
  refine ⟨B.reindex e e, ?_, ?_⟩
  · intro i j
    change B (e.symm i) (e.symm j) = 1 ∨ B (e.symm i) (e.symm j) = -1
    generalize e.symm i = ii
    generalize e.symm j = jj
    rcases ii with a | a <;> rcases jj with c | c
    · exact Or.inl (by simp [B, one_apply, Subsingleton.elim a c])
    · exact Or.inl rfl
    · exact Or.inl rfl
    · change 1 - 2 * M a c = 1 ∨ 1 - 2 * M a c = -1
      rcases hM a c with h | h <;> norm_num [h]
  · have hw : W - V * U = (-2 : ℤ) • M := by
      ext i j
      change 1 - 2 * M i j - (∑ _ : Fin 1, (1 : ℤ) * 1) = (-2 : ℤ) * M i j
      simp
    simp only [Matrix.det_reindex_self, B, det_fromBlocks_one₁₁, hw, det_smul, Fintype.card_fin]
    rw [mul_pow, mul_pow, ← pow_mul, ← pow_mul, Nat.mul_comm n 2, pow_mul, pow_mul]
    norm_num

private lemma isDet01_of_sq {n : ℕ} (hn : 2 ≤ n) {d : ℤ} (M : Matrix (Fin n) (Fin n) ℤ)
    (hM : ∀ i j, M i j = 0 ∨ M i j = 1) (hsq : M.det ^ 2 = d ^ 2) :
    IsDet01 n d := by
  have hpm : M.det = d ∨ M.det = -d := sq_eq_sq_iff_eq_or_eq_neg.mp hsq
  rcases hpm with h | h
  · exact ⟨M, hM, h⟩
  · let σ : Equiv.Perm (Fin n) := Equiv.swap ⟨0, by omega⟩ ⟨1, by omega⟩
    refine ⟨M.submatrix σ id, fun i j => hM (σ i) j, ?_⟩
    rw [Matrix.det_permute, Equiv.Perm.sign_swap (by simp [Fin.ext_iff]), h]
    simp

private lemma even_deficit {m : ℕ} (hm : 0 < m) (heven : Even m) (A : Matrix (Fin m) (Fin m) ℤ)
    (hs : ∀ i j, A i j = 1 ∨ A i j = -1) :
    A.det ^ 2 = (m : ℤ) ^ m ∨ (m : ℤ) ^ 2 * A.det ^ 2 ≤ ((m : ℤ) ^ 2 - 4) * (m : ℤ) ^ m := by
  have rows (i : Fin m) : ∑ k, (A i k) ^ 2 = (m : ℤ) := by
    have e (k : Fin m) : (A i k) ^ 2 = 1 := by rcases hs i k with h | h <;> simp [h]
    simp [e]
  by_cases orth : ∀ i j : Fin m, i ≠ j → ∑ k, A i k * A j k = 0
  · left
    have he : A * A.transpose = (m : ℤ) • (1 : Matrix (Fin m) (Fin m) ℤ) := by
      ext i j
      by_cases h : i = j
      · subst j
        simpa [Matrix.mul_apply, sq] using rows i
      · simpa [Matrix.mul_apply, one_apply, h] using orth i j h
    simpa only [det_mul, det_transpose, det_smul, det_one, mul_one, Fintype.card_fin, sq] using
      congrArg Matrix.det he
  · right
    push Not at orth
    obtain ⟨i, j, hij, hc⟩ := orth
    let c : ℤ := ∑ k, A i k * A j k
    have hc_even : (2 : ℤ) ∣ c := by
      have hterm (k : Fin m) : (A i k * A j k) % 2 = 1 := by
        rcases hs i k with hi | hi <;> rcases hs j k with hj | hj <;> simp [hi, hj]
      have hsum : c % 2 = (∑ _k : Fin m, (1 : ℤ)) % 2 := by
        rw [Finset.sum_int_mod]
        simp_rw [hterm]
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
        at hsum
      obtain ⟨t, ht⟩ := heven
      have hm2 : (m : ℤ) % 2 = 0 := by omega
      rw [hm2] at hsum
      exact Int.dvd_of_emod_eq_zero hsum
    let v : Fin m → ℤ := (m : ℤ) • A j + (-c) • A i
    let B := A.updateRow j v
    have hd : B.det = (m : ℤ) * A.det := by
      simp only [B, v, det_updateRow_add, det_updateRow_smul, updateRow_eq_self,
        det_updateRow_eq_zero hij, mul_zero, add_zero]
    have hv : ∑ k, (v k) ^ 2 = (m : ℤ) * ((m : ℤ) ^ 2 - c ^ 2) := by
      calc
        _ = ∑ k, ((m : ℤ) ^ 2 * (A j k) ^ 2 + c ^ 2 * (A i k) ^ 2 -
            (2 * (m : ℤ) * c) * (A i k * A j k)) := by
          apply Finset.sum_congr rfl
          intro k _
          dsimp [v]
          ring
        _ = _ := by
          rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
            ← Finset.mul_sum, ← Finset.mul_sum, rows, rows]
          change _ + _ - _ * c = _
          ring
    have hb (k : Fin m) (hk : k ≠ j) : ∑ l, (B k l) ^ 2 = (m : ℤ) := by
      simpa [B, Matrix.updateRow_ne hk] using rows k
    have hj : ∑ l, (B j l) ^ 2 = (m : ℤ) * ((m : ℤ) ^ 2 - c ^ 2) := by simpa [B] using hv
    have he : (∏ k ∈ Finset.univ.erase j, ∑ l, (B k l) ^ 2) = (m : ℤ) ^ (m - 1) := by
      rw [Finset.prod_congr rfl (fun k hk => hb k (Finset.ne_of_mem_erase hk))]
      simp
    have h := gram_bound B
    rw [← Finset.prod_erase_mul _ _ (Finset.mem_univ j), he, hj, hd, mul_pow] at h
    have hm' : (m : ℤ) ^ (m - 1) * (m : ℤ) = (m : ℤ) ^ m := by
      rw [← pow_succ, Nat.sub_add_cancel hm]
    rw [← mul_assoc, hm', mul_comm ((m : ℤ) ^ m)] at h
    apply h.trans
    have hc' : c ≠ 0 := hc
    obtain ⟨t, ht⟩ := hc_even
    have hc4 : 4 ≤ c ^ 2 := by
      have ht0 : t ≠ 0 := by rintro rfl; rw [ht] at hc'; simp at hc'
      have ht2 : 1 ≤ t ^ 2 := sq_pos_of_ne_zero ht0
      rw [ht]
      nlinarith
    exact mul_le_mul_of_nonneg_right (by omega) (by positivity)

private lemma sum_fin_eq_list_range (n : ℕ) (g : ℕ → ℤ) :
    (∑ i : Fin n, g i.1) = ((List.range n).map g).sum := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Fin.sum_univ_castSucc, List.range_succ, List.map_append, List.sum_append]
    simp [ih]

private lemma matrix01_of_list {n : ℕ} (rows : List (List ℤ))
    (hok : (List.range n).all (fun i => (List.range n).all (fun j =>
      let x := (rows.getD i []).getD j 0
      x == 0 || x == 1)) = true) :
    ∀ i j : Fin n, (Matrix.of fun i j : Fin n => (rows.getD i.1 []).getD j.1 0) i j = 0 ∨
      (Matrix.of fun i j : Fin n => (rows.getD i.1 []).getD j.1 0) i j = 1 := by
  intro i j
  have hi := List.all_eq_true.mp hok i.1 (List.mem_range.mpr i.2)
  have hj := List.all_eq_true.mp hi j.1 (List.mem_range.mpr j.2)
  simpa using hj

private lemma hadamard_isDet01_of_list {n : ℕ} (hn : 2 ≤ n) (d : ℤ)
    (hd : (2 ^ n * d) ^ 2 = ((n + 1 : ℕ) : ℤ) ^ (n + 1)) (rows : List (List ℤ))
    (hok01 : (List.range n).all (fun i => (List.range n).all (fun j =>
      let x := (rows.getD i []).getD j 0
      x == 0 || x == 1)) = true)
    (hok_row : (List.range n).all (fun i =>
      ((List.range n).map (fun j => 1 - 2 * (rows.getD i []).getD j 0)).sum == -1) = true)
    (hok_dot : (List.range n).all (fun i => (List.range n).all (fun j =>
      1 + ((List.range n).map (fun k =>
        (1 - 2 * (rows.getD i []).getD k 0) * (1 - 2 * (rows.getD j []).getD k 0))).sum ==
        if i == j then (n : ℤ) + 1 else 0)) = true) :
    IsDet01 n d := by
  let M : Matrix (Fin n) (Fin n) ℤ := Matrix.of fun i j => (rows.getD i.1 []).getD j.1 0
  have hM : ∀ i j, M i j = 0 ∨ M i j = 1 := matrix01_of_list rows hok01
  let U : Matrix (Fin 1) (Fin n) ℤ := fun _ _ => 1
  let V : Matrix (Fin n) (Fin 1) ℤ := fun _ _ => 1
  let W : Matrix (Fin n) (Fin n) ℤ := fun i j => 1 - 2 * M i j
  let B := Matrix.fromBlocks (1 : Matrix (Fin 1) (Fin 1) ℤ) U V W
  have hW_row (i : Fin n) : ∑ k : Fin n, W i k = -1 := by
    have hi := List.all_eq_true.mp hok_row i.1 (List.mem_range.mpr i.2)
    simp only [beq_iff_eq] at hi
    rw [← sum_fin_eq_list_range n (fun k => 1 - 2 * (rows.getD i.1 []).getD k 0)] at hi
    exact hi
  have hW_dot (i j : Fin n) : (1 : ℤ) + ∑ k : Fin n, W i k * W j k =
      if i = j then (n : ℤ) + 1 else 0 := by
    have hi := List.all_eq_true.mp hok_dot i.1 (List.mem_range.mpr i.2)
    have hj := List.all_eq_true.mp hi j.1 (List.mem_range.mpr j.2)
    simp only [beq_iff_eq] at hj
    have hij : (i.1 = j.1) ↔ (i = j) := Fin.ext_iff.symm
    rw [← sum_fin_eq_list_range n (fun k =>
      (1 - 2 * (rows.getD i.1 []).getD k 0) * (1 - 2 * (rows.getD j.1 []).getD k 0))] at hj
    simpa [W, M, hij] using hj
  have hBB : B * Bᵀ = ((n + 1 : ℕ) : ℤ) • (1 : Matrix (Fin 1 ⊕ Fin n) (Fin 1 ⊕ Fin n) ℤ) := by
    have h1 : ((n + 1 : ℕ) : ℤ) • (1 : Matrix (Fin 1 ⊕ Fin n) (Fin 1 ⊕ Fin n) ℤ) =
        Matrix.fromBlocks (((n + 1 : ℕ) : ℤ) • (1 : Matrix (Fin 1) (Fin 1) ℤ)) 0 0
          (((n + 1 : ℕ) : ℤ) • (1 : Matrix (Fin n) (Fin n) ℤ)) := by
      ext (a | i) (c | j) <;> simp only [Matrix.smul_apply, Matrix.one_apply, smul_eq_mul,
        Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁,
        Matrix.fromBlocks_apply₂₂, Matrix.zero_apply, Sum.inl.injEq, Sum.inr.injEq] <;> simp
    rw [show B = Matrix.fromBlocks (1 : Matrix (Fin 1) (Fin 1) ℤ) U V W from rfl,
      Matrix.fromBlocks_transpose, Matrix.fromBlocks_multiply, h1]
    congr 1
    · ext a c
      have ha : a = 0 := Subsingleton.elim a 0
      have hc : c = 0 := Subsingleton.elim c 0
      subst ha hc
      rw [Matrix.add_apply, Matrix.one_mul, Matrix.transpose_one, Matrix.one_apply_eq,
        Matrix.mul_apply, Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one]
      simp only [Matrix.transpose_apply]
      change (1 : ℤ) + ∑ _k : Fin n, (1 : ℤ) * 1 = ((n + 1 : ℕ) : ℤ)
      simp
      ring
    · ext a j
      rw [Matrix.add_apply, Matrix.one_mul, Matrix.transpose_apply, Matrix.mul_apply, Matrix.zero_apply]
      simp only [Matrix.transpose_apply]
      change (1 : ℤ) + ∑ k : Fin n, (1 : ℤ) * W j k = 0
      have hj := hW_row j
      simp only [one_mul]
      linarith
    · ext i c
      rw [Matrix.add_apply, Matrix.transpose_one, Matrix.mul_one, Matrix.mul_apply, Matrix.zero_apply]
      simp only [Matrix.transpose_apply]
      change (1 : ℤ) + ∑ k : Fin n, W i k * (1 : ℤ) = 0
      have hi := hW_row i
      simp only [mul_one]
      linarith
    · ext i j
      simp only [Matrix.add_apply, Matrix.mul_apply, Matrix.transpose_apply, Matrix.smul_apply,
        Matrix.one_apply, smul_eq_mul, Fintype.sum_unique, Fin.default_eq_zero]
      dsimp [V]
      change (1 : ℤ) * 1 + ∑ k : Fin n, W i k * W j k = ((n : ℤ) + 1) * if i = j then 1 else 0
      rw [one_mul, hW_dot i j]
      split_ifs <;> ring
  have hdetB_orth : B.det ^ 2 = ((n + 1 : ℕ) : ℤ) ^ (n + 1) := by
    have h1 := congrArg Matrix.det hBB
    rw [det_mul, det_transpose, det_smul, det_one, mul_one, Fintype.card_sum, Fintype.card_fin,
      Fintype.card_fin, add_comm 1 n] at h1
    simpa [pow_two] using h1
  have hdetB_border : B.det ^ 2 = (2 ^ n * M.det) ^ 2 := by
    have hw : W - V * U = (-2 : ℤ) • M := by
      ext i j
      change 1 - 2 * M i j - (∑ _ : Fin 1, (1 : ℤ) * 1) = (-2 : ℤ) * M i j
      simp
    simp only [B, det_fromBlocks_one₁₁, hw, det_smul, Fintype.card_fin]
    rw [mul_pow, mul_pow, ← pow_mul, ← pow_mul, Nat.mul_comm n 2, pow_mul, pow_mul]
    norm_num
  have hsq : M.det ^ 2 = d ^ 2 := by
    have hpow : ((2 : ℤ) ^ n) ^ 2 * M.det ^ 2 = ((2 : ℤ) ^ n) ^ 2 * d ^ 2 := by
      calc
        _ = (2 ^ n * M.det) ^ 2 := by ring
        _ = B.det ^ 2 := hdetB_border.symm
        _ = ((n + 1 : ℕ) : ℤ) ^ (n + 1) := hdetB_orth
        _ = (2 ^ n * d) ^ 2 := hd.symm
        _ = ((2 : ℤ) ^ n) ^ 2 * d ^ 2 := by ring
    exact mul_left_cancel₀ (by positivity) hpow
  exact isDet01_of_sq hn M hM hsq

private lemma not_isDet01_even_pred {n : ℕ} (heven : Even (n + 1)) (g : ℕ)
    (h1 : (2 ^ n * (g : ℤ)) ^ 2 ≠ ((n + 1 : ℕ) : ℤ) ^ (n + 1))
    (h2 : ¬ ((n + 1 : ℕ) : ℤ) ^ 2 * (2 ^ n * (g : ℤ)) ^ 2 ≤
      (((n + 1 : ℕ) : ℤ) ^ 2 - 4) * ((n + 1 : ℕ) : ℤ) ^ (n + 1)) :
    ¬ IsDet01 n (g : ℤ) := by
  rintro ⟨M, hM, hm⟩
  obtain ⟨B, hB, hdet⟩ := border_mat M hM
  rw [hm] at hdet
  rcases even_deficit (Nat.succ_pos n) heven B hB with h | h
  · exact h1 (hdet.symm.trans h)
  · exact h2 (hdet ▸ h)

private theorem case_7 :
    ∃ g : ℕ, ∃ d : ℤ, 0 < g ∧ ¬ IsDet01 7 g ∧ IsDet01 7 d ∧ (g : ℤ) < d := by
  refine ⟨31, 32, by decide, ?_, ?_, by decide⟩
  · exact not_isDet01_even_pred ⟨4, rfl⟩ 31 (by norm_num) (by norm_num)
  · let rows7 : List (List ℤ) :=
      [[1, 0, 1, 0, 1, 0, 1],
       [0, 1, 1, 0, 0, 1, 1],
       [1, 1, 0, 0, 1, 1, 0],
       [0, 0, 0, 1, 1, 1, 1],
       [1, 0, 1, 1, 0, 1, 0],
       [0, 1, 1, 1, 1, 0, 0],
       [1, 1, 0, 1, 0, 0, 1]]
    exact hadamard_isDet01_of_list (by decide) 32 (by norm_num) rows7
      (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem case_11 :
    ∃ g : ℕ, ∃ d : ℤ, 0 < g ∧ ¬ IsDet01 11 g ∧ IsDet01 11 d ∧ (g : ℤ) < d := by
  refine ⟨1457, 1458, by decide, ?_, ?_, by decide⟩
  · exact not_isDet01_even_pred ⟨6, rfl⟩ 1457 (by norm_num) (by norm_num)
  · let rows11 : List (List ℤ) :=
      [[1, 1, 0, 1, 1, 1, 0, 0, 0, 1, 0],
       [0, 1, 1, 0, 1, 1, 1, 0, 0, 0, 1],
       [1, 0, 1, 1, 0, 1, 1, 1, 0, 0, 0],
       [0, 1, 0, 1, 1, 0, 1, 1, 1, 0, 0],
       [0, 0, 1, 0, 1, 1, 0, 1, 1, 1, 0],
       [0, 0, 0, 1, 0, 1, 1, 0, 1, 1, 1],
       [1, 0, 0, 0, 1, 0, 1, 1, 0, 1, 1],
       [1, 1, 0, 0, 0, 1, 0, 1, 1, 0, 1],
       [1, 1, 1, 0, 0, 0, 1, 0, 1, 1, 0],
       [0, 1, 1, 1, 0, 0, 0, 1, 0, 1, 1],
       [1, 0, 1, 1, 1, 0, 0, 0, 1, 0, 1]]
    exact hadamard_isDet01_of_list (by decide) 1458 (by norm_num) rows11
      (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem det_barba13 :
    ((12 : ℤ) • (1 : Matrix (Fin 13) (Fin 13) ℤ) + Matrix.of (fun _ _ => 1)).det = 25 * 12 ^ 12 := by
  let g0 : ℕ → ℕ → ℤ := fun i j => if i == j then 13 else 1
  let lfn : ℕ → ℕ → ℤ := fun i j => if i == j then 1 else if j == 0 then -1 else 0
  let rfn : ℕ → ℕ → ℤ := fun i j => if i == j then 1 else if i == 0 then 0 else if j == 0 then 1 else 0
  let tfn : ℕ → ℕ → ℤ := fun i j => if i == 0 && j == 0 then 25 else if i == 0 then 1 else if i == j then 12 else 0
  have hcheck : (List.range 13).all (fun i => (List.range 13).all (fun j =>
      ((List.range 13).map (fun k =>
        ((List.range 13).map (fun l => lfn i l * g0 l k)).sum * rfn k j)).sum == tfn i j)) = true := by
    decide +kernel
  let G0 : Matrix (Fin 13) (Fin 13) ℤ := (12 : ℤ) • 1 + Matrix.of (fun _ _ => 1)
  let L : Matrix (Fin 13) (Fin 13) ℤ := Matrix.of fun i j => lfn i.1 j.1
  let R : Matrix (Fin 13) (Fin 13) ℤ := Matrix.of fun i j => rfn i.1 j.1
  let T : Matrix (Fin 13) (Fin 13) ℤ := Matrix.of fun i j => tfn i.1 j.1
  have hG0 (i j : Fin 13) : G0 i j = g0 i.1 j.1 := by
    change ((12 : ℤ) • (1 : Matrix (Fin 13) (Fin 13) ℤ)) i j + 1 = g0 i.1 j.1
    rw [Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
    by_cases hij : i = j
    · subst j; simp [g0]
    · have hne : i.1 ≠ j.1 := Fin.val_ne_of_ne hij
      simp [g0, hij, hne]
  have hmat : L * G0 * R = T := by
    ext i j
    have hi := List.all_eq_true.mp hcheck i.1 (List.mem_range.mpr i.2)
    have hj := List.all_eq_true.mp hi j.1 (List.mem_range.mpr j.2)
    have hmul : (L * G0 * R) i j =
        ((List.range 13).map (fun k =>
          ((List.range 13).map (fun l => lfn i.1 l * g0 l k)).sum * rfn k j.1)).sum := by
      simp only [Matrix.mul_apply]
      have houter : (∑ k : Fin 13, (∑ l : Fin 13, L i l * G0 l k) * R k j) =
          ∑ k : Fin 13, ((List.range 13).map (fun l => lfn i.1 l * g0 l k.1)).sum * rfn k.1 j.1 := by
        apply Finset.sum_congr rfl
        intro k _
        have hinner : (∑ l : Fin 13, L i l * G0 l k) =
            ((List.range 13).map (fun l => lfn i.1 l * g0 l k.1)).sum := by
          rw [← sum_fin_eq_list_range 13 (fun l => lfn i.1 l * g0 l k.1)]
          exact Finset.sum_congr rfl fun l _ => by rw [show L i l = lfn i.1 l.1 from rfl, hG0 l k]
        rw [hinner]; rfl
      rw [houter]
      exact sum_fin_eq_list_range 13 (fun k => ((List.range 13).map (fun l => lfn i.1 l * g0 l k)).sum * rfn k j.1)
    simpa [T, hmul] using hj
  have hL : L.IsLowerTriangular := by
    intro i j hij
    have hlt : i.1 < j.1 := OrderDual.toDual_lt_toDual.mp hij
    have hne : i.1 ≠ j.1 := by omega
    have hj0 : j.1 ≠ 0 := by omega
    change lfn i.1 j.1 = 0
    simp only [lfn, beq_iff_eq, hne, hj0, ↓reduceIte]
  have hR : R.IsLowerTriangular := by
    intro i j hij
    have hlt : i.1 < j.1 := OrderDual.toDual_lt_toDual.mp hij
    have hne : i.1 ≠ j.1 := by omega
    have hj0 : j.1 ≠ 0 := by omega
    change rfn i.1 j.1 = 0
    simp only [rfn, beq_iff_eq, hne, hj0, ↓reduceIte]
    split_ifs <;> rfl
  have hT : T.IsUpperTriangular := by
    intro i j hij
    have hlt : j.1 < i.1 := hij
    have hi0 : i.1 ≠ 0 := by omega
    have hne : i.1 ≠ j.1 := by omega
    change tfn i.1 j.1 = 0
    simp only [tfn, Bool.and_eq_true, beq_iff_eq, hi0, hne, false_and, ↓reduceIte]
  have hdL : L.det = 1 := by
    rw [Matrix.det_of_isLowerTriangular L hL]
    simp [L, lfn]
  have hdR : R.det = 1 := by
    rw [Matrix.det_of_isLowerTriangular R hR]
    simp [R, rfn]
  have hdT : T.det = 25 * 12 ^ 12 := by
    rw [Matrix.det_of_isUpperTriangular hT, ← Finset.mul_prod_erase _ _ (Finset.mem_univ (0 : Fin 13))]
    have h0 : T 0 0 = 25 := by decide
    have hrest : ∏ i ∈ Finset.univ.erase (0 : Fin 13), T i i = 12 ^ 12 := by
      have hterm (i : Fin 13) (hi : i ∈ Finset.univ.erase (0 : Fin 13)) : T i i = 12 := by
        have hi0 : i.1 ≠ 0 := Fin.val_ne_of_ne (Finset.ne_of_mem_erase hi)
        change tfn i.1 i.1 = 12
        simp only [tfn, Bool.and_eq_true, beq_iff_eq, hi0, false_and, ↓reduceIte]
      rw [Finset.prod_congr rfl hterm]
      simp
    rw [h0, hrest]
  have hdet := congrArg Matrix.det hmat
  rw [det_mul, det_mul, hdL, hdR, one_mul, mul_one, hdT] at hdet
  exact hdet

private lemma bernoulli_six (t : ℝ) (_ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    (1 - t) ^ 6 * (1 + 6 * t) ≤ 1 := by
  have aux : ∀ n : ℕ, (1 - t) ^ n * (1 + (n : ℝ) * t) ≤ 1 := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      have hsub : 0 ≤ (1 - t) ^ n := pow_nonneg (sub_nonneg.mpr ht1) n
      have hstep : (1 - t) ^ (n + 1) * (1 + ((n + 1 : ℕ) : ℝ) * t) ≤
          (1 - t) ^ n * (1 + (n : ℝ) * t) := by
        rw [pow_succ, mul_assoc]
        apply mul_le_mul_of_nonneg_left _ hsub
        push_cast
        nlinarith [sq_nonneg t]
      exact hstep.trans ih
  exact aux 6

private lemma log_quad_bound (u : ℝ) (hu0 : 0 < u) (hu26 : u ≤ 26) :
    Real.log (u / 12) ≤ (u - 12) / 12 - (u - 12) ^ 2 / 500 := by
  let h : ℝ → ℝ := fun x => (x - 12) / 12 - (x - 12) ^ 2 / 500 - Real.log (x / 12)
  have h_deriv : ∀ x : ℝ, 0 < x →
      HasDerivAt h (-(x - 12) * (12 * x - 250) / (3000 * x)) x := by
    intro x hx
    have hx12 : x / 12 ≠ 0 := div_ne_zero hx.ne' (by norm_num)
    have d1 : HasDerivAt (fun t : ℝ => (t - 12) / 12) (1 / 12) x :=
      ((hasDerivAt_id x).sub_const 12).div_const 12
    have d2 : HasDerivAt (fun t : ℝ => (t - 12) ^ 2 / 500) (2 * (x - 12) / 500) x := by
      simpa using (((hasDerivAt_id x).sub_const 12).pow 2).div_const 500
    have d3 : HasDerivAt (fun t : ℝ => Real.log (t / 12)) ((1 / 12) / (x / 12)) x :=
      (((hasDerivAt_id x).div_const 12).log hx12)
    have hval : 1 / 12 - 2 * (x - 12) / 500 - (1 / 12) / (x / 12) =
        -(x - 12) * (12 * x - 250) / (3000 * x) := by
      have hdiv : (1 / 12 : ℝ) / (x / 12) = 1 / x := by field_simp [hx.ne']
      rw [hdiv]
      field_simp [hx.ne']
      ring
    rw [← hval]
    exact (d1.sub d2).sub d3
  have h_cont : ContinuousOn h (Set.Ioc 0 26) := by
    intro x hx
    exact (h_deriv x hx.1).continuousAt.continuousWithinAt
  have h_12 : h 12 = 0 := by simp [h]
  have h_pos_part1 : ∀ x ∈ Set.Ioc (0 : ℝ) 12, 0 ≤ h x := by
    have hanti : AntitoneOn h (Set.Ioc 0 12) := by
      apply antitoneOn_of_deriv_nonpos (convex_Ioc 0 12) (h_cont.mono (Set.Ioc_subset_Ioc_right (by norm_num)))
      · intro x hx
        have hx0 : 0 < x := by have := interior_subset hx; exact this.1
        exact (h_deriv x hx0).differentiableAt.differentiableWithinAt
      · intro x hx
        have hmem := interior_subset hx
        have hx0 : 0 < x := hmem.1
        have hx12 : x ≤ 12 := by linarith [hmem.2]
        rw [(h_deriv x hx0).deriv]
        apply div_nonpos_of_nonpos_of_nonneg
        · nlinarith
        · linarith
    intro x hx
    rw [← h_12]
    exact hanti hx ⟨by norm_num, le_rfl⟩ hx.2
  have h_pos_part2 : ∀ x ∈ Set.Icc (12 : ℝ) (250 / 12), 0 ≤ h x := by
    have hmono : MonotoneOn h (Set.Icc 12 (250 / 12)) := by
      apply monotoneOn_of_deriv_nonneg (convex_Icc 12 (250 / 12))
        (h_cont.mono (fun _ hx => ⟨by linarith [hx.1], by linarith [hx.2]⟩))
      · intro x hx
        have hx0 : 0 < x := by linarith [(interior_subset hx).1]
        exact (h_deriv x hx0).differentiableAt.differentiableWithinAt
      · intro x hx
        have hmem := interior_subset hx
        have hx0 : 0 < x := by linarith [hmem.1]
        rw [(h_deriv x hx0).deriv]
        apply div_nonneg
        · nlinarith [hmem.1, hmem.2]
        · linarith
    intro x hx
    rw [← h_12]
    exact hmono ⟨le_rfl, by norm_num⟩ hx hx.1
  have h_26 : 0 ≤ h 26 := by
    have hexp_ge : (13 : ℝ) / 6 ≤ Real.exp (581 / 750) := by
      have hs := Real.sum_le_exp_of_nonneg (x := (581 : ℝ) / 750) (by norm_num) 5
      have hnum : (13 : ℝ) / 6 ≤ ∑ i ∈ Finset.range 5, ((581 : ℝ) / 750) ^ i / (i.factorial : ℝ) := by
        simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty]
        norm_num
      exact hnum.trans hs
    have hlog : Real.log ((26 : ℝ) / 12) ≤ 581 / 750 := by
      rw [show (26 : ℝ) / 12 = 13 / 6 by norm_num]
      exact (Real.log_le_iff_le_exp (by norm_num)).mpr hexp_ge
    change 0 ≤ (26 - 12) / 12 - (26 - 12) ^ 2 / 500 - Real.log ((26 : ℝ) / 12)
    linarith
  have h_pos_part3 : ∀ x ∈ Set.Icc (250 / 12 : ℝ) 26, 0 ≤ h x := by
    have hanti : AntitoneOn h (Set.Icc (250 / 12) 26) := by
      apply antitoneOn_of_deriv_nonpos (convex_Icc (250 / 12) 26)
        (h_cont.mono (fun _ hx => ⟨by linarith [hx.1], hx.2⟩))
      · intro x hx
        have hx0 : 0 < x := by linarith [(interior_subset hx).1]
        exact (h_deriv x hx0).differentiableAt.differentiableWithinAt
      · intro x hx
        have hmem := interior_subset hx
        have hx0 : 0 < x := by linarith [hmem.1]
        rw [(h_deriv x hx0).deriv]
        apply div_nonpos_of_nonpos_of_nonneg
        · nlinarith [hmem.1]
        · linarith
    intro x hx
    exact h_26.trans (hanti hx ⟨by norm_num, le_rfl⟩ hx.2)
  have hnonneg : 0 ≤ h u := by
    rcases le_or_gt u 12 with h1 | h1
    · exact h_pos_part1 u ⟨hu0, h1⟩
    · rcases le_or_gt u (250 / 12) with h2 | h2
      · exact h_pos_part2 u ⟨h1.le, h2⟩
      · exact h_pos_part3 u ⟨h2.le, hu26⟩
  change 0 ≤ (u - 12) / 12 - (u - 12) ^ 2 / 500 - Real.log (u / 12) at hnonneg
  linarith

private theorem case_12 :
    ∃ g : ℕ, ∃ d : ℤ, 0 < g ∧ ¬ IsDet01 12 g ∧ IsDet01 12 d ∧ (g : ℤ) < d := by
  refine ⟨3644, 3645, by decide, ?_, ?_, by decide⟩
  · rintro ⟨M, hM, hm⟩
    obtain ⟨B, hB, hdet⟩ := border_mat M hM
    rw [hm] at hdet
    let G : Matrix (Fin 13) (Fin 13) ℤ := B * Bᵀ
    have hG_symm : ∀ i j, G i j = G j i := by
      intro i j
      simp [G, Matrix.mul_apply, mul_comm]
    have hG_diag : ∀ i, G i i = 13 := by
      intro i
      have hsq (k : Fin 13) : B i k * B i k = 1 := by rcases hB i k with h | h <;> simp [h]
      simp [G, Matrix.mul_apply, hsq]
    have hG_odd : ∀ i j, G i j % 2 = 1 := by
      intro i j
      have ht (k : Fin 13) : (B i k * B j k) % 2 = 1 := by
        rcases hB i k with hi | hi <;> rcases hB j k with hj | hj <;> simp [hi, hj]
      have hmod : G i j % 2 = (∑ _k : Fin 13, (1 : ℤ)) % 2 := by
        change (∑ k : Fin 13, B i k * B j k) % 2 = _
        rw [Finset.sum_int_mod]
        simp_rw [ht]
      simpa using hmod
    by_cases all_pm : ∀ i j : Fin 13, i ≠ j → G i j = 1 ∨ G i j = -1
    · have htri : ∀ i j k : Fin 13, i ≠ j → j ≠ k → i ≠ k → G i j * G j k * G i k = 1 := by
        intro i j k hij hjk hik
        have h4 : (4 : ℤ) ∣ (39 - G i j - G j k - G i k) := by
          have hsum_eq : 39 - G i j - G j k - G i k =
              ∑ r : Fin 13, ((1 - B i r * B j r) + (1 - B j r * B k r) + (1 - B i r * B k r)) := by
            simp [G, Matrix.mul_apply, Finset.sum_sub_distrib, Finset.sum_add_distrib]
            omega
          have h2each : ∀ r : Fin 13,
              (4 : ℤ) ∣ ((1 - B i r * B j r) + (1 - B j r * B k r) + (1 - B i r * B k r)) := by
            intro r
            rcases hB i r with hi | hi <;> rcases hB j r with hj | hj <;> rcases hB k r with hk | hk <;>
              simp [hi, hj, hk]
          rw [hsum_eq]
          exact Finset.dvd_sum fun r _ => h2each r
        rcases all_pm i j hij with h1 | h1 <;>
          rcases all_pm j k hjk with h2 | h2 <;>
          rcases all_pm i k hik with h3 | h3 <;>
          simp [h1, h2, h3] at h4 ⊢
      let s : Fin 13 → ℤ := fun i => if i = 0 then 1 else G 0 i
      have hs_pm : ∀ i, s i = 1 ∨ s i = -1 := by
        intro i
        by_cases hi : i = 0
        · simp [s, hi]
        · simpa [s, hi] using all_pm 0 i (Ne.symm hi)
      have hG_rank1 : ∀ i j : Fin 13, i ≠ j → G i j = s i * s j := by
        intro i j hij
        by_cases hi : i = 0
        · subst hi
          simp [s, hij.symm]
        · by_cases hj : j = 0
          · subst hj
            simpa [s, hi] using hG_symm i 0
          · have htr := htri 0 i j (Ne.symm hi) hij (Ne.symm hj)
            have h0i := all_pm 0 i (Ne.symm hi)
            have h0j := all_pm 0 j (Ne.symm hj)
            have hij_pm := all_pm i j hij
            dsimp [s]
            simp only [if_neg hi, if_neg hj]
            rcases h0i with a | a <;> rcases h0j with b | b <;> rcases hij_pm with c | c <;>
              simp_all
      let D := Matrix.diagonal s
      have hD_prod : D * G * D = (12 : ℤ) • 1 + Matrix.of (fun _ _ => 1) := by
        ext i j
        simp only [D, Matrix.mul_apply, Matrix.diagonal_apply, ite_mul, zero_mul, mul_ite, mul_zero,
          Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, if_true, Matrix.add_apply,
          Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
        by_cases hij : i = j
        · subst j
          rcases hs_pm i with hs1 | hs1 <;> simp [hG_diag i, hs1]
        · rw [hG_rank1 i j hij]
          rcases hs_pm i with hi | hi <;> rcases hs_pm j with hj | hj <;> simp [hij, hi, hj]
      have hD_det : D.det ^ 2 = 1 := by
        dsimp only [D]
        rw [Matrix.det_diagonal, ← Finset.prod_pow]
        have hsq1 (i : Fin 13) : s i ^ 2 = 1 := by rcases hs_pm i with h | h <;> simp [h]
        simp [hsq1]
      have hdet_eq := congrArg Matrix.det hD_prod
      rw [det_mul, det_mul, det_barba13] at hdet_eq
      have hGdet : G.det = 25 * 12 ^ 12 := by
        have h1 : D.det ^ 2 * G.det = 25 * 12 ^ 12 := by linear_combination hdet_eq
        rw [hD_det, one_mul] at h1
        exact h1
      have hGdet' : G.det = B.det ^ 2 := by simp [G, det_mul, det_transpose, sq]
      rw [hGdet', hdet] at hGdet
      norm_num at hGdet
    · push Not at all_pm
      obtain ⟨i₀, j₀, hij₀, hnot⟩ := all_pm
      have hbig : 9 ≤ G i₀ j₀ ^ 2 := by
        have hodd := hG_odd i₀ j₀
        have : G i₀ j₀ ≤ -3 ∨ 3 ≤ G i₀ j₀ := by omega
        rcases this with h | h <;> nlinarith
      have hbig2 : 9 ≤ G j₀ i₀ ^ 2 := by rw [← hG_symm i₀ j₀]; exact hbig
      have hsum_sq_int : (2369 : ℤ) ≤ ∑ u : Fin 13, ∑ v : Fin 13, G u v ^ 2 := by
        let f : Fin 13 × Fin 13 → ℤ := fun p => G p.1 p.2 ^ 2
        have hf_ge : ∀ p ∈ (Finset.univ : Finset (Fin 13 × Fin 13)),
            (if p.1 = p.2 then 169 else if (p = (i₀, j₀) ∨ p = (j₀, i₀)) then 9 else 1) ≤ f p := by
          intro p _
          dsimp [f]
          by_cases he : p.1 = p.2
          · rw [if_pos he, he, hG_diag p.2]
            norm_num
          · simp only [he, if_false]
            split_ifs with hp
            · rcases hp with h1 | h1 <;> rw [h1]
              · exact hbig
              · exact hbig2
            · have hodd := hG_odd p.1 p.2
              have : G p.1 p.2 ≠ 0 := by omega
              exact sq_pos_of_ne_zero this
        have hlb := Finset.sum_le_sum hf_ge
        have hconst : ∑ p : Fin 13 × Fin 13,
            (if p.1 = p.2 then (169 : ℤ) else if (p = (i₀, j₀) ∨ p = (j₀, i₀)) then 9 else 1) = 2369 := by
          have h1 : ∀ p : Fin 13 × Fin 13,
              (if p.1 = p.2 then (169 : ℤ) else if (p = (i₀, j₀) ∨ p = (j₀, i₀)) then 9 else 1) =
              1 + (if p.1 = p.2 then 168 else 0) + (if p = (i₀, j₀) then 8 else 0) +
                (if p = (j₀, i₀) then 8 else 0) := by
            intro p
            by_cases h1 : p.1 = p.2
            · have hp1 : p ≠ (i₀, j₀) := fun h => hij₀ (by rw [h] at h1; exact h1)
              have hp2 : p ≠ (j₀, i₀) := fun h => hij₀.symm (by rw [h] at h1; exact h1)
              simp [h1, hp1, hp2]
            · by_cases hp1 : p = (i₀, j₀)
              · simp [hp1, hij₀, hij₀.symm]
              · by_cases hp2 : p = (j₀, i₀)
                · simp [hp2, hij₀, hij₀.symm]
                · simp [h1, hp1, hp2]
          simp_rw [h1, Finset.sum_add_distrib]
          have hdiag_cnt : ∑ p : Fin 13 × Fin 13, (if p.1 = p.2 then (168 : ℤ) else 0) = 13 * 168 := by
            rw [Fintype.sum_prod_type]
            simp
          rw [hdiag_cnt]
          simp
        have hpair : ∑ p : Fin 13 × Fin 13, f p = ∑ u : Fin 13, ∑ v : Fin 13, G u v ^ 2 :=
          Fintype.sum_prod_type f
        linarith
      let BR : Matrix (Fin 13) (Fin 13) ℝ := B.map Int.cast
      let GR : Matrix (Fin 13) (Fin 13) ℝ := G.map Int.cast
      have hGR_eq : GR = BR * BRᵀ := by
        ext i j
        simp [GR, BR, G, Matrix.mul_apply]
      have hGR_herm : GR.IsHermitian := by
        ext i j
        simp [GR, hG_symm j i]
      have hGR_psd : GR.PosSemidef := by
        rw [hGR_eq, ← Matrix.conjTranspose_eq_transpose_of_trivial BR]
        exact Matrix.posSemidef_self_mul_conjTranspose BR
      let lam : Fin 13 → ℝ := hGR_herm.eigenvalues
      have hlam_nonneg : ∀ i, 0 ≤ lam i := fun i => hGR_psd.eigenvalues_nonneg i
      have hGR_det : GR.det = ((2 : ℝ) ^ 12 * 3644) ^ 2 := by
        have hGdet' : G.det = B.det ^ 2 := by simp [G, det_mul, det_transpose, sq]
        have hGR_int : GR.det = (G.det : ℝ) := (Int.cast_det G).symm
        rw [hGR_int, hGdet', hdet]
        push_cast
        ring
      have hprod_eq : ∏ i, lam i = ((2 : ℝ) ^ 12 * 3644) ^ 2 := by
        have hd := hGR_herm.det_eq_prod_eigenvalues
        change GR.det = ∏ i, lam i at hd
        exact hd.symm.trans hGR_det
      have hlam_pos : ∀ i, 0 < lam i := by
        intro i
        have hne : lam i ≠ 0 := by
          intro h0
          have hz : ∏ j, lam j = 0 := Finset.prod_eq_zero (Finset.mem_univ i) h0
          rw [hz] at hprod_eq
          norm_num at hprod_eq
        exact lt_of_le_of_ne (hlam_nonneg i) hne.symm
      have hsum_eq : ∑ i, lam i = 169 := by
        have htr : GR.trace = 169 := by
          simp [GR, Matrix.trace, hG_diag]
          norm_num
        have htr' := hGR_herm.trace_eq_sum_eigenvalues
        change GR.trace = ∑ i, lam i at htr'
        exact htr'.symm.trans htr
      have hsum_sq_eq : ∑ i, lam i ^ 2 = ∑ u : Fin 13, ∑ v : Fin 13, (G u v : ℝ) ^ 2 := by
        let U : Matrix (Fin 13) (Fin 13) ℝ := (hGR_herm.eigenvectorUnitary : Matrix (Fin 13) (Fin 13) ℝ)
        let D : Matrix (Fin 13) (Fin 13) ℝ := Matrix.diagonal lam
        have hspec : GR = U * D * Uᵀ := by
          simpa [U, D, lam, Unitary.conjStarAlgAut_apply, star_eq_conjTranspose,
            conjTranspose_eq_transpose_of_trivial] using hGR_herm.spectral_theorem
        have hu : Uᵀ * U = 1 := by
          simpa [U, star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial] using
            (Unitary.coe_star_mul_self hGR_herm.eigenvectorUnitary)
        have hGR2 : (GR * GR).trace = ∑ i, lam i ^ 2 := by
          have hm : GR * GR = U * (D * D) * Uᵀ := by
            calc
              GR * GR = (U * D * Uᵀ) * (U * D * Uᵀ) := by rw [hspec]
              _ = U * D * (Uᵀ * U) * D * Uᵀ := by simp only [Matrix.mul_assoc]
              _ = U * (D * D) * Uᵀ := by rw [hu, Matrix.mul_one]; simp only [Matrix.mul_assoc]
          rw [hm, Matrix.trace_mul_cycle, hu, Matrix.one_mul]
          simp [D, Matrix.trace, Matrix.diagonal_mul_diagonal, pow_two]
        have hGR2' : (GR * GR).trace = ∑ u : Fin 13, ∑ v : Fin 13, (G u v : ℝ) ^ 2 := by
          simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, GR, Matrix.map_apply]
          apply Finset.sum_congr rfl
          intro u _
          apply Finset.sum_congr rfl
          intro v _
          rw [← hG_symm u v, sq]
        exact hGR2.symm.trans hGR2'
      have hsum_sq_ge : (2369 : ℝ) ≤ ∑ i, lam i ^ 2 := by
        rw [hsum_sq_eq]
        exact_mod_cast hsum_sq_int
      by_cases hex : ∃ k : Fin 13, 26 ≤ lam k
      · obtain ⟨k, hk⟩ := hex
        let S := Finset.univ.erase k
        have hS_card : S.card = 12 := by simp [S]
        have hS_sum : ∑ j ∈ S, lam j = 169 - lam k := by
          have := Finset.add_sum_erase Finset.univ lam (Finset.mem_univ k)
          change lam k + ∑ j ∈ S, lam j = ∑ j, lam j at this
          linarith
        have hS_pos : 0 < ∑ j ∈ S, lam j := by
          by_cases hk0 : k = 0
          · exact Finset.sum_pos (fun j _ => hlam_pos j) ⟨1, by simp [S, hk0]⟩
          · exact Finset.sum_pos (fun j _ => hlam_pos j) ⟨0, by simp [S, Ne.symm hk0]⟩
        have hk_le : lam k ≤ 169 := by linarith
        have hamgm := Real.geom_mean_le_arith_mean_weighted S (fun _ => (1 : ℝ) / 12) lam
          (fun _ _ => by norm_num) (by simp [hS_card]) (fun j _ => (hlam_pos j).le)
        have hpow_le : ∏ j ∈ S, lam j ≤ ((169 - lam k) / 12) ^ 12 := by
          have hlhs : (∏ j ∈ S, lam j ^ ((1 : ℝ) / 12)) ^ 12 = ∏ j ∈ S, lam j := by
            rw [← Finset.prod_pow]
            apply Finset.prod_congr rfl
            intro j _
            rw [← Real.rpow_natCast, ← Real.rpow_mul (hlam_pos j).le]
            norm_num
          have hrhs : ∑ j ∈ S, ((1 : ℝ) / 12) * lam j = (169 - lam k) / 12 := by
            rw [← Finset.mul_sum, hS_sum]
            ring
          rw [hrhs] at hamgm
          rw [← hlhs]
          exact pow_le_pow_left₀ (Finset.prod_nonneg fun j _ => Real.rpow_nonneg (hlam_pos j).le _) hamgm 12
        have hprod_k : ∏ i, lam i ≤ lam k * ((169 - lam k) / 12) ^ 12 := by
          rw [← Finset.mul_prod_erase Finset.univ lam (Finset.mem_univ k)]
          exact mul_le_mul_of_nonneg_left hpow_le (hlam_pos k).le
        have hmono_k : lam k * ((169 - lam k) / 12) ^ 12 ≤ 26 * (143 / 12) ^ 12 := by
          let t := (lam k - 26) / 143
          have ht0 : 0 ≤ t := by dsimp [t]; linarith
          have ht1 : t ≤ 1 := by dsimp [t]; linarith
          have hsub_le : ((169 - lam k) / 143) ^ 12 ≤ (1 - t) ^ 6 := by
            have heq : (169 - lam k) / 143 = 1 - t := by dsimp [t]; ring
            rw [heq]
            exact pow_le_pow_of_le_one (by linarith) (by linarith) (by decide)
          have hratio : lam k / 26 ≤ 1 + 6 * t := by
            have : lam k / 26 = 1 + (11 / 2) * t := by dsimp [t]; ring
            linarith
          have hb := bernoulli_six t ht0 ht1
          have h1 : (lam k / 26) * ((169 - lam k) / 143) ^ 12 ≤ 1 := by
            calc
              _ ≤ (1 + 6 * t) * (1 - t) ^ 6 :=
                mul_le_mul hratio hsub_le (by positivity) (by linarith)
              _ = (1 - t) ^ 6 * (1 + 6 * t) := mul_comm _ _
              _ ≤ 1 := hb
          have h2 : lam k * ((169 - lam k) / 12) ^ 12 =
              (26 * (143 / 12 : ℝ) ^ 12) * ((lam k / 26) * ((169 - lam k) / 143) ^ 12) := by
            ring
          rw [h2]
          nlinarith [show (0 : ℝ) < 26 * (143 / 12 : ℝ) ^ 12 by positivity]
        rw [hprod_eq] at hprod_k
        have hnum : (26 : ℝ) * (143 / 12) ^ 12 < ((2 : ℝ) ^ 12 * 3644) ^ 2 := by norm_num
        linarith [hprod_k.trans hmono_k]
      · push Not at hex
        have hlog_sum : ∑ i, Real.log (lam i / 12) ≤ 107 / 150 := by
          have hpt (i : Fin 13) : Real.log (lam i / 12) ≤ (lam i - 12) / 12 - (lam i - 12) ^ 2 / 500 :=
            log_quad_bound (lam i) (hlam_pos i) (hex i).le
          have hsum_le : (∑ i : Fin 13, Real.log (lam i / 12)) ≤
              ∑ i : Fin 13, ((lam i - 12) / 12 - (lam i - 12) ^ 2 / 500) :=
            Finset.sum_le_sum fun i _ => hpt i
          have hdiff_sum : ∑ i : Fin 13, (lam i - 12) = 13 := by
            simp [Finset.sum_sub_distrib, hsum_eq]
            norm_num
          have hdiff_sq : 185 ≤ ∑ i : Fin 13, (lam i - 12) ^ 2 := by
            have hid : ∑ i : Fin 13, (lam i - 12) ^ 2 =
                (∑ i : Fin 13, lam i ^ 2) - 24 * (∑ i : Fin 13, lam i) + 13 * 144 := by
              have hexpand : ∀ i : Fin 13, (lam i - 12) ^ 2 = lam i ^ 2 - 24 * lam i + 144 :=
                fun i => by ring
              simp_rw [hexpand, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
              simp
            linarith
          simp_rw [Finset.sum_sub_distrib, ← Finset.sum_div, hdiff_sum] at hsum_le
          linarith
        have hdet_div : GR.det / 12 ^ 13 ≤ Real.exp (107 / 150) := by
          have hprod_div : ∏ i, (lam i / 12) = GR.det / 12 ^ 13 := by
            rw [Finset.prod_div_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
              hGR_herm.det_eq_prod_eigenvalues]
            simp [lam]
          rw [← hprod_div, ← Real.log_le_iff_le_exp (Finset.prod_pos fun i _ => div_pos (hlam_pos i) (by norm_num))]
          rw [Real.log_prod fun i _ => div_ne_zero (hlam_pos i).ne' (by norm_num)]
          exact hlog_sum
        have hexp_ub : Real.exp ((107 : ℝ) / 150) ≤
            (∑ m ∈ Finset.range 6, ((107 : ℝ) / 150) ^ m / (m.factorial : ℝ)) +
              ((107 : ℝ) / 150) ^ 6 * ((6 : ℕ) + 1 : ℝ) / (Nat.factorial 6 * (6 : ℕ)) :=
          Real.exp_bound' (x := (107 : ℝ) / 150) (by norm_num) (by norm_num) (n := 6) (by decide)
        have hnum : (∑ m ∈ Finset.range 6, ((107 : ℝ) / 150) ^ m / (m.factorial : ℝ)) +
            ((107 : ℝ) / 150) ^ 6 * ((6 : ℕ) + 1 : ℝ) / (Nat.factorial 6 * (6 : ℕ)) <
            ((2 : ℝ) ^ 12 * 3644) ^ 2 / 12 ^ 13 := by
          simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty]
          norm_num
        rw [hGR_det] at hdet_div
        linarith
  · let rows12 : List (List ℤ) :=
      [[0, 1, 1, 1, 0, 0, 0, 1, 1, 0, 1, 1],
       [1, 0, 1, 0, 0, 0, 1, 0, 1, 1, 1, 0],
       [1, 1, 0, 0, 0, 0, 1, 1, 0, 1, 0, 1],
       [1, 0, 0, 0, 1, 1, 0, 1, 1, 0, 1, 1],
       [0, 0, 0, 1, 0, 1, 1, 0, 1, 1, 0, 1],
       [0, 0, 0, 1, 1, 0, 1, 1, 0, 1, 1, 0],
       [0, 1, 1, 0, 1, 1, 0, 1, 1, 1, 0, 0],
       [1, 0, 1, 1, 0, 1, 1, 1, 0, 0, 0, 0],
       [1, 1, 0, 1, 1, 0, 1, 0, 1, 0, 0, 0],
       [0, 1, 1, 0, 1, 1, 1, 0, 0, 0, 1, 1],
       [1, 1, 0, 1, 0, 1, 0, 0, 0, 1, 1, 0],
       [1, 0, 1, 1, 1, 0, 0, 0, 0, 1, 0, 1]]
    let r_sign : List ℤ := [1, -1, 1, 1, -1, 1, 1, -1, 1, 1, -1, 1, 1]
    have hok01 : (List.range 12).all (fun i => (List.range 12).all (fun j =>
        let x := (rows12.getD i []).getD j 0
        x == 0 || x == 1)) = true := by decide +kernel
    let entry : ℕ → ℕ → ℤ := fun i j =>
      if i == 0 || j == 0 then 1 else 1 - 2 * (rows12.getD (i - 1) []).getD (j - 1) 0
    have hok_barba : (List.range 13).all (fun i => (List.range 13).all (fun j =>
        let si := r_sign.getD i 0
        let sj := r_sign.getD j 0
        let gij := ((List.range 13).map (fun k => entry i k * entry j k)).sum
        si * gij * sj == if i == j then 13 else 1)) = true := by decide +kernel
    let M : Matrix (Fin 12) (Fin 12) ℤ := Matrix.of fun i j => (rows12.getD i.1 []).getD j.1 0
    have hM : ∀ i j, M i j = 0 ∨ M i j = 1 := matrix01_of_list rows12 hok01
    let U : Matrix (Fin 1) (Fin 12) ℤ := fun _ _ => 1
    let V : Matrix (Fin 12) (Fin 1) ℤ := fun _ _ => 1
    let W : Matrix (Fin 12) (Fin 12) ℤ := fun i j => 1 - 2 * M i j
    let B := Matrix.fromBlocks (1 : Matrix (Fin 1) (Fin 1) ℤ) U V W
    let e : (Fin 1 ⊕ Fin 12) ≃ Fin 13 := finSumFinEquiv.trans (finCongr rfl)
    let H : Matrix (Fin 13) (Fin 13) ℤ := B.reindex e e
    have hH_entry (i j : Fin 13) : H i j = entry i.1 j.1 := by
      have hi := e.apply_symm_apply i
      have hj := e.apply_symm_apply j
      cases hi_s : e.symm i with
      | inl a =>
        have hi0 : i = 0 := by rw [← hi, hi_s]; fin_cases a; rfl
        cases hj_s : e.symm j with
        | inl c =>
          have hj0 : j = 0 := by rw [← hj, hj_s]; fin_cases c; rfl
          change B (e.symm i) (e.symm j) = entry i.1 j.1
          rw [hi_s, hj_s]
          change (1 : Matrix (Fin 1) (Fin 1) ℤ) a c = entry i.1 j.1
          rw [Subsingleton.elim a c, Matrix.one_apply_eq]
          simp [hi0, hj0, entry]
        | inr c =>
          change B (e.symm i) (e.symm j) = entry i.1 j.1
          rw [hi_s, hj_s]
          change U a c = entry i.1 j.1
          simp [U, hi0, entry]
      | inr a =>
        have hi_val : 1 + a.1 = i.1 := by
          have := congrArg Fin.val hi
          rw [hi_s] at this
          simpa [e, finSumFinEquiv, Fin.natAdd] using this
        have hi0' : i.1 ≠ 0 := by omega
        cases hj_s : e.symm j with
        | inl c =>
          have hj0 : j = 0 := by rw [← hj, hj_s]; fin_cases c; rfl
          change B (e.symm i) (e.symm j) = entry i.1 j.1
          rw [hi_s, hj_s]
          change V a c = entry i.1 j.1
          simp [V, hj0, entry]
        | inr c =>
          have hj_val : 1 + c.1 = j.1 := by
            have := congrArg Fin.val hj
            rw [hj_s] at this
            simpa [e, finSumFinEquiv, Fin.natAdd] using this
          have hj0' : j.1 ≠ 0 := by omega
          have ha_eq : a = ⟨i.1 - 1, by omega⟩ := Fin.ext (show a.1 = i.1 - 1 by omega)
          have hc_eq : c = ⟨j.1 - 1, by omega⟩ := Fin.ext (show c.1 = j.1 - 1 by omega)
          change B (e.symm i) (e.symm j) = entry i.1 j.1
          rw [hi_s, hj_s]
          change W a c = entry i.1 j.1
          simp [W, M, entry, hi0', hj0', ha_eq, hc_eq]
    let D : Matrix (Fin 13) (Fin 13) ℤ := Matrix.diagonal fun i => r_sign.getD i.1 0
    have hD_gram : D * (H * Hᵀ) * D = (12 : ℤ) • 1 + Matrix.of (fun _ _ => 1) := by
      ext i j
      have hi := List.all_eq_true.mp hok_barba i.1 (List.mem_range.mpr i.2)
      have hj := List.all_eq_true.mp hi j.1 (List.mem_range.mpr j.2)
      have hdot : (H * Hᵀ) i j = ((List.range 13).map (fun k => entry i.1 k * entry j.1 k)).sum := by
        simp only [Matrix.mul_apply, Matrix.transpose_apply]
        have hsub : (∑ k : Fin 13, H i k * H j k) = ∑ k : Fin 13, entry i.1 k.1 * entry j.1 k.1 := by
          apply Finset.sum_congr rfl
          intro k _
          rw [hH_entry i k, hH_entry j k]
        rw [hsub, sum_fin_eq_list_range 13 (fun k => entry i.1 k * entry j.1 k)]
      have hlhs : (D * (H * Hᵀ) * D) i j = (r_sign.getD i.1 0) * (H * Hᵀ) i j * (r_sign.getD j.1 0) := by
        simp only [D, Matrix.mul_apply, Matrix.diagonal_apply, ite_mul, zero_mul, mul_ite, mul_zero,
          Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, if_true]
      let G13 : Matrix (Fin 13) (Fin 13) ℤ := (12 : ℤ) • 1 + Matrix.of (fun _ _ => 1)
      have hrhs : G13 i j = if i.1 == j.1 then 13 else 1 := by
        change ((12 : ℤ) • (1 : Matrix (Fin 13) (Fin 13) ℤ)) i j + 1 = _
        rw [Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
        by_cases hij : i = j
        · subst j; simp
        · have hne : i.1 ≠ j.1 := Fin.val_ne_of_ne hij
          simp [hij, hne]
      change (D * (H * Hᵀ) * D) i j = G13 i j
      rw [hlhs, hdot, hrhs]
      simpa using hj
    have hD_det : D.det ^ 2 = 1 := by
      dsimp only [D]
      rw [Matrix.det_diagonal, ← Finset.prod_pow]
      exact Finset.prod_eq_one fun i _ => by fin_cases i <;> decide
    have hdet_eq := congrArg Matrix.det hD_gram
    rw [det_mul, det_mul, det_mul, det_transpose, det_barba13] at hdet_eq
    have hH_det : H.det ^ 2 = 25 * 12 ^ 12 := by
      have h1 : D.det ^ 2 * H.det ^ 2 = 25 * 12 ^ 12 := by linear_combination hdet_eq
      rw [hD_det, one_mul] at h1
      exact h1
    have hH_border : H.det ^ 2 = (2 ^ 12 * M.det) ^ 2 := by
      have hw : W - V * U = (-2 : ℤ) • M := by
        ext i j; change 1 - 2 * M i j - (∑ _ : Fin 1, (1 : ℤ) * 1) = (-2 : ℤ) * M i j; simp
      dsimp only [H]
      rw [Matrix.det_reindex_self]
      simp only [B, det_fromBlocks_one₁₁, hw, det_smul, Fintype.card_fin]
      rw [mul_pow, mul_pow, ← pow_mul, ← pow_mul, Nat.mul_comm 12 2, pow_mul, pow_mul]
      norm_num
    have hsq : M.det ^ 2 = (3645 : ℤ) ^ 2 := by
      have hpow : ((2 : ℤ) ^ 12) ^ 2 * M.det ^ 2 = ((2 : ℤ) ^ 12) ^ 2 * 3645 ^ 2 := by
        calc
          _ = (2 ^ 12 * M.det) ^ 2 := by ring
          _ = H.det ^ 2 := hH_border.symm
          _ = 25 * 12 ^ 12 := hH_det
          _ = _ := by norm_num
      exact mul_left_cancel₀ (by norm_num) hpow
    exact isDet01_of_sq (by decide) M hM hsq

/-- The two `m ≡ 2 (mod 4)` Ehlich orders (`n = 9, 13`). -/
def H1 : Prop := ∀ n : ℕ, n = 9 ∨ n = 13 → ∃ g : ℕ, ∃ d : ℤ,
  0 < g ∧ ¬ IsDet01 n g ∧ IsDet01 n d ∧ (g : ℤ) < d

/-- The three odd non-Barba orders (`n = 8, 10, 14`). -/
def H2 : Prop := ∀ n : ℕ, n = 8 ∨ n = 10 ∨ n = 14 → ∃ g : ℕ, ∃ d : ℤ,
  0 < g ∧ ¬ IsDet01 n g ∧ IsDet01 n d ∧ (g : ℤ) < d

theorem main : H1 → H2 → OMA.R_oeis_a013588_R1.H1 := by
  intro hEhlich hOdd n hlo hhi
  interval_cases n
  · exact case_7
  · exact hOdd 8 (Or.inl rfl)
  · exact hEhlich 9 (Or.inl rfl)
  · exact hOdd 10 (Or.inr (Or.inl rfl))
  · exact case_11
  · exact case_12
  · exact hEhlich 13 (Or.inr rfl)
  · exact hOdd 14 (Or.inr (Or.inr rfl))

end OMA.R_oeis_a013588_R1_H1_R1
