import OMAStatements.S_mo_331595
import Mathlib
-- Credit: @pankajarm

open OMA.S_mo_331595

theorem x206_quad_supp {m : ℕ} (A : Matrix (Fin (2 * m)) (Fin (2 * m)) ℝ) (S : Finset (Fin (2 * m)))
    (h : quadForm A S ≠ 0) : S.card = 2 := by
  obtain ⟨i, -, hi⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  obtain ⟨j, -, hj⟩ := Finset.exists_ne_zero_of_sum_ne_zero hi
  by_cases hc : i < j ∧ S = {i, j}
  · rw [hc.2, Finset.card_pair (ne_of_lt hc.1)]
  · exact absurd (if_neg hc) hj

theorem x206_pow_supp {m : ℕ} (A : Matrix (Fin (2 * m)) (Fin (2 * m)) ℝ) :
    ∀ (k : ℕ) (S : Finset (Fin (2 * m))), grassmannPow (quadForm A) k S ≠ 0 → S.card = 2 * k := by
  intro k
  induction k with
  | zero =>
    intro S h
    simp only [grassmannPow, grassmannOne] at h
    by_cases hS : S = ∅
    · simp [hS]
    · exact absurd (if_neg hS) h
  | succ k ih =>
    intro S h
    simp only [grassmannPow, wedge] at h
    obtain ⟨S1, -, h1⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
    obtain ⟨T, -, h2⟩ := Finset.exists_ne_zero_of_sum_ne_zero h1
    by_cases hc : Disjoint S1 T ∧ S1 ∪ T = S
    · rw [if_pos hc] at h2
      have hq : quadForm A S1 ≠ 0 := fun h0 => h2 (by rw [h0]; ring)
      have hp : grassmannPow (quadForm A) k T ≠ 0 := fun h0 => h2 (by rw [h0]; ring)
      rw [← hc.2, Finset.card_union_of_disjoint hc.1, x206_quad_supp A S1 hq, ih T hp]
      ring
    · exact absurd (if_neg hc) h2

theorem x206_part1 (m : ℕ) (A : Matrix (Fin (2 * m)) (Fin (2 * m)) ℝ) :
    grassmannPow (quadForm A) (m + 1) = 0 := by
  funext S
  by_contra h
  have h1 := x206_pow_supp A (m + 1) S h
  have h2 := Finset.card_le_univ S
  rw [Fintype.card_fin] at h2
  omega

theorem x206_part2 (m : ℕ) (A : Matrix (Fin (2 * m)) (Fin (2 * m)) ℝ) :
    berezin (grassmannExp (quadForm A)) =
      (1 / (Nat.factorial m : ℝ)) * berezin (grassmannPow (quadForm A) m) := by
  simp only [berezin, grassmannExp]
  rw [Finset.sum_eq_single m]
  · intro k _ hk
    have : grassmannPow (quadForm A) k Finset.univ = 0 := by
      by_contra h
      have h1 := x206_pow_supp A k _ h
      rw [Finset.card_univ, Fintype.card_fin] at h1
      omega
    rw [this, mul_zero]
  · intro h
    exact absurd (Finset.self_mem_range_succ m) h

theorem x206_part3 (n : ℕ) (i : Fin n) (f : Grassmann n) : berezin (oddDeriv i f) = 0 := by
  simp [berezin, oddDeriv]

theorem x206_wedge_one {n : ℕ} (f : Grassmann n) : wedge f (grassmannOne n) = f := by
  funext U
  simp only [wedge, grassmannOne]
  rw [Finset.sum_eq_single U]
  · rw [Finset.sum_eq_single ∅]
    · simp [signST]
    · intro T _ hT
      simp [hT]
    · simp
  · intro S _ hS
    apply Finset.sum_eq_zero
    intro T _
    by_cases hT : T = ∅
    · subst hT
      simp [hS]
    · simp [hT]
  · simp

theorem x206_sum_quad {m : ℕ} (A : Matrix (Fin (2 * m)) (Fin (2 * m)) ℝ)
    (F : Finset (Fin (2 * m)) → ℝ) :
    ∑ S, F S * quadForm A S = ∑ i, ∑ j, if i < j then F {i, j} * A i j else 0 := by
  simp only [quadForm, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  by_cases hij : i < j
  · simp [hij]
  · simp [hij]

theorem x206_wedge_qq {m : ℕ} (A : Matrix (Fin (2 * m)) (Fin (2 * m)) ℝ) (U : Finset (Fin (2 * m))) :
    wedge (quadForm A) (quadForm A) U = ∑ i, ∑ j, if i < j then (∑ k, ∑ l, if k < l then
      (if Disjoint ({i, j} : Finset (Fin (2 * m))) {k, l} ∧ ({i, j} : Finset (Fin (2 * m))) ∪ {k, l} = U
        then signST ({i, j} : Finset (Fin (2 * m))) {k, l} else 0) * A k l else 0) * A i j else 0 := by
  have h1 : wedge (quadForm A) (quadForm A) U = ∑ S, (∑ T,
      (if Disjoint S T ∧ S ∪ T = U then signST S T else 0) * quadForm A T) * quadForm A S := by
    simp only [wedge, Finset.sum_mul]
    refine Finset.sum_congr rfl fun S _ => Finset.sum_congr rfl fun T _ => ?_
    split_ifs <;> ring
  rw [h1, x206_sum_quad]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [x206_sum_quad]

def x206coef (i j k l : Fin (2 * 2)) : ℤ :=
  if i < j then (if k < l then (if Disjoint ({i, j} : Finset (Fin (2 * 2))) {k, l} ∧
    ({i, j} : Finset (Fin (2 * 2))) ∪ {k, l} = Finset.univ then
      (-1 : ℤ) ^ ((({i, j} : Finset (Fin (2 * 2))) ×ˢ ({k, l} : Finset (Fin (2 * 2)))).filter
        (fun p => p.2 < p.1)).card else 0) else 0) else 0

def x206tbl : Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℤ :=
  ![![![![0, 0, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 0]], ![![0, 0, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 1], ![0, 0, 0, 0]], ![![0, 0, 0, 0], ![0, 0, 0, (-1)], ![0, 0, 0, 0], ![0, 0, 0, 0]], ![![0, 0, 0, 0], ![0, 0, 1, 0], ![0, 0, 0, 0], ![0, 0, 0, 0]]], ![![![0, 0, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 0]], ![![0, 0, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 0]], ![![0, 0, 0, 1], ![0, 0, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 0]], ![![0, 0, (-1), 0], ![0, 0, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 0]]], ![![![0, 0, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 0]], ![![0, 0, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 0]], ![![0, 0, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 0]], ![![0, 1, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 0]]], ![![![0, 0, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 0]], ![![0, 0, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 0]], ![![0, 0, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 0]], ![![0, 0, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 0]]]]

set_option maxHeartbeats 4000000 in
theorem x206coef_eq : ∀ i j k l : Fin (2 * 2), x206coef i j k l = x206tbl i j k l := by
  decide

theorem x206_wedge_qq4 (A : Matrix (Fin (2 * 2)) (Fin (2 * 2)) ℝ) :
    wedge (quadForm A) (quadForm A) Finset.univ =
      ∑ i, ∑ j, ∑ k, ∑ l, ((x206coef i j k l : ℤ) : ℝ) * (A k l * A i j) := by
  rw [x206_wedge_qq]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  by_cases hij : i < j
  · rw [if_pos hij, Finset.sum_mul]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun l _ => ?_
    by_cases hkl : k < l
    · rw [if_pos hkl]
      by_cases hc : Disjoint ({i, j} : Finset (Fin (2 * 2))) {k, l} ∧
          ({i, j} : Finset (Fin (2 * 2))) ∪ {k, l} = Finset.univ
      · rw [if_pos hc]
        simp only [x206coef, if_pos hij, if_pos hkl, if_pos hc, signST]
        push_cast
        ring
      · rw [if_neg hc]
        simp only [x206coef, if_pos hij, if_pos hkl, if_neg hc]
        simp
    · rw [if_neg hkl]
      simp [x206coef, hij, hkl]
  · rw [if_neg hij]
    symm
    apply Finset.sum_eq_zero
    intro k _
    apply Finset.sum_eq_zero
    intro l _
    simp [x206coef, hij]

theorem x206_pf4 (A : Matrix (Fin (2 * 2)) (Fin (2 * 2)) ℝ) :
    berezin (grassmannExp (quadForm A)) = A 0 1 * A 2 3 - A 0 2 * A 1 3 + A 0 3 * A 1 2 := by
  rw [x206_part2]
  simp only [berezin, grassmannPow, x206_wedge_one, x206_wedge_qq4, x206coef_eq]
  simp [Fin.sum_univ_four, x206tbl, Nat.factorial]
  ring

theorem x206_pf2 (A : Matrix (Fin (2 * 1)) (Fin (2 * 1)) ℝ) :
    berezin (grassmannExp (quadForm A)) = A 0 1 := by
  rw [x206_part2]
  simp only [berezin, grassmannPow, x206_wedge_one, quadForm]
  have h : ∀ i j : Fin (2 * 1), (i < j ∧ (Finset.univ : Finset (Fin (2 * 1))) = {i, j}) ↔
      (i = 0 ∧ j = 1) := by decide
  simp only [h]
  simp [Fin.sum_univ_two]

theorem x206_skew {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (hA : A.transpose = -A) (i j : Fin n) :
    A j i = -A i j := by
  have := congrFun (congrFun hA i) j
  simpa using this

theorem x206_diag {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (hA : A.transpose = -A) (i : Fin n) :
    A i i = 0 := by
  have := x206_skew A hA i i
  linarith

theorem x206_det2 (A : Matrix (Fin (2 * 1)) (Fin (2 * 1)) ℝ) (hA : A.transpose = -A) :
    (A 0 1) ^ 2 = A.det := by
  have hd : A.det = A 0 0 * A 1 1 - A 0 1 * A 1 0 := Matrix.det_fin_two A
  rw [hd, x206_diag A hA 0, x206_diag A hA 1, x206_skew A hA 0 1]
  ring

theorem x206_det4 (A : Matrix (Fin (2 * 2)) (Fin (2 * 2)) ℝ) (hA : A.transpose = -A) :
    (A 0 1 * A 2 3 - A 0 2 * A 1 3 + A 0 3 * A 1 2) ^ 2 = A.det := by
  have hd : A.det = Matrix.det (A : Matrix (Fin 4) (Fin 4) ℝ) := rfl
  rw [hd, Matrix.det_succ_row_zero]
  simp only [Fin.sum_univ_succ, Matrix.det_fin_three, Matrix.submatrix_apply]
  simp [Fin.succAbove, Fin.lt_def]
  rw [x206_diag A hA 0, x206_diag A hA 1, x206_diag A hA 2, x206_diag A hA 3,
    x206_skew A hA 0 1, x206_skew A hA 0 2, x206_skew A hA 0 3, x206_skew A hA 1 2,
    x206_skew A hA 1 3, x206_skew A hA 2 3]
  ring

theorem OMA.solution : type_of% @OMA.S_mo_331595.main := by
  refine ⟨x206_part1, x206_part2, x206_part3, fun A hA => ⟨x206_pf2 A, ?_⟩,
    fun A hA => ⟨x206_pf4 A, ?_⟩⟩
  · rw [x206_pf2 A]; exact x206_det2 A hA
  · rw [x206_pf4 A]; exact x206_det4 A hA
