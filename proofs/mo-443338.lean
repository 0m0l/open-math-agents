import OMAStatements.S_mo_443338

namespace OMA.S_mo_443338

open Finset
open scoped BigOperators

abbrev Selection (n k : ℕ) := Fin k ↪o Fin n

private def liftSel {n k : ℕ} (u : Selection n k) : Selection (n+1) k :=
  OrderEmbedding.ofStrictMono (fun i => (u i).castSucc)
    (fun _ _ h => Fin.castSucc_lt_castSucc_iff.mpr (u.strictMono h))

private def appendSel {n k : ℕ} (u : Selection n k) : Selection (n+1) (k+1) :=
  OrderEmbedding.ofStrictMono (Fin.snoc (fun i => (u i).castSucc) (Fin.last n)) (by
    intro i j hij
    induction j using Fin.lastCases with
    | last =>
        induction i using Fin.lastCases with
        | last => exact (lt_irrefl _ hij).elim
        | cast i => simp
    | cast j =>
        induction i using Fin.lastCases with
        | last => exact (not_lt_of_ge (Fin.le_last _) hij).elim
        | cast i =>
            simp only [Fin.snoc_castSucc, Fin.castSucc_lt_castSucc_iff]
            exact u.strictMono (Fin.castSucc_lt_castSucc_iff.mp hij))

@[simp] private lemma liftSel_apply {n k : ℕ} (u : Selection n k) (i) :
    liftSel u i = (u i).castSucc := rfl

@[simp] private lemma appendSel_old {n k : ℕ} (u : Selection n k) (i : Fin k) :
    appendSel u i.castSucc = (u i).castSucc := by
  change Fin.snoc (α := fun _ : Fin (k+1) => Fin (n+1)) (fun j => (u j).castSucc) (Fin.last n) i.castSucc = _
  simp

@[simp] private lemma appendSel_last {n k : ℕ} (u : Selection n k) :
    appendSel u (Fin.last k) = Fin.last n := by
  change Fin.snoc (α := fun _ : Fin (k+1) => Fin (n+1)) (fun j => (u j).castSucc) (Fin.last n) (Fin.last k) = _
  simp

private lemma selection_cases {n k : ℕ} (f : Selection (n+1) (k+1) → ℤ) :
    (∑ u, f u) = (∑ u : Selection n (k+1), f (liftSel u)) +
      ∑ u : Selection n k, f (appendSel u) := by
  classical
  let e : Selection n (k+1) ⊕ Selection n k → Selection (n+1) (k+1) :=
    Sum.elim liftSel appendSel
  have h_inj : Function.Injective e := by
    rintro (u | u) (v | v) h
    · have hh (i : Fin (k+1)) := DFunLike.congr_fun h i
      congr 1
      apply DFunLike.ext _ _
      intro i
      exact Fin.castSucc_inj.mp (hh i)
    · have hh := DFunLike.congr_fun h (Fin.last k)
      change liftSel u (Fin.last k) = appendSel v (Fin.last k) at hh
      simp at hh
    · have hh := DFunLike.congr_fun h (Fin.last k)
      change appendSel u (Fin.last k) = liftSel v (Fin.last k) at hh
      symm at hh
      simp at hh
    · have hh (i : Fin k) := DFunLike.congr_fun h i.castSucc
      congr 1
      apply DFunLike.ext _ _
      intro i
      apply Fin.castSucc_inj.mp
      simpa [e] using hh i
  have h_surj : Function.Surjective e := by
    intro u
    by_cases h : u (Fin.last k) = Fin.last n
    · have hsmall (i : Fin k) : (u i.castSucc).val < n := by
        have hh := u.strictMono (Fin.castSucc_lt_last i)
        rw [h] at hh
        exact hh
      let v : Selection n k := OrderEmbedding.ofStrictMono
        (fun i => ⟨(u i.castSucc).val,hsmall i⟩)
        (fun _ _ hi => u.strictMono (Fin.castSucc_lt_castSucc_iff.mpr hi))
      refine ⟨Sum.inr v, ?_⟩
      apply DFunLike.ext _ _
      intro i
      induction i using Fin.lastCases with
      | last => simpa [e] using h.symm
      | cast j => simp [e, v]; rfl
    · have hsmall (i : Fin (k+1)) : (u i).val < n := by
        have hu := u.monotone (Fin.le_last i)
        have hl := Fin.le_last (u (Fin.last k))
        have : u (Fin.last k) < Fin.last n := lt_of_le_of_ne hl h
        exact hu.trans_lt this
      let v : Selection n (k+1) := OrderEmbedding.ofStrictMono
        (fun i => ⟨(u i).val,hsmall i⟩)
        (fun _ _ hi => u.strictMono hi)
      refine ⟨Sum.inl v, ?_⟩
      ext i
      rfl
  have hh := Fintype.sum_equiv (Equiv.ofBijective e ⟨h_inj,h_surj⟩)
    (fun u => f (e u)) f (fun _ => rfl)
  rw [Fintype.sum_sum_type] at hh
  exact hh.symm

private def snocCol {r s : ℕ} (A : Matrix (Fin r) (Fin s) ℤ) (u : Fin r → ℤ) :
    Matrix (Fin r) (Fin (s+1)) ℤ :=
  fun i => Fin.snoc (A i) (u i)

private def snocRow {r s : ℕ} (A : Matrix (Fin r) (Fin s) ℤ) (v : Fin s → ℤ) :
    Matrix (Fin (r+1)) (Fin s) ℤ :=
  fun i j => Fin.snoc (α := fun _ : Fin (r+1) => ℤ) (fun k => A k j) (v j) i

private def unitLast (r : ℕ) : Fin (r+1) → ℤ := Fin.snoc (fun _ => 0) 1

private def border {r s : ℕ} (A : Matrix (Fin r) (Fin s) ℤ) (u : Fin r → ℤ) :
    Matrix (Fin (r+1)) (Fin (s+1)) ℤ :=
  snocRow (snocCol A u) (unitLast s)

private def trimRow {r s : ℕ} (A : Matrix (Fin (r+1)) (Fin s) ℤ) :
    Matrix (Fin r) (Fin s) ℤ :=
  fun i j => A i.castSucc j

private def trimCol {r s : ℕ} (A : Matrix (Fin r) (Fin (s+1)) ℤ) :
    Matrix (Fin r) (Fin s) ℤ :=
  fun i j => A i j.castSucc

private lemma det_unit_row {k : ℕ} (B : Matrix (Fin (k+1)) (Fin (k+1)) ℤ)
    (h : B (Fin.last k) = unitLast k) : B.det = (trimCol (trimRow B)).det := by
  have hp : (-1 : ℤ) ^ ((Fin.last k : Fin (k+1)).val + (Fin.last k : Fin (k+1)).val) = 1 := by
    change (-1 : ℤ) ^ (k+k) = 1
    rw [← two_mul, pow_mul]
    norm_num
  rw [Matrix.det_succ_row _ (Fin.last k)]
  simp only [h, unitLast, Fin.sum_univ_castSucc, Fin.snoc_castSucc, mul_zero, zero_mul, sum_const_zero,
    Fin.snoc_last, zero_add, hp, one_mul]
  congr 1
  ext i j
  simp [trimCol, trimRow, Fin.succAbove_last]

private lemma det_unit_col {k : ℕ} (B : Matrix (Fin (k+1)) (Fin (k+1)) ℤ)
    (h : ∀ i, B i (Fin.last k) = unitLast k i) : B.det = (trimCol (trimRow B)).det := by
  rw [← Matrix.det_transpose B, det_unit_row _ (funext h), ← Matrix.det_transpose]
  rfl

private lemma empty_minor {r s : ℕ} (A : Matrix (Fin r) (Fin s) ℤ) : minorSum A 0 = 1 := by
  classical
  letI (m : ℕ) : Unique (Selection m 0) :=
    { default := OrderEmbedding.ofStrictMono Fin.elim0 (fun i => i.elim0)
      uniq := fun _ => by ext i; exact i.elim0 }
  simp [minorSum, Matrix.det_fin_zero]

private lemma impossible_rows {r s k : ℕ} (A : Matrix (Fin r) (Fin s) ℤ) (h : r < k) :
    minorSum A k = 0 := by
  classical
  haveI : IsEmpty (Selection r k) := ⟨fun u => by
    have := Fintype.card_le_of_injective u u.injective
    simp at this
    omega⟩
  simp [minorSum]


@[simp] private lemma snocCol_old {r s : ℕ} (A : Matrix (Fin r) (Fin s) ℤ)
    (u : Fin r → ℤ) (i j) : snocCol A u i j.castSucc = A i j := by simp [snocCol]

@[simp] private lemma snocCol_last {r s : ℕ} (A : Matrix (Fin r) (Fin s) ℤ)
    (u : Fin r → ℤ) (i) : snocCol A u i (Fin.last s) = u i := by simp [snocCol]

@[simp] private lemma snocRow_old {r s : ℕ} (A : Matrix (Fin r) (Fin s) ℤ)
    (v : Fin s → ℤ) (i j) : snocRow A v i.castSucc j = A i j := by
  unfold snocRow
  rw [Fin.snoc_castSucc]

@[simp] private lemma snocRow_last {r s : ℕ} (A : Matrix (Fin r) (Fin s) ℤ)
    (v : Fin s → ℤ) (j) : snocRow A v (Fin.last r) j = v j := by
  unfold snocRow
  rw [Fin.snoc_last]

private lemma minorSum_zero_row {r s k : ℕ} (A : Matrix (Fin r) (Fin s) ℤ) :
    minorSum (snocRow A 0) (k+1) = minorSum A (k+1) := by
  classical
  unfold minorSum
  rw [selection_cases]
  have hz (u : Selection r k) (v : Selection s (k+1)) :
      ((snocRow A 0).submatrix (appendSel u) v).det = 0 := by
    apply Matrix.det_eq_zero_of_row_eq_zero (Fin.last k)
    intro j
    simp
  simp_rw [hz, sum_const_zero, add_zero]
  simp [Matrix.submatrix]

private lemma minorSum_border {r s k : ℕ} (A : Matrix (Fin r) (Fin s) ℤ) (u : Fin r → ℤ) :
    minorSum (border A u) (k+1) = minorSum (snocCol A u) (k+1) + minorSum A k := by
  classical
  unfold minorSum
  rw [selection_cases]
  congr 1
  · apply Finset.sum_congr rfl
    intro v _
    apply Finset.sum_congr rfl
    intro w _
    congr 1
    ext i j
    simp [border]
  · apply Finset.sum_congr rfl
    intro v _
    rw [selection_cases]
    have hzero (w : Selection s (k+1)) :
        ((border A u).submatrix (appendSel v) (liftSel w)).det = 0 := by
      apply Matrix.det_eq_zero_of_row_eq_zero (Fin.last k)
      intro j
      simp [border, unitLast]
    have hfull (w : Selection s k) :
        ((border A u).submatrix (appendSel v) (appendSel w)).det =
          (A.submatrix v w).det := by
      rw [det_unit_row]
      · congr 1
        ext i j
        simp [border, trimCol, trimRow]
      · funext j
        induction j using Fin.lastCases <;> simp [border, unitLast]
    simp_rw [hzero, hfull, sum_const_zero, zero_add]

private lemma minorSum_unit_col {r s k : ℕ} (A : Matrix (Fin (r+1)) (Fin s) ℤ) :
    minorSum (snocCol A (unitLast r)) (k+1) =
      minorSum A (k+1) + minorSum (trimRow A) k := by
  classical
  unfold minorSum
  rw [sum_comm, selection_cases, sum_comm (s := (univ : Finset (Selection (r+1) (k+1)))),
    sum_comm (s := (univ : Finset (Selection r k)))]
  congr 1
  · apply Finset.sum_congr rfl
    intro v _
    apply Finset.sum_congr rfl
    intro w _
    congr 1
    ext i j
    simp
  · apply Finset.sum_congr rfl
    intro v _
    rw [selection_cases]
    have hz (w : Selection r (k+1)) :
        ((snocCol A (unitLast r)).submatrix (liftSel w) (appendSel v)).det = 0 := by
      apply Matrix.det_eq_zero_of_column_eq_zero (Fin.last k)
      intro i
      simp [unitLast]
    have hfull (w : Selection r k) :
        ((snocCol A (unitLast r)).submatrix (appendSel w) (appendSel v)).det =
          ((trimRow A).submatrix w v).det := by
      rw [det_unit_col]
      · congr 1
        ext i j
        simp [trimRow, trimCol]
      · intro i
        induction i using Fin.lastCases <;> simp [unitLast]
    simp_rw [hz, hfull, sum_const_zero, zero_add]

private lemma duplicate_selected {r s k : ℕ} (A : Matrix (Fin r) (Fin (s+1)) ℤ)
    (u : Selection r (k+1)) :
    (∑ v : Selection (s+1) k,
      ((snocCol A (fun i => A i (Fin.last s))).submatrix u (appendSel v)).det) =
    ∑ v : Selection s k, (A.submatrix u (appendSel v)).det := by
  classical
  have hsame (v : Selection s k) :
      ((snocCol A (fun i => A i (Fin.last s))).submatrix u (appendSel (liftSel v))).det =
        (A.submatrix u (appendSel v)).det := by
    congr 1
    ext i j
    induction j using Fin.lastCases <;> simp
  cases k with
  | zero =>
      letI (m : ℕ) : Unique (Selection m 0) :=
        { default := OrderEmbedding.ofStrictMono Fin.elim0 (fun i => i.elim0)
          uniq := fun _ => by ext i; exact i.elim0 }
      simp only [Fintype.sum_unique]
      congr 1
      ext i j
      have hj : j = Fin.last 0 := by apply Fin.ext; omega
      rw [hj]
      simp only [Matrix.submatrix_apply, appendSel_last, snocCol_last]
  | succ k =>
      rw [selection_cases]
      have hz (v : Selection s k) :
          ((snocCol A (fun i => A i (Fin.last s))).submatrix u (appendSel (appendSel v))).det = 0 := by
        apply Matrix.det_zero_of_column_eq (i := Fin.last (k+1)) (j := (Fin.last k).castSucc)
        · exact (Fin.castSucc_ne_last _).symm
        · intro i
          simp
      simp_rw [hz, sum_const_zero, add_zero, hsame]

private lemma minorSum_duplicate {r s k : ℕ} (A : Matrix (Fin r) (Fin (s+1)) ℤ) :
    minorSum (snocCol A (fun i => A i (Fin.last s))) (k+1) + minorSum (trimCol A) (k+1) =
      2 * minorSum A (k+1) := by
  classical
  unfold minorSum
  have h1 (u : Selection r (k+1)) :
      (∑ v : Selection (s+2) (k+1),
        ((snocCol A (fun i => A i (Fin.last s))).submatrix u v).det) =
      (∑ v : Selection (s+1) (k+1), (A.submatrix u v).det) +
        ∑ v : Selection s k, (A.submatrix u (appendSel v)).det := by
    rw [selection_cases, duplicate_selected]
    congr 1
    apply Finset.sum_congr rfl
    intro v _
    congr 1
    ext i j
    simp
  have h2 (u : Selection r (k+1)) :
      (∑ v : Selection (s+1) (k+1), (A.submatrix u v).det) =
        (∑ v : Selection s (k+1), ((trimCol A).submatrix u v).det) +
          ∑ v : Selection s k, (A.submatrix u (appendSel v)).det := by
    rw [selection_cases]
    rfl
  simp only [h1, Finset.sum_add_distrib, two_mul]
  have hh := Finset.sum_congr (s₁ := (univ : Finset (Selection r (k+1)))) rfl (fun u _ => h2 u)
  rw [Finset.sum_add_distrib] at hh
  linarith

private noncomputable def totalMinor {r s : ℕ} (A : Matrix (Fin r) (Fin s) ℤ) : ℤ :=
  ∑ k ∈ range (r+1), minorSum A k

private lemma total_succ {r s : ℕ} (A : Matrix (Fin r) (Fin s) ℤ) :
    totalMinor A = 1 + ∑ k ∈ range r, minorSum A (k+1) := by
  unfold totalMinor
  rw [sum_range_succ', empty_minor, add_comm]

private lemma total_border {r s : ℕ} (A : Matrix (Fin r) (Fin s) ℤ) (u : Fin r → ℤ) :
    totalMinor (border A u) = totalMinor (snocCol A u) + totalMinor A := by
  rw [total_succ (border A u)]
  simp_rw [minorSum_border, Finset.sum_add_distrib]
  rw [sum_range_succ (fun k => minorSum (snocCol A u) (k+1)),
    impossible_rows _ (Nat.lt_succ_self r), add_zero, total_succ (snocCol A u)]
  change 1 + (_ + totalMinor A) = (1 + _) + totalMinor A
  ring

private lemma total_zero_row {r s : ℕ} (A : Matrix (Fin r) (Fin s) ℤ) :
    totalMinor (snocRow A 0) = totalMinor A := by
  rw [total_succ, total_succ]
  simp_rw [minorSum_zero_row]
  rw [sum_range_succ, impossible_rows _ (Nat.lt_succ_self r), add_zero]

private lemma total_unit_col {r s : ℕ} (A : Matrix (Fin (r+1)) (Fin s) ℤ) :
    totalMinor (snocCol A (unitLast r)) = totalMinor A + totalMinor (trimRow A) := by
  rw [total_succ (snocCol A (unitLast r))]
  simp_rw [minorSum_unit_col, Finset.sum_add_distrib]
  rw [total_succ A]
  change 1 + (_ + totalMinor (trimRow A)) = (1 + _) + totalMinor (trimRow A)
  ring

private lemma total_duplicate {r s : ℕ} (A : Matrix (Fin r) (Fin (s+1)) ℤ) :
    totalMinor (snocCol A (fun i => A i (Fin.last s))) + totalMinor (trimCol A) =
      2 * totalMinor A := by
  simp_rw [total_succ]
  have hh := Finset.sum_congr (s₁ := range r) rfl (fun k _ => minorSum_duplicate (k := k) A)
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum] at hh
  linarith


private lemma total_empty {s : ℕ} (A : Matrix (Fin 0) (Fin s) ℤ) :
    totalMinor A = 1 := by simp [total_succ]

private lemma border_recurrence {n : ℕ} (A : Matrix (Fin n) (Fin n) ℤ) (u : Fin n → ℤ)
    (v : Fin (n+1) → ℤ)
    (hv : v = unitLast n ∨ v = (fun i => border A u i (Fin.last n))) :
    totalMinor (border (border A u) v) + totalMinor A = 3 * totalMinor (border A u) := by
  have hr : trimRow (border A u) = snocCol A u := by
    ext i j
    simp [trimRow, border]
  have hc : trimCol (border A u) = snocRow A 0 := by
    ext i j
    induction i using Fin.lastCases <;> simp [trimCol, border, unitLast]
  have hprev := total_border A u
  rw [total_border]
  rcases hv with h | h
  · rw [h, total_unit_col, hr]
    linarith
  · rw [h]
    have hh := total_duplicate (border A u)
    rw [hc, total_zero_row] at hh
    linarith

private def leading {N n : ℕ} (A : Matrix (Fin N) (Fin N) ℤ) (h : n ≤ N) :
    Matrix (Fin n) (Fin n) ℤ :=
  A.submatrix (Fin.castLE h) (Fin.castLE h)

private def newColumn {N n : ℕ} (A : Matrix (Fin N) (Fin N) ℤ) (h : n+1 ≤ N) :
    Fin n → ℤ :=
  fun i => A (Fin.castLE h i.castSucc) (Fin.castLE h (Fin.last n))

private lemma leading_border {N n : ℕ} (A : Matrix (Fin N) (Fin N) ℤ) (h : n+1 ≤ N)
    (hdiag : ∀ i, A i i = 1) (hupper : ∀ i j, j < i → A i j = 0) :
    leading A h = border (leading A (by omega : n ≤ N)) (newColumn A h) := by
  ext i j
  induction i using Fin.lastCases <;> induction j using Fin.lastCases
  · simp [leading, border, unitLast, hdiag]
  · simp only [leading, Matrix.submatrix_apply, border, unitLast, snocRow_last, Fin.snoc_castSucc]
    apply hupper
    exact (Fin.castLE_lt_castLE_iff h).mpr (Fin.castSucc_lt_last _)
  · simp [leading, border, newColumn]
  · simp [leading, border]

private lemma end_mono {m : ℕ} {c : Fin (m+1) → ℕ} (h : IsDyck c) :
    Monotone (fun i : Fin (m+1) => i.val + c i) := by
  apply Fin.monotone_iff_le_succ.mpr
  intro i
  have hi := h.2.2 i
  simp only [Fin.val_castSucc, Fin.val_succ]
  omega

private lemma end_stays {m : ℕ} {c : Fin (m+1) → ℕ} (hb : IsBouncing c)
    {i j : Fin (m+1)} (hij : i ≤ j) (hj : j.val+2 ≤ i.val+c i) :
    j.val + c j = i.val + c i := by
  have hgeneral (t : ℕ) (ht : i.val ≤ t) :
      ∀ (htj : t ≤ j.val), t + c ⟨t, by omega⟩ = i.val + c i := by
    induction t, ht using Nat.le_induction with
    | base =>
        intro _
        rfl
    | succ t ht ih =>
        intro htj
        have hit := ih (by omega)
        let x : Fin m := ⟨t, by omega⟩
        have hc : c x.succ = c x.castSucc - 1 := by
          apply hb x
          change 2 < c ⟨t, by omega⟩
          omega
        change t+1 + c x.succ = i.val + c i
        rw [hc]
        change t+1 + (c ⟨t, by omega⟩ - 1) = i.val + c i
        omega
  exact hgeneral j.val hij le_rfl

private lemma cartan_borders {m n : ℕ} (c : Fin (m+1) → ℕ) (hd : IsDyck c)
    (hb : IsBouncing c) (h : n+2 ≤ m+1) :
    newColumn (cartan c) h = unitLast n ∨
      newColumn (cartan c) h =
        (fun i => leading (cartan c) (by omega : n+1 ≤ m+1) i (Fin.last n)) := by
  have hlast : newColumn (cartan c) h (Fin.last n) = 1 := by
    change (if n ≤ n+1 ∧ n+1 < n + c ⟨n, by omega⟩ then (1 : ℤ) else 0) = 1
    have hne : (⟨n, by omega⟩ : Fin (m+1)) ≠ Fin.last m := by
      intro he
      have := congrArg Fin.val he
      simp at this
      omega
    have ha := hd.1 ⟨n, by omega⟩ hne
    split_ifs <;> first | rfl | (exfalso; next hf => apply hf; constructor <;> omega)
  cases n with
  | zero =>
      left
      funext i
      have hi : i = Fin.last 0 := by apply Fin.ext; omega
      rw [hi, hlast, unitLast, Fin.snoc_last]
  | succ n =>
      let j : Fin (m+1) := ⟨n, by omega⟩
      have hj : j ≠ Fin.last m := by
        intro he
        have hh := congrArg Fin.val he
        change n = m at hh
        omega
      have hmin := hd.1 j hj
      by_cases hh : c j = 2
      · left
        funext i
        induction i using Fin.lastCases with
        | last => simpa [unitLast] using hlast
        | cast i =>
            let ip : Fin (m+1) := ⟨i.val, by omega⟩
            have hle : ip ≤ j := by
              change i.val ≤ n
              omega
            have he := end_mono hd hle
            change i.val+c ip ≤ n+c j at he
            have hfalse : ¬ n+2 < i.val+c ip := by omega
            rw [unitLast, Fin.snoc_castSucc]
            change (if i.val ≤ n+2 ∧ n+2 < i.val+c ip then (1 : ℤ) else 0) = 0
            simp [hfalse]
      · right
        funext i
        induction i using Fin.lastCases with
        | last =>
            rw [hlast]
            have hne : (⟨n+1, by omega⟩ : Fin (m+1)) ≠ Fin.last m := by
              intro he
              have he' := congrArg Fin.val he
              change n+1 = m at he'
              omega
            have hc := hd.1 ⟨n+1, by omega⟩ hne
            have hlt : n+1 < (n+1)+c ⟨n+1, by omega⟩ := by omega
            change (1 : ℤ) = if n+1 ≤ n+1 ∧ n+1 < (n+1)+c ⟨n+1, by omega⟩ then 1 else 0
            rw [if_pos ⟨le_rfl, hlt⟩]
        | cast i =>
            let ip : Fin (m+1) := ⟨i.val, by omega⟩
            have hle : ip ≤ j := by
              change i.val ≤ n
              omega
            have hneq : i.val + c ip ≠ n+2 := by
              intro he
              have hs := end_stays hb hle (show j.val+2 ≤ i.val+c ip by
                dsimp [j]; omega)
              change n + c j = i.val+c ip at hs
              omega
            have hiff : (n+2 < i.val+c ip) ↔ (n+1 < i.val+c ip) := by omega
            simp only [newColumn, leading, Matrix.submatrix_apply, cartan,
              Fin.le_iff_val_le_val, Fin.val_castLE, Fin.val_castSucc, Fin.val_last]
            change (if i.val ≤ n+2 ∧ n+2 < i.val+c ip then (1 : ℤ) else 0) =
              (if i.val ≤ n+1 ∧ n+1 < i.val+c ip then (1 : ℤ) else 0)
            simp [show i.val ≤ n+1 by omega, show i.val ≤ n+2 by omega, hiff]

private lemma fib_odd_step (n : ℕ) :
    (Nat.fib (2*(n+2)+1) : ℤ) + (Nat.fib (2*n+1) : ℤ) =
       3 * (Nat.fib (2*(n+1)+1) : ℤ) := by
  let a := 2*n+1
  have h₀ := Nat.fib_add_two (n := a)
  have h₁ := Nat.fib_add_two (n := a+1)
  have h₂ := Nat.fib_add_two (n := a+2)
  rw [show 2*(n+2)+1 = a+4 by dsimp [a]; omega, show 2*(n+1)+1 = a+2 by dsimp [a]; omega]
  change (Nat.fib (a+4) : ℤ) + (Nat.fib a : ℤ) = 3*(Nat.fib (a+2) : ℤ)
  change Nat.fib (a+3) = Nat.fib (a+1) + Nat.fib (a+2) at h₁
  change Nat.fib (a+4) = Nat.fib (a+2) + Nat.fib (a+3) at h₂
  omega

private lemma cartan_total {m : ℕ} (c : Fin (m+1) → ℕ) (hd : IsDyck c) (hb : IsBouncing c) :
    totalMinor (cartan c) = (Nat.fib (2*(m+1)+1) : ℤ) := by
  have hdiag (i : Fin (m+1)) : cartan c i i = 1 := by
    have hpos : 0 < c i := by
      by_cases hi : i = Fin.last m
      · simp [hi, hd.2.1]
      · have := hd.1 i hi
        omega
    simp [cartan, hpos]
  have hupper (i j : Fin (m+1)) (hij : j < i) : cartan c i j = 0 := by
    simp [cartan, not_le.mpr hij]
  have hpre (n : ℕ) (hn : n ≤ m+1) :
      totalMinor (leading (cartan c) hn) = (Nat.fib (2*n+1) : ℤ) := by
    induction n using Nat.twoStepInduction with
    | zero => simp [total_empty]
    | one =>
        rw [leading_border _ hn hdiag hupper, total_border, total_empty, total_empty]
        norm_num [Nat.fib]
    | more n ih₀ ih₁ =>
        let A := leading (cartan c) (by omega : n ≤ m+1)
        let B := leading (cartan c) (by omega : n+1 ≤ m+1)
        let u := newColumn (cartan c) (by omega : n+1 ≤ m+1)
        let v := newColumn (cartan c) hn
        have hB : B = border A u := leading_border _ _ hdiag hupper
        have hv : v = unitLast n ∨ v = (fun i => B i (Fin.last n)) :=
          cartan_borders c hd hb hn
        rw [leading_border _ hn hdiag hupper]
        change totalMinor (border B v) = _
        have hstep : totalMinor (border B v) + totalMinor A = 3 * totalMinor B := by
          rw [hB] at hv ⊢
          exact border_recurrence A u v hv
        have he₀ : totalMinor A = (Nat.fib (2*n+1) : ℤ) := ih₀ (by omega)
        have he₁ : totalMinor B = (Nat.fib (2*(n+1)+1) : ℤ) := ih₁ (by omega)
        rw [he₀, he₁] at hstep
        linarith [fib_odd_step n]
  have hrefl : leading (cartan c) (le_rfl : m+1 ≤ m+1) = cartan c := by
    ext i j
    rfl
  simpa only [hrefl] using hpre (m+1) le_rfl

lemma bouncing_result (m : ℕ) (c : Fin (m+1) → ℕ) (hd : IsDyck c) (hb : IsBouncing c) :
    (∑ k ∈ Finset.Icc 1 (m + 1), minorSum (cartan c) k) =
        (Nat.fib (2 * (m + 1) + 1) : ℤ) - 1 := by
  have hh := cartan_total c hd hb
  unfold totalMinor at hh
  have he : range (m+2) = insert 0 (Icc 1 (m+1)) := by
    ext k
    simp only [mem_range, mem_insert, mem_Icc]
    omega
  rw [he, sum_insert (by simp), empty_minor] at hh
  linarith

end OMA.S_mo_443338

theorem OMA.solution : type_of% @OMA.S_mo_443338.main := OMA.S_mo_443338.bouncing_result
