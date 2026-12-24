import OMAStatements.S_mo_361507

namespace OMA.S_mo_361507_Proof

open OMA.S_mo_361507

private lemma isGeneralizedCartanMatrix_cartanF (n : ℕ) :
    IsGeneralizedCartanMatrix (cartanF n) := by
  refine ⟨?_, ?_, ?_⟩
  · intro i
    simp [cartanF]
  · intro i j hij
    have hne : i.val ≠ j.val := fun h => hij (Fin.ext h)
    simp only [cartanF, hne, ↓reduceIte]
    split_ifs <;> omega
  · intro i j
    simp only [cartanF]
    split_ifs <;> simp <;> omega

private lemma isGeneralizedCartanMatrix_cartanG (n : ℕ) :
    IsGeneralizedCartanMatrix (cartanG n) := by
  refine ⟨?_, ?_, ?_⟩
  · intro i
    simp [cartanG]
  · intro i j hij
    have hne : i.val ≠ j.val := fun h => hij (Fin.ext h)
    simp only [cartanG, hne, ↓reduceIte]
    split_ifs <;> omega
  · intro i j
    simp only [cartanG]
    split_ifs <;> simp <;> omega

private lemma isSymmetrizer_cartanF (n : ℕ) :
    IsSymmetrizer (cartanF n) (symF n) := by
  refine ⟨?_, ?_⟩
  · intro i
    simp only [symF]
    split_ifs <;> omega
  · intro i j
    simp only [symF, cartanF]
    split_ifs <;> omega

private lemma isSymmetrizer_cartanG (n : ℕ) :
    IsSymmetrizer (cartanG n) (symG n) := by
  refine ⟨?_, ?_⟩
  · intro i
    simp only [symG]
    split_ifs <;> omega
  · intro i j
    simp only [symG, cartanG]
    split_ifs <;> omega

private lemma isIndecomposable_chain {n : ℕ} (A : Matrix (Fin n) (Fin n) ℤ)
    (hup : ∀ i j : Fin n, i.val + 1 = j.val → A i j ≠ 0)
    (hdn : ∀ i j : Fin n, j.val + 1 = i.val → A i j ≠ 0) :
    IsIndecomposable A := by
  intro S ⟨i0, hi0⟩ ⟨j0, hj0⟩
  have hstep_up : ∀ k (i j : Fin n), i.val + k = j.val → S i → ¬ S j →
      ∃ a b, S a ∧ ¬ S b ∧ A a b ≠ 0 := by
    intro k
    induction k with
    | zero =>
      intro i j hij hSi hSj
      exact absurd (Fin.ext (by omega) ▸ hSi) hSj
    | succ k ih =>
      intro i j hij hSi hSj
      let m : Fin n := ⟨i.val + 1, by omega⟩
      by_cases hSm : S m
      · exact ih m j (by simp [m]; omega) hSm hSj
      · exact ⟨i, m, hSi, hSm, hup i m rfl⟩
  have hstep_dn : ∀ k (i j : Fin n), j.val + k = i.val → S i → ¬ S j →
      ∃ a b, S a ∧ ¬ S b ∧ A a b ≠ 0 := by
    intro k
    induction k with
    | zero =>
      intro i j hij hSi hSj
      exact absurd (Fin.ext (by omega) ▸ hSi) hSj
    | succ k ih =>
      intro i j hij hSi hSj
      let m : Fin n := ⟨i.val - 1, by omega⟩
      have hm : m.val + 1 = i.val := by simp [m]; omega
      by_cases hSm : S m
      · exact ih m j (by omega) hSm hSj
      · exact ⟨i, m, hSi, hSm, hdn i m hm⟩
  by_cases hle : i0.val ≤ j0.val
  · exact hstep_up (j0.val - i0.val) i0 j0 (by omega) hi0 hj0
  · exact hstep_dn (i0.val - j0.val) i0 j0 (by omega) hi0 hj0

private lemma isIndecomposable_cartanF (n : ℕ) : IsIndecomposable (cartanF n) := by
  apply isIndecomposable_chain
  · intro i j hij
    simp only [cartanF]
    split_ifs <;> omega
  · intro i j hij
    simp only [cartanF]
    split_ifs <;> omega

private lemma isIndecomposable_cartanG (n : ℕ) : IsIndecomposable (cartanG n) := by
  apply isIndecomposable_chain
  · intro i j hij
    simp only [cartanG]
    split_ifs <;> omega
  · intro i j hij
    simp only [cartanG]
    split_ifs <;> omega

private lemma det_tridiag_extend {n : ℕ} (A : Matrix (Fin (n + 2)) (Fin (n + 2)) ℤ)
    (h00 : A 0 0 = 2)
    (h01 : A 0 (Fin.succ 0) = -1)
    (h10 : A (Fin.succ 0) 0 = -1)
    (h0j : ∀ j : Fin n, A 0 j.succ.succ = 0)
    (hi0 : ∀ i : Fin n, A i.succ.succ 0 = 0) :
    A.det = 2 * (A.submatrix Fin.succ Fin.succ).det -
      (A.submatrix (Fin.succ ∘ Fin.succ) (Fin.succ ∘ Fin.succ)).det := by
  rw [Matrix.det_succ_row_zero, Fin.sum_univ_succ, Fin.sum_univ_succ]
  have htail : ∑ x : Fin n,
      (-1 : ℤ) ^ (x.succ.succ : ℕ) * A 0 x.succ.succ *
        (A.submatrix Fin.succ x.succ.succ.succAbove).det = 0 := by
    apply Finset.sum_eq_zero
    intro x _
    simp [h0j x]
  rw [htail, add_zero]
  have hsub0 : (0 : Fin (n + 2)).succAbove = Fin.succ := by
    ext k; simp [Fin.succAbove]
  have hM1 : (A.submatrix Fin.succ (Fin.succ 0).succAbove).det =
      - (A.submatrix (Fin.succ ∘ Fin.succ) (Fin.succ ∘ Fin.succ)).det := by
    let M1 : Matrix (Fin (n + 1)) (Fin (n + 1)) ℤ :=
      A.submatrix Fin.succ (Fin.succ 0).succAbove
    change M1.det = _
    rw [← Matrix.det_transpose, Matrix.det_succ_row_zero, Fin.sum_univ_succ]
    have htail1 : ∑ x : Fin n,
        (-1 : ℤ) ^ (x.succ : ℕ) * M1.transpose 0 x.succ *
          (M1.transpose.submatrix Fin.succ x.succ.succAbove).det = 0 := by
      apply Finset.sum_eq_zero
      intro x _
      have hval : M1.transpose 0 x.succ = A x.succ.succ 0 := by
        simp [M1, Matrix.transpose_apply, Fin.succAbove]
      rw [hval, hi0 x]
      ring
    rw [htail1, add_zero]
    have h00' : M1.transpose 0 0 = -1 := by
      simpa [M1, Matrix.transpose_apply, Fin.succAbove] using h10
    have hsub1 : (M1.transpose.submatrix Fin.succ (0 : Fin (n + 1)).succAbove) =
        (A.submatrix (Fin.succ ∘ Fin.succ) (Fin.succ ∘ Fin.succ)).transpose := by
      ext r c
      simp [M1, Matrix.transpose_apply, Fin.succAbove]
    rw [h00', hsub1, Matrix.det_transpose]
    simp
  rw [hsub0, h00, h01, hM1]
  simp only [Fin.val_zero, pow_zero, one_mul, Fin.val_succ]
  ring

private lemma cartanF_submatrix_succ (n : ℕ) :
    (cartanF (n + 1)).submatrix Fin.succ Fin.succ = cartanF n := by
  ext i j
  simp only [Matrix.submatrix_apply, cartanF, Fin.val_succ]
  split_ifs <;> omega

private lemma cartanG_submatrix_succ (n : ℕ) :
    (cartanG (n + 1)).submatrix Fin.succ Fin.succ = cartanG n := by
  ext i j
  simp only [Matrix.submatrix_apply, cartanG, Fin.val_succ]
  split_ifs <;> omega

private lemma det_cartanF_three : (cartanF 3).det = 2 := by
  rw [Matrix.det_fin_three]
  decide

private lemma det_cartanF_four : (cartanF 4).det = 1 := by
  rw [Matrix.det_succ_row_zero, Fin.sum_univ_four]
  simp only [Matrix.det_fin_three]
  decide

private lemma det_cartanF (n : ℕ) (hn : 4 ≤ n) : (cartanF n).det = 5 - (n : ℤ) := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases h4 : n = 4
    · subst h4; exact det_cartanF_four
    · obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
      have hrec := det_tridiag_extend (cartanF (m + 2))
        (by simp [cartanF])
        (by simp [cartanF])
        (by simp [cartanF]; omega)
        (fun j => by simp [cartanF])
        (fun i => by simp [cartanF])
      have hs1 : (cartanF (m + 2)).submatrix Fin.succ Fin.succ = cartanF (m + 1) :=
        cartanF_submatrix_succ (m + 1)
      have hs2 : (cartanF (m + 2)).submatrix (Fin.succ ∘ Fin.succ) (Fin.succ ∘ Fin.succ) =
          cartanF m := by
        ext i j
        simp only [Matrix.submatrix_apply, Function.comp_apply, cartanF, Fin.val_succ]
        split_ifs <;> omega
      rw [hrec, hs1, hs2]
      by_cases hm : m = 3
      · subst hm
        rw [det_cartanF_four, det_cartanF_three]
        norm_num
      · have hm4 : 4 ≤ m := by omega
        have h1 := ih (m + 1) (by omega) (by omega)
        have h2 := ih m (by omega) hm4
        rw [h1, h2]
        push_cast
        ring

private lemma det_cartanG_two : (cartanG 2).det = 1 := by
  rw [Matrix.det_fin_two]
  decide

private lemma det_cartanG_three : (cartanG 3).det = 0 := by
  rw [Matrix.det_fin_three]
  decide

private lemma det_cartanG (n : ℕ) (hn : 2 ≤ n) : (cartanG n).det = 3 - (n : ℤ) := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases h2 : n = 2
    · subst h2; exact det_cartanG_two
    · by_cases h3 : n = 3
      · subst h3; exact det_cartanG_three
      · obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
        have hrec := det_tridiag_extend (cartanG (m + 2))
          (by simp [cartanG])
          (by simp [cartanG])
          (by simp [cartanG]; omega)
          (fun j => by simp [cartanG])
          (fun i => by simp [cartanG])
        have hs1 : (cartanG (m + 2)).submatrix Fin.succ Fin.succ = cartanG (m + 1) :=
          cartanG_submatrix_succ (m + 1)
        have hs2 : (cartanG (m + 2)).submatrix (Fin.succ ∘ Fin.succ) (Fin.succ ∘ Fin.succ) =
            cartanG m := by
          ext i j
          simp only [Matrix.submatrix_apply, Function.comp_apply, cartanG, Fin.val_succ]
          split_ifs <;> omega
        rw [hrec, hs1, hs2]
        have h1 := ih (m + 1) (by omega) (by omega)
        have h2' := ih m (by omega) (by omega)
        rw [h1, h2']
        push_cast
        ring

private lemma cartanForm_zero {n : ℕ} (d : Fin n → ℤ) (A : Matrix (Fin n) (Fin n) ℤ) :
    cartanForm d A 0 = 0 := by
  simp [cartanForm]

private lemma finite_not_affine {n : ℕ} (hn : 0 < n)
    {A : Matrix (Fin n) (Fin n) ℤ} {d : Fin n → ℤ}
    (hf : IsFiniteType A d) (ha : IsAffineType A d) : False := by
  rcases ha with ⟨_, _, u, hu_pos, hu_null⟩
  have hq : cartanForm d A u = 0 := by
    unfold cartanForm
    apply Finset.sum_eq_zero
    intro i _
    have hsum : ∑ j, d i * A i j * u i * u j = d i * u i * ∑ j, A i j * u j := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => by ring
    rw [hsum, hu_null i, mul_zero]
  have hpos : 0 < cartanForm d A u :=
    hf.2 u ⟨⟨0, hn⟩, ne_of_gt (hu_pos ⟨0, hn⟩)⟩
  omega

private lemma finite_not_indefinite {n : ℕ} {A : Matrix (Fin n) (Fin n) ℤ} {d : Fin n → ℤ}
    (hf : IsFiniteType A d) (hi : IsIndefiniteType A d) : False := by
  rcases hi with ⟨_, x, hx⟩
  by_cases hz : ∀ i, x i = 0
  · have hx0 : x = 0 := funext hz
    rw [hx0, cartanForm_zero] at hx
    omega
  · push Not at hz
    have hpos := hf.2 x hz
    omega

private lemma affine_not_indefinite {n : ℕ} {A : Matrix (Fin n) (Fin n) ℤ} {d : Fin n → ℤ}
    (ha : IsAffineType A d) (hi : IsIndefiniteType A d) : False := by
  rcases hi with ⟨_, x, hx⟩
  have hge := ha.2.1 x
  omega

private lemma isFiniteType_cartanF_four : IsFiniteType (cartanF 4) (symF 4) := by
  refine ⟨isSymmetrizer_cartanF 4, ?_⟩
  intro x ⟨i, hi⟩
  have hval : cartanForm (symF 4) (cartanF 4) x =
      4 * x 0 ^ 2 - 4 * x 0 * x 1 + 4 * x 1 ^ 2 - 4 * x 1 * x 2 +
      2 * x 2 ^ 2 - 2 * x 2 * x 3 + 2 * x 3 ^ 2 := by
    simp only [cartanForm, Fin.sum_univ_four, symF, cartanF]
    norm_num
    ring
  have h6 : 6 * cartanForm (symF 4) (cartanF 4) x =
      6 * (2 * x 0 - x 1) ^ 2 + 2 * (3 * x 1 - 2 * x 2) ^ 2 +
      (2 * x 2 - 3 * x 3) ^ 2 + 3 * x 3 ^ 2 := by
    rw [hval]; ring
  have hsq0 : 0 ≤ (2 * x 0 - x 1) ^ 2 := sq_nonneg _
  have hsq1 : 0 ≤ (3 * x 1 - 2 * x 2) ^ 2 := sq_nonneg _
  have hsq2 : 0 ≤ (2 * x 2 - 3 * x 3) ^ 2 := sq_nonneg _
  have hsq3 : 0 ≤ x 3 ^ 2 := sq_nonneg _
  by_contra hle
  have h0 : 6 * cartanForm (symF 4) (cartanF 4) x ≤ 0 := by omega
  have hx3 : x 3 = 0 := sq_eq_zero_iff.mp (by omega)
  have h23 : 2 * x 2 - 3 * x 3 = 0 := sq_eq_zero_iff.mp (by omega)
  have h12 : 3 * x 1 - 2 * x 2 = 0 := sq_eq_zero_iff.mp (by omega)
  have h01 : 2 * x 0 - x 1 = 0 := sq_eq_zero_iff.mp (by omega)
  have hx2 : x 2 = 0 := by omega
  have hx1 : x 1 = 0 := by omega
  have hx0 : x 0 = 0 := by omega
  fin_cases i <;> exact hi (by assumption)

private lemma isAffineType_cartanF_five : IsAffineType (cartanF 5) (symF 5) := by
  refine ⟨isSymmetrizer_cartanF 5, ?_, ?_⟩
  · intro x
    have hval : cartanForm (symF 5) (cartanF 5) x =
        4 * x 0 ^ 2 - 4 * x 0 * x 1 + 4 * x 1 ^ 2 - 4 * x 1 * x 2 +
        4 * x 2 ^ 2 - 4 * x 2 * x 3 + 2 * x 3 ^ 2 - 2 * x 3 * x 4 + 2 * x 4 ^ 2 := by
      simp only [cartanForm, Fin.sum_univ_five, symF, cartanF]
      norm_num
      ring
    have h6 : 6 * cartanForm (symF 5) (cartanF 5) x =
        6 * (2 * x 0 - x 1) ^ 2 + 2 * (3 * x 1 - 2 * x 2) ^ 2 +
        (4 * x 2 - 3 * x 3) ^ 2 + 3 * (x 3 - 2 * x 4) ^ 2 := by
      rw [hval]; ring
    have hsq0 : 0 ≤ (2 * x 0 - x 1) ^ 2 := sq_nonneg _
    have hsq1 : 0 ≤ (3 * x 1 - 2 * x 2) ^ 2 := sq_nonneg _
    have hsq2 : 0 ≤ (4 * x 2 - 3 * x 3) ^ 2 := sq_nonneg _
    have hsq3 : 0 ≤ (x 3 - 2 * x 4) ^ 2 := sq_nonneg _
    omega
  · refine ⟨![1, 2, 3, 4, 2], ?_, ?_⟩
    · intro i; fin_cases i <;> decide
    · intro i; fin_cases i <;> decide

private lemma cartanForm_tail_shift {n m : ℕ} (hmn : m ≤ n)
    (d : Fin n → ℤ) (A : Matrix (Fin n) (Fin n) ℤ)
    (d' : Fin m → ℤ) (A' : Matrix (Fin m) (Fin m) ℤ)
    (hd : ∀ a : Fin m, d ⟨a.val + (n - m), by omega⟩ = d' a)
    (hA : ∀ a b : Fin m,
      A ⟨a.val + (n - m), by omega⟩ ⟨b.val + (n - m), by omega⟩ = A' a b)
    (v : Fin m → ℤ) :
    let x : Fin n → ℤ := fun i =>
      if h : n - m ≤ i.val then v ⟨i.val - (n - m), by omega⟩ else 0
    cartanForm d A x = cartanForm d' A' v := by
  intro x
  unfold cartanForm
  let emb : Fin m ↪ Fin n :=
    ⟨fun a => ⟨a.val + (n - m), by omega⟩, fun a b hab => by
      apply Fin.ext; have := congrArg Fin.val hab; simp at this; omega⟩
  have houter : ∑ i : Fin n, ∑ j : Fin n, d i * A i j * x i * x j =
      ∑ a : Fin m, ∑ j : Fin n, d (emb a) * A (emb a) j * x (emb a) * x j := by
    calc ∑ i : Fin n, ∑ j : Fin n, d i * A i j * x i * x j
        = ∑ i ∈ Finset.univ.map emb, ∑ j : Fin n, d i * A i j * x i * x j := by
          symm
          apply Finset.sum_subset (Finset.subset_univ _)
          intro i _ hi
          have hlt : ¬ n - m ≤ i.val := by
            intro hge
            apply hi
            rw [Finset.mem_map]
            exact ⟨⟨i.val - (n - m), by omega⟩, Finset.mem_univ _,
              Fin.ext (by change (i.val - (n - m)) + (n - m) = i.val; omega)⟩
          have hxi : x i = 0 := dif_neg hlt
          simp [hxi]
      _ = ∑ a : Fin m, ∑ j : Fin n, d (emb a) * A (emb a) j * x (emb a) * x j :=
          Finset.sum_map Finset.univ emb (fun i => ∑ j : Fin n, d i * A i j * x i * x j)
  rw [houter]
  refine Finset.sum_congr rfl fun a _ => ?_
  have hinner : ∑ j : Fin n, d (emb a) * A (emb a) j * x (emb a) * x j =
      ∑ b : Fin m, d (emb a) * A (emb a) (emb b) * x (emb a) * x (emb b) := by
    calc ∑ j : Fin n, d (emb a) * A (emb a) j * x (emb a) * x j
        = ∑ j ∈ Finset.univ.map emb, d (emb a) * A (emb a) j * x (emb a) * x j := by
          symm
          apply Finset.sum_subset (Finset.subset_univ _)
          intro j _ hj
          have hlt : ¬ n - m ≤ j.val := by
            intro hge
            apply hj
            rw [Finset.mem_map]
            exact ⟨⟨j.val - (n - m), by omega⟩, Finset.mem_univ _,
              Fin.ext (by change (j.val - (n - m)) + (n - m) = j.val; omega)⟩
          have hxj : x j = 0 := dif_neg hlt
          simp [hxj]
      _ = ∑ b : Fin m, d (emb a) * A (emb a) (emb b) * x (emb a) * x (emb b) :=
          Finset.sum_map Finset.univ emb (fun j => d (emb a) * A (emb a) j * x (emb a) * x j)
  rw [hinner]
  refine Finset.sum_congr rfl fun b _ => ?_
  have hxa : x (emb a) = v a := by
    have hge : n - m ≤ (emb a).val := Nat.le_add_left (n - m) a.val
    rw [show x (emb a) = v ⟨(emb a).val - (n - m), by omega⟩ from dif_pos hge]
    congr 1
    apply Fin.ext
    change a.val + (n - m) - (n - m) = a.val
    omega
  have hxb : x (emb b) = v b := by
    have hge : n - m ≤ (emb b).val := Nat.le_add_left (n - m) b.val
    rw [show x (emb b) = v ⟨(emb b).val - (n - m), by omega⟩ from dif_pos hge]
    congr 1
    apply Fin.ext
    change b.val + (n - m) - (n - m) = b.val
    omega
  rw [hxa, hxb, show d (emb a) = d' a from hd a, show A (emb a) (emb b) = A' a b from hA a b]

private lemma isIndefiniteType_cartanF (n : ℕ) (hn : 6 ≤ n) :
    IsIndefiniteType (cartanF n) (symF n) := by
  refine ⟨isSymmetrizer_cartanF n, ?_⟩
  let v : Fin 6 → ℤ := ![1, 2, 4, 6, 8, 4]
  let x : Fin n → ℤ := fun i =>
    if h : n - 6 ≤ i.val then v ⟨i.val - (n - 6), by omega⟩ else 0
  refine ⟨x, ?_⟩
  have hshift : cartanForm (symF n) (cartanF n) x = cartanForm (symF 6) (cartanF 6) v :=
    cartanForm_tail_shift hn (symF n) (cartanF n) (symF 6) (cartanF 6)
      (fun a => by simp only [symF]; split_ifs <;> omega)
      (fun a b => by simp only [cartanF]; split_ifs <;> omega) v
  rw [hshift]
  decide

private lemma isFiniteType_cartanG_two : IsFiniteType (cartanG 2) (symG 2) := by
  refine ⟨isSymmetrizer_cartanG 2, ?_⟩
  intro x ⟨i, hi⟩
  have hval : cartanForm (symG 2) (cartanG 2) x =
      6 * x 0 ^ 2 - 6 * x 0 * x 1 + 2 * x 1 ^ 2 := by
    simp only [cartanForm, Fin.sum_univ_two, symG, cartanG]
    norm_num
    ring
  have h2 : 2 * cartanForm (symG 2) (cartanG 2) x =
      (2 * x 1 - 3 * x 0) ^ 2 + 3 * x 0 ^ 2 := by
    rw [hval]; ring
  have hsq0 : 0 ≤ (2 * x 1 - 3 * x 0) ^ 2 := sq_nonneg _
  have hsq1 : 0 ≤ x 0 ^ 2 := sq_nonneg _
  by_contra hle
  have hx0 : x 0 = 0 := sq_eq_zero_iff.mp (by omega)
  have h01 : 2 * x 1 - 3 * x 0 = 0 := sq_eq_zero_iff.mp (by omega)
  have hx1 : x 1 = 0 := by omega
  fin_cases i <;> exact hi (by assumption)

private lemma isAffineType_cartanG_three : IsAffineType (cartanG 3) (symG 3) := by
  refine ⟨isSymmetrizer_cartanG 3, ?_, ?_⟩
  · intro x
    have hval : cartanForm (symG 3) (cartanG 3) x =
        6 * x 0 ^ 2 - 6 * x 0 * x 1 + 6 * x 1 ^ 2 - 6 * x 1 * x 2 + 2 * x 2 ^ 2 := by
      simp only [cartanForm, Fin.sum_univ_three, symG, cartanG]
      norm_num
      ring
    have h2 : 2 * cartanForm (symG 3) (cartanG 3) x =
        3 * (2 * x 0 - x 1) ^ 2 + (3 * x 1 - 2 * x 2) ^ 2 := by
      rw [hval]; ring
    have hsq0 : 0 ≤ (2 * x 0 - x 1) ^ 2 := sq_nonneg _
    have hsq1 : 0 ≤ (3 * x 1 - 2 * x 2) ^ 2 := sq_nonneg _
    omega
  · refine ⟨![1, 2, 3], ?_, ?_⟩
    · intro i; fin_cases i <;> decide
    · intro i; fin_cases i <;> decide

private lemma isIndefiniteType_cartanG (n : ℕ) (hn : 4 ≤ n) :
    IsIndefiniteType (cartanG n) (symG n) := by
  refine ⟨isSymmetrizer_cartanG n, ?_⟩
  let v : Fin 4 → ℤ := ![1, 2, 4, 6]
  let x : Fin n → ℤ := fun i =>
    if h : n - 4 ≤ i.val then v ⟨i.val - (n - 4), by omega⟩ else 0
  refine ⟨x, ?_⟩
  have hshift : cartanForm (symG n) (cartanG n) x = cartanForm (symG 4) (cartanG 4) v :=
    cartanForm_tail_shift hn (symG n) (cartanG n) (symG 4) (cartanG 4)
      (fun a => by simp only [symG]; split_ifs <;> omega)
      (fun a b => by simp only [cartanG]; split_ifs <;> omega) v
  rw [hshift]
  decide

private lemma cartanForm_support {n : ℕ} (d : Fin n → ℤ) (A : Matrix (Fin n) (Fin n) ℤ)
    (T : Finset (Fin n)) (x : Fin n → ℤ) (hx : ∀ i, i ∉ T → x i = 0) :
    cartanForm d A x = ∑ i ∈ T, ∑ j ∈ T, d i * A i j * x i * x j := by
  unfold cartanForm
  rw [← Finset.sum_subset (Finset.subset_univ T)]
  · refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.sum_subset (Finset.subset_univ T)]
    intro j _ hj
    simp [hx j hj]
  · intro i _ hi
    simp [hx i hi]

private lemma exists_outside_image {k n : ℕ} (e : Fin k → Fin n) (hkn : k < n) :
    ∃ j : Fin n, ∀ a : Fin k, e a ≠ j := by
  have hcard : (Finset.univ.image e).card < (Finset.univ : Finset (Fin n)).card := by
    calc (Finset.univ.image e).card ≤ (Finset.univ : Finset (Fin k)).card := Finset.card_image_le
      _ = k := Fintype.card_fin k
      _ < n := hkn
      _ = (Finset.univ : Finset (Fin n)).card := (Fintype.card_fin n).symm
  have hne : (Finset.univ \ Finset.univ.image e).Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro hemp
    have hsub : (Finset.univ : Finset (Fin n)) ⊆ Finset.univ.image e :=
      Finset.sdiff_eq_empty_iff_subset.mp hemp
    exact absurd (Finset.card_le_card hsub) (not_le_of_gt hcard)
  rcases hne with ⟨j, hj⟩
  rw [Finset.mem_sdiff, Finset.mem_image] at hj
  refine ⟨j, fun a ha => hj.2 ⟨a, Finset.mem_univ a, ha⟩⟩

private lemma pq_ineq {p q : ℤ} (hp : 1 ≤ p) (hq : 1 ≤ q) : p + q - 2 * p * q ≤ 0 := by
  have h1 : 0 ≤ (p - 1) * (q - 1) := mul_nonneg (by omega) (by omega)
  have h2 : 1 ≤ p * q := by
    calc (1 : ℤ) = 1 * 1 := by ring
      _ ≤ p * q := mul_le_mul hp hq (by omega) (by omega)
  have hsplit : p + q - 2 * p * q = 1 - (p - 1) * (q - 1) - p * q := by ring
  omega

private lemma isolation_G2 {n : ℕ} (A : Matrix (Fin n) (Fin n) ℤ) (d : Fin n → ℤ)
    (e : Fin 2 → Fin n) (hn : 3 ≤ n)
    (hGCM : IsGeneralizedCartanMatrix A)
    (hInd : IsIndecomposable A)
    (he_inj : Function.Injective e)
    (he : ∀ a b : Fin 2, A (e a) (e b) = cartanG 2 a b) :
    ¬ IsFiniteType A d := by
  intro hFin
  rcases hFin with ⟨⟨hd_pos, hd_sym⟩, hpos⟩
  let i0 := e 0
  let i1 := e 1
  have h01 : i0 ≠ i1 := fun h => absurd (he_inj h) (by decide)
  have hA00 : A i0 i0 = 2 := he 0 0
  have hA11 : A i1 i1 = 2 := he 1 1
  have hA01 : A i0 i1 = -1 := he 0 1
  have hA10 : A i1 i0 = -3 := he 1 0
  have hd01 : d i0 = 3 * d i1 := by
    have := hd_sym i0 i1
    rw [hA01, hA10] at this
    omega
  have hdj_exists : ∃ j : Fin n, ∀ a : Fin 2, e a ≠ j :=
    exists_outside_image e (by omega)
  let S : Fin n → Prop := fun i => ∃ a : Fin 2, e a = i
  have hS_ne : ∃ i, S i := ⟨i0, 0, rfl⟩
  have hSc_ne : ∃ j, ¬ S j := by
    rcases hdj_exists with ⟨j, hj⟩
    exact ⟨j, fun ⟨a, ha⟩ => hj a ha⟩
  rcases hInd S hS_ne hSc_ne with ⟨k, j, ⟨a, rfl⟩, hjS, hAkj⟩
  have hj0 : j ≠ i0 := fun h => hjS ⟨0, h.symm⟩
  have hj1 : j ≠ i1 := fun h => hjS ⟨1, h.symm⟩
  have hkj : e a ≠ j := fun h => hjS ⟨a, h⟩
  have hAjk : A j (e a) ≠ 0 := fun h => hAkj ((hGCM.2.2 (e a) j).mpr h)
  have hAkj_le : A (e a) j ≤ -1 := by
    have := hGCM.2.1 (e a) j hkj; omega
  have hAjk_le : A j (e a) ≤ -1 := by
    have := hGCM.2.1 j (e a) hkj.symm; omega
  have hAjj : A j j = 2 := hGCM.1 j
  have hdi1_pos : 0 < d i1 := hd_pos i1
  let p : ℤ := -A (e a) j
  let q : ℤ := -A j (e a)
  have hp : 1 ≤ p := by omega
  have hq : 1 ≤ q := by omega
  have hdjq : d j * q = d (e a) * p := by
    calc d j * q = -(d j * A j (e a)) := by simp [q]
      _ = -(d (e a) * A (e a) j) := by rw [hd_sym]
      _ = d (e a) * p := by simp [p]
  let T : Finset (Fin n) := {j, i0, i1}
  have hT_sum : ∀ x : Fin n → ℤ, (∀ i, i ∉ T → x i = 0) →
      cartanForm d A x =
        d j * A j j * x j * x j + d i0 * A i0 i0 * x i0 * x i0 +
        d i1 * A i1 i1 * x i1 * x i1 +
        2 * (d i0 * A i0 i1) * x i0 * x i1 +
        2 * (d i0 * A i0 j) * x i0 * x j +
        2 * (d i1 * A i1 j) * x i1 * x j := by
    intro x hx
    rw [cartanForm_support d A T x hx]
    have hT1 : j ∉ ({i0, i1} : Finset (Fin n)) := by simp [hj0, hj1]
    have hT2 : i0 ∉ ({i1} : Finset (Fin n)) := by simp [h01]
    simp only [T, Finset.sum_insert hT1, Finset.sum_insert hT2, Finset.sum_singleton]
    have hs01 := hd_sym i0 i1
    have hs0j := hd_sym i0 j
    have hs1j := hd_sym i1 j
    rw [← hs01, ← hs0j, ← hs1j]
    ring
  have hpq : p + q - 2 * p * q ≤ 0 := pq_ineq hp hq
  fin_cases a
  · -- Connected to i0 (long root): test x j = 1, x i0 = 2, x i1 = 3
    let x : Fin n → ℤ := fun i => if i = j then 1 else if i = i0 then 2 else if i = i1 then 3 else 0
    have hxj : x j = 1 := by simp [x]
    have hxi0 : x i0 = 2 := by simp [x, hj0.symm]
    have hxi1 : x i1 = 3 := by simp [x, hj1.symm, h01.symm]
    have hx_supp : ∀ i, i ∉ T → x i = 0 := by
      intro i hi
      simp only [T, Finset.mem_insert, Finset.mem_singleton, not_or] at hi
      simp [x, hi.1, hi.2.1, hi.2.2]
    have hform := hT_sum x hx_supp
    have hA1j_le : d i1 * A i1 j ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (le_of_lt hdi1_pos) (hGCM.2.1 i1 j hj1.symm)
    have hpos_x : 0 < cartanForm d A x := hpos x ⟨j, by rw [hxj]; decide⟩
    have hA0j_eq : A i0 j = -p := by simp [p, i0]
    have hdjq' : d j * q = 3 * d i1 * p := by
      change d j * q = d i0 * p at hdjq
      rw [hd01] at hdjq
      exact hdjq
    have hform' : cartanForm d A x = 2 * d j + 6 * d i1 - 12 * d i1 * p + 6 * (d i1 * A i1 j) := by
      rw [hform, hxj, hxi0, hxi1, hAjj, hA00, hA11, hA01, hA0j_eq, hd01]
      ring
    have hle1 : cartanForm d A x ≤ 2 * d j + 6 * d i1 - 12 * d i1 * p := by omega
    have hmul : q * cartanForm d A x ≤ q * (2 * d j + 6 * d i1 - 12 * d i1 * p) :=
      mul_le_mul_of_nonneg_left hle1 (by omega)
    have hq_pos : 0 < q * cartanForm d A x := mul_pos (by omega) hpos_x
    have hrhs : q * (2 * d j + 6 * d i1 - 12 * d i1 * p) = 6 * d i1 * (p + q - 2 * p * q) := by
      calc q * (2 * d j + 6 * d i1 - 12 * d i1 * p)
          = 2 * (d j * q) + 6 * d i1 * q - 12 * d i1 * p * q := by ring
        _ = 2 * (3 * d i1 * p) + 6 * d i1 * q - 12 * d i1 * p * q := by rw [hdjq']
        _ = 6 * d i1 * (p + q - 2 * p * q) := by ring
    have hnonpos : 6 * d i1 * (p + q - 2 * p * q) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (by omega) hpq
    omega
  · -- Connected to i1 (short root): test x j = 1, x i0 = 1, x i1 = 2
    let x : Fin n → ℤ := fun i => if i = j then 1 else if i = i0 then 1 else if i = i1 then 2 else 0
    have hxj : x j = 1 := by simp [x]
    have hxi0 : x i0 = 1 := by simp [x, hj0.symm]
    have hxi1 : x i1 = 2 := by simp [x, hj1.symm, h01.symm]
    have hx_supp : ∀ i, i ∉ T → x i = 0 := by
      intro i hi
      simp only [T, Finset.mem_insert, Finset.mem_singleton, not_or] at hi
      simp [x, hi.1, hi.2.1, hi.2.2]
    have hform := hT_sum x hx_supp
    have hA0j_le : d i0 * A i0 j ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (le_of_lt (hd_pos i0)) (hGCM.2.1 i0 j hj0.symm)
    have hpos_x : 0 < cartanForm d A x := hpos x ⟨j, by rw [hxj]; decide⟩
    have hA1j_eq : A i1 j = -p := by simp [p, i1]
    have hdjq' : d j * q = d i1 * p := hdjq
    have hform' : cartanForm d A x = 2 * d j + 2 * d i1 - 4 * d i1 * p + 2 * (d i0 * A i0 j) := by
      rw [hform, hxj, hxi0, hxi1, hAjj, hA00, hA11, hA01, hA1j_eq, hd01]
      ring
    have hle1 : cartanForm d A x ≤ 2 * d j + 2 * d i1 - 4 * d i1 * p := by omega
    have hmul : q * cartanForm d A x ≤ q * (2 * d j + 2 * d i1 - 4 * d i1 * p) :=
      mul_le_mul_of_nonneg_left hle1 (by omega)
    have hq_pos : 0 < q * cartanForm d A x := mul_pos (by omega) hpos_x
    have hrhs : q * (2 * d j + 2 * d i1 - 4 * d i1 * p) = 2 * d i1 * (p + q - 2 * p * q) := by
      calc q * (2 * d j + 2 * d i1 - 4 * d i1 * p)
          = 2 * (d j * q) + 2 * d i1 * q - 4 * d i1 * p * q := by ring
        _ = 2 * (d i1 * p) + 2 * d i1 * q - 4 * d i1 * p * q := by rw [hdjq']
        _ = 2 * d i1 * (p + q - 2 * p * q) := by ring
    have hnonpos : 2 * d i1 * (p + q - 2 * p * q) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (by omega) hpq
    omega

private lemma isolation_F4 {n : ℕ} (A : Matrix (Fin n) (Fin n) ℤ) (d : Fin n → ℤ)
    (e : Fin 4 → Fin n) (hn : 5 ≤ n)
    (hGCM : IsGeneralizedCartanMatrix A)
    (hInd : IsIndecomposable A)
    (he_inj : Function.Injective e)
    (he : ∀ a b : Fin 4, A (e a) (e b) = cartanF 4 a b) :
    ¬ IsFiniteType A d := by
  intro hFin
  rcases hFin with ⟨⟨hd_pos, hd_sym⟩, hpos⟩
  let i0 := e 0
  let i1 := e 1
  let i2 := e 2
  let i3 := e 3
  have hne : ∀ a b : Fin 4, a ≠ b → e a ≠ e b := fun _ _ h heq => h (he_inj heq)
  have h01 : i0 ≠ i1 := hne 0 1 (by decide)
  have h02 : i0 ≠ i2 := hne 0 2 (by decide)
  have h03 : i0 ≠ i3 := hne 0 3 (by decide)
  have h12 : i1 ≠ i2 := hne 1 2 (by decide)
  have h13 : i1 ≠ i3 := hne 1 3 (by decide)
  have h23 : i2 ≠ i3 := hne 2 3 (by decide)
  have hA00 : A i0 i0 = 2 := he 0 0
  have hA11 : A i1 i1 = 2 := he 1 1
  have hA22 : A i2 i2 = 2 := he 2 2
  have hA33 : A i3 i3 = 2 := he 3 3
  have hA01 : A i0 i1 = -1 := he 0 1
  have hA10 : A i1 i0 = -1 := he 1 0
  have hA02 : A i0 i2 = 0 := he 0 2
  have hA03 : A i0 i3 = 0 := he 0 3
  have hA12 : A i1 i2 = -1 := he 1 2
  have hA21 : A i2 i1 = -2 := he 2 1
  have hA13 : A i1 i3 = 0 := he 1 3
  have hA23 : A i2 i3 = -1 := he 2 3
  have hA32 : A i3 i2 = -1 := he 3 2
  have hd23 : d i2 = d i3 := by
    have := hd_sym i2 i3; rw [hA23, hA32] at this; omega
  have hd12 : d i1 = 2 * d i2 := by
    have := hd_sym i1 i2; rw [hA12, hA21] at this; omega
  have hd01 : d i0 = d i1 := by
    have := hd_sym i0 i1; rw [hA01, hA10] at this; omega
  have hd0 : d i0 = 2 * d i3 := by omega
  have hd1 : d i1 = 2 * d i3 := by omega
  have hdj_exists : ∃ j : Fin n, ∀ a : Fin 4, e a ≠ j :=
    exists_outside_image e (by omega)
  let S : Fin n → Prop := fun i => ∃ a : Fin 4, e a = i
  have hS_ne : ∃ i, S i := ⟨i0, 0, rfl⟩
  have hSc_ne : ∃ j, ¬ S j := by
    rcases hdj_exists with ⟨j, hj⟩
    exact ⟨j, fun ⟨a, ha⟩ => hj a ha⟩
  rcases hInd S hS_ne hSc_ne with ⟨k, j, ⟨a, rfl⟩, hjS, hAkj⟩
  have hj0 : j ≠ i0 := fun h => hjS ⟨0, h.symm⟩
  have hj1 : j ≠ i1 := fun h => hjS ⟨1, h.symm⟩
  have hj2 : j ≠ i2 := fun h => hjS ⟨2, h.symm⟩
  have hj3 : j ≠ i3 := fun h => hjS ⟨3, h.symm⟩
  have hkj : e a ≠ j := fun h => hjS ⟨a, h⟩
  have hAjk : A j (e a) ≠ 0 := fun h => hAkj ((hGCM.2.2 (e a) j).mpr h)
  have hAkj_le : A (e a) j ≤ -1 := by
    have := hGCM.2.1 (e a) j hkj; omega
  have hAjk_le : A j (e a) ≤ -1 := by
    have := hGCM.2.1 j (e a) hkj.symm; omega
  have hAjj : A j j = 2 := hGCM.1 j
  have hdi3_pos : 0 < d i3 := hd_pos i3
  let p : ℤ := -A (e a) j
  let q : ℤ := -A j (e a)
  have hp : 1 ≤ p := by omega
  have hq : 1 ≤ q := by omega
  have hdjq : d j * q = d (e a) * p := by
    calc d j * q = -(d j * A j (e a)) := by simp [q]
      _ = -(d (e a) * A (e a) j) := by rw [hd_sym]
      _ = d (e a) * p := by simp [p]
  let T : Finset (Fin n) := {j, i0, i1, i2, i3}
  have hT_sum : ∀ (c0 c1 c2 c3 : ℤ),
      let x : Fin n → ℤ := fun i =>
        if i = j then 1 else if i = i0 then c0 else if i = i1 then c1
        else if i = i2 then c2 else if i = i3 then c3 else 0
      cartanForm d A x =
        2 * d j +
        d i3 * (4 * c0 ^ 2 + 4 * c1 ^ 2 + 2 * c2 ^ 2 + 2 * c3 ^ 2 -
          4 * c0 * c1 - 4 * c1 * c2 - 2 * c2 * c3) +
        2 * (d i0 * A i0 j * c0 + d i1 * A i1 j * c1 +
          d i2 * A i2 j * c2 + d i3 * A i3 j * c3) := by
    intro c0 c1 c2 c3 x
    have hx_supp : ∀ i, i ∉ T → x i = 0 := by
      intro i hi
      simp only [T, Finset.mem_insert, Finset.mem_singleton, not_or] at hi
      simp [x, hi.1, hi.2.1, hi.2.2.1, hi.2.2.2.1, hi.2.2.2.2]
    rw [cartanForm_support d A T x hx_supp]
    have hT1 : j ∉ ({i0, i1, i2, i3} : Finset (Fin n)) := by simp [hj0, hj1, hj2, hj3]
    have hT2 : i0 ∉ ({i1, i2, i3} : Finset (Fin n)) := by simp [h01, h02, h03]
    have hT3 : i1 ∉ ({i2, i3} : Finset (Fin n)) := by simp [h12, h13]
    have hT4 : i2 ∉ ({i3} : Finset (Fin n)) := by simp [h23]
    simp only [T, Finset.sum_insert hT1, Finset.sum_insert hT2, Finset.sum_insert hT3,
      Finset.sum_insert hT4, Finset.sum_singleton]
    have hxj : x j = 1 := by simp [x]
    have hxi0 : x i0 = c0 := by simp [x, hj0.symm]
    have hxi1 : x i1 = c1 := by simp [x, hj1.symm, h01.symm]
    have hxi2 : x i2 = c2 := by simp [x, hj2.symm, h02.symm, h12.symm]
    have hxi3 : x i3 = c3 := by simp [x, hj3.symm, h03.symm, h13.symm, h23.symm]
    have hs01 := hd_sym i0 i1
    have hs02 := hd_sym i0 i2
    have hs03 := hd_sym i0 i3
    have hs12 := hd_sym i1 i2
    have hs13 := hd_sym i1 i3
    have hs23 := hd_sym i2 i3
    have hs0j := hd_sym i0 j
    have hs1j := hd_sym i1 j
    have hs2j := hd_sym i2 j
    have hs3j := hd_sym i3 j
    rw [← hs01, ← hs02, ← hs03, ← hs12, ← hs13, ← hs23, ← hs0j, ← hs1j, ← hs2j, ← hs3j,
      hxj, hxi0, hxi1, hxi2, hxi3, hAjj, hA00, hA11, hA22, hA33,
      hA01, hA02, hA03, hA12, hA13, hA23, hd0, hd1, hd23]
    ring
  have h0 : d i0 * A i0 j ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos (le_of_lt (hd_pos i0)) (hGCM.2.1 i0 j hj0.symm)
  have h1 : d i1 * A i1 j ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos (le_of_lt (hd_pos i1)) (hGCM.2.1 i1 j hj1.symm)
  have h2 : d i2 * A i2 j ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos (le_of_lt (hd_pos i2)) (hGCM.2.1 i2 j hj2.symm)
  have h3 : d i3 * A i3 j ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos (le_of_lt hdi3_pos) (hGCM.2.1 i3 j hj3.symm)
  have hpq : p + q - 2 * p * q ≤ 0 := pq_ineq hp hq
  have hpq1 : 1 ≤ p * q := by
    calc (1 : ℤ) = 1 * 1 := by ring
      _ ≤ p * q := mul_le_mul hp hq (by omega) (by omega)
  fin_cases a
  · -- a = 0: test (c0, c1, c2, c3) = (2, 3, 4, 2)
    have hform := hT_sum 2 3 4 2
    let x : Fin n → ℤ := fun i =>
      if i = j then 1 else if i = i0 then 2 else if i = i1 then 3
      else if i = i2 then 4 else if i = i3 then 2 else 0
    have hpos_x : 0 < cartanForm d A x := hpos x ⟨j, by simp [x]⟩
    have hA0j_eq : A i0 j = -p := by simp [p, i0]
    have hdjq' : d j * q = 2 * d i3 * p := by
      change d j * q = d i0 * p at hdjq
      rw [hd0] at hdjq
      exact hdjq
    have hform' : cartanForm d A x = 2 * d j + 4 * d i3 - 8 * d i3 * p +
        6 * (d i1 * A i1 j) + 8 * (d i2 * A i2 j) + 4 * (d i3 * A i3 j) := by
      change cartanForm d A x = _ at hform
      rw [hform, hA0j_eq, hd0]
      ring
    have hle1 : cartanForm d A x ≤ 2 * d j + 4 * d i3 - 8 * d i3 * p := by omega
    have hmul : q * cartanForm d A x ≤ q * (2 * d j + 4 * d i3 - 8 * d i3 * p) :=
      mul_le_mul_of_nonneg_left hle1 (by omega)
    have hq_pos : 0 < q * cartanForm d A x := mul_pos (by omega) hpos_x
    have hrhs : q * (2 * d j + 4 * d i3 - 8 * d i3 * p) = 4 * d i3 * (p + q - 2 * p * q) := by
      calc q * (2 * d j + 4 * d i3 - 8 * d i3 * p)
          = 2 * (d j * q) + 4 * d i3 * q - 8 * d i3 * p * q := by ring
        _ = 2 * (2 * d i3 * p) + 4 * d i3 * q - 8 * d i3 * p * q := by rw [hdjq']
        _ = 4 * d i3 * (p + q - 2 * p * q) := by ring
    have hnonpos : 4 * d i3 * (p + q - 2 * p * q) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (by omega) hpq
    omega
  · -- a = 1: test (c0, c1, c2, c3) = (1, 2, 2, 1)
    have hform := hT_sum 1 2 2 1
    let x : Fin n → ℤ := fun i =>
      if i = j then 1 else if i = i0 then 1 else if i = i1 then 2
      else if i = i2 then 2 else if i = i3 then 1 else 0
    have hpos_x : 0 < cartanForm d A x := hpos x ⟨j, by simp [x]⟩
    have hA1j_eq : A i1 j = -p := by simp [p, i1]
    have hdjq' : d j * q = 2 * d i3 * p := by
      change d j * q = d i1 * p at hdjq
      rw [hd1] at hdjq
      exact hdjq
    have hform' : cartanForm d A x = 2 * d j + 2 * d i3 - 8 * d i3 * p +
        2 * (d i0 * A i0 j) + 4 * (d i2 * A i2 j) + 2 * (d i3 * A i3 j) := by
      change cartanForm d A x = _ at hform
      rw [hform, hA1j_eq, hd1]
      ring
    have hle1 : cartanForm d A x ≤ 2 * d j + 2 * d i3 - 8 * d i3 * p := by omega
    have hmul : q * cartanForm d A x ≤ q * (2 * d j + 2 * d i3 - 8 * d i3 * p) :=
      mul_le_mul_of_nonneg_left hle1 (by omega)
    have hq_pos : 0 < q * cartanForm d A x := mul_pos (by omega) hpos_x
    have hrhs : q * (2 * d j + 2 * d i3 - 8 * d i3 * p) = 2 * d i3 * (2 * p + q - 4 * p * q) := by
      calc q * (2 * d j + 2 * d i3 - 8 * d i3 * p)
          = 2 * (d j * q) + 2 * d i3 * q - 8 * d i3 * p * q := by ring
        _ = 2 * (2 * d i3 * p) + 2 * d i3 * q - 8 * d i3 * p * q := by rw [hdjq']
        _ = 2 * d i3 * (2 * p + q - 4 * p * q) := by ring
    have hle_pq : 2 * p + q - 4 * p * q ≤ 0 := by
      have hp_le : p ≤ p * q := by
        calc p = p * 1 := by ring
          _ ≤ p * q := mul_le_mul_of_nonneg_left hq (by omega)
      have hsplit : 2 * p + q - 4 * p * q = (p + q - 2 * p * q) + (p - p * q) - p * q := by ring
      omega
    have hnonpos : 2 * d i3 * (2 * p + q - 4 * p * q) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (by omega) hle_pq
    omega
  · -- a = 2: test (c0, c1, c2, c3) = (1, 2, 3, 2)
    have hform := hT_sum 1 2 3 2
    let x : Fin n → ℤ := fun i =>
      if i = j then 1 else if i = i0 then 1 else if i = i1 then 2
      else if i = i2 then 3 else if i = i3 then 2 else 0
    have hpos_x : 0 < cartanForm d A x := hpos x ⟨j, by simp [x]⟩
    have hA2j_eq : A i2 j = -p := by simp [p, i2]
    have hdjq' : d j * q = d i3 * p := by
      change d j * q = d i2 * p at hdjq
      rw [hd23] at hdjq
      exact hdjq
    have hform' : cartanForm d A x = 2 * d j + 2 * d i3 - 6 * d i3 * p +
        2 * (d i0 * A i0 j) + 4 * (d i1 * A i1 j) + 4 * (d i3 * A i3 j) := by
      change cartanForm d A x = _ at hform
      rw [hform, hA2j_eq, hd23]
      ring
    have hle1 : cartanForm d A x ≤ 2 * d j + 2 * d i3 - 6 * d i3 * p := by omega
    have hmul : q * cartanForm d A x ≤ q * (2 * d j + 2 * d i3 - 6 * d i3 * p) :=
      mul_le_mul_of_nonneg_left hle1 (by omega)
    have hq_pos : 0 < q * cartanForm d A x := mul_pos (by omega) hpos_x
    have hrhs : q * (2 * d j + 2 * d i3 - 6 * d i3 * p) = 2 * d i3 * (p + q - 3 * p * q) := by
      calc q * (2 * d j + 2 * d i3 - 6 * d i3 * p)
          = 2 * (d j * q) + 2 * d i3 * q - 6 * d i3 * p * q := by ring
        _ = 2 * (d i3 * p) + 2 * d i3 * q - 6 * d i3 * p * q := by rw [hdjq']
        _ = 2 * d i3 * (p + q - 3 * p * q) := by ring
    have hle_pq3 : p + q - 3 * p * q ≤ 0 := by
      have hsplit : p + q - 3 * p * q = (p + q - 2 * p * q) - p * q := by ring
      omega
    have hnonpos : 2 * d i3 * (p + q - 3 * p * q) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (by omega) hle_pq3
    omega
  · -- a = 3: test (c0, c1, c2, c3) = (1, 2, 3, 2)
    have hform := hT_sum 1 2 3 2
    let x : Fin n → ℤ := fun i =>
      if i = j then 1 else if i = i0 then 1 else if i = i1 then 2
      else if i = i2 then 3 else if i = i3 then 2 else 0
    have hpos_x : 0 < cartanForm d A x := hpos x ⟨j, by simp [x]⟩
    have hA3j_eq : A i3 j = -p := by simp [p, i3]
    have hdjq' : d j * q = d i3 * p := hdjq
    have hform' : cartanForm d A x = 2 * d j + 2 * d i3 - 4 * d i3 * p +
        2 * (d i0 * A i0 j) + 4 * (d i1 * A i1 j) + 6 * (d i2 * A i2 j) := by
      change cartanForm d A x = _ at hform
      rw [hform, hA3j_eq]
      ring
    have hle1 : cartanForm d A x ≤ 2 * d j + 2 * d i3 - 4 * d i3 * p := by omega
    have hmul : q * cartanForm d A x ≤ q * (2 * d j + 2 * d i3 - 4 * d i3 * p) :=
      mul_le_mul_of_nonneg_left hle1 (by omega)
    have hq_pos : 0 < q * cartanForm d A x := mul_pos (by omega) hpos_x
    have hrhs : q * (2 * d j + 2 * d i3 - 4 * d i3 * p) = 2 * d i3 * (p + q - 2 * p * q) := by
      calc q * (2 * d j + 2 * d i3 - 4 * d i3 * p)
          = 2 * (d j * q) + 2 * d i3 * q - 4 * d i3 * p * q := by ring
        _ = 2 * (d i3 * p) + 2 * d i3 * q - 4 * d i3 * p * q := by rw [hdjq']
        _ = 2 * d i3 * (p + q - 2 * p * q) := by ring
    have hnonpos : 2 * d i3 * (p + q - 2 * p * q) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (by omega) hpq
    omega

end OMA.S_mo_361507_Proof

open OMA.S_mo_361507 OMA.S_mo_361507_Proof in
theorem OMA.solution : type_of% @OMA.S_mo_361507.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro n hn
    refine ⟨isGeneralizedCartanMatrix_cartanF n, isIndecomposable_cartanF n,
      det_cartanF n hn, ?_, ?_, ?_⟩
    · constructor
      · intro hf
        by_contra hne
        by_cases h5 : n = 5
        · subst h5; exact finite_not_affine (by omega) hf isAffineType_cartanF_five
        · exact finite_not_indefinite hf (isIndefiniteType_cartanF n (by omega))
      · rintro rfl; exact isFiniteType_cartanF_four
    · constructor
      · intro ha
        by_contra hne
        by_cases h4 : n = 4
        · subst h4; exact finite_not_affine (by omega) isFiniteType_cartanF_four ha
        · exact affine_not_indefinite ha (isIndefiniteType_cartanF n (by omega))
      · rintro rfl; exact isAffineType_cartanF_five
    · constructor
      · intro hi
        by_contra hlt
        by_cases h4 : n = 4
        · subst h4; exact finite_not_indefinite isFiniteType_cartanF_four hi
        · have h5 : n = 5 := by omega
          subst h5; exact affine_not_indefinite isAffineType_cartanF_five hi
      · exact isIndefiniteType_cartanF n
  · intro n hn
    refine ⟨isGeneralizedCartanMatrix_cartanG n, isIndecomposable_cartanG n,
      det_cartanG n hn, ?_, ?_, ?_⟩
    · constructor
      · intro hf
        by_contra hne
        by_cases h3 : n = 3
        · subst h3; exact finite_not_affine (by omega) hf isAffineType_cartanG_three
        · exact finite_not_indefinite hf (isIndefiniteType_cartanG n (by omega))
      · rintro rfl; exact isFiniteType_cartanG_two
    · constructor
      · intro ha
        by_contra hne
        by_cases h2 : n = 2
        · subst h2; exact finite_not_affine (by omega) isFiniteType_cartanG_two ha
        · exact affine_not_indefinite ha (isIndefiniteType_cartanG n (by omega))
      · rintro rfl; exact isAffineType_cartanG_three
    · constructor
      · intro hi
        by_contra hlt
        by_cases h2 : n = 2
        · subst h2; exact finite_not_indefinite isFiniteType_cartanG_two hi
        · have h3 : n = 3 := by omega
          subst h3; exact affine_not_indefinite isAffineType_cartanG_three hi
      · exact isIndefiniteType_cartanG n
  · intro n A d e hn hGCM hInd he_inj he
    exact isolation_F4 A d e hn hGCM hInd he_inj he
  · intro n A d e hn hGCM hInd he_inj he
    exact isolation_G2 A d e hn hGCM hInd he_inj he
