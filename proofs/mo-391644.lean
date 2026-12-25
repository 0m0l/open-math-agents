import OMAStatements.S_mo_391644
import Mathlib

namespace OMA.P_mo_391644

open OMA.S_mo_391644

private lemma det_prepend_tridiag {n : ℕ} (M : Matrix (Fin (n + 2)) (Fin (n + 2)) ℤ) (a : ℤ)
    (h00 : M 0 0 = a) (h01 : M 0 1 = 1) (h0r : ∀ j : Fin (n + 2), 2 ≤ j.val → M 0 j = 0)
    (h10 : M 1 0 = 1) (hr0 : ∀ i : Fin (n + 2), 2 ≤ i.val → M i 0 = 0) :
    M.det = a * (M.submatrix Fin.succ Fin.succ).det -
      (M.submatrix (Fin.succ ∘ Fin.succ) (Fin.succ ∘ Fin.succ)).det := by
  rw [Matrix.det_succ_row_zero]
  rw [Fin.sum_univ_succ, Fin.sum_univ_succ]
  have htail : ∑ x : Fin n, (-1 : ℤ) ^ x.succ.succ.val * M 0 x.succ.succ *
      (M.submatrix Fin.succ x.succ.succ.succAbove).det = 0 := by
    apply Finset.sum_eq_zero
    intro x _
    rw [h0r x.succ.succ (by simp)]
    ring
  rw [htail, add_zero]
  have h0 : (-1 : ℤ) ^ (0 : Fin (n + 2)).val * M 0 0 *
      (M.submatrix Fin.succ (0 : Fin (n + 2)).succAbove).det =
      a * (M.submatrix Fin.succ Fin.succ).det := by
    simp [h00, Fin.succAbove_zero]
  have h1 : (-1 : ℤ) ^ (1 : Fin (n + 2)).val * M 0 1 *
      (M.submatrix Fin.succ (1 : Fin (n + 2)).succAbove).det =
      -(M.submatrix (Fin.succ ∘ Fin.succ) (Fin.succ ∘ Fin.succ)).det := by
    have hval1 : (1 : Fin (n + 2)).val = 1 := Fin.val_one' (n + 2)
    rw [hval1, pow_one, h01, mul_one, neg_one_mul]
    congr 1
    rw [Matrix.det_succ_column_zero]
    rw [Fin.sum_univ_succ]
    have htail2 : ∑ i : Fin n, (-1 : ℤ) ^ i.succ.val *
        (M.submatrix Fin.succ (1 : Fin (n + 2)).succAbove) i.succ 0 *
        ((M.submatrix Fin.succ (1 : Fin (n + 2)).succAbove).submatrix i.succ.succAbove Fin.succ).det = 0 := by
      apply Finset.sum_eq_zero
      intro i _
      have hz : (1 : Fin (n + 2)).succAbove 0 = 0 := by
        apply Fin.succAbove_of_castSucc_lt
        simp [Fin.lt_iff_val_lt_val, Fin.val_one']
      have hm : (M.submatrix Fin.succ (1 : Fin (n + 2)).succAbove) i.succ 0 = 0 := by
        rw [Matrix.submatrix_apply, hz]
        exact hr0 i.succ.succ (by simp)
      rw [hm]; ring
    rw [htail2, add_zero]
    have hz0 : (1 : Fin (n + 2)).succAbove 0 = 0 := by
      apply Fin.succAbove_of_castSucc_lt
      simp [Fin.lt_iff_val_lt_val, Fin.val_one']
    have hsucc_sa : ∀ j : Fin n, (1 : Fin (n + 2)).succAbove j.succ = j.succ.succ := by
      intro j
      apply Fin.succAbove_of_le_castSucc
      simp [Fin.le_iff_val_le_val, Fin.val_one']
    simp only [Fin.val_zero, pow_zero, one_mul, Matrix.submatrix_apply, Fin.succ_zero_eq_one,
      hz0, h10, Fin.succAbove_zero]
    exact congrArg Matrix.det (by ext i j; simp only [Matrix.submatrix_apply, Function.comp_apply, hsucc_sa])
  rw [Fin.succ_zero_eq_one, h0, h1]
  ring

private lemma negCartanA_sub_succ (n : ℕ) :
    (negCartanA (n + 1)).submatrix Fin.succ Fin.succ = negCartanA n := by
  ext i j
  simp only [Matrix.submatrix_apply, negCartanA, Fin.succ_inj, Fin.val_succ]
  by_cases h : i = j
  · subst h; simp
  · rw [if_neg h, if_neg h]; split_ifs <;> omega

private lemma negCartanA_det (n : ℕ) :
    (negCartanA n).det = (-1 : ℤ) ^ n * (n + 1 : ℤ) := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n with
    | 0 => simp [Matrix.det_fin_zero]
    | 1 =>
      rw [Matrix.det_fin_one]
      simp [negCartanA]
    | m + 2 =>
      have hdet := det_prepend_tridiag (negCartanA (m + 2)) (-2)
        (by dsimp only [negCartanA]; simp)
        (by dsimp only [negCartanA]; rw [if_neg (by intro e; have := congrArg Fin.val e; dsimp at this; rw [Nat.mod_eq_of_lt (by omega : 1 < m + 2)] at this; omega), if_pos (Or.inl (by dsimp; rw [Nat.mod_eq_of_lt (by omega : 1 < m + 2)]))])
        (by intro j hj; dsimp only [negCartanA]; rw [if_neg (by intro e; subst e; simp at hj), if_neg (by dsimp; omega)])
        (by dsimp only [negCartanA]; rw [if_neg (by intro e; have := congrArg Fin.val e; dsimp at this; rw [Nat.mod_eq_of_lt (by omega : 1 < m + 2)] at this; omega), if_pos (Or.inr (by dsimp; rw [Nat.mod_eq_of_lt (by omega : 1 < m + 2)]))])
        (by intro i hi; dsimp only [negCartanA]; rw [if_neg (by intro e; subst e; simp at hi), if_neg (by dsimp; omega)])
      have hs1 : (negCartanA (m + 2)).submatrix Fin.succ Fin.succ = negCartanA (m + 1) :=
        negCartanA_sub_succ (m + 1)
      have hs2 : (negCartanA (m + 2)).submatrix (Fin.succ ∘ Fin.succ) (Fin.succ ∘ Fin.succ) =
          negCartanA m := by
        calc (negCartanA (m + 2)).submatrix (Fin.succ ∘ Fin.succ) (Fin.succ ∘ Fin.succ)
            = ((negCartanA (m + 2)).submatrix Fin.succ Fin.succ).submatrix Fin.succ Fin.succ := rfl
          _ = (negCartanA (m + 1)).submatrix Fin.succ Fin.succ := by rw [hs1]
          _ = negCartanA m := negCartanA_sub_succ m
      rw [hdet, hs1, hs2, ih (m + 1) (by omega), ih m (by omega)]
      push_cast
      ring

private lemma chainX_sub_succ (n : ℕ) :
    (chainX (n + 1)).submatrix Fin.succ Fin.succ = negCartanA n := by
  ext i j
  simp only [Matrix.submatrix_apply, chainX, negCartanA, Fin.succ_inj, Fin.val_succ]
  by_cases h : i = j
  · subst h; simp
  · rw [if_neg h, if_neg h]; split_ifs <;> omega

private lemma chainX_det (p : ℕ) : (chainX p).det = (-1 : ℤ) ^ p := by
  match p with
  | 0 => simp [Matrix.det_fin_zero]
  | 1 =>
    rw [Matrix.det_fin_one]
    simp [chainX]
  | m + 2 =>
    have hdet := det_prepend_tridiag (chainX (m + 2)) (-1)
      (by dsimp only [chainX]; simp)
      (by dsimp only [chainX]; rw [if_neg (by intro e; have := congrArg Fin.val e; dsimp at this; rw [Nat.mod_eq_of_lt (by omega : 1 < m + 2)] at this; omega), if_pos (Or.inl (by dsimp; rw [Nat.mod_eq_of_lt (by omega : 1 < m + 2)]))])
      (by intro j hj; dsimp only [chainX]; rw [if_neg (by intro e; subst e; simp at hj), if_neg (by dsimp; omega)])
      (by dsimp only [chainX]; rw [if_neg (by intro e; have := congrArg Fin.val e; dsimp at this; rw [Nat.mod_eq_of_lt (by omega : 1 < m + 2)] at this; omega), if_pos (Or.inr (by dsimp; rw [Nat.mod_eq_of_lt (by omega : 1 < m + 2)]))])
      (by intro i hi; dsimp only [chainX]; rw [if_neg (by intro e; subst e; simp at hi), if_neg (by dsimp; omega)])
    have hs1 : (chainX (m + 2)).submatrix Fin.succ Fin.succ = negCartanA (m + 1) :=
      chainX_sub_succ (m + 1)
    have hs2 : (chainX (m + 2)).submatrix (Fin.succ ∘ Fin.succ) (Fin.succ ∘ Fin.succ) =
        negCartanA m := by
      calc (chainX (m + 2)).submatrix (Fin.succ ∘ Fin.succ) (Fin.succ ∘ Fin.succ)
          = ((chainX (m + 2)).submatrix Fin.succ Fin.succ).submatrix Fin.succ Fin.succ := rfl
        _ = (negCartanA (m + 1)).submatrix Fin.succ Fin.succ := by rw [hs1]
        _ = negCartanA m := negCartanA_sub_succ m
    rw [hdet, hs1, hs2, negCartanA_det (m + 1), negCartanA_det m]
    push_cast
    ring

private lemma chainXK_sub_succ (p : ℕ) (k : ℤ) :
    (chainXK p k).submatrix Fin.succ Fin.succ = chainX p := by
  ext i j
  simp only [Matrix.submatrix_apply, chainXK, chainX, Fin.succ_inj, Fin.val_succ]
  by_cases h : i = j
  · subst h
    have he : i.val + 1 = 1 ↔ i.val = 0 := by omega
    simp only [↓reduceIte, Nat.add_eq_zero_iff, one_ne_zero, and_false, he]
  · rw [if_neg h, if_neg h]; split_ifs <;> omega

private lemma chainXK_det (p : ℕ) (k : ℤ) :
    (chainXK p k).det = (-1 : ℤ) ^ p * (k + (p : ℤ)) := by
  match p with
  | 0 =>
    rw [Matrix.det_fin_one]
    simp [chainXK]
  | m + 1 =>
    have hdet := det_prepend_tridiag (chainXK (m + 1) k) k
      (by dsimp only [chainXK]; simp)
      (by dsimp only [chainXK]; rw [if_neg (by intro e; have := congrArg Fin.val e; dsimp at this; rw [Nat.mod_eq_of_lt (by omega : 1 < m + 2)] at this; omega), if_pos (Or.inl (by dsimp; rw [Nat.mod_eq_of_lt (by omega : 1 < m + 2)]))])
      (by intro j hj; dsimp only [chainXK]; rw [if_neg (by intro e; subst e; simp at hj), if_neg (by dsimp; omega)])
      (by dsimp only [chainXK]; rw [if_neg (by intro e; have := congrArg Fin.val e; dsimp at this; rw [Nat.mod_eq_of_lt (by omega : 1 < m + 2)] at this; omega), if_pos (Or.inr (by dsimp; rw [Nat.mod_eq_of_lt (by omega : 1 < m + 2)]))])
      (by intro i hi; dsimp only [chainXK]; rw [if_neg (by intro e; subst e; simp at hi), if_neg (by dsimp; omega)])
    have hs1 : (chainXK (m + 1) k).submatrix Fin.succ Fin.succ = chainX (m + 1) :=
      chainXK_sub_succ (m + 1) k
    have hs2 : (chainXK (m + 1) k).submatrix (Fin.succ ∘ Fin.succ) (Fin.succ ∘ Fin.succ) =
        negCartanA m := by
      calc (chainXK (m + 1) k).submatrix (Fin.succ ∘ Fin.succ) (Fin.succ ∘ Fin.succ)
          = ((chainXK (m + 1) k).submatrix Fin.succ Fin.succ).submatrix Fin.succ Fin.succ := rfl
        _ = (chainX (m + 1)).submatrix Fin.succ Fin.succ := by rw [hs1]
        _ = negCartanA m := chainX_sub_succ m
    rw [hdet, hs1, hs2, chainX_det (m + 1), negCartanA_det m]
    push_cast
    ring

private lemma mulVec_negCartanA {n : ℕ} (x : Fin n → ℤ) (j : Fin n) :
    (negCartanA n).mulVec x j =
      (if h : 0 < j.val then x ⟨j.val - 1, by omega⟩ else 0) -
        2 * x j +
        (if h : j.val + 1 < n then x ⟨j.val + 1, h⟩ else 0) := by
  simp only [Matrix.mulVec, dotProduct, negCartanA]
  have hsplit : ∀ k : Fin n,
      (if j = k then (-2 : ℤ)
       else if j.val + 1 = k.val ∨ k.val + 1 = j.val then 1
       else 0) * x k =
      (if k = j then -2 * x j else 0) +
      (if k.val + 1 = j.val then x k else 0) +
      (if j.val + 1 = k.val then x k else 0) := by
    intro k
    by_cases h1 : k = j
    · subst h1; simp [show ¬(k.val + 1 = k.val) by omega]
    · by_cases h2 : k.val + 1 = j.val
      · have hne : j ≠ k := Ne.symm h1
        have h3 : ¬(j.val + 1 = k.val) := by omega
        simp [h1, hne, h2, h3]
      · by_cases h3 : j.val + 1 = k.val
        · have hne : j ≠ k := Ne.symm h1
          simp [h1, hne, h2, h3]
        · have hne : j ≠ k := Ne.symm h1
          simp [h1, hne, h2, h3]
  simp_rw [hsplit, Finset.sum_add_distrib]
  have hs0 : ∑ k : Fin n, (if k = j then -2 * x j else 0) = -2 * x j := by simp
  have hs1 : ∑ k : Fin n, (if k.val + 1 = j.val then x k else 0) =
      if h : 0 < j.val then x ⟨j.val - 1, by omega⟩ else 0 := by
    split_ifs with h
    · have huniq : ∀ k : Fin n, k.val + 1 = j.val ↔ k = ⟨j.val - 1, by omega⟩ := by
        intro k; simp only [Fin.ext_iff]; omega
      simp_rw [huniq]; simp
    · apply Finset.sum_eq_zero; intro k _
      split_ifs with hk
      · omega
      · rfl
  have hs2 : ∑ k : Fin n, (if j.val + 1 = k.val then x k else 0) =
      if h : j.val + 1 < n then x ⟨j.val + 1, h⟩ else 0 := by
    split_ifs with h
    · have huniq : ∀ k : Fin n, j.val + 1 = k.val ↔ k = ⟨j.val + 1, h⟩ := by
        intro k; simp only [Fin.ext_iff]; omega
      simp_rw [huniq]; simp
    · apply Finset.sum_eq_zero; intro k _
      split_ifs with hk
      · omega
      · rfl
  rw [hs0, hs1, hs2]
  ring

private def cokerHom (n : ℕ) : (Fin n → ℤ) →+ ZMod (n + 1) where
  toFun v := ∑ i : Fin n, ((i.val + 1 : ℕ) : ZMod (n + 1)) * (v i : ZMod (n + 1))
  map_zero' := by simp
  map_add' u v := by
    simp only [Pi.add_apply, Int.cast_add, mul_add, Finset.sum_add_distrib]

private lemma negCartanA_coker (n : ℕ) :
    Nonempty (((Fin n → ℤ) ⧸ LinearMap.range (negCartanA n).mulVecLin) ≃+ ZMod (n + 1)) := by
  have hsurj : Function.Surjective (cokerHom n) := by
    match n with
    | 0 =>
      intro z
      refine ⟨0, ?_⟩
      change (0 : ZMod 1) = z
      fin_cases z; rfl
    | m + 1 =>
      intro z
      refine ⟨Pi.single 0 (z.val : ℤ), ?_⟩
      simp only [cokerHom, AddMonoidHom.coe_mk, ZeroHom.coe_mk]
      rw [Finset.sum_eq_single (0 : Fin (m + 1))]
      · simp
      · intro i _ hi
        simp [Pi.single_eq_of_ne hi]
      · intro h; exact (h (Finset.mem_univ _)).elim
  have hker : (LinearMap.range (negCartanA n).mulVecLin).toAddSubgroup = (cokerHom n).ker := by
    ext v
    simp only [Submodule.mem_toAddSubgroup, LinearMap.mem_range, Matrix.mulVecLin_apply,
      AddMonoidHom.mem_ker]
    constructor
    · rintro ⟨x, rfl⟩
      simp only [cokerHom, AddMonoidHom.coe_mk, ZeroHom.coe_mk, mulVec_negCartanA]
      have hterm : ∀ j : Fin n,
          ((j.val + 1 : ℕ) : ZMod (n + 1)) *
            (((if h : 0 < j.val then x ⟨j.val - 1, by omega⟩ else 0) - 2 * x j +
              (if h : j.val + 1 < n then x ⟨j.val + 1, h⟩ else 0) : ℤ) : ZMod (n + 1)) =
          (if h : 0 < j.val then ((j.val + 1 : ℕ) : ZMod (n + 1)) * (x ⟨j.val - 1, by omega⟩ : ZMod (n + 1)) else 0) -
            2 * ((j.val + 1 : ℕ) : ZMod (n + 1)) * (x j : ZMod (n + 1)) +
            (if h : j.val + 1 < n then ((j.val + 1 : ℕ) : ZMod (n + 1)) * (x ⟨j.val + 1, h⟩ : ZMod (n + 1)) else 0) := by
        intro j
        split_ifs <;> push_cast <;> ring
      simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_sub_distrib]
      have hA : ∑ j : Fin n,
          (if h : 0 < j.val then ((j.val + 1 : ℕ) : ZMod (n + 1)) * (x ⟨j.val - 1, by omega⟩ : ZMod (n + 1)) else 0) =
          ∑ i : Fin n, (if i.val + 1 < n then ((i.val + 2 : ℕ) : ZMod (n + 1)) * (x i : ZMod (n + 1)) else 0) := by
        cases n with
        | zero => simp
        | succ m =>
          rw [Fin.sum_univ_succ, Fin.sum_univ_castSucc]
          rw [dif_neg (by simp : ¬(0 < (0 : Fin (m + 1)).val)), zero_add,
              if_neg (by simp [Fin.val_last] : ¬((Fin.last m).val + 1 < m + 1)), add_zero]
          apply Finset.sum_congr rfl
          intro k _
          have hk : k.val + 1 < m + 1 := Nat.succ_lt_succ k.isLt
          rw [dif_pos (by simp [Fin.val_succ]), if_pos (by simpa [Fin.val_castSucc] using hk)]
          congr 2
      have hB : ∑ j : Fin n,
          (if h : j.val + 1 < n then ((j.val + 1 : ℕ) : ZMod (n + 1)) * (x ⟨j.val + 1, h⟩ : ZMod (n + 1)) else 0) =
          ∑ i : Fin n, (if 0 < i.val then ((i.val : ℕ) : ZMod (n + 1)) * (x i : ZMod (n + 1)) else 0) := by
        cases n with
        | zero => simp
        | succ m =>
          rw [Fin.sum_univ_castSucc, Fin.sum_univ_succ]
          rw [dif_neg (by simp [Fin.val_last] : ¬((Fin.last m).val + 1 < m + 1)), add_zero,
              if_neg (by simp : ¬(0 < (0 : Fin (m + 1)).val)), zero_add]
          apply Finset.sum_congr rfl
          intro k _
          have hk : k.val + 1 < m + 1 := Nat.succ_lt_succ k.isLt
          rw [dif_pos (by simpa [Fin.val_castSucc] using hk), if_pos (by simp [Fin.val_succ])]
          congr 2
      rw [hA, hB]
      rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
      apply Finset.sum_eq_zero
      intro i _
      have hz : ((n + 1 : ℕ) : ZMod (n + 1)) = 0 := ZMod.natCast_self (n + 1)
      by_cases h0 : i.val = 0
      · by_cases h1 : i.val + 1 < n
        · rw [if_pos h1, if_neg (by omega : ¬(0 < i.val)), h0]
          push_cast; ring
        · have hn1 : n = 1 := by omega
          subst hn1
          rw [if_neg h1, if_neg (by omega : ¬(0 < i.val)), h0]
          have h2 : ((2 : ℕ) : ZMod 2) = 0 := by decide
          push_cast
          have h2' : (2 : ZMod 2) = 0 := by simpa using h2
          simp [h2']
      · by_cases h1 : i.val + 1 < n
        · simp only [h1, ite_true, show 0 < i.val by omega]
          push_cast; ring
        · have hi_eq : i.val + 1 = n := by omega
          simp only [h1, ite_false, show 0 < i.val by omega, ite_true]
          have : ((i.val + 2 : ℕ) : ZMod (n + 1)) = 0 := by
            have : i.val + 2 = n + 1 := by omega
            rw [this]; exact hz
          push_cast at this ⊢
          linear_combination -this * (x i : ZMod (n + 1))
    · intro hv
      let y : ℕ → ℤ := fun k => ∑ i : Fin n, if i.val < k then ((k - i.val : ℕ) : ℤ) * v i else 0
      have hyn_mod : ((y n : ℤ) : ZMod (n + 1)) = -(cokerHom n v) := by
        simp only [y, cokerHom, AddMonoidHom.coe_mk, ZeroHom.coe_mk, Int.cast_sum, Int.cast_mul,
          Int.cast_natCast, ← Finset.sum_neg_distrib]
        apply Finset.sum_congr rfl
        intro i _
        have hi : i.val < n := i.isLt
        rw [if_pos hi]
        have hsum0 : ((n - i.val : ℕ) : ZMod (n + 1)) + ((i.val + 1 : ℕ) : ZMod (n + 1)) = 0 := by
          rw [← Nat.cast_add, show n - i.val + (i.val + 1) = n + 1 by omega]
          exact ZMod.natCast_self (n + 1)
        have hneg : ((n - i.val : ℕ) : ZMod (n + 1)) = -((i.val + 1 : ℕ) : ZMod (n + 1)) :=
          eq_neg_of_add_eq_zero_left hsum0
        rw [Int.cast_mul, Int.cast_natCast, hneg]; ring
      rw [hv, neg_zero] at hyn_mod
      have hdvd : ((n + 1 : ℕ) : ℤ) ∣ y n :=
        (ZMod.intCast_zmod_eq_zero_iff_dvd (y n) (n + 1)).mp hyn_mod
      obtain ⟨c, hc⟩ := hdvd
      refine ⟨fun j => y j.val - ((j.val + 1 : ℕ) : ℤ) * c, ?_⟩
      ext j
      rw [mulVec_negCartanA]
      have hleft : (if h : 0 < j.val then y (j.val - 1) - ((j.val - 1 + 1 : ℕ) : ℤ) * c else 0) =
          y (j.val - 1) - (j.val : ℤ) * c := by
        split_ifs with h
        · rw [show j.val - 1 + 1 = j.val by omega]
        · have hj0 : j.val = 0 := by omega
          rw [hj0]
          simp [y]
      have hright : (if h : j.val + 1 < n then y (j.val + 1) - ((j.val + 1 + 1 : ℕ) : ℤ) * c else 0) =
          y (j.val + 1) - ((j.val + 2 : ℕ) : ℤ) * c := by
        split_ifs with h
        · rfl
        · have hjn : j.val + 1 = n := by omega
          rw [hjn, show j.val + 2 = n + 1 by omega, hc]
          ring
      rw [hleft, hright]
      have hy_diff : y (j.val - 1) - 2 * y j.val + y (j.val + 1) = v j := by
        simp only [y, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
        rw [Finset.sum_eq_single j]
        · have h1 : ¬(j.val < j.val - 1) := by omega
          have h2 : ¬(j.val < j.val) := by omega
          have h3 : j.val < j.val + 1 := by omega
          simp [h1, h2, h3]
        · intro i _ hij
          have hne : i.val ≠ j.val := fun h => hij (Fin.ext h)
          by_cases hlt : i.val < j.val
          · have h3 : i.val < j.val + 1 := by omega
            by_cases hlt1 : i.val < j.val - 1
            · rw [if_pos hlt1, if_pos hlt, if_pos h3]
              have hcast : ((j.val - 1 - i.val : ℕ) : ℤ) - 2 * ((j.val - i.val : ℕ) : ℤ) +
                  ((j.val + 1 - i.val : ℕ) : ℤ) = 0 := by omega
              linear_combination hcast * v i
            · rw [if_neg hlt1, if_pos hlt, if_pos h3]
              have hcast : 0 - 2 * ((j.val - i.val : ℕ) : ℤ) +
                  ((j.val + 1 - i.val : ℕ) : ℤ) = 0 := by omega
              linear_combination hcast * v i
          · have h1 : ¬(i.val < j.val - 1) := by omega
            have h3 : ¬(i.val < j.val + 1) := by omega
            simp [h1, hlt, h3]
        · intro h; exact (h (Finset.mem_univ j)).elim
      push_cast
      linarith
  refine ⟨?_⟩
  let toF : ((Fin n → ℤ) ⧸ LinearMap.range (negCartanA n).mulVecLin) →+ ZMod (n + 1) :=
    QuotientAddGroup.lift (LinearMap.range (negCartanA n).mulVecLin).toAddSubgroup (cokerHom n)
      (fun x hx => by
        rw [hker] at hx
        exact AddMonoidHom.mem_ker.mp hx)
  have hbij : Function.Bijective toF := by
    constructor
    · intro a b hab
      obtain ⟨u, rfl⟩ := QuotientAddGroup.mk_surjective a
      obtain ⟨v, rfl⟩ := QuotientAddGroup.mk_surjective b
      have hsub : cokerHom n (u - v) = 0 := by
        rw [map_sub]
        exact sub_eq_zero.mpr hab
      have hmem : u - v ∈ (LinearMap.range (negCartanA n).mulVecLin).toAddSubgroup := by
        rw [hker]; exact AddMonoidHom.mem_ker.mpr hsub
      exact (QuotientAddGroup.eq_iff_sub_mem).mpr hmem
    · intro z
      obtain ⟨u, hu⟩ := hsurj z
      exact ⟨QuotientAddGroup.mk u, hu⟩
  exact AddEquiv.ofBijective toF hbij

end OMA.P_mo_391644

open OMA.P_mo_391644 OMA.S_mo_391644 in
theorem OMA.solution : type_of% @OMA.S_mo_391644.main := by
  refine ⟨negCartanA_det, negCartanA_coker, ?_, chainXK_det, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro p
    refine ⟨chainX_det p, ?_⟩
    rw [chainX_det p, abs_pow, abs_neg, abs_one, one_pow]
  · intro p f₀
    unfold gluedZ; exact (Matrix.det_fin_two _).trans (by simp)
  · intro p f₀ hp
    have hdet : (gluedZ p f₀).det = f₀ * p - 1 := by
      unfold gluedZ; exact (Matrix.det_fin_two _).trans (by simp)
    rw [hdet]
    constructor
    · intro habs
      have hcases : f₀ * p - 1 = 1 ∨ f₀ * p - 1 = -1 := abs_eq (by norm_num) |>.mp habs
      rcases hcases with h1 | hm1
      · have : f₀ * p = 2 := by linarith
        by_cases hf : f₀ ≤ 0 <;> nlinarith
      · have : f₀ * p = 0 := by linarith
        nlinarith
    · rintro rfl; norm_num
  · intro p hp
    have hdet : (gluedZ p (-1)).det = -p - 1 := by
      unfold gluedZ; exact (Matrix.det_fin_two _).trans (by simp)
    rw [hdet]
    intro habs
    have hcases : -p - 1 = 1 ∨ -p - 1 = -1 := abs_eq (by norm_num) |>.mp habs
    rcases hcases with h1 | hm1 <;> linarith
  · intro p hp
    have hdet : (gluedZ p 1).det = p - 1 := by
      unfold gluedZ; exact (Matrix.det_fin_two _).trans (by simp)
    rw [hdet]
    intro habs
    have hcases : p - 1 = 1 ∨ p - 1 = -1 := abs_eq (by norm_num) |>.mp habs
    rcases hcases with h1 | hm1 <;> linarith
  · intro p k
    have hdet : (gluedZK (p : ℤ) 0 k).det = -(k + (p : ℤ)) := by
      unfold gluedZK; exact (Matrix.det_fin_three _).trans (by simp; ring)
    refine ⟨hdet, ?_⟩
    rw [hdet, chainXK_det p k, abs_neg, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
  · intro p k hp hk
    have hdet : (gluedZK (p : ℤ) (-1) k).det = -(k * ((p : ℤ) + 1) + (p : ℤ)) := by
      unfold gluedZK; exact (Matrix.det_fin_three _).trans (by simp; ring)
    rw [hdet, chainXK_det p k, abs_neg, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
    intro habs
    have hcases := abs_eq_abs.mp habs
    have hpz : (3 : ℤ) ≤ (p : ℤ) := by exact_mod_cast hp
    rcases hcases with h1 | h2
    · have : k * (p : ℤ) = 0 := by linarith
      rcases mul_eq_zero.mp this with hk0 | hp0
      · exact hk hk0
      · linarith
    · have heq : k * ((p : ℤ) + 2) = -2 * (p : ℤ) := by linarith
      by_cases hkl : k ≤ -2
      · nlinarith
      · by_cases hkg : -1 ≤ k
        · nlinarith
        · omega
