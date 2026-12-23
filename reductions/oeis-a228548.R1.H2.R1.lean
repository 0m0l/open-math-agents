import OMAReductions.R_oeis_a228548_R1
import Mathlib

/-!
Desnanot–Jacobi condensation reduction for the squarefree unit-collision branch `oeis-a228548.R1.H2`.

For any `(n + 1) × (n + 1)` Hankel matrix `M` of Möbius values (`n ≥ 1`), let:
- `D_n = det(μ(i + j + 1))_{0 ≤ i, j < n}` (the leading `n × n` minor `A.det`),
- `C_n = det(μ(i + j + 2))_{0 ≤ i, j < n}` (the shifted `n × n` minor),
- `F_n = det(μ(i + j + 3))_{0 ≤ i, j < n}` (the trailing `n × n` minor),
- `G_n = det(μ(i + j + 3))_{0 ≤ i, j < n - 1}` (the central `(n - 1) × (n - 1)` minor),
- `E_n = det(M)`.

We prove the unconditional Desnanot–Jacobi identity `D_n * F_n - C_n ^ 2 = E_n * G_n` over `ℤ`
by applying the Jacobi complementary minor identity to `X • 1 - M` over `Polynomial ℤ` (whose
determinant is monic and hence nonzero) and evaluating at `X = 0`.

In `oeis-a228548.R1.H2`, we have `Squarefree (2 * n + 1)` (so `μ (2 * n + 1) ^ 2 = 1`) and
`A.det ≠ 0`. If `N ^ 2 = D_n ^ 2`, then either `N = μ (2 * n + 1) * D_n` (forcing `E_n = 0`
and `C_n ^ 2 = D_n * F_n`) or `N = -μ (2 * n + 1) * D_n` (forcing `E_n = 2 * μ (2 * n + 1) * D_n`,
hence `D_n ∣ E_n`). In both branches, Desnanot–Jacobi forces `D_n ∣ C_n ^ 2`.
-/

namespace OMA.R_oeis_a228548_R1_H2_R1

open scoped ArithmeticFunction.Moebius
open Matrix Finset

private lemma jacobi_two_by_two_mul {R : Type*} [CommRing R] {m : ℕ}
    (B : Matrix (Fin 2 ⊕ Fin m) (Fin 2 ⊕ Fin m) R) :
    (B.adjugate (Sum.inl 0) (Sum.inl 0) * B.adjugate (Sum.inl 1) (Sum.inl 1) -
      B.adjugate (Sum.inl 0) (Sum.inl 1) * B.adjugate (Sum.inl 1) (Sum.inl 0)) * B.det =
      B.det ^ 2 * (B.toBlocks₂₂).det := by
  let J : Matrix (Fin 2 ⊕ Fin m) (Fin 2 ⊕ Fin m) R :=
    Matrix.fromBlocks B.adjugate.toBlocks₁₁ B.adjugate.toBlocks₁₂ 0 1
  have hJdet : J.det =
      B.adjugate (Sum.inl 0) (Sum.inl 0) * B.adjugate (Sum.inl 1) (Sum.inl 1) -
      B.adjugate (Sum.inl 0) (Sum.inl 1) * B.adjugate (Sum.inl 1) (Sum.inl 0) := by
    simp [J, Matrix.det_fin_two, Matrix.toBlocks₁₁]
  have hmul : B.adjugate * B = B.det • (1 : Matrix (Fin 2 ⊕ Fin m) (Fin 2 ⊕ Fin m) R) :=
    Matrix.adjugate_mul B
  have hJB : J * B = Matrix.fromBlocks (B.det • (1 : Matrix (Fin 2) (Fin 2) R)) 0
      B.toBlocks₂₁ B.toBlocks₂₂ := by
    ext i j
    cases i with
    | inl i =>
      have hij := congrFun (congrFun hmul (Sum.inl i)) j
      cases j with
      | inl j =>
        simpa [J, Matrix.mul_apply, Fintype.sum_sum_type, Matrix.fromBlocks_apply₁₁,
          Matrix.fromBlocks_apply₁₂, Matrix.toBlocks₁₁, Matrix.toBlocks₁₂, Matrix.one_apply] using hij
      | inr j =>
        simpa [J, Matrix.mul_apply, Fintype.sum_sum_type, Matrix.fromBlocks_apply₁₁,
          Matrix.fromBlocks_apply₁₂, Matrix.toBlocks₁₁, Matrix.toBlocks₁₂, Matrix.one_apply] using hij
    | inr i =>
      cases j with
      | inl j =>
        simp [J, Matrix.mul_apply, Fintype.sum_sum_type, Matrix.fromBlocks_apply₂₁,
          Matrix.fromBlocks_apply₂₂, Matrix.toBlocks₂₁, Matrix.one_apply]
      | inr j =>
        simp [J, Matrix.mul_apply, Fintype.sum_sum_type, Matrix.fromBlocks_apply₂₁,
          Matrix.fromBlocks_apply₂₂, Matrix.toBlocks₂₂, Matrix.one_apply]
  have hJBdet : (J * B).det = B.det ^ 2 * (B.toBlocks₂₂).det := by
    rw [hJB, Matrix.det_fromBlocks_zero₁₂, Matrix.det_smul, Matrix.det_one, mul_one,
      Fintype.card_fin]
  rw [← hJdet, ← Matrix.det_mul, hJBdet]

private lemma desnanot_jacobi_blocks {m : ℕ}
    (B : Matrix (Fin 2 ⊕ Fin m) (Fin 2 ⊕ Fin m) ℤ) :
    B.adjugate (Sum.inl 0) (Sum.inl 0) * B.adjugate (Sum.inl 1) (Sum.inl 1) -
      B.adjugate (Sum.inl 0) (Sum.inl 1) * B.adjugate (Sum.inl 1) (Sum.inl 0) =
      B.det * (B.toBlocks₂₂).det := by
  let BX : Matrix (Fin 2 ⊕ Fin m) (Fin 2 ⊕ Fin m) (Polynomial ℤ) := B.charmatrix
  have hchar : BX.det = B.charpoly := rfl
  have hne : BX.det ≠ 0 := by
    have hdeg : ∀ (M : Matrix (Fin 2 ⊕ Fin m) (Fin 2 ⊕ Fin m) (Polynomial ℤ)),
        (∀ i, M i i = Polynomial.X - Polynomial.C (B i i)) →
        (∀ i j, i ≠ j → M i j = -Polynomial.C (B i j)) →
        M.det.coeff (m + 2) = 1 := by
      intro M hdiag hoff
      have hcard : Fintype.card (Fin 2 ⊕ Fin m) = m + 2 := by simp; omega
      rw [Matrix.det_apply, Polynomial.finsetSum_coeff]
      rw [Finset.sum_eq_single 1]
      · simp only [Equiv.Perm.sign_one, one_smul, Equiv.Perm.one_apply]
        have hprod : (∏ i, M i i).coeff (m + 2) = 1 := by
          have hm : ∀ i, (M i i).Monic := fun i => by
            rw [hdiag i]; exact Polynomial.monic_X_sub_C _
          have hd : ∀ i, (M i i).natDegree = 1 := fun i => by
            rw [hdiag i]; exact Polynomial.natDegree_X_sub_C _
          have hpm : (∏ i, M i i).Monic := Polynomial.monic_prod_of_monic _ _ fun i _ => hm i
          have hpd : (∏ i, M i i).natDegree = m + 2 := by
            rw [Polynomial.natDegree_prod_of_monic _ _ fun i _ => hm i]
            simp [hd, hcard]
          rw [← hpd]; exact hpm.leadingCoeff
        exact hprod
      · intro σ _ hσ
        have hlt : (∏ i, M (σ i) i).natDegree < m + 2 := by
          have hne_fix : ∃ i, σ i ≠ i := by
            by_contra hall; push Not at hall; exact hσ (Equiv.ext hall)
          rcases hne_fix with ⟨i₀, hi₀⟩
          calc (∏ i, M (σ i) i).natDegree
              ≤ ∑ i, (M (σ i) i).natDegree := Polynomial.natDegree_prod_le _ _
            _ < ∑ _i : Fin 2 ⊕ Fin m, 1 := by
                apply Finset.sum_lt_sum
                · intro i _
                  by_cases hij : σ i = i
                  · rw [hij, hdiag i, Polynomial.natDegree_X_sub_C]
                  · rw [hoff _ _ hij, Polynomial.natDegree_neg, Polynomial.natDegree_C]; omega
                · refine ⟨i₀, Finset.mem_univ _, ?_⟩
                  rw [hoff _ _ hi₀, Polynomial.natDegree_neg, Polynomial.natDegree_C]; omega
            _ = m + 2 := by simp [hcard]
        have hcz : (∏ i, M (σ i) i).coeff (m + 2) = 0 :=
          Polynomial.coeff_eq_zero_of_natDegree_lt hlt
        rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with hs | hs
        · rw [hs, one_smul, hcz]
        · rw [hs]
          simp only [Units.neg_smul, one_smul, Polynomial.coeff_neg, hcz, neg_zero]
      · simp
    intro hz
    have h1 := hdeg BX (fun i => by simp [BX])
      (fun i j hij => by simp [BX, hij])
    rw [hz, Polynomial.coeff_zero] at h1
    omega
  have hmul := jacobi_two_by_two_mul BX
  have hpoly :
      BX.adjugate (Sum.inl 0) (Sum.inl 0) * BX.adjugate (Sum.inl 1) (Sum.inl 1) -
        BX.adjugate (Sum.inl 0) (Sum.inl 1) * BX.adjugate (Sum.inl 1) (Sum.inl 0) =
        BX.det * (BX.toBlocks₂₂).det := by
    apply mul_right_cancel₀ hne
    rw [hmul]
    ring
  let ev : Polynomial ℤ →+* ℤ := Polynomial.evalRingHom 0
  have hevBX : BX.map ev = -B := by
    ext i j
    by_cases h : i = j <;> simp [BX, ev, h]
  have hev := congrArg ev hpoly
  simp only [map_sub, map_mul] at hev
  have hmap_adj : ∀ a b, ev (BX.adjugate a b) = (-B).adjugate a b := by
    intro a b
    have h := congrFun (congrFun (ev.map_adjugate BX) a) b
    simpa [hevBX] using h
  have hmap_det : ev BX.det = (-B).det := by
    have h := ev.map_det BX
    change ev BX.det = (BX.map ev).det at h
    rw [h, hevBX]
  have hmap_22 : ev (BX.toBlocks₂₂).det = ((-B).toBlocks₂₂).det := by
    have h := ev.map_det BX.toBlocks₂₂
    change ev (BX.toBlocks₂₂).det = (BX.toBlocks₂₂.map ev).det at h
    rw [h]
    congr 1
    ext i j
    have := congrFun (congrFun hevBX (Sum.inr i)) (Sum.inr j)
    simpa [Matrix.toBlocks₂₂] using this
  rw [hmap_adj, hmap_adj, hmap_adj, hmap_adj, hmap_det, hmap_22] at hev
  -- Now relate (-B) to B: (-B).adjugate = (-1)^(m+1) • B.adjugate, (-B).det = (-1)^(m+2) * B.det,
  -- ((-B).toBlocks₂₂).det = (-1)^m * (B.toBlocks₂₂).det; both sides carry (-1)^(2m+2) = 1.
  have hneg_adj : (-B).adjugate = ((-1 : ℤ) ^ (m + 1)) • B.adjugate := by
    have hcard : Fintype.card (Fin 2 ⊕ Fin m) = m + 2 := by simp; omega
    have h : (-B) = (-1 : ℤ) • B := by simp
    rw [h, Matrix.adjugate_smul, hcard]
    simp
  have hneg_det : (-B).det = (-1 : ℤ) ^ (m + 2) * B.det := by
    rw [Matrix.det_neg]
    simp [add_comm]
  have hneg_22 : ((-B).toBlocks₂₂).det = (-1 : ℤ) ^ m * (B.toBlocks₂₂).det := by
    have h22 : (-B).toBlocks₂₂ = -(B.toBlocks₂₂) := by ext i j; rfl
    rw [h22, Matrix.det_neg, Fintype.card_fin]
  rw [hneg_adj, hneg_det, hneg_22] at hev
  simp only [Matrix.smul_apply, smul_eq_mul] at hev
  have hsign1 : ((-1 : ℤ) ^ (m + 1)) * ((-1 : ℤ) ^ (m + 1)) = 1 := by
    rw [← pow_add, ← two_mul]
    exact Even.neg_one_pow (even_two_mul _)
  have hsign2 : ((-1 : ℤ) ^ (m + 2)) * ((-1 : ℤ) ^ m) = 1 := by
    rw [← pow_add, show m + 2 + m = 2 * (m + 1) by omega]
    exact Even.neg_one_pow (even_two_mul _)
  calc
    B.adjugate (Sum.inl 0) (Sum.inl 0) * B.adjugate (Sum.inl 1) (Sum.inl 1) -
        B.adjugate (Sum.inl 0) (Sum.inl 1) * B.adjugate (Sum.inl 1) (Sum.inl 0)
      = ((-1 : ℤ) ^ (m + 1) * (-1 : ℤ) ^ (m + 1)) *
          (B.adjugate (Sum.inl 0) (Sum.inl 0) * B.adjugate (Sum.inl 1) (Sum.inl 1) -
            B.adjugate (Sum.inl 0) (Sum.inl 1) * B.adjugate (Sum.inl 1) (Sum.inl 0)) := by
          rw [hsign1, one_mul]
    _ = ((-1 : ℤ) ^ (m + 1) * B.adjugate (Sum.inl 0) (Sum.inl 0)) *
          ((-1 : ℤ) ^ (m + 1) * B.adjugate (Sum.inl 1) (Sum.inl 1)) -
        ((-1 : ℤ) ^ (m + 1) * B.adjugate (Sum.inl 0) (Sum.inl 1)) *
          ((-1 : ℤ) ^ (m + 1) * B.adjugate (Sum.inl 1) (Sum.inl 0)) := by ring
    _ = ((-1 : ℤ) ^ (m + 2) * B.det) * ((-1 : ℤ) ^ m * (B.toBlocks₂₂).det) := hev
    _ = ((-1 : ℤ) ^ (m + 2) * (-1 : ℤ) ^ m) * (B.det * (B.toBlocks₂₂).det) := by ring
    _ = B.det * (B.toBlocks₂₂).det := by rw [hsign2, one_mul]

private lemma hankel_desnanot_jacobi (f : ℕ → ℤ) (n : ℕ) (hn : 1 ≤ n) :
    let E := (Matrix.of fun i j : Fin (n + 1) => f (i.val + j.val + 1)).det
    let D := (Matrix.of fun i j : Fin n => f (i.val + j.val + 1)).det
    let F := (Matrix.of fun i j : Fin n => f (i.val + j.val + 3)).det
    let C := (Matrix.of fun i j : Fin n => f (i.val + j.val + 2)).det
    let G := (Matrix.of fun i j : Fin (n - 1) => f (i.val + j.val + 3)).det
    D * F - C ^ 2 = E * G := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  let M : Matrix (Fin (m + 2)) (Fin (m + 2)) ℤ := Matrix.of fun i j => f (i.val + j.val + 1)
  let e : Fin 2 ⊕ Fin m ≃ Fin (m + 2) :=
    { toFun := fun x => match x with
        | Sum.inl 0 => ⟨0, by omega⟩
        | Sum.inl 1 => ⟨m + 1, by omega⟩
        | Sum.inr i => ⟨i.val + 1, by omega⟩
      invFun := fun k =>
        if h0 : k.val = 0 then Sum.inl 0
        else if hm : k.val = m + 1 then Sum.inl 1
        else Sum.inr ⟨k.val - 1, by omega⟩
      left_inv := by
        intro x
        cases x with
        | inl i => fin_cases i <;> simp
        | inr i =>
          have hi := i.isLt
          simp [show i.val ≠ m by omega]
      right_inv := by
        intro k
        by_cases h0 : k.val = 0
        · ext; simp [h0]
        · by_cases hm : k.val = m + 1
          · ext; simp [hm]
          · ext; simp [h0, hm]; omega }
  let B : Matrix (Fin 2 ⊕ Fin m) (Fin 2 ⊕ Fin m) ℤ := M.submatrix e e
  have hBdet : B.det = M.det := Matrix.det_submatrix_equiv_self e M
  have hG : (B.toBlocks₂₂).det = (Matrix.of fun i j : Fin m => f (i.val + j.val + 3)).det := by
    congr 1
    ext i j
    simp [B, M, e, Matrix.toBlocks₂₂]
    ring_nf
  have hadj_eq_det : ∀ (a b : Fin 2),
      B.adjugate (Sum.inl a) (Sum.inl b) =
        (B.updateRow (Sum.inl b) (Pi.single (Sum.inl a) 1)).det := by
    intro a b
    rw [Matrix.adjugate_apply]
  have hD : B.adjugate (Sum.inl 1) (Sum.inl 1) =
      (Matrix.of fun i j : Fin (m + 1) => f (i.val + j.val + 1)).det := by
    rw [hadj_eq_det 1 1]
    let eD : Fin (m + 1) ⊕ Unit ≃ Fin 2 ⊕ Fin m :=
      { toFun := fun x => match x with
          | Sum.inl k => if hk : k.val = 0 then Sum.inl 0 else Sum.inr ⟨k.val - 1, by omega⟩
          | Sum.inr () => Sum.inl 1
        invFun := fun y => match y with
          | Sum.inl 0 => Sum.inl ⟨0, by omega⟩
          | Sum.inl 1 => Sum.inr ()
          | Sum.inr i => Sum.inl ⟨i.val + 1, by omega⟩
        left_inv := by
          intro x; cases x with
          | inl k =>
            by_cases hk : k.val = 0
            · simp [hk]; ext; exact hk.symm
            · simp [hk]; ext; dsimp; omega
          | inr u => cases u; rfl
        right_inv := by
          intro y; cases y with
          | inl i => fin_cases i <;> simp
          | inr i => simp }
    rw [← Matrix.det_submatrix_equiv_self eD]
    have hblk : (B.updateRow (Sum.inl 1) (Pi.single (Sum.inl 1) 1)).submatrix eD eD =
        Matrix.fromBlocks (Matrix.of fun i j : Fin (m + 1) => f (i.val + j.val + 1))
          (Matrix.of fun i _ => f (i.val + (m + 1) + 1)) 0 1 := by
      ext x y
      cases x with
      | inl i =>
        have hi_ne : eD (Sum.inl i) ≠ Sum.inl 1 := by
          by_cases hi : i = 0 <;> simp [eD, hi]
        cases y with
        | inl j =>
          simp only [Matrix.submatrix_apply, Matrix.updateRow_apply, if_neg hi_ne,
            Matrix.fromBlocks_apply₁₁, Matrix.of_apply]
          by_cases hi : i = 0
          · subst hi
            by_cases hj : j = 0
            · subst hj; simp [eD, B, M, e]
            · have hjpos : 0 < j.val := Nat.pos_of_ne_zero (fun h => hj (Fin.ext h))
              simp [eD, B, M, e, hj]; congr 1; omega
          · have hipos : 0 < i.val := Nat.pos_of_ne_zero (fun h => hi (Fin.ext h))
            by_cases hj : j = 0
            · subst hj; simp [eD, B, M, e, hi]; congr 1; omega
            · have hjpos : 0 < j.val := Nat.pos_of_ne_zero (fun h => hj (Fin.ext h))
              simp [eD, B, M, e, hi, hj]; congr 1; omega
        | inr u =>
          cases u
          simp only [Matrix.submatrix_apply, Matrix.updateRow_apply, if_neg hi_ne,
            Matrix.fromBlocks_apply₁₂, Matrix.of_apply]
          by_cases hi : i = 0
          · subst hi; simp [eD, B, M, e]
          · have hipos : 0 < i.val := Nat.pos_of_ne_zero (fun h => hi (Fin.ext h))
            simp [eD, B, M, e, hi]; congr 1; omega
      | inr u =>
        cases u
        cases y with
        | inl j =>
          by_cases hj : j = 0 <;> simp [eD, hj, Matrix.updateRow_apply]
        | inr v =>
          cases v
          simp [eD, Matrix.updateRow_apply]
    rw [hblk, Matrix.det_fromBlocks_zero₂₁, Matrix.det_one, mul_one]
  have hF : B.adjugate (Sum.inl 0) (Sum.inl 0) =
      (Matrix.of fun i j : Fin (m + 1) => f (i.val + j.val + 3)).det := by
    rw [hadj_eq_det 0 0]
    let eF : Fin (m + 1) ⊕ Unit ≃ Fin 2 ⊕ Fin m :=
      { toFun := fun x => match x with
          | Sum.inl k => if hk : k.val = m then Sum.inl 1 else Sum.inr ⟨k.val, by omega⟩
          | Sum.inr () => Sum.inl 0
        invFun := fun y => match y with
          | Sum.inl 0 => Sum.inr ()
          | Sum.inl 1 => Sum.inl ⟨m, by omega⟩
          | Sum.inr i => Sum.inl ⟨i.val, by omega⟩
        left_inv := by
          intro x; cases x with
          | inl k =>
            by_cases hk : k.val = m
            · simp [hk]; ext; exact hk.symm
            · simp [hk]
          | inr u => cases u; rfl
        right_inv := by
          intro y; cases y with
          | inl i => fin_cases i <;> simp
          | inr i => simp [show i.val ≠ m by omega] }
    rw [← Matrix.det_submatrix_equiv_self eF]
    have hblk : (B.updateRow (Sum.inl 0) (Pi.single (Sum.inl 0) 1)).submatrix eF eF =
        Matrix.fromBlocks (Matrix.of fun i j : Fin (m + 1) => f (i.val + j.val + 3))
          (Matrix.of fun i _ => f (i.val + 2)) 0 1 := by
      ext x y
      cases x with
      | inl i =>
        have hi_ne : eF (Sum.inl i) ≠ Sum.inl 0 := by
          by_cases hi : i.val = m <;> simp [eF, hi]
        cases y with
        | inl j =>
          simp only [Matrix.submatrix_apply, Matrix.updateRow_apply, if_neg hi_ne,
            Matrix.fromBlocks_apply₁₁, Matrix.of_apply]
          by_cases hi : i.val = m <;> by_cases hj : j.val = m <;>
            simp [eF, B, M, e, hi, hj] <;> congr 1 <;> omega
        | inr u =>
          cases u
          simp only [Matrix.submatrix_apply, Matrix.updateRow_apply, if_neg hi_ne,
            Matrix.fromBlocks_apply₁₂, Matrix.of_apply]
          by_cases hi : i.val = m <;>
            simp [eF, B, M, e, hi] <;> congr 1 <;> omega
      | inr u =>
        cases u
        cases y with
        | inl j =>
          by_cases hj : j.val = m <;> simp [eF, hj, Matrix.updateRow_apply]
        | inr v =>
          cases v
          simp [eF, Matrix.updateRow_apply]
    rw [hblk, Matrix.det_fromBlocks_zero₂₁, Matrix.det_one, mul_one]
  have hC_sq : B.adjugate (Sum.inl 0) (Sum.inl 1) * B.adjugate (Sum.inl 1) (Sum.inl 0) =
      (Matrix.of fun i j : Fin (m + 1) => f (i.val + j.val + 2)).det ^ 2 := by
    have hsymm : B.IsSymm := by
      ext x y
      cases x <;> cases y <;> simp [B, M, e, add_comm]
    have hadj_symm : B.adjugate (Sum.inl 1) (Sum.inl 0) = B.adjugate (Sum.inl 0) (Sum.inl 1) := by
      have h := congrFun (congrFun (Matrix.adjugate_transpose B) (Sum.inl 0)) (Sum.inl 1)
      rw [hsymm.eq] at h
      exact h
    rw [hadj_symm, ← pow_two, hadj_eq_det 0 1]
    let eR : Fin (m + 1) ⊕ Unit ≃ Fin 2 ⊕ Fin m :=
      { toFun := fun x => match x with
          | Sum.inl k => if hk : k.val = 0 then Sum.inl 0 else Sum.inr ⟨k.val - 1, by omega⟩
          | Sum.inr () => Sum.inl 1
        invFun := fun y => match y with
          | Sum.inl 0 => Sum.inl ⟨0, by omega⟩
          | Sum.inl 1 => Sum.inr ()
          | Sum.inr i => Sum.inl ⟨i.val + 1, by omega⟩
        left_inv := by
          intro x; cases x with
          | inl k =>
            by_cases hk : k.val = 0
            · simp [hk]; ext; exact hk.symm
            · simp [hk]; ext; dsimp; omega
          | inr u => cases u; rfl
        right_inv := by
          intro y; cases y with
          | inl i => fin_cases i <;> simp
          | inr i => simp }
    let eC : Fin (m + 1) ⊕ Unit ≃ Fin 2 ⊕ Fin m :=
      { toFun := fun x => match x with
          | Sum.inl k => if hk : k.val = m then Sum.inl 1 else Sum.inr ⟨k.val, by omega⟩
          | Sum.inr () => Sum.inl 0
        invFun := fun y => match y with
          | Sum.inl 0 => Sum.inr ()
          | Sum.inl 1 => Sum.inl ⟨m, by omega⟩
          | Sum.inr i => Sum.inl ⟨i.val, by omega⟩
        left_inv := by
          intro x; cases x with
          | inl k =>
            by_cases hk : k.val = m
            · simp [hk]; ext; exact hk.symm
            · simp [hk]
          | inr u => cases u; rfl
        right_inv := by
          intro y; cases y with
          | inl i => fin_cases i <;> simp
          | inr i => simp [show i.val ≠ m by omega] }
    let σ : Equiv.Perm (Fin 2 ⊕ Fin m) := eC.symm.trans eR
    have hdet_perm :
        ((B.updateRow (Sum.inl 1) (Pi.single (Sum.inl 0) 1)).submatrix eR eC).det =
          ((Equiv.Perm.sign σ : ℤˣ) : ℤ) * (B.updateRow (Sum.inl 1) (Pi.single (Sum.inl 0) 1)).det := by
      have h1 : (B.updateRow (Sum.inl 1) (Pi.single (Sum.inl 0) 1)).submatrix eR eC =
          ((B.updateRow (Sum.inl 1) (Pi.single (Sum.inl 0) 1)).submatrix σ id).submatrix eC eC := by
        ext x y
        simp [σ]
      rw [h1, Matrix.det_submatrix_equiv_self eC, Matrix.det_permute]
      rfl
    have hblk : (B.updateRow (Sum.inl 1) (Pi.single (Sum.inl 0) 1)).submatrix eR eC =
        Matrix.fromBlocks (Matrix.of fun i j : Fin (m + 1) => f (i.val + j.val + 2))
          (Matrix.of fun i _ => f (i.val + 1)) 0 1 := by
      ext x y
      cases x with
      | inl i =>
        have hi_ne : eR (Sum.inl i) ≠ Sum.inl 1 := by
          by_cases hi : i = 0 <;> simp [eR, hi]
        cases y with
        | inl j =>
          simp only [Matrix.submatrix_apply, Matrix.updateRow_apply, if_neg hi_ne,
            Matrix.fromBlocks_apply₁₁, Matrix.of_apply]
          by_cases hi : i = 0
          · subst hi
            by_cases hj : j.val = m
            · simp [eR, eC, B, M, e, hj]
            · simp [eR, eC, B, M, e, hj]
          · have hipos : 0 < i.val := Nat.pos_of_ne_zero (fun h => hi (Fin.ext h))
            by_cases hj : j.val = m
            · simp [eR, eC, B, M, e, hi, hj]; congr 1; omega
            · simp [eR, eC, B, M, e, hi, hj]; congr 1; omega
        | inr u =>
          cases u
          simp only [Matrix.submatrix_apply, Matrix.updateRow_apply, if_neg hi_ne,
            Matrix.fromBlocks_apply₁₂, Matrix.of_apply]
          by_cases hi : i = 0
          · subst hi; simp [eR, eC, B, M, e]
          · have hipos : 0 < i.val := Nat.pos_of_ne_zero (fun h => hi (Fin.ext h))
            simp [eR, eC, B, M, e, hi]; congr 1; omega
      | inr u =>
        cases u
        cases y with
        | inl j =>
          by_cases hj : j.val = m <;> simp [eR, eC, hj, Matrix.updateRow_apply]
        | inr v =>
          cases v
          simp [eR, eC, Matrix.updateRow_apply]
    rw [hblk, Matrix.det_fromBlocks_zero₂₁, Matrix.det_one, mul_one] at hdet_perm
    have hsq : (((Equiv.Perm.sign σ : ℤˣ) : ℤ) *
        (B.updateRow (Sum.inl 1) (Pi.single (Sum.inl 0) 1)).det) ^ 2 =
        (B.updateRow (Sum.inl 1) (Pi.single (Sum.inl 0) 1)).det ^ 2 := by
      rw [mul_pow]
      have hs : ((Equiv.Perm.sign σ : ℤˣ) : ℤ) ^ 2 = 1 := by
        rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h]
      rw [hs, one_mul]
    rw [← hsq, ← hdet_perm]
  have hdj := desnanot_jacobi_blocks B
  rw [hF, hD, hC_sq, hBdet, hG] at hdj
  dsimp only
  calc
    (Matrix.of fun i j : Fin (m + 1) => f (i.val + j.val + 1)).det *
        (Matrix.of fun i j : Fin (m + 1) => f (i.val + j.val + 3)).det -
        (Matrix.of fun i j : Fin (m + 1) => f (i.val + j.val + 2)).det ^ 2
      = (Matrix.of fun i j : Fin (m + 1) => f (i.val + j.val + 3)).det *
          (Matrix.of fun i j : Fin (m + 1) => f (i.val + j.val + 1)).det -
          (Matrix.of fun i j : Fin (m + 1) => f (i.val + j.val + 2)).det ^ 2 := by ring
    _ = M.det * (Matrix.of fun i j : Fin m => f (i.val + j.val + 3)).det := hdj

/-- Positive unit-collision branch (`N = μ (2 * n + 1) * A.det`, i.e., `E_n = 0`) carrying
the exact Desnanot–Jacobi divisibility obstruction `A.det ∣ C_n ^ 2`. -/
def H1 : Prop := ∀ n ≥ 32, ∀ b > n + 1,
  let S (k : ℕ) := Matrix.of fun i j : Fin k =>
    if Squarefree (i.val + j.val + 1) then (1 : ZMod 2) else 0
  let A := Matrix.of fun i j : Fin n => μ (i.val + j.val + 1)
  let C := Matrix.of fun i j : Fin n => μ (i.val + j.val + 2)
  let v (i : Fin n) := μ (n + i.val + 1)
  let N : ℤ := ∑ i, (∑ j, v j * A.adjugate j i) * v i
  let d : ZMod 2 := ∑ i, (v i : ZMod 2) * (A.adjugate i i : ZMod 2)
  (S b).det ≠ 0 → (∀ j, n < j → j < b → (S j).det = 0) →
  A.det ≠ 0 → Squarefree (2 * n + 1) → d = (A.det : ZMod 2) →
  A.det ∣ C.det ^ 2 → N ≠ μ (2 * n + 1) * A.det

/-- Negative unit-collision branch (`N = -(μ (2 * n + 1) * A.det)`, i.e., `E_n = 2 * μ (2 * n + 1) * A.det`)
carrying the exact Desnanot–Jacobi divisibility obstruction `A.det ∣ C_n ^ 2`. -/
def H2 : Prop := ∀ n ≥ 32, ∀ b > n + 1,
  let S (k : ℕ) := Matrix.of fun i j : Fin k =>
    if Squarefree (i.val + j.val + 1) then (1 : ZMod 2) else 0
  let A := Matrix.of fun i j : Fin n => μ (i.val + j.val + 1)
  let C := Matrix.of fun i j : Fin n => μ (i.val + j.val + 2)
  let v (i : Fin n) := μ (n + i.val + 1)
  let N : ℤ := ∑ i, (∑ j, v j * A.adjugate j i) * v i
  let d : ZMod 2 := ∑ i, (v i : ZMod 2) * (A.adjugate i i : ZMod 2)
  (S b).det ≠ 0 → (∀ j, n < j → j < b → (S j).det = 0) →
  A.det ≠ 0 → Squarefree (2 * n + 1) → d = (A.det : ZMod 2) →
  A.det ∣ C.det ^ 2 → N ≠ -(μ (2 * n + 1) * A.det)

theorem main : H1 → H2 → OMA.R_oeis_a228548_R1.H2 := by
  intro hpos hneg n hn b hb S A v N d hSb hrun hAdet hsf hd hNsq
  have hborder := OMA.R_oeis_a228548_R1.integer_hankel_border μ n hAdet
  have hmu_sq : μ (2 * n + 1) ^ 2 = 1 :=
    ArithmeticFunction.moebius_sq_eq_one_of_squarefree hsf
  have hsq_eq : (∑ i : Fin n, (∑ j : Fin n, μ (n + j.val + 1) *
      (Matrix.of fun i j : Fin n => μ (i.val + j.val + 1)).adjugate j i) *
      μ (n + i.val + 1)) ^ 2 =
      (μ (2 * n + 1) * (Matrix.of fun i j : Fin n => μ (i.val + j.val + 1)).det) ^ 2 := by
    rw [mul_pow, hmu_sq, one_mul]
    exact hNsq
  have hdj := hankel_desnanot_jacobi μ n (by omega)
  dsimp only at hdj
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq_eq with h1 | h2
  · have hE0 : (Matrix.of fun i j : Fin (n + 1) => μ (i.val + j.val + 1)).det = 0 := by
      rw [hborder, h1, sub_self]
    rw [hE0, zero_mul] at hdj
    have hdvd : (Matrix.of fun i j : Fin n => μ (i.val + j.val + 1)).det ∣
        (Matrix.of fun i j : Fin n => μ (i.val + j.val + 2)).det ^ 2 := by
      refine ⟨(Matrix.of fun i j : Fin n => μ (i.val + j.val + 3)).det, ?_⟩
      linarith
    exact hpos n hn b hb hSb hrun hAdet hsf hd hdvd h1
  · have hE2 : (Matrix.of fun i j : Fin (n + 1) => μ (i.val + j.val + 1)).det =
        2 * μ (2 * n + 1) * (Matrix.of fun i j : Fin n => μ (i.val + j.val + 1)).det := by
      rw [hborder, h2]
      ring
    rw [hE2] at hdj
    have hdvd : (Matrix.of fun i j : Fin n => μ (i.val + j.val + 1)).det ∣
        (Matrix.of fun i j : Fin n => μ (i.val + j.val + 2)).det ^ 2 := by
      refine ⟨(Matrix.of fun i j : Fin n => μ (i.val + j.val + 3)).det -
        2 * μ (2 * n + 1) * (Matrix.of fun i j : Fin (n - 1) => μ (i.val + j.val + 3)).det, ?_⟩
      linarith
    exact hneg n hn b hb hSb hrun hAdet hsf hd hdvd h2

end OMA.R_oeis_a228548_R1_H2_R1
