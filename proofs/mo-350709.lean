import OMAStatements.S_mo_350709

/-!
# Proof of `OMA.S_mo_350709.main`: Arrowhead-adjugate eigenvector-eigenvalue identity

We prove the exact universal identity
`(v j i)^2 * (∏ r ≠ i, (lam i - lam r)) * (∏ k ≠ j, (mu j - mu k))`
`  = (∏ k ≠ j, (lam i - mu k)) * (∏ r ≠ i, (mu j - lam r))`
by pure polynomial linear algebra (zero analysis, zero perturbation, no simplicity assumptions):

1. Assemble the orthogonal matrix `Q` with column `0` equal to `w` and columns `1, ..., n-1`
   equal to `v 0, ..., v (n-2)`. Then `M := Qᵀ * A * Q` is an exact arrowhead matrix with
   `(0,0)` entry `a = wᵀ A w`, border entries `b_k = wᵀ A v_k`, and lower-right block
   `diagonal mu`.
2. Prove by induction on `m` the exact determinant formula for any `(m+1) × (m+1)` arrowhead
   matrix over any commutative ring `R`:
   `det (arrowhead α β δ) = α * ∏ k, δ k - ∑ k, (β k)^2 * ∏ ℓ ≠ k, δ ℓ`.
3. Applying this over `Polynomial ℝ` to `C_mat := X • 1 - M` gives both the characteristic
   polynomial relation (evaluating at `mu j` gives `∏ r, (mu j - lam r) = -b_j^2 ∏ k ≠ j, (mu j - mu k)`)
   and the exact cofactor `p_j(X) := adjugate (X • 1 - M) (j+1) (j+1)`, which satisfies:
   `(X - C (mu j)) * p_j = (∏ r, (X - C (lam r))) + C (b j)^2 * (∏ k ≠ j, (X - C (mu k)))`.
4. By orthogonal similarity of adjugates (`adjugate (Qᵀ D Q) = Qᵀ (adjugate D) Q`) and
   `adjugate_diagonal`, `p_j.eval (lam i) = (v j i)^2 * ∏ r ≠ i, (lam i - lam r)`.
5. Comparing the two evaluations (with integral-domain cancellation of `X - C (lam i)` when
   `lam i = mu j`) yields the exact identity in all cases.
-/

open Matrix Finset Polynomial

namespace OMA.P_mo_350709

/-- An `(m + 1) × (m + 1)` symmetric arrowhead matrix with top-left entry `α`, first row/column
off-diagonal entries `β : Fin m → R`, and remaining diagonal entries `δ : Fin m → R`. -/
private def arrowhead {R : Type*} [CommRing R] {m : ℕ}
    (α : R) (β : Fin m → R) (δ : Fin m → R) : Matrix (Fin (m + 1)) (Fin (m + 1)) R :=
  Matrix.of fun i j =>
    Fin.cases
      (Fin.cases α β j)
      (fun r => Fin.cases (β r) (fun k => if r = k then δ r else 0) j)
      i

private lemma arrowhead_zero_zero {R : Type*} [CommRing R] {m : ℕ}
    (α : R) (β δ : Fin m → R) : arrowhead α β δ 0 0 = α := rfl

private lemma arrowhead_zero_succ {R : Type*} [CommRing R] {m : ℕ}
    (α : R) (β δ : Fin m → R) (k : Fin m) : arrowhead α β δ 0 k.succ = β k := rfl

private lemma arrowhead_succ_zero {R : Type*} [CommRing R] {m : ℕ}
    (α : R) (β δ : Fin m → R) (r : Fin m) : arrowhead α β δ r.succ 0 = β r := rfl

private lemma arrowhead_succ_succ {R : Type*} [CommRing R] {m : ℕ}
    (α : R) (β δ : Fin m → R) (r k : Fin m) :
    arrowhead α β δ r.succ k.succ = if r = k then δ r else 0 := rfl

/-- Exact determinant of any `(m + 1) × (m + 1)` arrowhead matrix over a commutative ring. -/
private lemma det_arrowhead {R : Type*} [CommRing R] :
    ∀ {m : ℕ} (α : R) (β : Fin m → R) (δ : Fin m → R),
      (arrowhead α β δ).det =
        α * (∏ k : Fin m, δ k) - ∑ k : Fin m, (β k) ^ 2 * (∏ ℓ ∈ Finset.univ.erase k, δ ℓ)
  | 0, α, β, δ => by
      simp [arrowhead]
  | m + 1, α, β, δ => by
      set M := arrowhead α β δ
      rw [Matrix.det_succ_row M (Fin.last (m + 1))]
      have hlast_eq : Fin.last (m + 1) = (Fin.last m).succ := rfl
      -- Only j = 0 and j = Fin.last (m + 1) are nonzero in row Fin.last (m + 1)
      have hzero : ∀ j : Fin (m + 2), j ≠ 0 → j ≠ Fin.last (m + 1) →
          (-1 : R) ^ ((Fin.last (m + 1) : ℕ) + (j : ℕ)) * M (Fin.last (m + 1)) j *
            (M.submatrix (Fin.last (m + 1)).succAbove j.succAbove).det = 0 := by
        intro j hj0 hjlast
        obtain ⟨k, rfl⟩ := Fin.exists_succ_eq.mpr hj0
        have hk : Fin.last m ≠ k := by
          intro h; apply hjlast; rw [hlast_eq, h]
        have hM : M (Fin.last (m + 1)) k.succ = 0 := by
          dsimp only [M]; rw [hlast_eq, arrowhead_succ_succ, if_neg hk]
        rw [hM, mul_zero, zero_mul]
      have hpair : ∑ j : Fin (m + 2),
          (-1 : R) ^ ((Fin.last (m + 1) : ℕ) + (j : ℕ)) * M (Fin.last (m + 1)) j *
            (M.submatrix (Fin.last (m + 1)).succAbove j.succAbove).det =
          ((-1 : R) ^ ((Fin.last (m + 1) : ℕ) + ((0 : Fin (m + 2)) : ℕ)) *
            M (Fin.last (m + 1)) 0 *
            (M.submatrix (Fin.last (m + 1)).succAbove (0 : Fin (m + 2)).succAbove).det) +
          ((-1 : R) ^ ((Fin.last (m + 1) : ℕ) + (Fin.last (m + 1) : ℕ)) *
            M (Fin.last (m + 1)) (Fin.last (m + 1)) *
            (M.submatrix (Fin.last (m + 1)).succAbove (Fin.last (m + 1)).succAbove).det) := by
        have hne : (0 : Fin (m + 2)) ≠ Fin.last (m + 1) := by
          intro h; have := congrArg Fin.val h; simp at this
        have hsub : ({(0 : Fin (m + 2)), Fin.last (m + 1)} : Finset (Fin (m + 2))) ⊆ Finset.univ :=
          Finset.subset_univ _
        rw [← Finset.sum_subset hsub (fun j _ hj => by
          simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hj
          exact hzero j hj.1 hj.2)]
        rw [Finset.sum_pair hne]
      rw [hpair]
      -- Compute the j = Fin.last (m + 1) submatrix: it is arrowhead on Fin m
      have hsub_last : M.submatrix (Fin.last (m + 1)).succAbove (Fin.last (m + 1)).succAbove =
          arrowhead α (fun k : Fin m => β k.castSucc) (fun k : Fin m => δ k.castSucc) := by
        ext i j
        simp only [Matrix.submatrix_apply, Fin.succAbove_last]
        refine Fin.cases ?_ (fun r => ?_) i <;> refine Fin.cases ?_ (fun k => ?_) j
        · rfl
        · rfl
        · rfl
        · simp [M, arrowhead_succ_succ]
      -- Compute the j = 0 submatrix determinant by expanding along column Fin.last m
      have hdet_zero : (M.submatrix (Fin.last (m + 1)).succAbove (0 : Fin (m + 2)).succAbove).det =
          (-1 : R) ^ m * β (Fin.last m) * (∏ r : Fin m, δ r.castSucc) := by
        set S := M.submatrix (Fin.last (m + 1)).succAbove (0 : Fin (m + 2)).succAbove
        rw [Matrix.det_succ_column S (Fin.last m)]
        rw [Finset.sum_eq_single (0 : Fin (m + 1))]
        · have hS0 : S 0 (Fin.last m) = β (Fin.last m) := by
            simp only [S, Matrix.submatrix_apply, Fin.succAbove_last, Fin.succAbove_zero]
            rfl
          have hsub0 : S.submatrix (0 : Fin (m + 1)).succAbove (Fin.last m).succAbove =
              Matrix.diagonal (fun r : Fin m => δ r.castSucc) := by
            ext r k
            simp only [S, Matrix.submatrix_apply, Fin.succAbove_zero, Fin.succAbove_last,
              Matrix.diagonal_apply]
            change M r.castSucc.succ k.castSucc.succ = if r = k then δ r.castSucc else 0
            dsimp only [M]
            rw [arrowhead_succ_succ]
            simp [Fin.castSucc_inj]
          rw [hS0, hsub0, Matrix.det_diagonal]
          simp
        · intro i _ hi0
          obtain ⟨r, rfl⟩ := Fin.exists_succ_eq.mpr hi0
          have hSr : S r.succ (Fin.last m) = 0 := by
            simp only [S, Matrix.submatrix_apply, Fin.succAbove_last, Fin.succAbove_zero]
            change M r.castSucc.succ (Fin.last m).succ = 0
            have hne : r.castSucc ≠ Fin.last m := (Fin.castSucc_lt_last r).ne
            dsimp only [M]
            rw [arrowhead_succ_succ, if_neg hne]
          rw [hSr, mul_zero, zero_mul]
        · intro h; exact absurd (Finset.mem_univ _) h
      -- Combine the two terms
      have hM0 : M (Fin.last (m + 1)) 0 = β (Fin.last m) := by
        rw [hlast_eq]; rfl
      have hMlast : M (Fin.last (m + 1)) (Fin.last (m + 1)) = δ (Fin.last m) := by
        dsimp only [M]; rw [hlast_eq, arrowhead_succ_succ, if_pos rfl]
      have hsign0 :
          (-1 : R) ^ ((Fin.last (m + 1) : ℕ) + ((0 : Fin (m + 2)) : ℕ)) * (-1 : R) ^ m = -1 := by
        simp only [Fin.val_last, Fin.val_zero, add_zero, ← pow_add]
        rw [show m + 1 + m = 2 * m + 1 by omega, pow_succ, pow_mul]
        norm_num
      have hsign1 : (-1 : R) ^ ((Fin.last (m + 1) : ℕ) + (Fin.last (m + 1) : ℕ)) = 1 := by
        simp only [Fin.val_last]
        rw [show (m + 1) + (m + 1) = 2 * (m + 1) by omega, pow_mul]
        norm_num
      rw [hsub_last, hdet_zero, hM0, hMlast, hsign1, one_mul,
        det_arrowhead α (fun k : Fin m => β k.castSucc) (fun k : Fin m => δ k.castSucc)]
      have hterm0 : (-1 : R) ^ ((Fin.last (m + 1) : ℕ) + ((0 : Fin (m + 2)) : ℕ)) *
          β (Fin.last m) * ((-1 : R) ^ m * β (Fin.last m) * ∏ r : Fin m, δ r.castSucc) =
          -(β (Fin.last m) ^ 2 * ∏ r : Fin m, δ r.castSucc) := by
        calc (-1 : R) ^ ((Fin.last (m + 1) : ℕ) + ((0 : Fin (m + 2)) : ℕ)) *
              β (Fin.last m) * ((-1 : R) ^ m * β (Fin.last m) * ∏ r : Fin m, δ r.castSucc)
            = ((-1 : R) ^ ((Fin.last (m + 1) : ℕ) + ((0 : Fin (m + 2)) : ℕ)) * (-1 : R) ^ m) *
              (β (Fin.last m) ^ 2 * ∏ r : Fin m, δ r.castSucc) := by ring
          _ = -(β (Fin.last m) ^ 2 * ∏ r : Fin m, δ r.castSucc) := by rw [hsign0]; ring
      rw [hterm0]
      -- Match products and sums on Fin (m + 1)
      have huniv : (Finset.univ : Finset (Fin (m + 1))) =
          insert (Fin.last m) (Finset.univ.image Fin.castSucc) := by
        ext x; simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_image, true_iff]
        exact Fin.lastCases (Or.inl rfl) (fun y => Or.inr ⟨y, trivial, rfl⟩) x
      have hnotmem : Fin.last m ∉ Finset.univ.image Fin.castSucc := by
        simp only [Finset.mem_image, Finset.mem_univ, true_and, not_exists]
        intro y h; exact (Fin.castSucc_lt_last y).ne h
      have hprod_all : ∏ k : Fin (m + 1), δ k = (∏ k : Fin m, δ k.castSucc) * δ (Fin.last m) :=
        Fin.prod_univ_castSucc δ
      have hprod_last : ∏ ℓ ∈ Finset.univ.erase (Fin.last m), δ ℓ = ∏ r : Fin m, δ r.castSucc := by
        rw [huniv, Finset.erase_insert hnotmem,
          Finset.prod_image (fun a _ b _ h => Fin.castSucc_inj.mp h)]
      have hprod_cs : ∀ k : Fin m,
          ∏ ℓ ∈ Finset.univ.erase k.castSucc, δ ℓ =
            (∏ ℓ ∈ Finset.univ.erase k, δ ℓ.castSucc) * δ (Fin.last m) := by
        intro k
        have hne : Fin.last m ≠ k.castSucc := (Fin.castSucc_lt_last k).ne.symm
        rw [huniv, Finset.erase_insert_of_ne hne,
          Finset.prod_insert (fun h => hnotmem (Finset.mem_of_mem_erase h))]
        have himg : (Finset.univ.image Fin.castSucc).erase k.castSucc =
            (Finset.univ.erase k).image Fin.castSucc := by
          ext x
          simp only [Finset.mem_erase, Finset.mem_image, Finset.mem_univ, true_and, and_true]
          constructor
          · rintro ⟨hxne, y, rfl⟩
            exact ⟨y, fun hy => hxne (congrArg Fin.castSucc hy), rfl⟩
          · rintro ⟨y, hyne, rfl⟩
            exact ⟨fun h => hyne (Fin.castSucc_inj.mp h), y, rfl⟩
        rw [himg, Finset.prod_image (fun a _ b _ h => Fin.castSucc_inj.mp h), mul_comm]
      rw [Fin.sum_univ_castSucc, hprod_all, hprod_last]
      simp_rw [hprod_cs]
      rw [mul_sub, Finset.mul_sum]
      have hsum_eq : ∑ k : Fin m, δ (Fin.last m) *
          (β k.castSucc ^ 2 * ∏ ℓ ∈ Finset.univ.erase k, δ ℓ.castSucc) =
          ∑ k : Fin m, β k.castSucc ^ 2 *
            ((∏ ℓ ∈ Finset.univ.erase k, δ ℓ.castSucc) * δ (Fin.last m)) :=
        Finset.sum_congr rfl fun _ _ => by ring
      rw [hsum_eq]
      ring

/-- Adjugate of an orthogonal conjugate `Qᵀ * D * Q` equals `Qᵀ * adjugate D * Q`. -/
private lemma adjugate_conj_orth {R : Type*} [CommRing R] {m : ℕ}
    (Q D : Matrix (Fin m) (Fin m) R) (hQ1 : Qᵀ * Q = 1) (hQ2 : Q * Qᵀ = 1) :
    (Qᵀ * D * Q).adjugate = Qᵀ * D.adjugate * Q := by
  have hdet2 : Q.det * Q.det = 1 := by
    have h := congrArg Matrix.det hQ1
    rw [Matrix.det_mul, Matrix.det_transpose, Matrix.det_one] at h
    exact h
  have hadjQ : Q.adjugate = Q.det • Qᵀ := by
    calc Q.adjugate = Q.adjugate * 1 := (Matrix.mul_one _).symm
      _ = Q.adjugate * (Q * Qᵀ) := by rw [hQ2]
      _ = (Q.adjugate * Q) * Qᵀ := (Matrix.mul_assoc _ _ _).symm
      _ = (Q.det • (1 : Matrix (Fin m) (Fin m) R)) * Qᵀ := by rw [Matrix.adjugate_mul]
      _ = Q.det • Qᵀ := by rw [Matrix.smul_mul, Matrix.one_mul]
  have hadjQt : Qᵀ.adjugate = Q.det • Q := by
    rw [← Matrix.adjugate_transpose, hadjQ, Matrix.transpose_smul, Matrix.transpose_transpose]
  rw [Matrix.adjugate_mul_distrib, Matrix.adjugate_mul_distrib, hadjQ, hadjQt]
  rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_smul, smul_smul, hdet2, one_smul, Matrix.mul_assoc]

/-- Exact cofactor identity for a polynomial arrowhead matrix `X • 1 - arrowhead a b mu`. -/
private lemma arrowhead_cofactor_id {m' : ℕ}
    (a : ℝ) (b mu : Fin (m' + 1) → ℝ) (j : Fin (m' + 1)) :
    let C_mat : Matrix (Fin (m' + 2)) (Fin (m' + 2)) ℝ[X] :=
      arrowhead (X - C a) (fun k => -C (b k)) (fun k => X - C (mu k))
    (X - C (mu j)) * (C_mat.adjugate j.succ j.succ) =
      C_mat.det + C (b j) ^ 2 * (∏ k ∈ Finset.univ.erase j, (X - C (mu k))) := by
  intro C_mat
  have hp_det : C_mat.adjugate j.succ j.succ =
      (C_mat.submatrix j.succ.succAbove j.succ.succAbove).det := by
    rw [Matrix.adjugate_fin_succ_eq_det_submatrix]
    have hsign : (-1 : ℝ[X]) ^ ((j.succ : ℕ) + (j.succ : ℕ)) = 1 := by
      rw [show (j.succ : ℕ) + (j.succ : ℕ) = 2 * (j.succ : ℕ) by omega, pow_mul]
      norm_num
    rw [hsign, one_mul]
  have hsub_arr : C_mat.submatrix j.succ.succAbove j.succ.succAbove =
      arrowhead (X - C a) (fun r : Fin m' => -C (b (j.succAbove r)))
        (fun r : Fin m' => X - C (mu (j.succAbove r))) := by
    ext c1 c2
    simp only [Matrix.submatrix_apply]
    have h0lt : (0 : Fin (m' + 1)).castSucc < j.succ := by
      rw [Fin.castSucc_zero]; exact Fin.succ_pos j
    refine Fin.cases ?_ (fun r => ?_) c1 <;> refine Fin.cases ?_ (fun k => ?_) c2
    · rw [Fin.succAbove_of_castSucc_lt _ _ h0lt]; rfl
    · rw [Fin.succAbove_of_castSucc_lt _ _ h0lt, Fin.succ_succAbove_succ]; rfl
    · rw [Fin.succAbove_of_castSucc_lt _ _ h0lt, Fin.succ_succAbove_succ]; rfl
    · rw [Fin.succ_succAbove_succ, Fin.succ_succAbove_succ]
      simp only [C_mat, arrowhead_succ_succ, Fin.succAbove_right_injective.eq_iff]
  rw [hp_det, hsub_arr, det_arrowhead, det_arrowhead]
  have hprod_j : (X - C (mu j)) * ∏ r : Fin m', (X - C (mu (j.succAbove r))) =
      ∏ k : Fin (m' + 1), (X - C (mu k)) :=
    (Fin.prod_univ_succAbove (fun k : Fin (m' + 1) => X - C (mu k)) j).symm
  have hsum_er : ∀ (g : Fin (m' + 1) → ℝ[X]),
      ∑ r : Fin m', g (j.succAbove r) = ∑ k ∈ Finset.univ.erase j, g k := by
    intro g
    apply add_left_cancel (a := g j)
    rw [← Fin.sum_univ_succAbove g j, Finset.add_sum_erase _ _ (Finset.mem_univ j)]
  have hsum_j : (X - C (mu j)) *
      (∑ r : Fin m', (-C (b (j.succAbove r))) ^ 2 *
        ∏ s ∈ Finset.univ.erase r, (X - C (mu (j.succAbove s)))) =
      ∑ k ∈ Finset.univ.erase j, C (b k) ^ 2 * ∏ ℓ ∈ Finset.univ.erase k, (X - C (mu ℓ)) := by
    rw [Finset.mul_sum]
    have hterm : ∀ r : Fin m',
        (X - C (mu j)) * ((-C (b (j.succAbove r))) ^ 2 *
          ∏ s ∈ Finset.univ.erase r, (X - C (mu (j.succAbove s)))) =
        C (b (j.succAbove r)) ^ 2 * ∏ ℓ ∈ Finset.univ.erase (j.succAbove r), (X - C (mu ℓ)) := by
      intro r
      rw [neg_sq]
      have hprod_rs : (X - C (mu j)) * ∏ s ∈ Finset.univ.erase r, (X - C (mu (j.succAbove s))) =
          ∏ ℓ ∈ Finset.univ.erase (j.succAbove r), (X - C (mu ℓ)) := by
        have himg : Finset.univ.erase (j.succAbove r) =
            insert j ((Finset.univ.erase r).image j.succAbove) := by
          ext x
          simp only [Finset.mem_erase, Finset.mem_univ, and_true, Finset.mem_insert,
            Finset.mem_image]
          constructor
          · intro hx
            by_cases hxj : x = j
            · exact Or.inl hxj
            · right
              obtain ⟨s, rfl⟩ := Fin.exists_succAbove_eq hxj
              exact ⟨s, fun hs => hx (congrArg j.succAbove hs), rfl⟩
          · rintro (hx | ⟨s, hsr, rfl⟩)
            · rw [hx]; exact (Fin.succAbove_ne j r).symm
            · exact fun h => hsr (Fin.succAbove_right_injective h)
        have hnotmem : j ∉ (Finset.univ.erase r).image j.succAbove := by
          simp only [Finset.mem_image, Finset.mem_erase, not_exists, not_and]
          intro s _ h; exact Fin.succAbove_ne j s h
        rw [himg, Finset.prod_insert hnotmem,
          Finset.prod_image (fun a _ b _ h => Fin.succAbove_right_injective h)]
      calc (X - C (mu j)) * (C (b (j.succAbove r)) ^ 2 *
            ∏ s ∈ Finset.univ.erase r, (X - C (mu (j.succAbove s))))
          = C (b (j.succAbove r)) ^ 2 *
            ((X - C (mu j)) * ∏ s ∈ Finset.univ.erase r, (X - C (mu (j.succAbove s)))) := by ring
        _ = _ := by rw [hprod_rs]
    simp_rw [hterm]
    exact hsum_er (fun k => C (b k) ^ 2 * ∏ ℓ ∈ Finset.univ.erase k, (X - C (mu ℓ)))
  have hneg_sum : ∑ k : Fin (m' + 1), (-C (b k)) ^ 2 * ∏ ℓ ∈ Finset.univ.erase k, (X - C (mu ℓ)) =
      ∑ k : Fin (m' + 1), C (b k) ^ 2 * ∏ ℓ ∈ Finset.univ.erase k, (X - C (mu ℓ)) :=
    Finset.sum_congr rfl fun k _ => by rw [neg_sq]
  rw [hneg_sum, mul_sub, ← mul_assoc, mul_comm (X - C (mu j)) (X - C a), mul_assoc, hprod_j, hsum_j]
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j)]
  ring

/-- Given an orthogonal similarity `Qᵀ * diagonal lam * Q = arrowhead a b mu`, derive the exact
eigenvector-eigenvalue identity for column `j.succ` of `Q`. -/
private lemma orth_arrowhead_eig_id {m' : ℕ}
    (lam : Fin (m' + 2) → ℝ) (a : ℝ) (b mu : Fin (m' + 1) → ℝ)
    (Q : Matrix (Fin (m' + 2)) (Fin (m' + 2)) ℝ)
    (hQtQ : Qᵀ * Q = 1) (hQQt : Q * Qᵀ = 1)
    (hM_eq : Qᵀ * Matrix.diagonal lam * Q = arrowhead a b mu)
    (i : Fin (m' + 2)) (j : Fin (m' + 1)) :
    (Q i j.succ) ^ 2 *
        (∏ r ∈ Finset.univ.erase i, (lam i - lam r)) *
        (∏ k ∈ Finset.univ.erase j, (mu j - mu k)) =
      (∏ k ∈ Finset.univ.erase j, (lam i - mu k)) *
        (∏ r ∈ Finset.univ.erase i, (mu j - lam r)) := by
  let Q_P : Matrix (Fin (m' + 2)) (Fin (m' + 2)) ℝ[X] := Q.map Polynomial.C
  let D_P : Matrix (Fin (m' + 2)) (Fin (m' + 2)) ℝ[X] :=
    Matrix.diagonal (fun r : Fin (m' + 2) => X - C (lam r))
  let C_mat : Matrix (Fin (m' + 2)) (Fin (m' + 2)) ℝ[X] :=
    arrowhead (X - C a) (fun k => -C (b k)) (fun k => X - C (mu k))
  have hmap_mul : ∀ (U V : Matrix (Fin (m' + 2)) (Fin (m' + 2)) ℝ),
      U.map Polynomial.C * V.map Polynomial.C = (U * V).map Polynomial.C := by
    intro U V; ext r s
    simp [Matrix.mul_apply, Matrix.map_apply, map_sum, map_mul]
  have hmap_one : (1 : Matrix (Fin (m' + 2)) (Fin (m' + 2)) ℝ).map Polynomial.C = 1 := by
    ext r s; simp only [Matrix.map_apply, Matrix.one_apply]; split_ifs <;> simp
  have hQ_P1 : Q_Pᵀ * Q_P = 1 := by
    change (Q.map Polynomial.C)ᵀ * Q.map Polynomial.C = 1
    rw [← Matrix.transpose_map, hmap_mul, hQtQ, hmap_one]
  have hQ_P2 : Q_P * Q_Pᵀ = 1 := by
    change Q.map Polynomial.C * (Q.map Polynomial.C)ᵀ = 1
    rw [← Matrix.transpose_map, hmap_mul, hQQt, hmap_one]
  have hC_conj : Q_Pᵀ * D_P * Q_P = C_mat := by
    have hA_P : D_P = (X : ℝ[X]) • (1 : Matrix (Fin (m' + 2)) (Fin (m' + 2)) ℝ[X]) -
        (Matrix.diagonal lam).map Polynomial.C := by
      ext r s
      simp only [D_P, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply,
        Matrix.diagonal_apply, Matrix.map_apply, smul_eq_mul]
      split_ifs <;> simp
    have hM_P : Q_Pᵀ * (Matrix.diagonal lam).map Polynomial.C * Q_P =
        (arrowhead a b mu).map Polynomial.C := by
      change (Q.map Polynomial.C)ᵀ * (Matrix.diagonal lam).map Polynomial.C *
        Q.map Polynomial.C = _
      rw [← Matrix.transpose_map, hmap_mul, hmap_mul, hM_eq]
    rw [hA_P, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul,
      Matrix.mul_one, hQ_P1, hM_P]
    ext c1 c2
    simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply, Matrix.map_apply, smul_eq_mul]
    refine Fin.cases ?_ (fun k1 => ?_) c1 <;> refine Fin.cases ?_ (fun k2 => ?_) c2
    · simp [C_mat, arrowhead_zero_zero]
    · rw [if_neg (Fin.succ_ne_zero k2).symm]; simp [C_mat, arrowhead_zero_succ]
    · rw [if_neg (Fin.succ_ne_zero k1)]; simp [C_mat, arrowhead_succ_zero]
    · simp only [C_mat, arrowhead_succ_succ, Fin.succ_inj]
      split_ifs <;> simp
  -- Equation (1): determinant equality
  have hdet_eq : ∏ r : Fin (m' + 2), (X - C (lam r)) = C_mat.det := by
    have hdetD : D_P.det = C_mat.det := by
      rw [← hC_conj, Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose]
      have hdet2 : Q_P.det * Q_P.det = 1 := by
        have h := congrArg Matrix.det hQ_P1
        rw [Matrix.det_mul, Matrix.det_transpose, Matrix.det_one] at h
        exact h
      calc D_P.det = (Q_P.det * Q_P.det) * D_P.det := by rw [hdet2, one_mul]
        _ = Q_P.det * D_P.det * Q_P.det := by ring
    rwa [Matrix.det_diagonal] at hdetD
  have hchar : (∏ r : Fin (m' + 2), (X - C (lam r))) =
      (X - C a) * (∏ k : Fin (m' + 1), (X - C (mu k))) -
      ∑ k : Fin (m' + 1), C (b k) ^ 2 * (∏ ℓ ∈ Finset.univ.erase k, (X - C (mu ℓ))) := by
    rw [hdet_eq, det_arrowhead]
    have hneg : ∑ k : Fin (m' + 1), (-C (b k)) ^ 2 * ∏ ℓ ∈ Finset.univ.erase k, (X - C (mu ℓ)) =
        ∑ k : Fin (m' + 1), C (b k) ^ 2 * ∏ ℓ ∈ Finset.univ.erase k, (X - C (mu ℓ)) :=
      Finset.sum_congr rfl fun k _ => by rw [neg_sq]
    rw [hneg]
  -- Equation (2): evaluate at mu j
  have heq2 : (∏ r : Fin (m' + 2), (mu j - lam r)) =
      -(b j) ^ 2 * (∏ k ∈ Finset.univ.erase j, (mu j - mu k)) := by
    have hev := congrArg (Polynomial.eval (mu j)) hchar
    simp only [Polynomial.eval_prod, Polynomial.eval_sub, Polynomial.eval_mul,
      Polynomial.eval_X, Polynomial.eval_C, Polynomial.eval_finsetSum, Polynomial.eval_pow] at hev
    have hprod0 : ∏ k : Fin (m' + 1), (mu j - mu k) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ j) (sub_self _)
    have hsum_single : ∑ k : Fin (m' + 1), b k ^ 2 * ∏ ℓ ∈ Finset.univ.erase k, (mu j - mu ℓ) =
        b j ^ 2 * ∏ ℓ ∈ Finset.univ.erase j, (mu j - mu ℓ) := by
      refine Finset.sum_eq_single j (fun k _ hkj => ?_) (fun h => absurd (Finset.mem_univ j) h)
      have hp0 : ∏ ℓ ∈ Finset.univ.erase k, (mu j - mu ℓ) = 0 :=
        Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨hkj.symm, Finset.mem_univ j⟩) (sub_self _)
      rw [hp0, mul_zero]
    rw [hprod0, mul_zero, zero_sub, hsum_single] at hev
    linarith
  -- Equation (3): evaluate cofactor p_j at lam i via orthogonal similarity
  let p_j : ℝ[X] := C_mat.adjugate j.succ j.succ
  have heq3 : p_j.eval (lam i) = (Q i j.succ) ^ 2 * ∏ r ∈ Finset.univ.erase i, (lam i - lam r) := by
    have hadj : C_mat.adjugate = Q_Pᵀ * D_P.adjugate * Q_P := by
      rw [← hC_conj]
      exact adjugate_conj_orth Q_P D_P hQ_P1 hQ_P2
    have hp_expr : p_j =
        ∑ r : Fin (m' + 2), C (Q r j.succ) ^ 2 * ∏ s ∈ Finset.univ.erase r, (X - C (lam s)) := by
      change C_mat.adjugate j.succ j.succ = _
      rw [hadj]
      simp only [D_P, Matrix.adjugate_diagonal, Matrix.mul_apply,
        Matrix.transpose_apply, Matrix.diagonal_apply]
      have hcol : ∀ r : Fin (m' + 2), Q_P r j.succ = C (Q r j.succ) := fun _ => rfl
      simp_rw [hcol]
      have hinner : ∀ s : Fin (m' + 2),
          (∑ r : Fin (m' + 2),
            C (Q r j.succ) * if r = s then ∏ t ∈ Finset.univ.erase r, (X - C (lam t)) else 0) =
            C (Q s j.succ) * ∏ t ∈ Finset.univ.erase s, (X - C (lam t)) := by
        intro s
        rw [Finset.sum_eq_single s]
        · simp
        · intro r _ hrs; simp [hrs]
        · intro h; exact absurd (Finset.mem_univ s) h
      simp_rw [hinner]
      refine Finset.sum_congr rfl fun s _ => by ring
    rw [hp_expr]
    simp only [Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_pow,
      Polynomial.eval_C, Polynomial.eval_prod, Polynomial.eval_sub, Polynomial.eval_X]
    refine Finset.sum_eq_single i (fun r _ hri => ?_) (fun h => absurd (Finset.mem_univ i) h)
    have hp0 : ∏ s ∈ Finset.univ.erase r, (lam i - lam s) = 0 :=
      Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨hri.symm, Finset.mem_univ i⟩) (sub_self _)
    rw [hp0, mul_zero]
  -- Equation (4): from arrowhead_cofactor_id
  have heq4 : (X - C (mu j)) * p_j =
      (∏ r : Fin (m' + 2), (X - C (lam r))) +
      C (b j) ^ 2 * (∏ k ∈ Finset.univ.erase j, (X - C (mu k))) := by
    rw [hdet_eq]
    exact arrowhead_cofactor_id a b mu j
  -- Finish in both cases: lam i = mu j and lam i ≠ mu j
  by_cases hlm : lam i = mu j
  · by_cases hprod_mu : ∏ k ∈ Finset.univ.erase j, (mu j - mu k) = 0
    · rw [hprod_mu, mul_zero, hlm, hprod_mu, zero_mul]
    · have hprod_lam0 : ∏ r : Fin (m' + 2), (mu j - lam r) = 0 :=
        Finset.prod_eq_zero (Finset.mem_univ i) (by rw [hlm, sub_self])
      have hbj0 : b j ^ 2 = 0 := by
        rw [hprod_lam0] at heq2
        rcases mul_eq_zero.mp heq2.symm with h1 | h2
        · linarith
        · exact absurd h2 hprod_mu
      have hCbj0 : C (b j) ^ 2 = 0 := by rw [← map_pow, hbj0, map_zero]
      rw [hCbj0, zero_mul, add_zero, ← hlm, ← Finset.mul_prod_erase _ _ (Finset.mem_univ i)] at heq4
      have hp_eq : p_j = ∏ r ∈ Finset.univ.erase i, (X - C (lam r)) :=
        mul_left_cancel₀ (Polynomial.X_sub_C_ne_zero (lam i)) heq4
      have heval : p_j.eval (lam i) = ∏ r ∈ Finset.univ.erase i, (lam i - lam r) := by
        rw [hp_eq]
        simp only [Polynomial.eval_prod, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]
      rw [heq3] at heval
      rw [heval, hlm]
      ring
  · have hev4 := congrArg (Polynomial.eval (lam i)) heq4
    simp only [Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C,
      Polynomial.eval_add, Polynomial.eval_prod, Polynomial.eval_pow] at hev4
    have hprod_lam0 : ∏ r : Fin (m' + 2), (lam i - lam r) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ i) (sub_self _)
    rw [hprod_lam0, zero_add, heq3] at hev4
    have heq2' : (mu j - lam i) * ∏ r ∈ Finset.univ.erase i, (mu j - lam r) =
        -(b j) ^ 2 * ∏ k ∈ Finset.univ.erase j, (mu j - mu k) := by
      rw [Finset.mul_prod_erase _ (fun r => mu j - lam r) (Finset.mem_univ i)]; exact heq2
    apply mul_left_cancel₀ (sub_ne_zero.mpr hlm)
    calc (lam i - mu j) *
          ((Q i j.succ) ^ 2 * (∏ r ∈ Finset.univ.erase i, (lam i - lam r)) *
            (∏ k ∈ Finset.univ.erase j, (mu j - mu k)))
        = ((lam i - mu j) * ((Q i j.succ) ^ 2 * ∏ r ∈ Finset.univ.erase i, (lam i - lam r))) *
            (∏ k ∈ Finset.univ.erase j, (mu j - mu k)) := by ring
      _ = (b j ^ 2 * ∏ k ∈ Finset.univ.erase j, (lam i - mu k)) *
            (∏ k ∈ Finset.univ.erase j, (mu j - mu k)) := by rw [hev4]
      _ = -((-(b j) ^ 2 * ∏ k ∈ Finset.univ.erase j, (mu j - mu k)) *
            (∏ k ∈ Finset.univ.erase j, (lam i - mu k))) := by ring
      _ = -(((mu j - lam i) * ∏ r ∈ Finset.univ.erase i, (mu j - lam r)) *
            (∏ k ∈ Finset.univ.erase j, (lam i - mu k))) := by rw [← heq2']
      _ = (lam i - mu j) *
            ((∏ k ∈ Finset.univ.erase j, (lam i - mu k)) *
              (∏ r ∈ Finset.univ.erase i, (mu j - lam r))) := by ring

/-- Core theorem for `n = m' + 2`. -/
private lemma main_succ_succ (m' : ℕ)
    (lam : Fin (m' + 2) → ℝ) (w : Fin (m' + 2) → ℝ) (hw : dotProduct w w = 1)
    (mu : Fin (m' + 1) → ℝ) (v : Fin (m' + 1) → Fin (m' + 2) → ℝ)
    (hwv : ∀ j : Fin (m' + 1), dotProduct w (v j) = 0)
    (hvv : ∀ j k : Fin (m' + 1), dotProduct (v j) (v k) = if j = k then 1 else 0)
    (heig : ∀ j : Fin (m' + 1),
      ((1 - Matrix.vecMulVec w w) * Matrix.diagonal lam * (1 - Matrix.vecMulVec w w)).mulVec
        (v j) = mu j • v j)
    (i : Fin (m' + 2)) (j : Fin (m' + 1)) :
    (v j i) ^ 2 *
        (∏ r ∈ Finset.univ.erase i, (lam i - lam r)) *
        (∏ k ∈ Finset.univ.erase j, (mu j - mu k)) =
      (∏ k ∈ Finset.univ.erase j, (lam i - mu k)) *
        (∏ r ∈ Finset.univ.erase i, (mu j - lam r)) := by
  set A : Matrix (Fin (m' + 2)) (Fin (m' + 2)) ℝ := Matrix.diagonal lam
  set P : Matrix (Fin (m' + 2)) (Fin (m' + 2)) ℝ := 1 - Matrix.vecMulVec w w
  set Q : Matrix (Fin (m' + 2)) (Fin (m' + 2)) ℝ := fun r c => Fin.cases (w r) (fun k => v k r) c
  have hQtQ : Qᵀ * Q = 1 := by
    ext c1 c2
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply]
    refine Fin.cases ?_ (fun k1 => ?_) c1 <;> refine Fin.cases ?_ (fun k2 => ?_) c2
    · simpa [Q, dotProduct] using hw
    · rw [if_neg (Fin.succ_ne_zero k2).symm]
      simpa [Q, dotProduct] using hwv k2
    · rw [if_neg (Fin.succ_ne_zero k1)]
      have h := hwv k1
      simpa [Q, dotProduct, mul_comm] using h
    · simp only [Fin.succ_inj]
      simpa [Q, dotProduct] using hvv k1 k2
  have hQQt : Q * Qᵀ = 1 := mul_eq_one_comm.mp hQtQ
  have hPv : ∀ k : Fin (m' + 1), P.mulVec (v k) = v k := by
    intro k
    dsimp only [P]
    rw [Matrix.sub_mulVec, Matrix.one_mulVec]
    ext r
    simp only [Pi.sub_apply, Matrix.mulVec, dotProduct, Matrix.vecMulVec_apply]
    have hsum : ∑ s : Fin (m' + 2), w r * w s * v k s = w r * dotProduct w (v k) := by
      simp only [dotProduct, Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ => by ring
    rw [hsum, hwv k, mul_zero, sub_zero]
  set a : ℝ := dotProduct w (A.mulVec w)
  set b : Fin (m' + 1) → ℝ := fun k => dotProduct w (A.mulVec (v k))
  have hM_eq : Qᵀ * Matrix.diagonal lam * Q = arrowhead a b mu := by
    ext c1 c2
    have hentry : (Qᵀ * A * Q) c1 c2 =
        dotProduct (fun r => Q r c1) (A.mulVec (fun r => Q r c2)) := by
      simp only [Matrix.mul_apply, Matrix.transpose_apply, dotProduct, Matrix.mulVec,
        Finset.mul_sum, Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun r _ => by ring
    change (Qᵀ * A * Q) c1 c2 = arrowhead a b mu c1 c2
    rw [hentry]
    refine Fin.cases ?_ (fun k1 => ?_) c1 <;> refine Fin.cases ?_ (fun k2 => ?_) c2
    · rfl
    · rfl
    · simp only [arrowhead_succ_zero, b, Q, Fin.cases_zero, Fin.cases_succ,
        A, Matrix.mulVec_diagonal, dotProduct]
      refine Finset.sum_congr rfl fun r _ => by ring
    · simp only [arrowhead_succ_succ, Q, Fin.cases_succ]
      have hP_symm : Pᵀ = P := by
        ext r s; simp [P, Matrix.one_apply, Matrix.vecMulVec_apply, eq_comm, mul_comm]
      have hvP : Matrix.vecMul (v k1) P = v k1 := by
        rw [← hP_symm, Matrix.vecMul_transpose]; exact hPv k1
      have hstep : dotProduct (v k1) (A.mulVec (v k2)) =
          dotProduct (v k1) ((P * A * P).mulVec (v k2)) := by
        rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hPv k2]
        conv_rhs => rw [Matrix.dotProduct_mulVec, hvP]
      rw [hstep, heig k2, dotProduct_smul, smul_eq_mul, hvv k1 k2]
      split_ifs with h
      · rw [h, mul_one]
      · simp
  exact orth_arrowhead_eig_id lam a b mu Q hQtQ hQQt hM_eq i j

private lemma main_proof :
    ∀ (n : ℕ), 2 ≤ n →
    ∀ (lam : Fin n → ℝ) (w : Fin n → ℝ),
      dotProduct w w = 1 →
    ∀ (mu : Fin (n - 1) → ℝ) (v : Fin (n - 1) → Fin n → ℝ),
      (∀ j : Fin (n - 1), dotProduct w (v j) = 0) →
      (∀ j k : Fin (n - 1), dotProduct (v j) (v k) = if j = k then 1 else 0) →
      (∀ j : Fin (n - 1),
        ((1 - Matrix.vecMulVec w w) * Matrix.diagonal lam * (1 - Matrix.vecMulVec w w)).mulVec
          (v j) = mu j • v j) →
      ∀ (i : Fin n) (j : Fin (n - 1)),
        (v j i) ^ 2 *
            (∏ r ∈ Finset.univ.erase i, (lam i - lam r)) *
            (∏ k ∈ Finset.univ.erase j, (mu j - mu k)) =
          (∏ k ∈ Finset.univ.erase j, (lam i - mu k)) *
            (∏ r ∈ Finset.univ.erase i, (mu j - lam r)) := by
  intro n hn
  obtain ⟨m', rfl⟩ : ∃ m', n = m' + 2 := ⟨n - 2, by omega⟩
  exact main_succ_succ m'

end OMA.P_mo_350709

theorem OMA.solution : type_of% @OMA.S_mo_350709.main :=
  OMA.P_mo_350709.main_proof
