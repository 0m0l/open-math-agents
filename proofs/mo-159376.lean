import OMAStatements.S_mo_159376
import Mathlib

/-!
Proof: with the power basis `x^i` of `A = k[y][x]/(x^n - y)`, `x^(s+i) = y^q x^r` gives
`Tr(x^s) = n y^(s/n)` when `n ∣ s` and `0` otherwise. For `i, j < n` the Gram entry
`Tr(x^(i+j))` is `n` if `i + j = 0`, `n y` if `i + j = n`, and `0` otherwise, so the Gram matrix
is the diagonal matrix `(n, n y, ..., n y)` with rows permuted by `i ↦ -i` in `Fin n`. Its
determinant is `± n^n y^(n-1)`.
-/

open Polynomial

private lemma trace_pow {R A : Type*} [CommRing R] [CommRing A] [Algebra R A] (N : ℕ)
    (hN : 0 < N) (b : Module.Basis (Fin N) R A) (x : A) (y : R) (hb : ∀ i, b i = x ^ (i : ℕ))
    (hx : x ^ N = algebraMap R A y) (s : ℕ) :
    Algebra.trace R A (x ^ s) = if N ∣ s then (N : R) * y ^ (s / N) else 0 := by
  classical
  rw [Algebra.trace_eq_matrix_trace b, Matrix.trace]
  have hd : ∀ i : Fin N, Matrix.diag (Algebra.leftMulMatrix b (x ^ s)) i =
      if N ∣ s then y ^ (s / N) else 0 := by
    intro i
    rw [Matrix.diag, Algebra.leftMulMatrix_eq_repr_mul, hb, ← pow_add,
      ← Nat.div_add_mod (s + i) N, pow_add, pow_mul, hx, ← map_pow,
      show x ^ ((s + i) % N) = b ⟨(s + i) % N, Nat.mod_lt _ hN⟩ from (hb ⟨(s + i) % N, Nat.mod_lt _ hN⟩).symm,
      ← Algebra.smul_def, map_smul, b.repr_self, Finsupp.smul_apply, Finsupp.single_apply]
    by_cases h : N ∣ s
    · obtain ⟨t, rfl⟩ := h
      have h1 : (N * t + i) % N = i := by
        rw [Nat.mul_add_mod, Nat.mod_eq_of_lt i.2]
      have h2 : (N * t + i) / N = t := by
        rw [Nat.mul_add_div hN, Nat.div_eq_of_lt i.2, add_zero]
      have h3 : (⟨(N * t + i) % N, Nat.mod_lt _ hN⟩ : Fin N) = i := Fin.ext h1
      rw [if_pos h3, if_pos (dvd_mul_right N t), h2, Nat.mul_div_cancel_left t hN, smul_eq_mul,
        mul_one]
    · rw [if_neg h]
      have h3 : (⟨(s + i) % N, Nat.mod_lt _ hN⟩ : Fin N) ≠ i := by
        intro heq
        have h4 : (s + i) % N = i := congrArg Fin.val heq
        apply h
        have h5 : s + i ≡ 0 + i [MOD N] := by
          rw [zero_add]
          unfold Nat.ModEq
          rw [h4, Nat.mod_eq_of_lt i.2]
        exact (Nat.modEq_zero_iff_dvd).1 (Nat.ModEq.add_right_cancel' i h5)
      rw [if_neg h3, smul_zero]
  simp only [hd, Finset.sum_const, Finset.card_univ, Fintype.card_fin]
  split_ifs <;> simp [nsmul_eq_mul]

theorem OMA.solution : type_of% @OMA.S_mo_159376.main := by
  intro k _ _ n hn
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  classical
  set f : (Polynomial k)[X] := X ^ (m + 1) - C X with hfdef
  have hf : f.Monic := monic_X_pow_sub_C _ (Nat.succ_ne_zero m)
  have hdeg : f.natDegree = m + 1 := natDegree_X_pow_sub_C
  let b := (AdjoinRoot.powerBasis' hf).basis.reindex (finCongr hdeg)
  have hb : ∀ i : Fin (m + 1), b i = AdjoinRoot.root f ^ (i : ℕ) := by
    intro i
    rw [Module.Basis.reindex_apply, PowerBasis.basis_eq_pow]
    rfl
  have hx : AdjoinRoot.root f ^ (m + 1) = algebraMap (Polynomial k) (AdjoinRoot f) X := by
    have := AdjoinRoot.eval₂_root f
    rw [hfdef, eval₂_sub, eval₂_X_pow, eval₂_C] at this
    rw [AdjoinRoot.algebraMap_eq]
    exact sub_eq_zero.1 this
  have htr := trace_pow (m + 1) (Nat.succ_pos m) b (AdjoinRoot.root f) X hb hx
  let e : Fin (m + 1) → Polynomial k := fun j => ((m + 1 : ℕ) : Polynomial k) *
    (if j = 0 then 1 else X)
  have hM : Algebra.traceMatrix (Polynomial k) (fun i : Fin (m + 1) => AdjoinRoot.root f ^ (i : ℕ))
      = (Matrix.diagonal e).submatrix (Equiv.neg (Fin (m + 1))) id := by
    refine Matrix.ext fun i j => ?_
    rw [Algebra.traceMatrix_apply, Algebra.traceForm_apply, ← pow_add, htr]
    simp only [Matrix.submatrix_apply, Matrix.diagonal_apply, Equiv.neg_apply, id]
    have hi := i.2
    have hj := j.2
    by_cases h0 : (i : ℕ) + j = 0
    · have hi0 : i = 0 := Fin.ext (by rw [Fin.val_zero]; omega)
      have hj0 : j = 0 := Fin.ext (by rw [Fin.val_zero]; omega)
      subst hi0 hj0
      simp [e]
    by_cases h1 : (i : ℕ) + j = m + 1
    · have hneg : -i = j := by
        apply Fin.ext
        rw [Fin.val_neg', Nat.mod_eq_of_lt (by omega)]
        omega
      have hj0 : j ≠ 0 := fun h => by
        rw [h, Fin.val_zero] at h1
        omega
      have hi0 : i ≠ 0 := fun h => by
        rw [h, Fin.val_zero] at h1
        omega
      rw [h1, if_pos (dvd_refl _), Nat.div_self (Nat.succ_pos m), if_pos hneg]
      simp [e, hi0, hj0]
    · have hnd : ¬ (m + 1) ∣ (i : ℕ) + j := by
        rintro ⟨t, ht⟩
        rcases t with _ | _ | t
        · omega
        · omega
        · nlinarith
      have hneg : -i ≠ j := by
        intro h
        have := congrArg Fin.val h
        rw [Fin.val_neg'] at this
        by_cases hi0 : (i : ℕ) = 0
        · rw [hi0, Nat.sub_zero, Nat.mod_self] at this
          omega
        · rw [Nat.mod_eq_of_lt (by omega)] at this
          omega
      rw [if_neg hnd, if_neg hneg]
  rw [hM, Matrix.det_permute, Matrix.det_diagonal, Fin.prod_univ_succ]
  have hprod : ∏ i : Fin m, e i.succ = (((m + 1 : ℕ) : Polynomial k) * X) ^ m := by
    simp [e, Fin.succ_ne_zero]
  rw [hprod]
  have he0 : e 0 = ((m + 1 : ℕ) : Polynomial k) := by simp [e]
  rw [he0]
  have hne : ((m + 1 : ℕ) : k) ^ (m + 1) ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.2 (Nat.succ_ne_zero m))
  rcases Int.units_eq_one_or (Equiv.Perm.sign (Equiv.neg (Fin (m + 1)))) with hs | hs
  · refine ⟨((m + 1 : ℕ) : k) ^ (m + 1), Or.inl rfl, hne, ?_⟩
    rw [hs]
    simp only [Units.val_one, Int.cast_one, one_mul, Nat.add_sub_cancel, map_pow, map_natCast]
    ring
  · refine ⟨-((m + 1 : ℕ) : k) ^ (m + 1), Or.inr rfl, neg_ne_zero.2 hne, ?_⟩
    rw [hs]
    simp only [Units.val_neg, Units.val_one, Int.cast_neg, Int.cast_one, Nat.add_sub_cancel,
      map_neg, map_pow, map_natCast]
    ring
