import OMAStatements.S_mo_356284
import Mathlib
-- Credit: @pankajarm

namespace OMA.X356284

open Polynomial Matrix OMA.S_mo_356284

theorem ch (K A : Type) [CommRing K] [CommRing A] [Algebra K A]
    (d : Nat) (e : Fin d → A) (c : Fin d → K)
    (v : A) (M : Matrix (Fin d) (Fin d) K)
    (hc : ∑ i : Fin d, c i • e i = 1)
    (hv : ∀ j : Fin d, v * e j = ∑ i : Fin d, M i j • e i) :
    M.charpoly.Monic ∧ Polynomial.aeval v M.charpoly = 0 := by
  refine ⟨Matrix.charpoly_monic M, ?_⟩
  set B : Matrix (Fin d) (Fin d) A := (M.charmatrix).map (aeval v : K[X] →ₐ[K] A)
  have hdet : aeval v M.charpoly = B.det := by
    rw [Matrix.charpoly]
    exact AlgHom.map_det _ _
  have hB : Matrix.vecMul e B = 0 := by
    funext j
    simp only [B, Matrix.vecMul, dotProduct, Matrix.map_apply, Pi.zero_apply]
    have : ∀ i, e i * (aeval v) (M.charmatrix i j) =
        (if i = j then v * e j else 0) - M i j • e i := by
      intro i
      by_cases h : i = j
      · subst h
        simp [Matrix.charmatrix_apply_eq, Algebra.smul_def, mul_sub, mul_comm]
      · simp [h, Algebra.smul_def, mul_comm]
    simp only [this, Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true, hv,
      sub_self]
  have hz : ∀ j, B.det * e j = 0 := by
    intro j
    have h1 := congrFun (congrArg (fun w => Matrix.vecMul w B.adjugate) hB) j
    simp only [Matrix.vecMul_vecMul, Matrix.mul_adjugate, Matrix.zero_vecMul] at h1
    simpa [Matrix.vecMul_smul, Matrix.vecMul_one, mul_comm] using h1
  rw [hdet, ← mul_one B.det, ← hc, Finset.mul_sum]
  apply Finset.sum_eq_zero
  intro i _
  rw [mul_smul_comm, hz, smul_zero]


theorem rowsum {R : Type} [CommRing R] (f : R[X]) (D r N : ℕ) (hf : f.natDegree ≤ D)
    (hN : r + D < N) :
    ∑ j : Fin N, C (if r ≤ j.1 then f.coeff (j.1 - r) else 0) * X ^ j.1 = X ^ r * f := by
  ext k
  rw [Polynomial.finsetSum_coeff, Polynomial.coeff_X_pow_mul']
  simp only [Polynomial.coeff_C_mul_X_pow]
  by_cases hk : k < N
  · rw [Finset.sum_eq_single (⟨k, hk⟩ : Fin N)]
    · simp
    · intro b _ hb
      have : k ≠ b.1 := fun h => hb (Fin.ext h.symm)
      simp [this]
    · simp
  · rw [Finset.sum_eq_zero]
    · split_ifs with h
      · rw [Polynomial.coeff_eq_zero_of_natDegree_lt]; omega
      · rfl
    · intro b _
      have : k ≠ b.1 := by omega
      simp [this]

theorem sylv (R : Type) [CommRing R] (m n : Nat) (hmn : 0 < m + n) (P Q : Polynomial R)
    (hP : P.natDegree ≤ m) (hQ : Q.natDegree ≤ n) :
    ∃ A B : Polynomial R, A * P + B * Q = C (sylvesterResultant m n P Q) := by
  set S := (sylvesterMatrix m n P Q).map (C : R →+* R[X]) with hS
  set w : Fin (m + n) → R[X] := fun j => X ^ j.1
  set g : Fin (m + n) → R[X] := fun k => if k.1 < n then X ^ k.1 * P else X ^ (k.1 - n) * Q
  have hSw : S *ᵥ w = g := by
    funext r
    simp only [Matrix.mulVec, dotProduct, S, w, g, Matrix.map_apply, sylvesterMatrix]
    split_ifs with h
    · rw [← rowsum P m r.1 (m + n) hP (by omega)]
    · rw [← rowsum Q n (r.1 - n) (m + n) hQ (by omega)]
  have hdet : C (sylvesterResultant m n P Q) = S.det := by
    rw [sylvesterResultant]
    exact RingHom.map_det _ _
  have key : S.adjugate *ᵥ g = S.det • w := by
    rw [← hSw, Matrix.mulVec_mulVec, Matrix.adjugate_mul, Matrix.smul_mulVec, Matrix.one_mulVec]
  have k0 := congrFun key ⟨0, hmn⟩
  simp only [Matrix.mulVec, dotProduct, Pi.smul_apply, w, pow_zero, smul_eq_mul, mul_one] at k0
  refine ⟨∑ k : Fin (m + n), if k.1 < n then S.adjugate ⟨0, hmn⟩ k * X ^ k.1 else 0,
    ∑ k : Fin (m + n), if k.1 < n then 0 else S.adjugate ⟨0, hmn⟩ k * X ^ (k.1 - n), ?_⟩
  rw [hdet, ← k0, Finset.sum_mul, Finset.sum_mul, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro k _
  simp only [g]
  split_ifs <;> ring

theorem sylv0 (R : Type) [CommRing R] (m n : Nat) (hmn : 0 < m + n) (P Q : Polynomial R)
    (hP : P.natDegree ≤ m) (hQ : Q.natDegree ≤ n) :
    (∃ A B : Polynomial R, A * P + B * Q = C (sylvesterResultant m n P Q)) ∧
        (∀ (S : Type) [CommRing S] (φ : R →+* S) (y : S),
          P.eval₂ φ y = 0 → Q.eval₂ φ y = 0 → φ (sylvesterResultant m n P Q) = 0) := by
  obtain ⟨A, B, h⟩ := sylv R m n hmn P Q hP hQ
  refine ⟨⟨A, B, h⟩, ?_⟩
  intro S _ φ y h1 h2
  have := congrArg (Polynomial.eval₂ φ y) h
  rw [Polynomial.eval₂_add, Polynomial.eval₂_mul, Polynomial.eval₂_mul, h1, h2,
    Polynomial.eval₂_C] at this
  rw [← this]; ring

theorem clr (D E : Type) [CommRing D] [CommRing E] (ι : D →+* E)
    (d : Nat) (a b : Fin (d + 1) → D) (binv : Fin (d + 1) → E)
    (hb : ∀ j : Fin (d + 1), ι (b j) * binv j = 1) :
    (∀ v : E,
      (clearDenomPoly d a b).eval₂ ι v =
        ι (∏ l : Fin (d + 1), b l) *
          ∑ j : Fin (d + 1), ι (a j) * binv j * v ^ j.1) ∧
    (∀ v : E,
      (∑ j : Fin (d + 1), ι (a j) * binv j * v ^ j.1 = 0) →
      (clearDenomPoly d a b).eval₂ ι v = 0) := by
  have h1 : ∀ v : E, (clearDenomPoly d a b).eval₂ ι v =
        ι (∏ l : Fin (d + 1), b l) *
          ∑ j : Fin (d + 1), ι (a j) * binv j * v ^ j.1 := by
    intro v
    rw [clearDenomPoly, Polynomial.eval₂_finsetSum, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    rw [← Finset.mul_prod_erase Finset.univ b (Finset.mem_univ j)]
    simp only [Polynomial.eval₂_mul, Polynomial.eval₂_C, Polynomial.eval₂_X_pow, map_mul]
    have := hb j
    linear_combination (-1 : E) * (ι (a j) * ι (∏ l ∈ Finset.univ.erase j, b l) * v ^ j.1) * this
  refine ⟨h1, fun v hv => ?_⟩
  rw [h1, hv, mul_zero]

theorem clr2 (D : Type) [CommRing D] [IsDomain D] (d : Nat) (a b : Fin (d + 1) → D)
    (hb : ∀ l : Fin (d + 1), b l ≠ 0) (ha : ∃ k : Fin (d + 1), a k ≠ 0) :
    clearDenomPoly d a b ≠ 0 := by
  obtain ⟨k, hk⟩ := ha
  intro h
  have := congrArg (fun p => Polynomial.coeff p k.1) h
  simp only [clearDenomPoly, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul_X_pow,
    Polynomial.coeff_zero] at this
  rw [Finset.sum_eq_single k] at this
  · simp only [if_true] at this
    exact mul_ne_zero hk (Finset.prod_ne_zero_iff.mpr fun l _ => hb l) this
  · intro j _ hj
    have : k.1 ≠ j.1 := fun h => hj (Fin.ext h).symm
    simp [this]
  · simp

theorem s4 (R : Type) [CommRing R] (v₁ v₂ w : R) :
    sylvesterResultant 2 2
      (X ^ 2 + C v₁ * X + C v₂)
      (X ^ 2 - C (v₂ + w)) =
      4 * v₂ ^ 2 + (4 * w - v₁ ^ 2) * v₂ + (w ^ 2 - v₁ ^ 2 * w) := by
  rw [sylvesterResultant, Matrix.det_succ_row_zero]
  simp [Fin.sum_univ_succ, Matrix.det_succ_row_zero, sylvesterMatrix, Fin.succAbove,
    Polynomial.coeff_X, Polynomial.coeff_C, Polynomial.coeff_X_pow]
  ring

theorem s5 (R : Type) [CommRing R] (v₁ v₂ v₃ w : R)
    (h1 : v₃ ^ 2 + v₁ * v₃ + v₂ = 0) (h2 : v₃ ^ 2 - v₂ = w) :
    4 * v₂ ^ 2 + (4 * w - v₁ ^ 2) * v₂ + (w ^ 2 - v₁ ^ 2 * w) = 0 := by
  linear_combination (v₃ ^ 2 + v₂ - v₁ * v₃) * h1 - (w + v₃ ^ 2 - v₂ + 4 * v₂ - v₁ ^ 2) * h2

end OMA.X356284

theorem OMA.solution : type_of% @OMA.S_mo_356284.main :=
  ⟨OMA.X356284.ch, fun R _ m n h P Q hP hQ => OMA.X356284.sylv0 R m n h P Q hP hQ,
    fun D E _ _ ι d a b binv hb => OMA.X356284.clr D E ι d a b binv hb,
    fun D _ _ d a b hb ha => OMA.X356284.clr2 D d a b hb ha,
    OMA.X356284.s4, OMA.X356284.s5⟩
