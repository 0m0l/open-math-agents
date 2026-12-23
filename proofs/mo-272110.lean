import OMAStatements.S_mo_272110
import Mathlib
-- Credit: @pankajarm
-- ID: mo-272110
-- UTC: 2026-12-22T16:48:07Z
-- Source: a1115f891495e5c1c3ea860d84acdce362a93386
-- Upstream: 45681cd8022b09e8996ae0d842660434de29cded
-- Model: GPT-6

open Polynomial LaurentPolynomial Matrix Module

set_option maxHeartbeats 1600000 in
theorem OMA.solution : type_of% @OMA.S_mo_272110.main := by
  classical
  intro n M hM
  let φ : ℂ[X] →+* ℂ[T;T⁻¹] := toLaurent
  choose k q hq using fun ij : Fin n × Fin n => exists_T_pow (M ij.1 ij.2)
  let m := Finset.univ.sup k
  let P : Matrix (Fin n) (Fin n) ℂ[X] :=
    Matrix.of fun i j => q (i,j) * X ^ (m - k (i,j))
  have hP : P.map φ = (T m : ℂ[T;T⁻¹]) • M := by
    ext i j : 1
    have hl : k (i,j) ≤ m := Finset.le_sup (Finset.mem_univ _)
    change toLaurent (q (i,j) * X ^ (m - k (i,j))) = T m * M i j
    rw [map_mul, hq, toLaurent_X_pow, mul_assoc, ← T_add, ← Nat.cast_add,
      Nat.add_sub_of_le hl, mul_comm]
  have hu : IsUnit (P.map φ) := by
    rw [hP, Matrix.smul_eq_diagonal_mul]
    exact (Matrix.isUnit_diagonal.mpr (Pi.isUnit_iff.mpr fun _ => isUnit_T _)).mul hM
  have hd : P.det ≠ 0 := by
    intro he
    apply ((Matrix.isUnit_iff_isUnit_det _).mp hu).ne_zero
    rw [← RingHom.mapMatrix_apply, ← RingHom.map_det, he, map_zero]
  let b := Pi.basisFun ℂ[X] (Fin n)
  have hi : Function.Injective P.mulVecLin := Matrix.mulVec_injective_of_det_ne_zero hd
  let e := LinearEquiv.ofInjective P.mulVecLin hi
  obtain ⟨c, d, a, ha⟩ := (LinearMap.range P.mulVecLin).exists_smith_normal_form_of_rank_eq b
    (LinearMap.finrank_range_of_inj hi)
  have fac (σ : Equiv.Perm (Fin n)) :
      ∃ A B : Matrix (Fin n) (Fin n) ℂ[X], IsUnit A ∧ IsUnit B ∧
        P = A * diagonal (d ∘ σ) * B := by
    let u := c.reindex σ.symm
    let v := (a.map e.symm).reindex σ.symm
    refine ⟨b.toMatrix u, v.toMatrix b, ?_, ?_, ?_⟩
    · exact ⟨⟨_, _, b.toMatrix_mul_toMatrix_flip u, u.toMatrix_mul_toMatrix_flip b⟩, rfl⟩
    · exact ⟨⟨_, _, v.toMatrix_mul_toMatrix_flip b, b.toMatrix_mul_toMatrix_flip v⟩, rfl⟩
    have key : P * b.toMatrix v = b.toMatrix u * diagonal (d ∘ σ) := by
      ext i j : 1
      rw [Matrix.mul_diagonal]
      have hv : P.mulVecLin (v j) = d (σ j) • u j := by
        change (e (v j)).val = _
        simp [v, u, Basis.coe_reindex, ha]
      simpa [Matrix.mul_apply, b, Basis.toMatrix_apply,
        Matrix.mulVec, dotProduct, mul_comm] using congrFun hv i
    rw [← key, mul_assoc, b.toMatrix_mul_toMatrix_flip, mul_one]
  have units (i : Fin n) : IsUnit (φ (d i)) := by
    obtain ⟨A,B,_,_,hp⟩ := fac (Equiv.refl _)
    rw [hp, Matrix.map_mul, Matrix.map_mul, diagonal_map (map_zero φ)] at hu
    have hh := (IsUnit.mul_iff.mp (IsUnit.mul_iff.mp hu).1).2
    exact (Pi.isUnit_iff.mp (Matrix.isUnit_diagonal.mp hh)) i
  have pow (i : Fin n) : ∃ (l : ℕ) (u : ℂ[X]ˣ), d i = (↑u : ℂ[X]) * X ^ l := by
    obtain ⟨v,hv⟩ := units i
    obtain ⟨r,w,hw⟩ := exists_T_pow (↑v⁻¹ : ℂ[T;T⁻¹])
    have hdv : d i ∣ X ^ r := by
      refine ⟨w, Polynomial.toLaurent_injective ?_⟩
      rw [map_mul, hw, toLaurent_X_pow]
      change T r = φ (d i) * ((↑v⁻¹ : ℂ[T;T⁻¹]) * T r)
      rw [← hv, ← mul_assoc, Units.mul_inv, one_mul]
    obtain ⟨l,_,u,he⟩ := (dvd_prime_pow (prime_X (R := ℂ)) r).mp hdv
    exact ⟨l,u⁻¹, by rw [← he, mul_comm, mul_assoc, Units.mul_inv, mul_one]⟩
  choose l u hu' using pow
  let σ : Equiv.Perm (Fin n) := Fin.revPerm.trans (Tuple.sort l)
  obtain ⟨A,B,hA,hB,hAB⟩ := fac σ
  let D := diagonal (fun i => (↑(u (σ i)) : ℂ[X]))
  have hD : IsUnit D := Matrix.isUnit_diagonal.mpr (Pi.isUnit_iff.mpr fun i => (u (σ i)).isUnit)
  refine ⟨fun i => (l (σ i) : ℤ) - m, A * D, B, ?_, hA.mul hD, hB, ?_⟩
  · intro i j hij
    exact sub_le_sub (Int.ofNat_le.mpr (Tuple.monotone_sort l (Fin.rev_le_rev.mpr hij))) le_rfl
  have split : diagonal (d ∘ σ) = D * diagonal (fun i => (X : ℂ[X]) ^ l (σ i)) := by
    unfold D
    rw [diagonal_mul_diagonal]
    exact congrArg diagonal (funext fun i => hu' (σ i))
  rw [hAB, split, ← mul_assoc, Matrix.map_mul, Matrix.map_mul,
    diagonal_map (map_zero φ)] at hP
  calc
    M = (T (-(m : ℤ)) : ℂ[T;T⁻¹]) • (T m • M) := by
      rw [smul_smul, ← T_add, neg_add_cancel, T_zero, one_smul]
    _ = _ := by
      rw [← hP, ← Matrix.smul_mul, ← Matrix.mul_smul, Matrix.smul_eq_diagonal_mul,
        diagonal_mul_diagonal]
      simp only [φ, toLaurent_X_pow, T_sub, mul_comm (T (-(m : ℤ)) : ℂ[T;T⁻¹])]
