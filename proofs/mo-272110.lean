import OMAStatements.S_mo_272110
import Mathlib
-- Credit: @pankajarm

namespace OMA.X272

open Polynomial LaurentPolynomial Matrix

theorem snf_mat {R : Type*} [CommRing R] [IsDomain R] [IsPrincipalIdealRing R] {n : ℕ}
    (P : Matrix (Fin n) (Fin n) R) (hP : P.det ≠ 0) :
    ∃ (U V : Matrix (Fin n) (Fin n) R) (a : Fin n → R),
      IsUnit U ∧ IsUnit V ∧ P = U * diagonal a * V := by
  let f := Matrix.mulVecLin P
  have hinj : Function.Injective f := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro v hv
    exact Matrix.eq_zero_of_mulVec_eq_zero hP hv
  have h := LinearMap.finrank_range_of_inj hinj
  obtain ⟨b', a, ab', hab⟩ := Submodule.exists_smith_normal_form_of_rank_eq (Pi.basisFun R (Fin n)) h
  let e := LinearEquiv.ofInjective f hinj
  let U := (Pi.basisFun R (Fin n)).toMatrix b'
  let V := LinearMap.toMatrix (Pi.basisFun R (Fin n)) ab' e.toLinearMap
  refine ⟨U, V, a, ?_, ?_, ?_⟩
  · exact (Matrix.isUnit_iff_isUnit_det _).mpr
      (Matrix.isUnit_det_of_right_inverse (Module.Basis.toMatrix_mul_toMatrix_flip _ _))
  · apply (Matrix.isUnit_iff_isUnit_det _).mpr
    apply Matrix.isUnit_det_of_left_inverse (B := LinearMap.toMatrix ab' (Pi.basisFun R (Fin n))
      e.symm.toLinearMap)
    rw [← LinearMap.toMatrix_comp]
    simp
  · ext i j
    rw [Matrix.mul_apply]
    simp only [Matrix.mul_diagonal]
    have hx := ab'.sum_repr (e (Pi.basisFun R (Fin n) j))
    have hx2 := congrArg (fun x : LinearMap.range f => (x : Fin n → R) i) hx
    simp only [Submodule.coe_sum, Submodule.coe_smul, hab, Finset.sum_apply, Pi.smul_apply,
      smul_eq_mul] at hx2
    have hl : ((e (Pi.basisFun R (Fin n) j) : LinearMap.range f) : Fin n → R) i = P i j := by
      simp [e, f, LinearEquiv.ofInjective_apply, Matrix.mulVecLin_apply, Matrix.mulVec_single_one]
    rw [← hl, ← hx2]
    apply Finset.sum_congr rfl
    intro l _
    simp only [U, V, LinearMap.toMatrix_apply, Module.Basis.toMatrix_apply, Pi.basisFun_repr]
    show _ = b' l i * a l * (ab'.repr (e ((Pi.basisFun R (Fin n)) j))) l
    ring

end OMA.X272

namespace OMA.X272

open Polynomial LaurentPolynomial Matrix

theorem clear_denom {n : ℕ} (M : Matrix (Fin n) (Fin n) ℂ[T;T⁻¹]) :
    ∃ N : ℕ, ∃ P : Matrix (Fin n) (Fin n) ℂ[X],
      P.map (toLaurent : ℂ[X] →+* ℂ[T;T⁻¹]) = (T N : ℂ[T;T⁻¹]) • M := by
  have hex := fun i j => LaurentPolynomial.exists_T_pow (M i j)
  choose k f hf using hex
  let N := Finset.univ.sup (fun p : Fin n × Fin n => k p.1 p.2)
  have hk : ∀ i j, k i j ≤ N := fun i j =>
    Finset.le_sup (f := fun p : Fin n × Fin n => k p.1 p.2) (Finset.mem_univ (i, j))
  refine ⟨N, Matrix.of fun i j => f i j * X ^ (N - k i j), ?_⟩
  refine Matrix.ext fun i j => ?_
  simp only [Matrix.map_apply, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul, map_mul, hf,
    Polynomial.toLaurent_X_pow]
  rw [mul_assoc, ← T_add, mul_comm]
  congr 2
  have := hk i j
  push_cast [this]
  ring

theorem assoc_of_unit (p : ℂ[X]) (h : IsUnit (toLaurent p : ℂ[T;T⁻¹])) :
    ∃ e : ℕ, Associated p (X ^ e) := by
  obtain ⟨u, hu⟩ := h
  obtain ⟨k, q, hq⟩ := LaurentPolynomial.exists_T_pow (↑u⁻¹ : ℂ[T;T⁻¹])
  have h1 : toLaurent (p * q) = toLaurent (X ^ k : ℂ[X]) := by
    rw [map_mul, hq, ← hu, Polynomial.toLaurent_X_pow, ← mul_assoc, Units.mul_inv, one_mul]
  have h2 : p ∣ X ^ k := ⟨q, (Polynomial.toLaurent_injective h1).symm⟩
  obtain ⟨i, _, hi⟩ := (dvd_prime_pow Polynomial.prime_X k).mp h2
  exact ⟨i, hi⟩

theorem perm_diag {R : Type*} [CommRing R] {n : ℕ} (σ : Equiv.Perm (Fin n)) (d : Fin n → R) :
    (Matrix.of fun i j => if i = σ j then (1 : R) else 0) * diagonal (d ∘ σ) *
      (Matrix.of fun i j => if σ i = j then (1 : R) else 0) = diagonal d := by
  ext i k
  rw [Matrix.mul_apply]
  simp only [Matrix.mul_diagonal, Matrix.of_apply, Function.comp_apply]
  refine (Equiv.sum_comp σ (fun j => (if i = j then (1 : R) else 0) * d j *
    (if j = k then 1 else 0))).trans ?_
  rw [Matrix.diagonal_apply]
  by_cases h : i = k
  · subst h; simp
  · simp [h]

end OMA.X272

namespace OMA.X272

open Polynomial LaurentPolynomial Matrix

theorem res (n : ℕ) (M : Matrix (Fin n) (Fin n) ℂ[T;T⁻¹]) (hM : IsUnit M) :
    ∃ (lam : Fin n → ℤ) (A B : Matrix (Fin n) (Fin n) ℂ[X]),
      Antitone lam ∧ IsUnit A ∧ IsUnit B ∧
      M = A.map (toLaurent : ℂ[X] →+* ℂ[T;T⁻¹]) *
        Matrix.diagonal (fun i => (T (lam i) : ℂ[T;T⁻¹])) *
        B.map (toLaurent : ℂ[X] →+* ℂ[T;T⁻¹]) := by
  obtain ⟨N, P, hP⟩ := clear_denom M
  have hdet : IsUnit ((toLaurent : ℂ[X] →+* ℂ[T;T⁻¹]) P.det) := by
    rw [RingHom.map_det]
    change IsUnit (P.map (toLaurent : ℂ[X] →+* ℂ[T;T⁻¹])).det
    rw [hP, Matrix.det_smul]
    exact ((isUnit_T _).pow _).mul ((Matrix.isUnit_iff_isUnit_det M).mp hM)
  have hP0 : P.det ≠ 0 := fun h => by
    rw [h, map_zero] at hdet; exact not_isUnit_zero hdet
  obtain ⟨E, hE⟩ := assoc_of_unit _ hdet
  obtain ⟨U, V, a, hU, hV, hPa⟩ := snf_mat P hP0
  have hdvd : ∀ i, a i ∣ X ^ E := fun i => by
    refine dvd_trans ?_ hE.dvd
    rw [hPa, det_mul, det_mul, det_diagonal]
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right
      (Finset.dvd_prod_of_mem _ (Finset.mem_univ i)) _) _
  have hassoc : ∀ i, ∃ e : ℕ, Associated (a i) (X ^ e) := fun i => by
    obtain ⟨e, _, he⟩ := (dvd_prime_pow Polynomial.prime_X E).mp (hdvd i)
    exact ⟨e, he⟩
  choose e he using hassoc
  choose u hu using he
  have ha : diagonal a = diagonal (fun i => (X : ℂ[X]) ^ e i) *
      diagonal (fun i => (((u i)⁻¹ : ℂ[X]ˣ) : ℂ[X])) := by
    rw [diagonal_mul_diagonal]
    congr 1; funext i
    rw [← hu i, mul_assoc, Units.mul_inv, mul_one]
  let g : Fin n → ℤ := fun i => -(e i : ℤ)
  let σ := Tuple.sort g
  have hmono := Tuple.monotone_sort g
  let Q : Matrix (Fin n) (Fin n) ℂ[X] := Matrix.of fun i j => if i = σ j then 1 else 0
  let Q' : Matrix (Fin n) (Fin n) ℂ[X] := Matrix.of fun i j => if σ i = j then 1 else 0
  have hQ : Q * Q' = 1 := by
    have := perm_diag σ (fun _ => (1 : ℂ[X]))
    have h1 : diagonal ((fun _ => (1 : ℂ[X])) ∘ σ) = 1 := Matrix.diagonal_one
    rw [h1, Matrix.mul_one, Matrix.diagonal_one] at this
    exact this
  have hQu : IsUnit Q := (Matrix.isUnit_iff_isUnit_det _).mpr (Matrix.isUnit_det_of_right_inverse hQ)
  have hQ'u : IsUnit Q' :=
    (Matrix.isUnit_iff_isUnit_det _).mpr (Matrix.isUnit_det_of_left_inverse hQ)
  have hDu : IsUnit (diagonal (fun i => (((u i)⁻¹ : ℂ[X]ˣ) : ℂ[X]))) := by
    rw [Matrix.isUnit_diagonal, Pi.isUnit_iff]
    intro i; exact Units.isUnit _
  have hperm := perm_diag σ (fun i => (X : ℂ[X]) ^ e i)
  have hPAB : P = (U * Q) * diagonal (fun i => (X : ℂ[X]) ^ e (σ i)) *
      (Q' * diagonal (fun i => (((u i)⁻¹ : ℂ[X]ˣ) : ℂ[X])) * V) := by
    rw [hPa, ha, ← hperm]
    simp only [Matrix.mul_assoc]
    rfl
  refine ⟨fun i => (e (σ i) : ℤ) - N, U * Q,
    Q' * diagonal (fun i => (((u i)⁻¹ : ℂ[X]ˣ) : ℂ[X])) * V, ?_, hU.mul hQu, (hQ'u.mul hDu).mul hV, ?_⟩
  · intro i j hij
    have h1 : -(e (σ i) : ℤ) ≤ -(e (σ j) : ℤ) := hmono hij
    change (e (σ j) : ℤ) - N ≤ (e (σ i) : ℤ) - N
    omega
  · have hM' : M = (T (-(N : ℤ)) : ℂ[T;T⁻¹]) • P.map (toLaurent : ℂ[X] →+* ℂ[T;T⁻¹]) := by
      rw [hP, smul_smul, ← T_add, neg_add_cancel, T_zero, one_smul]
    have hdg : diagonal (fun i => (T ((e (σ i) : ℤ) - N) : ℂ[T;T⁻¹])) =
        (T (-(N : ℤ)) : ℂ[T;T⁻¹]) • diagonal (fun i => (T (e (σ i) : ℤ) : ℂ[T;T⁻¹])) := by
      rw [← diagonal_smul]
      congr 1; funext i
      rw [Pi.smul_apply, smul_eq_mul, ← T_add]
      congr 1; ring
    rw [hM', hPAB, Matrix.map_mul, Matrix.map_mul, diagonal_map (map_zero _), hdg,
      Matrix.mul_smul, Matrix.smul_mul]
    congr 3
    funext i
    simp [Polynomial.toLaurent_X_pow]

end OMA.X272

theorem OMA.solution : type_of% @OMA.S_mo_272110.main := OMA.X272.res
