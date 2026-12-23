import OMAStatements.S_mo_344563

-- Credit: @menelikbaye-digitalmethod

open Polynomial OMA.S_mo_344563

private noncomputable abbrev cusp := imageRing (X^2) (X^4) (X^3)

private theorem square_mem : (X : P)^2 ∈ cusp := Algebra.subset_adjoin (by simp)
private theorem cube_mem : (X : P)^3 ∈ cusp := Algebra.subset_adjoin (by simp)

private theorem cusp_power (n : ℕ) (hn : 2 ≤ n) : (X : P)^n ∈ cusp := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases h : n < 4
    · interval_cases n <;> first | exact square_mem | exact cube_mem
    · have eq : n = (n-2) + 2 := by omega
      rw [show (X : P)^n = X^(n-2) * X^2 from by rw [← pow_add, ← eq]]
      exact cusp.mul_mem (ih (n-2) (by omega) (by omega)) square_mem

private theorem cusp_mem (p : P) : p ∈ cusp ↔ p.coeff 1 = 0 := by
  constructor
  · intro h
    induction h using Algebra.adjoin_induction with
    | mem x hx =>
      rcases hx with h | h | h <;> subst x <;> norm_num [coeff_X_pow]
    | algebraMap c => simp [algebraMap_eq]
    | add x y _ _ hx hy => simp [hx, hy]
    | mul x y _ _ hx hy =>
      simp [coeff_mul, Finset.Nat.sum_antidiagonal_succ, hx, hy]
  · intro h
    rw [p.as_sum_support_C_mul_X_pow]
    apply cusp.sum_mem
    intro i hi
    apply cusp.mul_mem (cusp.algebraMap_mem _)
    by_cases hz : i = 0
    · simp [hz]
    · apply cusp_power
      have hne : i ≠ 1 := fun e => (mem_support_iff.mp hi) (e ▸ h)
      omega

private theorem integral_member {A : Subalgebra ℂ P} {p : P} (h : p ∈ A) : IsIntegral A p :=
  isIntegral_algebraMap (R := A) (A := P) (x := ⟨p,h⟩)

theorem OMA.solution : type_of% @OMA.S_mo_344563.main := by
  refine ⟨X,X,X,X^2,X^4,X^3,?_,?_,?_,?_,?_,?_⟩
  · simp [arc, pow_two]
  · simp [arc]; ring
  · have h : imageRing X X X = ⊤ := by simp [imageRing, adjoin_X]
    rw [h]
    exact ⟨inferInstance, fun p => integral_member (by simp), fun p => ⟨1, by simp, by simp⟩⟩
  · change normalized cusp
    refine ⟨inferInstance, ?_, fun p => ⟨X^2, square_mem, by simp, (cusp_mem _).2 ?_⟩⟩
    · intro p
      have hx : IsIntegral cusp (X : P) := IsIntegral.of_pow (by decide : 0 < 2) (integral_member square_mem)
      induction p using Polynomial.induction_on' with
      | add p q hp hq => exact hp.add hq
      | monomial n c =>
        rw [← C_mul_X_pow_eq_monomial]
        exact (integral_member (cusp.algebraMap_mem c)).mul (hx.pow n)
    · rw [mul_comm, coeff_mul_X_pow']; norm_num
  · have h : imageRing X X X = ⊤ := by simp [imageRing, adjoin_X]
    rw [delta, h]
    change Module.finrank ℂ (P ⧸ (⊤ : Submodule ℂ P)) = 0
    exact Module.finrank_zero_of_subsingleton
  · change Module.finrank ℂ (P ⧸ cusp.toSubmodule) = 1
    have ker : cusp.toSubmodule = (lcoeff ℂ 1).ker := by
      ext p
      exact cusp_mem p
    rw [ker]
    have surj : Function.Surjective (lcoeff ℂ 1) := fun c => ⟨C c * X, by simp [lcoeff_apply]⟩
    simpa using ((lcoeff ℂ 1).quotKerEquivOfSurjective surj).finrank_eq
