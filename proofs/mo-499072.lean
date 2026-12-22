import OMAStatements.S_mo_499072

open OMA.S_mo_499072

namespace OMA.P_mo_499072

theorem dvd_of_eq_smul {p : ℕ} [Fact p.Prime] {ι : Type} (M N : Matrix ι ι ℤ_[p])
    (h : M = (p : ℤ_[p]) • N) (i j : ι) : (p : ℤ_[p]) ∣ M i j := by
  rw [h, Matrix.smul_apply, smul_eq_mul]
  exact dvd_mul_right _ _

theorem sq_aux {R : Type} [CommRing R] {ι : Type} [Fintype ι] [DecidableEq ι] (c : R)
    (N : Matrix ι ι R) (hN : N * N = 0) :
    (c • (1 : Matrix ι ι R) + N) * (c • 1 + N) = c • (c • 1 + N + N) := by
  simp only [add_mul, mul_add, smul_mul_assoc, mul_smul_comm, one_mul, mul_one, hN,
    smul_add, add_zero]

theorem pow4 {R : Type} [Ring R] (M : R) : M ^ 4 = (M * M) * (M * M) := by
  noncomm_ring

end OMA.P_mo_499072

open OMA.P_mo_499072 in
theorem OMA.solution : type_of% @OMA.S_mo_499072.main := by
  intro p _
  refine ⟨?_, ?_⟩
  · intro n F F' U h
    have hF : F' = (U : Matrix (Fin n) (Fin n) ℤ_[p]) * F * (U⁻¹ : (Matrix (Fin n) (Fin n) ℤ_[p])ˣ) := by
      rw [h, mul_assoc, Units.mul_inv, mul_one]
    rw [hF, Matrix.coe_units_inv, Matrix.charpoly_units_conj]
  · intro A F₀ F₁ V₁
    have hA : A * A = (p : ℤ_[p]) • 1 := by
      ext i j
      fin_cases i <;> fin_cases j <;> simp [A, Matrix.mul_apply, Fin.sum_univ_two]
    have hp1 : ((p : ℤ_[p]) • 1 : Matrix Index Index ℤ_[p]) =
        Matrix.fromBlocks ((p : ℤ_[p]) • 1) 0 0 ((p : ℤ_[p]) • 1) := by
      rw [← Matrix.fromBlocks_one, Matrix.fromBlocks_smul]
      simp
    set N : Matrix Index Index ℤ_[p] := Matrix.fromBlocks 0 (A + A) 0 0 with hNdef
    set N' : Matrix Index Index ℤ_[p] := Matrix.fromBlocks 0 (-(A + A)) 0 0 with hN'def
    have hNN : N * N = 0 := by
      rw [hNdef, Matrix.fromBlocks_multiply]
      simp
    have hNN' : N' * N' = 0 := by
      rw [hN'def, Matrix.fromBlocks_multiply]
      simp
    have h00 : F₀ * F₀ = (p : ℤ_[p]) • 1 := by
      rw [hp1]
      simp only [F₀, Matrix.fromBlocks_multiply, hA]
      simp
    have h11 : F₁ * F₁ = (p : ℤ_[p]) • 1 + N := by
      rw [hp1, hNdef, Matrix.fromBlocks_add]
      simp only [F₁, Matrix.fromBlocks_multiply, hA]
      simp
    have hVV : V₁ * V₁ = (p : ℤ_[p]) • 1 + N' := by
      rw [hp1, hN'def, Matrix.fromBlocks_add]
      simp only [V₁, Matrix.fromBlocks_multiply, hA]
      simp
    have hFV : F₁ * V₁ = (p : ℤ_[p]) • 1 := by
      rw [hp1]
      simp only [F₁, V₁, Matrix.fromBlocks_multiply, hA]
      simp
    have hVF : V₁ * F₁ = (p : ℤ_[p]) • 1 := by
      rw [hp1]
      simp only [F₁, V₁, Matrix.fromBlocks_multiply, hA]
      simp
    refine ⟨⟨h00, h00, 2, fun i j => ?_⟩, ⟨hFV, hVF, 4, fun i j => ⟨?_, ?_⟩⟩, ?_, ?_⟩
    · have := dvd_of_eq_smul (F₀ ^ 2) 1 (by rw [sq, h00]) i j
      exact ⟨this, this⟩
    · exact dvd_of_eq_smul (F₁ ^ 4) _ (by rw [pow4, h11, sq_aux _ _ hNN]) i j
    · exact dvd_of_eq_smul (V₁ ^ 4) _ (by rw [pow4, hVV, sq_aux _ _ hNN']) i j
    · simp only [F₀, F₁, Matrix.charpoly_fromBlocks_zero₂₁]
    · rintro ⟨U, hU⟩
      have h1 : (U : Matrix Index Index ℤ_[p]) * (F₀ * F₀) = F₁ * F₁ * U := by
        rw [← mul_assoc, hU, mul_assoc, hU, mul_assoc]
      rw [h00, h11, add_mul, mul_smul_comm, mul_one, smul_mul_assoc, one_mul,
        left_eq_add] at h1
      have hN0 : N = 0 := by
        have := congrArg (· * ((U⁻¹ : (Matrix Index Index ℤ_[p])ˣ) : Matrix Index Index ℤ_[p])) h1
        simpa [mul_assoc] using this
      have := congrFun (congrFun hN0 (Sum.inl 1)) (Sum.inr 0)
      simp [hNdef, A] at this
