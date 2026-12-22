import OMAStatements.S_mo_212828

namespace OMA.X_mo_212828

open Matrix OMA.S_mo_212828

/-- the eigenvalue of `σ^z` on the spin state `k`. -/
def zi (k : Fin 2) : ℤ := if k = 0 then 1 else -1

/-- the coefficient of the Ising term on `Z`: two-site terms `σ^z_i σ^z_j`, all others zero. -/
def w (Z : Finset (Fin 3)) (σ : Config 3) : ℤ :=
  if Z.card = 2 then ∏ k ∈ Z, zi (σ k) else 0

/-- the all-to-all Ising terms. -/
noncomputable def hI (Z : Finset (Fin 3)) : Op 3 := diagonal (fun σ => ((w Z σ : ℤ) : ℂ))

theorem w_restrict (Z : Finset (Fin 3)) (σ : Config 3) :
    w Z σ = if Z.card = 2 then ∏ k : Z, zi (σ k) else 0 := by
  unfold w
  rw [Finset.prod_coe_sort Z (fun k => zi (σ k))]

theorem supp (Z : Finset (Fin 3)) : SupportedOn Z (hI Z) := by
  refine ⟨fun ρ ρ' => if ρ = ρ' then ((if Z.card = 2 then ∏ k : Z, zi (ρ k) else 0 : ℤ) : ℂ)
    else 0, ?_⟩
  intro σ τ
  unfold hI
  rw [diagonal_apply]
  by_cases hoff : ∀ i, i ∉ Z → σ i = τ i
  · rw [if_pos hoff]
    by_cases hst : σ = τ
    · subst hst
      simp [w_restrict]
    · rw [if_neg hst]
      dsimp only
      rw [if_neg]
      intro hres
      apply hst
      funext i
      by_cases hi : i ∈ Z
      · exact congrFun hres ⟨i, hi⟩
      · exact hoff i hi
  · rw [if_neg hoff, if_neg]
    rintro rfl
    exact hoff (fun _ _ => rfl)

theorem herm (Z : Finset (Fin 3)) : (hI Z).IsHermitian := by
  apply isHermitian_diagonal_of_self_adjoint
  funext σ
  simp

theorem opNorm_ge (v : Config 3 → ℂ) (σ₀ : Config 3) : ‖v σ₀‖ ≤ opNorm (diagonal v) := by
  unfold opNorm
  have h := (Matrix.toEuclideanCLM (n := Config 3) (𝕜 := ℂ) (diagonal v)).le_opNorm
    (PiLp.single 2 σ₀ (1 : ℂ))
  have e1 : Matrix.toEuclideanCLM (n := Config 3) (𝕜 := ℂ) (diagonal v) (PiLp.single 2 σ₀ (1 : ℂ))
      = PiLp.single 2 σ₀ (v σ₀ * 1) := by
    unfold PiLp.single
    rw [toEuclideanCLM_toLp, diagonal_mulVec_single]
  rw [e1, PiLp.norm_single, PiLp.norm_single] at h
  simpa using h

theorem pair_norm (i j : Fin 3) (hij : i < j) : 1 ≤ opNorm (hI {i, j}) := by
  have h := opNorm_ge (fun σ => ((w {i, j} σ : ℤ) : ℂ)) (fun _ => 0)
  have hc : ({i, j} : Finset (Fin 3)).card = 2 := Finset.card_pair (ne_of_lt hij)
  have : w {i, j} (fun _ => 0) = 1 := by
    unfold w
    rw [if_pos hc]
    simp [zi]
  rw [this] at h
  unfold hI
  simpa using h

theorem exp_int_diag (F : Config 3 → ℤ) :
    NormedSpace.exp (diagonal (fun σ => ((F σ : ℤ) : ℂ) * (2 * (Real.pi : ℂ) * Complex.I)))
      = (1 : Op 3) := by
  rw [Matrix.exp_diagonal, Pi.exp_def]
  rw [← diagonal_one]
  congr 1
  funext σ
  rw [← Complex.exp_eq_exp_ℂ]
  exact Complex.exp_int_mul_two_pi_mul_I (F σ)

noncomputable def Htot : Op 3 := ∑ Z, hI Z

theorem Htot_eq : Htot = diagonal (fun σ => ((∑ Z, w Z σ : ℤ) : ℂ)) := by
  unfold Htot hI
  ext σ τ
  rw [Matrix.sum_apply, diagonal_apply]
  by_cases h : σ = τ
  · subst h
    simp
  · simp [h]

theorem exp_one (m : ℤ) (sgn : ℤ) :
    NormedSpace.exp (((sgn : ℂ) * (Complex.I * (((2 * Real.pi * m : ℝ)) : ℂ))) • Htot)
      = (1 : Op 3) := by
  rw [Htot_eq, ← diagonal_smul]
  have := exp_int_diag (fun σ => sgn * m * ∑ Z, w Z σ)
  convert this using 3
  funext σ
  simp only [Pi.smul_apply, smul_eq_mul]
  push_cast
  ring

end OMA.X_mo_212828

open Matrix OMA.S_mo_212828 OMA.X_mo_212828 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_212828.main) := by
  intro hmain
  obtain ⟨X, Y, A, B, -, -, -, hAB, t₀, -, s, hs, hb⟩ := hmain 3 hI (fun Z => ⟨herm Z, supp Z⟩)
    ⟨1, one_pos, 0, le_refl 0, fun i j hij => by simpa using pair_norm i j hij⟩
  set m : ℕ := ⌈t₀⌉₊ + 1 with hm
  have ht : t₀ < 2 * Real.pi * (m : ℝ) := by
    have h1 : t₀ ≤ (⌈t₀⌉₊ : ℝ) := Nat.le_ceil t₀
    have h2 : (1 : ℝ) ≤ 2 * Real.pi := by linarith [Real.pi_gt_three]
    have h3 : (0 : ℝ) ≤ (⌈t₀⌉₊ : ℝ) := Nat.cast_nonneg _
    rw [hm]
    push_cast
    nlinarith
  have key := hb _ ht
  have e1 := exp_one (m : ℤ) 1
  have e2 := exp_one (m : ℤ) (-1)
  have hev : evolve (∑ Z, hI Z) (2 * Real.pi * (m : ℝ)) A = A := by
    unfold evolve
    have f1 : (Complex.I * (((2 * Real.pi * (m : ℝ) : ℝ)) : ℂ)) • (∑ Z, hI Z)
        = (((1 : ℤ) : ℂ) * (Complex.I * (((2 * Real.pi * ((m : ℤ) : ℝ) : ℝ)) : ℂ))) • Htot := by
      unfold Htot
      push_cast
      ring_nf
    have f2 : (-(Complex.I * (((2 * Real.pi * (m : ℝ) : ℝ)) : ℂ))) • (∑ Z, hI Z)
        = ((((-1) : ℤ) : ℂ) * (Complex.I * (((2 * Real.pi * ((m : ℤ) : ℝ) : ℝ)) : ℂ))) • Htot := by
      unfold Htot
      push_cast
      ring_nf
    rw [f1, f2, e1, e2, one_mul, mul_one]
  rw [hev, hAB, sub_self] at key
  unfold opNorm at key
  rw [map_zero, norm_zero] at key
  linarith

