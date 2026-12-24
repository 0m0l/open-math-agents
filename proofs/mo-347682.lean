import OMAStatements.S_mo_347682

-- Credit: @mjkang-estrella

namespace OMA.P_mo_347682

open Matrix in
/-- `|SL₂(F)| · |Fˣ| = |GL₂(F)|`, via the determinant map `GL₂(F) → Fˣ`. -/
lemma cardSL_mul (F : Type) [Field F] [Fintype F] :
    Nat.card (SpecialLinearGroup (Fin 2) F) * Nat.card Fˣ = Nat.card (GL (Fin 2) F) := by
  classical
  have hrange : (SpecialLinearGroup.toGL : SpecialLinearGroup (Fin 2) F →* GL (Fin 2) F).range =
      (GeneralLinearGroup.det : GL (Fin 2) F →* Fˣ).ker := by
    ext M
    simp only [MonoidHom.mem_range, MonoidHom.mem_ker]
    constructor
    · rintro ⟨S, rfl⟩
      exact SpecialLinearGroup.coeToGL_det S
    · intro h
      refine ⟨⟨(M : Matrix (Fin 2) (Fin 2) F), ?_⟩, ?_⟩
      · have := congrArg Units.val h
        simpa using this
      · ext : 1; rfl
  have e1 : Nat.card (SpecialLinearGroup (Fin 2) F) =
      Nat.card (GeneralLinearGroup.det : GL (Fin 2) F →* Fˣ).ker := by
    rw [← hrange]
    exact Nat.card_congr (MonoidHom.ofInjective SpecialLinearGroup.toGL_injective).toEquiv
  have e2 : (GeneralLinearGroup.det : GL (Fin 2) F →* Fˣ).ker.index = Nat.card Fˣ := by
    rw [Subgroup.index_ker, MonoidHom.range_eq_top.mpr GeneralLinearGroup.det_surjective,
      Subgroup.card_top]
  rw [e1, ← e2, Subgroup.card_mul_index]

/-- `|H⁰(ℙ¹, O(k-1))| = |{p : deg p < k}| = q ^ k`. -/
lemma card_degreeLT (F : Type) [Field F] [Fintype F] (k : ℕ) :
    Nat.card (Polynomial.degreeLT F k) = Fintype.card F ^ k := by
  rw [Nat.card_congr (Polynomial.degreeLTEquiv F k).toEquiv, Nat.card_fun, Nat.card_eq_fintype_card,
    Nat.card_fin]

theorem massSL2 : ∀ (F : Type) [Field F] [Fintype F],
    (1 / (Nat.card (Matrix.SpecialLinearGroup (Fin 2) F) : ℝ)) +
      ∑' n : ℕ, 1 / ((Nat.card Fˣ : ℝ) *
        (Nat.card (Polynomial.degreeLT F (2 * (n + 1) + 1)) : ℝ)) =
    ((Fintype.card F : ℝ)⁻¹) ^ 3 *
      (1 / ((1 - (Fintype.card F : ℝ)⁻¹) * (1 - ((Fintype.card F : ℝ)⁻¹) ^ 2))) := by
  intro F _ _
  classical
  set q : ℕ := Fintype.card F with hqdef
  have hq2 : 2 ≤ q := Fintype.one_lt_card
  have hqR : (2 : ℝ) ≤ q := by exact_mod_cast hq2
  have hunits : (Nat.card Fˣ : ℝ) = q - 1 := by
    rw [Nat.card_eq_fintype_card, Fintype.card_units, Nat.cast_sub (by omega)]
    simp [hqdef]
  have hGL : (Nat.card (GL (Fin 2) F) : ℝ) = ((q : ℝ) ^ 2 - 1) * ((q : ℝ) ^ 2 - q) := by
    rw [Matrix.card_GL_field, Fin.prod_univ_two, ← hqdef]
    simp only [Fin.val_zero, Fin.val_one, pow_zero, pow_one]
    rw [Nat.cast_mul, Nat.cast_sub (by nlinarith), Nat.cast_sub (by nlinarith)]
    push_cast; ring
  have hSL : (Nat.card (Matrix.SpecialLinearGroup (Fin 2) F) : ℝ) = q * ((q : ℝ) ^ 2 - 1) := by
    have h := cardSL_mul F
    have hR : (Nat.card (Matrix.SpecialLinearGroup (Fin 2) F) : ℝ) * (q - 1) =
        ((q : ℝ) ^ 2 - 1) * ((q : ℝ) ^ 2 - q) := by
      rw [← hunits, ← hGL]; exact_mod_cast h
    have hne : (q : ℝ) - 1 ≠ 0 := by linarith
    apply mul_right_cancel₀ hne
    rw [hR]; ring
  have hterm : ∀ n : ℕ, 1 / ((Nat.card Fˣ : ℝ) *
        (Nat.card (Polynomial.degreeLT F (2 * (n + 1) + 1)) : ℝ)) =
      (1 / (((q : ℝ) - 1) * (q : ℝ) ^ 3)) * (((q : ℝ)⁻¹) ^ 2) ^ n := by
    intro n
    rw [hunits, card_degreeLT]
    have hq0 : (q : ℝ) ≠ 0 := by positivity
    push_cast
    rw [← hqdef, ← pow_mul, inv_pow]
    have hq1 : (q : ℝ) - 1 ≠ 0 := by linarith
    field_simp
    ring
  have hr0 : 0 ≤ ((q : ℝ)⁻¹) ^ 2 := by positivity
  have hr1 : ((q : ℝ)⁻¹) ^ 2 < 1 := by
    have : (q : ℝ)⁻¹ ≤ 1 / 2 := by rw [inv_eq_one_div]; exact one_div_le_one_div_of_le (by norm_num) hqR
    have h0 : 0 ≤ (q : ℝ)⁻¹ := by positivity
    nlinarith
  rw [tsum_congr hterm, tsum_mul_left, tsum_geometric_of_lt_one hr0 hr1, hSL]
  have hq0 : (q : ℝ) ≠ 0 := by positivity
  have hq1 : (q : ℝ) - 1 ≠ 0 := by linarith
  have hq3 : (q : ℝ) ^ 2 - 1 ≠ 0 := by nlinarith
  have hq4 : 1 - (q : ℝ)⁻¹ ≠ 0 := by
    rw [sub_ne_zero]; intro h; field_simp at h; linarith
  have hq5 : 1 - ((q : ℝ)⁻¹) ^ 2 ≠ 0 := by linarith
  field_simp
  ring

end OMA.P_mo_347682

theorem OMA.solution : type_of% @OMA.S_mo_347682.main := OMA.P_mo_347682.massSL2
