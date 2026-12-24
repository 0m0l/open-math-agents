import OMAStatements.S_arxiv_2602_15211
import Mathlib

open OMA.S_arxiv_2602_15211

private lemma dvd_pow_iff_toZModPow_eq {p : ℕ} [Fact p.Prime] (h : ℕ) (x y : ℤ_[p]) :
    (p : ℤ_[p]) ^ h ∣ (x - y) ↔ PadicInt.toZModPow h x = PadicInt.toZModPow h y := by
  rw [← sub_eq_zero, ← map_sub, ← RingHom.mem_ker, PadicInt.ker_toZModPow,
    Ideal.mem_span_singleton]

private lemma hecke_cong_iff {p : ℕ} [Fact p.Prime] (σ : Type) (h : ℕ)
    (α β : MvPolynomial σ ℤ →+* ℤ_[p]) :
    (∀ T : MvPolynomial σ ℤ, (p : ℤ_[p]) ^ h ∣ (α T - β T)) ↔
    (∀ s : σ, (p : ℤ_[p]) ^ h ∣ (α (MvPolynomial.X s) - β (MvPolynomial.X s))) := by
  simp_rw [dvd_pow_iff_toZModPow_eq]
  constructor
  · intro hall s; exact hall (MvPolynomial.X s)
  · intro hgen T
    have heq : (PadicInt.toZModPow h).comp α = (PadicInt.toZModPow h).comp β := by
      apply MvPolynomial.ringHom_ext
      · intro c; simp
      · intro s; exact hgen s
    exact congrArg (fun f : MvPolynomial σ ℤ →+* ZMod (p ^ h) => f T) heq

private lemma physCong_implies_traceCong {p : ℕ} [Fact p.Prime] {G : Type*} [Group G] (h : ℕ)
    (ρ ρ' : G →* Matrix.GeneralLinearGroup (Fin 2) ℤ_[p])
    (hc : IsPhysCong h ρ ρ') : IsTraceCong h ρ ρ' := by
  obtain ⟨P, hP⟩ := hc
  intro g
  rw [dvd_pow_iff_toZModPow_eq]
  have htr_red : ∀ M : Matrix (Fin 2) (Fin 2) ℤ_[p],
      PadicInt.toZModPow h M.trace = (redMat h M).trace := fun M => by
    simp [redMat, Matrix.trace, Matrix.diag, Fin.sum_univ_two]
  rw [htr_red, htr_red, ← hP g, Matrix.trace_mul_cycle]
  have hinv : P⁻¹.1 * P.1 = 1 := by
    have := congrArg Units.val (inv_mul_cancel P)
    simp at this ⊢
  rw [hinv, Matrix.one_mul]

private lemma loctoglob_iff {p : ℕ} [Fact p.Prime] {G I Q : Type*} [Group G] [Group I] [Group Q]
    (ι : I →* G) (π : G →* Q) (h : ℕ)
    (ρ ρ' : G →* Matrix.GeneralLinearGroup (Fin 2) ℤ_[p])
    (hsurj : Function.Surjective (fun i : I => π (ι i)))
    (hfac : ∃ r r' : Q →* Matrix.GeneralLinearGroup (Fin 2) ℤ_[p],
      ρ = r.comp π ∧ ρ' = r'.comp π) :
    IsPhysCong h ρ ρ' ↔ IsPhysCong h (ρ.comp ι) (ρ'.comp ι) := by
  constructor
  · rintro ⟨P, hP⟩; exact ⟨P, fun i => hP (ι i)⟩
  · rintro ⟨P, hP⟩
    obtain ⟨r, r', rfl, rfl⟩ := hfac
    refine ⟨P, fun g => ?_⟩
    obtain ⟨i, hi⟩ := hsurj (π g)
    have h1 : (r.comp π) g = (r.comp π) (ι i) := by
      simp [MonoidHom.comp_apply, hi]
    have h2 : (r'.comp π) g = (r'.comp π) (ι i) := by
      simp [MonoidHom.comp_apply, hi]
    rw [h1, h2]
    exact hP i

private lemma upperTri_mk_gl {p : ℕ} [Fact p.Prime] {G : Type*} [Group G]
    (χ₁ χ₂ : G →* ℤ_[p]ˣ)
    (ρ : G →* Matrix.GeneralLinearGroup (Fin 2) ℤ_[p])
    (hρ : IsUpperTri χ₁ χ₂ ρ) (h : ℕ) :
    ∃ σ : G →* Matrix.GeneralLinearGroup (Fin 2) ℤ_[p],
      (∀ g : G, (σ g).1 = conjDiagP h (ρ g).1) := by
  have hmul_val : ∀ g₁ g₂ : G,
      conjDiagP h (ρ (g₁ * g₂)).1 = conjDiagP h (ρ g₁).1 * conjDiagP h (ρ g₂).1 := by
    intro g₁ g₂
    have h1 := hρ g₁
    have h2 := hρ g₂
    have hprod : (ρ (g₁ * g₂)).1 = (ρ g₁).1 * (ρ g₂).1 := by
      rw [map_mul]; rfl
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [conjDiagP, Matrix.mul_apply, Fin.sum_univ_two, h1.1, h1.2.1, h1.2.2,
        h2.1, h2.2.1, h2.2.2]
    ring
  have hone_val : conjDiagP h (ρ 1).1 = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [conjDiagP]
  have hinv_val : ∀ g : G,
      conjDiagP h (ρ g).1 * conjDiagP h (ρ g⁻¹).1 = 1 ∧
      conjDiagP h (ρ g⁻¹).1 * conjDiagP h (ρ g).1 = 1 := by
    intro g
    constructor
    · rw [← hmul_val, mul_inv_cancel, hone_val]
    · rw [← hmul_val, inv_mul_cancel, hone_val]
  let σ : G →* Matrix.GeneralLinearGroup (Fin 2) ℤ_[p] :=
    { toFun := fun g =>
        ⟨conjDiagP h (ρ g).1, conjDiagP h (ρ g⁻¹).1, (hinv_val g).1, (hinv_val g).2⟩
      map_one' := Units.ext hone_val
      map_mul' := fun g₁ g₂ => Units.ext (hmul_val g₁ g₂) }
  exact ⟨σ, fun _ => rfl⟩

private lemma conjDiagP_eq_conj_Q {p : ℕ} [Fact p.Prime] (h : ℕ)
    (M : Matrix (Fin 2) (Fin 2) ℤ_[p]) (h10 : M 1 0 = 0) :
    (conjDiagP h M).map (algebraMap ℤ_[p] ℚ_[p]) =
      Matrix.diagonal ![(p : ℚ_[p]) ^ h, 1] *
      (M.map (algebraMap ℤ_[p] ℚ_[p])) *
      Matrix.diagonal ![((p : ℚ_[p]) ^ h)⁻¹, 1] := by
  have hpne : ((p : ℚ_[p]) ^ h) ≠ 0 :=
    pow_ne_zero h (Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero)
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [conjDiagP, Matrix.mul_apply, Matrix.diagonal_apply, h10]
  field_simp [hpne]

theorem OMA.solution : type_of% @OMA.S_arxiv_2602_15211.main := by
  refine ⟨fun p _ σ h α β => hecke_cong_iff σ h α β,
    fun p _ G _ h ρ ρ' => physCong_implies_traceCong h ρ ρ',
    fun p _ G I Q _ _ _ ι π h ρ ρ' => loctoglob_iff ι π h ρ ρ', ?_⟩
  intro p _ G _ χ₁ χ₂ ρ ρ' hρ hρ'
  refine ⟨?_, ?_⟩
  · intro g
    simp [Matrix.trace, Matrix.diag, Fin.sum_univ_two, (hρ g).1, (hρ g).2.2, (hρ' g).1, (hρ' g).2.2]
  · intro h
    obtain ⟨σ, hσ⟩ := upperTri_mk_gl χ₁ χ₂ ρ hρ h
    obtain ⟨σ', hσ'⟩ := upperTri_mk_gl χ₁ χ₂ ρ' hρ' h
    refine ⟨σ, σ', hσ, hσ', ?_, ?_, ?_⟩
    · intro g; rw [hσ g]; exact conjDiagP_eq_conj_Q h (ρ g).1 (hρ g).2.1
    · intro g; rw [hσ' g]; exact conjDiagP_eq_conj_Q h (ρ' g).1 (hρ' g).2.1
    · refine ⟨1, fun g => ?_⟩
      simp only [Units.val_one, inv_one, Matrix.one_mul, Matrix.mul_one]
      rw [hσ g, hσ' g]
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [redMat, conjDiagP, (hρ g).1, (hρ g).2.2, (hρ' g).1, (hρ' g).2.2,
          show PadicInt.toZModPow h ((p : ℤ_[p]) ^ h) = 0 by
            rw [← RingHom.mem_ker, PadicInt.ker_toZModPow, Ideal.mem_span_singleton]]
