import OMAStatements.S_arxiv_2602_15211
import Mathlib

namespace OMA_Helpers
open OMA.S_arxiv_2602_15211

lemma dvd_iff {p : ℕ} [Fact p.Prime] (h : ℕ) (x : ℤ_[p]) :
    (p : ℤ_[p]) ^ h ∣ x ↔ PadicInt.toZModPow h x = 0 := by
  rw [← RingHom.mem_ker, PadicInt.ker_toZModPow, Ideal.mem_span_singleton]

lemma conj_hom {p : ℕ} [Fact p.Prime] {G : Type} [Group G] (h : ℕ)
    (χ₁ χ₂ : G →* ℤ_[p]ˣ) (ρ : G →* Matrix.GeneralLinearGroup (Fin 2) ℤ_[p])
    (H : IsUpperTri χ₁ χ₂ ρ) :
    ∃ σ : G →* Matrix.GeneralLinearGroup (Fin 2) ℤ_[p],
      ∀ g : G, (σ g).1 = conjDiagP h (ρ g).1 := by
  let f : G →* Matrix (Fin 2) (Fin 2) ℤ_[p] :=
    { toFun := fun g => conjDiagP h (ρ g).1
      map_one' := by
        ext i j
        fin_cases i <;> fin_cases j <;> simp [conjDiagP]
      map_mul' := by
        intro a b
        have ha := (H a).2.1
        have hb := (H b).2.1
        rw [map_mul, Units.val_mul]
        ext i j
        fin_cases i <;> fin_cases j <;>
          simp [conjDiagP, Matrix.mul_apply, Fin.sum_univ_two, ha, hb]
        ring }
  exact ⟨f.toHomUnits, fun g => rfl⟩

lemma conj_eq {p : ℕ} [Fact p.Prime] (h : ℕ) (M : Matrix (Fin 2) (Fin 2) ℤ_[p])
    (hM : M 1 0 = 0) :
    (conjDiagP h M).map (algebraMap ℤ_[p] ℚ_[p]) =
      Matrix.diagonal ![(p : ℚ_[p]) ^ h, 1] * (M.map (algebraMap ℤ_[p] ℚ_[p])) *
        Matrix.diagonal ![((p : ℚ_[p]) ^ h)⁻¹, 1] := by
  have hp : (p : ℚ_[p]) ^ h ≠ 0 :=
    pow_ne_zero _ (Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero)
  ext i j
  rw [Matrix.mul_diagonal, Matrix.diagonal_mul]
  fin_cases i <;> fin_cases j <;> simp [conjDiagP, hM]
  field_simp

end OMA_Helpers

open OMA.S_arxiv_2602_15211 OMA_Helpers in
theorem OMA.solution : type_of% @OMA.S_arxiv_2602_15211.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro p _ σ h α β
    refine ⟨fun H s => H _, fun H T => ?_⟩
    simp only [dvd_iff, map_sub, sub_eq_zero] at H ⊢
    have : (PadicInt.toZModPow h).comp α = (PadicInt.toZModPow h).comp β :=
      MvPolynomial.ringHom_ext (fun n => by simp) H
    exact RingHom.congr_fun this T
  · rintro p _ G _ h ρ ρ' ⟨P, hP⟩ g
    have h1 := congrArg Matrix.trace (hP g)
    have h2 : (P⁻¹).1 * P.1 = 1 := P.inv_mul
    rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc, h2, Matrix.one_mul] at h1
    rw [dvd_iff, map_sub, sub_eq_zero]
    simpa [redMat, Matrix.trace_fin_two] using h1
  · rintro p _ G I Q _ _ _ ι π h ρ ρ' hs ⟨r, r', rfl, rfl⟩
    refine ⟨fun ⟨P, hP⟩ => ⟨P, fun i => hP (ι i)⟩, fun ⟨P, hP⟩ => ⟨P, fun g => ?_⟩⟩
    obtain ⟨i, hi⟩ := hs (π g)
    have h1 := hP i
    simp only [MonoidHom.comp_apply] at h1 hi ⊢
    rwa [hi] at h1
  · intro p _ G _ χ₁ χ₂ ρ ρ' H H'
    refine ⟨fun g => ?_, fun h => ?_⟩
    · rw [Matrix.trace_fin_two, Matrix.trace_fin_two, (H g).1, (H g).2.2, (H' g).1, (H' g).2.2]
    · obtain ⟨σ, hσ⟩ := conj_hom h χ₁ χ₂ ρ H
      obtain ⟨σ', hσ'⟩ := conj_hom h χ₁ χ₂ ρ' H'
      refine ⟨σ, σ', hσ, hσ', fun g => ?_, fun g => ?_, 1, fun g => ?_⟩
      · rw [hσ]; exact conj_eq h _ (H g).2.1
      · rw [hσ']; exact conj_eq h _ (H' g).2.1
      · have hz : ∀ x : ℤ_[p], PadicInt.toZModPow h ((p : ℤ_[p]) ^ h * x) = 0 :=
          fun x => (dvd_iff h _).1 (dvd_mul_right _ _)
        rw [hσ, hσ', inv_one, Units.val_one, Matrix.one_mul, Matrix.mul_one]
        ext i j
        fin_cases i <;> fin_cases j
        · simp [redMat, conjDiagP, (H g).1, (H' g).1]
        · exact (hz _).trans (hz _).symm
        · simp [redMat, conjDiagP]
        · simp [redMat, conjDiagP, (H g).2.2, (H' g).2.2]
