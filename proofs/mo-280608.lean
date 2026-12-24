import OMAStatements.S_mo_280608
import Mathlib.Tactic

namespace OMA.P_mo_280608

open OMA.S_mo_280608

private lemma exponents_of_family {K : Type*} [CommRing K]
    (α β γ : Fin 3 → K) (lam : K)
    (hsum : sym1 α + sym1 β + sym1 γ = 3) :
    HasExponents (fuchsianFromExponents α β γ lam) α β γ := by
  refine ⟨fun r => ?_, fun r => ?_, fun r => ?_⟩
  · simp only [indicial0, fuchsianFromExponents, rootPoly, sym1, sym2, sym3]
    ring
  · simp only [indicial1, fuchsianFromExponents, rootPoly, sym1, sym2, sym3]
    ring
  · simp only [indicialInf, fuchsianFromExponents, rootPoly, sym1, sym2, sym3]
    simp only [sym1] at hsum
    linear_combination r ^ 2 * hsum

private lemma family_of_exponents {K : Type*} [Field K] [CharZero K]
    (E : Fuchsian3 K) (α β γ : Fin 3 → K) (h : HasExponents E α β γ) :
    sym1 α + sym1 β + sym1 γ = 3 ∧ E = fuchsianFromExponents α β γ E.c2 := by
  rcases h with ⟨h0, h1, hi⟩
  have h2 : (2 : K) ≠ 0 := by norm_num
  have h00 := h0 0
  have h01 := h0 1
  have h0m := h0 (-1)
  simp only [indicial0, rootPoly] at h00 h01 h0m
  have hc0 : E.c0 = -sym3 α := by
    unfold sym3
    linear_combination h00
  have hb0 : E.b0 = sym2 α - sym1 α + 1 := by
    simp only [sym1, sym2]
    linear_combination h01 - h00
  have ha0 : E.a0 = 3 - sym1 α := by
    apply mul_left_cancel₀ h2
    unfold sym1
    linear_combination h0m + h01 - 2 * h00
  have h10 := h1 0
  have h11 := h1 1
  have h1m := h1 (-1)
  simp only [indicial1, rootPoly] at h10 h11 h1m
  have hc1 : E.c1 = -sym3 β := by
    unfold sym3
    linear_combination h10
  have hb1 : E.b1 = sym2 β - sym1 β + 1 := by
    simp only [sym1, sym2]
    linear_combination h11 - h10
  have ha1 : E.a1 = 3 - sym1 β := by
    apply mul_left_cancel₀ h2
    unfold sym1
    linear_combination h1m + h11 - 2 * h10
  have hi0 := hi 0
  have hi1 := hi 1
  have him := hi (-1)
  simp only [indicialInf, rootPoly] at hi0 hi1 him
  have hsum : sym1 α + sym1 β + sym1 γ = 3 := by
    apply mul_left_cancel₀ h2
    simp only [sym1] at ha0 ha1 ⊢
    linear_combination hi1 + him - 2 * hi0 + 2 * ha0 + 2 * ha1
  have hb2 : E.b2 = sym2 γ - sym2 α - sym2 β + 2 := by
    simp only [sym1, sym2] at hb0 hb1 hsum ⊢
    linear_combination -him + hi0 - hb0 - hb1 + hsum
  have hc3 : E.c3 = sym3 α + sym3 β + sym3 γ - E.c2 := by
    simp only [sym3] at hc0 hc1 ⊢
    linear_combination -hi0 - hc0 - hc1
  refine ⟨hsum, ?_⟩
  cases E
  simp only [fuchsianFromExponents] at ha0 ha1 hb0 hb1 hb2 hc0 hc1 hc3 ⊢
  congr <;> assumption

private lemma frobenius_exists_unique {K : Type*} [Field K] (E : Fuchsian3 K) (α : K)
    (h0 : indicial0 E α = 0)
    (hpos : ∀ m : ℕ, 1 ≤ m → indicial0 E (α + (m : K)) ≠ 0) :
    frobeniusSeries E α 0 = 1 ∧
    (∀ m : ℕ, frobeniusResidual E α (frobeniusSeries E α) m = 0) ∧
    (∀ v : ℕ → K, v 0 = 1 → (∀ m : ℕ, frobeniusResidual E α v m = 0) →
      v = frobeniusSeries E α) := by
  have hp : ∀ m : ℕ, 1 ≤ m → polyP0 E (α + (m : K)) ≠ 0 := hpos
  have hp1 : polyP0 E (α + 1) ≠ 0 := by simpa using hp 1 le_rfl
  have hp2 : polyP0 E (α + 2) ≠ 0 := by simpa using hp 2 (by omega)
  have hres : ∀ m : ℕ, frobeniusResidual E α (frobeniusSeries E α) m = 0 := by
    intro m
    match m with
    | 0 =>
      simp only [frobeniusResidual, frobeniusSeries, frobeniusStep, polyP0, h0, zero_mul]
    | 1 =>
      simp only [frobeniusResidual, frobeniusSeries, frobeniusStep]
      field_simp [hp1] <;> ring
    | 2 =>
      simp only [frobeniusResidual, frobeniusSeries, frobeniusStep]
      field_simp [hp1, hp2] <;> ring
    | k + 3 =>
      have hpk := hp (k + 3) (by omega)
      have hstep : frobeniusSeries E α (k + 3) =
          -(polyP1 E (α + ((k + 2 : ℕ) : K)) * frobeniusSeries E α (k + 2) +
            polyP2 E (α + ((k + 1 : ℕ) : K)) * frobeniusSeries E α (k + 1) +
            polyP3 E (α + (k : K)) * frobeniusSeries E α k) /
          polyP0 E (α + ((k + 3 : ℕ) : K)) := by
        simp only [frobeniusStep, frobeniusSeries]
      simp only [frobeniusResidual]
      rw [hstep]
      field_simp [hpk] <;> ring
  refine ⟨rfl, hres, ?_⟩
  intro v hv0 hvres
  funext m
  induction m using Nat.strong_induction_on with
  | h m ih =>
    match m with
    | 0 => exact hv0
    | 1 =>
      have hv := hvres 1
      have hu := hres 1
      simp only [frobeniusResidual] at hv hu
      rw [ih 0 (by omega)] at hv
      apply mul_left_cancel₀ hp1
      linear_combination hv - hu
    | 2 =>
      have hv := hvres 2
      have hu := hres 2
      simp only [frobeniusResidual] at hv hu
      rw [ih 0 (by omega), ih 1 (by omega)] at hv
      apply mul_left_cancel₀ hp2
      linear_combination hv - hu
    | k + 3 =>
      have hpk := hp (k + 3) (by omega)
      have hv := hvres (k + 3)
      have hu := hres (k + 3)
      simp only [frobeniusResidual] at hv hu
      rw [ih (k + 2) (by omega), ih (k + 1) (by omega), ih k (by omega)] at hv
      apply mul_left_cancel₀ hpk
      linear_combination hv - hu

private lemma odeParamCount_twice (n : ℕ) :
    2 * odeParamCount n = n * (n + 3) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [odeParamCount, Nat.mul_add, ih]
    ring

private lemma odeParamCount_formula (n : ℕ) (hn : 1 ≤ n) :
    2 * odeParamCount n = 2 * (3 * n - 1) + (n - 1) * (n - 2) := by
  rw [odeParamCount_twice]
  match n with
  | 0 => omega
  | 1 => decide
  | k + 2 =>
    rw [show 3 * (k + 2) - 1 = 3 * k + 5 by omega,
      show k + 2 - 1 = k + 1 by omega, show k + 2 - 2 = k by omega]
    ring

private lemma charVarDim_formula (n : ℕ) :
    charVarDim n = ((n : ℤ) - 1) * ((n : ℤ) - 2) := by
  unfold charVarDim
  ring

end OMA.P_mo_280608

open OMA.S_mo_280608 OMA.P_mo_280608

theorem OMA.solution : type_of% @OMA.S_mo_280608.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro K _ _ E α β γ
    refine ⟨family_of_exponents E α β γ, ?_⟩
    rintro ⟨hsum, hE⟩
    rw [hE]
    exact exponents_of_family α β γ E.c2 hsum
  · intro K _ E r
    simp only [polyP3, indicialInf]
    ring
  · intro K _ E α h0 hpos
    exact frobenius_exists_unique E α h0 hpos
  · intro K _ α β γ lam₁ lam₂ hsum hnr hne E₁ E₂
    have hE1 : HasExponents E₁ α β γ := exponents_of_family α β γ lam₁ hsum
    have hE2 : HasExponents E₂ α β γ := exponents_of_family α β γ lam₂ hsum
    have hroot : rootPoly α (α 0 + 1) ≠ 0 := by simpa using hnr 1 le_rfl
    have hdiff : frobeniusSeries E₁ (α 0) 1 - frobeniusSeries E₂ (α 0) 1 =
        (lam₁ - lam₂) / rootPoly α (α 0 + 1) := by
      have hp1 : polyP0 E₁ (α 0 + 1) = rootPoly α (α 0 + 1) := hE1.1 _
      have hp2 : polyP0 E₂ (α 0 + 1) = rootPoly α (α 0 + 1) := hE2.1 _
      simp only [frobeniusSeries, frobeniusStep]
      rw [hp1, hp2, ← sub_div]
      simp only [polyP1, E₁, E₂, fuchsianFromExponents]
      congr 1 <;> ring
    refine ⟨hE1, hE2, hdiff, ?_⟩
    intro heq
    have hz : (lam₁ - lam₂) / rootPoly α (α 0 + 1) = 0 := by
      rw [← hdiff, heq, sub_self]
    exact hne (sub_eq_zero.mp ((div_eq_zero_iff.mp hz).resolve_right hroot))
  · refine ⟨odeParamCount_formula, fun n _ => charVarDim_formula n, ?_, ?_, ?_⟩
    · intro n _
      rw [charVarDim_formula, mul_eq_zero]
      omega
    · norm_num [charVarDim]
    · norm_num
