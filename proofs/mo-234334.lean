import OMAStatements.S_mo_234334
import Mathlib
-- Credit: @pankajarm

open Polynomial in
theorem OMA.pdiv_exists {R : Type} [CommRing R] [IsDomain R] (G : R[X]) (hG : G ≠ 0) :
    ∀ (n : ℕ) (f : R[X]), f.natDegree ≤ n → ∃ (m : ℕ) (q r : R[X]),
      C (G.leadingCoeff ^ m) * f = G * q + r ∧ r.degree < G.degree := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro f hf
  by_cases hlt : f.degree < G.degree
  · exact ⟨0, 0, f, by simp, hlt⟩
  push Not at hlt
  have hf0 : f ≠ 0 := by
    intro h; rw [h, degree_zero] at hlt
    exact hG (degree_eq_bot.mp (le_bot_iff.mp hlt))
  have hdle : G.natDegree ≤ f.natDegree := natDegree_le_natDegree hlt
  set a := G.leadingCoeff
  have ha : a ≠ 0 := leadingCoeff_ne_zero.mpr hG
  set T := G * (C f.leadingCoeff * X ^ (f.natDegree - G.natDegree))
  have hT : T.degree = (C a * f).degree ∧ T.leadingCoeff = (C a * f).leadingCoeff := by
    have h1 : (C f.leadingCoeff * X ^ (f.natDegree - G.natDegree)) ≠ 0 := by
      simp [leadingCoeff_ne_zero.mpr hf0]
    constructor
    · simp only [T]
      rw [degree_mul, degree_C_mul ha, degree_C_mul_X_pow _ (leadingCoeff_ne_zero.mpr hf0),
        degree_eq_natDegree hG, degree_eq_natDegree hf0]
      norm_cast
      omega
    · simp only [T, leadingCoeff_mul, leadingCoeff_C, leadingCoeff_X_pow]
      ring
  have hcf0 : C a * f ≠ 0 := mul_ne_zero (by simpa using ha) hf0
  by_cases hz : C a * f - T = 0
  · refine ⟨1, C f.leadingCoeff * X ^ (f.natDegree - G.natDegree), 0, ?_, ?_⟩
    · rw [pow_one, add_zero]; exact sub_eq_zero.mp hz
    · rw [degree_zero, degree_eq_natDegree hG]; exact WithBot.bot_lt_coe _
  have hlt2 := degree_sub_lt_left hT.1.symm hcf0 hT.2.symm
  have hdeg : (C a * f - T).natDegree < f.natDegree := by
    have : (C a * f).degree = f.degree := degree_C_mul ha
    rw [this, degree_eq_natDegree hf0, degree_eq_natDegree hz] at hlt2
    exact_mod_cast hlt2
  obtain ⟨m, q, r, hq, hr⟩ := ih _ (lt_of_lt_of_le hdeg hf) _ le_rfl
  refine ⟨m + 1, q + C (a ^ m) * (C f.leadingCoeff * X ^ (f.natDegree - G.natDegree)), r, ?_, hr⟩
  have : C (a ^ (m + 1)) * f = C (a ^ m) * (C a * f - T) + C (a ^ m) * T := by
    rw [pow_succ, C_mul]; ring
  rw [this, hq]
  simp only [T]; ring

open Polynomial in
theorem OMA.solution : type_of% @OMA.S_mo_234334.main := by
  intro f g hg
  set G := g.map (C : ℤ →+* Polynomial ℤ)
  have hinj : Function.Injective (C : ℤ →+* Polynomial ℤ) := C_injective
  have hGdeg : G.degree = g.degree := degree_map_eq_of_injective hinj g
  have hGlc : G.leadingCoeff = C g.leadingCoeff := leadingCoeff_map_of_injective hinj g
  have hG0 : G ≠ 0 := by
    intro h; rw [h, degree_zero] at hGdeg; exact hg (degree_eq_bot.mp hGdeg.symm)
  obtain ⟨m, q, r, hq, hr⟩ := OMA.pdiv_exists G hG0 f.natDegree f le_rfl
  rw [hGlc] at hq
  refine ⟨m, C (C (g.leadingCoeff ^ m)) * q, C (C (g.leadingCoeff ^ m)) * r, ?_, ?_, ?_⟩
  · have e : C (C (g.leadingCoeff ^ (2 * m))) = C (C (g.leadingCoeff ^ m)) * C (C g.leadingCoeff ^ m) := by
      rw [← C_mul, ← map_pow, ← C_mul, ← pow_add]; ring_nf
    rw [e, mul_assoc, hq]; ring
  · calc (C (C (g.leadingCoeff ^ m)) * r).degree ≤ r.degree := by rw [C_mul']; exact degree_smul_le _ _
      _ < G.degree := hr
      _ = g.degree := hGdeg
  · intro a b hga
    set φ := eval₂RingHom (Int.castRingHom ℝ) b
    have hφ : φ.comp C = Int.castRingHom ℝ := RingHom.ext_int _ _
    have hGa : G.eval₂ φ a = 0 := by
      simp only [G]; rw [eval₂_map, hφ]; exact hga
    have key := congrArg (fun P => P.eval₂ φ a) hq
    simp only [eval₂_mul, eval₂_add, eval₂_C, hGa, zero_mul, zero_add] at key
    simp only [eval₂_mul, eval₂_C]
    have hφC : ∀ x : ℤ, φ (C x) = (x : ℝ) := fun x => by
      rw [← RingHom.comp_apply, hφ]; simp
    rw [← key]
    simp only [map_pow, hφC]
    ring
