import OMAStatements.S_mo_440749
import Mathlib

open OMA.S_mo_440749

theorem OMA.solution : type_of% @OMA.S_mo_440749.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · -- (1) Hodge star self-dual / anti-self-dual Bogomolny decomposition
    intro F
    dsimp only
    have hsq : hodge4 (hodge4 F) = F := by
      ext i; fin_cases i <;> simp [hodge4]
    have hsd : hodge4 (fun i => (F i + hodge4 F i) / 2) = fun i => (F i + hodge4 F i) / 2 := by
      ext i; fin_cases i <;> simp [hodge4] <;> ring
    have hasd : hodge4 (fun i => (F i - hodge4 F i) / 2) = -(fun i => (F i - hodge4 F i) / 2) := by
      ext i; fin_cases i <;> simp [hodge4] <;> ring
    have hnorm : normSq6 F = normSq6 (fun i => (F i + hodge4 F i) / 2) + normSq6 (fun i => (F i - hodge4 F i) / 2) := by
      simp [normSq6, Fin.sum_univ_six, hodge4]; ring
    have hchg : instCharge F = normSq6 (fun i => (F i + hodge4 F i) / 2) - normSq6 (fun i => (F i - hodge4 F i) / 2) := by
      simp [instCharge, normSq6, Fin.sum_univ_six, hodge4]; ring
    have hnn_p : 0 ≤ normSq6 (fun i => (F i + hodge4 F i) / 2) := Finset.sum_nonneg fun _ _ => sq_nonneg _
    have hnn_m : 0 ≤ normSq6 (fun i => (F i - hodge4 F i) / 2) := Finset.sum_nonneg fun _ _ => sq_nonneg _
    have hbog : |instCharge F| ≤ normSq6 F := by
      rw [hnorm, hchg, abs_le]; constructor <;> linarith
    have heq_sd : normSq6 F = instCharge F ↔ (fun i : Fin 6 => (F i - hodge4 F i) / 2) = 0 := by
      rw [hnorm, hchg]
      constructor
      · intro h
        have hz : normSq6 (fun i => (F i - hodge4 F i) / 2) = 0 := by linarith
        ext i
        have hle : ((F i - hodge4 F i) / 2) ^ 2 ≤ normSq6 (fun j => (F j - hodge4 F j) / 2) :=
          Finset.single_le_sum (f := fun j : Fin 6 => ((F j - hodge4 F j) / 2) ^ 2)
            (fun j _ => sq_nonneg _) (Finset.mem_univ i)
        have h0 : ((F i - hodge4 F i) / 2) ^ 2 = 0 := by nlinarith [sq_nonneg ((F i - hodge4 F i) / 2)]
        exact sq_eq_zero_iff.mp h0
      · intro h; rw [h]; simp [normSq6]
    have heq_asd : normSq6 F = -instCharge F ↔ (fun i : Fin 6 => (F i + hodge4 F i) / 2) = 0 := by
      rw [hnorm, hchg]
      constructor
      · intro h
        have hz : normSq6 (fun i => (F i + hodge4 F i) / 2) = 0 := by linarith
        ext i
        have hle : ((F i + hodge4 F i) / 2) ^ 2 ≤ normSq6 (fun j => (F j + hodge4 F j) / 2) :=
          Finset.single_le_sum (f := fun j : Fin 6 => ((F j + hodge4 F j) / 2) ^ 2)
            (fun j _ => sq_nonneg _) (Finset.mem_univ i)
        have h0 : ((F i + hodge4 F i) / 2) ^ 2 = 0 := by nlinarith [sq_nonneg ((F i + hodge4 F i) / 2)]
        exact sq_eq_zero_iff.mp h0
      · intro h; rw [h]; simp [normSq6]
    exact ⟨hsq, hsd, hasd, hnorm, hchg, hbog, heq_sd, heq_asd⟩
  · -- (2) BPST instanton radial energy integral & π^2/6 quantum
    intro lam R hlam hR
    have hderiv_all : ∀ r : ℝ, HasDerivAt (bpstAntideriv lam)
        (2 * Real.pi ^ 2 * r ^ 3 * (lam ^ 4 / (lam ^ 2 + r ^ 2) ^ 4)) r := fun r => by
      unfold bpstAntideriv
      have hpos : 0 < lam ^ 2 + r ^ 2 := by positivity
      have hn1 : HasDerivAt (fun u : ℝ => Real.pi ^ 2 * u ^ 4) (4 * Real.pi ^ 2 * r ^ 3) r := by
        have h := (hasDerivAt_pow 4 r).const_mul (Real.pi ^ 2)
        have hval : Real.pi ^ 2 * ((4 : ℕ) * r ^ (4 - 1)) = 4 * Real.pi ^ 2 * r ^ 3 := by norm_num; ring
        rwa [hval] at h
      have hn2 : HasDerivAt (fun u : ℝ => u ^ 2 + 3 * lam ^ 2) (2 * r) r := by
        simpa using (hasDerivAt_pow 2 r).add_const (3 * lam ^ 2)
      have hnum := hn1.fun_mul hn2
      have hden_in : HasDerivAt (fun u : ℝ => lam ^ 2 + u ^ 2) (2 * r) r := by
        simpa using (hasDerivAt_pow 2 r).const_add (lam ^ 2)
      have hden : HasDerivAt (fun u : ℝ => 6 * (lam ^ 2 + u ^ 2) ^ 3)
          (36 * r * (lam ^ 2 + r ^ 2) ^ 2) r := by
        have h := (hden_in.fun_pow 3).const_mul 6
        have hval : 6 * ((3 : ℕ) * (lam ^ 2 + r ^ 2) ^ (3 - 1) * (2 * r)) =
            36 * r * (lam ^ 2 + r ^ 2) ^ 2 := by norm_num; ring
        rwa [hval] at h
      have hq := hnum.fun_div hden (by positivity)
      have hval : ((4 * Real.pi ^ 2 * r ^ 3 * (r ^ 2 + 3 * lam ^ 2) + Real.pi ^ 2 * r ^ 4 * (2 * r)) *
          (6 * (lam ^ 2 + r ^ 2) ^ 3) -
          (Real.pi ^ 2 * r ^ 4 * (r ^ 2 + 3 * lam ^ 2)) * (36 * r * (lam ^ 2 + r ^ 2) ^ 2)) /
          (6 * (lam ^ 2 + r ^ 2) ^ 3) ^ 2 =
          2 * Real.pi ^ 2 * r ^ 3 * (lam ^ 4 / (lam ^ 2 + r ^ 2) ^ 4) := by
        field_simp; ring
      rwa [hval] at hq
    have hcont : Continuous (fun r : ℝ => 2 * Real.pi ^ 2 * r ^ 3 * (lam ^ 4 / (lam ^ 2 + r ^ 2) ^ 4)) :=
      (continuous_const.mul (continuous_pow 3)).mul
        (continuous_const.div ((continuous_const.add (continuous_pow 2)).pow 4) fun r => by positivity)
    have hint : ∫ r in (0 : ℝ)..R, 2 * Real.pi ^ 2 * r ^ 3 * (lam ^ 4 / (lam ^ 2 + r ^ 2) ^ 4) =
        bpstAntideriv lam R := by
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun r _ => hderiv_all r) (hcont.intervalIntegrable 0 R)]
      simp [bpstAntideriv]
    have hlt : bpstAntideriv lam R < Real.pi ^ 2 / 6 := by
      unfold bpstAntideriv
      rw [div_lt_div_iff₀ (by positivity) (by norm_num)]
      have hgap : (lam ^ 2 + R ^ 2) ^ 3 - R ^ 4 * (R ^ 2 + 3 * lam ^ 2) = lam ^ 6 + 3 * lam ^ 4 * R ^ 2 := by ring
      have hpos : 0 < Real.pi ^ 2 * (lam ^ 6 + 3 * lam ^ 4 * R ^ 2) := by positivity
      nlinarith
    exact ⟨hderiv_all R, hint, hlt⟩
  · -- (3) su(2) Jacobi identity and adjoint invariance
    intro a b c; dsimp only
    constructor
    · ext i; fin_cases i <;> simp <;> ring
    · simp [dotProduct, Fin.sum_univ_three]; ring
  · -- (4) Taubes threshold arithmetic
    intro bm k hk
    have h1 : (1 : ℝ) ≤ (k : ℝ) := le_trans (le_max_right _ _) hk
    have h2 : (4 / 3 : ℝ) * (bm : ℝ) ≤ (k : ℝ) := le_trans (le_max_left _ _) hk
    have h1z : 1 ≤ k := by exact_mod_cast h1
    have h2r : (4 * (bm : ℤ) : ℝ) ≤ (3 * k : ℝ) := by push_cast; linarith
    have h2z : 4 * (bm : ℤ) ≤ 3 * k := by exact_mod_cast h2r
    exact ⟨h1z, h2z⟩
