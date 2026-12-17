import OMAStatements.S_mo_228842

open OMA.S_mo_228842

namespace OMA.P_mo_228842

private lemma shiftS {n : ℕ} (s t r : ℝ) :
    (sheet s t : Coord n) + r • axis alongS = sheet (s + r) t := by
  simp only [sheet, add_smul]
  abel

private lemma shiftT {n : ℕ} (s t r : ℝ) :
    (sheet s t : Coord n) + r • axis alongT = sheet s (t + r) := by
  simp only [sheet, add_smul]
  abel

private lemma coordS {n : ℕ} (f : Coord n → ℝ) (s t : ℝ) :
    coordDeriv alongS f (sheet s t) = deriv (fun u => f (sheet u t)) s := by
  unfold coordDeriv
  simp_rw [shiftS]
  simpa only [add_zero] using deriv_comp_const_add (fun u => f (sheet u t)) s 0

private lemma coordT {n : ℕ} (f : Coord n → ℝ) (s t : ℝ) :
    coordDeriv alongT f (sheet s t) = deriv (fun v => f (sheet s v)) t := by
  unfold coordDeriv
  simp_rw [shiftT]
  simpa only [add_zero] using deriv_comp_const_add (fun v => f (sheet s v)) t 0

private lemma sectionalFormula {n : ℕ} (g : MetricCoeffs n) (w : ℝ → ℝ) (s t : ℝ)
    (hw : 0 < w s)
    (hSheet : ∀ i j u v, g i j (sheet u v) = if i = j then diagonal (w u) i else 0)
    (hGeo : ∀ k, christoffel g (sheet s t) alongS alongS k = 0) :
    sectional g (sheet s t) (w s) =
      -deriv (deriv w) s / (2 * w s) + (deriv w s)^2 / (4 * (w s)^2) +
        mixedNormSq g (sheet s t) / w s := by
  have hSS (u v : ℝ) : g alongS alongS (sheet u v) = 1 := by
    simp [hSheet, diagonal, alongS, alongT]
  have hST (u v : ℝ) : g alongS alongT (sheet u v) = 0 := by
    simp [hSheet, alongS, alongT]
  have hTS (u v : ℝ) : g alongT alongS (sheet u v) = 0 := by
    simp [hSheet, alongS, alongT]
  have hTT (u v : ℝ) : g alongT alongT (sheet u v) = w u := by
    simp [hSheet, diagonal]
  have dTST (u v : ℝ) : coordDeriv alongT (g alongS alongT) (sheet u v) = 0 := by
    rw [coordT]
    simp [hST]
  have dTSS (u v : ℝ) : coordDeriv alongT (g alongS alongS) (sheet u v) = 0 := by
    rw [coordT]
    simp [hSS]
  have dSTT (u v : ℝ) : coordDeriv alongS (g alongT alongT) (sheet u v) = deriv w u := by
    rw [coordS]
    simp [hTT]
  have dSTST : coordDeriv alongS (coordDeriv alongT (g alongS alongT)) (sheet s t) = 0 := by
    rw [coordS]
    simp [dTST]
  have dSSTT : coordDeriv alongS (coordDeriv alongS (g alongT alongT)) (sheet s t) =
      deriv (deriv w) s := by
    rw [coordS]
    simp [dSTT]
  have dTTSS : coordDeriv alongT (coordDeriv alongT (g alongS alongS)) (sheet s t) = 0 := by
    rw [coordT]
    simp [dTSS]
  have mixedS : christoffel g (sheet s t) alongS alongT alongS = 0 := by
    unfold christoffel
    rw [coordS, coordS, dTSS]
    simp [hST, hTS]
  have mixedT : christoffel g (sheet s t) alongS alongT alongT = deriv w s / 2 := by
    unfold christoffel
    rw [dSTT, dTST]
    ring
  unfold sectional mixedNormSq
  rw [dSTST, dSSTT, dTTSS, Fintype.sum_sum_type, Fintype.sum_bool]
  simp only [hGeo, zero_mul, sub_zero, add_zero]
  change
    (0 - deriv (deriv w) s / 2 +
      ((diagonal (w s) alongT)⁻¹ * (christoffel g (sheet s t) alongS alongT alongT)^2 +
       (diagonal (w s) alongS)⁻¹ * (christoffel g (sheet s t) alongS alongT alongS)^2 +
       ∑ k : Fin n, (diagonal (w s) (.inr k))⁻¹ *
         (christoffel g (sheet s t) alongS alongT (.inr k))^2)) / w s = _
  rw [mixedT, mixedS]
  simp [diagonal, alongS, alongT]
  field_simp [ne_of_gt hw]
  all_goals ring

private lemma intrinsicSheet (w : ℝ → ℝ) (i j : Index 0) (s t : ℝ) :
    intrinsic w i j (sheet s t) = if i = j then diagonal (w s) i else 0 := by
  have hs : (sheet s t : Coord 0) alongS = s := by
    simp [sheet, axis, alongS, alongT]
  simp only [intrinsic, hs]

private lemma intrinsicGeo (w : ℝ → ℝ) (s t : ℝ) (k : Index 0) :
    christoffel (intrinsic w) (sheet s t) alongS alongS k = 0 := by
  rcases k with (i | k)
  · cases i
    · change christoffel (intrinsic w) (sheet s t) alongS alongS alongS = 0
      simp only [christoffel, coordS, intrinsicSheet]
      simp [diagonal, alongS, alongT]
    · change christoffel (intrinsic w) (sheet s t) alongS alongS alongT = 0
      simp only [christoffel, coordS, coordT, intrinsicSheet]
      simp [diagonal, alongS, alongT]
  · exact Fin.elim0 k

end OMA.P_mo_228842

theorem OMA.solution : type_of% @OMA.S_mo_228842.main := by
  intro n g w a b s t _ _ _ hw _ _ _ hSheet hGeo
  have hAmbient := OMA.P_mo_228842.sectionalFormula g w s t hw hSheet hGeo
  have hGaussian : gaussian w s t =
      -deriv (deriv w) s / (2 * w s) + (deriv w s)^2 / (4 * (w s)^2) := by
    unfold gaussian
    rw [OMA.P_mo_228842.sectionalFormula (intrinsic w) w s t hw
      (OMA.P_mo_228842.intrinsicSheet w) (OMA.P_mo_228842.intrinsicGeo w s t)]
    simp [mixedNormSq]
  have hCorrection : 0 ≤ mixedNormSq g (sheet s t) / w s := by
    apply div_nonneg _ hw.le
    exact Finset.sum_nonneg fun k _ => sq_nonneg _
  refine ⟨hGaussian, ?_, ?_⟩
  · rw [hGaussian, hAmbient, add_sub_cancel_right]
  · rw [hGaussian, hAmbient]
    exact le_add_of_nonneg_right hCorrection
