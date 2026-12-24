import OMAStatements.S_mo_392192
import Mathlib.Algebra.Field.MinimalAxioms
import Mathlib.Algebra.Field.Basic

-- Credit: @pankajarm

open OMA.S_mo_392192

namespace OMA.P_mo_392192

instance polarField (F : PolarField) : Field F.K :=
  letI : Add F.K := ⟨F.add⟩
  letI : Mul F.K := ⟨F.mul⟩
  letI : Neg F.K := ⟨F.neg⟩
  letI : Inv F.K := ⟨F.inv⟩
  letI : Zero F.K := ⟨F.zero⟩
  letI : One F.K := ⟨F.one⟩
  Field.ofMinimalAxioms F.K F.add_assoc F.zero_add
    (fun a => (F.add_comm (F.neg a) a).trans (F.add_neg a))
    F.mul_assoc F.mul_comm F.one_mul F.mul_inv F.inv_zero
    F.left_distrib ⟨F.one, F.zero, F.one_ne_zero⟩

lemma npow_eq (F : PolarField) (a : F.K) (n : ℕ) :
    OMA.S_mo_392192.npow F a n = a ^ n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [OMA.S_mo_392192.npow, pow_succ]
    exact congrArg (fun x : F.K => x * a) ih

lemma zpow_eq (F : PolarField) (a : F.K) (n : ℤ) :
    OMA.S_mo_392192.zpow F a n = a ^ n := by
  cases n with
  | ofNat n => exact npow_eq F a n
  | negSucc n => exact congrArg (fun x : F.K => x⁻¹) (npow_eq F a (n + 1))

lemma chart_frame (F : PolarField) (GL : DetGroup F)
    (Atl : AtlasCocycle GL) (χ : Char1D GL) :
    (∀ s, IsChartSection Atl χ s →
        IsFrameEquiv Atl χ (chartToFrame Atl χ s) ∧
        ∀ i, frameToChart Atl (chartToFrame Atl χ s) i = s i) ∧
      (∀ σ, IsFrameEquiv Atl χ σ →
        IsChartSection Atl χ (frameToChart Atl σ) ∧
        ∀ i A, chartToFrame Atl χ (frameToChart Atl σ) i A = σ i A) := by
  have hχ (A : GL.G) : χ.chi A ≠ (0 : F.K) := χ.chi_ne_zero A
  constructor
  · intro s hs
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · intro i j A
      change (χ.chi A)⁻¹ * s i = (χ.chi (GL.mul (Atl.g j i) A))⁻¹ * s j
      rw [χ.chi_mul]
      have hji : s j = χ.chi (Atl.g j i) * s i := hs j i
      change (χ.chi A)⁻¹ * s i =
        (χ.chi (Atl.g j i) * χ.chi A)⁻¹ * s j
      rw [hji, mul_inv_rev, mul_assoc, inv_mul_cancel_left₀ (hχ (Atl.g j i))]
    · intro i A B
      change (χ.chi (GL.mul A B))⁻¹ * s i =
        (χ.chi B)⁻¹ * ((χ.chi A)⁻¹ * s i)
      rw [χ.chi_mul]
      change (χ.chi A * χ.chi B)⁻¹ * s i = _
      rw [mul_inv_rev, mul_assoc]
    · intro i
      change (χ.chi GL.one)⁻¹ * s i = s i
      rw [χ.chi_one]
      change (1 : F.K)⁻¹ * s i = s i
      rw [inv_one, one_mul]
  · intro σ hσ
    have he (i : Atl.I) (A : GL.G) :
        σ i A = (χ.chi A)⁻¹ * σ i GL.one := by
      have h := hσ.2 i GL.one A
      rw [GL.one_mul] at h
      exact h
    constructor
    · intro i j
      have hglue := hσ.1 j i GL.one
      rw [GL.mul_one, he i (Atl.g i j)] at hglue
      change σ i GL.one = χ.chi (Atl.g i j) * σ j GL.one
      rw [hglue, mul_inv_cancel_left₀ (hχ (Atl.g i j))]
    · intro i A
      exact (he i A).symm

end OMA.P_mo_392192

open OMA.P_mo_392192

theorem OMA.solution : type_of% @OMA.S_mo_392192.main := by
  refine ⟨?_, chart_frame, ?_, ?_⟩
  · intro F GL w w1 w2 A B
    have hdet (X : GL.G) : GL.det X ≠ (0 : F.K) := GL.det_ne_zero X
    have habs (X : GL.G) : F.abs (GL.det X) ≠ (0 : F.K) := F.abs_ne_zero _ (hdet X)
    have hsquare : F.sgn (GL.det A) * F.sgn (GL.det A) = (1 : F.K) :=
      F.sgn_sq _ (hdet A)
    have hsign : F.sgn (GL.det A) ^ (2 * w : ℤ) = (1 : F.K) := by
      rw [_root_.zpow_mul, zpow_two, hsquare, one_zpow]
    have hpolar : GL.det A = F.sgn (GL.det A) * F.abs (GL.det A) :=
      (F.sgn_mul_abs _).symm
    have heven : GL.det A ^ (2 * w : ℤ) = F.abs (GL.det A) ^ (2 * w : ℤ) :=
      calc
        _ = (F.sgn (GL.det A) * F.abs (GL.det A)) ^ (2 * w : ℤ) :=
          congrArg (fun x : F.K => x ^ (2 * w : ℤ)) hpolar
        _ = _ := by rw [mul_zpow, hsign, one_mul]
    have hdensity : densityChar GL w (GL.mul A B) =
        F.mul (densityChar GL w A) (densityChar GL w B) := by
      simp only [densityChar, GL.det_mul, F.abs_mul, zpow_eq]
      exact mul_zpow _ _ _
    have horient : orientChar GL (GL.mul A B) =
        F.mul (orientChar GL A) (orientChar GL B) := by
      simp only [orientChar, GL.det_mul, F.sgn_mul]
    refine ⟨hdensity, horient, ?_, ?_, ?_, hsquare, ?_, ?_, ?_⟩
    · simp only [pseudoDensityChar, hdensity, horient]
      change (orientChar GL A * orientChar GL B) * (densityChar GL w A * densityChar GL w B) =
        (orientChar GL A * densityChar GL w A) * (orientChar GL B * densityChar GL w B)
      ac_rfl
    · simp only [detChar, GL.det_mul, zpow_eq]
      exact mul_zpow _ _ _
    · simp only [densityChar, zpow_eq]
      exact zpow_add₀ (habs A) w1 w2
    · simp only [pseudoDensityChar, orientChar, densityChar, zpow_eq, zpow_one]
      exact hpolar.symm
    · simpa only [densityChar, detChar, zpow_eq] using heven.symm
    · have hodd : GL.det A ^ (2 * w + 1 : ℤ) =
          F.sgn (GL.det A) * F.abs (GL.det A) ^ (2 * w + 1 : ℤ) := by
        rw [zpow_add₀ (hdet A), zpow_add₀ (habs A), heven, zpow_one, zpow_one]
        calc
          _ = F.abs (GL.det A) ^ (2 * w : ℤ) * (F.sgn (GL.det A) * F.abs (GL.det A)) :=
            congrArg (fun x : F.K => F.abs (GL.det A) ^ (2 * w : ℤ) * x) hpolar
          _ = _ := by ac_rfl
      simp only [pseudoDensityChar, orientChar, densityChar, detChar, zpow_eq]
      exact hodd.symm
  · intro F GL Atl h w i j
    exact (congrArg (fun x => F.mul x (densityChar GL w (Atl.g i j))) (h i j)).trans (F.one_mul _)
  · intro F
    constructor
    · intro s0 s1 h0 h1
      rw [F.sgn_one, F.one_mul] at h0
      rw [F.sgn_neg_one] at h1
      have h : s1 = -(1 : F.K) * s1 := h0.symm.trans h1
      rw [neg_mul, one_mul] at h
      have hz : ((1 : F.K) + 1) * s1 = 0 := by
        calc
          _ = s1 + s1 := by rw [add_mul, one_mul]
          _ = s1 + -s1 := congrArg (fun x => s1 + x) h
          _ = 0 := add_neg_cancel s1
      rcases mul_eq_zero.mp hz with htwo | hs
      · exact (F.two_ne_zero htwo).elim
      · exact ⟨h0.trans hs, hs⟩
    · intro w
      refine ⟨?_, ?_, F.one_ne_zero⟩
      · rw [F.abs_one, zpow_eq]
        change (1 : F.K) = 1 ^ w * 1
        rw [one_zpow, one_mul]
      · rw [F.abs_neg_one, zpow_eq]
        change (1 : F.K) = 1 ^ w * 1
        rw [one_zpow, one_mul]
