import OMAStatements.S_mo_445326

-- Problem: mo-445326
-- Credit: @apullin

open OMA.S_mo_445326 Matrix
namespace Spin445326

section Quat
open Quaternion
variable (a b c d q : Quaternion ℝ)

theorem cycleRe : (a * b).re = (b * a).re := by
  simp only [re_mul]
  ring

theorem adjRe : (a * star b).re = (b * star a).re := by
  rw [← re_star (a * star b), star_mul, star_star]

theorem leftRe :
    (a * b * star (a * c)).re = a.normSq * (b * star c).re := by
  rw [star_mul, ← mul_assoc, cycleRe, ← mul_assoc, ← mul_assoc, star_mul_self,
    coe_mul_eq_smul, smul_mul_assoc, re_smul, smul_eq_mul]

theorem rightRe :
    (b * a * star (c * a)).re = a.normSq * (b * star c).re := by
  rw [star_mul, ← mul_assoc, mul_assoc b, self_mul_star, mul_coe_eq_smul,
    smul_mul_assoc, re_smul, smul_eq_mul]

-- Multiply the trace identity for q d* c by q to reduce the mixed term.
theorem sandwich :
    q * star d * c * q = (2 * (c * q * star d).re) • q - q.normSq • (star c * d) := by
  have hr : (c * q * star d).re = (q * star d * c).re := by
    rw [mul_assoc, cycleRe c]
  rw [hr, eq_sub_iff_add_eq, ← coe_mul_eq_smul _ q, ← self_add_star', add_mul,
    star_mul, star_mul, star_star, mul_assoc _ (d * star q), mul_assoc d,
    star_mul_self, mul_coe_eq_smul, mul_smul_comm]

theorem revRe : (b * star q * star a).re = (a * q * star b).re := by
  rw [← re_star (a * q * star b), star_mul, star_star, star_mul, ← mul_assoc]

theorem crossL :
    (a * star c * star (a * q * star d)).re = a.normSq * (c * q * star d).re := by
  rw [mul_assoc a q, leftRe, adjRe (star c), star_star, cycleRe _ c, ← mul_assoc]

theorem crossR :
    (a * star c * star (b * star q * star c)).re = c.normSq * (a * q * star b).re := by
  rw [rightRe, normSq_star, star_mul, star_star, ← mul_assoc]

theorem crossMix :
    (a * q * star d * star (b * star q * star c)).re =
      2 * (c * q * star d).re * (a * q * star b).re -
      q.normSq * (a * star c * d * star b).re := by
  rw [star_mul, star_star, star_mul, star_star, ← mul_assoc, ← mul_assoc,
    mul_assoc a q, mul_assoc a, mul_assoc a, sandwich, mul_sub, sub_mul,
    mul_smul_comm, mul_smul_comm, smul_mul_assoc, smul_mul_assoc,
    re_sub, re_smul, re_smul, smul_eq_mul, smul_eq_mul, ← mul_assoc a]

theorem normFour (x y z w : Quaternion ℝ) (u v : ℝ) :
    normSq (u • x + v • y + z + w) =
      u^2 * x.normSq + v^2 * y.normSq + z.normSq + w.normSq +
      2 * (u*v*(x * star y).re + u*(x * star z).re + u*(x * star w).re +
        v*(y * star z).re + v*(y * star w).re + (z * star w).re) := by
  simp only [normSq_add, normSq_smul, add_mul, Quaternion.star_smul,
    smul_mul_assoc, mul_smul_comm, re_add, re_smul, smul_eq_mul]
  ring

set_option maxHeartbeats 800000 in
theorem preserveH (h : isSL2H a b c d) (X : ℝ × ℝ × Quaternion ℝ) :
    q51 (actH a b c d X) = q51 X := by
  obtain ⟨t, x, q⟩ := X
  unfold isSL2H at h
  dsimp only [actH, q51]
  rw [normFour, crossL, crossR, crossL b d c (star q)]
  have h' := crossR b a d (star q)
  rw [star_star, revRe a b q] at h'
  rw [h', revRe c d, crossMix, star_mul b (star d), star_star, ← mul_assoc (a * star c)]
  simp only [map_mul, normSq_star]
  linear_combination (t^2 - x^2 - q.normSq) * h

-- Once the off-diagonal entries vanish, test on 1, i and j.
theorem scalarH (ha : a.normSq = 1) (h : ∀ q, a * q * star d = q) :
    a = 1 ∧ d = 1 ∨ a = -1 ∧ d = -1 := by
  have had : a * star d = 1 := by simpa using h 1
  have hda : star a * a = 1 := by rw [star_mul_self, ha, coe_one]
  have he : star a = star d := by
    calc
      star a = star a * (a * star d) := by rw [had, mul_one]
      _ = star d := by rw [← mul_assoc, hda, one_mul]
  have hc (q : Quaternion ℝ) : a * q = q * a := by
    calc
      a * q = a * q * (star d * a) := by rw [← he, hda, mul_one]
      _ = q * a := by rw [← mul_assoc, h]
  have hi := hc ⟨0,1,0,0⟩
  have hj := hc ⟨0,0,1,0⟩
  have h₁ := congrArg (fun z : Quaternion ℝ => z.imK) hj
  have h₂ := congrArg (fun z : Quaternion ℝ => z.imK) hi
  have h₃ := congrArg (fun z : Quaternion ℝ => z.imJ) hi
  erw [imK_mul a, imK_mul _ a] at h₁ h₂
  erw [imJ_mul a, imJ_mul _ a] at h₃
  simp at h₁ h₂ h₃
  have hs : star a = a := by
    apply Quaternion.ext <;> simp <;> linarith
  have haa : a ^ 2 = 1 := by rwa [hs, ← sq] at hda
  have : a = d := star_injective he
  subst d
  simpa using sq_eq_one_iff.mp haa

theorem kernelH :
    (∀ X, actH a b c d X = X) ↔
      (a = 1 ∧ b = 0 ∧ c = 0 ∧ d = 1) ∨ (a = -1 ∧ b = 0 ∧ c = 0 ∧ d = -1) := by
  constructor
  · intro h
    have hp := h (1, 1, 0)
    have hm := h (1, -1, 0)
    simp [actH] at hp hm
    have ha : normSq a = 1 := by linarith [hp.1, hp.2.1]
    have hb : b = 0 := normSq_eq_zero.mp (by linarith [hm.1, hm.2.1])
    have hc : c = 0 := normSq_eq_zero.mp (by linarith [hp.1, hp.2.1])
    subst b c
    have hq (q : Quaternion ℝ) : a * q * star d = q := by
      simpa [actH] using congrArg (fun X => X.2.2) (h (0, 0, q))
    simpa using scalarH a d ha hq
  · rintro (⟨rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl⟩) ⟨t,x,q⟩ <;>
      simp [actH] <;> constructor <;> ring

theorem futureH (h : isSL2H a b c d) :
    0 < (actH a b c d (1,0,0)).1 := by
  simp [actH]
  have ha : 0 ≤ normSq a := normSq_nonneg
  have hb : 0 ≤ normSq b := normSq_nonneg
  have hc : 0 ≤ normSq c := normSq_nonneg
  have hd : 0 ≤ normSq d := normSq_nonneg
  by_contra! he
  have ea : a = 0 := normSq_eq_zero.mp (by linarith)
  have eb : b = 0 := normSq_eq_zero.mp (by linarith)
  simp [isSL2H, ea, eb] at h
end Quat

-- The three matrix models contain I, the first diagonal projector and the swap.
-- After fixing I, fixing the other two is equivalent to commuting with them.
theorem signMatrices {K : Type} [Field K] (A B : Matrix (Fin 2) (Fin 2) K)
    (detA : A.det = 1) (hi : A * 1 * B = 1)
    (hd : A * !![1,0;0,0] * B = !![1,0;0,0])
    (hj : A * !![0,1;1,0] * B = !![0,1;1,0]) :
    (A = 1 ∧ B = 1) ∨ (A = -1 ∧ B = -1) := by
  rw [Matrix.mul_one] at hi
  have comm (X : Matrix (Fin 2) (Fin 2) K) (h : A * X * B = X) : A * X = X * A := by
    have e := congrArg (· * A) h
    rwa [Matrix.mul_assoc (A * X), mul_eq_one_comm.mp hi, Matrix.mul_one] at e
  have h₁ := congrArg (fun X => X 0 1) (comm _ hd)
  have h₂ := congrArg (fun X => X 1 0) (comm _ hd)
  have h₃ := congrArg (fun X => X 0 1) (comm _ hj)
  simp [Matrix.mul_apply, Fin.sum_univ_two] at h₁ h₂ h₃
  rw [Matrix.det_fin_two] at detA
  have hs : A 0 0 ^ 2 = 1 := by
    rw [sq, ← detA, ← h₃, h₂, mul_zero, sub_zero]
  rcases sq_eq_one_iff.mp hs with h | h
  · have e : A = 1 := by
      ext i j
      fin_cases i <;> fin_cases j <;> simp [Matrix.one_apply, h₁.symm, h₂, ← h₃, h]
    exact Or.inl ⟨e, by simpa [e] using hi⟩
  · have e : A = -1 := by
      ext i j
      fin_cases i <;> fin_cases j <;> simp [Matrix.one_apply, h₁.symm, h₂, ← h₃, h]
    exact Or.inr ⟨e, by simpa [e, neg_eq_iff_eq_neg] using hi⟩

section RCase
variable (g : Matrix.SpecialLinearGroup (Fin 2) ℝ) (v : Fin 3 → ℝ)

theorem encodeR :
    symMatR (actR g v) = (g : Matrix (Fin 2) (Fin 2) ℝ) * symMatR v * (g : Matrix (Fin 2) (Fin 2) ℝ)ᵀ := by
  ext i j
  all_goals fin_cases i <;> fin_cases j <;>
    simp [actR, symMatR, Matrix.mul_apply, Fin.sum_univ_two] <;> ring

theorem injR : Function.Injective symMatR := by
  intro x y hxy
  have h₁ := congrArg (fun M => M 0 0) hxy
  have h₂ := congrArg (fun M => M 1 1) hxy
  have h₃ := congrArg (fun M => M 0 1) hxy
  simp [symMatR] at h₁ h₂ h₃
  funext i
  fin_cases i <;> simp <;> linarith

theorem detR : (symMatR v).det = (q21 v : ℝ) := by
  simp [symMatR, q21, Matrix.det_fin_two] <;> ring

theorem composeR (g' : Matrix.SpecialLinearGroup (Fin 2) ℝ) :
    actR (g * g') v = actR g (actR g' v) := by
  apply injR
  simp only [encodeR, Matrix.SpecialLinearGroup.coe_mul,
    Matrix.transpose_mul, Matrix.mul_assoc]

theorem preserveR : q21 (actR g v) = q21 v := by
  rw [← detR, ← detR, encodeR]
  simp [Matrix.det_mul]

theorem futureR : 0 < actR g ![1, 0, 0] 0 := by
  have hp := preserveR g ![1, 0, 0]
  have ht : 0 ≤ actR g ![1, 0, 0] 0 := by
    simp [actR, symMatR, Matrix.mul_apply, Fin.sum_univ_two, ← sq]
    positivity
  simp [q21] at hp
  nlinarith

theorem kernelR :
    (∀ w, actR g w = w) ↔
      (g : Matrix (Fin 2) (Fin 2) ℝ) = 1 ∨ (g : Matrix (Fin 2) (Fin 2) ℝ) = -1 := by
  constructor
  · intro hf
    have fixM (w : Fin 3 → ℝ) : (g : Matrix (Fin 2) (Fin 2) ℝ) * symMatR w * (g : Matrix (Fin 2) (Fin 2) ℝ)ᵀ = symMatR w := by
      rw [← encodeR, hf]
    have hi : symMatR ![1, 0, 0] = 1 := by
      ext i j
      fin_cases i <;> fin_cases j <;> simp [symMatR, Matrix.one_apply]
    have hI := fixM ![1, 0, 0]
    rw [hi] at hI
    have hP := fixM ![1/2, 1/2, 0]
    have hJ := fixM ![0, 0, 1]
    norm_num [symMatR] at hP hJ
    rcases signMatrices _ _ g.property hI hP hJ with ⟨e,f⟩ | ⟨e,f⟩
    · exact Or.inl e
    · exact Or.inr e
  · rintro (e | e) w <;> apply injR <;>
      simp [encodeR, e]

end RCase

section CCase
variable (g : Matrix.SpecialLinearGroup (Fin 2) ℂ) (v : Fin 4 → ℝ)

theorem encodeC :
    hermMatC (actC g v) = (g : Matrix (Fin 2) (Fin 2) ℂ) * hermMatC v * (g : Matrix (Fin 2) (Fin 2) ℂ)ᴴ := by
  have hv : (hermMatC v)ᴴ = hermMatC v := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [hermMatC, Complex.star_def, sub_eq_add_neg]
  let M := (g : Matrix (Fin 2) (Fin 2) ℂ) * hermMatC v * (g : Matrix (Fin 2) (Fin 2) ℂ)ᴴ
  have hm : Mᴴ = M := by simp [M, conjTranspose_mul, hv, Matrix.mul_assoc]
  have h (i j : Fin 2) : star (M j i) = M i j := congrArg (fun A => A i j) hm
  have hz (i : Fin 2) : (M i i).im = 0 := by
    have e := congrArg Complex.im (h i i)
    simp [Complex.star_def] at e
    linarith
  change hermMatC ![((M 0 0).re + (M 1 1).re) / 2, ((M 0 0).re - (M 1 1).re) / 2,
    (M 0 1).re, (M 0 1).im] = M
  have hl := (h 1 0).symm
  ext i j
  fin_cases i <;> fin_cases j <;> apply Complex.ext <;>
    simp [hermMatC, hl, Complex.star_def, hz] <;> ring

theorem injC : Function.Injective hermMatC := by
  intro x y hxy
  have h₁ := congrArg (fun M => (M 0 0).re) hxy
  have h₂ := congrArg (fun M => (M 1 1).re) hxy
  have h₃ := congrArg (fun M => (M 0 1).re) hxy
  have h₄ := congrArg (fun M => M 0 1 |>.im) hxy
  simp [hermMatC] at h₁ h₂ h₃ h₄
  funext i
  fin_cases i <;> simp <;> linarith

theorem detC : (hermMatC v).det = (q31 v : ℂ) := by
  apply Complex.ext <;> simp [hermMatC, q31, Matrix.det_fin_two, sq] <;> ring

theorem composeC (g' : Matrix.SpecialLinearGroup (Fin 2) ℂ) :
    actC (g * g') v = actC g (actC g' v) := by
  apply injC
  simp only [encodeC, Matrix.SpecialLinearGroup.coe_mul,
    Matrix.conjTranspose_mul, Matrix.mul_assoc]

theorem preserveC : q31 (actC g v) = q31 v := by
  apply Complex.ofReal_injective
  rw [← detC, ← detC, encodeC]
  simp [Matrix.det_mul]

theorem futureC : 0 < actC g ![1, 0, 0, 0] 0 := by
  have hp := preserveC g ![1, 0, 0, 0]
  have ht : 0 ≤ actC g ![1, 0, 0, 0] 0 := by
    simp [actC, hermMatC, Matrix.mul_apply, Fin.sum_univ_two, Complex.star_def, ← sq]
    positivity
  simp [q31] at hp
  nlinarith

theorem kernelC :
    (∀ w, actC g w = w) ↔
      (g : Matrix (Fin 2) (Fin 2) ℂ) = 1 ∨ (g : Matrix (Fin 2) (Fin 2) ℂ) = -1 := by
  constructor
  · intro hf
    have fixM (w : Fin 4 → ℝ) : (g : Matrix (Fin 2) (Fin 2) ℂ) * hermMatC w * (g : Matrix (Fin 2) (Fin 2) ℂ)ᴴ = hermMatC w := by
      rw [← encodeC, hf]
    have hi : hermMatC ![1, 0, 0, 0] = 1 := by
      ext i j
      fin_cases i <;> fin_cases j <;> simp [hermMatC, Matrix.one_apply]
    have hI := fixM ![1, 0, 0, 0]
    rw [hi] at hI
    have hP := fixM ![1/2, 1/2, 0, 0]
    have hJ := fixM ![0, 0, 1, 0]
    simp [hermMatC] at hP hJ
    norm_num at hP
    rcases signMatrices _ _ g.property hI hP hJ with ⟨e,f⟩ | ⟨e,f⟩
    · exact Or.inl e
    · exact Or.inr e
  · rintro (e | e) w <;> apply injC <;>
      simp [encodeC, e]

end CCase

section SplitCase
variable (g h : Matrix.SpecialLinearGroup (Fin 2) ℝ) (v : Fin 4 → ℝ)

theorem encodeSplit :
    matSplit (actSplit g h v) = (g : Matrix (Fin 2) (Fin 2) ℝ) * matSplit v * (h : Matrix (Fin 2) (Fin 2) ℝ)ᵀ := by
  ext i j
  all_goals fin_cases i <;> fin_cases j <;>
    simp [actSplit, matSplit, Matrix.mul_apply, Fin.sum_univ_two] <;> ring

theorem injSplit : Function.Injective matSplit := by
  intro x y hxy
  have h₁ := congrArg (fun M => M 0 0) hxy
  have h₂ := congrArg (fun M => M 1 1) hxy
  have h₃ := congrArg (fun M => M 0 1) hxy
  have h₄ := congrArg (fun M => M 1 0) hxy
  simp [matSplit] at h₁ h₂ h₃ h₄
  funext i
  fin_cases i <;> simp <;> linarith

theorem detSplit : (matSplit v).det = (q22 v : ℝ) := by
  simp [matSplit, q22, Matrix.det_fin_two] <;> ring

theorem composeSplit (g' h' : Matrix.SpecialLinearGroup (Fin 2) ℝ) :
    actSplit (g * g') (h * h') v = actSplit g h (actSplit g' h' v) := by
  apply injSplit
  simp only [encodeSplit, Matrix.SpecialLinearGroup.coe_mul,
    Matrix.transpose_mul, Matrix.mul_assoc]

theorem preserveSplit : q22 (actSplit g h v) = q22 v := by
  rw [← detSplit, ← detSplit, encodeSplit]
  simp [Matrix.det_mul]


theorem kernelSplit :
    (∀ w, actSplit g h w = w) ↔
      ((g : Matrix (Fin 2) (Fin 2) ℝ) = 1 ∧ (h : Matrix (Fin 2) (Fin 2) ℝ) = 1) ∨
      ((g : Matrix (Fin 2) (Fin 2) ℝ) = -1 ∧ (h : Matrix (Fin 2) (Fin 2) ℝ) = -1) := by
  constructor
  · intro hf
    have fixM (w : Fin 4 → ℝ) : (g : Matrix (Fin 2) (Fin 2) ℝ) * matSplit w * (h : Matrix (Fin 2) (Fin 2) ℝ)ᵀ = matSplit w := by
      rw [← encodeSplit, hf]
    have hi : matSplit ![1, 0, 0, 0] = 1 := by
      ext i j
      fin_cases i <;> fin_cases j <;> simp [matSplit, Matrix.one_apply]
    have hI := fixM ![1, 0, 0, 0]
    rw [hi] at hI
    have hP := fixM ![1/2, 1/2, 0, 0]
    have hJ := fixM ![0, 0, 0, 1]
    simp [matSplit] at hP hJ
    norm_num at hP
    rcases signMatrices _ _ g.property hI hP hJ with ⟨e,f⟩ | ⟨e,f⟩
    · exact Or.inl ⟨e, by simpa using congrArg Matrix.transpose f⟩
    · exact Or.inr ⟨e, by simpa using congrArg Matrix.transpose f⟩
  · rintro (⟨e,f⟩ | ⟨e,f⟩) w <;> apply injSplit <;>
      simp [encodeSplit, e, f]

end SplitCase

end Spin445326

open Spin445326

theorem OMA.solution : type_of% @OMA.S_mo_445326.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro g₁ g₂ v
    exact ⟨composeR g₁ v g₂, preserveR g₁ v, futureR g₁, kernelR g₁⟩
  · intro g₁ g₂ v
    exact ⟨composeC g₁ v g₂, preserveC g₁ v, futureC g₁, kernelC g₁⟩
  · intro g₁ g₂ h₁ h₂ w
    exact ⟨composeSplit g₁ h₁ w g₂ h₂, preserveSplit g₁ h₁ w, kernelSplit g₁ h₁⟩
  · intro a b c d h
    exact ⟨preserveH a b c d h, futureH a b c d h, kernelH a b c d⟩

