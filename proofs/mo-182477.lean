import OMAStatements.S_mo_182477

/-! ## Finite-dimensional spin spectrum and common commutant -/

section
open Polynomial Matrix Complex
namespace OMA.S_mo_182477
noncomputable section

private def spinOp (m : ℕ) (a b c : ℂ) : ℂ[X] →ₗ[ℂ] ℂ[X] where
  toFun p := (m:ℂ[X]) * (C a + C b * X) * p +
    (C c - 2 * C a * X - C b * X^2) * derivative p
  map_add' p q := by simp [mul_add]; ring
  map_smul' t p := by simp [Polynomial.smul_eq_C_mul]; ring

private theorem spinOp_mul (m n : ℕ) (a b c : ℂ) (p q : ℂ[X]) :
    spinOp (m+n) a b c (p*q) = spinOp m a b c p * q + p * spinOp n a b c q := by
  simp [spinOp, derivative_mul]; ring

private theorem spinOp_eigenPow (m : ℕ) (a b c ev : ℂ) (p : ℂ[X])
    (h : spinOp 1 a b c p = C ev * p) :
    spinOp m a b c (p^m) = C ((m:ℂ)*ev)*p^m := by
  induction m with
  | zero => simp [spinOp]
  | succ m ih => rw [pow_succ, spinOp_mul, ih, h]; simp [Nat.cast_succ, map_add, map_mul]; ring

private def linearPoly (a b : ℂ) : ℂ[X] := C a + C b * X

private theorem linearPoly_eigen (a b c ev : ℂ) (h : a^2+b*c=ev^2) :
    spinOp 1 a b c (linearPoly (a+ev) b) = C ev * linearPoly (a+ev) b := by
  have hh := congrArg (C : ℂ → ℂ[X]) h
  simp [linearPoly, spinOp] at *
  linear_combination hh

private def powerMatrix (m : ℕ) (a b c : ℂ) : Matrix (Fin (m+1)) (Fin (m+1)) ℂ :=
  fun i j => (spinOp m a b c (X ^ (j:ℕ))).coeff i

private theorem powerMatrix_action (m : ℕ) (a b c : ℂ) (p : ℂ[X]) (hp : p.natDegree ≤ m) :
    (powerMatrix m a b c).mulVec (fun i => p.coeff i) = fun i : Fin (m+1) => (spinOp m a b c p).coeff i := by
  have he : p = ∑ k : Fin (m+1), p.coeff k • (X : ℂ[X])^(k:ℕ) := by
    rw [Fin.sum_univ_eq_sum_range (fun k : ℕ => p.coeff k • (X : ℂ[X])^k)]
    simpa only [Polynomial.smul_eq_C_mul] using p.as_sum_range_C_mul_X_pow' (Nat.lt_succ_of_le hp)
  funext i
  conv_rhs => rw [he]
  simp [Matrix.mulVec, dotProduct, powerMatrix, mul_comm]

private theorem powerMatrix_has (m : ℕ) (a b c μ : ℂ) (p : ℂ[X]) (hp : p ≠ 0)
    (hd : p.natDegree ≤ m) (he : spinOp m a b c p = C μ * p) :
    μ ∈ spectrum ℂ (powerMatrix m a b c) := by
  rw [← Matrix.spectrum_toLin', ← Module.End.hasEigenvalue_iff_mem_spectrum]
  apply Module.End.hasEigenvalue_of_hasEigenvector (x := fun i : Fin (m+1) => p.coeff i)
  constructor
  · apply Module.End.mem_eigenspace_iff.mpr
    change (powerMatrix m a b c).mulVec _ = _
    rw [powerMatrix_action _ _ _ _ _ hd, he]
    ext i
    simp
  · intro h
    have hn := congrFun h (⟨p.natDegree, Nat.lt_succ_of_le hd⟩ : Fin (m+1))
    change p.coeff p.natDegree = 0 at hn
    exact p.leadingCoeff_ne_zero.mpr hp hn

private theorem linearPoly_nonzero (u v : ℂ) (h : u ≠ 0 ∨ v ≠ 0) : linearPoly u v ≠ 0 := by
  intro hz
  have h₀ := congrArg (fun f : ℂ[X] => f.coeff 0) hz
  have h₁ := congrArg (fun f : ℂ[X] => f.coeff 1) hz
  simp [linearPoly] at h₀ h₁
  tauto

private theorem linearPoly_degree (u v : ℂ) : (linearPoly u v).natDegree ≤ 1 := by
  exact (natDegree_add_le _ _).trans <| max_le (by simp) ((natDegree_mul_le ..).trans (by simp))

private theorem eigenfactor (a b c ev : ℂ) (h : a^2+b*c=ev^2) :
    ∃ p : ℂ[X], p ≠ 0 ∧ p.natDegree ≤ 1 ∧ spinOp 1 a b c p = C ev * p := by
  by_cases h₁ : a+ev ≠ 0 ∨ b ≠ 0
  · exact ⟨_, linearPoly_nonzero _ _ h₁, linearPoly_degree .., linearPoly_eigen _ _ _ _ h⟩
  by_cases h₂ : c ≠ 0 ∨ ev-a ≠ 0
  · refine ⟨linearPoly c (ev-a), linearPoly_nonzero _ _ h₂, linearPoly_degree .., ?_⟩
    have hh := congrArg (C : ℂ → ℂ[X]) h
    simp [linearPoly, spinOp] at *
    linear_combination hh * X
  push Not at h₁ h₂
  obtain ⟨ha,hb⟩ := h₁
  obtain ⟨hc,hd⟩ := h₂
  have ha' : a=0 := by linear_combination (ha-hd)/2
  have hev : ev=0 := by linear_combination (ha+hd)/2
  exact ⟨1, one_ne_zero, by simp, by simp [spinOp,ha',hb,hc,hev]⟩

private theorem spectrum_allweights (m : ℕ) (a b c ev : ℂ) (h : a^2+b*c=ev^2) (j : Fin (m+1)) :
    (((j:ℕ):ℂ) * ev + ((m-j.val:ℕ):ℂ) * (-ev)) ∈ spectrum ℂ (powerMatrix m a b c) := by
  obtain ⟨p,hp,hd,he⟩ := eigenfactor _ _ _ _ h
  obtain ⟨q,hq,hD,hE⟩ := eigenfactor a b c (-ev) (by simpa using h)
  apply powerMatrix_has _ _ _ _ _ (p^j.val*q^(m-j.val)) (mul_ne_zero (pow_ne_zero _ hp) (pow_ne_zero _ hq))
  · apply (natDegree_mul_le ..).trans
    grw [natDegree_pow_le, natDegree_pow_le, hd, hD]
    simp; omega
  · have hm : j.val+(m-j.val)=m := by have := j.isLt; omega
    nth_rw 1 [← hm]
    rw [spinOp_mul, spinOp_eigenPow _ _ _ _ _ _ he, spinOp_eigenPow _ _ _ _ _ _ hE]
    simp only [map_add, map_mul, map_neg, map_natCast]
    ring

private theorem roots_exhaustion {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) (f : Fin n → ℂ)
    (hf : Function.Injective f) (h : ∀ j, f j ∈ spectrum ℂ A) (s : ℂ) :
    s ∈ spectrum ℂ A ↔ ∃ j, s = f j := by
  classical
  have hp := A.charpoly_monic.ne_zero
  have hs : Finset.univ.image f ⊆ A.charpoly.roots.toFinset := by
    intro a ha
    obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp ha
    exact Multiset.mem_toFinset.mpr <| (Polynomial.mem_roots hp).mpr (A.mem_spectrum_iff_isRoot_charpoly.mp (h j))
  have hc : A.charpoly.roots.toFinset.card ≤ (Finset.univ.image f).card := by
    rw [Finset.card_image_of_injective _ hf, Finset.card_univ, Fintype.card_fin]
    exact (Multiset.toFinset_card_le _).trans ((Polynomial.card_roots' _).trans (by simp))
  have hh := Finset.eq_of_subset_of_card_le hs hc
  rw [Matrix.mem_spectrum_iff_isRoot_charpoly, ← Polynomial.mem_roots hp, ← Multiset.mem_toFinset, ← hh]
  simp [eq_comm]

private theorem spinOp_X_pow (m j : ℕ) (a b c : ℂ) :
    spinOp m a b c (X^j) =
      C (((m:ℂ)-2*j)*a) * X^j + C (((m:ℂ)-j)*b)*X^(j+1) +
      C ((j:ℂ)*c) * X^(j-1) := by
  cases j with
  | zero => simp [spinOp]; ring
  | succ j =>
    simp only [spinOp, LinearMap.coe_mk, AddHom.coe_mk, derivative_X_pow, Nat.succ_sub_one, Nat.cast_succ, map_add, map_sub, map_mul, map_natCast, map_ofNat, map_one]
    rw [show j+1+1=(j+1)+1 by omega, pow_succ X (j+1), pow_succ X j]
    ring

private def powerEntry (m i j : ℕ) (a b c : ℂ) : ℂ :=
  (if i=j then ((m:ℂ)-2*j)*a else 0) +
  (if i=j+1 then ((m:ℂ)-j)*b else 0) +
  (if i+1=j then (j:ℂ)*c else 0)

private theorem powerMatrix_eq (m : ℕ) (a b c : ℂ) (i j : Fin (m+1)) :
    powerMatrix m a b c i j = powerEntry m i j a b c := by
  simp only [powerMatrix, spinOp_X_pow, coeff_add, coeff_C_mul_X_pow, powerEntry]
  by_cases h : (j:ℕ)=0
  · simp [h, eq_comm]
  · congr 1
    split_ifs <;> first | rfl | omega

private def weight (m : ℕ) (j : Fin (m+1)) : ℝ := Real.sqrt (m.choose j)
private theorem weight_pos (m : ℕ) (j : Fin (m+1)) : 0 < weight m j :=
  Real.sqrt_pos.mpr <| Nat.cast_pos.mpr (Nat.choose_pos (by have := j.isLt; omega))
private theorem weight_sq (m : ℕ) (j : Fin (m+1)) : weight m j ^ 2 = (m.choose j:ℕ) :=
  Real.sq_sqrt (Nat.cast_nonneg _)

private def spinUnit (m : ℕ) : (Matrix (Fin (m+1)) (Fin (m+1)) ℂ)ˣ where
  val := Matrix.diagonal (fun j => (weight m j:ℂ))
  inv := Matrix.diagonal (fun j => (weight m j:ℂ)⁻¹)
  val_inv := by
    rw [Matrix.diagonal_mul_diagonal]
    have h (i : Fin (m+1)) : (weight m i:ℂ) ≠ 0 := by exact_mod_cast (weight_pos m i).ne'
    simp [h, Matrix.diagonal_one]
  inv_val := by
    rw [Matrix.diagonal_mul_diagonal]
    have h (i : Fin (m+1)) : (weight m i:ℂ) ≠ 0 := by exact_mod_cast (weight_pos m i).ne'
    simp [h, Matrix.diagonal_one]

private def conjugatedPower (m : ℕ) (a b c : ℂ) :=
  ((spinUnit m)⁻¹ : (Matrix (Fin (m+1)) (Fin (m+1)) ℂ)ˣ).val *
    powerMatrix m a b c * (spinUnit m).val

private theorem conjugated_entry (m : ℕ) (a b c : ℂ) (i j : Fin (m+1)) :
    conjugatedPower m a b c i j =
      (weight m i:ℂ)⁻¹ * powerEntry m i j a b c * (weight m j:ℂ) := by
  simp [conjugatedPower, spinUnit, Matrix.diagonal_mul, Matrix.mul_diagonal, powerMatrix_eq]

private theorem weight_recurrence (m : ℕ) (i j : Fin (m+1)) (h : (i:ℕ)=j.val+1) :
    (weight m i:ℂ)^2 * (i:ℕ) = (weight m j:ℂ)^2 * ((m:ℂ) - (j:ℕ)) := by
  have hh : m.choose i.val * i.val = m.choose j.val * (m-j.val) := by
    simpa [h] using Nat.choose_succ_right_eq m j.val
  have hh' : (m.choose i.val:ℂ) * (i:ℕ) = (m.choose j.val:ℂ) * ((m:ℂ) - (j:ℕ)) := by
    exact_mod_cast (show (m.choose i.val:ℤ) * (i:ℕ) = (m.choose j.val:ℤ) * ((m:ℤ) - (j:ℕ)) by
      rw [←Nat.cast_sub (show j.val ≤ m by have := j.isLt; omega)]
      exact_mod_cast hh)
  convert hh' using 2 <;> exact_mod_cast weight_sq _ _

private theorem spinSymmetric (m : ℕ) (a : ℝ) (b : ℂ) :
    (conjugatedPower m a b (star b)).IsHermitian := by
  ext i j
  rw [Matrix.conjTranspose_apply, conjugated_entry, conjugated_entry]
  have hi : (weight m i:ℂ) ≠ 0 := by exact_mod_cast (weight_pos m i).ne'
  have hj : (weight m j:ℂ) ≠ 0 := by exact_mod_cast (weight_pos m j).ne'
  by_cases h : i.val=j.val
  · obtain rfl : i=j := Fin.ext h
    simp [powerEntry]
  by_cases hup : i.val=j.val+1
  · have hh := weight_recurrence m i j hup
    have hdn : j.val≠i.val+1 := by omega
    simp only [powerEntry, if_neg h, if_neg (Ne.symm h), if_neg hdn, if_neg (Ne.symm hdn),
      if_pos hup, if_pos hup.symm, zero_add, add_zero]
    simp
    field_simp
    linear_combination b * hh
  by_cases hdn : j.val=i.val+1
  · have hh := weight_recurrence m j i hdn
    simp only [powerEntry, if_neg h, if_neg (Ne.symm h), if_neg hup, if_neg (Ne.symm hup),
      if_pos hdn, if_pos hdn.symm, zero_add, add_zero]
    simp
    field_simp
    linear_combination -((starRingEnd ℂ) b) * hh
  · simp only [powerEntry, if_neg h, if_neg (Ne.symm h), if_neg hup, if_neg (Ne.symm hup),
      if_neg hdn, if_neg (Ne.symm hdn), zero_add, mul_zero, zero_mul, star_zero]

private def spinHorizontal (x y : ℝ) : ℂ := ((x:ℂ)+Complex.I*y)/2


private theorem spinPencil_eq (n : ℕ) (t x y z : ℝ) :
    spinPencil n t x y z = algebraMap ℂ _ ((Real.sqrt n*t:ℝ):ℂ) +
    conjugatedPower n ((z/2:ℝ):ℂ) (spinHorizontal x y) (star (spinHorizontal x y)) := by
  ext i j
  simp [spinPencil, conjugated_entry, Matrix.algebraMap_eq_diagonal, Matrix.diagonal_apply,
    spinHorizontal, weight, powerEntry]

theorem spinPencil_hermitian (n:ℕ) (t x y z:ℝ) : (spinPencil n t x y z).IsHermitian := by
  rw [spinPencil_eq]
  apply Matrix.IsHermitian.add _ (spinSymmetric ..)
  rw [Matrix.algebraMap_eq_diagonal]
  simp [Matrix.isHermitian_diagonal_iff, IsSelfAdjoint]

theorem spinPencil_linear (n:ℕ) : ∃ A : Fin 3 → Matrix (Fin (n+1)) (Fin (n+1)) ℂ,
    ∀ t x y z : ℝ, spinPencil n t x y z = (Real.sqrt n*t) • 1 +
    x • A 0 + y • A 1 + z • A 2 := by
  refine ⟨![spinPencil n 0 1 0 0, spinPencil n 0 0 1 0, spinPencil n 0 0 0 1], ?_⟩
  intro t x y z
  ext i j
  dsimp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two]
  simp [spinPencil_eq, conjugated_entry, spinHorizontal, powerEntry, Complex.real_smul,
    Matrix.algebraMap_eq_diagonal, Matrix.one_apply, Matrix.diagonal_apply]
  split_ifs <;> ring

private theorem spinNorm (x y z : ℝ) : ((z/2:ℝ):ℂ)^2 + spinHorizontal x y * star (spinHorizontal x y)
    = ((Real.sqrt (x^2+y^2+z^2)/2:ℝ):ℂ)^2 := by
  have h : (Real.sqrt (x^2+y^2+z^2):ℂ)^2=(x:ℂ)^2+(y:ℂ)^2+(z:ℂ)^2 := by
    exact_mod_cast Real.sq_sqrt (show 0 ≤ x^2+y^2+z^2 by positivity)
  have hi := Complex.I_sq
  simp [spinHorizontal]
  linear_combination -h / 4 - ((y:ℂ)^2/4)*hi

theorem mem_spectrum_spinPencil (n:ℕ) (t x y z:ℝ) (s:ℂ) :
    s ∈ spectrum ℂ (spinPencil n t x y z) ↔
    ∃ k : Fin (n+1), s = ((Real.sqrt n*t+((k:ℝ)-(n:ℝ)/2)*Real.sqrt (x^2+y^2+z^2):ℝ):ℂ) := by
  rw [spinPencil_eq]
  let r : ℝ := Real.sqrt (x^2+y^2+z^2)
  let b := spinHorizontal x y
  let ev (k:Fin (n+1)) : ℂ := ( ((k:ℝ)-(n:ℝ)/2)*r :ℝ)
  change s ∈ spectrum ℂ (algebraMap ℂ _ ((Real.sqrt n*t:ℝ):ℂ) + conjugatedPower n _ b (star b)) ↔ _
  have red : s ∈ spectrum ℂ (algebraMap ℂ _ ((Real.sqrt n*t:ℝ):ℂ) + conjugatedPower n ((z/2:ℝ):ℂ) b (star b)) ↔
    s-((Real.sqrt n*t:ℝ):ℂ) ∈ spectrum ℂ (powerMatrix n ((z/2:ℝ):ℂ) b (star b)) := by
    nth_rw 1 [← sub_add_cancel s ((Real.sqrt n*t:ℝ):ℂ)]
    rw [spectrum.add_mem_add_iff, conjugatedPower, spectrum.units_conjugate']
  rw [red]
  by_cases hr : r=0
  · have h2 : r^2=x^2+y^2+z^2 := Real.sq_sqrt (by positivity)
    rw [hr] at h2
    have hx : x=0 := by nlinarith [sq_nonneg x, sq_nonneg y, sq_nonneg z]
    have hy : y=0 := by nlinarith [sq_nonneg x, sq_nonneg y, sq_nonneg z]
    have hz : z=0 := by nlinarith [sq_nonneg x, sq_nonneg y, sq_nonneg z]
    subst x; subst y; subst z
    have hn : powerMatrix n 0 0 0=0 := by ext; simp [powerMatrix_eq,powerEntry]
    simp [b,spinHorizontal,hn,sub_eq_zero]
  · have hin : Function.Injective ev := by
      intro i j he
      apply Fin.ext
      have he' : ((i:ℝ)-(n:ℝ)/2)*r=((j:ℝ)-(n:ℝ)/2)*r := Complex.ofReal_injective he
      have := mul_right_cancel₀ hr he'
      exact_mod_cast sub_left_inj.mp this
    have he (j:Fin (n+1)) : ev j ∈ spectrum ℂ (powerMatrix n ((z/2:ℝ):ℂ) b (star b)) := by
      have hj := spectrum_allweights n ((z/2:ℝ):ℂ) b (star b) ((r/2:ℝ):ℂ) (spinNorm x y z) j
      convert hj using 1
      dsimp [ev]
      rw [Nat.cast_sub (show j.val≤n by have := j.isLt; omega)]
      push_cast
      ring
    rw [roots_exhaustion _ ev hin he]
    apply exists_congr
    intro j
    simp [ev, r, sub_eq_iff_eq_add, add_comm]

private theorem zAxis_diagonal (n : ℕ) :
    spinPencil n 0 0 0 1 = Matrix.diagonal (fun k => (n:ℂ)/2-(k.val:ℂ)) := by
  rw [spinPencil_eq]
  ext i j
  by_cases h : i = j
  · subst j
    have hi : (weight n i:ℂ) ≠ 0 := by exact_mod_cast (weight_pos _ _).ne'
    simp [conjugated_entry, powerEntry, spinHorizontal]
    field_simp
  · have hv : i.val ≠ j.val := fun k => h (Fin.ext k)
    simp [conjugated_entry,powerEntry,spinHorizontal,h,hv]
    
private theorem xAxis_edge_ne (n : ℕ) (j : Fin n) :
    spinPencil n 0 1 0 0 j.succ j.castSucc ≠ 0 := by
  rw [spinPencil_eq]
  have hi : (weight n j.succ:ℂ) ≠ 0 := by exact_mod_cast (weight_pos _ _).ne'
  have hj : (weight n j.castSucc:ℂ) ≠ 0 := by exact_mod_cast (weight_pos _ _).ne'
  have hdiff : (n:ℂ) - (j.val:ℂ) ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast j.isLt.ne')
  have he : j.val + 1 + 1 ≠ j.val := by omega
  simp [conjugated_entry, powerEntry, spinHorizontal, hi, hj, he]
  exact_mod_cast (show (Int.subNatNat n j.val) ≠ 0 by rw [Int.subNatNat_eq_coe]; have := j.isLt; omega)

theorem spinPencil_commutant (n : ℕ) (A : Matrix (Fin (n+1)) (Fin (n+1)) ℂ)
    (hx : Commute A (spinPencil n 0 1 0 0)) (hz : Commute A (spinPencil n 0 0 0 1)) :
    ∃ c : ℂ, A = c • 1 := by
  let d (i : Fin (n+1)) := A i i
  have hA : A = Matrix.diagonal d := by
    ext i j
    by_cases hij : i = j
    · subst j; simp [d]
    · rw [Matrix.diagonal_apply_ne _ hij]
      have hz' := congrFun (congrFun hz.eq i) j
      rw [zAxis_diagonal, Matrix.mul_diagonal, Matrix.diagonal_mul] at hz'
      have hne : (i.val:ℂ) - (j.val:ℂ) ≠ 0 := sub_ne_zero.mpr (by
        exact_mod_cast (show i.val ≠ j.val from fun he => hij (Fin.ext he)))
      exact (mul_eq_zero.mp (show A i j * ((i.val:ℂ) - (j.val:ℂ)) = 0 by
        linear_combination hz')).resolve_right hne
  have edges (j : Fin n) : d j.succ = d j.castSucc := by
    have he := congrFun (congrFun hx.eq j.succ) j.castSucc
    rw [hA, Matrix.diagonal_mul, Matrix.mul_diagonal, mul_comm _ (d _)] at he
    exact mul_right_cancel₀ (xAxis_edge_ne n j) he
  have all (i : Fin (n+1)) : d i = d 0 :=
    Fin.induction rfl (fun j ih => (edges j).trans ih) i
  refine ⟨d 0, ?_⟩
  rw [hA]
  ext i j
  by_cases h : i=j
  · subst j; simp [all]
  · simp [h]

end
end OMA.S_mo_182477
end

/-! ## Disorder law and exact Wigner density -/

section
open Set Filter MeasureTheory Real ProbabilityTheory
open scoped Topology NNReal ENNReal

namespace OMA.S_mo_182477

noncomputable section


private theorem fieldVariance_ne : fieldVariance ≠ 0 := by
  exact ne_of_gt (show 0 < (2 / Real.pi : ℝ) by positivity : 0 < fieldVariance)

private theorem coordinate_pdf (x : ℝ) :
    gaussianPDFReal 0 fieldVariance x = (1/2 : ℝ) * Real.exp (-(Real.pi/4)*x^2) := by
  unfold gaussianPDFReal
  have h : 2 * Real.pi * (2 / Real.pi) = 4 := by field_simp [Real.pi_ne_zero]; ring
  have k : -(x - 0)^2 / (2 * (2 / Real.pi)) = -(Real.pi/4)*x^2 := by field_simp [Real.pi_ne_zero]; ring
  rw [show (fieldVariance : ℝ) = 2 / Real.pi from rfl, h, k]
  norm_num

private theorem pdf_product (v : EuclideanSpace ℝ (Fin 3)) :
    (∏ i, gaussianPDFReal 0 fieldVariance (v i)) =
    (1/8 : ℝ) * Real.exp (-(Real.pi/4) * ‖v‖^2) := by
  simp_rw [coordinate_pdf]
  rw [Finset.prod_mul_distrib, ← Real.exp_sum, ← Finset.mul_sum, ← EuclideanSpace.real_norm_sq_eq]
  norm_num

theorem fieldLaw_coordinates : fieldLaw.map WithLp.ofLp =
    Measure.pi (fun _ : Fin 3 ↦ gaussianReal 0 fieldVariance) := by
  symm
  apply Measure.pi_eq
  intro s hs
  let D : (Fin 3 → ℝ) → ℝ := fun x ↦ ∏ i, gaussianPDFReal 0 fieldVariance (x i)
  have hDm : Measurable D := by dsimp [D]; fun_prop
  have hpos (x : Fin 3 → ℝ) : 0 ≤ D x :=
    Finset.prod_nonneg fun i _ ↦ gaussianPDFReal_nonneg _ _ _
  have hg := PiLp.volume_preserving_ofLp (Fin 3)
  have hm := MeasurableSet.univ_pi hs
  rw [Measure.map_apply hg.measurable hm, fieldLaw, withDensity_apply _ (hg.measurable hm)]
  have hid (v : EuclideanSpace ℝ (Fin 3)) : (1/8 : ℝ) * Real.exp (-(Real.pi/4) * ‖v‖^2) = D (WithLp.ofLp v) :=
    (pdf_product v).symm
  simp_rw [hid]
  rw [hg.setLIntegral_comp_preimage hm (hDm.ennreal_ofReal)]
  have hi : Integrable D (volume.restrict (univ.pi s)) := by
    apply Integrable.restrict
    exact Integrable.fintype_prod fun _ ↦ integrable_gaussianPDFReal _ _
  rw [← ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ hpos)]
  change ENNReal.ofReal (∫ x, D x ∂(Measure.pi (fun _ : Fin 3 ↦ (volume : Measure ℝ))).restrict (univ.pi s)) = _
  rw [Measure.restrict_pi_pi]
  simp only [D, integral_fintype_prod_eq_prod, gaussianReal_apply_eq_integral 0 fieldVariance_ne]
  rw [ENNReal.ofReal_prod_of_nonneg fun i _ ↦ integral_nonneg (gaussianPDFReal_nonneg _ _)]

instance : IsProbabilityMeasure fieldLaw := by
  constructor
  have h := congrArg (fun μ : Measure (Fin 3 → ℝ) ↦ μ univ) fieldLaw_coordinates
  simpa [Measure.map_apply (PiLp.volume_preserving_ofLp (Fin 3)).measurable MeasurableSet.univ] using h


theorem fieldLaw_norm_pos : ∀ᵐ v ∂fieldLaw, 0 < ‖v‖ := by
  apply (withDensity_absolutelyContinuous _ _).ae_le
  exact (volume.ae_ne (0 : EuclideanSpace ℝ (Fin 3))).mono fun _ h ↦ norm_pos_iff.mpr h

theorem fieldLaw_integral (g : EuclideanSpace ℝ (Fin 3) → ℝ) :
    (∫ v, g v ∂fieldLaw) =
    ∫ v : EuclideanSpace ℝ (Fin 3), ((1/8 : ℝ)*Real.exp (-(Real.pi/4)*‖v‖^2)) * g v := by
  unfold fieldLaw
  rw [integral_withDensity_eq_integral_toReal_smul (by fun_prop) (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top) g]
  apply integral_congr_ae
  filter_upwards with v
  rw [ENNReal.toReal_ofReal (by positivity), smul_eq_mul]

def voidLimit (s : ℝ) : ℝ :=
  ∫ v : EuclideanSpace ℝ (Fin 3), max (1 - s / ‖v‖) 0 ∂fieldLaw

private def wave (r : ℝ) : ℝ := Real.pi / 2 * r * Real.exp (-(Real.pi/4) * r ^ 2)
private def maxwell (r : ℝ) : ℝ := Real.pi / 2 * r ^ 2 * Real.exp (-(Real.pi/4) * r ^ 2)

theorem gaussian_radial_rule (g : ℝ → ℝ) :
    (∫ x : EuclideanSpace ℝ (Fin 3), (1/8 : ℝ) * Real.exp (-(Real.pi/4) * ‖x‖^2) * g ‖x‖) =
    ∫ r in Ioi (0 : ℝ), (Real.pi/2 * r^2 * Real.exp (-(Real.pi/4)*r^2)) * g r := by
  rw [integral_fun_norm_addHaar (volume : Measure (EuclideanSpace ℝ (Fin 3)))
    (fun r : ℝ ↦ (1/8 : ℝ) * Real.exp (-(Real.pi/4) * r^2) * g r)]
  simp only [Measure.real, EuclideanSpace.volume_ball_fin_three, ENNReal.ofReal_one, one_pow,
    one_mul, ENNReal.toReal_ofReal (by positivity : 0 ≤ Real.pi * 4 / 3),
    finrank_euclideanSpace_fin, Nat.reduceSub, nsmul_eq_mul, smul_eq_mul]
  rw [← integral_const_mul, ← integral_const_mul]
  apply setIntegral_congr_fun measurableSet_Ioi
  intro r _
  ring

private theorem wave_int : Integrable wave := by
  unfold wave
  simpa [mul_assoc] using (integrable_mul_exp_neg_mul_sq (show 0 < Real.pi/4 by positivity)).const_mul (Real.pi/2)

private theorem maxwell_int : Integrable maxwell := by
  unfold maxwell
  simpa [mul_assoc, Real.rpow_two] using
    (integrable_rpow_mul_exp_neg_mul_sq (show 0 < Real.pi/4 by positivity) (by norm_num : (-1 : ℝ) < 2)).const_mul (Real.pi/2)

private theorem tail_deriv {f : ℝ → ℝ} (hi : Integrable f) (hc : Continuous f) (s : ℝ) :
    HasDerivAt (fun t ↦ ∫ r in Ioi t, f r) (-f s) s := by
  have hid : (fun t ↦ ∫ r in Ioi t, f r) =
      fun t ↦ (∫ r in Ioi (0:ℝ), f r) - ∫ r in (0:ℝ)..t, f r := by
    funext t
    linarith [intervalIntegral.integral_interval_add_Ioi (a := (0:ℝ)) (b := t) hi.integrableOn hi.integrableOn]
  rw [hid]
  simpa using (intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable 0 s)
    hc.stronglyMeasurable.stronglyMeasurableAtFilter hc.continuousAt).const_sub (∫ r in Ioi (0:ℝ), f r)

private theorem void_tail {s : ℝ} (hs : 0 ≤ s) :
    voidLimit s = (∫ r in Ioi s, maxwell r) - s * ∫ r in Ioi s, wave r := by
  unfold voidLimit
  rw [fieldLaw_integral, gaussian_radial_rule (fun r : ℝ ↦ max (1 - s/r) 0), ← integral_const_mul, ← integral_sub maxwell_int.integrableOn (wave_int.const_mul s).integrableOn]
  have hsubset : Ioi s ⊆ Ioi (0 : ℝ) := Ioi_subset_Ioi hs
  rw [← inter_eq_right.mpr hsubset, ← setIntegral_indicator (s := Ioi (0 : ℝ)) (t := Ioi s) measurableSet_Ioi]
  apply setIntegral_congr_fun measurableSet_Ioi
  intro r (hr : 0 < r)
  dsimp only
  by_cases hsr : s < r
  · rw [Set.indicator_of_mem (show r ∈ Ioi s from hsr)]
    rw [max_eq_left (sub_nonneg.mpr ((div_le_one hr).mpr hsr.le))]
    unfold maxwell wave
    field_simp
  · rw [Set.indicator_of_notMem (show r ∉ Ioi s from hsr),
      max_eq_right (sub_nonpos.mpr ((one_le_div hr).mpr (le_of_not_gt hsr))), mul_zero]

private theorem void_deriv {s : ℝ} (hs : 0 < s) :
    HasDerivAt voidLimit (-(∫ r in Ioi s, wave r)) s := by
  have hm := tail_deriv maxwell_int (show Continuous maxwell by unfold maxwell; fun_prop) s
  have hw := tail_deriv wave_int (show Continuous wave by unfold wave; fun_prop) s
  have h := hm.sub ((hasDerivAt_id s).mul hw)
  have he : (fun t ↦ (∫ r in Ioi t, maxwell r) - id t * ∫ r in Ioi t, wave r) =ᶠ[𝓝 s] voidLimit := by
    filter_upwards [lt_mem_nhds hs] with t ht using (void_tail ht.le).symm
  convert h.congr_of_eventuallyEq he.symm using 1
  all_goals first | rfl | (unfold maxwell wave; dsimp; ring)


private theorem waveTail (s : ℝ) :
    (∫ r in Ioi s, wave r) = Real.exp (-(Real.pi / 4) * s^2) := by
  let g := fun t : ℝ => -Real.exp (-(Real.pi / 4) * t^2)
  have hd (x : ℝ) : HasDerivAt g (wave x) x := by
    unfold g wave
    convert (((hasDerivAt_pow 2 x).const_mul (-(Real.pi / 4))).exp).neg using 1
    all_goals first | rfl | (dsimp; ring)
  have ht : Tendsto g atTop (𝓝 0) := by
    simpa [g] using (Real.tendsto_exp_atBot.comp
      ((tendsto_pow_atTop two_ne_zero).const_mul_atTop_of_neg
        (show -(Real.pi / 4) < 0 by linarith [Real.pi_pos]))).neg
  simpa [g] using integral_Ioi_of_hasDerivAt_of_tendsto' (fun x _ => hd x) wave_int.integrableOn ht

private theorem voidLimit_explicit {s : ℝ} (hs : 0 ≤ s) :
    voidLimit s = 1 - ∫ x in (0:ℝ)..s, Real.exp (-(Real.pi / 4) * x^2) := by
  let f (t : ℝ) := (∫ r in Ioi t, maxwell r) - t * ∫ r in Ioi t, wave r
  have hf (x : ℝ) : HasDerivAt f (-Real.exp (-(Real.pi/4) * x^2)) x := by
    have hm := tail_deriv maxwell_int (show Continuous maxwell by unfold maxwell; fun_prop) x
    have hw := tail_deriv wave_int (show Continuous wave by unfold wave; fun_prop) x
    convert hm.sub ((hasDerivAt_id x).mul hw) using 1
    all_goals first | rfl | (rw [waveTail]; unfold maxwell wave; dsimp; ring)
  have hi := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (a := (0:ℝ)) (b := s) (fun x _ => hf x)
    ((show Continuous (fun x : ℝ => -Real.exp (-(Real.pi/4) * x^2)) by fun_prop).intervalIntegrable 0 s)
  have he : ∀ t : ℝ, 0 ≤ t → voidLimit t = f t := fun _ ht => void_tail ht
  have h0 : voidLimit 0 = 1 := by simp [voidLimit]
  rw [← he s hs, ← he 0 le_rfl, h0, intervalIntegral.integral_neg] at hi
  linarith

private theorem fieldNorm (v : FieldSpace) :
    Real.sqrt ((v 0)^2+(v 1)^2+(v 2)^2) = ‖v‖ := by
  rw [← Real.sqrt_sq (norm_nonneg v), EuclideanSpace.real_norm_sq_eq]
  congr 1
  simp [Fin.sum_univ_succ, add_assoc]

private theorem wigner_second_hasDerivAt {s : ℝ} (hs : 0 < s) :
    HasDerivAt (deriv voidLimit) ((Real.pi / 2) * s * Real.exp (-(Real.pi / 4) * s^2)) s := by
  have hw := (tail_deriv wave_int (show Continuous wave by unfold wave; fun_prop) s).neg
  have he : deriv voidLimit =ᶠ[𝓝 s] fun t ↦ -(∫ r in Ioi t, wave r) := by
    filter_upwards [lt_mem_nhds hs] with t ht using (void_deriv ht).deriv
  simpa [wave] using hw.congr_of_eventuallyEq he

end
end OMA.S_mo_182477
end

/-! ## The bulk limit of the finite eigenvalue void probability -/

section
open Set MeasureTheory ProbabilityTheory Filter Function
open scoped Topology
noncomputable section

namespace OMA.S_mo_182477
open Classical

def latticeVoid (r s x : ℝ) : ℝ := by
  classical
  exact if ∃ k : ℤ, 0 < x + (k : ℝ) * r ∧ x + (k : ℝ) * r < s then 0 else 1

lemma latticeVoid_mem (r s x : ℝ) : latticeVoid r s x ∈ Icc 0 1 := by
  unfold latticeVoid
  split <;> simp

lemma measurable_latticeVoid (r s : ℝ) : Measurable (latticeVoid r s) := by
  classical
  have h : IsOpen {x : ℝ | ∃ k : ℤ, 0 < x + (k:ℝ)*r ∧ x + (k:ℝ)*r < s} := by
    rw [show {x : ℝ | ∃ k : ℤ, 0 < x + (k:ℝ)*r ∧ x + (k:ℝ)*r < s} =
      ⋃ k : ℤ, (fun x : ℝ => x + (k:ℝ)*r) ⁻¹' Ioo 0 s by ext x; simp only [mem_ofPred_eq, mem_iUnion, mem_preimage, mem_Ioo]]
    exact isOpen_iUnion fun _ => isOpen_Ioo.preimage (continuous_id.add continuous_const)
  exact Measurable.ite h.measurableSet measurable_const measurable_const

private lemma latticeVoid_periodic (r s : ℝ) : Periodic (latticeVoid r s) r := by
  intro x
  unfold latticeVoid
  congr 1
  apply propext
  constructor
  · rintro ⟨k, h₁, h₂⟩
    exact ⟨k+1, by push_cast; linarith, by push_cast; linarith⟩
  · rintro ⟨k, h₁, h₂⟩
    exact ⟨k-1, by push_cast; linarith, by push_cast; linarith⟩

private lemma latticeVoid_period_integral {r s : ℝ} (hr : 0 < r) (hs : 0 ≤ s) :
    ∫ x in 0..r, latticeVoid r s x = max (r - s) 0 := by
  classical
  rw [intervalIntegral.integral_of_le hr.le, integral_Ioc_eq_integral_Ioo]
  calc
    ∫ x in Ioo 0 r, latticeVoid r s x = ∫ x in Ioo 0 r, (Ioi s).indicator (fun _ : ℝ => (1:ℝ)) x := by
      apply integral_congr_ae
      filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioo,
        ae_restrict_of_ae (volume.ae_ne s)] with x hx hxs
      have hh : (∃ k : ℤ, 0 < x + (k:ℝ)*r ∧ x + (k:ℝ)*r < s) ↔ x < s := by
        constructor
        · rintro ⟨k, h1, h2⟩
          by_cases hk : 0 ≤ k
          · have : 0 ≤ (k:ℝ)*r := mul_nonneg (by exact_mod_cast hk) hr.le
            linarith
          · have h3 : (k:ℝ) ≤ -1 := by exact_mod_cast (show k ≤ -1 by omega)
            nlinarith [mul_le_mul_of_nonneg_right h3 hr.le, hx.2]
        · intro h
          exact ⟨0, by simpa using hx.1, by simpa using h⟩
      by_cases h : x < s
      · simp [latticeVoid, hh, h, not_lt.mpr h.le]
      · have h' : s < x := lt_of_le_of_ne (le_of_not_gt h) (Ne.symm hxs)
        simp [latticeVoid, hh, h, h']
    _ = _ := by
      rw [setIntegral_indicator measurableSet_Ioi]
      have heq : Ioo 0 r ∩ Ioi s = Ioo s r := by
        ext x
        simp only [mem_inter_iff, mem_Ioo, mem_Ioi]
        exact ⟨fun h => ⟨h.2, h.1.2⟩,
          fun h => ⟨⟨lt_of_le_of_lt hs h.1, h.2⟩, h.1⟩⟩
      rw [heq]
      simp [Real.volume_real_Ioo]

private lemma gaussian_L1_shift {d : ℕ → ℝ} (hd : Tendsto d atTop (𝓝 0)) :
    Tendsto (fun n => ∫ x : ℝ, |gaussianPDFReal (d n) 1 x - gaussianPDFReal 0 1 x|)
      atTop (𝓝 0) := by
  let g := fun (m x : ℝ) => gaussianPDFReal m 1 x
  have gpos (m x : ℝ) : 0 ≤ g m x := gaussianPDFReal_nonneg _ _ _
  have gi (m : ℝ) : Integrable (g m) := integrable_gaussianPDFReal _ _
  have gm (m : ℝ) : Measurable (g m) := measurable_gaussianPDFReal _ _
  have gmass (m : ℝ) : ∫ x, g m x = 1 := integral_gaussianPDFReal_eq_one _ one_ne_zero
  have mini (m : ℝ) : Integrable (fun x => min (g m x) (g 0 x)) :=
    (gi 0).mono' ((gm m).min (gm 0)).aestronglyMeasurable <| ae_of_all _ fun x => by
      rw [Real.norm_eq_abs, abs_of_nonneg (le_min (gpos _ _) (gpos _ _))]
      exact min_le_right _ _
  have hmin : Tendsto (fun n => ∫ x, min (g (d n) x) (g 0 x)) atTop (𝓝 (∫ x, g 0 x)) := by
    apply tendsto_integral_of_dominated_convergence (g 0)
    · exact fun n => ((gm _).min (gm _)).aestronglyMeasurable
    · exact gi 0
    · exact fun n => ae_of_all _ fun x => by
        rw [Real.norm_eq_abs, abs_of_nonneg (le_min (gpos _ _) (gpos _ _))]
        exact min_le_right _ _
    · apply ae_of_all
      intro x
      have hc : Continuous (fun m : ℝ => g m x) := by
        dsimp [g, gaussianPDFReal]
        fun_prop
      simpa using (hc.continuousAt.tendsto.comp hd).min (tendsto_const_nhds (x := g 0 x))
  rw [gmass] at hmin
  have eqn (n : ℕ) : (∫ x, |g (d n) x - g 0 x|) = 2 - 2 * ∫ x, min (g (d n) x) (g 0 x) := by
    calc
      (∫ x, |g (d n) x - g 0 x|) = ∫ x, g (d n) x + g 0 x - 2*min (g (d n) x) (g 0 x) := by
        apply integral_congr_ae
        apply ae_of_all
        intro x
        dsimp only
        rcases le_total (g (d n) x) (g 0 x) with h | h
        · rw [min_eq_left h, abs_of_nonpos (sub_nonpos.mpr h)]
          ring
        · rw [min_eq_right h, abs_of_nonneg (sub_nonneg.mpr h)]
          ring
      _ = _ := by
        have ha : Integrable (fun x => g (d n) x + g 0 x) := (gi (d n)).add (gi 0)
        rw [integral_sub ha ((mini (d n)).const_mul 2),
          integral_add (gi (d n)) (gi 0), integral_const_mul, gmass, gmass]
        ring
  change Tendsto (fun n => ∫ x, |g (d n) x - g 0 x|) _ _
  simp_rw [eqn]
  convert (tendsto_const_nhds (x := (2:ℝ))).sub (hmin.const_mul 2) using 1
  norm_num

private lemma varying_test_shift {d : ℕ → ℝ} (hd : Tendsto d atTop (𝓝 0))
    (F : ℕ → ℝ → ℝ) (hm : ∀ n, Measurable (F n)) (hb : ∀ n x, ‖F n x‖ ≤ 1) :
    Tendsto (fun n => (∫ x, F n x ∂gaussianReal (d n) 1) - ∫ x, F n x ∂gaussianReal 0 1)
      atTop (𝓝 0) := by
  rw [tendsto_zero_iff_abs_tendsto_zero]
  apply squeeze_zero (fun _ => abs_nonneg _) (fun n => ?_) (gaussian_L1_shift hd)
  rw [integral_gaussianReal_eq_integral_smul one_ne_zero, integral_gaussianReal_eq_integral_smul one_ne_zero]
  simp only [smul_eq_mul]
  have hi (m : ℝ) : Integrable (fun x => gaussianPDFReal m 1 x * F n x) :=
    (integrable_gaussianPDFReal _ _).mul_bdd (hm n).aestronglyMeasurable (ae_of_all _ (hb n))
  rw [← integral_sub (hi _) (hi _)]
  refine abs_integral_le_integral_abs.trans (integral_mono ((hi _).sub (hi _)).abs
    ((integrable_gaussianPDFReal _ _).sub (integrable_gaussianPDFReal _ _)).abs ?_)
  intro x
  dsimp only
  rw [← sub_mul, abs_mul]
  simpa using mul_le_mul_of_nonneg_left (hb n x) (abs_nonneg (gaussianPDFReal (d n) 1 x - gaussianPDFReal 0 1 x))

theorem latticeVoid_phase_limit {r s : ℝ} (hr : 0 < r) (hs : 0 ≤ s) (c : ℕ → ℝ) :
    Tendsto (fun n : ℕ => ∫ t : ℝ, latticeVoid r s (Real.sqrt (n:ℝ) * t + c n) ∂gaussianReal 0 1)
      atTop (𝓝 (max (1 - s/r) 0)) := by
  let b := fun n : ℕ => Real.sqrt (n:ℝ)
  let F := fun (n : ℕ) (t : ℝ) => latticeVoid r s (b n * t + c n)
  let H := fun (n : ℕ) (u t : ℝ) => latticeVoid r s (b n * t + c n + u)
  let G := gaussianReal 0 1
  let J := fun (n : ℕ) => ∫ t, F n t ∂G
  let A := fun (n : ℕ) (u : ℝ) => ∫ t, H n u t ∂G
  have fm (n : ℕ) : Measurable (F n) :=
    (measurable_latticeVoid r s).comp (by fun_prop)
  have hm (n : ℕ) : Measurable (uncurry (H n)) := by
    exact (measurable_latticeVoid r s).comp (by fun_prop)
  have lv (x : ℝ) : ‖latticeVoid r s x‖ ≤ 1 := by
    rw [Real.norm_eq_abs, abs_of_nonneg (latticeVoid_mem _ _ _).1]
    exact (latticeVoid_mem _ _ _).2
  have hb : Tendsto b atTop atTop := Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
  have hdiff (u : ℝ) : Tendsto (fun n => A n u - J n) atTop (𝓝 0) := by
    have h := varying_test_shift (hb.const_div_atTop u) F fm (fun n t => lv _)
    refine h.congr' ?_
    filter_upwards [hb.eventually_gt_atTop 0] with n hn
    have hmap : (gaussianReal 0 1).map (· + u / b n) = gaussianReal (u/b n) 1 := by
      simpa using (gaussianReal_map_add_const (μ := 0) (v := 1) (u/b n))
    dsimp only [A, J, G]
    rw [← hmap, integral_map (φ := fun x : ℝ => x + u / b n) (μ := gaussianReal 0 1)
      (by fun_prop) (fm n).aestronglyMeasurable]
    congr 1
    apply integral_congr_ae
    apply ae_of_all
    intro x
    dsimp [F, H]
    congr 1
    field_simp [hn.ne']
    ring
  let _ : IsProbabilityMeasure G := by dsimp [G]; infer_instance
  have aBound (n : ℕ) (u : ℝ) : ‖A n u‖ ≤ 1 :=
    (norm_integral_le_integral_norm _).trans <| calc
      (∫ t, ‖H n u t‖ ∂G) ≤ ∫ _ : ℝ, (1:ℝ) ∂G := by
        apply integral_mono_of_nonneg (ae_of_all _ (fun _ => norm_nonneg _)) (integrable_const _)
        exact ae_of_all _ fun t => lv _
      _ = _ := by simp
  have jBound (n : ℕ) : ‖J n‖ ≤ 1 := by simpa [J,F,A,H] using aBound n 0
  have am (n : ℕ) : StronglyMeasurable (A n) :=
    (hm n).stronglyMeasurable.integral_prod_right
  have hi (n : ℕ) : Integrable (uncurry (H n)) ((volume.restrict (Ioc 0 r)).prod G) :=
    (integrable_const (1:ℝ)).mono' (hm n).aestronglyMeasurable (ae_of_all _ fun x => lv _)
  have havg (n : ℕ) : ∫ u in Ioc 0 r, A n u = max (r-s) 0 := by
    change (∫ u in Ioc 0 r, ∫ t, H n u t ∂G) = _
    rw [integral_integral_swap (hi n)]
    have hp (t : ℝ) : ∫ u in Ioc 0 r, H n u t = max (r-s) 0 := by
      rw [← intervalIntegral.integral_of_le hr.le]
      dsimp only [H]
      simp_rw [add_comm (b n * t + c n)]
      rw [intervalIntegral.integral_comp_add_right, zero_add, add_comm r,
        (latticeVoid_periodic r s).intervalIntegral_add_eq _ 0, zero_add, latticeVoid_period_integral hr hs]
    simp_rw [hp]
    simp
  have lim : Tendsto (fun n => ∫ u in Ioc 0 r, A n u - J n) atTop (𝓝 0) := by
    have := tendsto_integral_of_dominated_convergence (μ := volume.restrict (Ioc 0 r))
      (F := fun n u => A n u - J n) (f := fun _ => (0:ℝ)) (fun _ => (2:ℝ))
      (fun n => ((am n).sub stronglyMeasurable_const).aestronglyMeasurable)
      (integrable_const _) (fun n => ae_of_all _ fun u =>
        (norm_sub_le _ _).trans (by linarith [aBound n u, jBound n])) (ae_of_all _ hdiff)
    simpa using this
  have identity (n : ℕ) : ∫ u in Ioc 0 r, A n u - J n = max (r-s) 0 - r * J n := by
    rw [integral_sub ((integrable_const (1:ℝ)).mono' (am n).aestronglyMeasurable
      (ae_of_all _ (aBound n))) (integrable_const _), havg, integral_const, measureReal_restrict_apply_univ,
      Real.volume_real_Ioc_of_le hr.le, sub_zero, smul_eq_mul]
  simp_rw [identity] at lim
  have last := ((tendsto_const_nhds (x := max (r-s) 0)).sub lim).div_const r
  have scale : max (r-s) 0 / r = max (1-s/r) 0 := by
    rw [← max_div_div_right hr.le]
    simp [sub_div,hr.ne']
  convert last using 1
  · ext n
    dsimp [J,F,b,G]
    field_simp [hr.ne']
    ring
  · rw [sub_zero,scale]

private def allVoid (n : ℕ) (r s x : ℝ) : ℝ :=
  if ∃ k : Fin (n+1), 0 < x + ((k:ℝ)-(n:ℝ)/2)*r ∧ x + ((k:ℝ)-(n:ℝ)/2)*r < s
  then 0 else 1

private lemma allVoid_range (n : ℕ) (r s x : ℝ) : allVoid n r s x ∈ Icc (0:ℝ) 1 := by
  unfold allVoid
  split <;> norm_num

private lemma allVoid_meas {α : Type*} [MeasurableSpace α] (n : ℕ) (s : ℝ)
    {R X : α → ℝ} (hr : Measurable R) (hx : Measurable X) :
    Measurable (fun p => allVoid n (R p) s (X p)) := by
  apply Measurable.ite _ measurable_const measurable_const
  simp only [Set.ofPred_exists]
  apply MeasurableSet.iUnion
  intro k
  exact (hx.add (hr.const_mul ((k:ℝ)-(n:ℝ)/2))) measurableSet_Ioo

private lemma all_eventually {r s : ℝ} (hr : 0 < r) (hs : 0 ≤ s) (b t : ℝ) :
    ∀ᶠ n : ℕ in atTop, allVoid n r s (Real.sqrt n*t - b) =
      latticeVoid r s (Real.sqrt n*t + (-(n:ℝ)/2*r-b)) := by
  have ht := Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [ht.eventually_ge_atTop (max 1 (2*(|t|+|b|+s)/r))] with n hn
  change max 1 (2*(|t|+|b|+s)/r) ≤ Real.sqrt (n:ℝ) at hn
  have h₁ := (le_max_left (1:ℝ) (2*(|t|+|b|+s)/r)).trans hn
  have h₂ := (div_le_iff₀ hr).mp ((le_max_right (1:ℝ) (2*(|t|+|b|+s)/r)).trans hn)
  have h₃ := mul_le_mul_of_nonneg_left h₂ (Real.sqrt_nonneg (n:ℝ))
  have he : Real.sqrt (n:ℝ)^2*r = (n:ℝ)*r := by rw [Real.sq_sqrt (Nat.cast_nonneg _)]
  have major : Real.sqrt n*|t|+|b|+s ≤ (n:ℝ)/2*r := by
    nlinarith only [h₃, he, mul_nonneg (sub_nonneg.mpr h₁) (add_nonneg (abs_nonneg b) hs)]
  unfold allVoid latticeVoid
  congr 1
  apply propext
  constructor
  · rintro ⟨k, h₀,h₁⟩
    refine ⟨(k.val:ℤ), ?_, ?_⟩ <;> push_cast <;> linarith
  · rintro ⟨j,hlo,hhi⟩
    have ht_abs : |Real.sqrt n*t| = Real.sqrt n * |t| := by
      rw [abs_mul,abs_of_nonneg (Real.sqrt_nonneg _)]
    have hx₁ := (abs_le.mp (le_of_eq ht_abs)).1
    have hx₂ := (abs_le.mp (le_of_eq ht_abs)).2
    have hrj : 0 ≤ (j:ℝ)*r := by linarith [le_abs_self b,neg_abs_le b]
    have hrjn : (j:ℝ)*r ≤ (n:ℝ)*r := by linarith [le_abs_self b,neg_abs_le b]
    have hj₀ : 0 ≤ j := by exact_mod_cast nonneg_of_mul_nonneg_left hrj hr
    have hj₁ : j ≤ (n:ℤ) := by exact_mod_cast (le_of_mul_le_mul_right hrjn hr)
    let k : Fin (n+1) := ⟨j.toNat,by omega⟩
    have hk : (k:ℝ) = (j:ℝ) := by
      change (j.toNat:ℝ) = (j:ℝ)
      exact_mod_cast Int.toNat_of_nonneg hj₀
    refine ⟨k, ?_, ?_⟩ <;> rw [hk] <;> linarith

private lemma all_conditional {r s : ℝ} (hr : 0 < r) (hs : 0 ≤ s) (b : ℝ) :
    Tendsto (fun n : ℕ => ∫ t : ℝ, allVoid n r s (Real.sqrt n*t-b) ∂gaussianReal 0 1)
      atTop (𝓝 (max (1-s/r) 0)) := by
  let F (n : ℕ) (t : ℝ) := allVoid n r s (Real.sqrt n*t-b)
  let L (n : ℕ) (t : ℝ) := latticeVoid r s (Real.sqrt n*t+(-(n:ℝ)/2*r-b))
  let μ := gaussianReal 0 1
  have hF (n) : Measurable (F n) := allVoid_meas _ _ measurable_const (by fun_prop)
  have hL (n) : Measurable (L n) := (measurable_latticeVoid r s).comp (by fun_prop)
  have bF n t : F n t ∈ Icc (0:ℝ) 1 := allVoid_range ..
  have bL n t : L n t ∈ Icc (0:ℝ) 1 := latticeVoid_mem ..
  have hFi n : Integrable (F n) μ := Integrable.of_bound (hF n).aestronglyMeasurable 1 <|
    ae_of_all _ (fun t => by rw [Real.norm_eq_abs,abs_of_nonneg (bF n t).1]; exact (bF n t).2)
  have hLi n : Integrable (L n) μ := Integrable.of_bound (hL n).aestronglyMeasurable 1 <|
    ae_of_all _ (fun t => by rw [Real.norm_eq_abs,abs_of_nonneg (bL n t).1]; exact (bL n t).2)
  have lim : Tendsto (fun n : ℕ => ∫ t : ℝ, F n t-L n t ∂μ) atTop (𝓝 (∫ _ : ℝ, (0:ℝ) ∂μ)) := by
    apply tendsto_integral_of_dominated_convergence (fun _ => (1:ℝ))
    · exact fun n => ((hF n).sub (hL n)).aestronglyMeasurable
    · exact integrable_const _
    · intro n
      exact ae_of_all _ (fun t => by rw [Real.norm_eq_abs, abs_le]; constructor <;>
        linarith [(bF n t).1,(bF n t).2,(bL n t).1,(bL n t).2])
    · apply ae_of_all
      intro t
      apply tendsto_const_nhds.congr'
      filter_upwards [all_eventually hr hs b t] with n hn
      exact (sub_eq_zero.mpr hn).symm
  simp only [integral_zero] at lim
  have hl : Tendsto (fun n => ∫ t, L n t ∂μ) atTop (𝓝 (max (1-s/r) 0)) :=
    latticeVoid_phase_limit hr hs (fun n => -(n:ℝ)/2*r-b)
  have h := lim.add hl
  simp only [integral_sub (hFi _) (hLi _), sub_add_cancel, zero_add] at h
  exact h



private lemma allProb_eq {n : ℕ} (μ : Measure FieldSpace) [IsProbabilityMeasure μ]
    (M : FieldSpace → ℝ → Matrix (Fin (n+1)) (Fin (n+1)) ℂ) (b s : ℝ)
    (he : ∀ v t z, z ∈ spectrum ℂ (M v t) ↔ ∃ k : Fin (n+1),
      z = ((Real.sqrt n*t+((k:ℝ)-(n:ℝ)/2)*‖v‖ : ℝ):ℂ)) :
    gapProbability μ M b s =
      ∫ v, ∫ t, allVoid n ‖v‖ s (Real.sqrt n*t-b) ∂gaussianReal 0 1 ∂μ := by
  let F (p : FieldSpace × ℝ) := allVoid n ‖p.1‖ s (Real.sqrt n*p.2-b)
  have hm : Measurable F :=
    allVoid_meas n s (by fun_prop) (by fun_prop)
  have hi : Integrable F (μ.prod (gaussianReal 0 1)) :=
    Integrable.of_bound hm.aestronglyMeasurable 1 (ae_of_all _ (fun p => by
      rw [Real.norm_eq_abs,abs_of_nonneg (allVoid_range ..).1]
      exact (allVoid_range ..).2))
  let S := {p : FieldSpace × ℝ | F p = 1}
  have hs : MeasurableSet S := hm (measurableSet_singleton 1)
  have eq (p : FieldSpace × ℝ) : (∃ y : ℝ, y ∈ Ioo b (b+s) ∧ (y:ℂ) ∈ spectrum ℂ (M p.1 p.2)) ↔
      ∃ k : Fin (n+1), 0 < Real.sqrt n*p.2 - b + ((k:ℝ)-(n:ℝ)/2)*‖p.1‖ ∧
        Real.sqrt n*p.2 - b + ((k:ℝ)-(n:ℝ)/2)*‖p.1‖ < s := by
    constructor
    · rintro ⟨y,hy,hm'⟩
      obtain ⟨k,h⟩ := (he _ _ _).mp hm'
      obtain rfl := Complex.ofReal_injective h
      exact ⟨k, by rw [mem_Ioo] at hy; constructor <;> linarith [hy.1, hy.2]⟩
    · rintro ⟨k,hk⟩
      refine ⟨_, ?_, (he _ _ _).mpr ⟨k, rfl⟩⟩
      exact ⟨by linarith [hk.1], by linarith [hk.2]⟩
  have se : {p : FieldSpace × ℝ | ¬ ∃ y : ℝ, y ∈ Ioo b (b+s) ∧ (y:ℂ) ∈ spectrum ℂ (M p.1 p.2)} = S := by
    ext p
    simp only [Set.mem_ofPred_eq,eq,S,F,allVoid]
    split <;> simp_all
  unfold gapProbability
  rw [se, ← integral_indicator_one hs]
  have hid : S.indicator (1 : FieldSpace × ℝ → ℝ) = F := by
    funext p
    by_cases h : F p = 1
    · simp [S,h]
    · have h0 : F p = 0 := by
        unfold F allVoid at *
        split at h <;> simp_all
      simp [S,h0]
  rw [hid]
  exact integral_prod _ hi

theorem joint_void_limit_all
    (μ : Measure FieldSpace) [IsProbabilityMeasure μ] (hnpos : ∀ᵐ v ∂μ, 0 < ‖v‖)
    (M : (n : ℕ) → FieldSpace → ℝ → Matrix (Fin (n+1)) (Fin (n+1)) ℂ)
    (he : ∀ n v t z, z ∈ spectrum ℂ (M n v t) ↔ ∃ k : Fin (n+1),
      z = ((Real.sqrt n*t+((k:ℝ)-(n:ℝ)/2)*‖v‖ : ℝ):ℂ)) (b : ℝ) {s : ℝ} (hs : 0 ≤ s) :
    Tendsto (fun n => gapProbability μ (M n) b s) atTop (𝓝 (∫ v, max (1-s/‖v‖) 0 ∂μ)) := by
  simp_rw [fun n => allProb_eq μ (M n) b s (he n)]
  apply tendsto_integral_of_dominated_convergence (fun _ => (1:ℝ))
  · intro n
    have h : Measurable (fun p : FieldSpace × ℝ => allVoid n ‖p.1‖ s (Real.sqrt n*p.2-b)) :=
      allVoid_meas n s (by fun_prop) (by fun_prop)
    exact h.stronglyMeasurable.integral_prod_right'.aestronglyMeasurable
  · exact integrable_const _
  · intro n
    apply ae_of_all
    intro v
    apply (norm_integral_le_of_norm_le_const (C := (1:ℝ)) ?_).trans_eq (by simp)
    filter_upwards [] with t
    rw [Real.norm_eq_abs,abs_of_nonneg (allVoid_range ..).1]
    exact (allVoid_range ..).2
  · filter_upwards [hnpos] with v hv
    exact all_conditional hv hs b

end OMA.S_mo_182477
end

/-! ## Joint Gaussianity of the field and the matrix entries -/

section
open MeasureTheory ProbabilityTheory
open scoped NNReal

namespace OMA.S_mo_182477

theorem isGaussian_of_coordinates {μ : Measure (EuclideanSpace ℝ (Fin 3))} {σ : ℝ≥0}
    (h : μ.map WithLp.ofLp = Measure.pi (fun _ : Fin 3 ↦ gaussianReal 0 σ)) :
    IsGaussian μ := by
  apply (isGaussian_map_equiv_iff (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 ↦ ℝ))).mp
  rw [PiLp.coe_continuousLinearEquiv, h]
  let ν := fun _ : Fin 3 ↦ gaussianReal 0 σ
  have hi : iIndepFun (fun (i : Fin 3) (x : Fin 3 → ℝ) ↦ x i) (Measure.pi ν) :=
    iIndepFun_pi (X := fun _ ↦ id) (fun _ ↦ aemeasurable_id)
  have hc (i : Fin 3) : HasGaussianLaw (fun x : Fin 3 → ℝ ↦ x i) (Measure.pi ν) := by
    constructor
    rw [(measurePreserving_eval ν i).map_eq]
    infer_instance
  have hj := (hi.hasGaussianLaw hc).isGaussian_map
  change IsGaussian ((Measure.pi ν).map id) at hj
  simpa using hj

end OMA.S_mo_182477
end

section
open MeasureTheory ProbabilityTheory
open scoped NNReal

namespace OMA.S_mo_182477

theorem linear_matrix_hasGaussianLaw {μ : Measure (EuclideanSpace ℝ (Fin 3))} [IsGaussian μ]
    (n : ℕ) (A : Fin 3 → Matrix (Fin (n+1)) (Fin (n+1)) ℂ) :
    HasGaussianLaw (E := Fin (n+1) → Fin (n+1) → ℂ)
      (fun (p : EuclideanSpace ℝ (Fin 3) × ℝ) i j =>
        ((Real.sqrt n * p.2) • (1 : Matrix (Fin (n+1)) (Fin (n+1)) ℂ) +
          p.1 0 • A 0 + p.1 1 • A 1 + p.1 2 • A 2) i j) (μ.prod (gaussianReal 0 1)) := by
  let T : EuclideanSpace ℝ (Fin 3) × ℝ →L[ℝ] ℝ :=
    Real.sqrt n • ContinuousLinearMap.snd ℝ _ _
  let X (i : Fin 3) : EuclideanSpace ℝ (Fin 3) × ℝ →L[ℝ] ℝ :=
    (PiLp.proj 2 (fun _ : Fin 3 ↦ ℝ) i).comp (ContinuousLinearMap.fst ℝ _ _)
  let L : EuclideanSpace ℝ (Fin 3) × ℝ →L[ℝ] (Fin (n+1) → Fin (n+1) → ℂ) :=
    T.smulRight 1 + (X 0).smulRight (A 0) + (X 1).smulRight (A 1) + (X 2).smulRight (A 2)
  constructor
  change IsGaussian ((μ.prod (gaussianReal 0 1)).map L)
  infer_instance

end OMA.S_mo_182477
end

open Set Filter MeasureTheory Real ProbabilityTheory
open scoped Topology NNReal ENNReal
open OMA.S_mo_182477

theorem OMA.solution : type_of% @OMA.S_mo_182477.main := by
  refine ⟨fieldLaw_coordinates, fun n v t => spinPencil_hermitian n t (v 0) (v 1) (v 2),
    ?_, spinPencil_commutant, voidLimit, ?_, fun _ hs => voidLimit_explicit hs, ?_⟩
  · intro n
    let _ := isGaussian_of_coordinates fieldLaw_coordinates
    obtain ⟨A, hA⟩ := spinPencil_linear n
    simpa only [spinSample, hA] using (linear_matrix_hasGaussianLaw (μ := fieldLaw) n A)
  · intro b s hs
    apply joint_void_limit_all fieldLaw fieldLaw_norm_pos spinSample _ b hs
    intro n v t z
    simpa only [spinSample, fieldNorm] using mem_spectrum_spinPencil n t (v 0) (v 1) (v 2) z
  · intro s hs
    exact ⟨by simpa only [waveTail] using void_deriv hs, wigner_second_hasDerivAt hs⟩
