import OMAStatements.S_mo_489805
open WeierstrassCurve Affine

namespace OMA_Helpers

abbrev C : WeierstrassCurve ℂ := ⟨0, -1, 1, -10, -20⟩
noncomputable def X (t : ℂ) := (-5 - 11*t)/10
noncomputable def Y (v : ℂ) := (v-1)/2
noncomputable def A (t : ℂ) := (2+5*t)/11
noncomputable def M (t : ℂ) := -(25+13*t)/242

variable {t v : ℂ}

lemma vert (ht : t^2 = 5) (hv : v^2 = -121+242*t/25) :
    Y v ≠ C.toAffine.negY (X t) (Y v) := by
  intro h
  simp only [negY, Y] at h
  have e : v = 0 := by linear_combination h
  rw [e] at hv
  have et : t = 25/2 := by linear_combination -25/242 * hv
  rw [et] at ht
  norm_num at ht

lemma ns (ht : t^2 = 5) (hv : v^2 = -121+242*t/25) :
    C.toAffine.Nonsingular (X t) (Y v) := by
  refine (nonsingular_iff ..).mpr ⟨(equation_iff ..).mpr ?_, Or.inr (vert ht hv)⟩
  simp only [X, Y]
  linear_combination hv / 4 + (1331*t/1000 + 121/40)*ht

lemma dbl (ht : t^2 = 5) (hv : v^2 = -121+242*t/25)
    {a b : ℂ} (h : C.toAffine.Nonsingular a b)
    (ha : X (-t) = a) (hb : Y (A t*v) = b) :
    2 • Point.some _ _ (ns ht hv) = Point.some _ _ h := by
  have hy := vert ht hv
  have hs : C.toAffine.slope (X t) (X t) (Y v) (Y v) = M t*v := by
    rw [slope_of_Y_ne rfl hy, div_eq_iff (sub_ne_zero.mpr hy)]
    simp only [negY, X, Y, M]
    linear_combination (25+13*t)/242 * hv + 83/20 * ht
  have hx : C.toAffine.addX (X t) (X t) (M t*v) = X (-t) := by
    simp only [addX, X, M]
    linear_combination ((25+13*t)/242)^2 * hv + (169*t/6050 - 117/484)*ht
  rw [two_nsmul, Point.add_self_of_Y_ne hy]
  congr 1
  · rw [hs, hx, ha]
  · rw [hs, addY, negAddY, hx, ← hb]
    simp only [negY, X, M, Y, A]
    linear_combination 13*v/110 * ht

lemma divNat (S : Subalgebra ℚ ℂ) {u : ℂ} (hu : u ∈ S) (n : ℕ) :
    u / n ∈ S := by
  rw [div_eq_mul_inv]
  apply S.mul_mem hu
  simpa using S.algebraMap_mem ((n : ℚ)⁻¹)

lemma coords (ht : t^2 = 5) (hv : v^2 = -121+242*t/25) :
    X t ∈ Algebra.adjoin ℚ ({(Real.sqrt 5 : ℂ)} : Set ℂ) ∧
    X t ∉ Set.range (algebraMap ℚ ℂ) ∧ (Y v + 1/2).re = 0 := by
  have hs : (Real.sqrt 5 : ℂ)^2 = 5 := by
    exact_mod_cast Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 5)
  have he := sq_eq_sq_iff_eq_or_eq_neg.mp (ht.trans hs.symm)
  have hr : t.re ^ 2 = 5 ∧ t.im = 0 := by
    rcases he with rfl | rfl <;> simp [Real.sq_sqrt]
  refine ⟨?_, ?_, ?_⟩
  · let S := Algebra.adjoin ℚ ({(Real.sqrt 5 : ℂ)} : Set ℂ)
    have hm : (Real.sqrt 5 : ℂ) ∈ S := Algebra.subset_adjoin (by simp)
    have hm' : t ∈ S := he.elim (fun h => h.symm ▸ hm) (fun h => h.symm ▸ S.neg_mem hm)
    exact divNat S (S.sub_mem (S.neg_mem (by norm_num))
      (S.mul_mem (by norm_num) hm')) 10
  · have hi : Irrational (Real.sqrt 5) := by
      simpa using (show Nat.Prime 5 by norm_num).irrational_sqrt
    rintro ⟨q,hq⟩
    change (q : ℂ) = (-5-11*t)/10 at hq
    have eq : (((-5-10*q)/11 : ℚ) : ℂ) = t := by
      push_cast
      linear_combination -10/11 * hq
    rcases he with e | e
    · apply hi
      refine ⟨(-5-10*q)/11, Complex.ofReal_injective ?_⟩
      rw [Complex.ofReal_ratCast, eq, e]
    · apply hi
      refine ⟨-((-5-10*q)/11), Complex.ofReal_injective ?_⟩
      rw [Complex.ofReal_ratCast, Rat.cast_neg, eq, e, neg_neg]
  · have h1 := congrArg Complex.re hv
    have h2 := congrArg Complex.im hv
    norm_num [pow_two, Complex.div_re, Complex.div_im, Complex.normSq_apply, hr.2] at h1 h2
    have h3 : v.re = 0 := by
      by_contra hn
      have h4 : v.im = 0 := by
        apply (mul_eq_zero.mp (show v.re * v.im = 0 by linarith)).resolve_left hn
      rw [h4] at h1
      nlinarith only [h1, hr.1, sq_nonneg (t.re - 3), sq_nonneg v.re]
    norm_num [Y, Complex.div_re, Complex.normSq_apply, h3]

def Good (P : C.toAffine.Point) : Prop :=
  ∃ (x y : ℂ) (h : C.toAffine.Nonsingular x y), P = Point.some x y h ∧
    x ∈ Algebra.adjoin ℚ ({(Real.sqrt 5 : ℂ)} : Set ℂ) ∧
    x ∉ Set.range (algebraMap ℚ ℂ) ∧ (y + 1/2).re = 0

lemma goodNeg {P : C.toAffine.Point} (h : Good P) : Good (-P) := by
  obtain ⟨x,y,h,rfl,hx,hn,hy⟩ := h
  rw [Point.neg_some]
  refine ⟨_,_,_,rfl,hx,hn,?_⟩
  norm_num [negY, C, Complex.div_re, Complex.normSq_apply] at hy ⊢
  linarith

lemma torsion (ht : t^2 = 5) (hv : v^2 = -121+242*t/25) :
    let P := Point.some _ _ (ns ht hv)
    addOrderOf P = 5 ∧ ∀ k : ℕ, 1 ≤ k → k ≤ 4 → Good (k • P) := by
  intro P
  have ht' : (-t)^2 = 5 := by simpa using ht
  have hv' : (A t*v)^2 = -121+242*(-t)/25 := by
    unfold A
    linear_combination ((2+5*t)/11)^2 * hv + (2*t-117/5)*ht
  let Q := Point.some _ _ (ns ht' hv')
  have d : 2 • P = Q := dbl ht hv _ rfl rfl
  have e : 2 • Q = -P := by
    unfold P
    rw [Point.neg_some]
    refine dbl ht' hv' _ (by rw [neg_neg]) ?_
    simp only [negY, Y, A]
    linear_combination -25*v/242 * ht
  have four : 4 • P = -P := by rw [show 4 = 2*2 from rfl, mul_smul, d, e]
  have five : 5 • P = 0 := by rw [show 5 = 4+1 from rfl, add_smul, four, one_smul, neg_add_cancel]
  have gp : Good P := ⟨_,_,_,rfl,coords ht hv⟩
  have gq : Good Q := ⟨_,_,_,rfl,coords ht' hv'⟩
  have : Fact (Nat.Prime 5) := ⟨by norm_num⟩
  refine ⟨addOrderOf_eq_prime five (Point.some_ne_zero _), ?_⟩
  intro k hk hk'
  interval_cases k
  · rwa [one_smul]
  · rwa [d]
  · have three : 3 • P = -Q := by
      apply eq_neg_of_add_eq_zero_left
      rw [← d, ← add_smul]
      exact five
    rw [three]
    exact goodNeg gq
  · rw [four]
    exact goodNeg gp

end OMA_Helpers
open OMA_Helpers

theorem OMA.solution : type_of% @OMA.S_mo_489805.main := by
  intro E z x y
  constructor
  · norm_num [E, isElliptic_iff, Δ, b₂, b₄, b₆, b₈, isUnit_iff_ne_zero]
  have hz : IsPrimitiveRoot z 5 := by
    simpa [z] using Complex.isPrimitiveRoot_exp 5 (by decide)
  have hc : z^4+z^3+z^2+z+1 = 0 := by
    apply (mul_eq_zero.mp (show (z^4+z^3+z^2+z+1)*(z-1) = 0 by
      linear_combination hz.pow_eq_one)).resolve_right
    exact sub_ne_zero.mpr (hz.ne_one (by decide))
  let t := 1+2*(z^2+z^3)
  let v := 2*y+1
  have ht : t^2 = 5 := by
    unfold t
    linear_combination (4*z^2+4*z-4)*hc
  have hv : v^2 = -121+242*t/25 := by
    unfold v y t
    linear_combination (484*z^2/25-484*z/5+2904/25)*hc
  let S := Algebra.adjoin ℚ ({z} : Set ℂ)
  have hm : z ∈ S := Algebra.subset_adjoin (by simp)
  have mx : x ∈ S := divNat S (S.neg_mem (S.add_mem (by norm_num)
    (S.mul_mem (by norm_num) (S.add_mem (S.pow_mem hm 2) (S.pow_mem hm 3))))) 5
  have my : y ∈ S := divNat S (S.neg_mem (S.add_mem (by norm_num)
    (S.mul_mem (by norm_num) (S.sub_mem (S.add_mem hm
      (S.mul_mem (by norm_num) (S.pow_mem hm 2))) (S.pow_mem hm 3))))) 5
  have ex : x = OMA_Helpers.X t := by unfold x OMA_Helpers.X t; ring
  have ey : y = Y v := by unfold Y v; ring
  rw [ex] at mx ⊢
  rw [ey] at my ⊢
  exact ⟨ns ht hv, (torsion ht hv).1, mx, my, (coords ht hv).2.1, (torsion ht hv).2⟩
