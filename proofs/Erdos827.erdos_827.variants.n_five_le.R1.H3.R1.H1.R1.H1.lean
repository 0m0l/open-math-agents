import OMAReductions.R_Erdos827_erdos_827_variants_n_five_le_R1_H3_R1_H1_R1

/-!
# Local face bound for a saturated equal-radius four-point block in Erdős 827

An equal-radius four-point block K in general position is an orthocentric system.
Translating the circumcenter of three vertices to the origin and scaling by the
common radius r identifies K with {A, B, C, A + B + C} in C where |A| = |B| = |C| = 1.
For an external point u with complex coordinate U, equal circumradii on two faces
sharing {u, v} force U onto one of six distinct rectangular hyperbolas in the pencil
F(U) = phi * conj(F(U)), where F(U) = U^2 - s1*U - s3*conj(U) + s2 vanishes only on K.
Hence u lies on at most one of the six hyperbolas, spoiling at most two faces of K.
-/

namespace Erdos827LocalFace
open EuclideanGeometry Erdos827 Finset
open scoped Classical

private noncomputable def toC (o : ℝ²) (r : ℝ) (p : ℝ²) : ℂ :=
  ⟨(p 0 - o 0) / r, (p 1 - o 1) / r⟩

private theorem toC_injective (o : ℝ²) {r : ℝ} (hr : r ≠ 0) :
    Function.Injective (toC o r) := by
  intro p q h
  have hre : (p 0 - o 0) / r = (q 0 - o 0) / r := congrArg Complex.re h
  have him : (p 1 - o 1) / r = (q 1 - o 1) / r := congrArg Complex.im h
  have h0 : p 0 = q 0 := by
    have := (div_left_inj' hr).mp hre
    linarith
  have h1 : p 1 = q 1 := by
    have := (div_left_inj' hr).mp him
    linarith
  ext i
  fin_cases i
  · exact h0
  · exact h1

private theorem dist_sq_eq_coords (p q : ℝ²) :
    dist p q ^ 2 = (p 0 - q 0) ^ 2 + (p 1 - q 1) ^ 2 := by
  rw [EuclideanSpace.dist_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _),
    Fin.sum_univ_two]
  simp [Real.dist_eq]

private theorem toC_normSq_sub (o : ℝ²) {r : ℝ} (hr : r ≠ 0) (p q : ℝ²) :
    Complex.normSq (toC o r p - toC o r q) = dist p q ^ 2 / r ^ 2 := by
  rw [Complex.normSq_apply, dist_sq_eq_coords]
  simp only [toC, Complex.sub_re, Complex.sub_im]
  field_simp [hr]
  ring

private theorem toC_mul_star_eq_one (o : ℝ²) {r : ℝ} (hr : r ≠ 0) {p : ℝ²}
    (hp : dist p o = r) : toC o r p * star (toC o r p) = 1 := by
  have hsq : (p 0 - o 0) ^ 2 + (p 1 - o 1) ^ 2 = r ^ 2 := by
    rw [← dist_sq_eq_coords, hp]
  apply Complex.ext
  · simp only [toC, Complex.mul_re, Complex.star_def, Complex.conj_re, Complex.conj_im,
      Complex.one_re]
    field_simp [hr]
    linarith
  · simp only [toC, Complex.mul_im, Complex.star_def, Complex.conj_re, Complex.conj_im,
      Complex.one_im]
    ring

private theorem toC_add_eq (o : ℝ²) (r : ℝ) {p q s t : ℝ²} (h : p + q = s + t) :
    toC o r p + toC o r q = toC o r s + toC o r t := by
  have h0 : p 0 + q 0 = s 0 + t 0 := congrArg (fun z : ℝ² => z 0) h
  have h1 : p 1 + q 1 = s 1 + t 1 := congrArg (fun z : ℝ² => z 1) h
  apply Complex.ext
  · simp only [toC, Complex.add_re]
    rw [← add_div, ← add_div]
    congr 1
    linarith
  · simp only [toC, Complex.add_im]
    rw [← add_div, ← add_div]
    congr 1
    linarith

private theorem toC_orthocenter (o : ℝ²) (r : ℝ) {a b c d : ℝ²}
    (h : d = a + b + c - (o + o)) :
    toC o r d = toC o r a + toC o r b + toC o r c := by
  have h0 : d 0 = a 0 + b 0 + c 0 - (o 0 + o 0) := congrArg (fun z : ℝ² => z 0) h
  have h1 : d 1 = a 1 + b 1 + c 1 - (o 1 + o 1) := congrArg (fun z : ℝ² => z 1) h
  apply Complex.ext
  · simp only [toC, Complex.add_re]
    rw [h0]
    ring
  · simp only [toC, Complex.add_im]
    rw [h1]
    ring

private theorem equal_radius_complex {U V X Y P₁ P₂ : ℂ} (hUV : U ≠ V)
    (hsum : U + V = P₁ + P₂)
    (hVP₁ : Complex.normSq (V - P₁) = Complex.normSq (U - P₁))
    (hXP₁ : Complex.normSq (X - P₁) = Complex.normSq (U - P₁))
    (hYP₂ : Complex.normSq (Y - P₂) = Complex.normSq (U - P₂)) :
    (U - X) * (U - Y) * star ((V - X) * (V - Y)) =
      star ((U - X) * (U - Y)) * ((V - X) * (V - Y)) := by
  let M : ℂ := (U + V) / 2
  let h : ℂ := (U - V) / 2
  have hh : h ≠ 0 := by
    intro h0
    apply hUV
    have : U - V = 0 := by
      have := congrArg (· * 2) h0
      simp only [h] at this
      linear_combination this
    exact sub_eq_zero.mp this
  have hnh : 0 < Complex.normSq h := Complex.normSq_pos.mpr hh
  let p : ℂ := (P₁ - M) / h
  let ξ : ℂ := (X - M) / h
  let η : ℂ := (Y - M) / h
  have hU_eq : U - M = h := by simp only [M, h]; ring
  have hV_eq : V - M = -h := by simp only [M, h]; ring
  have hP₁_eq : P₁ - M = h * p := by simp only [p]; field_simp [hh]
  have hP₂_eq : P₂ - M = -(h * p) := by
    have : P₂ - M = -(P₁ - M) := by
      simp only [M]
      linear_combination -hsum
    rw [this, hP₁_eq]
  have hX_eq : X - M = h * ξ := by simp only [ξ]; field_simp [hh]
  have hY_eq : Y - M = h * η := by simp only [η]; field_simp [hh]
  have hUP₁ : U - P₁ = h * (1 - p) := by linear_combination hU_eq - hP₁_eq
  have hVP₁' : V - P₁ = h * (-1 - p) := by linear_combination hV_eq - hP₁_eq
  have hXP₁' : X - P₁ = h * (ξ - p) := by linear_combination hX_eq - hP₁_eq
  have hUP₂ : U - P₂ = h * (1 + p) := by linear_combination hU_eq - hP₂_eq
  have hYP₂' : Y - P₂ = h * (η + p) := by linear_combination hY_eq - hP₂_eq
  have hnV : Complex.normSq (-1 - p) = Complex.normSq (1 - p) := by
    rw [hVP₁', hUP₁, Complex.normSq_mul, Complex.normSq_mul] at hVP₁
    exact mul_left_cancel₀ (ne_of_gt hnh) hVP₁
  have hnX : Complex.normSq (ξ - p) = Complex.normSq (1 - p) := by
    rw [hXP₁', hUP₁, Complex.normSq_mul, Complex.normSq_mul] at hXP₁
    exact mul_left_cancel₀ (ne_of_gt hnh) hXP₁
  have hnY : Complex.normSq (η + p) = Complex.normSq (1 + p) := by
    rw [hYP₂', hUP₂, Complex.normSq_mul, Complex.normSq_mul] at hYP₂
    exact mul_left_cancel₀ (ne_of_gt hnh) hYP₂
  have hpre : p.re = 0 := by
    simp only [Complex.normSq_apply, Complex.sub_re, Complex.sub_im, Complex.neg_re,
      Complex.neg_im, Complex.one_re, Complex.one_im] at hnV
    linarith
  have hξeq : ξ.re * ξ.re + ξ.im * ξ.im - 1 = 2 * p.im * ξ.im := by
    simp only [Complex.normSq_apply, Complex.sub_re, Complex.sub_im, Complex.one_re,
      Complex.one_im, hpre] at hnX
    linarith
  have hηeq : η.re * η.re + η.im * η.im - 1 = -(2 * p.im * η.im) := by
    simp only [Complex.normSq_apply, Complex.add_re, Complex.add_im, Complex.one_re,
      Complex.one_im, hpre] at hnY
    linarith
  have him0 : ((ξ - 1) * (η - 1) * star ((ξ + 1) * (η + 1))).im = 0 := by
    simp only [Complex.mul_re, Complex.mul_im, Complex.star_def, Complex.conj_re, Complex.conj_im,
      Complex.sub_re, Complex.sub_im, Complex.add_re, Complex.add_im, Complex.one_re,
      Complex.one_im]
    linear_combination (2 * η.im) * hξeq + (2 * ξ.im) * hηeq
  have hUX : U - X = -(h * (ξ - 1)) := by linear_combination hU_eq - hX_eq
  have hUY : U - Y = -(h * (η - 1)) := by linear_combination hU_eq - hY_eq
  have hVX : V - X = -(h * (ξ + 1)) := by linear_combination hV_eq - hX_eq
  have hVY : V - Y = -(h * (η + 1)) := by linear_combination hV_eq - hY_eq
  let W : ℂ := (U - X) * (U - Y) * star ((V - X) * (V - Y))
  have hW : W = (h * star h) ^ 2 * ((ξ - 1) * (η - 1) * star ((ξ + 1) * (η + 1))) := by
    simp only [W, hUX, hUY, hVX, hVY, star_mul, star_neg]
    ring
  have hhs_im : ((h * star h) ^ 2).im = 0 := by
    simp only [sq, Complex.mul_re, Complex.mul_im, Complex.star_def, Complex.conj_re,
      Complex.conj_im]
    ring
  have hWim : W.im = 0 := by
    rw [hW, Complex.mul_im, him0, hhs_im]
    ring
  have hWstar : W = star W := by
    apply Complex.ext
    · simp only [Complex.star_def, Complex.conj_re]
    · simp only [Complex.star_def, Complex.conj_im, hWim, neg_zero]
  simpa only [W, star_mul, star_star, mul_comm] using hWstar

private def F (A B C U : ℂ) : ℂ :=
  U ^ 2 - (A + B + C) * U - A * B * C * star U + (A * B + B * C + C * A)

private theorem F_cyc1 (A B C U : ℂ) : F B C A U = F A B C U := by
  simp only [F]; ring

private theorem F_cyc2 (A B C U : ℂ) : F C A B U = F A B C U := by
  simp only [F]; ring

private theorem phase_type1 {A B C U V : ℂ}
    (hA : A * star A = 1) (hB : B * star B = 1) (hC : C * star C = 1)
    (hV : V = C ∨ V = A + B + C) (hVA : V ≠ A) (hVB : V ≠ B)
    (heq : (U - A) * (U - B) * star ((V - A) * (V - B)) =
      star ((U - A) * (U - B)) * ((V - A) * (V - B))) :
    F A B C U = (A * B * C ^ 2) * star (F A B C U) := by
  have hVw : (V - A) * (V - B) = (A * B * C ^ 2) * star ((V - A) * (V - B)) := by
    rcases hV with hV | hV
    · rw [hV]
      simp only [star_mul, star_sub]
      linear_combination -(A * B * (C * star C + 1)) * hC + (B * C * (C * star C)) * hA
        + (B * C) * hC + (A * C * (C * star C)) * hB + (A * C) * hC
        - (C ^ 2 * (B * star B)) * hA - C ^ 2 * hB
    · rw [hV]
      simp only [star_mul, star_sub, star_add]
      linear_combination -(C ^ 2 * (B * star B)) * hA - C ^ 2 * hB
        - (A * C * (C * star C)) * hB - (A * C) * hC
        - (B * C * (C * star C)) * hA - (B * C) * hC
        - (A * B * (C * star C + 1)) * hC
  have hVne : star ((V - A) * (V - B)) ≠ 0 := by
    intro h0
    have h1 : (V - A) * (V - B) = 0 := by
      have := congrArg star h0
      simpa using this
    rcases mul_eq_zero.mp h1 with h2 | h2
    · exact hVA (sub_eq_zero.mp h2)
    · exact hVB (sub_eq_zero.mp h2)
  have hU : (U - A) * (U - B) = (A * B * C ^ 2) * star ((U - A) * (U - B)) := by
    apply mul_right_cancel₀ hVne
    calc
      (U - A) * (U - B) * star ((V - A) * (V - B))
          = star ((U - A) * (U - B)) * ((V - A) * (V - B)) := heq
      _ = star ((U - A) * (U - B)) * ((A * B * C ^ 2) * star ((V - A) * (V - B))) :=
            congrArg (star ((U - A) * (U - B)) * ·) hVw
      _ = (A * B * C ^ 2) * star ((U - A) * (U - B)) * star ((V - A) * (V - B)) := by ring
  have hdiff : F A B C U - (U - A) * (U - B) =
      (A * B * C ^ 2) * star (F A B C U - (U - A) * (U - B)) := by
    simp only [F, star_sub, star_add, star_mul, star_pow, star_star]
    linear_combination (A * B * C * star U) * hC
      + (C * U * (B * star B) * (C * star C)) * hA
      + (C * U * (C * star C)) * hB + (C * U) * hC
      - (B * C * (C * star C)) * hA - (B * C) * hC
      - (A * C * (C * star C)) * hB - (A * C) * hC
  have hstar : star (F A B C U) =
      star ((U - A) * (U - B)) + star (F A B C U - (U - A) * (U - B)) := by
    rw [← star_add]
    congr 1
    ring
  rw [hstar, mul_add, ← hU, ← hdiff]
  ring

private theorem phase_type2 {A B C U V : ℂ}
    (hA : A * star A = 1) (hB : B * star B = 1) (hC : C * star C = 1)
    (hV : V = A ∨ V = B) (hVC : V ≠ C) (hVD : V ≠ A + B + C)
    (heq : (U - C) * (U - (A + B + C)) * star ((V - C) * (V - (A + B + C))) =
      star ((U - C) * (U - (A + B + C))) * ((V - C) * (V - (A + B + C)))) :
    F A B C U = -(A * B * C ^ 2) * star (F A B C U) := by
  have hVw : (V - C) * (V - (A + B + C)) =
      -(A * B * C ^ 2) * star ((V - C) * (V - (A + B + C))) := by
    rcases hV with hV | hV
    · rw [hV]
      simp only [star_mul, star_sub, star_add]
      linear_combination -(C ^ 2 * (B * star B)) * hA - C ^ 2 * hB
        - (B * C * (C * star C)) * hA - (B * C) * hC
        + (A * C * (C * star C)) * hB + (A * C) * hC
        + (A * B * (C * star C + 1)) * hC
    · rw [hV]
      simp only [star_mul, star_sub, star_add]
      linear_combination -(C ^ 2 * (B * star B)) * hA - C ^ 2 * hB
        - (A * C * (C * star C)) * hB - (A * C) * hC
        + (B * C * (C * star C)) * hA + (B * C) * hC
        + (A * B * (C * star C + 1)) * hC
  have hVne : star ((V - C) * (V - (A + B + C))) ≠ 0 := by
    intro h0
    have h1 : (V - C) * (V - (A + B + C)) = 0 := by
      have := congrArg star h0
      simpa using this
    rcases mul_eq_zero.mp h1 with h2 | h2
    · exact hVC (sub_eq_zero.mp h2)
    · exact hVD (sub_eq_zero.mp h2)
  have hU : (U - C) * (U - (A + B + C)) =
      -(A * B * C ^ 2) * star ((U - C) * (U - (A + B + C))) := by
    apply mul_right_cancel₀ hVne
    calc
      (U - C) * (U - (A + B + C)) * star ((V - C) * (V - (A + B + C)))
          = star ((U - C) * (U - (A + B + C))) * ((V - C) * (V - (A + B + C))) := heq
      _ = star ((U - C) * (U - (A + B + C))) *
            (-(A * B * C ^ 2) * star ((V - C) * (V - (A + B + C)))) :=
            congrArg (star ((U - C) * (U - (A + B + C))) * ·) hVw
      _ = -(A * B * C ^ 2) * star ((U - C) * (U - (A + B + C))) *
            star ((V - C) * (V - (A + B + C))) := by ring
  have hdiff : F A B C U - (U - C) * (U - (A + B + C)) =
      -(A * B * C ^ 2) * star (F A B C U - (U - C) * (U - (A + B + C))) := by
    simp only [F, star_sub, star_add, star_mul, star_pow, star_star]
    linear_combination (A * B * C * star U) * hC
      - (C * U * (B * star B) * (C * star C)) * hA
      - (C * U * (C * star C)) * hB - (C * U) * hC
      + (C ^ 2 * (B * star B)) * hA + C ^ 2 * hB
      - (A * B * (C * star C + 1)) * hC
  have hstar : star (F A B C U) =
      star ((U - C) * (U - (A + B + C))) + star (F A B C U - (U - C) * (U - (A + B + C))) := by
    rw [← star_add]
    congr 1
    ring
  rw [hstar, mul_add, ← hU, ← hdiff]
  ring

private theorem F_ne_zero {A B C U : ℂ}
    (hA : A * star A = 1) (hB : B * star B = 1) (hC : C * star C = 1)
    (hUA : U ≠ A) (hUB : U ≠ B) (hUC : U ≠ C) (hUD : U ≠ A + B + C) :
    F A B C U ≠ 0 := by
  intro hF
  let s₁ : ℂ := A + B + C
  let s₂ : ℂ := A * B + B * C + C * A
  let s₃ : ℂ := A * B * C
  have h1 : s₃ * star U = U ^ 2 - s₁ * U + s₂ := by
    simp only [F] at hF
    simp only [s₁, s₂, s₃]
    linear_combination -hF
  have hFs : star (F A B C U) = 0 := by rw [hF, star_zero]
  simp only [F, star_add, star_sub, star_mul, star_pow, star_star] at hFs
  have h2 : (s₃ * star U) ^ 2 - s₂ * (s₃ * star U) - s₃ * U + s₃ * s₁ = 0 := by
    simp only [s₁, s₂, s₃]
    linear_combination (A * B * C) ^ 2 * hFs
      + (A * B ^ 2 * C ^ 2 * star U) * hA
      + (A ^ 2 * B * C ^ 2 * star U) * hB
      + (A ^ 2 * B ^ 2 * C * star U) * hC
      + (A * B * C * U * (B * star B) * (C * star C)) * hA
      + (A * B * C * U * (C * star C)) * hB
      + (A * B * C * U) * hC
      - (A * B * C ^ 2 * (B * star B)) * hA - (A * B * C ^ 2) * hB
      - (A ^ 2 * B * C * (C * star C)) * hB - (A ^ 2 * B * C) * hC
      - (A * B ^ 2 * C * (A * star A)) * hC - (A * B ^ 2 * C) * hA
  have hpoly : (U - A) * (U - B) * (U - C) * (U - (A + B + C)) = 0 := by
    rw [h1] at h2
    simp only [s₁, s₂, s₃] at h2
    linear_combination h2
  rcases mul_eq_zero.mp hpoly with h3 | h4
  · rcases mul_eq_zero.mp h3 with h5 | h6
    · rcases mul_eq_zero.mp h5 with h7 | h8
      · exact hUA (sub_eq_zero.mp h7)
      · exact hUB (sub_eq_zero.mp h8)
    · exact hUC (sub_eq_zero.mp h6)
  · exact hUD (sub_eq_zero.mp h4)

private theorem subset_four_card_three {α : Type*} [DecidableEq α] {p q s t : α}
    (hpq : p ≠ q) (hps : p ≠ s) (hpt : p ≠ t) (hqs : q ≠ s) (hqt : q ≠ t) (hst : s ≠ t)
    {T : Finset α} (hsub : T ⊆ {p, q, s, t}) (hcard : T.card = 3) :
    T = {q, s, t} ∨ T = {p, s, t} ∨ T = {p, q, t} ∨ T = {p, q, s} := by
  have hfour : ({p, q, s, t} : Finset α).card = 4 := by
    simp [hpq, hps, hpt, hqs, hqt, hst]
  have hgap : (({p, q, s, t} : Finset α) \ T).card = 1 := by
    rw [card_sdiff_of_subset hsub, hfour, hcard]
  obtain ⟨w, hw⟩ := card_eq_one.mp hgap
  have hwmem : w ∈ ({p, q, s, t} : Finset α) \ T := by rw [hw]; simp
  obtain ⟨hw4, hwT⟩ := mem_sdiff.mp hwmem
  have hTeq : T = ({p, q, s, t} : Finset α).erase w := by
    ext x
    constructor
    · intro hx
      exact mem_erase.mpr ⟨fun h => hwT (h ▸ hx), hsub hx⟩
    · intro hx
      obtain ⟨hxw, hx4⟩ := mem_erase.mp hx
      by_contra hxT
      have hbad : x ∈ ({p, q, s, t} : Finset α) \ T := mem_sdiff.mpr ⟨hx4, hxT⟩
      rw [hw] at hbad
      exact hxw (mem_singleton.mp hbad)
  rw [hTeq]
  have hwopt : w = p ∨ w = q ∨ w = s ∨ w = t := by simpa using hw4
  rcases hwopt with hw' | hw' | hw' | hw'
  · left
    rw [hw']
    ext x
    simp only [mem_erase, mem_insert, mem_singleton]
    constructor
    · rintro ⟨hne, rfl | rfl | rfl | rfl⟩
      · exact (hne rfl).elim
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr rfl)
    · rintro (rfl | rfl | rfl)
      · exact ⟨hpq.symm, Or.inr (Or.inl rfl)⟩
      · exact ⟨hps.symm, Or.inr (Or.inr (Or.inl rfl))⟩
      · exact ⟨hpt.symm, Or.inr (Or.inr (Or.inr rfl))⟩
  · right; left
    rw [hw']
    ext x
    simp only [mem_erase, mem_insert, mem_singleton]
    constructor
    · rintro ⟨hne, rfl | rfl | rfl | rfl⟩
      · exact Or.inl rfl
      · exact (hne rfl).elim
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr rfl)
    · rintro (rfl | rfl | rfl)
      · exact ⟨hpq, Or.inl rfl⟩
      · exact ⟨hqs.symm, Or.inr (Or.inr (Or.inl rfl))⟩
      · exact ⟨hqt.symm, Or.inr (Or.inr (Or.inr rfl))⟩
  · right; right; left
    rw [hw']
    ext x
    simp only [mem_erase, mem_insert, mem_singleton]
    constructor
    · rintro ⟨hne, rfl | rfl | rfl | rfl⟩
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)
      · exact (hne rfl).elim
      · exact Or.inr (Or.inr rfl)
    · rintro (rfl | rfl | rfl)
      · exact ⟨hps, Or.inl rfl⟩
      · exact ⟨hqs, Or.inr (Or.inl rfl)⟩
      · exact ⟨hst.symm, Or.inr (Or.inr (Or.inr rfl))⟩
  · right; right; right
    rw [hw']
    ext x
    simp only [mem_erase, mem_insert, mem_singleton]
    constructor
    · rintro ⟨hne, rfl | rfl | rfl | rfl⟩
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr rfl)
      · exact (hne rfl).elim
    · rintro (rfl | rfl | rfl)
      · exact ⟨hpt, Or.inl rfl⟩
      · exact ⟨hqt, Or.inr (Or.inl rfl)⟩
      · exact ⟨hst, Or.inr (Or.inr (Or.inl rfl))⟩

private theorem four_not_cospherical {X : Finset ℝ²} (gp : InGeneralPosition (X : Set ℝ²))
    {p q s t : ℝ²} (hsub : ({p, q, s, t} : Finset ℝ²) ⊆ X)
    (hpq : p ≠ q) (hps : p ≠ s) (hpt : p ≠ t) (hqs : q ≠ s) (hqt : q ≠ t) (hst : s ≠ t)
    {c : ℝ²} {ρ : ℝ}
    (hp : dist p c = ρ) (hq : dist q c = ρ) (hs : dist s c = ρ) (ht : dist t c = ρ) : False := by
  apply gp.2 (↑({p, q, s, t} : Finset ℝ²) : Set ℝ²) hsub
  · rw [Set.ncard_coe_finset]
    simp [hpq, hps, hpt, hqs, hqt, hst]
  · refine ⟨c, ρ, ?_⟩
    intro x hx
    simp only [mem_coe, mem_insert, mem_singleton] at hx
    rcases hx with rfl | rfl | rfl | rfl <;> assumption

private theorem fail_face_gives_equal_pair {K : Finset ℝ²} {u x y z : ℝ²} {r : ℝ}
    (huK : u ∉ K) (gp : InGeneralPosition (↑(insert u K) : Set ℝ²))
    (hfaces : ∀ T ⊆ K, T.card = 3 → OnCircleOfRadius T r)
    (hno : ∀ B ⊆ K, B.card = 2 → ¬ OnCircleOfRadius (insert u B) r)
    (hx : x ∈ K) (hy : y ∈ K) (hz : z ∈ K)
    (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z)
    (hfail : ¬ HasDistinctCircumradii (insert u {x, y, z})) :
    (∃ ρ, OnCircleOfRadius {u, x, y} ρ ∧ OnCircleOfRadius {u, x, z} ρ) ∨
    (∃ ρ, OnCircleOfRadius {u, y, x} ρ ∧ OnCircleOfRadius {u, y, z} ρ) ∨
    (∃ ρ, OnCircleOfRadius {u, z, x} ρ ∧ OnCircleOfRadius {u, z, y} ρ) := by
  have hux : u ≠ x := fun h => huK (h ▸ hx)
  have huy : u ≠ y := fun h => huK (h ▸ hy)
  have huz : u ≠ z := fun h => huK (h ▸ hz)
  obtain ⟨col, hcol, _⟩ := Erdos827Fan.radius_coloring (insert u K) gp
  unfold HasDistinctCircumradii at hfail
  push Not at hfail
  obtain ⟨T₁, hT₁, T₂, hT₂, c₁, c₂, hne, ρ, hρ₁, hρ₂⟩ := hfail
  have hT₁' : T₁ ⊆ ({u, x, y, z} : Finset ℝ²) := hT₁
  have hT₂' : T₂ ⊆ ({u, x, y, z} : Finset ℝ²) := hT₂
  have hno_base (T T' : Finset ℝ²) (hT : T = {x, y, z}) (hT'sub : T' ⊆ ({u, x, y, z} : Finset ℝ²))
      (hT'c : T'.card = 3) (hTne : T ≠ T') (hTρ : OnCircleOfRadius T ρ)
      (hT'ρ : OnCircleOfRadius T' ρ) : False := by
    have hxyzK : ({x, y, z} : Finset ℝ²) ⊆ K :=
      insert_subset hx (insert_subset hy (singleton_subset_iff.mpr hz))
    have hxyz3 : ({x, y, z} : Finset ℝ²).card = 3 := by simp [hxy, hxz, hyz]
    have hbase_r : OnCircleOfRadius {x, y, z} r := hfaces _ hxyzK hxyz3
    have hxyzUK : ({x, y, z} : Finset ℝ²) ⊆ insert u K :=
      hxyzK.trans (subset_insert u K)
    have hρr : ρ = r := by
      have h1 := (hcol _ hxyzUK hxyz3 ρ).mpr (hT ▸ hTρ)
      have h2 := (hcol _ hxyzUK hxyz3 r).mpr hbase_r
      exact h1.symm.trans h2
    rw [hρr] at hT'ρ
    rcases subset_four_card_three hux huy huz hxy hxz hyz hT'sub hT'c with
      rfl | rfl | rfl | rfl
    · exact hTne hT
    · exact hno {y, z} (insert_subset hy (singleton_subset_iff.mpr hz)) (card_pair hyz) hT'ρ
    · exact hno {x, z} (insert_subset hx (singleton_subset_iff.mpr hz)) (card_pair hxz) hT'ρ
    · exact hno {x, y} (insert_subset hx (singleton_subset_iff.mpr hy)) (card_pair hxy) hT'ρ
  have h1opt := subset_four_card_three hux huy huz hxy hxz hyz hT₁' c₁
  have h2opt := subset_four_card_three hux huy huz hxy hxz hyz hT₂' c₂
  have hswap_xy : ({u, y, x} : Finset ℝ²) = {u, x, y} := by rw [pair_comm y x]
  have hswap_xz : ({u, z, x} : Finset ℝ²) = {u, x, z} := by rw [pair_comm z x]
  have hswap_yz : ({u, z, y} : Finset ℝ²) = {u, y, z} := by rw [pair_comm z y]
  rcases h1opt with rfl | rfl | rfl | rfl
  · exact (hno_base _ _ rfl hT₂' c₂ hne hρ₁ hρ₂).elim
  · rcases h2opt with rfl | h | rfl | rfl
    · exact (hno_base _ _ rfl hT₁' c₁ hne.symm hρ₂ hρ₁).elim
    · exact (hne h.symm).elim
    · right; right; exact ⟨ρ, hswap_xz.symm ▸ hρ₂, hswap_yz.symm ▸ hρ₁⟩
    · right; left; exact ⟨ρ, hswap_xy.symm ▸ hρ₂, hρ₁⟩
  · rcases h2opt with rfl | rfl | h | rfl
    · exact (hno_base _ _ rfl hT₁' c₁ hne.symm hρ₂ hρ₁).elim
    · right; right; exact ⟨ρ, hswap_xz.symm ▸ hρ₁, hswap_yz.symm ▸ hρ₂⟩
    · exact (hne h.symm).elim
    · left; exact ⟨ρ, hρ₂, hρ₁⟩
  · rcases h2opt with rfl | rfl | rfl | h
    · exact (hno_base _ _ rfl hT₁' c₁ hne.symm hρ₂ hρ₁).elim
    · right; left; exact ⟨ρ, hswap_xy.symm ▸ hρ₁, hρ₂⟩
    · left; exact ⟨ρ, hρ₁, hρ₂⟩
    · exact (hne h.symm).elim

private theorem card_eq_four_extract {α : Type*} [DecidableEq α] {K : Finset α}
    (hK : K.card = 4) :
    ∃ a b c d : α, a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d ∧ K = {a, b, c, d} := by
  obtain ⟨a, ha⟩ := card_pos.mp (by omega : 0 < K.card)
  have h3 : (K.erase a).card = 3 := by
    have := card_erase_add_one ha
    omega
  obtain ⟨b, c, d, hbc, hbd, hcd, heq⟩ := card_eq_three.mp h3
  have hb : b ∈ K.erase a := by rw [heq]; simp
  have hc : c ∈ K.erase a := by rw [heq]; simp
  have hd : d ∈ K.erase a := by rw [heq]; simp
  have hab : a ≠ b := (mem_erase.mp hb).1.symm
  have hac : a ≠ c := (mem_erase.mp hc).1.symm
  have had : a ≠ d := (mem_erase.mp hd).1.symm
  refine ⟨a, b, c, d, hab, hac, had, hbc, hbd, hcd, ?_⟩
  rw [← insert_erase ha, heq]

end Erdos827LocalFace

open EuclideanGeometry Erdos827 Finset Erdos827LocalFace in
open scoped Classical in
theorem OMA.solution : OMA.R_Erdos827_erdos_827_variants_n_five_le_R1_H3_R1_H1_R1.H1 := by
  intro K hK u huK gp r hfaces hno
  obtain ⟨a, b, c, d, hab, hac, had, hbc, hbd, hcd, hKeq⟩ := card_eq_four_extract hK
  have haK : a ∈ K := by rw [hKeq]; simp
  have hbK : b ∈ K := by rw [hKeq]; simp
  have hcK : c ∈ K := by rw [hKeq]; simp
  have hdK : d ∈ K := by rw [hKeq]; simp
  have hua : u ≠ a := fun h => huK (h ▸ haK)
  have hub : u ≠ b := fun h => huK (h ▸ hbK)
  have huc : u ≠ c := fun h => huK (h ▸ hcK)
  have hud : u ≠ d := fun h => huK (h ▸ hdK)
  have hKsub : ({a, b, c, d} : Finset ℝ²) ⊆ insert u K := by
    rw [← hKeq]
    exact subset_insert u K
  have habc_r : OnCircleOfRadius {a, b, c} r :=
    hfaces _ (insert_subset haK (insert_subset hbK (singleton_subset_iff.mpr hcK)))
      (by simp [hab, hac, hbc])
  have habd_r : OnCircleOfRadius {a, b, d} r :=
    hfaces _ (insert_subset haK (insert_subset hbK (singleton_subset_iff.mpr hdK)))
      (by simp [hab, had, hbd])
  have hacd_r : OnCircleOfRadius {a, c, d} r :=
    hfaces _ (insert_subset haK (insert_subset hcK (singleton_subset_iff.mpr hdK)))
      (by simp [hac, had, hcd])
  obtain ⟨o, ho⟩ := habc_r
  obtain ⟨p, hp⟩ := habd_r
  obtain ⟨q, hq⟩ := hacd_r
  have ao : dist a o = r := ho a (by simp)
  have bo : dist b o = r := ho b (by simp)
  have co : dist c o = r := ho c (by simp)
  have ap : dist a p = r := hp a (by simp)
  have bp : dist b p = r := hp b (by simp)
  have dp : dist d p = r := hp d (by simp)
  have aq : dist a q = r := hq a (by simp)
  have cq : dist c q = r := hq c (by simp)
  have dq : dist d q = r := hq d (by simp)
  have hop : o ≠ p := fun h =>
    four_not_cospherical gp hKsub hab hac had hbc hbd hcd ao bo co (h ▸ dp)
  have hoq : o ≠ q := fun h =>
    four_not_cospherical gp hKsub hab hac had hbc hbd hcd ao bo co (h ▸ dq)
  have hpq : p ≠ q := fun h =>
    four_not_cospherical gp hKsub hab hac had hbc hbd hcd ap bp (h ▸ cq) dp
  have hd_ortho : d = a + b + c - (o + o) :=
    (Erdos827Fan.third_face_forces_fourth hab hac had hop hoq hpq ao bo co ap bp dp aq cq dq).1
  have hr : r ≠ 0 := by
    intro h0
    have h1 : a = o := dist_eq_zero.mp (ao.trans h0)
    have h2 : b = o := dist_eq_zero.mp (bo.trans h0)
    exact hab (h1.trans h2.symm)
  let A : ℂ := toC o r a
  let B : ℂ := toC o r b
  let C : ℂ := toC o r c
  let D : ℂ := toC o r d
  let U : ℂ := toC o r u
  have hA : A * star A = 1 := toC_mul_star_eq_one o hr ao
  have hB : B * star B = 1 := toC_mul_star_eq_one o hr bo
  have hC : C * star C = 1 := toC_mul_star_eq_one o hr co
  have hD : D = A + B + C := toC_orthocenter o r hd_ortho
  have hD_BCA : D = B + C + A := by rw [hD]; ring
  have hD_CAB : D = C + A + B := by rw [hD]; ring
  have hinj := toC_injective o hr
  have hAB : A ≠ B := fun h => hab (hinj h)
  have hAC : A ≠ C := fun h => hac (hinj h)
  have hAD : A ≠ D := fun h => had (hinj h)
  have hBC : B ≠ C := fun h => hbc (hinj h)
  have hBD : B ≠ D := fun h => hbd (hinj h)
  have hCD : C ≠ D := fun h => hcd (hinj h)
  have hUA : U ≠ A := fun h => hua (hinj h)
  have hUB : U ≠ B := fun h => hub (hinj h)
  have hUC : U ≠ C := fun h => huc (hinj h)
  have hUD : U ≠ D := fun h => hud (hinj h)
  have hFne : F A B C U ≠ 0 := F_ne_zero hA hB hC hUA hUB hUC (hD ▸ hUD)
  have hFsne : star (F A B C U) ≠ 0 := by
    intro h0
    apply hFne
    have := congrArg star h0
    simpa using this
  let eqP (φ : ℂ) : Prop := F A B C U = φ * star (F A B C U)
  have eqP_unique {φ₁ φ₂ : ℂ} (h₁ : eqP φ₁) (h₂ : eqP φ₂) : φ₁ = φ₂ :=
    mul_right_cancel₀ hFsne (h₁.symm.trans h₂)
  have hA0 : A ≠ 0 := fun h => by rw [h, zero_mul] at hA; exact zero_ne_one hA
  have hB0 : B ≠ 0 := fun h => by rw [h, zero_mul] at hB; exact zero_ne_one hB
  have hC0 : C ≠ 0 := fun h => by rw [h, zero_mul] at hC; exact zero_ne_one hC
  let s₃ : ℂ := A * B * C
  have hs₃ : s₃ ≠ 0 := mul_ne_zero (mul_ne_zero hA0 hB0) hC0
  have hAB_sum : A + B ≠ 0 := fun h => hCD.symm (by rw [hD, h, zero_add])
  have hBC_sum : B + C ≠ 0 := fun h => hAD.symm (by rw [hD, add_assoc, h, add_zero])
  have hCA_sum : C + A ≠ 0 := fun h => hBD.symm (by
    have : A + B + C = B + (C + A) := by ring
    rw [hD, this, h, add_zero])
  have hAA_sum : A + A ≠ 0 := fun h => hA0 (by
    have : (2 : ℂ) * A = 0 := by linear_combination h
    exact (mul_eq_zero.mp this).resolve_left two_ne_zero)
  have hBB_sum : B + B ≠ 0 := fun h => hB0 (by
    have : (2 : ℂ) * B = 0 := by linear_combination h
    exact (mul_eq_zero.mp this).resolve_left two_ne_zero)
  have hCC_sum : C + C ≠ 0 := fun h => hC0 (by
    have : (2 : ℂ) * C = 0 := by linear_combination h
    exact (mul_eq_zero.mp this).resolve_left two_ne_zero)
  have hpos_inj {x y : ℂ} (h : s₃ * x = s₃ * y) : x = y := mul_left_cancel₀ hs₃ h
  have hneg_inj {x y : ℂ} (h : -(s₃ * x) = -(s₃ * y)) : x = y :=
    mul_left_cancel₀ hs₃ (neg_inj.mp h)
  have hmix_sum {x y : ℂ} (h : s₃ * x = -(s₃ * y)) : x + y = 0 := by
    have : s₃ * (x + y) = 0 := by linear_combination h
    exact (mul_eq_zero.mp this).resolve_left hs₃
  have hpair_eq {v x y : ℝ²} (hv : v ∈ K) (hx : x ∈ K) (hy : y ∈ K)
      (hvx : v ≠ x) (hvy : v ≠ y) (hxy : x ≠ y)
      (hρ : ∃ ρ, OnCircleOfRadius {u, v, x} ρ ∧ OnCircleOfRadius {u, v, y} ρ) :
      (U - toC o r x) * (U - toC o r y) *
          star ((toC o r v - toC o r x) * (toC o r v - toC o r y)) =
        star ((U - toC o r x) * (U - toC o r y)) *
          ((toC o r v - toC o r x) * (toC o r v - toC o r y)) := by
    obtain ⟨ρ, ⟨o₁, ho₁⟩, ⟨o₂, ho₂⟩⟩ := hρ
    have huv : u ≠ v := fun h => huK (h ▸ hv)
    have hux : u ≠ x := fun h => huK (h ▸ hx)
    have huy : u ≠ y := fun h => huK (h ▸ hy)
    have huo₁ : dist u o₁ = ρ := ho₁ u (by simp)
    have hvo₁ : dist v o₁ = ρ := ho₁ v (by simp)
    have hxo₁ : dist x o₁ = ρ := ho₁ x (by simp)
    have huo₂ : dist u o₂ = ρ := ho₂ u (by simp)
    have hvo₂ : dist v o₂ = ρ := ho₂ v (by simp)
    have hyo₂ : dist y o₂ = ρ := ho₂ y (by simp)
    have hsub4 : ({u, v, x, y} : Finset ℝ²) ⊆ insert u K :=
      insert_subset (mem_insert_self u K)
        (insert_subset (mem_insert_of_mem hv)
          (insert_subset (mem_insert_of_mem hx)
            (singleton_subset_iff.mpr (mem_insert_of_mem hy))))
    have ho₁₂ : o₁ ≠ o₂ := fun h =>
      four_not_cospherical gp hsub4 huv hux huy hvx hvy hxy huo₁ hvo₁ hxo₁ (h ▸ hyo₂)
    have hsum : u + v = o₁ + o₂ := Erdos827Fan.chord_sum huv ho₁₂ huo₁ huo₂ hvo₁ hvo₂
    refine equal_radius_complex (fun h => huv (hinj h)) (toC_add_eq o r hsum) ?_ ?_ ?_
    · rw [toC_normSq_sub o hr, toC_normSq_sub o hr, hvo₁, huo₁]
    · rw [toC_normSq_sub o hr, toC_normSq_sub o hr, hxo₁, huo₁]
    · rw [toC_normSq_sub o hr, toC_normSq_sub o hr, hyo₂, huo₂]
  have hT1_fail (hf : ¬ HasDistinctCircumradii (insert u {a, b, c})) :
      eqP (s₃ * C) ∨ eqP (s₃ * A) ∨ eqP (s₃ * B) := by
    rcases fail_face_gives_equal_pair huK gp hfaces hno haK hbK hcK hab hac hbc hf with
      h | h | h
    · right; left
      have heq := hpair_eq haK hbK hcK hab hac hbc h
      have hph := phase_type1 hB hC hA (Or.inl rfl) hAB hAC heq
      rw [F_cyc1] at hph
      have hcoef : B * C * A ^ 2 = s₃ * A := by simp only [s₃]; ring
      rwa [hcoef] at hph
    · right; right
      obtain ⟨ρ, h1, h2⟩ := h
      have heq := hpair_eq hbK hcK haK hbc hab.symm hac.symm ⟨ρ, h2, h1⟩
      have hph := phase_type1 hC hA hB (Or.inl rfl) hBC hAB.symm heq
      rw [F_cyc2] at hph
      have hcoef : C * A * B ^ 2 = s₃ * B := by simp only [s₃]; ring
      rwa [hcoef] at hph
    · left
      have heq := hpair_eq hcK haK hbK hac.symm hbc.symm hab h
      have hph := phase_type1 hA hB hC (Or.inl rfl) hAC.symm hBC.symm heq
      have hcoef : A * B * C ^ 2 = s₃ * C := by simp only [s₃]; ring
      rwa [hcoef] at hph
  have hT2_fail (hf : ¬ HasDistinctCircumradii (insert u {a, b, d})) :
      eqP (s₃ * C) ∨ eqP (-(s₃ * A)) ∨ eqP (-(s₃ * B)) := by
    rcases fail_face_gives_equal_pair huK gp hfaces hno haK hbK hdK hab had hbd hf with
      h | h | h
    · right; right
      have heq := hpair_eq haK hbK hdK hab had hbd h
      have heq' : (U - B) * (U - (C + A + B)) * star ((A - B) * (A - (C + A + B))) =
          star ((U - B) * (U - (C + A + B))) * ((A - B) * (A - (C + A + B))) := by
        simpa only [← hD_CAB] using heq
      have hph := phase_type2 hC hA hB (Or.inr rfl) hAB (hD_CAB ▸ hAD) heq'
      rw [F_cyc2] at hph
      have hcoef : -(C * A * B ^ 2) = -(s₃ * B) := by simp only [s₃]; ring
      rwa [hcoef] at hph
    · right; left
      have heq := hpair_eq hbK haK hdK hab.symm hbd had h
      have heq' : (U - A) * (U - (B + C + A)) * star ((B - A) * (B - (B + C + A))) =
          star ((U - A) * (U - (B + C + A))) * ((B - A) * (B - (B + C + A))) := by
        simpa only [← hD_BCA] using heq
      have hph := phase_type2 hB hC hA (Or.inl rfl) hAB.symm (hD_BCA ▸ hBD) heq'
      rw [F_cyc1] at hph
      have hcoef : -(B * C * A ^ 2) = -(s₃ * A) := by simp only [s₃]; ring
      rwa [hcoef] at hph
    · left
      have heq := hpair_eq hdK haK hbK had.symm hbd.symm hab h
      have hph := phase_type1 hA hB hC (Or.inr hD) hAD.symm hBD.symm heq
      have hcoef : A * B * C ^ 2 = s₃ * C := by simp only [s₃]; ring
      rwa [hcoef] at hph
  have hT3_fail (hf : ¬ HasDistinctCircumradii (insert u {a, c, d})) :
      eqP (s₃ * B) ∨ eqP (-(s₃ * A)) ∨ eqP (-(s₃ * C)) := by
    rcases fail_face_gives_equal_pair huK gp hfaces hno haK hcK hdK hac had hcd hf with
      h | h | h
    · right; right
      have heq := hpair_eq haK hcK hdK hac had hcd h
      have heq' : (U - C) * (U - (A + B + C)) * star ((A - C) * (A - (A + B + C))) =
          star ((U - C) * (U - (A + B + C))) * ((A - C) * (A - (A + B + C))) := by
        simpa only [← hD] using heq
      have hph := phase_type2 hA hB hC (Or.inl rfl) hAC (hD ▸ hAD) heq'
      have hcoef : -(A * B * C ^ 2) = -(s₃ * C) := by simp only [s₃]; ring
      rwa [hcoef] at hph
    · right; left
      have heq := hpair_eq hcK haK hdK hac.symm hcd had h
      have heq' : (U - A) * (U - (B + C + A)) * star ((C - A) * (C - (B + C + A))) =
          star ((U - A) * (U - (B + C + A))) * ((C - A) * (C - (B + C + A))) := by
        simpa only [← hD_BCA] using heq
      have hph := phase_type2 hB hC hA (Or.inr rfl) hAC.symm (hD_BCA ▸ hCD) heq'
      rw [F_cyc1] at hph
      have hcoef : -(B * C * A ^ 2) = -(s₃ * A) := by simp only [s₃]; ring
      rwa [hcoef] at hph
    · left
      obtain ⟨ρ, h1, h2⟩ := h
      have heq := hpair_eq hdK hcK haK hcd.symm had.symm hac.symm ⟨ρ, h2, h1⟩
      have hph := phase_type1 hC hA hB (Or.inr hD_CAB) hCD.symm hAD.symm heq
      rw [F_cyc2] at hph
      have hcoef : C * A * B ^ 2 = s₃ * B := by simp only [s₃]; ring
      rwa [hcoef] at hph
  have hT4_fail (hf : ¬ HasDistinctCircumradii (insert u {b, c, d})) :
      eqP (s₃ * A) ∨ eqP (-(s₃ * B)) ∨ eqP (-(s₃ * C)) := by
    rcases fail_face_gives_equal_pair huK gp hfaces hno hbK hcK hdK hbc hbd hcd hf with
      h | h | h
    · right; right
      have heq := hpair_eq hbK hcK hdK hbc hbd hcd h
      have heq' : (U - C) * (U - (A + B + C)) * star ((B - C) * (B - (A + B + C))) =
          star ((U - C) * (U - (A + B + C))) * ((B - C) * (B - (A + B + C))) := by
        simpa only [← hD] using heq
      have hph := phase_type2 hA hB hC (Or.inr rfl) hBC (hD ▸ hBD) heq'
      have hcoef : -(A * B * C ^ 2) = -(s₃ * C) := by simp only [s₃]; ring
      rwa [hcoef] at hph
    · right; left
      have heq := hpair_eq hcK hbK hdK hbc.symm hcd hbd h
      have heq' : (U - B) * (U - (C + A + B)) * star ((C - B) * (C - (C + A + B))) =
          star ((U - B) * (U - (C + A + B))) * ((C - B) * (C - (C + A + B))) := by
        simpa only [← hD_CAB] using heq
      have hph := phase_type2 hC hA hB (Or.inl rfl) hBC.symm (hD_CAB ▸ hCD) heq'
      rw [F_cyc2] at hph
      have hcoef : -(C * A * B ^ 2) = -(s₃ * B) := by simp only [s₃]; ring
      rwa [hcoef] at hph
    · left
      have heq := hpair_eq hdK hbK hcK hbd.symm hcd.symm hbc h
      have hph := phase_type1 hB hC hA (Or.inr hD_BCA) hBD.symm hCD.symm heq
      rw [F_cyc1] at hph
      have hcoef : B * C * A ^ 2 = s₃ * A := by simp only [s₃]; ring
      rwa [hcoef] at hph
  have h12 (f1 : ¬ HasDistinctCircumradii (insert u {a, b, c}))
      (f2 : ¬ HasDistinctCircumradii (insert u {a, b, d})) : eqP (s₃ * C) := by
    rcases hT1_fail f1 with h | h | h <;> rcases hT2_fail f2 with k | k | k
    · exact h
    · exact (hCA_sum (hmix_sum (eqP_unique h k))).elim
    · exact (hBC_sum (by rw [add_comm]; exact hmix_sum (eqP_unique h k))).elim
    · exact (hAC (hpos_inj (eqP_unique h k))).elim
    · exact (hAA_sum (hmix_sum (eqP_unique h k))).elim
    · exact (hAB_sum (hmix_sum (eqP_unique h k))).elim
    · exact (hBC (hpos_inj (eqP_unique h k))).elim
    · exact (hAB_sum (by rw [add_comm]; exact hmix_sum (eqP_unique h k))).elim
    · exact (hBB_sum (hmix_sum (eqP_unique h k))).elim
  have h13 (f1 : ¬ HasDistinctCircumradii (insert u {a, b, c}))
      (f3 : ¬ HasDistinctCircumradii (insert u {a, c, d})) : eqP (s₃ * B) := by
    rcases hT1_fail f1 with h | h | h <;> rcases hT3_fail f3 with k | k | k
    · exact (hBC.symm (hpos_inj (eqP_unique h k))).elim
    · exact (hCA_sum (hmix_sum (eqP_unique h k))).elim
    · exact (hCC_sum (hmix_sum (eqP_unique h k))).elim
    · exact (hAB (hpos_inj (eqP_unique h k))).elim
    · exact (hAA_sum (hmix_sum (eqP_unique h k))).elim
    · exact (hCA_sum (by rw [add_comm]; exact hmix_sum (eqP_unique h k))).elim
    · exact h
    · exact (hAB_sum (by rw [add_comm]; exact hmix_sum (eqP_unique h k))).elim
    · exact (hBC_sum (hmix_sum (eqP_unique h k))).elim
  have h23 (f2 : ¬ HasDistinctCircumradii (insert u {a, b, d}))
      (f3 : ¬ HasDistinctCircumradii (insert u {a, c, d})) : eqP (-(s₃ * A)) := by
    rcases hT2_fail f2 with h | h | h <;> rcases hT3_fail f3 with k | k | k
    · exact (hBC.symm (hpos_inj (eqP_unique h k))).elim
    · exact (hCA_sum (hmix_sum (eqP_unique h k))).elim
    · exact (hCC_sum (hmix_sum (eqP_unique h k))).elim
    · exact (hAB_sum (by rw [add_comm]; exact hmix_sum (eqP_unique k h))).elim
    · exact h
    · exact (hAC (hneg_inj (eqP_unique h k))).elim
    · exact (hBB_sum (hmix_sum (eqP_unique k h))).elim
    · exact (hAB.symm (hneg_inj (eqP_unique h k))).elim
    · exact (hBC (hneg_inj (eqP_unique h k))).elim
  have hno_123 (f1 : ¬ HasDistinctCircumradii (insert u {a, b, c}))
      (f2 : ¬ HasDistinctCircumradii (insert u {a, b, d}))
      (f3 : ¬ HasDistinctCircumradii (insert u {a, c, d})) : False := by
    have hCeq := h12 f1 f2
    have hBeq := h13 f1 f3
    exact hBC.symm (hpos_inj (eqP_unique hCeq hBeq))
  have hno_124 (f1 : ¬ HasDistinctCircumradii (insert u {a, b, c}))
      (f2 : ¬ HasDistinctCircumradii (insert u {a, b, d}))
      (f4 : ¬ HasDistinctCircumradii (insert u {b, c, d})) : False := by
    have hCeq := h12 f1 f2
    rcases hT4_fail f4 with k | k | k
    · exact hAC.symm (hpos_inj (eqP_unique hCeq k))
    · exact hBC_sum (by rw [add_comm]; exact hmix_sum (eqP_unique hCeq k))
    · exact hCC_sum (hmix_sum (eqP_unique hCeq k))
  have hno_134 (f1 : ¬ HasDistinctCircumradii (insert u {a, b, c}))
      (f3 : ¬ HasDistinctCircumradii (insert u {a, c, d}))
      (f4 : ¬ HasDistinctCircumradii (insert u {b, c, d})) : False := by
    have hBeq := h13 f1 f3
    rcases hT4_fail f4 with k | k | k
    · exact hAB.symm (hpos_inj (eqP_unique hBeq k))
    · exact hBB_sum (hmix_sum (eqP_unique hBeq k))
    · exact hBC_sum (hmix_sum (eqP_unique hBeq k))
  have hno_234 (f2 : ¬ HasDistinctCircumradii (insert u {a, b, d}))
      (f3 : ¬ HasDistinctCircumradii (insert u {a, c, d}))
      (f4 : ¬ HasDistinctCircumradii (insert u {b, c, d})) : False := by
    have hAeq := h23 f2 f3
    rcases hT4_fail f4 with k | k | k
    · exact hAA_sum (hmix_sum (eqP_unique k hAeq))
    · exact hAB (hneg_inj (eqP_unique hAeq k))
    · exact hAC (hneg_inj (eqP_unique hAeq k))
  let T₁ : Finset ℝ² := {a, b, c}
  let T₂ : Finset ℝ² := {a, b, d}
  let T₃ : Finset ℝ² := {a, c, d}
  let T₄ : Finset ℝ² := {b, c, d}
  have hT₁m : T₁ ∈ K.powersetCard 3 := mem_powersetCard.mpr
    ⟨insert_subset haK (insert_subset hbK (singleton_subset_iff.mpr hcK)), by simp [T₁, hab, hac, hbc]⟩
  have hT₂m : T₂ ∈ K.powersetCard 3 := mem_powersetCard.mpr
    ⟨insert_subset haK (insert_subset hbK (singleton_subset_iff.mpr hdK)), by simp [T₂, hab, had, hbd]⟩
  have hT₃m : T₃ ∈ K.powersetCard 3 := mem_powersetCard.mpr
    ⟨insert_subset haK (insert_subset hcK (singleton_subset_iff.mpr hdK)), by simp [T₃, hac, had, hcd]⟩
  have hT₄m : T₄ ∈ K.powersetCard 3 := mem_powersetCard.mpr
    ⟨insert_subset hbK (insert_subset hcK (singleton_subset_iff.mpr hdK)), by simp [T₄, hbc, hbd, hcd]⟩
  have h12ne : T₁ ≠ T₂ := fun h => by
    have : d ∈ T₁ := h ▸ (show d ∈ T₂ by simp [T₂])
    simp [T₁, had.symm, hbd.symm, hcd.symm] at this
  have h13ne : T₁ ≠ T₃ := fun h => by
    have : d ∈ T₁ := h ▸ (show d ∈ T₃ by simp [T₃])
    simp [T₁, had.symm, hbd.symm, hcd.symm] at this
  have h14ne : T₁ ≠ T₄ := fun h => by
    have : d ∈ T₁ := h ▸ (show d ∈ T₄ by simp [T₄])
    simp [T₁, had.symm, hbd.symm, hcd.symm] at this
  have h23ne : T₂ ≠ T₃ := fun h => by
    have : c ∈ T₂ := h ▸ (show c ∈ T₃ by simp [T₃])
    simp [T₂, hac.symm, hbc.symm, hcd] at this
  have h24ne : T₂ ≠ T₄ := fun h => by
    have : c ∈ T₂ := h ▸ (show c ∈ T₄ by simp [T₄])
    simp [T₂, hac.symm, hbc.symm, hcd] at this
  have h34ne : T₃ ≠ T₄ := fun h => by
    have : b ∈ T₃ := h ▸ (show b ∈ T₄ by simp [T₄])
    simp [T₃, hab.symm, hbc, hbd] at this
  by_contra hlt
  have not_both {X Y : Finset ℝ²} (hX : X ∈ K.powersetCard 3) (hY : Y ∈ K.powersetCard 3)
      (hXY : X ≠ Y) (gX : HasDistinctCircumradii (insert u X))
      (gY : HasDistinctCircumradii (insert u Y)) : False := by
    have hsub : ({X, Y} : Finset (Finset ℝ²)) ⊆
        (K.powersetCard 3).filter (fun T => HasDistinctCircumradii (insert u T)) :=
      insert_subset (mem_filter.mpr ⟨hX, gX⟩)
        (singleton_subset_iff.mpr (mem_filter.mpr ⟨hY, gY⟩))
    have hle := card_le_card hsub
    rw [card_pair hXY] at hle
    exact hlt hle
  by_cases g1 : HasDistinctCircumradii (insert u T₁)
  · exact hno_234
      (fun g2 => not_both hT₁m hT₂m h12ne g1 g2)
      (fun g3 => not_both hT₁m hT₃m h13ne g1 g3)
      (fun g4 => not_both hT₁m hT₄m h14ne g1 g4)
  · by_cases g2 : HasDistinctCircumradii (insert u T₂)
    · exact hno_134 g1
        (fun g3 => not_both hT₂m hT₃m h23ne g2 g3)
        (fun g4 => not_both hT₂m hT₄m h24ne g2 g4)
    · by_cases g3 : HasDistinctCircumradii (insert u T₃)
      · exact hno_124 g1 g2
          (fun g4 => not_both hT₃m hT₄m h34ne g3 g4)
      · exact hno_123 g1 g2 g3
