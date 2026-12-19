import OMAStatements.S_mo_333152
import Mathlib

open OMA.S_mo_333152 Polynomial
open scoped Polynomial

noncomputable section

private def p₀ : K := RatFunc.C (RatFunc.X : RatFunc ℚ)
private def q₀ : K := RatFunc.X
private def j₀ : K := 4*p₀^3 + 27*q₀^2
private def h₀ : K := 27*p₀^3 + 729*q₀^2/4

@[simp] private lemma map_p₀ : algebraMap K Ω p₀ = p := rfl
@[simp] private lemma map_q₀ : algebraMap K Ω q₀ = q := rfl
@[simp] private lemma map_j₀ : algebraMap K Ω j₀ = disc := by
  simp only [j₀, disc, map_add, map_mul, map_pow, map_p₀, map_q₀, map_ofNat]
@[simp] private lemma map_h₀ : algebraMap K Ω h₀ = height := by
  simp only [h₀, height, map_add, map_mul, map_pow, map_div₀, map_p₀, map_q₀, map_ofNat]

private lemma t_trans : Transcendental K t := by
  let : IsSimpleRing (RatFunc K) := DivisionRing.isSimpleRing (RatFunc K)
  let : IsScalarTower K (RatFunc K) Ω :=
    IsScalarTower.of_algebraMap_eq (R := K) (S := RatFunc K) (A := Ω) fun _ => rfl
  exact (transcendental_algebraMap_iff (RingHom.injective (algebraMap (RatFunc K) Ω))).2
    RatFunc.transcendental_X

private lemma q_ne : q ≠ 0 :=
  (_root_.map_ne_zero (algebraMap K Ω)).2 RatFunc.X_ne_zero

private lemma disc_ne : disc ≠ 0 := by
  rw [← map_j₀]
  apply (_root_.map_ne_zero (algebraMap K Ω)).2
  intro hj
  let F : (RatFunc ℚ)[X] := C 27 * X^2 + C (4*(RatFunc.X : RatFunc ℚ)^3)
  have he : aeval (RatFunc.X : K) F = j₀ := by
    change (aeval (RatFunc.X : K)) (_ + _) = _
    rw [map_add, map_mul, map_pow, aeval_C, aeval_C, aeval_X]
    rw [RatFunc.algebraMap_eq_C]
    rw [map_mul, map_pow, map_ofNat, map_ofNat]
    change 27*q₀^2+4*p₀^3 = 4*p₀^3+27*q₀^2
    exact add_comm _ _
  have hr : aeval (RatFunc.X : K) F = aeval (RatFunc.X : K) (0 : (RatFunc ℚ)[X]) := by
    rw [he, hj, map_zero]
  have h := (transcendental_iff_injective.mp (RatFunc.transcendental_X (K := RatFunc ℚ))) hr
  have hc : F.coeff 2 = 27 := by
    change (_+_ : (RatFunc ℚ)[X]).coeff 2 = _
    rw [coeff_add, coeff_C_mul, coeff_X_pow, if_pos rfl, mul_one, coeff_C,
      if_neg (by decide : (2 : ℕ) ≠ 0), add_zero]
  rw [h, coeff_zero] at hc
  exact (by norm_num : (27 : RatFunc ℚ) ≠ 0) hc.symm

private lemma height_ne : height ≠ 0 := by
  have h : height = 27*disc/4 := by unfold height disc; ring
  rw [h]
  exact div_ne_zero (mul_ne_zero (by norm_num) disc_ne) (by norm_num)

private lemma quad_zero {x₀ x₁ x₂ A B C : Ω}
    (h01 : x₀ ≠ x₁) (h12 : x₁ ≠ x₂) (h02 : x₀ ≠ x₂)
    (h₁ : A+B*x₀+C*x₀^2 = 0) (h₂ : A+B*x₁+C*x₁^2 = 0)
    (h₃ : A+B*x₂+C*x₂^2 = 0) : A = 0 ∧ B = 0 ∧ C = 0 := by
  have h (x z : Ω) (hxz : x ≠ z) (hx : A+B*x+C*x^2 = 0)
      (hz : A+B*z+C*z^2 = 0) : B+C*(x+z) = 0 := by
    apply (mul_eq_zero.mp (_ : (x-z)*(B+C*(x+z)) = 0)).resolve_left (sub_ne_zero.mpr hxz)
    linear_combination hx - hz
  have s₁ := h x₀ x₁ h01 h₁ h₂
  have s₂ := h x₀ x₂ h02 h₁ h₃
  have hC : C = 0 := by
    apply (mul_eq_zero.mp (_ : C*(x₁-x₂) = 0)).resolve_right (sub_ne_zero.mpr h12)
    linear_combination s₁ - s₂
  have hB : B = 0 := by simpa [hC] using s₁
  exact ⟨by simpa [hC, hB] using h₁, hB, hC⟩

private lemma three_ne (x : Fin 3 → Ω) (hx : Function.Injective x) :
    x 0 ≠ x 1 ∧ x 1 ≠ x 2 ∧ x 0 ≠ x 2 :=
  ⟨hx.ne (by decide), hx.ne (by decide), hx.ne (by decide)⟩

private lemma vieta (x : Fin 3 → Ω) (hi : Function.Injective x)
    (hx : ∀ i, x i ^ 3 + p*x i + q = 0) :
    x 0+x 1+x 2 = 0 ∧ x 0*x 1+x 0*x 2+x 1*x 2 = p ∧ x 0*x 1*x 2 = -q := by
  obtain ⟨h01, h12, h02⟩ := three_ne x hi
  let A := -(x 0*x 1*x 2)-q
  let B := x 0*x 1+x 0*x 2+x 1*x 2-p
  let C := -(x 0+x 1+x 2)
  have h (i : Fin 3) : A+B*x i+C*(x i)^2 = 0 := by
    have he : A+B*x i+C*(x i)^2 =
        (x i-x 0)*(x i-x 1)*(x i-x 2) - (x i^3 + p*x i+q) := by
      dsimp [A, B, C]
      ring
    rw [he, hx i, sub_zero]
    fin_cases i <;> simp
  obtain ⟨ha, hb, hc⟩ := quad_zero h01 h12 h02 (h 0) (h 1) (h 2)
  exact ⟨neg_eq_zero.mp hc, sub_eq_zero.mp hb, by dsimp [A] at ha; linear_combination -ha⟩

private lemma distinct_roots : ∃ x : Fin 3 → Ω, Function.Injective x ∧
    ∀ i, x i ^ 3 + p*x i + q = 0 := by
  classical
  let F : Poly := X^3 + C p * X + C q
  have hd : F.natDegree = 3 := by dsimp [F]; compute_degree!
  have hF : F ≠ 0 := by intro hf; simp [hf] at hd
  have hn : F.roots.Nodup := by
    rw [Multiset.nodup_iff_count_le_one]
    intro a
    by_contra! h
    have h' : (gcd F F.derivative).IsRoot a :=
      (one_lt_rootMultiplicity_iff_isRoot_gcd hF).mp (by rwa [← count_roots])
    have ha := eval_eq_zero_of_dvd_of_eval_eq_zero (gcd_dvd_left F F.derivative) h'
    have hb := eval_eq_zero_of_dvd_of_eval_eq_zero (gcd_dvd_right F F.derivative) h'
    have ha' : a^3 + p*a + q = 0 := by simpa [F, IsRoot] using ha
    have hb' : 3*a^2+p = 0 := by simpa [F, IsRoot, derivative_pow, derivative_mul] using hb
    have hp : p = -3*a^2 := by linear_combination hb'
    have hq : q = 2*a^3 := by linear_combination ha' - a*hb'
    exact disc_ne (by rw [disc, hp, hq]; ring)
  have hc : F.roots.toFinset.card = 3 := by
    rw [Multiset.toFinset_card_of_nodup hn, ← (IsAlgClosed.splits F).natDegree_eq_card_roots, hd]
  let j := (F.roots.toFinset.equivFinOfCardEq hc).symm
  refine ⟨fun i => (j i).val, Subtype.val_injective.comp j.injective, fun i => ?_⟩
  have hm := Multiset.mem_toFinset.mp (j i).property
  simpa [F, IsRoot] using (mem_roots hF).mp hm

private lemma radical_exists : ∃ x y : Fin 3 → Ω, radicalData x y := by
  obtain ⟨x, hi, hx⟩ := distinct_roots
  choose y hy using fun i : Fin 3 => IsAlgClosed.exists_pow_nat_eq (t-x i) (n := 3) (by decide)
  exact ⟨x, y, hi, hx, hy⟩

private lemma interpolate (x y : Fin 3 → Ω) (hi : Function.Injective x) :
    ∃ A B C : Ω, ∀ i, y i = A+B*x i+C*(x i)^2 := by
  obtain ⟨h01, h12, h02⟩ := three_ne x hi
  let m₁ := (y 1-y 0)/(x 1-x 0)
  let m₂ := (y 2-y 1)/(x 2-x 1)
  let c := (m₂-m₁)/(x 2-x 0)
  let b := m₁-c*(x 1+x 0)
  let a := y 0-b*x 0-c*(x 0)^2
  have hm₁ : m₁*(x 1-x 0) = y 1-y 0 := div_mul_cancel₀ _ (sub_ne_zero.mpr h01.symm)
  have hm₂ : m₂*(x 2-x 1) = y 2-y 1 := div_mul_cancel₀ _ (sub_ne_zero.mpr h12.symm)
  have hc : c*(x 2-x 0) = m₂-m₁ := div_mul_cancel₀ _ (sub_ne_zero.mpr h02.symm)
  have h₂ : c*(x 2+x 1) + b = m₂ := by dsimp [b]; linear_combination hc
  refine ⟨a, b, c, fun i => ?_⟩
  have hy₀ : y 0 = a+b*x 0+c*(x 0)^2 := by dsimp [a]; ring
  have hy₁ : y 1 = a+b*x 1+c*(x 1)^2 := by
    dsimp [b] at hy₀ ⊢
    linear_combination hy₀ - hm₁
  have hy₂ : y 2 = a+b*x 2+c*(x 2)^2 := by
    linear_combination hy₁ - hm₂ - (x 2-x 1)*h₂
  fin_cases i
  · exact hy₀
  · exact hy₁
  · exact hy₂

private lemma not_linear_root (A B : K) (hB : B ≠ 0) :
    algebraMap K Ω A + algebraMap K Ω B * t ≠ 0 := by
  intro h
  have he : aeval t (C A + C B * X) = aeval t (0 : K[X]) := by simpa using h
  have hc := congrArg (fun F : K[X] => F.coeff 1) ((transcendental_iff_injective.mp t_trans) he)
  exact hB (by simpa [coeff_C_mul, coeff_X] using hc)

private lemma interpolate_normalized (x y : Fin 3 → Ω) (h : radicalData x y) :
    ∃ a b c : Ω, c ≠ 0 ∧ ∀ i, y i = c*(a+b*x i+(x i)^2) := by
  obtain ⟨A, B, C, hABC⟩ := interpolate x y h.1
  obtain ⟨h01, h12, h02⟩ := three_ne x h.1
  have hC : C ≠ 0 := by
    intro hC
    have he (i : Fin 3) : (A^3-B^3*q-t)+(3*A^2*B-B^3*p+1)*x i+
        (3*A*B^2)*(x i)^2 = 0 := by
      have h₁ := h.2.2 i
      rw [hABC i, hC, zero_mul, add_zero] at h₁
      linear_combination h₁ - B^3*(h.2.1 i)
    obtain ⟨ha, hb, hab⟩ := quad_zero h01 h12 h02 (he 0) (he 1) (he 2)
    have hB : B ≠ 0 := by
      intro hz
      norm_num [hz] at hb
    have hA : A = 0 := by
      exact (mul_eq_zero.mp ((mul_eq_zero.mp hab).resolve_right (pow_ne_zero _ hB))).resolve_left
        (by norm_num)
    rw [hA] at ha hb
    have htq : q+p*t = 0 := by
      linear_combination -p*ha + q*hb
    exact not_linear_root q₀ p₀
      (RatFunc.C_injective.ne RatFunc.X_ne_zero ∘ fun hp => hp.trans (map_zero RatFunc.C).symm)
      (by simpa using htq)
  refine ⟨A/C, B/C, C, hC, fun i => ?_⟩
  rw [hABC i]
  field_simp

private lemma cube_remainder {a b z : Ω} (hz : z^3+p*z+q = 0) :
    (a+b*z+z^2)^3 = remConst a b + remLinear a b*z + cubic a b*z^2 := by
  unfold remConst remLinear cubic
  linear_combination
    (6*a*b + b^3 - 3*b*p + 3*b*z^2 - q + z^3 + z*(3*a + 3*b^2 - p))*hz

private lemma radical_chart (x y : Fin 3 → Ω) (h : radicalData x y) :
    ∃ a b c : Ω, c ≠ 0 ∧ (∀ i, y i = c*(a+b*x i+(x i)^2)) ∧
      cubic a b = 0 ∧ c^3 * remLinear a b = -1 ∧
      t = -(remConst a b) / remLinear a b ∧
      radicalV y = -(3*a-2*p)^3 / remLinear a b := by
  obtain ⟨a, b, c, hc, hy⟩ := interpolate_normalized x y h
  obtain ⟨h01, h12, h02⟩ := three_ne x h.1
  have he (i : Fin 3) : (c^3*remConst a b-t)+(c^3*remLinear a b+1)*x i+
      (c^3*cubic a b)*(x i)^2 = 0 := by
    have h₁ := h.2.2 i
    rw [hy i, mul_pow, cube_remainder (h.2.1 i)] at h₁
    linear_combination h₁
  obtain ⟨ha, hb, hab⟩ := quad_zero h01 h12 h02 (he 0) (he 1) (he 2)
  have hL : c^3*remLinear a b = -1 := by linear_combination hb
  have hn : remLinear a b ≠ 0 := by intro hz; simp [hz] at hL
  refine ⟨a, b, c, hc, hy, (mul_eq_zero.mp hab).resolve_left (pow_ne_zero _ hc), hL, ?_, ?_⟩
  · apply (eq_div_iff hn).2
    linear_combination remConst a b * hL - remLinear a b * ha
  · obtain ⟨hs, hp, _⟩ := vieta x h.1 h.2.1
    have hsq : x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 = -2*p := by
      linear_combination (x 0+x 1+x 2)*hs - 2*hp
    have hsum : y 0+y 1+y 2 = c*(3*a-2*p) := by
      rw [hy 0, hy 1, hy 2]
      linear_combination c*b*hs + c*hsq
    rw [radicalV, hsum, mul_pow]
    exact (eq_div_iff hn).mpr (by linear_combination (3*a-2*p)^3*hL)

private lemma no_polynomial_square {F : Type*} [Field F] {A B : F[X]}
    (hB : B ≠ 0) (H : F) : A^2 ≠ B^2*(X^3+C H) := by
  intro h
  have hD : (X^3+C H).natDegree = 3 := by compute_degree!
  have hN : X^3+C H ≠ 0 := by intro hz; simp [hz] at hD
  have h' := congrArg natDegree h
  simp only [natDegree_pow, natDegree_mul (pow_ne_zero _ hB) hN, hD] at h'
  omega

private abbrev CurveRing := QuadraticAlgebra K[X] (X^3+C h₀) 0

private def curveEval (d e : Ω) (he : e^2 = d^3+height) : CurveRing →+* Ω where
  toFun z := aeval d z.re + aeval d z.im * e
  map_one' := by change aeval d 1 + aeval d 0 * e = 1; simp
  map_zero' := by change aeval d 0 + aeval d 0 * e = 0; simp
  map_add' z w := by simp only [QuadraticAlgebra.re_add, QuadraticAlgebra.im_add, map_add]; ring
  map_mul' z w := by
    simp only [QuadraticAlgebra.re_mul, QuadraticAlgebra.im_mul, zero_mul, add_zero,
      map_add, map_mul, map_pow, aeval_X, aeval_C, map_h₀]
    linear_combination -(aeval d z.im * aeval d w.im)*he

private lemma curveEval_injective {d e : Ω} (hd : Transcendental K d)
    (he : e^2 = d^3+height) : Function.Injective (curveEval d e he) := by
  have hz (z : CurveRing) (hh : curveEval d e he z = 0) : z = 0 := by
    change aeval d z.re + aeval d z.im * e = 0 at hh
    have h : aeval d (z.re^2) = aeval d (z.im^2*(X^3+C h₀)) := by
      simp only [map_pow, map_mul, map_add, aeval_X, aeval_C, map_h₀, ← he]
      linear_combination (aeval d z.re - aeval d z.im * e)*hh
    have hi := transcendental_iff_injective.mp hd
    have him : z.im = 0 := by
      by_contra hn
      exact no_polynomial_square hn h₀ (hi h)
    have hre : z.re = 0 := hi (by simpa [him] using hh)
    exact QuadraticAlgebra.ext hre him
  intro z w hzw
  apply sub_eq_zero.mp
  apply hz
  simp [hzw]

private instance : IsDomain CurveRing := by
  obtain ⟨e, he⟩ := IsAlgClosed.exists_pow_nat_eq (t^3+height) (n := 2) (by decide)
  exact (curveEval_injective t_trans he).isDomain (curveEval t e he)

private def curveFracEval (d e : Ω) (hd : Transcendental K d) (he : e^2 = d^3+height) :
    FractionRing CurveRing →ₐ[K] Ω where
  __ := IsFractionRing.lift (curveEval_injective hd he)
  commutes' k := by
    change IsFractionRing.lift (curveEval_injective hd he)
      ((algebraMap CurveRing (FractionRing CurveRing)) (algebraMap K CurveRing k)) = _
    rw [IsFractionRing.lift_algebraMap]
    change aeval d (C k) + aeval d 0 * e = _
    simp

section Numerators

variable {R : Type*} [CommRing R]

private def den (P J d : R) :=
  18*d*(d^6 + 9*P*d^5 + 81*P^2*d^4 + 54*J*d^3 + 243*P*J*d^2 + 729*J^2)

private def uLead (P J d : R) :=
  2*d^6 - 18*P*d^5 - 54*J*d^3 + 972*P*J*d^2 - 2916*J^2

private def uOffset (P Q J d : R) :=
  -243*Q*d^6 - 2187*P*Q*d^5 - 6561*Q*J*d^3

private def wLead (P J d : R) :=
  2*d^6 + 36*P*d^5 - 54*J*d^3 - 1944*P*J*d^2 - 2916*J^2

private def wOffset (Q J d : R) := 243*Q*d^6 + 6561*Q*J*d^3

private def mLead (P J d : R) :=
  18*d*(d^5 + 12*P*d^4 + 54*P^2*d^3 + 27*J*d^2 - 162*P*J*d)

private def mOffset (Q J d : R) := d*(729*Q*d^5 + 19683*Q*J*d^2)

private def vLead (P J d : R) := 3*(uLead P J d - wLead P J d + mLead P J d)
private def vOffset (P Q J d : R) :=
  3*(uOffset P Q J d - wOffset Q J d + mOffset Q J d)

end Numerators

@[simp] private lemma eval_denom (d : Ω) : denom.eval d = den p disc d := by
  simp [denom, den]
@[simp] private lemma eval_uLinear (d : Ω) : uLinear.eval d = uLead p disc d := by
  simp [uLinear, uLead]
@[simp] private lemma eval_uConst (d : Ω) : uConst.eval d = uOffset p q disc d := by
  simp [uConst, uOffset]
@[simp] private lemma eval_vLinear (d : Ω) : vLinear.eval d = vLead p disc d := by
  simp [vLinear, vLead, wLead, mLead]
@[simp] private lemma eval_vConst (d : Ω) : vConst.eval d = vOffset p q disc d := by
  simp [vConst, vOffset, wOffset, mOffset]

private lemma den_degree {F : Type*} [Field F] [CharZero F] (P J : F) :
    (den (C P) (C J) X).natDegree = 7 := by
  simp only [den, ← C_ofNat, ← map_mul, ← map_pow]
  compute_degree!

private lemma uLead_degree {F : Type*} [Field F] [CharZero F] (P J : F) :
    (uLead (C P) (C J) X).natDegree = 6 := by
  simp only [uLead, ← C_ofNat, ← map_mul, ← map_pow]
  compute_degree!

private lemma denom_degree : denom.natDegree = 7 := den_degree p disc
private lemma uLinear_degree : uLinear.natDegree = 6 := uLead_degree p disc
private lemma uConst_degree_le : uConst.natDegree ≤ 6 := by
  simp only [uConst, ← C_ofNat, ← map_neg, ← map_mul]
  compute_degree!

private lemma eval_denom_ne {d : Ω} (hd : Transcendental K d) : denom.eval d ≠ 0 := by
  let F : K[X] := den (C p₀) (C j₀) X
  have he : aeval d F = denom.eval d := by
    rw [eval_denom]
    simp only [F, den, map_add, map_mul, map_pow, map_ofNat, aeval_X, aeval_C, map_p₀, map_j₀]
  intro hz
  have hf : F = 0 := (transcendental_iff_injective.mp hd) (by rw [he, hz, map_zero])
  have hdg : F.natDegree = 7 := den_degree p₀ j₀
  simp [hf] at hdg

private lemma eval_uLinear_ne {d : Ω} (hd : Transcendental K d) : uLinear.eval d ≠ 0 := by
  let F : K[X] := uLead (C p₀) (C j₀) X
  have he : aeval d F = uLinear.eval d := by
    rw [eval_uLinear]
    simp only [F, uLead, map_add, map_sub, map_mul, map_pow, map_ofNat,
      aeval_X, aeval_C, map_p₀, map_j₀]
  intro hz
  have hf : F = 0 := (transcendental_iff_injective.mp hd) (by rw [he, hz, map_zero])
  have hdg : F.natDegree = 6 := uLead_degree p₀ j₀
  simp [hf] at hdg

private def chartA (d : Ω) := (6*p-d)/9
private def chartB (d e : Ω) := (e-27*q/2)/(3*(d+3*p))
private def chartD (a : Ω) := 6*p-9*a
private def chartE (a b : Ω) := 3*(chartD a+3*p)*b+27*q/2

private def chartNorm (a b : Ω) :=
  a^3 + a*p^2 - b*p*q + p*(-2*a^2 + a*b^2) + q^2 - q*(-3*a*b+b^3)

private def mapW (d e : Ω) := (wLead p disc d * e + wOffset q disc d) / den p disc d

private lemma chartD_E_curve {a b : Ω} (h : cubic a b = 0) :
    chartE a b ^ 2 = chartD a ^ 3 + height := by
  unfold chartE chartD height
  unfold cubic at h
  linear_combination 243*(a-p)*h

private lemma chartA_B_curve {d e : Ω} (he : e^2 = d^3+height) (hd : d+3*p ≠ 0) :
    cubic (chartA d) (chartB d e) = 0 := by
  unfold cubic chartA chartB
  field_simp [hd]
  unfold height at he
  ring_nf
  rw [he]
  ring

private lemma chartA_chartD (a : Ω) : chartA (chartD a) = a := by
  unfold chartA chartD
  ring

private lemma chartB_chartE {a b : Ω} (hd : chartD a+3*p ≠ 0) :
    chartB (chartD a) (chartE a b) = b := by
  unfold chartB chartE
  field_simp [hd]
  ring

private lemma chartD_chartA (d : Ω) : chartD (chartA d) = d := by
  unfold chartA chartD
  ring

private lemma chartE_chartB {d e : Ω} (hd : d+3*p ≠ 0) :
    chartE (chartA d) (chartB d e) = e := by
  unfold chartE chartB
  rw [chartD_chartA]
  field_simp [hd]
  ring

private lemma nonconstant_add {d : Ω} (hd : Transcendental K d) :
    d+3*p ≠ 0 := by
  intro h
  have he : aeval d (X + C (3*p₀)) = aeval d (0 : K[X]) := by
    simpa only [map_add, map_mul, map_ofNat, aeval_X, aeval_C, map_zero, map_p₀] using h
  have hc := congrArg (fun F : K[X] => F.coeff 1) ((transcendental_iff_injective.mp hd) he)
  simp at hc

private lemma nonconstant_ne_zero {d : Ω} (hd : Transcendental K d) : d ≠ 0 := by
  intro hz
  have : aeval d (X : K[X]) = aeval d (0 : K[X]) := by simpa using hz
  exact X_ne_zero ((transcendental_iff_injective.mp hd) this)

section ClearedRemainders

variable {F : Type*} [CommRing F]

private def clearedConst (P Q a T Z : F) :=
  a^3*T^3 - 6*a*Z*Q*T^2 - Z^3*Q + 3*Z*P*Q*T^2 + Q^2*T^3

private def clearedLinear (P Q a T Z : F) :=
  3*a^2*Z*T^2 - 6*a*Z*P*T^2 - 3*a*Q*T^3 - Z^3*P -
    3*Z^2*Q*T + 3*Z*P^2*T^2 + 2*P*Q*T^3

private def clearedNorm (P Q a T Z : F) :=
  (a^3+a*P^2)*T^3 - Z*P*Q*T^2 + P*(-2*a^2*T^3+a*Z^2*T) + Q^2*T^3 - Q*(-3*a*Z*T^2+Z^3)

end ClearedRemainders

set_option maxHeartbeats 1500000 in
private lemma cleared_chart_products {F : Type*} [Field F] [CharZero F] (P Q J d e : F)
    (hJ : J = 4*P^3+27*Q^2) (hE : e^2 = d^3+27*J/4) :
    let a := (6*P-d)/9
    let T := 3*(d+3*P)
    let Z := e-27*Q/2
    let N := den P J d
    let L := clearedLinear P Q a T Z
    clearedConst P Q a T Z*N+(uLead P J d*e+uOffset P Q J d)*L = 0 ∧
      -(3*a-2*P)^3*N*T^3 = (vLead P J d*e+vOffset P Q J d)*L ∧
      clearedNorm P Q a T Z*N+(wLead P J d*e+wOffset Q J d)*L = 0 := by
  dsimp only
  let fm := d^3-9*P*d^2+27*J
  let fp := d^3+9*P*d^2+27*J
  let g := fp+54*d*P^2
  let rc := fm*(27*J-2*d^3+54*d*P^2)/54+Q*(-27*J+5*d^3+27*d^2*P)*e
  let rl := -9*d*Q*fm/2+d*g*e/3
  let rn := (729*J^2+216*J*d^3+486*J*d^2*P+1458*J*d*P^2-2*d^6-36*d^5*P+
    54*d^4*P^2)/54-Q*(27*J+4*d^3)*e
  have hc : clearedConst P Q ((6*P-d)/9) (3*(d+3*P)) (e-27*Q/2) = rc := by
    dsimp [clearedConst, rc, fm]
    linear_combination (Q*(-2*e+81*Q)/2)*hE -
      ((108*J-4*d^3-36*d^2*P+216*d*P^2-162*e*Q+432*P^3+729*Q^2)/8)*hJ
  have hl : clearedLinear P Q ((6*P-d)/9) (3*(d+3*P)) (e-27*Q/2) = rl := by
    dsimp [clearedLinear, rl, fm, g, fp]
    linear_combination ((-18*d*Q-2*e*P+27*P*Q)/2)*hE +
      (9*(-8*d*e+54*d*Q-6*e*P+81*P*Q)/8)*hJ
  have hn : clearedNorm P Q ((6*P-d)/9) (3*(d+3*P)) (e-27*Q/2) = rn := by
    dsimp [clearedNorm, rn]
    linear_combination ((-2*d^2*P+6*d*P^2-6*e*Q+36*P^3+243*Q^2)/6)*hE -
      ((108*J+32*d^3+90*d^2*P+162*d*P^2-162*e*Q+108*P^3+729*Q^2)/8)*hJ
  rw [hc, hl, hn]
  refine ⟨?_, ?_, ?_⟩
  · dsimp [rc, rl, den, uLead, uOffset, fm, fp, g]
    linear_combination (2*d*(d^3-54*J)*fm*g/3)*hE - (81*d^4*fm*fp/2)*hJ
  · dsimp [rl, den, vLead, vOffset, uLead, uOffset, wLead, wOffset, mLead, mOffset, fm, fp, g]
    linear_combination (-18*d^4*g^2)*hE - (243*d^4*fm^2/2)*hJ
  · dsimp [rn, rl, den, wLead, wOffset, fm, fp, g]
    linear_combination (2*d*(d^3-54*J)*(d^3+18*d^2*P+27*J)*g/3)*hE +
      (81*d^4*(d^3+27*J)*fm/2)*hJ

/- The linear change in the first coordinate relates the printed formulas to the
cubic interpolation remainder. -/
private lemma chart_map_identities {d e : Ω} (he : e^2 = d^3+height) (hd : d+3*p ≠ 0) :
    let a := chartA d
    let b := chartB d e
    let N := den p disc d
    let L := remLinear a b
    remConst a b * N + (uLead p disc d*e+uOffset p q disc d)*L = 0 ∧
      -(3*a-2*p)^3 * N = (vLead p disc d*e+vOffset p q disc d)*L ∧
      chartNorm a b * N + (wLead p disc d*e+wOffset q disc d)*L = 0 := by
  let a := chartA d
  let b := chartB d e
  let T := 3*(d+3*p)
  let Z := e-27*q/2
  have hT : T ≠ 0 := mul_ne_zero (by norm_num) hd
  have hZ : b*T = Z := div_mul_cancel₀ _ hT
  have hc : remConst a b*T^3 = clearedConst p q a T Z := by
    rw [← hZ]
    unfold remConst clearedConst
    ring
  have hl : remLinear a b*T^3 = clearedLinear p q a T Z := by
    rw [← hZ]
    unfold remLinear clearedLinear
    ring
  have hn : chartNorm a b*T^3 = clearedNorm p q a T Z := by
    rw [← hZ]
    unfold chartNorm clearedNorm
    ring
  have hE : e^2 = d^3+27*disc/4 := by
    unfold height at he
    unfold disc
    linear_combination he
  let N := den p disc d
  let U := uLead p disc d*e+uOffset p q disc d
  let V := vLead p disc d*e+vOffset p q disc d
  let W := wLead p disc d*e+wOffset q disc d
  obtain ⟨hU, hV, hW⟩ := cleared_chart_products p q disc d e rfl hE
  change clearedConst p q a T Z*N+U*clearedLinear p q a T Z = 0 at hU
  change -(3*a-2*p)^3*N*T^3 = V*clearedLinear p q a T Z at hV
  change clearedNorm p q a T Z*N+W*clearedLinear p q a T Z = 0 at hW
  have h (g : Ω) (hg : g*T^3 = 0) : g = 0 :=
    (mul_eq_zero.mp hg).resolve_right (pow_ne_zero _ hT)
  change remConst a b*N+U*remLinear a b = 0 ∧
    -(3*a-2*p)^3*N = V*remLinear a b ∧ chartNorm a b*N+W*remLinear a b = 0
  refine ⟨h _ (by linear_combination hU+N*hc+U*hl), ?_,
    h _ (by linear_combination hW+N*hn+W*hl)⟩
  apply sub_eq_zero.mp
  exact h _ (by linear_combination hV-V*hl)

private lemma chart_forward {d e : Ω} (ht : Transcendental K d) (he : e^2 = d^3+height) :
    let a := chartA d
    let b := chartB d e
    cubic a b = 0 ∧ remLinear a b ≠ 0 ∧
      mapU d e = -(remConst a b) / remLinear a b ∧
      mapV d e = -(3*a-2*p)^3 / remLinear a b ∧
      mapW d e = -(chartNorm a b) / remLinear a b := by
  dsimp
  have hD := nonconstant_add ht
  have hn : den p disc d ≠ 0 := by simpa using eval_denom_ne ht
  obtain ⟨hu, hv, hw⟩ := chart_map_identities he hD
  have ha : 3*chartA d-2*p = -d/3 := by unfold chartA; ring
  have hL : remLinear (chartA d) (chartB d e) ≠ 0 := by
    intro hz
    rw [hz, mul_zero] at hv
    exact (mul_ne_zero (neg_ne_zero.mpr (pow_ne_zero _ (by
      rw [ha]; exact div_ne_zero (neg_ne_zero.mpr (nonconstant_ne_zero ht)) (by norm_num)))) hn) hv
  refine ⟨chartA_B_curve he hD, hL, ?_, ?_, ?_⟩
  · simp only [mapU, eval_denom, eval_uLinear, eval_uConst]
    apply (div_eq_div_iff hn hL).mpr
    linear_combination hu
  · simp only [mapV, eval_denom, eval_vLinear, eval_vConst]
    exact (div_eq_div_iff hn hL).mpr hv.symm
  · unfold mapW
    apply (div_eq_div_iff hn hL).mpr
    linear_combination hw

private abbrev Alg := algebraicClosure K Ω
private lemma alg_p : p ∈ Alg := Alg.algebraMap_mem p₀
private lemma alg_q : q ∈ Alg := Alg.algebraMap_mem q₀
private lemma alg_disc : disc ∈ Alg := by rw [← map_j₀]; exact Alg.algebraMap_mem j₀
private lemma alg_height : height ∈ Alg := by rw [← map_h₀]; exact Alg.algebraMap_mem h₀

private lemma remainder_mem (F : IntermediateField K Ω) {a b : Ω} (ha : a ∈ F) (hb : b ∈ F) :
    remConst a b ∈ F ∧ remLinear a b ∈ F := by
  let a' : F := ⟨a, ha⟩
  let b' : F := ⟨b, hb⟩
  let p' : F := algebraMap K F p₀
  let q' : F := algebraMap K F q₀
  have hp : F.val p' = p := F.val.commutes p₀
  have hq : F.val q' = q := F.val.commutes q₀
  let r₀ : F := a'^3 - 6*a'*b'*q' - b'^3*q' + 3*b'*p'*q' + q'^2
  let r₁ : F := 3*a'^2*b' - 6*a'*b'*p' - 3*a'*q' - b'^3*p' - 3*b'^2*q' + 3*b'*p'^2 + 2*p'*q'
  have h₀ : F.val r₀ ∈ F := r₀.property
  have h₁ : F.val r₁ ∈ F := r₁.property
  have ha' : F.val a' = a := rfl
  have hb' : F.val b' = b := rfl
  refine ⟨?_, ?_⟩
  · simpa only [r₀, remConst, map_add, map_sub, map_pow, map_mul, map_ofNat, hp, hq, ha', hb'] using h₀
  · simpa only [r₁, remLinear, map_add, map_sub, map_pow, map_mul, map_ofNat, hp, hq, ha', hb'] using h₁

private lemma chartA_trans_of_radical {a b : Ω} (hc : cubic a b = 0)
    (ht : t = -(remConst a b) / remLinear a b) : Transcendental K a := by
  intro ha
  let a' : Alg := ⟨a, mem_algebraicClosure_iff.mpr ha⟩
  let p' : Alg := ⟨p, alg_p⟩
  let q' : Alg := ⟨q, alg_q⟩
  let F : Alg[X] := C (3*(a'-p'))*X^2 - C (3*q')*X + C (3*a'^2-3*p'*a'+p'^2)
  have hF : F ≠ 0 := by
    intro hz
    have h := congrArg (fun G : Alg[X] => G.coeff 1) hz
    have h' : (3 : Alg)*q' = 0 := by
      simpa only [F, coeff_add, coeff_sub, coeff_C_mul, coeff_X_pow, coeff_X, coeff_C,
        if_pos rfl, if_neg (by decide : (1 : ℕ) ≠ 2), if_neg (by decide : (1 : ℕ) ≠ 0),
        mul_zero, mul_one, zero_sub, add_zero, coeff_zero, neg_eq_zero, if_true] using h
    exact q_ne (congrArg Subtype.val ((mul_eq_zero.mp h').resolve_left (by norm_num)))
  have hb : IsAlgebraic Alg b := by
    refine ⟨F, hF, ?_⟩
    simp only [F, map_add, map_sub, map_mul, map_pow, map_ofNat, aeval_C, aeval_X,
      show algebraMap Alg Ω a' = a from rfl, show algebraMap Alg Ω p' = p from rfl,
      show algebraMap Alg Ω q' = q from rfl]
    unfold cubic at hc
    linear_combination hc
  have hb' : b ∈ Alg := mem_algebraicClosure_iff.mpr (hb.restrictScalars K)
  obtain ⟨h₀, h₁⟩ := remainder_mem Alg a'.property hb'
  exact t_trans (mem_algebraicClosure_iff.mp (ht ▸ div_mem (neg_mem h₀) h₁))

private lemma chartD_trans_of_radical {a b : Ω} (hc : cubic a b = 0)
    (ht : t = -(remConst a b) / remLinear a b) : Transcendental K (chartD a) := by
  intro hd
  have ha := chartA_trans_of_radical hc ht
  have hm : chartD a ∈ Alg := mem_algebraicClosure_iff.mpr hd
  have h : chartA (chartD a) ∈ Alg :=
    div_mem (sub_mem (mul_mem (by norm_num : (6 : Ω) ∈ Alg) alg_p) hm) (by norm_num)
  rw [chartA_chartD] at h
  exact ha (mem_algebraicClosure_iff.mp h)

private lemma model_coordinates {a b : Ω} (ha : Transcendental K a) (hc : cubic a b = 0) :
    modelD a b+3*p ≠ 0 ∧ modelE a b^2 = modelD a b^3+height ∧
      recoverA (modelD a b) (modelE a b) = a ∧
      recoverB (modelD a b) (modelE a b) = b := by
  have hS : a+b^2 ≠ 0 := by
    intro hz
    have hbc : b = p^2/(3*q) := by
      apply (eq_div_iff (mul_ne_zero (by norm_num) q_ne)).mpr
      unfold cubic at hc
      linear_combination 3*(a-p)*hz - hc
    have hb : b ∈ Alg := by
      rw [hbc]
      exact div_mem (pow_mem alg_p _) (mul_mem (by norm_num) alg_q)
    exact ha (mem_algebraicClosure_iff.mp (show a ∈ Alg by
      rw [show a = -(b^2) by linear_combination hz]
      exact neg_mem (pow_mem hb _)))
  have hD : modelD a b+3*p ≠ 0 := by
    rw [show modelD a b+3*p = 9*(a+b^2) by unfold modelD; ring]
    exact mul_ne_zero (by norm_num) hS
  have hE : modelE a b^2 = modelD a b^3+height := by
    unfold modelE modelD height
    unfold cubic at hc
    linear_combination -243*(a+b^2)*hc
  have hb : recoverB (modelD a b) (modelE a b) = b := by
    unfold recoverB
    apply (div_eq_iff (mul_ne_zero (by norm_num) hD)).mpr
    unfold modelD modelE
    ring
  refine ⟨hD, hE, ?_, hb⟩
  unfold recoverA
  rw [hb]
  unfold modelD
  ring

private def curveDen : CurveRing := ⟨den (C p₀) (C j₀) X, 0⟩
private def curveNumU : CurveRing :=
  ⟨uOffset (C p₀) (C q₀) (C j₀) X, uLead (C p₀) (C j₀) X⟩
private def curveNumV : CurveRing :=
  ⟨vOffset (C p₀) (C q₀) (C j₀) X, vLead (C p₀) (C j₀) X⟩
private def curveNumW : CurveRing :=
  ⟨wOffset (C q₀) (C j₀) X, wLead (C p₀) (C j₀) X⟩

@[simp] private lemma curveEval_den {d e : Ω} (he : e^2 = d^3+height) :
    curveEval d e he curveDen = den p disc d := by
  change aeval d (den (C p₀) (C j₀) X) + aeval d 0 * e = _
  simp only [den, map_add, map_mul, map_pow, map_ofNat, aeval_C, aeval_X, map_zero,
    map_p₀, map_j₀, zero_mul, add_zero]

@[simp] private lemma curveEval_numU {d e : Ω} (he : e^2 = d^3+height) :
    curveEval d e he curveNumU = uLead p disc d * e + uOffset p q disc d := by
  change aeval d (uOffset (C p₀) (C q₀) (C j₀) X) + aeval d (uLead (C p₀) (C j₀) X) * e = _
  rw [add_comm]
  simp only [uLead, uOffset, map_add, map_sub, map_mul, map_neg, map_pow, map_ofNat, aeval_C,
    aeval_X, map_p₀, map_q₀, map_j₀]

@[simp] private lemma curveEval_numV {d e : Ω} (he : e^2 = d^3+height) :
    curveEval d e he curveNumV = vLead p disc d * e + vOffset p q disc d := by
  change aeval d (vOffset (C p₀) (C q₀) (C j₀) X) + aeval d (vLead (C p₀) (C j₀) X) * e = _
  rw [add_comm]
  simp only [vLead, vOffset, uLead, uOffset, wLead, wOffset, mLead, mOffset,
    map_add, map_sub, map_mul, map_neg, map_pow, map_ofNat, aeval_C, aeval_X,
    map_p₀, map_q₀, map_j₀]

@[simp] private lemma curveEval_numW {d e : Ω} (he : e^2 = d^3+height) :
    curveEval d e he curveNumW = wLead p disc d * e + wOffset q disc d := by
  change aeval d (wOffset (C q₀) (C j₀) X) + aeval d (wLead (C p₀) (C j₀) X) * e = _
  rw [add_comm]
  simp only [wLead, wOffset, map_add, map_sub, map_mul, map_pow, map_ofNat, aeval_C,
    aeval_X, map_p₀, map_q₀, map_j₀]

private def curveFunction (F : CurveRing) : FractionRing CurveRing :=
  algebraMap CurveRing _ F / algebraMap CurveRing _ curveDen

private lemma curveFracEval_function {d e : Ω} (hd : Transcendental K d) (he : e^2 = d^3+height)
    (F : CurveRing) : curveFracEval d e hd he (curveFunction F) =
      curveEval d e he F / den p disc d := by
  simp only [curveFunction, map_div₀]
  change IsFractionRing.lift (curveEval_injective hd he) (algebraMap CurveRing _ F) /
    IsFractionRing.lift (curveEval_injective hd he) (algebraMap CurveRing _ curveDen) = _
  simp only [IsFractionRing.lift_algebraMap, curveEval_den]

private lemma generic_plane {d e d' e' : Ω} (hd : Transcendental K d)
    (he : e^2 = d^3+height) (hd' : Transcendental K d') (he' : e'^2 = d'^3+height) :
    samePlaneRelations (mapU d e) (mapV d e) (mapU d' e') (mapV d' e') := by
  intro F
  let pts : Fin 2 → FractionRing CurveRing := ![curveFunction curveNumU, curveFunction curveNumV]
  have h (d e : Ω) (hd : Transcendental K d) (he : e^2 = d^3+height) :
      ![mapU d e, mapV d e] = curveFracEval d e hd he ∘ pts := by
    funext i
    fin_cases i <;>
      simp [pts, Function.comp_apply, curveFracEval_function, mapU, mapV]
  rw [h d e hd he, h d' e' hd' he']
  change MvPolynomial.aeval (fun i => curveFracEval d e hd he (pts i)) F = 0 ↔
    MvPolynomial.aeval (fun i => curveFracEval d' e' hd' he' (pts i)) F = 0
  have hEval (φ : FractionRing CurveRing →ₐ[K] Ω) :
      φ (MvPolynomial.aeval pts F) = MvPolynomial.aeval (fun i => φ (pts i)) F :=
    congrArg (fun (f : MvPolynomial (Fin 2) K →ₐ[K] Ω) => f F) (MvPolynomial.comp_aeval pts φ)
  rw [← hEval, ← hEval]
  simp only [map_eq_zero]

private lemma recovery_denominators {d e : Ω} (hd : Transcendental K d) (he : e^2 = d^3+height) :
    let u := mapU d e
    let v := mapV d e
    let w := mapW d e
    let k := v/3-u
    v ≠ 0 ∧ k ≠ 0 ∧ (v-k)^2-(v-k)*w+w^2 ≠ 0 ∧ 3*(k+w)-2*v ≠ 0 := by
  dsimp
  let U := curveNumU
  let V := curveNumV
  let W := curveNumW
  let F : CurveRing := 2*V+3*U
  let G : CurveRing := 3*W
  obtain ⟨e₀, h₀⟩ := IsAlgClosed.exists_pow_nat_eq height (n := 2) (by decide)
  have he₀ : e₀^2 = (0 : Ω)^3+height := by simpa using h₀
  have hne : e₀ ≠ 0 := by intro hz; exact height_ne (by simpa [hz] using h₀.symm)
  let eval₀ := curveEval 0 e₀ he₀
  have h₁ : eval₀ U = -2916*disc^2*e₀ := by
    dsimp [eval₀, U]
    rw [curveEval_numU]
    simp [uLead, uOffset]
  have h₂ : eval₀ V = 0 := by
    dsimp [eval₀, V]
    rw [curveEval_numV]
    simp [vLead, vOffset, uLead, uOffset, wLead, wOffset, mLead, mOffset]
  have h₃ : eval₀ W = -2916*disc^2*e₀ := by
    dsimp [eval₀, W]
    rw [curveEval_numW]
    simp [wLead, wOffset]
  have h₄ : -2916*disc^2*e₀ ≠ 0 :=
    mul_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero _ disc_ne)) hne
  have hk : V-3*U ≠ 0 := by
    intro hz
    have h := congrArg eval₀ hz
    simp only [map_sub, map_mul, map_ofNat, h₁, h₂, map_zero, zero_sub, neg_eq_zero] at h
    exact (mul_ne_zero (by norm_num : (3 : Ω) ≠ 0) h₄) h
  have hQ : F^2-F*G+G^2 ≠ 0 := by
    intro hz
    have h := congrArg eval₀ hz
    simp only [F, G, map_add, map_sub, map_pow, map_mul, map_ofNat, h₁, h₂, h₃,
      map_zero, mul_zero, zero_add] at h
    exact (pow_ne_zero 2 (mul_ne_zero (by norm_num : (3 : Ω) ≠ 0) h₄)) (by linear_combination h)
  have hA : 3*W-3*U-V ≠ 0 := by
    intro hz
    have h' : (3*W-3*U-V).im.coeff 6 = (-54 : K) := by
      simp only [QuadraticAlgebra.im_sub, QuadraticAlgebra.im_mul, QuadraticAlgebra.re_ofNat,
        QuadraticAlgebra.im_ofNat, zero_mul, mul_zero, add_zero]
      change ((3 : K[X])*wLead (C p₀) (C j₀) X -
        3*uLead (C p₀) (C j₀) X - vLead (C p₀) (C j₀) X).coeff 6 = _
      simp only [vLead, uLead, wLead, mLead, ← C_ofNat, ← map_mul, ← map_pow]
      compute_degree!
    rw [hz] at h'
    norm_num at h'
  let eval := curveEval d e he
  have inj := curveEval_injective hd he
  let N := den p disc d
  have hN : N ≠ 0 := by simpa [N] using eval_denom_ne hd
  have hU : eval U = mapU d e*N := by
    rw [show eval U = _ from curveEval_numU he, mapU, eval_denom, eval_uLinear, eval_uConst]
    exact (div_mul_cancel₀ _ hN).symm
  have hV : eval V = mapV d e*N := by
    rw [show eval V = _ from curveEval_numV he, mapV, eval_denom, eval_vLinear, eval_vConst]
    exact (div_mul_cancel₀ _ hN).symm
  have hW : eval W = mapW d e*N := by
    rw [show eval W = _ from curveEval_numW he, mapW]
    exact (div_mul_cancel₀ _ hN).symm
  obtain ⟨_, hL, _, hv, _⟩ := chart_forward hd he
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [hv, show 3*chartA d-2*p = -d/3 by unfold chartA; ring]
    exact div_ne_zero (neg_ne_zero.mpr (pow_ne_zero _
      (div_ne_zero (neg_ne_zero.mpr (nonconstant_ne_zero hd)) (by norm_num)))) hL
  · intro hz
    apply hk
    apply inj
    change eval (V-3*U) = eval 0
    simp only [map_sub, map_mul, map_ofNat, map_zero, hU, hV]
    linear_combination 3*N*hz
  · intro hz
    apply hQ
    apply inj
    change eval (F^2-F*G+G^2) = eval 0
    simp only [F, G, map_add, map_sub, map_pow, map_mul, map_ofNat, map_zero, hU, hV, hW]
    linear_combination (3*N)^2*hz
  · intro hz
    apply hA
    apply inj
    change eval (3*W-3*U-V) = eval 0
    simp only [map_sub, map_mul, map_ofNat, map_zero, hU, hV, hW]
    linear_combination N*hz

section Recovery

variable {R : Type*} [Field R]

private def planeW (P Q u v : R) :=
  let k := v/3-u
  let f := u^3+P*u+Q
  let l := (f+k^3-v*(3*u^2+P))/(3*k)
  (f+(v-k)*l)/((v-k)^2-l)

private def planeB (P Q u v : R) :=
  let w := planeW P Q u v
  let m := w+(v/3-u)
  (m^2+v*(u-w))/v

private def planeA (P Q u v : R) :=
  let w := planeW P Q u v
  let m := w+(v/3-u)
  let b := planeB P Q u v
  (v*b^2+(2*m-v)*P)/(3*m-2*v)

end Recovery

private lemma chart_norm_eq (x : Fin 3 → Ω) (hi : Function.Injective x)
    (hx : ∀ i, x i ^ 3+p*x i+q = 0) (a b : Ω) :
    (a+b*x 0+(x 0)^2)*(a+b*x 1+(x 1)^2)*(a+b*x 2+(x 2)^2) = chartNorm a b := by
  let s := x 0+x 1+x 2
  let r := x 0*x 1+x 0*x 2+x 1*x 2
  let w := x 0*x 1*x 2
  obtain ⟨hs, hr, hw⟩ := vieta x hi hx
  calc
    _ = a^3+a^2*b*s+a^2*s^2+a*b*s*r+a*r^2+b*r*w+s*w*(-2*a+b^2)+
        r*(-2*a^2+a*b^2)+w^2+w*(-3*a*b+b^3) := by dsimp [s, r, w]; ring
    _ = _ := by
      change s = 0 at hs
      change r = p at hr
      change w = -q at hw
      rw [hs, hr, hw]
      unfold chartNorm
      ring

private lemma triple_is_root {R : Type*} [CommRing R] (y : Fin 3 → R) (i : Fin 3) :
    (y i)^3-(y 0+y 1+y 2)*(y i)^2+(y 0*y 1+y 0*y 2+y 1*y 2)*y i-y 0*y 1*y 2 = 0 := by
  calc
    _ = (y i-y 0)*(y i-y 1)*(y i-y 2) := by ring
    _ = 0 := by fin_cases i <;> simp

private lemma recovery_linear_identity {R : Type*} [CommRing R] {x y u s r w : R}
    (hy : y^3 = u-x) (h : y^3-s*y^2+r*y-w = 0) :
    ((s*r)^2+s^3*(u-w)-s^3*x)*y = (s^3*(u-x)-(s*r)*(u-w-x))*s := by
  linear_combination s^2*(r+s*y)*h + (s^4-s^2*(r+s*y))*hy

/- The symmetric cube-root identities used here are those of Michael Zieve,
https://mathoverflow.net/a/243730. Eliminating the second elementary symmetric
function first yields a quadratic for the product of the three cube roots. -/
set_option maxHeartbeats 500000 in
private lemma recover_of_chart {u v a b c : Ω} (x y : Fin 3 → Ω)
    (hi : Function.Injective x) (hx : ∀ i, x i^3+p*x i+q = 0)
    (hy : ∀ i, y i^3 = u-x i) (hyChart : ∀ i, y i = c*(a+b*x i+(x i)^2))
    (hc0 : c ≠ 0) (hv' : (y 0+y 1+y 2)^3 = v) (hv0 : v ≠ 0)
    (hk : v/3-u ≠ 0)
    (hQ : (v-(v/3-u))^2-(v-(v/3-u))*(y 0*y 1*y 2)+(y 0*y 1*y 2)^2 ≠ 0)
    (hA : 3*(v/3-u+y 0*y 1*y 2)-2*v ≠ 0) :
    planeA p q u v = a ∧ planeB p q u v = b := by
  let s := y 0+y 1+y 2
  let r := y 0*y 1+y 0*y 2+y 1*y 2
  let w := y 0*y 1*y 2
  obtain ⟨x01, x12, x02⟩ := three_ne x hi
  obtain ⟨hsx, hrx, hwx⟩ := vieta x hi hx
  change s^3 = v at hv'
  have hsum : s = c*(3*a-2*p) := by
    dsimp [s]
    rw [hyChart 0, hyChart 1, hyChart 2]
    linear_combination c*(b+x 0+x 1+x 2)*hsx - 2*c*hrx
  have h₁ : y 0^3+y 1^3+y 2^3 = 3*u := by
    rw [hy 0, hy 1, hy 2]
    linear_combination -hsx
  have h₂ : (y 0*y 1)^3+(y 0*y 2)^3+(y 1*y 2)^3 = 3*u^2+p := by
    rw [mul_pow, mul_pow, mul_pow, hy 0, hy 1, hy 2]
    linear_combination hrx - 2*u*hsx
  let f := u^3+p*u+q
  have hf : w^3 = f := by
    simp only [w, f, mul_pow, hy]
    linear_combination -u^2*hsx + u*hrx - hwx
  have hS : v = 3*u+3*s*r-3*w := by
    rw [← hv']
    dsimp [s, r, w]
    linear_combination h₁
  have hR : r^3 = 3*u^2+p+3*(s*r)*w-3*w^2 := by
    dsimp [s, r, w]
    linear_combination h₂
  let k := v/3-u
  let m := w+k
  let l := (f+k^3-v*(3*u^2+p))/(3*k)
  have hm : m = s*r := by
    dsimp [m, k]
    linear_combination hS/3
  have hR' : r^3 = 3*u^2+p+3*k*w := by
    rw [← hm, show m = w+k by rfl] at hR
    linear_combination hR
  change k ≠ 0 at hk
  change (v-k)^2-(v-k)*w+w^2 ≠ 0 at hQ
  change 3*(k+w)-2*v ≠ 0 at hA
  have hA' : 3*m-2*v ≠ 0 := by simpa only [m, add_comm w k] using hA
  have hmul : m^3 = v*(3*u^2+p+3*k*w) := by rw [hm, mul_pow, hv', hR']
  have hk3 : 3*k ≠ 0 := mul_ne_zero (by norm_num) hk
  have hl : l*(3*k) = f+k^3-v*(3*u^2+p) := div_mul_cancel₀ _ hk3
  have hquad : w^2 = (v-k)*w-l := by
    apply mul_left_cancel₀ hk3
    dsimp [m] at hmul
    linear_combination hmul - hf + hl
  have hden : (v-k)^2-l ≠ 0 := by
    rwa [show l = (v-k)*w-w^2 by linear_combination hquad,
      show (v-k)^2-((v-k)*w-w^2) = (v-k)^2-(v-k)*w+w^2 by ring]
  have hwrec : planeW p q u v = w := by
    change (f+(v-k)*l)/((v-k)^2-l) = w
    apply (div_eq_iff hden).mpr
    linear_combination (w+v-k)*hquad - hf
  let L := m^2+v*(u-w)
  have hyPoly (i : Fin 3) :
      (L-v*x i)*y i = (v*(u-x i)-m*(u-w-x i))*s := by
    dsimp only [L]
    rw [hm, ← hv']
    exact recovery_linear_identity (hy i) (triple_is_root y i)
  have hcoef (i : Fin 3) :
      (L*a+v*q-(3*a-2*p)*(v*u-m*(u-w))) +
        (L*b-v*a+v*p-(3*a-2*p)*(m-v))*x i + (L-v*b)*(x i)^2 = 0 := by
    apply mul_left_cancel₀ hc0
    have hh := hyPoly i
    rw [hsum] at hh
    rw [hyChart i] at hh
    linear_combination hh + v*c*(hx i)
  obtain ⟨_, hx₁, hx₂⟩ := quad_zero x01 x12 x02 (hcoef 0) (hcoef 1) (hcoef 2)
  have hb : planeB p q u v = b := by
    unfold planeB
    rw [hwrec]
    exact (div_eq_iff hv0).mpr (by change L = b*v; linear_combination hx₂)
  refine ⟨?_, hb⟩
  unfold planeA
  rw [hwrec, hb]
  apply (div_eq_iff hA').mpr
  change v*b^2+(2*m-v)*p = a*(3*m-2*v)
  linear_combination hx₁ - b*hx₂

set_option maxHeartbeats 500000 in
private lemma recover_chart {d e : Ω} (hd : Transcendental K d) (he : e^2 = d^3+height) :
    planeA p q (mapU d e) (mapV d e) = chartA d ∧
      planeB p q (mapU d e) (mapV d e) = chartB d e := by
  let a := chartA d
  let b := chartB d e
  let u := mapU d e
  let v := mapV d e
  obtain ⟨hC, hL, hu, hv, hW⟩ := chart_forward hd he
  change cubic a b = 0 at hC
  change remLinear a b ≠ 0 at hL
  change u = -(remConst a b) / remLinear a b at hu
  change v = -(3*a-2*p)^3 / remLinear a b at hv
  change mapW d e = -(chartNorm a b) / remLinear a b at hW
  obtain ⟨x, hi, hx⟩ := distinct_roots
  obtain ⟨hsx, hrx, _⟩ := vieta x hi hx
  obtain ⟨c, hc⟩ := IsAlgClosed.exists_pow_nat_eq (-(1 : Ω) / remLinear a b) (n := 3) (by decide)
  have hcm : c^3*remLinear a b = -1 := (eq_div_iff hL).mp hc
  have hc0 : c ≠ 0 := by intro hz; simp [hz] at hcm
  let y (i : Fin 3) := c*(a+b*x i+(x i)^2)
  have hy (i : Fin 3) : y i^3 = u-x i := by
    dsimp [y]
    rw [mul_pow, cube_remainder (hx i), hC, zero_mul, add_zero]
    have huc := (eq_div_iff hL).mp hu
    apply mul_right_cancel₀ hL
    linear_combination (remConst a b+remLinear a b*x i)*hcm - huc
  let s := y 0+y 1+y 2
  let w := y 0*y 1*y 2
  have hsum : s = c*(3*a-2*p) := by
    dsimp [s, y]
    linear_combination c*(b+x 0+x 1+x 2)*hsx - 2*c*hrx
  have hv' : s^3 = v := by
    rw [hsum, mul_pow, hc, hv]
    ring
  have hw : w = mapW d e := by
    calc
      w = c^3*chartNorm a b := by
        rw [← chart_norm_eq x hi hx]
        dsimp [w, y]
        ring
      _ = mapW d e := by rw [hc, hW]; ring
  obtain ⟨hv0, hk, hQ, hA⟩ := recovery_denominators hd he
  rw [← hw] at hQ hA
  exact recover_of_chart x y hi hx hy (fun _ => rfl) hc0 hv' hv0 hk hQ hA

private lemma map_injective_generic {d e d' e' : Ω} (hd : Transcendental K d)
    (he : e^2 = d^3+height) (hd' : Transcendental K d') (he' : e'^2 = d'^3+height)
    (hu : mapU d e = mapU d' e') (hv : mapV d e = mapV d' e') :
    d = d' ∧ e = e' := by
  obtain ⟨hA, hB⟩ := recover_chart hd he
  obtain ⟨hA', hB'⟩ := recover_chart hd' he'
  rw [hu, hv] at hA hB
  have ha := hA.symm.trans hA'
  have hb := hB.symm.trans hB'
  constructor
  · simpa only [chartD_chartA] using congrArg chartD ha
  · simpa only [chartE_chartB (nonconstant_add hd), chartE_chartB (nonconstant_add hd')] using
      congrArg₂ chartE ha hb

private lemma generated_members (u v : Ω) : u ∈ generated u v ∧ v ∈ generated u v := by
  exact Set.pair_subset_iff.mp (IntermediateField.subset_adjoin K {u,v})

private lemma generated_le {F : IntermediateField K Ω} {u v : Ω}
    (hu : u ∈ F) (hv : v ∈ F) : generated u v ≤ F :=
  IntermediateField.adjoin_le_iff.mpr (Set.pair_subset_iff.mpr ⟨hu, hv⟩)

private lemma aeval_mem_field (F : IntermediateField K Ω) {x : Ω} (hx : x ∈ F) (P : K[X]) :
    aeval x P ∈ F := by
  let x' : F := ⟨x, hx⟩
  rw [show x = F.val x' from rfl, aeval_algHom_apply]
  exact (aeval x' P).property

private lemma map_pair_mem (F : IntermediateField K Ω) {d e : Ω}
    (hd : d ∈ F) (he : e ∈ F) (h : e^2 = d^3+height) :
    mapU d e ∈ F ∧ mapV d e ∈ F := by
  have hm (z : CurveRing) : curveEval d e h z ∈ F :=
    add_mem (aeval_mem_field F hd z.re) (mul_mem (aeval_mem_field F hd z.im) he)
  constructor
  · simpa only [curveEval_numU, curveEval_den, mapU, eval_denom, eval_uLinear, eval_uConst]
      using div_mem (hm curveNumU) (hm curveDen)
  · simpa only [curveEval_numV, curveEval_den, mapV, eval_denom, eval_vLinear, eval_vConst]
      using div_mem (hm curveNumV) (hm curveDen)

private lemma plane_chart_mem (F : IntermediateField K Ω) {u v : Ω}
    (hu : u ∈ F) (hv : v ∈ F) : planeA p q u v ∈ F ∧ planeB p q u v ∈ F := by
  let U : F := ⟨u, hu⟩
  let V : F := ⟨v, hv⟩
  let P : F := algebraMap K F p₀
  let Q : F := algebraMap K F q₀
  have hp : F.val P = p := F.val.commutes p₀
  have hq : F.val Q = q := F.val.commutes q₀
  have hU : F.val U = u := rfl
  have hV : F.val V = v := rfl
  have hA : F.val (planeA P Q U V) ∈ F := (planeA P Q U V).property
  have hB : F.val (planeB P Q U V) ∈ F := (planeB P Q U V).property
  constructor
  · simpa only [planeA, planeB, planeW, map_add, map_sub, map_mul, map_pow, map_div₀, map_ofNat,
      hp, hq, hU, hV] using hA
  · simpa only [planeB, planeW, map_add, map_sub, map_mul, map_pow, map_div₀, map_ofNat,
      hp, hq, hU, hV] using hB

private lemma chartD_E_mem (F : IntermediateField K Ω) {a b : Ω} (ha : a ∈ F) (hb : b ∈ F) :
    chartD a ∈ F ∧ chartE a b ∈ F := by
  have hp : p ∈ F := F.algebraMap_mem p₀
  have hq : q ∈ F := F.algebraMap_mem q₀
  have hd : chartD a ∈ F :=
    sub_mem (mul_mem (by norm_num) hp) (mul_mem (by norm_num) ha)
  exact ⟨hd, add_mem (mul_mem (mul_mem (by norm_num) (add_mem hd (mul_mem (by norm_num) hp))) hb)
    (div_mem (mul_mem (by norm_num) hq) (by norm_num))⟩

private lemma generated_map {d e : Ω} (hd : Transcendental K d) (he : e^2 = d^3+height) :
    generated (mapU d e) (mapV d e) = generated d e := by
  apply le_antisymm
  · obtain ⟨hd', he'⟩ := generated_members d e
    obtain ⟨hu, hv⟩ := map_pair_mem _ hd' he' he
    exact generated_le hu hv
  · obtain ⟨hu, hv⟩ := generated_members (mapU d e) (mapV d e)
    obtain ⟨ha, hb⟩ := plane_chart_mem _ hu hv
    obtain ⟨ha', hb'⟩ := recover_chart hd he
    rw [ha'] at ha
    rw [hb'] at hb
    obtain ⟨hD, hE⟩ := chartD_E_mem _ ha hb
    rw [chartD_chartA] at hD
    rw [chartE_chartB (nonconstant_add hd)] at hE
    exact generated_le hD hE

private lemma generated_model (a b : Ω) (ha : recoverA (modelD a b) (modelE a b) = a)
    (hb : recoverB (modelD a b) (modelE a b) = b) :
    generated (modelD a b) (modelE a b) = generated a b := by
  apply le_antisymm
  · let F := generated a b
    obtain ⟨ha', hb'⟩ := generated_members a b
    have hp : p ∈ F := F.algebraMap_mem p₀
    have hq : q ∈ F := F.algebraMap_mem q₀
    have hS : a+b^2 ∈ F := add_mem ha' (pow_mem hb' _)
    apply generated_le
    · exact sub_mem (mul_mem (by norm_num) hS) (mul_mem (by norm_num) hp)
    · exact add_mem (mul_mem (mul_mem (by norm_num) hS) hb')
        (div_mem (mul_mem (by norm_num) hq) (by norm_num))
  · let d := modelD a b
    let e := modelE a b
    let F := generated d e
    obtain ⟨hd, he⟩ := generated_members d e
    have hp : p ∈ F := F.algebraMap_mem p₀
    have hq : q ∈ F := F.algebraMap_mem q₀
    have hD : d+3*p ∈ F := add_mem hd (mul_mem (by norm_num) hp)
    have hB : recoverB d e ∈ F := div_mem
      (sub_mem (mul_mem (by norm_num) he) (mul_mem (by norm_num) hq))
      (mul_mem (by norm_num) hD)
    have hA : recoverA d e ∈ F := sub_mem (div_mem hD (by norm_num)) (pow_mem hB _)
    rw [ha] at hA
    rw [hb] at hB
    exact generated_le hA hB

private lemma generated_chart (a b : Ω) (hd : chartD a+3*p ≠ 0) :
    generated (chartD a) (chartE a b) = generated a b := by
  apply le_antisymm
  · obtain ⟨ha, hb⟩ := generated_members a b
    obtain ⟨hD, hE⟩ := chartD_E_mem _ ha hb
    exact generated_le hD hE
  · let F := generated (chartD a) (chartE a b)
    obtain ⟨hD, hE⟩ := generated_members (chartD a) (chartE a b)
    have hp : p ∈ F := F.algebraMap_mem p₀
    have hq : q ∈ F := F.algebraMap_mem q₀
    have ha : chartA (chartD a) ∈ F :=
      div_mem (sub_mem (mul_mem (by norm_num) hp) hD) (by norm_num)
    have hb : chartB (chartD a) (chartE a b) ∈ F := div_mem
      (sub_mem hE (div_mem (mul_mem (by norm_num) hq) (by norm_num)))
      (mul_mem (by norm_num) (add_mem hD (mul_mem (by norm_num) hp)))
    rw [chartA_chartD] at ha
    rw [chartB_chartE hd] at hb
    exact generated_le ha hb

private lemma radical_as_map {x y : Fin 3 → Ω} (h : radicalData x y) :
    ∃ a b c : Ω, c ≠ 0 ∧ (∀ i, y i = c*(a+b*x i+(x i)^2)) ∧
      cubic a b = 0 ∧ remLinear a b ≠ 0 ∧
      t = -(remConst a b) / remLinear a b ∧
      radicalV y = -(3*a-2*p)^3 / remLinear a b ∧
      Transcendental K (chartD a) ∧ (chartE a b)^2 = (chartD a)^3+height ∧
      mapU (chartD a) (chartE a b) = t ∧ mapV (chartD a) (chartE a b) = radicalV y := by
  obtain ⟨a, b, c, hc, hy, hC, hL, hu, hv⟩ := radical_chart x y h
  have hL0 : remLinear a b ≠ 0 := by intro hz; simp [hz] at hL
  have hd := chartD_trans_of_radical hC hu
  have he := chartD_E_curve hC
  obtain ⟨_, _, hu', hv', _⟩ := chart_forward hd he
  rw [chartA_chartD, chartB_chartE (nonconstant_add hd)] at hu' hv'
  exact ⟨a,b,c,hc,hy,hC,hL0,hu,hv,hd,he,hu'.trans hu.symm,hv'.trans hv.symm⟩

private def elimZ (u : Ω) : Poly := C u * denom-uConst
private def elimR (u : Ω) : Poly := elimZ u ^ 2-uLinear^2*(X^3+C height)
private def elimS (u v : Ω) : Poly := uLinear*(C v*denom-vConst)-vLinear*elimZ u

private lemma eliminants {d u v : Ω} (hn : denom.eval d ≠ 0) (hl : uLinear.eval d ≠ 0) :
    (elimR u).eval d = 0 ∧ (elimS u v).eval d = 0 ↔
      ∃ e : Ω, e^2 = d^3+height ∧ mapU d e = u ∧ mapV d e = v := by
  simp only [elimR, elimS, elimZ, eval_sub, eval_pow, eval_mul, eval_C, eval_add, eval_X]
  constructor
  · rintro ⟨hr, hs⟩
    let e := (u*denom.eval d-uConst.eval d) / uLinear.eval d
    have he : uLinear.eval d*e = u*denom.eval d-uConst.eval d := mul_div_cancel₀ _ hl
    refine ⟨e, ?_, ?_, ?_⟩
    · apply mul_left_cancel₀ (pow_ne_zero 2 hl)
      calc
        _ = (uLinear.eval d*e)^2 := by ring
        _ = _ := by rw [he]; linear_combination hr
    · apply (div_eq_iff hn).mpr
      linear_combination he
    · apply (div_eq_iff hn).mpr
      apply mul_left_cancel₀ hl
      linear_combination -hs + vLinear.eval d*he
  · rintro ⟨e, he, hu, hv⟩
    have hu' := (div_eq_iff hn).mp hu
    have hv' := (div_eq_iff hn).mp hv
    have H : u*denom.eval d-uConst.eval d = uLinear.eval d*e := by linear_combination -hu'
    rw [H]
    exact ⟨by rw [mul_pow, he]; ring, by linear_combination -uLinear.eval d*hv'⟩

private lemma elimR_ne (u : Ω) : elimR u ≠ 0 := by
  have hl : uLinear ≠ 0 := by intro hz; simpa [hz] using uLinear_degree
  exact sub_ne_zero.mpr (no_polynomial_square hl height)

private lemma elimR_degree (u : Ω) : (elimR u).natDegree ≤ 15 := by
  have hz : (elimZ u).natDegree ≤ 7 := by
    unfold elimZ
    have hc : uConst.natDegree ≤ 7 := uConst_degree_le.trans (by decide)
    exact natDegree_sub_le_of_le
      ((natDegree_C_mul_le _ _).trans_eq denom_degree) hc
  have h3 : (X^3+C height).natDegree ≤ 3 := by compute_degree!
  have hr₁ : (elimZ u ^ 2).natDegree ≤ 15 := (natDegree_pow_le_of_le 2 hz).trans (by decide)
  have hr₂ : (uLinear^2*(X^3+C height)).natDegree ≤ 15 :=
    natDegree_mul_le_of_le (natDegree_pow_le_of_le 2 uLinear_degree.le) h3
  exact natDegree_sub_le_of_le hr₁ hr₂

private lemma mapU_trans {d e : Ω} (hd : Transcendental K d) (he : e^2 = d^3+height) :
    Transcendental K (mapU d e) := by
  intro hu
  let u := mapU d e
  let U : Alg := ⟨u, mem_algebraicClosure_iff.mpr hu⟩
  let P : Alg := ⟨p, alg_p⟩
  let Q : Alg := ⟨q, alg_q⟩
  let J : Alg := ⟨disc, alg_disc⟩
  let H : Alg := ⟨height, alg_height⟩
  let A : Alg[X] := C U*den (C P) (C J) X-uOffset (C P) (C Q) (C J) X
  let B : Alg[X] := uLead (C P) (C J) X
  have hb : B ≠ 0 := by
    intro hz
    have hb := uLead_degree P J
    change B.natDegree = 6 at hb
    simp [hz] at hb
  apply (hd.extendScalars Alg)
  refine ⟨A^2-B^2*(X^3+C H), sub_ne_zero.mpr (no_polynomial_square hb H), ?_⟩
  have h₀ : aeval d (A^2-B^2*(X^3+C H)) = (elimR u).eval d := by
    simp only [A, B, map_add, map_sub, map_mul, map_neg, map_pow, map_ofNat,
      den, uOffset, uLead, aeval_C, aeval_X, elimR, elimZ, eval_sub, eval_pow, eval_mul, eval_C,
      eval_X, eval_add, eval_denom, eval_uConst, eval_uLinear,
      show algebraMap Alg Ω P = p from rfl, show algebraMap Alg Ω Q = q from rfl,
      show algebraMap Alg Ω J = disc from rfl, show algebraMap Alg Ω H = height from rfl,
      show algebraMap Alg Ω U = u from rfl]
  rw [h₀]
  exact ((eliminants (eval_denom_ne hd) (eval_uLinear_ne hd)).mpr
    ⟨e,he,rfl,rfl⟩).1

private lemma source_trans {d e : Ω} (he : e^2 = d^3+height)
    (hu : Transcendental K (mapU d e)) : Transcendental K d := by
  intro hd
  have hd' : d ∈ Alg := mem_algebraicClosure_iff.mpr hd
  have he' : e ∈ Alg := by
    apply mem_algebraicClosure_iff.mpr (IsAlgebraic.of_pow (n := 2) (by decide) ?_)
    apply mem_algebraicClosure_iff.mp
    rw [he]
    exact add_mem (pow_mem hd' _) alg_height
  exact hu (mem_algebraicClosure_iff.mp (map_pair_mem Alg hd' he' he).1)

section Saturation

open scoped Classical

private lemma gcd_ne {A B : Poly} (hA : A ≠ 0) : EuclideanDomain.gcd A B ≠ 0 := by
  intro hz
  have h := EuclideanDomain.gcd_dvd_left A B
  rw [hz, zero_dvd_iff] at h
  exact hA h

/- A power of the base-point polynomial removes the entire multiplicity of
each excluded root. Dividing by the derivative gcd leaves the other roots
with multiplicity one. -/
private lemma saturated_squarefree {r s A : Poly} {d : Ω} (hr : r ≠ 0)
    (hdeg : r.natDegree ≤ 15) (hd : A.eval d ≠ 0)
    (hrd : r.eval d = 0) (hsd : s.eval d = 0)
    (huniq : ∀ x : Ω, A.eval x ≠ 0 → r.eval x = 0 → s.eval x = 0 → x = d) :
    let h := EuclideanDomain.gcd r s
    let f := h / EuclideanDomain.gcd h (A^15)
    let g := f / EuclideanDomain.gcd f f.derivative
    g.natDegree = 1 ∧ g.eval d = 0 := by
  classical
  let h := EuclideanDomain.gcd r s
  let b := EuclideanDomain.gcd h (A^15)
  let f := h/b
  have hh : h ≠ 0 := gcd_ne hr
  have hb : b ≠ 0 := gcd_ne hh
  have hbh : b ∣ h := EuclideanDomain.gcd_dvd_left _ _
  have hbA : b ∣ A^15 := EuclideanDomain.gcd_dvd_right _ _
  have hmul : b*f = h := EuclideanDomain.mul_div_cancel' hb hbh
  have hbf : b*f ≠ 0 := by rwa [hmul]
  have hf : f ≠ 0 := (mul_ne_zero_iff.mp hbf).2
  have hhdeg : h.natDegree ≤ 15 :=
    (natDegree_le_of_dvd (EuclideanDomain.gcd_dvd_left _ _) hr).trans hdeg
  have hroot : h.eval d = 0 := dvd_iff_isRoot.mp
    (EuclideanDomain.dvd_gcd (dvd_iff_isRoot.mpr hrd) (dvd_iff_isRoot.mpr hsd))
  have hbroot : b.eval d ≠ 0 := by
    intro hz
    have h := eval_eq_zero_of_dvd_of_eval_eq_zero hbA hz
    rw [eval_pow] at h
    exact pow_ne_zero _ hd h
  have hfroot : f.eval d = 0 := by
    rw [← hmul, eval_mul] at hroot
    exact (mul_eq_zero.mp hroot).resolve_left hbroot
  have hall (x : Ω) (hx : f.eval x = 0) : x = d := by
    have ha : A.eval x ≠ 0 := by
      intro hz
      let n := h.rootMultiplicity x
      have hndvd : (X-C x)^n ∣ h := pow_rootMultiplicity_dvd h x
      have hn : n ≤ 15 := by
        have hle := (natDegree_le_of_dvd hndvd hh).trans hhdeg
        simpa [natDegree_pow] using hle
      have hb₁ : (X-C x)^n ∣ b := EuclideanDomain.dvd_gcd hndvd
        ((pow_dvd_pow _ hn).trans (pow_dvd_pow_of_dvd (dvd_iff_isRoot.mpr hz) _))
      have hb₂ := (le_rootMultiplicity_iff hb).mpr hb₁
      have hp := (rootMultiplicity_pos hf).mpr (show f.IsRoot x from hx)
      have he := rootMultiplicity_mul (x := x) hbf
      rw [hmul] at he
      change n = b.rootMultiplicity x + f.rootMultiplicity x at he
      omega
    have hxH : h.eval x = 0 := by rw [← hmul, eval_mul, hx, mul_zero]
    exact huniq x ha
      (eval_eq_zero_of_dvd_of_eval_eq_zero (EuclideanDomain.gcd_dvd_left _ _) hxH)
      (eval_eq_zero_of_dvd_of_eval_eq_zero (EuclideanDomain.gcd_dvd_right _ _) hxH)
  let c := EuclideanDomain.gcd f f.derivative
  let g := f/c
  have hc : c ≠ 0 := gcd_ne hf
  have hcf : c ∣ f := EuclideanDomain.gcd_dvd_left _ _
  have hcD : c ∣ f.derivative := EuclideanDomain.gcd_dvd_right _ _
  have hcg : c*g = f := EuclideanDomain.mul_div_cancel' hc hcf
  have hcg0 : c*g ≠ 0 := by rwa [hcg]
  have hg : g ≠ 0 := (mul_ne_zero_iff.mp hcg0).2
  have hm : 0 < f.rootMultiplicity d := (rootMultiplicity_pos hf).mpr hfroot
  have hD : f.derivative ≠ 0 := by
    intro hz
    have h := eq_C_of_derivative_eq_zero hz
    have h₀ : f.coeff 0 = 0 := by rwa [h, eval_C] at hfroot
    exact hf (by rw [h, h₀, C_0])
  have hDmult := derivative_rootMultiplicity_of_root (show f.IsRoot d from hfroot)
  have hcmult : c.rootMultiplicity d = f.rootMultiplicity d-1 := by
    apply le_antisymm
    · exact (rootMultiplicity_le_rootMultiplicity_of_dvd hD hcD d).trans_eq hDmult
    · apply (le_rootMultiplicity_iff hc).mpr
      apply EuclideanDomain.dvd_gcd
      · exact (pow_dvd_pow _ (Nat.sub_le _ _)).trans (pow_rootMultiplicity_dvd f d)
      · rw [← hDmult]
        exact pow_rootMultiplicity_dvd f.derivative d
  have hgmult : g.rootMultiplicity d = 1 := by
    have h := rootMultiplicity_mul (x := d) hcg0
    rw [hcg, hcmult] at h
    omega
  have hgroot : g.eval d = 0 := (rootMultiplicity_pos hg).mp (by rw [hgmult]; decide)
  have hgroots : g.roots = {d} := by
    apply Multiset.ext.mpr
    intro x
    by_cases h : x = d
    · subst x
      simp [count_roots, hgmult]
    · have hnot : x ∉ g.roots := by
        intro hx
        have h' := (mem_roots hg).mp hx
        apply h
        exact hall x (by rw [← hcg, eval_mul, show g.eval x = 0 from h', mul_zero])
      simp [Multiset.count_eq_zero_of_notMem hnot, h]
  exact ⟨by rw [(IsAlgClosed.splits g).natDegree_eq_card_roots, hgroots]; rfl, hgroot⟩

private lemma map_inverse {d e : Ω} (hd : Transcendental K d) (he : e^2 = d^3+height) :
    let u := mapU d e
    let v := mapV d e
    (inversePolynomial u v).natDegree = 1 ∧ inverseD u v = d ∧ inverseE u v = e := by
  dsimp only
  let u := mapU d e
  let v := mapV d e
  have hn := eval_denom_ne hd
  have hl := eval_uLinear_ne hd
  have huv := (eliminants hn hl).mpr ⟨e, he, rfl, rfl⟩
  have huniq (x : Ω) (hA : (uLinear*denom).eval x ≠ 0)
      (hr : (elimR u).eval x = 0) (hs : (elimS u v).eval x = 0) : x = d := by
    rw [eval_mul, mul_ne_zero_iff] at hA
    obtain ⟨y, hy, hu, hv⟩ := (eliminants hA.2 hA.1).mp ⟨hr, hs⟩
    have hx : Transcendental K x := source_trans hy (hu ▸ mapU_trans hd he)
    exact (map_injective_generic hx hy hd he hu hv).1
  have H := saturated_squarefree (elimR_ne u) (elimR_degree u)
    (A := uLinear*denom) (d := d) (by rw [eval_mul]; exact mul_ne_zero hl hn) huv.1 huv.2 huniq
  let F := inversePolynomial u v
  change F.natDegree = 1 ∧ F.eval d = 0 at H
  have hF : F ≠ 0 := by intro hz; simpa [hz] using H.1
  have hf : F.coeff 1 ≠ 0 := by
    rw [← H.1, ← leadingCoeff]
    exact leadingCoeff_ne_zero.mpr hF
  have inv : inverseD u v = d := by
    unfold inverseD
    apply (div_eq_iff hf).mpr
    have h := congrArg (eval d) (eq_X_add_C_of_natDegree_le_one H.1.le)
    rw [H.2, eval_add, eval_mul, eval_C, eval_C, eval_X] at h
    linear_combination h
  refine ⟨H.1, inv, ?_⟩
  unfold inverseE
  rw [inv]
  apply (div_eq_iff hl).mpr
  have hu := (div_eq_iff hn).mp (show mapU d e = u from rfl)
  linear_combination -hu

end Saturation

theorem OMA.solution : type_of% @OMA.S_mo_333152.main := by
  refine ⟨⟨radical_exists, IsAlgClosed.exists_pow_nat_eq (t^3+height) (by decide)⟩, ?_, ?_⟩
  · intro x y e h he
    obtain ⟨a, b, _, _, _, _, _, _, _, hd, he', hu, hv⟩ := radical_as_map h
    have hr := generic_plane t_trans he hd he'
    rw [hu, hv] at hr
    exact ⟨eval_denom_ne t_trans, eval_uLinear_ne t_trans, hr,
      (map_inverse t_trans he).1, (map_inverse t_trans he).2.1, (map_inverse t_trans he).2.2,
      generated_map t_trans he⟩
  · intro x y h
    obtain ⟨a, b, c, hc, hy, hC, hL, hu, hv, hd, he, hu', hv'⟩ := radical_as_map h
    obtain ⟨hD, hE, hA, hB⟩ := model_coordinates (chartA_trans_of_radical hC hu) hC
    refine ⟨a, b, c, hc, hy, hC, hL, hu, hv, hD, hE, hA, hB, ?_⟩
    rw [← hu', ← hv', generated_map hd he, generated_chart a b (nonconstant_add hd),
      generated_model a b hA hB]
