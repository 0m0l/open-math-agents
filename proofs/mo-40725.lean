import OMAStatements.S_mo_40725

namespace OMA.P_mo_40725

open OMA.S_mo_40725 MvPolynomial Matrix

section Helpers

/-- Embeds a finite coordinate tuple `Fin m → Fin B` as a finitely supported exponent vector. -/
private noncomputable def toFinsupp {m B : ℕ} (β : Fin m → Fin B) : Fin m →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm fun k => (β k).val

private lemma toFinsupp_injective {m B : ℕ} : Function.Injective (toFinsupp (m := m) (B := B)) := by
  intro a b hab
  ext k
  have h := congrArg (fun f : Fin m →₀ ℕ => f k) hab
  simpa [toFinsupp] using h

private lemma sum_toFinsupp {m B : ℕ} (β : Fin m → Fin B) :
    (toFinsupp β).sum (fun _ e => e) = ∑ k, (β k).val := by
  classical
  rw [Finsupp.sum_fintype _ _ (fun _ => rfl)]
  simp [toFinsupp]

private lemma toFinsupp_surj_of_lt {m B : ℕ} (α : Fin m →₀ ℕ) (hα : ∀ k, α k < B) :
    ∃ β : Fin m → Fin B, toFinsupp β = α := by
  refine ⟨fun k => ⟨α k, hα k⟩, ?_⟩
  ext k
  simp [toFinsupp]

private noncomputable def shiftPoly {F : Type*} [CommRing F] {m : ℕ}
    (w : Fin m → F) (h : MvPolynomial (Fin m) F) : MvPolynomial (Fin m) F :=
  MvPolynomial.bind₁ (fun k => MvPolynomial.X k + MvPolynomial.C (w k)) h

private lemma map_shiftPoly {R F : Type*} [CommRing R] [CommRing F] {m : ℕ}
    (φ : R →+* F) (w : Fin m → R) (h : MvPolynomial (Fin m) R) :
    MvPolynomial.map φ (shiftPoly w h) = shiftPoly (φ ∘ w) (MvPolynomial.map φ h) := by
  simp [shiftPoly, MvPolynomial.map_bind₁]

private lemma unshift_shiftPoly {F : Type*} [CommRing F] {m : ℕ}
    (w : Fin m → F) (h : MvPolynomial (Fin m) F) :
    MvPolynomial.bind₁ (fun k => X k - C (w k)) (shiftPoly w h) = h := by
  rw [shiftPoly, MvPolynomial.bind₁_bind₁]
  have hfun : (fun k => MvPolynomial.bind₁ (fun j => X j - C (w j)) (X k + C (w k))) =
      (X : Fin m → MvPolynomial (Fin m) F) := by
    ext1 k
    simp
  rw [hfun]
  exact AlgHom.congr_fun MvPolynomial.bind₁_X_left h

private lemma totalDegree_shiftPoly_le_of_isHomogeneous {F : Type*} [CommRing F] {m : ℕ}
    (w : Fin m → F) {d : ℕ} {h : MvPolynomial (Fin m) F} (hh : h.IsHomogeneous d) :
    (shiftPoly w h).totalDegree ≤ d := by
  classical
  have has : shiftPoly w h = ∑ α ∈ h.support, shiftPoly w (monomial α (h.coeff α)) := by
    conv_lhs => rw [h.as_sum]
    exact map_sum (MvPolynomial.bind₁ _) _ _
  rw [has]
  refine Finset.sum_induction _ (fun p : MvPolynomial (Fin m) F => p.totalDegree ≤ d)
    (fun _ _ hp hq => (MvPolynomial.totalDegree_add _ _).trans (max_le hp hq)) (by simp) fun α hα => ?_
  rw [shiftPoly, MvPolynomial.bind₁_monomial]
  have hdegα : α.sum (fun _ e => e) = d := by
    simpa [Finsupp.weight_apply] using hh (Finsupp.mem_support_iff.mp hα)
  calc (C (h.coeff α) * ∏ k ∈ α.support, (X k + C (w k)) ^ α k).totalDegree
      ≤ (C (h.coeff α)).totalDegree + (∏ k ∈ α.support, (X k + C (w k)) ^ α k).totalDegree :=
        MvPolynomial.totalDegree_mul _ _
    _ ≤ 0 + ∑ k ∈ α.support, ((X k + C (w k)) ^ α k).totalDegree := by
        rw [MvPolynomial.totalDegree_C]
        exact Nat.add_le_add_left (MvPolynomial.totalDegree_finsetProd _ _) 0
    _ ≤ ∑ k ∈ α.support, α k * (X k + C (w k)).totalDegree := by
        rw [Nat.zero_add]
        exact Finset.sum_le_sum fun k _ => MvPolynomial.totalDegree_pow _ _
    _ ≤ ∑ k ∈ α.support, α k * 1 := by
        refine Finset.sum_le_sum fun k _ => Nat.mul_le_mul_left _ ?_
        rcases subsingleton_or_nontrivial F with hsub | _
        · have h0 : (X k + C (w k) : MvPolynomial (Fin m) F) = 0 := Subsingleton.elim _ _
          simp [h0]
        · exact (MvPolynomial.totalDegree_add _ _).trans
            (max_le (MvPolynomial.totalDegree_X k).le
              ((MvPolynomial.totalDegree_C _).trans_le (Nat.zero_le 1)))
    _ = d := by
        simpa [Finsupp.sum] using hdegα

private lemma eq_zero_of_isHomogeneous_shiftPoly {F : Type*} [CommRing F] {m d : ℕ}
    (w : Fin m → F) {h : MvPolynomial (Fin m) F} (hh : h.IsHomogeneous d)
    (hvan : ∀ α : Fin m →₀ ℕ, ((α.sum fun _ e => e : ℕ) : ℤ) < (d : ℤ) + 1 →
      (shiftPoly w h).coeff α = 0) : h = 0 := by
  have hshift : shiftPoly w h = 0 := by
    ext α
    rw [MvPolynomial.coeff_zero]
    by_cases hmem : α ∈ (shiftPoly w h).support
    · have hle : α.sum (fun _ e => e) ≤ (shiftPoly w h).totalDegree :=
        Finset.le_sup (f := fun s : Fin m →₀ ℕ => s.sum fun _ e => e) hmem
      have hd := hle.trans (totalDegree_shiftPoly_le_of_isHomogeneous w hh)
      exact hvan α (by omega)
    · exact Finsupp.notMem_support_iff.mp hmem
  rw [← unshift_shiftPoly w h, hshift, map_zero]

private lemma pderiv_shiftPoly {F : Type*} [CommRing F] {m : ℕ}
    (k : Fin m) (w : Fin m → F) (h : MvPolynomial (Fin m) F) :
    MvPolynomial.pderiv k (shiftPoly w h) = shiftPoly w (MvPolynomial.pderiv k h) := by
  classical
  induction h using MvPolynomial.induction_on with
  | C a => simp [shiftPoly]
  | add p q hp hq =>
    simp only [shiftPoly, map_add] at hp hq ⊢
    rw [hp, hq]
  | mul_X p j ih =>
    simp only [shiftPoly, map_mul, MvPolynomial.bind₁_X_right] at ih ⊢
    rw [MvPolynomial.pderiv_mul, MvPolynomial.pderiv_mul, ih, map_add, map_add, map_mul]
    simp only [MvPolynomial.pderiv_X, MvPolynomial.pderiv_C, add_zero, Pi.single_apply,
      MvPolynomial.bind₁_X_right]
    by_cases hkj : k = j
    · subst hkj; simp
    · simp [Ne.symm hkj]

section FracDeriv

variable {σ : Type*}

private noncomputable def numR (x : FractionRing (MvPolynomial σ ℂ)) : MvPolynomial σ ℂ :=
  (IsFractionRing.div_surjective (MvPolynomial σ ℂ) x).choose

private noncomputable def denR (x : FractionRing (MvPolynomial σ ℂ)) : MvPolynomial σ ℂ :=
  (IsFractionRing.div_surjective (MvPolynomial σ ℂ) x).choose_spec.choose

private lemma denR_mem (x : FractionRing (MvPolynomial σ ℂ)) :
    denR x ∈ nonZeroDivisors (MvPolynomial σ ℂ) :=
  (IsFractionRing.div_surjective (MvPolynomial σ ℂ) x).choose_spec.choose_spec.1

private lemma denR_ne_zero (x : FractionRing (MvPolynomial σ ℂ)) : denR x ≠ 0 :=
  nonZeroDivisors.ne_zero (denR_mem x)

private lemma numR_div_denR (x : FractionRing (MvPolynomial σ ℂ)) :
    algebraMap (MvPolynomial σ ℂ) (FractionRing (MvPolynomial σ ℂ)) (numR x) /
      algebraMap (MvPolynomial σ ℂ) (FractionRing (MvPolynomial σ ℂ)) (denR x) = x :=
  (IsFractionRing.div_surjective (MvPolynomial σ ℂ) x).choose_spec.choose_spec.2

/-- Formal partial derivative on the rational function field `FractionRing (MvPolynomial σ ℂ)`. -/
private noncomputable def fracDeriv (i : σ) (x : FractionRing (MvPolynomial σ ℂ)) :
    FractionRing (MvPolynomial σ ℂ) :=
  let ι := algebraMap (MvPolynomial σ ℂ) (FractionRing (MvPolynomial σ ℂ))
  (ι (MvPolynomial.pderiv i (numR x)) * ι (denR x) -
      ι (numR x) * ι (MvPolynomial.pderiv i (denR x))) /
    (ι (denR x)) ^ 2

private lemma fracDeriv_div (i : σ) {a b : MvPolynomial σ ℂ} (hb : b ≠ 0) :
    let ι := algebraMap (MvPolynomial σ ℂ) (FractionRing (MvPolynomial σ ℂ))
    fracDeriv i (ι a / ι b) =
      (ι (MvPolynomial.pderiv i a) * ι b - ι a * ι (MvPolynomial.pderiv i b)) / (ι b) ^ 2 := by
  intro ι
  set x := ι a / ι b
  set u := numR x
  set v := denR x
  have hv0 : v ≠ 0 := denR_ne_zero x
  have hinj : Function.Injective ι := IsFractionRing.injective (MvPolynomial σ ℂ) _
  have hιb : ι b ≠ 0 := (hinj.ne_iff' (map_zero ι)).mpr hb
  have hιv : ι v ≠ 0 := (hinj.ne_iff' (map_zero ι)).mpr hv0
  have huv_div : ι u / ι v = ι a / ι b := numR_div_denR x
  have huv_ι : ι u * ι b = ι a * ι v := (div_eq_div_iff hιv hιb).mp huv_div
  have huv : u * b = a * v := hinj (by simpa only [map_mul] using huv_ι)
  have hder_poly := congrArg (MvPolynomial.pderiv i) huv
  rw [MvPolynomial.pderiv_mul, MvPolynomial.pderiv_mul] at hder_poly
  have hder_ι := congrArg ι hder_poly
  simp only [map_add, map_mul] at hder_ι
  change (ι (MvPolynomial.pderiv i u) * ι v - ι u * ι (MvPolynomial.pderiv i v)) / (ι v) ^ 2 =
    (ι (MvPolynomial.pderiv i a) * ι b - ι a * ι (MvPolynomial.pderiv i b)) / (ι b) ^ 2
  field_simp [hιv, hιb]
  linear_combination (ι v * ι b) * hder_ι -
    (ι (MvPolynomial.pderiv i v) * ι b + ι (MvPolynomial.pderiv i b) * ι v) * huv_ι

private lemma fracDeriv_algebraMap (i : σ) (a : MvPolynomial σ ℂ) :
    fracDeriv i (algebraMap (MvPolynomial σ ℂ) (FractionRing (MvPolynomial σ ℂ)) a) =
      algebraMap (MvPolynomial σ ℂ) (FractionRing (MvPolynomial σ ℂ))
        (MvPolynomial.pderiv i a) := by
  have h : algebraMap (MvPolynomial σ ℂ) (FractionRing (MvPolynomial σ ℂ)) a =
      algebraMap (MvPolynomial σ ℂ) (FractionRing (MvPolynomial σ ℂ)) a /
        algebraMap (MvPolynomial σ ℂ) (FractionRing (MvPolynomial σ ℂ)) 1 := by
    simp
  rw [h, fracDeriv_div i one_ne_zero]
  simp

private lemma fracDeriv_zero (i : σ) :
    fracDeriv i (0 : FractionRing (MvPolynomial σ ℂ)) = 0 := by
  rw [← map_zero (algebraMap (MvPolynomial σ ℂ) (FractionRing (MvPolynomial σ ℂ))),
    fracDeriv_algebraMap, map_zero, map_zero]

private lemma fracDeriv_add (i : σ) (x y : FractionRing (MvPolynomial σ ℂ)) :
    fracDeriv i (x + y) = fracDeriv i x + fracDeriv i y := by
  set ι := algebraMap (MvPolynomial σ ℂ) (FractionRing (MvPolynomial σ ℂ))
  have hinj : Function.Injective ι := IsFractionRing.injective (MvPolynomial σ ℂ) _
  set a := numR x; set b := denR x; set c := numR y; set e := denR y
  have hb0 : b ≠ 0 := denR_ne_zero x
  have he0 : e ≠ 0 := denR_ne_zero y
  have hbe0 : b * e ≠ 0 := mul_ne_zero hb0 he0
  have hιb : ι b ≠ 0 := (hinj.ne_iff' (map_zero ι)).mpr hb0
  have hιe : ι e ≠ 0 := (hinj.ne_iff' (map_zero ι)).mpr he0
  have hx : x = ι a / ι b := (numR_div_denR x).symm
  have hy : y = ι c / ι e := (numR_div_denR y).symm
  have hsum : x + y = ι (a * e + c * b) / ι (b * e) := by
    rw [hx, hy, map_add, map_mul, map_mul, map_mul]
    field_simp [hιb, hιe]
  rw [hsum, fracDeriv_div i hbe0]
  conv_rhs => rw [hx, hy, fracDeriv_div i hb0, fracDeriv_div i he0]
  simp only [map_add, map_mul, MvPolynomial.pderiv_mul]
  dsimp only [ι] at hιb hιe ⊢
  field_simp [hιb, hιe]
  ring

private lemma fracDeriv_mul (i : σ) (x y : FractionRing (MvPolynomial σ ℂ)) :
    fracDeriv i (x * y) = fracDeriv i x * y + x * fracDeriv i y := by
  set ι := algebraMap (MvPolynomial σ ℂ) (FractionRing (MvPolynomial σ ℂ))
  have hinj : Function.Injective ι := IsFractionRing.injective (MvPolynomial σ ℂ) _
  set a := numR x; set b := denR x; set c := numR y; set e := denR y
  have hb0 : b ≠ 0 := denR_ne_zero x
  have he0 : e ≠ 0 := denR_ne_zero y
  have hbe0 : b * e ≠ 0 := mul_ne_zero hb0 he0
  have hιb : ι b ≠ 0 := (hinj.ne_iff' (map_zero ι)).mpr hb0
  have hιe : ι e ≠ 0 := (hinj.ne_iff' (map_zero ι)).mpr he0
  have hx : x = ι a / ι b := (numR_div_denR x).symm
  have hy : y = ι c / ι e := (numR_div_denR y).symm
  have hprod : x * y = ι (a * c) / ι (b * e) := by
    rw [hx, hy, map_mul, map_mul]
    field_simp [hιb, hιe]
  rw [hprod, fracDeriv_div i hbe0]
  conv_rhs => rw [hx, hy, fracDeriv_div i hb0, fracDeriv_div i he0]
  simp only [map_mul, map_add, MvPolynomial.pderiv_mul]
  dsimp only [ι] at hιb hιe ⊢
  field_simp [hιb, hιe]
  ring

/-- Coefficientwise partial derivative on polynomials over `FractionRing (MvPolynomial σ ℂ)`. -/
private noncomputable def derivCoeff {m : ℕ} (i : σ)
    (h : MvPolynomial (Fin m) (FractionRing (MvPolynomial σ ℂ))) :
    MvPolynomial (Fin m) (FractionRing (MvPolynomial σ ℂ)) := by
  classical
  exact ∑ α ∈ h.support, MvPolynomial.monomial α (fracDeriv i (h.coeff α))

private lemma coeff_derivCoeff {m : ℕ} (i : σ)
    (h : MvPolynomial (Fin m) (FractionRing (MvPolynomial σ ℂ))) (α : Fin m →₀ ℕ) :
    (derivCoeff i h).coeff α = fracDeriv i (h.coeff α) := by
  classical
  simp only [derivCoeff, MvPolynomial.coeff_sum, MvPolynomial.coeff_monomial]
  by_cases hmem : α ∈ h.support
  · rw [Finset.sum_eq_single α (fun b _ hb => if_neg hb) (fun hna => absurd hmem hna), if_pos rfl]
  · rw [Finset.sum_eq_zero fun b hb => if_neg (fun he => by subst he; exact hmem hb)]
    rw [MvPolynomial.notMem_support_iff.mp hmem, fracDeriv_zero]

private lemma derivCoeff_C {m : ℕ} (i : σ) (a : FractionRing (MvPolynomial σ ℂ)) :
    derivCoeff i (C a : MvPolynomial (Fin m) _) = C (fracDeriv i a) := by
  ext α
  rw [coeff_derivCoeff, MvPolynomial.coeff_C, MvPolynomial.coeff_C]
  split_ifs
  · rfl
  · exact fracDeriv_zero i

private lemma derivCoeff_X {m : ℕ} (i : σ) (k : Fin m) :
    derivCoeff i (X k : MvPolynomial (Fin m) _) = 0 := by
  ext α
  rw [coeff_derivCoeff, MvPolynomial.coeff_zero]
  have h1 : fracDeriv i (1 : FractionRing (MvPolynomial σ ℂ)) = 0 := by
    rw [← map_one (algebraMap (MvPolynomial σ ℂ) (FractionRing (MvPolynomial σ ℂ))),
      fracDeriv_algebraMap, MvPolynomial.pderiv_one, map_zero]
  rw [MvPolynomial.coeff_X]
  split_ifs
  · exact h1
  · exact fracDeriv_zero i

private lemma derivCoeff_add {m : ℕ} (i : σ)
    (p q : MvPolynomial (Fin m) (FractionRing (MvPolynomial σ ℂ))) :
    derivCoeff i (p + q) = derivCoeff i p + derivCoeff i q := by
  ext α
  simp [coeff_derivCoeff, MvPolynomial.coeff_add, fracDeriv_add]

private lemma derivCoeff_mul {m : ℕ} (i : σ)
    (p q : MvPolynomial (Fin m) (FractionRing (MvPolynomial σ ℂ))) :
    derivCoeff i (p * q) = derivCoeff i p * q + p * derivCoeff i q := by
  classical
  induction p using MvPolynomial.induction_on' with
  | add p₁ p₂ hp₁ hp₂ =>
    rw [add_mul, derivCoeff_add, hp₁, hp₂, derivCoeff_add, add_mul]
    ring
  | monomial α a =>
    induction q using MvPolynomial.induction_on' with
    | add q₁ q₂ hq₁ hq₂ =>
      rw [mul_add, derivCoeff_add, hq₁, hq₂, derivCoeff_add, mul_add]
      ring
    | monomial β b =>
      ext γ
      rw [MvPolynomial.monomial_mul]
      simp only [coeff_derivCoeff, MvPolynomial.coeff_add, MvPolynomial.coeff_monomial]
      have hmul : ∀ u v : Fin m →₀ ℕ, ∀ x y : FractionRing (MvPolynomial σ ℂ),
          ((MvPolynomial.monomial u x) * (MvPolynomial.monomial v y)).coeff γ =
            if u + v = γ then x * y else 0 := by
        intro u v x y
        rw [MvPolynomial.monomial_mul, MvPolynomial.coeff_monomial]
      have hda : derivCoeff i (MvPolynomial.monomial α a) = MvPolynomial.monomial α (fracDeriv i a) := by
        ext δ
        rw [coeff_derivCoeff, MvPolynomial.coeff_monomial, MvPolynomial.coeff_monomial]
        split_ifs
        · rfl
        · exact fracDeriv_zero i
      have hdb : derivCoeff i (MvPolynomial.monomial β b) = MvPolynomial.monomial β (fracDeriv i b) := by
        ext δ
        rw [coeff_derivCoeff, MvPolynomial.coeff_monomial, MvPolynomial.coeff_monomial]
        split_ifs
        · rfl
        · exact fracDeriv_zero i
      rw [hda, hdb, hmul, hmul]
      split_ifs with hγ
      · exact fracDeriv_mul i a b
      · rw [fracDeriv_zero, add_zero]

private lemma derivCoeff_isHomogeneous {m d : ℕ} (i : σ)
    {h : MvPolynomial (Fin m) (FractionRing (MvPolynomial σ ℂ))}
    (hh : h.IsHomogeneous d) : (derivCoeff i h).IsHomogeneous d := by
  intro α hα
  rw [coeff_derivCoeff] at hα
  have hne : h.coeff α ≠ 0 := by
    intro h0
    rw [h0, fracDeriv_zero] at hα
    exact hα rfl
  exact hh hne

private lemma derivCoeff_shiftPoly {m : ℕ} (i : σ)
    (w : Fin m → FractionRing (MvPolynomial σ ℂ))
    (h : MvPolynomial (Fin m) (FractionRing (MvPolynomial σ ℂ))) :
    derivCoeff i (shiftPoly w h) = shiftPoly w (derivCoeff i h) +
      ∑ k : Fin m, C (fracDeriv i (w k)) * shiftPoly w (MvPolynomial.pderiv k h) := by
  classical
  induction h using MvPolynomial.induction_on with
  | C a =>
    simp [shiftPoly, derivCoeff_C]
  | add p q hp hq =>
    simp only [shiftPoly, map_add, derivCoeff_add] at hp hq ⊢
    rw [hp, hq]
    simp only [mul_add, Finset.sum_add_distrib]
    abel
  | mul_X p j ih =>
    have hshift_p : shiftPoly w (p * X j) = shiftPoly w p * (X j + C (w j)) := by
      simp [shiftPoly]
    rw [hshift_p, derivCoeff_mul, ih]
    have hX : derivCoeff i (X j + C (w j) : MvPolynomial (Fin m) _) = C (fracDeriv i (w j)) := by
      rw [derivCoeff_add, derivCoeff_X, derivCoeff_C, zero_add]
    rw [hX, derivCoeff_mul, derivCoeff_X, mul_zero, add_zero]
    have hp_X : shiftPoly w (derivCoeff i p * X j) =
        shiftPoly w (derivCoeff i p) * (X j + C (w j)) := by
      simp [shiftPoly]
    rw [hp_X]
    have hsum : ∑ k : Fin m, C (fracDeriv i (w k)) * shiftPoly w (MvPolynomial.pderiv k (p * X j)) =
        (∑ k : Fin m, C (fracDeriv i (w k)) * shiftPoly w (MvPolynomial.pderiv k p)) *
          (X j + C (w j)) + C (fracDeriv i (w j)) * shiftPoly w p := by
      have hterm : ∀ k : Fin m,
          C (fracDeriv i (w k)) * shiftPoly w (MvPolynomial.pderiv k (p * X j)) =
            (C (fracDeriv i (w k)) * shiftPoly w (MvPolynomial.pderiv k p)) * (X j + C (w j)) +
              (if k = j then C (fracDeriv i (w j)) * shiftPoly w p else 0) := by
        intro k
        rw [MvPolynomial.pderiv_mul, MvPolynomial.pderiv_X, Pi.single_apply]
        by_cases hkj : k = j
        · subst hkj
          simp [shiftPoly]
          ring
        · have hne : j ≠ k := Ne.symm hkj
          simp [shiftPoly, hkj, hne]
          ring
      simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_mul, Finset.sum_ite_eq', Finset.mem_univ,
        if_pos]
    rw [hsum]
    ring

end FracDeriv

private lemma clear_leftInverse {σ Rows Cols : Type} [Fintype Rows] [Fintype Cols]
    [DecidableEq Rows] [DecidableEq Cols]
    (A : Matrix Rows Cols (MvPolynomial σ ℂ))
    (hker : LinearMap.ker
      (A.map (algebraMap (MvPolynomial σ ℂ) (FractionRing (MvPolynomial σ ℂ)))).mulVecLin = ⊥) :
    ∃ (F : MvPolynomial σ ℂ) (L₀ : Matrix Cols Rows (MvPolynomial σ ℂ)),
      F ≠ 0 ∧ L₀ * A = F • (1 : Matrix Cols Cols (MvPolynomial σ ℂ)) := by
  classical
  let R := MvPolynomial σ ℂ
  let K := FractionRing R
  let ι : R →+* K := algebraMap R K
  have hinj : Function.Injective ι := IsFractionRing.injective R K
  let A_K : Matrix Rows Cols K := A.map ι
  obtain ⟨g, hg⟩ := A_K.mulVecLin.exists_leftInverse_of_injective hker
  let L : Matrix Cols Rows K := LinearMap.toMatrix' g
  have hLA : L * A_K = 1 := by
    rw [← LinearMap.toMatrix'_toLin' A_K, Matrix.toLin'_apply', ← LinearMap.toMatrix'_comp,
      hg, LinearMap.toMatrix'_id]
  let F : R := ∏ p : Cols × Rows, denR (L p.1 p.2)
  have hF_ne : F ≠ 0 := Finset.prod_ne_zero_iff.mpr fun p _ => denR_ne_zero (L p.1 p.2)
  let L₀ : Matrix Cols Rows R := fun col row =>
    numR (L col row) * ∏ p ∈ Finset.univ.erase (col, row), denR (L p.1 p.2)
  have hL₀_K : L₀.map ι = (ι F) • L := by
    refine Matrix.ext fun col row => ?_
    have hden_prod : F = denR (L col row) *
        ∏ p ∈ Finset.univ.erase (col, row), denR (L p.1 p.2) :=
      (Finset.mul_prod_erase Finset.univ (fun p : Cols × Rows => denR (L p.1 p.2))
        (Finset.mem_univ (col, row))).symm
    have hι_den : ι (denR (L col row)) ≠ 0 :=
      (hinj.ne_iff' (map_zero ι)).mpr (denR_ne_zero _)
    simp only [Matrix.map_apply, Matrix.smul_apply, smul_eq_mul]
    calc ι (L₀ col row)
        = ι (numR (L col row)) *
            ι (∏ p ∈ Finset.univ.erase (col, row), denR (L p.1 p.2)) := map_mul ι _ _
      _ = ((ι (numR (L col row)) / ι (denR (L col row))) * ι (denR (L col row))) *
            ι (∏ p ∈ Finset.univ.erase (col, row), denR (L p.1 p.2)) := by
          rw [div_mul_cancel₀ _ hι_den]
      _ = L col row * (ι (denR (L col row)) *
            ι (∏ p ∈ Finset.univ.erase (col, row), denR (L p.1 p.2))) := by
          rw [numR_div_denR, mul_assoc]
      _ = ι F * L col row := by
          rw [← map_mul, ← hden_prod, mul_comm]
  refine ⟨F, L₀, hF_ne, Matrix.ext fun a b => hinj ?_⟩
  have hmul_map : (L₀ * A).map ι = L₀.map ι * A_K := by
    refine Matrix.ext fun x y => ?_
    simp [A_K, Matrix.mul_apply, map_sum, map_mul]
  have h1 := congrFun (congrFun hmul_map a) b
  rw [hL₀_K, Matrix.smul_mul, hLA] at h1
  by_cases hab : a = b <;> simpa [hab, Matrix.one_apply, smul_eq_mul] using h1

private lemma clear_kernel_vec {σ Rows Rows' Cols : Type} [Fintype Rows] [Fintype Rows']
    [Fintype Cols] [DecidableEq Cols]
    (A : Matrix Rows Cols (MvPolynomial σ ℂ)) (A' : Matrix Rows' Cols (MvPolynomial σ ℂ))
    (c : Cols → FractionRing (MvPolynomial σ ℂ)) (row₀ : Rows')
    (hc : (A.map (algebraMap (MvPolynomial σ ℂ) (FractionRing (MvPolynomial σ ℂ)))) *ᵥ c = 0)
    (hrow₀ : ((A'.map (algebraMap (MvPolynomial σ ℂ)
      (FractionRing (MvPolynomial σ ℂ)))) *ᵥ c) row₀ ≠ 0) :
    ∃ c₀ : Cols → MvPolynomial σ ℂ, A *ᵥ c₀ = 0 ∧ (A' *ᵥ c₀) row₀ ≠ 0 := by
  classical
  let R := MvPolynomial σ ℂ
  let K := FractionRing R
  let ι : R →+* K := algebraMap R K
  have hinj : Function.Injective ι := IsFractionRing.injective R K
  let D : R := ∏ col : Cols, denR (c col)
  have hD_ne : D ≠ 0 := Finset.prod_ne_zero_iff.mpr fun col _ => denR_ne_zero (c col)
  let c₀ : Cols → R := fun col =>
    numR (c col) * ∏ γ ∈ Finset.univ.erase col, denR (c γ)
  have hc₀_K : (fun col => ι (c₀ col)) = (ι D) • c := by
    refine funext fun col => ?_
    have hden_prod : D = denR (c col) * ∏ γ ∈ Finset.univ.erase col, denR (c γ) :=
      (Finset.mul_prod_erase Finset.univ (fun γ : Cols => denR (c γ))
        (Finset.mem_univ col)).symm
    have hι_den : ι (denR (c col)) ≠ 0 := (hinj.ne_iff' (map_zero ι)).mpr (denR_ne_zero _)
    simp only [Pi.smul_apply, smul_eq_mul]
    calc ι (c₀ col)
        = ι (numR (c col)) * ι (∏ γ ∈ Finset.univ.erase col, denR (c γ)) := map_mul ι _ _
      _ = ((ι (numR (c col)) / ι (denR (c col))) * ι (denR (c col))) *
            ι (∏ γ ∈ Finset.univ.erase col, denR (c γ)) := by
          rw [div_mul_cancel₀ _ hι_den]
      _ = c col * (ι (denR (c col)) * ι (∏ γ ∈ Finset.univ.erase col, denR (c γ))) := by
          rw [numR_div_denR, mul_assoc]
      _ = ι D * c col := by
          rw [← map_mul, ← hden_prod, mul_comm]
  refine ⟨c₀, ?_, ?_⟩
  · refine funext fun row => hinj ?_
    rw [Pi.zero_apply, map_zero]
    have h1 : ι ((A *ᵥ c₀) row) = ((A.map ι) *ᵥ (fun col => ι (c₀ col))) row := by
      simp [Matrix.mulVec, dotProduct, map_sum, map_mul]
    rw [h1, hc₀_K, Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul]
    dsimp only [ι]
    rw [congrFun hc row, Pi.zero_apply, mul_zero]
  · intro hF0
    have h1 : ι ((A' *ᵥ c₀) row₀) = ((A'.map ι) *ᵥ (fun col => ι (c₀ col))) row₀ := by
      simp [Matrix.mulVec, dotProduct, map_sum, map_mul]
    rw [hF0, map_zero, hc₀_K, Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul] at h1
    have hιD : ι D ≠ 0 := (hinj.ne_iff' (map_zero ι)).mpr hD_ne
    exact hrow₀ ((mul_eq_zero.mp h1.symm).resolve_left hιD)

end Helpers

/-- If `m₀ ≥ 0`, then over a nonempty Zariski open set of configurations `v : Fin r → Fin (n+1) → ℂ`,
every effective linear system `|dH - ∑ mⱼ Eⱼ|` contains an element failing to vanish to order
`m₀ + 1` at `v₀`, proved by working over the function field `ℂ(v)` and differentiating wrt `v₀`. -/
theorem solution_main : type_of% @OMA.S_mo_40725.main := by
  classical
  intro n r d _hn hr m hm0
  let i0 : Fin r := ⟨0, hr⟩
  let σ := Fin r × Fin (n + 1)
  let R := MvPolynomial σ ℂ
  let K := FractionRing R
  let ι : R →+* K := algebraMap R K
  have hinj : Function.Injective ι := IsFractionRing.injective R K
  let M0 : ℕ := Int.toNat (max 0 (Finset.univ.sup' ⟨i0, Finset.mem_univ i0⟩ m + 1))
  let m' : Fin r → ℤ := Function.update m i0 (m i0 + 1)
  let Cols := { β : Fin (n + 1) → Fin (d + 1) // ∑ k, (β k).val = d }
  let Rows := { p : Fin r × (Fin (n + 1) → Fin (M0 + 1)) // ((∑ k, (p.2 k).val : ℕ) : ℤ) < m p.1 }
  let Rows' := { p : Fin r × (Fin (n + 1) → Fin (M0 + 1)) // ((∑ k, (p.2 k).val : ℕ) : ℤ) < m' p.1 }
  let vR : Fin r → Fin (n + 1) → R := fun j k => MvPolynomial.X (j, k)
  let vK : Fin r → Fin (n + 1) → K := fun j k => ι (vR j k)
  let monR (col : Cols) : MvPolynomial (Fin (n + 1)) R :=
    MvPolynomial.monomial (toFinsupp col.1) (1 : R)
  let A_R : Matrix Rows Cols R := fun row col =>
    (shiftPoly (vR row.1.1) (monR col)).coeff (toFinsupp row.1.2)
  let A'_R : Matrix Rows' Cols R := fun row col =>
    (shiftPoly (vR row.1.1) (monR col)).coeff (toFinsupp row.1.2)
  let A_K : Matrix Rows Cols K := A_R.map ι
  let A'_K : Matrix Rows' Cols K := A'_R.map ι
  have hM0_lt : ∀ j : Fin r, ∀ α : Fin (n + 1) →₀ ℕ,
      ((α.sum fun _ e => e : ℕ) : ℤ) < m j → ∀ k, α k < M0 + 1 := by
    intro j α hlt k
    have hmle : m j ≤ Finset.univ.sup' ⟨i0, Finset.mem_univ i0⟩ m :=
      Finset.le_sup' m (Finset.mem_univ j)
    have hαk : α k ≤ α.sum fun _ e => e := by
      rw [Finsupp.sum_fintype _ _ (fun _ => rfl)]
      exact Finset.single_le_sum (f := fun j => α j) (fun _ _ => Nat.zero_le _) (Finset.mem_univ k)
    omega
  have hM0_lt' : ∀ j : Fin r, ∀ α : Fin (n + 1) →₀ ℕ,
      ((α.sum fun _ e => e : ℕ) : ℤ) < m' j → ∀ k, α k < M0 + 1 := by
    intro j α hlt k
    have hmle : m' j ≤ Finset.univ.sup' ⟨i0, Finset.mem_univ i0⟩ m + 1 := by
      by_cases hj : j = i0
      · subst hj
        simp only [m', Function.update_self]
        linarith [Finset.le_sup' m (Finset.mem_univ i0)]
      · simp only [m', Function.update_of_ne hj]
        exact (Finset.le_sup' m (Finset.mem_univ _)).trans (le_add_of_nonneg_right zero_le_one)
    have hαk : α k ≤ α.sum fun _ e => e := by
      rw [Finsupp.sum_fintype _ _ (fun _ => rfl)]
      exact Finset.single_le_sum (f := fun j => α j) (fun _ _ => Nat.zero_le _) (Finset.mem_univ k)
    omega
  let polyOf {F : Type} [CommRing F] (c : Cols → F) : MvPolynomial (Fin (n + 1)) F :=
    ∑ col : Cols, MvPolynomial.C (c col) * MvPolynomial.monomial (toFinsupp col.1) (1 : F)
  have hpoly_hom {F : Type} [CommRing F] (c : Cols → F) : (polyOf c).IsHomogeneous d := by
    refine MvPolynomial.IsHomogeneous.sum _ _ _ fun col _ => ?_
    have hmon : (MvPolynomial.monomial (toFinsupp col.1) (1 : F)).IsHomogeneous d := by
      intro α hα
      rw [MvPolynomial.coeff_monomial] at hα
      split_ifs at hα with heq
      · rw [← heq]
        simpa [Finsupp.weight_apply, sum_toFinsupp] using col.2
      · exact absurd rfl hα
    have hmul := (MvPolynomial.isHomogeneous_C _ (c col)).mul hmon
    simpa only [zero_add] using hmul
  have hhom_repr {F : Type} [CommRing F] {f : MvPolynomial (Fin (n + 1)) F}
      (hf : f.IsHomogeneous d) :
      ∃ c : Cols → F, f = polyOf c := by
    refine ⟨fun col => f.coeff (toFinsupp col.1), ?_⟩
    ext α
    simp only [polyOf, MvPolynomial.coeff_sum, MvPolynomial.coeff_C_mul, MvPolynomial.coeff_monomial]
    by_cases hdα : α.sum (fun _ e => e) = d
    · have hlt : ∀ k, α k < d + 1 := fun k => by
        have hle : α k ≤ α.sum fun _ e => e := by
          rw [Finsupp.sum_fintype _ _ (fun _ => rfl)]
          exact Finset.single_le_sum (f := fun j => α j) (fun _ _ => Nat.zero_le _) (Finset.mem_univ k)
        omega
      obtain ⟨β, hβ⟩ := toFinsupp_surj_of_lt α hlt
      let col0 : Cols := ⟨β, by rw [← sum_toFinsupp, hβ]; exact hdα⟩
      rw [Finset.sum_eq_single col0]
      · simp [col0, hβ]
      · intro b _ hbne
        rw [if_neg (fun heq => hbne (Subtype.ext (toFinsupp_injective (heq.trans hβ.symm)))), mul_zero]
      · intro hna
        exact absurd (Finset.mem_univ col0) hna
    · have hzero : f.coeff α = 0 := by
        by_contra hne
        exact hdα (by simpa [Finsupp.weight_apply] using hf hne)
      rw [hzero]
      symm
      refine Finset.sum_eq_zero fun b _ => ?_
      rw [if_neg (fun heq => hdα (by rw [← heq, sum_toFinsupp, b.2])), mul_zero]
  have hmulVec_iff {F : Type} [CommRing F] (φ : R →+* F) (c : Cols → F) :
      ((A_R.map φ) *ᵥ c = 0 ↔
        ∀ j : Fin r, ∀ α : Fin (n + 1) →₀ ℕ, ((α.sum fun _ e => e : ℕ) : ℤ) < m j →
          (shiftPoly (fun k => φ (vR j k)) (polyOf c)).coeff α = 0) := by
    have hcoeff_shift : ∀ (j : Fin r) (α : Fin (n + 1) →₀ ℕ),
        (shiftPoly (fun k => φ (vR j k)) (polyOf c)).coeff α =
          ∑ col : Cols,
            φ ((shiftPoly (vR j) (monR col)).coeff α) * c col := by
      intro j α
      have hLHS : shiftPoly (fun k => φ (vR j k)) (polyOf c) =
          ∑ col : Cols, C (c col) *
            shiftPoly (fun k => φ (vR j k)) (MvPolynomial.monomial (toFinsupp col.1) (1 : F)) := by
        simp only [polyOf, shiftPoly, map_sum, map_mul, MvPolynomial.bind₁_C_right]
      rw [hLHS, MvPolynomial.coeff_sum]
      refine Finset.sum_congr rfl fun col _ => ?_
      rw [MvPolynomial.coeff_C_mul, mul_comm]
      congr 1
      have hmap : MvPolynomial.map φ (shiftPoly (vR j) (monR col)) =
          shiftPoly (fun k => φ (vR j k)) (MvPolynomial.monomial (toFinsupp col.1) (1 : F)) := by
        rw [map_shiftPoly]
        simp [monR, Function.comp_def]
      rw [← MvPolynomial.coeff_map, hmap]
    constructor
    · intro hmv j α hlt
      obtain ⟨β, hβ⟩ := toFinsupp_surj_of_lt α (hM0_lt j α hlt)
      let row : Rows := ⟨(j, β), by rw [← sum_toFinsupp, hβ]; exact hlt⟩
      have hrow := congrFun hmv row
      simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, Pi.zero_apply] at hrow
      rw [hcoeff_shift]
      simpa [row, A_R, hβ] using hrow
    · intro hvan
      refine funext fun row => ?_
      simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, Pi.zero_apply]
      rw [← hcoeff_shift row.1.1 (toFinsupp row.1.2)]
      apply hvan
      rw [sum_toFinsupp]
      exact row.2
  have hmulVec_iff' {F : Type} [CommRing F] (φ : R →+* F) (c : Cols → F) :
      ((A'_R.map φ) *ᵥ c = 0 ↔
        ∀ j : Fin r, ∀ α : Fin (n + 1) →₀ ℕ, ((α.sum fun _ e => e : ℕ) : ℤ) < m' j →
          (shiftPoly (fun k => φ (vR j k)) (polyOf c)).coeff α = 0) := by
    have hcoeff_shift : ∀ (j : Fin r) (α : Fin (n + 1) →₀ ℕ),
        (shiftPoly (fun k => φ (vR j k)) (polyOf c)).coeff α =
          ∑ col : Cols,
            φ ((shiftPoly (vR j) (monR col)).coeff α) * c col := by
      intro j α
      have hLHS : shiftPoly (fun k => φ (vR j k)) (polyOf c) =
          ∑ col : Cols, C (c col) *
            shiftPoly (fun k => φ (vR j k)) (MvPolynomial.monomial (toFinsupp col.1) (1 : F)) := by
        simp only [polyOf, shiftPoly, map_sum, map_mul, MvPolynomial.bind₁_C_right]
      rw [hLHS, MvPolynomial.coeff_sum]
      refine Finset.sum_congr rfl fun col _ => ?_
      rw [MvPolynomial.coeff_C_mul, mul_comm]
      congr 1
      have hmap : MvPolynomial.map φ (shiftPoly (vR j) (monR col)) =
          shiftPoly (fun k => φ (vR j k)) (MvPolynomial.monomial (toFinsupp col.1) (1 : F)) := by
        rw [map_shiftPoly]
        simp [monR, Function.comp_def]
      rw [← MvPolynomial.coeff_map, hmap]
    constructor
    · intro hmv j α hlt
      obtain ⟨β, hβ⟩ := toFinsupp_surj_of_lt α (hM0_lt' j α hlt)
      let row : Rows' := ⟨(j, β), by rw [← sum_toFinsupp, hβ]; exact hlt⟩
      have hrow := congrFun hmv row
      simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, Pi.zero_apply] at hrow
      rw [hcoeff_shift]
      simpa [row, A'_R, hβ] using hrow
    · intro hvan
      refine funext fun row => ?_
      simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, Pi.zero_apply]
      rw [← hcoeff_shift row.1.1 (toFinsupp row.1.2)]
      apply hvan
      rw [sum_toFinsupp]
      exact row.2
  by_cases hker : LinearMap.ker A_K.mulVecLin = ⊥
  · obtain ⟨F, L₀, hF_ne, hL₀A⟩ := clear_leftInverse A_R hker
    refine ⟨F, hF_ne, fun v _hv_nz hFv ⟨f, ⟨hf_hom, hf_van⟩, hf_ne⟩ => ?_⟩
    obtain ⟨c, rfl⟩ := hhom_repr hf_hom
    let ev : R →+* ℂ := MvPolynomial.eval (fun p : σ => v p.1 p.2)
    have hev_vR : (fun j k => ev (vR j k)) = v := by
      refine funext fun j => funext fun k => ?_
      exact MvPolynomial.eval_X (j, k)
    have hAv : (A_R.map ev) *ᵥ c = 0 := by
      rw [hmulVec_iff]
      intro j α hlt
      have hev_j : (fun k => ev (vR j k)) = v j := congrFun hev_vR j
      rw [hev_j]
      exact hf_van j α hlt
    have hL₀Av : L₀.map ev * A_R.map ev = (ev F) • (1 : Matrix Cols Cols ℂ) := by
      refine Matrix.ext fun a b => ?_
      have h1 : (L₀.map ev * A_R.map ev) a b = ev ((L₀ * A_R) a b) := by
        simp [Matrix.mul_apply, map_sum, map_mul]
      rw [h1, hL₀A]
      by_cases hab : a = b <;> simp [hab, smul_eq_mul]
    have hc0 : (ev F) • c = 0 := by
      calc (ev F) • c = ((ev F) • (1 : Matrix Cols Cols ℂ)) *ᵥ c := by
            rw [Matrix.smul_mulVec, Matrix.one_mulVec]
        _ = (L₀.map ev * A_R.map ev) *ᵥ c := by rw [hL₀Av]
        _ = (L₀.map ev) *ᵥ ((A_R.map ev) *ᵥ c) := by rw [Matrix.mulVec_mulVec]
        _ = 0 := by rw [hAv, Matrix.mulVec_zero]
    have hF_ev : ev F ≠ 0 := hFv
    have hc_eq : c = 0 := by
      refine funext fun col => ?_
      have hcol := congrFun hc0 col
      simp only [Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hcol
      exact (mul_eq_zero.mp hcol).resolve_left hF_ev
    exfalso
    apply hf_ne
    simp [polyOf, hc_eq]
  · have hker_diff : LinearMap.ker A_K.mulVecLin ≠ LinearMap.ker A'_K.mulVecLin := by
      intro hker_eq
      have hvan_all : ∀ (k : ℕ) (c : Cols → K), A_K *ᵥ c = 0 →
          ∀ α : Fin (n + 1) →₀ ℕ, ((α.sum fun _ e => e : ℕ) : ℤ) < m i0 + (k : ℤ) →
            (shiftPoly (vK i0) (polyOf c)).coeff α = 0 := by
        intro k
        induction k with
        | zero =>
          intro c hc α hlt
          rw [Int.ofNat_zero, add_zero] at hlt
          exact (hmulVec_iff ι c).mp hc i0 α hlt
        | succ k ih =>
          cases k with
          | zero =>
            intro c hc α hlt
            have hc_mem : c ∈ LinearMap.ker A_K.mulVecLin := hc
            rw [hker_eq] at hc_mem
            have hlt' : ((α.sum fun _ e => e : ℕ) : ℤ) < m' i0 := by
              simpa [m'] using hlt
            exact (hmulVec_iff' ι c).mp hc_mem i0 α hlt'
          | succ k =>
            intro c hc α hlt
            have hlt_prev : ((α.sum fun _ e => e : ℕ) : ℤ) ≤ m i0 + (k + 1 : ℕ) := by omega
            rcases lt_or_eq_of_le hlt_prev with hstrict | heq
            · exact ih c hc α hstrict
            · have hm_i0 : 0 ≤ m i0 := hm0
              have hpos : 1 ≤ α.sum fun _ e => e := by omega
              have hex_i : ∃ i : Fin (n + 1), 0 < α i := by
                by_contra! hall
                have hzero : α.sum (fun _ e => e) = 0 := by
                  rw [Finsupp.sum_fintype _ _ (fun _ => rfl)]
                  exact Finset.sum_eq_zero fun j _ => Nat.eq_zero_of_le_zero (hall j)
                omega
              obtain ⟨i, hi_pos⟩ := hex_i
              let β : Fin (n + 1) →₀ ℕ := α - Finsupp.single i 1
              have hβα : β + Finsupp.single i 1 = α := by
                ext j
                by_cases hj : j = i
                · subst hj; simp [β]; omega
                · simp [β, hj]
              have hβ_lt : ((β.sum fun _ e => e : ℕ) : ℤ) < m i0 + ((k + 1 : ℕ) : ℤ) := by
                have hsum_α : α.sum (fun _ e => e) = β.sum (fun _ e => e) + 1 := by
                  rw [← hβα, Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl),
                    Finsupp.sum_single_index (by rfl)]
                omega
              let h := polyOf c
              let g := derivCoeff (i0, i) h
              have hg_hom : g.IsHomogeneous d := derivCoeff_isHomogeneous (i0, i) (hpoly_hom c)
              obtain ⟨c', hc'⟩ := hhom_repr hg_hom
              have hc'_ker : A_K *ᵥ c' = 0 := by
                rw [hmulVec_iff, ← hc']
                intro j γ hγ_lt
                have hder_shift := congrArg (MvPolynomial.coeff γ)
                  (derivCoeff_shiftPoly (i0, i) (vK j) h)
                rw [coeff_derivCoeff, MvPolynomial.coeff_add, MvPolynomial.coeff_sum] at hder_shift
                have h_h_van : (shiftPoly (vK j) h).coeff γ = 0 :=
                  (hmulVec_iff ι c).mp hc j γ hγ_lt
                have h_zero_lhs : fracDeriv (i0, i) ((shiftPoly (vK j) h).coeff γ) = 0 := by
                  rw [h_h_van, fracDeriv_zero]
                rw [h_zero_lhs] at hder_shift
                by_cases hj : j = i0
                · subst hj
                  have hdi : fracDeriv (i0, i) (vK i0 i) = 1 := by
                    dsimp only [vK, vR, ι]
                    rw [fracDeriv_algebraMap, MvPolynomial.pderiv_X_self, map_one]
                  have hsum_collapse : (∑ k' : Fin (n + 1),
                      (C (fracDeriv (i0, i) (vK i0 k')) *
                        shiftPoly (vK i0) (MvPolynomial.pderiv k' h)).coeff γ) =
                      (shiftPoly (vK i0) (MvPolynomial.pderiv i h)).coeff γ := by
                    rw [Finset.sum_eq_single i (fun k' _ hk' => ?_) (fun hi =>
                      absurd (Finset.mem_univ i) hi)]
                    · simp [hdi]
                    · have hdk : fracDeriv (i0, i) (vK i0 k') = 0 := by
                        have hne : (i0, k') ≠ (i0, i) := fun hpair => hk' (congrArg Prod.snd hpair)
                        dsimp only [vK, vR, ι]
                        rw [fracDeriv_algebraMap, MvPolynomial.pderiv_X_of_ne hne, map_zero]
                      simp [hdk]
                  rw [hsum_collapse] at hder_shift
                  rw [← pderiv_shiftPoly, MvPolynomial.coeff_pderiv] at hder_shift
                  have hγ_succ : (((γ + Finsupp.single i 1).sum fun _ e => e : ℕ) : ℤ) <
                      m i0 + ((1 : ℕ) : ℤ) := by
                    rw [Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl),
                      Finsupp.sum_single_index (by rfl)]
                    omega
                  have hnext_zero : (shiftPoly (vK i0) h).coeff (γ + Finsupp.single i 1) = 0 := by
                    have hkm : ∀ c0 : Cols → K, A_K *ᵥ c0 = 0 → ∀ δ : Fin (n + 1) →₀ ℕ,
                        ((δ.sum fun _ e => e : ℕ) : ℤ) < m i0 + (1 : ℤ) →
                          (shiftPoly (vK i0) (polyOf c0)).coeff δ = 0 := by
                      intro c0 hc0 δ hδ
                      have hmem : c0 ∈ LinearMap.ker A_K.mulVecLin := hc0
                      rw [hker_eq] at hmem
                      exact (hmulVec_iff' ι c0).mp hmem i0 δ (by simpa [m'] using hδ)
                    exact hkm c hc _ hγ_succ
                  simp [hnext_zero] at hder_shift
                  exact hder_shift.symm
                · have hsum_zero : (∑ k' : Fin (n + 1),
                      (C (fracDeriv (i0, i) (vK j k')) *
                        shiftPoly (vK j) (MvPolynomial.pderiv k' h)).coeff γ) = 0 := by
                    refine Finset.sum_eq_zero fun k' _ => ?_
                    have hdk : fracDeriv (i0, i) (vK j k') = 0 := by
                      have hne : (j, k') ≠ (i0, i) := fun hpair =>
                        hj (congrArg Prod.fst hpair)
                      dsimp only [vK, vR, ι]
                      rw [fracDeriv_algebraMap, MvPolynomial.pderiv_X_of_ne hne, map_zero]
                    simp [hdk]
                  rw [hsum_zero, add_zero] at hder_shift
                  exact hder_shift.symm
              have hg_van : (shiftPoly (vK i0) g).coeff β = 0 := by
                rw [hc']
                exact ih c' hc'_ker β hβ_lt
              have hh_van : (shiftPoly (vK i0) h).coeff β = 0 :=
                ih c hc β hβ_lt
              have hder_main := congrArg (MvPolynomial.coeff β)
                (derivCoeff_shiftPoly (i0, i) (vK i0) h)
              rw [coeff_derivCoeff, MvPolynomial.coeff_add, MvPolynomial.coeff_sum] at hder_main
              have hsum_main : (∑ k' : Fin (n + 1),
                  (C (fracDeriv (i0, i) (vK i0 k')) *
                    shiftPoly (vK i0) (MvPolynomial.pderiv k' h)).coeff β) =
                  (shiftPoly (vK i0) h).coeff α * ((β i : K) + 1) := by
                have hdi : fracDeriv (i0, i) (vK i0 i) = 1 := by
                  dsimp only [vK, vR, ι]
                  rw [fracDeriv_algebraMap, MvPolynomial.pderiv_X_self, map_one]
                have hcollapse : (∑ k' : Fin (n + 1),
                    (C (fracDeriv (i0, i) (vK i0 k')) *
                      shiftPoly (vK i0) (MvPolynomial.pderiv k' h)).coeff β) =
                    (shiftPoly (vK i0) (MvPolynomial.pderiv i h)).coeff β := by
                  rw [Finset.sum_eq_single i (fun k' _ hk' => ?_) (fun hi =>
                    absurd (Finset.mem_univ i) hi)]
                  · simp [hdi]
                  · have hdk : fracDeriv (i0, i) (vK i0 k') = 0 := by
                      have hne : (i0, k') ≠ (i0, i) := fun hpair => hk' (congrArg Prod.snd hpair)
                      dsimp only [vK, vR, ι]
                      rw [fracDeriv_algebraMap, MvPolynomial.pderiv_X_of_ne hne, map_zero]
                    simp [hdk]
                rw [hcollapse, ← pderiv_shiftPoly, MvPolynomial.coeff_pderiv, hβα]
              rw [hh_van, fracDeriv_zero, hg_van, zero_add, hsum_main] at hder_main
              have hne_coeff : ((β i : K) + 1) ≠ 0 := by norm_cast
              exact (mul_eq_zero.mp hder_main.symm).resolve_right hne_coeff
      apply hker
      rw [Submodule.eq_bot_iff]
      intro c hc
      let k0 : ℕ := Int.toNat (max 0 ((d : ℤ) + 1 - m i0))
      have hpoly0 : polyOf c = 0 := by
        refine eq_zero_of_isHomogeneous_shiftPoly (vK i0) (hpoly_hom c) fun α hα => ?_
        exact hvan_all k0 c hc α (by omega)
      ext col
      have hcoeff0 := congrArg (fun p : MvPolynomial (Fin (n + 1)) K =>
        p.coeff (toFinsupp col.1)) hpoly0
      simp only [polyOf, MvPolynomial.coeff_sum, MvPolynomial.coeff_C_mul,
        MvPolynomial.coeff_monomial, MvPolynomial.coeff_zero] at hcoeff0
      rw [Finset.sum_eq_single col] at hcoeff0
      · simpa using hcoeff0
      · intro b _ hbne
        rw [if_neg (fun heq => hbne (Subtype.ext (toFinsupp_injective heq))), mul_zero]
      · intro hna
        exact absurd (Finset.mem_univ col) hna
    have hker_sub : LinearMap.ker A'_K.mulVecLin ≤ LinearMap.ker A_K.mulVecLin := by
      intro c hc
      rw [LinearMap.mem_ker, Matrix.mulVecLin_apply, hmulVec_iff]
      rw [LinearMap.mem_ker, Matrix.mulVecLin_apply, hmulVec_iff'] at hc
      intro j α hlt
      refine hc j α ?_
      by_cases hj : j = i0
      · subst hj; simp only [m', Function.update_self]; omega
      · simpa [m', Function.update_of_ne hj] using hlt
    obtain ⟨c, hc_mem, hc_nmem⟩ : ∃ c : Cols → K,
        c ∈ LinearMap.ker A_K.mulVecLin ∧ c ∉ LinearMap.ker A'_K.mulVecLin := by
      by_contra! hall
      exact hker_diff (le_antisymm (fun c hc => hall c hc) hker_sub)
    have hc : A_K *ᵥ c = 0 := hc_mem
    have hc' : A'_K *ᵥ c ≠ 0 := hc_nmem
    have hrow_ex : ∃ row₀ : Rows', (A'_K *ᵥ c) row₀ ≠ 0 := by
      by_contra! hzero
      exact hc' (funext hzero)
    obtain ⟨row₀, hrow₀⟩ := hrow_ex
    obtain ⟨c₀, hc₀_ker, hF_ne⟩ := clear_kernel_vec A_R A'_R c row₀ hc hrow₀
    let F : R := (A'_R *ᵥ c₀) row₀
    refine ⟨F, hF_ne, fun v _hv_nz hFv _ => ?_⟩
    let ev : R →+* ℂ := MvPolynomial.eval (fun p : σ => v p.1 p.2)
    let cv : Cols → ℂ := fun col => ev (c₀ col)
    let f : MvPolynomial (Fin (n + 1)) ℂ := polyOf cv
    have hev_vR : (fun j k => ev (vR j k)) = v := by
      refine funext fun j => funext fun k => ?_
      exact MvPolynomial.eval_X (j, k)
    have hAv : (A_R.map ev *ᵥ cv) = 0 := by
      refine funext fun row => ?_
      have h1 : (A_R.map ev *ᵥ cv) row = ev ((A_R *ᵥ c₀) row) := by
        simp [cv, Matrix.mulVec, dotProduct, map_sum, map_mul]
      rw [h1, hc₀_ker, Pi.zero_apply, map_zero, Pi.zero_apply]
    refine ⟨f, ⟨hpoly_hom cv, ?_⟩, ?_⟩
    · intro j α hlt
      have hev_j : (fun k => ev (vR j k)) = v j := congrFun hev_vR j
      have htmp := (hmulVec_iff ev cv).mp hAv j α hlt
      rw [hev_j] at htmp
      exact htmp
    · intro hvan
      have h1 : (A'_R.map ev *ᵥ cv) row₀ = ev F := by
        simp [F, cv, Matrix.mulVec, dotProduct, map_sum, map_mul]
      have hzero_row : (A'_R.map ev *ᵥ cv) = 0 := by
        rw [hmulVec_iff' ev cv]
        intro j α hlt
        have hev_j : (fun k => ev (vR j k)) = v j := congrFun hev_vR j
        rw [hev_j]
        by_cases hj : j = i0
        · subst hj
          simp only [m', Function.update_self] at hlt
          exact hvan α hlt
        · simp only [m', Function.update_of_ne hj] at hlt
          have htmp := (hmulVec_iff ev cv).mp hAv j α hlt
          rw [hev_j] at htmp
          exact htmp
      have hrow0_eq : (A'_R.map ev *ᵥ cv) row₀ = 0 := congrFun hzero_row row₀
      rw [h1] at hrow0_eq
      exact hFv hrow0_eq

end OMA.P_mo_40725

theorem OMA.solution : type_of% @OMA.S_mo_40725.main :=
  OMA.P_mo_40725.solution_main
