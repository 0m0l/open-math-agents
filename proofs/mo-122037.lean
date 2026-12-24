import OMAStatements.S_mo_122037

namespace OMA_Helpers

open WeierstrassCurve WeierstrassCurve.Affine OMA.S_mo_122037.MO122037 PowerSeries

variable {K : Type} [Field K] {W : WeierstrassCurve.Affine K}

lemma series (W : Affine K) : ∃ v : PowerSeries K, constantCoeff v = 1 ∧
    v^2 * (v-1) + X * tailTerm W v = 0 := by
  let I := Ideal.span {(X : PowerSeries K)}
  let A := X * (C W.a₁ + C W.a₂ * X) - 1
  let B := X * (C W.a₃ * X^2 + C W.a₄ * X^3)
  let D := X * (C W.a₆ * X^5)
  let p := Polynomial.X ^ 3 + (Polynomial.C A * Polynomial.X ^ 2 +
    Polynomial.C B * Polynomial.X + Polynomial.C D)
  have hm : p.Monic := by
    apply Polynomial.monic_X_pow_add
    compute_degree!
  have h : p.eval 1 ∈ I := by
    rw [Ideal.mem_span_singleton, X_dvd_iff]
    simp [p,A,B,D]
  have hu : IsUnit (p.derivative.eval 1) := by
    rw [isUnit_iff_constantCoeff]
    convert isUnit_one (M := K) using 1
    simp [p, Polynomial.derivative_pow,A,B]
    norm_num [map_ofNat]
  obtain ⟨v,hv,hc⟩ := HenselianRing.is_henselian (I := I) p hm 1 h
    (hu.map (Ideal.Quotient.mk I))
  rw [Ideal.mem_span_singleton, X_dvd_iff, map_sub, map_one, sub_eq_zero] at hc
  refine ⟨v,hc,?_⟩
  simp [Polynomial.IsRoot,p,A,B,D] at hv
  unfold tailTerm
  linear_combination hv

lemma tn : t K ≠ 0 := by
  change HahnSeries.ofPowerSeries ℤ K X ≠ 0
  simp

lemma chart {v : PowerSeries K} (h : v^2 * (v-1) + X * tailTerm W v = 0) :
    ∃ ρ : W.CoordinateRing →+* LaurentSeries K, IsChart v ρ := by
  let i := Polynomial.eval₂RingHom (constL K) (inc K v / t K ^ 2)
  have he : W.polynomial.eval₂ i (-inc K v / t K ^ 3) = 0 := by
    have e := congrArg (inc K) h
    simp only [tailTerm, map_add, map_sub, map_pow, map_mul, map_one, map_zero] at e
    simp [polynomial, i, Polynomial.eval₂_pow, constL]
    have ht := tn (K := K)
    field_simp
    unfold t at *
    linear_combination -e
  exact ⟨AdjoinRoot.lift i _ he, fun p => AdjoinRoot.lift_mk he p⟩

lemma recEq {v : PowerSeries K} (hc : constantCoeff v = 1)
    (h : v^2 * (v-1) + X * tailTerm W v = 0) (j : ℕ) :
    coeff (j+1) v = -coeff j (tailTerm W v * (v⁻¹)^2) := by
  have hi := PowerSeries.mul_inv_cancel v (by simp [hc])
  have e : v = 1 - X * (tailTerm W v * (v⁻¹)^2) := by
    linear_combination (v⁻¹)^2 * h - (v-1)*(v*v⁻¹+1)*hi
  conv => lhs; rw [e]
  simp [coeff_succ_X_mul]

lemma vert {v : PowerSeries K} (hc : constantCoeff v = 1) (a : K) :
    vertical v a * (vertical v a)⁻¹ = 1 :=
  PowerSeries.mul_inv_cancel _ (by simp [vertical,hc])

variable [DecidableEq K]
open CoordinateRing

lemma step {v : PowerSeries K} (hc : constantCoeff v = 1)
    {ρ : W.CoordinateRing →+* LaurentSeries K} (h : IsChart v ρ) (P Q : W.Point) :
    ρ (den P Q) ≠ 0 ∧
    Ideal.span {den P Q} * (ptIdeal P * ptIdeal Q) =
      Ideal.span {num P Q} * ptIdeal (P+Q) ∧
    IsUnit (factor v P Q) ∧
    ρ (num P Q) * t K ^ (wt P + wt Q) =
      ρ (den P Q) * inc K (factor v P Q) * t K ^ wt (P+Q) := by
  have hx (a : K) : ρ (XClass W a) = inc K (vertical v a) / t K ^ 2 := by
    rw [XClass,h]
    simp [vertical,constL]
    have ht := tn (K := K)
    field_simp
    unfold t
    ring
  cases P with
  | zero =>
    rw [show Point.zero + Q = Q from zero_add Q]
    simp [den,num,ptIdeal,wt,factor]
  | some a b ha =>
    cases Q with
    | zero =>
      rw [show Point.some a b ha + Point.zero = _ from add_zero (Point.some a b ha)]
      simp [den,num,ptIdeal,wt,factor]
    | some c d hd =>
      by_cases e : a = c ∧ b = W.negY c d
      · obtain ⟨rfl,rfl⟩ := e
        simp only [den,num,factor, if_true, and_self, Point.add_of_Y_eq rfl rfl]
        refine ⟨by simp, ?_, ?_, ?_⟩
        · simpa [ptIdeal,XIdeal] using XYIdeal_neg_mul hd
        · rw [isUnit_iff_constantCoeff]
          simp [vertical,hc]
        · simp [hx,wt, tn]
      · simp only [den,num,factor, if_neg e, Point.add_some e]
        refine ⟨?_, XYIdeal_mul_XYIdeal ha.left hd.left e, ?_, ?_⟩
        · rw [hx]
          apply div_ne_zero _ (pow_ne_zero _ tn)
          exact ((show IsUnit (vertical v _) from
            isUnit_iff_constantCoeff.mpr (by simp [vertical,hc])).map (inc K)).ne_zero
        · apply IsUnit.mul
          · rw [isUnit_iff_constantCoeff]
            simp [hc]
          · exact isUnit_of_dvd_one ⟨_, (mul_comm _ _).trans (vert hc _) |>.symm⟩
        · rw [hx,YClass,h]
          simp only [wt, map_mul, map_sub, map_neg, map_add, map_pow]
          simp [linePolynomial,constL]
          rw [div_mul_eq_mul_div, mul_left_comm, ← map_mul (inc K) (vertical v _) _,
            vert hc, map_one, mul_one]
          simp only [vertical, map_sub, map_mul, map_pow]
          have ht := tn (K := K)
          field_simp
          unfold t
          ring

lemma iterate {v : PowerSeries K} (hc : constantCoeff v = 1)
    {ρ : W.CoordinateRing →+* LaurentSeries K} (h : IsChart v ρ) (P : W.Point) (n : ℕ) :
    ρ (chain den P n) ≠ 0 ∧
    Ideal.span {chain den P n} * ptIdeal P ^ n =
      Ideal.span {chain num P n} * ptIdeal (n • P) ∧
    IsUnit (expansion v P n) ∧
    ρ (chain num P n) * t K ^ (n * wt P) =
      ρ (chain den P n) * inc K (expansion v P n) * t K ^ wt (n • P) := by
  induction n with
  | zero => simp [chain,expansion,ptIdeal,wt]
  | succ n ih =>
    obtain ⟨hd,hi,hu,he⟩ := ih
    obtain ⟨hd',hi',hu',he'⟩ := step hc h (n • P) P
    unfold chain expansion at *
    simp only [Finset.prod_range_succ, map_mul, succ_nsmul, pow_succ,
      ← Ideal.span_singleton_mul_span_singleton, Nat.succ_mul, pow_add]
    refine ⟨mul_ne_zero hd hd', ?_, hu.mul hu', ?_⟩
    · rw [mul_mul_mul_comm, hi, mul_assoc, mul_left_comm (ptIdeal (n • P)), hi']
      ac_rfl
    · apply mul_right_cancel₀ (pow_ne_zero (wt (n • P)) (tn (K := K)))
      rw [pow_add] at he'
      linear_combination
        (ρ (num (n • P) P) * t K ^ wt (n • P) * t K ^ wt P) * he +
        (ρ (∏ i ∈ Finset.range n, den (i • P) P) *
          inc K (∏ i ∈ Finset.range n, factor v (i • P) P) * t K ^ wt (n • P)) * he'

end OMA_Helpers

open OMA_Helpers OMA.S_mo_122037.MO122037

theorem OMA.solution : type_of% @OMA.S_mo_122037.main := by
  intro K _ _ W _ P n hn
  obtain ⟨v,hc,hv⟩ := series W
  obtain ⟨ρ,hρ⟩ := chart hv
  obtain ⟨hd,hi,hu,he⟩ := iterate hc hρ P n
  rw [hn, show ptIdeal (0 : W.Point) = 1 from rfl, mul_one] at hi
  rw [hn, show wt (0 : W.Point) = 0 from rfl, pow_zero, mul_one] at he
  have hd0 : chain den P n ≠ 0 := fun h => hd (by rw [h,map_zero])
  obtain ⟨f,_,hf⟩ := Ideal.mem_span_singleton_mul.mp
    (hi.symm ▸ Ideal.subset_span (Set.mem_singleton (chain num P n)) :
      chain num P n ∈ Ideal.span {chain den P n} * ptIdeal P ^ n)
  refine ⟨f,v,ρ,hd0,hf,?_,hc,recEq hc hv,hρ,hu,?_⟩
  · apply (Ideal.span_singleton_mul_left_inj hd0).mp
    rw [mul_comm,hi,Ideal.span_singleton_mul_span_singleton,mul_comm,hf]
  · rw [← hf,map_mul,mul_assoc] at he
    exact (eq_div_iff (pow_ne_zero _ tn)).mpr (mul_left_cancel₀ hd he)
