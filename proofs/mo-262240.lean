import OMAStatements.S_mo_262240

namespace OMA.P_mo_262240

open MvPolynomial
open OMA.S_mo_262240
open scoped Matrix

noncomputable section

private def fermat : Equation := ∑ i : Fin 5, X i ^ 5

private lemma fermat_homogeneous : fermat.IsHomogeneous 5 :=
  IsHomogeneous.sum _ _ _ fun i _ => isHomogeneous_X_pow i 5

private lemma deriv_fermat (i : Fin 5) : pderiv i fermat = C 5 * X i ^ 4 := by
  classical
  unfold fermat
  rw [map_sum]
  rw [Finset.sum_eq_single i]
  · rw [pderiv_pow, pderiv_X_self, mul_one]
    rw [map_ofNat C 5]
    norm_num
  · intro j _ hj
    rw [pderiv_pow, pderiv_X_of_ne hj, mul_zero]
  · simp

private lemma fermat_gradient {x : Point} (hx : x ≠ 0) :
    ∃ i : Fin 5, eval x (pderiv i fermat) ≠ 0 := by
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hx
  refine ⟨i, ?_⟩
  rw [deriv_fermat, map_mul, eval_C, map_pow, eval_X]
  exact mul_ne_zero (by norm_num) (pow_ne_zero _ hi)

private lemma fermat_smooth : SmoothEquation fermat := by
  have hn : fermat ≠ 0 := by
    intro he
    have h := congrArg (eval (fun _ => (1 : ℂ))) he
    norm_num [fermat, Fin.sum_univ_succ] at h
  exact ⟨hn, fun _ hx _ => fermat_gradient hx⟩

private lemma at_origin {p : Equation} {n : ℕ} (hp : p.IsHomogeneous n) (hn : 0 < n) :
    aeval (0 : Point) p = 0 := by
  rw [aeval_zero]
  change algebraMap ℂ ℂ (coeff 0 p) = 0
  rw [hp.coeff_eq_zero (d := 0) (by simpa using hn.ne), map_zero]

private def coordinateProjection (n : ℕ) : Equation →ₐ[ℂ] Equation :=
  aeval fun i : Fin 5 => if i.val < n then 0 else X i

private def coordinatePrime (n : ℕ) : Ideal Equation :=
  RingHom.ker (coordinateProjection n).toRingHom

private instance (n : ℕ) : (coordinatePrime n).IsPrime :=
  RingHom.ker_isPrime _

private lemma coordinatePrime_lt {n : ℕ} (hn : n < 5) :
    coordinatePrime n < coordinatePrime (n + 1) := by
  have hc : (coordinateProjection (n + 1)).comp (coordinateProjection n) =
      coordinateProjection (n + 1) := by
    ext i
    by_cases h : i.val < n
    · simp [coordinateProjection, h, show i.val ≤ n by omega]
    · simp [coordinateProjection, h]
  refine lt_of_le_of_ne (fun p hp => ?_) (fun he => ?_)
  · change coordinateProjection n p = 0 at hp
    change coordinateProjection (n + 1) p = 0
    simpa only [AlgHom.comp_apply, hp, map_zero] using (AlgHom.congr_fun hc p).symm
  · let i : Fin 5 := ⟨n, hn⟩
    have hi : X (R := ℂ) i ∈ coordinatePrime (n + 1) := by
      change coordinateProjection (n + 1) (X i) = 0
      simp [coordinateProjection, i]
    rw [← he] at hi
    change coordinateProjection n (X i) = 0 at hi
    simp [coordinateProjection, i] at hi

private lemma coordinatePrime_height (n : ℕ) (hn : n ≤ 5) :
    (n : ℕ∞) ≤ (coordinatePrime n).height := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.cast_succ]
    exact (add_le_add (ih (by omega)) (le_refl (1 : ℕ∞))).trans
      (Ideal.height_add_one_le_of_lt_of_isPrime (coordinatePrime_lt (n := n) (by omega)))

private lemma coordinatePrime_at_origin :
    coordinatePrime 5 = MvPolynomial.vanishingIdeal ℂ ({0} : Set Point) := by
  have he : coordinateProjection 5 =
      (IsScalarTower.toAlgHom ℂ ℂ Equation).comp (aeval (0 : Point)) := by
    ext i
    simp [coordinateProjection]
  ext p
  rw [MvPolynomial.mem_vanishingIdeal_singleton_iff]
  change coordinateProjection 5 p = 0 ↔ _
  rw [he]
  simp only [AlgHom.comp_apply]
  change C (aeval (0 : Point) p) = 0 ↔ _
  simp

/-- Three homogeneous equations of positive degree have a common projective zero. -/
private lemma common_zero (v : Fin 3 → Equation)
    (hv : ∀ i, ∃ n : ℕ, 0 < n ∧ (v i).IsHomogeneous n) :
    ∃ x : Point, x ≠ 0 ∧ ∀ i, aeval x (v i) = 0 := by
  classical
  by_contra h
  let I : Ideal Equation := Ideal.span (Set.range v)
  let P := MvPolynomial.vanishingIdeal ℂ ({0} : Set Point)
  have hs : MvPolynomial.zeroLocus ℂ I = ({0} : Set Point) := by
    rw [show I = Ideal.span (Set.range v) from rfl, MvPolynomial.zeroLocus_span]
    ext x
    simp only [Set.mem_ofPred_eq, Set.forall_mem_range, Set.mem_singleton_iff]
    constructor
    · intro hx
      by_contra hnx
      exact h ⟨x, hnx, hx⟩
    · rintro rfl i
      obtain ⟨n, hn, hi⟩ := hv i
      exact at_origin hi hn
  have hr : I.radical = P := by
    exact (MvPolynomial.vanishingIdeal_zeroLocus_eq_radical (K := ℂ) I).symm.trans
      (congrArg (MvPolynomial.vanishingIdeal ℂ) hs)
  have hm : P ∈ I.minimalPrimes := by
    rw [← Ideal.radical_minimalPrimes, hr]
    exact ⟨⟨inferInstance, le_rfl⟩, fun _ hh _ => hh.2⟩
  have hupper := Ideal.height_le_card_of_mem_minimalPrimes_span (Set.finite_range v) hm
  have hcard : (Set.range v).ncard ≤ 3 := by
    simpa [Set.image_univ] using
      (Set.ncard_image_le (f := v) (s := (Set.univ : Set (Fin 3))) (Set.toFinite _))
  have hlo := coordinatePrime_height 5 le_rfl
  rw [coordinatePrime_at_origin] at hlo
  have hupper' : P.height ≤ 3 := hupper.trans (by exact_mod_cast hcard)
  exact (by decide : ¬ (5 : ℕ∞) ≤ 3) (hlo.trans hupper')

private lemma common_zero_three (f g : Equation)
    (hf : f.IsHomogeneous 3) (hg : g.IsHomogeneous 2) :
    ∃ x : Point, x ≠ 0 ∧ eval x f = 0 ∧ eval x g = 0 ∧ eval x fermat = 0 := by
  let v : Fin 3 → Equation := ![f, g, fermat]
  obtain ⟨x, hx, he⟩ := common_zero v (by
    intro i
    fin_cases i
    · exact ⟨3, by decide, hf⟩
    · exact ⟨2, by decide, hg⟩
    · exact ⟨5, by decide, fermat_homogeneous⟩)
  exact ⟨x, hx, he 0, he 1, he 2⟩

private lemma central_equation (f g w : Equation) : fiber f g w 0 = f * g := by
  simp [fiber]

private lemma central_singular_iff {f g w : Equation}
    (hsf : SmoothEquation f) (hsg : SmoothEquation g) (x : Point) (hx : x ≠ 0) :
    CentralSingular f g w x ↔ eval x f = 0 ∧ eval x g = 0 ∧ eval x w = 0 := by
  simp only [CentralSingular, central_equation, pderiv_mul, map_mul, map_add, mul_eq_zero]
  constructor
  · rintro ⟨hf | hg, hd, hw⟩
    · refine ⟨hf, ?_, hw⟩
      obtain ⟨i, hi⟩ := hsf.2 x hx hf
      simpa [hf, hi] using hd i
    · refine ⟨?_, hg, hw⟩
      obtain ⟨i, hi⟩ := hsg.2 x hx hg
      simpa [hg, hi] using hd i
  · rintro ⟨hf, hg, hw⟩
    exact ⟨Or.inl hf, fun i => by simp [hf, hg], hw⟩

private lemma fiber_nonzero {f g : Equation} (hf : f ≠ 0) (hg : g ≠ 0)
    {x : Point} (hx : x ≠ 0) (hxf : eval x f = 0) (hxg : eval x g = 0) (t : ℂ) :
    fiber f g fermat t ≠ 0 := by
  by_cases ht : t = 0
  · simpa [ht, central_equation] using mul_ne_zero hf hg
  · obtain ⟨i, hi⟩ := fermat_gradient hx
    intro he
    have hd := congrArg (fun p : Equation => eval x (pderiv i p)) he
    simp [fiber, hxf, hxg, hi, ht] at hd

private abbrev Exponent := Fin 5 →₀ ℕ
private abbrev Degree16 := {d : Exponent // d.degree = 16}

private lemma large_exponent (d : Degree16) : ∃ i : Fin 5, 4 ≤ d.val i := by
  by_contra! nh
  have h := Finset.sum_le_sum (s := Finset.univ) (g := fun _ : Fin 5 => 3)
    (fun i _ => show d.val i ≤ 3 by have := nh i; omega)
  rw [← Finsupp.degree_eq_sum, d.property] at h
  norm_num at h

private lemma pderiv_homogeneous {h : Equation} (hh : h.IsHomogeneous 5) (i : Fin 5) :
    (pderiv i h).IsHomogeneous 4 := by
  intro d hd
  have hcoef := hh (left_ne_zero_of_mul (coeff_pderiv h d ▸ hd))
  have hw : Finsupp.degree = Finsupp.weight (1 : Fin 5 → ℕ) := by
    simpa only [Pi.one_def] using (Finsupp.degree_eq_weight_one (σ := Fin 5) (R := ℕ))
  rw [← hw, map_add, Finsupp.degree_single] at hcoef
  rw [← hw]
  omega

private lemma eval_homogeneous [Fintype Degree16] (x : Point) {p : Equation}
    (hp : p.IsHomogeneous 16) :
    eval x p = ∑ d : Degree16, coeff d.val p * eval x (monomial d.val 1) := by
  classical
  calc
    eval x p = ∑ d ∈ p.support, eval x (monomial d (coeff d p)) := by
      conv_lhs => rw [p.as_sum, map_sum]
    _ = ∑ d ∈ (Finset.univ : Finset Degree16).filter (fun d => d.val ∈ p.support),
        coeff d.val p * eval x (monomial d.val 1) := by
      apply Finset.sum_bij (fun d hd => ⟨d, by simpa [Finsupp.degree_apply] using (hp.degree_eq_sum_deg_support hd).symm⟩)
      · intro d hd
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hd⟩
      · intro a ha b hb hab
        exact congrArg Subtype.val hab
      · intro d hd
        have hs := (Finset.mem_filter.mp hd).2
        exact ⟨d.val, hs, Subtype.ext rfl⟩
      · intro d hd
        simp [eval_monomial]
    _ = _ := by
      rw [Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro d _
      by_cases hd : d.val ∈ p.support
      · simp [hd]
      · simp [hd, notMem_support_iff.mp hd]

private lemma mul_monomial_factor (d : Degree16) (i : Fin 5) (hi : 4 ≤ d.val i) :
    (C ((5 : ℂ)⁻¹) * monomial (d.val - Finsupp.single i 4) 1) *
      (C 5 * X i ^ 4) = monomial d.val 1 := by
  have hle : Finsupp.single i 4 ≤ d.val := Finsupp.single_le_iff.mpr hi
  rw [mul_mul_mul_comm, ← map_mul, inv_mul_cancel₀ (by norm_num : (5 : ℂ) ≠ 0),
    map_one, one_mul, X_pow_eq_monomial, monomial_mul, tsub_add_cancel_of_le hle, one_mul]

/-- A characteristic polynomial bounds the exceptional parameters of the pencil. -/
private lemma finite_singular_fibers (h : Equation) (hh : h.IsHomogeneous 5)
    (hn : ∀ t : ℂ, h + C t * fermat ≠ 0) :
    {t : ℂ | ¬ SmoothEquation (h + C t * fermat)}.Finite := by
  classical
  let : Fintype Degree16 := (Finsupp.finite_of_degree_eq 16).fintype
  choose i hi using large_exponent
  let b (d : Degree16) : Equation :=
    C ((5 : ℂ)⁻¹) * monomial (d.val - Finsupp.single (i d) 4) 1
  let row (d : Degree16) : Equation := -(b d * pderiv (i d) h)
  have hrow (d : Degree16) : (row d).IsHomogeneous 16 := by
    have hd₁ : Finsupp.single (i d) 4 ≤ d.val := Finsupp.single_le_iff.mpr (hi d)
    have hd₂ : (d.val - Finsupp.single (i d) 4).degree = 12 := by
      have he := congrArg Finsupp.degree (tsub_add_cancel_of_le hd₁)
      rw [map_add, Finsupp.degree_single, d.property] at he
      omega
    exact (((isHomogeneous_monomial 1 hd₂).C_mul _).mul (pderiv_homogeneous hh _)).neg
  let M : Matrix Degree16 Degree16 ℂ := fun d e => coeff e.val (row d)
  apply (Polynomial.finite_setOfPred_isRoot M.charpoly_monic.ne_zero).subset
  intro t ht
  have hex : ∃ x : Point, x ≠ 0 ∧ ∀ j : Fin 5, eval x (pderiv j (h + C t * fermat)) = 0 := by
    by_contra! he
    exact ht ⟨hn t, fun x hx _ => he x hx⟩
  obtain ⟨x, hx, he⟩ := hex
  let u (d : Degree16) : ℂ := eval x (monomial d.val 1)
  have hu : u ≠ 0 := by
    obtain ⟨j, hj⟩ := Function.ne_iff.mp hx
    let d : Degree16 := ⟨Finsupp.single j 16, Finsupp.degree_single j 16⟩
    intro hu
    have hz : u d = 0 := congrFun hu d
    rw [show u d = x j ^ 16 by simp [u, d, ← X_pow_eq_monomial]] at hz
    exact pow_ne_zero _ hj hz
  have heig : (Matrix.scalar Degree16 t - M) *ᵥ u = 0 := by
    rw [Matrix.sub_mulVec]
    apply sub_eq_zero.mpr
    funext d
    have hM : (M *ᵥ u) d = eval x (row d) := by
      rw [eval_homogeneous x (hrow d)]
      rfl
    have hs : (Matrix.scalar Degree16 t *ᵥ u) d = t * u d := by
      simp [Matrix.scalar_apply, Matrix.mulVec, dotProduct, Matrix.diagonal_apply]
    rw [hM, hs]
    have hg := he (i d)
    rw [map_add, pderiv_C_mul, deriv_fermat, map_add, map_mul, eval_C] at hg
    simp only [row, map_neg, map_mul]
    rw [eq_neg_of_add_eq_zero_left hg, mul_neg, neg_neg, mul_left_comm, ← map_mul,
      mul_monomial_factor d (i d) (hi d)]
  change M.charpoly.eval t = 0
  rw [Matrix.eval_charpoly]
  by_contra hdet
  exact hu (Matrix.eq_zero_of_mulVec_eq_zero hdet heig)

private abbrev FamilyEquation := MvPolynomial (Fin 5) (Polynomial ℂ)

private lemma specialize_total (f g w : Equation) (t : ℂ) :
    map (Polynomial.evalRingHom t) (totalEquation f g w) = fiber f g w t := by
  have he : (Polynomial.evalRingHom t).comp (Polynomial.C : ℂ →+* Polynomial ℂ) =
      RingHom.id ℂ := by ext z; simp
  simp [totalEquation, fiber, MvPolynomial.map_map, he, MvPolynomial.map_id]

private lemma scalar_dvd_of_specializes_zero (t : ℂ) (p : FamilyEquation)
    (hp : map (Polynomial.evalRingHom t) p = 0) :
    C (Polynomial.X - Polynomial.C t) ∣ p := by
  conv_rhs => rw [p.as_sum]
  apply Finset.dvd_sum
  intro d _
  have h : (p.coeff d).eval t = 0 := by
    simpa [coeff_map] using congrArg (coeff d) hp
  obtain ⟨q, hq⟩ := Polynomial.dvd_iff_isRoot.mpr h
  exact ⟨monomial d q, by rw [C_mul_monomial, ← hq]⟩

private lemma pencil_flat (f g w : Equation) (hn : ∀ t : ℂ, fiber f g w t ≠ 0) :
    Module.Flat (Polynomial ℂ) (FamilyEquation ⧸ Ideal.span {totalEquation f g w}) := by
  let P := totalEquation f g w
  let I : Ideal FamilyEquation := Ideal.span {P}
  let Q := FamilyEquation ⧸ I
  have hlinear (t : ℂ) (z : Q) (hz : (Polynomial.X - Polynomial.C t) • z = 0) : z = 0 := by
    obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective z
    have hz' : C (Polynomial.X - Polynomial.C t) * p ∈ I := by
      apply (Ideal.Quotient.eq_zero_iff_mem).mp
      change Ideal.Quotient.mkₐ (Polynomial ℂ) I
        (C (Polynomial.X - Polynomial.C t) * p) = 0
      rw [← smul_eq_C_mul, map_smul]
      exact hz
    obtain ⟨q, hq⟩ := Ideal.mem_span_singleton.mp hz'
    have hs : map (Polynomial.evalRingHom t) q = 0 := by
      have he := congrArg (map (σ := Fin 5) (Polynomial.evalRingHom t)) hq
      have hP : map (Polynomial.evalRingHom t) P = fiber f g w t :=
        specialize_total f g w t
      simpa [hP, hn, map_mul] using he
    obtain ⟨r, hr⟩ := scalar_dvd_of_specializes_zero t q hs
    have hc : C (R := Polynomial ℂ) (σ := Fin 5)
        (Polynomial.X - Polynomial.C t) ≠ 0 :=
      C_eq_zero.not.mpr (Polynomial.X_sub_C_ne_zero t)
    have hp : p = P * r := by
      rw [hr, mul_left_comm] at hq
      exact mul_left_cancel₀ hc hq
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton.mpr ⟨r, hp⟩)
  have hregular (a : Polynomial ℂ) : a ≠ 0 → ∀ z : Q, a • z = 0 → z = 0 := by
    induction a using UniqueFactorizationMonoid.induction_on_prime with
    | h₁ => simp
    | h₂ a ha =>
      intro _ z hz
      obtain ⟨u, rfl⟩ := ha
      have he := congrArg (fun y : Q => ((↑u⁻¹ : Polynomial ℂ)) • y) hz
      simpa only [← mul_smul, Units.inv_mul, one_smul, smul_zero] using he
    | h₃ a p ha hp ih =>
      intro _ z hz
      apply ih ha
      obtain ⟨t, ht⟩ := IsAlgClosed.exists_root p
        (Polynomial.degree_pos_of_ne_zero_of_nonunit hp.ne_zero hp.not_isUnit).ne'
      have has := (Polynomial.irreducible_X_sub_C t).associated_of_dvd hp.irreducible
        (Polynomial.dvd_iff_isRoot.mpr ht)
      obtain ⟨u, hu⟩ := has
      apply hlinear t (a • z)
      have he := congrArg (fun y : Q => (↑u⁻¹ : Polynomial ℂ) • y) hz
      have hunit : (↑u⁻¹ : Polynomial ℂ) * p = Polynomial.X - Polynomial.C t := by
        calc
          _ = (Polynomial.X - Polynomial.C t) * ((↑u⁻¹ : Polynomial ℂ) * ↑u) := by
            rw [← hu, mul_left_comm]
          _ = _ := by simp
      rw [mul_smul p a z, ← mul_smul, hunit, smul_zero] at he
      exact he
  apply (Module.Flat.flat_iff_torsion_eq_bot_of_isBezout).mpr
  rw [eq_bot_iff]
  intro z hz
  obtain ⟨a, ha⟩ := (Submodule.mem_torsion_iff z).mp hz
  exact hregular a (mem_nonZeroDivisors_iff_ne_zero.mp a.property) z ha

end

end OMA.P_mo_262240

open OMA.S_mo_262240 OMA.P_mo_262240 MvPolynomial in
theorem OMA.solution : type_of% @OMA.S_mo_262240.main := by
  intro f g hf hg hsf hsg _
  obtain ⟨x, hx, hxf, hxg, hxw⟩ := common_zero_three f g hf hg
  have hn := fiber_nonzero hsf.1 hsg.1 hx hxf hxg
  refine ⟨fermat, fermat_homogeneous, fermat_smooth, pencil_flat f g fermat hn, ?_,
    ?_, ?_, central_singular_iff hsf hsg, ⟨x, hx, ?_⟩⟩
  · exact fun t => ⟨(hf.mul hg).add (fermat_homogeneous.C_mul t), hn t⟩
  · intro x _
    simp [central_equation, mul_eq_zero]
  · exact finite_singular_fibers (f * g) (hf.mul hg) hn
  · exact (central_singular_iff hsf hsg x hx).mpr ⟨hxf, hxg, hxw⟩
