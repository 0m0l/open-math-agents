import OMAReductions.R_Bugeaud32_adamczewski_faverjon_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1
import Mathlib

-- Credit: @bigdegenenergy

/-!
Specialization near the origin. Choose a maximal subfamily `J` of the series that is
algebraically independent over the polynomials. Every other series satisfies a nonzero
polynomial equation over `J`. All coefficients are convergent power series, so a nonzero
coefficient has no zero in a punctured neighbourhood of the origin. Hence the equation
specializes to a nonzero equation at every small nonzero rational point.
-/

namespace OMA.P_Bugeaud32_adamczewski_faverjon_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1

open Filter
open scoped Topology Cardinal

private noncomputable abbrev K := algebraicClosure ℚ ℂ
private abbrev PS (ι : Type) := MvPowerSeries ι K
private abbrev RationalFunctions (ι : Type) := FractionRing (MvPolynomial ι K)

private noncomputable instance ratAlg (ι : Type) :
    Algebra (RationalFunctions ι) (FractionRing (PS ι)) :=
  let g := (algebraMap (PS ι) (FractionRing (PS ι))).comp
    (MvPolynomial.coeToMvPowerSeries.ringHom (σ := ι) (R := K))
  (IsFractionRing.lift (g := g)
    ((IsFractionRing.injective (PS ι) (FractionRing (PS ι))).comp
      (MvPolynomial.coe_injective ι K))).toAlgebra

private noncomputable def functionDegree {ι η : Type} (f : η → PS ι) : Cardinal :=
  Algebra.trdeg (RationalFunctions ι)
    (IntermediateField.adjoin (RationalFunctions ι)
      (Set.range (fun t => algebraMap (PS ι) (FractionRing (PS ι)) (f t))))

private noncomputable def valueDegree {η : Type} (v : η → ℂ) : Cardinal :=
  Algebra.trdeg K (IntermediateField.adjoin K (Set.range v))

private noncomputable def coeffSeries (a : ℕ → ℕ) : PS Unit :=
  fun d => (a (d ()) : K)

/- ### Algebra -/

/-- A maximal independent subfamily. -/
private theorem exists_J {A F E : Type} [CommRing A] [IsDomain A] [Field F] [Algebra A F]
    [IsFractionRing A F] [Field E] [Algebra A E] [Algebra F E] [IsScalarTower A F E]
    {m : ℕ} (φ : Fin m → E) :
    ∃ J : Set (Fin m), #J ≤ Algebra.trdeg F (IntermediateField.adjoin F (Set.range φ)) ∧
      ∀ j, j ∉ J → IsAlgebraic (Algebra.adjoin A (φ '' J)) (φ j) := by
  have hinj : Function.Injective (algebraMap A E) := by
    rw [IsScalarTower.algebraMap_eq A F E]
    exact (algebraMap F E).injective.comp (IsFractionRing.injective A F)
  have hne : ({J : Set (Fin m) | AlgebraicIndepOn A φ J}).Nonempty := by
    refine ⟨∅, ?_⟩
    exact algebraicIndependent_empty_type_iff.2 hinj
  obtain ⟨J, hJ⟩ := (Set.toFinite {J : Set (Fin m) | AlgebraicIndepOn A φ J}).exists_maximal hne
  refine ⟨J, ?_, ?_⟩
  · have h1 : AlgebraicIndependent A (fun i : J => φ i) := hJ.prop
    have : Algebra.IsAlgebraic A F := IsLocalization.isAlgebraic F (nonZeroDivisors A)
    have h2 : AlgebraicIndependent F (fun i : J => φ i) := h1.extendScalars F
    let N := IntermediateField.adjoin F (Set.range φ)
    let u : J → N := fun i => ⟨φ i, IntermediateField.subset_adjoin F _ ⟨i, rfl⟩⟩
    have h3 : AlgebraicIndependent F u := AlgebraicIndependent.of_comp N.val h2
    exact h3.cardinalMk_le_trdeg
  · intro j hj
    by_contra hcon
    have h4 : AlgebraicIndepOn A φ (insert j J) :=
      (AlgebraicIndepOn.insert_iff hj).2 ⟨hJ.prop, hcon⟩
    exact hj (hJ.le_of_ge h4 (Set.subset_insert j J) (Set.mem_insert j J))

/-- Lift an algebraic equation to polynomial coefficients. -/
private theorem lift_poly {A E η : Type} [CommRing A] [Field E] [Algebra A E]
    (φ : η → E) (J : Set η) (y : E) (h : IsAlgebraic (Algebra.adjoin A (φ '' J)) y) :
    ∃ P : Polynomial (MvPolynomial J A),
      (∃ k, MvPolynomial.aeval (fun i : J => φ i) (P.coeff k) ≠ 0) ∧
      P.eval₂ (MvPolynomial.aeval (fun i : J => φ i) : MvPolynomial J A →ₐ[A] E).toRingHom y
        = 0 := by
  obtain ⟨p, hp0, hp⟩ := h
  let f : MvPolynomial J A →ₐ[A] Algebra.adjoin A (φ '' J) :=
    MvPolynomial.aeval (fun i => ⟨φ i, Algebra.subset_adjoin ⟨i, i.2, rfl⟩⟩)
  have hf : (Algebra.adjoin A (φ '' J)).val.comp f =
      (MvPolynomial.aeval (fun i : J => φ i) : MvPolynomial J A →ₐ[A] E) := by
    apply MvPolynomial.algHom_ext
    intro i
    simp [f]
  have hfs : Function.Surjective f := by
    rintro ⟨c, hc⟩
    have hc' := hc
    rw [Set.image_eq_range, Algebra.adjoin_range_eq_range_aeval] at hc'
    obtain ⟨q, hq⟩ := hc'
    refine ⟨q, Subtype.ext ?_⟩
    have := DFunLike.congr_fun hf q
    exact this.trans hq
  obtain ⟨P, rfl⟩ := Polynomial.map_surjective f.toRingHom hfs p
  refine ⟨P, ?_, ?_⟩
  · by_contra hcon
    push Not at hcon
    apply hp0
    ext k
    have h1 := hcon k
    rw [← hf] at h1
    simpa [Polynomial.coeff_map] using h1
  · rw [Polynomial.aeval_def, Polynomial.eval₂_map] at hp
    rw [← hf]
    exact hp

/-- Transcendence degree bound from algebraic generators. -/
private theorem trdeg_le {k Ω η : Type} [Field k] [Field Ω] [Algebra k Ω] (v : η → Ω)
    (J : Set η) (h : ∀ j, IsAlgebraic (Algebra.adjoin k (v '' J)) (v j)) :
    Algebra.trdeg k (IntermediateField.adjoin k (Set.range v)) ≤ #J := by
  let N := IntermediateField.adjoin k (Set.range v)
  let u : η → N := fun i => ⟨v i, IntermediateField.subset_adjoin k _ ⟨i, rfl⟩⟩
  have hall : ∀ y ∈ N, IsAlgebraic (Algebra.adjoin k (v '' J)) y := by
    intro y hy
    induction hy using IntermediateField.adjoin_induction with
    | mem x hx => obtain ⟨j, rfl⟩ := hx; exact h j
    | algebraMap x =>
      exact isAlgebraic_algebraMap (algebraMap k (Algebra.adjoin k (v '' J)) x)
    | add x y _ _ hx hy => exact hx.add hy
    | inv x _ hx => exact hx.inv
    | mul x y _ _ hx hy => exact hx.mul hy
  have hmem : ∀ x ∈ Algebra.adjoin k (u '' J), (x : Ω) ∈ Algebra.adjoin k (v '' J) := by
    intro x hx
    have h1 : N.val x ∈ (Algebra.adjoin k (u '' J)).map N.val := ⟨x, hx, rfl⟩
    rw [AlgHom.map_adjoin, ← Set.image_comp] at h1
    exact h1
  have hmem' : ∀ x ∈ Algebra.adjoin k (v '' J), ∃ y ∈ Algebra.adjoin k (u '' J),
      (y : Ω) = x := by
    intro x hx
    have h1 : x ∈ (Algebra.adjoin k (u '' J)).map N.val := by
      rw [AlgHom.map_adjoin, ← Set.image_comp]
      exact hx
    obtain ⟨y, hy, hxy⟩ := h1
    exact ⟨y, hy, hxy⟩
  let f : Algebra.adjoin k (u '' J) →+* Algebra.adjoin k (v '' J) :=
    { toFun := fun x => ⟨((x : N) : Ω), hmem x x.2⟩
      map_one' := rfl
      map_mul' := fun _ _ => rfl
      map_zero' := rfl
      map_add' := fun _ _ => rfl }
  have hfs : Function.Surjective f := by
    rintro ⟨x, hx⟩
    obtain ⟨y, hy, hxy⟩ := hmem' x hx
    exact ⟨⟨y, hy⟩, Subtype.ext hxy⟩
  have : Algebra.IsAlgebraic (Algebra.adjoin k (u '' J)) N := ⟨fun y =>
    IsAlgebraic.of_ringHom_of_comp_eq (S := Algebra.adjoin k (v '' J)) (B := Ω)
      f (N.val : N →+* Ω) (hall y y.2) hfs N.val.injective (by ext x; rfl)⟩
  exact (Algebra.IsAlgebraic.trdeg_le_cardinalMk k (u '' J)).trans Cardinal.mk_image_le

/- ### Convergent power series -/

private noncomputable def term (s : PowerSeries K) (z : ℂ) (n : ℕ) : ℂ :=
  algebraMap K ℂ (PowerSeries.coeff n s) * z ^ n

private def Rep (s : PowerSeries K) (g : ℂ → ℂ) : Prop :=
  ∀ᶠ z in 𝓝 (0 : ℂ), Summable (fun n => ‖term s z n‖) ∧ g z = ∑' n, term s z n

private theorem Rep.add {s t : PowerSeries K} {g h : ℂ → ℂ} (hs : Rep s g) (ht : Rep t h) :
    Rep (s + t) (fun z => g z + h z) := by
  filter_upwards [hs, ht] with z h1 h2
  have he : term (s + t) z = fun n => term s z n + term t z n := by
    funext n
    simp only [term, map_add, add_mul]
  rw [he]
  refine ⟨(h1.1.add h2.1).of_nonneg_of_le (fun _ => norm_nonneg _)
    (fun _ => norm_add_le _ _), ?_⟩
  rw [h1.2, h2.2]
  exact (h1.1.of_norm.tsum_add h2.1.of_norm).symm

private theorem Rep.mul {s t : PowerSeries K} {g h : ℂ → ℂ} (hs : Rep s g) (ht : Rep t h) :
    Rep (s * t) (fun z => g z * h z) := by
  filter_upwards [hs, ht] with z h1 h2
  have he : term (s * t) z =
      fun n => ∑ kl ∈ Finset.HasAntidiagonal.antidiagonal n, term s z kl.1 * term t z kl.2 := by
    funext n
    simp only [term]
    rw [PowerSeries.coeff_mul, map_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun kl hkl => ?_
    rw [← Finset.HasAntidiagonal.mem_antidiagonal.1 hkl, map_mul, pow_add]
    ring
  rw [he]
  refine ⟨summable_norm_sum_mul_antidiagonal_of_summable_norm h1.1 h2.1, ?_⟩
  rw [h1.2, h2.2]
  exact tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm h1.1 h2.1

private theorem Rep.C (c : K) : Rep (PowerSeries.C c) (fun _ => algebraMap K ℂ c) := by
  refine Eventually.of_forall fun z => ?_
  have hz : ∀ n, n ≠ 0 → term (PowerSeries.C c) z n = 0 := by
    intro n hn
    simp only [term]
    rw [PowerSeries.coeff_C, if_neg hn, map_zero, zero_mul]
  constructor
  · refine (hasSum_single 0 fun n hn => ?_).summable
    rw [hz n hn, norm_zero]
  · rw [tsum_eq_single 0 hz]
    simp only [term]
    rw [PowerSeries.coeff_C, if_pos rfl, pow_zero, mul_one]

private theorem Rep.X : Rep PowerSeries.X (fun z => z) := by
  refine Eventually.of_forall fun z => ?_
  have hz : ∀ n, n ≠ 1 → term PowerSeries.X z n = 0 := by
    intro n hn
    simp only [term]
    rw [PowerSeries.coeff_X, if_neg hn, map_zero, zero_mul]
  constructor
  · refine (hasSum_single 1 fun n hn => ?_).summable
    rw [hz n hn, norm_zero]
  · rw [tsum_eq_single 1 hz]
    simp only [term]
    rw [PowerSeries.coeff_X, if_pos rfl, pow_one, map_one, one_mul]

private theorem Rep.zero {g : ℂ → ℂ} (h : Rep 0 g) : ∀ᶠ z in 𝓝 (0 : ℂ), g z = 0 := by
  filter_upwards [h] with z hz
  rw [hz.2]
  simp [term]

private theorem Rep.ne_zero {s : PowerSeries K} {g : ℂ → ℂ} (h : Rep s g) (hs : s ≠ 0) :
    ∀ᶠ z in 𝓝[≠] (0 : ℂ), g z ≠ 0 := by
  obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff.1 h
  let c : ℕ → ℂ := fun n => algebraMap K ℂ (PowerSeries.coeff n s)
  let p := FormalMultilinearSeries.ofScalars ℂ c
  let r' : NNReal := ⟨r / 2, by positivity⟩
  have hr' : (r' : ℝ) = r / 2 := rfl
  have hp : HasFPowerSeriesOnBall g p 0 r' := by
    refine ⟨?_, ?_, ?_⟩
    · apply FormalMultilinearSeries.le_radius_of_summable_norm
      have h1 := (hball (y := ((r / 2 : ℝ) : ℂ)) (by
        rw [dist_zero_right, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity)]
        linarith)).1
      refine h1.congr fun n => ?_
      rw [FormalMultilinearSeries.ofScalars_norm, hr']
      simp only [term, c]
      rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity)]
    · have : (0 : NNReal) < r' := by
        rw [← NNReal.coe_pos, hr']; positivity
      exact_mod_cast this
    · intro y hy
      have hy' : dist y 0 < r := by
        rw [Metric.mem_eball, edist_nndist, ENNReal.coe_lt_coe, ← NNReal.coe_lt_coe] at hy
        rw [coe_nndist, hr'] at hy
        linarith
      have h1 := hball hy'
      rw [zero_add, h1.2]
      have h2 := h1.1.of_norm.hasSum
      refine h2.congr_fun ?_ |> fun h => h
      intro n
      rw [FormalMultilinearSeries.ofScalars_apply_eq]
      simp [term, c]
  refine HasFPowerSeriesAt.locally_ne_zero ⟨_, hp⟩ fun hp0 => hs ?_
  have hc : c = 0 := (FormalMultilinearSeries.ofScalars_series_eq_zero ℂ).1 hp0
  ext n
  have h3 : algebraMap K ℂ (PowerSeries.coeff n s) = 0 := congrFun hc n
  rw [map_zero]
  exact congrArg Subtype.val ((map_eq_zero (algebraMap K ℂ)).1 h3)

private theorem Rep.series {B : ℕ} (a : ℕ → ℕ) (ha : ∀ n, a n ≤ B) :
    Rep (coeffSeries a) (fun z => ∑' n : ℕ, (a n : ℂ) * z ^ n) := by
  filter_upwards [Metric.ball_mem_nhds (0 : ℂ) one_pos] with z hz
  have he : term (coeffSeries a) z = fun n => (a n : ℂ) * z ^ n := by
    funext n
    have : PowerSeries.coeff n (coeffSeries a) = (a n : K) := by
      change ((a ((Finsupp.single () n) ()) : ℕ) : K) = _
      rw [Finsupp.single_eq_same]
    simp only [term]
    rw [this, map_natCast]
  rw [he]
  refine ⟨?_, rfl⟩
  have hz' : ‖z‖ < 1 := by simpa using hz
  refine ((summable_geometric_of_lt_one (norm_nonneg z) hz').mul_left (B : ℝ)).of_nonneg_of_le
    (fun _ => norm_nonneg _) fun n => ?_
  rw [norm_mul, norm_pow, Complex.norm_natCast]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast ha n) (by positivity)

/- ### Specialization of polynomials -/

private noncomputable def evA (z : ℂ) : MvPolynomial Unit K →+* ℂ :=
  MvPolynomial.eval₂Hom (algebraMap K ℂ) (fun _ => z)

private theorem rep_A (p : MvPolynomial Unit K) :
    Rep (p : MvPowerSeries Unit K) (fun z => evA z p) := by
  induction p using MvPolynomial.induction_on with
  | C c =>
    have h := Rep.C c
    simp only [evA, MvPolynomial.coe_eval₂Hom, MvPolynomial.eval₂_C]
    rw [MvPolynomial.coe_C]
    exact h
  | add p q hp hq =>
    simp only [map_add]
    rw [MvPolynomial.coe_add]
    exact hp.add hq
  | mul_X p i hp =>
    have h := hp.mul Rep.X
    simp only [map_mul]
    rw [MvPolynomial.coe_mul, MvPolynomial.coe_X]
    have hX : ∀ z, evA z (MvPolynomial.X i) = z := fun z => by simp [evA]
    simp only [hX]
    exact h

private noncomputable def evB {J : Type} (z : ℂ) (w : J → ℂ) :
    MvPolynomial J (MvPolynomial Unit K) →+* ℂ :=
  MvPolynomial.eval₂Hom (evA z) w

private noncomputable def σB {J : Type} (f : J → PS Unit) :
    MvPolynomial J (MvPolynomial Unit K) →+* PS Unit :=
  MvPolynomial.eval₂Hom (MvPolynomial.coeToMvPowerSeries.ringHom (σ := Unit) (R := K)) f

private theorem rep_B {J : Type} (f : J → PS Unit) (G : J → ℂ → ℂ) (hf : ∀ i, Rep (f i) (G i))
    (p : MvPolynomial J (MvPolynomial Unit K)) :
    Rep (σB f p) (fun z => evB z (fun i => G i z) p) := by
  induction p using MvPolynomial.induction_on with
  | C c =>
    have h := rep_A c
    simp only [evB, σB, MvPolynomial.coe_eval₂Hom, MvPolynomial.eval₂_C]
    exact h
  | add p q hp hq =>
    simp only [map_add]
    exact hp.add hq
  | mul_X p i hp =>
    have h := hp.mul (hf i)
    simp only [map_mul]
    have hX : ∀ z, evB z (fun i => G i z) (MvPolynomial.X i) = G i z := fun z => by simp [evB]
    have hX' : σB f (MvPolynomial.X i) = f i := by simp [σB]
    simp only [hX, hX']
    exact h

private theorem rep_poly {J : Type} (f : J → PS Unit) (G : J → ℂ → ℂ)
    (hf : ∀ i, Rep (f i) (G i)) (s : PS Unit) (g : ℂ → ℂ) (hs : Rep s g)
    (P : Polynomial (MvPolynomial J (MvPolynomial Unit K))) :
    Rep (P.eval₂ (σB f) s) (fun z => P.eval₂ (evB z (fun i => G i z)) (g z)) := by
  induction P using Polynomial.induction_on with
  | C c =>
    simp only [Polynomial.eval₂_C]
    exact rep_B f G hf c
  | add p q hp hq =>
    simp only [Polynomial.eval₂_add]
    exact hp.add hq
  | monomial n c h =>
    have h' := h.mul hs
    simp only [pow_succ, ← mul_assoc, Polynomial.eval₂_mul_X]
    exact h'

/-- At a rational point the specialized equation is defined over the values. -/
private theorem alg_value {η : Type} (J : Set η) (v : η → ℂ) (x : ℚ) (y : ℂ)
    (P : Polynomial (MvPolynomial J (MvPolynomial Unit K))) (k : ℕ)
    (hk : evB (x : ℂ) (fun i : J => v i) (P.coeff k) ≠ 0)
    (hP : P.eval₂ (evB (x : ℂ) (fun i : J => v i)) y = 0) :
    IsAlgebraic (Algebra.adjoin K (v '' J)) y := by
  let R := Algebra.adjoin K (v '' J)
  let h : MvPolynomial J (MvPolynomial Unit K) →+* R :=
    MvPolynomial.eval₂Hom
      (MvPolynomial.eval₂Hom (algebraMap K R) (fun _ => algebraMap K R (x : K)))
      (fun i => ⟨v i, Algebra.subset_adjoin ⟨i, i.2, rfl⟩⟩)
  have hh : (algebraMap R ℂ).comp h = evB (x : ℂ) (fun i : J => v i) := by
    apply MvPolynomial.ringHom_ext
    · intro c
      have : ((algebraMap R ℂ).comp
          (MvPolynomial.eval₂Hom (algebraMap K R) (fun _ : Unit => algebraMap K R (x : K)))) =
          evA (x : ℂ) := by
        apply MvPolynomial.ringHom_ext
        · intro c
          simp only [evA, RingHom.comp_apply, MvPolynomial.coe_eval₂Hom, MvPolynomial.eval₂_C]
          rfl
        · intro i
          simp only [evA, RingHom.comp_apply, MvPolynomial.coe_eval₂Hom, MvPolynomial.eval₂_X]
          rw [← IsScalarTower.algebraMap_apply K R ℂ, map_ratCast]
      have h2 := DFunLike.congr_fun this c
      simpa only [evB, h, RingHom.comp_apply, MvPolynomial.coe_eval₂Hom,
        MvPolynomial.eval₂_C] using h2
    · intro i
      simp only [evB, h, RingHom.comp_apply, MvPolynomial.coe_eval₂Hom, MvPolynomial.eval₂_X]
      rfl
  refine ⟨P.map h, ?_, ?_⟩
  · intro h0
    apply hk
    rw [← hh, RingHom.comp_apply, ← Polynomial.coeff_map, h0, Polynomial.coeff_zero, map_zero]
  · rw [Polynomial.aeval_def, Polynomial.eval₂_map, hh]
    exact hP

private noncomputable instance (priority := 10000) smulE :
    SMul (RationalFunctions Unit) (FractionRing (PS Unit)) := (ratAlg Unit).toSMul

private instance (priority := 10000) towerE : IsScalarTower (MvPolynomial Unit K) (RationalFunctions Unit)
    (FractionRing (PS Unit)) := by
  refine IsScalarTower.of_algebraMap_eq fun p => ?_
  have h1 : algebraMap (RationalFunctions Unit) (FractionRing (PS Unit))
      (algebraMap (MvPolynomial Unit K) (RationalFunctions Unit) p) =
      algebraMap (PS Unit) (FractionRing (PS Unit)) (p : MvPowerSeries Unit K) :=
    IsFractionRing.lift_algebraMap _ p
  rw [h1, IsScalarTower.algebraMap_apply (MvPolynomial Unit K) (PS Unit) (FractionRing (PS Unit)),
    MvPowerSeries.algebraMap_apply']
  congr 1

private theorem aeval_eq {J : Type} (f : J → PS Unit) :
    (MvPolynomial.aeval (fun i => algebraMap (PS Unit) (FractionRing (PS Unit)) (f i)) :
      MvPolynomial J (MvPolynomial Unit K) →ₐ[MvPolynomial Unit K] _).toRingHom =
    (algebraMap (PS Unit) (FractionRing (PS Unit))).comp (σB f) := by
  apply MvPolynomial.ringHom_ext
  · intro c
    have h1 : algebraMap (MvPolynomial Unit K) (FractionRing (PS Unit)) c =
        algebraMap (PS Unit) (FractionRing (PS Unit)) (c : MvPowerSeries Unit K) := by
      rw [IsScalarTower.algebraMap_apply (MvPolynomial Unit K) (PS Unit)
        (FractionRing (PS Unit)), MvPowerSeries.algebraMap_apply']
      congr 1
    simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, MvPolynomial.aeval_C,
      RingHom.comp_apply, σB, MvPolynomial.coe_eval₂Hom, MvPolynomial.eval₂_C]
    exact h1
  · intro i
    simp [σB]

private theorem main (m B : ℕ) (a : Fin m → ℕ → ℕ) (x : ℕ → ℚ)
    (ha : ∀ j n, a j n ≤ B) (hx : ∀ n, x n ≠ 0)
    (hlim : Tendsto (fun n => ((x n : ℚ) : ℝ)) atTop (𝓝 0)) :
    ∀ᶠ n in atTop, valueDegree (fun j => ∑' k : ℕ, (a j k : ℂ) * ((x n : ℚ) : ℂ) ^ k) ≤
      functionDegree (fun j => coeffSeries (a j)) := by
  let ψ := algebraMap (PS Unit) (FractionRing (PS Unit))
  have hψ : Function.Injective ψ := IsFractionRing.injective _ _
  let f : Fin m → PS Unit := fun j => coeffSeries (a j)
  let G : Fin m → ℂ → ℂ := fun j z => ∑' k : ℕ, (a j k : ℂ) * z ^ k
  have hG : ∀ j, Rep (f j) (G j) := fun j => Rep.series (a j) (ha j)
  obtain ⟨J, hJ, halg⟩ := exists_J (A := MvPolynomial Unit K) (F := RationalFunctions Unit)
    (fun j => ψ (f j))
  have key : ∀ j, ∀ᶠ z in 𝓝[≠] (0 : ℂ), j ∉ J →
      ∃ P : Polynomial (MvPolynomial J (MvPolynomial Unit K)), ∃ k,
        evB z (fun i : J => G i z) (P.coeff k) ≠ 0 ∧
        P.eval₂ (evB z (fun i : J => G i z)) (G j z) = 0 := by
    intro j
    by_cases hj : j ∈ J
    · exact Eventually.of_forall fun z h => absurd hj h
    obtain ⟨P, ⟨k, hk⟩, hP⟩ := lift_poly (fun j => ψ (f j)) J _ (halg j hj)
    have hE := aeval_eq (fun i : J => f i)
    have hk' : σB (fun i : J => f i) (P.coeff k) ≠ 0 := by
      intro h0
      apply hk
      have h1 := DFunLike.congr_fun hE (P.coeff k)
      rw [RingHom.comp_apply, h0, map_zero] at h1
      exact h1
    have hP' : P.eval₂ (σB (fun i : J => f i)) (f j) = 0 := by
      apply hψ
      rw [map_zero, Polynomial.hom_eval₂, ← hE]
      exact hP
    have e1 := (rep_B (fun i : J => f i) (fun i : J => G i) (fun i => hG i) (P.coeff k)).ne_zero hk'
    have e2 := rep_poly (fun i : J => f i) (fun i : J => G i) (fun i => hG i) (f j) (G j) (hG j) P
    rw [hP'] at e2
    filter_upwards [e1, e2.zero.filter_mono nhdsWithin_le_nhds] with z h1 h2 _
    exact ⟨P, k, h1, h2⟩
  have hlimC : Tendsto (fun n => ((x n : ℚ) : ℂ)) atTop (𝓝[≠] 0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, Eventually.of_forall fun n => ?_⟩
    · have h1 := (Complex.continuous_ofReal.tendsto 0).comp hlim
      rw [Complex.ofReal_zero] at h1
      refine h1.congr fun n => ?_
      simp
    · simpa using hx n
  filter_upwards [hlimC.eventually (eventually_all.2 key)] with n hn
  refine le_trans (trdeg_le _ J fun j => ?_) hJ
  by_cases hj : j ∈ J
  · exact isAlgebraic_algebraMap
      (⟨_, Algebra.subset_adjoin ⟨j, hj, rfl⟩⟩ : Algebra.adjoin K
        ((fun j => ∑' k : ℕ, (a j k : ℂ) * ((x n : ℚ) : ℂ) ^ k) '' J))
  · obtain ⟨P, k, h1, h2⟩ := hn j hj
    exact alg_value J (fun j => G j (x n : ℂ)) (x n) _ P k h1 h2

end OMA.P_Bugeaud32_adamczewski_faverjon_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1

theorem OMA.solution : OMA.R_Bugeaud32_adamczewski_faverjon_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.H1 :=
  OMA.P_Bugeaud32_adamczewski_faverjon_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1.main
