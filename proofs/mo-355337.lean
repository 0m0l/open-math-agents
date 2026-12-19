import OMAStatements.S_mo_355337

open OMA.S_mo_355337

noncomputable section

open Polynomial
open IntermediateField
open scoped IntermediateField algebraAdjoinAdjoin

namespace Mo355337.ConicField

/- The coordinates of the conic in ℂ(X) are fixed by complex conjugation
combined with X ↦ −X⁻¹. Its algebraic constants therefore have real images. -/
private abbrev T := RatFunc ℂ
private abbrev t : T := RatFunc.X
private def x : T := (t - t⁻¹) / 2
private def y : T := RatFunc.C Complex.I * ((t + t⁻¹) / 2)

private lemma swap_trans : Transcendental ℂ (-t⁻¹) := by
  intro h
  apply RatFunc.transcendental_X (K := ℂ)
  exact IsAlgebraic.inv_iff.mp (by simpa using h.neg)

private def swapPoly : ℂ[X] →+* T :=
  eval₂RingHom ((RatFunc.C : ℂ →+* T).comp (starRingEnd ℂ)) (-t⁻¹)

private lemma swapPoly_injective : Function.Injective swapPoly := by
  have he : swapPoly = (aeval (-t⁻¹)).toRingHom.comp (Polynomial.mapRingHom (starRingEnd ℂ)) := by
    ext z <;> simp [swapPoly]
  rw [he]
  exact (transcendental_iff_injective.mp swap_trans).comp
    (Polynomial.map_injective _ Complex.conjAe.injective)

private def swap : T →+* T :=
  RatFunc.liftRingHom swapPoly (nonZeroDivisors_le_comap_nonZeroDivisors_of_injective _ swapPoly_injective)

private lemma swap_C (z : ℂ) : swap (RatFunc.C z) = RatFunc.C (starRingEnd ℂ z) := by
  rw [← RatFunc.algebraMap_C, swap, RatFunc.liftRingHom_algebraMap]
  simp [swapPoly]

private lemma swap_t : swap t = -t⁻¹ := by
  change swap RatFunc.X = -t⁻¹
  rw [← RatFunc.algebraMap_X, swap, RatFunc.liftRingHom_algebraMap]
  simp [swapPoly]

private lemma swap_x : swap x = x := by
  simp [x, map_div₀, swap_t, map_ofNat]
  rw [inv_neg (a := t⁻¹), inv_inv t]
  ring

private lemma swap_y : swap y = y := by
  simp [y, map_div₀, swap_C, Complex.conj_I, swap_t, map_ofNat]
  rw [inv_neg (a := t⁻¹), inv_inv t]
  ring

private lemma t_ne : t ≠ 0 := RatFunc.X_ne_zero

private lemma conic : x ^ 2 + y ^ 2 + 1 = 0 := by
  have hI : (RatFunc.C Complex.I : T) ^ 2 = -1 := by
    rw [← map_pow, Complex.I_sq, map_neg, map_one]
  rw [y, mul_pow, hI, x]
  field_simp [t_ne]
  ring

def K : IntermediateField ℚ T := IntermediateField.adjoin ℚ {x, y}

instance : Algebra.EssFiniteType ℚ K :=
  IntermediateField.essFiniteType_iff.mpr (IntermediateField.fg_adjoin_of_finite (by simp))

def a : K := ⟨x, IntermediateField.subset_adjoin ℚ _ (by simp)⟩
def b : K := ⟨y, IntermediateField.subset_adjoin ℚ _ (by simp)⟩

lemma ab_conic : a ^ 2 + b ^ 2 + 1 = 0 := Subtype.ext conic

private lemma fixed (z : K) : swap z = (z : T) := by
  let f : T →ₐ[ℚ] T := swap.toRatAlgHom
  let E : IntermediateField ℚ T :=
    { swap.eqLocusField (RingHom.id T) with
      algebraMap_mem' := fun r => f.commutes r }
  have h : K ≤ E := by
    apply IntermediateField.adjoin_le_iff.mpr
    intro w hw
    rcases (show w = x ∨ w = y by simpa using hw) with rfl | rfl
    · exact swap_x
    · exact swap_y
  exact h z.property

private lemma isConst (z : T) (hz : IsAlgebraic ℂ z) : ∃ c : ℂ, RatFunc.C c = z := by
  have hp := minpoly.irreducible hz.isIntegral
  have hd := IsAlgClosed.degree_eq_one_of_irreducible ℂ hp
  have hq := minpoly.monic hz.isIntegral
  have he := minpoly.aeval ℂ z
  rw [eq_X_add_C_of_degree_eq_one hd, hq.leadingCoeff, C_1, one_mul, aeval_add,
    aeval_X, aeval_C, add_eq_zero_iff_eq_neg] at he
  exact ⟨-((minpoly ℂ z).coeff 0), by simpa using he.symm⟩

private lemma alg_complex {z : T} (h : IsAlgebraic ℚ z) : IsAlgebraic ℂ z := by
  obtain ⟨p, hp, hz⟩ := h
  refine ⟨p.map (algebraMap ℚ ℂ), Polynomial.map_ne_zero hp, ?_⟩
  change eval₂ (algebraMap ℂ T) z _ = 0
  rw [Polynomial.eval₂_map]
  have he : (algebraMap ℂ T).comp (algebraMap ℚ ℂ) = algebraMap ℚ T := Subsingleton.elim _ _
  rw [he]
  exact hz

private lemma realConst (z : K) (hz : IsAlgebraic ℚ z) :
    ∃ c : ℝ, RatFunc.C (c : ℂ) = (z : T) := by
  have hz' : IsAlgebraic ℂ (z : T) := alg_complex (hz.algHom K.val)
  obtain ⟨c, hc⟩ := isConst z hz'
  have hf := fixed z
  rw [← hc, swap_C] at hf
  have h := (RingHom.injective (RatFunc.C : ℂ →+* T)) hf
  exact ⟨c.re, by rw [Complex.conj_eq_iff_re.mp h, hc]⟩

lemma no_alg_conic (u v : K) (hu : IsAlgebraic ℚ u) (hv : IsAlgebraic ℚ v)
    (h : u ^ 2 + v ^ 2 + 1 = 0) : False := by
  obtain ⟨r, hr⟩ := realConst u hu
  obtain ⟨s, hs⟩ := realConst v hv
  have he := congrArg (fun q : K => (q : T)) h
  change (u : T) ^ 2 + (v : T) ^ 2 + 1 = 0 at he
  rw [← hr, ← hs, ← map_pow, ← map_pow, ← map_one RatFunc.C, ← map_add, ← map_add,
    ← map_zero RatFunc.C] at he
  have hc := (RingHom.injective (RatFunc.C : ℂ →+* T)) he
  have hr' : r ^ 2 + s ^ 2 + 1 = 0 := by exact_mod_cast hc
  nlinarith [sq_nonneg r, sq_nonneg s]

private lemma x_trans : Transcendental ℚ a := by
  intro h
  obtain ⟨c, hc⟩ := isConst x (alg_complex (h.algHom K.val))
  apply RatFunc.transcendental_X (K := ℂ)
  refine ⟨X ^ 2 - C (2 * c) * X - 1, ?_, ?_⟩
  · intro hn
    have := congrArg (fun p : ℂ[X] => p.coeff 2) hn
    simp [coeff_sub, coeff_X_pow, coeff_one] at this
  · simp only [map_sub, map_pow, aeval_X, map_mul, aeval_C, map_one]
    change t ^ 2 - RatFunc.C 2 * RatFunc.C c * t - 1 = 0
    rw [map_ofNat, hc, x]
    field_simp [t_ne]
    ring

private lemma hgen : IntermediateField.adjoin ℚ ({a, b} : Set K) = ⊤ := by
  let f : K →ₐ[ℚ] T := K.val.toRingHom.toRatAlgHom
  apply (IntermediateField.map_injective f).eq_iff.mp
  rw [IntermediateField.adjoin_map]
  have hi : f '' ({a, b} : Set K) = {x, y} := by
    rw [Set.image_insert_eq, Set.image_singleton]
    rfl
  rw [hi]
  ext z
  change z ∈ K ↔ ∃ k : K, k ∈ (⊤ : IntermediateField ℚ K) ∧ f k = z
  exact ⟨fun h => ⟨⟨z, h⟩, trivial, rfl⟩, by rintro ⟨k, _, rfl⟩; exact k.property⟩

lemma trdeg_K : Algebra.trdeg ℚ K = 1 := by
  let H := IntermediateField.adjoin ℚ ({a} : Set K)
  let aH : H := ⟨a, IntermediateField.subset_adjoin ℚ _ (by simp)⟩
  have hb : IsIntegral H b := by
    refine ⟨X ^ 2 + C (aH ^ 2 + 1), monic_X_pow_add_C _ (by decide), ?_⟩
    simp only [eval₂_add, eval₂_pow, eval₂_X, eval₂_C]
    change b ^ 2 + (a ^ 2 + 1) = 0
    linear_combination ab_conic
  have htop : IntermediateField.adjoin H ({b} : Set K) = ⊤ := by
    have hh := IntermediateField.adjoin_adjoin_left ℚ ({a} : Set K) ({b} : Set K)
    have hu : ({a} : Set K) ∪ {b} = {a, b} := by ext; simp [or_comm]
    rw [hu, hgen] at hh
    exact top_unique fun _ _ => hh.ge trivial
  have hAlg := IntermediateField.isAlgebraic_adjoin_simple hb
  change Algebra.IsAlgebraic H (IntermediateField.adjoin H ({b} : Set K)) at hAlg
  rw [htop] at hAlg
  let : Algebra.IsAlgebraic H K := (IntermediateField.topEquiv (F := H) (E := K)).isAlgebraic
  have : Algebra.IsAlgebraic (Algebra.adjoin ℚ ({a} : Set K)) K :=
    Algebra.IsAlgebraic.trans _ H K
  refine le_antisymm ?_ (Cardinal.one_le_iff_ne_zero.mpr ?_)
  · simpa using Algebra.IsAlgebraic.trdeg_le_cardinalMk ℚ ({a} : Set K)
  · intro h
    exact x_trans ((trdeg_eq_zero_iff.mp h).isAlgebraic a)

end Mo355337.ConicField


open AlgebraicGeometry CategoryTheory DirectSum
open scoped DirectSum

namespace Mo355337.FieldCharts

section Quotient

variable {R σ : Type} [CommRing R] [SetLike σ R] [AddSubgroupClass σ R] (G : ℕ → σ) [GradedRing G]
  (J : Ideal R) (hJ : J.IsHomogeneous G)

private def qgrade (n : ℕ) : AddSubgroup (R ⧸ J) :=
  (AddSubgroup.ofClass (G n)).map (Ideal.Quotient.mk J).toAddMonoidHom

private def qpart (n : ℕ) : G n →+ qgrade G J n :=
  { toFun := fun x => ⟨Ideal.Quotient.mk J x, ⟨x, x.property, rfl⟩⟩
    map_zero' := Subtype.ext (map_zero (Ideal.Quotient.mk J))
    map_add' := fun x y => Subtype.ext (map_add (Ideal.Quotient.mk J) (x : R) (y : R)) }

private def qsum : R →+ ⨁ n, qgrade G J n :=
  (DirectSum.map (qpart G J)).comp (decomposeAddEquiv G).toAddMonoidHom

include hJ in
private lemma qsum_zero (r : R) (hr : r ∈ J) : qsum G J r = 0 := by
  ext n
  exact Ideal.Quotient.eq_zero_iff_mem.mpr (hJ n hr)

private def qdecomp : (R ⧸ J) →+ ⨁ n, qgrade G J n :=
  QuotientAddGroup.lift J.toAddSubgroup (qsum G J) (fun r hr => qsum_zero G J hJ r hr)

private lemma qdecomp_mk (r : R) :
    qdecomp G J hJ (Ideal.Quotient.mk J r) = qsum G J r := rfl

private abbrev quotientGraded : GradedRing (qgrade G J) where
  one_mem := ⟨1, SetLike.one_mem_graded G, map_one (Ideal.Quotient.mk J)⟩
  mul_mem := by
    rintro i j _ _ ⟨x, hx, rfl⟩ ⟨y, hy, rfl⟩
    exact ⟨x * y, SetLike.mul_mem_graded hx hy, map_mul (Ideal.Quotient.mk J) _ _⟩
  toDecomposition := Decomposition.ofAddHom (qgrade G J) (qdecomp G J hJ) (by
    have hcomp : (DirectSum.coeAddMonoidHom (qgrade G J)).comp (DirectSum.map (qpart G J)) =
        (Ideal.Quotient.mk J).toAddMonoidHom.comp (DirectSum.coeAddMonoidHom G) := by
      ext n x
      simp [qpart]
    ext x
    obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective x
    change DirectSum.coeAddMonoidHom _ (qdecomp G J hJ (Ideal.Quotient.mk J r)) = _
    rw [qdecomp_mk]
    change ((DirectSum.coeAddMonoidHom _).comp (DirectSum.map (qpart G J))) (decompose G r) = _
    rw [hcomp]
    exact congrArg (Ideal.Quotient.mk J) ((decompose G).left_inv r)) (by
      apply DirectSum.addHom_ext
      intro n x
      obtain ⟨r, hr, he⟩ := x.property
      have hx : qpart G J n ⟨r, hr⟩ = x := Subtype.ext he
      simp only [AddMonoidHom.comp_apply, AddMonoidHom.id_apply, DirectSum.coeAddMonoidHom_of]
      rw [← hx]
      change qdecomp G J hJ (Ideal.Quotient.mk J r) = _
      rw [qdecomp_mk]
      change DirectSum.map (qpart G J) (decompose G r) = _
      have hr' : r ∈ G n := hr
      rw [DirectSum.decompose_of_mem G hr', DirectSum.map_of])

end Quotient

section Charts

/- The degree-one generators encode the arithmetic of F i in the chart
where the generator for 1 is invertible. That generator divides the
square of every generator for the same field. -/

open MvPolynomial HomogeneousLocalization

variable {I : Type} (F : I → Type) [∀ i, Field (F i)]

private abbrev P := MvPolynomial ((i : I) × F i) ℚ

private inductive Relation : P F → Prop
  | add (i : I) (a b : F i) :
      Relation (X ⟨i, a+b⟩ - (X ⟨i, a⟩ + X ⟨i, b⟩))
  | mul (i : I) (a b : F i) :
      Relation (X ⟨i, a⟩ * X ⟨i, b⟩ - X ⟨i, a*b⟩ * X ⟨i, 1⟩)

private def J : Ideal (P F) := Ideal.span {p | Relation F p}

local instance : GradedAlgebra (homogeneousSubmodule ((i : I) × F i) ℚ) :=
  MvPolynomial.gradedAlgebra

private lemma J_homogeneous : (J F).IsHomogeneous (homogeneousSubmodule ((i : I) × F i) ℚ) := by
  apply Ideal.homogeneous_span
  intro z hz
  change Relation F z at hz
  cases hz with
  | add i a b =>
    exact ⟨1, (isHomogeneous_X _ _).sub ((isHomogeneous_X _ _).add (isHomogeneous_X _ _))⟩
  | mul i a b =>
    exact ⟨1 + 1, ((isHomogeneous_X _ _).mul (isHomogeneous_X _ _)).sub
      ((isHomogeneous_X _ _).mul (isHomogeneous_X _ _))⟩

private abbrev A := P F ⧸ J F
private abbrev G := qgrade (homogeneousSubmodule ((i : I) × F i) ℚ) (J F)

private instance : GradedRing (G F) :=
  quotientGraded _ _ (J_homogeneous F)

private abbrev mkA : P F →+* A F := Ideal.Quotient.mk (J F)

private def gen (i : I) (a : F i) : A F := mkA F (X ⟨i, a⟩)
private def chart (i : I) : A F := gen F i 1

private lemma gen_mem (i : I) (a : F i) : gen F i a ∈ G F 1 :=
  ⟨X ⟨i, a⟩, isHomogeneous_X _ _, rfl⟩

private lemma chart_mem (i : I) : chart F i ∈ G F 1 := gen_mem F i 1

private lemma gen_add (i : I) (a b : F i) : gen F i (a + b) = gen F i a + gen F i b := by
  apply sub_eq_zero.mp
  rw [gen, gen, gen, ← map_add, ← map_sub]
  exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Relation.add i a b))

private lemma gen_mul (i : I) (a b : F i) :
    gen F i a * gen F i b = gen F i (a * b) * chart F i := by
  apply sub_eq_zero.mp
  rw [chart, gen, gen, gen, gen, ← map_mul, ← map_mul, ← map_sub]
  exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Relation.mul i a b))

private def evalA {E : Type} [Field E] [Algebra ℚ E] (v : ((i : I) × F i) → E)
    (hvadd : ∀ i (a b : F i), v ⟨i, a+b⟩ = v ⟨i, a⟩ + v ⟨i, b⟩)
    (hvmul : ∀ i (a b : F i), v ⟨i, a⟩ * v ⟨i, b⟩ = v ⟨i, a*b⟩ * v ⟨i, 1⟩) :
    A F →+* E :=
  Ideal.Quotient.lift (J F) (eval₂Hom (algebraMap ℚ E) v) (by
    suffices J F ≤ RingHom.ker (eval₂Hom (algebraMap ℚ E) v) from
      fun _ h => this h
    apply Ideal.span_le.mpr
    intro z hz
    change Relation F z at hz
    change (eval₂Hom (algebraMap ℚ E) v) z = 0
    cases hz with
    | add i a b => simp [hvadd]
    | mul i a b => simp [hvmul])

private def baseIn : ℚ →+* G F 0 :=
  { toFun := fun q => ⟨mkA F (C q), ⟨C q, isHomogeneous_C _ _, rfl⟩⟩
    map_zero' := Subtype.ext (map_zero ((mkA F).comp C))
    map_one' := Subtype.ext (map_one ((mkA F).comp C))
    map_add' := fun a b => Subtype.ext (map_add ((mkA F).comp C) a b)
    map_mul' := fun a b => Subtype.ext (map_mul ((mkA F).comp C) a b) }

private def baseIso : G F 0 ≃+* ℚ :=
  (RingEquiv.ofBijective (baseIn F) ⟨by
    intro a b h
    have := congrArg (fun z : G F 0 => evalA F (E := ℚ) (fun _ => 0)
      (by simp) (by simp) z.val) h
    simpa [baseIn, evalA] using this, by
    rintro ⟨z, p, hp, rfl⟩
    have hp0 : p.IsHomogeneous 0 := hp
    have he := (MvPolynomial.totalDegree_eq_zero_iff_eq_C (p := p)).mp
      ((MvPolynomial.totalDegree_zero_iff_isHomogeneous _).mpr hp0)
    exact ⟨p.coeff 0, Subtype.ext (congrArg (mkA F) he.symm)⟩⟩).symm

private lemma chart_cover : ⨆ i, Proj.basicOpen (G F) (chart F i) = ⊤ := by
  have hcov : ⨆ z : (i : I) × F i, Proj.basicOpen (G F) (gen F z.1 z.2) = ⊤ := by
    apply Proj.iSup_basicOpen_eq_top
    rw [HomogeneousIdeal.irrelevant_eq_span]
    apply Ideal.span_le.mpr
    intro z hz
    simp only [Set.mem_iUnion, SetLike.mem_coe] at hz
    obtain ⟨n, hn, p, hp, rfl⟩ := hz
    let M := Ideal.span (Set.range (fun z : (i : I) × F i => gen F z.1 z.2))
    have hm (q : P F) : mkA F q - mkA F (C (constantCoeff q)) ∈ M := by
      induction q using MvPolynomial.induction_on with
      | C a => simp
      | add q r hq hr =>
        rw [map_add, map_add, map_add, map_add, ← sub_add_sub_comm]
        exact add_mem hq hr
      | mul_X q i _ =>
        simp only [map_mul, constantCoeff_X, mul_zero, map_zero, sub_zero]
        exact M.mul_mem_left _ (Ideal.subset_span ⟨i, rfl⟩)
    have hp' : p.IsHomogeneous n := hp
    have hc : constantCoeff p = 0 := hp'.coeff_eq_zero (by simpa using hn.ne)
    simpa [hc] using hm p
  refine top_unique (hcov ▸ ?_)
  apply iSup_le
  intro z
  apply le_iSup_of_le z.1
  rw [← Proj.basicOpen_pow (G F) _ 2 (by decide)]
  apply Proj.basicOpen_mono
  use gen F z.1 (z.2 * z.2)
  rw [pow_two, gen_mul, mul_comm]

private def coord (i : I) (a : F i) : Away (G F) (chart F i) :=
  Away.mk (G F) (chart_mem F i) 1 (gen F i a) (by simpa using gen_mem F i a)

private lemma coord_val (i : I) (a : F i) :
    (coord F i a).val = (algebraMap (A F) (Localization.Away (chart F i))) (gen F i a) *
      IsLocalization.Away.invSelf (chart F i) := by
  rw [coord, Away.val_mk, Localization.mk_eq_mk', IsLocalization.mk'_eq_mul_mk'_one]
  congr 1
  unfold IsLocalization.Away.invSelf
  congr 1
  apply Subtype.ext
  exact pow_one _

private def chartIn (i : I) : F i →+* Away (G F) (chart F i) where
  toFun := coord F i
  map_add' a b := by
    apply val_injective
    rw [val_add, coord_val, coord_val, coord_val, gen_add, map_add, add_mul]
  map_one' := by
    apply val_injective
    rw [val_one, coord_val]
    exact IsLocalization.Away.mul_invSelf (chart F i)
  map_zero' := by
    apply val_injective
    rw [val_zero, coord_val]
    have h := gen_add F i 0 0
    rw [add_zero] at h
    have he : gen F i 0 = 0 := by linear_combination -h
    rw [he, map_zero, zero_mul]
  map_mul' a b := by
    apply val_injective
    rw [val_mul, coord_val, coord_val, coord_val]
    let m := algebraMap (A F) (Localization.Away (chart F i))
    let u : Localization.Away (chart F i) := IsLocalization.Away.invSelf (chart F i)
    change m (gen F i (a * b)) * u = (m (gen F i a) * u) * (m (gen F i b) * u)
    calc
      _ = (m (gen F i (a * b)) * u) * (m (chart F i) * u) := by
        rw [show m (chart F i) * u = 1 from IsLocalization.Away.mul_invSelf (chart F i), mul_one]
      _ = m (gen F i (a * b) * chart F i) * u ^ 2 := by rw [map_mul]; ring
      _ = _ := by rw [← gen_mul, map_mul]; ring

variable [∀ i, Algebra ℚ (F i)]

private def evalAt (i : I) : ((j : I) × F j) → F i := by
  classical
  exact fun z => if h : z.1 = i then h ▸ z.2 else 0

omit [∀ i, Algebra ℚ (F i)] in
private lemma evalAt_same (i : I) (a : F i) : evalAt F i ⟨i, a⟩ = a := by
  simp [evalAt]

private def evalChart (i : I) : A F →+* F i :=
  evalA F (evalAt F i) (by
    intro j a b
    by_cases h : j = i
    · subst j
      simp only [evalAt_same]
    · simp [evalAt, h]) (by
    intro j a b
    by_cases h : j = i
    · subst j
      simp [evalAt_same]
    · simp [evalAt, h])

private lemma evalChart_chart (i : I) : evalChart F i (chart F i) = 1 := by
  change eval₂Hom (algebraMap ℚ (F i)) (evalAt F i) (X ⟨i, 1⟩) = 1
  rw [eval₂Hom_X', evalAt_same]

private def chartOut (i : I) : Away (G F) (chart F i) →+* F i :=
  (IsLocalization.Away.lift (S := Localization.Away (chart F i)) (chart F i)
    (show IsUnit (evalChart F i (chart F i)) by rw [evalChart_chart]; exact isUnit_one)).comp
      (algebraMap (Away (G F) (chart F i)) (Localization.Away (chart F i)))

abbrev Y : Scheme := Proj (G F)

def w : Y F ⟶ Spec (.of ℚ) :=
  Proj.toSpecZero (G F) ≫ Spec.map (CommRingCat.ofHom (baseIso F).symm.toRingHom)

omit [∀ i, Algebra ℚ (F i)] in
theorem isProjective : IsProjectiveOverQ (w F) := by
  refine ⟨_, _, inferInstance, inferInstance, inferInstance, G F, inferInstance, baseIso F,
    𝟙 _, inferInstance, ?_⟩
  rw [Category.id_comp, w, Category.assoc, ← Spec.map_comp, ← CommRingCat.ofHom_comp]
  have he : (baseIso F).symm.toRingHom.comp (baseIso F).toRingHom = RingHom.id _ := by
    ext x : 1
    exact (baseIso F).symm_apply_apply x
  rw [he, CommRingCat.ofHom_id, Spec.map_id, Category.comp_id]

theorem point {E : Type} [Field E] [Algebra ℚ E] (i : I) (f : F i →+* E) :
    HasPointOver (w F) E := by
  let k := (f.comp (chartOut F i))
  refine ⟨Spec.map (CommRingCat.ofHom k) ≫
    Proj.awayι (G F) (chart F i) (chart_mem F i) Nat.zero_lt_one, ?_⟩
  rw [w, Category.assoc, Proj.awayι_toSpecZero_assoc, ← Spec.map_comp, ← Spec.map_comp,
    ← CommRingCat.ofHom_comp, ← CommRingCat.ofHom_comp]
  exact congrArg (fun r : ℚ →+* E => Spec.map (CommRingCat.ofHom r)) (Subsingleton.elim _ _)

omit [∀ i, Algebra ℚ (F i)] in

theorem point_to_field {E : Type} [Field E] (g : Spec (.of E) ⟶ Y F) :
    ∃ i, Nonempty (F i →+* E) := by
  let z : Spec (.of E) := default
  have hh : g z ∈ (⨆ i, Proj.basicOpen (G F) (chart F i)) := by rw [chart_cover]; trivial
  obtain ⟨i, hi⟩ := TopologicalSpace.Opens.mem_iSup.mp hh
  let ι := Proj.awayι (G F) (chart F i) (chart_mem F i) Nat.zero_lt_one
  have hι : Set.range g ⊆ Set.range ι := by
    rintro _ ⟨z', rfl⟩
    have hz' : z' = z := Subsingleton.elim _ _
    subst z'
    change g z ∈ ι.opensRange
    rw [Proj.opensRange_awayι]
    exact hi
  exact ⟨i, ⟨(Spec.preimage (IsOpenImmersion.lift ι g hι)).hom.comp (chartIn F i)⟩⟩

end Charts
end Mo355337.FieldCharts


namespace Mo355337

private lemma specialize_conic {K L : Type} [Field K] [Field L] [Algebra ℚ K] [Algebra ℚ L]
    (p : PlaceOverQ K L) {a b : K} (h : a ^ 2 + b ^ 2 + 1 = 0) :
    ∃ c d : L, c ^ 2 + d ^ 2 + 1 = 0 := by
  let V := p.V
  have transfer (u v : K) (hu : u ∈ V) (hv : v ∈ V)
      (he : u ^ 2 + v ^ 2 + 1 = 0) : ∃ c d : L, c ^ 2 + d ^ 2 + 1 = 0 := by
    let x : V := ⟨u, hu⟩
    let y : V := ⟨v, hv⟩
    have H : x ^ 2 + y ^ 2 + 1 = 0 := Subtype.ext he
    exact ⟨p.toRingHom x, p.toRingHom y, by simpa using congrArg p.toRingHom H⟩
  have normA (ha : a ≠ 0) : (b / a) ^ 2 + (a⁻¹) ^ 2 + 1 = 0 := by
    field_simp [ha]
    linear_combination h
  have normB (hb : b ≠ 0) : (a / b) ^ 2 + (b⁻¹) ^ 2 + 1 = 0 := by
    field_simp [hb]
    linear_combination h
  by_cases ha : a ∈ V
  · by_cases hb : b ∈ V
    · exact transfer a b ha hb h
    · have hbn : b ≠ 0 := fun he => hb (he ▸ V.zero_mem)
      have hbi := (V.mem_or_inv_mem b).resolve_left hb
      exact transfer (a / b) b⁻¹ (by rw [div_eq_mul_inv]; exact mul_mem ha hbi) hbi (normB hbn)
  · have han : a ≠ 0 := fun he => ha (he ▸ V.zero_mem)
    have hai := (V.mem_or_inv_mem a).resolve_left ha
    by_cases hab : b / a ∈ V
    · exact transfer (b / a) a⁻¹ hab hai (normA han)
    · have hbn : b ≠ 0 := fun he => hab (by simp [he, V.zero_mem])
      have hba : a / b ∈ V := by
        simpa [inv_div] using (V.mem_or_inv_mem (b / a)).resolve_left hab
      have hbi : b⁻¹ ∈ V := by
        rw [show b⁻¹ = (a / b) * a⁻¹ by field_simp [han, hbn]]
        exact mul_mem hba hai
      exact transfer (a / b) b⁻¹ hba hbi (normB hbn)

private def Label :=
  {E : IntermediateField ℚ ℂ // Algebra.IsAlgebraic ℚ E ∧
    ∃ a b : E, a ^ 2 + b ^ 2 + 1 = 0}

private abbrev labelField (i : Label) := ↥i.val

private lemma exists_label {L : Type} [Field L] [Algebra ℚ L] [Algebra.IsAlgebraic ℚ L]
    (h : ∃ a b : L, a ^ 2 + b ^ 2 + 1 = 0) :
    ∃ i : Label, Nonempty (labelField i →+* L) := by
  let f : L →ₐ[ℚ] ℂ := IsAlgClosed.lift
  let e := f.equivFieldRange
  obtain ⟨a, b, hab⟩ := h
  have h' : e a ^ 2 + e b ^ 2 + 1 = 0 := by simpa using congrArg e hab
  exact ⟨⟨f.fieldRange, e.isAlgebraic, e a, e b, h'⟩, ⟨e.symm.toRingEquiv.toRingHom⟩⟩

private lemma no_point : ¬ HasPointOver (FieldCharts.w labelField) ConicField.K := by
  rintro ⟨g, _⟩
  obtain ⟨i, ⟨f⟩⟩ := FieldCharts.point_to_field labelField g
  let : Algebra.IsAlgebraic ℚ (labelField i) := i.property.1
  obtain ⟨a, b, hab⟩ := i.property.2
  have h : f a ^ 2 + f b ^ 2 + 1 = 0 := by simpa using congrArg f hab
  exact ConicField.no_alg_conic (f a) (f b)
    ((Algebra.IsAlgebraic.isAlgebraic a).algHom f.toRatAlgHom)
    ((Algebra.IsAlgebraic.isAlgebraic b).algHom f.toRatAlgHom) h

end Mo355337

open Mo355337

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_355337.main) := by
  intro h
  have hd : 1 ≤ Algebra.trdeg ℚ ConicField.K := by rw [ConicField.trdeg_K]
  have hp : IsProjectiveOverQ (FieldCharts.w labelField) := FieldCharts.isProjective labelField
  obtain ⟨L, _, _, ⟨p⟩, hL, hn⟩ := h ConicField.K hd (FieldCharts.Y labelField)
    (FieldCharts.w labelField) hp no_point
  rw [ConicField.trdeg_K, Cardinal.lt_one_iff] at hL
  let : Algebra.IsAlgebraic ℚ L := trdeg_eq_zero_iff.mp hL
  obtain ⟨i, ⟨f⟩⟩ := exists_label (specialize_conic p ConicField.ab_conic)
  exact hn (FieldCharts.point labelField i f)
