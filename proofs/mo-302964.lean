import OMAStatements.S_mo_302964
import Mathlib

open Set Filter Topology
open scoped Pointwise

noncomputable section

namespace OMA
namespace IdeleProof

private theorem closed_range_of_closed_ker_image
    {A B G : Type*} [Group A] [Group B] [Finite B]
    [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    (f : A →* G) (q : A →* B) (h : IsClosed (f '' (q.ker : Set A))) :
    IsClosed (Set.range f) := by
  classical
  let rep (b : q.range) : A := b.property.choose
  have hr (b : q.range) : q (rep b) = b := b.property.choose_spec
  have he : Set.range f =
      ⋃ b : q.range, (fun x => f (rep b) * x) '' (f '' (q.ker : Set A)) := by
    ext x
    constructor
    · rintro ⟨a, rfl⟩
      let b : q.range := ⟨q a, a, rfl⟩
      refine mem_iUnion.mpr ⟨b, f ((rep b)⁻¹ * a), ⟨(rep b)⁻¹ * a, ?_, rfl⟩, ?_⟩
      · change q ((rep b)⁻¹ * a) = 1
        rw [map_mul, map_inv, hr]
        exact inv_mul_cancel _
      · exact by simp [map_mul, map_inv]
    · intro hx
      rcases mem_iUnion.mp hx with ⟨b, _, ⟨a, _, rfl⟩, rfl⟩
      exact ⟨rep b * a, map_mul f _ _⟩
  rw [he]
  exact isClosed_iUnion_of_finite fun b => (Homeomorph.mulLeft (f (rep b))).isClosed_image.2 h

private theorem closed_of_open_subgroup_inter
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    (H U : Subgroup G) (hU : IsOpen (U : Set G))
    (h : IsClosed ((U : Set G) ∩ H)) : IsClosed (H : Set G) := by
  rw [← closure_subset_iff_isClosed]
  intro x hx
  obtain ⟨a, ha, hxa⟩ := mem_closure_iff.mp hx
    ((fun t : G => t * x⁻¹) ⁻¹' (U : Set G))
    (hU.preimage (continuous_id.mul continuous_const)) (by simp)
  have hc : x * a⁻¹ ∈ H.topologicalClosure :=
    H.topologicalClosure.mul_mem hx (H.topologicalClosure.inv_mem (subset_closure hxa))
  have hu : x * a⁻¹ ∈ U := by simpa using U.inv_mem ha
  have hh := h.closure_eq ▸ hU.inter_closure (show x * a⁻¹ ∈ (U : Set G) ∩ closure (H : Set G)
    from ⟨hu, hc⟩)
  simpa using H.mul_mem hh.2 hxa

private theorem closed_diagonal_powers
    {E A G D C : Type*} [CommGroup E] [Group.FG E] [CommGroup A]
    [CommGroup G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CommGroup D] [Group C] [Finite C]
    (e : E →* A) (f : A →* G) (d : G →* D) (c : D →* C)
    (he : (d.comp f).ker = e.range) (hc : c.ker = (d.comp f).range)
    (p : ℕ) (hp : p ≠ 0) (ho : IsOpen (d.ker : Set G))
    (hpw : IsClosed (Set.range (fun u : d.ker => (u : G) ^ p))) :
    IsClosed (Set.range (fun z : A × G => f z.1 * z.2 ^ p)) := by
  let U := d.ker
  let P := powMonoidHom (α := E) p
  let q := QuotientGroup.mk' P.range
  have := Subgroup.finiteIndex_range_powMonoidHom_of_fg E hp
  have : Finite (E ⧸ P.range) := Subgroup.finiteIndex_iff_finite_quotient.mp inferInstance
  let J : E × U →* G := (f.comp e).comp (MonoidHom.fst _ _) *
    ((powMonoidHom p).comp (U.subtype.comp (MonoidHom.snd _ _)))
  let qJ : E × U →* E ⧸ P.range := q.comp (MonoidHom.fst _ _)
  have heU (a : E) : d (f (e a)) = 1 := by
    have hm : e a ∈ (d.comp f).ker := he ▸ (show e a ∈ e.range from ⟨a, rfl⟩)
    exact hm
  have hJ : IsClosed (Set.range J) := by
    apply closed_range_of_closed_ker_image J qJ
    convert hpw using 1
    ext x
    constructor
    · rintro ⟨⟨a, u⟩, ha, rfl⟩
      have ha' : a ∈ P.range := (QuotientGroup.eq_one_iff _).1 ha
      obtain ⟨b, rfl⟩ := ha'
      refine ⟨⟨f (e b) * (u : G), d.ker.mul_mem (heU b) u.property⟩, ?_⟩
      change (f (e b) * (u : G)) ^ p = f (e (b ^ p)) * (u : G) ^ p
      rw [mul_pow, map_pow, map_pow]
    · rintro ⟨u, rfl⟩
      refine ⟨(1, u), ?_, ?_⟩
      · change q 1 = 1
        exact map_one q
      · change f (e 1) * (u : G) ^ p = _
        simp
  let F : A × G →* G := f.comp (MonoidHom.fst _ _) *
    ((powMonoidHom p).comp (MonoidHom.snd _ _))
  let T := U.comap F
  let L : T →* G := F.comp T.subtype
  let qL : T →* C := c.comp (d.comp ((MonoidHom.snd A G).comp T.subtype))
  change IsClosed (F.range : Set G)
  apply closed_of_open_subgroup_inter F.range U ho
  have heL : Set.range L = (U : Set G) ∩ F.range := by
    ext x
    constructor
    · rintro ⟨z, rfl⟩
      exact ⟨z.property, z.val, rfl⟩
    · rintro ⟨hx, z, rfl⟩
      exact ⟨⟨z, hx⟩, rfl⟩
  rw [← heL]
  apply closed_range_of_closed_ker_image L qL
  convert hJ using 1
  ext x
  constructor
  · rintro ⟨⟨⟨a, y⟩, ha⟩, hy, rfl⟩
    change c (d y) = 1 at hy
    have hy' : d y ∈ (d.comp f).range := hc ▸ hy
    obtain ⟨b, hb⟩ := hy'
    change d (f b) = d y at hb
    let u : U := ⟨y / f b, by
      change d (y / f b) = 1
      rw [map_div, hb, div_self']⟩
    have hu : f b * (u : G) = y := by
      change f b * (y / f b) = y
      rw [mul_comm, div_mul_cancel]
    have haa : d (f (a * b ^ p)) = 1 := by
      change d (f a * y ^ p) = 1 at ha
      simpa only [map_mul, map_pow, hb] using ha
    have hm : a * b ^ p ∈ e.range := he ▸ (show a * b ^ p ∈ (d.comp f).ker from haa)
    obtain ⟨j, hj⟩ := hm
    refine ⟨(j, u), ?_⟩
    change f (e j) * (u : G) ^ p = f a * y ^ p
    rw [hj, map_mul, map_pow, mul_assoc, ← mul_pow, hu]
  · rintro ⟨⟨a, u⟩, rfl⟩
    have ht : (e a, (u : G)) ∈ T := by
      change d (f (e a) * (u : G) ^ p) = 1
      rw [map_mul, map_pow, heU, (show d (u : G) = 1 from u.property), one_pow, mul_one]
    refine ⟨⟨(e a, (u : G)), ht⟩, ?_, rfl⟩
    change c (d (u : G)) = 1
    rw [(show d (u : G) = 1 from u.property), map_one]

open NumberField IsDedekindDomain HeightOneSpectrum
open scoped RestrictedProduct WithZero

variable {K : Type*} [Field K] [NumberField K]

private theorem finitePlace_proper (v : HeightOneSpectrum (RingOfIntegers K)) :
    ProperSpace (v.adicCompletion K) := by
  let R := RingOfIntegers K
  let L := v.adicCompletion K
  let S := v.adicCompletionIntegers K
  let w : Valuation L ℤᵐ⁰ := Valued.v
  let r := IsLocalRing.residue S
  let f : R →+* IsLocalRing.ResidueField S := r.comp (algebraMap R S)
  have hf (a : R) (ha : a ∈ v.asIdeal) : f a = 0 := by
    change r (algebraMap R S a) = 0
    rw [IsLocalRing.residue_eq_zero_iff]
    apply (w.mem_maximalIdeal_iff (a := (algebraMap R S a))).2
    change w ((algebraMap R S a : S) : L) < 1
    rw [algebraMap_adicCompletionIntegers_apply]
    change Valued.v (↑(algebraMap R K a) : v.adicCompletion K) < 1
    rw [valuedAdicCompletion_eq_valuation']
    rw [valuation_of_algebraMap]
    exact (intValuation_lt_one_iff_mem v a).2 ha
  have hsur : Function.Surjective f := by
    intro z
    obtain ⟨x, rfl⟩ := IsLocalRing.residue_surjective (R := S) z
    have hx : w (x : L) ≤ 1 := x.property
    have hnh : {t : L | w (t - x) < 1} ∈ 𝓝 (x : L) := by
      apply Valued.mem_nhds.mpr
      refine ⟨1, fun t ht => ?_⟩
      change w.restrict (t - x) < 1 at ht
      change w (t - x) < 1
      simpa only [Valuation.restrict_lt_iff_lt_embedding, map_one] using ht
    obtain ⟨b, hb⟩ := (v.denseRange_algebraMap K).mem_nhds hnh
    have hb' : w ((b : L) - x) < 1 := hb
    have hbint : v.valuation K b ≤ 1 := by
      rw [← valuedAdicCompletion_eq_valuation' (K := K) (v := v)]
      change w (b : L) ≤ 1
      calc
        w (b : L) = w (((b : L) - x) + x) := by rw [sub_add_cancel]
        _ ≤ max (w ((b : L) - x)) (w (x : L)) := w.map_add _ _
        _ ≤ 1 := max_le hb'.le hx
    obtain ⟨a, ha⟩ := exists_valuation_sub_lt_of_integer v hbint 1
    have ha' : w (((algebraMap R S a : S) : L) - (b : L)) < 1 := by
      rw [algebraMap_adicCompletionIntegers_apply]
      change w (algebraMap K L (algebraMap R K a) - algebraMap K L b) < 1
      rw [← map_sub]
      change Valued.v (↑(algebraMap R K a - b) : v.adicCompletion K) < 1
      rw [valuedAdicCompletion_eq_valuation']
      exact ha
    refine ⟨a, ?_⟩
    change r (algebraMap R S a) = r x
    rw [← sub_eq_zero, ← map_sub, IsLocalRing.residue_eq_zero_iff]
    apply (w.mem_maximalIdeal_iff (a := algebraMap R S a - x)).2
    change w (((algebraMap R S a : S) : L) - x) < 1
    calc
      _ = w ((((algebraMap R S a : S) : L) - (b : L)) + ((b : L) - x)) := by
        rw [sub_add_sub_cancel]
      _ ≤ max (w (((algebraMap R S a : S) : L) - (b : L))) (w ((b : L) - x)) :=
        w.map_add _ _
      _ < 1 := max_lt ha' hb'
  let : v.asIdeal.IsMaximal := v.isMaximal
  let : Finite (IsLocalRing.ResidueField S) :=
    Finite.of_surjective (Ideal.Quotient.lift v.asIdeal f hf) (by
      intro z
      obtain ⟨a, rfl⟩ := hsur z
      exact ⟨Ideal.Quotient.mk _ a, rfl⟩)
  exact Valued.integer.properSpace_iff_completeSpace_and_isDiscreteValuationRing_integer_and_finite_residueField.mpr
    ⟨inferInstance, inferInstanceAs (IsDiscreteValuationRing S),
      inferInstanceAs (Finite (IsLocalRing.ResidueField S))⟩

private abbrev Adeles (K : Type*) [Field K] [NumberField K] :=
  AdeleRing (RingOfIntegers K) K

private abbrev Place (K : Type*) [Field K] [NumberField K] :=
  HeightOneSpectrum (RingOfIntegers K)

private abbrev Ideals (K : Type*) [Field K] [NumberField K] :=
  FractionalIdeal (nonZeroDivisors (RingOfIntegers K)) K

private def diagonal : Kˣ →* (Adeles K)ˣ := Units.map (algebraMap K (Adeles K)).toMonoidHom

private def finitePart : (Adeles K)ˣ →* (FiniteAdeleRing (RingOfIntegers K) K)ˣ :=
  Units.map (RingHom.snd _ _).toMonoidHom

private def finiteCoord (v : Place K) : Adeles K →+* v.adicCompletion K :=
  (RestrictedProduct.evalRingHom (B := fun v : Place K => v.adicCompletionIntegers K) _
    (𝓕 := cofinite) v).comp (RingHom.snd _ _)

private def infiniteCoord (v : InfinitePlace K) : Adeles K →+* v.Completion :=
  (Pi.evalRingHom _ v).comp (RingHom.fst _ _)

private def finiteVal (v : Place K) (x : (Adeles K)ˣ) : ℤᵐ⁰ :=
  Valued.v (finiteCoord v x.val)

private theorem finiteVal_ne_zero (v : Place K) (x : (Adeles K)ˣ) :
    finiteVal v x ≠ 0 :=
  Valuation.ne_zero_iff _ |>.2 (Units.ne_zero (Units.map (finiteCoord v).toMonoidHom x))

private theorem finiteVal_mul (v : Place K) (x y : (Adeles K)ˣ) :
    finiteVal v (x * y) = finiteVal v x * finiteVal v y := by
  simp only [finiteVal, Units.val_mul, map_mul]

private theorem finiteVal_diagonal (v : Place K) (x : Kˣ) :
    finiteVal v (diagonal x) = v.valuation K x.val :=
  valuedAdicCompletion_eq_valuation' (v := v) x.val

private def placeOrder (v : Place K) (x : (Adeles K)ˣ) : ℤ := -(finiteVal v x).log

private theorem placeOrder_zero_iff (v : Place K) (x : (Adeles K)ˣ) :
    placeOrder v x = 0 ↔ finiteVal v x = 1 := by
  rw [placeOrder, neg_eq_zero]
  constructor
  · intro h
    simpa [WithZero.exp_log (finiteVal_ne_zero v x)] using congrArg WithZero.exp h
  · intro h
    rw [h, WithZero.log_one]

private theorem placeOrder_finite (x : (Adeles K)ˣ) :
    ∀ᶠ v in cofinite, placeOrder v x = 0 := by
  filter_upwards [FiniteAdeleRing.unitsEquiv_finite_valued_eq_one (finitePart x)] with v hv
  exact (placeOrder_zero_iff v x).2 hv

private theorem ideal_ext {I J : (Ideals K)ˣ}
    (h : ∀ v : Place K, FractionalIdeal.count K v I.val = FractionalIdeal.count K v J.val) :
    I = J := by
  apply Units.ext
  rw [← FractionalIdeal.finprod_heightOneSpectrum_factorization' K (Units.ne_zero I),
    ← FractionalIdeal.finprod_heightOneSpectrum_factorization' K (Units.ne_zero J)]
  exact finprod_congr fun v => by rw [h v]

private def divisorValue (x : (Adeles K)ˣ) : (Ideals K)ˣ :=
  Units.mk0 (∏ᶠ v : Place K, (v.asIdeal : Ideals K) ^ placeOrder v x)
    (finprod_ne_zero fun v => zpow_ne_zero _ (FractionalIdeal.coeIdeal_ne_zero.mpr v.ne_bot))

private theorem count_divisorValue (x : (Adeles K)ˣ) (v : Place K) :
    FractionalIdeal.count K v (divisorValue x).val = placeOrder v x :=
  FractionalIdeal.count_finprod K v _ (placeOrder_finite x)

private def divisor : (Adeles K)ˣ →* (Ideals K)ˣ where
  toFun := divisorValue
  map_one' := by
    apply ideal_ext
    intro v
    rw [count_divisorValue, Units.val_one, FractionalIdeal.count_one]
    simp [placeOrder, finiteVal]
  map_mul' x y := by
    apply ideal_ext
    intro v
    rw [count_divisorValue, Units.val_mul,
      FractionalIdeal.count_mul K v (Units.ne_zero _) (Units.ne_zero _),
      count_divisorValue, count_divisorValue]
    simp only [placeOrder, finiteVal_mul, WithZero.log_mul (finiteVal_ne_zero v x)
      (finiteVal_ne_zero v y), neg_add]

private theorem divisor_diagonal (x : Kˣ) :
    divisor (diagonal x) = toPrincipalIdeal (RingOfIntegers K) K x := by
  apply ideal_ext
  intro v
  change FractionalIdeal.count K v (divisorValue (diagonal x)).val = _
  rw [count_divisorValue, placeOrder, finiteVal_diagonal]
  let R := RingOfIntegers K
  obtain ⟨a, b, hb, hab⟩ := IsFractionRing.div_surjective R x.val
  have ha : a ≠ 0 := by
    intro h
    have := Units.ne_zero x
    simp [h] at hab
    exact this hab.symm
  have hb' : b ≠ 0 := nonZeroDivisors.ne_zero hb
  have hI : (toPrincipalIdeal R K x).val =
      FractionalIdeal.spanSingleton (nonZeroDivisors R) (algebraMap R K b)⁻¹ *
        (Ideal.span {a} : Ideal R) := by
    rw [coe_toPrincipalIdeal, FractionalIdeal.coeIdeal_span_singleton,
      FractionalIdeal.spanSingleton_mul_spanSingleton, mul_comm, ← div_eq_mul_inv, hab]
  rw [FractionalIdeal.count_well_defined K v (Units.ne_zero _) hI,
    ← hab, map_div₀, valuation_of_algebraMap, valuation_of_algebraMap,
    intValuation_if_neg v ha, intValuation_if_neg v hb', ← WithZero.exp_sub, WithZero.log_exp]
  ring

private theorem mem_divisor_ker_iff (x : (Adeles K)ˣ) :
    x ∈ (divisor (K := K)).ker ↔ ∀ v : Place K, finiteVal v x = 1 := by
  change divisor x = 1 ↔ _
  constructor
  · intro h v
    apply (placeOrder_zero_iff v x).1
    rw [← count_divisorValue, ← show divisor x = divisorValue x from rfl, h]
    exact FractionalIdeal.count_one K v
  · intro h
    apply ideal_ext
    intro v
    change FractionalIdeal.count K v (divisorValue x).val = _
    rw [count_divisorValue, Units.val_one, FractionalIdeal.count_one]
    exact (placeOrder_zero_iff v x).2 (h v)

private theorem divisor_ker_open : IsOpen ((divisor (K := K)).ker : Set (Adeles K)ˣ) := by
  let F := FiniteAdeleRing (RingOfIntegers K) K
  let S : Set F := {t | ∀ v : Place K, t v ∈ v.adicCompletionIntegers K}
  have hs : IsOpen S :=
    RestrictedProduct.isOpen_forall_mem
      (R := fun v : Place K => v.adicCompletion K)
      (A := fun v : Place K => (v.adicCompletionIntegers K : Set (v.adicCompletion K)))
      (fun v => Valued.isOpen_valuationSubring (v.adicCompletion K))
  have h₁ : Continuous (fun x : (Adeles K)ˣ => x.val.2) :=
    continuous_snd.comp Units.continuous_val
  have h₂ : Continuous (fun x : (Adeles K)ˣ => x.inv.2) :=
    continuous_snd.comp Units.continuous_coe_inv
  convert (hs.preimage h₁).inter (hs.preimage h₂) using 1
  ext x
  rw [SetLike.mem_coe, mem_divisor_ker_iff]
  change (∀ v : Place K, finiteVal v x = 1) ↔
    (∀ v : Place K, x.val.2 v ∈ v.adicCompletionIntegers K) ∧
    (∀ v : Place K, x.inv.2 v ∈ v.adicCompletionIntegers K)
  rw [← forall_and]
  apply forall_congr'
  intro v
  let u := Units.map (finiteCoord v).toMonoidHom x
  exact (adicCompletionIntegers.mem_units_iff_valued_eq_one (a := u)).symm

private theorem unit_ker :
    (divisor.comp (diagonal (K := K))).ker =
      (Units.map (algebraMap (RingOfIntegers K) K).toMonoidHom).range := by
  ext x
  change diagonal x ∈ (divisor (K := K)).ker ↔ _
  rw [mem_divisor_ker_iff]
  simp only [finiteVal_diagonal]
  let R := RingOfIntegers K
  constructor
  · intro h
    obtain ⟨a, ha⟩ := mem_integers_of_valuation_le_one K x.val (fun v => (h v).le)
    obtain ⟨b, hb⟩ := mem_integers_of_valuation_le_one K (x⁻¹).val (fun v => by
      rw [Units.val_inv_eq_inv_val, Valuation.map_inv, h v, inv_one])
    have hab : a * b = 1 := (IsFractionRing.injective R K) (by
      rw [map_mul, ha, hb, map_one, Units.mul_inv])
    refine ⟨⟨a, b, hab, mul_comm a b ▸ hab⟩, Units.ext ha⟩
  · rintro ⟨u, rfl⟩ v
    have h₁ : v.valuation K (algebraMap R K u.val) ≤ 1 := v.valuation_le_one u.val
    have h₂ : v.valuation K (algebraMap R K (u⁻¹).val) ≤ 1 := v.valuation_le_one (u⁻¹).val
    change v.valuation K (algebraMap R K u.val) = 1
    change v.valuation K (algebraMap R K u.inv) ≤ 1 at h₂
    have hm : v.valuation K (algebraMap R K u.val) *
        v.valuation K (algebraMap R K u.inv) = 1 := by
      rw [← map_mul, ← map_mul, u.val_inv, map_one, map_one]
    exact le_antisymm h₁ (by
      calc
        1 = _ := hm.symm
        _ ≤ v.valuation K (algebraMap R K u.val) * 1 := by gcongr
        _ = _ := mul_one _)

private theorem class_ker :
    (ClassGroup.mk K : (Ideals K)ˣ →* ClassGroup (RingOfIntegers K)).ker =
      (divisor.comp (diagonal (K := K))).range := by
  have h : divisor.comp (diagonal (K := K)) = toPrincipalIdeal (RingOfIntegers K) K :=
    MonoidHom.ext divisor_diagonal
  rw [h]
  ext I
  change ClassGroup.mk K I = 1 ↔ _
  rw [ClassGroup.mk_eq_one_iff, mem_principal_ideals_iff]
  constructor
  · intro hi
    let := hi
    obtain ⟨a, ha⟩ := Submodule.IsPrincipal.principal (I : Submodule (RingOfIntegers K) K)
    refine ⟨a, FractionalIdeal.coeToSubmodule_injective ?_⟩
    change ((FractionalIdeal.spanSingleton (nonZeroDivisors (RingOfIntegers K)) a :
      Ideals K) : Submodule (RingOfIntegers K) K) = (I : Submodule (RingOfIntegers K) K)
    rw [FractionalIdeal.coe_spanSingleton, ha]
  · rintro ⟨a, ha⟩
    refine ⟨⟨a, ?_⟩⟩
    rw [← ha, FractionalIdeal.coe_spanSingleton]

omit [NumberField K] in
private theorem infinitePlace_proper (v : InfinitePlace K) : ProperSpace v.Completion := by
  let f := InfinitePlace.Completion.extensionEmbedding v
  have hf : Isometry f := InfinitePlace.Completion.isometry_extensionEmbedding v
  refine ⟨fun x r => ?_⟩
  have h := hf.isClosedEmbedding.isCompact_preimage (isCompact_closedBall (f x) r)
  simpa only [Metric.closedBall, Set.preimage_ofPred_eq, hf.dist_eq] using h

private theorem finiteCoord_continuous (v : Place K) :
    Continuous (fun x : (Adeles K)ˣ => finiteCoord v x.val) :=
  (RestrictedProduct.continuous_eval (R := fun v : Place K => v.adicCompletion K)
    (A := fun v : Place K => (v.adicCompletionIntegers K : Set (v.adicCompletion K)))
    (𝓕 := cofinite) v).comp (continuous_snd.comp Units.continuous_val)

private theorem infiniteCoord_continuous (v : InfinitePlace K) :
    Continuous (fun x : (Adeles K)ˣ => infiniteCoord v x.val) :=
  (continuous_apply v).comp (continuous_fst.comp Units.continuous_val)

private theorem divisor_ker_powers_closed (p : ℕ) (hp : p ≠ 0) :
    IsClosed (Set.range (fun u : (divisor (K := K)).ker => (u : (Adeles K)ˣ) ^ p)) := by
  classical
  let U := (divisor (K := K)).ker
  let A (v : InfinitePlace K) : Set (Adeles K)ˣ :=
    (fun x : (Adeles K)ˣ => infiniteCoord v x.val) ⁻¹' Set.range (fun z : v.Completion => z ^ p)
  let B (v : Place K) : Set (Adeles K)ˣ :=
    (fun x : (Adeles K)ˣ => finiteCoord v x.val) ⁻¹' Set.range (fun z : v.adicCompletion K => z ^ p)
  have he : Set.range (fun u : U => (u : (Adeles K)ˣ) ^ p) =
      (U : Set (Adeles K)ˣ) ∩ ((⋂ v, A v) ∩ (⋂ v, B v)) := by
    ext x
    constructor
    · rintro ⟨y, rfl⟩
      refine ⟨U.pow_mem y.property p, mem_iInter.mpr (fun v => ?_),
        mem_iInter.mpr (fun v => ?_)⟩
      · exact ⟨infiniteCoord v y.val.val, by simp only [Units.val_pow_eq_pow_val, map_pow]⟩
      · exact ⟨finiteCoord v y.val.val, by simp only [Units.val_pow_eq_pow_val, map_pow]⟩
    · rintro ⟨hx, hA, hB⟩
      have hin (v : InfinitePlace K) : ∃ z : v.Completion, z ^ p = infiniteCoord v x.val :=
        mem_iInter.mp hA v
      have hfi (v : Place K) : ∃ z : v.adicCompletion K, z ^ p = finiteCoord v x.val :=
        mem_iInter.mp hB v
      choose a ha using hin
      choose b hb using hfi
      let ai (v : InfinitePlace K) : v.Completionˣ :=
        Units.mk0 (a v) (by
          intro h
          have hz := Units.ne_zero (Units.map (infiniteCoord v).toMonoidHom x)
          apply hz
          change infiniteCoord v x.val = 0
          rw [← ha, h, zero_pow hp])
      let bi (v : Place K) : (v.adicCompletion K)ˣ :=
        Units.mk0 (b v) (by
          intro h
          have hz := Units.ne_zero (Units.map (finiteCoord v).toMonoidHom x)
          apply hz
          change finiteCoord v x.val = 0
          rw [← hb, h, zero_pow hp])
      have hbi (v : Place K) : Valued.v (b v) = (1 : ℤᵐ⁰) := by
        apply (pow_eq_one_iff_of_nonneg zero_le hp).1
        rw [← map_pow, hb]
        exact (mem_divisor_ker_iff x).1 hx v
      let fin : (FiniteAdeleRing (RingOfIntegers K) K)ˣ :=
        RestrictedProduct.mkUnit (B := fun v : Place K => v.adicCompletionIntegers K) bi
          (Filter.Eventually.of_forall fun v => adicCompletionIntegers.mem_units_iff_valued_eq_one.2 (hbi v))
      let inf : (InfiniteAdeleRing K)ˣ := MulEquiv.piUnits.symm ai
      let y : (Adeles K)ˣ := MulEquiv.prodUnits.symm (inf, fin)
      have hy : y ∈ U := (mem_divisor_ker_iff y).2 hbi
      refine ⟨⟨y, hy⟩, Units.ext (Prod.ext (funext fun v => ?_) (FiniteAdeleRing.ext K fun v => ?_))⟩
      · exact ha v
      · exact hb v
  rw [he]
  refine ((divisor (K := K)).ker.isClosed_of_isOpen divisor_ker_open).inter
    ((isClosed_iInter fun v => ?_).inter (isClosed_iInter fun v => ?_))
  · let := infinitePlace_proper v
    exact (by simpa only [Set.image_univ] using
      isClosedMap_pow v.Completion p Set.univ isClosed_univ :
      IsClosed (Set.range (fun z : v.Completion => z ^ p))).preimage (infiniteCoord_continuous v)
  · let := finitePlace_proper v
    exact (by simpa only [Set.image_univ] using
      isClosedMap_pow (v.adicCompletion K) p Set.univ isClosed_univ :
      IsClosed (Set.range (fun z : v.adicCompletion K => z ^ p))).preimage (finiteCoord_continuous v)

end IdeleProof
end OMA

open OMA.IdeleProof in
theorem OMA.solution : type_of% @OMA.S_mo_302964.main := by
  intro K _ _ p hp
  have : Group.FG (NumberField.RingOfIntegers K)ˣ :=
    Group.fg_iff_monoid_fg.mpr inferInstance
  have h := closed_diagonal_powers
    (Units.map (algebraMap (NumberField.RingOfIntegers K) K).toMonoidHom)
    (diagonal (K := K)) (divisor (K := K)) (ClassGroup.mk K)
    unit_ker class_ker p hp.ne_zero divisor_ker_open (divisor_ker_powers_closed p hp.ne_zero)
  convert h using 1
  ext x
  constructor
  · rintro ⟨a, y, rfl⟩
    exact ⟨(a, y), rfl⟩
  · rintro ⟨⟨a, y⟩, rfl⟩
    exact ⟨a, y, rfl⟩
