import OMAStatements.S_mo_503523

/-
Crux: For every scheme Y, every structure morphism s : Y ⟶ complexSpectrum
which is locally of finite type, every locally constructible subset E of the
Zariski space of Y, and every p : ComplexPoints s, if basePt p belongs to the
Zariski closure of E then p belongs to the closure of
{q : ComplexPoints s | basePt q ∈ E} in the pinned affine-chart topology.
-/

open Filter Set
open scoped Topology
universe u

namespace AnalyticUltra

variable {I : Type u} (D : Ultrafilter I)

def nullIdeal : Ideal (I → ℂ) where
  carrier := {f | ∀ᶠ i in (D : Filter I), f i = 0}
  zero_mem' := Eventually.of_forall fun _ => rfl
  add_mem' := by
    intro f g hf hg
    filter_upwards [hf, hg] with i hi hj
    change f i + g i = 0
    rw [hi, hj, add_zero]
  smul_mem' f g hg := by
    filter_upwards [hg] with i hi
    change f i * g i = _
    rw [hi, mul_zero]

lemma mem_null {f : I → ℂ} :
    f ∈ nullIdeal D ↔ ∀ᶠ i in (D : Filter I), f i = 0 := Iff.rfl

lemma not_mem_null {f : I → ℂ} (h : f ∉ nullIdeal D) :
    ∀ᶠ i in (D : Filter I), f i ≠ 0 := D.eventually_not.mpr (mt (mem_null D).mpr h)

lemma one_sub_mul_inv_mem {f : I → ℂ} (hf : f ∉ nullIdeal D) :
    1 - f * (fun i => (f i)⁻¹) ∈ nullIdeal D := by
  rw [mem_null]
  filter_upwards [not_mem_null D hf] with i hi
  change 1 - f i * (f i)⁻¹ = 0
  rw [mul_inv_cancel₀ hi, sub_self]

instance : (nullIdeal D).IsMaximal := by
  rw [Ideal.isMaximal_iff]
  refine ⟨?_, fun J f hJ hf hfJ => ?_⟩
  · rw [mem_null]
    exact fun h => (Filter.Eventually.exists h).elim fun i hi => one_ne_zero hi
  · have h₁ := hJ (one_sub_mul_inv_mem D hf)
    have h₂ := J.mul_mem_right (fun i => (f i)⁻¹) hfJ
    simpa using J.add_mem h₁ h₂

def K := (I → ℂ) ⧸ nullIdeal D

noncomputable instance : Field (K D) := Ideal.Quotient.field _

def convergent : Subring (I → ℂ) where
  carrier := {f | ∃ c, Tendsto f (D : Filter I) (𝓝 c)}
  zero_mem' := ⟨0, tendsto_const_nhds⟩
  one_mem' := ⟨1, tendsto_const_nhds⟩
  add_mem' := fun ⟨c, hc⟩ ⟨d, hd⟩ => ⟨c + d, hc.add hd⟩
  mul_mem' := fun ⟨c, hc⟩ ⟨d, hd⟩ => ⟨c * d, hc.mul hd⟩
  neg_mem' := fun ⟨c, hc⟩ => ⟨-c, hc.neg⟩

lemma mem_convergent {f : I → ℂ} :
    f ∈ convergent D ↔ ∃ c, Tendsto f (D : Filter I) (𝓝 c) := Iff.rfl

noncomputable def limit : convergent D →+* ℂ where
  toFun f := f.property.choose
  map_zero' := tendsto_nhds_unique (convergent D).zero_mem.choose_spec tendsto_const_nhds
  map_one' := tendsto_nhds_unique (convergent D).one_mem.choose_spec tendsto_const_nhds
  map_add' f g := tendsto_nhds_unique (f + g).property.choose_spec
    (f.property.choose_spec.add g.property.choose_spec)
  map_mul' f g := tendsto_nhds_unique (f * g).property.choose_spec
    (f.property.choose_spec.mul g.property.choose_spec)

lemma tendsto_limit (f : convergent D) : Tendsto f.val (D : Filter I) (𝓝 (limit D f)) :=
  f.property.choose_spec

lemma limit_zero_of_null {f : convergent D} (hf : f.val ∈ nullIdeal D) : limit D f = 0 :=
  tendsto_nhds_unique (tendsto_limit D f) (tendsto_const_nhds.congr' (Filter.EventuallyEq.symm ((mem_null D).mp hf)))

def smallNull : Ideal (convergent D) := (nullIdeal D).comap (convergent D).subtype

def R := (convergent D) ⧸ smallNull D
deriving CommRing

def inclusion : R D →+* K D := Ideal.quotientMap _ (convergent D).subtype le_rfl

lemma inclusion_injective : Function.Injective (inclusion D) :=
  Ideal.quotientMap_injective

noncomputable def standardPart : R D →+* ℂ :=
  Ideal.Quotient.lift _ (limit D) fun _ h => limit_zero_of_null D h

def mkK : (I → ℂ) →+* K D := Ideal.Quotient.mk _

def mkR : convergent D →+* R D := Ideal.Quotient.mk _

lemma mkK_eq_mkK {f g : I → ℂ} :
    mkK D f = mkK D g ↔ ∀ᶠ i in (D : Filter I), f i = g i := by
  change Ideal.Quotient.mk (nullIdeal D) f = Ideal.Quotient.mk (nullIdeal D) g ↔ _
  rw [← sub_eq_zero, ← map_sub, Ideal.Quotient.eq_zero_iff_mem, mem_null]
  simp only [Pi.sub_apply, sub_eq_zero]

lemma inclusion_mkR (f : convergent D) :
    inclusion D (mkR D f) = mkK D f.val := rfl

lemma standardPart_mkR (f : convergent D) :
    standardPart D (mkR D f) = limit D f := rfl

lemma tendsto_of_inclusion_eq {f : I → ℂ} {r : R D} (h : mkK D f = inclusion D r) :
    Tendsto f (D : Filter I) (𝓝 (standardPart D r)) := by
  obtain ⟨g, rfl⟩ : ∃ g, mkR D g = r := Ideal.Quotient.mk_surjective r
  rw [inclusion_mkR, mkK_eq_mkK] at h
  rw [standardPart_mkR]
  exact (tendsto_limit D g).congr' (Filter.EventuallyEq.symm h)

lemma convergent_or_inv (f : I → ℂ) :
    f ∈ convergent D ∨ (fun i => (f i)⁻¹) ∈ convergent D := by
  by_cases hf : ∃ b : ℝ, ∀ᶠ i in (D : Filter I), ‖f i‖ ≤ b
  · left
    obtain ⟨b, hb⟩ := hf
    obtain ⟨c, _, hc⟩ := (isCompact_closedBall (0 : ℂ) b).ultrafilter_le_nhds'
      (D.map f) (by
        change ∀ᶠ i in (D : Filter I), f i ∈ Metric.closedBall 0 b
        simpa only [Metric.mem_closedBall, dist_zero_right] using hb)
    exact ⟨c, hc⟩
  · right
    use 0
    apply Metric.tendsto_nhds.mpr
    intro ε hε
    have hb : ∀ᶠ i in (D : Filter I), (ε⁻¹ : ℝ) < ‖f i‖ := by
      simpa only [not_le] using D.eventually_not.mpr (fun h => hf ⟨ε⁻¹, h⟩)
    filter_upwards [hb] with i hi
    rw [dist_zero_right, norm_inv]
    exact (inv_lt_comm₀ ((inv_pos.mpr hε).trans hi) hε).mpr hi

instance : IsDomain (R D) := (inclusion_injective D).isDomain

noncomputable instance : Algebra (R D) (K D) := (inclusion D).toAlgebra

lemma mkK_inv {f : I → ℂ} : mkK D (fun i => (f i)⁻¹) = (mkK D f)⁻¹ := by
  by_cases hf : f ∈ nullIdeal D
  · have h₁ : mkK D f = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr hf
    have h₂ : mkK D (fun i => (f i)⁻¹) = 0 := by
      apply Ideal.Quotient.eq_zero_iff_mem.mpr
      filter_upwards [(mem_null D).mp hf] with i hi
      simp [hi]
    rw [h₁, h₂, inv_zero]
  · have h := Ideal.Quotient.eq_zero_iff_mem.mpr (one_sub_mul_inv_mem D hf)
    change mkK D (1 - f * _) = 0 at h
    rw [map_sub, map_one, map_mul, sub_eq_zero] at h
    exact eq_inv_of_mul_eq_one_right h.symm

lemma eq_map_or_inv (x : K D) :
    ∃ a : R D, x = algebraMap (R D) (K D) a ∨ x⁻¹ = algebraMap (R D) (K D) a := by
  obtain ⟨f, rfl⟩ : ∃ f, mkK D f = x := Ideal.Quotient.mk_surjective x
  rcases convergent_or_inv D f with hf | hf
  · exact ⟨mkR D ⟨f, hf⟩, Or.inl rfl⟩
  · exact ⟨mkR D ⟨_, hf⟩, Or.inr (mkK_inv D).symm⟩

instance : IsFractionRing (R D) (K D) :=
  isFractionRing_of_exists_eq_algebraMap_or_inv_eq_algebraMap_of_injective
    (eq_map_or_inv D) (inclusion_injective D)

instance : ValuationRing (R D) where
  toPreValuationRing := (ValuationRing.iff_isInteger_or_isInteger (R D) (K D)).mpr
    (fun x => by
      obtain ⟨a, ha | ha⟩ := eq_map_or_inv D x
      · exact Or.inl ⟨a, ha.symm⟩
      · exact Or.inr ⟨a, ha.symm⟩)
    |>.toPreValuationRing

end AnalyticUltra

open CategoryTheory AlgebraicGeometry Filter Set Topology
open scoped AlgebraicGeometry Topology
open OMA.S_mo_503523

namespace AnalyticChart

variable {X Y : Scheme.{u}} {U V W : X.Opens}

def liftC {A : Type u} [CommRing A] (p : A →+* ℂ) : A →+* ULift.{u} ℂ :=
  ULift.ringEquiv.symm.toRingHom.comp p

def lowerC {A : Type u} [CommRing A] (p : A →+* ULift.{u} ℂ) : A →+* ℂ :=
  ULift.ringEquiv.toRingHom.comp p

lemma liftC_lowerC {A : Type u} [CommRing A] (p : A →+* ULift.{u} ℂ) :
    liftC (lowerC p) = p := by ext; rfl

lemma lowerC_liftC {A : Type u} [CommRing A] (p : A →+* ℂ) :
    lowerC (liftC p) = p := by ext; rfl

noncomputable def cSpec {A : CommRingCat.{u}} (p : A →+* ℂ) : complexSpectrum ⟶ Spec A :=
  Spec.map (CommRingCat.ofHom (liftC p))

lemma cSpec_injective {A : CommRingCat.{u}} :
    Function.Injective (cSpec (A := A)) := by
  intro p q h
  have h' := congrArg CommRingCat.Hom.hom (Spec.map_injective h)
  change liftC p = liftC q at h'
  simpa only [lowerC_liftC] using congrArg lowerC h'

lemma cSpec_lowerC {A : CommRingCat.{u}} (p : A ⟶ .of (ULift.{u} ℂ)) :
    cSpec (lowerC p.hom) = Spec.map p := by
  simp only [cSpec, liftC_lowerC]
  rfl

lemma point_over (s : X ⟶ complexSpectrum) (hU : IsAffineOpen U) (p : AffineComplexPoints s hU) :
    (affineChart p).val = cSpec (A := Γ(X, U)) p.val ≫ hU.fromSpec := rfl

lemma chart_injective (s : X ⟶ complexSpectrum) (hU : IsAffineOpen U) :
    Function.Injective (affineChart (s := s) (hU := hU)) := by
  intro p q h
  apply Subtype.ext
  apply cSpec_injective (A := Γ(X, U))
  apply (cancel_mono hU.fromSpec).mp
  exact congrArg Subtype.val h

noncomputable def ringInChart {B : CommRingCat.{u}} (hU : IsAffineOpen U)
    (p : Spec B ⟶ X) (hp : Set.range p ⊆ U) : Γ(X, U) ⟶ B :=
  Spec.preimage (IsOpenImmersion.lift hU.fromSpec p (hU.range_fromSpec.symm ▸ hp))

lemma ringInChart_fac {B : CommRingCat.{u}} (hU : IsAffineOpen U)
    (p : Spec B ⟶ X) (hp : Set.range p ⊆ U) :
    Spec.map (ringInChart hU p hp) ≫ hU.fromSpec = p := by
  rw [ringInChart, Spec.map_preimage, IsOpenImmersion.lift_fac]

lemma ringInChart_fac_assoc {B : CommRingCat.{u}} {Z : Scheme.{u}}
    (hU : IsAffineOpen U) (p : Spec B ⟶ X) (hp : Set.range p ⊆ U) (f : X ⟶ Z) :
    Spec.map (ringInChart hU p hp) ≫ hU.fromSpec ≫ f = p ≫ f := by
  rw [← Category.assoc, ringInChart_fac]

lemma ringInChart_eq {B : CommRingCat.{u}} (hU : IsAffineOpen U)
    (p : Spec B ⟶ X) (hp : Set.range p ⊆ U) (a : Γ(X, U) ⟶ B)
    (ha : Spec.map a ≫ hU.fromSpec = p) : ringInChart hU p hp = a := by
  apply Spec.map_injective
  apply (cancel_mono hU.fromSpec).mp
  rw [ringInChart_fac, ha]

lemma range_in_open {B : Type u} [CommRing B] [IsLocalRing B]
    (p : Spec (.of B) ⟶ X) (hp : p (IsLocalRing.closedPoint B) ∈ U) :
    range p ⊆ U := by
  rintro z ⟨b, rfl⟩
  have hb : b ∈ p ⁻¹ᵁ U := by rw [Scheme.preimage_eq_top_of_closedPoint_mem p hp]; trivial
  exact hb

noncomputable def basePt {s : X ⟶ complexSpectrum} (p : ComplexPoints s) : X :=
  p.val (IsLocalRing.closedPoint (ULift.{u} ℂ))

noncomputable def toChart {s : X ⟶ complexSpectrum} (hU : IsAffineOpen U)
    (p : ComplexPoints s) (hp : basePt p ∈ U) : AffineComplexPoints s hU :=
  ⟨lowerC (ringInChart hU p.val (range_in_open p.val hp)).hom, by
    change cSpec _ ≫ hU.fromSpec ≫ s = _
    rw [cSpec_lowerC, ringInChart_fac_assoc, p.property]⟩

lemma toChart_fac {s : X ⟶ complexSpectrum} (hU : IsAffineOpen U)
    (p : ComplexPoints s) (hp : basePt p ∈ U) : affineChart (toChart hU p hp) = p := by
  apply Subtype.ext
  change cSpec _ ≫ hU.fromSpec = _
  rw [toChart, Subtype.coe_mk, cSpec_lowerC, ringInChart_fac]

lemma basePt_mem_chart {s : X ⟶ complexSpectrum} (hU : IsAffineOpen U)
    (p : AffineComplexPoints s hU) : basePt (affineChart p) ∈ U := by
  change basePt (affineChart p) ∈ (U : Set X)
  rw [← hU.range_fromSpec]
  exact ⟨cSpec p.val (IsLocalRing.closedPoint (ULift.{u} ℂ)), rfl⟩

lemma range_chart {s : X ⟶ complexSpectrum} (hU : IsAffineOpen U) :
    Set.range (affineChart (s := s) (hU := hU)) = {p | basePt p ∈ U} := by
  ext p
  constructor
  · rintro ⟨q, rfl⟩
    exact basePt_mem_chart hU q
  · intro hp
    exact ⟨toChart hU p hp, toChart_fac hU p hp⟩

lemma chart_continuous {s : X ⟶ complexSpectrum} (hU : IsAffineOpen U) :
    Continuous (affineChart (s := s) (hU := hU)) := by
  apply continuous_iff_coinduced_le.mpr
  exact (le_iSup (fun h : IsAffineOpen U =>
    TopologicalSpace.coinduced (affineChart (s := s) (hU := h)) inferInstance) hU).trans
    (le_iSup (fun T : X.Opens => ⨆ h : IsAffineOpen T,
      TopologicalSpace.coinduced (affineChart (s := s) (hU := h)) inferInstance) U)

lemma continuous_of_charts {s : X ⟶ complexSpectrum} {T : Type*} [TopologicalSpace T]
    (F : ComplexPoints s → T)
    (h : ∀ (U : X.Opens) (hU : IsAffineOpen U), Continuous (F ∘ affineChart (hU := hU))) :
    Continuous F := by
  apply continuous_iSup_dom.mpr
  intro U
  apply continuous_iSup_dom.mpr
  intro hU
  exact continuous_coinduced_dom.mpr (h U hU)

lemma eval_continuous {s : X ⟶ complexSpectrum} (hU : IsAffineOpen U) (a : Γ(X, U)) :
    Continuous fun p : AffineComplexPoints s hU => p.val a := by
  exact (continuous_apply a).comp continuous_induced_dom

lemma continuous_into_chart {A : Type*} [TopologicalSpace A] {s : X ⟶ complexSpectrum}
    {hU : IsAffineOpen U} {F : A → AffineComplexPoints s hU}
    (h : ∀ a : Γ(X, U), Continuous (fun x => (F x).val a)) : Continuous F :=
  continuous_induced_rng.mpr (continuous_pi h)

lemma tendsto_into_chart {A : Type*} {l : Filter A} {s : X ⟶ complexSpectrum}
    {hU : IsAffineOpen U} {F : A → AffineComplexPoints s hU} {q : AffineComplexPoints s hU}
    (h : ∀ a : Γ(X, U), Tendsto (fun x => (F x).val a) l (𝓝 (q.val a))) :
    Tendsto F l (𝓝 q) := by
  change Tendsto F l (@nhds _ (TopologicalSpace.induced
    (fun p : AffineComplexPoints s hU => fun a => p.val a) inferInstance) q)
  rw [nhds_induced, tendsto_comap_iff]
  exact tendsto_pi_nhds.mpr h

lemma chart_mem_basicOpen {s : X ⟶ complexSpectrum} (hU : IsAffineOpen U)
    (p : AffineComplexPoints s hU) (a : Γ(X, U)) :
    basePt (affineChart p) ∈ X.basicOpen a ↔ p.val a ≠ 0 := by
  change cSpec p.val (IsLocalRing.closedPoint (ULift.{u} ℂ)) ∈ hU.fromSpec ⁻¹ᵁ X.basicOpen a ↔ _
  rw [hU.fromSpec_preimage_basicOpen]
  change (liftC p.val a) ∉ (IsLocalRing.closedPoint (ULift.{u} ℂ)).asIdeal ↔ _
  change liftC p.val a ∉ IsLocalRing.maximalIdeal (ULift.{u} ℂ) ↔ _
  rw [IsLocalRing.maximalIdeal_eq_bot, Ideal.mem_bot]
  change ULift.up (p.val a) ≠ ULift.up 0 ↔ _
  simp

lemma cSpec_comp {A B : CommRingCat.{u}} (p : B →+* ℂ) (f : A ⟶ B) :
    cSpec (p.comp f.hom) = cSpec p ≫ Spec.map f := by
  unfold cSpec
  rw [← Spec.map_comp]
  rfl

noncomputable def chartRes {s : X ⟶ complexSpectrum} (hU : IsAffineOpen U)
    (hW : IsAffineOpen W) (h : W ≤ U) (p : AffineComplexPoints s hW) :
    AffineComplexPoints s hU :=
  ⟨p.val.comp (X.presheaf.map (homOfLE h).op).hom, by
    change cSpec _ ≫ hU.fromSpec ≫ s = _
    rw [cSpec_comp, Category.assoc, hU.map_fromSpec_assoc hW]
    exact p.property⟩

lemma chartRes_fac {s : X ⟶ complexSpectrum} (hU : IsAffineOpen U)
    (hW : IsAffineOpen W) (h : W ≤ U) (p : AffineComplexPoints s hW) :
    affineChart (chartRes hU hW h p) = affineChart p := by
  apply Subtype.ext
  change cSpec (p.val.comp _) ≫ hU.fromSpec = cSpec p.val ≫ hW.fromSpec
  rw [cSpec_comp, Category.assoc, hU.map_fromSpec hW]

lemma chartRes_continuous {s : X ⟶ complexSpectrum} (hU : IsAffineOpen U)
    (hW : IsAffineOpen W) (h : W ≤ U) :
    Continuous (chartRes (s := s) hU hW h) := by
  apply continuous_into_chart
  intro a
  exact eval_continuous hW ((X.presheaf.map (homOfLE h).op).hom a)

end AnalyticChart

namespace AnalyticChart

variable {X Y : Scheme.{u}} {U V W : X.Opens} {s : X ⟶ complexSpectrum}

noncomputable def basicLift (hU : IsAffineOpen U) (a : Γ(X, U))
    (p : {p : AffineComplexPoints s hU // p.val a ≠ 0}) :
    AffineComplexPoints s (hU.basicOpen a) :=
  toChart (hU.basicOpen a) (affineChart p.val) ((chart_mem_basicOpen hU p.val a).mpr p.property)

lemma basicLift_fac (hU : IsAffineOpen U) (a : Γ(X, U))
    (p : {p : AffineComplexPoints s hU // p.val a ≠ 0}) :
    affineChart (basicLift hU a p) = affineChart p.val :=
  toChart_fac ..

lemma basicLift_res (hU : IsAffineOpen U) (a b : Γ(X, U))
    (p : {p : AffineComplexPoints s hU // p.val a ≠ 0}) :
    (basicLift hU a p).val (algebraMap Γ(X, U) Γ(X, X.basicOpen a) b) = p.val.val b := by
  have h := chart_injective s hU
    (show affineChart (chartRes hU (hU.basicOpen a) (X.basicOpen_le a) (basicLift hU a p))
      = affineChart p.val by rw [chartRes_fac, basicLift_fac])
  exact congrArg (fun p : AffineComplexPoints s hU => p.val b) h

lemma basicLift_continuous (hU : IsAffineOpen U) (a : Γ(X, U)) :
    Continuous (basicLift (s := s) hU a) := by
  let := hU.isLocalization_basicOpen a
  apply continuous_into_chart
  intro b
  obtain ⟨⟨c, d⟩, hcd⟩ := IsLocalization.surj (Submonoid.powers a) b
  obtain ⟨n, hn⟩ := d.property
  have hval (p : {p : AffineComplexPoints s hU // p.val a ≠ 0}) :
      (basicLift hU a p).val b = p.val.val c / p.val.val a ^ n := by
    have e := congrArg (basicLift hU a p).val hcd
    simp only [map_mul, basicLift_res, ← hn, map_pow] at e
    exact (eq_div_iff (pow_ne_zero n p.property)).mpr e
  simp_rw [hval]
  exact ((eval_continuous hU c).comp continuous_subtype_val).div
    (((eval_continuous hU a).comp continuous_subtype_val).pow n)
    (fun p => pow_ne_zero n p.property)

lemma basic_domain_open (hU : IsAffineOpen U) (a : Γ(X, U)) :
    IsOpen {p : AffineComplexPoints s hU | p.val a ≠ 0} :=
  isOpen_ne_fun (eval_continuous hU a) continuous_const

lemma chart_isOpenMap (hU : IsAffineOpen U) :
    IsOpenMap (affineChart (s := s) (hU := hU)) := by
  intro O hO
  change IsOpen[⨆ (T : X.Opens) (hT : IsAffineOpen T),
    TopologicalSpace.coinduced (affineChart (s := s) (hU := hT)) inferInstance]
      (affineChart '' O)
  simp only [isOpen_iSup_iff]
  intro V hV
  change IsOpen (affineChart (s := s) (hU := hV) ⁻¹' (affineChart '' O))
  rw [isOpen_iff_mem_nhds]
  intro p hp
  obtain ⟨q, hq, he⟩ := hp
  have hxU : basePt (affineChart p) ∈ U := he ▸ basePt_mem_chart hU q
  obtain ⟨a, b, hab, hpab⟩ := exists_basicOpen_le_affine_inter hU hV
    (basePt (affineChart p)) ⟨hxU, basePt_mem_chart hV p⟩
  have hbU : X.basicOpen b ≤ U := hab ▸ X.basicOpen_le a
  let F := chartRes hU (hV.basicOpen b) hbU ∘ basicLift (s := s) hV b
  have hF : Continuous F := (chartRes_continuous hU _ _).comp (basicLift_continuous hV b)
  have hfac (r : {p : AffineComplexPoints s hV // p.val b ≠ 0}) :
      affineChart (F r) = affineChart r.val := by exact (chartRes_fac hU _ _ _).trans (basicLift_fac hV b r)
  have hp0 := (chart_mem_basicOpen hV p b).mp (hab ▸ hpab)
  have hFp : F ⟨p, hp0⟩ ∈ O := by
    have hEq : F ⟨p, hp0⟩ = q := chart_injective s hU ((hfac ⟨p, hp0⟩).trans he.symm)
    rwa [hEq]
  have hT := (basic_domain_open (s := s) hV b).isOpenMap_subtype_val _ (hO.preimage hF)
  refine mem_nhds_iff.mpr ⟨Subtype.val '' (F ⁻¹' O), ?_, hT, ⟨⟨p, hp0⟩, hFp, rfl⟩⟩
  rintro r ⟨t, ht, rfl⟩
  exact ⟨F t, ht, hfac t⟩

lemma chart_isOpenEmbedding (hU : IsAffineOpen U) :
    IsOpenEmbedding (affineChart (s := s) (hU := hU)) :=
  IsOpenEmbedding.of_continuous_injective_isOpenMap
    (chart_continuous hU) (chart_injective s hU) (chart_isOpenMap hU)

noncomputable def chartMap {sY : Y ⟶ complexSpectrum} (f : X ⟶ Y) (h : f ≫ sY = s)
    (hU : IsAffineOpen U) {V : Y.Opens} (hV : IsAffineOpen V) (i : U ≤ f ⁻¹ᵁ V)
    (p : AffineComplexPoints s hU) : AffineComplexPoints sY hV :=
  ⟨p.val.comp (f.appLE V U i).hom, by
    change cSpec _ ≫ hV.fromSpec ≫ sY = _
    rw [cSpec_comp, Category.assoc, hV.SpecMap_appLE_fromSpec_assoc f hU i, h]
    exact p.property⟩

lemma chartMap_fac {sY : Y ⟶ complexSpectrum} (f : X ⟶ Y) (h : f ≫ sY = s)
    (hU : IsAffineOpen U) {V : Y.Opens} (hV : IsAffineOpen V) (i : U ≤ f ⁻¹ᵁ V)
    (p : AffineComplexPoints s hU) :
    affineChart (chartMap f h hU hV i p) = analytificationMap f h (affineChart p) := by
  apply Subtype.ext
  change cSpec (p.val.comp _) ≫ hV.fromSpec = (cSpec p.val ≫ hU.fromSpec) ≫ f
  rw [cSpec_comp, Category.assoc, hV.SpecMap_appLE_fromSpec f hU i, Category.assoc]

lemma chartMap_continuous {sY : Y ⟶ complexSpectrum} (f : X ⟶ Y) (h : f ≫ sY = s)
    (hU : IsAffineOpen U) {V : Y.Opens} (hV : IsAffineOpen V) (i : U ≤ f ⁻¹ᵁ V) :
    Continuous (chartMap f h hU hV i) := by
  apply continuous_into_chart
  intro a
  exact eval_continuous hU ((f.appLE V U i).hom a)

end AnalyticChart

open CategoryTheory AlgebraicGeometry Filter Set Topology
open scoped AlgebraicGeometry Topology
open OMA.S_mo_503523 AnalyticChart AnalyticUltra

namespace AnalyticForward

universe v

lemma universallyClosed_of_ultrafilter {A B : Type v} [TopologicalSpace A] [TopologicalSpace B]
    (f : A → B)
    (h : ∀ (D : Ultrafilter A) (b : B), Tendsto f (D : Filter A) (𝓝 b) →
      ∃ a, f a = b ∧ (D : Filter A) ≤ 𝓝 a) :
    TopologicallyUniversallyClosed f := by
  intro Z _ g hg C hC
  let P := {p : Z × A // g p.1 = f p.2}
  let π : P → Z := fun p => p.val.1
  let σ : P → A := fun p => p.val.2
  change IsClosed (π '' C)
  apply isClosed_iff_ultrafilter.mpr
  intro z D hz hπ
  let E := Ultrafilter.ofComapInfPrincipal hπ
  have hE : (E : Filter P).map π = (D : Filter Z) :=
    congrArg Ultrafilter.toFilter (Ultrafilter.ofComapInfPrincipal_eq_of_map hπ)
  have hπz : Tendsto π (E : Filter P) (𝓝 z) := by rwa [Tendsto, hE]
  let F := E.map σ
  have hfb : Tendsto f (F : Filter A) (𝓝 (g z)) := by
    change Tendsto f (Filter.map σ (E : Filter P)) (𝓝 (g z))
    change Tendsto (fun p : P => f (σ p)) (E : Filter P) (𝓝 (g z))
    exact ((hg.tendsto z).comp hπz).congr fun p => p.property
  obtain ⟨a, ha, hFa⟩ := h F (g z) hfb
  let p : P := ⟨(z, a), ha.symm⟩
  have hp : Tendsto (fun q : P => q) (E : Filter P) (𝓝 p) :=
    tendsto_subtype_rng.mpr (hπz.prodMk_nhds hFa)
  exact ⟨p, hC.mem_of_tendsto hp (Ultrafilter.ofComapInfPrincipal_mem hπ), rfl⟩

lemma extend_eventually {I : Type v} (D : Ultrafilter I) {P : I → Prop} {A : Type*}
    (hP : ∀ᶠ i in (D : Filter I), P i) (f : ∀ i, P i → A) :
    ∃ g : I → A, ∀ᶠ i in (D : Filter I), ∃ hi : P i, g i = f i hi := by
  classical
  obtain ⟨i₀, hi₀⟩ := hP.exists
  refine ⟨fun i => if hi : P i then f i hi else f i₀ hi₀, ?_⟩
  filter_upwards [hP] with i hi
  exact ⟨hi, dif_pos hi⟩

variable {I : Type v} (D : Ultrafilter I)
variable {X Y : Scheme.{v}} {s : X ⟶ complexSpectrum} {U V W : X.Opens}

noncomputable def familyRing (hU : IsAffineOpen U) (p : I → AffineComplexPoints s hU) :
    Γ(X, U) →+* K D :=
  (mkK D).comp (RingHom.pi fun i => (p i).val)

noncomputable def genericPoint (hU : IsAffineOpen U) (p : I → AffineComplexPoints s hU) :
    Spec (.of (K D)) ⟶ X :=
  Spec.map (CommRingCat.ofHom (familyRing D hU p)) ≫ hU.fromSpec

lemma familyRing_eq (hU : IsAffineOpen U) (p q : I → AffineComplexPoints s hU)
    (h : ∀ᶠ i in (D : Filter I), p i = q i) :
    familyRing D hU p = familyRing D hU q := by
  ext a
  apply (mkK_eq_mkK D).mpr
  filter_upwards [h] with i hi
  change (p i).val a = (q i).val a
  rw [hi]

lemma genericPoint_range (hU : IsAffineOpen U) (p : I → AffineComplexPoints s hU) :
    Set.range (genericPoint D hU p) ⊆ U := by
  rintro z ⟨t, rfl⟩
  rw [← hU.range_fromSpec]
  exact ⟨Spec.map (CommRingCat.ofHom (familyRing D hU p)) t, rfl⟩

lemma generic_mem_basicOpen (hU : IsAffineOpen U) (p : I → AffineComplexPoints s hU)
    (a : Γ(X, U)) :
    genericPoint D hU p (IsLocalRing.closedPoint (K D)) ∈ X.basicOpen a ↔
      ∀ᶠ i in (D : Filter I), (p i).val a ≠ 0 := by
  change Spec.map (CommRingCat.ofHom (familyRing D hU p)) (IsLocalRing.closedPoint (K D)) ∈
    hU.fromSpec ⁻¹ᵁ X.basicOpen a ↔ _
  rw [hU.fromSpec_preimage_basicOpen]
  change mkK D (fun i => (p i).val a) ∉ IsLocalRing.maximalIdeal (K D) ↔ _
  rw [IsLocalRing.maximalIdeal_eq_bot, Ideal.mem_bot, ← map_zero (mkK D), mkK_eq_mkK]
  exact D.eventually_not.symm

lemma genericPoint_res (hU : IsAffineOpen U) (hW : IsAffineOpen W) (h : W ≤ U)
    (q : I → AffineComplexPoints s hW) :
    genericPoint D hU (fun i => chartRes hU hW h (q i)) = genericPoint D hW q := by
  have he :
      CommRingCat.ofHom (familyRing D hU (fun i => chartRes hU hW h (q i))) =
        X.presheaf.map (homOfLE h).op ≫ CommRingCat.ofHom (familyRing D hW q) := rfl
  rw [genericPoint, he, Spec.map_comp, Category.assoc, hU.map_fromSpec hW]
  rfl

noncomputable def modelRing (hU : IsAffineOpen U) (p : I → AffineComplexPoints s hU)
    (q : AffineComplexPoints s hU) (h : Tendsto p (D : Filter I) (𝓝 q)) :
    Γ(X, U) →+* R D :=
  (mkR D).comp ((RingHom.pi fun i => (p i).val).codRestrict (convergent D)
    fun a => ⟨q.val a, ((eval_continuous hU a).tendsto q).comp h⟩)

lemma inclusion_modelRing (hU : IsAffineOpen U) (p : I → AffineComplexPoints s hU)
    (q : AffineComplexPoints s hU) (h : Tendsto p (D : Filter I) (𝓝 q)) :
    (inclusion D).comp (modelRing D hU p q h) = familyRing D hU p := rfl

lemma standardPart_modelRing (hU : IsAffineOpen U) (p : I → AffineComplexPoints s hU)
    (q : AffineComplexPoints s hU) (h : Tendsto p (D : Filter I) (𝓝 q)) :
    (standardPart D).comp (modelRing D hU p q h) = q.val := by
  ext a
  exact tendsto_nhds_unique (tendsto_limit D _)
    (((eval_continuous hU a).tendsto q).comp h)

noncomputable def specInclusion : Spec (.of (K D)) ⟶ Spec (.of (R D)) :=
  Spec.map (CommRingCat.ofHom (inclusion D))

noncomputable def specStandardPart : complexSpectrum.{v} ⟶ Spec (.of (R D)) :=
  cSpec (standardPart D)

noncomputable def modelPoint (hU : IsAffineOpen U) (p : I → AffineComplexPoints s hU)
    (q : AffineComplexPoints s hU) (h : Tendsto p (D : Filter I) (𝓝 q)) :
    Spec (.of (R D)) ⟶ X :=
  Spec.map (CommRingCat.ofHom (modelRing D hU p q h)) ≫ hU.fromSpec

lemma specInclusion_modelPoint (hU : IsAffineOpen U) (p : I → AffineComplexPoints s hU)
    (q : AffineComplexPoints s hU) (h : Tendsto p (D : Filter I) (𝓝 q)) :
    specInclusion D ≫ modelPoint D hU p q h = genericPoint D hU p := by
  rw [specInclusion, modelPoint, ← Spec.map_comp_assoc]
  rfl

lemma specStandardPart_modelPoint (hU : IsAffineOpen U) (p : I → AffineComplexPoints s hU)
    (q : AffineComplexPoints s hU) (h : Tendsto p (D : Filter I) (𝓝 q)) :
    specStandardPart D ≫ modelPoint D hU p q h = (affineChart q).val := by
  rw [specStandardPart, modelPoint, ← Category.assoc, ← cSpec_comp]
  change cSpec ((standardPart D).comp (modelRing D hU p q h)) ≫ _ = _
  rw [standardPart_modelRing]
  rfl

lemma genericPoint_map {sY : Y ⟶ complexSpectrum} (f : X ⟶ Y) (hf : f ≫ sY = s)
    (hU : IsAffineOpen U) {V : Y.Opens} (hV : IsAffineOpen V) (i : U ≤ f ⁻¹ᵁ V)
    (p : I → AffineComplexPoints s hU) :
    genericPoint D hU p ≫ f = genericPoint D hV (fun t => chartMap f hf hU hV i (p t)) := by
  have he :
      CommRingCat.ofHom (familyRing D hV (fun t => chartMap f hf hU hV i (p t))) =
        f.appLE V U i ≫ CommRingCat.ofHom (familyRing D hU p) := rfl
  unfold genericPoint
  simp only [he, Spec.map_comp, Category.assoc]
  exact congrArg (fun m => Spec.map (CommRingCat.ofHom (familyRing D hU p)) ≫ m)
    (hV.SpecMap_appLE_fromSpec f hU i).symm

lemma special_tendsto (hU : IsAffineOpen U) (p : I → AffineComplexPoints s hU)
    (g : Spec (.of (R D)) ⟶ X)
    (hgeneric : specInclusion D ≫ g = genericPoint D hU p)
    (hbase : (specStandardPart D ≫ g) ≫ s = 𝟙 complexSpectrum) :
    Tendsto (fun i => affineChart (p i)) (D : Filter I)
      (𝓝 (⟨specStandardPart D ≫ g, hbase⟩ : ComplexPoints s)) := by
  let x := g (IsLocalRing.closedPoint (R D))
  obtain ⟨V, hV, hxV, _⟩ :=
    exists_isAffineOpen_mem_and_subset (X := X) (U := ⊤) (x := x) (by trivial)
  have hgV := range_in_open g hxV
  let α := ringInChart hV g hgV
  have hα : Spec.map α ≫ hV.fromSpec = g := ringInChart_fac ..
  let x₀ := genericPoint D hU p (IsLocalRing.closedPoint (K D))
  have hx₀U : x₀ ∈ U := genericPoint_range D hU p (mem_range_self _)
  have hx₀V : x₀ ∈ V := by
    change genericPoint D hU p _ ∈ V
    rw [← hgeneric]
    exact hgV ⟨_, rfl⟩
  obtain ⟨a, haV, hxa⟩ := hU.exists_basicOpen_le (V := V) ⟨x₀, hx₀V⟩ hx₀U
  have hpa := (generic_mem_basicOpen D hU p a).mp hxa
  obtain ⟨q, hq⟩ := extend_eventually D hpa (fun i hi => basicLift hU a ⟨p i, hi⟩)
  have hqU : ∀ᶠ i in (D : Filter I), chartRes hU (hU.basicOpen a) (X.basicOpen_le a) (q i) = p i := by
    filter_upwards [hq] with i hi
    obtain ⟨hi, he⟩ := hi
    rw [he]
    exact chart_injective s hU (by rw [chartRes_fac, basicLift_fac])
  have hqg : genericPoint D (hU.basicOpen a) q = genericPoint D hU p := by
    rw [← genericPoint_res D hU (hU.basicOpen a) (X.basicOpen_le a) q]
    unfold genericPoint
    rw [familyRing_eq D hU _ _ hqU]
  let r := fun i => chartRes hV (hU.basicOpen a) haV (q i)
  have hrg : genericPoint D hV r = genericPoint D hU p :=
    (genericPoint_res D hV (hU.basicOpen a) haV q).trans hqg
  have hrα : familyRing D hV r = (inclusion D).comp α.hom := by
    have he : CommRingCat.ofHom (familyRing D hV r) = α ≫ CommRingCat.ofHom (inclusion D) := by
      apply Spec.map_injective
      apply (cancel_mono hV.fromSpec).mp
      change genericPoint D hV r = Spec.map (α ≫ CommRingCat.ofHom (inclusion D)) ≫ hV.fromSpec
      rw [hrg, Spec.map_comp, Category.assoc, hα, ← hgeneric]
      rfl
    exact congrArg CommRingCat.Hom.hom he
  let β := (standardPart D).comp α.hom
  have hβ : cSpec β ≫ hV.fromSpec = specStandardPart D ≫ g := by
    change cSpec ((standardPart D).comp α.hom) ≫ hV.fromSpec = _
    rw [cSpec_comp (standardPart D) α, Category.assoc, hα]
    rfl
  let q₀ : AffineComplexPoints s hV := ⟨β, by
    change cSpec β ≫ hV.fromSpec ≫ s = _
    rw [← Category.assoc, hβ, hbase]⟩
  have hq₀ : affineChart q₀ = (⟨specStandardPart D ≫ g, hbase⟩ : ComplexPoints s) :=
    Subtype.ext hβ
  have hr : Tendsto r (D : Filter I) (𝓝 q₀) := by
    apply tendsto_into_chart
    intro b
    apply tendsto_of_inclusion_eq D
    exact DFunLike.congr_fun hrα b
  rw [← hq₀]
  apply ((chart_continuous hV).tendsto q₀ |>.comp hr).congr'
  filter_upwards [hqU] with i hi
  change affineChart (r i) = affineChart (p i)
  rw [← hi, chartRes_fac, chartRes_fac]

end AnalyticForward

namespace AnalyticForward

open CategoryTheory AlgebraicGeometry Filter Set Topology
open scoped AlgebraicGeometry Topology
open OMA.S_mo_503523 AnalyticChart AnalyticUltra

lemma universallyClosed_analytic {X Y : Scheme.{v}} (sX : X ⟶ complexSpectrum)
    (sY : Y ⟶ complexSpectrum) (f : X ⟶ Y) (overBase : f ≫ sY = sX)
    [QuasiCompact f] (hf : UniversallyClosed f) :
    TopologicallyUniversallyClosed (analytificationMap f overBase) := by
  apply universallyClosed_of_ultrafilter
  intro D y hy
  obtain ⟨V, hV, hyV, _⟩ :=
    exists_isAffineOpen_mem_and_subset (X := Y) (U := ⊤) (x := basePt y) (by trivial)
  let yV := toChart hV y hyV
  have hevent : ∀ᶠ p in (D : Filter (ComplexPoints sX)), basePt p ∈ f ⁻¹ᵁ V := by
    have hOpen := (chart_isOpenEmbedding (s := sY) hV).isOpen_range
    rw [range_chart hV] at hOpen
    have he := hy.eventually (hOpen.mem_nhds hyV)
    exact he.mono (fun _ hp => hp)
  obtain ⟨T, hT, hcover⟩ := isCompact_iff_finite_and_eq_biUnion_affineOpens.mp
    (f.isCompact_preimage hV.isCompact)
  have hall : ∀ᶠ p in (D : Filter (ComplexPoints sX)),
      ∃ U ∈ T, basePt p ∈ (U : X.Opens) := by
    filter_upwards [hevent] with p hp
    simpa [hcover] using hp
  obtain ⟨U, hUT, hUevent⟩ := (D.eventually_exists_mem_iff hT).mp hall
  have hUV : (U : X.Opens) ≤ f ⁻¹ᵁ V := by
    rw [hcover]
    exact le_iSup_of_le U (le_iSup_of_le hUT le_rfl)
  obtain ⟨p, hp⟩ := extend_eventually D hUevent (fun t ht => toChart U.property t ht)
  have hpfac : ∀ᶠ t in (D : Filter (ComplexPoints sX)), affineChart (p t) = t := by
    filter_upwards [hp] with t ht
    obtain ⟨ht, he⟩ := ht
    exact (congrArg affineChart he).trans (toChart_fac U.property t ht)
  let r := fun t => chartMap f overBase U.property hV hUV (p t)
  have hrfa : (fun t => analytificationMap f overBase t) =ᶠ[(D : Filter (ComplexPoints sX))]
      (fun t => affineChart (r t)) := by
    filter_upwards [hpfac] with t ht
    change analytificationMap f overBase t =
      affineChart (chartMap f overBase U.property hV hUV (p t))
    exact ((chartMap_fac f overBase U.property hV hUV (p t)).trans
      (congrArg (analytificationMap f overBase) ht)).symm
  have hr : Tendsto r (D : Filter (ComplexPoints sX)) (𝓝 yV) := by
    apply (chart_isOpenEmbedding hV).tendsto_nhds_iff.mpr
    change Tendsto (fun t => affineChart (r t)) (D : Filter (ComplexPoints sX))
      (𝓝 (affineChart yV))
    rw [show affineChart yV = y from toChart_fac hV y hyV]
    exact hy.congr' hrfa
  let i₁ := genericPoint D U.property p
  let i₂ := modelPoint D hV r yV hr
  have hComm : i₁ ≫ f = specInclusion D ≫ i₂ := by
    change genericPoint D U.property p ≫ f = specInclusion D ≫ modelPoint D hV r yV hr
    rw [specInclusion_modelPoint, genericPoint_map D f overBase U.property hV hUV]
  let S : ValuativeCommSq f :=
    { R := R D
      K := K D
      i₁ := i₁
      i₂ := i₂
      commSq := ⟨hComm⟩ }
  have hex : ValuativeCriterion.Existence f := by
    rw [UniversallyClosed.eq_valuativeCriterion] at hf
    exact hf.1
  obtain ⟨g, hg₁, hg₂⟩ := (hex S).exists_lift
  change specInclusion D ≫ g = i₁ at hg₁
  change g ≫ f = i₂ at hg₂
  have hgf : (specStandardPart D ≫ g) ≫ f = y.val := by
    rw [Category.assoc, hg₂]
    change specStandardPart D ≫ modelPoint D hV r yV hr = y.val
    exact (specStandardPart_modelPoint D hV r yV hr).trans
      (congrArg Subtype.val (toChart_fac hV y hyV))
  have hgs : (specStandardPart D ≫ g) ≫ sX = 𝟙 complexSpectrum := by
    calc
      _ = (specStandardPart D ≫ g) ≫ (f ≫ sY) :=
        congrArg (fun m => (specStandardPart D ≫ g) ≫ m) overBase.symm
      _ = ((specStandardPart D ≫ g) ≫ f) ≫ sY := (Category.assoc ..).symm
      _ = _ := (congrArg (fun m => m ≫ sY) hgf).trans y.property
  let x : ComplexPoints sX := ⟨specStandardPart D ≫ g, hgs⟩
  refine ⟨x, Subtype.ext hgf, ?_⟩
  have hx := special_tendsto D U.property p g hg₁ hgs
  exact tendsto_id'.mp (show Tendsto id _ (𝓝 x) from hx.congr' hpfac)

end AnalyticForward


namespace AnalyticChart

variable {X Y : Scheme.{u}} {U : X.Opens} {s : X ⟶ complexSpectrum}

noncomputable def structureRing (s : X ⟶ complexSpectrum) (hU : IsAffineOpen U) :
    CommRingCat.of (ULift.{u} ℂ) ⟶ Γ(X, U) :=
  Spec.preimage (hU.fromSpec ≫ s)

lemma structureRing_spec (s : X ⟶ complexSpectrum) (hU : IsAffineOpen U) :
    Spec.map (structureRing s hU) = hU.fromSpec ≫ s :=
  Spec.map_preimage _

lemma structureRing_finiteType (s : X ⟶ complexSpectrum) [LocallyOfFiniteType s]
    (hU : IsAffineOpen U) : (structureRing s hU).hom.FiniteType := by
  apply (HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType)).mp
  rw [structureRing_spec]
  infer_instance

lemma section_ringHom (hU : IsAffineOpen U) (q : AffineComplexPoints s hU) :
    (liftC q.val).comp (structureRing s hU).hom = RingHom.id _ := by
  have h : structureRing s hU ≫ CommRingCat.ofHom (liftC q.val) = 𝟙 _ := by
    apply Spec.map_injective
    rw [Spec.map_comp, Spec.map_id, structureRing_spec]
    exact q.property
  exact congrArg CommRingCat.Hom.hom h

lemma affinePoint_surjective (hU : IsAffineOpen U) (q : AffineComplexPoints s hU) :
    Function.Surjective (liftC q.val) :=
  fun z => ⟨(structureRing s hU).hom z, DFunLike.congr_fun (section_ringHom hU q) z⟩

lemma basePt_chart_eq (hU : IsAffineOpen U) (q : AffineComplexPoints s hU) :
    basePt (affineChart q) =
      hU.fromSpec ⟨RingHom.ker (liftC q.val), RingHom.ker_isPrime _⟩ := by
  change hU.fromSpec (cSpec q.val (IsLocalRing.closedPoint (ULift.{u} ℂ))) = _
  apply congrArg hU.fromSpec
  apply PrimeSpectrum.ext
  ext x
  change liftC q.val x ∈ IsLocalRing.maximalIdeal (ULift.{u} ℂ) ↔ liftC q.val x = 0
  rw [IsLocalRing.maximalIdeal_eq_bot, Ideal.mem_bot]

lemma basePt_closed [LocallyOfFiniteType s] (p : ComplexPoints s) :
    basePt p ∈ closedPoints X := by
  let : JacobsonSpace X := LocallyOfFiniteType.jacobsonSpace s
  obtain ⟨U, hU, hpU, _⟩ :=
    exists_isAffineOpen_mem_and_subset (X := X) (U := ⊤) (x := basePt p) (by trivial)
  let q := toChart hU p hpU
  rw [← toChart_fac hU p hpU, basePt_chart_eq]
  change (⟨RingHom.ker (liftC q.val), RingHom.ker_isPrime _⟩ : Spec Γ(X, U)) ∈
    hU.fromSpec ⁻¹' closedPoints X
  rw [hU.fromSpec.isOpenEmbedding.preimage_closedPoints]
  exact (PrimeSpectrum.isClosed_singleton_iff_isMaximal _).mpr
    (RingHom.ker_isMaximal_of_surjective _ (affinePoint_surjective hU q))

lemma exists_affinePoint_of_maximal (hU : IsAffineOpen U) [LocallyOfFiniteType s]
    (m : Ideal Γ(X, U)) (hm : m.IsMaximal) :
    ∃ q : AffineComplexPoints s hU, RingHom.ker (liftC q.val) = m := by
  let := Ideal.Quotient.field m
  let f := (Ideal.Quotient.mk m).comp (structureRing s hU).hom
  have hft : f.FiniteType := (RingHom.FiniteType.of_surjective _ Ideal.Quotient.mk_surjective).comp
    (structureRing_finiteType s hU)
  let g := f.comp (ULift.ringEquiv.symm : ℂ ≃+* ULift.{u} ℂ).toRingHom
  have hgt : g.FiniteType := hft.comp
    (RingHom.FiniteType.of_surjective _ ULift.ringEquiv.symm.surjective)
  have hg := IsAlgClosed.ringHom_bijective_of_isIntegral g
    (RingHom.Finite.to_isIntegral (RingHom.finite_iff_finiteType_of_isJacobsonRing.mpr hgt))
  have hf : Function.Bijective f := by
    have hEq : f = g.comp (ULift.ringEquiv : ULift.{u} ℂ ≃+* ℂ).toRingHom := rfl
    rw [hEq]
    exact hg.comp ULift.ringEquiv.bijective
  let e := RingEquiv.ofBijective f hf
  let p := e.symm.toRingHom.comp (Ideal.Quotient.mk m)
  have hsection : p.comp (structureRing s hU).hom = RingHom.id _ := by
    apply RingHom.ext
    exact e.symm_apply_apply
  have hspec : cSpec (lowerC p) ≫ hU.fromSpec ≫ s = 𝟙 _ := by
    calc
      cSpec (lowerC p) ≫ hU.fromSpec ≫ s =
          Spec.map (CommRingCat.ofHom p) ≫ Spec.map (structureRing s hU) :=
        congrArg₂ (· ≫ ·) (cSpec_lowerC (CommRingCat.ofHom p))
          (structureRing_spec s hU).symm
      _ = 𝟙 _ := ?_
    rw [← Spec.map_comp]
    have he : structureRing s hU ≫ CommRingCat.ofHom p = 𝟙 _ := by
      exact CommRingCat.hom_ext hsection
    rw [he, Spec.map_id]
  refine ⟨⟨lowerC p, hspec⟩, ?_⟩
  change RingHom.ker (liftC (lowerC p)) = m
  rw [liftC_lowerC]
  ext a
  change e.symm (Ideal.Quotient.mk m a) = 0 ↔ a ∈ m
  rw [← e.symm.map_zero, e.symm.injective.eq_iff, Ideal.Quotient.eq_zero_iff_mem]

lemma basePt_surj_closed [LocallyOfFiniteType s] {x : X} (hx : x ∈ closedPoints X) :
    ∃ p : ComplexPoints s, basePt p = x := by
  obtain ⟨U, hU, hxU, _⟩ :=
    exists_isAffineOpen_mem_and_subset (X := X) (U := ⊤) (x := x) (by trivial)
  change x ∈ (U : Set X) at hxU
  rw [← hU.range_fromSpec] at hxU
  obtain ⟨t, ht⟩ := hxU
  have htc : IsClosed ({t} : Set (Spec Γ(X, U))) :=
    preimage_closedPoints_subset hU.fromSpec.isOpenEmbedding.injective
      hU.fromSpec.continuous (show hU.fromSpec t ∈ closedPoints X from ht.symm ▸ hx)
  obtain ⟨q, hq⟩ := exists_affinePoint_of_maximal (s := s) hU t.asIdeal
    ((PrimeSpectrum.isClosed_singleton_iff_isMaximal t).mp htc)
  refine ⟨affineChart q, ?_⟩
  rw [basePt_chart_eq, ← ht]
  exact congrArg hU.fromSpec (PrimeSpectrum.ext hq)

lemma basePt_injective (s : X ⟶ complexSpectrum) :
    Function.Injective (basePt (s := s)) := by
  intro p q hpq
  obtain ⟨U, hU, hpU, _⟩ :=
    exists_isAffineOpen_mem_and_subset (X := X) (U := ⊤) (x := basePt p) (by trivial)
  have hqU := hpq ▸ hpU
  let p' := toChart hU p hpU
  let q' := toChart hU q hqU
  have hp' : affineChart p' = p := toChart_fac ..
  have hq' : affineChart q' = q := toChart_fac ..
  rw [← hp', ← hq']
  have hk : RingHom.ker (liftC p'.val) = RingHom.ker (liftC q'.val) := by
    rw [← hp', ← hq', basePt_chart_eq, basePt_chart_eq] at hpq
    exact congrArg PrimeSpectrum.asIdeal (hU.fromSpec.isOpenEmbedding.injective hpq)
  congr 1
  apply Subtype.ext
  have he : liftC p'.val = liftC q'.val := by
    apply RingHom.ext
    intro a
    let z := liftC p'.val a
    have hpz : liftC p'.val ((structureRing s hU).hom z) = z :=
      DFunLike.congr_fun (section_ringHom hU p') z
    have hqz : liftC q'.val ((structureRing s hU).hom z) = z :=
      DFunLike.congr_fun (section_ringHom hU q') z
    have hz : a - (structureRing s hU).hom z ∈ RingHom.ker (liftC p'.val) := by
      change liftC p'.val (a - (structureRing s hU).hom z) = 0
      rw [map_sub, hpz]
      exact sub_self _
    rw [hk] at hz
    change liftC q'.val (a - (structureRing s hU).hom z) = 0 at hz
    rw [map_sub, hqz] at hz
    exact (sub_eq_zero.mp hz).symm
  simpa only [lowerC_liftC] using congrArg lowerC he

end AnalyticChart

namespace AnalyticChart

variable {X Y : Scheme.{u}} {sX : X ⟶ complexSpectrum} {sY : Y ⟶ complexSpectrum}

lemma basePt_analytic (f : X ⟶ Y) (hf : f ≫ sY = sX) (p : ComplexPoints sX) :
    basePt (analytificationMap f hf p) = f (basePt p) := rfl

lemma basePt_continuous : Continuous (basePt (s := sX)) := by
  apply continuous_of_charts
  intro U hU
  apply continuous_def.mpr
  intro O hO
  rw [isOpen_iff_mem_nhds]
  intro p hp
  let V : X.Opens := ⟨O, hO⟩
  have hp' : basePt (affineChart p) ∈ V := hp
  obtain ⟨a, ha, hpa⟩ := hU.exists_basicOpen_le (V := V)
    ⟨basePt (affineChart p), hp'⟩ (basePt_mem_chart hU p)
  refine Filter.mem_of_superset ((basic_domain_open hU a).mem_nhds
    ((chart_mem_basicOpen hU p a).mp hpa)) ?_
  intro q hq
  exact ha ((chart_mem_basicOpen hU q a).mpr hq)

lemma analytificationMap_continuous (f : X ⟶ Y) (hf : f ≫ sY = sX) :
    Continuous (analytificationMap f hf) := by
  apply continuous_of_charts
  intro U hU
  rw [continuous_iff_continuousAt]
  intro p
  let y := f (basePt (affineChart p))
  obtain ⟨V, hV, hy, _⟩ :=
    exists_isAffineOpen_mem_and_subset (X := Y) (U := ⊤) (x := y) (by trivial)
  have hpV : basePt (affineChart p) ∈ f ⁻¹ᵁ V := hy
  obtain ⟨a, ha, hpa⟩ := hU.exists_basicOpen_le (V := f ⁻¹ᵁ V)
    ⟨basePt (affineChart p), hpV⟩ (basePt_mem_chart hU p)
  have hp' := (chart_mem_basicOpen hU p a).mp hpa
  let E : Set (AffineComplexPoints sX hU) := {q | q.val a ≠ 0}
  have hE : IsOpen E := basic_domain_open hU a
  apply ContinuousWithinAt.continuousAt (s := E) ?_ (hE.mem_nhds hp')
  apply (continuousOn_iff_continuous_domRestrict.mpr ?_) p hp'
  have hF := (chart_continuous hV).comp
    ((chartMap_continuous f hf (hU.basicOpen a) hV ha).comp (basicLift_continuous hU a))
  refine hF.congr ?_
  intro q
  change affineChart (chartMap f hf (hU.basicOpen a) hV ha (basicLift hU a q)) =
    analytificationMap f hf (affineChart q.val)
  rw [chartMap_fac, basicLift_fac]

end AnalyticChart

namespace AnalyticReverse

open AnalyticChart TopologicalSpace

lemma constructible_contains_locallyClosed {T : Type*} [TopologicalSpace T]
    {E : Set T} (hE : IsConstructible E) :
    ∀ x ∈ E, ∃ A : Set T, IsLocallyClosed A ∧ x ∈ A ∧ A ⊆ E := by
  let P (S : Set T) := ∀ x ∈ S, ∃ A : Set T, IsLocallyClosed A ∧ x ∈ A ∧ A ⊆ S
  suffices P E ∧ P Eᶜ from this.1
  induction hE using IsConstructible.empty_union_induction
  case open_retrocompact U hU _ =>
    exact ⟨fun x hx => ⟨U, hU.isLocallyClosed, hx, Subset.rfl⟩,
      fun x hx => ⟨Uᶜ, hU.isClosed_compl.isLocallyClosed, hx, Subset.rfl⟩⟩
  case union A _ B _ hA hB =>
    constructor
    · rintro x (hx | hx)
      · obtain ⟨C, hC, hxC, hCA⟩ := hA.1 x hx
        exact ⟨C, hC, hxC, hCA.trans subset_union_left⟩
      · obtain ⟨C, hC, hxC, hCB⟩ := hB.1 x hx
        exact ⟨C, hC, hxC, hCB.trans subset_union_right⟩
    · intro x hx
      obtain ⟨C, hC, hxC, hCA⟩ := hA.2 x (fun ha => hx (Or.inl ha))
      obtain ⟨D, hD, hxD, hDB⟩ := hB.2 x (fun hb => hx (Or.inr hb))
      exact ⟨C ∩ D, hC.inter hD, ⟨hxC, hxD⟩, fun _ hy hz =>
        hz.elim (hCA hy.1) (hDB hy.2)⟩
  case compl A _ hA =>
    exact ⟨hA.2, by simpa only [compl_compl] using hA.1⟩

lemma locallyConstructible_nonempty_closedPoints {T : Type*} [TopologicalSpace T]
    [JacobsonSpace T] {E : Set T} (hE : IsLocallyConstructible E) (hne : E.Nonempty) :
    (E ∩ closedPoints T).Nonempty := by
  obtain ⟨x, hx⟩ := hne
  obtain ⟨U, hUx, hU, hEU⟩ := hE x
  have hxu : x ∈ U := mem_of_mem_nhds hUx
  obtain ⟨A, hA, hxA, hAE⟩ := constructible_contains_locallyClosed hEU ⟨x, hxu⟩ hx
  have hAi := hA.image hU.isOpenEmbedding_subtypeVal.isInducing
    (show IsLocallyClosed (range (Subtype.val : U → T)) by
      rw [Subtype.range_coe]
      exact hU.isLocallyClosed)
  obtain ⟨z, ⟨y, hy, rfl⟩, hzc⟩ :=
    nonempty_inter_closedPoints ((show A.Nonempty from ⟨_, hxA⟩).image Subtype.val) hAi
  exact ⟨y, hAE hy, hzc⟩

lemma locallyConstructible_compl {T : Type*} [TopologicalSpace T]
    {E : Set T} (hE : IsLocallyConstructible E) :
    IsLocallyConstructible Eᶜ := by
  intro x
  obtain ⟨U, hUx, hU, hEU⟩ := hE x
  exact ⟨U, hUx, hU, hEU.compl⟩

lemma closed_locallyConstructible {X : Scheme.{u}} [IsLocallyNoetherian X]
    {C : Set X} (hC : IsClosed C) : IsLocallyConstructible C := by
  have hO : IsLocallyConstructible Cᶜ := by
    apply IsLocallyConstructible.of_isOpenCover X.affineCover.isOpenCover_opensRange
    intro i
    let U := (X.affineCover.f i).opensRange
    have hUa : IsAffineOpen U := isAffineOpen_opensRange _
    let : IsNoetherianRing Γ(X, U) := IsLocallyNoetherian.component_noetherian ⟨U, hUa⟩
    let : NoetherianSpace U := noetherianSpace_of_isAffineOpen U hUa
    have hr : IsRetrocompact (Subtype.val ⁻¹' Cᶜ : Set U) :=
      fun _ _ _ => NoetherianSpace.isCompact _
    exact hr.isLocallyConstructible (hC.isOpen_compl.preimage continuous_subtype_val)
  simpa only [compl_compl] using locallyConstructible_compl hO

end AnalyticReverse

namespace AnalyticDensity

open AnalyticChart TopologicalSpace Polynomial

abbrev K := ULift.{u} ℂ

abbrev CP (A : Type u) [CommRing A] [Algebra K.{u} A] := A →ₐ[K.{u}] K.{u}

def value {A : Type u} [CommRing A] [Algebra K.{u} A] (p : CP A) (a : A) : ℂ :=
  (p a).down

noncomputable instance {A : Type u} [CommRing A] [Algebra K.{u} A] : TopologicalSpace (CP A) :=
  induced value inferInstance

lemma continuous_value {A : Type u} [CommRing A] [Algebra K.{u} A] (a : A) :
    Continuous (fun p : CP A => value p a) :=
  (continuous_apply a).comp (continuous_induced_dom (f := value (A := A)))

lemma continuous_cp {A : Type u} [CommRing A] [Algebra K.{u} A]
    {T : Type*} [TopologicalSpace T] {p : T → CP A}
    (h : ∀ a : A, Continuous fun t => value (p t) a) : Continuous p :=
  continuous_induced_rng.mpr (continuous_pi h)

noncomputable abbrev str (A : Type u) [CommRing A] [Algebra K.{u} A] :=
  Spec.map (CommRingCat.ofHom (algebraMap K.{u} A))

noncomputable def cpToPoint {A : Type u} [CommRing A] [Algebra K.{u} A] (p : CP A) :
    ComplexPoints (str A) :=
  ⟨Spec.map (CommRingCat.ofHom p.toRingHom), by
    rw [← Spec.map_comp, ← Spec.map_id]
    congr 1
    exact CommRingCat.hom_ext (RingHom.ext p.commutes)⟩

noncomputable def pointToCP {A : Type u} [CommRing A] [Algebra K.{u} A]
    (p : ComplexPoints (str A)) : CP A :=
  { (Spec.preimage p.val).hom with
    commutes' := fun z => by
      have e : CommRingCat.ofHom (algebraMap K.{u} A) ≫ Spec.preimage p.val = 𝟙 _ := by
        apply Spec.map_injective
        rw [Spec.map_comp, Spec.map_preimage, Spec.map_id]
        exact p.property
      exact DFunLike.congr_fun (congrArg CommRingCat.Hom.hom e) z }

lemma cpToPoint_pointToCP {A : Type u} [CommRing A] [Algebra K.{u} A]
    (p : ComplexPoints (str A)) : cpToPoint (pointToCP p) = p := by
  apply Subtype.ext
  exact Spec.map_preimage p.val

lemma pointToCP_cpToPoint {A : Type u} [CommRing A] [Algebra K.{u} A] (p : CP A) :
    pointToCP (cpToPoint p) = p := by
  apply AlgHom.ext
  intro a
  change (Spec.preimage (Spec.map (CommRingCat.ofHom p.toRingHom))).hom a = _
  rw [Spec.preimage_map]
  rfl

lemma cpToPoint_continuous {A : Type u} [CommRing A] [Algebra K.{u} A] :
    Continuous (cpToPoint (A := A)) := by
  let h : IsAffineOpen (⊤ : (Spec (.of A)).Opens) := isAffineOpen_top _
  let : IsIso h.fromSpec := by
    change IsIso (isAffineOpen_top (Spec (.of A))).fromSpec
    rw [IsAffineOpen.fromSpec_top]
    infer_instance
  let j := Spec.preimage (inv h.fromSpec)
  let q (p : CP A) := toChart h (cpToPoint p) (by trivial)
  have hq (p : CP A) :
      (q p).val = lowerC (p.toRingHom.comp j.hom) := by
    change lowerC (ringInChart h (cpToPoint p).val (range_in_open _ (by trivial : basePt (cpToPoint p) ∈ (⊤ : (Spec (.of A)).Opens)))).hom = _
    have he : ringInChart h (cpToPoint p).val (range_in_open _ (by trivial : basePt (cpToPoint p) ∈ (⊤ : (Spec (.of A)).Opens))) = j ≫ CommRingCat.ofHom p.toRingHom := by
      apply ringInChart_eq
      rw [Spec.map_comp, Category.assoc]
      change Spec.map (CommRingCat.ofHom p.toRingHom) ≫
        Spec.map (Spec.preimage (inv h.fromSpec)) ≫ h.fromSpec = _
      rw [Spec.map_preimage, IsIso.inv_hom_id, Category.comp_id]
      rfl
    rw [he]
    rfl
  have hc : Continuous q := continuous_into_chart (fun a => by
    simp only [hq]
    exact continuous_value (j.hom a))
  exact ((chart_continuous h).comp hc).congr (fun p => toChart_fac h (cpToPoint p) _)

lemma pointToCP_continuous {A : Type u} [CommRing A] [Algebra K.{u} A] :
    Continuous (pointToCP (A := A)) := by
  apply continuous_of_charts
  intro U hU
  apply continuous_cp
  intro a
  have he (q : AffineComplexPoints (str A) hU) :
      (pointToCP (affineChart q) a).down = q.val ((Spec.preimage hU.fromSpec).hom a) := by
    change ((Spec.preimage ((affineChart q).val)).hom a).down = _
    let B : CommRingCat.{u} := Γ(Spec (.of A), U)
    let r : B →+* ℂ := q.val
    let l : B ⟶ CommRingCat.of K.{u} := CommRingCat.ofHom (R := ↥B) (S := K.{u}) (liftC (A := ↥B) r)
    have hc : (affineChart q).val = Spec.map (Spec.preimage hU.fromSpec ≫ l) := by
      rw [Spec.map_comp, Spec.map_preimage]
      exact point_over (str A) hU q
    rw [hc, Spec.preimage_map]
    rfl
  change Continuous (fun q : AffineComplexPoints (str A) hU =>
    (pointToCP (affineChart q) a).down)
  simp only [he]
  exact eval_continuous hU ((Spec.preimage hU.fromSpec).hom a)

noncomputable def cpHomeo (A : Type u) [CommRing A] [Algebra K.{u} A] : CP A ≃ₜ ComplexPoints (str A) where
  toFun := cpToPoint
  invFun := pointToCP
  left_inv := pointToCP_cpToPoint
  right_inv := cpToPoint_pointToCP
  continuous_toFun := cpToPoint_continuous
  continuous_invFun := pointToCP_continuous

lemma cpToPoint_ker {A : Type u} [CommRing A] [Algebra K.{u} A] (p : CP A) :
    basePt (cpToPoint p) = (⟨RingHom.ker p.toRingHom, RingHom.ker_isPrime _⟩ : PrimeSpectrum A) := by
  apply PrimeSpectrum.ext
  ext a
  change p a ∈ IsLocalRing.maximalIdeal K.{u} ↔ p a = 0
  rw [IsLocalRing.maximalIdeal_eq_bot, Ideal.mem_bot]

lemma exists_close_root (P : ℂ[X]) (hP : P.Monic) (c : ℂ) (ε : ℝ) (hε : 0 < ε)
    (hsmall : ‖P.eval c‖ < ε ^ P.natDegree) :
    ∃ z, P.eval z = 0 ∧ ‖z - c‖ < ε := by
  by_contra! hn
  have hs := IsAlgClosed.splits P
  have he := hs.eval_eq_prod_roots_of_monic hP c
  have hnorm (s : Multiset ℂ) :
      ‖(s.map (fun a => c - a)).prod‖ = (s.map (fun a => ‖c - a‖)).prod := by
    induction s using Multiset.induction_on with
    | empty => simp
    | cons a s ih => simp [norm_mul, ih]
  rw [he, hnorm] at hsmall
  apply (not_le_of_gt hsmall)
  suffices ε ^ (P.roots.map (fun a => ‖c - a‖)).card ≤
      (P.roots.map (fun a => ‖c - a‖)).prod by
    simpa only [Multiset.card_map, hs.natDegree_eq_card_roots.symm] using this
  -- Induction uses positivity of the norm rather than order on signed products.
  have hl : ∀ a ∈ P.roots, ε ≤ ‖c - a‖ := by
    intro a ha
    rw [norm_sub_rev]
    exact hn a ((Polynomial.mem_roots hP.ne_zero).mp ha)
  generalize P.roots = s at hl ⊢
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    simp only [Multiset.map_cons, Multiset.card_cons, Multiset.prod_cons, pow_succ']
    exact mul_le_mul (hl a (by simp)) (ih (fun b hb => hl b (by simp [hb])))
      (pow_nonneg hε.le _) (norm_nonneg _)

lemma exists_eval_ne_zero_near {σ : Type*} (P : MvPolynomial σ ℂ) (hP : P ≠ 0)
    {O : Set (σ → ℂ)} (hO : IsOpen O) {v : σ → ℂ} (hv : v ∈ O) :
    ∃ w ∈ O, MvPolynomial.eval w P ≠ 0 := by
  classical
  by_contra! h
  obtain ⟨s, V, hV, hVO⟩ := isOpen_pi_iff.mp hO v hv
  apply hP
  apply MvPolynomial.funext_set (fun i => if i ∈ s then V i else Set.univ)
  · intro i
    by_cases hi : i ∈ s
    · simpa only [hi, if_true] using infinite_of_mem_nhds (v i) ((hV i hi).1.mem_nhds (hV i hi).2)
    · simpa only [hi, if_false] using (Set.infinite_univ : (Set.univ : Set ℂ).Infinite)
  · intro w hw
    simp only [map_zero]
    apply h w (hVO ?_)
    intro i hi
    have hi' : i ∈ s := hi
    simpa only [hi', if_true] using hw i (Set.mem_univ i)

end AnalyticDensity
namespace AnalyticDensity

open AnalyticChart TopologicalSpace Polynomial

noncomputable def restr {R A : Type u} [CommRing R] [CommRing A] [Algebra K.{u} R] [Algebra K.{u} A]
    (g : R →ₐ[K.{u}] A) (p : CP A) : CP R := p.comp g

lemma restr_closed_pair {R A : Type u} [CommRing R] [CommRing A] [Algebra K.{u} R] [Algebra K.{u} A]
    (g : R →ₐ[K.{u}] A) (hg : g.toRingHom.IsIntegral) (b : A) :
    IsClosedMap (fun p : CP A => (restr g p, value p b)) := by
  let f := Spec.map (CommRingCat.ofHom g.toRingHom)
  have h : f ≫ str R = str A := by
    rw [← Spec.map_comp]
    congr 1
    exact CommRingCat.hom_ext (RingHom.ext g.commutes)
  let : IsIntegralHom f := (IsIntegralHom.SpecMap_iff (φ := CommRingCat.ofHom g.toRingHom)).mpr hg
  let F := analytificationMap f h
  have hF : TopologicallyUniversallyClosed F :=
    AnalyticForward.universallyClosed_analytic (str A) (str R) f h inferInstance
  let G (t : CP R × ℂ) := cpToPoint t.1
  have hcG : Continuous G := cpToPoint_continuous.comp continuous_fst
  let T := {p : (CP R × ℂ) × ComplexPoints (str A) // G p.1 = F p.2}
  have hcL : IsClosedMap (fun p : T => p.val.1) := hF (CP R × ℂ) G hcG
  intro C hC
  let H (p : T) := pointToCP p.val.2
  have hcH : Continuous H := pointToCP_continuous.comp (continuous_snd.comp continuous_subtype_val)
  let D : Set T := (H ⁻¹' C) ∩ {p | value (H p) b = p.val.1.2}
  have hD : IsClosed D := (hC.preimage hcH).inter
    (isClosed_eq ((continuous_value b).comp hcH)
      (continuous_snd.comp (continuous_fst.comp continuous_subtype_val)))
  have hfun (p : CP A) : F (cpToPoint p) = cpToPoint (restr g p) := by
    apply Subtype.ext
    change _ ≫ f = _
    rw [cpToPoint, Subtype.coe_mk, ← Spec.map_comp]
    rfl
  have hEq : (fun p : CP A => (restr g p, value p b)) '' C =
      (fun p : T => p.val.1) '' D := by
    ext ⟨t, z⟩
    constructor
    · rintro ⟨p, hp, he⟩
      refine ⟨⟨((restr g p, value p b), cpToPoint p), (hfun p).symm⟩, ?_, he⟩
      change pointToCP (cpToPoint p) ∈ C ∧
        value (pointToCP (cpToPoint p)) b = value p b
      rw [pointToCP_cpToPoint]
      exact ⟨hp, rfl⟩
    · rintro ⟨q, ⟨hqC, hqz⟩, hq⟩
      have hqz' : value (H q) b = q.val.1.2 := hqz
      refine ⟨H q, hqC, (Prod.ext ?_ hqz').trans hq⟩
      apply (cpHomeo R).injective
      change cpToPoint (restr g (H q)) = G q.val.1
      rw [← hfun, show cpToPoint (H q) = q.val.2 from cpToPoint_pointToCP _]
      exact q.property.symm
  rw [hEq]
  exact hcL _ hD

lemma restr_fiber_finite {R A : Type u} [CommRing R] [CommRing A] [Algebra K.{u} R] [Algebra K.{u} A]
    (g : R →ₐ[K.{u}] A) (hg : g.Finite) (p : CP R) :
    ({q : CP A | restr g q = p} : Set (CP A)).Finite := by
  let f := Spec.map (CommRingCat.ofHom g.toRingHom)
  let : IsFinite f := (IsFinite.SpecMap_iff (CommRingCat.ofHom g.toRingHom)).mpr hg
  have ht := f.finite_preimage_singleton (basePt (cpToPoint p))
  have hi : Function.Injective (fun q : CP A => basePt (cpToPoint q)) := by
    exact (basePt_injective _).comp (cpHomeo A).injective
  refine (ht.preimage hi.injOn).subset ?_
  intro q hq
  change restr g q = p at hq
  change f (basePt (cpToPoint q)) = basePt (cpToPoint p)
  rw [← hq, cpToPoint_ker, cpToPoint_ker]
  rfl

lemma exists_fiber_separator {R A : Type u} [CommRing R] [CommRing A]
    [Algebra K.{u} R] [Algebra K.{u} A] (g : R →ₐ[K.{u}] A) (hg : g.Finite) (p : CP A) :
    ∃ b : A, ∀ q : CP A, restr g q = restr g p → value q b = value p b → q = p := by
  classical
  let S : Set (CP A) := {q : CP A | restr g q = restr g p} \ {p}
  have hS := (restr_fiber_finite g hg (restr g p)).sdiff (t := {p})
  have hsep (q : S) : ∃ a : A, q.val a = 0 ∧ p a = 1 := by
    have hne : q.val ≠ p := fun h => q.property.2 h
    obtain ⟨a, ha⟩ : ∃ a : A, q.val a ≠ p a := by
      by_contra! h
      exact hne (AlgHom.ext h)
    let d := (p a - q.val a)⁻¹
    refine ⟨algebraMap K.{u} A d * (a - algebraMap K.{u} A (q.val a)), ?_, ?_⟩
    · simp
    · simp only [map_mul, AlgHom.commutes, map_sub]
      exact inv_mul_cancel₀ (sub_ne_zero.mpr ha.symm)
  choose a ha hap using hsep
  letI := hS.fintype
  refine ⟨∏ q : S, a q, ?_⟩
  intro q hq hqb
  by_contra hne
  have h0 : q (∏ t : S, a t) = 0 := by
    rw [map_prod]
    exact Finset.prod_eq_zero (Finset.mem_univ (⟨q, hq, hne⟩ : S)) (ha ⟨q, hq, hne⟩)
  have h1 : p (∏ t : S, a t) = 1 := by simp [hap]
  exact zero_ne_one (show (0 : ℂ) = 1 from
    (congrArg ULift.down h0).symm.trans (hqb.trans (congrArg ULift.down h1)))

lemma cp_exists_of_maximal {A : Type u} [CommRing A] [Algebra K.{u} A]
    [Algebra.FiniteType K.{u} A] (q : PrimeSpectrum A) (hq : q.asIdeal.IsMaximal) :
    ∃ p : CP A, RingHom.ker p.toRingHom = q.asIdeal := by
  let : LocallyOfFiniteType (str A) := (HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType)
    (φ := CommRingCat.ofHom (algebraMap K.{u} A))).mpr
    (RingHom.finiteType_algebraMap.mpr inferInstance)
  obtain ⟨p, hp⟩ := basePt_surj_closed (s := str A)
    ((PrimeSpectrum.isClosed_singleton_iff_isMaximal q).mpr hq)
  have he := (cpToPoint_ker (pointToCP p)).symm.trans
    ((congrArg basePt (cpToPoint_pointToCP p)).trans hp)
  exact ⟨pointToCP p, congrArg PrimeSpectrum.asIdeal he⟩

lemma exists_cp_extension {R A : Type u} [CommRing R] [CommRing A] [Algebra K.{u} A]
    [Algebra.FiniteType K.{u} A] (j : R →+* A) (hj : Function.Injective j) (hi : j.IsIntegral)
    (w : R →+* K.{u}) (c : K.{u} →+* R) (hc : j.comp c = algebraMap K.{u} A)
    (hw : w.comp c = RingHom.id _) : ∃ p : CP A, p.toRingHom.comp j = w := by
  obtain ⟨q, hq⟩ := hi.comap_surjective hj
    (⟨RingHom.ker w, RingHom.ker_isPrime _⟩ : PrimeSpectrum R)
  have hqw : q.asIdeal.comap j = RingHom.ker w := congrArg PrimeSpectrum.asIdeal hq
  have hqw' : (q.asIdeal.comap j).IsMaximal := by
    rw [hqw]
    exact RingHom.ker_isMaximal_of_surjective w (fun z => ⟨c z, DFunLike.congr_fun hw z⟩)
  have hqm : q.asIdeal.IsMaximal := Ideal.isMaximal_of_isIntegral_of_isMaximal_comap' j hi _ hqw' 
  obtain ⟨p, hp⟩ := cp_exists_of_maximal q hqm
  refine ⟨p, RingHom.ext fun x => ?_⟩
  have hm : x - c (w x) ∈ RingHom.ker w := by
    change w (x - c (w x)) = 0
    rw [map_sub, show w (c (w x)) = w x from DFunLike.congr_fun hw _, sub_self]
  rw [← hqw, ← hp] at hm
  change p (j (x - c (w x))) = 0 at hm
  rw [map_sub, map_sub, show j (c (w x)) = algebraMap K.{u} A (w x) from DFunLike.congr_fun hc _,
    p.commutes, sub_eq_zero] at hm
  exact hm

end AnalyticDensity
namespace AnalyticDensity

open AnalyticChart TopologicalSpace Polynomial

noncomputable def polyPoint {σ : Type} (w : σ → ℂ) : CP (MvPolynomial σ K.{u}) :=
  MvPolynomial.aeval (fun i => ULift.up (w i))

lemma value_polyPoint {σ : Type} (w : σ → ℂ) (r : MvPolynomial σ K.{u}) :
    value (polyPoint w) r = MvPolynomial.eval w (MvPolynomial.map ULift.ringEquiv.toRingHom r) := by
  change ULift.ringEquiv.toRingHom (MvPolynomial.eval (fun i => ULift.up (w i)) r) = _
  rw [MvPolynomial.eval₂_comp, MvPolynomial.eval_map]
  rfl

lemma polyPoint_continuous {σ : Type} : Continuous (polyPoint.{u} (σ := σ)) := by
  apply continuous_cp
  intro a
  simp only [value_polyPoint]
  exact MvPolynomial.continuous_eval _

lemma polyPoint_coordinates {σ : Type} (p : CP (MvPolynomial σ K.{u})) :
    polyPoint (fun i => value p (MvPolynomial.X i)) = p := by
  exact (MvPolynomial.aeval_unique p).symm

lemma nonzero_constant_minpoly {R A : Type*} [CommRing R] [IsDomain R]
    [IsIntegrallyClosed R] [CommRing A] [IsDomain A] [Algebra R A] [Module.IsTorsionFree R A]
    {a : A} (ha : a ≠ 0) (hi : IsIntegral R a) :
    (minpoly R a).coeff 0 ≠ 0 := by
  intro hz
  let m := minpoly R a
  have he : X * m.divX = m := by
    simpa [m, hz] using X_mul_divX_add m
  have h0 : a * Polynomial.aeval a m.divX = 0 := by
    calc
      _ = Polynomial.aeval a (X * m.divX) := by simp
      _ = 0 := by rw [he]; exact minpoly.aeval R a
  have hd := minpoly.isIntegrallyClosed_dvd hi ((mul_eq_zero.mp h0).resolve_left ha)
  have hd0 : m.divX ≠ 0 := by
    intro h
    apply minpoly.ne_zero hi
    change m = 0
    rw [← he, h, mul_zero]
  have hh := Polynomial.natDegree_le_of_dvd hd hd0
  have hm0 : 0 < m.natDegree := minpoly.natDegree_pos hi
  change m.natDegree ≤ _ at hh
  rw [natDegree_divX_eq_natDegree_tsub_one] at hh
  omega

lemma minpoly_root_lifts {R A : Type u} [CommRing R] [IsDomain R] [IsIntegrallyClosed R]
    [CommRing A] [IsDomain A] [Algebra K.{u} R] [Algebra K.{u} A] [Algebra.FiniteType K.{u} A]
    (g : R →ₐ[K.{u}] A) (hg : g.toRingHom.IsIntegral)
    [Algebra R A] [Module.IsTorsionFree R A] (hmap : algebraMap R A = g.toRingHom)
    (b : A) (hb : IsIntegral R b) (t : CP R) (z : ℂ)
    (hz : (minpoly R b).eval₂ (lowerC t.toRingHom) z = 0) :
    ∃ q : CP A, restr g q = t ∧ value q b = z := by
  let e := (Polynomial.aeval b : R[X] →ₐ[R] A).toRingHom
  let I := RingHom.ker e
  let j := e.kerLift
  let ev : R[X] →+* K.{u} := Polynomial.eval₂RingHom t.toRingHom (ULift.up z)
  have hm : ev (minpoly R b) = 0 := by
    apply ULift.down_injective
    change ULift.ringEquiv.toRingHom (Polynomial.eval₂ t.toRingHom (ULift.up z) _) = _
    rw [Polynomial.hom_eval₂]
    exact hz
  let w : (R[X] ⧸ I) →+* K.{u} := Ideal.Quotient.lift I ev (fun r hr => by
    have hr' : Polynomial.aeval b r = 0 := hr
    obtain ⟨s, rfl⟩ := minpoly.isIntegrallyClosed_dvd hb hr'
    rw [map_mul, hm, zero_mul])
  let c : K.{u} →+* (R[X] ⧸ I) :=
    (Ideal.Quotient.mk I).comp (Polynomial.C.comp (algebraMap K.{u} R))
  have hjc : j.comp c = algebraMap K.{u} A := by
    ext x
    change e (Polynomial.C (algebraMap K.{u} R x)) = _
    change Polynomial.aeval b (Polynomial.C (algebraMap K.{u} R x)) = _
    rw [Polynomial.aeval_C, hmap]
    exact g.commutes x
  have hwc : w.comp c = RingHom.id _ := by
    apply RingHom.ext
    intro x
    change ev (Polynomial.C (algebraMap K.{u} R x)) = x
    change Polynomial.eval₂ t.toRingHom (ULift.up z) (Polynomial.C (algebraMap K.{u} R x)) = x
    rw [Polynomial.eval₂_C]
    exact t.commutes x
  have he : e.IsIntegral := by
    apply RingHom.IsIntegral.tower_top (Polynomial.C : R →+* R[X]) e
    have h : e.comp Polynomial.C = g.toRingHom := by
      rw [← hmap]
      ext r
      exact Polynomial.aeval_C b r
    rwa [h]
  obtain ⟨q, hq⟩ := exists_cp_extension j e.kerLift_injective he.kerLift w c hjc hwc
  have hqe (r : R[X]) : q (e r) = ev r := DFunLike.congr_fun hq (Ideal.Quotient.mk I r)
  refine ⟨q, AlgHom.ext fun r => ?_, ?_⟩
  · have h := hqe (Polynomial.C r)
    change q (Polynomial.aeval b (Polynomial.C r)) = ev (Polynomial.C r) at h
    change _ = Polynomial.eval₂ t.toRingHom (ULift.up z) (Polynomial.C r) at h
    rw [Polynomial.aeval_C, hmap, Polynomial.eval₂_C] at h
    change q (g.toRingHom r) = t.toRingHom r
    exact h
  · have h := hqe Polynomial.X
    change q (Polynomial.aeval b Polynomial.X) = ev Polynomial.X at h
    change _ = Polynomial.eval₂ t.toRingHom (ULift.up z) Polynomial.X at h
    simp only [Polynomial.aeval_X, Polynomial.eval₂_X] at h
    exact congrArg ULift.down h

set_option maxHeartbeats 800000 in
lemma dense_nonzero_cp {A : Type u} [CommRing A] [IsDomain A]
    [Algebra K.{u} A] [Algebra.FiniteType K.{u} A] (a : A) (ha : a ≠ 0) :
    Dense {q : CP A | value q a ≠ 0} := by
  obtain ⟨n, g, hgi, hgf⟩ := exists_finite_inj_algHom_of_fg K.{u} A
  let R := MvPolynomial (Fin n) K.{u}
  letI : Algebra R A := g.toRingHom.toAlgebra
  have hmap : algebraMap R A = g.toRingHom := rfl
  letI : Module.IsTorsionFree R A := Module.IsTorsionFree.of_smul_eq_zero (by
    intro r x h
    change g r * x = 0 at h
    exact (mul_eq_zero.mp h).imp_left (fun hr => hgi (hr.trans (map_zero g).symm)))
  have hg : g.toRingHom.IsIntegral := RingHom.Finite.to_isIntegral hgf
  have hi (x : A) : IsIntegral R x := hg x
  intro p
  rw [mem_closure_iff]
  intro O hO hp
  obtain ⟨b, hb⟩ := exists_fiber_separator g hgf p
  let F (q : CP A) : CP R × ℂ := (restr g q, value q b)
  let S := (F '' Oᶜ)ᶜ
  have hS : IsOpen S := (restr_closed_pair g hg b _ hO.isClosed_compl).isOpen_compl
  have hpS : F p ∈ S := by
    rintro ⟨q, hqO, hq⟩
    exact hqO ((hb q (congrArg Prod.fst hq) (congrArg Prod.snd hq)).symm ▸ hp)
  let v (i : Fin n) := value (restr g p) (MvPolynomial.X i)
  have hv : polyPoint v = restr g p := polyPoint_coordinates _
  have hopen : IsOpen ((fun w : (Fin n → ℂ) × ℂ => (polyPoint w.1, w.2)) ⁻¹' S) :=
    hS.preimage ((polyPoint_continuous.comp continuous_fst).prodMk continuous_snd)
  obtain ⟨U, V, hU, hV, hvU, hbV, hUV⟩ := isOpen_prod_iff.mp hopen v (value p b)
    (show (polyPoint v, value p b) ∈ S by rw [hv]; exact hpS)
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hV _ hbV
  let m := minpoly R b
  let W := {w | ‖m.eval₂ (lowerC (polyPoint w).toRingHom) (value p b)‖ < ε ^ m.natDegree}
  have hc : Continuous (fun w : Fin n → ℂ =>
      m.eval₂ (lowerC (polyPoint w).toRingHom) (value p b)) := by
    simp only [Polynomial.eval₂_eq_sum, Polynomial.sum]
    exact continuous_finsetSum _ (fun i _ =>
      ((continuous_value (m.coeff i)).comp polyPoint_continuous).mul continuous_const)
  have hW : IsOpen W := isOpen_lt hc.norm continuous_const
  have hvW : v ∈ W := by
    change ‖m.eval₂ (lowerC (polyPoint v).toRingHom) (value p b)‖ < _
    rw [hv]
    have heval := congrArg (lowerC p.toRingHom) (minpoly.aeval R b)
    change lowerC p.toRingHom (m.eval₂ (algebraMap R A) b) = _ at heval
    rw [Polynomial.hom_eval₂, map_zero, hmap] at heval
    change m.eval₂ (lowerC (restr g p).toRingHom) (value p b) = 0 at heval
    rw [heval, norm_zero]
    exact pow_pos hε _
  let r := (minpoly R a).coeff 0
  have hr : r ≠ 0 := nonzero_constant_minpoly ha (hi a)
  have hr' : MvPolynomial.map (σ := Fin n) ULift.ringEquiv.toRingHom r ≠ 0 := by
    intro h
    exact hr ((MvPolynomial.map_injective _ ULift.ringEquiv.injective) (h.trans (map_zero _).symm))
  obtain ⟨w, ⟨hwU, hwW⟩, hwr⟩ := exists_eval_ne_zero_near _ hr' (hU.inter hW) ⟨hvU, hvW⟩
  let P := m.map (lowerC (polyPoint w).toRingHom)
  have hP : P.Monic := (minpoly.monic (hi b)).map _
  have hsmall : ‖P.eval (value p b)‖ < ε ^ P.natDegree := by
    rw [Polynomial.eval_map, (minpoly.monic (hi b)).natDegree_map]
    exact hwW
  obtain ⟨z, hz, hzε⟩ := exists_close_root P hP (value p b) ε hε hsmall
  rw [Polynomial.eval_map] at hz
  obtain ⟨q, hq, hqb⟩ := minpoly_root_lifts (R := R) g hg hmap b (hi b) (polyPoint w) z hz
  have hqO : q ∈ O := by
    by_contra hqO
    have hqS : F q ∈ S := by
      change (restr g q, value q b) ∈ S
      rw [hq, hqb]
      have hzV : z ∈ V := hball (Metric.mem_ball.mpr (by rwa [dist_eq_norm]))
      have hwz := hUV (show (w, z) ∈ U ×ˢ V from ⟨hwU, hzV⟩)
      exact hwz
    exact hqS ⟨q, hqO, rfl⟩
  refine ⟨q, hqO, ?_⟩
  intro hqa
  change lowerC q.toRingHom a = 0 at hqa
  have he := congrArg (lowerC q.toRingHom) (congrArg (Polynomial.aeval a)
    (X_mul_divX_add (minpoly R a)))
  simp only [map_add, map_mul, Polynomial.aeval_X, Polynomial.aeval_C, minpoly.aeval,
    map_zero, hqa, zero_mul, zero_add] at he
  rw [hmap] at he
  change value (restr g q) r = 0 at he
  rw [hq, value_polyPoint] at he
  exact hwr he

end AnalyticDensity

namespace AnalyticReverse

open AnalyticChart AnalyticDensity TopologicalSpace

lemma constructible_analyticClosure {Y : Scheme.{u}} (sY : Y ⟶ complexSpectrum)
    [LocallyOfFiniteType sY] (E : Set Y) (hE : IsLocallyConstructible E)
    (p : ComplexPoints sY) (hp : basePt p ∈ closure E) :
    p ∈ closure (basePt (s := sY) ⁻¹' E) := by
  obtain ⟨U, hU, hpU, _⟩ :=
    exists_isAffineOpen_mem_and_subset (X := Y) (U := ⊤) (x := basePt p) (by trivial)
  let A : CommRingCat.{u} := Γ(Y, U)
  letI : Algebra K.{u} A := (structureRing sY hU).hom.toAlgebra
  letI : Algebra.FiniteType K.{u} A :=
    RingHom.finiteType_algebraMap.mp (structureRing_finiteType sY hU)
  let q := toChart hU p hpU
  let p₀ : CP A := { liftC q.val with
    commutes' := fun z => DFunLike.congr_fun (section_ringHom hU q) z }
  let x : PrimeSpectrum A := ⟨RingHom.ker p₀.toRingHom, RingHom.ker_isPrime _⟩
  have hx : hU.fromSpec x = basePt p := by
    rw [← toChart_fac hU p hpU, basePt_chart_eq]
  let E' : Set (PrimeSpectrum A) := hU.fromSpec ⁻¹' E
  have hE' : IsConstructible E' :=
    (hE.preimage_of_isOpenEmbedding hU.fromSpec.isOpenEmbedding).isConstructible
  have hx' : x ∈ closure E' := by
    change x ∈ closure (hU.fromSpec ⁻¹' E)
    rw [← hU.fromSpec.isOpenEmbedding.isOpenMap.preimage_closure_eq_closure_preimage
      hU.fromSpec.continuous E]
    change hU.fromSpec x ∈ closure E
    rw [hx]
    exact hp
  obtain ⟨T, _, j, hj⟩ := PrimeSpectrum.exists_range_eq_of_isConstructible hE'
  rw [← hj, PrimeSpectrum.closure_range_comap] at hx'
  have hxker : (⊥ : Ideal T).comap j ≤ x.asIdeal := hx'
  letI : x.asIdeal.IsPrime := x.isPrime
  obtain ⟨I, _, hI, hIx⟩ := x.asIdeal.exists_ideal_comap_le_prime ⊥ hxker
  let η : PrimeSpectrum A := PrimeSpectrum.comap j ⟨I, hI⟩
  have hηE : η ∈ E' := hj ▸ (show η ∈ range (PrimeSpectrum.comap j) from ⟨⟨I, hI⟩, rfl⟩)
  have hηx : η.asIdeal ≤ x.asIdeal := hIx
  obtain ⟨L, hL, hηL, hLE⟩ := constructible_contains_locallyClosed hE' η hηE
  obtain ⟨O, Z, hO, hZ, rfl⟩ := hL
  obtain ⟨_, ⟨a, rfl⟩, ha, haO⟩ :=
    PrimeSpectrum.isTopologicalBasis_basic_opens.isOpen_iff.mp hO η hηL.1
  letI : η.asIdeal.IsPrime := η.isPrime
  let B := A ⧸ η.asIdeal
  let k : A →ₐ[K.{u}] B := Ideal.Quotient.mkₐ K.{u} η.asIdeal
  have hk : k a ≠ 0 := fun h => ha (Ideal.Quotient.eq_zero_iff_mem.mp h)
  let p₁ : CP B := Ideal.Quotient.liftₐ η.asIdeal p₀ (fun b hb => hηx hb)
  let Q (t : CP B) : AffineComplexPoints sY hU :=
    ⟨lowerC (t.comp k).toRingHom, by
      let l : A ⟶ CommRingCat.of K.{u} := ConcreteCategory.ofHom (t.comp k).toRingHom
      change cSpec (A := A) (lowerC l.hom) ≫ hU.fromSpec ≫ sY = _
      rw [cSpec_lowerC, ← structureRing_spec, ← Spec.map_comp, ← Spec.map_id]
      congr 1
      exact CommRingCat.hom_ext (RingHom.ext (t.comp k).commutes)⟩
  let F (t : CP B) := affineChart (Q t)
  have hF : Continuous F := (chart_continuous hU).comp
    (continuous_into_chart (fun b => continuous_value (k b)))
  have hFp : F p₁ = p := by
    change affineChart (Q p₁) = p
    rw [← toChart_fac hU p hpU]
    congr 1
  have hImage : F '' {t : CP B | value t (k a) ≠ 0} ⊆ basePt (s := sY) ⁻¹' E := by
    rintro _ ⟨t, ht, rfl⟩
    change basePt (affineChart (Q t)) ∈ E
    rw [basePt_chart_eq, show liftC (Q t).val = (t.comp k).toRingHom from liftC_lowerC _]
    let y : PrimeSpectrum A := ⟨RingHom.ker (t.comp k).toRingHom, RingHom.ker_isPrime _⟩
    have hηy : η ≤ y := by
      intro b hb
      change t (k b) = 0
      rw [show k b = 0 from Ideal.Quotient.eq_zero_iff_mem.mpr hb, map_zero]
    apply hLE
    refine ⟨haO ?_, ((PrimeSpectrum.le_iff_specializes _ _).mp hηy).mem_closed hZ hηL.2⟩
    intro ha'
    exact ht (congrArg ULift.down ha')
  rw [← hFp]
  exact closure_mono hImage (image_closure_subset_closure_image hF
    ⟨p₁, dense_nonzero_cp _ hk p₁, rfl⟩)

end AnalyticReverse

namespace AnalyticReverse

open AnalyticChart TopologicalSpace

lemma closed_of_analytic_constructible {Y : Scheme.{u}} (sY : Y ⟶ complexSpectrum)
    [LocallyOfFiniteType sY] (E : Set Y) (hE : IsLocallyConstructible E)
    (h : IsClosed (basePt (s := sY) ⁻¹' E)) : IsClosed E := by
  let : JacobsonSpace Y := LocallyOfFiniteType.jacobsonSpace sY
  let : IsLocallyNoetherian Y := LocallyOfFiniteType.isLocallyNoetherian sY
  apply closure_subset_iff_isClosed.mp
  by_contra H
  obtain ⟨y, hy, hyE⟩ := Set.not_subset.mp H
  obtain ⟨z, hz, hzc⟩ := locallyConstructible_nonempty_closedPoints
    ((closed_locallyConstructible isClosed_closure).inter (locallyConstructible_compl hE))
    ⟨y, hy, hyE⟩
  obtain ⟨p, hp⟩ := basePt_surj_closed (s := sY) hzc
  have hpcl := constructible_analyticClosure sY E hE p (hp.symm ▸ hz.1)
  exact hz.2 (hp ▸ (h.closure_subset hpcl : basePt p ∈ E))

lemma analytic_image_closedSet {X Y : Scheme.{u}} (sX : X ⟶ complexSpectrum)
    (sY : Y ⟶ complexSpectrum) [LocallyOfFiniteType sX] [LocallyOfFiniteType sY]
    (f : X ⟶ Y) (hf : f ≫ sY = sX) (C : Set X) (hC : IsClosed C) :
    analytificationMap f hf '' (basePt (s := sX) ⁻¹' C) = basePt (s := sY) ⁻¹' (f '' C) := by
  ext p
  constructor
  · rintro ⟨q, hq, rfl⟩
    exact ⟨basePt q, hq, rfl⟩
  · rintro ⟨x, hxC, hxp⟩
    let : JacobsonSpace X := LocallyOfFiniteType.jacobsonSpace sX
    have hp := basePt_closed p
    obtain ⟨z, hz, hzc⟩ := nonempty_inter_closedPoints
      (Z := C ∩ f ⁻¹' {basePt p}) ⟨x, hxC, hxp⟩
      (hC.inter ((show IsClosed {basePt p} from hp).preimage f.continuous)).isLocallyClosed
    obtain ⟨q, hq⟩ := basePt_surj_closed (s := sX) hzc
    refine ⟨q, show basePt q ∈ C from hq.symm ▸ hz.1, basePt_injective sY ?_⟩
    change f (basePt q) = basePt p
    exact (congrArg f hq).trans hz.2

lemma scheme_closed_of_analytic {X Y : Scheme.{u}} (sX : X ⟶ complexSpectrum)
    (sY : Y ⟶ complexSpectrum) [LocallyOfFiniteType sX] [LocallyOfFiniteType sY]
    (f : X ⟶ Y) (hf : f ≫ sY = sX) [LocallyOfFiniteType f] [QuasiCompact f]
    (h : IsClosedMap (analytificationMap f hf)) : IsClosedMap f := by
  let : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian sX
  let : IsLocallyNoetherian Y := LocallyOfFiniteType.isLocallyNoetherian sY
  intro C hC
  apply closed_of_analytic_constructible sY _ (f.isLocallyConstructible_image
    (closed_locallyConstructible hC))
  rw [← analytic_image_closedSet sX sY f hf C hC]
  exact h _ (hC.preimage basePt_continuous)

end AnalyticReverse

namespace AnalyticReverse

open CategoryTheory.Limits TopologicalSpace

lemma exists_compact_open_between {X : Scheme.{u}} {K : Set X}
    (hK : IsCompact K) (W : X.Opens) (hKW : K ⊆ W) :
    ∃ U : X.Opens, IsCompact (U : Set X) ∧ K ⊆ U ∧ U ≤ W := by
  classical
  have hchoose (x : K) := exists_isAffineOpen_mem_and_subset (x := (x : X)) (hKW x.2)
  choose U hUa hxU hUW using hchoose
  have hcover : K ⊆ ⋃ x : K, (U x : Set X) := fun x hx =>
    mem_iUnion.mpr ⟨⟨x, hx⟩, hxU ⟨x, hx⟩⟩
  obtain ⟨s, hs⟩ := hK.elim_finite_subcover (fun x : K => (U x : Set X))
    (fun x => (U x).2) hcover
  refine ⟨⨆ x ∈ s, U x, ?_, ?_, iSup_le fun x => iSup_le fun _ => hUW x⟩
  · simpa only [Opens.coe_iSup] using s.isCompact_biUnion (fun x _ => (hUa x).isCompact)
  · simpa only [Opens.coe_iSup] using hs

lemma specializing_of_limit {I : Type u} [Category.{u} I] [IsCofiltered I]
    {D E : I ⥤ Scheme.{u}} (α : D ⟶ E) (c : Cone D) (d : Cone E)
    (hlim : IsLimit c) [∀ i j (a : i ⟶ j), IsAffineHom (D.map a)]
    (f : c.pt ⟶ d.pt) [QuasiCompact f]
    (hPB : ∀ i, IsPullback (c.π.app i) f (α.app i) (d.π.app i))
    (hc : ∀ i, IsClosedMap (α.app i)) : SpecializingMap f := by
  apply specializingMap_iff_closure_singleton_subset.mpr
  intro x y hy
  by_contra hnone
  let W : c.pt.Opens := ⟨(closure {x})ᶜ, isClosed_closure.isOpen_compl⟩
  have hsub : f ⁻¹' {y} ⊆ W := by
    intro z hz hzx
    exact hnone ⟨z, hzx, hz⟩
  obtain ⟨U, hU, hKU, hUW⟩ := exists_compact_open_between
    (f.isCompact_preimage_singleton y) W hsub
  obtain ⟨i, V, _, he⟩ := exists_preimage_eq D c hlim U hU
  have hs : f x ⤳ y := specializes_iff_mem_closure.mpr hy
  have hcomm (z : c.pt) : α.app i (c.π.app i z) = d.π.app i (f z) := by
    exact congrArg (fun g : c.pt ⟶ E.obj i => g z) (hPB i).w
  have hs' : α.app i (c.π.app i x) ⤳ d.π.app i y :=
    hcomm x ▸ hs.map (d.π.app i).continuous
  obtain ⟨z, hzcl, hzy⟩ := (hc i).specializingMap.closure_singleton_subset _
    (specializes_iff_mem_closure.mp hs')
  have hxV : c.π.app i x ∉ V := by
    intro hx
    have hxu : x ∈ U := he ▸ hx
    exact hUW hxu (subset_closure (mem_singleton x))
  have hzV : z ∉ V :=
    V.2.isClosed_compl.closure_subset_iff.mpr (singleton_subset_iff.mpr hxV) hzcl
  obtain ⟨w, hw₁, hw₂⟩ := Scheme.exists_preimage_of_isPullback (hPB i) z y hzy
  have hw : w ∈ U := hKU hw₂
  have hw' : w ∈ c.π.app i ⁻¹ᵁ V := by rw [he]; exact hw
  exact hzV (hw₁ ▸ hw')

end AnalyticReverse

namespace AnalyticReverse

open AnalyticChart CategoryTheory.Limits

lemma continuous_cSpec_point {R : CommRingCat.{u}} {T : Type*} [TopologicalSpace T]
    (r : T → (R →+* ℂ)) (hr : ∀ b : R, Continuous (fun t => r t b)) :
    Continuous (fun t => cSpec (r t) (IsLocalRing.closedPoint (ULift.{u} ℂ))) := by
  apply PrimeSpectrum.isTopologicalBasis_basic_opens.continuous_iff.mpr
  rintro O ⟨a, rfl⟩
  have hEq : (fun t => cSpec (r t) (IsLocalRing.closedPoint (ULift.{u} ℂ))) ⁻¹'
      (PrimeSpectrum.basicOpen a : Set (PrimeSpectrum R)) = {t | r t a ≠ 0} := by
    ext t
    change (liftC (r t) a ∉ IsLocalRing.maximalIdeal (ULift.{u} ℂ)) ↔ r t a ≠ 0
    rw [IsLocalRing.maximalIdeal_eq_bot, Ideal.mem_bot]
    exact not_congr ULift.up_injective.eq_iff
  exact (congrArg IsOpen hEq).mpr (isOpen_ne_fun (hr a) continuous_const)

lemma continuous_pushout_evaluation {R A B C : CommRingCat.{u}}
    {a : R ⟶ A} {b : R ⟶ B} {l : A ⟶ C} {r : B ⟶ C}
    (hC : IsPushout a b l r) {T : Type*} [TopologicalSpace T] (p : T → (C →+* ℂ))
    (hl : ∀ x : A, Continuous (fun t => p t (l.hom x)))
    (hr : ∀ x : B, Continuous (fun t => p t (r.hom x))) :
    ∀ c : C, Continuous (fun t => p t c) := by
  let S : Subring C :=
    { carrier := {c | Continuous (fun t => p t c)}
      one_mem' := by
        change Continuous (fun t => p t 1)
        simpa only [map_one] using (continuous_const : Continuous (fun _ : T => (1 : ℂ)))
      mul_mem' := fun {x y} hx hy => by
        change Continuous (fun t => p t x) at hx
        change Continuous (fun t => p t y) at hy
        change Continuous (fun t => p t (x * y))
        exact (hx.mul hy).congr fun t => (map_mul (p t) x y).symm
      zero_mem' := by
        change Continuous (fun t => p t 0)
        simpa only [map_zero] using (continuous_const : Continuous (fun _ : T => (0 : ℂ)))
      add_mem' := fun {x y} hx hy => by
        change Continuous (fun t => p t x) at hx
        change Continuous (fun t => p t y) at hy
        change Continuous (fun t => p t (x + y))
        exact (hx.add hy).congr fun t => (map_add (p t) x y).symm
      neg_mem' := fun {x} hx => by
        change Continuous (fun t => p t x) at hx
        change Continuous (fun t => p t (-x))
        exact hx.neg.congr fun t => (map_neg (p t) x).symm }
  have hle : Subring.closure (range l ∪ range r) ≤ S := by
    apply Subring.closure_le.mpr
    rintro c (⟨x, rfl⟩ | ⟨y, rfl⟩)
    · exact hl x
    · exact hr y
  rw [CommRingCat.closure_range_union_range_eq_top_of_isPushout hC] at hle
  intro c
  exact hle (Subring.mem_top c)

lemma continuous_affine_pair_point {R A B C : CommRingCat.{u}}
    {a : R ⟶ A} {b : R ⟶ B} {l : A ⟶ C} {r : B ⟶ C}
    (hC : IsPushout a b l r) {T : Type*} [TopologicalSpace T]
    (p : T → (complexSpectrum.{u} ⟶ Spec C))
    (pA : T → (A →+* ℂ)) (pB : T → (B →+* ℂ))
    (hA : ∀ t, p t ≫ Spec.map l = cSpec (pA t))
    (hB : ∀ t, p t ≫ Spec.map r = cSpec (pB t))
    (hcA : ∀ x : A, Continuous (fun t => pA t x))
    (hcB : ∀ x : B, Continuous (fun t => pB t x)) :
    Continuous (fun t => p t (IsLocalRing.closedPoint (ULift.{u} ℂ))) := by
  let q (t : T) := lowerC (Spec.preimage (p t)).hom
  have hq (t : T) : cSpec (q t) = p t :=
    (cSpec_lowerC (Spec.preimage (p t))).trans (Spec.map_preimage _)
  have hqA (t : T) : (q t).comp l.hom = pA t :=
    cSpec_injective ((cSpec_comp (q t) l).trans (by rw [hq, hA]))
  have hqB (t : T) : (q t).comp r.hom = pB t :=
    cSpec_injective ((cSpec_comp (q t) r).trans (by rw [hq, hB]))
  have hct := continuous_pushout_evaluation hC q
    (fun x => (hcA x).congr fun t => (DFunLike.congr_fun (hqA t) x).symm)
    (fun x => (hcB x).congr fun t => (DFunLike.congr_fun (hqB t) x).symm)
  have he := continuous_cSpec_point q hct
  exact he.congr fun t => congrArg (fun g : complexSpectrum.{u} ⟶ Spec C =>
    g (IsLocalRing.closedPoint (ULift.{u} ℂ))) (hq t)

end AnalyticReverse

namespace AnalyticReverse

open AnalyticChart CategoryTheory.Limits

abbrev AnalyticPair {X Y Z : Scheme.{u}} {sX : X ⟶ complexSpectrum}
    {sY : Y ⟶ complexSpectrum} (f : X ⟶ Y) (hf : f ≫ sY = sX) (g : Z ⟶ Y) :=
  {p : ComplexPoints (g ≫ sY) × ComplexPoints sX //
    analytificationMap g rfl p.1 = analytificationMap f hf p.2}

noncomputable def pairLift {X Y Z : Scheme.{u}} {sX : X ⟶ complexSpectrum}
    {sY : Y ⟶ complexSpectrum} {f : X ⟶ Y} {hf : f ≫ sY = sX} {g : Z ⟶ Y}
    (p : AnalyticPair f hf g) : complexSpectrum ⟶ pullback g f :=
  pullback.lift p.val.1.val p.val.2.val (congrArg Subtype.val p.property)

lemma continuous_pairLift {X Y Z : Scheme.{u}} {sX : X ⟶ complexSpectrum}
    {sY : Y ⟶ complexSpectrum} (f : X ⟶ Y) (hf : f ≫ sY = sX) (g : Z ⟶ Y) :
    Continuous (fun p : AnalyticPair f hf g =>
      pairLift p (IsLocalRing.closedPoint (ULift.{u} ℂ))) := by
  rw [continuous_iff_continuousAt]
  intro p
  have hp : p.val.1.val ≫ g = p.val.2.val ≫ f := congrArg Subtype.val p.property
  have hy : g (basePt p.val.1) = f (basePt p.val.2) :=
    congrArg (fun q : complexSpectrum.{u} ⟶ Y => q (IsLocalRing.closedPoint (ULift.{u} ℂ))) hp
  obtain ⟨V, hV, hpV, _⟩ :=
    exists_isAffineOpen_mem_and_subset (X := Y) (U := ⊤) (x := g (basePt p.val.1)) (by trivial)
  obtain ⟨U, hU, hpU, hUg⟩ :=
    exists_isAffineOpen_mem_and_subset (X := Z) (U := g ⁻¹ᵁ V) (x := basePt p.val.1) hpV
  have hpV' : basePt p.val.2 ∈ f ⁻¹ᵁ V := by change f (basePt p.val.2) ∈ V; rwa [← hy]
  obtain ⟨W, hW, hpW, hWf⟩ :=
    exists_isAffineOpen_mem_and_subset (X := X) (U := f ⁻¹ᵁ V) (x := basePt p.val.2) hpV'
  let E : Set (AnalyticPair f hf g) := {q | basePt q.val.1 ∈ U ∧ basePt q.val.2 ∈ W}
  have hE : IsOpen E :=
    (U.isOpen.preimage (basePt_continuous.comp (continuous_fst.comp continuous_subtype_val))).inter
      (W.isOpen.preimage (basePt_continuous.comp (continuous_snd.comp continuous_subtype_val)))
  have hpE : p ∈ E := ⟨hpU, hpW⟩
  apply ContinuousWithinAt.continuousAt (s := E) ?_ (hE.mem_nhds hpE)
  apply (continuousOn_iff_continuous_domRestrict.mpr ?_) p hpE
  let pA (t : E) := toChart hU t.val.val.1 t.property.1
  let pB (t : E) := toChart hW t.val.val.2 t.property.2
  have hfacA (t : E) : cSpec (pA t).val ≫ hU.fromSpec = t.val.val.1.val :=
    congrArg Subtype.val (toChart_fac hU _ _)
  have hfacB (t : E) : cSpec (pB t).val ≫ hW.fromSpec = t.val.val.2.val :=
    congrArg Subtype.val (toChart_fac hW _ _)
  have hcA : Continuous pA := (chart_isOpenEmbedding hU).isInducing.continuous_iff.mpr
    ((continuous_fst.comp (continuous_subtype_val.comp continuous_subtype_val)).congr
      fun t => (toChart_fac hU _ _).symm)
  have hcB : Continuous pB := (chart_isOpenEmbedding hW).isInducing.continuous_iff.mpr
    ((continuous_snd.comp (continuous_subtype_val.comp continuous_subtype_val)).congr
      fun t => (toChart_fac hW _ _).symm)
  let a := g.appLE V U hUg
  let b := f.appLE V W hWf
  let l := pushout.inl a b
  let r := pushout.inr a b
  have hpb := isPullback_SpecMap_pushout a b
  have hlocal (t : E) : cSpec (pA t).val ≫ Spec.map a = cSpec (pB t).val ≫ Spec.map b := by
    apply (cancel_mono hV.fromSpec).mp
    calc
      (cSpec (pA t).val ≫ Spec.map a) ≫ hV.fromSpec =
          cSpec (pA t).val ≫ (hU.fromSpec ≫ g) :=
        (Category.assoc ..).trans (congrArg (fun m => cSpec (pA t).val ≫ m)
          (hV.SpecMap_appLE_fromSpec g hU hUg))
      _ = t.val.val.1.val ≫ g := (Category.assoc ..).symm.trans
        (congrArg (fun m => m ≫ g) (hfacA t))
      _ = t.val.val.2.val ≫ f := congrArg Subtype.val t.val.property
      _ = cSpec (pB t).val ≫ (hW.fromSpec ≫ f) :=
        ((Category.assoc ..).symm.trans (congrArg (fun m => m ≫ f) (hfacB t))).symm
      _ = (cSpec (pB t).val ≫ Spec.map b) ≫ hV.fromSpec :=
        ((Category.assoc ..).trans (congrArg (fun m => cSpec (pB t).val ≫ m)
          (hV.SpecMap_appLE_fromSpec f hW hWf))).symm
  let q (t : E) := hpb.lift _ _ (hlocal t)
  have hqA (t : E) : q t ≫ Spec.map l = cSpec (pA t).val := hpb.lift_fst ..
  have hqB (t : E) : q t ≫ Spec.map r = cSpec (pB t).val := hpb.lift_snd ..
  have hc := continuous_affine_pair_point (IsPushout.of_hasPushout a b) q
    (fun t => (pA t).val) (fun t => (pB t).val) hqA hqB
    (fun x => (eval_continuous hU x).comp hcA)
    (fun x => (eval_continuous hW x).comp hcB)
  have hj : (Spec.map l ≫ hU.fromSpec) ≫ g = (Spec.map r ≫ hW.fromSpec) ≫ f := by
    calc
      (Spec.map l ≫ hU.fromSpec) ≫ g = (Spec.map l ≫ Spec.map a) ≫ hV.fromSpec :=
        (Category.assoc ..).trans
          ((congrArg (fun m => Spec.map l ≫ m) (hV.SpecMap_appLE_fromSpec g hU hUg).symm).trans
            (Category.assoc ..).symm)
      _ = (Spec.map r ≫ Spec.map b) ≫ hV.fromSpec :=
        congrArg (fun m => m ≫ hV.fromSpec) hpb.w
      _ = (Spec.map r ≫ hW.fromSpec) ≫ f := (Category.assoc ..).trans
        ((congrArg (fun m => Spec.map r ≫ m) (hV.SpecMap_appLE_fromSpec f hW hWf)).trans
          (Category.assoc ..).symm)
  let j := pullback.lift _ _ hj
  refine (j.continuous.comp hc).congr ?_
  intro t
  have he : q t ≫ j = pairLift t.val := by
    apply pullback.hom_ext
    · calc
        (q t ≫ j) ≫ pullback.fst g f = q t ≫ (j ≫ pullback.fst g f) := Category.assoc ..
        _ = q t ≫ (Spec.map l ≫ hU.fromSpec) :=
          congrArg (fun m => q t ≫ m) (pullback.lift_fst ..)
        _ = (q t ≫ Spec.map l) ≫ hU.fromSpec := (Category.assoc ..).symm
        _ = cSpec (pA t).val ≫ hU.fromSpec := congrArg (fun m => m ≫ hU.fromSpec) (hqA t)
        _ = t.val.val.1.val := hfacA t
        _ = _ := (pullback.lift_fst ..).symm
    · calc
        (q t ≫ j) ≫ pullback.snd g f = q t ≫ (j ≫ pullback.snd g f) := Category.assoc ..
        _ = q t ≫ (Spec.map r ≫ hW.fromSpec) :=
          congrArg (fun m => q t ≫ m) (pullback.lift_snd ..)
        _ = (q t ≫ Spec.map r) ≫ hW.fromSpec := (Category.assoc ..).symm
        _ = cSpec (pB t).val ≫ hW.fromSpec := congrArg (fun m => m ≫ hW.fromSpec) (hqB t)
        _ = t.val.val.2.val := hfacB t
        _ = _ := (pullback.lift_snd ..).symm
  exact congrArg (fun m : complexSpectrum.{u} ⟶ pullback g f =>
    m (IsLocalRing.closedPoint (ULift.{u} ℂ))) he

end AnalyticReverse

namespace AnalyticReverse

open AnalyticChart CategoryTheory.Limits

lemma closed_pullback_of_analytic {X Y Z : Scheme.{u}} (sX : X ⟶ complexSpectrum)
    (sY : Y ⟶ complexSpectrum) [LocallyOfFiniteType sY]
    (f : X ⟶ Y) (hf : f ≫ sY = sX) [LocallyOfFiniteType f] [QuasiCompact f]
    (g : Z ⟶ Y) [LocallyOfFiniteType g]
    (ha : TopologicallyUniversallyClosed (analytificationMap f hf)) :
    IsClosedMap (pullback.fst g f) := by
  let sZ := g ≫ sY
  let sP := pullback.fst g f ≫ sZ
  let : LocallyOfFiniteType sZ := inferInstanceAs (LocallyOfFiniteType (g ≫ sY))
  let : LocallyOfFiniteType sP :=
    inferInstanceAs (LocallyOfFiniteType (pullback.fst g f ≫ sZ))
  let : IsLocallyNoetherian (pullback g f) := LocallyOfFiniteType.isLocallyNoetherian sP
  let : IsLocallyNoetherian Z := LocallyOfFiniteType.isLocallyNoetherian sZ
  intro C hC
  apply closed_of_analytic_constructible sZ _
    ((pullback.fst g f).isLocallyConstructible_image (closed_locallyConstructible hC))
  rw [← analytic_image_closedSet sP sZ (pullback.fst g f) rfl C hC]
  let F := AnalyticPair f hf g
  let pt (p : F) : ComplexPoints sP :=
    ⟨pairLift p, by
      change _ ≫ pullback.fst g f ≫ sZ = _
      rw [← Category.assoc]
      exact (congrArg (fun m => m ≫ sZ) (pullback.lift_fst ..)).trans p.val.1.property⟩
  let L (p : F) := p.val.1
  have hc : Continuous (fun p : F => basePt (pt p)) := continuous_pairLift f hf g
  have hL : IsClosedMap L := ha (ComplexPoints sZ) (analytificationMap g rfl)
    (analytificationMap_continuous g rfl)
  have hfac (p : F) : analytificationMap (pullback.fst g f) rfl (pt p) = L p :=
    Subtype.ext (pullback.lift_fst ..)
  have hsurj : Function.Surjective pt := by
    intro q
    have hsecond : pullback.snd g f ≫ sX = sP :=
      (congrArg (fun m => pullback.snd g f ≫ m) hf.symm).trans
        (pullback.condition_assoc (f := g) (g := f) sY).symm
    let y := analytificationMap (pullback.fst g f) (sX := sP) (sY := sZ) rfl q
    let x := analytificationMap (pullback.snd g f) hsecond q
    have hxy : analytificationMap g rfl y = analytificationMap f hf x := by
      apply Subtype.ext
      change (q.val ≫ pullback.fst g f) ≫ g = (q.val ≫ pullback.snd g f) ≫ f
      exact (Category.assoc ..).trans
        ((congrArg (fun m => q.val ≫ m) pullback.condition).trans (Category.assoc ..).symm)
    refine ⟨⟨(y, x), hxy⟩, Subtype.ext ?_⟩
    apply pullback.hom_ext
    · exact pullback.lift_fst ..
    · exact pullback.lift_snd ..
  have heq : analytificationMap (pullback.fst g f) (sX := sP) (sY := sZ) rfl ''
      (basePt (s := sP) ⁻¹' C) = L '' ((fun p => basePt (pt p)) ⁻¹' C) := by
    ext z
    constructor
    · rintro ⟨q, hqC, rfl⟩
      obtain ⟨p, rfl⟩ := hsurj q
      exact ⟨p, hqC, (hfac p).symm⟩
    · rintro ⟨p, hpC, rfl⟩
      exact ⟨pt p, hpC, hfac p⟩
  rw [heq]
  exact hL _ (hC.preimage hc)

end AnalyticReverse

namespace AnalyticReverse

open CategoryTheory.Limits MorphismProperty

end AnalyticReverse

namespace AnalyticReverse

open CategoryTheory.Limits MorphismProperty Opposite

noncomputable def stagePullbackMap {X Y Z W : Scheme.{u}} (f : X ⟶ Y)
    {g : Z ⟶ Y} {g' : W ⟶ Y} (l : Z ⟶ W) (hl : l ≫ g' = g) :
    pullback g f ⟶ pullback g' f :=
  pullback.lift (pullback.fst g f ≫ l) (pullback.snd g f) (by
    rw [Category.assoc, hl, pullback.condition])

lemma stagePullbackMap_fst {X Y Z W : Scheme.{u}} (f : X ⟶ Y)
    {g : Z ⟶ Y} {g' : W ⟶ Y} (l : Z ⟶ W) (hl : l ≫ g' = g) :
    stagePullbackMap f l hl ≫ pullback.fst g' f = pullback.fst g f ≫ l := by
  exact pullback.lift_fst _ _ _

lemma stagePullbackMap_snd {X Y Z W : Scheme.{u}} (f : X ⟶ Y)
    {g : Z ⟶ Y} {g' : W ⟶ Y} (l : Z ⟶ W) (hl : l ≫ g' = g) :
    stagePullbackMap f l hl ≫ pullback.snd g' f = pullback.snd g f := by
  exact pullback.lift_snd _ _ _

lemma stagePullbackMap_isPullback {X Y Z W : Scheme.{u}} (f : X ⟶ Y)
    {g : Z ⟶ Y} {g' : W ⟶ Y} (l : Z ⟶ W) (hl : l ≫ g' = g) :
    IsPullback (stagePullbackMap f l hl) (pullback.fst g f) (pullback.fst g' f) l := by
  apply IsPullback.of_right _ (stagePullbackMap_fst f l hl) (IsPullback.of_hasPullback g' f).flip
  rw [stagePullbackMap_snd, hl]
  exact (IsPullback.of_hasPullback g f).flip

set_option maxHeartbeats 600000 in
lemma closed_pullback_of_limiting_tests {I : Type u} [Category.{u} I] [IsCofiltered I]
    {X Y : Scheme.{u}} (f : X ⟶ Y) [QuasiCompact f]
    {E : I ⥤ Scheme.{u}} [∀ i j (l : i ⟶ j), IsAffineHom (E.map l)]
    (d : Cone E) (hd : IsLimit d) (g : d.pt ⟶ Y)
    (g' : ∀ i, E.obj i ⟶ Y)
    (hg' : ∀ i j (l : i ⟶ j), E.map l ≫ g' j = g' i)
    (hg : ∀ i, d.π.app i ≫ g' i = g)
    (hc : ∀ i, IsClosedMap (pullback.fst (g' i) f)) :
    IsClosedMap (pullback.fst g f) := by
  let D : I ⥤ Scheme.{u} :=
    { obj := fun i => pullback (g' i) f
      map := fun l => stagePullbackMap f (E.map l) (hg' _ _ l)
      map_id := fun i => by
        apply pullback.hom_ext
        · simp [stagePullbackMap_fst]
        · simp [stagePullbackMap_snd]
      map_comp := fun l m => by
        apply pullback.hom_ext
        · simp only [E.map_comp, Category.assoc, stagePullbackMap_fst]
          rw [← Category.assoc (stagePullbackMap f (E.map l) (hg' _ _ l)), stagePullbackMap_fst]
          simp only [Category.assoc]
        · simp [Category.assoc, stagePullbackMap_snd] }
  let α : D ⟶ E :=
    { app := fun i => pullback.fst (g' i) f
      naturality := fun i j l => stagePullbackMap_fst f (E.map l) (hg' _ _ l) }
  let c : Cone D :=
    { pt := pullback g f
      π :=
        { app := fun i => stagePullbackMap f (d.π.app i) (hg i)
          naturality := fun i j l => by
            simp only [Functor.const_obj_map, Category.id_comp]
            apply pullback.hom_ext
            · change stagePullbackMap f (d.π.app j) (hg j) ≫ _ =
                (stagePullbackMap f (d.π.app i) (hg i) ≫ stagePullbackMap f (E.map l) (hg' _ _ l)) ≫ _
              simp only [Category.assoc, stagePullbackMap_fst]
              rw [← Category.assoc (stagePullbackMap f (d.π.app i) (hg i)),
                stagePullbackMap_fst, Category.assoc, d.w]
            · change stagePullbackMap f (d.π.app j) (hg j) ≫ _ =
                (stagePullbackMap f (d.π.app i) (hg i) ≫ stagePullbackMap f (E.map l) (hg' _ _ l)) ≫ _
              simp [Category.assoc, stagePullbackMap_snd] } }
  let φ : (Cone.postcompose α).obj c ⟶ d :=
    { hom := pullback.fst g f
      w := fun i => (stagePullbackMap_fst f (d.π.app i) (hg i)).symm }
  have hPB (i) : IsPullback (c.π.app i) φ.hom (α.app i) (d.π.app i) :=
    stagePullbackMap_isPullback f (d.π.app i) (hg i)
  letI : IsConnected I := IsCofiltered.isConnected I
  have hlim := isLimitOfIsPullbackOfIsConnected α c d φ hPB hd
  letI hD (i j) (l : i ⟶ j) : IsAffineHom (D.map l) :=
    IsStableUnderBaseChange.of_isPullback (P := @IsAffineHom)
      (stagePullbackMap_isPullback f (E.map l) (hg' _ _ l)).flip inferInstance
  apply (isClosedMap_iff_specializingMap _).mpr
  exact specializing_of_limit α c d hlim φ.hom hPB hc

abbrev FGStage (R B : Type u) [CommRing R] [CommRing B] [Algebra R B] :=
  {S : Subalgebra R B // S.FG}

noncomputable def fgStage_of_element {R B : Type u} [CommRing R] [CommRing B] [Algebra R B]
    (b : B) : FGStage R B :=
  ⟨Algebra.adjoin R {b}, ⟨{b}, by simp⟩⟩

lemma fgStage_mem {R B : Type u} [CommRing R] [CommRing B] [Algebra R B] (b : B) :
    b ∈ (fgStage_of_element (R := R) b).val :=
  Algebra.subset_adjoin rfl

instance {R B : Type u} [CommRing R] [CommRing B] [Algebra R B] :
    Nonempty (FGStage R B) := ⟨fgStage_of_element 0⟩

instance {R B : Type u} [CommRing R] [CommRing B] [Algebra R B] :
    IsDirectedOrder (FGStage R B) :=
    ⟨fun i j => ⟨⟨i.val ⊔ j.val, i.property.sup j.property⟩,
    show i.val ≤ i.val ⊔ j.val from le_sup_left,
    show j.val ≤ i.val ⊔ j.val from le_sup_right⟩⟩

def fgStageDiagram (R B : Type u) [CommRing R] [CommRing B] [Algebra R B] :
    FGStage R B ⥤ CommRingCat.{u} where
  obj i := CommRingCat.of i.val
  map l := CommRingCat.ofHom (Subalgebra.inclusion (leOfHom l)).toRingHom
  map_id i := CommRingCat.hom_ext (RingHom.ext (fun _ => rfl))
  map_comp l m := CommRingCat.hom_ext (RingHom.ext (fun _ => rfl))

def fgStageCocone (R B : Type u) [CommRing R] [CommRing B] [Algebra R B] :
    Cocone (fgStageDiagram R B) where
  pt := CommRingCat.of B
  ι :=
    { app := fun i => CommRingCat.ofHom i.val.val.toRingHom
      naturality := fun i j l => CommRingCat.hom_ext (RingHom.ext (fun _ => rfl)) }

noncomputable def fgStageCocone_isColimit (R B : Type u)
    [CommRing R] [CommRing B] [Algebra R B] : IsColimit (fgStageCocone R B) := by
  let F := fgStageDiagram R B
  let G := forget CommRingCat.{u}
  letI : ReflectsColimit F G := reflectsColimit_of_reflectsIsomorphisms F G
  apply isColimitOfReflects G
  apply Types.FilteredColimit.isColimitOf'
  · intro b
    change B at b
    exact ⟨fgStage_of_element (R := R) b, ⟨b, fgStage_mem b⟩, rfl⟩
  · intro i x y h
    have hxy : x = y := Subtype.ext h
    exact ⟨i, 𝟙 i, congrArg _ hxy⟩

set_option maxHeartbeats 600000 in
lemma closed_affine_pullback_of_finiteTests {X Y : Scheme.{u}} (f : X ⟶ Y)
    [QuasiCompact f]
    (ht : ∀ {Z : Scheme.{u}} (g : Z ⟶ Y) [LocallyOfFiniteType g],
      IsClosedMap (pullback.fst g f))
    {U : Y.Opens} (hU : IsAffineOpen U) {B : CommRingCat.{u}}
    (a : Γ(Y, U) ⟶ B) : IsClosedMap (pullback.fst (Spec.map a ≫ hU.fromSpec) f) := by
  let R : CommRingCat.{u} := Γ(Y, U)
  letI : Algebra R B := a.hom.toAlgebra
  let F := fgStageDiagram R B
  let c₀ := fgStageCocone R B
  let H := F.op
  let E := H ⋙ Scheme.Spec
  let d : Cone E := Scheme.Spec.mapCone (coneOfCoconeUnop (F := H) c₀)
  have hd : IsLimit d := isLimitOfPreserves Scheme.Spec
    (isLimitConeOfCoconeUnop H (fgStageCocone_isColimit R B))
  letI hE (i j) (l : i ⟶ j) : IsAffineHom (E.map l) := by
    change IsAffineHom (Spec.map (F.map l.unop))
    infer_instance
  let a' (i : (FGStage R B)ᵒᵖ) : R ⟶ F.obj i.unop :=
    CommRingCat.ofHom (algebraMap R i.unop.val)
  let g' (i : (FGStage R B)ᵒᵖ) : E.obj i ⟶ Y := Spec.map (a' i) ≫ hU.fromSpec
  have hg' (i j) (l : i ⟶ j) : E.map l ≫ g' j = g' i := by
    change Spec.map (F.map l.unop) ≫ Spec.map (a' j) ≫ _ = _
    rw [← Category.assoc, ← Spec.map_comp]
    rfl
  have hg (i) : d.π.app i ≫ g' i = Spec.map a ≫ hU.fromSpec := by
    change Spec.map (c₀.ι.app i.unop) ≫ Spec.map (a' i) ≫ _ = _
    rw [← Category.assoc, ← Spec.map_comp]
    rfl
  refine closed_pullback_of_limiting_tests f d hd _ g' hg' hg fun i => ?_
  letI : Algebra.FiniteType R i.unop.val := (Subalgebra.fg_iff_finiteType _).mp i.unop.property
  letI : LocallyOfFiniteType (Spec.map (a' i)) := by
    apply (HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType)).mpr
    change (algebraMap R i.unop.val).FiniteType
    exact RingHom.finiteType_algebraMap.mpr inferInstance
  letI : LocallyOfFiniteType (g' i) := by
    change LocallyOfFiniteType (Spec.map (a' i) ≫ hU.fromSpec)
    infer_instance
  exact ht (g' i)

end AnalyticReverse

namespace AnalyticReverse

open CategoryTheory.Limits MorphismProperty

lemma universallyClosed_of_finiteTests {X Y : Scheme.{u}} (f : X ⟶ Y)
    [QuasiCompact f]
    (ht : ∀ {Z : Scheme.{u}} (g : Z ⟶ Y) [LocallyOfFiniteType g],
      IsClosedMap (pullback.fst g f)) : UniversallyClosed f := by
  rw [universallyClosed_eq]
  apply universally_mk'
  intro Z g _
  let p := pullback.fst g f
  change topologically @IsClosedMap p
  have cover (z : Z) : ∃ (V : Y.Opens) (_ : IsAffineOpen V) (U : Z.Opens),
      IsAffineOpen U ∧ z ∈ U ∧ U ≤ g ⁻¹ᵁ V := by
    obtain ⟨V, hV, hz, _⟩ :=
      exists_isAffineOpen_mem_and_subset (X := Y) (U := ⊤) (x := g z) (by trivial)
    obtain ⟨U, hU, hzU, hUV⟩ :=
      exists_isAffineOpen_mem_and_subset (X := Z) (U := g ⁻¹ᵁ V) (x := z) hz
    exact ⟨V, hV, U, hU, hzU, hUV⟩
  choose V hV U hU hz hUV using cover
  have hu : (⨆ z : Z, U z) = ⊤ := by
    apply top_unique
    intro z _
    exact (le_iSup U z) (hz z)
  apply IsZariskiLocalAtTarget.of_iSup_eq_top U hu
  intro z
  let a := g.appLE (V z) (U z) (hUV z)
  have hc := closed_affine_pullback_of_finiteTests f ht (hV z) a
  let Q : MorphismProperty Scheme.{u} := topologically @IsClosedMap
  let pz := p ∣_ U z
  let i := (hU z).isoSpec.hom
  have hi : i ≫ (Spec.map a ≫ (hV z).fromSpec) = (U z).ι ≫ g := by
    rw [(hV z).SpecMap_appLE_fromSpec g (hU z) (hUV z), ← Category.assoc,
      (hU z).isoSpec_hom_fromSpec]
  have hpb := (isPullback_morphismRestrict p (U z)).paste_vert (IsPullback.of_hasPullback g f)
  have hpb' : IsPullback (pz ≫ i) ((p ⁻¹ᵁ U z).ι ≫ pullback.snd g f)
      (Spec.map a ≫ (hV z).fromSpec) f :=
    hpb.of_iso (Iso.refl _) (hU z).isoSpec (Iso.refl _) (Iso.refl _)
      (Category.id_comp _).symm (by simp) ((Category.comp_id _).trans hi.symm) (by simp)
  change Q pz
  rw [← Q.cancel_right_of_respectsIso pz i, ← hpb'.isoPullback_hom_fst,
    Q.cancel_left_of_respectsIso]
  exact hc

end AnalyticReverse

theorem OMA.solution : type_of% @OMA.S_mo_503523.main := by
  intro X Y sX sY _ _ f overBase _ _
  refine ⟨AnalyticForward.universallyClosed_analytic sX sY f overBase, ?_⟩
  intro ha
  apply AnalyticReverse.universallyClosed_of_finiteTests f
  intro Z g _
  exact AnalyticReverse.closed_pullback_of_analytic sX sY f overBase g ha
