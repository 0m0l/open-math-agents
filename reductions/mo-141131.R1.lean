import OMAStatements.S_mo_141131

/- Credit: @bigdegenenergy -/

namespace OMA.R_mo_141131_R1

open MeasureTheory Set TopologicalSpace Topology Filter
open scoped Pointwise

/-- The countable-group case with finite orbits almost everywhere.
Only measurability of each individual translation is required. -/
def H1 : Prop :=
  ∀ (G : Type) [Group G] [Countable G]
    (X : Type) [MeasurableSpace X] [StandardBorelSpace X]
    (ν : Measure X) [IsProbabilityMeasure ν] [MulAction G X] [MeasurableConstSMul G X],
    (∀ᵐ x ∂ν, (MulAction.orbit G x).Finite) →
    ErgodicSMul G X ν → ∃ x : X, ∀ᵐ y ∂ν, y ∈ MulAction.orbit G x

/-- The complementary case: the locally compact group is not discrete. -/
def H2 : Prop :=
  ∀ (G : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G]
    [LocallyCompactSpace G] [SecondCountableTopology G],
    letI : MeasurableSpace G := borel G
    ∀ (X : Type) [MeasurableSpace X] [StandardBorelSpace X]
      (ν : Measure X) [IsProbabilityMeasure ν] [MulAction G X] [MeasurableSMul₂ G X],
      ¬ DiscreteTopology G → SMulInvariantMeasure G X ν →
      (∀ᵐ x ∂ν, OMA.S_mo_141131.IsCofinite (MulAction.stabilizer G x)) →
      ErgodicSMul G X ν → ∃ x : X, ∀ᵐ y ∂ν, y ∈ MulAction.orbit G x

section

/-- On a discrete coset space every singleton has the same mass. If the quotient
is countably infinite, any such mass gives either zero or infinite total mass. -/
private theorem finite_quotient_of_cofinite {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [DiscreteTopology G] [Countable G]
    (H : Subgroup G) (h : OMA.S_mo_141131.IsCofinite H) : Finite (G ⧸ H) := by
  classical
  haveI : DiscreteTopology (G ⧸ H) := QuotientGroup.discreteTopology (isOpen_discrete (H : Set G))
  have : Countable (G ⧸ H) := (QuotientGroup.mk_surjective (s := H)).countable
  letI : MeasurableSpace (G ⧸ H) := borel (G ⧸ H)
  haveI : BorelSpace (G ⧸ H) := ⟨rfl⟩
  obtain ⟨ρ, hp, hi⟩ := h
  let q : G ⧸ H := QuotientGroup.mk (1 : G)
  have hmass (x : G ⧸ H) : ρ {x} = ρ {q} := by
    obtain ⟨g, hg⟩ := MulAction.exists_smul_eq G q x
    rw [← hg, ← Set.smul_set_singleton]
    exact measure_smul ρ g {q}
  have hsum : (∑' _ : G ⧸ H, ρ {q}) = 1 := by
    simpa only [indicator_univ, hmass, measure_univ] using
      ρ.tsum_indicator_apply_singleton univ MeasurableSet.univ
  apply Finite.of_not_infinite
  intro hinf
  by_cases hm : ρ {q} = 0
  · simp [hm] at hsum
  · rw [ENNReal.tsum_const_eq_top_of_ne_zero hm] at hsum
    exact ENNReal.top_ne_one hsum

/-- A countable basis encodes each point by a subset of the natural numbers. -/
private theorem small_of_secondCountable_t1 (A : Type*) [TopologicalSpace A]
    [SecondCountableTopology A] [T1Space A] : Small.{0} A := by
  let B := countableBasis A
  haveI : Countable B := countable_countableBasis A
  obtain ⟨n, hn⟩ := Countable.exists_injective_nat B
  let code : A → Set ℕ := fun x ↦ {k | ∃ b : B, n b = k ∧ x ∈ (b : Set A)}
  refine small_of_injective (f := code) ?_
  intro x y hxy
  by_contra hne
  obtain ⟨b, hb, hxb, hbsub⟩ := (isBasis_countableBasis A).exists_subset_of_mem_open
    (u := ({y} : Set A)ᶜ) (by simpa) isClosed_singleton.isOpen_compl
  have hx : n ⟨b, hb⟩ ∈ code x := ⟨⟨b, hb⟩, rfl, hxb⟩
  rw [hxy] at hx
  obtain ⟨b', heq, hy⟩ := hx
  have he : b' = (⟨b, hb⟩ : B) := hn heq
  rw [he] at hy
  exact (hbsub hy) (mem_singleton y)

/-- Relabeling the acting group and the space preserves cofiniteness: push the
quotient probability forward along the map induced by the group isomorphism. -/
private theorem cofinite_transport {G K X Y : Type*} [Group G] [Group K]
    [TopologicalSpace G] [TopologicalSpace K] [IsTopologicalGroup G] [IsTopologicalGroup K]
    [MulAction G X] [MulAction K Y] (e : G ≃* K) (he : Continuous e) (f : X → Y)
    (hf : ∀ g x, f (g • x) = e g • f x) (x : X)
    (hc : OMA.S_mo_141131.IsCofinite (MulAction.stabilizer G x)) :
    OMA.S_mo_141131.IsCofinite (MulAction.stabilizer K (f x)) := by
  let H := MulAction.stabilizer G x
  let L := MulAction.stabilizer K (f x)
  let q : G ⧸ H → K ⧸ L := Quotient.lift (fun g : G ↦ QuotientGroup.mk (e g)) (by
    intro a b hab
    have hs : a⁻¹ * b ∈ H := QuotientGroup.eq.mp (Quotient.sound hab)
    apply QuotientGroup.eq.mpr
    rw [← map_inv, ← map_mul]
    exact MulAction.mem_stabilizer_iff.mpr
      ((hf (a⁻¹ * b) x).symm.trans (congrArg f (MulAction.mem_stabilizer_iff.mp hs))))
  have hq : Continuous q := (QuotientGroup.isQuotientMap_mk H).continuous_iff.mpr
    (QuotientGroup.continuous_mk.comp he)
  have hsmul (g : G) (a : G ⧸ H) : q (g • a) = e g • q a := by
    obtain ⟨b, rfl⟩ := QuotientGroup.mk_surjective a
    change QuotientGroup.mk (e (g * b)) = (QuotientGroup.mk (e g * e b) : K ⧸ L)
    rw [map_mul]
  letI : MeasurableSpace (G ⧸ H) := borel (G ⧸ H)
  letI : MeasurableSpace (K ⧸ L) := borel (K ⧸ L)
  haveI : BorelSpace (G ⧸ H) := ⟨rfl⟩
  haveI : BorelSpace (K ⧸ L) := ⟨rfl⟩
  obtain ⟨ρ, hp, hi⟩ := hc
  change IsProbabilityMeasure ρ at hp
  change SMulInvariantMeasure G (G ⧸ H) ρ at hi
  exact ⟨ρ.map q, ρ.isProbabilityMeasure_map hq.measurable.aemeasurable, by
    refine ⟨?_⟩
    intro k s hs
    obtain ⟨g, rfl⟩ := e.surjective k
    rw [Measure.map_apply hq.measurable (hs.preimage (measurable_const_smul _)),
      Measure.map_apply hq.measurable hs]
    have hh : q ⁻¹' ((fun y ↦ e g • y) ⁻¹' s) = (fun y ↦ g • y) ⁻¹' (q ⁻¹' s) := by
      ext y
      simp [hsmul]
    rw [hh, SMulInvariantMeasure.measure_preimage_smul g (hs.preimage hq.measurable)]⟩

/-- Ergodicity is preserved by a measurable equivariant relabeling. -/
private theorem ergodic_transport {G K X Y : Type*} [Group G] [Group K]
    [MeasurableSpace X] [MeasurableSpace Y] [MulAction G X] [MulAction K Y]
    [MeasurableConstSMul K Y] {ν : Measure X} (e : G ≃* K) (f : X ≃ᵐ Y)
    (hf : ∀ g x, f (g • x) = e g • f x) (h : ErgodicSMul G X ν) :
    ErgodicSMul K Y (ν.map f) := by
  have hinv : SMulInvariantMeasure K Y (ν.map f) := by
    constructor
    intro k s hs
    obtain ⟨g, rfl⟩ := e.surjective k
    rw [Measure.map_apply f.measurable (hs.preimage (measurable_const_smul _)),
      Measure.map_apply f.measurable hs]
    have hh : f ⁻¹' ((fun y ↦ e g • y) ⁻¹' s) = (fun y ↦ g • y) ⁻¹' (f ⁻¹' s) := by
      ext y
      simp [hf]
    rw [hh, SMulInvariantMeasure.measure_preimage_smul g (hs.preimage f.measurable)]
  refine { toSMulInvariantMeasure := hinv, aeconst_of_forall_preimage_smul_ae_eq := ?_ }
  intro s hs hinv'
  have hh := ErgodicSMul.aeconst_of_forall_preimage_smul_ae_eq (G := G)
    (hs.preimage f.measurable) (μ := ν) (by
      intro g
      filter_upwards [f.measurableEmbedding.ae_map_iff.mp (hinv' (e g))] with x hx
      change s (f (g • x)) = s (f x)
      rw [hf]
      exact hx)
  rw [eventuallyConst_set'] at hh ⊢
  exact hh.imp f.measurableEmbedding.ae_map_iff.mpr f.measurableEmbedding.ae_map_iff.mpr

/-- Use small homeomorphic copies so that the universe levels in the two
propositions are fixed independently of the universes of the target. -/
private theorem reduce_to_small (h1 : H1) (h2 : H2)
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G]
    [LocallyCompactSpace G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
    (X : Type*) [MeasurableSpace X] [StandardBorelSpace X] (ν : Measure X)
    [IsProbabilityMeasure ν] [MulAction G X] [MeasurableSMul₂ G X]
    (hc : ∀ᵐ x ∂ν, OMA.S_mo_141131.IsCofinite (MulAction.stabilizer G x))
    (he : ErgodicSMul G X ν) : ∃ x : X, ∀ᵐ y ∂ν, y ∈ MulAction.orbit G x := by
  classical
  letI := upgradeStandardBorel X
  have := small_of_secondCountable_t1 G
  have := small_of_secondCountable_t1 X
  let K := Shrink.{0} G
  let Y := Shrink.{0} X
  let e : K ≃* G := Shrink.mulEquiv
  let et : G ≃ₜ K := Shrink.homeomorph G
  let ft : X ≃ₜ Y := Shrink.homeomorph X
  have : IsTopologicalGroup K := et.symm.isInducing.topologicalGroup e
  have : T2Space K := et.t2Space
  have : LocallyCompactSpace K := et.symm.isClosedEmbedding.locallyCompactSpace
  have : SecondCountableTopology K := et.symm.isEmbedding.secondCountableTopology
  let : MeasurableSpace K := borel K
  have : BorelSpace K := ⟨rfl⟩
  let : MeasurableSpace Y := borel Y
  have : BorelSpace Y := ⟨rfl⟩
  have : PolishSpace Y := ft.symm.isClosedEmbedding.polishSpace
  let f : X ≃ᵐ Y := ft.toMeasurableEquiv
  let : MulAction K X := MulAction.compHom X e.toMonoidHom
  let act : MulAction K Y := Equiv.mulAction (M := K) f.symm.toEquiv
  letI : MulAction K Y := act
  letI : SMul K Y := act.toSMul
  have hf (g : G) (x : X) : f (g • x) = e.symm g • f x := by
    change f (g • x) = f (e (e.symm g) • f.symm (f x))
    rw [e.apply_symm_apply, f.symm_apply_apply]
  have : MeasurableSMul₂ K Y := by
    refine ⟨?_⟩
    change Measurable (fun p : K × Y ↦ f (e p.1 • f.symm p.2))
    have hme : Measurable (e : K → G) := et.symm.continuous.measurable
    exact f.measurable.comp ((hme.comp measurable_fst).smul (f.symm.measurable.comp measurable_snd))
  let ρ := ν.map f
  have : IsProbabilityMeasure ρ := ν.isProbabilityMeasure_map f.measurable.aemeasurable
  have herg : ErgodicSMul K Y ρ := ergodic_transport e.symm f hf he
  have hcof : ∀ᵐ y ∂ρ, OMA.S_mo_141131.IsCofinite (MulAction.stabilizer K y) := by
    apply f.measurableEmbedding.ae_map_iff.mpr
    exact hc.mono fun x hx ↦ cofinite_transport e.symm et.continuous f hf x hx
  have hresult : ∃ y : Y, ∀ᵐ w ∂ρ, w ∈ MulAction.orbit K y := by
    by_cases hd : DiscreteTopology K
    · haveI : DiscreteTopology K := hd
      haveI : Countable K := separableSpace_iff_countable.mp inferInstance
      apply h1 K Y ρ _ herg
      filter_upwards [hcof] with y hy
      haveI : Finite (K ⧸ MulAction.stabilizer K y) := finite_quotient_of_cofinite _ hy
      exact Set.finite_coe_iff.mp (Finite.of_equiv _ (MulAction.orbitEquivQuotientStabilizer K y).symm)
    · exact h2 K Y ρ hd herg.toSMulInvariantMeasure hcof herg
  obtain ⟨y, hy⟩ := hresult
  refine ⟨f.symm y, (f.measurableEmbedding.ae_map_iff.mp hy).mono fun x hx ↦ ?_⟩
  obtain ⟨k, hk⟩ := MulAction.mem_orbit_iff.mp hx
  refine MulAction.mem_orbit_iff.mpr ⟨e k, f.injective ?_⟩
  simpa only [hf, e.symm_apply_apply, f.apply_symm_apply] using hk

end

/-- Discrete second-countable groups are countable, and discreteness turns the
cofinite-stabilizer assumption into finiteness of almost every orbit. -/
theorem main : H1 → H2 → type_of% @OMA.S_mo_141131.main := by
  intro h1 h2 G _ _ _ _ _ _ X _ _ ν _ _ _ _ hc he
  letI : MeasurableSpace G := borel G
  haveI : BorelSpace G := ⟨rfl⟩
  exact reduce_to_small h1 h2 G X ν hc he

end OMA.R_mo_141131_R1
