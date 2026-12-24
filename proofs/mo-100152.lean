import OMAStatements.S_mo_100152
import Mathlib

/-!
A dense sequence of translations makes almost every phase section of an
invariant event null or conull. Orthogonal invariance forces its section
mass to be constant almost everywhere in the frame. For the extremality
criterion the density of an absolutely continuous invariant probability
is invariant, so its distribution assigns each Borel set zero or one.
The converse conditions on an invariant event and its complement.
-/
noncomputable section
namespace PhaseFields
open OMA.S_mo_100152

section SkewPart
open MeasureTheory MeasureTheory.Measure Set Function Filter
open scoped ENNReal
variable {K T I : Type*} [Group K] [MeasurableSpace K] [MeasurableMul₂ K] [MeasurableInv K]
  [AddCommGroup T] [TopologicalSpace T] [IsTopologicalAddGroup T] [T2Space T]
  [MeasurableSpace T] [BorelSpace T] [SecondCountableTopology T]
  {μ : Measure K} {ν : Measure T} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
  [μ.IsMulLeftInvariant] [ν.IsAddLeftInvariant] [ν.InnerRegular]

theorem skew_preserves (f : K → T) (hf : Measurable f) :
    MeasurePreserving (fun p : K × T => (p.1,f p.1 + p.2)) (μ.prod ν) (μ.prod ν) :=
  (MeasurePreserving.id μ).skew_product ((hf.comp measurable_fst).add measurable_snd)
    (ae_of_all _ fun k => (measurePreserving_add_left ν (f k)).map_eq)

theorem skew_zero_one [Countable I] (v : K → I → T) (hd : ∀ k, DenseRange (v k))
    {S : Set (K × T)} (hs : MeasurableSet S)
    (ht : ∀ i, ∀ᵐ p ∂μ.prod ν, (p.1,v p.1 i + p.2) ∈ S ↔ p ∈ S)
    (hr : ∀ q : K, ∀ᵐ p ∂μ.prod ν, (q*p.1,p.2) ∈ S ↔ p ∈ S) :
    (μ.prod ν) S = 0 ∨ (μ.prod ν) S = 1 := by
  let mass (k : K) := ν (Prod.mk k ⁻¹' S)
  have mf : Measurable mass := measurable_measure_prodMk_left hs
  have slice (k : K) : MeasurableSet (Prod.mk k ⁻¹' S) := hs.preimage measurable_prodMk_left
  have good : ∀ᵐ k ∂μ, ∀ i, ∀ᵐ t ∂ν, (k,v k i+t) ∈ S ↔ (k,t) ∈ S :=
    ae_all_iff.mpr fun i => ae_ae_of_ae_prod (ht i)
  have vals : ∀ᵐ k ∂μ, mass k=0 ∨ mass k=1 := by
    filter_upwards [good] with k hk
    have d : Dense (range (v k)) := hd k
    have dense : Dense {g : T | ((g+·) ⁻¹' (Prod.mk k ⁻¹' S)) =ᵐ[ν] (Prod.mk k ⁻¹' S)} :=
      d.mono (by rintro _ ⟨i,rfl⟩; exact (hk i).mono fun t ht' => propext ht')
    have ec := aeconst_of_dense_setOfPred_preimage_vadd_ae (M:=T) (slice k).nullMeasurableSet dense
    rcases eventuallyConst_set.mp ec with conull | null
    · exact Or.inr ((mem_ae_iff_prob_eq_one (slice k)).mp conull)
    · exact Or.inl (by simpa [ae_iff,mass,Set.preimage] using null)
  let A := {k | mass k=1}
  have ma : MeasurableSet A := measurableSet_eq_fun mf measurable_const
  have ec := ErgodicSMul.aeconst_of_forall_preimage_smul_ae_eq (G:=K) (μ:=μ) ma (fun q => by
    filter_upwards [ae_ae_of_ae_prod (hr q)] with k hk
    have eq : Prod.mk (q*k) ⁻¹' S =ᵐ[ν] Prod.mk k ⁻¹' S :=
      hk.mono fun t ht' => propext ht'
    exact propext (by change mass (q*k)=1 ↔ mass k=1; rw [show mass (q*k)=mass k from measure_congr eq]))
  rw [Measure.prod_apply hs]
  change ∫⁻ k, mass k ∂μ = 0 ∨ ∫⁻ k, mass k ∂μ = 1
  rcases eventuallyConst_set.mp ec with one | zero
  · right
    calc
      _ = ∫⁻ _ : K, (1 : ℝ≥0∞) ∂μ := lintegral_congr_ae one
      _ = 1 := by simp
  · left
    calc
      _ = ∫⁻ _ : K, (0 : ℝ≥0∞) ∂μ := lintegral_congr_ae (by
        filter_upwards [vals,zero] with k h h'; exact h.resolve_right h')
      _ = 0 := by simp

end SkewPart

section GroupPart
open Set Matrix MeasureTheory MeasureTheory.Measure



variable {d : ℕ}

theorem rot_compact : CompactSpace (Rot d) := by
  let S := (Matrix.unitaryGroup (Fin d) ℝ : Set (Matrix (Fin d) (Fin d) ℝ))
  have hclosed : IsClosed S := by
    have eq : S = {A | A*star A=1} := Set.ext fun _ => Matrix.mem_unitaryGroup_iff
    rw [eq]
    exact isClosed_eq (continuous_id.mul continuous_star) continuous_const
  let box : Set (Matrix (Fin d) (Fin d) ℝ) := {A | ∀ i j, A i j ∈ Icc (-1:ℝ) 1}
  have hc : IsCompact box := isCompact_pi_infinite fun i => isCompact_pi_infinite fun j => isCompact_Icc
  have sub : S ⊆ box := by
    intro A h
    have bound (i j : Fin d) : (A i j)^2 ≤ 1 := by
      have u := congrArg (fun M : Matrix (Fin d) (Fin d) ℝ => M i i) (Matrix.mem_unitaryGroup_iff.mp h)
      simp only [Matrix.mul_apply,Matrix.star_apply,star_trivial,Matrix.one_apply_eq] at u
      rw [← u]
      simpa [sq] using Finset.single_le_sum (f:=fun t => A i t*A i t) (fun t _ => mul_self_nonneg _) (Finset.mem_univ j)
    intro i j
    have := bound i j
    constructor <;> nlinarith
  exact isCompact_iff_compactSpace.mp (hc.of_isClosed_subset hclosed sub)


instance rotSecond : SecondCountableTopology (Rot d) := by
  change SecondCountableTopology {A : Fin d → Fin d → ℝ // A ∈ Matrix.unitaryGroup (Fin d) ℝ}
  infer_instance


def orientationLaw (d : ℕ) : Measure (Rot d) :=
  letI : CompactSpace (Rot d) := rot_compact
  haarMeasure (⊤ : TopologicalSpace.PositiveCompacts (Rot d))

instance orientationProb : IsProbabilityMeasure (orientationLaw d) := by
  letI : CompactSpace (Rot d) := rot_compact
  exact ⟨haarMeasure_self⟩
instance orientationHaar : (orientationLaw d).IsMulLeftInvariant := by
  letI : CompactSpace (Rot d) := rot_compact
  unfold orientationLaw
  infer_instance



theorem coords_cont : Continuous fun p : Rot d × Point d => coords p.1 p.2 :=
  (continuous_subtype_val.comp continuous_fst).matrix_mulVec continuous_snd

theorem coords_surj (k : Rot d) : Function.Surjective (coords k) := by
  intro x
  refine ⟨coords k⁻¹ x, ?_⟩
  simp only [coords,Matrix.mulVec_mulVec,← Matrix.UnitaryGroup.mul_val,mul_inv_cancel,Matrix.UnitaryGroup.one_val,Matrix.one_mulVec]

theorem wrap_surj : Function.Surjective (wrap (d:=d)) := by
  intro t
  choose x hx using (fun i => (QuotientAddGroup.mk_surjective (t i)))
  exact ⟨x,funext hx⟩

theorem wrap_cont : Continuous (wrap (d:=d)) :=
  continuous_pi fun i => (AddCircle.continuous_mk' 1).comp (continuous_apply i)


end GroupPart

section FieldPart
open Set Matrix MeasureTheory MeasureTheory.Measure Function Filter TopologicalSpace
variable {d : ℕ} {A : Type*} [TopologicalSpace A]

theorem phaseProb (d : ℕ) : IsProbabilityMeasure (phaseLaw d) := by
  letI : IsProbabilityMeasure (volume : Measure UnitAddCircle) := ⟨UnitAddCircle.measure_univ⟩
  infer_instance


theorem field_cont (f : C(Tor d,A)) : Continuous fun p : Rot d × Tor d => field f p.1 p.2 := by
  apply ContinuousMap.continuous_of_continuous_uncurry
  exact f.continuous.comp ((wrap_cont.comp (coords_cont.comp
    ((continuous_fst.comp continuous_fst).inv.prodMk continuous_snd))).add (continuous_snd.comp continuous_fst))



theorem translate_cont (a : Point d) : Continuous (OMA.S_mo_100152.translate (A:=A) a) :=
  ContinuousMap.continuous_precomp _

theorem rotate_cont (q : Rot d) : Continuous (rotate (A:=A) q) :=
  ContinuousMap.continuous_precomp _

theorem shift_eq (f : C(Tor d,A)) (k : Rot d) (t : Tor d) (a : Point d) :
    OMA.S_mo_100152.translate a (field f k t) = field f k (wrap (coords k⁻¹ a)+t) := by
  ext x
  change f (wrap (k⁻¹.val.mulVec (a+x))+t) = _
  apply congrArg f
  funext i
  simp [coords,wrap,Matrix.mulVec_add,AddCircle.coe_add,add_assoc,add_left_comm,add_comm]

theorem rot_eq (f : C(Tor d,A)) (k q : Rot d) (t : Tor d) :
    rotate q (field f k t) = field f (q*k) t := by
  ext x
  change f (wrap (coords k⁻¹ (coords q⁻¹ x))+t)=_
  simp only [field,coords,_root_.mul_inv_rev,Matrix.UnitaryGroup.mul_val,Matrix.mulVec_mulVec,
    ContinuousMap.coe_mk]



abbrev law (f : C(Tor d,A)) : Measure C(Point d,A) :=
  ((orientationLaw d).prod (phaseLaw d)).map (fun p => field f p.1 p.2)

theorem factor_preserving {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {μ : Measure X} {F : X → Y} {a : X → X} {b : Y → Y}
    (m : Measurable F) (mb : Measurable b) (ha : MeasurePreserving a μ μ)
    (eq : ∀ x, b (F x) = F (a x)) : MeasurePreserving b (μ.map F) (μ.map F) := by
  refine ⟨mb,?_⟩
  rw [Measure.map_map mb m,show b ∘ F=F ∘ a from funext eq,← Measure.map_map m ha.measurable,ha.map_eq]

theorem field_law (f : C(Tor d,A)) :
    IsProbabilityMeasure (law f) ∧
    (∀ a, MeasurePreserving (OMA.S_mo_100152.translate a) (law f) (law f)) ∧
    (∀ q, MeasurePreserving (rotate q) (law f) (law f)) ∧
    ∀ B : Set C(Point d,A), MeasurableSet B →
      (∀ a, (OMA.S_mo_100152.translate a) ⁻¹' B =ᵐ[law f] B) →
      (∀ q, (rotate q) ⁻¹' B =ᵐ[law f] B) → law f B=0 ∨ law f B=1 := by
  letI := phaseProb d
  let F (p : Rot d × Tor d) := field f p.1 p.2
  have m : Measurable F := (field_cont f).measurable
  let R := (orientationLaw d).prod (phaseLaw d)
  let v (k : Rot d) (a : Point d) := wrap (coords k⁻¹ a)
  have contv (a : Point d) : Continuous fun k : Rot d => v k a :=
    wrap_cont.comp (coords_cont.comp (continuous_inv.prodMk continuous_const))
  refine ⟨isProbabilityMeasure_map m.aemeasurable, fun a => ?_, fun q => ?_,?_⟩
  · exact factor_preserving m (translate_cont a).measurable (skew_preserves (fun k => v k a) (contv a).measurable)
      (fun p => shift_eq f p.1 p.2 a)
  · exact factor_preserving m (rotate_cont q).measurable
      ((measurePreserving_mul_left (orientationLaw d) q).prod (MeasurePreserving.id (phaseLaw d)))
      (fun p => rot_eq f p.1 q p.2)
  · intro B hB trans rot
    rw [law,Measure.map_apply m hB]
    let a := denseSeq (Point d)
    have hd (k : Rot d) : DenseRange (fun i => v k (a i)) :=
      (wrap_surj.comp (coords_surj k⁻¹)).denseRange.comp (denseRange_denseSeq _)
        (wrap_cont.comp (coords_cont.comp (continuous_const.prodMk continuous_id)))
    apply skew_zero_one (fun k i => v k (a i)) hd (hB.preimage m)
    · intro i
      filter_upwards [ae_of_ae_map m.aemeasurable (trans (a i))] with p hp
      change (OMA.S_mo_100152.translate (a i) (field f p.1 p.2) ∈ B) = (F p ∈ B) at hp
      rw [shift_eq] at hp
      exact Iff.of_eq hp
    · intro q
      filter_upwards [ae_of_ae_map m.aemeasurable (rot q)] with p hp
      change (rotate q (field f p.1 p.2) ∈ B) = (F p ∈ B) at hp
      rw [rot_eq] at hp
      exact Iff.of_eq hp

end FieldPart

section FixedPart
open Set Matrix MeasureTheory MeasureTheory.Measure Function Filter TopologicalSpace
variable {d : ℕ} {A : Type*} [TopologicalSpace A]


theorem fixed_law (f : C(Tor d,A)) (k : Rot d) :
    IsProbabilityMeasure (fixedLaw f k) ∧
    (∀ a, MeasurePreserving (OMA.S_mo_100152.translate a) (fixedLaw f k) (fixedLaw f k)) ∧
    ∀ B : Set C(Point d,A), MeasurableSet B →
      (∀ a, (OMA.S_mo_100152.translate a) ⁻¹' B =ᵐ[fixedLaw f k] B) → fixedLaw f k B=0 ∨ fixedLaw f k B=1 := by
  letI := phaseProb d
  have m : Measurable (field f k) := ((field_cont f).comp (continuous_const.prodMk continuous_id)).measurable
  refine ⟨isProbabilityMeasure_map m.aemeasurable, fun a =>
    factor_preserving m (translate_cont a).measurable (measurePreserving_add_left (phaseLaw d) (wrap (coords k⁻¹ a)))
      (fun t => shift_eq f k t a),?_⟩
  intro B hB trans
  rw [fixedLaw,Measure.map_apply m hB]
  letI : (phaseLaw d).IsAddLeftInvariant := by infer_instance
  letI : MeasurableAdd₂ (Tor d) := by infer_instance
  letI : MeasurableNeg (Tor d) := by infer_instance
  have ec := ErgodicVAdd.aeconst_of_forall_preimage_vadd_ae_eq (G:=Tor d) (μ:=phaseLaw d) (hB.preimage m) (fun u => by
    obtain ⟨x,hx⟩ := (wrap_surj.comp (coords_surj k⁻¹)) u
    filter_upwards [ae_of_ae_map m.aemeasurable (trans x)] with t ht
    change (OMA.S_mo_100152.translate x (field f k t) ∈ B) = (field f k t ∈ B) at ht
    rw [shift_eq] at ht
    rwa [← hx])
  rcases eventuallyConst_set.mp ec with conull | null
  · exact Or.inr ((mem_ae_iff_prob_eq_one (hB.preimage m)).mp conull)
  · exact Or.inl (by simpa [ae_iff,Set.preimage] using null)


theorem cube_sampler (d : ℕ) : MeasurePreserving (wrap (d:=d)) (cubeLaw d) (phaseLaw d) := by
  apply measurePreserving_pi
  intro i
  simpa using UnitAddCircle.measurePreserving_mk 0

theorem single_site [MeasurableSpace A] [BorelSpace A] (f : C(Tor d,A)) (k : Rot d) (x : Point d) :
    (fixedLaw f k).map (fun y : C(Point d,A) => y x)=(phaseLaw d).map f := by
  letI := phaseProb d
  have mf : Measurable (field f k) := ((field_cont f).comp (continuous_const.prodMk continuous_id)).measurable
  rw [fixedLaw,Measure.map_map]
  · change Measure.map (f ∘ (wrap (coords k⁻¹ x)+·)) _ = _
    rw [← Measure.map_map f.continuous.measurable (measurable_const_add _),
      (measurePreserving_add_left (phaseLaw d) _).map_eq]
  · exact (continuous_eval_const x).measurable
  · exact mf

end FixedPart

section ExtremePart
open Filter Set Function MeasureTheory MeasureTheory.Measure ProbabilityTheory
open scoped ENNReal
variable {X J : Type*} [MeasurableSpace X]



theorem eq_of_ac {T : J → X → X} {ν μ : Measure X} (hm : μ ∈ stationary T)
    (hn : ν ∈ stationary T) (he : zeroOne T μ) (ac : ν ≪ μ) : ν=μ := by
  letI := hm.1
  letI := hn.1
  let f := ν.rnDeriv μ
  have mf : Measurable f := measurable_rnDeriv _ _
  have rho : ∀ j, f =ᵐ[μ] f ∘ T j := fun j => ((hn.2 j).rnDeriv_comp_aeEq (hm.2 j)).symm
  letI : IsProbabilityMeasure (μ.map f) := isProbabilityMeasure_map mf.aemeasurable
  letI : IsZeroOneMeasure (μ.map f) := ⟨fun {s} hs => by
    rw [Measure.map_apply mf hs]
    exact he _ (hs.preimage mf) fun j => (rho j).mono (fun x hx => propext (by
      change f (T j x) ∈ s ↔ f x ∈ s
      rw [show f x=f (T j x) from hx]))⟩
  obtain ⟨c,hc⟩ := IsZeroOneMeasure.exists_eq_dirac (μ:=μ.map f)
  have hc' : f =ᵐ[μ] fun _ => c := by
    apply ae_of_ae_map (μ:=μ) (p:=fun y => y=c) mf.aemeasurable
    rw [hc]; simp
  have eq : ν=c • μ := by
    ext s hs
    calc
      ν s = ∫⁻ x in s, f x ∂μ := (setLIntegral_rnDeriv ac _).symm
      _ = ∫⁻ _ in s, c ∂μ := lintegral_congr_ae (hc'.filter_mono (ae_mono restrict_le_self))
      _ = _ := by simp
  have mass := congrArg (fun m : Measure X => m univ) eq
  have val : c=1 := by simpa using mass.symm
  simpa [val] using eq

theorem characterize (T : J → X → X) (μ : Measure X) :
    μ ∈ extremePoints ℝ≥0∞ (stationary T) ↔ μ ∈ stationary T ∧ zeroOne T μ := by
  constructor
  · intro hm
    have mem := hm.1
    letI := mem.1
    refine ⟨mem,?_⟩
    intro s hs hi
    by_contra! contra
    have hs0 := contra.1
    have hc0 : μ sᶜ ≠ 0 := fun h => contra.2 ((prob_compl_eq_zero_iff hs).mp h)
    have condmem {B : Set X} (mb : MeasurableSet B) (h0 : μ B ≠ 0)
        (invar : ∀ j, (T j) ⁻¹' B =ᵐ[μ] B) : μ[|B] ∈ stationary T := by
      refine ⟨cond_isProbabilityMeasure h0, fun j => ?_⟩
      have q := (mem.2 j).restrict_preimage mb
      rw [Measure.restrict_congr_set (invar j)] at q
      exact q.smul_measure _
    have eq : μ[|s]=μ := by
      apply hm.2 (condmem hs hs0 hi) (condmem hs.compl hc0 (fun j => by
        rw [preimage_compl]; exact (hi j).compl))
      refine ⟨μ s,μ sᶜ,hs0.bot_lt,hc0.bot_lt,by simp [measure_add_measure_compl hs],?_⟩
      simp [ProbabilityTheory.cond,smul_smul,ENNReal.mul_inv_cancel,hs0,hc0,measure_ne_top,hs]
    have h := congrArg (fun m : Measure X => m sᶜ) eq
    apply hc0
    simpa [ProbabilityTheory.cond_apply,hs] using h.symm
  · rintro ⟨mem,he⟩
    rw [mem_extremePoints_iff_left]
    refine ⟨mem,?_⟩
    rintro ν hν θ hθ ⟨a,b,ha,hb,hab,eq⟩
    apply eq_of_ac mem hν he
    rw [← eq]
    apply Measure.AbsolutelyContinuous.add_right
    exact absolutelyContinuous_smul ha.ne'

end ExtremePart

end PhaseFields
end

open OMA.S_mo_100152 PhaseFields in
theorem OMA.solution : type_of% @OMA.S_mo_100152.main := by
  refine ⟨?_,fun _ _ _ _ _ f k x => single_site f k x, fun _ _ _ T μ => characterize T μ⟩
  intro d
  refine ⟨cube_sampler d,orientationLaw d,orientationProb,orientationHaar,?_⟩
  intro A _ f
  refine ⟨fun k => ?_,field_law f⟩
  obtain ⟨p,t,e⟩ := fixed_law f k
  exact ⟨⟨p,t⟩,e⟩
