import OMAStatements.S_mo_292653

/-
Cohomological crux. For each universe u, take G to be the universe lift of
ℤ_[3]² ⋊ ℤ_[3], where the outer group acts on the two coordinates with
weights +1 and −1, and take H to be the coordinate with weight −1.
With the trivial action on ULift.{u} ℤ, there exists a nonzero class
x : H⁴(G, ULift.{u} ℤ) with 3 • x = 0. For every n : ℕ with 2 < n and
every A : TopRep.{u} ℤ (G ⧸ H) whose topology is discrete and whose action
(G ⧸ H) × A → A is continuous, every x : Hⁿ(G ⧸ H, A) with 3 • x = 0
is zero. These cohomology groups are continuous cohomology.
-/

open Filter Topology CategoryTheory ContRepresentation TopRep

namespace Mo292653

open OMA.S_mo_292653

universe u

local instance : Fact (Nat.Prime 3) := ⟨by decide⟩

private abbrev Z3 := ℤ_[3]

private lemma tendsto_three_powers : Tendsto (fun n : ℕ => (3 : Z3) ^ n) atTop (𝓝 0) := by
  apply tendsto_pow_atTop_nhds_zero_iff_norm_lt_one.mpr
  rw [show (3 : Z3) = ((3 : ℕ) : Z3) from rfl, PadicInt.norm_p]
  norm_num

private noncomputable def chi : AddChar Z3 Z3 :=
  PadicInt.addChar_of_value_at_one 3 tendsto_three_powers

private lemma continuous_chi : Continuous chi :=
  PadicInt.continuous_addChar_of_value_at_one tendsto_three_powers

private lemma chi_one : chi 1 = 4 := by
  unfold chi
  rw [PadicInt.addChar_of_value_at_one_def]
  norm_num

private lemma chi_mul_neg (s : Z3) : chi s * chi (-s) = 1 := by
  rw [← chi.map_add_eq_mul, add_neg_cancel, chi.map_zero_eq_one]

private noncomputable def dilation {I : Type} (w : I → Z3) (t : Z3) :
    MulAut (Multiplicative (I → Z3)) where
  toFun x := Multiplicative.ofAdd fun i => chi (w i * t) * x.toAdd i
  invFun x := Multiplicative.ofAdd fun i => chi (-(w i * t)) * x.toAdd i
  left_inv x := by
    apply Multiplicative.toAdd.injective
    ext i
    change chi (-(w i * t)) * (chi (w i * t) * x.toAdd i) = x.toAdd i
    rw [← mul_assoc, mul_comm (chi (-(w i * t))), chi_mul_neg, one_mul]
  right_inv x := by
    apply Multiplicative.toAdd.injective
    ext i
    change chi (w i * t) * (chi (-(w i * t)) * x.toAdd i) = x.toAdd i
    rw [← mul_assoc, chi_mul_neg, one_mul]
  map_mul' x y := by
    apply Multiplicative.toAdd.injective
    ext i
    exact mul_add (chi (w i * t)) (x.toAdd i) (y.toAdd i)

private noncomputable def action {I : Type} (w : I → Z3) :
    Multiplicative Z3 →* MulAut (Multiplicative (I → Z3)) where
  toFun t := dilation w t.toAdd
  map_one' := by
    apply MulEquiv.ext
    intro x
    apply Multiplicative.toAdd.injective
    ext i
    change chi (w i * 0) * x.toAdd i = x.toAdd i
    rw [mul_zero, chi.map_zero_eq_one, one_mul]
  map_mul' t s := by
    apply MulEquiv.ext
    intro x
    apply Multiplicative.toAdd.injective
    ext i
    change chi (w i * (t.toAdd + s.toAdd)) * x.toAdd i =
      chi (w i * t.toAdd) * (chi (w i * s.toAdd) * x.toAdd i)
    rw [mul_add, chi.map_add_eq_mul, mul_assoc]

private abbrev PadicSplit {I : Type} (w : I → Z3) :=
  SemidirectProduct (Multiplicative (I → Z3)) (Multiplicative Z3) (action w)

private noncomputable local instance {I : Type} (w : I → Z3) : TopologicalSpace (PadicSplit w) :=
  TopologicalSpace.induced (SemidirectProduct.equivProd (φ := action w)) inferInstance

private noncomputable def splitHomeo {I : Type} (w : I → Z3) :
    PadicSplit w ≃ₜ (Multiplicative (I → Z3) × Multiplicative Z3) where
  toEquiv := SemidirectProduct.equivProd (φ := action w)
  continuous_toFun := continuous_induced_dom
  continuous_invFun := continuous_induced_rng.2 (continuous_fst.prodMk continuous_snd)

private noncomputable local instance {I : Type} (w : I → Z3) : CompactSpace (PadicSplit w) :=
  (splitHomeo w).symm.compactSpace

private local instance {I : Type} (w : I → Z3) : T2Space (PadicSplit w) :=
  (splitHomeo w).isEmbedding.t2Space

private local instance {I : Type} (w : I → Z3) : TotallyDisconnectedSpace (PadicSplit w) :=
  (splitHomeo w).isEmbedding.isTotallyDisconnected_range.mp
    (isTotallyDisconnected_of_totallyDisconnectedSpace _)

private lemma continuous_splitLeft {I : Type} (w : I → Z3) :
    Continuous (fun x : PadicSplit w => x.left) :=
  continuous_fst.comp (splitHomeo w).continuous

private lemma continuous_splitRight {I : Type} (w : I → Z3) :
    Continuous (fun x : PadicSplit w => x.right) :=
  continuous_snd.comp (splitHomeo w).continuous

private local instance {I : Type} (w : I → Z3) : IsTopologicalGroup (PadicSplit w) where
  continuous_mul := by
    apply (splitHomeo w).isInducing.continuous_iff.mpr
    apply Continuous.prodMk
    · change Continuous (fun x : PadicSplit w × PadicSplit w => fun i =>
        x.1.left.toAdd i + chi (w i * x.1.right.toAdd) * x.2.left.toAdd i)
      apply continuous_pi
      intro i
      exact ((continuous_apply i).comp ((continuous_splitLeft w).comp continuous_fst)).add
        ((continuous_chi.comp (continuous_const.mul ((continuous_splitRight w).comp
          continuous_fst))).mul ((continuous_apply i).comp
            ((continuous_splitLeft w).comp continuous_snd)))
    · exact ((continuous_splitRight w).comp continuous_fst).mul
        ((continuous_splitRight w).comp continuous_snd)
  continuous_inv := by
    apply (splitHomeo w).isInducing.continuous_iff.mpr
    apply Continuous.prodMk
    · change Continuous (fun x : PadicSplit w => fun i =>
        chi (w i * -x.right.toAdd) * -x.left.toAdd i)
      apply continuous_pi
      intro i
      have ht : Continuous (fun x : PadicSplit w => x.right.toAdd) := continuous_splitRight w
      exact (continuous_chi.comp (continuous_const.mul ht.neg)).mul
        (((continuous_apply i).comp (continuous_splitLeft w)).neg)
    · exact (continuous_splitRight w).inv

private noncomputable def weights : Bool → Z3
  | false => 1
  | true => -1

private abbrev G3 := PadicSplit weights
private abbrev Q3 := PadicSplit (fun _ : Unit => (1 : Z3))

private def firstCoordinate :
    Multiplicative (Bool → Z3) →* Multiplicative (Unit → Z3) where
  toFun x := Multiplicative.ofAdd fun _ => x.toAdd false
  map_one' := rfl
  map_mul' _ _ := rfl

private noncomputable def quotientMap : G3 →* Q3 :=
  SemidirectProduct.map firstCoordinate (MonoidHom.id _) (by
    intro t
    ext x
    rfl)

private noncomputable def sectionQ (y : Q3) : G3 :=
  ⟨Multiplicative.ofAdd (fun b => if b then 0 else y.left.toAdd ()), y.right⟩

private lemma quotientMap_section (y : Q3) : quotientMap (sectionQ y) = y := by
  apply SemidirectProduct.ext
  · apply Multiplicative.toAdd.injective
    funext i
    cases i
    rfl
  · rfl

private lemma continuous_quotientMap : Continuous quotientMap := by
  apply (splitHomeo (fun _ : Unit => (1 : Z3))).isInducing.continuous_iff.mpr
  refine Continuous.prodMk ?_ (continuous_splitRight weights)
  change Continuous (fun x : G3 => fun _ : Unit => x.left.toAdd false)
  exact continuous_pi fun _ => (continuous_apply false).comp (continuous_splitLeft weights)

private lemma continuous_sectionQ : Continuous sectionQ := by
  apply (splitHomeo weights).isInducing.continuous_iff.mpr
  refine Continuous.prodMk ?_ (continuous_splitRight (fun _ : Unit => (1 : Z3)))
  change Continuous (fun y : Q3 => fun b : Bool => if b then 0 else y.left.toAdd ())
  apply continuous_pi
  intro b
  cases b
  · exact (continuous_apply ()).comp (continuous_splitLeft (fun _ : Unit => (1 : Z3)))
  · exact continuous_const

private abbrev LG := ULift.{u} G3

private local instance : TotallyDisconnectedSpace LG.{u} :=
  IsEmbedding.uliftDown.isTotallyDisconnected_range.mp
    (isTotallyDisconnected_of_totallyDisconnectedSpace _)

private noncomputable def liftedMap : LG.{u} →* Q3 :=
  quotientMap.comp MulEquiv.ulift.toMonoidHom

private lemma continuous_liftedMap : Continuous liftedMap.{u} :=
  continuous_quotientMap.comp continuous_uliftDown

private noncomputable abbrev H3 := liftedMap.{u}.ker

private lemma isClosed_H3 : IsClosed (H3.{u} : Set LG.{u}) :=
  isClosed_singleton.preimage continuous_liftedMap

private noncomputable def quotientEquiv : LG.{u} ⧸ H3.{u} ≃ₜ* Q3 := by
  let s : Q3 → LG.{u} := ULift.up ∘ sectionQ
  have hs : Function.RightInverse s liftedMap := quotientMap_section
  let e := QuotientGroup.quotientKerEquivOfSurjective liftedMap hs.surjective
  refine ⟨e, ?_, ?_⟩
  · apply (QuotientGroup.isQuotientMap_mk H3).continuous_iff.mpr
    exact continuous_liftedMap
  · have h : (e.symm : Q3 → LG.{u} ⧸ H3.{u}) = QuotientGroup.mk ∘ s := by
      funext y
      apply e.injective
      rw [e.apply_symm_apply]
      exact (hs y).symm
    change Continuous (e.symm : Q3 → LG.{u} ⧸ H3.{u})
    rw [h]
    exact QuotientGroup.continuous_mk.comp (continuous_uliftUp.comp continuous_sectionQ)

private lemma kernel_right (x : H3.{u}) : x.1.down.right = 1 := by
  exact congrArg SemidirectProduct.right (show quotientMap x.1.down = 1 from x.2)

private lemma kernel_left_false (x : H3.{u}) : x.1.down.left.toAdd false = 0 := by
  exact congrArg (fun y : Q3 => y.left.toAdd ()) (show quotientMap x.1.down = 1 from x.2)

private noncomputable def fromKernel (t : Multiplicative Z3) : H3.{u} :=
  ⟨⟨⟨Multiplicative.ofAdd (fun b => if b then t.toAdd else 0), 1⟩⟩, rfl⟩

private noncomputable def kernelEquiv : H3.{u} ≃ₜ* Multiplicative Z3 where
  toFun x := Multiplicative.ofAdd (x.1.down.left.toAdd true)
  invFun := fromKernel
  left_inv x := by
    apply Subtype.ext
    apply ULift.down_injective
    apply SemidirectProduct.ext
    · apply Multiplicative.toAdd.injective
      funext b
      cases b
      · exact (kernel_left_false x).symm
      · rfl
    · exact (kernel_right x).symm
  right_inv _ := rfl
  map_mul' x y := by
    change x.1.down.left.toAdd true + chi (weights true * x.1.down.right.toAdd) *
      y.1.down.left.toAdd true = x.1.down.left.toAdd true + y.1.down.left.toAdd true
    rw [kernel_right]
    change x.1.down.left.toAdd true + chi (weights true * 0) * y.1.down.left.toAdd true = _
    rw [mul_zero, chi.map_zero_eq_one, one_mul]
  continuous_toFun := (continuous_apply true).comp
    ((continuous_splitLeft weights).comp (continuous_uliftDown.comp continuous_subtype_val))
  continuous_invFun := by
    apply Continuous.subtype_mk
    apply continuous_uliftUp.comp
    apply (splitHomeo weights).isInducing.continuous_iff.mpr
    refine Continuous.prodMk ?_ continuous_const
    change Continuous (fun t : Multiplicative Z3 => fun b : Bool => if b then t.toAdd else 0)
    apply continuous_pi
    intro b
    cases b
    · exact continuous_const
    · exact continuous_id

private lemma continuous_toZModPow (n : ℕ) :
    Continuous (PadicInt.toZModPow n : Z3 → ZMod (3 ^ n)) := by
  let f : Z3 →+ ZMod (3 ^ n) := (PadicInt.toZModPow n).toAddMonoidHom
  change Continuous f
  apply continuous_of_tendsto_nhds_zero f
  rw [nhds_discrete (ZMod (3 ^ n)), tendsto_pure]
  have hopen : IsOpen (Metric.closedBall (0 : Z3) ((3 : ℝ) ^ (-(n : ℤ)))) :=
    (IsUltrametricDist.isClopen_closedBall 0 (by positivity)).2
  have hzero : (0 : Z3) ∈ Metric.closedBall (0 : Z3) ((3 : ℝ) ^ (-(n : ℤ))) :=
    Metric.mem_closedBall_self (by positivity)
  filter_upwards [hopen.mem_nhds hzero] with x hx
  have hnorm : ‖x‖ ≤ (3 : ℝ) ^ (-(n : ℤ)) := by
    simpa [Metric.mem_closedBall, dist_zero_right] using hx
  change (PadicInt.toZModPow n : Z3 →+* ZMod (3 ^ n)) x = 0
  rw [← RingHom.mem_ker, PadicInt.ker_toZModPow]
  exact (PadicInt.norm_le_pow_iff_mem_span_pow x n).mp hnorm

private noncomputable abbrev quotientRight : (LG.{u} ⧸ H3.{u}) →* Multiplicative Z3 :=
  (SemidirectProduct.rightHom (φ := action (fun _ : Unit => (1 : Z3)))).comp
    quotientEquiv.toMulEquiv.toMonoidHom

private noncomputable def quotientChar : (LG.{u} ⧸ H3.{u}) →* Multiplicative (ZMod 3) :=
  (PadicInt.toZModPow 1 : Z3 →+* ZMod 3).toAddMonoidHom.toMultiplicative.comp quotientRight

private lemma continuous_quotientChar : Continuous quotientChar :=
  (continuous_toZModPow 1).comp ((continuous_splitRight _).comp quotientEquiv.continuous)

private lemma nontrivial_quotientChar : ∃ g, quotientChar g ≠ 1 := by
  refine ⟨quotientEquiv.symm (SemidirectProduct.inr (Multiplicative.ofAdd (1 : Z3))), ?_⟩
  intro h
  have h' := congrArg Multiplicative.toAdd h
  change (PadicInt.toZModPow 1 : Z3 →+* ZMod 3)
    ((quotientEquiv (quotientEquiv.symm
      (SemidirectProduct.inr (Multiplicative.ofAdd (1 : Z3))))).right.toAdd) = 0 at h'
  rw [quotientEquiv.apply_symm_apply] at h'
  change (PadicInt.toZModPow 1 : Z3 →+* ZMod 3) 1 = 0 at h'
  exact (one_ne_zero : (1 : ZMod 3) ≠ 0) ((map_one _).symm.trans h')

variable {M : Type u} [AddCommGroup M] [TopologicalSpace M] [DiscreteTopology M]

private abbrev trivialRep (K : Type u) [Group K] [TopologicalSpace K]
    [IsTopologicalGroup K] (M : Type u) [AddCommGroup M] [TopologicalSpace M] [DiscreteTopology M] : TopRep ℤ K :=
  TopRep.of (ContRepresentation.trivial ℤ K M)

private lemma d_trivial0 {K : Type u} [Group K] [TopologicalSpace K] [IsTopologicalGroup K]
    : (homogeneousCochains (trivialRep K M)).d 0 1 = 0 := by
  apply ConcreteCategory.hom_ext
  intro s
  change ((homogeneousCochains (trivialRep K M)).d 0 1).hom s = 0
  apply Subtype.ext
  ext x y
  have hs : s.1 x = s.1 y := by
    have h := DFunLike.congr_fun ((mem_invariants _).mp s.2 (x * y⁻¹)) x
    change s.1 ((x * y⁻¹)⁻¹ * x) = s.1 x at h
    simpa [mul_inv_rev, mul_assoc] using h.symm
  rw [homogeneousCochains.d_apply]
  change s.1 y - s.1 x = 0
  rw [hs, sub_self]

private noncomputable def oneCochain {K : Type u} [Group K] [TopologicalSpace K]
    [IsTopologicalGroup K] (f : K →* Multiplicative M) (hf : Continuous f) :
    (homogeneousCochains (trivialRep K M)).X 1 := by
  let F : C(K, M) := ⟨fun x => (f x).toAdd, hf⟩
  let s : C(K, C(K, M)) := {
    toFun := fun x => F - ContinuousMap.const K (F x)
    continuous_toFun := continuous_const.sub (ContinuousMap.continuous_const'.comp F.continuous) }
  refine ⟨s, (mem_invariants _).mpr ?_⟩
  intro g
  ext x y
  change (f (g⁻¹ * y)).toAdd - (f (g⁻¹ * x)).toAdd = (f y).toAdd - (f x).toAdd
  simp only [map_mul]
  change (f g⁻¹).toAdd + (f y).toAdd - ((f g⁻¹).toAdd + (f x).toAdd) =
    (f y).toAdd - (f x).toAdd
  abel

private lemma oneCochain_closed {K : Type u} [Group K] [TopologicalSpace K]
    [IsTopologicalGroup K] (f : K →* Multiplicative M) (hf : Continuous f) :
    (homogeneousCochains (trivialRep K M)).d 1 2 (oneCochain f hf) = 0 := by
  change ((homogeneousCochains (trivialRep K M)).d 1 (1 + 1)).hom (oneCochain f hf) = 0
  apply Subtype.ext
  ext x y z
  change ((f z).toAdd - (f y).toAdd) -
    (((f z).toAdd - (f x).toAdd) - ((f y).toAdd - (f x).toAdd)) = 0
  abel

private theorem one_le_cd_of_char {K : Type u} [Group K] [TopologicalSpace K]
    [IsTopologicalGroup K] {p : ℕ} (hp : 0 < p) (hm : ∀ a : M, p • a = 0)
    (f : K →* Multiplicative M)
    (hf : Continuous f) (hne : ∃ g, f g ≠ 1) : 1 ≤ cdP p K := by
  let A := trivialRep K M
  let C := homogeneousCochains A
  let e : C.cycles 1 ≅ TopModuleCat.of ℤ (C.d 1 2).hom.ker :=
    Limits.KernelFork.mapIsoOfIsLimit (C.cyclesIsKernel 1 2 (by simp))
      (TopModuleCat.isLimitKer _) (Iso.refl _)
  let j : C.cycles 1 ≅ continuousCohomology 1 A :=
    C.isoHomologyπ 0 1 (by simp) d_trivial0
  let z : TopModuleCat.of ℤ (C.d 1 2).hom.ker :=
    ⟨oneCochain f hf, oneCochain_closed f hf⟩
  have hz : z ≠ 0 := by
    obtain ⟨g, hg⟩ := hne
    intro he
    have he' := congrArg (fun q : TopModuleCat.of ℤ (C.d 1 2).hom.ker => q.1.1 1 g) he
    change (f g).toAdd - (f 1).toAdd = 0 at he'
    rw [map_one, show (1 : Multiplicative M).toAdd = 0 from rfl, sub_zero] at he'
    exact hg (Multiplicative.toAdd.injective he')
  have kill : p • z = 0 := by
    apply Subtype.ext
    apply Subtype.ext
    ext x y
    change p • ((f y).toAdd - (f x).toAdd) = 0
    exact hm _
  have hj : HasPClass p 1 A := by
    let k := e.inv ≫ j.hom
    refine ⟨k z, ?_, ?_⟩
    · intro hk
      apply hz
      exact (ConcreteCategory.bijective_of_isIso k).1 (hk.trans (map_zero k.hom).symm)
    · change p • k.hom z = 0
      rw [← map_nsmul k.hom, kill, map_zero]
  unfold cdP
  exact le_iSup_of_le 1 (le_iSup_of_le ⟨A, inferInstance, continuous_snd,
    fun a => isOfFinAddOrder_iff_nsmul_eq_zero.mpr ⟨p, hp, hm (a : M)⟩, hj⟩ le_rfl)

private lemma chi_power_sub_one (r : ℕ) :
    ∃ a : Z3, IsUnit a ∧ chi ((3 : Z3) ^ r) - 1 = (3 : Z3) ^ (r + 1) * a := by
  let red : Z3 →+* ZMod 3 := PadicInt.toZMod
  suffices ∃ a : Z3, red a = 1 ∧
      chi ((3 : Z3) ^ r) - 1 = (3 : Z3) ^ (r + 1) * a by
    obtain ⟨a, ha, he⟩ := this
    refine ⟨a, ?_, he⟩
    by_contra h
    have hm : a ∈ IsLocalRing.maximalIdeal Z3 := h
    rw [← PadicInt.ker_toZMod, RingHom.mem_ker] at hm
    exact (one_ne_zero : (1 : ZMod 3) ≠ 0) (ha.symm.trans hm)
  induction r with
  | zero =>
    refine ⟨1, map_one _, ?_⟩
    rw [pow_zero, chi_one]
    norm_num
  | succ r ih =>
    obtain ⟨a, ha, he⟩ := ih
    let b : Z3 :=
      a * (1 + (3 : Z3) ^ (r + 1) * a + (3 : Z3) ^ (r + r + 1) * a ^ 2)
    have hred : red (3 : Z3) = 0 := by
      change red ((3 : ℕ) : Z3) = 0
      rw [map_natCast, ZMod.natCast_self]
    have hb : red b = 1 := by
      dsimp only [b]
      simp [map_add, map_mul, map_pow, hred, ha]
    refine ⟨b, hb, ?_⟩
    have hchi : chi ((3 : Z3) ^ r) = 1 + (3 : Z3) ^ (r + 1) * a := by
      rw [← he]
      abel
    have harg : (3 : Z3) ^ (r + 1) = 3 • ((3 : Z3) ^ r) := by
      rw [pow_succ, nsmul_eq_mul, mul_comm]
      rfl
    rw [harg, chi.map_nsmul_eq_pow, hchi]
    dsimp only [b]
    simp only [pow_succ, pow_add]
    ring

private lemma chi_neg_power_sub_one (r : ℕ) :
    ∃ a : Z3, IsUnit a ∧ chi (-((3 : Z3) ^ r)) - 1 = (3 : Z3) ^ (r + 1) * a := by
  obtain ⟨a, ha, he⟩ := chi_power_sub_one r
  let t := (3 : Z3) ^ r
  have hu : IsUnit (chi (-t)) :=
    IsUnit.of_mul_eq_one (chi t) (by rw [mul_comm, chi_mul_neg])
  refine ⟨-chi (-t) * a, hu.neg.mul ha, ?_⟩
  calc
    _ = -chi (-t) * (chi t - 1) := by
      rw [mul_sub, neg_mul, mul_comm (chi (-t)), chi_mul_neg]
      ring
    _ = _ := by rw [he]; ring

private lemma equal_of_same_residue {X M : Type*} [TopologicalSpace X] [CompactSpace X]
    [TopologicalSpace M] [DiscreteTopology M] {f : Z3 × X → M} (hf : Continuous f) :
    ∃ r : ℕ, ∀ (a b : Z3) (x : X),
      (PadicInt.toZModPow r : Z3 →+* ZMod (3 ^ r)) a = PadicInt.toZModPow r b →
      f (a, x) = f (b, x) := by
  let S : Set (Z3 × (Z3 × X)) :=
    {y | f (y.1 + y.2.1, y.2.2) = f y.2}
  have hS : IsOpen S := by
    let eqPair : Z3 × (Z3 × X) → M × M :=
      fun y => (f (y.1 + y.2.1, y.2.2), f y.2)
    have heqPair : Continuous eqPair :=
      (hf.comp ((continuous_fst.add (continuous_fst.comp continuous_snd)).prodMk
        (continuous_snd.comp continuous_snd))).prodMk (hf.comp continuous_snd)
    exact (isOpen_discrete (s := {z : M × M | z.1 = z.2})).preimage heqPair
  have hprod : ({0} : Set Z3) ×ˢ (Set.univ : Set (Z3 × X)) ⊆ S := by
    rintro ⟨z, a, x⟩ ⟨hz, _⟩
    have hz' : z = 0 := hz
    change f (z + a, x) = f (a, x)
    rw [hz', zero_add]
  obtain ⟨U, V, hU, _, h0, hV, hUV⟩ :=
    generalized_tube_lemma isCompact_singleton isCompact_univ hS hprod
  have hmem : (0 : Z3) ∈ U := h0 (Set.mem_singleton 0)
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hU 0 hmem
  obtain ⟨r, hr⟩ := PadicInt.exists_pow_neg_lt 3 hε
  refine ⟨r, ?_⟩
  intro a b x hab
  have hker : a - b ∈ RingHom.ker (PadicInt.toZModPow r : Z3 →+* ZMod (3 ^ r)) := by
    rw [RingHom.mem_ker, map_sub, hab, sub_self]
  rw [PadicInt.ker_toZModPow] at hker
  have hnorm := (PadicInt.norm_le_pow_iff_mem_span_pow (a - b) r).mpr hker
  have hsmall : a - b ∈ U := hball (by simpa [Metric.mem_ball, dist_zero_right] using hnorm.trans_lt hr)
  have heq : ((a - b), (b, x)) ∈ S := hUV ⟨hsmall, hV (Set.mem_univ _)⟩
  change f (a - b + b, x) = f (b, x) at heq
  rwa [sub_add_cancel] at heq

private lemma sum_range_period_mul {M : Type*} [AddCommMonoid M] {f : ℕ → M} {m : ℕ}
    (hp : Function.Periodic f m) (q : ℕ) :
    (∑ i ∈ Finset.range (m * q), f i) = q • (∑ i ∈ Finset.range m, f i) := by
  induction q with
  | zero => simp
  | succ q ih =>
    rw [Nat.mul_succ, Finset.sum_range_add, ih, succ_nsmul]
    congr 1
    apply Finset.sum_congr rfl
    intro i _
    have hh := hp.nat_mul q i
    change f (i + q * m) = f i at hh
    simpa only [Nat.mul_comm, Nat.add_comm] using hh

private lemma difference_surjective_of_bounded {X M : Type*}
    [TopologicalSpace X] [CompactSpace X] [AddCommGroup M] [TopologicalSpace M] [DiscreteTopology M]
    {f : Z3 × X → M} (hf : Continuous f) {k : ℕ} (hkill : ∀ y, 3 ^ k • f y = 0) :
    ∃ g : Z3 × X → M, Continuous g ∧ (∀ y, 3 ^ k • g y = 0) ∧
      ∀ a x, g (a + 1, x) - g (a, x) = f (a, x) := by
  obtain ⟨r, hres⟩ := equal_of_same_residue hf
  let m : ℕ := 3 ^ r
  let L : ℕ := 3 ^ (r + k)
  have hmL : L = m * 3 ^ k := pow_add _ _ _
  letI : NeZero L := ⟨by dsimp [L]; positivity⟩
  let red : Z3 →+* ZMod L := PadicInt.toZModPow (r + k)
  let g : Z3 × X → M := fun y => ∑ i ∈ Finset.range (red y.1).val, f ((i : Z3), y.2)
  refine ⟨g, ?_, ?_, ?_⟩
  · have hval : Continuous (fun a : Z3 => (red a).val) :=
      continuous_of_discreteTopology.comp (continuous_toZModPow _)
    have hsum : Continuous (fun z : ℕ × X => ∑ i ∈ Finset.range z.1, f ((i : Z3), z.2)) := by
      rw [continuous_prod_of_discrete_left]
      intro n
      change Continuous (fun x : X => ∑ i ∈ Finset.range n, f ((i : Z3), x))
      exact continuous_finset_sum _ fun i _ => hf.comp (continuous_const.prodMk continuous_id)
    exact hsum.comp ((hval.comp continuous_fst).prodMk continuous_snd)
  · intro y
    change 3 ^ k • (∑ i ∈ Finset.range (red y.1).val, f ((i : Z3), y.2)) = 0
    rw [Finset.smul_sum]
    exact Finset.sum_eq_zero fun i _ => hkill _
  · intro a x
    let t := (red a).val
    have ht : t < L := ZMod.val_lt _
    have horr : f ((t : Z3), x) = f (a, x) := by
      apply hres _ _ _
      have hd := Nat.le_add_right r k
      have hc := congrArg (ZMod.castHom (pow_dvd_pow (3 : ℕ) hd) (ZMod m))
        (ZMod.natCast_zmod_val (red a))
      rw [map_natCast] at hc
      change (t : ZMod m) = ZMod.cast (red a) at hc
      have he := PadicInt.cast_toZModPow r (r + k) hd a
      simpa only [map_natCast] using hc.trans he
    have hperiod : Function.Periodic (fun i : ℕ => f ((i : Z3), x)) m := by
      intro i
      apply hres _ _ _
      simp only [map_natCast]
      change ((i + m : ℕ) : ZMod m) = (i : ZMod m)
      simp
    have hsum : (∑ i ∈ Finset.range L, f ((i : Z3), x)) = 0 := by
      rw [hmL, sum_range_period_mul hperiod]
      rw [Finset.smul_sum]
      exact Finset.sum_eq_zero fun i _ => hkill _
    have hstep : (red (a + 1)).val = (t + 1) % L := by
      rw [map_add, map_one, ← ZMod.natCast_zmod_val (red a), ← Nat.cast_succ, ZMod.val_natCast]
    change (∑ i ∈ Finset.range (red (a + 1)).val, f ((i : Z3), x)) -
      (∑ i ∈ Finset.range t, f ((i : Z3), x)) = f (a, x)
    rw [hstep, ← horr]
    by_cases h : t + 1 < L
    · rw [Nat.mod_eq_of_lt h, Finset.sum_range_succ]
      abel
    · have he : t + 1 = L := by omega
      rw [he, Nat.mod_self, Finset.range_zero, Finset.sum_empty]
      have hz := hsum
      rw [← he, Finset.sum_range_succ, add_eq_zero_iff_neg_eq] at hz
      simpa using hz

section Resolution

variable {K : Type u} [Group K] [TopologicalSpace K] [IsTopologicalGroup K] [CompactSpace K]
  (A : TopRep ℤ K)

private lemma compact_continuousMap_discrete {X V : Type*} [TopologicalSpace X] [CompactSpace X]
    [TopologicalSpace V] [DiscreteTopology V] [AddCommGroup V] :
    DiscreteTopology C(X, V) := by
  apply discreteTopology_of_isOpen_singleton_zero
  have he : ({0} : Set C(X, V)) = {f | Set.MapsTo (f : C(X, V)) Set.univ {0}} := by
    ext f
    refine ⟨?_, ?_⟩
    · intro hf
      have h : f = 0 := hf
      subst f
      intro x _
      rfl
    · intro hf
      change f = 0
      ext x
      exact hf (Set.mem_univ x)
  rw [he]
  exact ContinuousMap.isOpen_setOfPred_mapsTo isCompact_univ (isOpen_discrete _)

private lemma resolution_discrete (hA : DiscreteTopology A) (n : ℕ) :
    DiscreteTopology (resolutionX A n) := by
  induction n with
  | zero => exact hA
  | succ n ih =>
    letI := ih
    exact compact_continuousMap_discrete

private lemma resolution_continuous_action [LocallyCompactSpace K]
    (hA : Continuous (fun ga : K × A => A.ρ ga.1 ga.2)) (n : ℕ) :
    Continuous (fun ga : K × resolutionX A n => (resolutionX A n).ρ ga.1 ga.2) := by
  induction n with
  | zero => exact hA
  | succ n ih =>
    apply ContinuousMap.continuous_of_continuous_uncurry
    change Continuous (fun y : (K × C(K, resolutionX A n)) × K =>
      (resolutionX A n).ρ y.1.1 (y.1.2 (y.1.1⁻¹ * y.2)))
    exact ih.comp ((continuous_fst.comp continuous_fst).prodMk
      (continuous_eval.comp ((continuous_snd.comp continuous_fst).prodMk
        (((continuous_fst.comp continuous_fst).inv).mul continuous_snd))))

private lemma resolution_contract (n : ℕ) (f : resolutionX A (n + 1)) :
    (d A n).hom (f 1) + ((d A (n + 1)).hom f) 1 = f := by
  change (d A n).hom (f 1) + (f - (d A n).hom (f 1)) = f
  abel

private lemma resolution_rho_mul (n : ℕ) (g h : K) (f : resolutionX A n) :
    (resolutionX A n).ρ g ((resolutionX A n).ρ h f) = (resolutionX A n).ρ (g * h) f := by
  rw [map_mul]
  rfl

private lemma resolution_rho_one (n : ℕ) (f : resolutionX A n) :
    (resolutionX A n).ρ 1 f = f := by
  rw [map_one]
  rfl

private lemma resolution_d_rho (n : ℕ) (g : K) (f : resolutionX A n) :
    (d A n).hom ((resolutionX A n).ρ g f) =
      (resolutionX A (n + 1)).ρ g ((d A n).hom f) := by
  letI : Module ℤ (resolutionX A n) := (resolutionX A n).hV2
  letI : Module ℤ (resolutionX A (n + 1)) := (resolutionX A (n + 1)).hV2
  exact (d A n).hom.isIntertwining g f

private lemma resolution_torsion (hA : DiscreteTopology A) (hT : IsAddTorsion A) (n : ℕ) :
    IsAddTorsion (resolutionX A n) := by
  induction n with
  | zero => exact hT
  | succ n ih =>
    letI := resolution_discrete A hA n
    intro f
    have hfinite : (Set.range (f : C(K, resolutionX A n))).Finite :=
      isCompact_iff_finite.mp (isCompact_range (f : C(K, resolutionX A n)).continuous)
    have hbound (s : Set (resolutionX A n)) (hs : s.Finite) :
        ∃ m : ℕ, 0 < m ∧ ∀ v ∈ s, m • v = 0 := by
      induction s, hs using Set.Finite.induction_on with
      | empty => exact ⟨1, by decide, by simp⟩
      | @insert a s _ _ ih' =>
        obtain ⟨b, hb, hba⟩ := isOfFinAddOrder_iff_nsmul_eq_zero.mp (ih a)
        obtain ⟨m, hm, hkill⟩ := ih'
        refine ⟨m * b, Nat.mul_pos hm hb, ?_⟩
        intro v hv
        rcases Set.mem_insert_iff.mp hv with hv | hv
        · subst v
          rw [Nat.mul_comm, mul_nsmul, hba, nsmul_zero]
        · rw [mul_nsmul, hkill v hv, nsmul_zero]
    obtain ⟨m, hm, hkill⟩ := hbound _ hfinite
    refine isOfFinAddOrder_iff_nsmul_eq_zero.mpr ⟨m, hm, ?_⟩
    ext x
    exact hkill _ ⟨x, rfl⟩

end Resolution

private abbrev B3 := Multiplicative Z3
private lemma split_lift_difference {K : Type u} [Group K] [TopologicalSpace K]
    [IsTopologicalGroup K] [CompactSpace K] [LocallyCompactSpace K]
    (A : TopRep ℤ K) (π : K →ₜ* B3) (s : B3 →ₜ* K) (hs : ∀ a, π (s a) = a)
    (hA : DiscreteTopology A)
    (hc : Continuous (fun ga : K × A => A.ρ ga.1 ga.2)) (n k : ℕ)
    (f : resolutionX A (n + 1)) (hf : 3 ^ k • f = 0)
    (hfix : ∀ h, π h = 1 → (resolutionX A (n + 1)).ρ h f = f) :
    ∃ g : resolutionX A (n + 1), 3 ^ k • g = 0 ∧
      (∀ h, π h = 1 → (resolutionX A (n + 1)).ρ h g = g) ∧
      (resolutionX A (n + 1)).ρ (s (Multiplicative.ofAdd (-1 : Z3))) g - g = f := by
  letI := resolution_discrete A hA n
  let F : C(K, (resolutionX A n).V) := f
  let f' : Z3 × Unit → (resolutionX A n).V :=
    fun y => (resolutionX A n).ρ (s (Multiplicative.ofAdd y.1))⁻¹ (f (s (Multiplicative.ofAdd y.1)))
  have hpos : Continuous (fun y : Z3 × Unit => s (Multiplicative.ofAdd y.1)) :=
    s.continuous.comp (continuous_fst : Continuous (fun x : Z3 × Unit => x.1))
  have hf' : Continuous f' :=
    (resolution_continuous_action A hc n).comp (hpos.inv.prodMk (F.continuous.comp hpos))
  have hk (y : Z3 × Unit) : 3 ^ k • f' y = 0 := by
    have h := congrArg (fun z : C(K, (resolutionX A n).V) => z (s (Multiplicative.ofAdd y.1))) hf
    change 3 ^ k • f (s (Multiplicative.ofAdd y.1)) = (0 : (resolutionX A n).V) at h
    change 3 ^ k • (resolutionX A n).ρ (s (Multiplicative.ofAdd y.1))⁻¹ (f (s (Multiplicative.ofAdd y.1))) = (0 : (resolutionX A n).V)
    exact ((map_nsmul ((resolutionX A n).ρ (s (Multiplicative.ofAdd y.1))⁻¹) _ _).symm).trans
      (by rw [h, map_zero])
  obtain ⟨g, hg, hgk, hd⟩ := difference_surjective_of_bounded hf' hk
  let g' : C(K, (resolutionX A n).V) := ⟨fun a => (resolutionX A n).ρ a (g ((π a).toAdd, ())),
    (resolution_continuous_action A hc n).comp (continuous_id.prodMk
      (hg.comp ((π.continuous : Continuous (fun a : K => (π a).toAdd)).prodMk
        continuous_const)))⟩
  have hval (a : K) : (resolutionX A n).ρ a (f' ((π a).toAdd, ())) = f a := by
    let b := s (π a)
    let h := a * b⁻¹
    have he : π h = 1 := by dsimp only [h, b]; rw [map_mul, map_inv, hs, mul_inv_cancel]
    have heval := congrArg (fun v : C(K, (resolutionX A n).V) => v a) (hfix h he)
    have hb : h⁻¹ * a = b := by dsimp only [h]; group
    change (resolutionX A n).ρ h (f (h⁻¹ * a)) = f a at heval
    rw [hb] at heval
    change (resolutionX A n).ρ a ((resolutionX A n).ρ b⁻¹ (f b)) = f a
    rw [resolution_rho_mul A n]
    exact heval
  refine ⟨g', ?_, ?_, ?_⟩
  · apply ContinuousMap.ext
    intro a
    change 3 ^ k • (resolutionX A n).ρ a (g ((π a).toAdd, ())) = 0
    rw [← map_nsmul ((resolutionX A n).ρ a), hgk, map_zero]
  · intro h hh
    apply ContinuousMap.ext
    intro a
    change (resolutionX A n).ρ h ((resolutionX A n).ρ (h⁻¹ * a) (g ((π (h⁻¹ * a)).toAdd, ()))) =
      (resolutionX A n).ρ a (g ((π a).toAdd, ()))
    have hp : π (h⁻¹ * a) = π a := by rw [map_mul π, map_inv π, hh, inv_one, one_mul]
    rw [hp, resolution_rho_mul A n, ← mul_assoc, mul_inv_cancel, one_mul]
  · apply ContinuousMap.ext
    intro a
    let t := s (Multiplicative.ofAdd (-1 : Z3))
    change (resolutionX A n).ρ t ((resolutionX A n).ρ (t⁻¹ * a) (g ((π (t⁻¹ * a)).toAdd, ()))) -
      (resolutionX A n).ρ a (g ((π a).toAdd, ())) = f a
    have hshift : (π (t⁻¹ * a)).toAdd = (π a).toAdd + 1 := by
      rw [map_mul, map_inv, show π t = Multiplicative.ofAdd (-1 : Z3) from hs _]
      exact add_comm _ _
    rw [hshift, resolution_rho_mul A n, ← mul_assoc, mul_inv_cancel, one_mul]
    change (resolutionX A n).ρ a (g ((π a).toAdd + 1, ())) - (resolutionX A n).ρ a (g ((π a).toAdd, ())) = f a
    rw [← map_sub ((resolutionX A n).ρ a), hd]
    exact hval a

private lemma split_invariant {K : Type u} [Group K] [TopologicalSpace K]
    [IsTopologicalGroup K] [CompactSpace K] [LocallyCompactSpace K]
    (A : TopRep ℤ K) (π : K →ₜ* B3) (s : B3 →ₜ* K) (hs : ∀ a, π (s a) = a)
    (hA : DiscreteTopology A)
    (hc : Continuous (fun ga : K × A => A.ρ ga.1 ga.2)) (n : ℕ)
    (f : resolutionX A n)
    (hker : ∀ h, π h = 1 → (resolutionX A n).ρ h f = f)
    (h : (resolutionX A n).ρ (s (Multiplicative.ofAdd (-1 : Z3))) f = f) :
    ∀ g : K, (resolutionX A n).ρ g f = f := by
  let R := resolutionX A n
  letI : DiscreteTopology (resolutionX A n).V := resolution_discrete A hA n
  have hplus : R.ρ (s (Multiplicative.ofAdd (1 : Z3))) f = f := by
    calc
      _ = R.ρ (s (Multiplicative.ofAdd (1 : Z3)))
          (R.ρ (s (Multiplicative.ofAdd (-1 : Z3))) f) := congrArg _ h.symm
      _ = f := by
        rw [resolution_rho_mul A n, ← map_mul, show Multiplicative.ofAdd (1 : Z3) *
          Multiplicative.ofAdd (-1 : Z3) = 1 by
            exact Multiplicative.toAdd.injective (add_neg_cancel _),
          map_one, resolution_rho_one]
  have hnat (a : ℕ) : R.ρ (s (Multiplicative.ofAdd (a : Z3))) f = f := by
    induction a with
    | zero =>
      rw [Nat.cast_zero, show Multiplicative.ofAdd (0 : Z3) = 1 from rfl,
        map_one, resolution_rho_one]
    | succ a ih =>
      rw [Nat.cast_succ, show Multiplicative.ofAdd ((a : Z3) + 1) =
        Multiplicative.ofAdd (a : Z3) * Multiplicative.ofAdd (1 : Z3) from rfl,
        map_mul s, ← resolution_rho_mul A n, hplus, ih]
  have he : Continuous (fun a : Z3 => s (Multiplicative.ofAdd a)) := s.continuous
  have hcont : Continuous (fun a : Z3 =>
      ((resolutionX A n).ρ (s (Multiplicative.ofAdd a)) f : (resolutionX A n).V)) :=
    (resolution_continuous_action A hc n).comp
      (he.prodMk (continuous_const (y := (f : (resolutionX A n).V))))
  have hall := PadicInt.denseRange_natCast.equalizer hcont continuous_const (funext hnat)
  intro g
  let a := s (π g)
  let b := g * a⁻¹
  have hba : b * a = g := by dsimp only [b]; group
  have hb : π b = 1 := by dsimp only [b, a]; rw [map_mul, map_inv, hs, mul_inv_cancel]
  have ha : (resolutionX A n).ρ a f = f := congrFun hall (π g).toAdd
  rw [← hba, ← resolution_rho_mul A n, ha, hker b hb]

section ProcyclicVanishing

variable {K : Type u} [Group K] [TopologicalSpace K] [IsTopologicalGroup K]
    [CompactSpace K] [LocallyCompactSpace K] (A : TopRep ℤ K) (e : B3 ≃ₜ* K)

private lemma procyclic_lift_difference (hA : DiscreteTopology A)
    (hc : Continuous (fun ga : K × A => A.ρ ga.1 ga.2)) (n k : ℕ)
    (f : resolutionX A (n + 1)) (hf : 3 ^ k • f = 0) :
    ∃ g : resolutionX A (n + 1),
      (resolutionX A (n + 1)).ρ (e (Multiplicative.ofAdd (-1 : Z3))) g - g = f := by
  let s : B3 →ₜ* K := ⟨e.toMulEquiv.toMonoidHom, e.continuous⟩
  let π : K →ₜ* B3 := ⟨e.symm.toMulEquiv.toMonoidHom, e.symm.continuous⟩
  have hs (a : B3) : π (s a) = a := e.symm_apply_apply a
  have hker (h : K) (hh : π h = 1) : (resolutionX A (n + 1)).ρ h f = f := by
    have he : e.symm h = e.symm 1 := hh.trans (map_one e.symm).symm
    rw [e.symm.injective he, resolution_rho_one]
  obtain ⟨g, _, _, hg⟩ := split_lift_difference A π s hs hA hc n k f hf hker
  exact ⟨g, hg⟩

private lemma procyclic_invariant (hA : DiscreteTopology A)
    (hc : Continuous (fun ga : K × A => A.ρ ga.1 ga.2)) (n : ℕ)
    (f : resolutionX A n)
    (h : (resolutionX A n).ρ (e (Multiplicative.ofAdd (-1 : Z3))) f = f) :
    ∀ g : K, (resolutionX A n).ρ g f = f := by
  let s : B3 →ₜ* K := ⟨e.toMulEquiv.toMonoidHom, e.continuous⟩
  let π : K →ₜ* B3 := ⟨e.symm.toMulEquiv.toMonoidHom, e.symm.continuous⟩
  have hs (a : B3) : π (s a) = a := e.symm_apply_apply a
  have hker (x : K) (hx : π x = 1) : (resolutionX A n).ρ x f = f := by
    have he : e.symm x = e.symm 1 := hx.trans (map_one e.symm).symm
    rw [e.symm.injective he, resolution_rho_one]
  exact split_invariant A π s hs hA hc n f hker h

private lemma resolution_dd (n : ℕ) (f : resolutionX A n) :
    (d A (n + 1)).hom ((d A n).hom f) = 0 :=
  congrArg (fun m : resolutionX A n ⟶ resolutionX A ((n + 1) + 1) => m.hom f)
    (d_comp_d A n)

include e in
private lemma procyclic_primary_coboundary (hA : DiscreteTopology A)
    (hc : Continuous (fun ga : K × A => A.ρ ga.1 ga.2)) (n k : ℕ)
    (f : resolutionX A (n + 3)) (hkill : 3 ^ k • f = 0)
    (hclosed : (d A (n + 3)).hom f = 0)
    (hfixed : ∀ g, (resolutionX A (n + 3)).ρ g f = f) :
    ∃ b : resolutionX A (n + 2), (∀ g, (resolutionX A (n + 2)).ρ g b = b) ∧
      (d A (n + 2)).hom b = f := by
  let t := e (Multiplicative.ofAdd (-1 : Z3))
  let b : resolutionX A (n + 2) := f 1
  have hb : (d A (n + 2)).hom b = f := by
    simpa only [hclosed, ContinuousMap.zero_apply, add_zero] using resolution_contract A (n + 2) f
  let c : resolutionX A (n + 2) := (resolutionX A (n + 2)).ρ t b - b
  have hcc : (d A (n + 2)).hom c = 0 := by
    dsimp only [c]
    rw [map_sub, resolution_d_rho, hb, hfixed, sub_self]
  have hkb : 3 ^ k • b = 0 :=
    congrArg (fun z : C(K, resolutionX A (n + 2)) => z 1) hkill
  have hkc : 3 ^ k • c = 0 := by
    dsimp only [c]
    rw [nsmul_sub, ← map_nsmul, hkb, map_zero, sub_self]
  let a : resolutionX A (n + 1) := c 1
  have ha : (d A (n + 1)).hom a = c := by
    simpa only [hcc, ContinuousMap.zero_apply, add_zero] using resolution_contract A (n + 1) c
  have hka : 3 ^ k • a = 0 :=
    congrArg (fun z : C(K, resolutionX A (n + 1)) => z 1) hkc
  obtain ⟨z, hz⟩ := procyclic_lift_difference A e hA hc n k a hka
  let b' : resolutionX A (n + 2) := b - (d A (n + 1)).hom z
  refine ⟨b', procyclic_invariant A e hA hc _ _ (sub_eq_zero.mp ?_), ?_⟩
  · dsimp only [b']
    rw [map_sub]
    change (resolutionX A (n + 2)).ρ t b -
      (resolutionX A (n + 2)).ρ t ((d A (n + 1)).hom z) -
      (b - (d A (n + 1)).hom z) = 0
    rw [← resolution_d_rho]
    calc
      _ = c - (d A (n + 1)).hom ((resolutionX A (n + 1)).ρ t z - z) := by
        rw [map_sub]
        dsimp only [c]
        abel
      _ = 0 := by rw [hz, ha, sub_self]
  · dsimp only [b']
    rw [map_sub, hb, resolution_dd, sub_zero]

end ProcyclicVanishing

private lemma split_connecting_cocycle {K : Type u} [Group K] [TopologicalSpace K]
    [IsTopologicalGroup K] [CompactSpace K] [LocallyCompactSpace K]
    (A : TopRep ℤ K) (π : K →ₜ* B3) (s : B3 →ₜ* K) (hs : ∀ a, π (s a) = a)
    (hA : DiscreteTopology A)
    (hc : Continuous (fun ga : K × A => A.ρ ga.1 ga.2)) (n k : ℕ)
    (c : resolutionX A (n + 1)) (hk : 3 ^ k • c = 0) (hclosed : (d A (n + 1)).hom c = 0)
    (hfix : ∀ h, π h = 1 → (resolutionX A (n + 1)).ρ h c = c) :
    ∃ b : resolutionX A (n + 1),
      3 ^ k • b = 0 ∧
      (∀ h, π h = 1 → (resolutionX A (n + 1)).ρ h b = b) ∧
      (resolutionX A (n + 1)).ρ (s (Multiplicative.ofAdd (-1 : Z3))) b - b = c ∧
      (∀ h, (resolutionX A (n + 2)).ρ h ((d A (n + 1)).hom b) = (d A (n + 1)).hom b) ∧
      (d A (n + 2)).hom ((d A (n + 1)).hom b) = 0 := by
  obtain ⟨b, hbk, hb, hdiff⟩ := split_lift_difference A π s hs hA hc n k c hk hfix
  refine ⟨b, hbk, hb, hdiff, split_invariant A π s hs hA hc (n + 2) _ ?_ ?_,
    resolution_dd A (n + 1) b⟩
  · intro h hh
    rw [← resolution_d_rho, hb h hh]
  · apply sub_eq_zero.mp
    have h := congrArg (fun x : (resolutionX A (n + 1)).V => (d A (n + 1)).hom x) hdiff
    change (d A (n + 1)).hom
      ((resolutionX A (n + 1)).ρ (s (Multiplicative.ofAdd (-1 : Z3))) b - b) =
      (d A (n + 1)).hom c at h
    rwa [map_sub, resolution_d_rho, hclosed] at h

section Ambient

variable {K : Type u} [Group K] [TopologicalSpace K] [IsTopologicalGroup K]
  [CompactSpace K] [LocallyCompactSpace K] (A : TopRep ℤ K)

private def Fixed (H : Subgroup K) {n : ℕ} (f : resolutionX A n) : Prop :=
  ∀ h ∈ H, (resolutionX A n).ρ h f = f

private lemma fixed_d {H : Subgroup K} {n : ℕ} {f : resolutionX A n}
    (hf : Fixed A H f) : Fixed A H ((d A n).hom f) := by
  intro g hg
  rw [← resolution_d_rho, hf g hg]

private lemma fixed_sub {H : Subgroup K} {n : ℕ} {f g : resolutionX A n}
    (hf : Fixed A H f) (hg : Fixed A H g) : Fixed A H (f - g) := by
  intro h hh
  rw [map_sub, hf h hh, hg h hh]

private lemma fixed_nsmul {H : Subgroup K} {n : ℕ} {f : resolutionX A n}
    (hf : Fixed A H f) (k : ℕ) : Fixed A H (k • f) := by
  intro h hh
  rw [map_nsmul, hf h hh]

private lemma fixed_delta {H : Subgroup K} {n : ℕ} {f : resolutionX A n} {t : K}
    (hf : Fixed A H f) (ht : ∀ h ∈ H, t⁻¹ * h * t ∈ H) :
    Fixed A H ((resolutionX A n).ρ t f - f) := by
  apply fixed_sub A _ hf
  intro h hh
  rw [resolution_rho_mul, show h * t = t * (t⁻¹ * h * t) by group,
    ← resolution_rho_mul, hf _ (ht h hh)]

private lemma delta_closed {n : ℕ} {f : resolutionX A n} {t : K}
    (hf : (d A n).hom f = 0) :
    (d A n).hom ((resolutionX A n).ρ t f - f) = 0 := by
  rw [map_sub, resolution_d_rho, hf, map_zero, sub_zero]

private lemma delta_killed {n k : ℕ} {f : resolutionX A n} {t : K}
    (hf : k • f = 0) :
    k • ((resolutionX A n).ρ t f - f) = 0 := by
  rw [nsmul_sub, ← map_nsmul, hf, map_zero, sub_zero]

private lemma fixed_procyclic (s : B3 →ₜ* K) (hA : DiscreteTopology A)
    (hc : Continuous (fun ga : K × A => A.ρ ga.1 ga.2)) {n : ℕ} {f : resolutionX A n}
    (hf : (resolutionX A n).ρ (s (Multiplicative.ofAdd (-1 : Z3))) f = f) :
    ∀ a : B3, (resolutionX A n).ρ (s a) f = f := by
  let R := resolutionX A n
  letI := resolution_discrete A hA n
  have hplus : R.ρ (s (Multiplicative.ofAdd (1 : Z3))) f = f := by
    calc
      _ = R.ρ (s (Multiplicative.ofAdd (1 : Z3)))
          (R.ρ (s (Multiplicative.ofAdd (-1 : Z3))) f) := congrArg _ hf.symm
      _ = f := by
        rw [resolution_rho_mul A n, ← map_mul, show Multiplicative.ofAdd (1 : Z3) *
          Multiplicative.ofAdd (-1 : Z3) = 1 by
            exact Multiplicative.toAdd.injective (add_neg_cancel _),
          map_one, resolution_rho_one]
  have hnat (a : ℕ) : R.ρ (s (Multiplicative.ofAdd (a : Z3))) f = f := by
    induction a with
    | zero =>
      rw [Nat.cast_zero, show Multiplicative.ofAdd (0 : Z3) = 1 from rfl,
        map_one, resolution_rho_one]
    | succ a ih =>
      rw [Nat.cast_succ, show Multiplicative.ofAdd ((a : Z3) + 1) =
        Multiplicative.ofAdd (a : Z3) * Multiplicative.ofAdd (1 : Z3) from rfl,
        map_mul s, ← resolution_rho_mul A n, hplus, ih]
  have he : Continuous (fun a : Z3 => s (Multiplicative.ofAdd a)) := s.continuous
  have hcont : Continuous (fun a : Z3 =>
      ((resolutionX A n).ρ (s (Multiplicative.ofAdd a)) f : (resolutionX A n).V)) :=
    (resolution_continuous_action A hc n).comp
      (he.prodMk (continuous_const (y := (f : (resolutionX A n).V))))
  intro a
  exact congrFun (PadicInt.denseRange_natCast.equalizer hcont continuous_const (funext hnat)) a.toAdd

private structure Coordinate (H J : Subgroup K) where
  embedding : B3 →ₜ* K
  contains : H ≤ J
  mem_decompose : ∀ j ∈ J, ∃ h ∈ H, ∃ a : B3, j = h * embedding a
  embedding_mem : ∀ a, embedding a ∈ J
  normalizes : ∀ a (h : K), h ∈ H → (embedding a)⁻¹ * h * embedding a ∈ H
  parameter : K → Z3 × K
  continuous_parameter : Continuous parameter
  continuous_parameter_section : Continuous (fun y : Z3 × K => embedding (Multiplicative.ofAdd y.1) * y.2)
  parameter_fixed : ∀ h ∈ H, ∀ x, parameter (h * x) = parameter x
  parameter_shift : ∀ x, parameter (embedding (Multiplicative.ofAdd (1 : Z3)) * x) =
    ((parameter x).1 + 1, (parameter x).2)
  parameter_section : ∀ x, x * (embedding (Multiplicative.ofAdd (parameter x).1) * (parameter x).2)⁻¹ ∈ H

private noncomputable abbrev Coordinate.gen {H J : Subgroup K} (e : Coordinate H J) : K :=
  e.embedding (Multiplicative.ofAdd (-1 : Z3))

private lemma coordinate_fixed {H J : Subgroup K} (e : Coordinate H J)
    (hA : DiscreteTopology A) (hc : Continuous (fun ga : K × A => A.ρ ga.1 ga.2))
    {n : ℕ} {f : resolutionX A n} (hf : Fixed A H f)
    (ht : (resolutionX A n).ρ e.gen f = f) : Fixed A J f := by
  intro j hj
  obtain ⟨h, hh, a, rfl⟩ := e.mem_decompose j hj
  rw [← resolution_rho_mul, fixed_procyclic A e.embedding hA hc ht, hf h hh]

private lemma coordinate_lift {H J : Subgroup K} (e : Coordinate H J)
    (hA : DiscreteTopology A) (hc : Continuous (fun ga : K × A => A.ρ ga.1 ga.2))
    (n k : ℕ) (f : resolutionX A (n + 1)) (hf : 3 ^ k • f = 0) (hfix : Fixed A H f) :
    ∃ g : resolutionX A (n + 1), 3 ^ k • g = 0 ∧ Fixed A H g ∧
      (resolutionX A (n + 1)).ρ e.gen g - g = f := by
  letI := resolution_discrete A hA n
  let F : C(K, (resolutionX A n).V) := f
  let s : Z3 × K → K := fun y => e.embedding (Multiplicative.ofAdd y.1) * y.2
  let f' : Z3 × K → (resolutionX A n).V := fun y =>
    (resolutionX A n).ρ (s y)⁻¹ (F (s y))
  have hs : Continuous s := e.continuous_parameter_section
  have hf' : Continuous f' :=
    (resolution_continuous_action A hc n).comp (hs.inv.prodMk (F.continuous.comp hs))
  have hk (y : Z3 × K) : 3 ^ k • f' y = 0 := by
    have h := congrArg (fun z : C(K, (resolutionX A n).V) => z (s y)) hf
    change 3 ^ k • F (s y) = 0 at h
    dsimp only [f']
    rw [← map_nsmul, h, map_zero]
  obtain ⟨g, hg, hgk, hd⟩ := difference_surjective_of_bounded hf' hk
  let g' : C(K, (resolutionX A n).V) := ⟨fun x => (resolutionX A n).ρ x (g (e.parameter x)),
    (resolution_continuous_action A hc n).comp (continuous_id.prodMk
      (hg.comp e.continuous_parameter))⟩
  have hval (x : K) : (resolutionX A n).ρ x (f' (e.parameter x)) = F x := by
    let h := x * (s (e.parameter x))⁻¹
    have heval := congrArg (fun v : C(K, (resolutionX A n).V) => v x)
      (hfix h (e.parameter_section x))
    change (resolutionX A n).ρ h (F (h⁻¹ * x)) = F x at heval
    have hh : h⁻¹ * x = s (e.parameter x) := by dsimp only [h]; group
    rw [hh] at heval
    dsimp only [f']
    rw [resolution_rho_mul]
    exact heval
  refine ⟨g', ?_, ?_, ?_⟩
  · apply ContinuousMap.ext
    intro x
    change 3 ^ k • (resolutionX A n).ρ x (g (e.parameter x)) = 0
    rw [← map_nsmul, hgk, map_zero]
  · intro h hh
    apply ContinuousMap.ext
    intro x
    change (resolutionX A n).ρ h ((resolutionX A n).ρ (h⁻¹ * x) (g (e.parameter (h⁻¹ * x)))) =
      (resolutionX A n).ρ x (g (e.parameter x))
    rw [e.parameter_fixed _ (H.inv_mem hh), resolution_rho_mul, ← mul_assoc, mul_inv_cancel, one_mul]
  · apply ContinuousMap.ext
    intro x
    change (resolutionX A n).ρ e.gen ((resolutionX A n).ρ (e.gen⁻¹ * x)
        (g (e.parameter (e.gen⁻¹ * x)))) - (resolutionX A n).ρ x (g (e.parameter x)) = F x
    have hgen : e.gen⁻¹ = e.embedding (Multiplicative.ofAdd (1 : Z3)) := by
      rw [← map_inv]
      congr 1
    rw [resolution_rho_mul, ← mul_assoc, mul_inv_cancel, one_mul, hgen, e.parameter_shift,
      ← map_sub, hd, hval]

end Ambient

section CoordinateCohomology

variable {K : Type u} [Group K] [TopologicalSpace K] [IsTopologicalGroup K]
  [CompactSpace K] [LocallyCompactSpace K] (A : TopRep.{u} ℤ K)

private lemma resolution_primary (hA : DiscreteTopology A) (hP : (∀ a : A, ∃ k : ℕ, 3 ^ k • a = 0))
    (n : ℕ) : ∀ a : resolutionX A n, ∃ k : ℕ, 3 ^ k • a = 0 := by
  induction n with
  | zero => exact hP
  | succ n ih =>
    letI := resolution_discrete A hA n
    intro f
    let F : C(K, (resolutionX A n).V) := f
    have hfinite : (Set.range F).Finite :=
      isCompact_iff_finite.mp (isCompact_range F.continuous)
    have hbound (s : Set (resolutionX A n)) (hs : s.Finite) :
        ∃ k : ℕ, ∀ v ∈ s, 3 ^ k • v = 0 := by
      induction s, hs using Set.Finite.induction_on with
      | empty => exact ⟨0, by simp⟩
      | @insert a s _ _ ih' =>
        obtain ⟨b, hba⟩ := ih a
        obtain ⟨k, hkill⟩ := ih'
        refine ⟨k + b, ?_⟩
        intro v hv
        rw [pow_add]
        rcases Set.mem_insert_iff.mp hv with rfl | hv
        · rw [Nat.mul_comm, mul_nsmul, hba, nsmul_zero]
        · rw [mul_nsmul, hkill v hv, nsmul_zero]
    obtain ⟨k, hk⟩ := hbound _ hfinite
    exact ⟨k, ContinuousMap.ext fun x => hk _ ⟨x, rfl⟩⟩

private def FixedGroup (H : Subgroup K) (n : ℕ) : AddSubgroup (resolutionX A n) where
  carrier := {f | Fixed A H f}
  zero_mem' g _ := map_zero _
  add_mem' hf hg g h := by rw [map_add, hf g h, hg g h]
  neg_mem' hf g h := by rw [map_neg, hf g h]

private def CycleGroup (H : Subgroup K) (n : ℕ) : AddSubgroup (resolutionX A (n + 1)) where
  carrier := {f | Fixed A H f ∧ (d A (n + 1)).hom f = 0}
  zero_mem' := ⟨(FixedGroup A H (n + 1)).zero_mem, map_zero _⟩
  add_mem' := by
    rintro a b ⟨ha, hda⟩ ⟨hb, hdb⟩
    exact ⟨(FixedGroup A H (n + 1)).add_mem ha hb, by rw [map_add, hda, hdb, add_zero]⟩
  neg_mem' := by
    rintro a ⟨ha, hda⟩
    exact ⟨(FixedGroup A H (n + 1)).neg_mem ha, by rw [map_neg, hda, neg_zero]⟩

private def boundaryMap (H : Subgroup K) (n : ℕ) :
    FixedGroup A H (n + 1) →+ CycleGroup A H (n + 1) where
  toFun b := ⟨(d A (n + 1)).hom b.val, fixed_d A b.property, resolution_dd A _ _⟩
  map_zero' := Subtype.ext (map_zero _)
  map_add' _ _ := Subtype.ext (map_add _ _ _)

private def boundaryGroup (H : Subgroup K) : (n : ℕ) → AddSubgroup (CycleGroup A H n)
  | 0 => ⊥
  | n + 1 => (boundaryMap A H n).range

private abbrev AmbientH (H : Subgroup K) (n : ℕ) :=
  CycleGroup A H n ⧸ boundaryGroup A H n

private def ambientClass (H : Subgroup K) (n : ℕ) :
    CycleGroup A H n →+ AmbientH A H n :=
  QuotientAddGroup.mk' _

private lemma ambientClass_surjective (H : Subgroup K) (n : ℕ) :
    Function.Surjective (ambientClass A H n) :=
  QuotientAddGroup.mk'_surjective _

private lemma ambientClass_zero_iff (H : Subgroup K) (n : ℕ) (f : CycleGroup A H (n + 1)) :
    ambientClass A H (n + 1) f = 0 ↔
    ∃ b : FixedGroup A H (n + 1), (d A (n + 1)).hom b.val = f.val := by
  change ((f : AmbientH A H (n + 1)) = 0) ↔ _
  rw [QuotientAddGroup.eq_zero_iff]
  exact ⟨fun ⟨b, hb⟩ => ⟨b, congrArg Subtype.val hb⟩,
    fun ⟨b, hb⟩ => ⟨b, Subtype.ext hb⟩⟩

private lemma ambientClass_zero_iff_zero (H : Subgroup K) (f : CycleGroup A H 0) :
    ambientClass A H 0 f = 0 ↔ f = 0 := by
  change ((f : AmbientH A H 0) = 0) ↔ _
  rw [QuotientAddGroup.eq_zero_iff]
  rfl

private lemma rho_fixed' {H : Subgroup K} {n : ℕ} {f : resolutionX A n} {t : K}
    (hf : Fixed A H f) (ht : ∀ h ∈ H, t⁻¹ * h * t ∈ H) :
    Fixed A H ((resolutionX A n).ρ t f) := by
  intro h hh
  rw [resolution_rho_mul, show h * t = t * (t⁻¹ * h * t) by group,
    ← resolution_rho_mul, hf _ (ht h hh)]

private def rhoCycle (H : Subgroup K) (n : ℕ) (t : K)
    (ht : ∀ h ∈ H, t⁻¹ * h * t ∈ H) : CycleGroup A H n →+ CycleGroup A H n where
  toFun f := ⟨(resolutionX A (n + 1)).ρ t f.val,
    rho_fixed' A f.property.1 ht, by rw [resolution_d_rho, f.property.2, map_zero]⟩
  map_zero' := Subtype.ext (map_zero _)
  map_add' _ _ := Subtype.ext (map_add _ _ _)

private def rhoAmbient (H : Subgroup K) (n : ℕ) (t : K)
    (ht : ∀ h ∈ H, t⁻¹ * h * t ∈ H) : AmbientH A H n →+ AmbientH A H n :=
  QuotientAddGroup.lift _ ((ambientClass A H n).comp (rhoCycle A H n t ht)) (by
    cases n with
    | zero => exact bot_le
    | succ n =>
      rintro _ ⟨b, rfl⟩
      change ambientClass A H (n + 1) (rhoCycle A H (n + 1) t ht (boundaryMap A H n b)) = 0
      apply (ambientClass_zero_iff A H n _).mpr
      exact ⟨⟨(resolutionX A (n + 1)).ρ t b.val, rho_fixed' A b.property ht⟩,
        resolution_d_rho A _ _ _⟩)

private lemma rhoAmbient_class (H : Subgroup K) (n : ℕ) (t : K)
    (ht : ∀ h ∈ H, t⁻¹ * h * t ∈ H) (f : CycleGroup A H n) :
    rhoAmbient A H n t ht (ambientClass A H n f) =
      ambientClass A H n (rhoCycle A H n t ht f) := rfl

private lemma rhoAmbient_mul (H : Subgroup K) (n : ℕ) (t s : K)
    (ht : ∀ h ∈ H, t⁻¹ * h * t ∈ H) (hs : ∀ h ∈ H, s⁻¹ * h * s ∈ H)
    (hts : ∀ h ∈ H, (t * s)⁻¹ * h * (t * s) ∈ H) (x : AmbientH A H n) :
    rhoAmbient A H n t ht (rhoAmbient A H n s hs x) = rhoAmbient A H n (t * s) hts x := by
  obtain ⟨f, rfl⟩ := ambientClass_surjective A H n x
  simp only [rhoAmbient_class]
  exact congrArg (ambientClass A H n) (Subtype.ext (resolution_rho_mul A _ _ _ _))

private lemma rhoAmbient_one (H : Subgroup K) (n : ℕ)
    (h1 : ∀ h ∈ H, (1 : K)⁻¹ * h * 1 ∈ H) (x : AmbientH A H n) :
    rhoAmbient A H n 1 h1 x = x := by
  obtain ⟨f, rfl⟩ := ambientClass_surjective A H n x
  rw [rhoAmbient_class]
  exact congrArg (ambientClass A H n) (Subtype.ext (resolution_rho_one A _ _))

private lemma ambient_bot_vanish (n : ℕ) (x : AmbientH A (⊥ : Subgroup K) (n + 1)) : x = 0 := by
  obtain ⟨f, rfl⟩ := ambientClass_surjective A _ _ x
  apply (ambientClass_zero_iff A _ n f).mpr
  refine ⟨⟨f.val 1, ?_⟩, ?_⟩
  · intro g hg
    have h : g = 1 := hg
    rw [h, resolution_rho_one]
  · simpa only [f.property.2, ContinuousMap.zero_apply, add_zero] using
      resolution_contract A (n + 1) f.val

private def ambient_zero_in (a : FixedGroup A (⊥ : Subgroup K) 0) :
    CycleGroup A (⊥ : Subgroup K) 0 :=
  ⟨(d A 0).hom a.val, fixed_d A a.property, resolution_dd A 0 a.val⟩

private lemma ambient_zero_surj :
    Function.Surjective (fun a => ambientClass A (⊥ : Subgroup K) 0 (ambient_zero_in A a)) := by
  intro x
  obtain ⟨f, rfl⟩ := ambientClass_surjective A _ _ x
  refine ⟨⟨f.val 1, ?_⟩, congrArg (ambientClass A _ 0) (Subtype.ext ?_)⟩
  · intro g hg
    have h : g = 1 := hg
    rw [h, resolution_rho_one]
  · simpa only [ambient_zero_in, f.property.2, ContinuousMap.zero_apply, add_zero] using
      resolution_contract A 0 f.val

private lemma ambient_zero_in_injective :
    Function.Injective (fun a => ambientClass A (⊥ : Subgroup K) 0 (ambient_zero_in A a)) := by
  intro a b h
  change ambientClass A (⊥ : Subgroup K) 0 (ambient_zero_in A a) =
    ambientClass A (⊥ : Subgroup K) 0 (ambient_zero_in A b) at h
  have hz : ambientClass A (⊥ : Subgroup K) 0 (ambient_zero_in A a - ambient_zero_in A b) = 0 := by
    rw [map_sub, h, sub_self]
  have hz' := congrArg (fun x : CycleGroup A (⊥ : Subgroup K) 0 => x.val 1)
    ((ambientClass_zero_iff_zero A _ _).mp hz)
  apply Subtype.ext
  exact sub_eq_zero.mp hz'

end CoordinateCohomology

section AmbientConnecting

variable {K : Type u} [Group K] [TopologicalSpace K] [IsTopologicalGroup K]
  [CompactSpace K] [LocallyCompactSpace K] (A : TopRep.{u} ℤ K)
  {H J : Subgroup K} (e : Coordinate H J)
  (hA : DiscreteTopology A) (hc : Continuous (fun ga : K × A => A.ρ ga.1 ga.2))
  (hP : (∀ a : A, ∃ k : ℕ, 3 ^ k • a = 0))

private lemma coordinate_normalizes_gen :
    ∀ h ∈ H, e.gen⁻¹ * h * e.gen ∈ H := e.normalizes _

private noncomputable def connectingCycle (n : ℕ) (f : CycleGroup A H n)
    (b : FixedGroup A H (n + 1))
    (hb : (resolutionX A (n + 1)).ρ e.gen b.val - b.val = f.val) :
    CycleGroup A J (n + 1) :=
  ⟨(d A (n + 1)).hom b.val, by
    apply coordinate_fixed A e hA hc (fixed_d A b.property)
    apply sub_eq_zero.mp
    have h := congrArg (fun a : resolutionX A (n + 1) => (d A (n + 1)).hom a) hb
    change (d A (n + 1)).hom ((resolutionX A (n + 1)).ρ e.gen b.val - b.val) =
      (d A (n + 1)).hom f.val at h
    rwa [map_sub, resolution_d_rho, f.property.2] at h,
    resolution_dd A _ _⟩

private lemma connectingCycle_class_unique (n : ℕ) (f : CycleGroup A H n)
    (b b' : FixedGroup A H (n + 1))
    (hb : (resolutionX A (n + 1)).ρ e.gen b.val - b.val = f.val)
    (hb' : (resolutionX A (n + 1)).ρ e.gen b'.val - b'.val = f.val) :
    ambientClass A J (n + 1) (connectingCycle A e hA hc n f b hb) =
      ambientClass A J (n + 1) (connectingCycle A e hA hc n f b' hb') := by
  apply sub_eq_zero.mp
  rw [← map_sub]
  apply (ambientClass_zero_iff A J n _).mpr
  refine ⟨⟨b.val - b'.val, coordinate_fixed A e hA hc
    (fixed_sub A b.property b'.property) ?_⟩, map_sub _ _ _⟩
  rw [map_sub]
  apply sub_eq_zero.mp
  calc
    _ = ((resolutionX A (n + 1)).ρ e.gen b.val - b.val) -
      ((resolutionX A (n + 1)).ρ e.gen b'.val - b'.val) := by abel
    _ = 0 := by rw [hb, hb', sub_self]

include hA hc hP in
private lemma coordinate_lift_fixed {n : ℕ}
    (f : FixedGroup A H (n + 1)) :
    ∃ b : FixedGroup A H (n + 1), (resolutionX A (n + 1)).ρ e.gen b.val - b.val = f.val := by
  obtain ⟨k, hk⟩ := resolution_primary A hA hP (n + 1) f.val
  obtain ⟨b, _, hb, he⟩ := coordinate_lift A e hA hc n k f.val hk f.property
  exact ⟨⟨b, hb⟩, he⟩

private noncomputable def connectingValue (n : ℕ) (f : CycleGroup A H n) :
    AmbientH A J (n + 1) :=
  let h := coordinate_lift_fixed A e hA hc hP (⟨f.val, f.property.1⟩ : FixedGroup A H (n + 1))
  ambientClass A J (n + 1) (connectingCycle A e hA hc n f h.choose h.choose_spec)

private lemma connectingValue_eq (n : ℕ) (f : CycleGroup A H n)
    (b : FixedGroup A H (n + 1))
    (hb : (resolutionX A (n + 1)).ρ e.gen b.val - b.val = f.val) :
    connectingValue A e hA hc hP n f =
      ambientClass A J (n + 1) (connectingCycle A e hA hc n f b hb) :=
  connectingCycle_class_unique A e hA hc n f _ _ _ _

private noncomputable def connectingHom (n : ℕ) : CycleGroup A H n →+ AmbientH A J (n + 1) where
  toFun := connectingValue A e hA hc hP n
  map_zero' := by
    rw [connectingValue_eq A e hA hc hP n 0 0 (by
      change (resolutionX A (n + 1)).ρ e.gen 0 - 0 = 0
      rw [map_zero, sub_zero])]
    exact (congrArg (ambientClass A J (n + 1)) (Subtype.ext (map_zero _))).trans (map_zero _)
  map_add' f g := by
    obtain ⟨b, hb⟩ := coordinate_lift_fixed A e hA hc hP
      (⟨f.val, f.property.1⟩ : FixedGroup A H (n + 1))
    obtain ⟨c, hbg⟩ := coordinate_lift_fixed A e hA hc hP
      (⟨g.val, g.property.1⟩ : FixedGroup A H (n + 1))
    have hbc : (resolutionX A (n + 1)).ρ e.gen (b + c).val - (b + c).val = (f + g).val := by
      change (resolutionX A (n + 1)).ρ e.gen (b.val + c.val) - (b.val + c.val) = f.val + g.val
      rw [map_add, ← hb, ← hbg]
      abel
    rw [connectingValue_eq A e hA hc hP n f b hb, connectingValue_eq A e hA hc hP n g c hbg,
      connectingValue_eq A e hA hc hP n (f + g) (b + c) hbc, ← map_add]
    exact congrArg (ambientClass A J (n + 1)) (Subtype.ext (map_add _ _ _))

private noncomputable def connecting (n : ℕ) : AmbientH A H n →+ AmbientH A J (n + 1) :=
  QuotientAddGroup.lift _ (connectingHom A e hA hc hP n) (by
    cases n with
    | zero => exact bot_le
    | succ n =>
      rintro _ ⟨a, rfl⟩
      obtain ⟨b, hb⟩ := coordinate_lift_fixed A e hA hc hP a
      let bb : FixedGroup A H (n + 2) := ⟨(d A (n + 1)).hom b.val, fixed_d A b.property⟩
      have hbb : (resolutionX A (n + 2)).ρ e.gen bb.val - bb.val =
          (boundaryMap A H n a).val := by
        change (resolutionX A (n + 2)).ρ e.gen ((d A (n + 1)).hom b.val) -
          (d A (n + 1)).hom b.val = (d A (n + 1)).hom a.val
        rw [← resolution_d_rho, ← map_sub, hb]
      change connectingValue A e hA hc hP (n + 1) (boundaryMap A H n a) = 0
      rw [connectingValue_eq A e hA hc hP _ _ bb hbb]
      exact (congrArg (ambientClass A J (n + 2)) (Subtype.ext (resolution_dd A n.succ b.val))).trans
        (map_zero _))

private lemma connecting_eq (n : ℕ) (f : CycleGroup A H n)
    (b : FixedGroup A H (n + 1))
    (hb : (resolutionX A (n + 1)).ρ e.gen b.val - b.val = f.val) :
    connecting A e hA hc hP n (ambientClass A H n f) =
      ambientClass A J (n + 1) (connectingCycle A e hA hc n f b hb) :=
  connectingValue_eq A e hA hc hP n f b hb

private lemma connecting_surjective (n : ℕ) (hv : ∀ x : AmbientH A H (n + 1), x = 0) :
    Function.Surjective (connecting A e hA hc hP n) := by
  intro y
  obtain ⟨f, rfl⟩ := ambientClass_surjective A J (n + 1) y
  obtain ⟨b, hb⟩ := (ambientClass_zero_iff A H n
    ⟨f.val, fun g hg => f.property.1 g (e.contains hg), f.property.2⟩).mp (hv _)
  let c : CycleGroup A H n := ⟨(resolutionX A (n + 1)).ρ e.gen b.val - b.val,
    fixed_delta A b.property (coordinate_normalizes_gen e), by
      rw [map_sub, resolution_d_rho, hb, f.property.1 _ (e.embedding_mem _), sub_self]⟩
  refine ⟨ambientClass A H n c, (connecting_eq A e hA hc hP n c b rfl).trans ?_⟩
  exact congrArg (ambientClass A J (n + 1)) (Subtype.ext hb)

private lemma connecting_exact (n : ℕ) (y : AmbientH A H n) :
    connecting A e hA hc hP n y = 0 ↔
    ∃ x, rhoAmbient A H n e.gen (coordinate_normalizes_gen e) x - x = y := by
  obtain ⟨f, rfl⟩ := ambientClass_surjective A H n y
  constructor
  · obtain ⟨b, hb⟩ := coordinate_lift_fixed A e hA hc hP
      (⟨f.val, f.property.1⟩ : FixedGroup A H (n + 1))
    rw [connecting_eq A e hA hc hP n f b hb, ambientClass_zero_iff]
    rintro ⟨a, ha⟩
    let c : CycleGroup A H n := ⟨b.val - a.val,
      fixed_sub A b.property (fun g hg => a.property g (e.contains hg)),
      by change (d A (n + 1)).hom a.val = (d A (n + 1)).hom b.val at ha
         rw [map_sub, ha, sub_self]⟩
    refine ⟨ambientClass A H n c, ?_⟩
    rw [rhoAmbient_class, ← map_sub]
    apply congrArg (ambientClass A H n)
    apply Subtype.ext
    change (resolutionX A (n + 1)).ρ e.gen (b.val - a.val) - (b.val - a.val) = f.val
    rw [map_sub, a.property _ (e.embedding_mem _), ← hb]
    abel
  · rintro ⟨x, hx⟩
    obtain ⟨c, rfl⟩ := ambientClass_surjective A H n x
    rw [← hx, rhoAmbient_class, ← map_sub]
    rw [connecting_eq A e hA hc hP n _ ⟨c.val, c.property.1⟩ rfl]
    apply (ambientClass_zero_iff A J n _).mpr
    exact ⟨0, (map_zero _).trans c.property.2.symm⟩

end AmbientConnecting

section CoordinateGeometry

variable {I : Type} (w : I → Z3)

private noncomputable def leftOnly (a : I → Z3) : PadicSplit w :=
  SemidirectProduct.inl (Multiplicative.ofAdd a)

private noncomputable def rightOnly : B3 →ₜ* PadicSplit w :=
  ⟨SemidirectProduct.inr, (splitHomeo w).isInducing.continuous_iff.mpr
    (continuous_const.prodMk continuous_id)⟩

private lemma leftOnly_mul (a b : I → Z3) :
    leftOnly w a * leftOnly w b = leftOnly w (a + b) :=
  (SemidirectProduct.inl (φ := action w)).map_mul _ _ |>.symm

private lemma leftOnly_one : leftOnly w 0 = 1 :=
  (SemidirectProduct.inl (φ := action w)).map_one

private lemma leftOnly_inv (a : I → Z3) :
    (leftOnly w a)⁻¹ = leftOnly w (-a) :=
  (SemidirectProduct.inl (φ := action w)).map_inv _ |>.symm

private lemma leftOnly_rightOnly (x : PadicSplit w) :
    leftOnly w x.left.toAdd * rightOnly w x.right = x := by
  apply SemidirectProduct.ext
  · apply Multiplicative.toAdd.injective
    funext i
    change x.left.toAdd i + chi (w i * 0) * 0 = x.left.toAdd i
    simp
  · exact one_mul _

private lemma leftOnly_left (x : PadicSplit w) (a : I → Z3) :
    (leftOnly w a * x).left.toAdd = a + x.left.toAdd := by
  funext i
  change a i + chi (w i * 0) * x.left.toAdd i = a i + x.left.toAdd i
  simp [chi.map_zero_eq_one]

private lemma leftOnly_mul_right (x : PadicSplit w) (a : I → Z3) :
    (leftOnly w a * x).right = x.right := one_mul _

private lemma conjugate_left (t : B3) (a : I → Z3) :
    rightOnly w t * leftOnly w a * (rightOnly w t)⁻¹ =
      leftOnly w (fun i => chi (w i * t.toAdd) * a i) := by
  apply SemidirectProduct.ext
  · apply Multiplicative.toAdd.injective
    funext i
    change (0 + chi (w i * t.toAdd) * a i) + _ * (_ * -0) = _
    simp [leftOnly]
  · change t * 1 * (rightOnly w t)⁻¹.right = 1
    rw [← map_inv (rightOnly w)]
    change t * 1 * t⁻¹ = 1
    simp

private noncomputable def leftSupport (S : Set I) : Subgroup (PadicSplit w) where
  carrier := {x | x.right = 1 ∧ ∀ i ∉ S, x.left.toAdd i = 0}
  one_mem' := ⟨rfl, fun _ _ => rfl⟩
  mul_mem' := by
    intro x y hx hy
    change x.right = 1 ∧ _ at hx
    change y.right = 1 ∧ _ at hy
    change x.right * y.right = 1 ∧ _
    refine ⟨by rw [hx.1, hy.1, mul_one], ?_⟩
    intro i hi
    change x.left.toAdd i + chi (w i * x.right.toAdd) * y.left.toAdd i = 0
    rw [hx.2 i hi, hy.2 i hi, mul_zero, zero_add]
  inv_mem' := by
    intro x hx
    change x.right = 1 ∧ _ at hx
    change x.right⁻¹ = 1 ∧ _
    refine ⟨by rw [hx.1, inv_one], ?_⟩
    intro i hi
    change chi (w i * (-x.right.toAdd)) * (-x.left.toAdd i) = 0
    rw [hx.2 i hi, neg_zero, mul_zero]

private lemma leftSupport_elem (S : Set I) {x : PadicSplit w} (hx : x ∈ leftSupport w S) :
    x = leftOnly w x.left.toAdd := by
  calc
    x = leftOnly w x.left.toAdd * rightOnly w x.right := (leftOnly_rightOnly w x).symm
    _ = _ := by rw [show x.right = 1 from hx.1, map_one, mul_one]

private lemma leftSupport_empty : leftSupport w ∅ = ⊥ := by
  ext x
  constructor
  · intro hx
    rw [leftSupport_elem w _ hx]
    have h : x.left.toAdd = 0 := funext fun i => hx.2 i (by simp)
    rw [h, leftOnly_one]
    exact Subgroup.one_mem _
  · intro hx
    rw [show x = 1 from hx]
    exact Subgroup.one_mem _

private lemma right_normalizes_support (S : Set I) (t : B3) :
    ∀ x ∈ leftSupport w S, (rightOnly w t)⁻¹ * x * rightOnly w t ∈ leftSupport w S := by
  intro x hx
  rw [leftSupport_elem w S hx, ← map_inv, ← inv_inv (rightOnly w t),
    ← map_inv (rightOnly w), conjugate_left]
  exact ⟨rfl, fun i hi => mul_eq_zero_of_right _ (hx.2 i hi)⟩

variable [DecidableEq I]

private noncomputable def oneCoord (i : I) : B3 →ₜ* PadicSplit w where
  toFun a := leftOnly w (fun j => if j = i then a.toAdd else 0)
  map_one' := by
    change leftOnly w (fun j => if j = i then (0 : Z3) else 0) = 1
    rw [show (fun j : I => if j = i then (0 : Z3) else 0) = 0 by funext j; split <;> rfl]
    exact leftOnly_one w
  map_mul' a b := by
    rw [leftOnly_mul]
    congr 1
    funext j
    by_cases h : j = i <;> simp [h]
  continuous_toFun := by
    apply (splitHomeo w).isInducing.continuous_iff.mpr
    apply Continuous.prodMk _ continuous_const
    change Continuous (fun a : B3 => fun j : I => if j = i then a.toAdd else 0)
    apply continuous_pi
    intro j
    by_cases h : j = i
    · simpa only [if_pos h] using (continuous_toAdd : Continuous (fun a : B3 => a.toAdd))
    · simpa only [if_neg h] using (continuous_const : Continuous (fun _ : B3 => (0 : Z3)))

private lemma oneCoord_comm_left (i : I) (a : B3) (b : I → Z3) :
    Commute (oneCoord w i a) (leftOnly w b) := by
  change leftOnly w _ * leftOnly w b = leftOnly w b * leftOnly w _
  simp [leftOnly_mul, add_comm]

private noncomputable def supportCoordinate (S : Set I) [DecidablePred (· ∈ S)]
    (i : I) (hi : i ∉ S) : Coordinate (leftSupport w S) (leftSupport w (insert i S)) where
  embedding := oneCoord w i
  contains := fun _ hx => ⟨hx.1, fun j hj => hx.2 j (fun hs => hj (Set.mem_insert_of_mem _ hs))⟩
  mem_decompose x hx := by
    let a := Multiplicative.ofAdd (x.left.toAdd i)
    let b : I → Z3 := fun j => if j ∈ S then x.left.toAdd j else 0
    refine ⟨leftOnly w b, ⟨rfl, fun j hj => if_neg hj⟩, a, ?_⟩
    rw [leftSupport_elem w _ hx]
    change leftOnly w _ = leftOnly w b * leftOnly w _
    rw [leftOnly_mul]
    congr 1
    funext j
    by_cases hji : j = i
    · subst j
      simp [a, b, hi]
    · by_cases hj : j ∈ S
      · simp [b, hji, hj]
      · have hz := hx.2 j (by simpa [hji] using hj)
        simp [b, hji, hj, hz]
  embedding_mem a := ⟨rfl, fun j hj => if_neg (fun he : j = i => hj (by subst j; exact Set.mem_insert i S))⟩
  normalizes a h hh := by
    have he := leftSupport_elem w S hh
    have he' : (oneCoord w i a)⁻¹ * h * oneCoord w i a = h := by
      calc
        _ = (oneCoord w i a)⁻¹ * (leftOnly w h.left.toAdd * oneCoord w i a) := by rw [← mul_assoc, ← he]
        _ = leftOnly w h.left.toAdd := by
          rw [← (oneCoord_comm_left w i a h.left.toAdd).eq, inv_mul_cancel_left]
        _ = h := he.symm
    rw [he']
    exact hh
  parameter x := (x.left.toAdd i,
    ⟨Multiplicative.ofAdd (fun j => if j ∈ insert i S then 0 else x.left.toAdd j), x.right⟩)
  continuous_parameter := by
    apply Continuous.prodMk ((continuous_apply i).comp (continuous_splitLeft w))
    apply (splitHomeo w).isInducing.continuous_iff.mpr
    refine Continuous.prodMk ?_ (continuous_splitRight w)
    apply continuous_pi
    intro j
    change Continuous (fun x : PadicSplit w => if j ∈ insert i S then 0 else x.left.toAdd j)
    by_cases h : j ∈ insert i S
    · simpa only [if_pos h] using (continuous_const (y := (0 : Z3)) : Continuous (fun _ : PadicSplit w => (0 : Z3)))
    · simp only [if_neg h]
      exact (continuous_apply j).comp (continuous_splitLeft w)
  continuous_parameter_section :=
    ((oneCoord w i).continuous.comp continuous_fst).mul continuous_snd
  parameter_fixed h hh x := by
    rw [leftSupport_elem w S hh, leftOnly_left, leftOnly_mul_right]
    apply Prod.ext
    · change h.left.toAdd i + x.left.toAdd i = x.left.toAdd i
      rw [hh.2 i hi, zero_add]
    · apply SemidirectProduct.ext
      · apply Multiplicative.toAdd.injective
        funext j
        change (if j ∈ insert i S then 0 else h.left.toAdd j + x.left.toAdd j) =
          (if j ∈ insert i S then 0 else x.left.toAdd j)
        by_cases hj : j ∈ insert i S
        · rw [if_pos hj, if_pos hj]
        · have hz := hh.2 j (fun hm => hj (Set.mem_insert_of_mem _ hm))
          rw [if_neg hj, if_neg hj, hz, zero_add]
      · rfl
  parameter_shift x := by
    apply Prod.ext
    · change (leftOnly w (fun j => if j = i then (1 : Z3) else 0) * x).left.toAdd i =
        x.left.toAdd i + 1
      rw [leftOnly_left]
      change (if i = i then (1 : Z3) else 0) + x.left.toAdd i = x.left.toAdd i + 1
      simp [add_comm]
    · apply SemidirectProduct.ext
      · apply Multiplicative.toAdd.injective
        funext j
        change (if j ∈ insert i S then 0 else
          (leftOnly w (fun k => if k = i then (1 : Z3) else 0) * x).left.toAdd j) = _
        rw [leftOnly_left]
        by_cases hj : j ∈ insert i S
        · change (if j ∈ insert i S then 0 else _) = (if j ∈ insert i S then 0 else x.left.toAdd j)
          rw [if_pos hj, if_pos hj]
        · have hji : j ≠ i := fun he => hj (by subst j; exact Set.mem_insert i S)
          change (if j ∈ insert i S then 0 else (if j = i then (1 : Z3) else 0) + x.left.toAdd j) =
            (if j ∈ insert i S then 0 else x.left.toAdd j)
          simp only [if_neg hj, if_neg hji, zero_add]
      · exact leftOnly_mul_right w _ _
  parameter_section x := by
    let b : I → Z3 := fun j => if j ∈ S then x.left.toAdd j else 0
    let r : PadicSplit w :=
      ⟨Multiplicative.ofAdd (fun j => if j ∈ insert i S then 0 else x.left.toAdd j), x.right⟩
    let a : I → Z3 := fun j => if j = i then x.left.toAdd i else 0
    change x * (leftOnly w a * r)⁻¹ ∈ leftSupport w S
    have he : x = leftOnly w b * (leftOnly w a * r) := by
      rw [← mul_assoc, leftOnly_mul]
      apply SemidirectProduct.ext
      · apply Multiplicative.toAdd.injective
        rw [leftOnly_left]
        funext j
        change x.left.toAdd j = (b j + a j) + (if j ∈ insert i S then 0 else x.left.toAdd j)
        by_cases hji : j = i
        · subst j
          simp [b, a, hi]
        · by_cases hj : j ∈ S <;> simp [b, a, hji, hj]
      · exact (leftOnly_mul_right w r (b + a)).symm
    have hb : leftOnly w b ∈ leftSupport w S := ⟨rfl, fun j hj => if_neg hj⟩
    convert hb using 1
    calc
      x * (leftOnly w a * r)⁻¹ = (leftOnly w b * (leftOnly w a * r)) * (leftOnly w a * r)⁻¹ :=
        congrArg (fun y => y * (leftOnly w a * r)⁻¹) he
      _ = _ := mul_inv_cancel_right _ _

end CoordinateGeometry

section AmbientTwist

variable {K : Type u} [Group K] [TopologicalSpace K] [IsTopologicalGroup K]
  [CompactSpace K] [LocallyCompactSpace K] (A : TopRep.{u} ℤ K)

private lemma conj_pow_mem {H : Subgroup K} {t : K}
    (ht : ∀ h ∈ H, t⁻¹ * h * t ∈ H) (i : ℕ) :
    ∀ h ∈ H, (t ^ i)⁻¹ * h * t ^ i ∈ H := by
  intro h hh
  induction i with
  | zero => simpa using hh
  | succ i ih =>
    have he : (t ^ (i + 1))⁻¹ * h * t ^ (i + 1) =
        t⁻¹ * ((t ^ i)⁻¹ * h * t ^ i) * t := by rw [pow_succ]; group
    rw [he]
    exact ht _ ih

private lemma connecting_twist {H J : Subgroup K} (e : Coordinate H J)
    (hA : DiscreteTopology A) (hc : Continuous (fun ga : K × A => A.ρ ga.1 ga.2))
    (hP : ∀ a : A, ∃ k : ℕ, 3 ^ k • a = 0)
    (S : K) (hH : ∀ h ∈ H, S⁻¹ * h * S ∈ H) (hJ : ∀ h ∈ J, S⁻¹ * h * S ∈ J)
    (m : ℕ) (hconj : S * e.gen = e.gen ^ m * S) (n : ℕ) (x : AmbientH A H n) :
    connecting A e hA hc hP n (rhoAmbient A H n S hH x) =
      m • rhoAmbient A J (n + 1) S hJ (connecting A e hA hc hP n x) := by
  obtain ⟨f, rfl⟩ := ambientClass_surjective A H n x
  obtain ⟨b, hb⟩ := coordinate_lift_fixed A e hA hc hP
    (⟨f.val, f.property.1⟩ : FixedGroup A H (n + 1))
  let R := (resolutionX A (n + 1)).ρ
  let v : FixedGroup A H (n + 1) :=
    ⟨R S b.val, rho_fixed' A b.property hH⟩
  let term (i : ℕ) : FixedGroup A H (n + 1) :=
    ⟨R (e.gen ^ i) v.val, rho_fixed' A v.property (conj_pow_mem (coordinate_normalizes_gen e) i)⟩
  let b' : FixedGroup A H (n + 1) := ∑ i ∈ Finset.range m, term i
  have hsum : b'.val = ∑ i ∈ Finset.range m, R (e.gen ^ i) v.val := by
    change (FixedGroup A H (n + 1)).subtype b' = ∑ i ∈ Finset.range m, R (e.gen ^ i) v.val
    exact map_sum (FixedGroup A H (n + 1)).subtype term (Finset.range m)
  have hterm (i : ℕ) : R e.gen (R (e.gen ^ i) v.val) = R (e.gen ^ (i + 1)) v.val := by
    change (resolutionX A (n + 1)).ρ e.gen ((resolutionX A (n + 1)).ρ (e.gen ^ i) v.val) = _
    rw [resolution_rho_mul, pow_succ']
  have hb' : R e.gen b'.val - b'.val = (rhoCycle A H n S hH f).val := by
    rw [hsum, map_sum, ← Finset.sum_sub_distrib]
    simp only [hterm]
    rw [Finset.sum_range_sub (fun i => R (e.gen ^ i) v.val)]
    change R (e.gen ^ m) (R S b.val) - R (e.gen ^ 0) (R S b.val) = R S f.val
    rw [show R (e.gen ^ 0) (R S b.val) = R S b.val by simp [R, resolution_rho_one]]
    have he : R (e.gen ^ m) (R S b.val) = R S (R e.gen b.val) := by
      change (resolutionX A (n + 1)).ρ (e.gen ^ m) ((resolutionX A (n + 1)).ρ S b.val) =
        (resolutionX A (n + 1)).ρ S ((resolutionX A (n + 1)).ρ e.gen b.val)
      rw [resolution_rho_mul, resolution_rho_mul, hconj]
    rw [he, ← map_sub, ← hb]
  rw [rhoAmbient_class, connecting_eq A e hA hc hP n _ b' hb',
    connecting_eq A e hA hc hP n _ b hb, rhoAmbient_class, ← map_nsmul]
  apply congrArg (ambientClass A J (n + 1))
  apply Subtype.ext
  change (d A (n + 1)).hom b'.val = m • (resolutionX A (n + 2)).ρ S ((d A (n + 1)).hom b.val)
  rw [hsum, map_sum]
  calc
    _ = ∑ _i ∈ Finset.range m, (resolutionX A (n + 2)).ρ S ((d A (n + 1)).hom b.val) := by
      apply Finset.sum_congr rfl
      intro i _
      change (d A (n + 1)).hom ((resolutionX A (n + 1)).ρ (e.gen ^ i)
        ((resolutionX A (n + 1)).ρ S b.val)) = _
      rw [resolution_d_rho, resolution_d_rho]
      exact rho_fixed' A (connectingCycle A e hA hc n f b hb).property.1 hJ _ (J.pow_mem (e.embedding_mem _) _)
    _ = _ := by simp

private lemma rhoAmbient_of_mem (H : Subgroup K) (n : ℕ) (t : K) (ht : t ∈ H)
    (hn : ∀ h ∈ H, t⁻¹ * h * t ∈ H) (x : AmbientH A H n) :
    rhoAmbient A H n t hn x = x := by
  obtain ⟨f, rfl⟩ := ambientClass_surjective A H n x
  exact congrArg (ambientClass A H n) (Subtype.ext (f.property.1 t ht))

end AmbientTwist

section OuterGeometry

variable {I : Type} (w : I → Z3)

private noncomputable def outerCoordinate : Coordinate (leftSupport w Set.univ) ⊤ where
  embedding := rightOnly w
  contains := le_top
  mem_decompose x _ := ⟨leftOnly w x.left.toAdd, ⟨rfl, by simp⟩, x.right, (leftOnly_rightOnly w x).symm⟩
  embedding_mem _ := Subgroup.mem_top _
  normalizes := right_normalizes_support w Set.univ
  parameter x := (x.right.toAdd, 1)
  continuous_parameter := (continuous_splitRight w).prodMk continuous_const
  continuous_parameter_section := ((rightOnly w).continuous.comp continuous_fst).mul continuous_snd
  parameter_fixed h hh x := by
    have hright : (h * x).right = x.right := by
      change h.right * x.right = x.right
      rw [hh.1, one_mul]
    exact congrArg (fun t : B3 => (t.toAdd, (1 : PadicSplit w))) hright
  parameter_shift x := by
    apply Prod.ext
    · change 1 + x.right.toAdd = x.right.toAdd + 1
      exact add_comm _ _
    · rfl
  parameter_section x := by
    change x * (rightOnly w x.right * 1)⁻¹ ∈ leftSupport w Set.univ
    refine ⟨?_, by simp⟩
    rw [mul_one, ← map_inv (rightOnly w)]
    change x.right * x.right⁻¹ = 1
    exact mul_inv_cancel _

private lemma conjugate_oneCoord [DecidableEq I] (i : I) (t : B3)
    (ht : chi (w i * t.toAdd) = 4) :
    rightOnly w t * (oneCoord w i (Multiplicative.ofAdd (-1 : Z3))) =
      (oneCoord w i (Multiplicative.ofAdd (-1 : Z3))) ^ 4 * rightOnly w t := by
  have h := conjugate_left w t (fun j => if j = i then (-1 : Z3) else 0)
  have he : rightOnly w t * oneCoord w i (Multiplicative.ofAdd (-1 : Z3)) *
      (rightOnly w t)⁻¹ = oneCoord w i (Multiplicative.ofAdd (-1 : Z3)) ^ 4 := by
    rw [← map_pow (oneCoord w i)]
    change rightOnly w t * leftOnly w (fun j => if j = i then (-1 : Z3) else 0) *
      (rightOnly w t)⁻¹ = leftOnly w (fun j => if j = i then ((4 : ℕ) • (-1 : Z3)) else 0)
    rw [h]
    congr 1
    funext j
    by_cases hj : j = i
    · subst j
      rw [if_pos rfl, if_pos rfl, ht, nsmul_eq_mul]
      norm_num
    · simp [hj]
  exact (mul_inv_eq_iff_eq_mul).mp he

private noncomputable def Coordinate.transport {K : Type u} [Group K] [TopologicalSpace K]
    {L : Type*} [Group L] [TopologicalSpace L] (F : K ≃ₜ* L)
    {H J : Subgroup L} (e : Coordinate H J) :
    Coordinate (H.comap F.toMonoidHom) (J.comap F.toMonoidHom) where
  embedding :=
    ⟨F.symm.toMonoidHom.comp e.embedding.toMonoidHom, F.symm.continuous.comp e.embedding.continuous⟩
  contains := fun _ h => e.contains h
  mem_decompose x hx := by
    obtain ⟨h, hh, a, ha⟩ := e.mem_decompose (F x) hx
    exact ⟨F.symm h, by change F (F.symm h) ∈ H; rwa [F.apply_symm_apply], a, by
      apply F.injective
      rw [map_mul]
      change F x = F (F.symm h) * F (F.symm (e.embedding a))
      rwa [F.apply_symm_apply, F.apply_symm_apply]⟩
  embedding_mem a := by
    change F (F.symm (e.embedding a)) ∈ J
    rw [F.apply_symm_apply]
    exact e.embedding_mem a
  normalizes a h hh := by
    change F ((F.symm (e.embedding a))⁻¹ * h * F.symm (e.embedding a)) ∈ H
    simpa only [map_mul, map_inv, F.apply_symm_apply] using e.normalizes a (F h) hh
  parameter x := ((e.parameter (F x)).1, F.symm (e.parameter (F x)).2)
  continuous_parameter := (continuous_fst.comp (e.continuous_parameter.comp F.continuous)).prodMk
    (F.symm.continuous.comp (continuous_snd.comp (e.continuous_parameter.comp F.continuous)))
  continuous_parameter_section := by
    have h := F.symm.continuous.comp (e.continuous_parameter_section.comp
      (continuous_fst.prodMk (F.continuous.comp continuous_snd)))
    convert h using 1
    funext y
    change F.symm (e.embedding (Multiplicative.ofAdd y.1)) * y.2 =
      F.symm (e.embedding (Multiplicative.ofAdd y.1) * F y.2)
    rw [map_mul, F.symm_apply_apply]
  parameter_fixed h hh x := by
    change Prod.map id F.symm (e.parameter (F (h * x))) = Prod.map id F.symm (e.parameter (F x))
    rw [map_mul, e.parameter_fixed (F h) (show F h ∈ H from hh)]
  parameter_shift x := by
    change Prod.map id F.symm (e.parameter (F (F.symm (e.embedding (Multiplicative.ofAdd (1 : Z3))) * x))) = _
    rw [map_mul, F.apply_symm_apply, e.parameter_shift]
    rfl
  parameter_section x := by
    change F (x * (F.symm (e.embedding (Multiplicative.ofAdd (e.parameter (F x)).1)) *
      F.symm (e.parameter (F x)).2)⁻¹) ∈ H
    simpa only [map_mul, map_inv, F.apply_symm_apply] using e.parameter_section (F x)

private lemma Coordinate.transport_embedding {K : Type u} [Group K] [TopologicalSpace K]
    {L : Type*} [Group L] [TopologicalSpace L] (F : K ≃ₜ* L)
    {H J : Subgroup L} (e : Coordinate H J) (a : B3) :
    (e.transport F).embedding a = F.symm (e.embedding a) := rfl

private noncomputable def liftedGroupEquiv : LG.{u} ≃ₜ* G3 :=
  ⟨MulEquiv.ulift, continuous_uliftDown, continuous_uliftUp⟩

end OuterGeometry

section AmbientCalculation

variable {K : Type u} [Group K] [TopologicalSpace K] [IsTopologicalGroup K]
  [CompactSpace K] [LocallyCompactSpace K] (A : TopRep.{u} ℤ K)
  (hA : DiscreteTopology A) (hc : Continuous (fun ga : K × A => A.ρ ga.1 ga.2))
  (hP : ∀ a : A, ∃ k : ℕ, 3 ^ k • a = 0)

include hA hP in
private lemma ambient_primary (H : Subgroup K) (n : ℕ) (x : AmbientH A H n) :
    ∃ k : ℕ, 3 ^ k • x = 0 := by
  obtain ⟨a, rfl⟩ := ambientClass_surjective A H n x
  obtain ⟨k, hk⟩ := resolution_primary A hA hP (n + 1) a.val
  exact ⟨k, ((map_nsmul (ambientClass A H n) (3 ^ k) a).symm.trans
    ((congrArg (ambientClass A H n) (Subtype.ext hk)).trans (map_zero _)))⟩

include hA hP in
private lemma ambient_cancel_four (H : Subgroup K) (n : ℕ) {x y : AmbientH A H n}
    (h : 4 • x = 4 • y) : x = y := by
  obtain ⟨k, hk⟩ := ambient_primary A hA hP H n (x - y)
  have h4 : 4 • (x - y) = 0 := by rw [nsmul_sub, h, sub_self]
  have hg : Nat.gcd (3 ^ k) 4 = 1 := (by decide : Nat.Coprime 3 4).pow_left k |>.gcd_eq_one
  have hzero := gcd_nsmul_eq_zero.mpr ⟨hk, h4⟩
  rw [hg, one_nsmul] at hzero
  exact sub_eq_zero.mp hzero

private lemma connecting_injective_of_fixed {H J : Subgroup K} (e : Coordinate H J) (n : ℕ)
    (h : ∀ x, rhoAmbient A H n e.gen (coordinate_normalizes_gen e) x = x) :
    Function.Injective (connecting A e hA hc hP n) := by
  intro x y he
  have h0 : connecting A e hA hc hP n (x - y) = 0 := by rw [map_sub, he, sub_self]
  obtain ⟨z, hz⟩ := (connecting_exact A e hA hc hP n _).mp h0
  rw [h, sub_self] at hz
  exact sub_eq_zero.mp hz.symm

include hA hc hP in
private lemma coordinate_vanish {H J : Subgroup K} (e : Coordinate H J) (m : ℕ)
    (h : ∀ n, m ≤ n → ∀ x : AmbientH A H (n + 1), x = 0) :
    ∀ n, m + 1 ≤ n → ∀ x : AmbientH A J (n + 1), x = 0 := by
  intro n hn x
  cases n with
  | zero => omega
  | succ n =>
    obtain ⟨y, rfl⟩ := connecting_surjective A e hA hc hP (n + 1) (h (n + 1) (by omega)) x
    rw [h n (by omega) y, map_zero]

private lemma rhoAmbient_bot_trivial (t : K) (ht : ∀ h ∈ (⊥ : Subgroup K), t⁻¹ * h * t ∈ (⊥ : Subgroup K))
    (hx : ∀ a : A, A.ρ t a = a) (x : AmbientH A (⊥ : Subgroup K) 0) :
    rhoAmbient A ⊥ 0 t ht x = x := by
  obtain ⟨a, rfl⟩ := ambient_zero_surj A x
  rw [rhoAmbient_class]
  apply congrArg (ambientClass A ⊥ 0)
  apply Subtype.ext
  change (resolutionX A 1).ρ t ((d A 0).hom a.val) = (d A 0).hom a.val
  rw [← resolution_d_rho]
  exact congrArg _ (hx a.val)

private lemma bottom_normalized (t : K) :
    ∀ h ∈ (⊥ : Subgroup K), t⁻¹ * h * t ∈ (⊥ : Subgroup K) := by
  intro h hh
  rw [show h = 1 from hh, mul_one, inv_mul_cancel]
  exact Subgroup.one_mem _

include hA hc hP in
private lemma trivial_top_class_of_coordinates {H J : Subgroup K}
    (e₁ : Coordinate (⊥ : Subgroup K) H) (e₂ : Coordinate H J)
    (e₃ : Coordinate J (⊤ : Subgroup K))
    (ha : ∀ (t : K) (a : A), A.ρ t a = a)
    (hn : ∀ h ∈ H, e₃.gen⁻¹ * h * e₃.gen ∈ H)
    (hni : ∀ h ∈ H, e₃.gen * h * e₃.gen⁻¹ ∈ H)
    (hcomm : Commute e₂.gen e₁.gen)
    (hpos : e₃.gen⁻¹ * e₁.gen = e₁.gen ^ 4 * e₃.gen⁻¹)
    (hneg : e₃.gen * e₂.gen = e₂.gen ^ 4 * e₃.gen)
    (a : A) (hne : a ≠ 0) (hk : 3 • a = 0) :
    ∃ x : AmbientH A ⊤ 3, x ≠ 0 ∧ 3 • x = 0 := by
  let D₁ := connecting A e₁ hA hc hP 0
  let D₂ := connecting A e₂ hA hc hP 1
  let D₃ := connecting A e₃ hA hc hP 2
  have hsurj₁ : Function.Surjective D₁ := connecting_surjective A e₁ hA hc hP 0 (ambient_bot_vanish A 0)
  have hv₁ := coordinate_vanish A hA hc hP e₁ 0 (fun n _ => ambient_bot_vanish A n)
  have hsurj₂ : Function.Surjective D₂ := connecting_surjective A e₂ hA hc hP 1 (hv₁ 1 (by decide))
  have hinj₁ : Function.Injective D₁ := connecting_injective_of_fixed A hA hc hP e₁ 0
    (rhoAmbient_bot_trivial A e₁.gen _ (ha e₁.gen))
  have hinj₂ : Function.Injective D₂ := by
    apply connecting_injective_of_fixed A hA hc hP e₂ 1
    intro x
    obtain ⟨y, rfl⟩ := hsurj₁ x
    have he := connecting_twist A e₁ hA hc hP e₂.gen (bottom_normalized e₂.gen)
      (coordinate_normalizes_gen e₂) 1 (by simpa only [pow_one] using hcomm.eq) 0 y
    rw [rhoAmbient_bot_trivial A _ _ (ha e₂.gen), one_nsmul] at he
    exact he.symm
  have ht (x : AmbientH A H 1) :
      4 • rhoAmbient A H 1 e₃.gen⁻¹ (by simpa only [inv_inv] using hni) x = x := by
    obtain ⟨y, rfl⟩ := hsurj₁ x
    have he := connecting_twist A e₁ hA hc hP e₃.gen⁻¹ (bottom_normalized _)
      (by simpa only [inv_inv] using hni) 4 hpos 0 y
    rw [rhoAmbient_bot_trivial A _ _ (ha _)] at he
    exact he.symm
  have ht' (x : AmbientH A H 1) :
      rhoAmbient A H 1 e₃.gen hn x = 4 • x := by
    have he := congrArg (rhoAmbient A H 1 e₃.gen hn) (ht x)
    rw [map_nsmul, rhoAmbient_mul A H 1 e₃.gen e₃.gen⁻¹ _ _
      (by simpa only [mul_inv_cancel, inv_one, one_mul, mul_one] using fun h (hh : h ∈ H) => hh)] at he
    have he' : 4 • rhoAmbient A H 1 1 (by simpa using fun h (hh : h ∈ H) => hh) x =
        rhoAmbient A H 1 e₃.gen hn x := by simpa only [mul_inv_cancel] using he
    rw [rhoAmbient_one A H 1] at he'
    exact he'.symm
  have hinj₃ : Function.Injective D₃ := by
    apply connecting_injective_of_fixed A hA hc hP e₃ 2
    intro x
    obtain ⟨y, rfl⟩ := hsurj₂ x
    have he := connecting_twist A e₂ hA hc hP e₃.gen hn
      (coordinate_normalizes_gen e₃) 4 hneg 1 y
    rw [ht', map_nsmul] at he
    exact ambient_cancel_four A hA hP J 2 he.symm
  let a' : FixedGroup A (⊥ : Subgroup K) 0 := ⟨a, by
    intro g hg
    exact ha g a⟩
  let f := ambientClass A ⊥ 0 (ambient_zero_in A a')
  have hf : f ≠ 0 := by
    intro hz
    have he := ambient_zero_in_injective A (a₁ := a') (a₂ := 0)
    apply hne
    have he' := he (hz.trans ((congrArg (ambientClass A ⊥ 0) (Subtype.ext (map_zero _))).trans (map_zero _)).symm)
    exact congrArg (fun x : FixedGroup A (⊥ : Subgroup K) 0 => x.val) he' 
  have hfk : 3 • f = 0 := by
    dsimp only [f]
    rw [← map_nsmul]
    apply (ambientClass_zero_iff_zero A _ _).mpr
    apply Subtype.ext
    change 3 • (d A 0).hom a = 0
    rw [← map_nsmul, hk, map_zero]
  refine ⟨D₃ (D₂ (D₁ f)), ?_, ?_⟩
  · exact fun hz => hf ((hinj₃.comp (hinj₂.comp hinj₁))
      (hz.trans ((D₃.comp (D₂.comp D₁)).map_zero).symm))
  · rw [← map_nsmul, ← map_nsmul, ← map_nsmul, hfk, map_zero, map_zero, map_zero]

end AmbientCalculation

section QuotientCalculation

variable {K : Type u} [Group K] [TopologicalSpace K] [IsTopologicalGroup K]
  [CompactSpace K] [LocallyCompactSpace K] (A : TopRep.{u} ℤ K)

private def botCoefficient : A →+ AmbientH A (⊥ : Subgroup K) 0 where
  toFun a := ambientClass A ⊥ 0 (ambient_zero_in A ⟨a, by
    intro g hg
    rw [show g = 1 from hg, map_one]
    rfl⟩)
  map_zero' := (congrArg (ambientClass A ⊥ 0) (Subtype.ext (map_zero _))).trans (map_zero _)
  map_add' x y := by
    rw [← map_add]
    exact congrArg (ambientClass A ⊥ 0) (Subtype.ext (map_add _ _ _))

private lemma botCoefficient_surj : Function.Surjective (botCoefficient A) := by
  intro x
  obtain ⟨a, rfl⟩ := ambient_zero_surj A x
  exact ⟨a.val, rfl⟩

private lemma botCoefficient_rho (t : K) (a : A)
    (ht : ∀ h ∈ (⊥ : Subgroup K), t⁻¹ * h * t ∈ (⊥ : Subgroup K)) :
    botCoefficient A (A.ρ t a) = rhoAmbient A ⊥ 0 t ht (botCoefficient A a) := by
  change ambientClass A ⊥ 0 _ = rhoAmbient A ⊥ 0 t ht (ambientClass A ⊥ 0 _)
  rw [rhoAmbient_class]
  apply congrArg (ambientClass A ⊥ 0)
  apply Subtype.ext
  exact resolution_d_rho A 0 t a

private lemma rhoAmbient_inv_left (H : Subgroup K) (n : ℕ) (t : K)
    (ht : ∀ h ∈ H, t⁻¹ * h * t ∈ H)
    (hti : ∀ h ∈ H, (t⁻¹)⁻¹ * h * t⁻¹ ∈ H) (x : AmbientH A H n) :
    rhoAmbient A H n t ht (rhoAmbient A H n t⁻¹ hti x) = x := by
  rw [rhoAmbient_mul A H n t t⁻¹ ht hti
    (by intro h hh; simpa only [mul_inv_cancel, inv_one, one_mul, mul_one] using hh)]
  have he : (rhoAmbient A H n 1 (by intro h hh; simpa using hh)) x = x :=
    rhoAmbient_one A H n _ x
  simpa only [mul_inv_cancel] using he

private lemma connecting_twist_inv {H J : Subgroup K} (e : Coordinate H J)
    (hA : DiscreteTopology A) (hc : Continuous (fun ga : K × A => A.ρ ga.1 ga.2))
    (hP : ∀ a : A, ∃ k : ℕ, 3 ^ k • a = 0) (S : K)
    (hH : ∀ h ∈ H, S⁻¹ * h * S ∈ H) (hJ : ∀ h ∈ J, S⁻¹ * h * S ∈ J)
    (hHi : ∀ h ∈ H, (S⁻¹)⁻¹ * h * S⁻¹ ∈ H)
    (hJi : ∀ h ∈ J, (S⁻¹)⁻¹ * h * S⁻¹ ∈ J)
    (hconj : S⁻¹ * e.gen = e.gen ^ 4 * S⁻¹) (n : ℕ) (x : AmbientH A H n) :
    connecting A e hA hc hP n (4 • rhoAmbient A H n S hH x) =
      rhoAmbient A J (n + 1) S hJ (connecting A e hA hc hP n x) := by
  have he := connecting_twist A e hA hc hP S⁻¹ hHi hJi 4 hconj n (rhoAmbient A H n S hH x)
  have hin : rhoAmbient A H n S⁻¹ hHi (rhoAmbient A H n S hH x) = x := by
    simpa only [inv_inv] using rhoAmbient_inv_left A H n S⁻¹ hHi (by simpa only [inv_inv] using hH) x
  rw [hin] at he
  have ee := congrArg (rhoAmbient A J (n + 1) S hJ) he
  rw [map_nsmul, rhoAmbient_inv_left A J (n + 1) S hJ hJi, ← map_nsmul] at ee
  exact ee.symm

private lemma quotient_torsion_calc {H : Subgroup K}
    (e₁ : Coordinate (⊥ : Subgroup K) H) (e₂ : Coordinate H (⊤ : Subgroup K))
    (hA : DiscreteTopology A) (hc : Continuous (fun ga : K × A => A.ρ ga.1 ga.2))
    (hP : ∀ a : A, ∃ k : ℕ, 3 ^ k • a = 0)
    (hHi : ∀ h ∈ H, (e₂.gen⁻¹)⁻¹ * h * e₂.gen⁻¹ ∈ H)
    (hconj : e₂.gen⁻¹ * e₁.gen = e₁.gen ^ 4 * e₂.gen⁻¹) :
    (∀ n, 2 ≤ n → ∀ x : AmbientH A ⊤ (n + 1), x = 0) ∧
    ((∀ a : A, ∃ b : A, 4 • A.ρ e₂.gen b - b = a) →
      ∀ x : AmbientH A ⊤ 2, x = 0) := by
  have hv₁ := coordinate_vanish A hA hc hP e₁ 0 (fun n _ => ambient_bot_vanish A n)
  refine ⟨coordinate_vanish A hA hc hP e₂ 1 hv₁, ?_⟩
  intro hdiv z
  obtain ⟨x, rfl⟩ := connecting_surjective A e₂ hA hc hP 1 (hv₁ 1 (by decide)) z
  obtain ⟨y, rfl⟩ := connecting_surjective A e₁ hA hc hP 0 (ambient_bot_vanish A 0) x
  obtain ⟨a, rfl⟩ := botCoefficient_surj A y
  obtain ⟨b, hb⟩ := hdiv a
  apply (connecting_exact A e₂ hA hc hP 1 _).mpr
  refine ⟨connecting A e₁ hA hc hP 0 (botCoefficient A b), ?_⟩
  rw [← connecting_twist_inv A e₁ hA hc hP e₂.gen
      (bottom_normalized _) (coordinate_normalizes_gen e₂) (bottom_normalized _) hHi hconj,
    ← map_sub, ← botCoefficient_rho, ← map_nsmul, ← map_sub, hb]

private lemma twisted_diff_of_period (t : K) (a : A) (m : ℕ)
    (b : A) (hb : A.ρ (t ^ m) b = b) (hm : (4 ^ m - 1) • b = a) :
    ∃ c : A, 4 • A.ρ t c - c = a := by
  let f (i : ℕ) : A := 4 ^ i • A.ρ (t ^ i) b
  let c := ∑ i ∈ Finset.range m, f i
  have hstep (i : ℕ) : 4 • A.ρ t (f i) = f (i + 1) := by
    dsimp only [f]
    rw [map_nsmul, ← mul_nsmul]
    rw [Nat.mul_comm (4 ^ i) 4]
    change (4 * 4 ^ i) • ((resolutionX A 0).ρ t ((resolutionX A 0).ρ (t ^ i) b)) =
      4 ^ (i + 1) • ((resolutionX A 0).ρ (t ^ (i + 1))) b
    rw [resolution_rho_mul, pow_succ' t, pow_succ' (4 : ℕ)]
  refine ⟨c, ?_⟩
  dsimp only [c]
  rw [map_sum, Finset.smul_sum, ← Finset.sum_sub_distrib]
  simp only [hstep, Finset.sum_range_sub f]
  have hm' : 1 ≤ 4 ^ m := Nat.succ_le_of_lt (pow_pos (by decide : 0 < (4 : ℕ)) _)
  dsimp only [f]
  rw [hb, pow_zero, pow_zero, one_nsmul, map_one]
  change 4 ^ m • b - b = a
  simpa only [sub_eq_add_neg, one_nsmul] using (sub_nsmul b hm').symm.trans hm

end QuotientCalculation

private def Coordinate.relabel {K : Type*} [Group K] [TopologicalSpace K]
    {H J H' J' : Subgroup K} (e : Coordinate H J) (h : H = H') (j : J = J') :
    Coordinate H' J' :=
  h ▸ j ▸ e

private lemma Coordinate.relabel_gen {K : Type*} [Group K] [TopologicalSpace K]
    {H J H' J' : Subgroup K} (e : Coordinate H J) (h : H = H') (j : J = J') :
    (e.relabel h j).gen = e.gen := by
  subst H'
  subst J'
  rfl

private lemma Coordinate.map_transport_gen {K L : Type*}
    [Group K] [TopologicalSpace K] [Group L] [TopologicalSpace L]
    (F : K ≃ₜ* L) {H J : Subgroup L} (e : Coordinate H J) :
    F (e.transport F).gen = e.gen := F.apply_symm_apply _

private lemma comap_bot_equiv {K L : Type*} [Group K] [TopologicalSpace K]
    [Group L] [TopologicalSpace L] (F : K ≃ₜ* L) :
    (⊥ : Subgroup L).comap F.toMonoidHom = ⊥ := by
  ext x
  change F x = 1 ↔ x = 1
  rw [← map_one F, F.injective.eq_iff]

private lemma split_trivial_top (A : TopRep.{u} ℤ LG.{u})
    (hA : DiscreteTopology A) (hc : Continuous (fun ga : LG.{u} × A => A.ρ ga.1 ga.2))
    (hP : ∀ a : A, ∃ k : ℕ, 3 ^ k • a = 0)
    (ha : ∀ (t : LG.{u}) (a : A), A.ρ t a = a)
    (a : A) (hne : a ≠ 0) (hk : 3 • a = 0) :
    ∃ x : AmbientH A ⊤ 3, x ≠ 0 ∧ 3 • x = 0 := by
  classical
  let F : LG.{u} ≃ₜ* G3 := liftedGroupEquiv
  let T : Set Bool := insert false ∅
  let H := (leftSupport weights T).comap F.toMonoidHom
  let J := (leftSupport weights Set.univ).comap F.toMonoidHom
  have hbot : (leftSupport weights ∅).comap F.toMonoidHom = ⊥ := by
    rw [leftSupport_empty, comap_bot_equiv]
  have huniv : insert true T = Set.univ := by
    ext i
    cases i <;> simp [T]
  have hj : (leftSupport weights (insert true T)).comap F.toMonoidHom = J := by
    rw [huniv]
  let e₁ : Coordinate (⊥ : Subgroup LG.{u}) H :=
    ((supportCoordinate weights ∅ false (by simp)).transport F).relabel hbot rfl
  let e₂ : Coordinate H J :=
    ((supportCoordinate weights T true (by simp [T])).transport F).relabel rfl hj
  let e₃ : Coordinate J (⊤ : Subgroup LG.{u}) :=
    ((outerCoordinate weights).transport F).relabel rfl (Subgroup.comap_top F.toMonoidHom)
  have h₁ : F e₁.gen = oneCoord weights false (Multiplicative.ofAdd (-1 : Z3)) := by
    dsimp only [e₁]
    rw [Coordinate.relabel_gen, Coordinate.map_transport_gen]
    rfl
  have h₂ : F e₂.gen = oneCoord weights true (Multiplicative.ofAdd (-1 : Z3)) := by
    dsimp only [e₂]
    rw [Coordinate.relabel_gen, Coordinate.map_transport_gen]
    rfl
  have h₃ : F e₃.gen = rightOnly weights (Multiplicative.ofAdd (-1 : Z3)) := by
    dsimp only [e₃]
    rw [Coordinate.relabel_gen, Coordinate.map_transport_gen]
    rfl
  have h₃i : F e₃.gen⁻¹ = rightOnly weights (Multiplicative.ofAdd (1 : Z3)) := by
    rw [map_inv, h₃, ← map_inv]
    congr 1
  apply trivial_top_class_of_coordinates A hA hc hP e₁ e₂ e₃ ha _ _ _ _ _ a hne hk
  · intro h hh
    change F (e₃.gen⁻¹ * h * e₃.gen) ∈ leftSupport weights T
    rw [map_mul, map_mul, map_inv, h₃]
    exact right_normalizes_support weights T _ (F h) hh
  · intro h hh
    change F (e₃.gen * h * e₃.gen⁻¹) ∈ leftSupport weights T
    rw [map_mul, map_mul, h₃i, h₃]
    have hin : (Multiplicative.ofAdd (1 : Z3))⁻¹ = Multiplicative.ofAdd (-1 : Z3) := rfl
    have hn := right_normalizes_support weights T (Multiplicative.ofAdd (1 : Z3)) (F h) hh
    rwa [← map_inv, hin] at hn
  · show e₂.gen * e₁.gen = e₁.gen * e₂.gen
    apply F.injective
    rw [map_mul, map_mul, h₁, h₂]
    exact oneCoord_comm_left weights true _ _
  · apply F.injective
    rw [map_mul, map_mul, map_pow, h₃i, h₁]
    apply conjugate_oneCoord
    change chi ((1 : Z3) * 1) = 4
    rw [one_mul, chi_one]
  · apply F.injective
    rw [map_mul, map_mul, map_pow, h₃, h₂]
    apply conjugate_oneCoord
    change chi ((-1 : Z3) * -1) = 4
    rw [neg_mul_neg, one_mul, chi_one]

private noncomputable def quotientGenerator : LG.{u} ⧸ H3.{u} :=
  quotientEquiv.symm (rightOnly (fun _ : Unit => (1 : Z3)) (Multiplicative.ofAdd (-1 : Z3)))

private lemma quotient_torsion_top (A : TopRep.{u} ℤ (LG.{u} ⧸ H3.{u}))
    (hA : DiscreteTopology A)
    (hc : Continuous (fun ga : (LG.{u} ⧸ H3.{u}) × A => A.ρ ga.1 ga.2))
    (hP : ∀ a : A, ∃ k : ℕ, 3 ^ k • a = 0) :
    (∀ n, 2 ≤ n → ∀ x : AmbientH A ⊤ (n + 1), x = 0) ∧
    ((∀ a : A, ∃ b : A, 4 • A.ρ quotientGenerator b - b = a) →
      ∀ x : AmbientH A ⊤ 2, x = 0) := by
  classical
  let K := LG.{u} ⧸ H3.{u}
  let F : K ≃ₜ* Q3 := quotientEquiv
  let w : Unit → Z3 := fun _ => 1
  let H := (leftSupport w Set.univ).comap F.toMonoidHom
  have hbot : (leftSupport w ∅).comap F.toMonoidHom = ⊥ := by
    rw [leftSupport_empty, comap_bot_equiv]
  have huniv : insert () (∅ : Set Unit) = Set.univ := by
    ext i
    cases i
    simp
  have hj : (leftSupport w (insert () ∅)).comap F.toMonoidHom = H := by rw [huniv]
  let e₁ : Coordinate (⊥ : Subgroup K) H :=
    ((supportCoordinate w ∅ () (by simp)).transport F).relabel hbot hj
  let e₂ : Coordinate H (⊤ : Subgroup K) :=
    ((outerCoordinate w).transport F).relabel rfl (Subgroup.comap_top F.toMonoidHom)
  have h₁ : F e₁.gen = oneCoord w () (Multiplicative.ofAdd (-1 : Z3)) := by
    dsimp only [e₁]
    rw [Coordinate.relabel_gen, Coordinate.map_transport_gen]
    rfl
  have h₂' : e₂.gen = quotientGenerator.{u} := by
    dsimp only [e₂]
    rw [Coordinate.relabel_gen]
    rfl
  have h₂ : F e₂.gen = rightOnly w (Multiplicative.ofAdd (-1 : Z3)) := by
    dsimp only [e₂]
    rw [Coordinate.relabel_gen, Coordinate.map_transport_gen]
    rfl
  have h₂i : F e₂.gen⁻¹ = rightOnly w (Multiplicative.ofAdd (1 : Z3)) := by
    rw [map_inv, h₂, ← map_inv]
    congr 1
  rw [← h₂']
  apply quotient_torsion_calc A e₁ e₂ hA hc hP
  · intro h hh
    change F ((e₂.gen⁻¹)⁻¹ * h * e₂.gen⁻¹) ∈ leftSupport w Set.univ
    rw [map_mul, map_mul, map_inv, h₂i]
    exact right_normalizes_support w Set.univ _ (F h) hh
  · apply F.injective
    rw [map_mul, map_mul, map_pow, h₂i, h₁]
    apply conjugate_oneCoord
    change chi ((1 : Z3) * 1) = 4
    rw [one_mul, chi_one]

section Coefficients

variable {K : Type u} [Group K] [TopologicalSpace K] [IsTopologicalGroup K]
  [CompactSpace K] [LocallyCompactSpace K]
  {A B D : TopRep.{u} ℤ K}

private abbrev coeffR (f : A ⟶ B) (n : ℕ) :=
  (ContinuousCohomology.resolutionMap (ContinuousMonoidHom.id K) (X := A) f n).hom

private lemma coeffR_eval (f : A ⟶ B) (n : ℕ) (a : resolutionX A (n + 1)) (x : K) :
    coeffR f (n + 1) a x = coeffR f n (a x) := rfl

private lemma coeffR_d (f : A ⟶ B) (n : ℕ) (a : resolutionX A n) :
    coeffR f (n + 1) ((d A n).hom a) = (d B n).hom (coeffR f n a) :=
  (congrArg (fun m : res (ContinuousMonoidHom.id K : K →ₜ* K) (resolutionX A n) ⟶
      resolutionX B (n + 1) => m.hom a)
    (ContinuousCohomology.resolutionMap_comp_d (ContinuousMonoidHom.id K) (X := A) f n)).symm

private lemma coeffR_rho (f : A ⟶ B) (n : ℕ) (a : resolutionX A n) (g : K) :
    coeffR f n ((resolutionX A n).ρ g a) = (resolutionX B n).ρ g (coeffR f n a) :=
  by
    letI : Module ℤ (resolutionX A n) := (resolutionX A n).hV2
    letI : Module ℤ (resolutionX B n) := (resolutionX B n).hV2
    exact (coeffR f n).isIntertwining g a

private lemma coeffR_surj (f : A ⟶ B) (hB : DiscreteTopology B)
    (hf : Function.Surjective f.hom) (n : ℕ) : Function.Surjective (coeffR f n) := by
  induction n with
  | zero => exact hf
  | succ n ih =>
    letI := resolution_discrete B hB n
    intro b
    let F : C(K, (resolutionX B n).V) := b
    let g : C(K, (resolutionX A n).V) := ⟨ih.hasRightInverse.choose ∘ F,
      (continuous_of_discreteTopology (f := ih.hasRightInverse.choose)).comp F.continuous⟩
    exact ⟨g, ContinuousMap.ext fun x => ih.hasRightInverse.choose_spec (F x)⟩

private lemma coeffR_inj (f : A ⟶ B) (hf : Function.Injective f.hom) (n : ℕ) :
    Function.Injective (coeffR f n) := by
  induction n with
  | zero => exact hf
  | succ n ih =>
    intro a a' h
    apply ContinuousMap.ext
    intro x
    exact ih (congrArg (fun v : C(K, (resolutionX B n).V) => v x) h)

private lemma coeffR_exact (f : A ⟶ B) (g : B ⟶ D) (hB : DiscreteTopology B)
    (he : ∀ y : B, g.hom y = 0 ↔ ∃ x : A, f.hom x = y) (n : ℕ) (y : resolutionX B n) :
    coeffR g n y = 0 ↔ ∃ x : resolutionX A n, coeffR f n x = y := by
  induction n with
  | zero => exact he y
  | succ n ih =>
    letI := resolution_discrete B hB n
    constructor
    · intro h
      let T := {b : resolutionX B n // coeffR g n b = 0}
      let F : T → resolutionX A n := fun b => ((ih b.val).mp b.property).choose
      let Y : C(K, (resolutionX B n).V) := y
      have hY (x : K) : coeffR g n (Y x) = 0 :=
        congrArg (fun v : C(K, (resolutionX D n).V) => v x) h
      refine ⟨(⟨fun x => F ⟨Y x, hY x⟩, (continuous_of_discreteTopology (f := F)).comp
        (Y.continuous.subtype_mk hY)⟩ : C(K, (resolutionX A n).V)), ?_⟩
      exact ContinuousMap.ext fun x => ((ih (Y x)).mp (hY x)).choose_spec
    · rintro ⟨x, rfl⟩
      apply ContinuousMap.ext
      intro t
      change coeffR g n (coeffR f n (x t)) = 0
      exact (ih _).mpr ⟨_, rfl⟩

private lemma coeff_fixed (f : A ⟶ B) (n : ℕ) {a : resolutionX A n}
    (ha : Fixed A (⊤ : Subgroup K) a) : Fixed B (⊤ : Subgroup K) (coeffR f n a) := by
  intro g hg
  rw [← coeffR_rho, ha g hg]

private lemma coeff_fixed_back (f : A ⟶ B) (hf : Function.Injective f.hom)
    (n : ℕ) {a : resolutionX A n}
    (ha : Fixed B (⊤ : Subgroup K) (coeffR f n a)) : Fixed A (⊤ : Subgroup K) a := by
  intro g hg
  apply coeffR_inj f hf n
  rw [coeffR_rho, ha g hg]

private lemma coeff_fixed_surj (f : A ⟶ B) (hf : Function.Surjective f.hom)
    (hB : DiscreteTopology B) (hcA : Continuous (fun ga : K × A => A.ρ ga.1 ga.2))
    (n : ℕ) (b : FixedGroup B ⊤ (n + 1)) :
    ∃ a : FixedGroup A ⊤ (n + 1), coeffR f (n + 1) a.val = b.val := by
  obtain ⟨v, hv⟩ := coeffR_surj f hB hf n (b.val 1)
  let a : C(K, (resolutionX A n).V) := ⟨fun x => (resolutionX A n).ρ x v,
    (resolution_continuous_action A hcA n).comp (continuous_id.prodMk continuous_const)⟩
  refine ⟨⟨a, ?_⟩, ?_⟩
  · intro g _
    apply ContinuousMap.ext
    intro x
    change (resolutionX A n).ρ g ((resolutionX A n).ρ (g⁻¹ * x) v) = (resolutionX A n).ρ x v
    rw [resolution_rho_mul, ← mul_assoc, mul_inv_cancel, one_mul]
  · apply ContinuousMap.ext
    intro x
    change coeffR f n ((resolutionX A n).ρ x v) = b.val x
    rw [coeffR_rho, hv]
    have h := congrArg (fun z : C(K, (resolutionX B n).V) => z x)
      (b.property x (Subgroup.mem_top x))
    change (resolutionX B n).ρ x (b.val (x⁻¹ * x)) = b.val x at h
    rwa [inv_mul_cancel] at h

private def coeffCycle (f : A ⟶ B) (n : ℕ) : CycleGroup A ⊤ n →+ CycleGroup B ⊤ n where
  toFun a := ⟨coeffR f (n + 1) a.val, coeff_fixed f _ a.property.1, by
    rw [← coeffR_d, a.property.2, map_zero]⟩
  map_zero' := Subtype.ext (map_zero _)
  map_add' _ _ := Subtype.ext (map_add _ _ _)

private def coeffAmbient (f : A ⟶ B) (n : ℕ) : AmbientH A ⊤ n →+ AmbientH B ⊤ n :=
  QuotientAddGroup.lift _ ((ambientClass B ⊤ n).comp (coeffCycle f n)) (by
    cases n with
    | zero => exact bot_le
    | succ n =>
      rintro _ ⟨b, rfl⟩
      change ambientClass B ⊤ (n + 1) (coeffCycle f (n + 1) (boundaryMap A ⊤ n b)) = 0
      apply (ambientClass_zero_iff B ⊤ n _).mpr
      exact ⟨⟨coeffR f (n + 1) b.val, coeff_fixed f _ b.property⟩, (coeffR_d f _ _).symm⟩)

private lemma coeffAmbient_class (f : A ⟶ B) (n : ℕ) (a : CycleGroup A ⊤ n) :
    coeffAmbient f n (ambientClass A ⊤ n a) =
      ambientClass B ⊤ n (coeffCycle f n a) := rfl

end Coefficients

section CoeffExact

variable {K : Type u} [Group K] [TopologicalSpace K] [IsTopologicalGroup K]
  [CompactSpace K] [LocallyCompactSpace K]
  {A B D : TopRep.{u} ℤ K} (f : A ⟶ B) (g : B ⟶ D)
  (hB : DiscreteTopology B) (hD : DiscreteTopology D)
  (hcB : Continuous (fun ga : K × B => B.ρ ga.1 ga.2))
  (hf : Function.Injective f.hom) (hg : Function.Surjective g.hom)
  (he : ∀ y : B, g.hom y = 0 ↔ ∃ x : A, f.hom x = y)

include hB hf he in
private lemma coeff_fixed_exact (n : ℕ) (y : FixedGroup B ⊤ n)
    (hy : coeffR g n y.val = 0) :
    ∃ x : FixedGroup A ⊤ n, coeffR f n x.val = y.val := by
  obtain ⟨x, hx⟩ := (coeffR_exact f g hB he n y.val).mp hy
  refine ⟨⟨x, coeff_fixed_back f hf n ?_⟩, hx⟩
  rw [hx]
  exact y.property

include hB he in
private lemma coeffR_seq_zero (n : ℕ) (x : resolutionX A n) :
    coeffR g n (coeffR f n x) = 0 :=
  (coeffR_exact f g hB he n _).mpr ⟨_, rfl⟩

set_option maxHeartbeats 1200000 in
include hB hD hcB hf hg he in
private lemma coeff_middle_injective (n : ℕ) (hv : ∀ x : AmbientH A ⊤ (n + 1), x = 0) :
    Function.Injective (coeffAmbient g (n + 1)) := by
  intro x y hxy
  apply sub_eq_zero.mp
  have hz : coeffAmbient g (n + 1) (x - y) = 0 := by rw [map_sub, hxy, sub_self]
  obtain ⟨z, e⟩ := ambientClass_surjective B ⊤ (n + 1) (x - y)
  rw [← e, coeffAmbient_class, ambientClass_zero_iff] at hz
  obtain ⟨b, hb⟩ := hz
  obtain ⟨b', hb'⟩ := coeff_fixed_surj g hg hD hcB n b
  let z' : FixedGroup B ⊤ (n + 2) :=
    ⟨z.val - (d B (n + 1)).hom b'.val, fixed_sub B z.property.1 (fixed_d B b'.property)⟩
  obtain ⟨a, ha⟩ := coeff_fixed_exact f g hB hf he (n + 2) z' (by
    change coeffR g (n + 2) (z.val - (d B (n + 1)).hom b'.val) = 0
    rw [map_sub, coeffR_d, hb']
    exact sub_eq_zero.mpr hb.symm)
  have hca : (d A (n + 2)).hom a.val = 0 := by
    apply coeffR_inj f hf (n + 3)
    rw [coeffR_d, ha, map_zero]
    change (d B (n + 2)).hom (z.val - (d B (n + 1)).hom b'.val) = 0
    rw [map_sub, z.property.2, resolution_dd, sub_self]
  obtain ⟨c, hca'⟩ := (ambientClass_zero_iff A ⊤ n
    ⟨a.val, a.property, hca⟩).mp (hv _)
  rw [← e, ambientClass_zero_iff]
  refine ⟨⟨coeffR f (n + 1) c.val + b'.val, (FixedGroup B ⊤ (n + 1)).add_mem
    (coeff_fixed f _ c.property) b'.property⟩, ?_⟩
  change (d B (n + 1)).hom (coeffR f (n + 1) c.val + b'.val) = z.val
  rw [map_add, ← coeffR_d, hca', ha]
  exact sub_add_cancel _ _

set_option maxHeartbeats 4000000 in
include hB hD hcB hf hg he in
private lemma coeff_first_injective (n : ℕ) (hv : ∀ x : AmbientH D ⊤ (n + 1), x = 0) :
    Function.Injective (coeffAmbient f (n + 2)) := by
  intro x y hxy
  apply sub_eq_zero.mp
  have hz : coeffAmbient f (n + 2) (x - y) = 0 := by rw [map_sub, hxy, sub_self]
  obtain ⟨z, e⟩ := ambientClass_surjective A ⊤ (n + 2) (x - y)
  rw [← e, coeffAmbient_class, ambientClass_zero_iff] at hz
  obtain ⟨b, hb⟩ := hz
  let bD : CycleGroup D ⊤ (n + 1) := ⟨coeffR g (n + 2) b.val,
    coeff_fixed g _ b.property, by
      change (d B (n + 2)).hom b.val = coeffR f (n + 3) z.val at hb
      rw [← coeffR_d, hb, coeffR_seq_zero f g hB he]⟩
  obtain ⟨c, hc⟩ := (ambientClass_zero_iff D ⊤ n bD).mp (hv _)
  obtain ⟨c', hc'⟩ := coeff_fixed_surj g hg hD hcB n c
  let b' : FixedGroup B ⊤ (n + 2) :=
    ⟨b.val - (d B (n + 1)).hom c'.val, fixed_sub B b.property (fixed_d B c'.property)⟩
  obtain ⟨a, ha⟩ := coeff_fixed_exact f g hB hf he (n + 2) b' (by
    change coeffR g (n + 2) (b.val - (d B (n + 1)).hom c'.val) = 0
    rw [map_sub, coeffR_d, hc']
    exact sub_eq_zero.mpr hc.symm)
  rw [← e, ambientClass_zero_iff]
  refine ⟨a, ?_⟩
  apply coeffR_inj f hf (n + 3)
  rw [coeffR_d, ha]
  change (d B (n + 2)).hom (b.val - (d B (n + 1)).hom c'.val) = _
  rw [map_sub, resolution_dd, sub_zero]
  exact hb

set_option maxHeartbeats 1200000 in
include hB hD hcB hf hg he in
private lemma coeff_raise_class (n p : ℕ) (hv : ∀ x : AmbientH B ⊤ (n + 2), x = 0)
    (h : ∃ x : AmbientH D ⊤ (n + 2), x ≠ 0 ∧ p • x = 0) :
    ∃ x : AmbientH A ⊤ (n + 3), x ≠ 0 ∧ p • x = 0 := by
  obtain ⟨x, hx, hk⟩ := h
  obtain ⟨z, rfl⟩ := ambientClass_surjective D ⊤ (n + 2) x
  obtain ⟨b, hb⟩ := coeff_fixed_surj g hg hD hcB (n + 2)
    (⟨z.val, z.property.1⟩ : FixedGroup D ⊤ (n + 3))
  obtain ⟨a, ha⟩ := coeff_fixed_exact f g hB hf he (n + 4)
    (⟨(d B (n + 3)).hom b.val, fixed_d B b.property⟩ : FixedGroup B ⊤ (n + 4)) (by
      change coeffR g (n + 4) ((d B (n + 3)).hom b.val) = 0
      rw [coeffR_d, hb, z.property.2])
  have hca : (d A (n + 4)).hom a.val = 0 := by
    apply coeffR_inj f hf (n + 5)
    rw [coeffR_d, ha, map_zero]
    exact resolution_dd B (n + 3) b.val
  let F : CycleGroup A ⊤ (n + 3) := ⟨a.val, a.property, hca⟩
  refine ⟨ambientClass A ⊤ (n + 3) F, ?_, ?_⟩
  · intro hz
    obtain ⟨v, hv'⟩ := (ambientClass_zero_iff A ⊤ (n + 2) F).mp hz
    let b' : CycleGroup B ⊤ (n + 2) :=
      ⟨b.val - coeffR f (n + 3) v.val, fixed_sub B b.property (coeff_fixed f _ v.property), by
        rw [map_sub, ← coeffR_d, hv', ha, sub_self]⟩
    obtain ⟨c, hc⟩ := (ambientClass_zero_iff B ⊤ (n + 1) b').mp (hv _)
    apply hx
    apply (ambientClass_zero_iff D ⊤ (n + 1) z).mpr
    refine ⟨⟨coeffR g (n + 2) c.val, coeff_fixed g _ c.property⟩, ?_⟩
    change (d D (n + 2)).hom (coeffR g (n + 2) c.val) = z.val
    rw [← coeffR_d, hc]
    change coeffR g (n + 3) (b.val - coeffR f (n + 3) v.val) = z.val
    rw [map_sub, hb, coeffR_seq_zero f g hB he, sub_zero]
  · rw [← map_nsmul] at hk ⊢
    obtain ⟨w, hw⟩ := (ambientClass_zero_iff D ⊤ (n + 1) (p • z)).mp hk
    obtain ⟨w', hw'⟩ := coeff_fixed_surj g hg hD hcB (n + 1) w
    let c : FixedGroup B ⊤ (n + 3) :=
      ⟨p • b.val - (d B (n + 2)).hom w'.val,
        fixed_sub B (fixed_nsmul B b.property p) (fixed_d B w'.property)⟩
    obtain ⟨v, hv'⟩ := coeff_fixed_exact f g hB hf he _ c (by
      change coeffR g (n + 3) (p • b.val - (d B (n + 2)).hom w'.val) = 0
      rw [map_sub, map_nsmul, coeffR_d, hb, hw', hw]
      change p • z.val - p • z.val = 0
      exact sub_self _)
    apply (ambientClass_zero_iff A ⊤ (n + 2) (p • F)).mpr
    refine ⟨v, coeffR_inj f hf (n + 4) ?_⟩
    change coeffR f (n + 4) ((d A (n + 3)).hom v.val) = coeffR f (n + 4) (p • a.val)
    rw [coeffR_d, hv', map_nsmul, ha]
    change (d B (n + 3)).hom (p • b.val - (d B (n + 2)).hom w'.val) =
      p • (d B (n + 3)).hom b.val
    rw [map_sub, map_nsmul, resolution_dd, sub_zero]

end CoeffExact

private lemma top_homology_surjective (C : CochainComplex (TopModuleCat.{u} ℤ) ℕ)
    (n : ℕ) : Function.Surjective (C.homologyπ (n + 1)).hom := by
  let φ := C.toCycles n (n + 1)
  let H := C.homologyIsCokernel n (n + 1) (by simp)
  let L := TopModuleCat.isColimitCoker φ
  let e : C.homology (n + 1) ≅ TopModuleCat.coker φ := H.coconePointUniqueUpToIso L
  have he : C.homologyπ (n + 1) ≫ e.hom = TopModuleCat.cokerπ φ :=
    Limits.IsColimit.comp_coconePointUniqueUpToIso_hom H L Limits.WalkingParallelPair.one
  intro x
  obtain ⟨y, hy⟩ := TopModuleCat.cokerπ_surjective φ (e.hom x)
  refine ⟨y, (ConcreteCategory.bijective_of_isIso e.hom).1 ?_⟩
  exact (ConcreteCategory.congr_hom he y).trans hy

private lemma top_cycles_injective (C : CochainComplex (TopModuleCat.{u} ℤ) ℕ)
    (n : ℕ) : Function.Injective (C.iCycles n).hom := by
  let φ := C.d n (n + 1)
  let H := TopModuleCat.isLimitKer φ
  let L := C.cyclesIsKernel n (n + 1) (by simp)
  let e : TopModuleCat.ker φ ≅ C.cycles n := H.conePointUniqueUpToIso L
  have he : e.hom ≫ C.iCycles n = TopModuleCat.kerι φ :=
    Limits.IsLimit.conePointUniqueUpToIso_hom_comp H L Limits.WalkingParallelPair.zero
  intro x y hxy
  obtain ⟨a, rfl⟩ := (ConcreteCategory.bijective_of_isIso e.hom).2 x
  obtain ⟨b, rfl⟩ := (ConcreteCategory.bijective_of_isIso e.hom).2 y
  apply congrArg (fun x => e.hom x)
  apply Subtype.ext
  exact (ConcreteCategory.congr_hom he a).symm.trans
    (hxy.trans (ConcreteCategory.congr_hom he b))

section AmbientComparison

variable {K : Type u} [Group K] [TopologicalSpace K] [IsTopologicalGroup K]
  [CompactSpace K] [LocallyCompactSpace K] (A : TopRep.{u} ℤ K)

private lemma top_homology_zero_iff (C : CochainComplex (TopModuleCat.{u} ℤ) ℕ)
    (n : ℕ) (z : C.cycles (n + 1)) :
    (C.homologyπ (n + 1)).hom z = 0 ↔
      ∃ b : C.X n, (C.toCycles n (n + 1)).hom b = z := by
  let φ := C.toCycles n (n + 1)
  let H := C.homologyIsCokernel n (n + 1) (by simp)
  let L := TopModuleCat.isColimitCoker φ
  let e : C.homology (n + 1) ≅ TopModuleCat.coker φ := H.coconePointUniqueUpToIso L
  have he : C.homologyπ (n + 1) ≫ e.hom = TopModuleCat.cokerπ φ :=
    Limits.IsColimit.comp_coconePointUniqueUpToIso_hom H L Limits.WalkingParallelPair.one
  have hf : e.hom ((C.homologyπ (n + 1)).hom z) = Submodule.mkQ φ.hom.range z :=
    ConcreteCategory.congr_hom he z
  have hinj := (ConcreteCategory.bijective_of_isIso e.hom).1
  have hz : e.hom (0 : C.homology (n + 1)) = 0 := map_zero e.hom.hom
  rw [← hinj.eq_iff, hf, hz]
  change Submodule.Quotient.mk (p := φ.hom.range) z = 0 ↔ _
  rw [Submodule.Quotient.mk_eq_zero]
  rfl

private noncomputable def cycleAmbient (n : ℕ) :
    (homogeneousCochains A).cycles n →+ CycleGroup A ⊤ n where
  toFun z := by
    let C := homogeneousCochains A
    let F := (C.iCycles n).hom z
    refine ⟨F.val, fun g _ => F.property g, ?_⟩
    have h := ConcreteCategory.congr_hom (C.iCycles_d n (n + 1)) z
    change (C.d n (n + 1)).hom F = 0 at h
    have h' := congrArg Subtype.val h
    rw [homogeneousCochains.d_apply] at h'
    exact h'
  map_zero' := by
    apply Subtype.ext
    exact congrArg (fun a : (homogeneousCochains A).X n => a.val) (map_zero ((homogeneousCochains A).iCycles n).hom)
  map_add' x y := by
    apply Subtype.ext
    exact congrArg (fun a : (homogeneousCochains A).X n => a.val) (map_add ((homogeneousCochains A).iCycles n).hom x y)

private lemma cycleAmbient_injective (n : ℕ) : Function.Injective (cycleAmbient A n) := by
  intro x y h
  apply top_cycles_injective (homogeneousCochains A) n
  apply Subtype.ext
  exact congrArg (fun a : CycleGroup A ⊤ n => a.val) h

private lemma cycleAmbient_surjective (n : ℕ) : Function.Surjective (cycleAmbient A n) := by
  intro f
  let C := homogeneousCochains A
  let φ := C.d n (n + 1)
  let L := C.cyclesIsKernel n (n + 1) (by simp)
  let H := TopModuleCat.isLimitKer φ
  let e : TopModuleCat.ker φ ≅ C.cycles n := H.conePointUniqueUpToIso L
  have he : e.hom ≫ C.iCycles n = TopModuleCat.kerι φ :=
    Limits.IsLimit.conePointUniqueUpToIso_hom_comp H L Limits.WalkingParallelPair.zero
  let F : C.X n := ⟨f.val, fun g => f.property.1 g (Subgroup.mem_top g)⟩
  let z : TopModuleCat.ker φ := ⟨F, by
    show φ.hom F = 0
    apply Subtype.ext
    rw [homogeneousCochains.d_apply]
    exact f.property.2⟩
  refine ⟨e.hom z, Subtype.ext ?_⟩
  exact congrArg (fun a : C.X n => a.val) (ConcreteCategory.congr_hom he z)

private lemma ambient_top_zero_iff (n : ℕ) (z : (homogeneousCochains A).cycles (n + 1)) :
    (homogeneousCochains A).homologyπ (n + 1) z = 0 ↔
      ambientClass A ⊤ (n + 1) (cycleAmbient A (n + 1) z) = 0 := by
  let C := homogeneousCochains A
  rw [show C.homologyπ (n + 1) z = _ ↔ _ from top_homology_zero_iff C n z,
    ambientClass_zero_iff]
  have hb (b : C.X n) : (cycleAmbient A (n + 1) ((C.toCycles n (n + 1)).hom b)).val =
      (d A (n + 1)).hom b.val := by
    have h := congrArg Subtype.val (ConcreteCategory.congr_hom (C.toCycles_i n (n + 1)) b)
    change _ = (((homogeneousCochains A).d n (n + 1)).hom b).val at h
    rw [homogeneousCochains.d_apply] at h
    exact h
  constructor
  · rintro ⟨b, rfl⟩
    exact ⟨⟨b.val, fun g _ => b.property g⟩, (hb b).symm⟩
  · rintro ⟨b, h⟩
    let B : C.X n := ⟨b.val, fun g => b.property g (Subgroup.mem_top g)⟩
    refine ⟨B, cycleAmbient_injective A (n + 1) (Subtype.ext ((hb B).trans h))⟩

private lemma hasPClass_iff_ambient (n p : ℕ) :
    HasPClass p (n + 1) A ↔ ∃ x : AmbientH A ⊤ (n + 1), x ≠ 0 ∧ p • x = 0 := by
  have hzero (z : (homogeneousCochains A).cycles (n + 1)) := ambient_top_zero_iff A n z
  constructor
  · rintro ⟨x, hx, hk⟩
    obtain ⟨z, rfl⟩ := top_homology_surjective (homogeneousCochains A) n x
    refine ⟨ambientClass A ⊤ (n + 1) (cycleAmbient A (n + 1) z), fun hz => hx ((hzero z).mpr hz), ?_⟩
    rw [← map_nsmul, ← map_nsmul]
    apply (hzero (p • z)).mp
    change (homogeneousCochains A).homologyπ (n + 1) (p • z) = 0
    exact (map_nsmul ((homogeneousCochains A).homologyπ (n + 1)).hom p z).trans hk
  · rintro ⟨x, hx, hk⟩
    obtain ⟨f, rfl⟩ := ambientClass_surjective A ⊤ (n + 1) x
    obtain ⟨z, rfl⟩ := cycleAmbient_surjective A (n + 1) f
    refine ⟨(homogeneousCochains A).homologyπ (n + 1) z, fun hz => hx ((hzero z).mp hz), ?_⟩
    rw [← map_nsmul ((homogeneousCochains A).homologyπ (n + 1)).hom]
    apply (hzero (p • z)).mpr
    rw [map_nsmul, map_nsmul]
    exact hk

end AmbientComparison

private lemma procyclic_no_pClass {K : Type u} [Group K] [TopologicalSpace K] [IsTopologicalGroup K]
    [CompactSpace K] [LocallyCompactSpace K] (A : TopRep.{u} ℤ K) (e : B3 ≃ₜ* K)
    (hA : DiscreteTopology A) (hc : Continuous (fun ga : K × A => A.ρ ga.1 ga.2))
    (hT : IsAddTorsion A) (n : ℕ) : ¬ HasPClass 3 (n + 2) A := by
  rintro ⟨x, hx, hpx⟩
  let C := homogeneousCochains A
  obtain ⟨z, rfl⟩ := top_homology_surjective C (n + 1) x
  let F := (C.iCycles (n + 2)).hom z
  let f : resolutionX A (n + 3) := F.val
  have hclosed : (d A (n + 3)).hom f = 0 := by
    have h := ConcreteCategory.congr_hom (C.iCycles_d (n + 2) (n + 3)) z
    change ((C.d (n + 2) ((n + 2) + 1)).hom F) = 0 at h
    have h' := congrArg Subtype.val h
    rw [homogeneousCochains.d_apply] at h'
    exact h'
  have hfixed : ∀ g, (resolutionX A (n + 3)).ρ g f = f := F.property
  obtain ⟨m, hm, hmf⟩ := isOfFinAddOrder_iff_nsmul_eq_zero.mp
    (resolution_torsion A hA hT (n + 3) f)
  obtain ⟨r, q, hq, hmq⟩ := Nat.exists_eq_pow_mul_and_not_dvd (Nat.ne_of_gt hm) 3 (by decide)
  have hkill : 3 ^ r • (q • f) = 0 := by
    rw [← mul_nsmul, Nat.mul_comm, ← hmq, hmf]
  have hclosed' : (d A (n + 3)).hom (q • f) = 0 := by rw [map_nsmul, hclosed, nsmul_zero]
  have hfixed' (g : K) : (resolutionX A (n + 3)).ρ g (q • f) = q • f := by
    rw [map_nsmul, hfixed]
  obtain ⟨b, hbi, hb⟩ := procyclic_primary_coboundary A e hA hc n r _ hkill hclosed' hfixed'
  let B : C.X (n + 1) := ⟨b, hbi⟩
  have hboundary : (C.toCycles (n + 1) (n + 2)).hom B = q • z := by
    apply top_cycles_injective C (n + 2)
    rw [map_nsmul]
    refine (ConcreteCategory.congr_hom (C.toCycles_i (n + 1) (n + 2)) B).trans ?_
    change ((homogeneousCochains A).d (n + 1) ((n + 1) + 1)).hom B = q • F
    apply Subtype.ext
    rw [homogeneousCochains.d_apply]
    exact hb
  have hqx : q • (C.homologyπ (n + 2)).hom z = 0 := by
    rw [← map_nsmul, ← hboundary]
    exact ConcreteCategory.congr_hom (C.toCycles_comp_homologyπ (n + 1) (n + 2)) B
  have hcop : Nat.Coprime 3 q := (Nat.Prime.coprime_iff_not_dvd (by decide)).mpr hq
  have hzero := gcd_nsmul_eq_zero.mpr ⟨hpx, hqx⟩
  apply hx
  change (C.homologyπ (n + 2)).hom z = 0
  simpa only [hcop.gcd_eq_one, one_nsmul] using hzero

private lemma kernel_no_pClass (n : ℕ) (A : TopRep ℤ H3.{u}) (hn : 1 < n)
    (hd : DiscreteTopology A) (hc : Continuous (fun ga : H3.{u} × A => A.ρ ga.1 ga.2))
    (ht : IsAddTorsion A) : ¬ HasPClass 3 n A := by
  haveI : CompactSpace H3.{u} := kernelEquiv.symm.toHomeomorph.compactSpace
  haveI : LocallyCompactSpace H3.{u} :=
    kernelEquiv.toHomeomorph.isClosedEmbedding.locallyCompactSpace
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 2 := ⟨n - 2, by omega⟩
  exact procyclic_no_pClass A kernelEquiv.symm hd hc ht k

private abbrev integralRep (K : Type u) [Group K] [TopologicalSpace K]
    [IsTopologicalGroup K] : TopRep ℤ K :=
  TopRep.of (ContRepresentation.trivial ℤ K (ULift.{u} ℤ))

section Averaging

variable {K : Type u} [Group K] [TopologicalSpace K] [IsTopologicalGroup K]
  [CompactSpace K] [LocallyCompactSpace K] (A : TopRep.{u} ℤ K)

private lemma resolution_nsmul_bijective (hA : DiscreteTopology A) (m : ℕ)
    (hm : Function.Bijective (fun a : A => m • a)) (n : ℕ) :
    Function.Bijective (fun a : resolutionX A n => m • a) := by
  induction n with
  | zero => exact hm
  | succ n ih =>
    letI := resolution_discrete A hA n
    constructor
    · intro a b h
      apply ContinuousMap.ext
      intro x
      exact ih.1 (congrArg (fun f : C(K, (resolutionX A n).V) => f x) h)
    · intro a
      let s := ih.2.hasRightInverse.choose
      let f : C(K, (resolutionX A n).V) := a
      let b : C(K, (resolutionX A n).V) := ⟨s ∘ f,
        (continuous_of_discreteTopology (f := s)).comp f.continuous⟩
      exact ⟨b, ContinuousMap.ext fun x => ih.2.hasRightInverse.choose_spec (f x)⟩

private lemma coordinate_period (s : B3 →ₜ* K) (hA : DiscreteTopology A)
    (hc : Continuous (fun ga : K × A => A.ρ ga.1 ga.2))
    (n : ℕ) (b : resolutionX A n) :
    ∃ k : ℕ, (resolutionX A n).ρ ((s (Multiplicative.ofAdd (-1 : Z3))) ^ (3 ^ k : ℕ)) b = b := by
  letI := resolution_discrete A hA n
  have hs : Continuous (fun z : Z3 => s (Multiplicative.ofAdd z)) := s.continuous
  have hcont : Continuous (fun z : Z3 => (resolutionX A n).ρ (s (Multiplicative.ofAdd z)) b) :=
    (resolution_continuous_action A hc n).comp
      (hs.prodMk (continuous_const (y := b)))
  have ht := ((hcont.continuousAt (x := (0 : Z3))).tendsto.comp tendsto_three_powers.neg)
  have hz : (resolutionX A n).ρ (s (Multiplicative.ofAdd (0 : Z3))) b = b := by
    rw [show Multiplicative.ofAdd (0 : Z3) = 1 from rfl, map_one, resolution_rho_one]
  rw [hz] at ht
  have hnhds : ({b} : Set (resolutionX A n)) ∈ 𝓝 b :=
    IsOpen.mem_nhds (isOpen_discrete _) rfl
  obtain ⟨k, hk⟩ := (ht.eventually hnhds).exists
  refine ⟨k, ?_⟩
  rw [← map_pow]
  change (resolutionX A n).ρ (s (Multiplicative.ofAdd ((3 ^ k : ℕ) • (-1 : Z3)))) b = b
  change (resolutionX A n).ρ (s (Multiplicative.ofAdd (-((3 : Z3) ^ k)))) b = b at hk
  rw [nsmul_eq_mul, mul_neg, mul_one, Nat.cast_pow, Nat.cast_ofNat]
  exact hk

private lemma coordinate_average {H J : Subgroup K} (e : Coordinate H J)
    (hA : DiscreteTopology A) (hc : Continuous (fun ga : K × A => A.ρ ga.1 ga.2))
    (hdiv : Function.Bijective (fun a : A => 3 • a))
    (n : ℕ) (b : FixedGroup A H n) (hd : Fixed A J ((d A n).hom b.val)) :
    ∃ c : FixedGroup A J n, (d A n).hom c.val = (d A n).hom b.val := by
  obtain ⟨k, hk⟩ := coordinate_period A e.embedding hA hc n b.val
  let m : ℕ := 3 ^ k
  have hm (j : ℕ) : Function.Bijective (fun a : resolutionX A j => m • a) := by
    apply resolution_nsmul_bijective A hA
    dsimp only [m]
    clear hk
    induction k with
    | zero =>
      simp only [pow_zero, one_nsmul]
      exact ⟨fun _ _ h => h, fun a => ⟨a, rfl⟩⟩
    | succ k ih =>
      simpa only [Function.comp_def, pow_succ, mul_nsmul] using hdiv.comp ih
  let f (i : ℕ) : resolutionX A n := (resolutionX A n).ρ (e.gen ^ i) b.val
  let v : resolutionX A n := ∑ i ∈ Finset.range m, f i
  have hH : Fixed A H v := by
    have hf (i : ℕ) : f i ∈ FixedGroup A H n := by
      intro g hg
      dsimp only [f]
      rw [← map_pow, resolution_rho_mul]
      let t := e.embedding ((Multiplicative.ofAdd (-1 : Z3)) ^ i)
      have hmul : g * t = t * (t⁻¹ * g * t) := by group
      change (resolutionX A n).ρ (g * t) b.val = _
      rw [hmul, ← resolution_rho_mul, b.property _ (e.normalizes _ _ hg)]
    exact AddSubgroup.sum_mem _ fun i _ => hf i
  have ht : (resolutionX A n).ρ e.gen v = v := by
    apply sub_eq_zero.mp
    dsimp only [v]
    rw [map_sum, ← Finset.sum_sub_distrib]
    have he (i : ℕ) : (resolutionX A n).ρ e.gen (f i) = f (i + 1) := by
      dsimp only [f]
      rw [resolution_rho_mul, pow_succ']
    simp only [he, Finset.sum_range_sub f, f, m, hk, pow_zero, resolution_rho_one, sub_self]
  obtain ⟨c, hc'⟩ := (hm n).2 v
  change m • c = v at hc'
  have hcv (g : K) (hg : (resolutionX A n).ρ g v = v) :
      (resolutionX A n).ρ g c = c := by
    apply (hm n).1
    change m • ((resolutionX A n).ρ g c) = m • c
    rw [← map_nsmul, hc', hg]
  refine ⟨⟨c, coordinate_fixed A e hA hc (fun g hg => hcv g (hH g hg)) (hcv _ ht)⟩, ?_⟩
  apply (hm (n + 1)).1
  change m • (d A n).hom c = m • (d A n).hom b.val
  rw [← map_nsmul, hc']
  dsimp only [v]
  rw [map_sum]
  calc
    _ = ∑ _i ∈ Finset.range m, (d A n).hom b.val := Finset.sum_congr rfl (by
      intro i hi
      dsimp only [f]
      rw [resolution_d_rho, hd _ (J.pow_mem (e.embedding_mem _) i)])
    _ = _ := by simp

private lemma ambient_no_three_of_div (hA : DiscreteTopology A)
    (hdiv : Function.Bijective (fun a : A => 3 • a))
    (n : ℕ) (x : AmbientH A ⊤ (n + 1)) (hx : 3 • x = 0) : x = 0 := by
  obtain ⟨z, rfl⟩ := ambientClass_surjective A ⊤ (n + 1) x
  rw [← map_nsmul, ambientClass_zero_iff] at hx
  obtain ⟨b, hb⟩ := hx
  obtain ⟨c, hc⟩ := (resolution_nsmul_bijective A hA 3 hdiv (n + 1)).2 b.val
  change 3 • c = b.val at hc
  have hfix : Fixed A (⊤ : Subgroup K) c := by
    intro g hg
    apply (resolution_nsmul_bijective A hA 3 hdiv (n + 1)).1
    change 3 • ((resolutionX A (n + 1)).ρ g c) = 3 • c
    rw [← map_nsmul, hc, b.property g hg]
  apply (ambientClass_zero_iff A ⊤ n z).mpr
  refine ⟨⟨c, hfix⟩, (resolution_nsmul_bijective A hA 3 hdiv (n + 2)).1 ?_⟩
  change 3 • (d A (n + 1)).hom c = 3 • z.val
  rw [← map_nsmul, hc]
  exact hb

end Averaging

section DiscreteCoefficient

local instance (priority := 1500) {G : Type u} [Monoid G] (X : TopRep.{u} ℤ G) : Module ℤ X := X.hV2

variable {K : Type u} [Group K] [TopologicalSpace K] [IsTopologicalGroup K]

private noncomputable abbrev discreteLinearRep (M : Type u) [AddCommGroup M] [Module ℤ M]
    [TopologicalSpace M] [DiscreteTopology M] (r : K →* (M →ₗ[ℤ] M)) :
    TopRep.{u} ℤ K := by
  let sm : SMul ℤ M := (inferInstance : Module ℤ M).toDistribMulAction.toDistribSMul.toSMul
  have hcont : Continuous (fun x : ℤ × M => sm.smul x.1 x.2) :=
    continuous_of_discreteTopology
  have hsmul := @ContinuousSMul.mk ℤ M sm _ _ hcont
  let ρ : ContRepresentation ℤ K M := ContRepresentation.ofMonoidHom
    { toFun := fun k => ⟨r k, continuous_of_discreteTopology⟩
      map_one' := ContinuousLinearMap.ext fun x => by rw [show r 1 = 1 from map_one r]; rfl
      map_mul' := fun g h => ContinuousLinearMap.ext fun x => by
        change r (g * h) x = r g (r h x)
        rw [map_mul]
        rfl }
  exact @TopRep.of ℤ K M _ _ _ _ _ _ _ hsmul ρ

private abbrev ThreePowers : Submonoid ℕ := Submonoid.powers (3 : ℕ)

private abbrev ThreeLoc (M : Type u) [AddCommGroup M] := LocalizedModule ThreePowers M

local instance (M : Type u) [AddCommGroup M] : TopologicalSpace (ThreeLoc M) := ⊥

local instance (M : Type u) [AddCommGroup M] : DiscreteTopology (ThreeLoc M) := ⟨rfl⟩

private noncomputable abbrev locMk (M : Type u) [AddCommGroup M] :=
  LocalizedModule.mkLinearMap ThreePowers M

private def intLinear {M N : Type*} [AddCommGroup M] [AddCommGroup N]
    [Module ℤ M] [Module ℤ N] (f : M →+ N) : M →ₗ[ℤ] N where
  __ := f
  map_smul' r x := by
    simp only [RingHom.id_apply]
    change f ((inferInstance : Module ℤ M).smul r x) =
      (inferInstance : Module ℤ N).smul r (f x)
    rw [int_smul_eq_zsmul, int_smul_eq_zsmul, map_zsmul]

private noncomputable def discreteCoeffHom {A B : TopRep.{u} ℤ K}
    (hA : DiscreteTopology A) (f : A →+ B)
    (hf : ∀ g x, f (A.ρ g x) = B.ρ g (f x)) : A ⟶ B := by
  letI := hA
  exact TopRep.ofHom (ρ := A.ρ) (σ := B.ρ)
    { toContinuousLinearMap := ⟨intLinear f, continuous_of_discreteTopology⟩
      isIntertwining' := fun g => ContinuousLinearMap.ext (hf g) }

private noncomputable abbrev threeLocι (M : Type u) [AddCommGroup M] [Module ℤ M] :
    M →ₗ[ℤ] ThreeLoc M := intLinear (locMk M).toAddMonoidHom

private def locLift {M N : Type u} [AddCommGroup M] [AddCommGroup N]
    (f : M →+ N) (x : ThreeLoc M) : ThreeLoc N :=
  LocalizedModule.liftOn x (fun p => LocalizedModule.mk (f p.1) p.2) (by
    rintro ⟨a, s⟩ ⟨b, t⟩ h
    obtain ⟨v, hv⟩ : LocalizedModule.r ThreePowers M (a, s) (b, t) := h
    apply LocalizedModule.mk_eq.mpr
    refine ⟨v, ?_⟩
    simpa only [Submonoid.smul_def, map_nsmul] using congrArg f hv)

private lemma locLift_mk {M N : Type u} [AddCommGroup M] [AddCommGroup N]
    (f : M →+ N) (a : M) (s : ThreePowers) :
    locLift f (LocalizedModule.mk a s) = LocalizedModule.mk (f a) s :=
  LocalizedModule.liftOn_mk _ _ _

private def locAddMap {M N : Type u} [AddCommGroup M] [AddCommGroup N]
    (f : M →+ N) : ThreeLoc M →+ ThreeLoc N where
  toFun := locLift f
  map_zero' := by
    rw [← LocalizedModule.zero_mk (M := M) (1 : ThreePowers), locLift_mk,
      map_zero, LocalizedModule.zero_mk]
  map_add' x y := by
    induction x, y using LocalizedModule.induction_on₂ with
    | _ a b s t =>
      simp only [LocalizedModule.mk_add_mk, locLift_mk, map_add, Submonoid.smul_def, map_nsmul]

private noncomputable def threeLocEnd (A : TopRep.{u} ℤ K) (g : K) : ThreeLoc A →ₗ[ℤ] ThreeLoc A :=
  intLinear (locAddMap (A.ρ g).toLinearMap.toAddMonoidHom)

private lemma threeLocEnd_mk (A : TopRep.{u} ℤ K) (g : K) (a : A) (s : ThreePowers) :
    threeLocEnd A g (LocalizedModule.mk a s) = LocalizedModule.mk (A.ρ g a) s :=
  locLift_mk (A.ρ g).toLinearMap.toAddMonoidHom a s

private noncomputable def threeLocAction (A : TopRep.{u} ℤ K) :
    K →* (ThreeLoc A →ₗ[ℤ] ThreeLoc A) where
  toFun := threeLocEnd A
  map_one' := by
    apply LinearMap.ext
    intro x
    induction x using LocalizedModule.induction_on with
    | _ a s =>
      change threeLocEnd A 1 (LocalizedModule.mk a s) = LocalizedModule.mk a s
      rw [threeLocEnd_mk, map_one]
      rfl
  map_mul' g h := by
    apply LinearMap.ext
    intro x
    induction x using LocalizedModule.induction_on with
    | _ a s =>
      change threeLocEnd A (g * h) (LocalizedModule.mk a s) =
        threeLocEnd A g (threeLocEnd A h (LocalizedModule.mk a s))
      simp only [threeLocEnd_mk, map_mul]
      rfl

private noncomputable abbrev threeLocRep (A : TopRep.{u} ℤ K) : TopRep.{u} ℤ K :=
  discreteLinearRep (ThreeLoc A) (threeLocAction A)

private lemma threeLoc_rho_mk (A : TopRep.{u} ℤ K) (g : K) (a : A) (s : ThreePowers) :
    (threeLocRep A).ρ g (LocalizedModule.mk a s) = LocalizedModule.mk (A.ρ g a) s :=
  threeLocEnd_mk A g a s

private lemma threeLocRep_discrete (A : TopRep.{u} ℤ K) :
    DiscreteTopology (threeLocRep A) := inferInstanceAs (DiscreteTopology (ThreeLoc A))

private lemma threeLocRep_continuous (A : TopRep.{u} ℤ K) (hA : DiscreteTopology A)
    (hc : Continuous (fun x : K × A => A.ρ x.1 x.2)) :
    Continuous (fun x : K × threeLocRep A => (threeLocRep A).ρ x.1 x.2) := by
  letI := hA
  letI := threeLocRep_discrete A
  apply continuous_prod_of_discrete_right.mpr
  intro x
  induction x using LocalizedModule.induction_on with
  | _ a s =>
    change Continuous (fun g : K => (threeLocRep A).ρ g (LocalizedModule.mk a s))
    simp only [threeLoc_rho_mk]
    exact (continuous_of_discreteTopology (f := fun x : A => LocalizedModule.mk x s)).comp
      (hc.comp (continuous_id.prodMk (continuous_const (y := a))))

private lemma threeLoc_ker_primary (A : TopRep.{u} ℤ K) (a : A)
    (ha : threeLocι A a = 0) : ∃ k : ℕ, 3 ^ k • a = 0 := by
  change LocalizedModule.mk a (1 : ThreePowers) = 0 at ha
  rw [← LocalizedModule.zero_mk (M := A) (1 : ThreePowers)] at ha
  obtain ⟨s, hs⟩ := LocalizedModule.mk_eq.mp ha
  obtain ⟨k, hk⟩ := s.property
  refine ⟨k, ?_⟩
  rwa [one_smul, one_smul, smul_zero, Submonoid.smul_def, ← hk] at hs

private lemma loc_nsmul_mk {M : Type u} [AddCommGroup M] (a : M) (s : ThreePowers) (n : ℕ) :
    n • (LocalizedModule.mk a s : ThreeLoc M) = LocalizedModule.mk (n • a) s := by
  induction n with
  | zero => rw [zero_nsmul, zero_nsmul, LocalizedModule.zero_mk]
  | succ n ih =>
    rw [succ_nsmul, ih, LocalizedModule.mk_add_mk, succ_nsmul, Submonoid.smul_def,
      Submonoid.smul_def, ← smul_add, ← Submonoid.smul_def]
    exact LocalizedModule.mk_cancel_common_left s s _

private lemma loc_denominator_cancel {M : Type u} [AddCommGroup M] (a : M) (s t : ThreePowers) :
    (t : ℕ) • (LocalizedModule.mk a (t * s) : ThreeLoc M) = LocalizedModule.mk a s := by
  rw [loc_nsmul_mk, ← Submonoid.smul_def]
  exact LocalizedModule.mk_cancel_common_left t s a

private lemma threeLoc_three_bijective (A : TopRep.{u} ℤ K) :
    Function.Bijective (fun a : threeLocRep A => 3 • a) := by
  let s : ThreePowers := ⟨3, Submonoid.mem_powers 3⟩
  constructor
  · intro a b h
    induction a, b using LocalizedModule.induction_on₂ with
    | _ x y u v =>
      change (3 : ℕ) • (LocalizedModule.mk x u : ThreeLoc A) =
        (3 : ℕ) • (LocalizedModule.mk y v : ThreeLoc A) at h
      rw [loc_nsmul_mk, loc_nsmul_mk, LocalizedModule.mk_eq] at h
      obtain ⟨w, hw⟩ := h
      apply LocalizedModule.mk_eq.mpr
      refine ⟨s * w, ?_⟩
      simp only [Submonoid.smul_def] at hw ⊢
      change ((3 : ℕ) * (w : ℕ)) • (v : ℕ) • x = ((3 : ℕ) * (w : ℕ)) • (u : ℕ) • y
      calc
        _ = (w : ℕ) • (v : ℕ) • (3 : ℕ) • x := by
          rw [mul_comm 3, mul_smul, smul_comm (3 : ℕ) (v : ℕ)]
        _ = (w : ℕ) • (u : ℕ) • (3 : ℕ) • y := hw
        _ = _ := by rw [mul_comm 3, mul_smul, smul_comm (3 : ℕ) (u : ℕ)]
  · intro a
    induction a using LocalizedModule.induction_on with
    | _ x t => exact ⟨LocalizedModule.mk x (s * t), loc_denominator_cancel x t s⟩



section DiscreteSubquotient

variable {K : Type u} [Group K] [TopologicalSpace K] [IsTopologicalGroup K]
  (A : TopRep.{u} ℤ K) (P : Submodule ℤ A)
  (hP : ∀ g : K, ∀ a ∈ P, A.ρ g a ∈ P)


local instance : TopologicalSpace (A ⧸ P) := ⊥
local instance : DiscreteTopology (A ⧸ P) := ⟨rfl⟩

private noncomputable abbrev subCoeffRep (hA : DiscreteTopology A) : TopRep.{u} ℤ K := by
  letI := hA
  exact discreteLinearRep P
    { toFun := fun g => (A.ρ g).toLinearMap.restrict (hP g)
      map_one' := LinearMap.ext fun a => Subtype.ext (by
        change A.ρ 1 a.val = a.val
        rw [map_one]
        rfl)
      map_mul' := fun g h => LinearMap.ext fun a =>
        Subtype.ext (by
          change A.ρ (g * h) a.val = A.ρ g (A.ρ h a.val)
          rw [map_mul]
          rfl) }

private noncomputable def quotCoeffAction : K →* ((A ⧸ P) →ₗ[ℤ] (A ⧸ P)) where
  toFun g := P.mapQ P (A.ρ g).toLinearMap (hP g)
  map_one' := by
    apply LinearMap.ext
    intro y
    obtain ⟨a, rfl⟩ := P.mkQ_surjective y
    change P.mkQ (A.ρ 1 a) = P.mkQ a
    rw [map_one]; rfl
  map_mul' g h := by
    apply LinearMap.ext
    intro y
    obtain ⟨a, rfl⟩ := P.mkQ_surjective y
    change P.mkQ (A.ρ (g * h) a) = P.mkQ (A.ρ g (A.ρ h a))
    rw [map_mul]; rfl

private noncomputable abbrev quotCoeffRep : TopRep.{u} ℤ K :=
  discreteLinearRep (A ⧸ P) (quotCoeffAction A P hP)

private lemma subCoeffRep_discrete (hA : DiscreteTopology A) :
    DiscreteTopology (subCoeffRep A P hP hA) := by
  letI := hA
  exact inferInstanceAs (DiscreteTopology P)

private lemma quotCoeffRep_discrete : DiscreteTopology (quotCoeffRep A P hP) :=
  inferInstanceAs (DiscreteTopology (A ⧸ P))

private lemma subCoeffRep_continuous (hA : DiscreteTopology A)
    (hc : Continuous (fun x : K × A => A.ρ x.1 x.2)) :
    Continuous (fun x : K × subCoeffRep A P hP hA => (subCoeffRep A P hP hA).ρ x.1 x.2) := by
  haveI := subCoeffRep_discrete A P hP hA
  apply continuous_prod_of_discrete_right.mpr
  intro a
  exact (hc.comp (continuous_id.prodMk (continuous_const (y := a.val)))).subtype_mk
    (fun g => hP g a.val a.property)

private lemma quotCoeffRep_continuous (hA : DiscreteTopology A)
    (hc : Continuous (fun x : K × A => A.ρ x.1 x.2)) :
    Continuous (fun x : K × quotCoeffRep A P hP => (quotCoeffRep A P hP).ρ x.1 x.2) := by
  haveI := hA
  haveI := quotCoeffRep_discrete A P hP
  apply continuous_prod_of_discrete_right.mpr
  intro a
  obtain ⟨b, rfl⟩ := P.mkQ_surjective a
  exact (continuous_of_discreteTopology (f := P.mkQ)).comp
    (hc.comp (continuous_id.prodMk (continuous_const (y := b))))

private noncomputable def subCoeffInclusion (hA : DiscreteTopology A) :
    subCoeffRep A P hP hA ⟶ A :=
  discreteCoeffHom (subCoeffRep_discrete A P hP hA ) P.subtype.toAddMonoidHom (fun _ _ => rfl)

private noncomputable def quotCoeffProjection (hA : DiscreteTopology A) :
    A ⟶ quotCoeffRep A P hP :=
  discreteCoeffHom hA P.mkQ.toAddMonoidHom (fun _ _ => rfl)

private lemma sub_quot_exact (hA : DiscreteTopology A) (a : A) :
    (quotCoeffProjection A P hP hA).hom a = 0 ↔
      ∃ b : subCoeffRep A P hP hA, (subCoeffInclusion A P hP hA).hom b = a := by
  change Submodule.Quotient.mk (p := P) a = 0 ↔ ∃ b : P, b.val = a
  rw [Submodule.Quotient.mk_eq_zero]
  exact ⟨fun ha => ⟨⟨a, ha⟩, rfl⟩, by rintro ⟨b, rfl⟩; exact b.property⟩

end DiscreteSubquotient

section LocalizationExact

variable {K : Type u} [Group K] [TopologicalSpace K] [IsTopologicalGroup K]
  (A : TopRep.{u} ℤ K) (hA : DiscreteTopology A)


private noncomputable def threeLocMap : A ⟶ threeLocRep A :=
  discreteCoeffHom hA (threeLocι A).toAddMonoidHom (fun g a =>
    (threeLoc_rho_mk A g a 1).symm)

private lemma threeLoc_ker_stable (g : K) (a : A) (ha : a ∈ (threeLocι A).ker) :
    A.ρ g a ∈ (threeLocι A).ker := by
  change threeLocι A (A.ρ g a) = 0
  rw [show threeLocι A (A.ρ g a) = (threeLocRep A).ρ g (threeLocι A a) from
    (threeLoc_rho_mk A g a 1).symm]
  change threeLocι A a = 0 at ha
  rw [ha, map_zero]

private lemma threeLoc_range_stable (g : K) (b : threeLocRep A) (hb : b ∈ (threeLocι A).range) :
    (threeLocRep A).ρ g b ∈ (threeLocι A).range := by
  obtain ⟨a, rfl⟩ := hb
  exact ⟨A.ρ g a, (threeLoc_rho_mk A g a 1).symm⟩

private noncomputable abbrev locKernelRep :=
  subCoeffRep A (threeLocι A).ker (threeLoc_ker_stable A) hA

private noncomputable abbrev locImageRep :=
  quotCoeffRep A (threeLocι A).ker (threeLoc_ker_stable A)

private noncomputable abbrev locCokerRep :=
  quotCoeffRep (threeLocRep A) (threeLocι A).range (threeLoc_range_stable A)

private noncomputable def locImageMap : locImageRep A ⟶ threeLocRep A :=
  discreteCoeffHom (quotCoeffRep_discrete A _ _) ((threeLocι A).ker.liftQ (threeLocι A) le_rfl).toAddMonoidHom
    (by
      intro g x
      obtain ⟨a, rfl⟩ := (threeLocι A).ker.mkQ_surjective x
      exact (threeLoc_rho_mk A g a 1).symm)

private lemma locImageMap_inj : Function.Injective (locImageMap A).hom := by
  intro a b h
  obtain ⟨x, rfl⟩ := (threeLocι A).ker.mkQ_surjective a
  obtain ⟨y, rfl⟩ := (threeLocι A).ker.mkQ_surjective b
  apply sub_eq_zero.mp
  rw [← map_sub]
  rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
  change threeLocι A (x - y) = 0
  change threeLocι A x = threeLocι A y at h
  rw [map_sub, h, sub_self]

private noncomputable def locCokerMap : threeLocRep A ⟶ locCokerRep A :=
  quotCoeffProjection (threeLocRep A) _ _ (threeLocRep_discrete A)

private lemma locImage_exact (b : threeLocRep A) :
    (locCokerMap A).hom b = 0 ↔ ∃ c : locImageRep A, (locImageMap A).hom c = b := by
  change Submodule.Quotient.mk (p := (threeLocι A).range) b = 0 ↔ _
  rw [Submodule.Quotient.mk_eq_zero]
  constructor
  · rintro ⟨a, rfl⟩
    exact ⟨(threeLocι A).ker.mkQ a, rfl⟩
  · rintro ⟨c, rfl⟩
    obtain ⟨a, rfl⟩ := (threeLocι A).ker.mkQ_surjective c
    exact ⟨a, rfl⟩

private lemma locCoker_primary (x : locCokerRep A) : ∃ k : ℕ, 3 ^ k • x = 0 := by
  obtain ⟨b, rfl⟩ := (threeLocι A).range.mkQ_surjective x
  induction b using LocalizedModule.induction_on with
  | _ a s =>
    obtain ⟨k, hk⟩ := s.property
    refine ⟨k, ?_⟩
    rw [← map_nsmul]
    rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
    refine ⟨a, ?_⟩
    change LocalizedModule.mk a (1 : ThreePowers) = (3 ^ k : ℕ) • LocalizedModule.mk a s
    change 3 ^ k = (s : ℕ) at hk
    rw [hk]
    simpa only [mul_one] using (loc_denominator_cancel a 1 s).symm

end LocalizationExact


private lemma split_divisible_vanish (A : TopRep.{u} ℤ LG.{u})
    (hA : DiscreteTopology A) (hc : Continuous (fun ga : LG.{u} × A => A.ρ ga.1 ga.2))
    (hdiv : Function.Bijective (fun a : A => 3 • a))
    (n : ℕ) (x : AmbientH A ⊤ (n + 1)) : x = 0 := by
  classical
  let F : LG.{u} ≃ₜ* G3 := liftedGroupEquiv
  let T : Set Bool := insert false ∅
  let H := (leftSupport weights T).comap F.toMonoidHom
  let J := (leftSupport weights Set.univ).comap F.toMonoidHom
  have hbot : (leftSupport weights ∅).comap F.toMonoidHom = ⊥ := by
    rw [leftSupport_empty, comap_bot_equiv]
  have huniv : insert true T = Set.univ := by
    ext i
    cases i <;> simp [T]
  have hj : (leftSupport weights (insert true T)).comap F.toMonoidHom = J := by rw [huniv]
  let e₁ : Coordinate (⊥ : Subgroup LG.{u}) H :=
    ((supportCoordinate weights ∅ false (by simp)).transport F).relabel hbot rfl
  let e₂ : Coordinate H J :=
    ((supportCoordinate weights T true (by simp [T])).transport F).relabel rfl hj
  let e₃ : Coordinate J (⊤ : Subgroup LG.{u}) :=
    ((outerCoordinate weights).transport F).relabel rfl (Subgroup.comap_top F.toMonoidHom)
  obtain ⟨z, rfl⟩ := ambientClass_surjective A ⊤ (n + 1) x
  apply (ambientClass_zero_iff A ⊤ n z).mpr
  let w : CycleGroup A (⊥ : Subgroup LG.{u}) (n + 1) :=
    ⟨z.val, fun g hg => z.property.1 g (Subgroup.mem_top g), z.property.2⟩
  obtain ⟨b, hb⟩ := (ambientClass_zero_iff A ⊥ n w).mp (ambient_bot_vanish A n _)
  change (d A (n + 1)).hom b.val = z.val at hb
  obtain ⟨c, hc'⟩ := coordinate_average A e₁ hA hc hdiv (n + 1) b (by
    rw [hb]
    exact fun g _ => z.property.1 g (Subgroup.mem_top g))
  obtain ⟨d', hd'⟩ := coordinate_average A e₂ hA hc hdiv (n + 1) c (by
    rw [hc', hb]
    exact fun g _ => z.property.1 g (Subgroup.mem_top g))
  obtain ⟨f, hf⟩ := coordinate_average A e₃ hA hc hdiv (n + 1) d' (by
    rw [hd', hc', hb]
    exact z.property.1)
  exact ⟨f, hf.trans (hd'.trans (hc'.trans hb))⟩

private lemma integral_loc_inj : Function.Injective (threeLocι (integralRep LG.{u})) := by
  intro x y he
  obtain ⟨s, hs⟩ := LocalizedModule.mk_eq.mp he
  rw [one_smul, one_smul, Submonoid.smul_def] at hs
  apply ULift.down_injective
  have hh := congrArg ULift.down hs
  change (s : ℕ) • x.down = (s : ℕ) • y.down at hh
  rw [← natCast_zsmul, ← natCast_zsmul] at hh
  change ((s : ℕ) : ℤ) * x.down = ((s : ℕ) : ℤ) * y.down at hh
  obtain ⟨k, hk⟩ := s.property
  have hn : (s : ℕ) ≠ 0 := by rw [← hk]; exact pow_ne_zero _ (by decide)
  exact mul_left_cancel₀ (by exact_mod_cast hn) hh

private lemma integral_loc_coker_element :
    ∃ a : locCokerRep (integralRep LG.{u}), a ≠ 0 ∧ 3 • a = 0 := by
  let A := integralRep LG.{u}
  let s : ThreePowers := ⟨3, Submonoid.mem_powers 3⟩
  let b : threeLocRep A := LocalizedModule.mk (ULift.up 1) s
  let a : locCokerRep A := (locCokerMap A).hom b
  refine ⟨a, ?_, ?_⟩
  · intro ha
    change Submodule.Quotient.mk (p := (threeLocι A).range) b = 0 at ha
    obtain ⟨v, hv⟩ := (Submodule.Quotient.mk_eq_zero _).mp ha
    change LocalizedModule.mk v (1 : ThreePowers) = LocalizedModule.mk (ULift.up 1) s at hv
    obtain ⟨t, ht⟩ := LocalizedModule.mk_eq.mp hv
    have hh : (t : ℕ) • (3 • v.down) = (t : ℕ) • (1 : ℤ) := congrArg ULift.down ht
    rw [← natCast_zsmul, ← natCast_zsmul,
      ← natCast_zsmul] at hh
    change ((t : ℕ) : ℤ) * (3 * v.down) = ((t : ℕ) : ℤ) * 1 at hh
    obtain ⟨k, hk⟩ := t.property
    have hn : (t : ℕ) ≠ 0 := by rw [← hk]; exact pow_ne_zero _ (by decide)
    have hh' := mul_left_cancel₀ (by exact_mod_cast hn) hh
    omega
  · change 3 • (locCokerMap A).hom b = 0
    rw [← map_nsmul]
    change Submodule.Quotient.mk (p := (threeLocι A).range) (3 • b) = 0
    exact (Submodule.Quotient.mk_eq_zero _).mpr ⟨ULift.up 1, (loc_denominator_cancel (ULift.up 1) 1 s).symm⟩

private lemma split_integral_top : HasPClass 3 4 (integralRep LG.{u}) := by
  let A := integralRep LG.{u}
  let B := threeLocRep A
  let D := locCokerRep A
  let f := threeLocMap A (inferInstanceAs (DiscreteTopology (ULift.{u} ℤ)))
  let g := locCokerMap A
  have hB : DiscreteTopology B := threeLocRep_discrete A
  have hD : DiscreteTopology D := quotCoeffRep_discrete _ _ _
  have hTriv (g : LG.{u}) (a : B) : B.ρ g a = a := by
    induction a using LocalizedModule.induction_on with
    | _ x s => exact threeLoc_rho_mk A g x s
  have hTrivD (k : LG.{u}) (a : D) : D.ρ k a = a := by
    obtain ⟨b, rfl⟩ := (threeLocι A).range.mkQ_surjective a
    change (threeLocι A).range.mkQ (B.ρ k b) = (threeLocι A).range.mkQ b
    rw [hTriv]
  have hcB : Continuous (fun ga : LG.{u} × B => B.ρ ga.1 ga.2) := by
    simpa only [hTriv] using (continuous_snd : Continuous (Prod.snd : LG.{u} × B → B))
  have hcD : Continuous (fun ga : LG.{u} × D => D.ρ ga.1 ga.2) := by
    simpa only [hTrivD] using (continuous_snd : Continuous (Prod.snd : LG.{u} × D → D))
  have he (b : B) : g.hom b = 0 ↔ ∃ a : A, f.hom a = b := by
    change Submodule.Quotient.mk (p := (threeLocι A).range) b = 0 ↔ _
    rw [Submodule.Quotient.mk_eq_zero]
    rfl
  obtain ⟨a, ha, ha'⟩ := integral_loc_coker_element
  apply (hasPClass_iff_ambient A 3 3).mpr
  apply coeff_raise_class f g hB hD hcB integral_loc_inj (Submodule.mkQ_surjective _) he 1 3
  · exact split_divisible_vanish B hB hcB (threeLoc_three_bijective A) 2
  · exact split_trivial_top D hD hcD (locCoker_primary A) hTrivD a ha ha'

private lemma primary_nat_inverse {A : Type*} [AddCommGroup A] (a : A)
    {j c : ℕ} (ha : 3 ^ j • a = 0) (hc : Nat.Coprime 3 c) :
    c • (Nat.gcdB (3 ^ j) c • a) = a := by
  have he := Nat.gcd_eq_gcd_ab (3 ^ j) c
  rw [(hc.pow_left j).gcd_eq_one, Nat.cast_one] at he
  have hm := congrArg (fun m : ℤ => m • a) he
  change (1 : ℤ) • a =
    (((3 ^ j : ℕ) : ℤ) * Nat.gcdA (3 ^ j) c + (c : ℤ) * Nat.gcdB (3 ^ j) c) • a at hm
  have hz : ((((3 ^ j : ℕ) : ℤ) * Nat.gcdA (3 ^ j) c) • a) = 0 := by
    rw [mul_comm, mul_zsmul, natCast_zsmul, ha, smul_zero]
  rw [one_zsmul, add_zsmul, hz, zero_add, mul_zsmul, natCast_zsmul] at hm
  exact hm.symm

set_option maxHeartbeats 1200000 in
private lemma locCoker_twisted_surj (A : TopRep.{u} ℤ (LG.{u} ⧸ H3.{u}))
    (hA : DiscreteTopology A)
    (hc : Continuous (fun ga : (LG.{u} ⧸ H3.{u}) × A => A.ρ ga.1 ga.2))
    (a : locCokerRep A) :
    ∃ b : locCokerRep A, 4 • (locCokerRep A).ρ quotientGenerator b - b = a := by
  let S := (quotientEquiv.{u}.symm : Q3 →ₜ* (LG.{u} ⧸ H3.{u})).comp
    (rightOnly (fun _ : Unit => (1 : Z3)))
  obtain ⟨x, rfl⟩ := (threeLocι A).range.mkQ_surjective a
  induction x using LocalizedModule.induction_on with
  | _ y s =>
    obtain ⟨k, hk⟩ := coordinate_period A S hA hc 0 y
    let m := 3 ^ k
    change A.ρ (quotientGenerator ^ m) y = y at hk
    have hm : 0 < m := pow_pos (by decide) _
    have hfour : 1 < (4 : ℕ) ^ m := one_lt_pow₀ (by decide) (Nat.ne_of_gt hm)
    obtain ⟨l, c, hcop, he⟩ := Nat.exists_eq_pow_mul_and_not_dvd
      (Nat.ne_of_gt (Nat.sub_pos_of_lt hfour)) 3 (by decide)
    let t : ThreePowers := ⟨3 ^ l, ⟨l, rfl⟩⟩
    let P : Submodule ℤ (threeLocRep A) := (threeLocι A).range
    let b : locCokerRep A := P.mkQ (LocalizedModule.mk y (t * s))
    have hb : (locCokerRep A).ρ (quotientGenerator ^ m) b = b := by
      change P.mkQ ((threeLocRep A).ρ (quotientGenerator ^ m)
        (LocalizedModule.mk y (t * s))) = b
      rw [threeLoc_rho_mk, hk]
    have hpow : (3 ^ l : ℕ) • b = P.mkQ (LocalizedModule.mk y s) := by
      change (3 ^ l : ℕ) • P.mkQ (LocalizedModule.mk y (t * s)) = _
      rw [← map_nsmul, loc_denominator_cancel y s t]
    obtain ⟨j, hj⟩ := locCoker_primary A b
    let z : locCokerRep A := Nat.gcdB (3 ^ j) c • b
    have hz : (locCokerRep A).ρ (quotientGenerator ^ m) z = z := by
      dsimp only [z]
      rw [map_zsmul, hb]
    have hc' : c • z = b := primary_nat_inverse b hj
      ((Nat.Prime.coprime_iff_not_dvd (by decide)).mpr hcop)
    apply twisted_diff_of_period (locCokerRep A) quotientGenerator _ m z hz
    rw [he, Nat.mul_comm (3 ^ l) c, mul_nsmul, hc', hpow]

set_option maxHeartbeats 1600000 in
private lemma split_quotient_upper (n : ℕ) (A : TopRep.{u} ℤ (LG.{u} ⧸ H3.{u}))
    (hn : 2 < n) (hA : DiscreteTopology A)
    (hc : Continuous (fun ga : (LG.{u} ⧸ H3.{u}) × A => A.ρ ga.1 ga.2)) :
    ¬ HasPClass 3 n A := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 3 := ⟨n - 3, by omega⟩
  let P := (threeLocι A).ker
  let R := locKernelRep A hA
  let I := locImageRep A
  let B := threeLocRep A
  let D := locCokerRep A
  let f : R ⟶ A := subCoeffInclusion A P (threeLoc_ker_stable A) hA
  let g : A ⟶ I := quotCoeffProjection A P (threeLoc_ker_stable A) hA
  let i : I ⟶ B := locImageMap A
  let j : B ⟶ D := locCokerMap A
  have hR : DiscreteTopology R := subCoeffRep_discrete A P (threeLoc_ker_stable A) hA
  have hI := quotCoeffRep_discrete A P (threeLoc_ker_stable A)
  have hB : DiscreteTopology B := threeLocRep_discrete A
  have hD : DiscreteTopology D := quotCoeffRep_discrete B _ _
  have hcR := subCoeffRep_continuous A P (threeLoc_ker_stable A) hA hc
  have hcB := threeLocRep_continuous A hA hc
  have hcD := quotCoeffRep_continuous B _ (threeLoc_range_stable A) hB hcB
  have hRprimary (b : R) : ∃ l : ℕ, 3 ^ l • b = 0 := by
    obtain ⟨l, hl⟩ := threeLoc_ker_primary A b.val b.property
    exact ⟨l, Subtype.ext hl⟩
  have hRv := (quotient_torsion_top R hR hcR hRprimary).1 (k+2) (by omega)
  have hDv : ∀ x : AmbientH D ⊤ (k + 2), x = 0 := by
    have hcalc := quotient_torsion_top D hD hcD (locCoker_primary A)
    cases k with
    | zero => exact hcalc.2 (locCoker_twisted_surj A hA hc)
    | succ k => exact hcalc.1 (k + 2) (by omega)
  have hfun : Function.Injective (coeffAmbient g (k + 3)) :=
    coeff_middle_injective f g hA hI hc Subtype.val_injective P.mkQ_surjective
      (sub_quot_exact A P (threeLoc_ker_stable A) hA) (k+2) hRv
  have hfun' : Function.Injective (coeffAmbient i (k + 3)) :=
    coeff_first_injective i j hB hD hcB (locImageMap_inj A) (Submodule.mkQ_surjective _)
      (locImage_exact A) (k+1) hDv
  rintro ⟨x, hx, hkill⟩
  obtain ⟨z, hzne, hzk⟩ := (hasPClass_iff_ambient A (k+2) 3).mp ⟨x, hx, hkill⟩
  apply hzne
  apply hfun
  apply hfun'
  rw [map_zero, map_zero]
  apply ambient_no_three_of_div B hB (threeLoc_three_bijective A) (k+2)
  rw [← map_nsmul, ← map_nsmul, hzk, map_zero, map_zero]

end DiscreteCoefficient

-- These are the degree calculations needed for the split p-adic example.
private lemma splitExampleCohomology :
    HasPClass 3 4 (integralRep LG.{u}) ∧
      (∀ (n : ℕ) (A : TopRep ℤ (LG.{u} ⧸ H3.{u})),
        2 < n → DiscreteTopology A →
        Continuous (fun ga : (LG.{u} ⧸ H3.{u}) × A => A.ρ ga.1 ga.2) →
        ¬ HasPClass 3 n A) :=
  ⟨split_integral_top, split_quotient_upper⟩

private lemma example_quotient_cd_ne_zero : cdP 3 (LG.{u} ⧸ H3.{u}) ≠ 0 :=
  ne_of_gt (lt_of_lt_of_le (by simp : (0 : ℕ∞) < 1)
    (one_le_cd_of_char (by decide) (fun a : ULift.{u} (ZMod 3) => by
      apply ULift.down_injective
      change 3 • a.down = 0
      rw [nsmul_eq_mul, ZMod.natCast_self, zero_mul]) ((AddEquiv.ulift.symm.toAddMonoidHom.toMultiplicative).comp quotientChar)
      (continuous_uliftUp.comp continuous_quotientChar) (by
        obtain ⟨g, hg⟩ := nontrivial_quotientChar
        exact ⟨g, fun he => hg (congrArg (fun z => Multiplicative.ofAdd z.toAdd.down) he)⟩)))

private lemma example_scd_lower : 4 ≤ scdP 3 LG.{u} := by
  unfold scdP
  exact le_iSup_of_le 4 (le_iSup_of_le
    ⟨integralRep LG.{u}, inferInstance, continuous_snd, splitExampleCohomology.1⟩ le_rfl)

private lemma example_quotient_scd_upper : scdP 3 (LG.{u} ⧸ H3.{u}) ≤ 2 := by
  refine iSup_le fun n => iSup_le ?_
  rintro ⟨A, hd, hc, hclass⟩
  have hn : n ≤ 2 := le_of_not_gt fun hn => splitExampleCohomology.2 n A hn hd hc hclass
  exact_mod_cast hn

private lemma example_kernel_cd_upper : cdP 3 H3.{u} ≤ 1 := by
  refine iSup_le fun n => iSup_le ?_
  rintro ⟨A, hd, hc, ht, hclass⟩
  have hn : n ≤ 1 := le_of_not_gt fun hn => kernel_no_pClass n A hn hd hc ht hclass
  exact_mod_cast hn

private lemma disproofAtUniverse : ¬ (type_of% @OMA.S_mo_292653.main.{u}) := by
  intro h
  have hbound := h 3 (by decide) LG.{u} H3.{u} isClosed_H3 example_quotient_cd_ne_zero
  have hfour : (4 : ℕ∞) ≤ 2 + 1 := example_scd_lower.trans
    (hbound.trans (add_le_add example_quotient_scd_upper example_kernel_cd_upper))
  norm_num at hfour

end Mo292653

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_292653.main) :=
  Mo292653.disproofAtUniverse
