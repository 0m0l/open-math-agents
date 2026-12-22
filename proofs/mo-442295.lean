import OMAStatements.S_mo_442295

/-
Gregory Arone's counterexample uses the quotient of a contractible space
by a free action of the group of order two.
https://mathoverflow.net/questions/442295#comment1141586_442295

Crux: For every universe u, for every E B : TopCat.{u}, p : E ⟶ B, and j : E ⟶ E,
if p is a surjective covering map, j ≫ j = 𝟙 E, j ≫ p = p, and
∀ x y : E, p x = p y → x = y ∨ x = j y, then for every n : ℕ,
if H_n(E; ℚ) is the zero module then H_n(B; ℚ) is the zero module,
where H_n is the unreduced singular homology functor with coefficients
in ModuleCat.of ℚ (ULift.{u} ℚ). The sum of the two lifts of each
simplex defines a chain map whose composite with projection is twice
the identity.
-/

open AlgebraicTopology CategoryTheory CategoryTheory.Limits Opposite
open Set Topology
open scoped Simplicial BigOperators unitInterval

namespace Mo442295

universe u

noncomputable section

private abbrev Q := ModuleCat.of ℚ (ULift.{u} ℚ)
private abbrev S (X : TopCat.{u}) := TopCat.toSSet.obj X
private abbrev H (X : TopCat.{u}) (n : ℕ) :=
  ((singularHomologyFunctor (ModuleCat.{u} ℚ) n).obj Q).obj X

section Transfer

variable {E B : TopCat.{u}} (p : E ⟶ B) (j : E ⟶ E)
variable (hp : IsCoveringMap p) (hs : Function.Surjective p)
variable (hj : j ≫ j = 𝟙 E) (hjp : j ≫ p = p)
variable (horbit : ∀ x y : E, p x = p y → x = y ∨ x = j y)

private abbrev Smpl (X : TopCat.{u}) (n : ℕ) := (S X) _⦋n⦌
private abbrev Dom (n : ℕ) := SimplexCategory.toTop.{u}.obj ⦋n⦌

private lemma dom_contractible (n : ℕ) : ContractibleSpace (Dom.{u} n) := by
  letI : ContractibleSpace (stdSimplex ℝ (Fin (n+1))) :=
    (convex_stdSimplex ℝ _).contractibleSpace ⟨_, single_mem_stdSimplex ℝ 0⟩
  change ContractibleSpace (ULift.{u} (stdSimplex ℝ (Fin (n+1))))
  exact Homeomorph.ulift.contractibleSpace

private lemma dom_locallyPathConnected (n : ℕ) : LocallyPathConnectedSpace (Dom.{u} n) := by
  letI : LocallyPathConnectedSpace (stdSimplex ℝ (Fin (n+1))) :=
    (convex_stdSimplex ℝ _).locallyPathConnectedSpace
  change LocallyPathConnectedSpace (ULift.{u} (stdSimplex ℝ (Fin (n+1))))
  exact Homeomorph.ulift.isOpenEmbedding.locallyPathConnectedSpace

private abbrev asMap {X : TopCat.{u}} {n : ℕ} (s : Smpl X n) : Dom.{u} n ⟶ X := s.down

private def vertex (n : ℕ) : Dom.{u} n := ⟨⟨_, single_mem_stdSimplex ℝ 0⟩⟩

include hp hs in
private lemma simplex_lifts {n : ℕ} (s : Smpl B n) :
    ∃ e : Smpl E n, (TopCat.toSSet.map p).app _ e = s := by
  letI := dom_contractible n
  letI := dom_locallyPathConnected n
  obtain ⟨e, he⟩ := hs (asMap s (vertex n))
  obtain ⟨f, hf, _⟩ := hp.existsUnique_continuousMap_lifts (asMap s).hom (vertex n) e he
  refine ⟨⟨TopCat.ofHom f⟩, ?_⟩
  apply ULift.ext
  change TopCat.ofHom f ≫ p = asMap s
  ext x
  exact congrFun hf.2 x

private def liftSimplex {n : ℕ} (s : Smpl B n) : Smpl E n :=
  (simplex_lifts p hp hs s).choose

private lemma map_liftSimplex {n : ℕ} (s : Smpl B n) :
    (TopCat.toSSet.map p).app _ (liftSimplex p hp hs s) = s :=
  (simplex_lifts p hp hs s).choose_spec

private abbrev deck {n : ℕ} (s : Smpl E n) : Smpl E n :=
  (TopCat.toSSet.map j).app _ s

include hj in
private lemma deck_deck {n : ℕ} (s : Smpl E n) :
    deck j (deck j s) = s := by
  change ULift.up ((asMap s ≫ j) ≫ j) = s
  simpa only [Category.assoc, hj, Category.comp_id] using (ULift.up_down s)

include hjp in
private lemma map_deck {n : ℕ} (s : Smpl E n) :
    (TopCat.toSSet.map p).app _ (deck j s) = (TopCat.toSSet.map p).app _ s := by
  change ULift.up ((asMap s ≫ j) ≫ p) = ULift.up (asMap s ≫ p)
  simp [Category.assoc, hjp]

include hp hjp horbit in
private lemma simplex_orbit {n : ℕ} (a b : Smpl E n)
    (h : (TopCat.toSSet.map p).app _ a = (TopCat.toSSet.map p).app _ b) :
    a = b ∨ a = deck j b := by
  letI := dom_contractible n
  have hMap : (p ∘ (asMap a : Dom.{u} n → E)) = p ∘ (asMap b : Dom.{u} n → E) := by
    exact congrArg (fun s : Smpl B n => (asMap s : Dom.{u} n → B)) h
  have lift_unique (c : Smpl E n)
      (hc : (p ∘ (asMap a : Dom.{u} n → E)) = p ∘ (asMap c : Dom.{u} n → E))
      (hv : asMap a (vertex n) = asMap c (vertex n)) : a = c := by
    have he := hp.eq_of_comp_eq (asMap a).hom.continuous (asMap c).hom.continuous hc (vertex n) hv
    apply ULift.ext
    change asMap a = asMap c
    ext x
    exact congrFun he x
  rcases horbit _ _ (congrFun hMap (vertex n)) with hv | hv
  · exact Or.inl (lift_unique b hMap hv)
  · apply Or.inr
    apply lift_unique (deck j b) _ hv
    rw [hMap]
    exact (congrArg (fun s : Smpl B n => (asMap s : Dom.{u} n → B)) (map_deck p j hjp b)).symm

include hjp horbit in
private lemma face_lift_orbit {n : ℕ} (s : Smpl B (n+1)) (i : Fin (n+2)) :
    (S E).δ i (liftSimplex p hp hs s) = liftSimplex p hp hs ((S B).δ i s) ∨
    (S E).δ i (liftSimplex p hp hs s) = deck j (liftSimplex p hp hs ((S B).δ i s)) := by
  apply simplex_orbit p j hp hjp horbit
  change (TopCat.toSSet.map p).app _ ((S E).map (SimplexCategory.δ i).op _) = _
  rw [NatTrans.naturality_apply, map_liftSimplex, map_liftSimplex]
  rfl

private lemma face_deck {n : ℕ} (e : Smpl E (n+1)) (i : Fin (n+2)) :
    (S E).δ i (deck j e) = deck j ((S E).δ i e) :=
  NatTrans.naturality_apply (TopCat.toSSet.map j) (SimplexCategory.δ i).op e

private def transferAt (n : ℕ) : ((S B).chainComplex Q).X n ⟶ ((S E).chainComplex Q).X n :=
  Sigma.desc fun s =>
    (S E).ιChainComplex (liftSimplex p hp hs s) +
      (S E).ιChainComplex (deck j (liftSimplex p hp hs s))

private lemma transferAt_apply (n : ℕ) (s : Smpl B n) :
    (S B).ιChainComplex s ≫ transferAt p j hp hs n =
      (S E).ιChainComplex (liftSimplex p hp hs s) +
        (S E).ιChainComplex (deck j (liftSimplex p hp hs s)) := by
  exact Sigma.ι_desc _ _

include hj hjp horbit in
private def transfer : (S B).chainComplex Q ⟶ (S E).chainComplex Q :=
  ChainComplex.ofHom (transferAt p j hp hs) fun n => by
    apply SSet.chainComplex_hom_ext
    intro s
    simp only [← Category.assoc, transferAt_apply, Preadditive.add_comp, SSet.ιChainComplex_d,
      Preadditive.sum_comp, Preadditive.zsmul_comp, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    rw [← smul_add, face_deck]
    rcases face_lift_orbit p j hp hs hjp horbit s i with h | h
    · rw [h]
    · rw [h, deck_deck j hj]
      congr 1
      exact add_comm _ _

include hjp in
private lemma transferAt_double (n : ℕ) :
    transferAt p j hp hs n ≫ (SSet.chainComplexMap (TopCat.toSSet.map p) Q).f n =
      𝟙 _ + 𝟙 _ := by
  apply SSet.chainComplex_hom_ext
  intro s
  simp only [← Category.assoc, transferAt_apply, Preadditive.add_comp,
    SSet.ι_chainComplexMap_f, map_deck p j hjp, map_liftSimplex, Preadditive.comp_add,
    Category.comp_id]

include hp hs hj hjp horbit in
private lemma transfer_double :
    transfer p j hp hs (hj := hj) (hjp := hjp) (horbit := horbit) ≫ SSet.chainComplexMap (TopCat.toSSet.map p) Q =
      𝟙 _ + 𝟙 _ := by
  apply HomologicalComplex.Hom.ext
  funext n
  exact transferAt_double p j hp hs hjp n

include hp hs hj hjp horbit in
private lemma zero_homology_of_cover (n : ℕ) (he : IsZero (H E n)) : IsZero (H B n) := by
  let tr := transfer p j hp hs (hj := hj) (hjp := hjp) (horbit := horbit)
  have hz : HomologicalComplex.homologyMap tr n = (0 : H B n ⟶ H E n) :=
    he.eq_of_tgt _ _
  have h := congrArg (fun f => HomologicalComplex.homologyMap f n)
    (transfer_double p j (hp := hp) (hs := hs) (hj := hj) (hjp := hjp) (horbit := horbit))
  change HomologicalComplex.homologyMap (tr ≫ _) n = _ at h
  rw [HomologicalComplex.homologyMap_comp, HomologicalComplex.homologyMap_add,
    HomologicalComplex.homologyMap_id, hz] at h
  let proj : H E n ⟶ H B n :=
    HomologicalComplex.homologyMap (SSet.chainComplexMap (TopCat.toSSet.map p) Q) n
  change (0 : H B n ⟶ H E n) ≫ proj = 𝟙 _ + 𝟙 _ at h
  rw [zero_comp] at h
  rw [ModuleCat.isZero_iff_subsingleton]
  refine ⟨fun a b => ?_⟩
  have vanishes (x : H B n) : x = 0 := by
    have hx := congrArg (fun f : H B n ⟶ H B n => f x) h
    change (0 : H B n) = x + x at hx
    rw [← two_smul ℚ x] at hx
    exact (smul_eq_zero.mp hx.symm).resolve_left (by norm_num)
  rw [vanishes a, vanishes b]

end Transfer

private abbrev Punct := {x : ℕ → ℝ // x ≠ 0}
private abbrev SignGroup := rootsOfUnity 2 ℝ

private def minus : SignGroup :=
  rootsOfUnity.mkOfPowEq (-1 : ℝ) (by norm_num)

private lemma sign_cases (g : SignGroup) : g = 1 ∨ g = minus := by
  rcases sq_eq_one_iff.mp ((mem_rootsOfUnity' 2 _).mp g.property) with h | h
  · exact Or.inl (Subtype.ext (Units.ext h))
  · exact Or.inr (Subtype.ext (Units.ext h))

private lemma minus_mul_minus : minus * minus = 1 := by
  apply Subtype.ext
  apply Units.ext
  change (-1 : ℝ) * -1 = 1
  norm_num

private lemma minus_apply (x : Punct) (n : ℕ) : (minus • x).val n = -(x.val n) := by
  change (-1 : ℝ) * x.val n = _
  simp

private instance : ContinuousConstSMul SignGroup Punct where
  continuous_const_smul g :=
    ((continuous_const_smul ((g : ℝˣ) : ℝ)).comp continuous_subtype_val).subtype_mk _

private abbrev Base := Quotient (MulAction.orbitRel SignGroup Punct)
private abbrev qFun : Punct → Base := Quotient.mk''
private abbrev E₀ : TopCat.{u} := TopCat.of (ULift.{u} Punct)
private abbrev B₀ : TopCat.{u} := TopCat.of (ULift.{u} Base)

private lemma quotient_cover : IsQuotientCoveringMap qFun SignGroup where
  toIsQuotientMap := isQuotientMap_quotient_mk'
  continuous_const_smul := continuous_const_smul
  apply_eq_iff_mem_orbit := Quotient.eq''
  disjoint x := by
    obtain ⟨n, hn⟩ : ∃ n, x.val n ≠ 0 := by
      by_contra! h
      exact x.property (funext h)
    let U : Set Punct := {y | 0 < x.val n * y.val n}
    have hcont : Continuous (fun y : Punct => x.val n * y.val n) :=
      continuous_const.mul ((continuous_apply n).comp continuous_subtype_val)
    have hU : U ∈ 𝓝 x :=
      (isOpen_lt continuous_const hcont).mem_nhds (mul_self_pos.mpr hn)
    refine ⟨U, hU, fun g hg => ?_⟩
    rcases sign_cases g with rfl | rfl
    · rfl
    · obtain ⟨_, ⟨y, hy, rfl⟩, hgy⟩ := hg
      change 0 < x.val n * (minus • y).val n at hgy
      rw [minus_apply, mul_neg] at hgy
      exact (not_lt_of_gt (show 0 < x.val n * y.val n from hy) (neg_pos.mp hgy)).elim

private def q : E₀.{u} ⟶ B₀.{u} := TopCat.ofHom
  ⟨fun x => ⟨qFun x.down⟩,
    continuous_uliftUp.comp (quotient_cover.continuous.comp continuous_uliftDown)⟩

private lemma qCover : IsCoveringMap q.{u} :=
  (quotient_cover.isCoveringMap.comp_homeomorph Homeomorph.ulift).homeomorph_comp
    Homeomorph.ulift.symm

private lemma qSurjective : Function.Surjective q.{u} := by
  intro b
  obtain ⟨x, hx⟩ := quotient_cover.surjective b.down
  exact ⟨⟨x⟩, ULift.ext _ _ hx⟩

private def negMap : E₀.{u} ⟶ E₀.{u} := TopCat.ofHom
  ⟨fun x => ⟨minus • x.down⟩,
    continuous_uliftUp.comp ((continuous_const_smul minus).comp continuous_uliftDown)⟩

private lemma negMap_sq : negMap.{u} ≫ negMap.{u} = 𝟙 E₀.{u} := by
  ext x : 1
  apply ULift.ext
  change minus • (minus • x.down) = x.down
  rw [← mul_smul, minus_mul_minus, one_smul]

private lemma negMap_q : negMap.{u} ≫ q.{u} = q.{u} := by
  ext x : 1
  apply ULift.ext
  exact quotient_cover.map_smul minus

private lemma q_orbit (x y : E₀.{u}) (h : q x = q y) : x = y ∨ x = negMap y := by
  obtain ⟨g, hg⟩ := quotient_cover.apply_eq_iff_mem_orbit.mp (congrArg ULift.down h)
  rcases sign_cases g with rfl | rfl
  · exact Or.inl (ULift.ext _ _ ((one_smul _ _).symm.trans hg).symm)
  · exact Or.inr (ULift.ext _ _ hg.symm)

private def firstVector (n : ℕ) : ℝ := if n = 0 then 1 else 0

private def basePoint : Punct :=
  ⟨firstVector, fun h => by have he := congrFun h 0; norm_num [firstVector] at he⟩

private def chosenPoint : E₀.{u} := ⟨basePoint⟩

private def shift (x : ℕ → ℝ) (n : ℕ) : ℝ :=
  match n with
  | 0 => 0
  | n+1 => x n

private lemma shift_ne_zero {x : ℕ → ℝ} (hx : x ≠ 0) : shift x ≠ 0 := by
  intro h
  exact hx (funext fun n => congrFun h (n+1))

private lemma continuous_shift : Continuous shift := by
  apply continuous_pi
  rintro (_ | n)
  · exact continuous_const
  · exact continuous_apply n

private def shiftMap : C(Punct, Punct) where
  toFun x := ⟨shift x.val, shift_ne_zero x.property⟩
  continuous_toFun :=
    (continuous_shift.comp continuous_subtype_val).subtype_mk _

private lemma hom_first_ne_zero (x : Punct) (t : I) :
    (1 - (t : ℝ)) • x.val + (t : ℝ) • shift x.val ≠ 0 := by
  intro h
  by_cases ht : (t : ℝ) = 1
  · exact shift_ne_zero x.property (by simpa [ht] using h)
  · have hc : 1 - (t : ℝ) ≠ 0 := sub_ne_zero.mpr (Ne.symm ht)
    apply x.property
    funext n
    induction n with
    | zero =>
        have hn := congrFun h 0
        simp [shift, hc] at hn
        exact hn
    | succ n ih =>
        have hn := congrFun h (n+1)
        have ih' : x.val n = 0 := ih
        simp [shift, hc, ih'] at hn
        exact hn

private def hom_first : (ContinuousMap.id Punct).Homotopy shiftMap where
  toFun tx := ⟨(1 - (tx.1 : ℝ)) • tx.2.val + (tx.1 : ℝ) • shift tx.2.val,
    hom_first_ne_zero tx.2 tx.1⟩
  continuous_toFun := by
    apply Continuous.subtype_mk
    have hc : Continuous (fun tx : I × Punct => shift tx.2.val) :=
      continuous_shift.comp (continuous_subtype_val.comp continuous_snd)
    fun_prop
  map_zero_left x := by
    apply Subtype.ext
    simp
  map_one_left x := by
    apply Subtype.ext
    simp [shiftMap]

private lemma hom_second_ne_zero (x : Punct) (t : I) :
    (1 - (t : ℝ)) • shift x.val + (t : ℝ) • firstVector ≠ 0 := by
  intro h
  have ht : (t : ℝ) = 0 := by
    have hn := congrFun h 0
    simpa [shift, firstVector] using hn
  exact shift_ne_zero x.property (by simpa [ht] using h)

private def hom_second : shiftMap.Homotopy (ContinuousMap.const Punct basePoint) where
  toFun tx := ⟨(1 - (tx.1 : ℝ)) • shift tx.2.val + (tx.1 : ℝ) • firstVector,
    hom_second_ne_zero tx.2 tx.1⟩
  continuous_toFun := by
    apply Continuous.subtype_mk
    have hc : Continuous (fun tx : I × Punct => shift tx.2.val) :=
      continuous_shift.comp (continuous_subtype_val.comp continuous_snd)
    fun_prop
  map_zero_left x := by
    apply Subtype.ext
    simp [shiftMap]
  map_one_left x := by
    apply Subtype.ext
    simp [basePoint]

private instance : ContractibleSpace Punct :=
  (contractible_iff_id_nullhomotopic _).mpr ⟨basePoint, ⟨hom_first.trans hom_second⟩⟩

private instance : ContractibleSpace E₀.{u} := Homeomorph.ulift.contractibleSpace

private instance : PathConnectedSpace B₀.{u} :=
  qSurjective.pathConnectedSpace qCover.continuous

open OMA.S_mo_442295

private def hZeroConnected (X : TopCat.{u}) [PathConnectedSpace X] :
    H X 0 ≃ₗ[ℚ] ULift.{u} ℚ :=
  (asIso (X.singularHomology₀ε Q)).toLinearEquiv

private lemma hPositiveContractible (X : TopCat.{u}) [ContractibleSpace X]
    (n : ℕ) (hn : n ≠ 0) : IsZero (H X n) := by
  obtain ⟨x, ⟨h⟩⟩ := id_nullhomotopic X
  let U : TopCat.{u} := TopCat.of (ULift.{u} Unit)
  let f : X ⟶ U := TopCat.ofHom (ContinuousMap.const X ⟨()⟩)
  let g : U ⟶ X := TopCat.ofHom (ContinuousMap.const U x)
  have h' : TopCat.Homotopy (𝟙 X) (f ≫ g) := h
  have he := h'.congr_homologyMap_singularChainComplexFunctor Q n
  let F := (singularHomologyFunctor (ModuleCat.{u} ℚ) n).obj Q
  change F.map (𝟙 X) = F.map (f ≫ g) at he
  have hU : IsZero (F.obj U) :=
    isZero_singularHomologyFunctor_of_totallyDisconnectedSpace _ _ _ _ hn
  rw [F.map_id, F.map_comp, hU.eq_of_tgt (F.map f) 0, zero_comp] at he
  exact (IsZero.iff_id_eq_zero _).mpr he

private lemma cohomSubsingleton (X : TopCat.{u}) (n : ℕ) (h : IsZero (H X n)) :
    Subsingleton (RationalCohomology X n) := by
  letI := ModuleCat.subsingleton_of_isZero h
  change Subsingleton (Module.Dual ℚ (H X n))
  infer_instance

private lemma euler_of_homology (X : TopCat.{u}) {V : Type u}
    [AddCommGroup V] [Module ℚ V] [Module.Finite ℚ V]
    (h : ∀ n ≠ 0, IsZero (H X n)) (e : H X 0 ≃ₗ[ℚ] V) :
    HasFiniteRationalCohomology X ∧
      rationalEulerCharacteristic X = some (Module.finrank ℚ V : ℤ) := by
  letI : Module.Finite ℚ (H X 0) := Module.Finite.of_surjective e.symm.toLinearMap e.symm.surjective
  have hf : HasFiniteRationalCohomology X := by
    constructor
    · intro n
      by_cases hn : n = 0
      · subst n
        change Module.Finite ℚ (Module.Dual ℚ (H X 0))
        infer_instance
      · letI := cohomSubsingleton X n (h n hn)
        infer_instance
    · exact ⟨1, fun n hn => cohomSubsingleton X n (h n (by omega))⟩
  refine ⟨hf, ?_⟩
  rw [rationalEulerCharacteristic, if_pos hf]
  congr 1
  rw [finsum_eq_sum_of_support_subset _ (s := {0})]
  · simp only [Finset.sum_singleton, pow_zero, one_mul]
    change (Module.finrank ℚ (Module.Dual ℚ (H X 0)) : ℤ) = _
    rw [Subspace.dual_finrank_eq, e.finrank_eq]
  · intro n hn
    by_contra! hne
    have nz : n ≠ 0 := by simpa using hne
    letI := cohomSubsingleton X n (h n nz)
    exact hn (by simp [Module.finrank_zero_of_subsingleton])

private def qFiber : TopCat.{u} := Fiber q.hom (q chosenPoint)

private instance : DiscreteTopology qFiber.{u} :=
  (qCover (q chosenPoint)).discreteTopology_fiber

private def signEquiv : Bool ≃ SignGroup :=
  Equiv.ofBijective (fun b => if b then minus else 1) (by
    constructor
    · have hm : minus ≠ 1 := by
        intro h
        have hh := congrArg (fun g : SignGroup => ((g : ℝˣ) : ℝ)) h
        change (-1 : ℝ) = 1 at hh
        norm_num at hh
      intro a b h
      cases a <;> cases b <;> simp_all
    · intro g
      rcases sign_cases g with rfl | rfl
      · exact ⟨false, rfl⟩
      · exact ⟨true, rfl⟩)

private def fiberEquiv : qFiber.{u} ≃ Bool :=
  let downEquiv : qFiber.{u} ≃ qFun ⁻¹' {qFun basePoint} :=
    { toFun := fun x => ⟨x.val.down, congrArg ULift.down x.property⟩
      invFun := fun x => ⟨⟨x.val⟩, congrArg ULift.up x.property⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  downEquiv.trans ((quotient_cover.fiberEquivGroup ⟨basePoint, rfl⟩).trans signEquiv.symm)

private instance : Fintype qFiber.{u} := Fintype.ofEquiv Bool fiberEquiv.symm

private def hZeroFiber :
    H qFiber.{u} 0 ≃ₗ[ℚ] (qFiber.{u} →₀ ULift.{u} ℚ) := by
  exact (singularHomologyFunctorZeroOfTotallyDisconnectedSpace _ Q.{u} qFiber.{u} ≪≫
    (coproductIsCoproduct (fun _ : qFiber.{u} => Q.{u})).coconePointUniqueUpToIso
      (ModuleCat.finsuppCoconeIsColimit ℚ (ULift.{u} ℚ) qFiber)).toLinearEquiv

private lemma qSerre : IsSerreFibration q.{u}.hom := by
  intro n g H h
  let hc : IsCoveringMap q.{u} := qCover
  refine ⟨hc.liftHomotopy H g h, hc.liftHomotopy_zero H g h, ?_⟩
  intro t x
  exact congrFun (hc.liftHomotopy_lifts H g h) (t, x)


private lemma computeE :
    HasFiniteRationalCohomology E₀.{u} ∧ rationalEulerCharacteristic E₀.{u} = some 1 := by
  simpa [finrank_ulift] using
    euler_of_homology E₀ (hPositiveContractible E₀) (hZeroConnected E₀)

private lemma computeB :
    HasFiniteRationalCohomology B₀.{u} ∧ rationalEulerCharacteristic B₀.{u} = some 1 := by
  have h : ∀ n ≠ 0, IsZero (H B₀.{u} n) := fun n hn =>
    zero_homology_of_cover q negMap (hp := qCover) (hs := qSurjective)
      (hj := negMap_sq) (hjp := negMap_q) (horbit := q_orbit) n
      (hPositiveContractible E₀ n hn)
  simpa [finrank_ulift] using euler_of_homology B₀ h (hZeroConnected B₀)

private lemma computeFiber :
    HasFiniteRationalCohomology qFiber.{u} ∧ rationalEulerCharacteristic qFiber.{u} = some 2 := by
  have hf : Fintype.card qFiber.{u} = 2 := by simpa using Fintype.card_congr fiberEquiv
  have h : ∀ n ≠ 0, IsZero (H qFiber.{u} n) := fun n hn =>
    isZero_singularHomologyFunctor_of_totallyDisconnectedSpace _ _ _ _ hn
  simpa [Module.finrank_finsupp, finrank_ulift, hf] using
    euler_of_homology qFiber h hZeroFiber

end
end Mo442295

open Mo442295 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_442295.main) := by
  intro h
  have he := h E₀ B₀ q.hom (q chosenPoint) qSerre computeFiber.1 computeB.1
  change OMA.S_mo_442295.rationalEulerCharacteristic E₀ =
    Option.map₂ (· * ·) (OMA.S_mo_442295.rationalEulerCharacteristic qFiber)
      (OMA.S_mo_442295.rationalEulerCharacteristic B₀) at he
  rw [computeE.2, computeFiber.2, computeB.2] at he
  norm_num [Option.map₂] at he
