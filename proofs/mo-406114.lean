import OMAStatements.S_mo_406114

open AlgebraicGeometry CategoryTheory Limits
open scoped AlgebraicGeometry
open OMA.S_mo_406114

namespace OMA.P_mo_406114

noncomputable section

abbrev base : Scheme.{0} := Spec (CommRingCat.of ℤ)

abbrev profiniteBase : Scheme.{0} := Spec (CommRingCat.of ZHat)

abbrev profiniteMap : profiniteBase ⟶ base := completionMap

abbrev sp (R : Type) [CommRing R] : Scheme.{0} := Spec (.of R)

def intMap (R : Type) [CommRing R] : sp R ⟶ base :=
  Spec.map (CommRingCat.ofHom (Int.castRingHom R))

lemma int_unique {R : Type} [CommRing R] (f : sp R ⟶ base) : f = intMap R := by
  obtain ⟨φ, rfl⟩ := Spec.map_surjective f
  congr 1
  ext1
  exact RingHom.ext_int _ _

abbrev D (n : ℕ) : Scheme.{0} := sp (Localization.Away (n : ℤ))

def away (n : ℕ) : D n ⟶ base :=
  Spec.map (CommRingCat.ofHom (algebraMap ℤ (Localization.Away (n : ℤ))))

instance (n : ℕ) : IsOpenImmersion (away n) := by
  unfold away
  infer_instance

def toAway (R : Type) [CommRing R] (n : ℕ) (h : IsUnit (n : R)) : sp R ⟶ D n :=
  Spec.map (CommRingCat.ofHom
    (IsLocalization.Away.lift (S := Localization.Away (n : ℤ))
      (g := Int.castRingHom R) (n : ℤ) (by simpa using h)))

@[simp]
lemma toAway_comp (R : Type) [CommRing R] (n : ℕ) (h : IsUnit (n : R)) :
    toAway R n h ≫ away n = intMap R := by
  simp only [toAway, away, intMap, ← Spec.map_comp, ← CommRingCat.ofHom_comp,
    IsLocalization.Away.lift_comp]

lemma unit_of_toAway {R : Type} [CommRing R] {n : ℕ} (t : sp R ⟶ D n)
    (ht : t ≫ away n = intMap R) : IsUnit (n : R) := by
  obtain ⟨φ, rfl⟩ := Spec.map_surjective t
  have hf := Spec.map_injective (by simpa only [away, intMap, ← Spec.map_comp] using ht)
  have he := congrArg (fun ψ : CommRingCat.of ℤ ⟶ CommRingCat.of R => ψ.hom (n : ℤ)) hf
  have hu := (IsLocalization.Away.algebraMap_isUnit (S := Localization.Away (n : ℤ))
    (n : ℤ)).map φ.hom
  change φ.hom (algebraMap ℤ (Localization.Away (n : ℤ)) (n : ℤ)) = ((n : ℤ) : R) at he
  rw [Int.cast_natCast] at he
  exact he ▸ hu

abbrev line (S : Scheme.{0}) := 𝔸(Fin 1; S)

abbrev pr (S : Scheme.{0}) : line S ⟶ S := line S ↘ S

/-- The two summands lie over complementary choices of the primes to invert. -/
abbrev bad : Scheme.{0} := D 2 ⨿ line (D 3)

def badMap : bad ⟶ base := coprod.desc (away 2) (pr (D 3) ≫ away 3)

@[simp]
lemma bad_inl : (coprod.inl : D 2 ⟶ bad) ≫ badMap = away 2 := by
  unfold badMap
  exact coprod.inl_desc (away 2) (pr (D 3) ≫ away 3)

@[simp]
lemma bad_inr : (coprod.inr : line (D 3) ⟶ bad) ≫ badMap = pr (D 3) ≫ away 3 := by
  unfold badMap
  exact coprod.inr_desc (away 2) (pr (D 3) ≫ away 3)

lemma badMap_ft : LocallyOfFiniteType badMap := by
  let C : Scheme.OpenCover.{0, 0} bad := coprodOpenCover.{0} (D 2) (line (D 3))
  have hAffine (i : C.I₀) : IsAffine (C.X i) := by
    change IsAffine ((coprodOpenCover.{0} (D 2) (line (D 3))).X i)
    rcases i with i | i
    · change IsAffine (D 2)
      infer_instance
    · change IsAffine (line (D 3))
      infer_instance
  refine (HasRingHomProperty.iff_of_source_openCover (P := @LocallyOfFiniteType)
    (f := badMap) C).2 fun i => ?_
  have hf : LocallyOfFiniteType (C.f i ≫ badMap) := by
    rcases i with i | i
    · change LocallyOfFiniteType (coprod.inl ≫ badMap)
      rw [bad_inl]
      infer_instance
    · change LocallyOfFiniteType (coprod.inr ≫ badMap)
      rw [bad_inr]
      infer_instance
  exact HasRingHomProperty.appTop _ _ hf

lemma badMap_qc : QuasiCompact badMap := by
  rw [quasiCompact_iff_compactSpace]
  exact (coprodMk (D 2) (line (D 3))).surjective.compactSpace
    (coprodMk (D 2) (line (D 3))).continuous

lemma padic_unit_iff (p n : ℕ) [Fact p.Prime] :
    IsUnit (n : ℤ_[p]) ↔ p.Coprime n :=
  PadicInt.isUnit_iff.trans PadicInt.norm_natCast_eq_one_iff

def localPoint (p : {n : ℕ // n.Prime}) :
    sp (@PadicInt p.val ⟨p.property⟩) ⟶ bad := by
  letI : Fact p.val.Prime := ⟨p.property⟩
  by_cases hp : p.val = 2
  · have hu : IsUnit (3 : ℤ_[p.val]) := (padic_unit_iff _ _).2 (by rw [hp]; decide)
    exact AffineSpace.homOfVector (toAway (ℤ_[p.val]) 3 hu) 0 ≫ coprod.inr
  · have hu : IsUnit (2 : ℤ_[p.val]) := (padic_unit_iff _ _).2
      ((p.property.coprime_iff_not_dvd).2 fun hd =>
        hp ((Nat.dvd_prime Nat.prime_two).1 hd |>.resolve_left p.property.ne_one))
    exact toAway (ℤ_[p.val]) 2 hu ≫ coprod.inl

lemma localPoint_comp (p : {n : ℕ // n.Prime}) :
    localPoint p ≫ badMap = intMap (@PadicInt p.val ⟨p.property⟩) := by
  unfold localPoint
  split <;> simp [Category.assoc]

abbrev padicR (p : {n : ℕ // n.Prime}) := CommRingCat.of (@PadicInt p.val ⟨p.property⟩)

lemma bad_profinite_point : ∃ x : profiniteBase ⟶ bad, x ≫ badMap = profiniteMap := by
  classical
  obtain ⟨x, hx⟩ := pointsPi_surjective padicR bad localPoint
  refine ⟨x, pointsPi_injective padicR base ?_⟩
  funext p
  have he := congrFun hx p
  change Spec.map (CommRingCat.ofHom (Pi.evalRingHom (fun q => padicR q) p)) ≫ x =
    localPoint p at he
  change _ ≫ x ≫ badMap = _ ≫ profiniteMap
  rw [← Category.assoc, he, localPoint_comp]
  exact (int_unique _).symm

lemma factor_coprod {T A B : Scheme.{0}} [PreconnectedSpace T] (t : T ⟶ A ⨿ B) :
    (∃ u : T ⟶ A, u ≫ coprod.inl = t) ∨
    (∃ u : T ⟶ B, u ≫ coprod.inr = t) := by
  classical
  have hc := isCompl_range_inl_inr A B
  let U : Set T := t ⁻¹' Set.range (coprod.inl : A ⟶ A ⨿ B)
  have hU : IsClopen U := by
    refine ⟨?_, (coprod.inl : A ⟶ A ⨿ B).isOpenMap.isOpen_range.preimage t.continuous⟩
    have hc' := hc.symm.eq_compl
    have ho := (coprod.inr : B ⟶ A ⨿ B).isOpenMap.isOpen_range
    rw [hc'] at ho
    simpa only [U, compl_compl] using ho.isClosed_compl.preimage t.continuous
  rcases Set.eq_empty_or_nonempty U with h | h
  · right
    have hs : Set.range t ⊆ Set.range (coprod.inr : B ⟶ A ⨿ B) := by
      rintro _ ⟨x, rfl⟩
      rw [hc.symm.eq_compl]
      exact fun hx => Set.notMem_empty x (h ▸ hx)
    exact ⟨IsOpenImmersion.lift _ _ hs, IsOpenImmersion.lift_fac _ _ hs⟩
  · left
    have hs : Set.range t ⊆ Set.range (coprod.inl : A ⟶ A ⨿ B) := by
      rintro _ ⟨x, rfl⟩
      change x ∈ U
      rw [hU.eq_univ h]
      exact Set.mem_univ x
    exact ⟨IsOpenImmersion.lift _ _ hs, IsOpenImmersion.lift_fac _ _ hs⟩

def point {X S T : Scheme.{0}} (f : X ⟶ S) (a : T ⟶ S) (x : T ⟶ X)
    (h : x ≫ f = a) : T ⟶ pullback f a :=
  pullback.lift x (𝟙 T) (by simpa using h)

@[simp]
lemma point_fst {X S T : Scheme.{0}} {f : X ⟶ S} {a : T ⟶ S} {x : T ⟶ X}
    (h : x ≫ f = a) : point f a x h ≫ pullback.fst f a = x :=
  pullback.lift_fst _ _ _

@[simp]
lemma point_snd {X S T : Scheme.{0}} {f : X ⟶ S} {a : T ⟶ S} {x : T ⟶ X}
    (h : x ≫ f = a) : point f a x h ≫ pullback.snd f a = 𝟙 T :=
  pullback.lift_snd _ _ _

def changeMap {X S T U : Scheme.{0}} (f : X ⟶ S) (a : T ⟶ S) (b : U ⟶ T) :
    pullback f (b ≫ a) ⟶ pullback f a :=
  pullback.lift (pullback.fst _ _) (pullback.snd _ _ ≫ b)
    (by simp [Category.assoc, pullback.condition])

@[simp]
lemma changeMap_fst {X S T U : Scheme.{0}} (f : X ⟶ S) (a : T ⟶ S) (b : U ⟶ T) :
    changeMap f a b ≫ pullback.fst f a = pullback.fst f (b ≫ a) :=
  pullback.lift_fst _ _ _

@[simp]
lemma changeMap_snd {X S T U : Scheme.{0}} (f : X ⟶ S) (a : T ⟶ S) (b : U ⟶ T) :
    changeMap f a b ≫ pullback.snd f a = pullback.snd f (b ≫ a) ≫ b :=
  pullback.lift_snd _ _ _

lemma changeSquare {X S T U : Scheme.{0}} (f : X ⟶ S) (a : T ⟶ S) (b : U ⟶ T) :
    IsPullback (changeMap f a b) (pullback.snd f (b ≫ a)) (pullback.snd f a) b := by
  apply IsPullback.of_right (t := IsPullback.of_hasPullback f a)
  · simpa only [changeMap_fst] using IsPullback.of_hasPullback f (b ≫ a)
  · exact changeMap_snd f a b

lemma pointSquare {X S T U : Scheme.{0}} {f : X ⟶ S} {a : T ⟶ S} (b : U ⟶ T)
    {x : T ⟶ X} (h : x ≫ f = a) (h' : (b ≫ x) ≫ f = b ≫ a) :
    IsPullback (point f (b ≫ a) (b ≫ x) h') b (changeMap f a b) (point f a x h) := by
  apply IsPullback.of_right (t := (changeSquare f a b).flip)
  · simpa only [point_snd] using IsPullback.id_horiz b
  · apply pullback.hom_ext <;> simp [Category.assoc, reassoc_of% point_snd]

/-- The open immersion property of a section is preserved and reflected by fpqc base change. -/
lemma point_open_iff {X S T U : Scheme.{0}} {f : X ⟶ S} {a : T ⟶ S} (b : U ⟶ T)
    [Surjective b] [Flat b] [QuasiCompact b]
    {x : T ⟶ X} (h : x ≫ f = a) (h' : (b ≫ x) ≫ f = b ≫ a) :
    IsOpenImmersion (point f (b ≫ a) (b ≫ x) h') ↔
      IsOpenImmersion (point f a x h) := by
  let hp := changeSquare f a b
  have hff : ( @Surjective ⊓ @Flat ⊓ @QuasiCompact : MorphismProperty Scheme.{0})
      (changeMap f a b) :=
    ⟨⟨MorphismProperty.of_isPullback (P := @Surjective) hp.flip inferInstance,
      MorphismProperty.of_isPullback (P := @Flat) hp.flip inferInstance⟩,
      MorphismProperty.of_isPullback (P := @QuasiCompact) hp.flip inferInstance⟩
  exact MorphismProperty.iff_of_isPullback (pointSquare b h h') hff

def changeIso {X Y S T U : Scheme.{0}} {f : X ⟶ S} {g : Y ⟶ S} {a : T ⟶ S} (b : U ⟶ T)
    (e : pullback g a ≅ pullback f a)
    (he : e.hom ≫ pullback.snd f a = pullback.snd g a) :
    pullback g (b ≫ a) ≅ pullback f (b ≫ a) :=
  let h := (changeSquare g a b).of_iso (Iso.refl _) e (Iso.refl _) (Iso.refl _)
    (fst' := changeMap g a b ≫ e.hom) (f' := pullback.snd f a)
    (snd' := pullback.snd g (b ≫ a)) (g' := b)
    (by simp) (by simp) (by simpa using he.symm) (by simp)
  (h.paste_horiz (IsPullback.of_hasPullback f a)).isoPullback

@[simp]
lemma changeIso_fst {X Y S T U : Scheme.{0}} {f : X ⟶ S} {g : Y ⟶ S} {a : T ⟶ S}
    (b : U ⟶ T) (e : pullback g a ≅ pullback f a)
    (he : e.hom ≫ pullback.snd f a = pullback.snd g a) :
    (changeIso b e he).hom ≫ pullback.fst f (b ≫ a) =
      changeMap g a b ≫ e.hom ≫ pullback.fst f a := by
  unfold changeIso
  rw [IsPullback.isoPullback_hom_fst]
  simp only [Category.assoc]

@[simp]
lemma changeIso_snd {X Y S T U : Scheme.{0}} {f : X ⟶ S} {g : Y ⟶ S} {a : T ⟶ S}
    (b : U ⟶ T) (e : pullback g a ≅ pullback f a)
    (he : e.hom ≫ pullback.snd f a = pullback.snd g a) :
    (changeIso b e he).hom ≫ pullback.snd f (b ≫ a) = pullback.snd g (b ≫ a) := by
  unfold changeIso
  rw [IsPullback.isoPullback_hom_snd]

lemma changePoint_iso {X Y S T U : Scheme.{0}} {f : X ⟶ S} {g : Y ⟶ S} {a : T ⟶ S}
    (b : U ⟶ T) (e : pullback g a ≅ pullback f a)
    (he : e.hom ≫ pullback.snd f a = pullback.snd g a)
    {s : S ⟶ Y} (hs : s ≫ g = 𝟙 S) :
    let y := point g a (a ≫ s) (by simp [Category.assoc, hs])
    let x := y ≫ e.hom ≫ pullback.fst f a
    let hx : x ≫ f = a := by simp [x, pullback.condition, reassoc_of% he, y, reassoc_of% point_snd]
    point g (b ≫ a) ((b ≫ a) ≫ s) (by simp [Category.assoc, hs]) ≫
        (changeIso b e he).hom =
      point f (b ≫ a) (b ≫ x) (by simp [Category.assoc, hx]) := by
  dsimp only
  apply pullback.hom_ext
  · simp only [Category.assoc, changeIso_fst, point_fst]
    have hcomm : point g (b ≫ a) ((b ≫ a) ≫ s) (by simp [Category.assoc, hs]) ≫
        changeMap g a b = b ≫ point g a (a ≫ s) (by simp [Category.assoc, hs]) := by
      apply pullback.hom_ext <;> simp [Category.assoc, reassoc_of% point_snd]
    simpa only [Category.assoc] using
      congrArg (fun q => q ≫ e.hom ≫ pullback.fst f a) hcomm
  · simp

def includeChange {A X S C T : Scheme.{0}} {f : X ⟶ S} (i : A ⟶ X) (j : C ⟶ A)
    (q : C ⟶ T) {a : T ⟶ S} (h : IsPullback j q (i ≫ f) a) :
    C ⟶ pullback f a :=
  pullback.lift (j ≫ i) q (by simpa [Category.assoc] using h.w)

lemma includeChange_open {A X S C T : Scheme.{0}} {f : X ⟶ S} (i : A ⟶ X)
    [IsOpenImmersion i] (j : C ⟶ A) (q : C ⟶ T) {a : T ⟶ S}
    (h : IsPullback j q (i ≫ f) a) : IsOpenImmersion (includeChange i j q h) := by
  let l := includeChange i j q h
  have hs : l ≫ pullback.snd f a = q := pullback.lift_snd _ _ _
  have hf : l ≫ pullback.fst f a = j ≫ i := pullback.lift_fst _ _ _
  have h' : IsPullback j (l ≫ pullback.snd f a) (i ≫ f) a := by rw [hs]; exact h
  exact MorphismProperty.of_isPullback (h'.of_bot hf.symm
    (IsPullback.of_hasPullback f a)) inferInstance

lemma line_point_not_open (K : Type) [Field K] (u : sp K ⟶ line (sp K))
    (hu : u ≫ pr (sp K) = 𝟙 _) : ¬ IsOpenImmersion u := by
  intro ho
  have hcomp : IsClosedImmersion (u ≫ pr (sp K)) := by rw [hu]; infer_instance
  have hc : IsClosedImmersion u := IsClosedImmersion.of_comp u (pr (sp K))
  have hr : IsClopen (Set.range u) :=
    ⟨u.isClosedEmbedding.isClosed_range, u.isOpenMap.isOpen_range⟩
  have hsurj : Surjective u :=
    ⟨Set.range_eq_univ.mp (hr.eq_univ (Set.range_nonempty u))⟩
  have hiso : IsIso u := (isIso_iff_isOpenImmersion_and_surjective _).2 ⟨ho, hsurj⟩
  have hpr : IsIso (pr (sp K)) := by
    have h : pr (sp K) = inv u := by rw [← cancel_epi u, hu, IsIso.hom_inv_id]
    rw [h]
    infer_instance
  let u₀ := AffineSpace.homOfVector (n := Fin 1) (𝟙 (sp K)) 0
  let u₁ := AffineSpace.homOfVector (n := Fin 1) (𝟙 (sp K)) 1
  have huv : u₀ = u₁ := by
    rw [← cancel_mono (pr (sp K))]
    simp [u₀, u₁]
  have hz := congrArg (fun v : sp K ⟶ line (sp K) =>
    v.appTop (AffineSpace.coord (sp K) (0 : Fin 1))) huv
  exact (zero_ne_one : (0 : Γ(sp K, ⊤)) ≠ 1) (by simpa [u₀, u₁] using hz)

lemma point_left_open (K : Type) [Field K] [CharZero K] (u : sp K ⟶ D 2)
    (hu : u ≫ away 2 = intMap K) :
    IsOpenImmersion (point badMap (intMap K) (u ≫ coprod.inl)
      (by simpa [Category.assoc] using hu)) := by
  have hp : IsPullback u (𝟙 _) (away 2) (intMap K) :=
    IsPullback.of_vert_isIso_mono ⟨by simpa using hu⟩
  have hp' : IsPullback u (𝟙 (sp K)) (coprod.inl ≫ badMap) (intMap K) := by
    simpa only [bad_inl] using hp
  exact includeChange_open coprod.inl u (𝟙 _) hp'

lemma point_right_not_open (K : Type) [Field K] [CharZero K] (u : sp K ⟶ line (D 3))
    (hu : u ≫ pr (D 3) ≫ away 3 = intMap K) :
    ¬ IsOpenImmersion (point badMap (intMap K) (u ≫ coprod.inr)
      (by simpa [Category.assoc] using hu)) := by
  intro ho
  let v := u ≫ pr (D 3)
  have hv : v ≫ away 3 = intMap K := by simpa [v, Category.assoc] using hu
  have hp : IsPullback v (𝟙 _) (away 3) (intMap K) :=
    IsPullback.of_vert_isIso_mono ⟨by simpa using hv⟩
  let j := AffineSpace.map (Fin 1) v
  have hj := AffineSpace.isPullback_map (n := Fin 1) v
  have hk : IsPullback j (pr (sp K)) (coprod.inr ≫ badMap) (intMap K) := by
    simpa only [bad_inr, Category.comp_id] using hj.paste_vert hp
  let w : sp K ⟶ line (sp K) := hj.lift u (𝟙 _) (by simp [v])
  have hw : w ≫ pr (sp K) = 𝟙 _ := hj.lift_snd _ _ _
  have hwu : w ≫ j = u := hj.lift_fst _ _ _
  let i := includeChange coprod.inr j (pr (sp K)) hk
  have hi : IsOpenImmersion i := includeChange_open _ _ _ hk
  have hwi : w ≫ i = point badMap (intMap K) (u ≫ coprod.inr)
      (by simpa [Category.assoc] using hu) := by
    apply pullback.hom_ext
    · rw [Category.assoc, point_fst]
      change w ≫ pullback.lift (j ≫ coprod.inr) (pr (sp K)) _ ≫
        pullback.fst badMap (intMap K) = u ≫ coprod.inr
      rw [pullback.lift_fst, ← Category.assoc, hwu]
    · simpa only [i, includeChange, Category.assoc, pullback.lift_snd, point_snd, hw]
  have : IsOpenImmersion (w ≫ i) := hwi ▸ ho
  exact line_point_not_open K w hw (IsOpenImmersion.of_comp w i)

def padicProjection (p : ℕ) [hp : Fact p.Prime] : sp ℤ_[p] ⟶ profiniteBase :=
  Spec.map (CommRingCat.ofHom (Pi.evalRingHom
    (fun q : {n : ℕ // n.Prime} => @PadicInt q.val ⟨q.property⟩) ⟨p, hp.out⟩))

def padicInclusion (p : ℕ) [Fact p.Prime] : sp ℚ_[p] ⟶ sp ℤ_[p] :=
  Spec.map (CommRingCat.ofHom PadicInt.Coe.ringHom)

def fromRat (K : Type) [Field K] [CharZero K] : sp K ⟶ sp ℚ :=
  Spec.map (CommRingCat.ofHom (Rat.castHom K))

lemma rat_surj (K : Type) [Field K] [CharZero K] : Surjective (fromRat K) := by
  constructor
  intro y
  exact ⟨default, Subsingleton.elim _ _⟩

lemma rat_flat (K : Type) [Field K] [CharZero K] : Flat (fromRat K) := by
  rw [fromRat, Flat.SpecMap_iff]
  exact RingHom.Flat.of_isField (Field.toIsField ℚ) _

instance (K : Type) [Field K] [CharZero K] : QuasiCompact (fromRat K) := by
  unfold fromRat
  infer_instance

lemma point_open_congr {X S T : Scheme.{0}} {f : X ⟶ S} {a a' : T ⟶ S}
    {x x' : T ⟶ X} {h : x ≫ f = a} {h' : x' ≫ f = a'}
    (ha : a = a') (hx : x = x') :
    IsOpenImmersion (point f a x h) ↔ IsOpenImmersion (point f a' x' h') := by
  cases ha
  cases hx
  rfl

/-- At two the section lands on the affine line. At three it lands on the point. -/
lemma padic_side (p : ℕ) [Fact p.Prime] (hp23 : p = 2 ∨ p = 3) (x : profiniteBase ⟶ bad)
    (hx : x ≫ badMap = profiniteMap) :
    let b := padicInclusion p ≫ padicProjection p
    IsOpenImmersion (point badMap (b ≫ profiniteMap) (b ≫ x)
      (by simp [Category.assoc, hx])) ↔ p ≠ 2 := by
  dsimp only
  let t := padicProjection p ≫ x
  let k := padicInclusion p
  have ht : t ≫ badMap = intMap ℤ_[p] := int_unique _
  have hb : (k ≫ padicProjection p) ≫ profiniteMap = intMap ℚ_[p] := int_unique _
  rcases factor_coprod t with ⟨u, hu⟩ | ⟨u, hu⟩
  · have hp : p ≠ 2 := by
      have hunit := unit_of_toAway u (by simpa [← hu, Category.assoc] using ht)
      have hc := (padic_unit_iff p 2).1 hunit
      rintro rfl
      exact (by decide : ¬ Nat.Coprime 2 2) hc
    refine iff_of_true ?_ hp
    have hh : (k ≫ u) ≫ away 2 = intMap ℚ_[p] := int_unique _
    have he : (k ≫ padicProjection p) ≫ x = (k ≫ u) ≫ coprod.inl := by
      simpa [t, Category.assoc] using congrArg (k ≫ ·) hu.symm
    exact (point_open_congr hb he).2 (point_left_open _ _ hh)
  · have hp : p = 2 := by
      have hunit := unit_of_toAway (u ≫ pr (D 3))
        (by simpa [← hu, Category.assoc] using ht)
      have hc := (padic_unit_iff p 3).1 hunit
      have hn : p ≠ 3 := by
        rintro rfl
        exact (by decide : ¬ Nat.Coprime 3 3) hc
      exact hp23.resolve_right hn
    subst p
    simp only [ne_eq, not_true_eq_false, iff_false]
    have hh : (k ≫ u) ≫ pr (D 3) ≫ away 3 = intMap ℚ_[2] := int_unique _
    have he : (k ≫ padicProjection 2) ≫ x = (k ≫ u) ≫ coprod.inr := by
      simpa [t, Category.assoc] using congrArg (k ≫ ·) hu.symm
    exact fun h => point_right_not_open _ _ hh ((point_open_congr hb he).1 h)

/-- Compare a rational section to the transported section at a completion. -/
lemma generic_open_iff {Y : Scheme.{0}} (g : Y ⟶ base) (y : base ⟶ Y)
    (hy : y ≫ g = 𝟙 base)
    (e : pullback badMap profiniteMap ≅ pullback g profiniteMap)
    (he : e.hom ≫ pullback.snd g profiniteMap = pullback.snd badMap profiniteMap)
    (p : ℕ) [Fact p.Prime] (hp : p = 2 ∨ p = 3) :
    IsOpenImmersion (point g (intMap ℚ) (intMap ℚ ≫ y)
      (by simp [Category.assoc, hy])) ↔ p ≠ 2 := by
  letI := rat_surj ℚ_[p]
  letI := rat_flat ℚ_[p]
  let b := padicInclusion p ≫ padicProjection p
  let c := fromRat ℚ_[p]
  let yhat := point g profiniteMap (profiniteMap ≫ y) (by simp [Category.assoc, hy])
  let x := yhat ≫ e.inv ≫ pullback.fst badMap profiniteMap
  have he' : e.inv ≫ pullback.snd badMap profiniteMap = pullback.snd g profiniteMap := by
    rw [← he, e.inv_hom_id_assoc]
  have hx : x ≫ badMap = profiniteMap := by
    simp only [x, Category.assoc, pullback.condition, reassoc_of% he', yhat,
      reassoc_of% point_snd, Category.id_comp]
  have hbase : c ≫ intMap ℚ = b ≫ profiniteMap := (int_unique _).trans (int_unique _).symm
  have ha := (point_open_iff c (f := g) (a := intMap ℚ) (x := intMap ℚ ≫ y)
    (by simp [Category.assoc, hy]) (by simp [Category.assoc, hy])).symm
  have hcomp := changePoint_iso b e.symm he' hy
  have hsame := point_open_congr (f := g)
    (h := show (c ≫ intMap ℚ ≫ y) ≫ g = c ≫ intMap ℚ by simp [Category.assoc, hy])
    (h' := show ((b ≫ profiniteMap) ≫ y) ≫ g = b ≫ profiniteMap by simp [Category.assoc, hy])
    hbase (by rw [← Category.assoc, hbase])
  refine ha.trans (hsame.trans ?_)
  refine Iff.trans ?_ (padic_side p hp x hx)
  have hh : point g (b ≫ profiniteMap) ((b ≫ profiniteMap) ≫ y)
      (by simp [Category.assoc, hy]) ≫ (changeIso b e.symm he').hom =
      point badMap (b ≫ profiniteMap) (b ≫ x) (by simp [Category.assoc, hx]) := hcomp
  exact (MorphismProperty.cancel_right_of_respectsIso (P := @IsOpenImmersion)
    _ (changeIso b e.symm he').hom).symm.trans
      (Iff.of_eq (congrArg (fun u => IsOpenImmersion u) hh))

end

end OMA.P_mo_406114

open OMA.P_mo_406114 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_406114.main) := by
  intro h
  obtain ⟨x, hx⟩ := bad_profinite_point
  obtain ⟨Y, _, ⟨e⟩, ⟨y⟩⟩ :=
    h (Over.mk badMap) ⟨badMap_qc, badMap_ft⟩ ⟨Over.homMk x hx⟩
  have hy : y.left ≫ Y.hom = 𝟙 base := by simpa using Over.w y
  let e' : pullback badMap profiniteMap ≅ pullback Y.hom profiniteMap :=
    (Over.forget _).mapIso e
  have he : e'.hom ≫ pullback.snd Y.hom profiniteMap = pullback.snd badMap profiniteMap :=
    Over.w e.hom
  letI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  letI : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  exact (generic_open_iff Y.hom y.left hy e' he 2 (Or.inl rfl)).1
    ((generic_open_iff Y.hom y.left hy e' he 3 (Or.inr rfl)).2 (by decide)) rfl
