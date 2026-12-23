import OMAStatements.S_mo_377400

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace
universe u
namespace OMA.MO377400
noncomputable section

section Doubling
variable {S T : Scheme.{u}}
abbrev dbl (V : S.Opens) := pushout V.ι V.ι
abbrev l (V : S.Opens) : S ⟶ dbl V := pushout.inl _ _
abbrev r (V : S.Opens) : S ⟶ dbl V := pushout.inr _ _
@[simp] lemma dbl_comm (V : S.Opens) : V.ι ≫ l V = V.ι ≫ r V := pushout.condition
lemma dbl_pt (V : S.Opens) {x : S} (hx : x ∈ V) : l V x = r V x :=
  congrArg (fun m : V.toScheme ⟶ dbl V => m ⟨x, hx⟩) (dbl_comm V)
lemma dbl_range (V : S.Opens) {s t : S} (he : l V s = r V t) : s ∈ V ∧ t ∈ V := by
  change colimit.ι (span V.ι V.ι) WalkingSpan.left s =
    colimit.ι (span V.ι V.ι) WalkingSpan.right t at he
  obtain ⟨i, a, b, y, ha, hb⟩ := (Scheme.IsLocallyDirected.ι_eq_ι_iff (span V.ι V.ι)).mp he
  cases i with
  | none =>
    have ea : a = WalkingSpan.Hom.fst := Subsingleton.elim _ _
    have eb : b = WalkingSpan.Hom.snd := Subsingleton.elim _ _
    subst a; subst b
    change V.ι y = s at ha
    change V.ι y = t at hb
    exact ⟨ha ▸ y.property, hb ▸ y.property⟩
  | some i =>
    cases i with
    | left => change WidePushoutShape.Hom (some WalkingPair.left) (some WalkingPair.right) at b; cases b
    | right => change WidePushoutShape.Hom (some WalkingPair.right) (some WalkingPair.left) at a; cases a
lemma dbl_cov (V : S.Opens) (x : dbl V) : (∃ s, l V s = x) ∨ (∃ s, r V s = x) := by
  obtain ⟨j, y, rfl⟩ := (Scheme.IsLocallyDirected.openCover (span V.ι V.ι)).exists_eq x
  rcases j with (_ | ⟨j⟩)
  · left
    use V.ι y
    change (V.ι ≫ l V) y = _
    rw [show V.ι ≫ l V = colimit.ι (span V.ι V.ι) WalkingSpan.zero from
      colimit.w (span V.ι V.ι) WalkingSpan.Hom.fst]
    rfl
  · cases j
    · exact Or.inl ⟨y, rfl⟩
    · exact Or.inr ⟨y, rfl⟩
instance dbl_l (V : S.Opens) : IsOpenImmersion (l V) := by
  change IsOpenImmersion (colimit.ι (span V.ι V.ι) WalkingSpan.left)
  infer_instance
instance dbl_r (V : S.Opens) : IsOpenImmersion (r V) := by
  change IsOpenImmersion (colimit.ι (span V.ι V.ι) WalkingSpan.right)
  infer_instance
instance dbl_compact (V : S.Opens) [CompactSpace S] : CompactSpace (dbl V) := by
  constructor
  have hh : Set.range (l V) ∪ Set.range (r V) = Set.univ := by
    ext x
    exact ⟨fun _ => Set.mem_univ _, fun _ => dbl_cov V x⟩
  rw [← hh]
  exact (isCompact_range (l V).continuous).union (isCompact_range (r V).continuous)
lemma dbl_local (P : MorphismProperty Scheme.{u}) [IsZariskiLocalAtSource P]
    {V : S.Opens} {k : dbl V ⟶ T} (hl : P (l V ≫ k)) (hr : P (r V ≫ k)) : P k := by
  apply (IsZariskiLocalAtSource.iff_of_openCover (P := P) (Scheme.IsLocallyDirected.openCover (span V.ι V.ι))).mpr
  rintro (_ | ⟨i⟩)
  · change P (colimit.ι (span V.ι V.ι) WalkingSpan.zero ≫ k)
    have ee : colimit.ι (span V.ι V.ι) WalkingSpan.zero ≫ k = V.ι ≫ l V ≫ k := by
      rw [← Category.assoc]
      exact congrArg (fun m => m ≫ k) (colimit.w (span V.ι V.ι) WalkingSpan.Hom.fst).symm
    exact ee ▸ (IsZariskiLocalAtSource.respectsLeft_isOpenImmersion (P := P)).precomp V.ι inferInstance (l V ≫ k) hl
  · cases i
    · exact hl
    · exact hr
lemma localSmooth : IsZariskiLocalAtSource (@Smooth.{u}) := by
  have : HasRingHomProperty (@Smooth.{u}) RingHom.Smooth := inferInstance
  exact HasRingHomProperty.instIsZariskiLocalAtSource

lemma through {U : S.Opens} {V : T.Opens} {h : S ⟶ T} (e : U ≤ h ⁻¹ᵁ V) :
    U.ι ≫ h ≫ l V = U.ι ≫ h ≫ r V := by
  have hh : Set.range (U.ι ≫ h) ⊆ Set.range V.ι := by
    rintro _ ⟨x, rfl⟩
    exact ⟨⟨h x.val, e x.property⟩, rfl⟩
  rw [← Category.assoc, ← Category.assoc, ← IsOpenImmersion.lift_fac V.ι _ hh,
    Category.assoc, Category.assoc, dbl_comm]
def dmap (U : S.Opens) (V : T.Opens) (h : S ⟶ T) (e : U ≤ h ⁻¹ᵁ V) : dbl U ⟶ dbl V :=
  pushout.desc (h ≫ l V) (h ≫ r V) (through e)
@[simp] lemma dmap_l (U : S.Opens) (V : T.Opens) (h : S ⟶ T) (e : U ≤ h ⁻¹ᵁ V) :
    l U ≫ dmap U V h e = h ≫ l V := pushout.inl_desc _ _ _
@[simp] lemma dmap_r (U : S.Opens) (V : T.Opens) (h : S ⟶ T) (e : U ≤ h ⁻¹ᵁ V) :
    r U ≫ dmap U V h e = h ≫ r V := pushout.inr_desc _ _ _
lemma dmap_smooth (U : S.Opens) (V : T.Opens) (h : S ⟶ T) [Smooth h] (e : U ≤ h ⁻¹ᵁ V) :
    Smooth (dmap U V h e) := by
  have := localSmooth.{u}
  apply dbl_local (@Smooth.{u})
  · rw [dmap_l]; exact smooth_comp _ _
  · rw [dmap_r]; exact smooth_comp _ _
lemma dmap_surj (U : S.Opens) (V : T.Opens) (h : S ⟶ T) [AlgebraicGeometry.Surjective h] (e : U ≤ h ⁻¹ᵁ V) :
    AlgebraicGeometry.Surjective (dmap U V h e) := by
  constructor
  intro y
  rcases dbl_cov V y with ⟨z, rfl⟩ | ⟨z, rfl⟩ <;> obtain ⟨x, rfl⟩ := h.surjective z
  · exact ⟨l U x, congrArg (fun m : S ⟶ dbl V => m x) (dmap_l U V h e)⟩
  · exact ⟨r U x, congrArg (fun m : S ⟶ dbl V => m x) (dmap_r U V h e)⟩

lemma conn_transport {A B C D : Scheme.{u}} (f : A ⟶ B) (g : C ⟶ D)
    (j : A ⟶ C) (s : B) (t : D) (hh : ∀ a, f a = s → g (j a) = t)
    (hs : ∀ c, g c = t → ∃ a, f a = s ∧ j a = c)
    [ConnectedSpace ↥(f.fiber s)] : ConnectedSpace ↥(g.fiber t) := by
  let m : (f ⁻¹' {s} : Set A) → (g ⁻¹' {t} : Set C) := fun a => ⟨j a.val, hh a.val a.property⟩
  have hm : Continuous m := (j.continuous.comp continuous_subtype_val).subtype_mk _
  have hms : Function.Surjective m := by
    intro c
    obtain ⟨a, ha, hja⟩ := hs c.val c.property
    exact ⟨⟨a, ha⟩, Subtype.ext hja⟩
  have : ConnectedSpace (f ⁻¹' {s} : Set A) :=
    (f.fiberHomeo s).surjective.connectedSpace (f.fiberHomeo s).continuous
  have : ConnectedSpace (g ⁻¹' {t} : Set C) := hms.connectedSpace hm
  exact (g.fiberHomeo t).symm.surjective.connectedSpace (g.fiberHomeo t).symm.continuous

lemma dmap_conn (V : T.Opens) (h : S ⟶ T) (U : S.Opens) (e : U = h ⁻¹ᵁ V)
    (hc : ∀ y, ConnectedSpace ↥(h.fiber y)) (y : dbl V) :
    ConnectedSpace ↥((dmap U V h e.le).fiber y) := by
  let k := dmap U V h e.le
  have hl (x : S) : k (l U x) = l V (h x) := congrArg (fun m : S ⟶ dbl V => m x) (dmap_l U V h e.le)
  have hr (x : S) : k (r U x) = r V (h x) := congrArg (fun m : S ⟶ dbl V => m x) (dmap_r U V h e.le)
  rcases dbl_cov V y with ⟨z, rfl⟩ | ⟨z, rfl⟩
  · have := hc z
    refine conn_transport h k (l U) z (l V z) (fun a ha => (hl a).trans (congrArg (l V) ha)) ?_
    intro x hx
    rcases dbl_cov U x with ⟨a, ha⟩ | ⟨a, ha⟩
    · exact ⟨a, (l V).isOpenEmbedding.injective ((hl a).symm.trans (ha ▸ hx)), ha⟩
    · have he : r V (h a) = l V z := (hr a).symm.trans (ha ▸ hx)
      have hav : a ∈ U := by rw [e]; exact (dbl_range V he.symm).2
      have ha' := (dbl_pt U hav).trans ha
      exact ⟨a, (l V).isOpenEmbedding.injective ((hl a).symm.trans (ha' ▸ hx)), ha'⟩
  · have := hc z
    refine conn_transport h k (r U) z (r V z) (fun a ha => (hr a).trans (congrArg (r V) ha)) ?_
    intro x hx
    rcases dbl_cov U x with ⟨a, ha⟩ | ⟨a, ha⟩
    · have he : l V (h a) = r V z := (hl a).symm.trans (ha ▸ hx)
      have hav : a ∈ U := by rw [e]; exact (dbl_range V he).1
      have ha' := (dbl_pt U hav).symm.trans ha
      exact ⟨a, (r V).isOpenEmbedding.injective ((hr a).symm.trans (ha' ▸ hx)), ha'⟩
    · exact ⟨a, (r V).isOpenEmbedding.injective ((hr a).symm.trans (ha ▸ hx)), ha⟩

lemma agree_of_affine {P : Scheme.{u}} [IsReduced S] [IrreducibleSpace S]
    (f g : S ⟶ P) (V : S.Opens) (hV : (V : Set S).Nonempty) (he : V.ι ≫ f = V.ι ≫ g)
    (U : P.Opens) (hU : IsAffineOpen U) {s : S} (hf : f s ∈ U) (hg : g s ∈ U) : f s = g s := by
  let W : S.Opens := f ⁻¹ᵁ U ⊓ g ⁻¹ᵁ U
  have hm : s ∈ W := ⟨hf, hg⟩
  let f' : W.toScheme ⟶ U.toScheme := IsOpenImmersion.lift U.ι (W.ι ≫ f) (by
    rintro _ ⟨z, rfl⟩
    exact ⟨⟨f z.val, z.property.1⟩, rfl⟩)
  let g' : W.toScheme ⟶ U.toScheme := IsOpenImmersion.lift U.ι (W.ι ≫ g) (by
    rintro _ ⟨z, rfl⟩
    exact ⟨⟨g z.val, z.property.2⟩, rfl⟩)
  have hf' : f' ≫ U.ι = W.ι ≫ f := IsOpenImmersion.lift_fac _ _ _
  have hg' : g' ≫ U.ι = W.ι ≫ g := IsOpenImmersion.lift_fac _ _ _
  have : IsAffine U.toScheme := hU
  let a : (V ⊓ W).toScheme ⟶ W.toScheme := S.homOfLE inf_le_right
  let b : (V ⊓ W).toScheme ⟶ V.toScheme := S.homOfLE inf_le_left
  have hab : a ≫ W.ι = b ≫ V.ι := by simp [a, b]
  have hn : (↑(V ⊓ W) : Set S).Nonempty := by
    simpa only [Opens.coe_inf, Set.inter_comm] using (V.isOpen.dense hV).inter_open_nonempty W W.isOpen ⟨s, hm⟩
  have : PreirreducibleSpace W.toScheme := W.ι.isOpenEmbedding.preirreducibleSpace
  have : IsDominant a := by
    constructor
    apply IsOpen.dense
    · exact a.isOpenEmbedding.isOpen_range
    · obtain ⟨z, hz⟩ := hn
      exact ⟨a ⟨z, hz⟩, ⟨⟨z, hz⟩, rfl⟩⟩
  have hfg : f' = g' := by
    apply ext_of_isDominant a
    rw [← cancel_mono U.ι, Category.assoc, Category.assoc, hf', hg',
      ← Category.assoc, hab, Category.assoc, he, ← Category.assoc, ← hab, Category.assoc]
  have h := hf'.symm.trans (by rw [hfg, hg'])
  exact congrArg (fun k : W.toScheme ⟶ P => k ⟨s, hm⟩) h

lemma agree_const {P A : Scheme.{u}} [IsReduced S] [IrreducibleSpace S] [Nonempty A]
    (f g : S ⟶ P) (j : A ⟶ S) [IsOpenImmersion j] (he : j ≫ f = j ≫ g)
    (hc : ∀ x y, g x = g y) (s : S) : f s = g s := by
  obtain ⟨U, hU, hu, _⟩ := exists_isAffineOpen_mem_and_subset (U := (⊤ : P.Opens)) (x := f s) (by simp)
  let V := j.opensRange
  obtain ⟨a⟩ := (inferInstance : Nonempty A)
  have hv : (V : Set S).Nonempty := ⟨j a, a, rfl⟩
  let q := IsOpenImmersion.lift j V.ι (by simp [V])
  have hq : q ≫ j = V.ι := IsOpenImmersion.lift_fac _ _ _
  have hg : V.ι ≫ f = V.ι ≫ g := by rw [← hq, Category.assoc, Category.assoc, he]
  obtain ⟨x, hx₁, hx₂⟩ := (V.isOpen.dense hv).inter_open_nonempty _
    (U.isOpen.preimage f.continuous) ⟨s, hu⟩
  have e : f x = g x := congrArg (fun m : V.toScheme ⟶ P => m ⟨x, hx₂⟩) hg
  apply agree_of_affine f g V hv hg U hU hu
  rw [← hc x s, ← e]
  exact hx₁
end Doubling

section Projection
abbrev sp {R T : Type u} [CommRing R] [CommRing T] (f : R →+* T) : Spec (CommRingCat.of T) ⟶ Spec (CommRingCat.of R) := Spec.map (CommRingCat.ofHom f)
@[simp] lemma sp_comp {R T U : Type u} [CommRing R] [CommRing T] [CommRing U]
    (f : R →+* T) (g : T →+* U) : sp g ≫ sp f = sp (g.comp f) :=
  (Spec.map_comp (CommRingCat.ofHom f) (CommRingCat.ofHom g)).symm
@[simp] lemma sp_id (R : Type u) [CommRing R] : sp (RingHom.id R) = 𝟙 _ := Spec.map_id _
lemma prime_mem {R T : Type u} [CommRing R] [CommRing T] (f : R →+* T) (s : Spec (CommRingCat.of T)) (b : R) :
    b ∈ (sp f s).asIdeal ↔ f b ∈ s.asIdeal := Iff.rfl
lemma sp_iso {R T : Type u} [CommRing R] [CommRing T] (e : R ≃+* T) : IsIso (sp e.toRingHom) :=
  ⟨⟨sp e.symm.toRingHom, by simp, by simp⟩⟩
lemma smooth_mv (R : Type u) (σ : Type u) [CommRing R] [Finite σ] : Smooth (sp (MvPolynomial.C : R →+* MvPolynomial σ R)) := by
  rw [HasRingHomProperty.Spec_iff (P := @Smooth)]
  change (MvPolynomial.C : R →+* MvPolynomial σ R).Smooth
  rw [← MvPolynomial.algebraMap_eq, RingHom.smooth_algebraMap]
  exact ⟨Algebra.instFormallySmoothMvPolynomial σ, inferInstance⟩

abbrev proj (R : Type u) [CommRing R] := sp (LaurentPolynomial.C : R →+* LaurentPolynomial R)
lemma isO (R : Type u) [CommRing R] : IsOpenImmersion (sp (Polynomial.toLaurent (R := R))) :=
  IsOpenImmersion.of_isLocalization (S := LaurentPolynomial R) (Polynomial.X : Polynomial R)
abbrev af (R : Type u) [CommRing R] := AffineSpace (ULift.{u} Unit) (Spec (CommRingCat.of R))
abbrev ap (R : Type u) [CommRing R] : af R ⟶ Spec (CommRingCat.of R) := af R ↘ _
abbrev j₀ (R : Type u) [CommRing R] := sp (Polynomial.toLaurent (R := R)) ≫ sp (MvPolynomial.uniqueAlgEquiv R (ULift.{u} Unit)).toRingHom
abbrev jp (R : Type u) [CommRing R] : Spec (CommRingCat.of (LaurentPolynomial R)) ⟶ af R :=
  j₀ R ≫ (AffineSpace.SpecIso _ (CommRingCat.of R)).inv
lemma factorProj₀ (R : Type u) [CommRing R] : proj R = j₀ R ≫ sp (MvPolynomial.C : R →+* MvPolynomial (ULift.{u} Unit) R) := by
  simp only [j₀, sp_comp]
  apply congrArg sp
  ext z
  simp
lemma factorProj (R : Type u) [CommRing R] : proj R = jp R ≫ ap R := by
  rw [show jp R ≫ ap R = j₀ R ≫ sp (MvPolynomial.C : R →+* MvPolynomial (ULift.{u} Unit) R) from
    Category.assoc _ _ _ |>.trans (congrArg (fun m => j₀ R ≫ m) (AffineSpace.SpecIso_inv_over (n := ULift.{u} Unit) (CommRingCat.of R))) ]
  exact factorProj₀ R
lemma open_j₀ (R : Type u) [CommRing R] : IsOpenImmersion (j₀ R) := by
  have := isO R
  have := sp_iso (MvPolynomial.uniqueAlgEquiv R (ULift.{u} Unit)).toRingEquiv
  exact IsOpenImmersion.comp _ _
lemma smoothProj (R : Type u) [CommRing R] : Smooth (proj R) := by
  rw [factorProj₀]
  have := open_j₀ R
  have := smooth_mv R (ULift.{u} Unit)
  exact smooth_comp _ _
lemma secProj (R : Type u) [CommRing R] : sp (LaurentPolynomial.eval₂ (RingHom.id R) 1) ≫ proj R = 𝟙 _ := by
  rw [sp_comp, ← sp_id R]
  apply congrArg sp
  ext z
  simp
lemma surjProj (R : Type u) [CommRing R] : AlgebraicGeometry.Surjective (proj R) := by
  constructor
  intro s
  exact ⟨_, congrArg (fun m : Spec (CommRingCat.of R) ⟶ _ => m s) (secProj R)⟩
lemma conn_open {A B : Scheme.{u}} {f : A ⟶ B} [AlgebraicGeometry.Surjective f]
    {C : Scheme.{u}} (j : A ⟶ C) [IsOpenImmersion j] (g : C ⟶ B) (e : f = j ≫ g)
    (hc : ∀ b, IrreducibleSpace ↥(g.fiber b)) (b : B) : ConnectedSpace ↥(f.fiber b) := by
  let h : f.fiber b ⟶ g.fiber b := pullback.map _ _ _ _ j (𝟙 _) (𝟙 _) (by simp [e]) (by simp)
  have : IsOpenImmersion h := by
    dsimp only [h, Scheme.Hom.fiber]
    apply Scheme.pullback_map_isOpenImmersion
  have := hc b
  have hp : PreirreducibleSpace ↥(f.fiber b) := h.isOpenEmbedding.preirreducibleSpace
  obtain ⟨z, hz⟩ := f.surjective b
  have hn : Nonempty ↥(f.fiber b) := ⟨(f.fiberHomeo b).symm ⟨z, hz⟩⟩
  have : IrreducibleSpace ↥(f.fiber b) := { toPreirreducibleSpace := hp, toNonempty := hn }
  infer_instance
lemma connProj (R : Type u) [CommRing R] (s : Spec (CommRingCat.of R)) :
    ConnectedSpace ↥((proj R).fiber s) := by
  have := open_j₀ R
  have : IsOpenImmersion (jp R) := IsOpenImmersion.comp _ _
  have := surjProj R
  apply conn_open (jp R) (ap R) (factorProj R) _ s
  intro b
  infer_instance
end Projection

section Example
abbrev vv (R : Type u) [CommRing R] (n : ℤ) : (LaurentPolynomial R)ˣ :=
  ⟨LaurentPolynomial.T n, LaurentPolynomial.T (-n),
    by rw [← LaurentPolynomial.T_add]; simp,
    by rw [← LaurentPolynomial.T_add]; simp⟩
lemma evalT_one {R S : Type u} [CommRing R] [CommRing S] (f : R →+* LaurentPolynomial S) (n : ℤ) :
    LaurentPolynomial.eval₂ f (vv S n) (LaurentPolynomial.T 1) = LaurentPolynomial.T n := by
  simp only [LaurentPolynomial.eval₂_T, zpow_one]
lemma evalT_neg {R S : Type u} [CommRing R] [CommRing S] (f : R →+* LaurentPolynomial S) (n : ℤ) :
    LaurentPolynomial.eval₂ f (vv S n) (LaurentPolynomial.T (-1)) = LaurentPolynomial.T (-n) := by
  simp only [LaurentPolynomial.eval₂_T, zpow_neg_one]; rfl

variable (k : Type u) [Field k]
abbrev R := MvPolynomial (ULift.{u} (Fin 3)) k
abbrev Q := MvPolynomial (Fin 2) k
abbrev SB := Spec (CommRingCat.of (R k))
abbrev SQ := Spec (CommRingCat.of (Q k))
abbrev SK := Spec (CommRingCat.of k)
abbrev SL := Spec (CommRingCat.of (Polynomial k))
abbrev ST := Spec (CommRingCat.of (LaurentPolynomial (R k)))
abbrev x (i : Fin 3) : R k := MvPolynomial.X (ULift.up i)
abbrev a (i : Fin 2) : Q k := MvPolynomial.X i
abbrev evalR {T : Type u} [CommRing T] (c : k →+* T) (v : Fin 3 → T) : R k →+* T :=
  MvPolynomial.eval₂Hom c (v ∘ ULift.down)
def act (n : ℤ) : R k →+* LaurentPolynomial (R k) :=
  evalR k (LaurentPolynomial.C.comp MvPolynomial.C)
    (fun i => LaurentPolynomial.C (x k i) * LaurentPolynomial.T (if i = 2 then -n else n))
def tw (n : ℤ) := LaurentPolynomial.eval₂ (act k n) (vv (R k) 1)
@[simp] lemma act_C (n : ℤ) (z : k) : act k n (MvPolynomial.C z) = LaurentPolynomial.C (MvPolynomial.C z) := by simp [act]
@[simp] lemma act_x (n : ℤ) (i : Fin 3) : act k n (x k i) = LaurentPolynomial.C (x k i) * LaurentPolynomial.T (if i=2 then -n else n) := by simp [act]

set_option maxHeartbeats 800000 in
lemma tw_inv (m n : ℤ) (hm : m = 1 ∨ m = -1) (hn : n = -m) :
    (tw k m).comp (tw k n) = RingHom.id _ := by
  apply IsLocalization.ringHom_ext (Submonoid.powers (Polynomial.X : Polynomial (R k)))
  apply Polynomial.ringHom_ext
  · intro z
    simp only [RingHom.comp_apply, LaurentPolynomial.algebraMap_eq_toLaurent, Polynomial.toLaurent_C,
      tw, LaurentPolynomial.eval₂_C, RingHom.id_apply]
    have he : (LaurentPolynomial.eval₂ (act k m) (vv (R k) 1)).comp (act k n) = LaurentPolynomial.C := by
      apply MvPolynomial.ringHom_ext
      · intro r
        simp
      · rintro ⟨i⟩
        change LaurentPolynomial.eval₂ (act k m) (vv (R k) 1) (act k n (x k i)) = _
        rcases hm with rfl | rfl <;> subst n <;> by_cases hi : i = 2 <;>
          simp only [act_x, hi, if_true, if_false, map_mul, LaurentPolynomial.eval₂_C, neg_neg,
            evalT_one, evalT_neg, mul_assoc] <;>
          rw [← LaurentPolynomial.T_add] <;> simp
    exact DFunLike.congr_fun he z
  · simp [tw]

lemma twice : IsIso (sp (tw k 1)) := by
  refine ⟨⟨sp (tw k (-1)), ?_, ?_⟩⟩
  · simp only [sp_comp]
    rw [tw_inv k 1 (-1) (Or.inl rfl) rfl, sp_id]
  · simp only [sp_comp]
    rw [tw_inv k (-1) 1 (Or.inr rfl) (by norm_num), sp_id]
abbrev τ : ST k ⟶ SB k := sp (act k 1)
abbrev π : ST k ⟶ SB k := proj (R k)
lemma tau_eq : τ k = sp (tw k 1) ≫ π k := by
  rw [sp_comp]
  apply congrArg sp
  apply RingHom.ext
  intro z
  simp [tw]
lemma smoothTau : Smooth (τ k) := by
  rw [tau_eq]
  have := twice k
  have := smoothProj (R k)
  exact smooth_comp _ _
lemma surjTau : AlgebraicGeometry.Surjective (τ k) := by
  rw [tau_eq]
  have := twice k
  have := surjProj (R k)
  infer_instance
lemma connTau (b : SB k) : ConnectedSpace ↥((τ k).fiber b) := by
  have := twice k
  have := connProj (R k) b
  apply conn_transport (π k) (τ k) (inv (sp (tw k 1))) b b
  · intro x hx
    have hh : inv (sp (tw k 1)) ≫ τ k = π k := by rw [tau_eq, IsIso.inv_hom_id_assoc]
    exact (congrArg (fun m : ST k ⟶ SB k => m x) hh).trans hx
  · intro c hc
    refine ⟨sp (tw k 1) c, ?_, ?_⟩
    · rw [← Scheme.Hom.comp_apply, ← tau_eq]; exact hc
    · rw [← Scheme.Hom.comp_apply, IsIso.hom_inv_id]; rfl

abbrev qR : Q k →+* R k := MvPolynomial.eval₂Hom MvPolynomial.C ![x k 0 * x k 2, x k 1 * x k 2]
abbrev sR : R k →+* Q k := evalR k MvPolynomial.C ![a k 0, a k 1, 1]
lemma q_sec : sp (sR k) ≫ sp (qR k) = 𝟙 _ := by
  rw [sp_comp, ← sp_id (Q k)]
  apply congrArg sp
  apply MvPolynomial.ringHom_ext
  · intro r
    simp [sR, qR]
  · intro i
    fin_cases i <;> simp [sR, qR]
lemma q_act : τ k ≫ sp (qR k) = π k ≫ sp (qR k) := by
  simp only [sp_comp]
  apply congrArg sp
  apply MvPolynomial.ringHom_ext
  · intro r
    simp [qR]
  · intro i
    fin_cases i <;> simp [qR] <;>
      rw [mul_mul_mul_comm, ← LaurentPolynomial.T_add] <;> simp
lemma secTau : sp (LaurentPolynomial.eval₂ (RingHom.id (R k)) 1) ≫ τ k = 𝟙 _ := by
  rw [sp_comp, ← sp_id (R k)]
  apply congrArg sp
  apply MvPolynomial.ringHom_ext
  · intro z
    simp
  · rintro ⟨i⟩
    change LaurentPolynomial.eval₂ (RingHom.id (R k)) 1 (act k 1 (x k i)) = x k i
    simp

abbrev U : (SB k).Opens := PrimeSpectrum.basicOpen (x k 0)
abbrev E : (ST k).Opens := π k ⁻¹ᵁ U k
lemma equalpre : E k = τ k ⁻¹ᵁ U k := by
  ext s
  change (LaurentPolynomial.C (x k 0) ∉ s.asIdeal) ↔ (act k 1 (x k 0) ∉ s.asIdeal)
  rw [act_x]
  apply not_congr
  constructor
  · exact fun h => Ideal.mul_mem_right _ _ h
  · intro h
    exact (s.isPrime.mem_or_mem h).resolve_right fun ht =>
      s.isPrime.ne_top (Ideal.eq_top_of_isUnit_mem _ ht (LaurentPolynomial.isUnit_T _))
abbrev F : dbl (E k) ⟶ dbl (U k) := dmap (E k) (U k) (π k) le_rfl
abbrev G : dbl (E k) ⟶ dbl (U k) := dmap (E k) (U k) (τ k) (equalpre k).le
abbrev pB : SB k ⟶ SK k := sp (MvPolynomial.C : k →+* R k)
def pX : dbl (E k) ⟶ SK k := pushout.desc (π k ≫ pB k) (π k ≫ pB k) rfl
lemma finiteX : LocallyOfFiniteType (pX k) := by
  have := localSmooth.{u}
  have hB : Smooth (pB k) := smooth_mv k _
  have hT : Smooth (π k) := smoothProj _
  have : Smooth (pX k) := by
    apply dbl_local (@Smooth.{u})
    · change Smooth (pushout.inl _ _ ≫ pushout.desc _ _ _)
      rw [pushout.inl_desc]; exact smooth_comp _ _
    · change Smooth (pushout.inr _ _ ≫ pushout.desc _ _ _)
      rw [pushout.inr_desc]; exact smooth_comp _ _
  infer_instance
lemma compactX : QuasiCompact (pX k) := by
  have : CompactSpace (ST k) := inferInstance
  have : CompactSpace (dbl (E k)) := dbl_compact _
  exact quasiCompact_of_compactSpace _

def pathR (j : Fin 3) : R k →+* Polynomial k := evalR k Polynomial.C (fun i => if i=j then Polynomial.X else 0)
def axisR (j : Fin 3) : R k →+* k := evalR k (RingHom.id k) (fun i => if i=j then 1 else 0)
abbrev zeroR : R k →+* k := evalR k (RingHom.id k) (fun _ => 0)
abbrev jL : Spec (CommRingCat.of (LaurentPolynomial k)) ⟶ SL k := sp Polynomial.toLaurent
abbrev zK : SK k := ⟨⊥, Ideal.isPrime_bot⟩
abbrev zL : SL k := sp (Polynomial.evalRingHom (0 : k)) (zK k)
lemma const_path (j : Fin 3) {P : Scheme.{u}} (h : SB k ⟶ P) (hi : π k ≫ h = τ k ≫ h) :
    jL k ≫ sp (pathR k j) ≫ h = jL k ≫ (sp (Polynomial.C : k →+* Polynomial k) ≫ sp (axisR k j)) ≫ h := by
  let liftR := LaurentPolynomial.eval₂ (LaurentPolynomial.C.comp (axisR k j)) (vv k (if j=2 then -1 else 1))
  have h₁ : (Polynomial.toLaurent : Polynomial k →+* _).comp (pathR k j) = liftR.comp (act k 1) := by
    apply MvPolynomial.ringHom_ext
    · intro z
      simp [pathR, liftR, axisR]
    · rintro ⟨i⟩
      change Polynomial.toLaurent (pathR k j (x k i)) = liftR (act k 1 (x k i))
      by_cases hij : i=j
      · subst i
        by_cases hj : j=2 <;> simp [pathR, axisR, liftR, hj]
      · simp [pathR, axisR, liftR, hij]
  have h₂ : (Polynomial.toLaurent : Polynomial k →+* _).comp (Polynomial.C.comp (axisR k j)) =
      liftR.comp LaurentPolynomial.C := by
    apply RingHom.ext
    intro z
    simp [liftR]
  calc
    _ = sp liftR ≫ τ k ≫ h := by simp only [← Category.assoc, sp_comp, h₁]
    _ = sp liftR ≫ π k ≫ h := by rw [hi]
    _ = _ := by simp only [← Category.assoc, sp_comp, h₂]
lemma path_zero (j : Fin 3) : sp (pathR k j) (zL k) = sp (zeroR k) (zK k) := by
  rw [← Scheme.Hom.comp_apply, sp_comp]
  have he : (Polynomial.evalRingHom (0 : k)).comp (pathR k j) = zeroR k := by
    apply MvPolynomial.ringHom_ext
    · intro z
      simp [pathR, zeroR]
    · rintro ⟨i⟩
      by_cases hi : i=j <;> simp [pathR, zeroR, hi]
  rw [he]
lemma invariant_axis {P : Scheme.{u}} (h : SB k ⟶ P) (hi : π k ≫ h = τ k ≫ h) (j : Fin 3) :
    h (sp (zeroR k) (zK k)) = h (sp (axisR k j) (zK k)) := by
  have := isO k
  have hc := agree_const (sp (pathR k j) ≫ h)
    (sp (Polynomial.C : k →+* Polynomial k) ≫ sp (axisR k j) ≫ h) (jL k)
    (by simpa only [Category.assoc] using const_path k j h hi)
    (fun s t => by
      simp only [Scheme.Hom.comp_apply]
      rw [Subsingleton.elim (sp (Polynomial.C : k →+* Polynomial k) s) (sp (Polynomial.C : k →+* Polynomial k) t)]) (zL k)
  simp only [Scheme.Hom.comp_apply, path_zero] at hc
  rw [Subsingleton.elim (sp (Polynomial.C : k →+* Polynomial k) (zL k)) (zK k)] at hc
  exact hc

abbrev lineR : Q k →+* Polynomial k := MvPolynomial.eval₂Hom Polynomial.C ![0, Polynomial.X]
abbrev o : SQ k := sp (lineR k) (zL k)
lemma s_o : sp (sR k) (o k) = sp (axisR k 2) (zK k) := by
  change sp (sR k) (sp (lineR k) (sp (Polynomial.evalRingHom (0 : k)) (zK k))) = _
  have he : (Polynomial.evalRingHom (0 : k)).comp ((lineR k).comp (sR k)) = axisR k 2 := by
    apply MvPolynomial.ringHom_ext
    · intro z
      simp [lineR, sR, axisR]
    · rintro ⟨i⟩
      fin_cases i <;> simp [lineR, sR, axisR]
  rw [← Scheme.Hom.comp_apply, ← Scheme.Hom.comp_apply, sp_comp, sp_comp, he]
lemma axis_mem : sp (axisR k 0) (zK k) ∈ U k := by
  change axisR k 0 (x k 0) ∉ (⊥ : Ideal k)
  simp [axisR]
lemma line_surj : Function.Surjective (lineR k) := by
  let φ : Polynomial k →+* Q k := Polynomial.eval₂RingHom MvPolynomial.C (a k 1)
  have h : (lineR k).comp φ = RingHom.id _ := by
    apply Polynomial.ringHom_ext
    · intro z
      simp [lineR, φ]
    · simp [lineR, φ]
  exact fun z => ⟨φ z, DFunLike.congr_fun h z⟩
lemma line_closed (z : SL k) (hz : IsClosed ({z} : Set _)) :
    IsClosed ({sp (lineR k) z} : Set (SQ k)) :=
  PrimeSpectrum.comap_singleton_isClosed_of_surjective _ (lineR k) (line_surj k) z hz
lemma line_miss (z : SL k) (hz : Polynomial.X ∉ z.asIdeal) (s : SB k) (hs : s ∈ U k) :
    sp (qR k) s ≠ sp (lineR k) z := by
  intro e
  have h₀ : a k 0 ∈ (sp (lineR k) z).asIdeal := by rw [prime_mem]; simp [lineR]
  have h₁ : a k 1 ∉ (sp (lineR k) z).asIdeal := by rw [prime_mem]; simpa [lineR] using hz
  rw [← e, prime_mem] at h₀ h₁
  have h₀' : x k 0 * x k 2 ∈ s.asIdeal := by simpa [qR] using h₀
  have h₂ : x k 2 ∈ s.asIdeal := (s.isPrime.mem_or_mem h₀').resolve_left hs
  apply h₁
  have hh : qR k (a k 1) = x k 1 * x k 2 := by simp [qR]
  rw [hh]
  exact Ideal.mul_mem_left _ _ h₂

lemma D_nonempty {R : Type u} [CommRing R] [IsDomain R] {x : R} (hx : x ≠ 0) :
    (PrimeSpectrum.basicOpen x : Set (PrimeSpectrum R)).Nonempty :=
  ⟨⟨⊥, Ideal.isPrime_bot⟩, by simpa using hx⟩
lemma line_point (W : (SQ k).Opens) (hw : o k ∈ W) :
    ∃ z : SL k, sp (lineR k) z ∈ W ∧ IsClosed ({z} : Set (SL k)) ∧ Polynomial.X ∉ z.asIdeal := by
  let V : (SL k).Opens := sp (lineR k) ⁻¹ᵁ W
  let D : (SL k).Opens := PrimeSpectrum.basicOpen Polynomial.X
  have hn : (V : Set (SL k)).Nonempty := ⟨zL k, hw⟩
  have hd : (D : Set (SL k)).Nonempty := D_nonempty Polynomial.X_ne_zero
  obtain ⟨z, hz, hcl⟩ := PrimeSpectrum.exists_isClosed_singleton_of_isJacobsonRing (R := Polynomial k)
    ((V : Set (SL k)) ∩ (D : Set (SL k))) (V.isOpen.inter D.isOpen)
    ((D.isOpen.dense hd).inter_open_nonempty _ V.isOpen hn)
  exact ⟨z, hz.1, hcl, hz.2⟩

lemma noPush (hp : HasPushout (F k) (G k)) : False := by
  let P := pushout (F k) (G k)
  let i : dbl (U k) ⟶ P := pushout.inl _ _
  let j : dbl (U k) ⟶ P := pushout.inr _ _
  have eqp : F k ≫ i = G k ≫ j := pushout.condition
  have hl : π k ≫ l (U k) ≫ i = τ k ≫ l (U k) ≫ j := by
    calc
      _ = l (E k) ≫ F k ≫ i := by rw [← Category.assoc, ← Category.assoc, dmap_l]
      _ = l (E k) ≫ G k ≫ j := by rw [eqp]
      _ = _ := by rw [← Category.assoc, ← Category.assoc, dmap_l]
  have hr : π k ≫ r (U k) ≫ i = τ k ≫ r (U k) ≫ j := by
    calc
      _ = r (E k) ≫ F k ≫ i := by rw [← Category.assoc, ← Category.assoc, dmap_r]
      _ = r (E k) ≫ G k ≫ j := by rw [eqp]
      _ = _ := by rw [← Category.assoc, ← Category.assoc, dmap_r]
  have cancelSec {h₁ h₂ : SB k ⟶ P} (h : π k ≫ h₁ = τ k ≫ h₂) : h₁ = h₂ := by
    have H := congrArg (fun m => sp (LaurentPolynomial.eval₂ (RingHom.id (R k)) 1) ≫ m) h
    simpa only [← Category.assoc, secProj, secTau, Category.id_comp] using H
  rw [← cancelSec hl] at hl
  rw [← cancelSec hr] at hr
  let α := sp (sR k) ≫ l (U k) ≫ i
  let β := sp (sR k) ≫ r (U k) ≫ i
  have ho : α (o k) = β (o k) := by
    change (l (U k) ≫ i) (sp (sR k) (o k)) = (r (U k) ≫ i) (sp (sR k) (o k))
    rw [s_o]
    rw [← invariant_axis k _ hl 2, invariant_axis k _ hl 0,
      ← invariant_axis k _ hr 2, invariant_axis k _ hr 0]
    exact congrArg i (dbl_pt _ (axis_mem k))
  let D : (SQ k).Opens := PrimeSpectrum.basicOpen (a k 0)
  have hn : (D : Set (SQ k)).Nonempty := D_nonempty (MvPolynomial.X_ne_zero _)
  have hD : D.ι ≫ α = D.ι ≫ β := by
    have hsub : D ≤ sp (sR k) ⁻¹ᵁ U k := by
      intro z hz
      change a k 0 ∉ z.asIdeal at hz
      change sR k (x k 0) ∉ z.asIdeal
      simpa [sR] using hz
    have hh := congrArg (fun m => m ≫ i) (through hsub)
    simpa [α, β, Category.assoc] using hh
  obtain ⟨A, hA, hmem, _⟩ := exists_isAffineOpen_mem_and_subset (U := (⊤ : P.Opens)) (x := α (o k)) (by simp)
  let W : (SQ k).Opens := α ⁻¹ᵁ A ⊓ β ⁻¹ᵁ A
  have hw : o k ∈ W := ⟨hmem, by change β (o k) ∈ A; rwa [← ho]⟩
  obtain ⟨z, hz, hzc, hzx⟩ := line_point k W hw
  let t : SQ k := sp (lineR k) z
  have h : α t = β t := agree_of_affine α β D hn hD A hA hz.1 hz.2
  let V : (SQ k).Opens := ⟨{t}ᶜ, (line_closed k z hzc).isOpen_compl⟩
  have e : U k ≤ sp (qR k) ⁻¹ᵁ V := fun s hs => line_miss k z hzx s hs
  let q := dmap (U k) V (sp (qR k)) e
  have eq : F k ≫ q = G k ≫ q := by
    apply pushout.hom_ext
    · change l (E k) ≫ F k ≫ q = l (E k) ≫ G k ≫ q
      rw [← Category.assoc, ← Category.assoc, dmap_l, dmap_l, Category.assoc, Category.assoc]
      rw [show l (U k) ≫ q = sp (qR k) ≫ l V from dmap_l _ _ _ _, ← Category.assoc, ← Category.assoc, q_act]
    · change r (E k) ≫ F k ≫ q = r (E k) ≫ G k ≫ q
      rw [← Category.assoc, ← Category.assoc, dmap_r, dmap_r, Category.assoc, Category.assoc]
      rw [show r (U k) ≫ q = sp (qR k) ≫ r V from dmap_r _ _ _ _, ← Category.assoc, ← Category.assoc, q_act]
  let m : P ⟶ dbl V := pushout.desc q q eq
  have hmq : i ≫ m = q := pushout.inl_desc _ _ _
  have hm₁ : α ≫ m = l V := by
    simp only [α, Category.assoc, hmq]
    rw [show l (U k) ≫ q = sp (qR k) ≫ l V from dmap_l _ _ _ _, ← Category.assoc, q_sec, Category.id_comp]
  have hm₂ : β ≫ m = r V := by
    simp only [β, Category.assoc, hmq]
    rw [show r (U k) ≫ q = sp (qR k) ≫ r V from dmap_r _ _ _ _, ← Category.assoc, q_sec, Category.id_comp]
  have ht : l V t = r V t := by
    rw [← hm₁, ← hm₂]
    exact congrArg m h
  exact (dbl_range V ht).1 rfl
end Example
end
end OMA.MO377400

open OMA.MO377400
set_option maxHeartbeats 2000000 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_377400.main) := by
  intro h
  let k := ULift ℚ
  have : Field k := inferInstanceAs (Field (ULift ℚ))
  have := smoothProj (R k)
  have := smoothTau k
  have := surjProj (R k)
  have := surjTau k
  apply noPush k
  exact h k _ _ _ (pX k) (F k) (G k) (finiteX k) (compactX k)
    (dmap_smooth _ _ _ _) (dmap_smooth _ _ _ _)
    (dmap_surj _ _ _ _) (dmap_surj _ _ _ _)
    (dmap_conn _ _ _ rfl (connProj (R k))) (dmap_conn _ _ _ (equalpre k) (connTau k))
