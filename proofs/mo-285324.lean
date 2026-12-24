import OMAStatements.S_mo_285324

/-!
# Disproof of MO 285324: Isomorphisms of finite type algebraic stacks need not spread out

Let `A = ⨁_{p prime} ℤ/pℤ` and for each `a ∈ A` let `denom(a) = ∏_{p ∈ supp(a)} p ∈ ℤ`.
We construct two étale commutative group schemes over `Spec ℤ`:
* `G₁ = ∐_{a ∈ A} Spec ℤ` (the constant group scheme `A`), and
* `G₂ = ∐_{a ∈ A} Spec ℤ[1/denom(a)]`, an open subgroup scheme of `G₁` whose fiber over `Spec ℚ`
  is `A` while its fiber over any prime `p` is `{a ∈ A | a_p = 0}`, which has no `p`-torsion.

Their classifying stacks `BG₁ = [Spec ℤ / G₁]` and `BG₂ = [Spec ℤ / G₂]` are finite type algebraic
stacks over `Spec ℤ` (both admit the identity smooth cover `Spec ℤ ⟶ Spec ℤ`). Over `Spec ℚ` the
open immersion `G₂ ↪ G₁` induces an equivalence of fibered categories of fppf torsors `BG₁ ≃ BG₂`.
However, any nonempty étale `U ⟶ Spec ℤ` has open nonempty image in `Spec ℤ`, hence contains some
closed point `(p)`. Over the residue field `κ(x)` of a lift `x ∈ U` of `(p)`, any equivalence
`Torsor G₁ κ(x) ≃ Torsor G₂ κ(x)` induces a group isomorphism on torsor endomorphisms, hence
`A ≅ {a ∈ A | a_p = 0}`, contradicting the existence of nonzero `p`-torsion in `A`.
-/

namespace OMA.P_mo_285324

open CategoryTheory Opposite AlgebraicGeometry Limits OMA.S_mo_285324

noncomputable section

/-! ### Part 1: The torsion abelian group `A = ⨁_{p prime} ℤ/pℤ` and denominators -/

private abbrev PrimeIdx : Type := { p : ℕ // p.Prime }

private abbrev A : Type := Π₀ (p : PrimeIdx), ZMod p.1

private def denomNat (a : A) : ℕ :=
  a.support.prod (fun p => p.1)

private def denom (a : A) : ℤ :=
  (denomNat a : ℤ)

private lemma denomNat_pos (a : A) : 0 < denomNat a :=
  Finset.prod_pos (fun p _ => p.2.pos)

private lemma denom_ne_zero (a : A) : denom a ≠ 0 := by
  rw [denom]
  exact_mod_cast (denomNat_pos a).ne'

private lemma denom_zero : denom 0 = 1 := by
  simp [denom, denomNat]

private lemma denom_neg (a : A) : denom (-a) = denom a := by
  have hsupp : (-a).support = a.support := by
    ext p
    simp
  simp [denom, denomNat, hsupp]

private lemma denom_add_dvd (a b : A) : denom (a + b) ∣ denom a * denom b := by
  have hsub : (a + b).support ⊆ a.support ∪ b.support := by
    intro p hp
    rw [DFinsupp.mem_support_iff, DFinsupp.add_apply] at hp
    rw [Finset.mem_union, DFinsupp.mem_support_iff, DFinsupp.mem_support_iff]
    by_contra h
    push Not at h
    exact hp (by rw [h.1, h.2, add_zero])
  have h1 : denomNat (a + b) ∣ (a.support ∪ b.support).prod (fun p => p.1) :=
    Finset.prod_dvd_prod_of_subset _ _ _ hsub
  have h2 : (a.support ∪ b.support).prod (fun p => p.1) ∣ denomNat a * denomNat b := by
    refine ⟨(a.support ∩ b.support).prod (fun p => p.1), ?_⟩
    exact (Finset.prod_union_inter (s₁ := a.support) (s₂ := b.support) (f := fun p => p.1)).symm
  rw [denom, denom, denom]
  exact_mod_cast dvd_trans h1 h2

private lemma prime_dvd_denom_iff (q : PrimeIdx) (a : A) :
    ((q.1 : ℤ) ∣ denom a) ↔ a q ≠ 0 := by
  rw [denom, Int.natCast_dvd_natCast, denomNat, q.2.prime.dvd_finsetProd_iff]
  constructor
  · rintro ⟨p, hp, hqp⟩
    have heq : q.1 = p.1 := (Nat.prime_dvd_prime_iff_eq q.2 p.2).mp hqp
    have hpq : p = q := Subtype.ext heq.symm
    rw [← hpq]
    exact DFinsupp.mem_support_iff.mp hp
  · intro hne
    exact ⟨q, DFinsupp.mem_support_iff.mpr hne, dvd_refl _⟩

private lemma not_addEquiv_A_sub (p : PrimeIdx)
    (e : A ≃ { a : A // a p = 0 })
    (he : ∀ x y : A, (e (x + y)).val = (e x).val + (e y).val) : False := by
  have he0 : (e 0).val = 0 := by
    have h := he 0 0
    rw [add_zero] at h
    exact add_left_cancel (h.symm.trans (add_zero _).symm)
  have he_nsmul : ∀ (n : ℕ) (x : A), (e (n • x)).val = n • (e x).val := by
    intro n x
    induction n with
    | zero => simp [he0]
    | succ n ih =>
      rw [succ_nsmul, he, ih, succ_nsmul]
  have : Fact p.1.Prime := ⟨p.2⟩
  let g : A := DFinsupp.single p (1 : ZMod p.1)
  have hg_ne : g ≠ 0 := by
    intro h0
    have hp1 : g p = 0 := by rw [h0]; rfl
    rw [DFinsupp.single_eq_same] at hp1
    exact one_ne_zero hp1
  have hpg : p.1 • g = 0 := by
    ext q
    rw [DFinsupp.coe_smul, Pi.smul_apply, DFinsupp.coe_zero, Pi.zero_apply]
    by_cases hqp : q = p
    · subst hqp
      simp [g, nsmul_eq_mul]
    · simp [g, DFinsupp.single_eq_of_ne hqp]
  let b : A := (e g).val
  have hpb : p.1 • b = 0 := by
    change p.1 • (e g).val = 0
    rw [← he_nsmul, hpg, he0]
  have hb0 : b = 0 := by
    ext q
    by_cases hqp : q = p
    · subst hqp
      exact (e g).property
    · have hq : (p.1 • b) q = 0 := by rw [hpb]; rfl
      rw [DFinsupp.coe_smul, Pi.smul_apply, nsmul_eq_mul] at hq
      have : Fact q.1.Prime := ⟨q.2⟩
      have hp_ne_zero : (p.1 : ZMod q.1) ≠ 0 := by
        intro h0
        have hdvd : q.1 ∣ p.1 := (ZMod.natCast_eq_zero_iff p.1 q.1).mp h0
        have heq : q.1 = p.1 := (Nat.prime_dvd_prime_iff_eq q.2 p.2).mp hdvd
        exact hqp (Subtype.ext heq)
      exact (mul_eq_zero.mp hq).resolve_left hp_ne_zero
  have heg0 : e g = e 0 := Subtype.ext (hb0.trans he0.symm)
  exact hg_ne (e.injective heg0)

/-! ### Part 2: Disjoint-union commutative étale group schemes over `Spec ℤ` -/

private abbrev compScheme (d : A → ℤ) (a : A) : Scheme.{0} :=
  Spec (CommRingCat.of (Localization.Away (d a)))

private def compIncl (d : A → ℤ) (a : A) : compScheme d a ⟶ specZ :=
  Spec.map (CommRingCat.ofHom (algebraMap ℤ (Localization.Away (d a))))

private instance compIncl_isOpenImmersion (d : A → ℤ) (a : A) :
    IsOpenImmersion (compIncl d a) :=
  Scheme.isOpenImmersion_SpecMap_localizationAway (R := CommRingCat.of ℤ) (d a)

private lemma mem_range_compIncl_iff (d : A → ℤ) (a : A) (z : specZ) :
    z ∈ Set.range (compIncl d a) ↔ d a ∉ z.asIdeal := by
  have hr : Set.range (compIncl d a) =
      (PrimeSpectrum.basicOpen (d a) : Set (PrimeSpectrum ℤ)) :=
    PrimeSpectrum.localization_away_comap_range (Localization.Away (d a)) (d a)
  rw [hr]
  rfl

private abbrev GScheme (d : A → ℤ) : Scheme.{0} :=
  ∐ compScheme d

private instance sigmaIota_isOpenImmersion (d : A → ℤ) (a : A) :
    IsOpenImmersion (Sigma.ι (compScheme d) a) :=
  (sigmaOpenCover (compScheme d)).map_prop a

private def GHom (d : A → ℤ) : GScheme d ⟶ specZ :=
  Sigma.desc (compIncl d)

private abbrev GOver (d : A → ℤ) : Over specZ :=
  Over.mk (GHom d)

private abbrev baseObj : Over specZ :=
  Over.mk (𝟙 specZ)

private lemma GHom_smooth (d : A → ℤ) : Smooth (GHom d) := by
  change Smooth (Sigma.desc (compIncl d))
  have : ∀ i : (sigmaOpenCover (compScheme d)).I₀,
      IsAffine ((sigmaOpenCover (compScheme d)).X i) :=
    fun a => inferInstanceAs (IsAffine (compScheme d a))
  rw [HasRingHomProperty.iff_of_source_openCover (P := @Smooth.{0}) (Q := RingHom.Smooth)
    (sigmaOpenCover (compScheme d))]
  intro a
  have h : (sigmaOpenCover (compScheme d)).f a ≫ Sigma.desc (compIncl d) = compIncl d a :=
    Sigma.ι_desc (compIncl d) a
  rw [h]
  have hio : IsOpenImmersion (compIncl d a) := compIncl_isOpenImmersion d a
  have hsm : Smooth (compIncl d a) := SmoothOfRelativeDimension.smooth 0 (compIncl d a)
  exact hsm.smooth_appLE (isAffineOpen_top _) (isAffineOpen_top _) le_top

private abbrev ptIdx (d : A → ℤ) (x : GScheme d) : A :=
  ((sigmaMk (compScheme d)).symm x).1

private lemma mem_range_sigmaIota_ptIdx (d : A → ℤ) (x : GScheme d) :
    x ∈ Set.range (Sigma.ι (compScheme d) (ptIdx d x)) := by
  let p := (sigmaMk (compScheme d)).symm x
  refine ⟨p.2, ?_⟩
  change Sigma.ι (compScheme d) p.1 p.2 = x
  rw [← sigmaMk_mk (compScheme d) p.1 p.2]
  exact (sigmaMk (compScheme d)).apply_symm_apply x

private lemma disjoint_range_sigmaIota {d : A → ℤ} {a b : A} (hab : a ≠ b) :
    Disjoint (Set.range (Sigma.ι (compScheme d) a)) (Set.range (Sigma.ι (compScheme d) b)) := by
  rw [Set.disjoint_iff]
  rintro x ⟨⟨u, hu⟩, ⟨v, hv⟩⟩
  rw [← sigmaMk_mk] at hu hv
  have hinj := (sigmaMk (compScheme d)).injective (hu.trans hv.symm)
  exact hab (congr_arg Sigma.fst hinj)

private lemma range_sigmaIota_eq_iff {d : A → ℤ} {a b : A} {x : GScheme d}
    (ha : x ∈ Set.range (Sigma.ι (compScheme d) a))
    (hb : x ∈ Set.range (Sigma.ι (compScheme d) b)) : a = b := by
  by_contra h
  exact Set.disjoint_left.mp (disjoint_range_sigmaIota h) ha hb

private def mulOpen (d : A → ℤ) (p : A × A) :
    (pullback (GHom d) (GHom d)).Opens :=
  (pullback.fst (GHom d) (GHom d) ⁻¹ᵁ (Sigma.ι (compScheme d) p.1).opensRange) ⊓
    (pullback.snd (GHom d) (GHom d) ⁻¹ᵁ (Sigma.ι (compScheme d) p.2).opensRange)

private abbrev mulCover (d : A → ℤ) : (pullback (GHom d) (GHom d)).OpenCover where
  I₀ := A × A
  X p := (mulOpen d p).toScheme
  f p := (mulOpen d p).ι
  mem₀ := by
    rw [Scheme.presieve₀_mem_precoverage_iff]
    refine ⟨fun z => ?_, fun p => inferInstance⟩
    let p : A × A := (ptIdx d (pullback.fst (GHom d) (GHom d) z),
      ptIdx d (pullback.snd (GHom d) (GHom d) z))
    have hz : z ∈ mulOpen d p :=
      ⟨mem_range_sigmaIota_ptIdx d _, mem_range_sigmaIota_ptIdx d _⟩
    exact ⟨p, ⟨z, hz⟩, rfl⟩

private def mulPiece (d : A → ℤ) (hdadd : ∀ a b, d (a + b) ∣ d a * d b) (p : A × A) :
    (mulOpen d p).toScheme ⟶ GScheme d :=
  let m : (mulOpen d p).toScheme ⟶ specZ :=
    (mulOpen d p).ι ≫ pullback.fst (GHom d) (GHom d) ≫ GHom d
  have hsub : Set.range m ⊆ Set.range (compIncl d (p.1 + p.2)) := by
    rintro _ ⟨w, rfl⟩
    rw [mem_range_compIncl_iff]
    have hw : (mulOpen d p).ι w ∈ mulOpen d p := w.property
    obtain ⟨u, hu⟩ := hw.1
    obtain ⟨v, hv⟩ := hw.2
    have h1 : m w = compIncl d p.1 u := by
      change GHom d (pullback.fst (GHom d) (GHom d) ((mulOpen d p).ι w)) = _
      rw [← hu, ← Scheme.Hom.comp_apply]
      dsimp only [GHom]
      rw [Sigma.ι_desc]
    have h2 : m w = compIncl d p.2 v := by
      have hcond : (mulOpen d p).ι ≫ pullback.fst (GHom d) (GHom d) ≫ GHom d =
          (mulOpen d p).ι ≫ pullback.snd (GHom d) (GHom d) ≫ GHom d := by
        rw [pullback.condition]
      rw [show m w = ((mulOpen d p).ι ≫ pullback.snd (GHom d) (GHom d) ≫ GHom d) w from
        congr_arg (fun φ : (mulOpen d p).toScheme ⟶ specZ => φ w) hcond]
      change GHom d (pullback.snd (GHom d) (GHom d) ((mulOpen d p).ι w)) = _
      rw [← hv, ← Scheme.Hom.comp_apply]
      dsimp only [GHom]
      rw [Sigma.ι_desc]
    have hda : d p.1 ∉ (m w).asIdeal :=
      (mem_range_compIncl_iff d p.1 (m w)).mp ⟨u, h1.symm⟩
    have hdb : d p.2 ∉ (m w).asIdeal :=
      (mem_range_compIncl_iff d p.2 (m w)).mp ⟨v, h2.symm⟩
    have hdab : d p.1 * d p.2 ∉ (m w).asIdeal := fun hmem =>
      (m w).isPrime.mem_or_mem hmem |>.elim hda hdb
    intro hmem
    obtain ⟨c, hc⟩ := hdadd p.1 p.2
    exact hdab (hc ▸ Ideal.mul_mem_right c _ hmem)
  IsOpenImmersion.lift (compIncl d (p.1 + p.2)) m hsub ≫ Sigma.ι (compScheme d) (p.1 + p.2)

private lemma mulPiece_glue (d : A → ℤ) (hdadd : ∀ a b, d (a + b) ∣ d a * d b)
    (p₁ p₂ : (mulCover d).I₀) :
    pullback.fst ((mulCover d).f p₁) ((mulCover d).f p₂) ≫ mulPiece d hdadd p₁ =
      pullback.snd ((mulCover d).f p₁) ((mulCover d).f p₂) ≫ mulPiece d hdadd p₂ := by
  by_cases hp : p₁ = p₂
  · subst hp
    have hfst : pullback.fst ((mulOpen d p₁).ι) ((mulOpen d p₁).ι) =
        pullback.snd ((mulOpen d p₁).ι) ((mulOpen d p₁).ι) := by
      rw [← cancel_mono ((mulOpen d p₁).ι), pullback.condition]
    change pullback.fst ((mulOpen d p₁).ι) ((mulOpen d p₁).ι) ≫ mulPiece d hdadd p₁ =
      pullback.snd ((mulOpen d p₁).ι) ((mulOpen d p₁).ι) ≫ mulPiece d hdadd p₁
    rw [hfst]
  · apply Scheme.hom_ext_of_forall
    intro w
    exfalso
    have hz1 : (pullback.fst ((mulOpen d p₁).ι) ((mulOpen d p₂).ι) ≫ (mulOpen d p₁).ι) w ∈
        mulOpen d p₁ := (pullback.fst ((mulOpen d p₁).ι) ((mulOpen d p₂).ι) w).property
    have hz2 : (pullback.snd ((mulOpen d p₁).ι) ((mulOpen d p₂).ι) ≫ (mulOpen d p₂).ι) w ∈
        mulOpen d p₂ := (pullback.snd ((mulOpen d p₁).ι) ((mulOpen d p₂).ι) w).property
    rw [← pullback.condition] at hz2
    have h1 : p₁.1 = p₂.1 := range_sigmaIota_eq_iff hz1.1 hz2.1
    have h2 : p₁.2 = p₂.2 := range_sigmaIota_eq_iff hz1.2 hz2.2
    exact hp (Prod.ext h1 h2)

private def GMul (d : A → ℤ) (hdadd : ∀ a b, d (a + b) ∣ d a * d b) :
    pullback (GHom d) (GHom d) ⟶ GScheme d :=
  (mulCover d).glueMorphisms (mulPiece d hdadd) (mulPiece_glue d hdadd)

private lemma mulCover_ι_GMul (d : A → ℤ) (hdadd : ∀ a b, d (a + b) ∣ d a * d b) (p : A × A) :
    (mulOpen d p).ι ≫ GMul d hdadd = mulPiece d hdadd p :=
  Scheme.Cover.ι_glueMorphisms (mulCover d) (mulPiece d hdadd) (mulPiece_glue d hdadd) p

private lemma GMul_comp_GHom (d : A → ℤ) (hdadd : ∀ a b, d (a + b) ∣ d a * d b) :
    GMul d hdadd ≫ GHom d = pullback.fst (GHom d) (GHom d) ≫ GHom d := by
  apply (mulCover d).hom_ext
  intro p
  rw [← Category.assoc]
  change ((mulOpen d p).ι ≫ GMul d hdadd) ≫ GHom d = _
  rw [mulCover_ι_GMul]
  dsimp only [mulPiece]
  have hι : Sigma.ι (compScheme d) (p.1 + p.2) ≫ GHom d = compIncl d (p.1 + p.2) :=
    Sigma.ι_desc (compIncl d) (p.1 + p.2)
  exact (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) hι).trans (IsOpenImmersion.lift_fac _ _ _))

private def GComp (d : A → ℤ) (hdadd : ∀ a b, d (a + b) ∣ d a * d b)
    (T : Over specZ) (r₁ r₂ : T ⟶ GOver d) : T ⟶ GOver d :=
  Over.homMk
    (pullback.lift r₁.left r₂.left ((Over.w r₁).trans (Over.w r₂).symm) ≫ GMul d hdadd)
    (by
      change (pullback.lift r₁.left r₂.left _ ≫ GMul d hdadd) ≫ GHom d = T.hom
      rw [Category.assoc, GMul_comp_GHom, pullback.lift_fst_assoc]
      exact Over.w r₁)

private lemma range_id_subset_compIncl_zero (d : A → ℤ) (hd0 : d 0 = 1) :
    Set.range (𝟙 specZ) ⊆ Set.range (compIncl d 0) := by
  rintro _ ⟨z, rfl⟩
  rw [mem_range_compIncl_iff, hd0]
  intro h1
  exact z.2.ne_top (Ideal.eq_top_of_isUnit_mem _ h1 isUnit_one)

private def GId (d : A → ℤ) (hd0 : d 0 = 1) : baseObj ⟶ GOver d :=
  Over.homMk
    (IsOpenImmersion.lift (compIncl d 0) (𝟙 specZ) (range_id_subset_compIncl_zero d hd0) ≫
      Sigma.ι (compScheme d) 0)
    (by
      change (_ ≫ Sigma.ι (compScheme d) 0) ≫ GHom d = 𝟙 specZ
      dsimp only [GHom]
      rw [Category.assoc, Sigma.ι_desc, IsOpenImmersion.lift_fac])

private lemma GId_left (d : A → ℤ) (hd0 : d 0 = 1) :
    (GId d hd0).left =
      IsOpenImmersion.lift (compIncl d 0) (𝟙 specZ) (range_id_subset_compIncl_zero d hd0) ≫
        Sigma.ι (compScheme d) 0 := rfl

private lemma range_compIncl_neg (d : A → ℤ) (hdneg : ∀ a, d (-a) = d a) (a : A) :
    Set.range (compIncl d a) ⊆ Set.range (compIncl d (-a)) := by
  intro z hz
  rw [mem_range_compIncl_iff, hdneg]
  exact (mem_range_compIncl_iff d a z).mp hz

private def compInvPiece (d : A → ℤ) (hdneg : ∀ a, d (-a) = d a) (a : A) :
    compScheme d a ⟶ compScheme d (-a) :=
  IsOpenImmersion.lift (compIncl d (-a)) (compIncl d a) (range_compIncl_neg d hdneg a)

private def GInv (d : A → ℤ) (hdneg : ∀ a, d (-a) = d a) : GOver d ⟶ GOver d :=
  Over.homMk
    (Sigma.desc (fun a => compInvPiece d hdneg a ≫ Sigma.ι (compScheme d) (-a)))
    (by
      change Sigma.desc _ ≫ GHom d = GHom d
      apply Sigma.hom_ext
      intro a
      dsimp only [GHom, compInvPiece]
      rw [Sigma.ι_desc_assoc, Category.assoc, Sigma.ι_desc, IsOpenImmersion.lift_fac,
          Sigma.ι_desc])

private lemma GInv_left (d : A → ℤ) (hdneg : ∀ a, d (-a) = d a) :
    (GInv d hdneg).left =
      Sigma.desc (fun a => compInvPiece d hdneg a ≫ Sigma.ι (compScheme d) (-a)) := rfl

private lemma GComp_local (d : A → ℤ) (hdadd : ∀ a b, d (a + b) ∣ d a * d b)
    {T : Over specZ} (r₁ r₂ : T ⟶ GOver d) (V : T.left.Opens) (a b : A)
    (u₁ : V.toScheme ⟶ compScheme d a) (u₂ : V.toScheme ⟶ compScheme d b)
    (h₁ : V.ι ≫ r₁.left = u₁ ≫ Sigma.ι (compScheme d) a)
    (h₂ : V.ι ≫ r₂.left = u₂ ≫ Sigma.ι (compScheme d) b) :
    ∃ u : V.toScheme ⟶ compScheme d (a + b),
      V.ι ≫ (GComp d hdadd T r₁ r₂).left = u ≫ Sigma.ι (compScheme d) (a + b) := by
  let k : V.toScheme ⟶ pullback (GHom d) (GHom d) :=
    V.ι ≫ pullback.lift r₁.left r₂.left ((Over.w r₁).trans (Over.w r₂).symm)
  have hk_range : Set.range k ⊆ Set.range (mulOpen d (a, b)).ι := by
    rintro _ ⟨w, rfl⟩
    have hw1 : pullback.fst (GHom d) (GHom d) (k w) ∈ Set.range (Sigma.ι (compScheme d) a) := by
      refine ⟨u₁ w, ?_⟩
      change (u₁ ≫ Sigma.ι (compScheme d) a) w = _
      rw [← h₁, ← Scheme.Hom.comp_apply]
      dsimp only [k]
      rw [Category.assoc, pullback.lift_fst]
    have hw2 : pullback.snd (GHom d) (GHom d) (k w) ∈ Set.range (Sigma.ι (compScheme d) b) := by
      refine ⟨u₂ w, ?_⟩
      change (u₂ ≫ Sigma.ι (compScheme d) b) w = _
      rw [← h₂, ← Scheme.Hom.comp_apply]
      dsimp only [k]
      rw [Category.assoc, pullback.lift_snd]
    exact ⟨⟨k w, ⟨hw1, hw2⟩⟩, rfl⟩
  let kl : V.toScheme ⟶ (mulOpen d (a, b)).toScheme :=
    IsOpenImmersion.lift (mulOpen d (a, b)).ι k hk_range
  have hkl : kl ≫ (mulOpen d (a, b)).ι = k :=
    IsOpenImmersion.lift_fac (mulOpen d (a, b)).ι k hk_range
  have hcomp : V.ι ≫ (GComp d hdadd T r₁ r₂).left = kl ≫ mulPiece d hdadd (a, b) := by
    change k ≫ GMul d hdadd = kl ≫ mulPiece d hdadd (a, b)
    rw [← hkl, Category.assoc, mulCover_ι_GMul]
  dsimp only [mulPiece] at hcomp
  rw [← Category.assoc] at hcomp
  exact ⟨_, hcomp⟩

private lemma factor_eq_of_same_comp {d : A → ℤ} {W : Scheme.{0}} {a : A}
    {f g : W ⟶ GScheme d}
    (hGH : f ≫ GHom d = g ≫ GHom d)
    {uf ug : W ⟶ compScheme d a}
    (hf : f = uf ≫ Sigma.ι (compScheme d) a)
    (hg : g = ug ≫ Sigma.ι (compScheme d) a) : f = g := by
  rw [hf, hg]
  congr 1
  rw [← cancel_mono (compIncl d a)]
  have h1 : uf ≫ compIncl d a = f ≫ GHom d := by
    rw [hf, Category.assoc]
    dsimp only [GHom]
    rw [Sigma.ι_desc]
  have h2 : ug ≫ compIncl d a = g ≫ GHom d := by
    rw [hg, Category.assoc]
    dsimp only [GHom]
    rw [Sigma.ι_desc]
  rw [h1, h2, hGH]

private lemma factor_eq_of_eq_idx {d : A → ℤ} {W : Scheme.{0}} {a b : A}
    (hab : a = b) {f g : W ⟶ GScheme d}
    (hGH : f ≫ GHom d = g ≫ GHom d)
    {uf : W ⟶ compScheme d a} {ug : W ⟶ compScheme d b}
    (hf : f = uf ≫ Sigma.ι (compScheme d) a)
    (hg : g = ug ≫ Sigma.ι (compScheme d) b) : f = g := by
  subst hab
  exact factor_eq_of_same_comp hGH hf hg

private lemma GComp_comm (d : A → ℤ) (hdadd : ∀ a b, d (a + b) ∣ d a * d b)
    (T : Over specZ) (r₁ r₂ : T ⟶ GOver d) :
    GComp d hdadd T r₁ r₂ = GComp d hdadd T r₂ r₁ := by
  apply Over.OverMorphism.ext
  apply Scheme.hom_ext_of_forall
  intro x
  let a := ptIdx d (r₁.left x)
  let b := ptIdx d (r₂.left x)
  let V : T.left.Opens :=
    (r₁.left ⁻¹ᵁ (Sigma.ι (compScheme d) a).opensRange) ⊓
      (r₂.left ⁻¹ᵁ (Sigma.ι (compScheme d) b).opensRange)
  have hxV : x ∈ V := ⟨mem_range_sigmaIota_ptIdx d (r₁.left x),
    mem_range_sigmaIota_ptIdx d (r₂.left x)⟩
  have hsub1 : Set.range (V.ι ≫ r₁.left) ⊆ Set.range (Sigma.ι (compScheme d) a) := by
    rintro _ ⟨w, rfl⟩; exact w.property.1
  have hsub2 : Set.range (V.ι ≫ r₂.left) ⊆ Set.range (Sigma.ι (compScheme d) b) := by
    rintro _ ⟨w, rfl⟩; exact w.property.2
  let u₁ := IsOpenImmersion.lift (Sigma.ι (compScheme d) a) (V.ι ≫ r₁.left) hsub1
  let u₂ := IsOpenImmersion.lift (Sigma.ι (compScheme d) b) (V.ι ≫ r₂.left) hsub2
  have hu₁ : V.ι ≫ r₁.left = u₁ ≫ Sigma.ι (compScheme d) a :=
    (IsOpenImmersion.lift_fac _ _ hsub1).symm
  have hu₂ : V.ι ≫ r₂.left = u₂ ≫ Sigma.ι (compScheme d) b :=
    (IsOpenImmersion.lift_fac _ _ hsub2).symm
  obtain ⟨u12, hu12⟩ := GComp_local d hdadd r₁ r₂ V a b u₁ u₂ hu₁ hu₂
  obtain ⟨u21, hu21⟩ := GComp_local d hdadd r₂ r₁ V b a u₂ u₁ hu₂ hu₁
  refine ⟨V, hxV, factor_eq_of_eq_idx (add_comm a b) ?_ hu12 hu21⟩
  rw [Category.assoc, Category.assoc]
  exact congrArg (V.ι ≫ ·) ((Over.w (GComp d hdadd T r₁ r₂)).trans
    (Over.w (GComp d hdadd T r₂ r₁)).symm)

private lemma GComp_id_left (d : A → ℤ)
    (hd0 : d 0 = 1) (hdadd : ∀ a b, d (a + b) ∣ d a * d b)
    (T : Over specZ) (r : T ⟶ GOver d) :
    GComp d hdadd T
      (r ≫ (Over.homMk (GHom d) (Category.comp_id _) : GOver d ⟶ baseObj) ≫ GId d hd0) r = r := by
  apply Over.OverMorphism.ext
  apply Scheme.hom_ext_of_forall
  intro x
  let a := ptIdx d (r.left x)
  let V : T.left.Opens := r.left ⁻¹ᵁ (Sigma.ι (compScheme d) a).opensRange
  have hxV : x ∈ V := mem_range_sigmaIota_ptIdx d (r.left x)
  have hsub : Set.range (V.ι ≫ r.left) ⊆ Set.range (Sigma.ι (compScheme d) a) := by
    rintro _ ⟨w, rfl⟩; exact w.property
  let u := IsOpenImmersion.lift (Sigma.ι (compScheme d) a) (V.ι ≫ r.left) hsub
  have hu : V.ι ≫ r.left = u ≫ Sigma.ι (compScheme d) a :=
    (IsOpenImmersion.lift_fac _ _ hsub).symm
  let r0 : T ⟶ GOver d :=
    r ≫ (Over.homMk (GHom d) (Category.comp_id _) : GOver d ⟶ baseObj) ≫ GId d hd0
  let u0 : V.toScheme ⟶ compScheme d 0 :=
    V.ι ≫ r.left ≫ GHom d ≫
      IsOpenImmersion.lift (compIncl d 0) (𝟙 specZ) (range_id_subset_compIncl_zero d hd0)
  have hu0 : V.ι ≫ r0.left = u0 ≫ Sigma.ι (compScheme d) 0 := by
    change V.ι ≫ r.left ≫ GHom d ≫ (GId d hd0).left = _
    rw [GId_left]
    simp only [u0, Category.assoc]
  obtain ⟨u0a, hu0a⟩ := GComp_local d hdadd r0 r V 0 a u0 u hu0 hu
  refine ⟨V, hxV, factor_eq_of_eq_idx (zero_add a) ?_ hu0a hu⟩
  rw [Category.assoc, Category.assoc]
  exact congrArg (V.ι ≫ ·) ((Over.w (GComp d hdadd T r0 r)).trans (Over.w r).symm)

private lemma GComp_inv_left (d : A → ℤ)
    (hd0 : d 0 = 1) (hdneg : ∀ a, d (-a) = d a) (hdadd : ∀ a b, d (a + b) ∣ d a * d b)
    (T : Over specZ) (r : T ⟶ GOver d) :
    GComp d hdadd T (r ≫ GInv d hdneg) r =
      r ≫ (Over.homMk (GHom d) (Category.comp_id _) : GOver d ⟶ baseObj) ≫ GId d hd0 := by
  apply Over.OverMorphism.ext
  apply Scheme.hom_ext_of_forall
  intro x
  let a := ptIdx d (r.left x)
  let V : T.left.Opens := r.left ⁻¹ᵁ (Sigma.ι (compScheme d) a).opensRange
  have hxV : x ∈ V := mem_range_sigmaIota_ptIdx d (r.left x)
  have hsub : Set.range (V.ι ≫ r.left) ⊆ Set.range (Sigma.ι (compScheme d) a) := by
    rintro _ ⟨w, rfl⟩; exact w.property
  let u := IsOpenImmersion.lift (Sigma.ι (compScheme d) a) (V.ι ≫ r.left) hsub
  have hu : V.ι ≫ r.left = u ≫ Sigma.ι (compScheme d) a :=
    (IsOpenImmersion.lift_fac _ _ hsub).symm
  let ri : T ⟶ GOver d := r ≫ GInv d hdneg
  let ui : V.toScheme ⟶ compScheme d (-a) := u ≫ compInvPiece d hdneg a
  have hui : V.ι ≫ ri.left = ui ≫ Sigma.ι (compScheme d) (-a) := by
    change V.ι ≫ r.left ≫ (GInv d hdneg).left = _
    rw [← Category.assoc, hu, Category.assoc, GInv_left, Sigma.ι_desc, Category.assoc]
  obtain ⟨u0', hu0'⟩ := GComp_local d hdadd ri r V (-a) a ui u hui hu
  let r0 : T ⟶ GOver d :=
    r ≫ (Over.homMk (GHom d) (Category.comp_id _) : GOver d ⟶ baseObj) ≫ GId d hd0
  let u0 : V.toScheme ⟶ compScheme d 0 :=
    V.ι ≫ r.left ≫ GHom d ≫
      IsOpenImmersion.lift (compIncl d 0) (𝟙 specZ) (range_id_subset_compIncl_zero d hd0)
  have hu0 : V.ι ≫ r0.left = u0 ≫ Sigma.ι (compScheme d) 0 := by
    change V.ι ≫ r.left ≫ GHom d ≫ (GId d hd0).left = _
    rw [GId_left]
    simp only [u0, Category.assoc]
  refine ⟨V, hxV, factor_eq_of_eq_idx (neg_add_cancel a) ?_ hu0' hu0⟩
  rw [Category.assoc, Category.assoc]
  exact congrArg (V.ι ≫ ·) ((Over.w (GComp d hdadd T ri r)).trans (Over.w r0).symm)

private lemma GComp_assoc (d : A → ℤ) (hdadd : ∀ a b, d (a + b) ∣ d a * d b)
    (T : Over specZ) (r₁ r₂ r₃ : T ⟶ GOver d) :
    GComp d hdadd T (GComp d hdadd T r₁ r₂) r₃ =
      GComp d hdadd T r₁ (GComp d hdadd T r₂ r₃) := by
  apply Over.OverMorphism.ext
  apply Scheme.hom_ext_of_forall
  intro x
  let a := ptIdx d (r₁.left x)
  let b := ptIdx d (r₂.left x)
  let c := ptIdx d (r₃.left x)
  let V : T.left.Opens :=
    (r₁.left ⁻¹ᵁ (Sigma.ι (compScheme d) a).opensRange) ⊓
      (r₂.left ⁻¹ᵁ (Sigma.ι (compScheme d) b).opensRange) ⊓
      (r₃.left ⁻¹ᵁ (Sigma.ι (compScheme d) c).opensRange)
  have hxV : x ∈ V := ⟨⟨mem_range_sigmaIota_ptIdx d (r₁.left x),
    mem_range_sigmaIota_ptIdx d (r₂.left x)⟩, mem_range_sigmaIota_ptIdx d (r₃.left x)⟩
  have hs1 : Set.range (V.ι ≫ r₁.left) ⊆ Set.range (Sigma.ι (compScheme d) a) := by
    rintro _ ⟨w, rfl⟩; exact w.property.1.1
  have hs2 : Set.range (V.ι ≫ r₂.left) ⊆ Set.range (Sigma.ι (compScheme d) b) := by
    rintro _ ⟨w, rfl⟩; exact w.property.1.2
  have hs3 : Set.range (V.ι ≫ r₃.left) ⊆ Set.range (Sigma.ι (compScheme d) c) := by
    rintro _ ⟨w, rfl⟩; exact w.property.2
  let u₁ := IsOpenImmersion.lift (Sigma.ι (compScheme d) a) (V.ι ≫ r₁.left) hs1
  let u₂ := IsOpenImmersion.lift (Sigma.ι (compScheme d) b) (V.ι ≫ r₂.left) hs2
  let u₃ := IsOpenImmersion.lift (Sigma.ι (compScheme d) c) (V.ι ≫ r₃.left) hs3
  have hu₁ : V.ι ≫ r₁.left = u₁ ≫ Sigma.ι (compScheme d) a :=
    (IsOpenImmersion.lift_fac _ _ hs1).symm
  have hu₂ : V.ι ≫ r₂.left = u₂ ≫ Sigma.ι (compScheme d) b :=
    (IsOpenImmersion.lift_fac _ _ hs2).symm
  have hu₃ : V.ι ≫ r₃.left = u₃ ≫ Sigma.ι (compScheme d) c :=
    (IsOpenImmersion.lift_fac _ _ hs3).symm
  obtain ⟨u12, hu12⟩ := GComp_local d hdadd r₁ r₂ V a b u₁ u₂ hu₁ hu₂
  obtain ⟨u123, hu123⟩ :=
    GComp_local d hdadd (GComp d hdadd T r₁ r₂) r₃ V (a + b) c u12 u₃ hu12 hu₃
  obtain ⟨u23, hu23⟩ := GComp_local d hdadd r₂ r₃ V b c u₂ u₃ hu₂ hu₃
  obtain ⟨u1_23, hu1_23⟩ :=
    GComp_local d hdadd r₁ (GComp d hdadd T r₂ r₃) V a (b + c) u₁ u23 hu₁ hu23
  refine ⟨V, hxV, factor_eq_of_eq_idx (add_assoc a b c) ?_ hu123 hu1_23⟩
  rw [Category.assoc, Category.assoc]
  exact congrArg (V.ι ≫ ·)
    ((Over.w (GComp d hdadd T (GComp d hdadd T r₁ r₂) r₃)).trans
      (Over.w (GComp d hdadd T r₁ (GComp d hdadd T r₂ r₃))).symm)

private lemma GComp_map (d : A → ℤ) (hdadd : ∀ a b, d (a + b) ∣ d a * d b)
    {T' T : Over specZ} (f : T' ⟶ T) (r₁ r₂ : T ⟶ GOver d) :
    f ≫ GComp d hdadd T r₁ r₂ = GComp d hdadd T' (f ≫ r₁) (f ≫ r₂) := by
  apply Over.OverMorphism.ext
  change f.left ≫ pullback.lift r₁.left r₂.left _ ≫ GMul d hdadd =
    pullback.lift (f.left ≫ r₁.left) (f.left ≫ r₂.left) _ ≫ GMul d hdadd
  rw [← Category.assoc]
  congr 1
  apply pullback.hom_ext <;> simp only [Category.assoc, pullback.lift_fst, pullback.lift_snd]

private abbrev mkGroupoid (d : A → ℤ)
    (hd0 : d 0 = 1) (hdneg : ∀ a, d (-a) = d a) (hdadd : ∀ a b, d (a + b) ∣ d a * d b) :
    SmoothGroupoidOver specZ where
  obj := baseObj
  hom := GOver d
  src := Over.homMk (GHom d) (Category.comp_id _)
  tgt := Over.homMk (GHom d) (Category.comp_id _)
  smooth_src := GHom_smooth d
  smooth_tgt := GHom_smooth d
  idHom := GId d hd0
  invHom := GInv d hdneg
  comp T r₁ r₂ _ := GComp d hdadd T r₁ r₂
  src_id := Over.OverMorphism.ext (Over.w (GId d hd0))
  tgt_id := Over.OverMorphism.ext (Over.w (GId d hd0))
  src_inv := Over.OverMorphism.ext (Over.w (GInv d hdneg))
  tgt_inv := Over.OverMorphism.ext (Over.w (GInv d hdneg))
  src_comp T r₁ r₂ _ := Over.OverMorphism.ext
    ((Over.w (GComp d hdadd T r₁ r₂)).trans (Over.w r₂).symm)
  tgt_comp T r₁ r₂ _ := Over.OverMorphism.ext
    ((Over.w (GComp d hdadd T r₁ r₂)).trans (Over.w r₁).symm)
  comp_id_left T r _ := GComp_id_left d hd0 hdadd T r
  comp_id_right T r _ := (GComp_comm d hdadd T r _).trans (GComp_id_left d hd0 hdadd T r)
  comp_inv_left T r _ := GComp_inv_left d hd0 hdneg hdadd T r
  comp_inv_right T r _ := (GComp_comm d hdadd T r _).trans (GComp_inv_left d hd0 hdneg hdadd T r)
  comp_assoc T r₁ r₂ r₃ _ _ _ _ := GComp_assoc d hdadd T r₁ r₂ r₃
  map_comp _ _ f r₁ r₂ _ _ := GComp_map d hdadd f r₁ r₂

private lemma mkGroupoid_isFiniteType (d : A → ℤ)
    (hd0 : d 0 = 1) (hdneg : ∀ a, d (-a) = d a) (hdadd : ∀ a b, d (a + b) ∣ d a * d b) :
    (mkGroupoid d hd0 hdneg hdadd).IsFiniteType :=
  ⟨inferInstanceAs (QuasiCompact (𝟙 specZ)),
   inferInstanceAs (LocallyOfFiniteType (𝟙 specZ))⟩

/-! ### Part 3: Fiber of `mkGroupoid d` over a field `Spec k` -/

private lemma spec_field_eq_bot {k : Type} [Field k] (y : Spec (CommRingCat.of k)) :
    y = ⟨⊥, Ideal.isPrime_bot⟩ := by
  apply PrimeSpectrum.ext
  rw [eq_bot_iff]
  intro c hc
  by_contra hc0
  exact y.isPrime.ne_top (Ideal.eq_top_of_isUnit_mem _ hc (IsUnit.mk0 c hc0))

private def fiberEquiv (d : A → ℤ)
    (hd0 : d 0 = 1) (hdneg : ∀ a, d (-a) = d a) (hdadd : ∀ a b, d (a + b) ∣ d a * d b)
    {k : Type} [Field k] (u : Spec (CommRingCat.of k) ⟶ specZ) :
    let ηk : Spec (CommRingCat.of k) := ⟨⊥, Ideal.isPrime_bot⟩
    let x₀ : specZ := u ηk
    (Over.mk u ⟶ (mkGroupoid d hd0 hdneg hdadd).hom) ≃ { a : A // d a ∉ x₀.asIdeal } :=
  let ηk : Spec (CommRingCat.of k) := ⟨⊥, Ideal.isPrime_bot⟩
  let x₀ : specZ := u ηk
  { toFun := fun g =>
      let a := ptIdx d (g.left ηk)
      ⟨a, by
        obtain ⟨v, hv⟩ := mem_range_sigmaIota_ptIdx d (g.left ηk)
        have hx : x₀ = compIncl d a v := by
          change (Over.mk u).hom ηk = compIncl d a v
          rw [← Over.w g, Scheme.Hom.comp_apply]
          change GHom d (g.left ηk) = _
          rw [← hv, ← Scheme.Hom.comp_apply]
          dsimp only [GHom]
          rw [Sigma.ι_desc]
        exact (mem_range_compIncl_iff d a x₀).mp ⟨v, hx.symm⟩⟩
    invFun := fun ⟨a, ha⟩ =>
      have hsub : Set.range u ⊆ Set.range (compIncl d a) := by
        rintro _ ⟨y, rfl⟩
        rw [spec_field_eq_bot y]
        exact (mem_range_compIncl_iff d a x₀).mpr ha
      Over.homMk (IsOpenImmersion.lift (compIncl d a) u hsub ≫ Sigma.ι (compScheme d) a) (by
        change (_ ≫ Sigma.ι (compScheme d) a) ≫ GHom d = u
        dsimp only [GHom]
        rw [Category.assoc, Sigma.ι_desc, IsOpenImmersion.lift_fac])
    left_inv := fun g => by
      apply Over.OverMorphism.ext
      let a := ptIdx d (g.left ηk)
      have hg_sub : Set.range g.left ⊆ Set.range (Sigma.ι (compScheme d) a) := by
        rintro _ ⟨y, rfl⟩
        rw [spec_field_eq_bot y]
        exact mem_range_sigmaIota_ptIdx d (g.left ηk)
      let ug := IsOpenImmersion.lift (Sigma.ι (compScheme d) a) g.left hg_sub
      have hug : g.left = ug ≫ Sigma.ι (compScheme d) a :=
        (IsOpenImmersion.lift_fac _ _ hg_sub).symm
      refine factor_eq_of_same_comp ?_ rfl hug
      have hcomp_a : Sigma.ι (compScheme d) a ≫ GHom d = compIncl d a :=
        Sigma.ι_desc (compIncl d) a
      change (IsOpenImmersion.lift (compIncl d a) u _ ≫ Sigma.ι (compScheme d) a) ≫ GHom d =
        g.left ≫ GHom d
      exact (Category.assoc _ _ _).trans
        ((congrArg (_ ≫ ·) hcomp_a).trans
          ((IsOpenImmersion.lift_fac _ _ _).trans (Over.w g).symm))
    right_inv := fun ⟨a, ha⟩ => by
      apply Subtype.ext
      have hsub : Set.range u ⊆ Set.range (compIncl d a) := by
        rintro _ ⟨y, rfl⟩
        rw [spec_field_eq_bot y]
        exact (mem_range_compIncl_iff d a x₀).mpr ha
      change ptIdx d
        ((IsOpenImmersion.lift (compIncl d a) u hsub ≫ Sigma.ι (compScheme d) a) ηk) = a
      have hmem1 := mem_range_sigmaIota_ptIdx d
        ((IsOpenImmersion.lift (compIncl d a) u hsub ≫ Sigma.ι (compScheme d) a) ηk)
      have hmem2 : (IsOpenImmersion.lift (compIncl d a) u hsub ≫ Sigma.ι (compScheme d) a) ηk ∈
          Set.range (Sigma.ι (compScheme d) a) :=
        ⟨IsOpenImmersion.lift (compIncl d a) u hsub ηk, rfl⟩
      exact range_sigmaIota_eq_iff hmem1 hmem2 }

private lemma fiberEquiv_comp (d : A → ℤ)
    (hd0 : d 0 = 1) (hdneg : ∀ a, d (-a) = d a) (hdadd : ∀ a b, d (a + b) ∣ d a * d b)
    {k : Type} [Field k] (u : Spec (CommRingCat.of k) ⟶ specZ)
    (r₁ r₂ : Over.mk u ⟶ (mkGroupoid d hd0 hdneg hdadd).hom) :
    (fiberEquiv d hd0 hdneg hdadd u (GComp d hdadd (Over.mk u) r₁ r₂)).val =
      (fiberEquiv d hd0 hdneg hdadd u r₁).val + (fiberEquiv d hd0 hdneg hdadd u r₂).val := by
  let ηk : Spec (CommRingCat.of k) := ⟨⊥, Ideal.isPrime_bot⟩
  let a := ptIdx d (r₁.left ηk)
  let b := ptIdx d (r₂.left ηk)
  have huniq : ∀ y : Spec (CommRingCat.of k), y = ηk := by
    intro y
    apply PrimeSpectrum.ext
    rw [eq_bot_iff]
    intro c hc
    by_contra hc0
    exact y.isPrime.ne_top (Ideal.eq_top_of_isUnit_mem _ hc (IsUnit.mk0 c hc0))
  have hs1 : Set.range ((⊤ : (Spec (CommRingCat.of k)).Opens).ι ≫ r₁.left) ⊆
      Set.range (Sigma.ι (compScheme d) a) := by
    rintro _ ⟨w, rfl⟩
    change r₁.left w.val ∈ _
    rw [huniq w.val]
    exact mem_range_sigmaIota_ptIdx d (r₁.left ηk)
  have hs2 : Set.range ((⊤ : (Spec (CommRingCat.of k)).Opens).ι ≫ r₂.left) ⊆
      Set.range (Sigma.ι (compScheme d) b) := by
    rintro _ ⟨w, rfl⟩
    change r₂.left w.val ∈ _
    rw [huniq w.val]
    exact mem_range_sigmaIota_ptIdx d (r₂.left ηk)
  let u₁ := IsOpenImmersion.lift (Sigma.ι (compScheme d) a) (_ ≫ r₁.left) hs1
  let u₂ := IsOpenImmersion.lift (Sigma.ι (compScheme d) b) (_ ≫ r₂.left) hs2
  obtain ⟨u12, hu12⟩ := GComp_local d hdadd r₁ r₂ ⊤ a b u₁ u₂
    (IsOpenImmersion.lift_fac _ _ hs1).symm (IsOpenImmersion.lift_fac _ _ hs2).symm
  let w0 : (⊤ : (Spec (CommRingCat.of k)).Opens).toScheme := ⟨ηk, trivial⟩
  have hpt : (GComp d hdadd (Over.mk u) r₁ r₂).left ηk =
      Sigma.ι (compScheme d) (a + b) (u12 w0) :=
    congr_arg (fun φ : (⊤ : (Spec (CommRingCat.of k)).Opens).toScheme ⟶ GScheme d => φ w0) hu12
  exact range_sigmaIota_eq_iff
    (mem_range_sigmaIota_ptIdx d ((GComp d hdadd (Over.mk u) r₁ r₂).left ηk))
    ⟨u12 w0, hpt.symm⟩

/-! ### Part 4: The two counterexample stacks `G₁` and `G₂` and their isomorphism over `Spec ℚ` -/

private abbrev d₁ : A → ℤ := fun _ => 1
private abbrev d₂ : A → ℤ := denom

private lemma d₁_add_dvd (a b : A) : d₁ (a + b) ∣ d₁ a * d₁ b := by
  simp [d₁]

private abbrev G₁ : SmoothGroupoidOver specZ :=
  mkGroupoid d₁ rfl (fun _ => rfl) d₁_add_dvd

private abbrev G₂ : SmoothGroupoidOver specZ :=
  mkGroupoid d₂ denom_zero denom_neg denom_add_dvd

private lemma range_compIncl2_subset_compIncl1 (a : A) :
    Set.range (compIncl d₂ a) ⊆ Set.range (compIncl d₁ a) := by
  intro z _
  rw [mem_range_compIncl_iff]
  intro h1
  exact z.2.ne_top (Ideal.eq_top_of_isUnit_mem _ h1 isUnit_one)

private def jPiece (a : A) : compScheme d₂ a ⟶ compScheme d₁ a :=
  IsOpenImmersion.lift (compIncl d₁ a) (compIncl d₂ a) (range_compIncl2_subset_compIncl1 a)

private instance jPiece_isOpenImmersion (a : A) : IsOpenImmersion (jPiece a) := by
  have h : IsOpenImmersion (jPiece a ≫ compIncl d₁ a) := by
    rw [jPiece, IsOpenImmersion.lift_fac]
    infer_instance
  exact IsOpenImmersion.of_comp (jPiece a) (compIncl d₁ a)

private def jMap : GOver d₂ ⟶ GOver d₁ :=
  Over.homMk
    (Sigma.desc (fun a => jPiece a ≫ Sigma.ι (compScheme d₁) a))
    (by
      change Sigma.desc _ ≫ GHom d₁ = GHom d₂
      apply Sigma.hom_ext
      intro a
      dsimp only [GHom, jPiece]
      rw [Sigma.ι_desc_assoc, Category.assoc, Sigma.ι_desc, IsOpenImmersion.lift_fac,
          Sigma.ι_desc])

private lemma jMap_left :
    jMap.left = Sigma.desc (fun a => jPiece a ≫ Sigma.ι (compScheme d₁) a) := rfl

private instance jMap_isOpenImmersion : IsOpenImmersion jMap.left := by
  rw [jMap_left]
  refine isOpenImmersion_sigmaDesc (compScheme d₂)
    (fun a => jPiece a ≫ Sigma.ι (compScheme d₁) a) ?_
  intro a b hab
  dsimp only [Function.onFun]
  rw [Set.disjoint_iff]
  rintro x ⟨⟨u, hu⟩, ⟨v, hv⟩⟩
  exact Set.disjoint_left.mp (disjoint_range_sigmaIota (d := d₁) hab)
    ⟨jPiece a u, hu⟩ ⟨jPiece b v, hv⟩

private lemma jMap_idHom : GId d₂ denom_zero ≫ jMap = GId d₁ rfl := by
  apply Over.OverMorphism.ext
  change (GId d₂ denom_zero).left ≫ jMap.left = (GId d₁ rfl).left
  rw [GId_left, GId_left, jMap_left, Category.assoc, Sigma.ι_desc, ← Category.assoc]
  refine factor_eq_of_same_comp ?_ rfl rfl
  dsimp only [GHom, jPiece]
  rw [Category.assoc, Category.assoc, Sigma.ι_desc, Category.assoc, Sigma.ι_desc,
      IsOpenImmersion.lift_fac, IsOpenImmersion.lift_fac, IsOpenImmersion.lift_fac]

private lemma jMap_comp (T : Over specZ) (r₁ r₂ : T ⟶ GOver d₂) :
    GComp d₂ denom_add_dvd T r₁ r₂ ≫ jMap =
      GComp d₁ d₁_add_dvd T (r₁ ≫ jMap) (r₂ ≫ jMap) := by
  apply Over.OverMorphism.ext
  apply Scheme.hom_ext_of_forall
  intro x
  let a := ptIdx d₂ (r₁.left x)
  let b := ptIdx d₂ (r₂.left x)
  let V : T.left.Opens :=
    (r₁.left ⁻¹ᵁ (Sigma.ι (compScheme d₂) a).opensRange) ⊓
      (r₂.left ⁻¹ᵁ (Sigma.ι (compScheme d₂) b).opensRange)
  have hxV : x ∈ V := ⟨mem_range_sigmaIota_ptIdx d₂ (r₁.left x),
    mem_range_sigmaIota_ptIdx d₂ (r₂.left x)⟩
  have hs1 : Set.range (V.ι ≫ r₁.left) ⊆ Set.range (Sigma.ι (compScheme d₂) a) := by
    rintro _ ⟨w, rfl⟩; exact w.property.1
  have hs2 : Set.range (V.ι ≫ r₂.left) ⊆ Set.range (Sigma.ι (compScheme d₂) b) := by
    rintro _ ⟨w, rfl⟩; exact w.property.2
  let u₁ := IsOpenImmersion.lift (Sigma.ι (compScheme d₂) a) (V.ι ≫ r₁.left) hs1
  let u₂ := IsOpenImmersion.lift (Sigma.ι (compScheme d₂) b) (V.ι ≫ r₂.left) hs2
  have hu₁ : V.ι ≫ r₁.left = u₁ ≫ Sigma.ι (compScheme d₂) a :=
    (IsOpenImmersion.lift_fac _ _ hs1).symm
  have hu₂ : V.ι ≫ r₂.left = u₂ ≫ Sigma.ι (compScheme d₂) b :=
    (IsOpenImmersion.lift_fac _ _ hs2).symm
  obtain ⟨u12, hu12⟩ := GComp_local d₂ denom_add_dvd r₁ r₂ V a b u₁ u₂ hu₁ hu₂
  have hj1 : V.ι ≫ (r₁ ≫ jMap).left = (u₁ ≫ jPiece a) ≫ Sigma.ι (compScheme d₁) a := by
    change V.ι ≫ r₁.left ≫ jMap.left = _
    rw [← Category.assoc, hu₁, Category.assoc, jMap_left, Sigma.ι_desc, Category.assoc]
  have hj2 : V.ι ≫ (r₂ ≫ jMap).left = (u₂ ≫ jPiece b) ≫ Sigma.ι (compScheme d₁) b := by
    change V.ι ≫ r₂.left ≫ jMap.left = _
    rw [← Category.assoc, hu₂, Category.assoc, jMap_left, Sigma.ι_desc, Category.assoc]
  obtain ⟨v12, hv12⟩ := GComp_local d₁ d₁_add_dvd
    (r₁ ≫ jMap) (r₂ ≫ jMap) V a b (u₁ ≫ jPiece a) (u₂ ≫ jPiece b) hj1 hj2
  have hLHS : V.ι ≫ (GComp d₂ denom_add_dvd T r₁ r₂ ≫ jMap).left =
      (u12 ≫ jPiece (a + b)) ≫ Sigma.ι (compScheme d₁) (a + b) := by
    change V.ι ≫ (GComp d₂ denom_add_dvd T r₁ r₂).left ≫ jMap.left = _
    rw [← Category.assoc, hu12, Category.assoc, jMap_left, Sigma.ι_desc, Category.assoc]
  refine ⟨V, hxV, factor_eq_of_same_comp ?_ hLHS hv12⟩
  rw [Category.assoc, Category.assoc]
  exact congrArg (V.ι ≫ ·)
    ((Over.w (GComp d₂ denom_add_dvd T r₁ r₂ ≫ jMap)).trans
      (Over.w (GComp d₁ d₁_add_dvd T (r₁ ≫ jMap) (r₂ ≫ jMap))).symm)

private lemma range_subset_jMap_of_overQ {V : Over specZ}
    (tQ : V.left ⟶ specQOverZ.left) (htQ : tQ ≫ specQOverZ.hom = V.hom)
    (g : V ⟶ GOver d₁) : Set.range g.left ⊆ Set.range jMap.left := by
  rintro _ ⟨x, rfl⟩
  let a := ptIdx d₁ (g.left x)
  obtain ⟨u, hu⟩ := mem_range_sigmaIota_ptIdx d₁ (g.left x)
  have hz : compIncl d₁ a u = ⟨⊥, Ideal.isPrime_bot⟩ := by
    have h1 : compIncl d₁ a u = V.hom x := by
      rw [← Over.w g, Scheme.Hom.comp_apply]
      change _ = GHom d₁ (g.left x)
      rw [← hu, ← Scheme.Hom.comp_apply]
      dsimp only [GHom]
      rw [Sigma.ι_desc]
    rw [h1, ← htQ, Scheme.Hom.comp_apply]
    apply PrimeSpectrum.ext
    change Ideal.comap (Int.castRingHom ℚ) (tQ x).asIdeal = ⊥
    have hq_bot : (tQ x).asIdeal = ⊥ := by
      rw [eq_bot_iff]
      intro c hc
      by_contra hc0
      exact (tQ x).isPrime.ne_top (Ideal.eq_top_of_isUnit_mem _ hc (IsUnit.mk0 c hc0))
    rw [hq_bot]
    ext z
    simp [Ideal.mem_comap]
  have hmem2 : compIncl d₁ a u ∈ Set.range (compIncl d₂ a) := by
    rw [mem_range_compIncl_iff, hz]
    change denom a ∉ (⊥ : Ideal ℤ)
    rw [Ideal.mem_bot]
    exact denom_ne_zero a
  obtain ⟨v, hv⟩ := hmem2
  refine ⟨Sigma.ι (compScheme d₂) a v, ?_⟩
  change (Sigma.ι (compScheme d₂) a ≫ jMap.left) v = g.left x
  rw [jMap_left, Sigma.ι_desc, Scheme.Hom.comp_apply, ← hu]
  congr 1
  apply (compIncl d₁ a).isOpenEmbedding.injective
  rw [← Scheme.Hom.comp_apply, jPiece, IsOpenImmersion.lift_fac]
  exact hv

private def jEquivOverQ {V : Over specZ}
    (tQ : V.left ⟶ specQOverZ.left) (htQ : tQ ≫ specQOverZ.hom = V.hom) :
    (V ⟶ GOver d₂) ≃ (V ⟶ GOver d₁) where
  toFun r := r ≫ jMap
  invFun g :=
    Over.homMk
      (IsOpenImmersion.lift jMap.left g.left (range_subset_jMap_of_overQ tQ htQ g))
      (by
        change IsOpenImmersion.lift jMap.left g.left _ ≫ GHom d₂ = V.hom
        have hfac := IsOpenImmersion.lift_fac jMap.left g.left (range_subset_jMap_of_overQ tQ htQ g)
        have hwj : jMap.left ≫ GHom d₁ = GHom d₂ := Over.w jMap
        rw [← hwj, ← Category.assoc, hfac]
        exact Over.w g)
  left_inv r := by
    apply Over.OverMorphism.ext
    change IsOpenImmersion.lift jMap.left (r.left ≫ jMap.left) _ = r.left
    rw [← cancel_mono jMap.left, IsOpenImmersion.lift_fac]
  right_inv g := by
    apply Over.OverMorphism.ext
    change IsOpenImmersion.lift jMap.left g.left _ ≫ jMap.left = g.left
    exact IsOpenImmersion.lift_fac jMap.left g.left (range_subset_jMap_of_overQ tQ htQ g)

private lemma overBaseObj_eq {T : Over specZ} (a b : T ⟶ baseObj) : a = b := by
  apply Over.OverMorphism.ext
  exact ((Category.comp_id _).symm.trans (Over.w a)).trans
    ((Category.comp_id _).symm.trans (Over.w b)).symm

private lemma torsorHom_ext {S : Scheme.{0}} {G : SmoothGroupoidOver S} {T : Over S}
    {P Q : Torsor G T} {α β : TorsorHom P Q} (h : α.nat = β.nat) :
    (α : P ⟶ Q) = (β : P ⟶ Q) := by
  cases α
  cases β
  cases h
  rfl

private lemma torsorAct_congr {S : Scheme.{0}} {G : SmoothGroupoidOver S} {T : Over S}
    (P : Torsor G T) (V : Over T.left) {x y : toOverBase T V ⟶ G.hom}
    (p : P.presheaf.obj (op V))
    (hx : x ≫ G.src = P.anchor V p) (hy : y ≫ G.src = P.anchor V p)
    (h : x = y) : P.act V x p hx = P.act V y p hy := by
  subst h
  rfl

private lemma stacksIso_of_jEquiv
    (X Y : SmoothGroupoidOver specZ)
    (hX : ∀ {V : Over specZ} (a b : V ⟶ X.obj), a = b)
    (hY : ∀ {V : Over specZ} (a b : V ⟶ Y.obj), a = b)
    (eObj : X.obj ≅ Y.obj)
    (j : Y.hom ⟶ X.hom)
    (hj_id : Y.idHom ≫ j = eObj.inv ≫ X.idHom)
    (hj_comp : ∀ (V : Over specZ) (r₁ r₂ : V ⟶ Y.hom),
      Y.comp V r₁ r₂ (hY _ _) ≫ j = X.comp V (r₁ ≫ j) (r₂ ≫ j) (hX _ _))
    (jEq : ∀ {V : Over specZ} (tQ : V.left ⟶ specQOverZ.left),
      tQ ≫ specQOverZ.hom = V.hom → (V ⟶ Y.hom) ≃ (V ⟶ X.hom))
    (hjEq_apply : ∀ {V : Over specZ} (tQ : V.left ⟶ specQOverZ.left)
      (htQ : tQ ≫ specQOverZ.hom = V.hom) (r : V ⟶ Y.hom),
      jEq tQ htQ r = r ≫ j) :
    StacksIsomorphicOver specQOverZ X Y := by
  have hjEq_symm_nat : ∀ {V' V : Over specZ}
      (tQ' : V'.left ⟶ specQOverZ.left) (htQ' : tQ' ≫ specQOverZ.hom = V'.hom)
      (tQ : V.left ⟶ specQOverZ.left) (htQ : tQ ≫ specQOverZ.hom = V.hom)
      (f : V' ⟶ V) (g : V ⟶ X.hom),
      f ≫ (jEq tQ htQ).symm g = (jEq tQ' htQ').symm (f ≫ g) := by
    intro V' V tQ' htQ' tQ htQ f g
    apply (jEq tQ' htQ').injective
    rw [Equiv.apply_symm_apply, hjEq_apply, Category.assoc, ← hjEq_apply tQ htQ,
        Equiv.apply_symm_apply]
  have hjEq_symm_comp : ∀ {V : Over specZ}
      (tQ : V.left ⟶ specQOverZ.left) (htQ : tQ ≫ specQOverZ.hom = V.hom)
      (g₁ g₂ : V ⟶ X.hom),
      (jEq tQ htQ).symm (X.comp V g₁ g₂ (hX _ _)) =
        Y.comp V ((jEq tQ htQ).symm g₁) ((jEq tQ htQ).symm g₂) (hY _ _) := by
    intro V tQ htQ g₁ g₂
    apply (jEq tQ htQ).injective
    rw [Equiv.apply_symm_apply, hjEq_apply, hj_comp, ← hjEq_apply tQ htQ, ← hjEq_apply tQ htQ,
        Equiv.apply_symm_apply, Equiv.apply_symm_apply]
  have hjEq_symm_id : ∀ {V : Over specZ}
      (tQ : V.left ⟶ specQOverZ.left) (htQ : tQ ≫ specQOverZ.hom = V.hom)
      (a : V ⟶ Y.obj),
      (jEq tQ htQ).symm (a ≫ eObj.inv ≫ X.idHom) = a ≫ Y.idHom := by
    intro V tQ htQ a
    apply (jEq tQ htQ).injective
    rw [Equiv.apply_symm_apply, hjEq_apply, Category.assoc, hj_id]
  let fObj : ∀ (T : Over specQOverZ.left),
      Torsor X (toOverBase specQOverZ T) → Torsor Y (toOverBase specQOverZ T) :=
    fun T P =>
      { presheaf := P.presheaf
        isSheaf := P.isSheaf
        anchor := fun V p => P.anchor V p ≫ eObj.hom
        anchor_map := fun _ _ _ _ => hY _ _
        act := fun V r p _ => P.act V (r ≫ j) p (hX _ _)
        anchor_act := fun _ _ _ _ => hY _ _
        id_act := fun V p _ => by
          have h : ((P.anchor V p ≫ eObj.hom) ≫ Y.idHom) ≫ j = P.anchor V p ≫ X.idHom := by
            rw [Category.assoc, hj_id, Category.assoc, ← Category.assoc eObj.hom,
                eObj.hom_inv_id, Category.id_comp]
          have hact : ∀ {x y : toOverBase (toOverBase specQOverZ T) V ⟶ X.hom}
              (hx : x ≫ X.src = P.anchor V p) (hy : y ≫ X.src = P.anchor V p),
              x = y → P.act V x p hx = P.act V y p hy
            | _, _, _, _, rfl => rfl
          exact (hact _ (hX _ _) h).trans (P.id_act V p _)
        comp_act := fun V r₁ r₂ p _ _ _ _ => by
          have hact : ∀ {x y : toOverBase (toOverBase specQOverZ T) V ⟶ X.hom}
              (hx : x ≫ X.src = P.anchor V p) (hy : y ≫ X.src = P.anchor V p),
              x = y → P.act V x p hx = P.act V y p hy
            | _, _, _, _, rfl => rfl
          exact (hact _ (hX _ _) (hj_comp _ r₁ r₂)).trans
            (P.comp_act V (r₁ ≫ j) (r₂ ≫ j) p (hX _ _) (hX _ _) (hX _ _) (hX _ _))
        map_act := fun V' V f r p _ _ => by
          have h : toOverBaseMap (toOverBase specQOverZ T) f ≫ (r ≫ j) =
              (toOverBaseMap (toOverBase specQOverZ T) f ≫ r) ≫ j :=
            (Category.assoc _ _ _).symm
          have hact : ∀ {x y : toOverBase (toOverBase specQOverZ T) V' ⟶ X.hom}
              (hx : x ≫ X.src = P.anchor V' (P.presheaf.map f.op p))
              (hy : y ≫ X.src = P.anchor V' (P.presheaf.map f.op p)),
              x = y → P.act V' x _ hx = P.act V' y _ hy
            | _, _, _, _, rfl => rfl
          exact (P.map_act f (r ≫ j) p (hX _ _) (hX _ _)).trans (hact _ _ h)
        locally_nonempty := P.locally_nonempty
        simply_transitive := fun V p₁ p₂ => by
          let tQ : (toOverBase (toOverBase specQOverZ T) V).left ⟶ specQOverZ.left :=
            V.hom ≫ T.hom
          have htQ : tQ ≫ specQOverZ.hom = (toOverBase (toOverBase specQOverZ T) V).hom :=
            Category.assoc V.hom T.hom specQOverZ.hom
          let e := jEq tQ htQ
          obtain ⟨g₀, ⟨_, hg₀⟩, huniq⟩ := P.simply_transitive V p₁ p₂
          refine ⟨e.symm g₀, ⟨hY _ _, ?_⟩, ?_⟩
          · have h : e.symm g₀ ≫ j = g₀ := by
              rw [← hjEq_apply tQ htQ, e.apply_symm_apply]
            have hact : ∀ {x y : toOverBase (toOverBase specQOverZ T) V ⟶ X.hom}
                (hx : x ≫ X.src = P.anchor V p₁) (hy : y ≫ X.src = P.anchor V p₁),
                x = y → P.act V x p₁ hx = P.act V y p₁ hy
              | _, _, _, _, rfl => rfl
            exact (hact _ (hX _ _) h).trans hg₀
          · rintro r ⟨_, hr⟩
            apply e.injective
            rw [e.apply_symm_apply]
            have hact : ∀ {x y : toOverBase (toOverBase specQOverZ T) V ⟶ X.hom}
                (hx : x ≫ X.src = P.anchor V p₁) (hy : y ≫ X.src = P.anchor V p₁),
                x = y → P.act V x p₁ hx = P.act V y p₁ hy
              | _, _, _, _, rfl => rfl
            exact huniq (e r) ⟨hX _ _, (hact _ (hX _ _) (hjEq_apply tQ htQ r)).trans hr⟩ }
  let gObj : ∀ (T : Over specQOverZ.left),
      Torsor Y (toOverBase specQOverZ T) → Torsor X (toOverBase specQOverZ T) :=
    fun T Q =>
      { presheaf := Q.presheaf
        isSheaf := Q.isSheaf
        anchor := fun V p => Q.anchor V p ≫ eObj.inv
        anchor_map := fun _ _ _ _ => hX _ _
        act := fun V g p _ =>
          let e := jEq (V := toOverBase (toOverBase specQOverZ T) V)
            (V.hom ≫ T.hom) (Category.assoc V.hom T.hom specQOverZ.hom)
          Q.act V (e.symm g) p (hY _ _)
        anchor_act := fun _ _ _ _ => hX _ _
        id_act := fun V p _ => by
          let tQ : (toOverBase (toOverBase specQOverZ T) V).left ⟶ specQOverZ.left :=
            V.hom ≫ T.hom
          have htQ : tQ ≫ specQOverZ.hom = (toOverBase (toOverBase specQOverZ T) V).hom :=
            Category.assoc V.hom T.hom specQOverZ.hom
          have h : (jEq tQ htQ).symm ((Q.anchor V p ≫ eObj.inv) ≫ X.idHom) =
              Q.anchor V p ≫ Y.idHom := by
            rw [Category.assoc]
            exact hjEq_symm_id tQ htQ (Q.anchor V p)
          have hact : ∀ {x y : toOverBase (toOverBase specQOverZ T) V ⟶ Y.hom}
              (hx : x ≫ Y.src = Q.anchor V p) (hy : y ≫ Y.src = Q.anchor V p),
              x = y → Q.act V x p hx = Q.act V y p hy
            | _, _, _, _, rfl => rfl
          exact (hact _ (hY _ _) h).trans (Q.id_act V p _)
        comp_act := fun V g₁ g₂ p _ _ _ _ => by
          let tQ : (toOverBase (toOverBase specQOverZ T) V).left ⟶ specQOverZ.left :=
            V.hom ≫ T.hom
          have htQ : tQ ≫ specQOverZ.hom = (toOverBase (toOverBase specQOverZ T) V).hom :=
            Category.assoc V.hom T.hom specQOverZ.hom
          have hact : ∀ {x y : toOverBase (toOverBase specQOverZ T) V ⟶ Y.hom}
              (hx : x ≫ Y.src = Q.anchor V p) (hy : y ≫ Y.src = Q.anchor V p),
              x = y → Q.act V x p hx = Q.act V y p hy
            | _, _, _, _, rfl => rfl
          exact (hact _ (hY _ _) (hjEq_symm_comp tQ htQ g₁ g₂)).trans
            (Q.comp_act V ((jEq tQ htQ).symm g₁) ((jEq tQ htQ).symm g₂) p
              (hY _ _) (hY _ _) (hY _ _) (hY _ _))
        map_act := fun V' V f g p _ _ => by
          let tQ : (toOverBase (toOverBase specQOverZ T) V).left ⟶ specQOverZ.left :=
            V.hom ≫ T.hom
          have htQ : tQ ≫ specQOverZ.hom = (toOverBase (toOverBase specQOverZ T) V).hom :=
            Category.assoc V.hom T.hom specQOverZ.hom
          let tQ' : (toOverBase (toOverBase specQOverZ T) V').left ⟶ specQOverZ.left :=
            V'.hom ≫ T.hom
          have htQ' : tQ' ≫ specQOverZ.hom = (toOverBase (toOverBase specQOverZ T) V').hom :=
            Category.assoc V'.hom T.hom specQOverZ.hom
          have hact : ∀ {x y : toOverBase (toOverBase specQOverZ T) V' ⟶ Y.hom}
              (hx : x ≫ Y.src = Q.anchor V' (Q.presheaf.map f.op p))
              (hy : y ≫ Y.src = Q.anchor V' (Q.presheaf.map f.op p)),
              x = y → Q.act V' x _ hx = Q.act V' y _ hy
            | _, _, _, _, rfl => rfl
          exact (Q.map_act f ((jEq tQ htQ).symm g) p (hY _ _) (hY _ _)).trans
            (hact _ _ (hjEq_symm_nat tQ' htQ' tQ htQ (toOverBaseMap _ f) g))
        locally_nonempty := Q.locally_nonempty
        simply_transitive := fun V p₁ p₂ => by
          let tQ : (toOverBase (toOverBase specQOverZ T) V).left ⟶ specQOverZ.left :=
            V.hom ≫ T.hom
          have htQ : tQ ≫ specQOverZ.hom = (toOverBase (toOverBase specQOverZ T) V).hom :=
            Category.assoc V.hom T.hom specQOverZ.hom
          let e := jEq tQ htQ
          obtain ⟨r₀, ⟨_, hr₀⟩, huniq⟩ := Q.simply_transitive V p₁ p₂
          refine ⟨e r₀, ⟨hX _ _, ?_⟩, ?_⟩
          · have hact : ∀ {x y : toOverBase (toOverBase specQOverZ T) V ⟶ Y.hom}
                (hx : x ≫ Y.src = Q.anchor V p₁) (hy : y ≫ Y.src = Q.anchor V p₁),
                x = y → Q.act V x p₁ hx = Q.act V y p₁ hy
              | _, _, _, _, rfl => rfl
            exact (hact _ (hY _ _) (e.symm_apply_apply r₀)).trans hr₀
          · rintro g ⟨_, hg⟩
            apply e.symm.injective
            rw [e.symm_apply_apply]
            exact huniq (e.symm g) ⟨hY _ _, hg⟩ }
  let F : ∀ T : Over specQOverZ.left,
      Torsor X (toOverBase specQOverZ T) ⥤ Torsor Y (toOverBase specQOverZ T) :=
    fun T =>
      { obj := fObj T
        map := fun α =>
          { nat := α.nat
            anchor_eq := fun _ _ => hY _ _
            act_eq := fun V r p _ _ => α.act_eq V (r ≫ j) p (hX _ _) (hX _ _) }
        map_id := fun _ => torsorHom_ext rfl
        map_comp := fun _ _ => torsorHom_ext rfl }
  let G : ∀ T : Over specQOverZ.left,
      Torsor Y (toOverBase specQOverZ T) ⥤ Torsor X (toOverBase specQOverZ T) :=
    fun T =>
      { obj := gObj T
        map := fun α =>
          { nat := α.nat
            anchor_eq := fun _ _ => hX _ _
            act_eq := fun V g p _ _ =>
              let e := jEq (V := toOverBase (toOverBase specQOverZ T) V)
                (V.hom ≫ T.hom) (Category.assoc V.hom T.hom specQOverZ.hom)
              α.act_eq V (e.symm g) p (hY _ _) (hY _ _) }
        map_id := fun _ => torsorHom_ext rfl
        map_comp := fun _ _ => torsorHom_ext rfl }
  refine ⟨F, ?_, ?_⟩
  · intro T
    let uIso : 𝟭 (Torsor X (toOverBase specQOverZ T)) ≅ F T ⋙ G T :=
      NatIso.ofComponents (fun P =>
        { hom :=
            { nat := 𝟙 P.presheaf
              anchor_eq := fun _ _ => hX _ _
              act_eq := fun V g p _ _ => by
                let tQ : (toOverBase (toOverBase specQOverZ T) V).left ⟶ specQOverZ.left :=
                  V.hom ≫ T.hom
                have htQ : tQ ≫ specQOverZ.hom = (toOverBase (toOverBase specQOverZ T) V).hom :=
                  Category.assoc V.hom T.hom specQOverZ.hom
                let e := jEq tQ htQ
                have h : g = e.symm g ≫ j := by
                  rw [← hjEq_apply tQ htQ, e.apply_symm_apply]
                exact torsorAct_congr P V p _ _ h }
          inv :=
            { nat := 𝟙 P.presheaf
              anchor_eq := fun _ _ => hX _ _
              act_eq := fun V g p _ _ => by
                let tQ : (toOverBase (toOverBase specQOverZ T) V).left ⟶ specQOverZ.left :=
                  V.hom ≫ T.hom
                have htQ : tQ ≫ specQOverZ.hom = (toOverBase (toOverBase specQOverZ T) V).hom :=
                  Category.assoc V.hom T.hom specQOverZ.hom
                let e := jEq tQ htQ
                have h : e.symm g ≫ j = g := by
                  rw [← hjEq_apply tQ htQ, e.apply_symm_apply]
                exact torsorAct_congr P V p _ _ h }
          hom_inv_id := torsorHom_ext (Category.id_comp (𝟙 P.presheaf))
          inv_hom_id := torsorHom_ext (Category.id_comp (𝟙 P.presheaf)) })
        (fun α => torsorHom_ext ((Category.comp_id α.nat).trans (Category.id_comp α.nat).symm))
    let cIso : G T ⋙ F T ≅ 𝟭 (Torsor Y (toOverBase specQOverZ T)) :=
      NatIso.ofComponents (fun Q =>
        { hom :=
            { nat := 𝟙 Q.presheaf
              anchor_eq := fun _ _ => hY _ _
              act_eq := fun V r p _ _ => by
                let tQ : (toOverBase (toOverBase specQOverZ T) V).left ⟶ specQOverZ.left :=
                  V.hom ≫ T.hom
                have htQ : tQ ≫ specQOverZ.hom = (toOverBase (toOverBase specQOverZ T) V).hom :=
                  Category.assoc V.hom T.hom specQOverZ.hom
                let e := jEq tQ htQ
                have h : e.symm (r ≫ j) = r := by
                  rw [← hjEq_apply tQ htQ, e.symm_apply_apply]
                exact torsorAct_congr Q V p _ _ h }
          inv :=
            { nat := 𝟙 Q.presheaf
              anchor_eq := fun _ _ => hY _ _
              act_eq := fun V r p _ _ => by
                let tQ : (toOverBase (toOverBase specQOverZ T) V).left ⟶ specQOverZ.left :=
                  V.hom ≫ T.hom
                have htQ : tQ ≫ specQOverZ.hom = (toOverBase (toOverBase specQOverZ T) V).hom :=
                  Category.assoc V.hom T.hom specQOverZ.hom
                let e := jEq tQ htQ
                have h : r = e.symm (r ≫ j) := by
                  rw [← hjEq_apply tQ htQ, e.symm_apply_apply]
                exact torsorAct_congr Q V p _ _ h }
          hom_inv_id := torsorHom_ext (Category.id_comp (𝟙 Q.presheaf))
          inv_hom_id := torsorHom_ext (Category.id_comp (𝟙 Q.presheaf)) })
        (fun α => torsorHom_ext ((Category.comp_id α.nat).trans (Category.id_comp α.nat).symm))
    exact (CategoryTheory.Equivalence.mk (F T) (G T) uIso cIso).isEquivalence_functor
  · intro T' T f
    refine ⟨NatIso.ofComponents (fun P =>
      { hom :=
          { nat := 𝟙 ((Over.map f.left).op ⋙ P.presheaf)
            anchor_eq := fun _ _ => hY _ _
            act_eq := fun V r p _ _ =>
              torsorAct_congr P ((Over.map f.left).obj V) p _ _ (Category.assoc _ _ _) }
        inv :=
          { nat := 𝟙 ((Over.map f.left).op ⋙ P.presheaf)
            anchor_eq := fun _ _ => hY _ _
            act_eq := fun V r p _ _ =>
              torsorAct_congr P ((Over.map f.left).obj V) p _ _ (Category.assoc _ _ _).symm }
        hom_inv_id := torsorHom_ext (Category.id_comp _)
        inv_hom_id := torsorHom_ext (Category.id_comp _) })
      (fun α => torsorHom_ext ((Category.comp_id _).trans (Category.id_comp _).symm))⟩

private lemma stacksIso_Q : StacksIsomorphicOver specQOverZ G₁ G₂ :=
  stacksIso_of_jEquiv G₁ G₂ overBaseObj_eq overBaseObj_eq (Iso.refl baseObj) jMap
    (by rw [Iso.refl_inv, Category.id_comp]; exact jMap_idHom)
    (fun V r₁ r₂ => jMap_comp V r₁ r₂)
    (fun tQ htQ => jEquivOverQ tQ htQ)
    (fun _ _ _ => rfl)

/-! ### Part 5: Trivial torsor and endomorphism group of any torsor for `mkGroupoid d` -/

private def GSheafOn (d : A → ℤ) (T : Over specZ) :
    Sheaf (Scheme.fppfTopology.over T.left) (Type 0) :=
  (Scheme.fppfTopology.overMapPullback (Type 0) T.hom).obj
    ⟨yoneda.obj (GOver d),
      (CategoryTheory.isSheaf_iff_isSheaf_of_type _ _).mpr
        (GrothendieckTopology.Subcanonical.isSheaf_of_isRepresentable (yoneda.obj (GOver d)))⟩

private def trivTorsor (d : A → ℤ)
    (hd0 : d 0 = 1) (hdneg : ∀ a, d (-a) = d a) (hdadd : ∀ a b, d (a + b) ∣ d a * d b)
    (T : Over specZ) : Torsor (mkGroupoid d hd0 hdneg hdadd) T where
  presheaf := (GSheafOn d T).obj
  isSheaf := (GSheafOn d T).property
  anchor V _ := (Over.homMk (V.hom ≫ T.hom) (Category.comp_id _) : toOverBase T V ⟶ baseObj)
  anchor_map _ _ _ _ := overBaseObj_eq _ _
  act V r p _ := GComp d hdadd (toOverBase T V) r p
  anchor_act _ _ _ _ := overBaseObj_eq _ _
  id_act V p _ := by
    let G := mkGroupoid d hd0 hdneg hdadd
    have heq : (Over.homMk (V.hom ≫ T.hom) (Category.comp_id _) : toOverBase T V ⟶ baseObj) =
        p ≫ G.tgt := overBaseObj_eq _ _
    change G.comp (toOverBase T V) _ p (overBaseObj_eq _ _) = p
    rw [heq]
    exact G.comp_id_left (toOverBase T V) p (overBaseObj_eq _ _)
  comp_act V r₁ r₂ p _ _ _ _ := by
    let G := mkGroupoid d hd0 hdneg hdadd
    exact G.comp_assoc (toOverBase T V) r₁ r₂ p (overBaseObj_eq _ _) (overBaseObj_eq _ _)
      (overBaseObj_eq _ _) (overBaseObj_eq _ _)
  map_act V' V f r p _ _ := by
    let G := mkGroupoid d hd0 hdneg hdadd
    exact G.map_comp (toOverBaseMap T f) r p (overBaseObj_eq _ _) (overBaseObj_eq _ _)
  locally_nonempty V :=
    ⟨⊤, (Scheme.fppfTopology.over T.left).top_mem V, fun W _ _ =>
      ⟨(Over.homMk (W.hom ≫ T.hom) (Category.comp_id _) : toOverBase T W ⟶ baseObj) ≫ GId d hd0⟩⟩
  simply_transitive V p₁ p₂ := by
    let G := mkGroupoid d hd0 hdneg hdadd
    let p₁' : toOverBase T V ⟶ G.hom := p₁
    let p₂' : toOverBase T V ⟶ G.hom := p₂
    let r₀ : toOverBase T V ⟶ G.hom := GComp d hdadd (toOverBase T V) p₂' (p₁' ≫ G.invHom)
    refine ⟨r₀, ⟨overBaseObj_eq _ _, ?_⟩, ?_⟩
    · change G.comp (toOverBase T V)
        (G.comp (toOverBase T V) p₂' (p₁' ≫ G.invHom) (overBaseObj_eq _ _))
        p₁' (overBaseObj_eq _ _) = p₂'
      rw [G.comp_assoc (toOverBase T V) p₂' (p₁' ≫ G.invHom) p₁' (overBaseObj_eq _ _)
          (overBaseObj_eq _ _) (overBaseObj_eq _ _) (overBaseObj_eq _ _),
          G.comp_inv_left (toOverBase T V) p₁' (overBaseObj_eq _ _)]
      have hsrc : p₁' ≫ G.src ≫ G.idHom = p₂' ≫ G.src ≫ G.idHom := by
        rw [← Category.assoc, ← Category.assoc]
        exact congr_arg (· ≫ G.idHom) (overBaseObj_eq _ _)
      rw [hsrc]
      exact G.comp_id_right (toOverBase T V) p₂' (overBaseObj_eq _ _)
    · rintro r ⟨_, hr⟩
      change G.comp (toOverBase T V) r p₁' (overBaseObj_eq _ _) = p₂' at hr
      change r = G.comp (toOverBase T V) p₂' (p₁' ≫ G.invHom) (overBaseObj_eq _ _)
      rw [← hr]
      rw [G.comp_assoc (toOverBase T V) r p₁' (p₁' ≫ G.invHom) (overBaseObj_eq _ _)
          (overBaseObj_eq _ _) (overBaseObj_eq _ _) (overBaseObj_eq _ _),
          G.comp_inv_right (toOverBase T V) p₁' (overBaseObj_eq _ _)]
      have htgt : p₁' ≫ G.tgt ≫ G.idHom = r ≫ G.src ≫ G.idHom := by
        rw [← Category.assoc, ← Category.assoc]
        exact congr_arg (· ≫ G.idHom) (overBaseObj_eq _ _)
      rw [htgt]
      exact (G.comp_id_right (toOverBase T V) r (overBaseObj_eq _ _)).symm

private def toOverBaseToT (T : Over specZ) (V : Over T.left) : toOverBase T V ⟶ T :=
  Over.homMk V.hom rfl

private def toEndTorsor (d : A → ℤ)
    (hd0 : d 0 = 1) (hdneg : ∀ a, d (-a) = d a) (hdadd : ∀ a b, d (a + b) ∣ d a * d b)
    (T : Over specZ) (P : Torsor (mkGroupoid d hd0 hdneg hdadd) T)
    (g : T ⟶ (mkGroupoid d hd0 hdneg hdadd).hom) : P ⟶ P :=
  let G := mkGroupoid d hd0 hdneg hdadd
  { nat :=
      { app := fun V => TypeCat.ofHom (fun p =>
          P.act V.unop (toOverBaseToT T V.unop ≫ g) p (overBaseObj_eq _ _))
        naturality := fun V V' f => by
          ext p
          change P.act V'.unop (toOverBaseToT T V'.unop ≫ g) (P.presheaf.map f.unop.op p) _ =
            P.presheaf.map f.unop.op (P.act V.unop (toOverBaseToT T V.unop ≫ g) p _)
          have h := P.map_act f.unop (toOverBaseToT T V.unop ≫ g) p
            (overBaseObj_eq _ _) (overBaseObj_eq _ _)
          rw [h]
          have hreq : toOverBaseMap T f.unop ≫ toOverBaseToT T V.unop ≫ g =
              toOverBaseToT T V'.unop ≫ g := by
            rw [← Category.assoc]
            congr 1
            apply Over.OverMorphism.ext
            exact Over.w f.unop
          have hact : ∀ {x y : toOverBase T V'.unop ⟶ G.hom}
              (hx : x ≫ G.src = P.anchor V'.unop (P.presheaf.map f p))
              (hy : y ≫ G.src = P.anchor V'.unop (P.presheaf.map f p)),
              x = y → P.act V'.unop x _ hx = P.act V'.unop y _ hy
            | _, _, _, _, rfl => rfl
          exact (hact _ _ hreq).symm }
    anchor_eq := fun _ _ => overBaseObj_eq _ _
    act_eq := fun V r p _ _ => by
      change P.act V (toOverBaseToT T V ≫ g) (P.act V r p _) _ =
        P.act V r (P.act V (toOverBaseToT T V ≫ g) p _) _
      rw [← P.comp_act V (toOverBaseToT T V ≫ g) r p (overBaseObj_eq _ _)
            (overBaseObj_eq _ _) (overBaseObj_eq _ _) (overBaseObj_eq _ _),
          ← P.comp_act V r (toOverBaseToT T V ≫ g) p (overBaseObj_eq _ _)
            (overBaseObj_eq _ _) (overBaseObj_eq _ _) (overBaseObj_eq _ _)]
      have hact : ∀ {x y : toOverBase T V ⟶ G.hom}
          (hx : x ≫ G.src = P.anchor V p) (hy : y ≫ G.src = P.anchor V p),
          x = y → P.act V x p hx = P.act V y p hy
        | _, _, _, _, rfl => rfl
      exact hact _ _ (GComp_comm d hdadd (toOverBase T V) _ r) }

private lemma toEndTorsor_bijective (d : A → ℤ)
    (hd0 : d 0 = 1) (hdneg : ∀ a, d (-a) = d a) (hdadd : ∀ a b, d (a + b) ∣ d a * d b)
    (T : Over specZ) (P : Torsor (mkGroupoid d hd0 hdneg hdadd) T) :
    Function.Bijective (toEndTorsor d hd0 hdneg hdadd T P) := by
  let G := mkGroupoid d hd0 hdneg hdadd
  constructor
  · intro g₁ g₂ h12
    let eT : Over T.left := Over.mk (𝟙 T.left)
    obtain ⟨R, hR, hne⟩ := P.locally_nonempty eT
    have hshG := (CategoryTheory.isSheaf_iff_isSheaf_of_type _ _).mp (GSheafOn d T).property R hR
    let s₁ : (GSheafOn d T).obj.obj (op eT) := toOverBaseToT T eT ≫ g₁
    let s₂ : (GSheafOn d T).obj.obj (op eT) := toOverBaseToT T eT ≫ g₂
    have hs_eq : s₁ = s₂ := by
      apply hshG.isSeparatedFor.ext
      intro V f hf
      obtain ⟨p⟩ := hne f hf
      have hpt := ConcreteCategory.congr_hom
        (congr_arg (fun α : P ⟶ P => α.nat.app (op V)) h12) p
      change P.act V (toOverBaseToT T V ≫ g₁) p _ =
        P.act V (toOverBaseToT T V ≫ g₂) p _ at hpt
      have huniq := (P.simply_transitive V p
        (P.act V (toOverBaseToT T V ≫ g₁) p (overBaseObj_eq _ _))).choose_spec.2
      have h1 := huniq (toOverBaseToT T V ≫ g₁) ⟨overBaseObj_eq _ _, rfl⟩
      have h2 := huniq (toOverBaseToT T V ≫ g₂) ⟨overBaseObj_eq _ _, hpt.symm⟩
      have heqV : toOverBaseToT T V ≫ g₁ = toOverBaseToT T V ≫ g₂ := h1.trans h2.symm
      change toOverBaseMap T f ≫ s₁ = toOverBaseMap T f ≫ s₂
      have hf1 : toOverBaseMap T f ≫ s₁ = toOverBaseToT T V ≫ g₁ := by
        apply Over.OverMorphism.ext
        change f.left ≫ (𝟙 T.left ≫ g₁.left) = V.hom ≫ g₁.left
        rw [← Category.assoc]
        exact congr_arg (· ≫ g₁.left) (Over.w f)
      have hf2 : toOverBaseMap T f ≫ s₂ = toOverBaseToT T V ≫ g₂ := by
        apply Over.OverMorphism.ext
        change f.left ≫ (𝟙 T.left ≫ g₂.left) = V.hom ≫ g₂.left
        rw [← Category.assoc]
        exact congr_arg (· ≫ g₂.left) (Over.w f)
      rw [hf1, hf2, heqV]
    have hleft : 𝟙 T.left ≫ g₁.left = 𝟙 T.left ≫ g₂.left := congr_arg CommaMorphism.left hs_eq
    rw [Category.id_comp, Category.id_comp] at hleft
    exact Over.OverMorphism.ext hleft
  · intro α
    let eT : Over T.left := Over.mk (𝟙 T.left)
    obtain ⟨R, hR, hne⟩ := P.locally_nonempty eT
    have hindep : ∀ (V : Over T.left) (p₁ p₂ : P.presheaf.obj (op V))
        (r : toOverBase T V ⟶ G.hom),
        P.act V r p₁ (overBaseObj_eq _ _) = α.nat.app (op V) p₁ →
        P.act V r p₂ (overBaseObj_eq _ _) = α.nat.app (op V) p₂ := by
      intro V p₁ p₂ r hr1
      obtain ⟨h, ⟨_, hh⟩, _⟩ := P.simply_transitive V p₁ p₂
      rw [← hh, α.act_eq V h p₁ (overBaseObj_eq _ _) (overBaseObj_eq _ _), ← hr1,
          ← P.comp_act V r h p₁ (overBaseObj_eq _ _) (overBaseObj_eq _ _)
              (overBaseObj_eq _ _) (overBaseObj_eq _ _),
          ← P.comp_act V h r p₁ (overBaseObj_eq _ _) (overBaseObj_eq _ _)
              (overBaseObj_eq _ _) (overBaseObj_eq _ _)]
      have hact : ∀ {x y : toOverBase T V ⟶ G.hom}
          (hx : x ≫ G.src = P.anchor V p₁) (hy : y ≫ G.src = P.anchor V p₁),
          x = y → P.act V x p₁ hx = P.act V y p₁ hy
        | _, _, _, _, rfl => rfl
      exact hact _ _ (GComp_comm d hdadd (toOverBase T V) r h)
    let fam : Presieve.FamilyOfElements (GSheafOn d T).obj R.arrows :=
      fun V f hf =>
        let p := (hne f hf).some
        (P.simply_transitive V p (α.nat.app (op V) p)).choose
    have hfam_spec : ∀ {V : Over T.left} (f : V ⟶ eT) (hf : R f) (p : P.presheaf.obj (op V)),
        P.act V (fam f hf) p (overBaseObj_eq _ _) = α.nat.app (op V) p := by
      intro V f hf p
      let p₀ := (hne f hf).some
      have h0 : P.act V (fam f hf) p₀ (overBaseObj_eq _ _) = α.nat.app (op V) p₀ :=
        (P.simply_transitive V p₀ (α.nat.app (op V) p₀)).choose_spec.1.choose_spec
      exact hindep V p₀ p (fam f hf) h0
    have hcompat : fam.Compatible := by
      intro V₁ V₂ W k₁ k₂ f₁ f₂ hf₁ hf₂ _
      have hW : R (k₁ ≫ f₁) := R.downward_closed hf₁ k₁
      obtain ⟨pW⟩ := hne (k₁ ≫ f₁) hW
      have heval1 : P.act W (toOverBaseMap T k₁ ≫ fam f₁ hf₁) pW (overBaseObj_eq _ _) =
          α.nat.app (op W) pW := by
        obtain ⟨p₁⟩ := hne f₁ hf₁
        have h1 : P.act W (toOverBaseMap T k₁ ≫ fam f₁ hf₁) (P.presheaf.map k₁.op p₁)
            (overBaseObj_eq _ _) = α.nat.app (op W) (P.presheaf.map k₁.op p₁) := by
          rw [← P.map_act k₁ (fam f₁ hf₁) p₁ (overBaseObj_eq _ _) (overBaseObj_eq _ _),
              hfam_spec f₁ hf₁ p₁]
          have hnat1 := ConcreteCategory.congr_hom (α.nat.naturality k₁.op) p₁
          simp only [ConcreteCategory.comp_apply] at hnat1
          exact hnat1.symm
        exact hindep W _ pW _ h1
      have heval2 : P.act W (toOverBaseMap T k₂ ≫ fam f₂ hf₂) pW (overBaseObj_eq _ _) =
          α.nat.app (op W) pW := by
        obtain ⟨p₂⟩ := hne f₂ hf₂
        have h2 : P.act W (toOverBaseMap T k₂ ≫ fam f₂ hf₂) (P.presheaf.map k₂.op p₂)
            (overBaseObj_eq _ _) = α.nat.app (op W) (P.presheaf.map k₂.op p₂) := by
          rw [← P.map_act k₂ (fam f₂ hf₂) p₂ (overBaseObj_eq _ _) (overBaseObj_eq _ _),
              hfam_spec f₂ hf₂ p₂]
          have hnat2 := ConcreteCategory.congr_hom (α.nat.naturality k₂.op) p₂
          simp only [ConcreteCategory.comp_apply] at hnat2
          exact hnat2.symm
        exact hindep W _ pW _ h2
      have huniq := (P.simply_transitive W pW (α.nat.app (op W) pW)).choose_spec.2
      exact (huniq _ ⟨overBaseObj_eq _ _, heval1⟩).trans
        (huniq _ ⟨overBaseObj_eq _ _, heval2⟩).symm
    have hshG := (CategoryTheory.isSheaf_iff_isSheaf_of_type _ _).mp (GSheafOn d T).property R hR
    let g₀ : toOverBase T eT ⟶ G.hom := hshG.amalgamate fam hcompat
    let g : T ⟶ G.hom := (Over.homMk (𝟙 T.left) (Category.id_comp T.hom) : T ⟶ toOverBase T eT) ≫ g₀
    refine ⟨g, ?_⟩
    have hnat : (toEndTorsor d hd0 hdneg hdadd T P g).nat = α.nat := by
      ext V p
      obtain ⟨V⟩ := V
      have hRV : R.pullback (Over.homMk V.hom (Category.comp_id V.hom) : V ⟶ eT) ∈
          (Scheme.fppfTopology.over T.left) V :=
        (Scheme.fppfTopology.over T.left).pullback_stable _ hR
      have hshP := (CategoryTheory.isSheaf_iff_isSheaf_of_type _ _).mp P.isSheaf _ hRV
      apply hshP.isSeparatedFor.ext
      intro W k hk
      let fW : W ⟶ eT := k ≫ Over.homMk V.hom (Category.comp_id V.hom)
      have hglue : (GSheafOn d T).obj.map fW.op g₀ = fam fW hk :=
        hshG.valid_glue hcompat fW hk
      have hgW : toOverBaseToT T W ≫ g = fam fW hk := by
        have hcomp : toOverBaseToT T W ≫ g = toOverBaseMap T fW ≫ g₀ := by
          dsimp [g]
          rw [← Category.assoc]
          congr 1
          apply Over.OverMorphism.ext
          change W.hom ≫ 𝟙 T.left = k.left ≫ V.hom
          rw [Category.comp_id]
          exact (Over.w k).symm
        exact hcomp.trans hglue
      have hLHS := ConcreteCategory.congr_hom
        ((toEndTorsor d hd0 hdneg hdadd T P g).nat.naturality k.op) p
      have hRHS := ConcreteCategory.congr_hom (α.nat.naturality k.op) p
      simp only [ConcreteCategory.comp_apply] at hLHS hRHS
      change P.presheaf.map k.op ((toEndTorsor d hd0 hdneg hdadd T P g).nat.app (op V) p) =
        P.presheaf.map k.op (α.nat.app (op V) p)
      rw [← hLHS, ← hRHS]
      change P.act W (toOverBaseToT T W ≫ g) (P.presheaf.map k.op p) _ =
        α.nat.app (op W) (P.presheaf.map k.op p)
      have hact : ∀ {x y : toOverBase T W ⟶ G.hom}
          (hx : x ≫ G.src = P.anchor W (P.presheaf.map k.op p))
          (hy : y ≫ G.src = P.anchor W (P.presheaf.map k.op p)),
          x = y → P.act W x _ hx = P.act W y _ hy
        | _, _, _, _, rfl => rfl
      exact (hact _ (overBaseObj_eq _ _) hgW).trans (hfam_spec fW hk (P.presheaf.map k.op p))
    exact torsorHom_ext hnat

private def endTorsorEquiv (d : A → ℤ)
    (hd0 : d 0 = 1) (hdneg : ∀ a, d (-a) = d a) (hdadd : ∀ a b, d (a + b) ∣ d a * d b)
    (T : Over specZ) (P : Torsor (mkGroupoid d hd0 hdneg hdadd) T) :
    (T ⟶ (mkGroupoid d hd0 hdneg hdadd).hom) ≃ (P ⟶ P) :=
  Equiv.ofBijective (toEndTorsor d hd0 hdneg hdadd T P)
    (toEndTorsor_bijective d hd0 hdneg hdadd T P)

private lemma endTorsorEquiv_comp (d : A → ℤ)
    (hd0 : d 0 = 1) (hdneg : ∀ a, d (-a) = d a) (hdadd : ∀ a b, d (a + b) ∣ d a * d b)
    (T : Over specZ) (P : Torsor (mkGroupoid d hd0 hdneg hdadd) T)
    (g₁ g₂ : T ⟶ (mkGroupoid d hd0 hdneg hdadd).hom) :
    endTorsorEquiv d hd0 hdneg hdadd T P (GComp d hdadd T g₁ g₂) =
      endTorsorEquiv d hd0 hdneg hdadd T P g₁ ≫ endTorsorEquiv d hd0 hdneg hdadd T P g₂ := by
  let G := mkGroupoid d hd0 hdneg hdadd
  have hnat : (endTorsorEquiv d hd0 hdneg hdadd T P (GComp d hdadd T g₁ g₂)).nat =
      (endTorsorEquiv d hd0 hdneg hdadd T P g₁ ≫ endTorsorEquiv d hd0 hdneg hdadd T P g₂).nat := by
    ext V p
    obtain ⟨V⟩ := V
    change P.act V (toOverBaseToT T V ≫ GComp d hdadd T g₁ g₂) p _ =
      P.act V (toOverBaseToT T V ≫ g₂) (P.act V (toOverBaseToT T V ≫ g₁) p _) _
    have hm : toOverBaseToT T V ≫ GComp d hdadd T g₁ g₂ =
        GComp d hdadd (toOverBase T V) (toOverBaseToT T V ≫ g₂) (toOverBaseToT T V ≫ g₁) := by
      rw [GComp_comm d hdadd (toOverBase T V)]
      exact G.map_comp (toOverBaseToT T V) g₁ g₂
        (overBaseObj_eq _ _) (overBaseObj_eq _ _)
    have hact : ∀ {x y : toOverBase T V ⟶ G.hom}
        (hx : x ≫ G.src = P.anchor V p) (hy : y ≫ G.src = P.anchor V p),
        x = y → P.act V x p hx = P.act V y p hy
      | _, _, _, _, rfl => rfl
    exact (hact _ (overBaseObj_eq _ _) hm).trans
      (P.comp_act V (toOverBaseToT T V ≫ g₂) (toOverBaseToT T V ≫ g₁) p
        (overBaseObj_eq _ _) (overBaseObj_eq _ _) (overBaseObj_eq _ _) (overBaseObj_eq _ _))
  exact torsorHom_ext hnat

/-! ### Part 6: Disproof of MO 285324 -/

private lemma disproof_main :
    ¬ (∀ (X Y : SmoothGroupoidOver specZ),
      X.IsFiniteType → Y.IsFiniteType →
      StacksIsomorphicOver specQOverZ X Y →
      ∃ (U : Over specZ), Nonempty U.left ∧ Etale U.hom ∧ StacksIsomorphicOver U X Y) := by
  intro hMain
  obtain ⟨U, ⟨x₀⟩, hEt, ⟨F, hEquiv, _⟩⟩ :=
    hMain G₁ G₂
      (mkGroupoid_isFiniteType d₁ rfl (fun _ => rfl) d₁_add_dvd)
      (mkGroupoid_isFiniteType d₂ denom_zero denom_neg denom_add_dvd)
      stacksIso_Q
  have : Etale U.hom := hEt
  have : Smooth U.hom := inferInstance
  have : Flat U.hom := inferInstance
  have : LocallyOfFinitePresentation U.hom := inferInstance
  have : UniversallyOpen U.hom := inferInstance
  have hopen : IsOpen (Set.range U.hom) := U.hom.isOpenMap.isOpen_range
  obtain ⟨_, ⟨r, rfl⟩, hx₀_r, hr_sub⟩ :=
    PrimeSpectrum.isTopologicalBasis_basic_opens.isOpen_iff.mp hopen (U.hom x₀) ⟨x₀, rfl⟩
  have hr_ne : r ≠ 0 := by
    intro hr0
    have : r ∉ (U.hom x₀).asIdeal := hx₀_r
    exact this (hr0.symm ▸ Ideal.zero_mem _)
  obtain ⟨p, hp_gt, hp_prime⟩ := Nat.exists_infinite_primes (r.natAbs + 1)
  have hp_int : Prime (p : ℤ) := Int.prime_iff_natAbs_prime.mpr (by simpa using hp_prime)
  have hp_ideal : (Ideal.span {(p : ℤ)}).IsPrime :=
    (Ideal.span_singleton_prime hp_int.ne_zero).mpr hp_int
  let pt_p : specZ := ⟨Ideal.span {(p : ℤ)}, hp_ideal⟩
  have hpt_in_r : pt_p ∈ (PrimeSpectrum.basicOpen r : Set (PrimeSpectrum ℤ)) := by
    change r ∉ Ideal.span {(p : ℤ)}
    rw [Ideal.mem_span_singleton]
    intro hdvd
    have hnat : p ∣ r.natAbs := Int.natCast_dvd.mp hdvd
    have hpos : 0 < r.natAbs := Int.natAbs_pos.mpr hr_ne
    have hle : p ≤ r.natAbs := Nat.le_of_dvd hpos hnat
    omega
  obtain ⟨x, hx⟩ := hr_sub hpt_in_r
  let K : Type := IsLocalRing.ResidueField (U.left.presheaf.stalk x)
  let T : Over U.left := Over.mk (U.left.fromSpecResidueField x)
  let T₀hom : Spec (CommRingCat.of K) ⟶ specZ := U.left.fromSpecResidueField x ≫ U.hom
  let T₀ : Over specZ := Over.mk T₀hom
  let ηk : Spec (CommRingCat.of K) := ⟨⊥, Ideal.isPrime_bot⟩
  have hT₀_pt : T₀hom ηk = pt_p :=
    (congr_arg U.hom (Scheme.fromSpecResidueField_apply x ηk)).trans hx
  let P₀ : Torsor G₁ T₀ :=
    trivTorsor d₁ rfl (fun _ => rfl) d₁_add_dvd T₀
  let Q₀ : Torsor G₂ T₀ := (F T).obj P₀
  have : (F T).IsEquivalence := hEquiv T
  let eF : (P₀ ⟶ P₀) ≃ (Q₀ ⟶ Q₀) := (Functor.asEquivalence (F T)).fullyFaithfulFunctor.homEquiv
  let eEnd1 : (T₀ ⟶ G₁.hom) ≃ (P₀ ⟶ P₀) :=
    endTorsorEquiv d₁ rfl (fun _ => rfl) d₁_add_dvd T₀ P₀
  let eEnd2 : (T₀ ⟶ G₂.hom) ≃ (Q₀ ⟶ Q₀) :=
    endTorsorEquiv d₂ denom_zero denom_neg denom_add_dvd T₀ Q₀
  let eFib1 := fiberEquiv d₁ rfl (fun _ => rfl) d₁_add_dvd T₀hom
  let eFib2 := fiberEquiv d₂ denom_zero denom_neg denom_add_dvd T₀hom
  let e1A : A ≃ { a : A // d₁ a ∉ (T₀hom ηk).asIdeal } :=
    { toFun := fun a => ⟨a, by
        dsimp [d₁]
        intro h1
        exact (T₀hom ηk).isPrime.ne_top
          (Ideal.eq_top_of_isUnit_mem _ h1 isUnit_one)⟩
      invFun := Subtype.val
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  let pIdx : PrimeIdx := ⟨p, hp_prime⟩
  let e2Sub : { a : A // d₂ a ∉ (T₀hom ηk).asIdeal } ≃
      { a : A // a pIdx = 0 } :=
    { toFun := fun ⟨a, ha⟩ => ⟨a, by
        rw [hT₀_pt] at ha
        change denom a ∉ Ideal.span {(p : ℤ)} at ha
        rw [Ideal.mem_span_singleton, prime_dvd_denom_iff pIdx a] at ha
        exact not_not.mp ha⟩
      invFun := fun ⟨a, ha⟩ => ⟨a, by
        rw [hT₀_pt]
        change denom a ∉ Ideal.span {(p : ℤ)}
        rw [Ideal.mem_span_singleton, prime_dvd_denom_iff pIdx a]
        exact not_not.mpr ha⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  let eAll : A ≃ { a : A // a pIdx = 0 } :=
    (((e1A.trans eFib1.symm).trans eEnd1).trans eF).trans (eEnd2.symm.trans (eFib2.trans e2Sub))
  refine not_addEquiv_A_sub pIdx eAll (fun a b => ?_)
  simp only [eAll, Equiv.trans_apply]
  have h1 : eFib1.symm (e1A (a + b)) =
      GComp d₁ d₁_add_dvd T₀ (eFib1.symm (e1A a)) (eFib1.symm (e1A b)) := by
    apply eFib1.injective
    apply Subtype.ext
    rw [Equiv.apply_symm_apply, fiberEquiv_comp, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
    rfl
  rw [h1, endTorsorEquiv_comp]
  have hF_comp : eF (eEnd1 (eFib1.symm (e1A a)) ≫ eEnd1 (eFib1.symm (e1A b))) =
      eF (eEnd1 (eFib1.symm (e1A a))) ≫ eF (eEnd1 (eFib1.symm (e1A b))) :=
    (F T).map_comp _ _
  rw [hF_comp]
  have h2 : eEnd2.symm (eF (eEnd1 (eFib1.symm (e1A a))) ≫ eF (eEnd1 (eFib1.symm (e1A b)))) =
      GComp d₂ denom_add_dvd T₀
        (eEnd2.symm (eF (eEnd1 (eFib1.symm (e1A a)))))
        (eEnd2.symm (eF (eEnd1 (eFib1.symm (e1A b))))) := by
    apply eEnd2.injective
    rw [Equiv.apply_symm_apply, endTorsorEquiv_comp,
        Equiv.apply_symm_apply, Equiv.apply_symm_apply]
  rw [h2]
  exact fiberEquiv_comp d₂ denom_zero denom_neg denom_add_dvd T₀hom _ _

end

end OMA.P_mo_285324

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_285324.main) :=
  OMA.P_mo_285324.disproof_main
