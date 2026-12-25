import OMAStatements.S_mo_513175

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits CategoryTheory.Category
open OMA.S_mo_513175

namespace OMA.P_mo_513175

universe u

noncomputable section

abbrev A := PowerSeries (ULift.{u} ℚ)

def t : A.{u} := PowerSeries.X

abbrev B := Localization.Away t.{u}

def φ : CommRingCat.of A.{u} ⟶ CommRingCat.of B.{u} :=
  CommRingCat.ofHom (algebraMap A B)

def ε : CommRingCat.of A.{u} ⟶ CommRingCat.of A.{u} :=
  CommRingCat.ofHom (PowerSeries.rescale (-1))

abbrev U : Scheme.{u} := Spec (CommRingCat.of A.{u})
abbrev V : Scheme.{u} := Spec (CommRingCat.of B.{u})

def j : V.{u} ⟶ U.{u} := Spec.map φ

def σ : U.{u} ⟶ U.{u} := Spec.map ε

lemma ε_t : ε.hom t = -t.{u} := PowerSeries.rescale_neg_one_X

lemma σ_sq : σ ≫ σ = 𝟙 U.{u} := by
  rw [σ, ← Spec.map_comp, Spec.map_eq_id]
  apply CommRingCat.hom_ext
  apply RingHom.ext
  intro x
  change PowerSeries.rescale (-1) (PowerSeries.rescale (-1) x) = x
  rw [PowerSeries.rescale_rescale, neg_mul_neg, one_mul, PowerSeries.rescale_one]
  rfl

lemma σ_ne : σ ≠ 𝟙 U.{u} := by
  intro h
  have he := Spec.map_eq_id.mp h
  have ht : -t.{u} = t := ε_t.symm.trans (congrArg (fun f => f t) he)
  have hc := congrArg (PowerSeries.coeff 1) ht
  have hh := congrArg ULift.down hc
  norm_num [t, PowerSeries.coeff_X] at hh

instance : IsIso σ.{u} :=
  ⟨⟨σ, σ_sq, σ_sq⟩⟩

instance : IsOpenImmersion j.{u} := by
  exact inferInstanceAs (IsOpenImmersion (Spec.map (CommRingCat.ofHom (algebraMap A B))))

lemma j_mem_range_iff (z : U.{u}) : z ∈ Set.range j ↔ t.{u} ∉ z.asIdeal := by
  change (z : PrimeSpectrum A) ∈ Set.range (PrimeSpectrum.comap (algebraMap A B)) ↔ _
  rw [PrimeSpectrum.localization_away_comap_range B t]
  exact PrimeSpectrum.mem_basicOpen t z

lemma sigma_closed : σ (IsLocalRing.closedPoint A.{u}) = IsLocalRing.closedPoint A.{u} := by
  apply PrimeSpectrum.ext
  change Ideal.comap ε.hom (IsLocalRing.maximalIdeal A) = IsLocalRing.maximalIdeal A
  ext x
  change ε x ∈ IsLocalRing.maximalIdeal A ↔ x ∈ IsLocalRing.maximalIdeal A
  have hconst : PowerSeries.constantCoeff (ε x) = PowerSeries.constantCoeff x := by
    simp only [← PowerSeries.coeff_zero_eq_constantCoeff_apply]
    change PowerSeries.coeff 0 (PowerSeries.rescale (-1) x) = PowerSeries.coeff 0 x
    simp [PowerSeries.coeff_rescale]
  simp only [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff, PowerSeries.isUnit_iff_constantCoeff, hconst]

lemma closed_not_range : IsLocalRing.closedPoint A.{u} ∉ Set.range j := by
  intro h
  apply (j_mem_range_iff (IsLocalRing.closedPoint A.{u})).mp h
  change t ∈ IsLocalRing.maximalIdeal A.{u}
  rw [PowerSeries.maximalIdeal_eq_span_X]
  exact Ideal.subset_span (Set.mem_singleton _)

def vSwap : V.{u} ⟶ V.{u} :=
  IsOpenImmersion.lift j (j ≫ σ) (by
    rintro _ ⟨x, rfl⟩
    change σ (j x) ∈ Set.range j
    have hx : j x ∈ Set.range j := ⟨x, rfl⟩
    rw [j_mem_range_iff] at hx ⊢
    change ε.hom t ∉ (j x : PrimeSpectrum A).asIdeal
    rwa [ε_t, Ideal.neg_mem_iff])

lemma vSwap_j : vSwap ≫ j = j ≫ σ := IsOpenImmersion.lift_fac _ _ _

lemma vSwap_j_sigma : vSwap ≫ j ≫ σ = j := by
  rw [← Category.assoc, vSwap_j, Category.assoc, σ_sq, comp_id]

/-- A fixed point over any test scheme would make twice the invertible parameter zero. -/
lemma no_fixed {T : Scheme.{u}} (v : T ⟶ V.{u}) (h : v ≫ j ≫ σ = v ≫ j) :
    IsEmpty T := by
  refine ⟨fun x => ?_⟩
  let ψ := (Scheme.ΓSpecIso (CommRingCat.of B)).inv ≫ v.appTop ≫ T.presheaf.Γgerm x
  have hhom : ε ≫ φ ≫ ψ = φ ≫ ψ := by
    have hh := congrArg
      (fun f : T ⟶ U => (Scheme.ΓSpecIso (CommRingCat.of A)).inv ≫
        f.appTop ≫ T.presheaf.Γgerm x) h
    simpa only [j, σ, Scheme.Hom.comp_appTop, Category.assoc,
      ← Scheme.ΓSpecIso_inv_naturality_assoc] using hh
  have he : -(ψ (φ t)) = ψ (φ t) := by
    have ht := congrArg (fun f => f t) hhom
    change ψ.hom (φ.hom (ε.hom t)) = ψ.hom (φ.hom t) at ht
    rw [ε_t, map_neg, map_neg] at ht
    exact ht
  have hu : IsUnit (ψ (φ t)) :=
    (IsLocalization.Away.algebraMap_isUnit (S := B) t).map ψ.hom
  have h2 : (2 : ULift.{u} ℚ) ≠ 0 := by
    intro hh
    have hd := congrArg ULift.down hh
    norm_num at hd
  have htwo : IsUnit (ψ (φ (PowerSeries.C (2 : ULift.{u} ℚ)))) :=
    ((isUnit_iff_ne_zero.mpr h2).map
      PowerSeries.C).map (φ ≫ ψ).hom
  have hz : (2 : T.presheaf.stalk x) * ψ (φ t) = 0 := by
    calc
      _ = ψ (φ t) + ψ (φ t) := two_mul _
      _ = -(ψ (φ t)) + ψ (φ t) := congrArg (· + ψ (φ t)) he.symm
      _ = 0 := neg_add_cancel _
  have hu' : IsUnit (2 : T.presheaf.stalk x) := by
    simpa only [map_ofNat, CommRingCat.comp_apply] using htwo
  have hunit := hu'.mul hu
  rw [hz] at hunit
  exact not_isUnit_zero hunit

abbrev R : Scheme.{u} := U.{u} ⨿ V.{u}

def p : R.{u} ⟶ U.{u} := coprod.desc (𝟙 U) j
def q : R.{u} ⟶ U.{u} := coprod.desc (𝟙 U) (j ≫ σ)

variable {T : Scheme.{u}}

def ch (r : T ⟶ R.{u}) : Scheme.OpenCover.{0,u} T := (coprodOpenCover.{u,0} U V).pullback₁ r

lemma split (r : T ⟶ R.{u}) (i : (ch r).I₀) :
    (∃ a : (ch r).X i ⟶ U, (ch r).f i ≫ r = a ≫ coprod.inl) ∨
    (∃ b : (ch r).X i ⟶ V, (ch r).f i ≫ r = b ≫ coprod.inr) := by
  have h := (coprodOpenCover.{u,0} U V).pullbackHom_map r i
  cases i with
  | inl i => exact Or.inl ⟨_, h.symm⟩
  | inr i => exact Or.inr ⟨_, h.symm⟩

lemma split_pair (r s : T ⟶ R.{u}) :
    ∃ C : Scheme.OpenCover.{0,u} T,
      ∀ i, ((∃ a : C.X i ⟶ U, C.f i ≫ r = a ≫ coprod.inl) ∨
             (∃ b : C.X i ⟶ V, C.f i ≫ r = b ≫ coprod.inr)) ∧
           ((∃ a : C.X i ⟶ U, C.f i ≫ s = a ≫ coprod.inl) ∨
             (∃ b : C.X i ⟶ V, C.f i ≫ s = b ≫ coprod.inr)) := by
  refine ⟨(ch r).bind (fun i => ch ((ch r).f i ≫ s)), ?_⟩
  rintro ⟨i, k⟩
  let l := (ch ((ch r).f i ≫ s)).f k
  constructor
  · rcases split r i with ⟨a, ha⟩ | ⟨b, hb⟩
    · refine Or.inl ⟨l ≫ a, ?_⟩
      change (l ≫ (ch r).f i) ≫ r = (l ≫ a) ≫ coprod.inl
      rw [Category.assoc, ha, Category.assoc]
    · refine Or.inr ⟨l ≫ b, ?_⟩
      change (l ≫ (ch r).f i) ≫ r = (l ≫ b) ≫ coprod.inr
      rw [Category.assoc, hb, Category.assoc]
  · change (∃ a, (l ≫ (ch r).f i) ≫ s = a ≫ coprod.inl) ∨
      (∃ b, (l ≫ (ch r).f i) ≫ s = b ≫ coprod.inr)
    simpa only [Category.assoc] using split ((ch r).f i ≫ s) k

lemma pair_ext (r s : T ⟶ R.{u}) (hp : r ≫ p = s ≫ p) (hq : r ≫ q = s ≫ q) :
    r = s := by
  obtain ⟨C, H⟩ := split_pair r s
  apply C.hom_ext
  intro i
  have hp' := congrArg (fun z => C.f i ≫ z) hp
  have hq' := congrArg (fun z => C.f i ≫ z) hq
  simp only [← Category.assoc] at hp' hq'
  rcases (H i).1 with ⟨a, ha⟩ | ⟨a, ha⟩ <;>
    rcases (H i).2 with ⟨b, hb⟩ | ⟨b, hb⟩ <;>
    simp only [ha, hb, Category.assoc, p, q, coprod.inl_desc, coprod.inr_desc,
      comp_id] at hp' hq' ⊢
  · rw [hp']
  · have := no_fixed b (hq'.symm.trans hp')
    exact (isInitialOfIsEmpty.hom_ext _ _)
  · have := no_fixed a (hq'.trans hp'.symm)
    exact (isInitialOfIsEmpty.hom_ext _ _)
  · rw [(cancel_mono j).mp hp']

lemma rel_glue (C : T.OpenCover) (a b : T ⟶ U.{u})
    (h : ∀ i, Rel p q (C.f i ≫ a) (C.f i ≫ b)) : Rel p q a b := by
  choose r hp hq using h
  have hc : ∀ i k, pullback.fst (C.f i) (C.f k) ≫ r i =
      pullback.snd (C.f i) (C.f k) ≫ r k := by
    intro i k
    apply pair_ext
    · simp only [Category.assoc, hp, pullback.condition_assoc]
    · simp only [Category.assoc, hq, pullback.condition_assoc]
  refine ⟨C.glueMorphisms r hc, ?_, ?_⟩
  · apply C.hom_ext
    intro i
    rw [← Category.assoc, C.ι_glueMorphisms, hp]
  · apply C.hom_ext
    intro i
    rw [← Category.assoc, C.ι_glueMorphisms, hq]

lemma diagonal (a : T ⟶ U.{u}) : Rel p q a a :=
  ⟨a ≫ coprod.inl, by rw [Category.assoc, p, coprod.inl_desc, comp_id],
    by rw [Category.assoc, q, coprod.inl_desc, comp_id]⟩

lemma graph (a : T ⟶ V.{u}) : Rel p q (a ≫ j) (a ≫ j ≫ σ) :=
  ⟨a ≫ coprod.inr, by rw [Category.assoc, p, coprod.inr_desc],
    by rw [Category.assoc, q, coprod.inr_desc]⟩

lemma eqv (T : Scheme.{u}) : Equivalence (Rel (T := T) p q) := by
  refine ⟨diagonal, ?_, ?_⟩
  · rintro a b ⟨r, rfl, rfl⟩
    apply rel_glue (ch r)
    intro i
    rcases split r i with ⟨d, hd⟩ | ⟨d, hd⟩
    · simp only [← Category.assoc, hd]
      simpa only [Category.assoc, p, q, coprod.inl_desc, comp_id] using diagonal d
    · simp only [← Category.assoc, hd]
      simpa only [Category.assoc, p, q, coprod.inr_desc, vSwap_j, vSwap_j_sigma]
        using graph (d ≫ vSwap)
  · rintro a b c ⟨r, rfl, hr⟩ ⟨s, hs, rfl⟩
    obtain ⟨C, H⟩ := split_pair r s
    apply rel_glue C
    intro i
    have hb := congrArg (fun z => C.f i ≫ z) (hr.trans hs.symm)
    simp only [← Category.assoc] at hb ⊢
    rcases (H i).1 with ⟨d, hd⟩ | ⟨d, hd⟩ <;>
      rcases (H i).2 with ⟨e, he⟩ | ⟨e, he⟩ <;>
      simp only [hd, he, Category.assoc, p, q, coprod.inl_desc, coprod.inr_desc,
        comp_id] at hb ⊢
    · rw [hb]
      exact diagonal _
    · rw [hb]
      exact graph _
    · rw [← hb]
      exact graph _
    · have hlast := congrArg (fun z => z ≫ σ) hb
      simp only [Category.assoc, σ_sq, comp_id] at hlast
      rw [← hlast]
      exact diagonal _

lemma local_of_open {X Y : Scheme.{u}} (f : X ⟶ Y) [IsOpenImmersion f] : IsLocalIso f :=
  ⟨fun x => ⟨⊤, TopologicalSpace.Opens.mem_top x, inferInstance⟩⟩

lemma local_p : IsLocalIso p.{u} := by
  rw [IsZariskiLocalAtSource.iff_of_openCover (coprodOpenCover.{u,0} U V) (P := @IsLocalIso)]
  rintro (i | i)
  · change IsLocalIso (coprod.inl ≫ p)
    rw [p, coprod.inl_desc]
    exact local_of_open _
  · change IsLocalIso (coprod.inr ≫ p)
    rw [p, coprod.inr_desc]
    exact local_of_open _

lemma local_q : IsLocalIso q.{u} := by
  rw [IsZariskiLocalAtSource.iff_of_openCover (coprodOpenCover.{u,0} U V) (P := @IsLocalIso)]
  rintro (i | i)
  · change IsLocalIso (coprod.inl ≫ q)
    rw [q, coprod.inl_desc]
    exact local_of_open _
  · change IsLocalIso (coprod.inr ≫ q)
    rw [q, coprod.inr_desc]
    exact local_of_open _

/-- An affine neighborhood of the image of the closed point contains the whole image. -/
lemma equal_of_equal_on_V {X : Scheme.{u}} (f : U.{u} ⟶ X)
    (h : j ≫ f = j ≫ σ ≫ f) : σ ≫ f = f := by
  obtain ⟨W, hW, hx, _⟩ := exists_isAffineOpen_mem_and_subset
    (TopologicalSpace.Opens.mem_top (f (IsLocalRing.closedPoint A)))
  have hpre : f ⁻¹ᵁ W = ⊤ := (IsLocalRing.closedPoint_mem_iff _).mp hx
  have hpre' : (σ ≫ f) ⁻¹ᵁ W = ⊤ := by
    apply (IsLocalRing.closedPoint_mem_iff _).mp
    change f (σ (IsLocalRing.closedPoint A)) ∈ W
    rwa [sigma_closed]
  exact (eq_of_SpecMap_comp_eq_of_isAffineOpen φ
    (IsLocalization.injective B (powers_le_nonZeroDivisors_of_noZeroDivisors
      (show t.{u} ≠ 0 from PowerSeries.X_ne_zero))) W hW hpre' hpre (by simpa only [j, Category.assoc] using h.symm))

lemma no_pair : ¬ Rel p q (𝟙 U.{u}) σ := by
  rintro ⟨r, hp, hq⟩
  let x : U.{u} := IsLocalRing.closedPoint A.{u}
  obtain ⟨(a | b), hab⟩ := (coprodMk U V).surjective (r x)
  · have hx : x ∈ r ⁻¹ᵁ (coprod.inl : U.{u} ⟶ R.{u}).opensRange := by
      exact ⟨a, (coprodMk_inl U V a).symm.trans hab⟩
    have htop := (IsLocalRing.closedPoint_mem_iff _).mp hx
    have hrange : Set.range r ⊆ Set.range (coprod.inl : U.{u} ⟶ R.{u}) := by
      rintro _ ⟨z, rfl⟩
      exact htop.ge (Set.mem_univ z)
    have hr := IsOpenImmersion.lift_fac coprod.inl r hrange
    rw [← hr] at hp hq
    simp only [Category.assoc, p, q, coprod.inl_desc, comp_id] at hp hq
    exact σ_ne (hq.symm.trans hp)
  · let i : V.{u} ⟶ R.{u} := coprod.inr
    have hbx : i b = r x :=
      (coprodMk_inr U V b).symm.trans hab
    have hbx' := congrArg (fun z => p z) hbx
    have hpx := congrArg (fun (f : U.{u} ⟶ U.{u}) => f x) hp
    apply closed_not_range
    refine ⟨b, ?_⟩
    calc
      j b = (i ≫ p) b := by
        dsimp only [i]
        rw [p, coprod.inr_desc]
      _ = p (i b) := Scheme.Hom.comp_apply _ _ _
      _ = p (r x) := hbx'
      _ = (r ≫ p) x := (Scheme.Hom.comp_apply _ _ _).symm
      _ = x := hpx

end

end OMA.P_mo_513175

open OMA.P_mo_513175 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_513175.main) := by
  intro h
  have hm : Mono (prod.lift p q) := by
    constructor
    intro T r s hs
    apply pair_ext
    · simpa only [Category.assoc, prod.lift_fst] using congrArg (fun z => z ≫ prod.fst) hs
    · simpa only [Category.assoc, prod.lift_snd] using congrArg (fun z => z ≫ prod.snd) hs
  obtain ⟨X, f, _, _, hf⟩ := h U R p q inferInstance inferInstance hm eqv local_p local_q
  have hc : j ≫ f = j ≫ σ ≫ f := by
    have hcomp := congrArg (fun z => coprod.inr ≫ z) hf.w
    simp only [← Category.assoc, p, q, coprod.inr_desc] at hcomp
    simpa only [Category.assoc] using hcomp
  have he : (𝟙 U) ≫ f = σ ≫ f := by simpa using (equal_of_equal_on_V f hc).symm
  exact no_pair ⟨hf.lift _ _ he, hf.lift_fst _ _ _, hf.lift_snd _ _ _⟩
