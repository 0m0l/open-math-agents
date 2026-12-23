import OMAStatements.S_mo_403570

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits HomologicalComplex MonoidalCategory OMA.S_mo_403570 Cardinal
universe u

noncomputable abbrev omaRank (k : Type u) {R : Type u} [Field k] [CommRing R] [Algebra k R] (M : ModuleCat R) : Cardinal :=
  letI : Module k M := Module.compHom M (algebraMap k R)
  Module.rank k M

lemma omaRankHom {k R : Type u} [Field k] [CommRing R] [Algebra k R] {A B : ModuleCat R}
    (f : A ⟶ B) (hf : Function.Surjective f) : omaRank k B ≤ omaRank k A := by
  let (M : ModuleCat R) : Module k M := Module.compHom M (algebraMap k R)
  let (M : ModuleCat R) : IsScalarTower k R M := IsScalarTower.of_algebraMap_smul fun _ _ => rfl
  exact LinearMap.rank_le_of_surjective (f.hom.restrictScalars k) hf

lemma omaRankField {k R : Type u} [Field k] [CommRing R] [Algebra k R]
    [Algebra.FiniteType k R] (M : ModuleCat R) (h : CountablyGenerated M) : omaRank k M ≤ ℵ₀ := by
  classical
  let : Module k M := Module.compHom M (algebraMap k R)
  let : IsScalarTower k R M := IsScalarTower.of_algebraMap_smul fun _ _ => rfl
  have hR : Module.rank k R ≤ ℵ₀ := by
    obtain ⟨ι, hι, f, hf⟩ := Algebra.FiniteType.iff_quotient_mvPolynomial'.mp (inferInstance : Algebra.FiniteType k R)
    have h₁ := LinearMap.rank_le_of_surjective f.toLinearMap hf
    have h₂ : Module.rank k (MvPolynomial ι k) ≤ ℵ₀ := by
      have he : #(ι →₀ ℕ) = Module.rank k (MvPolynomial ι k) := by
        simpa using (MvPolynomial.basisMonomials ι k).mk_eq_rank
      rw [← he]
      exact Cardinal.mk_le_aleph0_iff.mpr inferInstance
    exact h₁.trans h₂
  obtain ⟨s, hs, hS⟩ := h
  let : Countable s := hs
  let f := Finsupp.linearCombination R (fun x : s => (x : M))
  have hf : Function.Surjective f := by
    rw [← LinearMap.range_eq_top, Finsupp.range_linearCombination, Subtype.range_coe, hS]
  have hF := LinearMap.rank_le_of_surjective (f.restrictScalars k) hf
  have hF' : Module.rank k (s →₀ R) ≤ ℵ₀ := by
    rw [rank_finsupp, Cardinal.lift_id, Cardinal.lift_id]
    exact (mul_le_mul' (Cardinal.mk_le_aleph0_iff.mpr (inferInstance : Countable s)) hR).trans_eq Cardinal.aleph0_mul_aleph0
  exact hF.trans hF'

lemma omaRankExact {k R : Type u} [Field k] [CommRing R] [Algebra k R]
    (S : ShortComplex (ModuleCat R)) (hs : S.Exact) (h₁ : omaRank k S.X₁ ≤ ℵ₀)
    (h₃ : omaRank k S.X₃ ≤ ℵ₀) : omaRank k S.X₂ ≤ ℵ₀ := by
  let (M : ModuleCat R) : Module k M := Module.compHom M (algebraMap k R)
  let (M : ModuleCat R) : IsScalarTower k R M := IsScalarTower.of_algebraMap_smul fun _ _ => rfl
  let f := S.f.hom.restrictScalars k
  let g := S.g.hom.restrictScalars k
  have hfg : LinearMap.range f = LinearMap.ker g := by
    ext x
    exact SetLike.ext_iff.mp hs.moduleCat_range_eq_ker x
  have hf : Function.Surjective f.rangeRestrict := by
    rintro ⟨x, y, rfl⟩
    exact ⟨y, rfl⟩
  change Module.rank k S.X₂ ≤ ℵ₀
  rw [← g.rank_range_add_rank_ker, ← hfg]
  exact (add_le_add ((Submodule.rank_le _).trans h₃)
    ((LinearMap.rank_le_of_surjective f.rangeRestrict hf).trans h₁)).trans_eq Cardinal.aleph0_add_aleph0

lemma omaRankFiniteSum {k R : Type u} [Field k] [CommRing R] [Algebra k R]
    (F : ModuleCat R ⥤ ModuleCat R) [F.Additive] (A : ModuleCat R)
    (h : omaRank k (F.obj A) ≤ ℵ₀) (n : ℕ) :
    omaRank k (F.obj (ModuleCat.of R (Fin n → A))) ≤ ℵ₀ := by
  let (M : ModuleCat R) : Module k M := Module.compHom M (algebraMap k R)
  let e := F.mapIso (ModuleCat.biproductIsoPi (fun _ : Fin n => A)).symm ≪≫
    F.mapBiproduct (fun _ : Fin n => A) ≪≫ ModuleCat.biproductIsoPi (fun _ : Fin n => F.obj A)
  have h' : Module.rank k (Fin n → F.obj A) ≤ ℵ₀ := by
    rw [rank_fun_eq_lift_mul]
    simpa using (mul_le_mul' (Cardinal.natCast_le_aleph0 (n := n)) h).trans_eq Cardinal.aleph0_mul_aleph0
  exact (omaRankHom (k := k) e.inv ((ModuleCat.epi_iff_surjective e.inv).mp inferInstance)).trans h'

abbrev omaTensor {R : Type u} [CommRing R] (P : CochainComplex (ModuleCat R) ℤ) (N : ModuleCat R) :=
  ((tensorRight N).mapHomologicalComplex (ComplexShape.up ℤ)).obj P

noncomputable def omaTensorFunctor {R : Type u} [CommRing R] (P : CochainComplex (ModuleCat R) ℤ) :
    ModuleCat R ⥤ CochainComplex (ModuleCat R) ℤ where
  obj := omaTensor P
  map f := ((tensoringRight (ModuleCat R)).map f).mapHomologicalComplex (ComplexShape.up ℤ) |>.app P
  map_id M := by ext i : 2; simp
  map_comp f g := by ext i : 2; simp

instance {R : Type u} [CommRing R] (P : CochainComplex (ModuleCat R) ℤ) :
    (omaTensorFunctor P).Additive where
  map_add := by
    intro X Y f g
    ext i : 1
    change (tensorLeft (P.X i)).map (f + g) = _
    rw [Functor.map_add]
    rfl

instance {R : Type u} [CommRing R] (P : CochainComplex (ModuleCat R) ℤ) :
    (omaTensorFunctor P).Linear R where
  map_smul := by
    intro X Y f r
    ext i : 1
    change (tensorLeft (P.X i)).map (r • f) = _
    rw [Functor.map_smul]
    rfl

lemma omaTensorShort {R : Type u} [CommRing R] (P : CochainComplex (ModuleCat R) ℤ)
    [∀ i, Module.Flat R (P.X i)] (S : ShortComplex (ModuleCat R)) (hs : S.ShortExact) :
    (S.map (omaTensorFunctor P)).ShortExact := by
  apply shortExact_of_degreewise_shortExact
  intro i
  have : Module.Flat R (P.X i) := inferInstance
  have : PreservesFiniteLimits (tensorLeft (P.X i)) := (Module.Flat.iff_preservesFiniteLimits_tensorLeft _).mp ‹_›
  have := hs.mono_f
  have := hs.epi_g
  exact hs.map (tensorLeft (P.X i))

noncomputable def omaUnit {R : Type u} [CommRing R] (P : CochainComplex (ModuleCat R) ℤ) :
    omaTensor P (ModuleCat.of R R) ≅ P := by
  let e : tensorRight (𝟙_ (ModuleCat R)) ≅ 𝟭 (ModuleCat R) := rightUnitorNatIso (ModuleCat R)
  exact (NatIso.mapHomologicalComplex e _).app P ≪≫ (Functor.mapHomologicalComplexIdIso _ _).app P

lemma omaRankTensor {k R : Type u} [Field k] [CommRing R] [Algebra k R] [IsNoetherianRing R]
    (P : CochainComplex (ModuleCat R) ℤ) (b : ℤ) [P.IsStrictlyLE b] [∀ i, Module.Flat R (P.X i)]
    (h : ∀ i, omaRank k (P.homology i) ≤ ℵ₀) (i : ℤ) (N : ModuleCat R) [Module.Finite R N] :
    omaRank k ((omaTensor P N).homology i) ≤ ℵ₀ := by
  classical
  let F := omaTensorFunctor P
  suffices H : ∀ j (A : ModuleCat R), Module.Finite R A → omaRank k ((F.obj A).homology j) ≤ ℵ₀ by
    exact H i N inferInstance
  intro i
  refine (measure (fun j : ℤ => (b + 1 - j).toNat)).wf.induction (C := fun j =>
    ∀ A : ModuleCat R, Module.Finite R A → omaRank k ((F.obj A).homology j) ≤ ℵ₀) i ?_
  intro j ih A hA
  by_cases hj : b < j
  · have hP := CochainComplex.isZero_of_isStrictlyLE P b j hj
    have hz : IsZero ((F.obj A).X j) := (tensorRight A).map_isZero hP
    have he : (F.obj A).ExactAt j := ShortComplex.exact_of_isZero_X₂ _ hz
    have := ModuleCat.isZero_iff_subsingleton.mp ((exactAt_iff_isZero_homology _ _).mp he)
    unfold omaRank
    simp
  · obtain ⟨n, f, hf⟩ := Module.Finite.exists_fin' R A
    let S := f.shortComplexKer
    have HS := omaTensorShort P S (LinearMap.shortExact_shortComplexKer hf)
    have hrel : (ComplexShape.up ℤ).Rel j (j + 1) := rfl
    refine omaRankExact _ (HS.homology_exact₃ j (j + 1) hrel) ?_ ?_
    · let G := homologyFunctor (ModuleCat R) (ComplexShape.up ℤ) j
      have hu := (ModuleCat.epi_iff_surjective (G.mapIso (omaUnit P)).inv).mp inferInstance
      exact omaRankFiniteSum (F ⋙ G) (ModuleCat.of R R)
        ((omaRankHom (k := k) (G.mapIso (omaUnit P)).inv hu).trans (h j)) n
    · refine ih (j + 1) ?_ (ModuleCat.of R f.ker) inferInstance
      change (b + 1 - (j + 1)).toNat < (b + 1 - j).toNat
      omega

lemma omaLiftClosed : IsAlgClosed (ULift.{u} ℂ) := by
  let e : ULift.{u} ℂ ≃+* ℂ := ULift.ringEquiv
  refine ⟨fun p => ?_⟩
  have hs := (IsAlgClosed.splits (p.map e.toRingHom)).map e.symm.toRingHom
  simpa [Polynomial.map_map] using hs

lemma omaLiftUncountable : Uncountable (ULift.{u} ℂ) := by
  refine ⟨fun h => ?_⟩
  have := h
  let f : ℝ → ULift.{u} ℂ := fun x => ULift.up (x : ℂ)
  have hf : Function.Injective f := fun _ _ eq => Complex.ofReal_injective (congrArg ULift.down eq)
  exact not_countable hf.countable

lemma omaResolvent {k V : Type u} [Field k] [IsAlgClosed k] [Uncountable k]
    [AddCommGroup V] [Module k V] (hV : Module.rank k V ≤ ℵ₀)
    (T : Module.End k V) (hT : ∀ a : k, Function.Bijective (T - a • (LinearMap.id : V →ₗ[k] V))) : Subsingleton V := by
  classical
  refine ⟨fun x y => sub_eq_zero.mp ?_⟩
  by_contra hz
  let v := x - y
  choose w hw using fun a : k => (hT a).surjective v
  have hwa (a : k) : T (w a) = v + a • w a := by
    have h := hw a
    change T (w a) - a • w a = v at h
    exact sub_eq_iff_eq_add.mp h
  have hne (a : k) : w a ≠ 0 := by
    intro h
    exact hz (by simpa [h] using (hw a).symm)
  let W : Submodule k V := Submodule.span k (Set.range w)
  by_cases hv : v ∈ W
  · obtain ⟨s, hs, hvs⟩ := Submodule.mem_span_finite_of_mem_span hv
    let U : Submodule k V := Submodule.span k (↑s : Set V)
    have hTU (z : V) (hz' : z ∈ U) : T z ∈ U := by
      induction hz' using Submodule.span_induction with
      | mem z hz' =>
        obtain ⟨a, ha⟩ := hs hz'
        rw [← ha, hwa]
        exact U.add_mem hvs (U.smul_mem _ (Submodule.subset_span (ha ▸ hz')))
      | zero => simp
      | add a b ha hb h₁ h₂ => simpa using U.add_mem h₁ h₂
      | smul a z hz' h₁ => simpa using U.smul_mem a h₁
    have : Module.Finite k U := Module.Finite.span_finset k s
    have : Nontrivial U := ⟨⟨⟨v, hvs⟩, 0, fun he => hz (congrArg Subtype.val he)⟩⟩
    obtain ⟨a, ha⟩ := Module.End.exists_eigenvalue (T.restrict hTU)
    obtain ⟨z, hza⟩ := ha.exists_hasEigenvector
    apply (Module.End.hasEigenvector_iff.mp hza).2
    apply Subtype.ext
    apply (hT a).injective
    change T (z : V) - a • (z : V) = T 0 - a • (0 : V)
    rw [show T (z : V) = a • (z : V) from congrArg Subtype.val hza.apply_eq_smul]
    simp
  · have hv' : W.mkQ v ≠ 0 := by simpa using hv
    obtain ⟨l, hl⟩ := Module.Projective.exists_dual_eq_one k hv'
    let T' : Module.End k V := T - ((l.comp W.mkQ).smulRight v).comp T
    have hE (a : k) : T'.HasEigenvector a (w a) := by
      refine Module.End.hasEigenvector_iff.mpr ⟨Module.End.mem_eigenspace_iff.mpr ?_, hne a⟩
      have hmem : w a ∈ W := Submodule.subset_span (Set.mem_range_self a)
      have hwq : W.mkQ (w a) = 0 := by simpa using hmem
      change T (w a) - l (W.mkQ (T (w a))) • v = a • w a
      rw [hwa, map_add, map_smul, hwq, smul_zero, add_zero, hl, one_smul]
      abel
    have hli := T'.eigenvectors_linearIndependent' id Function.injective_id w hE
    have hc : #k ≤ ℵ₀ := (hli.cardinal_le_rank).trans hV
    exact not_countable (Cardinal.mk_le_aleph0_iff.mp hc : Countable k)

abbrev omaQuot {R : Type u} [CommRing R] (I : Ideal R) := ModuleCat.of R (R ⧸ I)

lemma omaColon {R : Type u} [CommRing R] (I : Ideal R) (r : R) :
    ∃ (J : Ideal R) (_ : I ≤ J) (f : omaQuot J ⟶ omaQuot I) (g : omaQuot I ⟶ omaQuot (I ⊔ Ideal.span {r})),
      ∃ hfg : f ≫ g = 0, (ShortComplex.mk f g hfg).ShortExact ∧
        ∀ x : R, f (Ideal.Quotient.mk J x) = Ideal.Quotient.mk I (r * x) := by
  let μ : R →ₗ[R] R ⧸ I := r • I.mkQ
  let J : Ideal R := LinearMap.ker μ
  have hJ (x : R) : x ∈ J ↔ r * x ∈ I := by
    change (r • I.mkQ x = 0) ↔ _
    rw [← map_smul]
    exact Submodule.Quotient.mk_eq_zero _
  have hIJ : I ≤ J := fun x hx => (hJ x).mpr (I.mul_mem_left r hx)
  let f : omaQuot J ⟶ omaQuot I := ModuleCat.ofHom (J.liftQ μ le_rfl)
  let K := I ⊔ Ideal.span {r}
  let g : omaQuot I ⟶ omaQuot K := ModuleCat.ofHom (Submodule.factor (show I ≤ K from le_sup_left))
  have hf (x : R) : f (Ideal.Quotient.mk J x) = Ideal.Quotient.mk I (r * x) := by
    change r • I.mkQ x = I.mkQ (r * x)
    exact (map_smul I.mkQ r x).symm
  have hg (x : R) : g (Ideal.Quotient.mk I x) = Ideal.Quotient.mk K x := rfl
  have hfg : f ≫ g = 0 := by
    ext1
    apply LinearMap.ext
    intro z
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective z
    change g (f (Ideal.Quotient.mk J x)) = 0
    rw [hf, hg, Ideal.Quotient.eq_zero_iff_mem]
    exact K.mul_mem_right x ((show Ideal.span {r} ≤ K from le_sup_right) (Ideal.subset_span (by simp)))
  refine ⟨J, hIJ, f, g, hfg, ModuleCat.shortComplex_shortExact _ ?_ ?_ ?_, hf⟩
  · intro z
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective z
    change g (Ideal.Quotient.mk I x) = 0 ↔ _
    rw [hg, Ideal.Quotient.eq_zero_iff_mem]
    constructor
    · intro hx
      obtain ⟨a, ha, b, hb, hab⟩ := Submodule.mem_sup.mp hx
      obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton.mp hb
      refine ⟨Ideal.Quotient.mk J c, ?_⟩
      change f (Ideal.Quotient.mk J c) = _
      rw [hf, ← hab, map_add, Ideal.Quotient.eq_zero_iff_mem.mpr ha, zero_add]
    · rintro ⟨y, hy⟩
      change f y = _ at hy
      rw [← Ideal.Quotient.eq_zero_iff_mem, ← hg, ← hy]
      exact congrArg (fun t : omaQuot J ⟶ omaQuot K => t y) hfg
  · change Function.Injective (J.liftQ μ le_rfl)
    exact LinearMap.ker_eq_bot.mp (Submodule.ker_liftQ_eq_bot J μ le_rfl le_rfl)
  · intro z
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective z
    exact ⟨Ideal.Quotient.mk I x, hg x⟩

lemma omaHomologySmul {R : Type u} [CommRing R] (L : CochainComplex (ModuleCat R) ℤ)
    (s : R) (i : ℤ) : homologyMap (s • 𝟙 L) i = s • 𝟙 (L.homology i) := by
  have hc : cyclesMap (s • 𝟙 L) i = s • 𝟙 (L.cycles i) := by
    rw [← cancel_mono (L.iCycles i), cyclesMap_i, smul_f_apply]
    simp [Linear.smul_comp, Linear.comp_smul]
  rw [← cancel_epi (L.homologyπ i), homologyπ_naturality, hc]
  simp [Linear.smul_comp, Linear.comp_smul]

lemma omaDetect {k R : Type u} [Field k] [CommRing R] [Algebra k R] [IsNoetherianRing R]
    (F : ModuleCat R ⥤ CochainComplex (ModuleCat R) ℤ) [F.Additive] [F.Linear R]
    (hS : ∀ S : ShortComplex (ModuleCat R), S.ShortExact → (S.map F).ShortExact)
    (hF : ∀ m : Ideal R, m.IsMaximal → ∀ i, (F.obj (omaQuot m)).ExactAt i)
    (hD : ∀ (I : Ideal R) (i : ℤ), let V := (F.obj (omaQuot I)).homology i
      ∀ r : R, (∀ a : k, Function.Bijective (fun v : V => (r - algebraMap k R a) • v)) → Subsingleton V) :
    ∀ I : Ideal R, ∀ i, (F.obj (omaQuot I)).ExactAt i := by
  classical
  intro I
  refine (IsNoetherian.wf (inferInstance : IsNoetherian R R)).induction
    (C := fun I : Ideal R => ∀ i, (F.obj (omaQuot I)).ExactAt i) I ?_
  intro I ih
  by_cases ht : I = ⊤
  · subst I
    intro i
    have hz : IsZero (omaQuot (⊤ : Ideal R)) := ModuleCat.isZero_iff_subsingleton.mpr inferInstance
    have hz' := F.map_isZero hz
    exact ShortComplex.exact_of_isZero_X₂ _ ((eval (ModuleCat R) (ComplexShape.up ℤ) i).map_isZero hz')
  by_cases hm : Ideal.IsMaximal I
  · exact hF I hm
  obtain ⟨m, hmax, him⟩ := Ideal.exists_le_maximal I ht
  obtain ⟨r, hrm, hri⟩ := SetLike.exists_of_lt (lt_of_le_of_ne him (fun eq => hm (eq ▸ hmax)))
  have h (s : R) (hs : s ∉ I) (i : ℤ) : IsIso ((homologyFunctor (ModuleCat R) (ComplexShape.up ℤ) i).map
    (F.map (s • 𝟙 (omaQuot I)))) := by
    obtain ⟨J, hIJ, f, g, hfg, he, hfa⟩ := omaColon I s
    have HH := hS _ he
    have hK : I < I ⊔ Ideal.span {s} := lt_of_le_of_ne le_sup_left (fun e => by
      apply hs
      rw [e]
      exact (show Ideal.span {s} ≤ I ⊔ Ideal.span {s} from le_sup_right) (Ideal.subset_span (by simp)))
    have hZero (j : ℤ) : IsZero ((F.obj (omaQuot (I ⊔ Ideal.span {s}))).homology j) :=
      (exactAt_iff_isZero_homology _ _).mp (ih _ hK j)
    by_cases hIJ' : I = J
    · subst J
      have hfe : f = s • 𝟙 (omaQuot I) := by
        ext1
        apply LinearMap.ext
        intro z
        obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective z
        exact (hfa x).trans (map_smul I.mkQ s x)
      rw [← hfe]
      change IsIso (homologyMap (F.map f) i)
      have hE : Epi (homologyMap (F.map f) i) := (HH.homology_exact₂ i).epi_f ((hZero i).eq_of_tgt _ _)
      have hrel : (ComplexShape.up ℤ).Rel (i - 1) i := by change i - 1 + 1 = i; omega
      have hM : Mono (homologyMap (F.map f) i) :=
        (HH.homology_exact₁ (i - 1) i hrel).mono_g ((hZero (i - 1)).eq_of_src _ _)
      exact isIso_of_mono_of_epi _
    · have hJ := ih J (lt_of_le_of_ne hIJ hIJ')
      have hI := HH.acyclic_X₂ hJ (fun j => (exactAt_iff_isZero_homology _ _).mpr (hZero j))
      exact (hI i).isZero_homology.isIso (hI i).isZero_homology _
  intro i
  let V := (F.obj (omaQuot I)).homology i
  have hrr (a : k) : r - algebraMap k R a ∉ I := by
    intro ha
    have ham : algebraMap k R a ∈ m := by simpa using m.sub_mem hrm (him ha)
    have ha0 : a = 0 := by
      by_contra hn
      apply hmax.ne_top
      exact Ideal.eq_top_of_isUnit_mem m ham ((isUnit_iff_ne_zero.mpr hn).map (algebraMap k R))
    apply hri
    simpa [ha0] using ha
  apply (exactAt_iff_isZero_homology _ _).mpr
  apply ModuleCat.isZero_iff_subsingleton.mpr
  apply hD I i r
  intro a
  let s := r - algebraMap k R a
  have hIso := h s (hrr a) i
  change IsIso (homologyMap (F.map (s • 𝟙 (omaQuot I))) i) at hIso
  rw [Functor.map_smul, F.map_id, omaHomologySmul] at hIso
  let f : V ⟶ V := s • 𝟙 V
  have : IsIso f := hIso
  exact ⟨(ModuleCat.mono_iff_injective f).mp inferInstance,
    (ModuleCat.epi_iff_surjective f).mp inferInstance⟩

lemma omaCompare {R : Type u} [CommRing R] {P Q K : CochainComplex (ModuleCat R) ℤ}
    (p : P ⟶ K) (q : Q ⟶ K) [QuasiIso p] [QuasiIso q] [P.IsKProjective] [Q.IsKProjective] (N : ModuleCat R) :
    Nonempty (HomotopyEquiv (omaTensor P N) (omaTensor Q N)) := by
  let := HasDerivedCategory.standard (ModuleCat R)
  let F := HomotopyCategory.quotient (ModuleCat R) (ComplexShape.up ℤ)
  have h (L : CochainComplex (ModuleCat R) ℤ) (r : L ⟶ K) [QuasiIso r] : IsIso (DerivedCategory.Qh.map (F.map r)) := by
    exact (NatIso.isIso_map_iff (DerivedCategory.quotientCompQhIso (ModuleCat R)) r).mpr inferInstance
  have := h P p
  have := h Q q
  let e := asIso (DerivedCategory.Qh.map (F.map p)) ≪≫ (asIso (DerivedCategory.Qh.map (F.map q))).symm
  obtain ⟨f, hf⟩ := (CochainComplex.IsKProjective.Qh_map_bijective P (F.obj Q)).surjective e.hom
  obtain ⟨g, hg⟩ := (CochainComplex.IsKProjective.Qh_map_bijective Q (F.obj P)).surjective e.inv
  let eq : F.obj P ≅ F.obj Q := ⟨f, g, by
      apply (CochainComplex.IsKProjective.Qh_map_bijective P (F.obj P)).injective
      rw [Functor.map_comp, DerivedCategory.Qh.map_id, hf, hg, Iso.hom_inv_id], by
      apply (CochainComplex.IsKProjective.Qh_map_bijective Q (F.obj Q)).injective
      rw [Functor.map_comp, DerivedCategory.Qh.map_id, hf, hg, Iso.inv_hom_id]⟩
  let G := tensorRight N
  exact ⟨HomotopyCategory.homotopyEquivOfIso (((G.mapHomotopyCategoryFactors _).app P).symm ≪≫
    (G.mapHomotopyCategory _).mapIso eq ≪≫ (G.mapHomotopyCategoryFactors _).app Q)⟩

lemma omaGeometry (n : ℕ) (U : (AffineSpace (ULift.{u} (Fin n)) (Spec (CommRingCat.of (ULift.{u} ℂ)))).Opens)
    (hU : IsAffineOpen U) : ∃ a : Algebra (ULift.{u} ℂ) ((AffineSpace (ULift.{u} (Fin n))
      (Spec (CommRingCat.of (ULift.{u} ℂ)))).presheaf.obj (Opposite.op U)),
      @Algebra.FiniteType _ _ _ _ a := by
  let k := ULift.{u} ℂ
  let X := AffineSpace (ULift.{u} (Fin n)) (Spec (CommRingCat.of k))
  let R := X.presheaf.obj (Opposite.op U)
  let f : X ⟶ Spec (CommRingCat.of k) := X ↘ Spec (CommRingCat.of k)
  let g : CommRingCat.of k ⟶ R := (Scheme.ΓSpecIso (CommRingCat.of k)).inv ≫
    f.appLE ⊤ U (by simp)
  let : Algebra k R := g.hom.toAlgebra
  refine ⟨inferInstance, (RingHom.finiteType_algebraMap (A := k) (B := R)).mp ?_⟩
  apply (f.finiteType_appLE (isAffineOpen_top _) hU (by simp)).comp
  exact RingHom.FiniteType.of_surjective _ (Scheme.ΓSpecIso (CommRingCat.of k)).symm.commRingCatIsoToRingEquiv.surjective

lemma omaSingle {R : Type u} [CommRing R] (M : ModuleCat R) (hM : CountablyGenerated M) :
    ∀ i : ℤ, CountablyGenerated (((CochainComplex.singleFunctor (ModuleCat R) 0).obj M).homology i) := by
  intro i
  change CountablyGenerated (((single (ModuleCat R) (ComplexShape.up ℤ) 0).obj M).homology i)
  by_cases hi : i = 0
  · subst i
    let e := (HomologicalComplex.singleObjHomologySelfIso (ComplexShape.up ℤ) 0 M).symm
    obtain ⟨s, hs, hst⟩ := hM
    refine ⟨e.hom.hom '' s, hs.image _, ?_⟩
    rw [← Submodule.map_span, hst, Submodule.map_top, LinearMap.range_eq_top]
    exact (ModuleCat.epi_iff_surjective e.hom).mp inferInstance
  · refine ⟨∅, Set.countable_empty, ?_⟩
    have hz := HomologicalComplex.isZero_single_obj_homology (ComplexShape.up ℤ) 0 M i hi
    have := ModuleCat.isZero_iff_subsingleton.mp hz
    exact Subsingleton.elim _ _

lemma omaReplacement {R : Type u} [CommRing R] (K : CochainComplex (ModuleCat R) ℤ)
    (hr : ∀ (P : CochainComplex (ModuleCat R) ℤ) (b : ℤ) [P.IsStrictlyLE b] [∀ i, Module.Flat R (P.X i)],
        (∀ i, CountablyGenerated (P.homology i)) →
        (∀ m : Ideal R, m.IsMaximal → ∀ i, (omaTensor P (omaQuot m)).ExactAt i) → ∀ i, P.ExactAt i)
    (h : ∀ i, CountablyGenerated (K.homology i))
    (hF : ∀ m : Ideal R, m.IsMaximal → DerivedFiberVanishes K m) : ∀ i, K.ExactAt i := by
  by_cases hR : (1 : R) = 0
  · intro i
    have H : Subsingleton (K.X i) := ⟨fun x y => by
      have z (v : K.X i) : v = 0 := by rw [← one_smul R v, hR, zero_smul]
      rw [z x, z y]⟩
    exact ShortComplex.exact_of_isZero_X₂ _ (ModuleCat.isZero_iff_subsingleton.mpr H)
  · obtain ⟨m, hm, _⟩ := Ideal.exists_le_maximal (⊥ : Ideal R) (by
      intro eq
      apply hR
      exact Ideal.mem_bot.mp (eq.symm ▸ (show (1 : R) ∈ (⊤ : Ideal R) from Submodule.mem_top)))
    obtain ⟨P, p, b, hp, hb, hpr, _⟩ := hF m hm
    have : QuasiIso p := hp
    have : P.IsStrictlyLE b := hb
    have hproj (i : ℤ) : Projective (P.X i) := by
      have := hpr i
      infer_instance
    have : P.IsKProjective := CochainComplex.isKProjective_of_projective P b
    have (i : ℤ) : Module.Flat R (P.X i) := by
      have := hpr i
      infer_instance
    have hP (i : ℤ) : CountablyGenerated (P.homology i) := by
      let e := (isoOfQuasiIsoAt p i).symm
      obtain ⟨s, hs, hst⟩ := h i
      refine ⟨e.hom.hom '' s, hs.image _, ?_⟩
      rw [← Submodule.map_span, hst, Submodule.map_top, LinearMap.range_eq_top]
      exact (ModuleCat.epi_iff_surjective e.hom).mp inferInstance
    have hPF (m' : Ideal R) (hm' : m'.IsMaximal) (i : ℤ) : (omaTensor P (omaQuot m')).ExactAt i := by
      obtain ⟨Q, q, c, hq, hc, hqr, he⟩ := hF m' hm'
      have : QuasiIso q := hq
      have : Q.IsStrictlyLE c := hc
      have (j : ℤ) : Projective (Q.X j) := by
        have := hqr j
        infer_instance
      have : Q.IsKProjective := CochainComplex.isKProjective_of_projective Q c
      obtain ⟨e⟩ := omaCompare p q (omaQuot m')
      exact (exactAt_iff_of_quasiIsoAt e.hom i).mpr (he i)
    intro i
    exact (exactAt_iff_of_quasiIsoAt p i).mp (hr P b hP hPF i)

lemma omaCriterion {k R : Type u} [Field k] [IsAlgClosed k] [Uncountable k] [CommRing R] [Algebra k R]
    [Algebra.FiniteType k R] (K : CochainComplex (ModuleCat R) ℤ)
    (h : ∀ i, CountablyGenerated (K.homology i))
    (hF : ∀ m : Ideal R, m.IsMaximal → DerivedFiberVanishes K m) : ∀ i, K.ExactAt i := by
  have : IsNoetherianRing R := Algebra.FiniteType.isNoetherianRing k R
  refine omaReplacement K ?_ h hF
  intro P b hb hflat hP hf i
  have H := omaDetect (k := k) (omaTensorFunctor P) (omaTensorShort P) hf (by
    intro I j V r hr
    let : Module k V := Module.compHom V (algebraMap k R)
    let : IsScalarTower k R V := IsScalarTower.of_algebraMap_smul fun _ _ => rfl
    have hV := omaRankTensor P b (fun j => omaRankField (k := k) _ (hP j)) j (omaQuot I)
    let T := ((LinearMap.lsmul R V) r).restrictScalars k
    refine omaResolvent (V := (↑V : Type u)) (k := k) hV T ?_
    intro a
    change Function.Bijective (fun v : V => r • v - algebraMap k R a • v)
    simpa only [sub_smul] using hr a) ⊥ i
  let e := (Submodule.quotEquivOfEqBot (⊥ : Submodule R R) rfl).toModuleIso
  exact (H.of_iso ((omaTensorFunctor P).mapIso e)).of_iso (omaUnit P)

theorem OMA.solution : type_of% @OMA.S_mo_403570.main := by
  intro n X U hU R
  obtain ⟨a, ha⟩ := omaGeometry n U hU
  let k := ULift ℂ
  let : Algebra k R := a
  have : Algebra.FiniteType k R := ha
  have : IsAlgClosed k := omaLiftClosed
  have : Uncountable k := omaLiftUncountable
  constructor
  · intro M hM hF
    let K := (CochainComplex.singleFunctor (ModuleCat R) 0).obj M
    have h := (omaCriterion (k := k) K (omaSingle M hM) hF 0).isZero_homology
    exact h.of_iso (HomologicalComplex.singleObjHomologySelfIso (ComplexShape.up ℤ) 0 M).symm
  · intro K _ hK hF
    exact omaCriterion (k := k) K hK hF
