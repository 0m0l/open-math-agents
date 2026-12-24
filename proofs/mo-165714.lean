import OMAStatements.S_mo_165714

open OMA.S_mo_165714 CategoryTheory CategoryTheory.Limits TensorProduct
open HomologicalComplex

namespace OMA.P_mo_165714

universe u

abbrev R := ULift.{u} (ZMod 4)
abbrev M := ModuleCat.of R.{u}ᵐᵒᵖ R.{u}ᵐᵒᵖ

def ev (N : ModuleCat.{u} R.{u}) : balancedTensor M.{u} N →ₗ[ℤ] N :=
  (balancing M.{u} N).liftQ
    (TensorProduct.lift (LinearMap.mk₂ ℤ (fun (m : R.{u}ᵐᵒᵖ) (n : N) => m.unop • n)
      (by intros; exact add_smul _ _ _)
      (by intros; simp [← smul_assoc, mul_comm])
      (by intros; exact smul_add _ _ _)
      (by intros; exact smul_comm _ _ _)))
    (by
      apply Submodule.span_le.mpr
      rintro _ ⟨a, m, n, rfl⟩
      erw [LinearMap.mem_ker, map_sub, TensorProduct.lift.tmul, TensorProduct.lift.tmul]
      change (m.unop * a) • n - m.unop • (a • n) = 0
      rw [mul_smul, sub_self])

lemma ev_spec (N : ModuleCat.{u} R.{u}) (m : R.{u}ᵐᵒᵖ) (n : N) :
    ev N ((balancing M.{u} N).mkQ (m ⊗ₜ[ℤ] n)) = m.unop • n := rfl

def ins (N : ModuleCat.{u} R.{u}) : N →ₗ[ℤ] balancedTensor M.{u} N :=
  (balancing M.{u} N).mkQ.comp ((TensorProduct.mk ℤ _ _) 1)

lemma ev_inj (N : ModuleCat.{u} R.{u}) : Function.Injective (ev N) := by
  have h : (ins N).comp (ev N) = LinearMap.id := by
    apply Submodule.linearMap_qext
    apply TensorProduct.ext'
    intro m n
    change (balancing M.{u} N).mkQ (1 ⊗ₜ[ℤ] (m.unop • n)) =
      (balancing M.{u} N).mkQ (m ⊗ₜ[ℤ] n)
    symm
    rw [← sub_eq_zero, ← map_sub]
    apply (Submodule.Quotient.mk_eq_zero _).2
    exact Submodule.subset_span ⟨m.unop, 1, n, by simp⟩
  intro x y hxy
  simpa only [← LinearMap.comp_apply, h, LinearMap.id_apply] using congrArg (ins N) hxy

lemma reg_flat : RightFlat M.{u} := by
  intro N N' g hg x y hxy
  apply ev_inj
  apply hg
  have h : (ev N').comp (balancedMap (𝟙 M) g) = (g.hom.restrictScalars ℤ).comp (ev N) := by
    apply Submodule.linearMap_qext
    apply TensorProduct.ext'
    intro m n
    change m.unop • g.hom n = g.hom (m.unop • n)
    rw [map_smul]
  change balancedMap (𝟙 M) g x = balancedMap (𝟙 M) g y at hxy
  have e : ((ev N').comp (balancedMap (𝟙 M) g)) x =
      ((ev N').comp (balancedMap (𝟙 M) g)) y := congrArg (ev N') hxy
  rw [h] at e
  exact e

def A : ChainComplex (ModuleCat.{u} R.{u}ᵐᵒᵖ) ℤ where
  X _ := M
  d i j := if j + 1 = i then 2 • 𝟙 M else 0
  shape i j h := if_neg h
  d_comp_d' i j k _ _ := by
    split_ifs <;> try simp
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    change (2 : ℕ) • ((2 : ℕ) • x) = 0
    apply MulOpposite.unop_injective
    apply ULift.ext
    have hh : ∀ x : ZMod 4, (2 : ℕ) • ((2 : ℕ) • x) = 0 := by decide +kernel
    exact hh _

lemma A_exact (i : ℤ) : IsZero (A.{u}.homology i) := by
  rw [← exactAt_iff_isZero_homology, exactAt_iff' A.{u} (i+1) i (i-1) (ChainComplex.prev ℤ i) (ChainComplex.next ℤ i),
      ShortComplex.moduleCat_exact_iff_range_eq_ker]
  ext x
  change (∃ y : R.{u}ᵐᵒᵖ, (A.{u}.d (i+1) i) y = x) ↔ (A.{u}.d i (i-1)) x = 0
  simp only [A, if_pos rfl, if_pos (show i - 1 + 1 = i by omega)]
  change (∃ y : R.{u}ᵐᵒᵖ, (2 : ℕ) • y = x) ↔ (2 : ℕ) • x = 0
  have hh : ∀ x : ZMod 4, (∃ y : ZMod 4, (2 : ℕ) • y = x) ↔ (2 : ℕ) • x = 0 := by decide +kernel
  constructor
  · rintro ⟨y,hy⟩
    apply MulOpposite.unop_injective
    apply ULift.ext
    exact (hh x.unop.down).mp ⟨y.unop.down, congrArg (fun z : R.{u}ᵐᵒᵖ => z.unop.down) hy⟩
  · intro hx
    obtain ⟨y,hy⟩ := (hh x.unop.down).mpr (congrArg (fun z : R.{u}ᵐᵒᵖ => z.unop.down) hx)
    refine ⟨MulOpposite.op ⟨y⟩, ?_⟩
    apply MulOpposite.unop_injective
    apply ULift.ext
    exact hy

abbrev K := ULift.{u} (ZMod 2)

instance : Module R.{u} K.{u} := Module.compHom K.{u}
  (ULift.ringEquiv.symm.toRingHom.comp ((ZMod.castHom (by decide) (ZMod 2)).comp ULift.ringEquiv.toRingHom))

abbrev N := ModuleCat.of R.{u} K.{u}

def C : ChainComplex (ModuleCat.{u} R.{u}) ℤ where
  X _ := N
  d _ _ := 0
  shape _ _ _ := rfl
  d_comp_d' _ _ _ _ _ := by simp

lemma map_two : balancedMap (2 • 𝟙 M.{u}) (𝟙 N.{u}) = 0 := by
  apply Submodule.linearMap_qext
  apply TensorProduct.ext'
  intro m n
  apply ev_inj N
  change ((2 : ℕ) • m).unop • n = 0
  rw [two_nsmul, MulOpposite.unop_add, add_smul]
  change (m.unop • n : K.{u}) + m.unop • n = 0
  apply ULift.ext
  have hh : ∀ z : ZMod 2, z + z = 0 := by decide +kernel
  exact hh _

abbrev F := balancedTensorFunctor (R := R.{u})
abbrev c := ComplexShape.down ℤ
noncomputable abbrev T := tensorComplex A.{u} C.{u}

lemma Td (i j : ℤ) : T.{u}.d i j = 0 := by
  apply mapBifunctor.hom_ext
  intro s t h
  rw [comp_zero, mapBifunctor.d_eq, Preadditive.comp_add, mapBifunctor.ι_D₁, mapBifunctor.ι_D₂]
  rw [mapBifunctor.d₁_eq' A.{u} C.{u} F.{u} c (i₁ := s) (i₁' := s-1) (by change s-1+1=s; omega) t j,
      mapBifunctor.d₂_eq' A.{u} C.{u} F.{u} c s (i₂ := t) (i₂' := t-1) (by change t-1+1=t; omega) j]
  have h₁ : (F.{u}.map (A.{u}.d s (s-1))).app (C.{u}.X t) = 0 := by
    change ModuleCat.ofHom (balancedMap (A.d s (s-1)) (𝟙 N)) = 0
    simp only [A, if_pos (show s-1+1=s by omega), map_two]
    rfl
  have h₂ : (F.{u}.obj (A.{u}.X s)).map (C.{u}.d t (t-1)) = 0 := by
    change (F.{u}.obj (A.{u}.X s)).map (0 : C.{u}.X t ⟶ C.{u}.X (t-1)) = 0
    exact Functor.map_zero _ _ _
  rw [h₁, h₂]
  simp only [zero_comp, smul_zero, add_zero]

lemma nonzero_homology : ¬ IsZero (T.{u}.homology 0) := by
  rw [← exactAt_iff_isZero_homology, exactAt_iff, ShortComplex.moduleCat_exact_iff]
  intro h
  let f : T.{u}.X 0 ⟶ ModuleCat.of ℤ K.{u} :=
    mapBifunctorDesc (fun _ _ _ => ModuleCat.ofHom (ev N))
  let g := ιMapBifunctor A.{u} C F c 0 0 0 rfl
  let x : ((F.{u}.obj (A.{u}.X 0)).obj (C.{u}.X 0)) := (balancing M N).mkQ (1 ⊗ₜ[ℤ] 1)
  obtain ⟨y,hy⟩ := h (g x) (by
    change T.d 0 _ (g x) = 0
    rw [Td]
    rfl)
  change T.d _ 0 y = g x at hy
  rw [Td] at hy
  have hr : g ≫ f = ModuleCat.ofHom (ev N) := by
    apply ι_mapBifunctorDesc
  have hf : (g ≫ f) x = 0 := by
    change f (g x) = 0
    rw [← hy]
    change f.hom 0 = 0
    exact map_zero f.hom
  rw [hr] at hf
  change (1 : K.{u}) = 0 at hf
  exact one_ne_zero hf

lemma all_pages_zero {E : HomologySpectralSequence.{u}}
    (h : ∀ b, IsZero ((E.page 2).X b)) (P : PageRepresentatives E) (b : Bidegree) :
    IsZero (P.limit b) := by
  haveI := ModuleCat.subsingleton_of_isZero (h b)
  apply ModuleCat.isZero_iff_subsingleton.mpr
  let Z := ⨅ r, P.cycles r b
  letI : Module ℤ Z := Z.module
  let W : Submodule ℤ Z := (⨆ r, P.boundaries r b).comap Z.subtype
  change Subsingleton (Z ⧸ W)
  constructor
  intro x y
  obtain ⟨x,rfl⟩ := Submodule.Quotient.mk_surjective W x
  obtain ⟨y,rfl⟩ := Submodule.Quotient.mk_surjective W y
  exact congrArg Submodule.Quotient.mk (Subtype.ext (Subsingleton.elim _ _))

lemma filt_zero {H : ModuleCat.{u} ℤ} (G : ℤ → Submodule ℤ H) (hm : Monotone G)
    (hb : ∃ l u, G l = ⊥ ∧ G u = ⊤)
    (hs : ∀ p, IsZero (subquotient (G p) (G (p-1)))) : IsZero H := by
  have he : ∀ p : ℤ, G p = G (p-1) := by
    intro p
    apply le_antisymm _ (hm (by omega))
    intro x hx
    letI : Module ℤ (G p) := (G p).module
    haveI := ModuleCat.subsingleton_of_isZero (hs p)
    have hz : (Submodule.Quotient.mk ⟨x, hx⟩ : (G p) ⧸ (G (p-1)).comap (G p).subtype) = 0 :=
      Subsingleton.elim _ _
    exact (Submodule.Quotient.mk_eq_zero ((G (p-1)).comap (G p).subtype)).mp hz
  obtain ⟨l,u,hl,hu⟩ := hb
  have step : ∀ k : ℕ, G (l + k) = ⊥ := by
    intro k
    induction k with
    | zero => simpa using hl
    | succ k ih =>
      rw [he]
      convert ih using 2 <;> omega
  have htop : G (max l u) = ⊤ := top_unique (hu ▸ hm (le_max_right l u))
  have hbot : G (max l u) = ⊥ := by
    convert step (max l u - l).toNat using 2
    omega
  haveI : Subsingleton H := (Submodule.subsingleton_iff ℤ).1
    (subsingleton_iff_bot_eq_top.1 (hbot.symm.trans htop))
  exact ModuleCat.isZero_of_subsingleton _

end OMA.P_mo_165714

open OMA.P_mo_165714

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_165714.main) := by
  intro h
  obtain ⟨E, hneg, hpage, P, G, hm, hb, hs⟩ := h R A C (fun _ => reg_flat)
  have hE : ∀ b : Bidegree, IsZero ((E.page 2).X b) := by
    rintro ⟨p,q⟩
    by_cases hp : p < 0
    · exact hneg 2 (by omega) p q hp
    · have hp' : (p.toNat : ℤ) = p := by omega
      rw [← hp']
      obtain ⟨e⟩ := hpage p.toNat q
      apply IsZero.of_iso _ e
      unfold torDiagonal
      apply (coproductIsCoproduct _).isZero_pt
      apply Functor.isZero
      intro st
      change IsZero (tor p.toNat (A.homology st.as.val.1) (C.homology st.as.val.2))
      apply IsZero.of_iso _ ((projectiveResolution _).isoLeftDerivedObj (balancedTensorRight _) _)
      apply ShortComplex.isZero_homology_of_isZero_X₂
      exact (F.map_isZero (A_exact _)).obj _
  apply nonzero_homology
  apply filt_zero (G 0) (hm 0) (hb 0)
  intro p
  obtain ⟨e⟩ := hs p (-p)
  have he := all_pages_zero hE P (p,-p)
  have he' := he.of_iso e.symm
  rw [show p + -p = 0 by omega] at he'
  exact he'
