import OMAStatements.S_mo_265666

/-!
Disproof of `OMA.S_mo_265666.main` via `OMA.disproof`.
Suppose the mixed model structure were cofibrantly generated with fibrations `= (ofHoms J).rlp`
for some small family `J : ∀ j : ι, X₂ j ⟶ Y₂ j`. Let `Y₀ := Set (ℕ ⊕ Σ j, Y₂ j)`, equip
`Y := Y₀ ⊕ Unit` with co-`<#Y₀` neighborhoods of `inr ()`, form the cone `X = (Y × I)/(Y × {0})`
with quotient topology `τ_B`, and let `τ_E` be the topology agreeing with `τ_B` on sets of
size `< #Y₀`. Then `id : (X, τ_E) ⟶ (X, τ_B)` has RLP wrt every `J j`, hence must be a Hurewicz
fibration; yet lifting the cone contraction `(X, τ_B) × I → (X, τ_B)` forces `τ_E = τ_B`,
contradicting that `π(Y₀ × {1})` is `τ_E`-closed but not `τ_B`-closed.
-/

namespace OMA.P_mo_265666

open CategoryTheory HomotopicalAlgebra Cardinal
open scoped unitInterval Topology

private def topOf (α : Type) (t : TopologicalSpace α) : TopCat.{0} := @TopCat.of α t

private def topHom {α β : Type} (tα : TopologicalSpace α) (tβ : TopologicalSpace β)
    (f : α → β) (hf : @Continuous α β tα tβ f) : topOf α tα ⟶ topOf β tβ :=
  @TopCat.ofHom α β tα tβ (@ContinuousMap.mk α β tα tβ f hf)

private lemma cont_comp {α β γ : Type} (tα : TopologicalSpace α) (tβ : TopologicalSpace β)
    (tγ : TopologicalSpace γ) {g : β → γ} {f : α → β} (hg : @Continuous β γ tβ tγ g)
    (hf : @Continuous α β tα tβ f) : @Continuous α γ tα tγ (g ∘ f) := hg.comp hf

private lemma cont_prod_const {α β : Type} (tα : TopologicalSpace α) [tβ : TopologicalSpace β]
    (b : β) : @Continuous α (α × β) tα (@instTopologicalSpaceProd α β tα tβ) (fun a => (a, b)) :=
  continuous_id.prodMk continuous_const

private lemma isOpen_preimage_top {α β : Type} (tα : TopologicalSpace α) (tβ : TopologicalSpace β)
    {f : α → β} (hf : @Continuous α β tα tβ f) {s : Set β} (hs : tβ.IsOpen s) :
    tα.IsOpen (f ⁻¹' s) :=
  hf.isOpen_preimage s hs

private lemma disproof_main : ¬ (type_of% @OMA.S_mo_265666.main) := by
  classical
  rintro ⟨M, _, hF, ⟨_, ι, _, _, _, _, Y₂, J, _, hJ⟩⟩
  rw [hF] at hJ
  let K₀ : Type := ℕ ⊕ (Σ j : ι, Y₂ j)
  let Y₀ : Type := Set K₀
  have hK₀_lt_Y₀ : #K₀ < #Y₀ := by
    rw [show #Y₀ = 2 ^ #K₀ from Cardinal.mk_set]
    exact Cardinal.cantor #K₀
  have hNat_le_K₀ : ℵ₀ ≤ #K₀ := by
    simpa only [Cardinal.mk_nat] using
      Cardinal.mk_le_of_injective (f := (Sum.inl : ℕ → K₀)) Sum.inl_injective
  have hAleph₀_le_Y₀ : ℵ₀ ≤ #Y₀ := hNat_le_K₀.trans hK₀_lt_Y₀.le
  have hY₀_ne_zero : (#Y₀ : Cardinal) ≠ 0 := ne_of_gt (lt_of_le_of_lt (bot_le : (0 : Cardinal) ≤ #K₀) hK₀_lt_Y₀)
  let Y := Y₀ ⊕ Unit
  let smallOut (U : Set Y) : Type := { y : Y₀ // Sum.inl y ∉ U }
  let topY : TopologicalSpace Y :=
    { IsOpen := fun U => Sum.inr () ∈ U → #(smallOut U) < #Y₀
      isOpen_univ := fun _ => by
        have hem : IsEmpty (smallOut Set.univ) := ⟨fun ⟨_, h⟩ => h (Set.mem_univ _)⟩
        simpa [Cardinal.mk_eq_zero] using pos_iff_ne_zero.mpr hY₀_ne_zero
      isOpen_inter := fun U V hU hV hUV => by
        have hsub : #(smallOut (U ∩ V)) ≤ #(smallOut U) + #(smallOut V) := by
          let f : smallOut (U ∩ V) → smallOut U ⊕ smallOut V := fun ⟨y, hy⟩ =>
            if hyU : Sum.inl y ∈ U then Sum.inr ⟨y, fun hyV => hy ⟨hyU, hyV⟩⟩ else Sum.inl ⟨y, hyU⟩
          refine Cardinal.mk_le_of_injective (f := f) fun ⟨y₁, hy₁⟩ ⟨y₂, hy₂⟩ heq => ?_
          dsimp [f] at heq
          by_cases h1 : Sum.inl y₁ ∈ U <;> by_cases h2 : Sum.inl y₂ ∈ U <;> simp [h1, h2] at heq
          · cases heq; rfl
          · cases heq; rfl
        exact hsub.trans_lt (Cardinal.add_lt_of_lt hAleph₀_le_Y₀ (hU hUV.1) (hV hUV.2))
      isOpen_sUnion := fun S hS hmem => by
        obtain ⟨U, hUS, hU⟩ := Set.mem_sUnion.mp hmem
        have hle : #(smallOut (⋃₀ S)) ≤ #(smallOut U) :=
          Cardinal.mk_subtype_mono fun y hy hU' => hy (Set.mem_sUnion_of_mem hU' hUS)
        exact hle.trans_lt (hS U hUS hU) }
  let coneRel (a b : Y × unitInterval) : Prop := a = b ∨ (a.2 = 0 ∧ b.2 = 0)
  have hConeEquiv : Equivalence coneRel :=
    { refl := fun _ => Or.inl rfl
      symm := fun {_ _} h => h.elim (fun h => Or.inl h.symm) (fun ⟨h1, h2⟩ => Or.inr ⟨h2, h1⟩)
      trans := fun {_ _ _} h1 h2 => by
        rcases h1 with rfl | ⟨ha, _⟩ <;> rcases h2 with rfl | ⟨_, hc⟩ <;> simp_all [coneRel] }
  let coneSetoid : Setoid (Y × unitInterval) := ⟨coneRel, hConeEquiv⟩
  let XCone := Quotient coneSetoid
  let topProd : TopologicalSpace (Y × unitInterval) := @instTopologicalSpaceProd Y unitInterval topY inferInstance
  let topB : TopologicalSpace XCone := @instTopologicalSpaceQuotient _ coneSetoid topProd
  let π : Y × unitInterval → XCone := Quotient.mk coneSetoid
  have hπ_quot : @Topology.IsQuotientMap (Y × unitInterval) XCone topProd topB π :=
    @isQuotientMap_quotient_mk' _ topProd coneSetoid
  let topE : TopologicalSpace XCone :=
    { IsOpen := fun U => ∀ A : Set XCone, #A < #Y₀ → ∃ V : Set XCone, topB.IsOpen V ∧ U ∩ A = V ∩ A
      isOpen_univ := fun _ _ => ⟨Set.univ, topB.isOpen_univ, rfl⟩
      isOpen_inter := fun U₁ U₂ h₁ h₂ A hA => by
        obtain ⟨V₁, hV₁, e₁⟩ := h₁ A hA
        obtain ⟨V₂, hV₂, e₂⟩ := h₂ A hA
        refine ⟨V₁ ∩ V₂, topB.isOpen_inter _ _ hV₁ hV₂, ?_⟩
        ext x; simp only [Set.mem_inter_iff] at e₁ e₂ ⊢
        have h1 := congr_arg (fun s : Set XCone => x ∈ s) e₁
        have h2 := congr_arg (fun s : Set XCone => x ∈ s) e₂
        simp only [Set.mem_inter_iff] at h1 h2; tauto
      isOpen_sUnion := fun S hS A hA => by
        choose V hV using fun (U : S) => hS U.1 U.2 A hA
        refine ⟨⋃ U : S, V U, topB.isOpen_sUnion _ (Set.forall_mem_range.mpr fun U => (hV U).1), ?_⟩
        ext x; simp only [Set.mem_inter_iff, Set.mem_sUnion, Set.mem_iUnion]
        constructor
        · rintro ⟨⟨U, hUS, hxU⟩, hxA⟩
          have hxVA : x ∈ V ⟨U, hUS⟩ ∩ A := (hV ⟨U, hUS⟩).2 ▸ ⟨hxU, hxA⟩
          exact ⟨⟨⟨U, hUS⟩, hxVA.1⟩, hxA⟩
        · rintro ⟨⟨U, hxV⟩, hxA⟩
          have hxUA : x ∈ U.1 ∩ A := (hV U).2.symm ▸ ⟨hxV, hxA⟩
          exact ⟨⟨U.1, U.2, hxUA.1⟩, hxA⟩ }
  have hEB : topE ≤ topB := fun U hU _ _ => ⟨U, hU, rfl⟩
  let XE : TopCat.{0} := topOf XCone topE
  let XB : TopCat.{0} := topOf XCone topB
  let p : XE ⟶ XB := topHom topE topB id (continuous_id_of_le hEB)
  have hp_rlp : (MorphismProperty.ofHoms J).rlp p := by
    rintro _ _ _ ⟨j⟩
    refine HasLiftingProperty.mk fun {u v} sq => ?_
    let vf : Y₂ j → XCone := fun y => v y
    refine CommSq.HasLift.mk ⟨{
      l := topHom (Y₂ j).str topE vf ?_
      fac_left := by
        ext z
        exact ConcreteCategory.congr_hom sq.w.symm z
      fac_right := rfl }⟩
    refine (@continuous_def (Y₂ j) XCone (Y₂ j).str topE vf).mpr fun U hU => ?_
    have hcard : #(Set.range vf) < #Y₀ := by
      have h1 : #(Set.range vf) ≤ #(Y₂ j) := Cardinal.mk_range_le
      have h2 : #(Y₂ j) ≤ #K₀ := Cardinal.mk_le_of_injective (fun y₁ y₂ h => by
        cases h; rfl) (f := fun y : Y₂ j => Sum.inr ⟨j, y⟩)
      exact h1.trans_lt (h2.trans_lt hK₀_lt_Y₀)
    obtain ⟨V, hVB, hUV⟩ := hU (Set.range vf) hcard
    have hpre : vf ⁻¹' U = vf ⁻¹' V := Set.ext fun y => by
      have h1 := Set.ext_iff.mp hUV (vf y)
      simp only [Set.mem_inter_iff, Set.mem_range_self, and_true] at h1
      exact h1
    rw [hpre]
    exact @Continuous.isOpen_preimage _ _ _ topB vf v.hom.continuous V hVB
  have hp_hur : OMA.S_mo_265666.HurewiczFibration p := hJ ▸ hp_rlp
  have hp_hlp := hp_hur XB
  let g : XB ⟶ XE := topHom topB topE (fun _ => π (Sum.inr (), 0)) (@continuous_const XCone XCone topB topE _)
  let Hfun : XCone × unitInterval → XCone := fun q =>
    Quotient.liftOn q.1 (fun p => π (p.1, ⟨p.2.1 * q.2.1, unitInterval.mul_mem p.2.2 q.2.2⟩))
      (fun a b hab => by
        rcases hab with rfl | ⟨ha, hb⟩
        · rfl
        · apply Quotient.sound; right
          have ha0 : (a.2 : ℝ) = 0 := congrArg Subtype.val ha
          have hb0 : (b.2 : ℝ) = 0 := congrArg Subtype.val hb
          constructor <;> apply Subtype.ext <;> simp [ha0, hb0])
  have hH_cont : @Continuous (XCone × unitInterval) XCone (@instTopologicalSpaceProd XCone unitInterval topB inferInstance) topB Hfun := by
    let : TopologicalSpace (Y × unitInterval) := topProd
    let : TopologicalSpace XCone := topB
    refine hπ_quot.continuous_lift_prod_left (Z := XCone) (g := Hfun) ?_
    refine hπ_quot.continuous.comp (Continuous.prodMk (continuous_fst.comp continuous_fst) ?_)
    refine Continuous.subtype_mk ?_ _
    exact (continuous_subtype_val.comp (continuous_snd.comp continuous_fst)).mul
      (continuous_subtype_val.comp continuous_snd)
  let topProdB : TopologicalSpace (XB × unitInterval) := @instTopologicalSpaceProd XB unitInterval topB inferInstance
  let H : TopCat.of (XB × unitInterval) ⟶ XB := topHom topProdB topB Hfun hH_cont
  have hsq : CommSq g (OMA.S_mo_265666.i0 XB) p H :=
    ⟨by
      ext x
      induction x using Quotient.inductionOn with
      | _ a =>
        change π (Sum.inr (), 0) = π (a.1, ⟨a.2.1 * 0, _⟩)
        apply Quotient.sound; right; exact ⟨rfl, Subtype.ext (by simp)⟩⟩
  obtain ⟨L, _, hLR⟩ := (hp_hlp.sq_hasLift hsq).exists_lift
  have hid_cont : @Continuous XCone XCone topB topE id := by
    have hL1 : @Continuous XCone XCone topB topE (fun x => L (x, (1 : unitInterval))) :=
      cont_comp topB topProdB topE L.hom.continuous (cont_prod_const topB (1 : unitInterval))
    have heq : (fun x : XCone => L (x, (1 : unitInterval))) = id := by
      ext x
      have h1 : L (x, (1 : unitInterval)) = H (x, (1 : unitInterval)) :=
        ConcreteCategory.congr_hom hLR (x, (1 : unitInterval))
      rw [h1]
      induction x using Quotient.inductionOn with
      | _ a =>
        change π (a.1, ⟨a.2.1 * 1, _⟩) = π a
        congr 1; ext <;> simp
    rwa [heq] at hL1
  let C : Set XCone := { x | ∃ y : Y₀, x = π (Sum.inl y, 1) }
  have hπ_inj_1 : ∀ y₁ y₂ : Y, π (y₁, 1) = π (y₂, 1) → y₁ = y₂ := fun y₁ y₂ h => by
    rcases Quotient.exact h with hr | ⟨h0, _⟩
    · exact congrArg Prod.fst hr
    · exfalso; exact one_ne_zero (congrArg Subtype.val h0)
  have hCE : topE.IsOpen Cᶜ := by
    intro A hA
    let S₀ : Set Y₀ := { y : Y₀ | π (Sum.inl y, 1) ∈ A }
    have hS₀_card : #S₀ < #Y₀ := by
      have hinj : Function.Injective (fun y : S₀ => (⟨π (Sum.inl y.1, 1), y.2⟩ : A)) :=
        fun ⟨y₁, _⟩ ⟨y₂, _⟩ heq => by
          have := hπ_inj_1 _ _ (congrArg Subtype.val heq)
          cases this; rfl
      exact (Cardinal.mk_le_of_injective hinj).trans_lt hA
    let W : Set Y := (Sum.inl '' S₀)ᶜ
    have hW_open : topY.IsOpen W := fun _ => by
      have hsub : #(smallOut W) ≤ #S₀ := by
        refine Cardinal.mk_le_of_injective (f := fun y : smallOut W =>
          ⟨y.1, by obtain ⟨y₀, hyS, heq⟩ := not_not.mp y.2; cases heq; exact hyS⟩)
          fun ⟨_, _⟩ ⟨_, _⟩ h => by cases h; rfl
      exact hsub.trans_lt hS₀_card
    let Wp : Set (Y × unitInterval) := (W ×ˢ Set.univ) ∪ (Set.univ ×ˢ ({(1 : unitInterval)}ᶜ))
    have hWp_open : topProd.IsOpen Wp :=
      (@IsOpen.prod Y unitInterval topY inferInstance _ _ hW_open isOpen_univ).union
        (@IsOpen.prod Y unitInterval topY inferInstance _ _ isOpen_univ isClosed_singleton.isOpen_compl)
    let V : Set XCone := π '' Wp
    have hpreV : π ⁻¹' V = Wp := by
      ext ⟨y, t⟩; constructor
      · rintro ⟨⟨y', t'⟩, hw', heq⟩
        rcases Quotient.exact heq with h' | ⟨_, ht⟩
        · cases h'; exact hw'
        · right; refine ⟨trivial, fun ht1 => ?_⟩
          have ht1' : t = 1 := Set.mem_singleton_iff.mp ht1
          exact one_ne_zero (congrArg Subtype.val (ht1' ▸ ht))
      · intro h; exact ⟨(y, t), h, rfl⟩
    have hVB : topB.IsOpen V := by
      change topProd.IsOpen (π ⁻¹' V); rwa [hpreV]
    refine ⟨V, hVB, ?_⟩
    ext x; simp only [Set.mem_inter_iff, Set.mem_compl_iff]
    constructor
    · rintro ⟨hxC, hxA⟩
      refine ⟨?_, hxA⟩
      induction x using Quotient.inductionOn with
      | _ a =>
        refine ⟨a, ?_, rfl⟩
        by_cases ha1 : a.2 = 1
        · left; refine ⟨?_, trivial⟩
          rintro ⟨y, _, heq⟩
          exact hxC ⟨y, congrArg π (Prod.ext heq.symm ha1)⟩
        · right; exact ⟨trivial, ha1⟩
    · rintro ⟨⟨⟨y, t⟩, hw, rfl⟩, hxA⟩
      refine ⟨?_, hxA⟩
      rintro ⟨y₀, heq⟩
      have h1 : t = 1 := by
        rcases Quotient.exact heq with h' | ⟨h0, h10⟩
        · exact congrArg Prod.snd h'
        · exfalso; exact one_ne_zero (congrArg Subtype.val h10)
      rcases hw with ⟨hyW, _⟩ | ⟨_, ht1⟩
      · rcases Quotient.exact heq with h' | ⟨_, h10⟩
        · have hy_eq : y = Sum.inl y₀ := congrArg Prod.fst h'
          exact hyW ⟨y₀, (show π (Sum.inl y₀, 1) ∈ A from heq ▸ hxA), hy_eq.symm⟩
        · exact one_ne_zero (congrArg Subtype.val h10)
      · exact ht1 h1
  have hCB : topB.IsOpen Cᶜ := isOpen_preimage_top topB topE hid_cont hCE
  have hpreCB : topProd.IsOpen (π ⁻¹' Cᶜ) := hCB
  have hpt : (Sum.inr (), (1 : unitInterval)) ∈ π ⁻¹' Cᶜ := by
    rintro ⟨y, heq⟩
    rcases Quotient.exact heq with h' | ⟨h0, _⟩
    · cases (congrArg Prod.fst h')
    · exact one_ne_zero (congrArg Subtype.val h0)
  obtain ⟨U, T, hU, _, hUr, h1T, hsub⟩ :=
    (@isOpen_prod_iff Y unitInterval topY inferInstance (π ⁻¹' Cᶜ)).mp hpreCB _ _ hpt
  have hnot : ∃ y : Y₀, Sum.inl y ∈ U := by
    by_contra hnone; push Not at hnone
    have hfull : #Y₀ ≤ #(smallOut U) :=
      Cardinal.mk_le_of_injective (f := fun y : Y₀ => ⟨y, hnone y⟩) fun _ _ h => by cases h; rfl
    exact (hfull.trans_lt (hU hUr)).false
  obtain ⟨y, hyU⟩ := hnot
  exact hsub ⟨hyU, h1T⟩ ⟨y, rfl⟩

end OMA.P_mo_265666

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_265666.main) := OMA.P_mo_265666.disproof_main
