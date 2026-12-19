import OMAStatements.S_mo_443076
import Mathlib

open Set TopologicalSpace Topology

namespace OMA.P443076
open OMA.S_mo_443076

theorem gt_def {X : Type*} [TopologicalSpace X] (τ : TopologicalSpace Bool) :
    graphTopology X τ = generateFrom (graphOpen '' {W : Set (X × Bool) |
      @IsOpen _ (@instTopologicalSpaceProd X Bool _ τ) W}) := rfl

theorem vt_def (X : Type*) [TopologicalSpace X] : TopologicalSpace.vietoris X =
    generateFrom (powerset '' {U : Set X | IsOpen U} ∪
      (fun V => {s | (s ∩ V).Nonempty}) '' {V : Set X | IsOpen V}) := rfl

theorem gen_open {X : Type*} [TopologicalSpace X] (τ : TopologicalSpace Bool) (W : Set (X × Bool))
    (hW : @IsOpen _ (@instTopologicalSpaceProd X Bool _ τ) W) :
    IsOpen[graphTopology X τ] (graphOpen W) :=
  isOpen_generateFrom_of_mem ⟨W, hW, rfl⟩

theorem v_pow {X : Type*} [TopologicalSpace X] (U : Set X) (hU : IsOpen U) :
    IsOpen[TopologicalSpace.vietoris X] (powerset U) :=
  isOpen_generateFrom_of_mem (Or.inl ⟨U, hU, rfl⟩)

theorem v_ne {X : Type*} [TopologicalSpace X] (V : Set X) (hV : IsOpen V) :
    IsOpen[TopologicalSpace.vietoris X] {s | (s ∩ V).Nonempty} :=
  isOpen_generateFrom_of_mem (Or.inr ⟨V, hV, rfl⟩)

/-- (G τ ≤ V) forces T1. -/
theorem t1_of {X : Type*} [TopologicalSpace X] (τ : TopologicalSpace Bool)
    (h : graphTopology X τ ≤ TopologicalSpace.vietoris X) : T1Space X := by
  refine ⟨fun y => ?_⟩
  have hO := v_ne (univ : Set X) isOpen_univ
  have hO' : IsOpen[graphTopology X τ] {s : Set X | (s ∩ univ).Nonempty} := h _ hO
  letI : TopologicalSpace (Set X) := graphTopology X τ
  have hb := isTopologicalBasis_of_subbasis (gt_def (X := X) τ)
  obtain ⟨B, ⟨f, ⟨hf, hfg⟩, rfl⟩, hyB, hBO⟩ :=
    hb.exists_subset_of_mem_open (a := ({y} : Set X)) (by simp) hO'
  apply isClosed_of_closure_subset
  intro z hz
  by_contra hzy
  have hemp : (∅ : Set X) ∈ ⋂₀ f := by
    intro s hs
    obtain ⟨W, hW, rfl⟩ := hfg hs
    have hyW := hyB _ hs
    refine ⟨fun x hx => absurd hx (notMem_empty x), fun x _ => ?_⟩
    by_cases hxy : x = y
    · subst hxy
      have hzW : (z, false) ∈ W := hyW.2 z hzy
      letI := τ
      have hopen : IsOpen {w : X | (w, false) ∈ W} :=
        hW.preimage (continuous_id.prodMk continuous_const)
      obtain ⟨w, hw1, hw2⟩ := mem_closure_iff.mp hz _ hopen hzW
      rw [mem_singleton_iff] at hw2
      subst hw2
      exact hw1
    · exact hyW.2 x hxy
  have := hBO hemp
  simp at this

/-- T1 gives G ⊥ ≤ V. -/
theorem le_of_t1 {X : Type*} [TopologicalSpace X] [T1Space X] :
    graphTopology X ⊥ ≤ TopologicalSpace.vietoris X := by
  rw [vt_def]
  apply le_generateFrom
  letI : TopologicalSpace Bool := ⊥
  haveI : DiscreteTopology Bool := ⟨rfl⟩
  rintro s (⟨U, hU, rfl⟩ | ⟨V, hV, rfl⟩)
  · have hW : IsOpen (U ×ˢ ({true} : Set Bool) ∪ (univ : Set X) ×ˢ ({false} : Set Bool)) :=
      (hU.prod (isOpen_discrete _)).union (isOpen_univ.prod (isOpen_discrete _))
    have : powerset U = graphOpen (U ×ˢ ({true} : Set Bool) ∪ (univ : Set X) ×ˢ ({false} : Set Bool)) := by
      ext A
      simp only [mem_powerset_iff, graphOpen, mem_ofPred_eq, mem_union, mem_prod, mem_singleton_iff,
        mem_univ, true_and, and_true]
      constructor
      · intro hA
        exact ⟨fun x hx => Or.inl (hA hx), fun x _ => Or.inr (by simp)⟩
      · rintro ⟨h1, -⟩ x hx
        rcases h1 x hx with h | h
        · exact h
        · exact absurd h (by simp)
    rw [this]
    exact gen_open ⊥ _ hW
  · have : {s : Set X | (s ∩ V).Nonempty} = ⋃ x ∈ V,
        graphOpen ((univ : Set X) ×ˢ ({true} : Set Bool) ∪ ({x}ᶜ : Set X) ×ˢ ({false} : Set Bool)) := by
      ext A
      simp only [mem_ofPred_eq, mem_iUnion, graphOpen, mem_union, mem_prod, mem_univ, mem_singleton_iff,
        mem_compl_iff, true_and, and_true]
      constructor
      · rintro ⟨x, hxA, hxV⟩
        refine ⟨x, hxV, fun _ _ => Or.inl (by simp), fun z hz => Or.inr fun hzx => hz (hzx ▸ hxA)⟩
      · rintro ⟨x, hxV, -, h2⟩
        refine ⟨x, ?_, hxV⟩
        by_contra hxA
        rcases h2 x hxA with h | h
        · exact absurd h (by simp)
        · exact h rfl
    show IsOpen[graphTopology X ⊥] {s : Set X | (s ∩ V).Nonempty}
    rw [this]
    refine @isOpen_biUnion _ _ (graphTopology X ⊥) _ _ fun x _ => gen_open ⊥ _ ?_
    exact (isOpen_univ.prod (isOpen_discrete _)).union (isOpen_compl_singleton.prod (isOpen_discrete _))

/-- The set `{A | C ⊆ A}` for closed `C` is a graph-open set whenever `{true}` is open. -/
theorem sup_open {X : Type*} [TopologicalSpace X] (τ : TopologicalSpace Bool)
    (ht : IsOpen[τ] ({true} : Set Bool)) (C : Set X) (hC : IsClosed C) :
    IsOpen[graphTopology X τ] {A : Set X | C ⊆ A} := by
  letI := τ
  have hW : IsOpen ((univ : Set X) ×ˢ ({true} : Set Bool) ∪ (Cᶜ : Set X) ×ˢ (univ : Set Bool)) :=
    (isOpen_univ.prod ht).union (hC.isOpen_compl.prod isOpen_univ)
  have : {A : Set X | C ⊆ A} = graphOpen ((univ : Set X) ×ˢ ({true} : Set Bool) ∪ (Cᶜ : Set X) ×ˢ (univ : Set Bool)) := by
    ext A
    simp only [mem_ofPred_eq, graphOpen, mem_union, mem_prod, mem_univ, mem_singleton_iff, mem_compl_iff,
      true_and, and_true]
    constructor
    · intro hCA
      exact ⟨fun _ _ => Or.inl (by simp), fun x hx => Or.inr fun hxC => hx (hCA hxC)⟩
    · rintro ⟨-, h2⟩ x hxC
      by_contra hxA
      rcases h2 x hxA with h | h
      · exact absurd h (by simp)
      · exact h hxC
  rw [this]
  exact gen_open τ _ hW

theorem fin_disc_of {X : Type*} [TopologicalSpace X] (τ : TopologicalSpace Bool)
    (ht : IsOpen[τ] ({true} : Set Bool)) (h : TopologicalSpace.vietoris X ≤ graphTopology X τ) :
    Finite X ∧ DiscreteTopology X := by
  letI : TopologicalSpace (Set X) := TopologicalSpace.vietoris X
  have hb := isTopologicalBasis_of_subbasis (vt_def X)
  have hT1 : T1Space X := by
    refine ⟨fun x => ?_⟩
    have hO : IsOpen[TopologicalSpace.vietoris X] {A : Set X | closure {x} ⊆ A} :=
      h _ (sup_open τ ht _ isClosed_closure)
    obtain ⟨B, ⟨f, ⟨hf, hfg⟩, rfl⟩, hxB, hBO⟩ :=
      hb.exists_subset_of_mem_open (a := closure ({x} : Set X)) (subset_refl _) hO
    have hx : ({x} : Set X) ∈ ⋂₀ f := by
      intro s hs
      rcases hfg hs with ⟨U, hU, rfl⟩ | ⟨V, hV, rfl⟩
      · exact (singleton_subset_iff.mpr (subset_closure (mem_singleton x))).trans (hxB _ hs)
      · exact (closure_inter_open_nonempty_iff hV).mp (hxB _ hs)
    exact closure_subset_iff_isClosed.mp (hBO hx)
  have hfin : Finite X := by
    have hO : IsOpen[TopologicalSpace.vietoris X] {A : Set X | univ ⊆ A} :=
      h _ (sup_open τ ht _ isClosed_univ)
    obtain ⟨B, ⟨f, ⟨hf, hfg⟩, rfl⟩, hxB, hBO⟩ :=
      hb.exists_subset_of_mem_open (a := (univ : Set X)) (subset_refl _) hO
    classical
    let pick : Set (Set X) → Set X := fun s =>
      if hs : ∃ V : Set X, s = {B | (B ∩ V).Nonempty} ∧ V.Nonempty then {hs.choose_spec.2.some} else ∅
    let P : Set X := ⋃ s ∈ f, pick s
    have hPfin : P.Finite := hf.biUnion fun s _ => by
      simp only [pick]
      split_ifs
      · exact finite_singleton _
      · exact finite_empty
    have hP : P ∈ ⋂₀ f := by
      intro s hs
      rcases hfg hs with ⟨U, hU, rfl⟩ | ⟨V, hV, rfl⟩
      · have := hxB _ hs
        simp only [mem_powerset_iff, univ_subset_iff] at this
        rw [mem_powerset_iff, this]
        exact subset_univ _
      · have hne : ((univ : Set X) ∩ V).Nonempty := hxB _ hs
        have hex : ∃ V' : Set X, {B : Set X | (B ∩ V).Nonempty} = {B | (B ∩ V').Nonempty} ∧ V'.Nonempty :=
          ⟨V, rfl, by simpa using hne⟩
        have hpick : pick {B : Set X | (B ∩ V).Nonempty} = {hex.choose_spec.2.some} := by
          simp only [pick, dif_pos hex]
        have hmem : hex.choose_spec.2.some ∈ P := by
          simp only [P, mem_iUnion]
          exact ⟨_, hs, by rw [hpick]; exact mem_singleton _⟩
        show P ∈ {B : Set X | (B ∩ V).Nonempty}
        rw [hex.choose_spec.1]
        exact ⟨_, hmem, hex.choose_spec.2.some_mem⟩
    have : univ ⊆ P := hBO hP
    rw [univ_subset_iff] at this
    rw [← Set.finite_univ_iff, ← this]
    exact hPfin
  exact ⟨hfin, inferInstance⟩

theorem v_le_of_fin_disc {X : Type*} [TopologicalSpace X] [Finite X] [DiscreteTopology X]
    (t : TopologicalSpace (Set X)) : TopologicalSpace.vietoris X ≤ t := by
  have hall : ∀ S : Set (Set X), IsOpen[TopologicalSpace.vietoris X] S := by
    intro S
    have hsing : ∀ A : Set X, IsOpen[TopologicalSpace.vietoris X] {A} := by
      intro A
      have : ({A} : Set (Set X)) = powerset A ∩ ⋂ x ∈ A, {B : Set X | (B ∩ {x}).Nonempty} := by
        ext B
        simp only [mem_singleton_iff, mem_inter_iff, mem_powerset_iff, mem_iInter, mem_ofPred_eq,
          inter_singleton_nonempty]
        constructor
        · rintro rfl
          exact ⟨subset_refl _, fun x hx => hx⟩
        · rintro ⟨h1, h2⟩
          exact subset_antisymm h1 h2
      rw [this]
      refine @IsOpen.inter _ (TopologicalSpace.vietoris X) _ _ (v_pow A (isOpen_discrete _)) ?_
      exact @Set.Finite.isOpen_biInter _ _ (TopologicalSpace.vietoris X) _ _ (Set.toFinite A)
        fun x _ => v_ne _ (isOpen_discrete _)
    have : S = ⋃ A ∈ S, {A} := by
      ext B; simp
    rw [this]
    exact @isOpen_biUnion _ _ (TopologicalSpace.vietoris X) _ _ fun A _ => hsing A
  intro S _
  exact hall S

/-- If open sets of `X × Bool` are closed upward from `false` to `true`, graph-open sets are
upward closed. -/
theorem empty_of {X : Type*} [TopologicalSpace X] (τ : TopologicalSpace Bool)
    (hP : ∀ v : Set Bool, IsOpen[τ] v → false ∈ v → true ∈ v)
    (h : graphTopology X τ ≤ TopologicalSpace.vietoris X) : IsEmpty X := by
  have hup : ∀ O : Set (Set X), IsOpen[graphTopology X τ] O →
      ∀ A A' : Set X, A ∈ O → A ⊆ A' → A' ∈ O := by
    intro O hO
    induction hO with
    | basic s hs =>
      obtain ⟨W, hW, rfl⟩ := hs
      intro A A' hA hAA'
      refine ⟨fun x hx => ?_, fun x hx => hA.2 x fun hxA => hx (hAA' hxA)⟩
      by_cases hxA : x ∈ A
      · exact hA.1 x hxA
      · have hxf := hA.2 x hxA
        letI := τ
        obtain ⟨u, v, -, hv, hxu, hfv, huv⟩ := isOpen_prod_iff.mp hW x false hxf
        exact huv ⟨hxu, hP v hv hfv⟩
    | univ => intro _ _ _ _; trivial
    | inter s t _ _ ihs iht =>
      intro A A' hA hAA'
      exact ⟨ihs A A' hA.1 hAA', iht A A' hA.2 hAA'⟩
    | sUnion S _ ih =>
      intro A A' hA hAA'
      obtain ⟨s, hsS, hAs⟩ := hA
      exact ⟨s, hsS, ih s hsS A A' hAs hAA'⟩
  have hO := h _ (v_pow (∅ : Set X) isOpen_empty)
  have := hup _ hO ∅ univ (by simp) (empty_subset _)
  simp only [mem_powerset_iff, subset_empty_iff, univ_eq_empty_iff] at this
  exact this

theorem le_of_empty {X : Type*} [TopologicalSpace X] [IsEmpty X] (t t' : TopologicalSpace (Set X)) :
    t ≤ t' := by
  intro S _
  rcases S.eq_empty_or_nonempty with hS | ⟨A, hA⟩
  · rw [hS]; exact @isOpen_empty _ t
  · have : S = univ := by
      ext B
      simp only [mem_univ, iff_true]
      have : B = A := Subsingleton.elim _ _
      rw [this]; exact hA
    rw [this]; exact @isOpen_univ _ t

theorem v_le_top {X : Type*} [TopologicalSpace X] :
    TopologicalSpace.vietoris X ≤ graphTopology X ⊤ := by
  rw [gt_def]
  apply le_generateFrom
  rintro s ⟨W, hW, rfl⟩
  letI : TopologicalSpace Bool := ⊤
  have hflip : ∀ x b, (x, b) ∈ W → ∀ b', (x, b') ∈ W := by
    intro x b hxb b'
    obtain ⟨u, v, -, hv, hxu, hbv, huv⟩ := isOpen_prod_iff.mp hW x b hxb
    rcases (TopologicalSpace.isOpen_top_iff v).mp hv with h | h
    · rw [h] at hbv; exact absurd hbv (notMem_empty _)
    · exact huv ⟨hxu, by rw [h]; exact mem_univ _⟩
  by_cases hne : (graphOpen W).Nonempty
  · obtain ⟨A, hA⟩ := hne
    have : graphOpen W = univ := by
      ext B
      simp only [mem_univ, iff_true]
      have hall : ∀ x b, (x, b) ∈ W := by
        intro x b
        by_cases hxA : x ∈ A
        · exact hflip x true (hA.1 x hxA) b
        · exact hflip x false (hA.2 x hxA) b
      exact ⟨fun x _ => hall x true, fun x _ => hall x false⟩
    rw [this]
    exact @isOpen_univ _ (TopologicalSpace.vietoris X)
  · rw [not_nonempty_iff_eq_empty] at hne
    rw [hne]
    exact @isOpen_empty _ (TopologicalSpace.vietoris X)

end OMA.P443076

open OMA.P443076 OMA.S_mo_443076 in
theorem OMA.solution : type_of% @OMA.S_mo_443076.main := by
  intro X _
  have hsier : IsOpen[sierpinski] ({true} : Set Bool) := fun _ => rfl
  have hbot : IsOpen[(⊥ : TopologicalSpace Bool)] ({true} : Set Bool) := trivial
  refine ⟨⟨t1_of ⊥, fun _ => le_of_t1⟩, ⟨fin_disc_of ⊥ hbot, fun ⟨_, _⟩ => v_le_of_fin_disc _⟩,
    ⟨empty_of sierpinski (fun v hv hf => hv hf), fun _ => le_of_empty _ _⟩,
    ⟨fin_disc_of sierpinski hsier, fun ⟨_, _⟩ => v_le_of_fin_disc _⟩,
    ⟨empty_of ⊤ (fun v hv hf => ?_), fun _ => le_of_empty _ _⟩, v_le_top⟩
  rcases (TopologicalSpace.isOpen_top_iff v).mp hv with h | h
  · rw [h] at hf; exact absurd hf (notMem_empty _)
  · rw [h]; exact mem_univ _
