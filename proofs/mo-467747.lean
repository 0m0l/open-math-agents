import OMAStatements.S_mo_467747
import Mathlib
-- Credit: @pankajarm

namespace OMA.X224w8B

open OMA.S_mo_467747 Filter

theorem iSup_fin1 {α : Type} (f : Filter α) : (⨆ _ : Fin 1, f) = f := iSup_const

theorem p1 (U : Type) (F₀ : Filter U) :
    ¬ IsBlassPoint (fun F => BlassHom F₀ F) (fun g h => blassComp g h) := by
  rintro ⟨-, -, -, hc⟩
  by_cases hb : F₀ = ⊥
  · subst hb
    obtain ⟨k, -⟩ := hc (J := PUnit) (G := ⊥) (m := 0) (I := fun _ => PEmpty)
      (F := fun _ => ⊥) (fun k => k.elim0) (by simp [IsBlassCover])
      (Quotient.mk _ ⟨fun _ => PUnit.unit, tendsto_bot⟩)
    exact k.elim0
  · have : F₀.NeBot := ⟨hb⟩
    let F : Filter (ℕ × U) :=
      { sets := {S | ∃ A ∈ F₀, ∃ N : U → ℕ, ∀ p : ℕ × U, p.2 ∈ A → N p.2 ≤ p.1 → p ∈ S}
        univ_sets := ⟨Set.univ, univ_mem, fun _ => 0, fun _ _ _ => trivial⟩
        sets_of_superset := by
          rintro S T ⟨A, hA, N, hN⟩ hST
          exact ⟨A, hA, N, fun p h1 h2 => hST (hN p h1 h2)⟩
        inter_sets := by
          rintro S T ⟨A, hA, N, hN⟩ ⟨B, hB, M, hM⟩
          refine ⟨A ∩ B, inter_mem hA hB, fun a => max (N a) (M a), fun p h1 h2 => ?_⟩
          exact ⟨hN p h1.1 (le_trans (le_max_left _ _) h2),
            hM p h1.2 (le_trans (le_max_right _ _) h2)⟩ }
    have hsnd : Tendsto Prod.snd F F₀ := fun A hA => ⟨A, hA, fun _ => 0, fun p hp _ => hp⟩
    have hcov : IsBlassCover F₀
        (fun _ : Fin 1 => Quotient.mk (BlassSetoid F F₀) ⟨Prod.snd, hsnd⟩) := by
      unfold IsBlassCover
      rw [iSup_fin1]
      rintro B ⟨A, hA, N, hN⟩
      exact mem_of_superset hA (fun a ha => hN (N a, a) ha le_rfl)
    obtain ⟨_, x, hx⟩ := hc _ hcov (blassId F₀)
    revert hx
    refine Quotient.inductionOn x ?_
    rintro ⟨x, hxt⟩ hx
    have he : (fun a => (x a).2) =ᶠ[F₀] id := Quotient.exact hx
    have hmem : {p : ℕ × U | (x p.2).1 + 1 ≤ p.1} ∈ F :=
      ⟨Set.univ, univ_mem, fun a => (x a).1 + 1, fun p _ h => h⟩
    have h1 : ∀ᶠ a in F₀, (x (x a).2).1 + 1 ≤ (x a).1 := hxt hmem
    obtain ⟨a, ha1, ha2⟩ := (h1.and he).exists
    simp only [id] at ha2
    rw [ha2] at ha1
    omega

theorem liftHelper {U I : Type} (F₀ : Filter U) [F₀.NeBot] (F : Filter I) (B : Set I)
    (h' : {f : U → I // Tendsto f F₀ F}) (hB : h'.1 ⁻¹' B ∈ F₀) :
    ∃ h₁ : BlassHom F₀ (F.comap (Subtype.val : B → I)),
      blassComp (blassIncl F B) h₁ = Quotient.mk _ h' := by
  classical
  obtain ⟨a0, ha0⟩ := Filter.nonempty_of_mem hB
  let f : U → B := fun a => if ha : h'.1 a ∈ B then ⟨_, ha⟩ else ⟨_, ha0⟩
  have he : (fun a => (f a).1) =ᶠ[F₀] h'.1 :=
    mem_of_superset hB (fun a ha => by simp [f, Set.mem_preimage.mp ha])
  have ht : Tendsto f F₀ (F.comap Subtype.val) :=
    tendsto_comap_iff.mpr (h'.2.congr' he.symm)
  exact ⟨Quotient.mk _ ⟨f, ht⟩, Quotient.sound he⟩

theorem p2 (U : Type) (F₀ : Filter U) :
    ((IsEmpty (BlassHom F₀ (⊥ : Filter PUnit))) ∧
        (∀ (I : Type) (F : Filter I) (A : Set I) (h : BlassHom F₀ F),
          (∃ h₁ : BlassHom F₀ (F.comap (Subtype.val : A → I)),
            blassComp (blassIncl F A) h₁ = h) ∨
          (∃ h₂ : BlassHom F₀ (F.comap (Subtype.val : (Aᶜ : Set I) → I)),
            blassComp (blassIncl F Aᶜ) h₂ = h))) ↔
      ∃ u : Ultrafilter U, (u : Filter U) = F₀ := by
  constructor
  · rintro ⟨hE, hL⟩
    have hne : F₀.NeBot := by
      refine ⟨fun hb => ?_⟩
      subst hb
      exact hE.false (Quotient.mk _ ⟨fun _ => PUnit.unit, tendsto_bot⟩)
    have hmem : ∀ A : Set U, A ∈ F₀ ∨ Aᶜ ∈ F₀ := by
      intro A
      rcases hL U F₀ A (blassId F₀) with ⟨h₁, hh⟩ | ⟨h₁, hh⟩
      · left
        revert hh
        refine Quotient.inductionOn h₁ ?_
        rintro ⟨f, hf⟩ hh
        have he : (fun a => (f a).1) =ᶠ[F₀] id := Quotient.exact hh
        exact mem_of_superset he (fun a ha => by
          simp only [Set.mem_setOf_eq, id] at ha; rw [← ha]; exact (f a).2)
      · right
        revert hh
        refine Quotient.inductionOn h₁ ?_
        rintro ⟨f, hf⟩ hh
        have he : (fun a => (f a).1) =ᶠ[F₀] id := Quotient.exact hh
        exact mem_of_superset he (fun a ha => by
          simp only [Set.mem_setOf_eq, id] at ha; rw [← ha]; exact (f a).2)
    refine ⟨Ultrafilter.ofComplNotMemIff F₀ (fun s => ⟨fun h => (hmem s).resolve_right h,
      fun hs hsc => ?_⟩), rfl⟩
    obtain ⟨a, ha, hac⟩ := Filter.nonempty_of_mem (inter_mem hs hsc)
    exact hac ha
  · rintro ⟨u, rfl⟩
    refine ⟨⟨fun h => ?_⟩, ?_⟩
    · revert h
      refine fun h => Quotient.inductionOn h ?_
      rintro ⟨f, hf⟩
      exact (Filter.map_neBot (m := f) (hf := u.neBot)).ne (le_bot_iff.mp hf)
    · intro I F A h
      refine Quotient.inductionOn h ?_
      intro h'
      rcases u.mem_or_compl_mem (h'.1 ⁻¹' A) with hA | hA
      · exact Or.inl (liftHelper _ F A h' hA)
      · rw [← Set.preimage_compl] at hA
        exact Or.inr (liftHelper _ F Aᶜ h' hA)

theorem p3a (J : Type) (u : Ultrafilter J) (I : Type) (F : Filter I) (hF : F.NeBot)
    (g : BlassHom F (u : Filter J)) : IsBlassCover (u : Filter J) (fun _ : Fin 1 => g) := by
  unfold IsBlassCover
  rw [iSup_fin1]
  revert g
  refine fun g => Quotient.inductionOn g ?_
  rintro ⟨g, hg⟩
  show (u : Filter J) ≤ map g F
  exact (u.unique hg).ge

theorem p3b (J : Type) (u : Ultrafilter J) (m : ℕ) (I : Fin m → Type)
    (F : ∀ k : Fin m, Filter (I k))
    (fs : ∀ k : Fin m, BlassHom (F k) (u : Filter J))
    (hcov : IsBlassCover (u : Filter J) fs) :
    ∃ k : Fin m, (F k).NeBot ∧ IsBlassCover (u : Filter J) (fun _ : Fin 1 => fs k) := by
  have hex : ∃ k, (u : Filter J) ≤ blassMapFilter (fs k) := by
    by_contra H
    push Not at H
    have H' : ∀ k, ∃ S ∈ blassMapFilter (fs k), S ∉ u := fun k => Filter.not_le.mp (H k)
    choose S hS hSu using H'
    have hT : (⋃ k, S k) ∈ (u : Filter J) :=
      hcov (mem_iSup.mpr fun k => mem_of_superset (hS k) (Set.subset_iUnion S k))
    have hT2 : (⋂ k, (S k)ᶜ) ∈ (u : Filter J) :=
      (Filter.iInter_mem).mpr fun k => (Ultrafilter.compl_mem_iff_notMem).mpr (hSu k)
    obtain ⟨z, hz1, hz2⟩ := Filter.nonempty_of_mem (inter_mem hT hT2)
    obtain ⟨k, hk⟩ := Set.mem_iUnion.mp hz1
    exact (Set.mem_iInter.mp hz2 k) hk
  obtain ⟨k, hk⟩ := hex
  refine ⟨k, ?_, ?_⟩
  · revert hk
    generalize fs k = g
    refine Quotient.inductionOn g ?_
    rintro ⟨g, hg⟩ hk
    have : (map g (F k)).NeBot := neBot_of_le (f := (u : Filter J)) hk
    exact NeBot.of_map this
  · unfold IsBlassCover
    rw [iSup_fin1]
    exact hk

theorem p4 (obj : ∀ {I : Type}, Filter I → Type)
    (map : ∀ {I J : Type} {F : Filter I} {G : Filter J}, BlassHom F G → obj F → obj G)
    (hP : IsBlassPoint obj map) {I : Type} (F : Filter I) (x : obj F) :
    ∃ u : Ultrafilter I, (u : Filter I) ≤ F ∧
      ∀ A : Set I, A ∈ u ↔
        ∃ y : obj (F.comap (Subtype.val : A → I)), map (blassIncl F A) y = x := by
  obtain ⟨hid, hcomp, hint, hcov⟩ := hP
  let P : Set I → Prop := fun A =>
    ∃ y : obj (F.comap (Subtype.val : A → I)), map (blassIncl F A) y = x
  have hF : ∀ A ∈ F, P A := by
    intro A hA
    have hc : IsBlassCover F (fun _ : Fin 1 => blassIncl F A) := by
      unfold IsBlassCover
      rw [iSup_fin1]
      show F ≤ Filter.map Subtype.val (comap (Subtype.val : A → I) F)
      rw [Filter.map_comap, Subtype.range_coe]
      exact le_inf le_rfl (le_principal_iff.mpr hA)
    obtain ⟨_, y, hy⟩ := hcov _ hc x
    exact ⟨y, hy⟩
  have hmono : ∀ A B : Set I, A ⊆ B → P A → P B := by
    rintro A B hAB ⟨y, hy⟩
    have ht : Tendsto (Set.inclusion hAB) (F.comap (Subtype.val : A → I))
        (F.comap (Subtype.val : B → I)) := tendsto_comap_iff.mpr tendsto_comap
    let j : BlassHom (F.comap (Subtype.val : A → I)) (F.comap (Subtype.val : B → I)) :=
      Quotient.mk (BlassSetoid _ _) ⟨Set.inclusion hAB, ht⟩
    have hj : blassComp (blassIncl F B) j = blassIncl F A := rfl
    have h3 := hcomp (blassIncl F B) j y
    rw [hj] at h3
    exact ⟨map j y, h3.symm.trans hy⟩
  have hempty : ¬ P ∅ := by
    rintro ⟨y, -⟩
    have hc : IsBlassCover (F.comap (Subtype.val : (∅ : Set I) → I)) (m := 0)
        (I := fun _ => PEmpty) (F := fun _ => ⊥) (fun k => k.elim0) := by
      unfold IsBlassCover
      rw [Filter.filter_eq_bot_of_isEmpty (F.comap (Subtype.val : (∅ : Set I) → I))]
      exact bot_le
    obtain ⟨k, -⟩ := hcov _ hc y
    exact k.elim0
  have hultra : ∀ A, P A ∨ P Aᶜ := by
    intro A
    let S : Fin 2 → Set I := ![A, Aᶜ]
    have hc : IsBlassCover F (fun k : Fin 2 => blassIncl F (S k)) := by
      unfold IsBlassCover
      intro T hT
      rw [mem_iSup] at hT
      have h0 : T ∈ Filter.map Subtype.val (comap (Subtype.val : A → I) F) := hT 0
      have h1 : T ∈ Filter.map Subtype.val (comap (Subtype.val : (Aᶜ : Set I) → I) F) := hT 1
      rw [Filter.map_comap, Subtype.range_coe, mem_inf_principal] at h0 h1
      refine mem_of_superset (inter_mem h0 h1) (fun z hz => ?_)
      by_cases hzA : z ∈ A
      · exact hz.1 hzA
      · exact hz.2 hzA
    obtain ⟨k, y, hy⟩ := hcov _ hc x
    fin_cases k
    · exact Or.inl ⟨y, hy⟩
    · exact Or.inr ⟨y, hy⟩
  let f : Filter I :=
    { sets := {A | P A}
      univ_sets := hF _ univ_mem
      sets_of_superset := fun hA hAB => hmono _ _ hAB hA
      inter_sets := fun hA hB => hint _ _ x hA hB }
  refine ⟨Ultrafilter.ofComplNotMemIff f (fun s => ⟨fun h => (hultra s).resolve_right h,
    fun hs hsc => hempty ?_⟩), fun A hA => hF A hA, fun A => Iff.rfl⟩
  have := hint s sᶜ x hs hsc
  rwa [Set.inter_compl_self] at this

end OMA.X224w8B

theorem OMA.solution : type_of% @OMA.S_mo_467747.main :=
  ⟨OMA.X224w8B.p1, OMA.X224w8B.p2, fun J u => ⟨OMA.X224w8B.p3a J u, OMA.X224w8B.p3b J u⟩,
    OMA.X224w8B.p4⟩
