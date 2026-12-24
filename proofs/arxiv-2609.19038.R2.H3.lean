import OMAReductions.R_arxiv_2609_19038_R2

open Finset OMA.S_arxiv_2609_19038

private lemma lowIn {n : ℕ} {X : Type} (F : Fin n → X → X)
    [DecidableEq X] (s : Finset X) (hs : s.Nonempty) :
    ∃ x ∈ s, ((s ×ˢ univ).filter (fun p : X × Fin n => F p.2 p.1 = x)).card ≤ n := by
  by_contra! h
  have ht := sum_lt_sum_of_nonempty hs h
  rw [sum_card_fiberwise_eq_card_filter _ _ (fun p : X × Fin n => F p.2 p.1)] at ht
  have hu := ht.trans_le (card_filter_le _ _)
  simp at hu

private lemma finiteExtend {n : ℕ} {X : Type} (F : Fin n → X → X) (A : Set X)
    (d : X → Fin (2*n+1))
    (s : Finset X) (hs : ∀ x ∈ s, x ∉ A) :
    ∃ c : X → Fin (2*n+1), (∀ x ∈ A, c x = d x) ∧
      ∀ x ∈ s, ∀ i, F i x ∈ A ∨ F i x ∈ s → x ≠ F i x → c x ≠ c (F i x) := by
  classical
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    rcases s.eq_empty_or_nonempty with h|h
    · exact ⟨d,fun _ _ => rfl,by simp [h]⟩
    obtain ⟨z,hz,hcard⟩ := lowIn F s h
    obtain ⟨c,hc,hp⟩ := ih (s.erase z) (erase_ssubset hz)
      (fun x hx => hs x (mem_of_mem_erase hx))
    let P := (s ×ˢ univ).filter (fun p : X × Fin n => F p.2 p.1 = z)
    let T := P.image (fun p => c p.1) ∪ univ.image (fun i => c (F i z))
    have ht : T.card < (univ : Finset (Fin (2*n+1))).card := by
      have hh : T.card ≤ n+n := (card_union_le _ _).trans
        (Nat.add_le_add (card_image_le.trans hcard) (card_image_le.trans (by simp)))
      simpa only [card_univ,Fintype.card_fin] using
        (show T.card < 2*n+1 by omega)
    obtain ⟨b,_,hb⟩ := exists_mem_notMem_of_card_lt_card ht
    refine ⟨fun x => if x = z then b else c x, ?_, ?_⟩
    · intro x hx
      dsimp only
      rw [if_neg (show x ≠ z from fun e => hs z hz (e ▸ hx)), hc x hx]
    intro x hx i ht he
    dsimp only
    by_cases ex : x = z
    · subst x
      rw [if_pos rfl, if_neg (Ne.symm he)]
      intro heq
      exact hb (mem_union_right _ (mem_image.mpr ⟨i,mem_univ _,heq.symm⟩))
    rw [if_neg ex]
    by_cases ey : F i x = z
    · rw [if_pos ey]
      intro heq
      exact hb (mem_union_left _ (mem_image.mpr
        ⟨(x,i),mem_filter.mpr ⟨mem_product.mpr ⟨hx,mem_univ _⟩,ey⟩,heq⟩))
    rw [if_neg ey]
    exact hp x (mem_erase.mpr ⟨ex,hx⟩) i
      (ht.imp_right (fun h => mem_erase.mpr ⟨ey,h⟩)) he

theorem OMA.solution : OMA.R_arxiv_2609_19038_R2.H3 := by
  classical
  intro n X F A d hi hd
  let T (x : X) := {c : X → Fin (2*n+1) |
      (x ∈ A → c x = d x) ∧ ∀ i, x ≠ F i x → c x ≠ c (F i x)}
  have hclosed (x : X) : IsClosed (T x) := by
    have hcont : Continuous (fun c : X → Fin (2*n+1) =>
        (c x,fun i => c (F i x))) :=
      (continuous_apply x).prodMk (continuous_pi fun i => continuous_apply _)
    let U := {p : Fin (2*n+1) × (Fin n → Fin (2*n+1)) |
      (x ∈ A → p.1 = d x) ∧ ∀ i, x ≠ F i x → p.1 ≠ p.2 i}
    exact (Set.toFinite U).isClosed.preimage hcont
  have hfin (s : Finset X) :
      (Set.univ ∩ ⋂ x ∈ s, T x).Nonempty := by
    let V := s ∪ (s ×ˢ univ).image (fun p : X × Fin n => F p.2 p.1)
    let B := V.filter (fun x => x ∉ A)
    obtain ⟨c,hc,hp⟩ := finiteExtend F A d B (fun x hx => (mem_filter.mp hx).2)
    refine ⟨c,Set.mem_univ _,Set.mem_iInter₂.mpr ?_⟩
    intro x hx
    refine ⟨hc x,fun i hne => ?_⟩
    by_cases ha : x ∈ A
    · rw [hc _ ha,hc _ (hi x ha i)]
      exact hd x ha i hne
    refine hp x (mem_filter.mpr ⟨mem_union_left _ hx,ha⟩) i ?_ hne
    by_cases hh : F i x ∈ A
    · exact Or.inl hh
    exact Or.inr (mem_filter.mpr ⟨mem_union_right _ (mem_image.mpr
      ⟨(x,i),mem_product.mpr ⟨hx,mem_univ _⟩,rfl⟩),hh⟩)
  obtain ⟨c,_,hc⟩ := isCompact_univ.inter_iInter_nonempty T hclosed hfin
  have H (x : X) : c ∈ T x := Set.mem_iInter.mp hc x
  refine ⟨SimpleGraph.Coloring.mk c ?_,fun x => (H x).1⟩
  intro x y he
  rw [generatedGraph,SimpleGraph.fromRel_adj] at he
  rcases he with ⟨hne,⟨i,rfl⟩|⟨i,rfl⟩⟩
  · exact (H x).2 i hne
  · exact Ne.symm ((H y).2 i hne.symm)
