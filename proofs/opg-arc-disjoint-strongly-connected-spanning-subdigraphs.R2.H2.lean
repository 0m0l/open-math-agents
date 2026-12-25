import OMAReductions.R_opg_arc_disjoint_strongly_connected_spanning_subdigraphs_R2

-- Step opg-arc-disjoint-strongly-connected-spanning-subdigraphs.R2.H2: hypothesis H2 of reduction opg-arc-disjoint-strongly-connected-spanning-subdigraphs.R2
-- Credit: @vavo

open OMA.S_opg_arc_disjoint_strongly_connected_spanning_subdigraphs (IsStrong)

namespace MinimalCuts
variable {V : Type} [Fintype V] {D : V → V → Prop} {k : ℕ}

def cut (D : V → V → Prop) (S : Set V) : Set (V × V) :=
  {e | D e.1 e.2 ∧ e.1 ∈ S ∧ e.2 ∉ S}

private lemma submod (A B : Set V) :
    (cut D (A ∩ B)).ncard + (cut D (A ∪ B)).ncard ≤
    (cut D A).ncard + (cut D B).ncard := by
  rw [← Set.ncard_union_add_ncard_inter, ← Set.ncard_union_add_ncard_inter (cut D A)]
  apply Nat.add_le_add <;> refine Set.ncard_le_ncard ?_ <;>
    intro e <;> simp only [cut, Set.mem_ofPred_eq, Set.mem_union, Set.mem_inter_iff] <;> tauto

private lemma lower (hs : ∀ F : Finset (V × V), F.card < k →
    IsStrong fun a b => D a b ∧ (a,b) ∉ F)
    {S : Set V} (ha : S.Nonempty) (hb : Sᶜ.Nonempty) : k ≤ (cut D S).ncard := by
  classical
  obtain ⟨a,ha⟩ := ha
  obtain ⟨b,hb⟩ := hb
  by_contra! h
  have path := hs (Set.toFinite (cut D S)).toFinset (by rwa [← Set.ncard_eq_toFinset_card]) a b
  apply hb
  clear hb
  induction path with
  | refl => exact ha
  | tail _ step ih =>
    by_contra hn
    exact step.2 (((Set.toFinite (cut D S)).mem_toFinset).mpr ⟨step.1,ih,hn⟩)

private lemma splitArc (hs : ∀ F : Finset (V × V), F.card < k →
    IsStrong fun a b => D a b ∧ (a,b) ∉ F)
    {x y : V} {F : Finset (V × V)} (hf : F.card < k)
    (bad : ¬ IsStrong fun a b => (D a b ∧ (a,b) ≠ (x,y)) ∧ (a,b) ∉ F) :
    ∃ S : Set V, x ∈ S ∧ y ∉ S ∧ (cut D S).ncard = k := by
  classical
  unfold IsStrong at bad
  push Not at bad
  obtain ⟨u,v,h⟩ := bad
  let S := {w | Relation.ReflTransGen
    (fun a b => (D a b ∧ (a,b) ≠ (x,y)) ∧ (a,b) ∉ F) u w}
  have lo := lower hs (S := S) ⟨u, Relation.ReflTransGen.refl⟩ ⟨v,h⟩
  have sub : cut D S ⊆ insert (x,y) (F : Set (V × V)) := by
    rintro ⟨a,b⟩ ⟨hab,ha,hb⟩
    by_cases eq : (a,b) = (x,y)
    · rw [eq]; exact Set.mem_insert _ _
    · exact Set.mem_insert_of_mem _ (show (a,b) ∈ F from by
        by_contra hn
        exact hb (Relation.ReflTransGen.tail ha ⟨⟨hab,eq⟩,hn⟩))
  have mem : (x,y) ∈ cut D S := by
    by_contra hn
    have sm : cut D S ⊆ (F : Set (V × V)) :=
      fun e he => (Set.mem_insert_iff.mp (sub he)).resolve_left (fun eq => hn (eq ▸ he))
    have := Set.ncard_le_ncard sm
    rw [Set.ncard_coe_finset] at this
    omega
  refine ⟨S,mem.2.1,mem.2.2,le_antisymm ?_ lo⟩
  have hi := (Set.ncard_le_ncard sub).trans (Set.ncard_insert_le _ _)
  rw [Set.ncard_coe_finset] at hi
  omega

-- A smallest side cannot be split by another minimum cut.
private lemma uncross (w : Set V → ℕ)
    (sub : ∀ A B, w (A ∩ B) + w (A ∪ B) ≤ w A + w B)
    (low : ∀ S : Set V, S.Nonempty → Sᶜ.Nonempty → k ≤ w S)
    {A B : Set V} (a : w A = k) (b : w B = k)
    (small : ∀ S : Set V, S.Nonempty → Sᶜ.Nonempty → w S = k →
      A.ncard ≤ S.ncard ∧ A.ncard ≤ Sᶜ.ncard)
    {x y : V} (hx : x ∈ A) (hy : y ∈ A) (tx : x ∈ B) (ty : y ∉ B) : False := by
  by_cases h : (A ∪ B)ᶜ.Nonempty
  · have hi : (A ∩ B).Nonempty := ⟨x,hx,tx⟩
    have hc : (A ∩ B)ᶜ.Nonempty := ⟨y,fun he => ty he.2⟩
    have h₁ := low _ hi hc
    have h₂ := low _ ⟨x,Or.inl hx⟩ h
    have h₃ := sub A B
    exact (small _ hi hc (by omega)).1.not_gt (Set.ncard_lt_ncard
      ⟨Set.inter_subset_left, fun he => ty (he hy).2⟩)
  · have incl : Bᶜ ⊆ A := by
      intro z hz
      by_contra hn
      exact h ⟨z, fun hu => hu.elim hn hz⟩
    exact (small B ⟨x,tx⟩ ⟨y,ty⟩ b).2.not_gt
      (Set.ncard_lt_ncard ⟨incl,fun he => he hx tx⟩)

end MinimalCuts

open MinimalCuts

theorem OMA.solution :
    OMA.R_opg_arc_disjoint_strongly_connected_spanning_subdigraphs_R2.H2 := by
  classical
  intro k hk V _ _ D hv loop hs minimal
  have separate (x y : V) (e : D x y) : ∃ B : Set V, x ∈ B ∧ y ∉ B ∧ (cut D B).ncard = k := by
    obtain ⟨F,hf,bad⟩ := minimal x y e
    exact splitArc hs hf bad
  let family : Set (Set V) := {S | S.Nonempty ∧ Sᶜ.Nonempty ∧
    ((cut D S).ncard = k ∨ (cut D Sᶜ).ncard = k)}
  have someSide : family.Nonempty := by
    obtain ⟨u,v,ne⟩ := Fintype.one_lt_card_iff.mp hv
    have h := lower hs (S := {u}) ⟨u,rfl⟩ ⟨v,ne.symm⟩
    obtain ⟨⟨x,y⟩,e,_,_⟩ := (Set.ncard_pos (Set.toFinite (cut D {u}))).mp (hk.trans_le h)
    obtain ⟨B,hx,hy,hb⟩ := separate x y e
    exact ⟨B,⟨x,hx⟩,⟨y,hy⟩,Or.inl hb⟩
  obtain ⟨A,⟨⟨v,hvA⟩,⟨u,huA⟩,tight⟩,small⟩ :=
    Set.exists_min_image family Set.ncard (Set.toFinite _) someSide
  have both (S : Set V) (h : S.Nonempty) (hc : Sᶜ.Nonempty)
      (t : (cut D S).ncard = k ∨ (cut D Sᶜ).ncard = k) :
      A.ncard ≤ S.ncard ∧ A.ncard ≤ Sᶜ.ncard := by
    refine ⟨small S ⟨h,hc,t⟩,small Sᶜ ⟨hc,?_,?_⟩⟩
    · simpa
    · rw [compl_compl]
      exact t.symm
  have noArc (x y : V) (hx : x ∈ A) (hy : y ∈ A) (e : D x y) : False := by
    obtain ⟨B,tx,ty,tb⟩ := separate x y e
    rcases tight with ta|ta
    · exact uncross (fun S => (cut D S).ncard) submod (fun _ => lower hs)
        ta tb (fun S h hc t => both S h hc (.inl t)) hx hy tx ty
    · refine uncross (fun S => (cut D Sᶜ).ncard) ?_ ?_ (A := A) (B := Bᶜ)
        ta (by simpa using tb) (fun S h hc t => both S h hc (.inr t)) hy hx ty ?_
      · intro S T
        simp only [Set.compl_inter, Set.compl_union]
        rw [add_comm]
        exact submod _ _
      · intro S h hc
        exact lower hs hc (by simpa)
      · exact fun h => h tx
  have ne : u ≠ v := fun h => huA (h.symm ▸ hvA)
  have lo := lower hs (S := {v}) ⟨v,rfl⟩ ⟨u,ne⟩
  refine ⟨v, ?_⟩
  rcases tight with t|t
  · left
    have eq : cut D {v} = (fun w => (v,w)) '' {w | D v w} := by
      ext ⟨a,b⟩
      simp [cut]
      grind
    have sub : cut D {v} ⊆ cut D A := by
      rintro ⟨a,b⟩ ⟨e,rfl,_⟩
      exact ⟨e,hvA,fun hb => noArc _ _ hvA hb e⟩
    have same := le_antisymm ((Set.ncard_le_ncard sub).trans_eq t) lo
    rwa [eq, Set.ncard_image_of_injective _ (by intro i j h; exact congrArg Prod.snd h)] at same
  · right
    have lb := lower hs (S := ({v} : Set V)ᶜ) ⟨u,ne⟩ ⟨v,fun h => h rfl⟩
    have eq : cut D ({v} : Set V)ᶜ = (fun w => (w,v)) '' {w | D w v} := by
      ext ⟨a,b⟩
      simp [cut]
      grind
    have sub : cut D ({v} : Set V)ᶜ ⊆ cut D Aᶜ := by
      rintro ⟨a,b⟩ ⟨e,_,hb⟩
      have be : b = v := by simpa using hb
      subst b
      exact ⟨e,fun ha => noArc _ _ ha hvA e,fun h => h hvA⟩
    have same := le_antisymm ((Set.ncard_le_ncard sub).trans_eq t) lb
    rwa [eq, Set.ncard_image_of_injective _ (by intro i j h; exact congrArg Prod.fst h)] at same
