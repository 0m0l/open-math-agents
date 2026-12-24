import OMAReductions.R_opg_seymours_self_minor_conjecture_R3_H3_R2
import Mathlib

-- Credit: @para1lel

/-! Embeddings of finitely colored address sets preserving the ancestor relation and depth. -/
namespace ForestAddress
abbrev Addr := List ℕ
def child (S : Set Addr) (i : ℕ) : Set Addr := {x | i :: x ∈ S}
structure Emb {C : Type*} (S T : Set Addr) (c d : Addr → C) where
  toEmb : S ↪ T
  depth (x : S) : (toEmb x).val.length = x.val.length
  ancestor (x y : S) : ((toEmb x).val <+: (toEmb y).val) ↔ (x.val <+: y.val)
  color (x : S) : d (toEmb x).val = c x.val
end ForestAddress

namespace ForestAddress

variable {C : Type*}

def heads (S : Set Addr) : Set ℕ := {i | (child S i).Nonempty}

private theorem cons_prefix_cons_iff {a b : ℕ} {x y : Addr} :
    a :: x <+: b :: y ↔ a = b ∧ x <+: y := by
  constructor
  · rintro ⟨z, hz⟩
    exact ⟨(List.cons.inj hz).1, z, (List.cons.inj hz).2⟩
  · rintro ⟨rfl, z, rfl⟩
    exact ⟨z, rfl⟩

private theorem not_cons_prefix_nil {a : ℕ} {x : Addr} : ¬ a :: x <+: ([] : Addr) := by
  rintro ⟨z, hz⟩
  cases hz

section Occupied

variable (S T : Set Addr) (c d : Addr → C) (f : heads S ↪ ℕ)
  (root : [] ∈ S → [] ∈ T ∧ d [] = c [])
  (E : ∀ i : heads S, Emb (child S i) (child T (f i))
    (fun x => c (i :: x)) (fun x => d (f i :: x)))

private def gluedValue : (x : Addr) → x ∈ S → T
  | [], hx => ⟨[], (root hx).1⟩
  | i :: x, hx =>
    let head : heads S := ⟨i, ⟨x, hx⟩⟩
    let image := (E head).toEmb ⟨x, hx⟩
    ⟨f head :: image.val, image.property⟩

/-- Glue child embeddings along an injection on the occupied source heads. -/
def glueOccupied : Emb S T c d where
  toEmb := {
    toFun x := gluedValue S T c d f root E x.val x.property
    inj' := by
      rintro ⟨_ | ⟨i, x⟩, hx⟩ ⟨_ | ⟨j, y⟩, hy⟩ h
      · rfl
      · cases congrArg Subtype.val h
      · cases congrArg Subtype.val h
      · have hcons := List.cons.inj (congrArg Subtype.val h)
        have hhead := f.injective hcons.1
        have hij : i = j := congrArg Subtype.val hhead
        subst j
        have htail := (E ⟨i, ⟨x, hx⟩⟩).toEmb.injective (Subtype.ext hcons.2)
        have hxy : x = y := congrArg Subtype.val htail
        subst y
        rfl }
  depth := by
    rintro ⟨_ | ⟨i, x⟩, hx⟩
    · rfl
    · exact congrArg Nat.succ ((E ⟨i, ⟨x, hx⟩⟩).depth ⟨x, hx⟩)
  ancestor := by
    rintro ⟨_ | ⟨i, x⟩, hx⟩ ⟨_ | ⟨j, y⟩, hy⟩
    · rfl
    · constructor <;> intro _ <;> exact ⟨_, rfl⟩
    · exact iff_of_false not_cons_prefix_nil not_cons_prefix_nil
    · change (f ⟨i, ⟨x, hx⟩⟩ :: ((E ⟨i, ⟨x, hx⟩⟩).toEmb ⟨x, hx⟩).val <+:
          f ⟨j, ⟨y, hy⟩⟩ :: ((E ⟨j, ⟨y, hy⟩⟩).toEmb ⟨y, hy⟩).val) ↔
          i :: x <+: j :: y
      rw [cons_prefix_cons_iff, cons_prefix_cons_iff]
      constructor
      · rintro ⟨hh, hp⟩
        have hij : i = j := congrArg Subtype.val (f.injective hh)
        subst j
        exact ⟨rfl, ((E ⟨i, ⟨x, hx⟩⟩).ancestor ⟨x, hx⟩ ⟨y, hy⟩).1 hp⟩
      · rintro ⟨rfl, hp⟩
        exact ⟨rfl, ((E ⟨i, ⟨x, hx⟩⟩).ancestor ⟨x, hx⟩ ⟨y, hy⟩).2 hp⟩
  color := by
    rintro ⟨_ | ⟨i, x⟩, hx⟩
    · exact (root hx).2
    · exact (E ⟨i, ⟨x, hx⟩⟩).color ⟨x, hx⟩

@[simp] theorem glueOccupied_nil (h : [] ∈ S) :
    ((glueOccupied S T c d f root E).toEmb ⟨[], h⟩).val = [] := rfl

@[simp] theorem glueOccupied_cons (i : ℕ) (x : Addr) (h : i :: x ∈ S) :
    ((glueOccupied S T c d f root E).toEmb ⟨i :: x, h⟩).val =
      f ⟨i, ⟨x, h⟩⟩ :: ((E ⟨i, ⟨x, h⟩⟩).toEmb ⟨x, h⟩).val := rfl

theorem glueOccupied_omits_head {j : ℕ} {y : Addr} (hy : j :: y ∈ T)
    (hj : j ∉ Set.range f) :
    (⟨j :: y, hy⟩ : T) ∉ Set.range (glueOccupied S T c d f root E).toEmb := by
  rintro ⟨⟨_ | ⟨i, x⟩, hx⟩, he⟩
  · cases congrArg Subtype.val he
  · exact hj ⟨⟨i, ⟨x, hx⟩⟩, (List.cons.inj (congrArg Subtype.val he)).1⟩

theorem glueOccupied_omits_child (i : heads S) {y : Addr} (hy : y ∈ child T (f i))
    (hm : (⟨y, hy⟩ : child T (f i)) ∉ Set.range (E i).toEmb) :
    (⟨f i :: y, hy⟩ : T) ∉ Set.range (glueOccupied S T c d f root E).toEmb := by
  rintro ⟨⟨_ | ⟨j, x⟩, hx⟩, he⟩
  · cases congrArg Subtype.val he
  · have hcons := List.cons.inj (congrArg Subtype.val he)
    have hi : (⟨j, ⟨x, hx⟩⟩ : heads S) = i := f.injective hcons.1
    subst i
    exact hm ⟨⟨x, hx⟩, Subtype.ext hcons.2⟩

end Occupied

section AllHeads

variable (S T : Set Addr) (c d : Addr → C) (f : ℕ ↪ ℕ)
  (root : [] ∈ S → [] ∈ T ∧ d [] = c [])
  (E : ∀ i, Emb (child S i) (child T (f i))
    (fun x => c (i :: x)) (fun x => d (f i :: x)))

private def restrictHeads (S : Set Addr) (f : ℕ ↪ ℕ) : heads S ↪ ℕ :=
  ⟨fun i => f i, fun _ _ h => Subtype.ext (f.injective h)⟩

/-- Glue child embeddings along an injection on all heads. -/
def glue : Emb S T c d :=
  glueOccupied S T c d (restrictHeads S f) root (fun i => E i)

@[simp] theorem glue_nil (h : [] ∈ S) :
    ((glue S T c d f root E).toEmb ⟨[], h⟩).val = [] := rfl

@[simp] theorem glue_cons (i : ℕ) (x : Addr) (h : i :: x ∈ S) :
    ((glue S T c d f root E).toEmb ⟨i :: x, h⟩).val =
      f i :: ((E i).toEmb ⟨x, h⟩).val := rfl

theorem glue_omits_head {j : ℕ} {y : Addr} (hy : j :: y ∈ T)
    (hj : j ∉ Set.range f) :
    (⟨j :: y, hy⟩ : T) ∉ Set.range (glue S T c d f root E).toEmb :=
  glueOccupied_omits_head S T c d (restrictHeads S f) root (fun i => E i) hy
    (fun ⟨i, hi⟩ => hj ⟨i.val, hi⟩)

theorem glue_omits_child (i : ℕ) {y : Addr} (hy : y ∈ child T (f i))
    (hm : (⟨y, hy⟩ : child T (f i)) ∉ Set.range (E i).toEmb) :
    (⟨f i :: y, hy⟩ : T) ∉ Set.range (glue S T c d f root E).toEmb := by
  rintro ⟨⟨_ | ⟨j, x⟩, hx⟩, he⟩
  · cases congrArg Subtype.val he
  · have hcons := List.cons.inj (congrArg Subtype.val he)
    have hji : j = i := f.injective hcons.1
    subst j
    exact hm ⟨⟨x, hx⟩, Subtype.ext hcons.2⟩

end AllHeads

section Self

variable (S : Set Addr) (c : Addr → C) (i : ℕ)
  (E : Emb (child S i) (child S i) (fun x => c (i :: x)) (fun x => c (i :: x)))

private def selfChild (j : ℕ) :
    Emb (child S j) (child S j) (fun x => c (j :: x)) (fun x => c (j :: x)) :=
  if h : j = i then h.symm ▸ E
  else ⟨Function.Embedding.refl _, fun _ => rfl, fun _ _ => Iff.rfl, fun _ => rfl⟩

/-- Extend a child self-embedding by the identity at the root and on the other children. -/
def glueSelf : Emb S S c c :=
  glue S S c c (Function.Embedding.refl ℕ) (fun h => ⟨h, rfl⟩) (selfChild S c i E)

@[simp] theorem glueSelf_nil (h : [] ∈ S) :
    ((glueSelf S c i E).toEmb ⟨[], h⟩).val = [] := rfl

@[simp] theorem glueSelf_cons_same (x : Addr) (h : i :: x ∈ S) :
    ((glueSelf S c i E).toEmb ⟨i :: x, h⟩).val = i :: (E.toEmb ⟨x, h⟩).val := by
  change i :: ((selfChild S c i E i).toEmb ⟨x, h⟩).val = i :: (E.toEmb ⟨x, h⟩).val
  simp [selfChild]

theorem glueSelf_cons_other (j : ℕ) (hji : j ≠ i) (x : Addr) (h : j :: x ∈ S) :
    ((glueSelf S c i E).toEmb ⟨j :: x, h⟩).val = j :: x := by
  change j :: ((selfChild S c i E j).toEmb ⟨x, h⟩).val = j :: x
  simp [selfChild, hji]

theorem glueSelf_omits_child {y : Addr} (hy : y ∈ child S i)
    (hm : (⟨y, hy⟩ : child S i) ∉ Set.range E.toEmb) :
    (⟨i :: y, hy⟩ : S) ∉ Set.range (glueSelf S c i E).toEmb :=
  glue_omits_child S S c c (Function.Embedding.refl ℕ) (fun h => ⟨h, rfl⟩)
    (selfChild S c i E) i hy (by
      change (⟨y, hy⟩ : child S i) ∉ Set.range (selfChild S c i E i).toEmb
      have hs : selfChild S c i E i = E := by simp [selfChild]
      rw [hs]
      exact hm)

end Self

end ForestAddress

/-! Reduction of a bounded-height infinite forest to a sequence of nonempty finite branches. -/
namespace ForestAddress

theorem infinite_heads_of_finite_children {S : Set Addr} (hs : S.Infinite)
    (hf : ∀ i, (child S i).Finite) : {i | (child S i).Nonempty}.Infinite := by
  intro hfin
  have hcov : S ⊆ {[]} ∪ ⋃ i ∈ {i | (child S i).Nonempty}, List.cons i '' child S i := by
    intro x hx
    cases x with
    | nil => exact Or.inl rfl
    | cons i t =>
      have ht : t ∈ child S i := hx
      exact Or.inr (Set.mem_iUnion₂.mpr ⟨i,⟨t,ht⟩,t,ht,rfl⟩)
  exact hs (((Set.finite_singleton ([] : Addr)).union (hfin.biUnion fun i _ => (hf i).image _)).subset hcov)

/-- Induction principle retaining colors as one descends into an infinite child. -/
theorem of_finite_branches {C : Type*} (P : Set Addr → (Addr → C) → Prop)
    (liftOne : ∀ S c i, P (child S i) (fun t => c (i::t)) → P S c)
    (liftMany : ∀ (S : Set Addr) (c : Addr → C) (h : ℕ) (g : ℕ ↪ ℕ),
      (∀ n, (child S (g n)).Nonempty) → (∀ n, (child S (g n)).Finite) →
      (∀ n t, t ∈ child S (g n) → t.length ≤ h) → P S c)
    (h : ℕ) (S : Set Addr) (c : Addr → C) (hs : S.Infinite)
    (hb : ∀ t ∈ S, t.length ≤ h) : P S c := by
  classical
  induction h generalizing S c with
  | zero =>
    exfalso
    exact hs ((Set.finite_singleton ([] : Addr)).subset (fun t ht => by
      simpa using hb t ht))
  | succ h ih =>
    have bound (i : ℕ) : ∀ t ∈ child S i, t.length ≤ h := by
      intro t ht
      exact Nat.le_of_succ_le_succ (hb (i::t) ht)
    by_cases bad : ∃ i, (child S i).Infinite
    · obtain ⟨i,hi⟩ := bad
      exact liftOne S c i (ih (child S i) _ hi (bound i))
    · have hf : ∀ i, (child S i).Finite := fun i => by simpa using not_exists.mp bad i
      let heads := {i | (child S i).Nonempty}
      let f := (infinite_heads_of_finite_children hs hf).natEmbedding heads
      let g := f.trans (Function.Embedding.subtype _)
      exact liftMany S c h g (fun n => (f n).property) (fun n => hf _) (fun n => bound _)
end ForestAddress

namespace ForestAddress

private noncomputable def nextIndex (g : ℕ ↪ ℕ) (i : ℕ) : ℕ := by
  classical
  exact if h : ∃ n, g n = i then g (h.choose + 1) else i

private theorem nextIndex_on (g : ℕ ↪ ℕ) (n : ℕ) :
    nextIndex g (g n) = g (n + 1) := by
  classical
  have h : ∃ m, g m = g n := ⟨n, rfl⟩
  unfold nextIndex
  rw [dif_pos h, g.injective h.choose_spec]

private theorem nextIndex_off (g : ℕ ↪ ℕ) (i : ℕ) (hi : ¬ ∃ n, g n = i) :
    nextIndex g i = i := by
  classical
  unfold nextIndex
  exact dif_neg hi

private noncomputable def shiftIndex (g : ℕ ↪ ℕ) : ℕ ↪ ℕ where
  toFun := nextIndex g
  inj' := by
    intro i j hij
    by_cases hi : ∃ n, g n = i
    · obtain ⟨n, rfl⟩ := hi
      by_cases hj : ∃ m, g m = j
      · obtain ⟨m, rfl⟩ := hj
        rw [nextIndex_on, nextIndex_on] at hij
        rw [Nat.add_right_cancel (g.injective hij)]
      · rw [nextIndex_on, nextIndex_off g j hj] at hij
        exact (hj ⟨n + 1, hij⟩).elim
    · by_cases hj : ∃ m, g m = j
      · obtain ⟨m, rfl⟩ := hj
        rw [nextIndex_off g i hi, nextIndex_on] at hij
        exact (hi ⟨m + 1, hij.symm⟩).elim
      · simpa only [nextIndex_off g i hi, nextIndex_off g j hj] using hij

private theorem shiftIndex_ne_start (g : ℕ ↪ ℕ) (i : ℕ) : shiftIndex g i ≠ g 0 := by
  change nextIndex g i ≠ g 0
  by_cases hi : ∃ n, g n = i
  · obtain ⟨n, rfl⟩ := hi
    rw [nextIndex_on]
    exact fun h => Nat.succ_ne_zero n (g.injective h)
  · rw [nextIndex_off g i hi]
    exact fun h => hi ⟨0, h.symm⟩

theorem exists_nonsurjective_emb_of_shift {C : Type*} (S : Set Addr) (c : Addr → C)
    (g : ℕ ↪ ℕ) (hne : ∀ n, (child S (g n)).Nonempty)
    (E : ∀ n, Emb (child S (g n)) (child S (g (n + 1)))
      (fun x => c (g n :: x)) (fun x => c (g (n + 1) :: x))) :
    ∃ e : Emb S S c c, ¬ Function.Surjective e.toEmb := by
  let branches (i : ℕ) : Emb (child S i) (child S (shiftIndex g i))
      (fun x => c (i :: x)) (fun x => c (shiftIndex g i :: x)) := by
    change Emb (child S i) (child S (nextIndex g i)) _ (fun x => c (nextIndex g i :: x))
    by_cases hi : ∃ n, g n = i
    · rw [← hi.choose_spec, nextIndex_on]
      exact E hi.choose
    · rw [nextIndex_off g i hi]
      exact {
        toEmb := Function.Embedding.refl _
        depth := fun _ => rfl
        ancestor := fun _ _ => Iff.rfl
        color := fun _ => rfl }
  let root : ([] : Addr) ∈ S → ([] : Addr) ∈ S ∧ c [] = c [] := fun hx => ⟨hx, rfl⟩
  let e := glue S S c c (shiftIndex g) root branches
  refine ⟨e, ?_⟩
  obtain ⟨x, hx⟩ := hne 0
  intro hsurj
  exact glue_omits_head S S c c (shiftIndex g) root branches hx
    (fun ⟨i, hi⟩ => shiftIndex_ne_start g i hi) (hsurj ⟨g 0 :: x, hx⟩)

end ForestAddress

namespace ForestAddress

private structure BoundedForest (C : Type*) (h : ℕ) where
  vertices : Set Addr
  color : Addr → C
  finite : vertices.Finite
  depth : ∀ x ∈ vertices, x.length ≤ h

variable {C : Type*} {h : ℕ}

private def Embeds (a b : BoundedForest C h) : Prop :=
  Nonempty (Emb a.vertices b.vertices a.color b.color)

private instance : IsPreorder (BoundedForest C h) Embeds where
  refl _ := ⟨⟨Function.Embedding.refl _, fun _ => rfl, fun _ _ => Iff.rfl, fun _ => rfl⟩⟩
  trans _ _ _ := fun ⟨e⟩ ⟨f⟩ =>
    ⟨⟨e.toEmb.trans f.toEmb,
      fun x => (f.depth (e.toEmb x)).trans (e.depth x),
      fun x y => (f.ancestor (e.toEmb x) (e.toEmb y)).trans (e.ancestor x y),
      fun x => (f.color (e.toEmb x)).trans (e.color x)⟩⟩

private noncomputable def rootColor (a : BoundedForest C h) : Option C := by
  classical
  exact if [] ∈ a.vertices then some (a.color []) else none

private theorem root_of_rootColor_eq {a b : BoundedForest C h}
    (heq : rootColor a = rootColor b) (ha : [] ∈ a.vertices) :
    [] ∈ b.vertices ∧ b.color [] = a.color [] := by
  classical
  by_cases hb : [] ∈ b.vertices
  · exact ⟨hb, by simpa [rootColor, ha, hb] using heq.symm⟩
  · simp [rootColor, ha, hb] at heq

private def branch (a : BoundedForest C (h + 1)) (i : ℕ) : BoundedForest C h where
  vertices := child a.vertices i
  color x := a.color (i :: x)
  finite := a.finite.preimage List.cons_injective.injOn
  depth x hx := by
    have hb := a.depth (i :: x) hx
    simpa only [List.length_cons, Nat.succ_le_succ_iff] using hb

private theorem finite_heads (a : BoundedForest C h) : (heads a.vertices).Finite := by
  refine (a.finite.image (fun x => x.headD 0)).subset ?_
  rintro i ⟨x, hx⟩
  exact ⟨i :: x, hx, rfl⟩

private noncomputable def headList (a : BoundedForest C h) : List ℕ :=
  (finite_heads a).toFinset.toList

private theorem mem_headList (a : BoundedForest C h) (i : ℕ) :
    i ∈ headList a ↔ i ∈ heads a.vertices := by
  simp [headList]

private theorem nodup_headList (a : BoundedForest C h) : (headList a).Nodup :=
  Finset.nodup_toList _

/-- A related sublist of a duplicate-free list gives distinct images for its matches. -/
private theorem sublist_matches {α β : Type*} [DecidableEq α] {R : α → β → Prop}
    {l : List α} {m : List β} (hl : l.Nodup) (hm : m.Nodup)
    (hr : List.SublistForall₂ R l m) :
    ∃ f : {x // x ∈ l} ↪ β, ∀ x : {x // x ∈ l}, R x.val (f x) := by
  obtain ⟨k, hk, hkm⟩ := List.sublistForall₂_iff.mp hr
  let j (i : Fin l.length) : Fin k.length := ⟨i, hk.length_eq ▸ i.isLt⟩
  let f : Fin l.length ↪ β :=
    ⟨fun i => k.get (j i), fun _ _ heq =>
      Fin.ext (congrArg (fun i : Fin k.length => i.val) ((hkm.nodup hm).get_inj_iff.mp heq))⟩
  let e := hl.getEquiv l
  refine ⟨e.symm.toEmbedding.trans f, fun x => ?_⟩
  have he : l.get (e.symm x) = x.val := congrArg Subtype.val (e.apply_symm_apply x)
  have hmatch := hk.get (e.symm x).isLt (j (e.symm x)).isLt
  change R x.val (k.get (j (e.symm x)))
  simpa only [he] using hmatch

private theorem embeds_of_sublist {a b : BoundedForest C (h + 1)}
    (hr : rootColor a = rootColor b)
    (hs : List.SublistForall₂ Embeds ((headList a).map (branch a))
      ((headList b).map (branch b))) : Embeds a b := by
  rw [List.sublistForall₂_map_left_iff, List.sublistForall₂_map_right_iff] at hs
  obtain ⟨f, hf⟩ := sublist_matches (nodup_headList a) (nodup_headList b) hs
  let e : heads a.vertices ≃ {i // i ∈ headList a} :=
    Equiv.subtypeEquivRight (fun i => (mem_headList a i).symm)
  exact ⟨glueOccupied a.vertices b.vertices a.color b.color (e.toEmbedding.trans f)
    (root_of_rootColor_eq hr) (fun i => (hf (e i)).some)⟩

private theorem boundedForest_wqo [Finite C] (h : ℕ) : WellQuasiOrdered (@Embeds C h) := by
  have hRoot := Finite.wellQuasiOrdered (Eq : Option C → Option C → Prop)
  induction h with
  | zero =>
    intro a
    obtain ⟨m, n, hmn, hr⟩ := hRoot (rootColor ∘ a)
    let f : heads (a m).vertices ↪ ℕ := ⟨Subtype.val, Subtype.val_injective⟩
    refine ⟨m, n, hmn, ⟨glueOccupied (a m).vertices (a n).vertices (a m).color (a n).color f
      (root_of_rootColor_eq hr) (fun i => False.elim ?_)⟩⟩
    obtain ⟨x, hx⟩ := i.property
    have hb := (a m).depth (i :: x) hx
    simp at hb
  | succ h ih =>
    have hList : WellQuasiOrdered (List.SublistForall₂ (@Embeds C h)) := by
      apply Set.partiallyWellOrderedOn_univ_iff.mp
      simpa using Set.PartiallyWellOrderedOn.partiallyWellOrderedOn_sublistForall₂
        (@Embeds C h) (Set.partiallyWellOrderedOn_univ_iff.mpr ih)
    intro a
    obtain ⟨m, n, hmn, hr, hs⟩ := (hRoot.prod hList)
      fun i => (rootColor (a i), (headList (a i)).map (branch (a i)))
    exact ⟨m, n, hmn, embeds_of_sublist hr hs⟩

/-- A sequence of finite colored address sets of uniformly bounded length has an infinite
subsequence linked by embeddings preserving depth, ancestors, and colors. -/
theorem finite_chain [Finite C] (h : ℕ) (S : ℕ → Set Addr) (c : ℕ → Addr → C)
    (hFinite : ∀ n, (S n).Finite) (hDepth : ∀ n x, x ∈ S n → x.length ≤ h) :
    ∃ g : ℕ ↪o ℕ, ∀ n, Nonempty (Emb (S (g n)) (S (g (n + 1))) (c (g n)) (c (g (n + 1)))) := by
  let a (n : ℕ) : BoundedForest C h := ⟨S n, c n, hFinite n, hDepth n⟩
  obtain ⟨g, hg⟩ := (boundedForest_wqo h).exists_monotone_subseq a
  exact ⟨g, fun n => hg n (n + 1) (Nat.le_succ n)⟩

end ForestAddress

namespace ForestAddress
open Function OMA.S_opg_seymours_self_minor_conjecture

theorem proper {C : Type*} [Finite C] (S : Set Addr) (c : Addr → C) (h : ℕ)
    (hs : S.Infinite) (hb : ∀ t ∈ S, t.length ≤ h) :
    ∃ e : Emb S S c c, ¬ Surjective e.toEmb := by
  classical
  apply of_finite_branches (fun A d => ∃ e : Emb A A d d, ¬ Surjective e.toEmb) _ _ h S c hs hb
  · intro A d i hi
    obtain ⟨e,he⟩ := hi
    simp only [Surjective,not_forall] at he
    obtain ⟨⟨y,hy⟩,hm⟩ := he
    exact ⟨glueSelf A d i e, fun sur => glueSelf_omits_child A d i e hy hm (sur _)⟩
  · intro A d k g nonempty finite bounded
    obtain ⟨j,hj⟩ := finite_chain k (fun n => child A (g n)) (fun n t => d (g n :: t)) finite bounded
    exact exists_nonsurjective_emb_of_shift A d (j.toEmbedding.trans g) (fun n => nonempty (j n))
      (fun n => (hj n).some)

end ForestAddress

namespace ForestAddress
open Function

universe u w
variable {V : Type u} {D : Type w}

private noncomputable def coloredAddress (G : SimpleGraph V) (a : V ↪ Addr) (h : ℕ)
    (label : V → D) (z : Addr) : (Fin (h + 1) → Bool) × Option D := by
  classical
  exact (fun i => decide (∃ x y, a x = z.take i ∧ a y = z ∧ G.Adj x y),
    if hz : ∃ v, a v = z then some (label hz.choose) else none)

private theorem coloredAddress_bit (G : SimpleGraph V) (a : V ↪ Addr) (h : ℕ)
    (label : V → D) {u v : V} (hp : a u <+: a v) (i : Fin (h + 1))
    (hi : (a u).length = i.val) :
    (coloredAddress G a h label (a v)).1 i = true ↔ G.Adj u v := by
  classical
  have heq : a u = (a v).take i := by simpa [← hi] using List.prefix_iff_eq_take.mp hp
  simp only [coloredAddress, decide_eq_true_eq]
  constructor
  · rintro ⟨x, y, hx, hy, edge⟩
    rwa [a.injective (hx.trans heq.symm), a.injective hy] at edge
  · exact fun edge => ⟨u, v, heq, rfl, edge⟩

private theorem coloredAddress_label (G : SimpleGraph V) (a : V ↪ Addr) (h : ℕ)
    (label : V → D) (v : V) : (coloredAddress G a h label (a v)).2 = some (label v) := by
  classical
  have hv : ∃ x, a x = a v := ⟨v, rfl⟩
  simp only [coloredAddress, dif_pos hv]
  exact congrArg (fun x => some (label x)) (a.injective hv.choose_spec)

/-- Every finite vertex labeling of an infinite graph with a bounded-height elimination
forest is preserved by some nonsurjective induced self-embedding. -/
theorem graph_colored [Infinite V] [Finite D] (G : SimpleGraph V) (a : V ↪ Addr) (h : ℕ)
    (bound : ∀ v, (a v).length ≤ h)
    (comp : ∀ ⦃u v⦄, G.Adj u v → (a u <+: a v) ∨ (a v <+: a u)) (label : V → D) :
    ∃ f : G ↪g G, ¬ Surjective f ∧ ∀ v, label (f v) = label v := by
  classical
  let c := coloredAddress G a h label
  obtain ⟨e, he⟩ := proper (Set.range a) c h (Set.infinite_range_of_injective a.injective)
    (fun _ ⟨v, hv⟩ => hv ▸ bound v)
  let b := Equiv.ofInjective a a.injective
  let f : V ↪ V := b.toEmbedding.trans (e.toEmb.trans b.symm.toEmbedding)
  have addr (v : V) : a (f v) = (e.toEmb (b v)).val := by
    change (b (b.symm _)).val = _
    exact congrArg Subtype.val (b.apply_symm_apply (e.toEmb (b v)))
  have depth (v : V) : (a (f v)).length = (a v).length :=
    (congrArg List.length (addr v)).trans (e.depth (b v))
  have ancestor (u v : V) : (a (f u) <+: a (f v)) ↔ (a u <+: a v) := by
    rw [addr, addr]
    exact e.ancestor (b u) (b v)
  have color (v : V) : c (a (f v)) = c (a v) := by
    rw [addr]
    exact e.color (b v)
  have along {u v : V} (huv : a u <+: a v) : G.Adj (f u) (f v) ↔ G.Adj u v := by
    let i : Fin (h + 1) := ⟨(a u).length, Nat.lt_succ_of_le (bound u)⟩
    rw [← coloredAddress_bit G a h label ((ancestor u v).mpr huv) i (depth u),
      ← coloredAddress_bit G a h label huv i rfl]
    exact Iff.of_eq (congrArg (fun t => t.1 i = true) (color v))
  have edges (u v : V) : G.Adj (f u) (f v) ↔ G.Adj u v := by
    by_cases huv : a u <+: a v
    · exact along huv
    by_cases hvu : a v <+: a u
    · simpa only [G.adj_comm (f v) (f u), G.adj_comm v u] using along hvu
    constructor
    · intro edge
      exact ((comp edge).elim (fun hp => huv ((ancestor u v).mp hp))
        (fun hp => hvu ((ancestor v u).mp hp))).elim
    · intro edge
      exact ((comp edge).elim huv hvu).elim
  let g : G ↪g G := ⟨f, edges _ _⟩
  refine ⟨g, fun sur => he ?_, ?_⟩
  · intro y
    obtain ⟨x, hx⟩ := sur (b.symm y)
    refine ⟨b x, Subtype.ext ?_⟩
    exact (addr x).symm.trans ((congrArg a hx).trans (congrArg Subtype.val (b.apply_symm_apply y)))
  · intro v
    have hc := congrArg Prod.snd (color v)
    change (coloredAddress G a h label (a (f v))).2 = (coloredAddress G a h label (a v)).2 at hc
    rw [coloredAddress_label, coloredAddress_label] at hc
    exact Option.some.inj hc

end ForestAddress

namespace ForestExternal

variable {V : Type*}

/-- A self-embedding preserving adjacency to the complement extends by the identity. -/
theorem extend (G : SimpleGraph V) (S : Set V) (f : (G.induce S) ↪g (G.induce S))
    (hf : ¬ Function.Surjective f)
    (hExternal : ∀ u : S, ∀ v ∉ S, G.Adj (f u).val v ↔ G.Adj u.val v) :
    ∃ g : G ↪g G, (¬ Function.Surjective g) ∧ (∀ v ∉ S, g v = v) ∧
      (∀ u : S, g u.val = (f u).val) := by
  classical
  let extendFun (v : V) : V := if hv : v ∈ S then (f ⟨v, hv⟩).val else v
  have inside {v : V} (hv : v ∈ S) : extendFun v = (f ⟨v, hv⟩).val := dif_pos hv
  have outside {v : V} (hv : v ∉ S) : extendFun v = v := dif_neg hv
  have mem_iff (v : V) : extendFun v ∈ S ↔ v ∈ S := by
    by_cases hv : v ∈ S
    · rw [inside hv]
      exact iff_of_true (f ⟨v, hv⟩).property hv
    · rw [outside hv]
  let g : G ↪g G := {
    toFun := extendFun
    inj' := by
      intro u v huv
      have hmem : u ∈ S ↔ v ∈ S := by rw [← mem_iff u, ← mem_iff v, huv]
      by_cases hu : u ∈ S
      · have hv := hmem.mp hu
        rw [inside hu, inside hv] at huv
        exact congrArg Subtype.val (f.injective (Subtype.ext huv))
      · have hv := mt hmem.mpr hu
        rwa [outside hu, outside hv] at huv
    map_rel_iff' := by
      intro u v
      change G.Adj (extendFun u) (extendFun v) ↔ G.Adj u v
      by_cases hu : u ∈ S <;> by_cases hv : v ∈ S
      · rw [inside hu, inside hv]
        exact f.map_adj_iff (v := ⟨u, hu⟩) (w := ⟨v, hv⟩)
      · rw [inside hu, outside hv]
        exact hExternal ⟨u, hu⟩ v hv
      · rw [outside hu, inside hv, G.adj_comm u, G.adj_comm u]
        exact hExternal ⟨v, hv⟩ u hu
      · rw [outside hu, outside hv] }
  refine ⟨g, ?_, fun _ hv => outside hv, fun u => inside u.property⟩
  intro hg
  apply hf
  intro u
  obtain ⟨v, hv⟩ := hg u.val
  change extendFun v = u.val at hv
  have hvS : v ∈ S := (mem_iff v).mp (hv.symm ▸ u.property)
  exact ⟨⟨v, hvS⟩, Subtype.ext ((inside hvS).symm.trans hv)⟩

end ForestExternal

namespace ForestCutConclusion

theorem shifts {V : Type*} (G : SimpleGraph V) (S : Set V) (hs : S.Infinite)
    (h : ℕ) (a : S ↪ List ℕ) (bound : ∀ v, (a v).length ≤ h)
    (comp : ∀ ⦃u v : S⦄, G.Adj u.val v.val → a u <+: a v ∨ a v <+: a u)
    (rows : (Set.range (fun u : S => {v : ↥(Sᶜ : Set V) | G.Adj u.val v.val})).Finite) :
    ∃ g : G ↪g G, ¬ Function.Surjective g ∧ ∀ v ∉ S, g v = v := by
  classical
  let row (u : S) : Set ↥(Sᶜ : Set V) := {v | G.Adj u.val v.val}
  let label (u : S) : Set.range row := ⟨row u, u, rfl⟩
  let _ : Finite (Set.range row) := rows
  let _ : Infinite S := hs.to_subtype
  obtain ⟨f,hf,hl⟩ := ForestAddress.graph_colored (G.induce S) a h bound comp label
  obtain ⟨g,hg,ho,_⟩ := ForestExternal.extend G S f hf (by
    intro u v hv
    exact Set.ext_iff.mp (congrArg Subtype.val (hl u)) ⟨v,hv⟩)
  exact ⟨g,hg,ho⟩

end ForestCutConclusion

theorem OMA.solution : OMA.R_opg_seymours_self_minor_conjecture_R3_H3_R2.H1 := by
  rintro V G S hs ⟨h,a,hb,hc⟩ rows
  exact ForestCutConclusion.shifts G S hs h a hb hc rows
