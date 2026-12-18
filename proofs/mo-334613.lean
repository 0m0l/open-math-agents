import OMAStatements.S_mo_334613
import Mathlib

/-!
# Implicit-weight Prim, nearest-neighbour sparsification (MathOverflow 334613)

* Prim's algorithm (Jarník 1930, Prim 1957, Dijkstra 1959) only needs the weights on demand.
  We show every Prim trace (any tie-breaking, signed weights) is a minimum spanning set.
  Each chosen edge `t` was light across the cut `cut t` (visited set at that moment); these
  cuts form a chain. For any spanning `E` with as many edges, Hall's theorem gives an
  injection `t ↦ φ t ∈ E` with `φ t` crossing `cut t`, so `w t ≤ w (φ t)`. Hall's condition
  for a set `J` of chosen edges follows from a counting lemma: if `E` spans and `f` labels the
  vertices, at least `#(range f) - 1` edges of `E` join different labels; the label
  given by the number of cuts of `J` containing `v` takes `#J + 1` values.
* With `k ≥ n / 2` nearest neighbours, at every Prim step some light edge is kept: otherwise
  both endpoints of a light edge have all their neighbours on their own side, so both sides
  have more than `k` vertices.
* Two far apart clouds of more than `k` points each are never joined by kept edges.
* Fourteen collinear points in two groups of seven: the path is a Prim trace, hence an MST
  of maximum degree two, while the six nearest neighbours stay inside each group.
-/

namespace OMA.P334613

open Finset OMA.S_mo_334613

section general

variable {V : Type*}

theorem linked_refl (E : Finset (V × V)) (x : V) : Linked E x x := fun _ _ => Iff.rfl

theorem linked_symm {E : Finset (V × V)} {x y : V} (h : Linked E x y) : Linked E y x :=
  fun P hP => (h P hP).symm

theorem linked_trans {E : Finset (V × V)} {x y z : V} (h1 : Linked E x y) (h2 : Linked E y z) :
    Linked E x z :=
  fun P hP => (h1 P hP).trans (h2 P hP)

theorem linked_edge {E : Finset (V × V)} {x y : V} (h : (x, y) ∈ E) : Linked E x y :=
  fun _ hP => hP _ _ h

theorem linked_mono {E E' : Finset (V × V)} (hE : E ⊆ E') {x y : V} (h : Linked E x y) :
    Linked E' x y :=
  fun P hP => h P (fun a b hab => hP a b (hE hab))

theorem not_spans_of_closed {E : Finset (V × V)} (P : V → Prop) (hP : Closed E P) {x y : V}
    (hx : P x) (hy : ¬ P y) : ¬ Spans E :=
  fun h => hy ((h x y P hP).1 hx)

variable [DecidableEq V]

/-- A spanning edge set has at least `#(range f) - 1` edges joining different labels. -/
theorem card_image_le [Fintype V] {E : Finset (V × V)} (hE : Spans E) {β : Type*}
    [DecidableEq β] : ∀ (m : ℕ) (f : V → β), (univ.image f).card = m →
      m ≤ (E.filter (fun e => f e.1 ≠ f e.2)).card + 1 := by
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
  intro f hm
  by_cases h2 : m ≤ 1
  · omega
  obtain ⟨v0⟩ : Nonempty V := by
    by_contra hne
    rw [not_nonempty_iff] at hne
    simp [univ_eq_empty] at hm
    omega
  obtain ⟨v1, hv1⟩ : ∃ v, f v ≠ f v0 := by
    by_contra hc
    push Not at hc
    have hsub : univ.image f ⊆ {f v0} := by
      intro b hb
      simp only [mem_image, mem_univ, true_and] at hb
      obtain ⟨v, rfl⟩ := hb
      simp [hc v]
    have := card_le_card hsub
    simp at this
    omega
  have hnc : ¬ Closed E (fun v => f v = f v0) := by
    intro hc
    have := hE v0 v1 _ hc
    exact hv1 (this.1 rfl)
  simp only [Closed, not_forall] at hnc
  obtain ⟨x, y, hxy, hiff⟩ := hnc
  have hcross : f x ≠ f y := by
    intro h
    exact hiff (by rw [h])
  obtain ⟨c, hc0, hcim, hcx, hcy⟩ : ∃ c, c ≠ f v0 ∧ c ∈ univ.image f ∧
      (f x = f v0 ∨ f x = c) ∧ (f y = f v0 ∨ f y = c) := by
    by_cases hx : f x = f v0
    · refine ⟨f y, ?_, mem_image_of_mem _ (mem_univ _), Or.inl hx, Or.inr rfl⟩
      intro hy
      exact hcross (hx.trans hy.symm)
    · refine ⟨f x, hx, mem_image_of_mem _ (mem_univ _), Or.inr rfl, ?_⟩
      left
      by_contra hy
      exact hiff ⟨fun h => absurd h hx, fun h => absurd h hy⟩
  let g : V → β := fun v => if f v = f v0 then c else f v
  have hgc : ∀ v, (f v = f v0 ∨ f v = c) → g v = c := by
    intro v hv
    simp only [g]
    split_ifs with h
    · rfl
    · exact hv.resolve_left h
  have hgx : g x = g y := (hgc x hcx).trans (hgc y hcy).symm
  have hsub1 : univ.image g ⊆ (univ.image f).erase (f v0) := by
    intro b hb
    simp only [mem_image, mem_univ, true_and] at hb
    obtain ⟨v, rfl⟩ := hb
    simp only [g]
    split_ifs with h
    · exact mem_erase.2 ⟨hc0, hcim⟩
    · exact mem_erase.2 ⟨h, mem_image_of_mem _ (mem_univ _)⟩
  have hsub2 : (univ.image f).erase (f v0) ⊆ univ.image g := by
    intro b hb
    obtain ⟨hb0, hb⟩ := mem_erase.1 hb
    simp only [mem_image, mem_univ, true_and] at hb ⊢
    obtain ⟨v, rfl⟩ := hb
    exact ⟨v, by simp [g, hb0]⟩
  have hmem : f v0 ∈ univ.image f := mem_image_of_mem _ (mem_univ _)
  have hc1 := card_le_card hsub1
  have hc2 := card_le_card hsub2
  rw [card_erase_of_mem hmem, hm] at hc1 hc2
  have hcr : E.filter (fun e => g e.1 ≠ g e.2) ⊆
      (E.filter (fun e => f e.1 ≠ f e.2)).erase (x, y) := by
    intro e he
    simp only [mem_filter] at he
    refine mem_erase.2 ⟨?_, mem_filter.2 ⟨he.1, ?_⟩⟩
    · rintro rfl
      exact he.2 hgx
    · intro h
      apply he.2
      simp only [g, h]
  have hcr2 := card_le_card hcr
  have hxyf : (x, y) ∈ E.filter (fun e => f e.1 ≠ f e.2) := mem_filter.2 ⟨hxy, hcross⟩
  rw [card_erase_of_mem hxyf] at hcr2
  have hpos : 0 < (E.filter (fun e => f e.1 ≠ f e.2)).card := card_pos.2 ⟨_, hxyf⟩
  have := ih _ (by omega) g rfl
  omega

/-- Invariant of Prim traces. -/
theorem prim_inv {w : V → V → ℝ} {root : V} {S : Finset V} {F : Finset (V × V)}
    (h : Prim w root S F) :
    root ∈ S ∧ F.card + 1 = S.card ∧ (∀ t ∈ F, t.1 ∈ S ∧ t.2 ∈ S) ∧
    (∀ v ∈ S, Linked F root v) ∧
    ∃ cut : V × V → Finset V, (∀ t ∈ F, cut t ⊆ S ∧ root ∈ cut t ∧ t.1 ∈ cut t ∧
        t.2 ∉ cut t ∧ ∀ x ∈ cut t, ∀ y ∉ cut t, w t.1 t.2 ≤ w x y) ∧
      ∀ t ∈ F, ∀ s ∈ F, t ≠ s →
        (t.2 ∈ cut s ∧ cut t ⊆ cut s) ∨ (s.2 ∈ cut t ∧ cut s ⊆ cut t) := by
  induction h with
  | start =>
    refine ⟨mem_singleton_self _, by simp, by simp, ?_, fun _ => ∅, by simp, by simp⟩
    intro v hv
    rw [mem_singleton.1 hv]
    exact linked_refl _ _
  | @step S F a b prev ha hb light ih =>
    obtain ⟨hr, hc, hFS, hL, cut, hcut, hch⟩ := ih
    have hnot : (a, b) ∉ F := fun hm => hb (hFS _ hm).2
    have hne : ∀ t ∈ F, t ≠ (a, b) := fun t ht h => hnot (h ▸ ht)
    refine ⟨mem_insert_of_mem hr, ?_, ?_, ?_, fun t => if t = (a, b) then S else cut t, ?_, ?_⟩
    · rw [card_insert_of_notMem hnot, card_insert_of_notMem hb, hc]
    · intro t ht
      rcases mem_insert.1 ht with rfl | ht
      · exact ⟨mem_insert_of_mem ha, mem_insert_self _ _⟩
      · exact ⟨mem_insert_of_mem (hFS t ht).1, mem_insert_of_mem (hFS t ht).2⟩
    · intro v hv
      have hmono : F ⊆ insert (a, b) F := subset_insert _ _
      rcases mem_insert.1 hv with rfl | hv
      · exact linked_trans (linked_mono hmono (hL a ha)) (linked_edge (mem_insert_self _ _))
      · exact linked_mono hmono (hL v hv)
    · intro t ht
      rcases mem_insert.1 ht with rfl | ht
      · simp only [if_true]
        exact ⟨subset_insert _ _, hr, ha, hb, light⟩
      · simp only [hne t ht, if_false]
        obtain ⟨h1, h2, h3, h4, h5⟩ := hcut t ht
        exact ⟨h1.trans (subset_insert _ _), h2, h3, h4, h5⟩
    · intro t ht s hs hts
      rcases mem_insert.1 ht with rfl | ht <;> rcases mem_insert.1 hs with rfl | hs
      · exact absurd rfl hts
      · right
        simp only [if_true, hne s hs, if_false]
        exact ⟨(hFS s hs).2, (hcut s hs).1⟩
      · left
        simp only [if_true, hne t ht, if_false]
        exact ⟨(hFS t ht).2, (hcut t ht).1⟩
      · simp only [hne t ht, hne s hs, if_false]
        exact hch t ht s hs hts

/-- The label number of cuts containing `v` takes at least `#s + 1` values. -/
theorem hall_count [Fintype V] {ι : Type*} (s : Finset ι) (c : ι → Finset V) (b : ι → V)
    (r : V) (hr : ∀ i ∈ s, r ∈ c i) (hb : ∀ i ∈ s, b i ∉ c i)
    (hch : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → (b i ∈ c j ∧ c i ⊆ c j) ∨ (b j ∈ c i ∧ c j ⊆ c i)) :
    s.card + 1 ≤ (univ.image (fun v => (s.filter (fun i => v ∈ c i)).card)).card := by
  classical
  set f : V → ℕ := fun v => (s.filter (fun i => v ∈ c i)).card with hf
  have hlt : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → b i ∈ c j → c i ⊆ c j → f (b j) < f (b i) := by
    intro i hi j hj hij hbij hcij
    apply card_lt_card
    rw [ssubset_iff_of_subset]
    · refine ⟨j, mem_filter.2 ⟨hj, hbij⟩, fun h => hb j hj (mem_filter.1 h).2⟩
    · intro t ht
      obtain ⟨hts, htc⟩ := mem_filter.1 ht
      refine mem_filter.2 ⟨hts, ?_⟩
      by_cases htj : j = t
      · subst htj; exact hbij
      · rcases hch j hj t hts htj with h | h
        · exact h.2 hbij
        · exact absurd (h.2 htc) (hb j hj)
  have hroot : f r = s.card := by
    simp only [hf]
    rw [filter_true_of_mem (fun i hi => hr i hi)]
  have hbi : ∀ i ∈ s, f (b i) < s.card := by
    intro i hi
    apply card_lt_card
    rw [ssubset_iff_of_subset (filter_subset _ _)]
    exact ⟨i, hi, fun h => hb i hi (mem_filter.1 h).2⟩
  have hinj : Set.InjOn (fun i => f (b i)) s := by
    intro i hi j hj hfij
    by_contra hij
    simp only at hfij
    rcases hch i hi j hj hij with h | h
    · have := hlt i hi j hj hij h.1 h.2; omega
    · have := hlt j hj i hi (Ne.symm hij) h.1 h.2; omega
  have hsub : insert s.card (s.image (fun i => f (b i))) ⊆ univ.image f := by
    intro x hx
    rcases mem_insert.1 hx with rfl | hx
    · rw [← hroot]; exact mem_image_of_mem _ (mem_univ _)
    · obtain ⟨i, _, rfl⟩ := mem_image.1 hx
      exact mem_image_of_mem _ (mem_univ _)
  have hnm : s.card ∉ s.image (fun i => f (b i)) := by
    intro h
    obtain ⟨i, hi, he⟩ := mem_image.1 h
    have := hbi i hi
    omega
  have := card_le_card hsub
  rw [card_insert_of_notMem hnm, card_image_of_injOn hinj] at this
  exact this

/-- Every complete Prim trace is a minimum spanning edge set. -/
theorem prim_mst [Fintype V] {w : V → V → ℝ} (hw : ∀ x y, w x y = w y x) {root : V}
    {T : Finset (V × V)} (h : Prim w root univ T) : MST w T := by
  obtain ⟨hr, hc, _, hL, cut, hcut, hch⟩ := prim_inv h
  have hspan : Spans T := fun x y =>
    linked_trans (linked_symm (hL x (mem_univ _))) (hL y (mem_univ _))
  have hlow : ∀ E : Finset (V × V), Spans E → T.card ≤ E.card := by
    intro E hE
    have h1 := card_image_le hE _ (id : V → V) rfl
    rw [image_id, card_univ] at h1
    have h2 := card_filter_le E (fun e : V × V => id e.1 ≠ id e.2)
    rw [card_univ] at hc
    omega
  refine ⟨hspan, hlow, ?_⟩
  intro E hE hcard
  let tt : {t // t ∈ T} → Finset (V × V) :=
    fun t => E.filter (fun e => (e.1 ∈ cut t.1 ↔ e.2 ∉ cut t.1))
  have hall : ∀ s : Finset {t // t ∈ T}, s.card ≤ (s.biUnion tt).card := by
    intro s
    have h1 := hall_count s (fun t => cut t.1) (fun t => t.1.2) root
      (fun t _ => (hcut t.1 t.2).2.1) (fun t _ => (hcut t.1 t.2).2.2.2.1)
      (fun t _ u _ htu => hch t.1 t.2 u.1 u.2 (fun h => htu (Subtype.ext h)))
    have h2 := card_image_le hE _
      (fun v => (s.filter (fun i => v ∈ cut i.1)).card) rfl
    have h3 : E.filter (fun e => (s.filter (fun i => e.1 ∈ cut i.1)).card ≠
        (s.filter (fun i => e.2 ∈ cut i.1)).card) ⊆ s.biUnion tt := by
      intro e he
      obtain ⟨heE, hne⟩ := mem_filter.1 he
      rw [mem_biUnion]
      by_contra hno
      push Not at hno
      apply hne
      congr 1
      apply filter_congr
      intro i hi
      have := hno i hi
      simp only [tt, mem_filter, not_and] at this
      have := this heE
      tauto
    have := card_le_card h3
    omega
  obtain ⟨φ, hφi, hφ⟩ := (all_card_le_biUnion_card_iff_exists_injective tt).1 hall
  have hφE : ∀ t, φ t ∈ E := fun t => (mem_filter.1 (hφ t)).1
  have hφw : ∀ t : {t // t ∈ T}, w t.1.1 t.1.2 ≤ w (φ t).1 (φ t).2 := by
    intro t
    have hx := (mem_filter.1 (hφ t)).2
    obtain ⟨_, _, _, _, hl⟩ := hcut t.1 t.2
    by_cases h1 : (φ t).1 ∈ cut t.1
    · exact hl _ h1 _ (hx.1 h1)
    · have h2 : (φ t).2 ∈ cut t.1 := by
        by_contra h2
        exact h1 (hx.2 h2)
      rw [hw (φ t).1]
      exact hl _ h2 _ h1
  have himg : univ.image φ = E := by
    apply eq_of_subset_of_card_le
    · intro e he
      obtain ⟨t, _, rfl⟩ := mem_image.1 he
      exact hφE t
    · rw [card_image_of_injective _ hφi, card_univ, Fintype.card_coe, hcard]
  unfold cost
  rw [← himg, sum_image (fun x _ y _ hxy => hφi hxy), ← sum_coe_sort T]
  exact sum_le_sum (fun t _ => hφw t)

theorem light_exists [Fintype V] (w : V → V → ℝ) {S : Finset V} {root : V} (hr : root ∈ S)
    (hS : S ≠ univ) : ∃ a ∈ S, ∃ b ∉ S, ∀ x ∈ S, ∀ y ∉ S, w a b ≤ w x y := by
  obtain ⟨b0, hb0⟩ : ∃ b, b ∉ S := by
    by_contra h
    push Not at h
    exact hS (eq_univ_iff_forall.2 h)
  obtain ⟨e, he, hmin⟩ := (S ×ˢ Sᶜ).exists_min_image (fun e => w e.1 e.2)
    ⟨(root, b0), by simp [hr, hb0]⟩
  rw [mem_product, mem_compl] at he
  exact ⟨e.1, he.1, e.2, he.2, fun x hx y hy => hmin (x, y) (by simp [hx, hy])⟩

theorem prim_exists [Fintype V] (w : V → V → ℝ) (root : V) (Q : V × V → Prop)
    (hQ : ∀ S : Finset V, root ∈ S → S ≠ univ →
      ∃ a ∈ S, ∃ b ∉ S, Q (a, b) ∧ ∀ x ∈ S, ∀ y ∉ S, w a b ≤ w x y) :
    ∃ T, Prim w root univ T ∧ ∀ e ∈ T, Q e := by
  have key : ∀ m : ℕ, ∃ S F, Prim w root S F ∧ (∀ e ∈ F, Q e) ∧ (S = univ ∨ m + 1 ≤ S.card) := by
    intro m
    induction m with
    | zero => exact ⟨{root}, ∅, Prim.start, by simp, Or.inr (by simp)⟩
    | succ m ih =>
      obtain ⟨S, F, hP, hQF, hS⟩ := ih
      by_cases hU : S = univ
      · exact ⟨S, F, hP, hQF, Or.inl hU⟩
      · obtain ⟨a, ha, b, hb, hq, hl⟩ := hQ S (prim_inv hP).1 hU
        refine ⟨insert b S, insert (a, b) F, Prim.step hP ha hb hl, ?_, Or.inr ?_⟩
        · intro e he
          rcases mem_insert.1 he with rfl | he
          · exact hq
          · exact hQF e he
        · rw [card_insert_of_notMem hb]
          rcases hS with h | h
          · exact absurd h hU
          · omega
  obtain ⟨S, F, hP, hQF, hS⟩ := key (Fintype.card V)
  rcases hS with rfl | hS
  · exact ⟨F, hP, hQF⟩
  · exact absurd (card_le_univ S) (by omega)

theorem kept_light [Fintype V] (w : V → V → ℝ) (hw : ∀ x y, w x y = w y x) (k : ℕ)
    (N : V → Finset V) (hN : Nearest w k N) (hk : Fintype.card V / 2 ≤ k) {S : Finset V}
    {root : V} (hr : root ∈ S) (hS : S ≠ univ) :
    ∃ a ∈ S, ∃ b ∉ S, Kept N a b ∧ ∀ x ∈ S, ∀ y ∉ S, w a b ≤ w x y := by
  obtain ⟨a, ha, b, hb, hl⟩ := light_exists w hr hS
  by_cases hA : ∃ y ∈ N a, y ∉ S
  · obtain ⟨y, hy, hyS⟩ := hA
    by_cases hbN : b ∈ N a
    · exact ⟨a, ha, b, hb, Or.inl hbN, hl⟩
    have hab : b ≠ a := fun h => hb (h ▸ ha)
    have h1 : w a y ≤ w a b := (hN a).2.2 y hy b hab hbN
    exact ⟨a, ha, y, hyS, Or.inl hy, fun x hx z hz => h1.trans (hl x hx z hz)⟩
  by_cases hB : ∃ y ∈ N b, y ∈ S
  · obtain ⟨y, hy, hyS⟩ := hB
    by_cases haN : a ∈ N b
    · exact ⟨a, ha, b, hb, Or.inr haN, hl⟩
    have hab : a ≠ b := fun h => hb (h ▸ ha)
    have h1 : w b y ≤ w b a := (hN b).2.2 y hy a hab haN
    refine ⟨y, hyS, b, hb, Or.inr hy, fun x hx z hz => ?_⟩
    calc w y b = w b y := hw y b
      _ ≤ w b a := h1
      _ = w a b := hw b a
      _ ≤ w x z := hl x hx z hz
  push Not at hA hB
  have h1 : N a ⊆ S.erase a := fun y hy => mem_erase.2 ⟨fun h => (hN a).1 (h ▸ hy), hA y hy⟩
  have h2 : N b ⊆ Sᶜ.erase b := fun y hy =>
    mem_erase.2 ⟨fun h => (hN b).1 (h ▸ hy), mem_compl.2 (hB y hy)⟩
  have c1 : (N a).card ≤ S.card - 1 := (card_le_card h1).trans (card_erase_of_mem ha).le
  have c2 : (N b).card ≤ Sᶜ.card - 1 :=
    (card_le_card h2).trans (card_erase_of_mem (mem_compl.2 hb)).le
  have ka : (N a).card = k := (hN a).2.1
  have kb : (N b).card = k := (hN b).2.1
  have c3 : 1 ≤ S.card := card_pos.2 ⟨a, ha⟩
  have c3' : 1 ≤ Sᶜ.card := card_pos.2 ⟨b, mem_compl.2 hb⟩
  have c4 : Sᶜ.card + S.card = Fintype.card V := card_compl_add_card S
  omega

end general

theorem exists_out {α : Type*} [DecidableEq α] (A B : Finset α) (y : α) (hy : y ∈ B)
    (hyA : y ∉ A) (hc : B.card < A.card + 1) : ∃ z ∈ A, z ∉ B := by
  by_contra h
  push Not at h
  have hs : insert y A ⊆ B := by
    intro z hz
    rcases mem_insert.1 hz with rfl | hz
    · exact hy
    · exact h z hz
  have := card_le_card hs
  rw [card_insert_of_notMem hyA] at this
  omega

theorem line_injective (l r : ℕ) : Function.Injective (@line l r) := by
  intro a b h
  rcases a with i | i <;> rcases b with j | j <;> simp only [line] at h
  · exact congrArg Sum.inl (Fin.ext (by omega))
  · have := i.isLt; omega
  · have := j.isLt; omega
  · exact congrArg Sum.inr (Fin.ext (by omega))

theorem side {k l r : ℕ} (hl : k < l) (hr : k < r) (N : TwoClouds l r → Finset (TwoClouds l r))
    (hN : Nearest lineWeight k N) : ∀ x, ∀ y ∈ N x, bank y = bank x := by
  intro x y hy
  rcases x with i | i <;> rcases y with j | j
  · rfl
  · exfalso
    obtain ⟨z, hzA, hzN⟩ := exists_out
      ((univ.erase i).image (fun a => (Sum.inl a : TwoClouds l r))) (N (.inl i)) (.inr j) hy
      (by simp) (by
        rw [card_image_of_injective _ Sum.inl_injective, card_erase_of_mem (mem_univ _),
          card_univ, Fintype.card_fin, (hN _).2.1]
        omega)
    simp only [mem_image, mem_erase, mem_univ, and_true] at hzA
    obtain ⟨i', hi', rfl⟩ := hzA
    have := (hN (.inl i)).2.2 (.inr j) hy (.inl i') (by simpa using hi') hzN
    simp only [lineWeight, line] at this
    have := i.isLt
    have := i'.isLt
    omega
  · exfalso
    obtain ⟨z, hzA, hzN⟩ := exists_out
      ((univ.erase i).image (fun a => (Sum.inr a : TwoClouds l r))) (N (.inr i)) (.inl j) hy
      (by simp) (by
        rw [card_image_of_injective _ Sum.inr_injective, card_erase_of_mem (mem_univ _),
          card_univ, Fintype.card_fin, (hN _).2.1]
        omega)
    simp only [mem_image, mem_erase, mem_univ, and_true] at hzA
    obtain ⟨i', hi', rfl⟩ := hzA
    have := (hN (.inr i)).2.2 (.inl j) hy (.inr i') (by simpa using hi') hzN
    simp only [lineWeight, line] at this
    have := i.isLt
    have := i'.isLt
    have := j.isLt
    omega
  · rfl

theorem clouds (k l r : ℕ) (hl : k < l) (hr : k < r) (N : TwoClouds l r → Finset (TwoClouds l r))
    (hN : Nearest lineWeight k N) :
    ¬∃ E : Finset (TwoClouds l r × TwoClouds l r), Spans E ∧ ∀ e ∈ E, Kept N e.1 e.2 := by
  have hs := side hl hr N hN
  rintro ⟨E, hE, hK⟩
  have hc : Closed E (fun v => bank v = true) := by
    intro x y hxy
    have := hK _ hxy
    simp only [Kept] at this
    rcases this with h | h
    · show bank x = true ↔ bank y = true
      rw [hs x y h]
    · show bank x = true ↔ bank y = true
      rw [hs y x h]
  exact not_spans_of_closed _ hc (x := .inr ⟨0, by omega⟩) (y := .inl ⟨0, by omega⟩) rfl
    (by simp [bank]) hE

theorem fourteen_prim : ∀ j, j ≤ 13 → Prim Fourteen.w 0 (Fourteen.initial j) (Fourteen.path j)
  | 0, _ => by
    have h1 : Fourteen.initial 0 = {0} := by
      ext v
      simp only [Fourteen.initial, mem_filter, mem_univ, true_and, mem_singleton, Fin.ext_iff]
      simp
    have h2 : Fourteen.path 0 = ∅ := by
      ext e
      simp [Fourteen.path]
    rw [h1, h2]
    exact Prim.start
  | j + 1, hj => by
    have ih := fourteen_prim j (by omega)
    have h1 : Fourteen.initial (j + 1) = insert ⟨j + 1, by omega⟩ (Fourteen.initial j) := by
      ext v
      simp only [Fourteen.initial, mem_filter, mem_univ, true_and, mem_insert, Fin.ext_iff]
      omega
    have h2 : Fourteen.path (j + 1) =
        insert (⟨j, by omega⟩, ⟨j + 1, by omega⟩) (Fourteen.path j) := by
      ext e
      simp only [Fourteen.path, mem_filter, mem_univ, true_and, mem_insert, Prod.ext_iff,
        Fin.ext_iff]
      omega
    rw [h1, h2]
    refine Prim.step ih ?_ ?_ ?_
    · simp [Fourteen.initial]
    · simp [Fourteen.initial]
    · intro x hx y hy
      simp only [Fourteen.initial, mem_filter, mem_univ, true_and] at hx hy
      simp only [Fourteen.w, Nat.cast_le, Fourteen.d, Fourteen.position, Nat.dist]
      split_ifs <;> omega

theorem fourteen_mst : MST Fourteen.w (Fourteen.path 13) := by
  have h := fourteen_prim 13 le_rfl
  have hu : Fourteen.initial 13 = univ := by
    ext v
    have := v.isLt
    simp only [Fourteen.initial, mem_filter, mem_univ, true_and, iff_true]
    omega
  rw [hu] at h
  exact prim_mst (fun x y => by simp only [Fourteen.w, Fourteen.d, Nat.dist_comm]) h

theorem fourteen_deg : ∀ v : Fourteen.V, (Finset.univ.filter (fun u : Fourteen.V =>
    (v, u) ∈ Fourteen.path 13 ∨ (u, v) ∈ Fourteen.path 13)).card ≤ 2 := by
  have hmem : ∀ a b : Fourteen.V, (a, b) ∈ Fourteen.path 13 ↔ a.val < 13 ∧ b.val = a.val + 1 := by
    intro a b
    simp [Fourteen.path]
  simp only [hmem]
  decide

theorem fourteen_nearest : Nearest Fourteen.d 6 Fourteen.six := by
  have hc : ∀ x : Fourteen.V, (Fourteen.six x).card = 6 := by decide
  intro x
  refine ⟨by simp [Fourteen.six], hc x, ?_⟩
  intro y hy z hzx hz
  simp only [Fourteen.six, mem_filter, mem_univ, true_and, not_and] at hy hz
  have hz' := hz hzx
  simp only [Fourteen.d, Fourteen.position, Nat.dist]
  have := x.isLt
  have := y.isLt
  have := z.isLt
  split_ifs <;> omega

theorem fourteen_split : ¬∃ E : Finset (Fourteen.V × Fourteen.V),
    Spans E ∧ ∀ e ∈ E, Kept Fourteen.six e.1 e.2 := by
  rintro ⟨E, hE, hK⟩
  have hc : Closed E (fun v : Fourteen.V => v.val < 7) := by
    intro x y hxy
    have := hK _ hxy
    simp only [Kept, Fourteen.six, mem_filter, mem_univ, true_and] at this
    rcases this with h | h
    · exact h.2
    · exact h.2.symm
  exact not_spans_of_closed _ hc (x := 0) (y := 7) (by decide) (by decide) hE

end OMA.P334613

theorem OMA.solution : type_of% @OMA.S_mo_334613.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro n root w hw
    obtain ⟨T, hT, -⟩ := OMA.P334613.prim_exists w root (fun _ => True) (fun S hr hS => by
      obtain ⟨a, ha, b, hb, hl⟩ := OMA.P334613.light_exists w hr hS
      exact ⟨a, ha, b, hb, trivial, hl⟩)
    exact ⟨T, hT, OMA.P334613.prim_mst hw hT⟩
  · intro n root w hw k N hN hk
    obtain ⟨T, hT, hK⟩ := OMA.P334613.prim_exists w root (fun e => OMA.S_mo_334613.Kept N e.1 e.2)
      (fun S hr hS => OMA.P334613.kept_light w hw k N hN (by simpa using hk) hr hS)
    exact ⟨T, OMA.P334613.prim_mst hw hT, hK⟩
  · intro k l r hl hr
    exact ⟨OMA.P334613.line_injective l r, fun N hN => OMA.P334613.clouds k l r hl hr N hN⟩
  · exact ⟨OMA.P334613.fourteen_mst, OMA.P334613.fourteen_deg, OMA.P334613.fourteen_nearest,
      OMA.P334613.fourteen_split⟩

