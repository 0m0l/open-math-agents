import OMAReductions.R_smith_longest_cycles_conjecture_R1_H1_R1

-- Credit: @dywsy21
-- The small-intersection theorem of M. Grötschel, On intersections of
-- longest cycles (1984). We use a shortest path with restricted ends:
-- it either joins corresponding arcs, or two arcs with no counterparts.
-- This restriction is needed. A path between arbitrary arcs need not
-- permit a pair of longer splicings, even with four common vertices.

open SimpleGraph OMA.S_smith_longest_cycles_conjecture
open OMA.R_smith_longest_cycles_conjecture_R1

namespace SmallIntersection

variable {V : Type} {G : SimpleGraph V} {a b c d : V} {L : ℕ}

-- A stretch of a walk, represented by its internal vertices.
def Span (G : SimpleGraph V) (a : V) (l : List V) (b : V) : Prop :=
  (a :: (l ++ [b])).IsChain G.Adj

lemma Span.flip {l : List V} (h : Span G a l b) : Span G b l.reverse a := by
  have q : (a :: (l ++ [b])).reverse.IsChain G.Adj :=
    List.isChain_reverse.mpr (List.IsChain.imp (fun _ _ hr => hr.symm) h)
  simpa [Span] using q

lemma Span.paste {l r : List V} (h : Span G a l b) (k : Span G b r c) :
    Span G a (l ++ b :: r) c := by
  unfold Span
  rw [List.append_assoc, List.cons_append, List.isChain_cons_split]
  exact ⟨h, k⟩

lemma Span.split {l r : List V} (h : Span G a (l ++ b :: r) c) :
    Span G a l b ∧ Span G b r c := by
  unfold Span at h
  rw [List.append_assoc, List.cons_append, List.isChain_cons_split] at h
  exact h

-- Allow also the degenerate closed walks of length at most two in the bound.
def Ceiling (G : SimpleGraph V) (L : ℕ) : Prop :=
  ∀ (a : V) (l : List V), Span G a l a → (a :: l).Nodup → l.length + 1 ≤ L

lemma ceiling_of_longest {n : ℕ} {H : SimpleGraph (Fin n)} {u : Fin n}
    {p : H.Walk u u} (hp : IsLongestCycle H p) : Ceiling H p.length := by
  intro x l hs hn
  by_cases hl : 3 ≤ l.length + 1
  · let w : H.Walk x x :=
      (Walk.ofSupport (x :: (l ++ [x])) (by simp) hs).copy rfl
        (List.getLast_append_singleton (x :: l))
    have hws : w.support = x :: (l ++ [x]) := by
      exact (Walk.support_copy (Walk.ofSupport (x :: (l ++ [x])) (by simp) hs)
        rfl (List.getLast_append_singleton (x :: l))).trans (Walk.support_ofSupport _ hs)
    have hwlen : w.length = l.length + 1 := by
      have le := w.length_support
      rw [hws] at le
      simp only [List.length_cons, List.length_append, List.length_nil] at le
      omega
    rw [← hwlen]
    apply hp.2
    apply Walk.isCycle_iff_isPath_tail_and_le_length.mpr
    refine ⟨?_, hwlen.symm ▸ hl⟩
    rw [Walk.isPath_def, w.support_tail_of_not_nil (Walk.not_nil_iff_lt_length.mpr
      (by omega)), hws, List.tail_cons, List.nodup_append_comm, List.singleton_append]
    exact hn
  · have := hp.1.three_le_length
    omega

lemma circumference {n k : ℕ} {H : SimpleGraph (Fin n)} {u : Fin n}
    [DecidableRel H.Adj] {p : H.Walk u u} (hp : IsLongestCycle H p) (hk : 3 ≤ k)
    (hdeg : ∀ x, k ≤ H.degree x) : k ≤ p.length := by
  classical
  let : Nonempty (Fin n) := ⟨u⟩
  obtain ⟨v, w, q, hq, hm⟩ := Walk.exists_isPath_forall_isPath_length_le_length H
  let A := (Finset.range (k - 1)).image q.getVert
  have hA : A.card < (H.neighborFinset v).card := by
    have h1 : A.card ≤ k - 1 := Finset.card_image_le.trans_eq (Finset.card_range _)
    have h2 : k ≤ (H.neighborFinset v).card := hdeg v
    omega
  obtain ⟨x, hx, hn⟩ := Finset.exists_mem_notMem_of_card_lt_card hA
  have hvx := (H.mem_neighborFinset v x).mp hx
  have hmem : x ∈ q.support := by
    by_contra he
    have hh := hm x w (Walk.cons hvx.symm q) (hq.cons he)
    simp at hh
  obtain ⟨i, hi, hiq⟩ := Walk.mem_support_iff_exists_getVert.mp hmem
  have hik : k - 1 ≤ i := le_of_not_gt fun h =>
    hn (Finset.mem_image.mpr ⟨i, Finset.mem_range.mpr h, hi⟩)
  have ha : H.Adj (q.getVert i) v := hi.symm ▸ hvx.symm
  let r := Walk.cons ha (q.take i)
  have hr : r.length = i + 1 := by
    simp only [r, Walk.length_cons, Walk.take_length, inf_eq_left.mpr hiq]
  have hcy : r.IsCycle := by
    apply Walk.isCycle_iff_isPath_tail_and_le_length.mpr
    refine ⟨?_, by omega⟩
    simpa [r] using hq.take i
  have := hp.2 _ r hcy
  omega

structure Arc (V : Type) where
  src : V
  dst : V
  mid : List V

def Arc.block (e : Arc V) := e.src :: e.mid
def Arc.len (e : Arc V) := e.mid.length + 1

def Sound (G : SimpleGraph V) (S : Finset V) (e : Arc V) : Prop :=
  e.src ∈ S ∧ e.dst ∈ S ∧ (∀ x ∈ e.mid, x ∉ S) ∧ Span G e.src e.mid e.dst

inductive Follow : V → List (Arc V) → V → Prop
  | nil (x) : Follow x [] x
  | cons {x y z : V} {l : List V} {r : List (Arc V)} (h : Follow y r z) :
      Follow x (⟨x, y, l⟩ :: r) z

variable {S : Finset V} {E F : List (Arc V)} {e f : Arc V}

lemma Follow.join (h : Follow a E b) (k : Follow b F c) : Follow a (E ++ F) c := by
  induction h with
  | nil => exact k
  | cons _ ih => exact .cons (ih k)

lemma Follow.atArc {A B : List (Arc V)} (h : Follow a (A ++ e :: B) b) :
    Follow a A e.src ∧ Follow e.dst B b := by
  induction A generalizing a with
  | nil =>
    cases h with
    | cons h => exact ⟨.nil _, h⟩
  | cons g A ih =>
    cases h with
    | cons h =>
      obtain ⟨p, q⟩ := ih h
      exact ⟨.cons p, q⟩

lemma pack (ha : a ∈ S) (hb : b ∈ S) (l r : List V)
    (hl : ∀ x ∈ l, x ∉ S) (h : Span G a (l ++ r) b) :
    ∃ E : List (Arc V), Follow a E b ∧ E.flatMap Arc.block = a :: (l ++ r) ∧
      ∀ e ∈ E, Sound G S e := by
  induction r generalizing a l with
  | nil =>
    rw [List.append_nil] at h ⊢
    refine ⟨[⟨a, b, l⟩], .cons (.nil _), by simp [Arc.block], ?_⟩
    intro e he
    rw [List.mem_singleton] at he
    subst e
    exact ⟨ha, hb, hl, h⟩
  | cons x r ih =>
    by_cases hx : x ∈ S
    · obtain ⟨p, q⟩ := h.split
      obtain ⟨E, hE, he, hv⟩ := ih hx [] (by simp) q
      refine ⟨⟨a, x, l⟩ :: E, .cons hE, ?_, ?_⟩
      · rw [List.flatMap_cons, he]
        rfl
      · intro g hg
        rcases List.mem_cons.mp hg with rfl | hg
        · exact ⟨ha, hx, hl, p⟩
        · exact hv _ hg
    · rw [← List.singleton_append (l := r), ← List.append_assoc] at h ⊢
      apply ih ha _ _ h
      intro y hy
      rcases List.mem_append.mp hy with hy | hy
      · exact hl _ hy
      · simpa [List.mem_singleton.mp hy] using hx

structure Tour (G : SimpleGraph V) (S : Finset V) (L : ℕ) (E : List (Arc V)) : Prop where
  closed : ∃ a, Follow a E a
  sound : ∀ e ∈ E, Sound G S e
  simple : (E.flatMap Arc.block).Nodup
  covers : ∀ x ∈ S, x ∈ E.flatMap Arc.block
  total : (E.flatMap Arc.block).length = L

lemma compress {n : ℕ} {H : SimpleGraph (Fin n)} {u : Fin n} {p : H.Walk u u}
    (hp : p.IsCycle) {T : Finset (Fin n)} (ht : T.Nonempty)
    (hsub : T ⊆ p.support.toFinset) :
    ∃ E, Tour H T p.length E ∧ ∀ x, x ∈ E.flatMap Arc.block ↔ x ∈ p.support := by
  obtain ⟨a, ha⟩ := ht
  have hap := List.mem_toFinset.mp (hsub ha)
  let q := p.rotate a hap
  have hq : q.IsCycle := hp.rotate hap
  have hqn : ¬q.Nil := Walk.not_nil_iff_lt_length.mpr (by have := hq.three_le_length; omega)
  let l := q.dropLast.support.tail
  have hd : q.dropLast.support = a :: l := walk_support_cons_tail _
  have hqs : q.support = a :: (l ++ [a]) := by
    rw [← Walk.support_dropLast_concat hqn, hd, List.cons_append]
  have hspan : Span H a l a := by
    unfold Span
    rw [← hqs]
    exact q.isChain_adj_support
  obtain ⟨E, hw, he, hs⟩ := pack ha ha [] l (by simp) hspan
  change E.flatMap Arc.block = a :: l at he
  have hmem : ∀ x, x ∈ E.flatMap Arc.block ↔ x ∈ p.support := by
    intro x
    rw [he, ← Walk.mem_support_rotate_iff p a hap, hqs]
    simp [or_comm]
  refine ⟨E, ⟨⟨a, hw⟩, hs, ?_, fun x hx => (hmem x).mpr
    (List.mem_toFinset.mp (hsub hx)), ?_⟩, hmem⟩
  · have hn := hq.support_nodup
    rw [hqs, List.tail_cons, List.nodup_append_comm, List.singleton_append] at hn
    rwa [he]
  · rw [he, ← hd, ← Walk.length_rotate p a hap]
    have h := q.length_support
    rw [← Walk.support_dropLast_concat hqn, List.length_append, List.length_singleton] at h
    exact Nat.add_right_cancel h

lemma Tour.cut (h : Tour G S L E) (he : e ∈ E) :
    ∃ R, Follow e.dst R e.src ∧ E.Perm (e :: R) := by
  obtain ⟨x, hc⟩ := h.closed
  obtain ⟨A, B, rfl⟩ := List.mem_iff_append.mp he
  have hh := hc.atArc
  exact ⟨B ++ A, hh.2.join hh.1, List.perm_middle.trans (List.Perm.cons _ List.perm_append_comm)⟩

lemma Tour.mid_nodup (h : Tour G S L E) (he : e ∈ E) : e.mid.Nodup :=
  (List.nodup_cons.mp ((List.nodup_flatMap.mp h.simple).1 _ he)).2

lemma Tour.unique (h : Tour G S L E) (he : e ∈ E) (hf : f ∈ E) {x : V}
    (hx : x ∈ e.mid) (hy : x ∈ f.mid) : e = f := by
  obtain ⟨R, _, hp⟩ := h.cut he
  rcases List.mem_cons.mp (hp.mem_iff.mp hf) with rfl | hf
  · rfl
  have hn := (hp.flatMap_right Arc.block).nodup h.simple
  rw [List.flatMap_cons, List.nodup_append] at hn
  exact False.elim (hn.2.2 x (List.mem_cons_of_mem _ hx) x
    (List.mem_flatMap.mpr ⟨f, hf, List.mem_cons_of_mem _ hy⟩) rfl)

lemma Tour.private_exists (h : Tour G S L E) (hlt : S.card < L) :
    ∃ e ∈ E, ∃ x, x ∈ e.mid := by
  classical
  have ht : S.card < (E.flatMap Arc.block).toFinset.card := by
    rwa [List.toFinset_card_of_nodup h.simple, h.total]
  obtain ⟨x, hx, hy⟩ := Finset.exists_mem_notMem_of_card_lt_card ht
  obtain ⟨e, he, hxe⟩ := List.mem_flatMap.mp (List.mem_toFinset.mp hx)
  refine ⟨e, he, x, (List.mem_cons.mp hxe).resolve_left ?_⟩
  exact fun heq => hy (heq.symm ▸ (h.sound _ he).1)

lemma starts_nodup (h : (E.flatMap Arc.block).Nodup) : (E.map Arc.src).Nodup := by
  induction E with
  | nil => simp
  | cons e E ih =>
    rw [List.flatMap_cons, Arc.block, List.cons_append, List.nodup_cons] at h
    rw [List.map_cons, List.nodup_cons]
    refine ⟨?_, ih (List.nodup_append.mp h.2).2.1⟩
    intro hh
    obtain ⟨f, hf, hfe⟩ := List.mem_map.mp hh
    exact h.1 (List.mem_append_right _ (List.mem_flatMap.mpr
      ⟨f, hf, List.mem_cons.mpr (.inl hfe.symm)⟩))

lemma Tour.starts (h : Tour G S L E) (x : V) : x ∈ E.map Arc.src ↔ x ∈ S := by
  constructor
  · intro hx
    obtain ⟨e, he, rfl⟩ := List.mem_map.mp hx
    exact (h.sound _ he).1
  · intro hx
    obtain ⟨e, he, hx'⟩ := List.mem_flatMap.mp (h.covers x hx)
    have heq := (List.mem_cons.mp hx').resolve_right fun hm => (h.sound _ he).2.2.1 x hm hx
    exact List.mem_map.mpr ⟨e, he, heq.symm⟩

lemma Follow.expand (h : Follow a E b) (hs : ∀ e ∈ E, Sound G S e) :
    ∃ l, E.flatMap Arc.block ++ [b] = a :: l ∧ (a :: l).IsChain G.Adj := by
  induction h with
  | nil x => exact ⟨[], rfl, .singleton _⟩
  | @cons x y z l r h ih =>
    obtain ⟨t, ht, hc⟩ := ih (fun e he => hs _ (List.mem_cons_of_mem _ he))
    refine ⟨l ++ y :: t, ?_, List.isChain_cons_split.mpr
      ⟨(hs _ List.mem_cons_self).2.2.2, hc⟩⟩
    simp only [List.flatMap_cons, Arc.block, List.append_assoc, ht, List.cons_append]

def Same (a b c d : V) : Prop := (a = c ∧ b = d) ∨ (a = d ∧ b = c)

lemma Same.symm (h : Same a b c d) : Same c d a b := by
  unfold Same at *
  tauto

def Parallel (e f : Arc V) : Prop := Same e.src e.dst f.src f.dst

lemma Parallel.symm (h : Parallel e f) : Parallel f e := Same.symm h

def Apart (E F : List (Arc V)) : Prop :=
  ∀ e ∈ E, ∀ f ∈ F, ∀ x ∈ e.mid, x ∉ f.mid

lemma Apart.symm (h : Apart E F) : Apart F E :=
  fun f hf e he x hx hy => h e he f hf x hy hx

lemma Tour.replace_le (h : Tour G S L E) (ht : Ceiling G L) (he : e ∈ E)
    {l : List V} (hs : Span G e.src l e.dst) (hn : l.Nodup)
    (hd : ∀ x ∈ l, x ∉ E.flatMap Arc.block) : l.length ≤ e.mid.length := by
  obtain ⟨R, hR, hp⟩ := h.cut he
  obtain ⟨t, ht', hc⟩ := hR.expand (G := G) (S := S) (fun g hg =>
    h.sound _ (hp.mem_iff.mpr (List.mem_cons_of_mem _ hg)))
  have hw : Span G e.src (l ++ R.flatMap Arc.block) e.src := by
    unfold Span
    rw [List.append_assoc, ht', List.isChain_cons_split]
    exact ⟨hs, hc⟩
  have perm := hp.flatMap_right Arc.block
  have hnd := perm.nodup h.simple
  have hlen := perm.length_eq
  simp only [List.flatMap_cons, Arc.block, List.cons_append] at hnd hlen
  have hnd' : (e.src :: (l ++ R.flatMap Arc.block)).Nodup := by
    have hd' : ∀ x ∈ l, x ∉ e.src :: (e.mid ++ R.flatMap Arc.block) :=
      fun x hx hx' => hd x hx (perm.mem_iff.mpr (by simpa [Arc.block] using hx'))
    rw [List.nodup_cons, List.mem_append, not_or, List.nodup_append]
    rw [List.nodup_cons, List.mem_append, not_or, List.nodup_append] at hnd
    refine ⟨⟨fun he' => hd' _ he' List.mem_cons_self, hnd.1.2⟩,
      hn, hnd.2.2.1, ?_⟩
    rintro x hx _ hy rfl
    exact hd' x hx (List.mem_cons_of_mem _ (List.mem_append_right _ hy))
  have hh := ht _ _ hw hnd'
  rw [h.total, List.length_cons, List.length_append] at hlen
  rw [List.length_append] at hh
  omega

lemma Tour.parallel_le (h : Tour G S L E) (k : Tour G S L F) (ht : Ceiling G L)
    (ha : Apart E F) (he : e ∈ E) (hf : f ∈ F) (hp : Parallel e f) :
    f.mid.length ≤ e.mid.length := by
  have hn := k.mid_nodup hf
  have hs := (k.sound _ hf).2.2.2
  have hd : ∀ x ∈ f.mid, x ∉ E.flatMap Arc.block := by
    intro x hx hx'
    obtain ⟨g, hg, hmem⟩ := List.mem_flatMap.mp hx'
    rcases List.mem_cons.mp hmem with rfl | hy
    · exact (k.sound _ hf).2.2.1 _ hx (h.sound _ hg).1
    · exact ha _ hg _ hf x hy hx
  rcases hp with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
  · exact h.replace_le ht he (by rw [h₁, h₂]; exact hs) hn hd
  · rw [← List.length_reverse]
    exact h.replace_le ht he (by rw [h₁, h₂]; exact hs.flip) (List.nodup_reverse.mpr hn)
      (fun x hx => hd x (List.mem_reverse.mp hx))

lemma Tour.parallel_eq (h : Tour G S L E) (k : Tour G S L F) (ht : Ceiling G L)
    (ha : Apart E F) (he : e ∈ E) (hf : f ∈ F) (hp : Parallel e f) :
    e.mid.length = f.mid.length :=
  le_antisymm (k.parallel_le h ht ha.symm hf he hp.symm) (h.parallel_le k ht ha he hf hp)

-- An eligible pair consists of corresponding arcs or two arcs without
-- counterparts. These are precisely the pairs over which we minimize.
def Unmatched (F : List (Arc V)) (e : Arc V) : Prop := ∀ f ∈ F, ¬ Parallel e f

def Eligible (E F : List (Arc V)) (e f : Arc V) : Prop :=
  Parallel e f ∨ (Unmatched F e ∧ Unmatched E f)

def Marks (E F : List (Arc V)) (x y : V) : Prop :=
  ∃ e ∈ E, ∃ f ∈ F, Eligible E F e f ∧ x ∈ e.mid ∧ y ∈ f.mid

lemma Marks.swap (h : Marks E F a b) : Marks F E b a := by
  obtain ⟨e, he, f, hf, h, ha, hb⟩ := h
  exact ⟨f, hf, e, he, h.imp Parallel.symm And.symm, hb, ha⟩

lemma Marks.ne (h : Marks E F a b) (k : Marks E F c d) (ha : Apart E F) : a ≠ d := by
  obtain ⟨e, he, _, _, _, hx, _⟩ := h
  obtain ⟨_, _, f, hf, _, _, hy⟩ := k
  exact fun hh => ha _ he _ hf a hx (hh ▸ hy)

lemma marks_exist (h : Tour G S L E) (k : Tour G S L F) (ht : Ceiling G L)
    (ha : Apart E F) (hlt : S.card < L) : ∃ x y, Marks E F x y := by
  classical
  obtain ⟨e, he, x, hx⟩ := h.private_exists hlt
  obtain ⟨f, hf, y, hy⟩ := k.private_exists hlt
  by_cases hm : Unmatched F e
  · by_cases hn : Unmatched E f
    · exact ⟨x, y, e, he, f, hf, .inr ⟨hm, hn⟩, hx, hy⟩
    · unfold Unmatched at hn
      push Not at hn
      obtain ⟨g, hg, hfg⟩ := hn
      have hlen := h.parallel_eq k ht ha hg hf hfg.symm
      obtain ⟨z, hz⟩ := List.exists_mem_of_ne_nil (l := g.mid) (by
        intro hh
        rw [hh, List.length_nil] at hlen
        exact (List.ne_nil_of_mem hy) (List.length_eq_zero_iff.mp hlen.symm))
      exact ⟨z, y, g, hg, f, hf, .inl hfg.symm, hz, hy⟩
  · unfold Unmatched at hm
    push Not at hm
    obtain ⟨g, hg, heg⟩ := hm
    have hlen := h.parallel_eq k ht ha he hg heg
    obtain ⟨z, hz⟩ := List.exists_mem_of_ne_nil (l := g.mid) (by
      intro hh
      rw [hh, List.length_nil] at hlen
      exact (List.ne_nil_of_mem hx) (List.length_eq_zero_iff.mp hlen))
    exact ⟨x, z, e, he, g, hg, .inl heg, hx, hz⟩

def Avoid (S : Finset V) (l : List V) : Prop := ∀ x ∈ l, x ∉ S

def Candidate (G : SimpleGraph V) (S : Finset V) (E F : List (Arc V)) (l : List V) : Prop :=
  l.IsChain G.Adj ∧ l.Nodup ∧ Avoid S l ∧ ∃ x ∈ l, ∃ y ∈ l, Marks E F x y

lemma candidate_exists {n k : ℕ} {H : SimpleGraph (Fin n)} {T : Finset (Fin n)}
    {A B : List (Arc (Fin n))} (hconn : IsKConnected H k) (hlt : T.card < k)
    (h : Tour H T L A) (g : Tour H T L B) (hm : ∃ x y, Marks A B x y) :
    ∃ l, Candidate H T A B l := by
  obtain ⟨x, y, hm⟩ := hm
  obtain ⟨e, he, f, hf, _, hx, hy⟩ := id hm
  have hx' := (h.sound _ he).2.2.1 _ hx
  have hy' := (g.sound _ hf).2.2.1 _ hy
  obtain ⟨_, u, hu, v, hv, p, hp, _, hq⟩ := exists_walk_avoiding_finset hconn hlt
    (Finset.singleton_nonempty x) (Finset.singleton_nonempty y)
    (Finset.disjoint_singleton_left.mpr hx') (Finset.disjoint_singleton_left.mpr hy')
  rw [Finset.mem_singleton] at hu hv
  subst u v
  exact ⟨p.support, p.isChain_adj_support, hp.support_nodup, hq, x,
    p.start_mem_support, y, p.end_mem_support, hm⟩

-- Removing either end of a shortest candidate destroys every marked pair.
lemma shortest_ends {r : List V} (h : Candidate G S E F (a :: (r ++ [b])))
    (hm : ∀ l, Candidate G S E F l → (a :: (r ++ [b])).length ≤ l.length)
    (hc : c ∈ a :: (r ++ [b])) (hd : d ∈ a :: (r ++ [b])) (hcd : Marks E F c d) :
    Same c d a b := by
  have hl : c = a ∨ d = a := by
    by_contra! hne
    have hh := hm (r ++ [b]) ⟨h.1.of_cons, (List.nodup_cons.mp h.2.1).2,
      fun x hx => h.2.2.1 x (List.mem_cons_of_mem _ hx), c,
      (List.mem_cons.mp hc).resolve_left hne.1, d, (List.mem_cons.mp hd).resolve_left hne.2, hcd⟩
    simp at hh
  have hr : c = b ∨ d = b := by
    by_contra! hne
    rw [← List.cons_append] at hc hd h
    have hh := hm (a :: r) ⟨h.1.left_of_append, (List.nodup_append.mp h.2.1).1,
      fun x hx => h.2.2.1 x (List.mem_append_left _ hx), c,
      (List.mem_append.mp hc).resolve_right (by simpa using hne.1), d,
      (List.mem_append.mp hd).resolve_right (by simpa using hne.2), hcd⟩
    simp at hh
  have hab : a ≠ b := fun heq => (List.nodup_cons.mp h.2.1).1 (by simp [heq])
  unfold Same
  grind

def Isolated (E F : List (Arc V)) (P : List V) (x y : V) : Prop :=
  ∀ u ∈ P, ∀ v ∈ P, Marks E F u v → u = x ∧ v = y

lemma Isolated.swap {P : List V} (h : Isolated E F P a b) : Isolated F E P b a :=
  fun u hu v hv hh => (h v hv u hu hh.swap).symm

lemma bridge (ha : Apart E F) (hc : ∃ l, Candidate G S E F l) :
    ∃ (x y : V) (r : List V), Span G x r y ∧ (x :: (r ++ [y])).Nodup ∧
      Avoid S (x :: (r ++ [y])) ∧ Marks E F x y ∧ Isolated E F (x :: (r ++ [y])) x y := by
  classical
  have hx : ∃ n, ∃ l, Candidate G S E F l ∧ l.length = n := by
    obtain ⟨l, h⟩ := hc
    exact ⟨_, l, h, rfl⟩
  obtain ⟨l, hl, hlen⟩ := Nat.find_spec hx
  have hmin : ∀ t, Candidate G S E F t → l.length ≤ t.length :=
    fun t ht => hlen ▸ Nat.find_min' hx ⟨t, ht, rfl⟩
  obtain ⟨x, hxl, y, hyl, hm⟩ := hl.2.2.2
  have hxy := hm.ne hm ha
  obtain ⟨a, s, rfl⟩ := List.exists_cons_of_ne_nil (List.ne_nil_of_mem hxl)
  have hs : s ≠ [] := by
    rintro rfl
    exact hxy ((List.mem_singleton.mp hxl).trans (List.mem_singleton.mp hyl).symm)
  obtain ⟨b, t, ht⟩ := List.exists_cons_of_ne_nil (List.reverse_ne_nil_iff.mpr hs)
  have he : s = t.reverse ++ [b] := by rw [← List.reverse_cons, ← ht, List.reverse_reverse]
  rw [he] at hl hmin hxl hyl
  have hends := shortest_ends hl hmin hxl hyl hm
  have only : Isolated E F (a :: (t.reverse ++ [b])) x y := by
    intro u hu v hv huv
    have hu' := shortest_ends hl hmin hu hv huv
    have hne := huv.ne hm ha
    unfold Same at hends hu'
    grind
  rcases hends with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact ⟨_, _, _, hl.1, hl.2.1, hl.2.2.1, hm, only⟩
  · have hr : x :: (t ++ [y]) = (y :: (t.reverse ++ [x])).reverse := by simp
    refine ⟨x, y, t, ?_, ?_, ?_, hm, ?_⟩
    · simpa only [List.reverse_reverse] using
        (Span.flip (show Span G y t.reverse x from hl.1))
    · rw [hr, List.nodup_reverse]
      exact hl.2.1
    · rw [hr]
      exact fun z hz => hl.2.2.1 _ (List.mem_reverse.mp hz)
    · rw [hr]
      exact fun u hu v hv => only u (List.mem_reverse.mp hu) v (List.mem_reverse.mp hv)

variable {P : List V} {x y : V}

def Clear (P : List V) (e : Arc V) : Prop := ∀ z ∈ e.mid, z ∉ P

lemma Isolated.only_end (i : Isolated E F P x y) (he : e ∈ E) (hf : f ∈ F)
    (hel : Eligible E F e f) (hy : y ∈ f.mid) (hyp : y ∈ P) :
    ∀ u ∈ e.mid, u ∈ P → u = x :=
  fun u hu hup => (i u hup y hyp ⟨e, he, f, hf, hel, hu, hy⟩).1

-- If a different arc meets the bridge, its parallel copy misses it.
lemma Isolated.mate_clear (h : Tour G S L E) (i : Isolated E F P x y)
    (he : e ∈ E) (hx : x ∈ e.mid) {g j : Arc V} (hg : g ∈ E) (hj : j ∈ F)
    (hne : g ≠ e) (ht : ¬ Clear P g) (hp : Parallel g j) : Clear P j := by
  unfold Clear at ht
  push Not at ht
  obtain ⟨u, hu, hup⟩ := ht
  intro v hv hvp
  have hu' := (i u hup v hvp ⟨g, hg, j, hj, .inl hp, hu, hv⟩).1
  exact hne (h.unique hg he hu (hu'.symm ▸ hx))

lemma Isolated.side (i : Isolated E F P x y) (h : Tour G S L E) (f : Arc V)
    (he : e ∈ E) (hx : x ∈ e.mid) :
    (∀ g ∈ E, g ≠ e → Unmatched F g → Clear P g) ∨
    (∀ j ∈ F, j ≠ f → Unmatched E j → Clear P j) := by
  by_cases hleft : ∀ g ∈ E, g ≠ e → Unmatched F g → Clear P g
  · exact .inl hleft
  right
  unfold Clear at hleft
  push Not at hleft
  obtain ⟨g, hg, hne, hgm, u, hu, hup⟩ := hleft
  intro j hj _ hjm v hv hvp
  have hu' := (i u hup v hvp ⟨g, hg, j, hj, .inr ⟨hgm, hjm⟩, hu, hv⟩).1
  exact hne (h.unique hg he hu (hu'.symm ▸ hx))

lemma Isolated.unmatched_side (i : Isolated E F P x y) (h : Tour G S L E)
    (he : e ∈ E) (hf : f ∈ F) (hx : x ∈ e.mid) (hy : y ∈ f.mid) (hyp : y ∈ P)
    (hm : Unmatched E f) : ∀ g ∈ E, g ≠ e → Unmatched F g → Clear P g := by
  intro g hg hne hgm u hu hup
  have heq := i.only_end hg hf (.inr ⟨hgm, hm⟩) hy hyp u hu hup
  exact hne (h.unique hg he hu (heq.symm ▸ hx))

-- A weighted path on the marked vertices. The list records exactly the
-- marked vertices between the two endpoints, in order.
inductive Route (R : V → V → ℕ → Prop) : V → List V → V → ℕ → Prop
  | one {a b : V} {m : ℕ} : R a b m → Route R a [] b m
  | more {a b c : V} {l : List V} {m n : ℕ} :
      R a b m → Route R b l c n → Route R a (b :: l) c (m + n)

variable {R R' : V → V → ℕ → Prop} {l r : List V} {m n : ℕ}

def Full (S : Finset V) (a : V) (l : List V) (b : V) : Prop :=
  (a :: (l ++ [b])).Nodup ∧ (∀ x, x ∈ a :: (l ++ [b]) ↔ x ∈ S)

lemma Full.card (h : Full S a l b) : S.card = l.length + 2 := by
  classical
  have he : (a :: (l ++ [b])).toFinset = S := by
    ext z
    rw [List.mem_toFinset, h.2]
  rw [← he, List.toFinset_card_of_nodup h.1]
  simp

lemma Full.ends (h : Full S a l b) : a ∈ S ∧ b ∈ S ∧ a ≠ b :=
  ⟨(h.2 a).mp List.mem_cons_self, (h.2 b).mp (by simp), fun heq =>
    (List.nodup_cons.mp h.1).1 (by simp [heq])⟩

lemma Follow.route (h : Follow a E b) (hne : E ≠ [])
    (hs : ∀ e ∈ E, R e.src e.dst e.len) :
    ∃ l, E.map Arc.src = a :: l ∧ Route R a l b (E.flatMap Arc.block).length := by
  induction h with
  | nil => exact (hne rfl).elim
  | @cons x y z l r h ih =>
    have he := hs _ List.mem_cons_self
    by_cases hr : r = []
    · subst r
      cases h
      refine ⟨[], rfl, ?_⟩
      simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil]
      exact .one he
    · obtain ⟨t, ht, hrt⟩ := ih hr (fun g hg => hs _ (List.mem_cons_of_mem _ hg))
      refine ⟨y :: t, by rw [List.map_cons, ht], ?_⟩
      rw [List.flatMap_cons, List.length_append]
      exact .more he hrt

lemma Tour.rest (h : Tour G S L E) (htwo : 2 ≤ S.card) (he : e ∈ E)
    (hs : ∀ g ∈ E, g ≠ e → R g.src g.dst g.len) :
    ∃ l n, Full S e.dst l e.src ∧ Route R e.dst l e.src n ∧ e.len + n = L := by
  obtain ⟨A, hA, hp⟩ := h.cut he
  have hn := (hp.map Arc.src).nodup (starts_nodup h.simple)
  have hmem : ∀ x, x ∈ e.src :: A.map Arc.src ↔ x ∈ S :=
    fun x => (hp.map Arc.src).mem_iff.symm.trans (h.starts x)
  have hne : A ≠ [] := by
    classical
    rintro rfl
    have hS : S = {e.src} := by
      ext x
      rw [← hmem]
      simp
    rw [hS, Finset.card_singleton] at htwo
    omega
  obtain ⟨l, hl, hr⟩ := hA.route (R := R) hne (by
    intro g hg
    refine hs _ (hp.mem_iff.mpr (List.mem_cons_of_mem _ hg)) ?_
    intro heq
    subst g
    exact (List.nodup_cons.mp hn).1 (List.mem_map.mpr ⟨_, hg, rfl⟩))
  refine ⟨l, _, ⟨?_, ?_⟩, hr, ?_⟩
  · rw [← List.cons_append, List.nodup_append_comm, List.singleton_append, ← hl]
    exact hn
  · intro x
    rw [← hmem, hl]
    simp only [List.mem_cons, List.mem_append]
    tauto
  · have hv := (hp.flatMap_right Arc.block).length_eq
    rw [h.total, List.flatMap_cons, List.length_append] at hv
    exact hv.symm

-- A link can be traversed in either direction. Its interior is disjoint
-- from the chosen bridge P. It can come from either original cycle.
def Link (K : List (Arc V)) (P : List V) (a b : V) (m : ℕ) : Prop :=
  ∃ e ∈ K, Clear P e ∧ Same a b e.src e.dst ∧ e.len = m

variable {K : List (Arc V)}

lemma Link.rev (h : Link K P a b n) : Link K P b a n := by
  obtain ⟨g, hg, hc, hh, hl⟩ := h
  exact ⟨g, hg, hc, by unfold Same at *; tauto, hl⟩

lemma Isolated.link (i : Isolated E F P x y) (h : Tour G S L E) (k : Tour G S L F)
    (ht : Ceiling G L) (ha : Apart E F) (he : e ∈ E) (hx : x ∈ e.mid)
    (hK : E ⊆ K) (kK : F ⊆ K)
    (hs : ∀ g ∈ E, g ≠ e → Unmatched F g → Clear P g) :
    ∀ g ∈ E, g ≠ e → Link K P g.src g.dst g.len := by
  classical
  intro g hg hne
  by_cases hc : Clear P g
  · exact ⟨g, hK hg, hc, .inl ⟨rfl, rfl⟩, rfl⟩
  have hm : ¬ Unmatched F g := fun hu => hc (hs g hg hne hu)
  unfold Unmatched at hm
  push Not at hm
  obtain ⟨j, hj, hp⟩ := hm
  exact ⟨j, kK hj, i.mate_clear h he hx hg hj hne hc hp, hp,
    congrArg (· + 1) (h.parallel_eq k ht ha hg hj hp).symm⟩

-- The union of the two decompositions has pairwise disjoint interiors.
structure Pool (G : SimpleGraph V) (S : Finset V) (K : List (Arc V)) : Prop where
  sound : ∀ e ∈ K, Sound G S e
  nodup : ∀ e ∈ K, e.mid.Nodup
  unique : ∀ e ∈ K, ∀ f ∈ K, ∀ z ∈ e.mid, z ∈ f.mid → e = f

lemma pool (h : Tour G S L E) (k : Tour G S L F) (ha : Apart E F) : Pool G S (E ++ F) := by
  constructor
  · intro g hg
    exact (List.mem_append.mp hg).elim (h.sound _) (k.sound _)
  · intro g hg
    exact (List.mem_append.mp hg).elim h.mid_nodup k.mid_nodup
  · intro g hg j hj z hz hz'
    rcases List.mem_append.mp hg with hg | hg <;> rcases List.mem_append.mp hj with hj | hj
    · exact h.unique hg hj hz hz'
    · exact (ha _ hg _ hj _ hz hz').elim
    · exact (ha _ hj _ hg _ hz' hz).elim
    · exact k.unique hg hj hz hz'

-- A vertex used to realize a route is either marked, or internal to
-- a clear arc with both endpoints on the route.
def Used (S : Finset V) (K : List (Arc V)) (P T : List V) (z : V) : Prop :=
  (z ∈ S ∧ z ∈ T) ∨ ∃ g ∈ K, Clear P g ∧ z ∈ g.mid ∧ g.src ∈ T ∧ g.dst ∈ T

lemma Used.mono {T U : List V} {z : V} (h : Used S K P T z) (hTU : T ⊆ U) :
    Used S K P U z := by
  rcases h with ⟨hs, ht⟩ | ⟨g, hg, hc, hz, h₁, h₂⟩
  · exact .inl ⟨hs, hTU ht⟩
  · exact .inr ⟨g, hg, hc, hz, hTU h₁, hTU h₂⟩

lemma Link.open_up (q : Pool G S K) (h : Link K P a b n) (T : List V)
    (ha : a ∉ T) (hb : b ∈ T) :
    b ∈ S ∧ ∃ l, Span G a l b ∧ l.length + 1 = n ∧ (a :: l).Nodup ∧
      ∀ z ∈ a :: l, Used S K P (a :: T) z ∧ ¬Used S K P T z := by
  obtain ⟨g, hg, hc, hp, rfl⟩ := h
  obtain ⟨hu, hv, hm, hs⟩ := q.sound _ hg
  have has : a ∈ S ∧ b ∈ S := by unfold Same at hp; grind
  have hmid : ∃ l, Span G a l b ∧ l.length + 1 = g.len ∧ l.Nodup ∧ l ⊆ g.mid := by
    rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨g.mid, hs, rfl, q.nodup _ hg, List.Subset.refl _⟩
    · exact ⟨g.mid.reverse, hs.flip, by simp [Arc.len], List.nodup_reverse.mpr (q.nodup _ hg),
        fun _ hz => List.mem_reverse.mp hz⟩
  obtain ⟨l, hl, hl', hn, hsub⟩ := hmid
  refine ⟨has.2, l, hl, hl', List.nodup_cons.mpr
    ⟨fun hh => hm _ (hsub hh) has.1, hn⟩, ?_⟩
  intro z hz
  rcases List.mem_cons.mp hz with rfl | hz
  · refine ⟨.inl ⟨has.1, List.mem_cons_self⟩, ?_⟩
    rintro (⟨_, hh⟩ | ⟨j, hj, _, hh, _, _⟩)
    · exact ha hh
    · exact (q.sound _ hj).2.2.1 _ hh has.1
  · refine ⟨.inr ⟨g, hg, hc, hsub hz, ?_⟩, ?_⟩
    · unfold Same at hp
      simp only [List.mem_cons]
      grind
    · rintro (⟨hh, _⟩ | ⟨j, hj, _, hh, hu', hv'⟩)
      · exact hm _ (hsub hz) hh
      · have he := q.unique _ hg _ hj _ (hsub hz) hh
        subst j
        unfold Same at hp
        grind

lemma Route.inflate (q : Pool G S K) (h : Route (Link K P) a l b n)
    (hn : (a :: (l ++ [b])).Nodup) :
    ∃ t, Span G a t b ∧ t.length + 1 = n ∧ (a :: (t ++ [b])).Nodup ∧
      ∀ z ∈ a :: (t ++ [b]), Used S K P (a :: (l ++ [b])) z := by
  induction h with
  | @one a b m h =>
    obtain ⟨hb, t, ht, hlen, hnd, hu⟩ := h.open_up q [b]
      (List.nodup_cons.mp hn).1 List.mem_cons_self
    refine ⟨t, ht, hlen, ?_, ?_⟩
    · rw [← List.cons_append]
      refine List.nodup_append.mpr ⟨hnd, List.nodup_singleton _, ?_⟩
      rintro z hz w hw rfl
      rw [List.mem_singleton] at hw
      subst z
      exact (hu _ hz).2 (.inl ⟨hb, List.mem_cons_self⟩)
    · intro z hz
      rw [← List.cons_append] at hz
      rcases List.mem_append.mp hz with h | h
      · exact (hu _ h).1
      · rw [List.mem_singleton] at h
        subst z
        exact .inl ⟨hb, by simp⟩
  | @more a b c l m n h _ ih =>
    have hn' := List.nodup_cons.mp hn
    obtain ⟨_, t, ht, hlen, hnd, hu⟩ := h.open_up q (b :: (l ++ [c])) hn'.1 List.mem_cons_self
    obtain ⟨r, hr, hrlen, hrnd, hv⟩ := ih hn'.2
    refine ⟨t ++ b :: r, ht.paste hr, ?_, ?_, ?_⟩
    · rw [List.length_append, List.length_cons]
      omega
    · rw [List.append_assoc, List.cons_append, ← List.cons_append]
      refine List.nodup_append.mpr ⟨hnd, hrnd, ?_⟩
      rintro z hz w hw rfl
      exact (hu _ hz).2 (hv _ hw)
    · intro z hz
      rw [List.append_assoc, List.cons_append, ← List.cons_append] at hz
      rcases List.mem_append.mp hz with h | h
      · exact (hu _ h).1
      · exact (hv _ h).mono (fun _ hm => List.mem_cons_of_mem _ hm)

-- Splitting at a bridge endpoint gives two arms from the marked vertices.
def Arm (G : SimpleGraph V) (e : Arc V) (x a : V) (m : ℕ) : Prop :=
  ∃ t, Span G a t x ∧ t.length + 1 = m ∧ t.Nodup ∧ ∀ z ∈ t, z ∈ e.mid ∧ z ≠ x

lemma arms (h : Tour G S L E) (he : e ∈ E) (hx : x ∈ e.mid) :
    ∃ m n, Arm G e x e.src m ∧ Arm G e x e.dst n ∧ m + n = e.len := by
  obtain ⟨l, r, hr⟩ := List.mem_iff_append.mp hx
  have hs := (h.sound _ he).2.2.2
  have hn := h.mid_nodup he
  rw [hr] at hs hn
  obtain ⟨hl, ht, hd⟩ := List.nodup_append.mp hn
  obtain ⟨hx', hr'⟩ := List.nodup_cons.mp ht
  refine ⟨_, _, ⟨l, hs.split.1, rfl, hl, ?_⟩, ⟨r.reverse, hs.split.2.flip, rfl,
    List.nodup_reverse.mpr hr', ?_⟩, ?_⟩
  · intro z hz
    rw [hr]
    exact ⟨List.mem_append_left _ hz, hd _ hz _ List.mem_cons_self⟩
  · intro z hz
    rw [List.mem_reverse] at hz
    rw [hr]
    exact ⟨List.mem_append_right _ (List.mem_cons_of_mem _ hz), fun heq => hx' (heq ▸ hz)⟩
  · simp only [Arc.len, hr, List.length_append, List.length_cons, List.length_reverse]
    omega

lemma Used.off_bridge {T : List V} {z : V} (h : Used S K P T z) (hp : Avoid S P) :
    z ∉ P := by
  rintro hw
  rcases h with ⟨hs, _⟩ | ⟨g, _, hc, hz, _, _⟩
  · exact hp _ hw hs
  · exact hc _ hz hw

lemma Used.off_arc {T : List V} {z : V} (h : Used S K P T z) (q : Pool G S K)
    (he : e ∈ K) (hx : x ∈ e.mid) (hxp : x ∈ P) : z ∉ e.mid := by
  intro hw
  rcases h with ⟨hs, _⟩ | ⟨g, hg, hc, hz, _, _⟩
  · exact (q.sound _ he).2.2.1 _ hw hs
  · have hh := q.unique _ he _ hg _ hw hz
    subst g
    exact hc _ hx hxp

lemma nodup_join {s t : List V} (hs : s.Nodup) (ht : t.Nodup)
    (hd : ∀ z ∈ s, z ∉ t) : (s ++ t).Nodup := by
  refine List.nodup_append.mpr ⟨hs, ht, ?_⟩
  rintro z hz w hw rfl
  exact hd _ hz hw

lemma splice_bound {u v t : List V}
    (ht : Ceiling G L) (ha : Span G a u x) (hb : Span G b v y)
    (hp : Span G x r y) (hq : Span G a t b)
    (hn : ((a :: (t ++ [b])) ++ (v ++ (x :: (r ++ [y])).reverse ++ u.reverse)).Nodup) :
    u.length + 1 + (t.length + 1) + (v.length + 1) < L := by
  have hs := hq.paste (hb.paste (hp.flip.paste ha.flip))
  have hn' : (a :: (t ++ b :: (v ++ y :: (r.reverse ++ x :: u.reverse)))).Nodup := by
    simpa only [List.reverse_cons, List.reverse_append, List.reverse_nil,
      List.append_assoc, List.cons_append, List.singleton_append, List.nil_append] using hn
  have hh := ht a _ hs hn'
  simp only [List.length_append, List.length_cons, List.length_reverse] at hh
  omega

-- Every route between the chosen ends gives a strict inequality: its
-- two arms and the route, together with the positive-length bridge,
-- form a closed walk with distinct vertices before the last step.
def Bounds (R : V → V → ℕ → Prop) (S : Finset V) (L : ℕ)
    (A B : V → ℕ → Prop) : Prop :=
  ∀ {a b : V} {l : List V} {i j n : ℕ},
    A a i → B b j → Full S a l b → Route R a l b n → i + n + j < L

lemma bounds (h : Tour G S L E) (k : Tour G S L F) (ht : Ceiling G L) (ha : Apart E F)
    (he : e ∈ E) (hf : f ∈ F) (hx : x ∈ e.mid) (hy : y ∈ f.mid)
    (hs : Span G x r y) (hn : (x :: (r ++ [y])).Nodup) (hav : Avoid S (x :: (r ++ [y])))
    (hel : Eligible E F e f) (hi : Isolated E F (x :: (r ++ [y])) x y) :
    Bounds (Link (E ++ F) (x :: (r ++ [y]))) S L (Arm G e x) (Arm G f y) := by
  let p := x :: (r ++ [y])
  have hxp : x ∈ p := List.mem_cons_self
  have hyp : y ∈ p := by simp [p]
  have he' : e ∈ E ++ F := List.mem_append_left _ he
  have hf' : f ∈ E ++ F := List.mem_append_right _ hf
  have q := pool h k ha
  intro a b l i j n hu hv hl hr
  obtain ⟨u, hu, rfl, hnu, hmu⟩ := hu
  obtain ⟨v, hv, rfl, hnv, hmv⟩ := hv
  obtain ⟨t, ht', rfl, hnt, hmt⟩ := hr.inflate q hl.1
  apply splice_bound ht hu hv hs ht'
  have huv : ∀ z ∈ u, z ∉ p := fun z hz hzp =>
    (hmu _ hz).2 (hi.only_end he hf hel hy hyp _ (hmu _ hz).1 hzp)
  have hvv : ∀ z ∈ v, z ∉ p := fun z hz hzp =>
    (hmv _ hz).2 (hi.swap.only_end hf he (hel.imp Parallel.symm And.symm)
      hx hxp _ (hmv _ hz).1 hzp)
  refine nodup_join hnt (nodup_join
    (nodup_join hnv (List.nodup_reverse.mpr hn) ?_) (List.nodup_reverse.mpr hnu) ?_) ?_
  · intro z hz ht''
    exact hvv _ hz (List.mem_reverse.mp ht'')
  · intro z hz ht''
    rw [List.mem_reverse] at ht''
    rcases List.mem_append.mp hz with h | h
    · exact ha _ he _ hf _ (hmu _ ht'').1 (hmv _ h).1
    · exact huv _ ht'' (List.mem_reverse.mp h)
  · intro z hz hh
    have hz' := hmt _ hz
    rcases List.mem_append.mp hh with hh | hh
    · rcases List.mem_append.mp hh with hh | hh
      · exact hz'.off_arc q hf' hy hyp (hmv _ hh).1
      · exact hz'.off_bridge hav (List.mem_reverse.mp hh)
    · exact hz'.off_arc q he' hx hxp (hmu _ (List.mem_reverse.mp hh)).1

-- Combinatorics of the two orders on S.

def SymmetricEdges (R : V → V → ℕ → Prop) : Prop := ∀ ⦃u v m⦄, R u v m → R v u m

lemma Route.mono (h : Route R a l b n) (f : ∀ u v m, R u v m → R' u v m) :
    Route R' a l b n := by
  induction h with
  | one e => exact .one (f _ _ _ e)
  | more e _ ih => exact .more (f _ _ _ e) ih

lemma Route.snoc (h : Route R a l b n) (g : R b c m) :
    Route R a (l ++ [b]) c (n + m) := by
  induction h with
  | one e => exact .more e (.one g)
  | more e _ ih =>
    rw [List.cons_append, Nat.add_assoc]
    exact .more e (ih g)

lemma Route.flip (h : Route R a l b n) (sr : SymmetricEdges R) :
    Route R b l.reverse a n := by
  induction h with
  | one e => exact .one (sr e)
  | more e _ ih =>
    rw [List.reverse_cons, Nat.add_comm]
    exact ih.snoc (sr e)

lemma Full.flip (h : Full S a l b) : Full S b l.reverse a := by
  have he : b :: (l.reverse ++ [a]) = (a :: (l ++ [b])).reverse := by simp
  unfold Full
  rw [he, List.nodup_reverse]
  exact ⟨h.1, fun z => List.mem_reverse.trans (h.2 z)⟩

variable {A B : V → ℕ → Prop} {i j u v : ℕ}

lemma Bounds.swap (h : Bounds R S L A B) (sr : SymmetricEdges R) :
    Bounds R S L B A := by
  intro a b l i j n h₁ h₂ hf hr
  have := h h₂ h₁ hf.flip (hr.flip sr)
  omega

lemma parallel_case (w : Bounds R S L A B) (sr : SymmetricEdges R)
    (ha : A a i) (hb : A b j) (hc : B c u) (hd : B d v)
    (he : Same a b c d) (hl : Full S a l b) (hp : Route R a l b n)
    (hs : i + j + n = L) (ht : u + v + n = L) : False := by
  rcases he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · have := w ha hd hl hp
    have := w hb hc hl.flip (hp.flip sr)
    omega
  · have := w ha hc hl hp
    have := w hb hd hl.flip (hp.flip sr)
    omega

def Except (R : V → V → ℕ → Prop) (c d : V) (a b : V) (m : ℕ) : Prop :=
  R a b m ∧ ¬Same a b c d

lemma Route.forget (h : Route (Except R c d) a l b n) : Route R a l b n :=
  h.mono fun _ _ _ e => e.1

lemma Route.uncons (h : Route R a (b :: l) c n) :
    ∃ i j, R a b i ∧ Route R b l c j ∧ n = i + j := by
  cases h with
  | more he hr => exact ⟨_, _, he, hr, rfl⟩

lemma Route.last (h : Route R a [] b n) : R a b n := by
  cases h with
  | one he => exact he

lemma middle_order (hl : Full S a l b) (hp : Route (Except R c d) a l b n)
    (ht : S.card ≤ 5) (hc : c ∈ S) (hd : d ∈ S) (hcd : c ≠ d)
    (h₁ : a ≠ c) (h₂ : a ≠ d) (h₃ : b ≠ c) (h₄ : b ≠ d) :
    ∃ z, l = [c, z, d] ∨ l = [d, z, c] := by
  have hc' := (hl.2 c).mpr hc
  have hd' := (hl.2 d).mpr hd
  simp only [List.mem_cons, List.mem_append, List.not_mem_nil, or_false,
    Ne.symm h₁, Ne.symm h₂, Ne.symm h₃, Ne.symm h₄, false_or] at hc' hd'
  have ht' := hl.card
  cases l with
  | nil => simp at hc'
  | cons p l =>
    obtain ⟨_, _, _, hp, _⟩ := hp.uncons
    cases l with
    | nil => simp_all
    | cons q l =>
      obtain ⟨_, _, hpq, hp, _⟩ := hp.uncons
      have hne : ¬Same p q c d := hpq.2
      cases l with
      | nil =>
        simp at hc' hd'
        unfold Same at hne
        grind
      | cons s l =>
        have hlen : l = [] := by
          simp only [List.length_cons] at ht'
          exact List.length_eq_zero_iff.mp (by omega)
        subst l
        obtain ⟨_, _, hqs, _, _⟩ := hp.uncons
        have hne' : ¬Same q s c d := hqs.2
        refine ⟨q, ?_⟩
        simp at hc' hd' ⊢
        unfold Same at hne hne'
        grind

lemma Full.perm (h : Full S a l b) (hp : (a :: (l ++ [b])).Perm (c :: (r ++ [d]))) :
    Full S c r d :=
  ⟨hp.nodup h.1, fun z => hp.mem_iff.symm.trans (h.2 z)⟩

lemma Full.exchange {z : V} (h : Full S a [c,z,d] b) : Full S a [c,z,b] d :=
  h.perm (.cons _ (.cons _ (.cons _ (.swap _ _ _))))

lemma Full.move {z : V} (h : Full S a [c,z,d] b) : Full S a [c,b,z] d :=
  h.perm (.cons _ (.cons _ (List.perm_middle (l₁ := [z,d]) (l₂ := []) (a := b))))

lemma Full.fifth {z t : V} (h : Full S a [c,z,d] b) (k : Full S c [a,t,b] d) : t = z := by
  have hh := (h.2 t).mpr ((k.2 t).mp (by simp))
  have hn := k.1
  simp at hn hh
  grind

-- In the disjoint case the only two orders, up to reversing the paths,
-- are a c z d b paired with c a z b d or c b z a d.
lemma five_case {z : V} (w : Bounds R S L A B) (sr : SymmetricEdges R)
    (ha : A a i) (hb : A b j) (hc : B c u) (hd : B d v)
    (hl : Full S a [c,z,d] b) (hp : Route R a [c,z,d] b m)
    (hq : Route R c [a,z,b] d n ∨ Route R c [b,z,a] d n)
    (hs : i + j + m = L) (ht : u + v + n = L) : False := by
  obtain ⟨_, _, p₁, hp1, rfl⟩ := hp.uncons
  obtain ⟨_, _, p₂, hp2, rfl⟩ := hp1.uncons
  obtain ⟨_, _, p₃, hp3, rfl⟩ := hp2.uncons
  have p₄ := hp3.last
  have hr : Full S b [d,z,c] a := hl.flip
  rcases hq with hq | hq
  · obtain ⟨_, _, q₁, hq1, rfl⟩ := hq.uncons
    obtain ⟨_, _, q₂, hq2, rfl⟩ := hq1.uncons
    obtain ⟨_, _, q₃, hq3, rfl⟩ := hq2.uncons
    have q₄ := hq3.last
    have h₁ := w ha hd hl.exchange (.more p₁ (.more p₂ (.more q₃ (.one q₄))))
    have h₂ := w hb hc hr.exchange
      (.more (sr p₄) (.more (sr p₃) (.more (sr q₂) (.one (sr q₁)))))
    omega
  · obtain ⟨_, _, q₁, hq1, rfl⟩ := hq.uncons
    obtain ⟨_, _, q₂, hq2, rfl⟩ := hq1.uncons
    obtain ⟨_, _, q₃, hq3, rfl⟩ := hq2.uncons
    have q₄ := hq3.last
    have h₁ := w ha hd hl.move (.more p₁ (.more q₁ (.more q₂ (.one p₃))))
    have h₂ := w hb hc hr.move
      (.more (sr p₄) (.more (sr q₄) (.more (sr q₃) (.one (sr p₂)))))
    omega

lemma five_orders {z t : V} (w : Bounds R S L A B) (sr : SymmetricEdges R)
    (ha : A a i) (hb : A b j) (hc : B c u) (hd : B d v)
    (hl : Full S a [c,z,d] b) (hp : Route R a [c,z,d] b m)
    (hk : Full S c r d) (hq : Route R c r d n)
    (hr : r = [a,t,b] ∨ r = [b,t,a])
    (hs : i + j + m = L) (ht : u + v + n = L) : False := by
  apply five_case w sr ha hb hc hd hl hp _ hs ht
  rcases hr with rfl | rfl
  · rw [← hl.fifth hk]
    exact .inl hq
  · have hk' : Full S c [a,t,b] d :=
      hk.perm (.cons _ ((List.reverse_perm [b,t,a]).symm.append_right [d]))
    rw [← hl.fifth hk']
    exact .inr hq

lemma unmatched_case (w : Bounds R S L A B) (sr : SymmetricEdges R) (hsize : S.card ≤ 5)
    (ha : A a i) (hb : A b j) (hc : B c u) (hd : B d v)
    (hl : Full S a l b) (hp : Route (Except R c d) a l b m)
    (hk : Full S c r d) (hq : Route (Except R a b) c r d n)
    (hs : i + j + m = L) (ht : u + v + n = L) : False := by
  have p := hp.forget
  have q := hq.forget
  by_cases h₁ : a = c
  · subst c
    have := w hb hc hl.flip (p.flip sr)
    have := w ha hd hk q
    omega
  by_cases h₂ : a = d
  · subst d
    have := w hb hd hl.flip (p.flip sr)
    have := w ha hc hk.flip (q.flip sr)
    omega
  by_cases h₃ : b = c
  · subst c
    have := w ha hc hl p
    have := w hb hd hk q
    omega
  by_cases h₄ : b = d
  · subst d
    have := w ha hd hl p
    have := w hb hc hk.flip (q.flip sr)
    omega
  obtain ⟨z, hz⟩ := middle_order hl hp hsize hk.ends.1 hk.ends.2.1 hk.ends.2.2 h₁ h₂ h₃ h₄
  obtain ⟨t, ht'⟩ := middle_order hk hq hsize hl.ends.1 hl.ends.2.1 hl.ends.2.2
    (Ne.symm h₁) (Ne.symm h₃) (Ne.symm h₂) (Ne.symm h₄)
  rcases hz with rfl | rfl
  · exact five_orders w sr ha hb hc hd hl p hk q ht' hs ht
  · exact five_orders w sr hb ha hc hd hl.flip (p.flip sr) hk q ht'.symm (by omega) ht

lemma Unmatched.except (hm : Unmatched E f) (he : e ∈ E)
    (hr : R e.src e.dst n) : Except R f.dst f.src e.src e.dst n := by
  refine ⟨hr, fun hh => hm _ he ?_⟩
  unfold Parallel Same
  unfold Same at hh
  grind

-- In the parallel case one clear complementary path suffices, used
-- once in each direction. In the other case we get both complements.
lemma no_bridge (h : Tour G S L E) (k : Tour G S L F) (ht : Ceiling G L)
    (ha : Apart E F) (h₂ : 2 ≤ S.card) (h₅ : S.card ≤ 5)
    (hs : Span G x r y) (hn : (x :: (r ++ [y])).Nodup) (hav : Avoid S (x :: (r ++ [y])))
    (hm : Marks E F x y) (hi : Isolated E F (x :: (r ++ [y])) x y) : False := by
  obtain ⟨e, he, f, hf, hel, hx, hy⟩ := hm
  let P := x :: (r ++ [y])
  let W := Link (E ++ F) P
  have sr : SymmetricEdges W := fun _ _ _ h => Link.rev h
  have w : Bounds W S L (Arm G e x) (Arm G f y) :=
    bounds h k ht ha he hf hx hy hs hn hav hel hi
  obtain ⟨j, i, hb, ha', heq⟩ := arms h he hx
  obtain ⟨v, u, hd, hc, hfq⟩ := arms k hf hy
  have hE : E ⊆ E ++ F := fun _ hg => List.mem_append_left _ hg
  have hF : F ⊆ E ++ F := fun _ hg => List.mem_append_right _ hg
  have p := hi.link h k ht ha he hx hE hF
  have q := hi.swap.link k h ht ha.symm hf hy hF hE
  rcases hel with hp | ⟨heu, hfu⟩
  · have hp' : Same e.dst e.src f.dst f.src := by
      unfold Parallel Same at hp
      unfold Same
      tauto
    have eq : e.len = f.len := congrArg (· + 1) (h.parallel_eq k ht ha he hf hp)
    rcases hi.side h f he hx with hh | hh
    · obtain ⟨l, n, hl, hr, hlen⟩ := h.rest h₂ he (p hh)
      exact parallel_case w sr ha' hb hc hd hp' hl hr (by omega) (by omega)
    · obtain ⟨l, n, hl, hr, hlen⟩ := k.rest h₂ hf (q hh)
      exact parallel_case (w.swap sr) sr hc hd ha' hb hp'.symm hl hr (by omega) (by omega)
  · have pp := p (hi.unmatched_side h he hf hx hy (by simp) hfu)
    have qq := q (hi.swap.unmatched_side k hf he hy hx List.mem_cons_self heu)
    obtain ⟨l, n, hl, hr, hlen⟩ := h.rest (R := Except W f.dst f.src) h₂ he
      (fun g hg hn => hfu.except hg (pp _ hg hn))
    obtain ⟨l', n', hl', hr', hlen'⟩ := k.rest (R := Except W e.dst e.src) h₂ hf
      (fun g hg hn => heu.except hg (qq _ hg hn))
    exact unmatched_case w sr h₅ ha' hb hc hd hl hr hl' hr' (by omega) (by omega)

lemma intersection_bound {N k : ℕ} {H : SimpleGraph (Fin N)} {a b : Fin N}
    {p : H.Walk a a} {q : H.Walk b b} (hconn : IsKConnected H k)
    (hp : IsLongestCycle H p) (hq : IsLongestCycle H q)
    (heq : p.length = q.length) (hbig : k ≤ p.length)
    (hlo : 2 ≤ k) (hhi : k ≤ 6) :
    k ≤ (p.support.toFinset ∩ q.support.toFinset).card := by
  let T := p.support.toFinset ∩ q.support.toFinset
  have htwo : 2 ≤ T.card := case_k_eq_two (isKConnected_mono hlo hconn) hp hq
  by_contra! hlt
  change T.card < k at hlt
  have hne : T.Nonempty := Finset.card_pos.mp (by omega)
  obtain ⟨C, hC, hCm⟩ := compress hp.1 hne (Finset.inter_subset_left)
  obtain ⟨D, hD, hDm⟩ := compress hq.1 hne (Finset.inter_subset_right)
  rw [← heq] at hD
  have ha : Apart C D := by
    intro e he f hf z hz hz'
    have hzC := (hCm z).mp (List.mem_flatMap.mpr ⟨_, he, List.mem_cons_of_mem _ hz⟩)
    have hzD := (hDm z).mp (List.mem_flatMap.mpr ⟨_, hf, List.mem_cons_of_mem _ hz'⟩)
    exact (hC.sound _ he).2.2.1 _ hz (Finset.mem_inter.mpr
      ⟨List.mem_toFinset.mpr hzC, List.mem_toFinset.mpr hzD⟩)
  have ht := ceiling_of_longest hp
  have hm := marks_exist hC hD ht ha (hlt.trans_le hbig)
  obtain ⟨x, y, r, hs, hn, hav, hxy, hi⟩ := bridge ha (candidate_exists hconn hlt hC hD hm)
  exact no_bridge hC hD ht ha htwo (by omega) hs hn hav hxy hi

end SmallIntersection

theorem OMA.solution : OMA.R_smith_longest_cycles_conjecture_R1_H1_R1.H1 := by
  classical
  intro n k hk hhi G hconn hdeg u v c d hc hd _ heq _
  exact SmallIntersection.intersection_bound hconn hc hd heq
    (SmallIntersection.circumference hc hk hdeg) (by omega) hhi
