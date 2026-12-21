import OMAReductions.R_arxiv_2004_08528_R1_H2_R1

-- Step arxiv-2004.08528.R1.H2.R1.H1: hypothesis H1 of reduction arxiv-2004.08528.R1.H2.R1
-- Pelikan theorem via Diwan ordered-clique reduction (arXiv:2004.08528)

namespace PelikanDiwan

open SimpleGraph OMA.S_arxiv_2004_08528
open Classical

section Walks

variable {V : Type}

def InSet {G : SimpleGraph V} (A : Finset V) {a b : V} (p : G.Walk a b) : Prop :=
  ∀ v ∈ p.support, v ∈ A

def IsInner {G : SimpleGraph V} {a b : V} (p : G.Walk a b) (v : V) : Prop :=
  v ∈ p.support ∧ v ≠ a ∧ v ≠ b

lemma mem_reverse_support {G : SimpleGraph V} {a b : V} {p : G.Walk a b} {v : V} :
    v ∈ p.reverse.support ↔ v ∈ p.support := by
  rw [Walk.support_reverse, List.mem_reverse]

lemma isInner_reverse {G : SimpleGraph V} {a b : V} {p : G.Walk a b} {v : V} :
    IsInner p.reverse v ↔ IsInner p v := by
  simp only [IsInner, Walk.support_reverse, List.mem_reverse]
  tauto

lemma inSet_reverse {G : SimpleGraph V} {A : Finset V} {a b : V} {p : G.Walk a b} :
    InSet A p.reverse ↔ InSet A p := by
  simp only [InSet, Walk.support_reverse, List.mem_reverse]

lemma inSet_mono {G : SimpleGraph V} {A B : Finset V} (hAB : A ⊆ B) {a b : V} {p : G.Walk a b}
    (hp : InSet A p) : InSet B p :=
  fun v hv => hAB (hp v hv)

lemma walk_edge_isPath {G : SimpleGraph V} {a b : V} (h : G.Adj a b) :
    (Walk.cons h Walk.nil).IsPath :=
  Walk.IsPath.cons Walk.IsPath.nil (by simp [h.ne])

lemma walk_edge_inSet {G : SimpleGraph V} {A : Finset V} {a b : V} (h : G.Adj a b)
    (ha : a ∈ A) (hb : b ∈ A) : InSet A (Walk.cons h Walk.nil) := by
  intro v hv
  simp only [Walk.support_cons, Walk.support_nil, List.mem_cons, List.not_mem_nil,
    or_false] at hv
  rcases hv with rfl | rfl <;> assumption

lemma walk_edge_not_isInner {G : SimpleGraph V} {a b : V} (h : G.Adj a b) (v : V) :
    ¬ IsInner (Walk.cons h Walk.nil) v := by
  rintro ⟨hv, hva, hvb⟩
  simp only [Walk.support_cons, Walk.support_nil, List.mem_cons, List.not_mem_nil,
    or_false] at hv
  rcases hv with rfl | rfl
  · exact hva rfl
  · exact hvb rfl

def transferWalk {G G' : SimpleGraph V} {a b : V} :
    (p : G.Walk a b) → (∀ x ∈ p.support, ∀ y ∈ p.support, G.Adj x y → G'.Adj x y) → G'.Walk a b
  | Walk.nil, _ => Walk.nil
  | Walk.cons (v := v) h q, htr =>
    Walk.cons (htr a (by simp) v (by simp) h)
      (transferWalk q (fun x hx y hy hxy =>
        htr x (List.mem_cons_of_mem _ hx) y (List.mem_cons_of_mem _ hy) hxy))

lemma transferWalk_support {G G' : SimpleGraph V} {a b : V} (p : G.Walk a b)
    (htr : ∀ x ∈ p.support, ∀ y ∈ p.support, G.Adj x y → G'.Adj x y) :
    (transferWalk p htr).support = p.support := by
  induction p with
  | nil => rfl
  | cons h q ih =>
    simp only [transferWalk, Walk.support_cons, ih]

lemma transferWalk_isPath {G G' : SimpleGraph V} {a b : V} (p : G.Walk a b)
    (htr : ∀ x ∈ p.support, ∀ y ∈ p.support, G.Adj x y → G'.Adj x y) (hp : p.IsPath) :
    (transferWalk p htr).IsPath := by
  rw [Walk.isPath_def, transferWalk_support]
  exact hp.support_nodup

lemma isPath_copy {G : SimpleGraph V} {a b a' b' : V} {p : G.Walk a b}
    (hp : p.IsPath) (ha : a = a') (hb : b = b') : (p.copy ha hb).IsPath := by
  rw [Walk.isPath_def, Walk.support_copy]
  exact hp.support_nodup

lemma support_mapLe {G G' : SimpleGraph V} (h : G ≤ G') {a b : V} (p : G.Walk a b) :
    (p.mapLe h).support = p.support := by
  simp [Walk.mapLe]

lemma isPath_mapLe {G G' : SimpleGraph V} (h : G ≤ G') {a b : V} {p : G.Walk a b}
    (hp : p.IsPath) : (p.mapLe h).IsPath := by
  rw [Walk.isPath_def, support_mapLe]
  exact hp.support_nodup

lemma mem_copy_support {G : SimpleGraph V} {a b a' b' : V} {p : G.Walk a b}
    {ha : a = a'} {hb : b = b'} {v : V} : v ∈ (p.copy ha hb).support ↔ v ∈ p.support := by
  rw [Walk.support_copy]

lemma mem_mapLe_support {G G' : SimpleGraph V} {h : G ≤ G'} {a b : V} {p : G.Walk a b} {v : V} :
    v ∈ (p.mapLe h).support ↔ v ∈ p.support := by
  rw [support_mapLe]

lemma append_isPath {G : SimpleGraph V} {a m b : V} {p : G.Walk a m} {q : G.Walk m b}
    (hp : p.IsPath) (hq : q.IsPath)
    (hdisj : ∀ v ∈ p.support, v ∈ q.support → v = m) :
    (p.append q).IsPath := by
  rw [Walk.isPath_def, Walk.support_append]
  have h1 : p.support.Nodup := hp.support_nodup
  have hq_cons : q.support = m :: q.support.tail := Walk.support_eq_cons q
  have hq_nd : (m :: q.support.tail).Nodup := hq_cons ▸ hq.support_nodup
  rcases List.nodup_cons.mp hq_nd with ⟨hm_not_tail, h2⟩
  refine List.nodup_append.mpr ⟨h1, h2, ?_⟩
  intro x hx y hy hxy
  subst hxy
  have hx_q : x ∈ q.support := by rw [hq_cons]; exact List.mem_cons_of_mem _ hy
  have hxm : x = m := hdisj x hx hx_q
  subst hxm
  exact hm_not_tail hy

lemma mem_append_support {G : SimpleGraph V} {a m b : V} {p : G.Walk a m} {q : G.Walk m b}
    {v : V} : v ∈ (p.append q).support ↔ v ∈ p.support ∨ v ∈ q.support := by
  rw [Walk.support_append, List.mem_append]
  have hq_cons : q.support = m :: q.support.tail := Walk.support_eq_cons q
  constructor
  · rintro (h | h)
    · exact Or.inl h
    · exact Or.inr (by rw [hq_cons]; exact List.mem_cons_of_mem _ h)
  · rintro (h | h)
    · exact Or.inl h
    · rw [hq_cons, List.mem_cons] at h
      rcases h with rfl | htail
      · exact Or.inl (Walk.end_mem_support p)
      · exact Or.inr htail

lemma isInner_append {G : SimpleGraph V} {a m b : V} {p : G.Walk a m} {q : G.Walk m b}
    {v : V} (hv : IsInner (p.append q) v) : IsInner p v ∨ IsInner q v ∨ v = m := by
  rcases hv with ⟨hmem, hva, hvb⟩
  by_cases hvm : v = m
  · exact Or.inr (Or.inr hvm)
  · rcases mem_append_support.mp hmem with hp | hq
    · exact Or.inl ⟨hp, hva, hvm⟩
    · exact Or.inr (Or.inl ⟨hq, hvm, hvb⟩)

lemma walk_decompose_last {G : SimpleGraph V} {a b : V} (p : G.Walk a b) (hne : a ≠ b) :
    ∃ (x : V) (q : G.Walk a x) (hadj : G.Adj x b),
      (p.IsPath → q.IsPath) ∧
      (∀ v, v ∈ p.support ↔ v ∈ q.support ∨ v = b) ∧
      (p.IsPath → b ∉ q.support) := by
  cases hr : p.reverse with
  | nil => exact absurd rfl hne
  | @cons _ x _ hadj q' =>
    refine ⟨x, q'.reverse, hadj.symm, ?_, ?_, ?_⟩
    · intro hp
      have hpr : p.reverse.IsPath := hp.reverse
      rw [hr] at hpr
      exact (Walk.IsPath.of_cons hpr).reverse
    · intro v
      rw [← List.mem_reverse, ← Walk.support_reverse, hr, Walk.support_cons, List.mem_cons,
        Walk.support_reverse, List.mem_reverse]
      tauto
    · intro hp
      have hpr : p.reverse.IsPath := hp.reverse
      rw [hr, Walk.isPath_def, Walk.support_cons, List.nodup_cons] at hpr
      rw [Walk.support_reverse, List.mem_reverse]
      exact hpr.1

def snocWalk {G : SimpleGraph V} {a x b : V} (q : G.Walk a x) (hadj : G.Adj x b) :
    G.Walk a b :=
  (Walk.cons hadj.symm q.reverse).reverse

lemma snocWalk_support_mem {G : SimpleGraph V} {a x b : V} (q : G.Walk a x) (hadj : G.Adj x b)
    (v : V) : v ∈ (snocWalk q hadj).support ↔ v ∈ q.support ∨ v = b := by
  simp only [snocWalk, Walk.support_reverse, List.mem_reverse, Walk.support_cons, List.mem_cons]
  tauto

lemma snocWalk_isPath {G : SimpleGraph V} {a x b : V} (q : G.Walk a x) (hadj : G.Adj x b)
    (hq : q.IsPath) (hb : b ∉ q.support) : (snocWalk q hadj).IsPath := by
  refine Walk.IsPath.reverse (Walk.IsPath.cons hq.reverse ?_)
  rw [Walk.support_reverse, List.mem_reverse]
  exact hb

end Walks

section Reduction

variable {V : Type} [Fintype V]

def IsOrderedClique (A : Finset V) (G : SimpleGraph V) (K : List V) : Prop :=
  K.Nodup ∧ (∀ v ∈ K, v ∈ A) ∧ (∀ x ∈ K, ∀ y ∈ K, x ≠ y → G.Adj x y)

noncomputable def nonNbr (G : SimpleGraph V) (K : List V) (u : V) : Option V :=
  K.find? (fun v => decide (¬ G.Adj u v))

noncomputable def delGraph (G : SimpleGraph V) (v₁ : V) (K' : List V) : SimpleGraph V where
  Adj x y := G.Adj x y ∨
    (x ≠ y ∧ ((x ∉ K' ∧ G.Adj x v₁ ∧ nonNbr G K' x = some y) ∨
              (y ∉ K' ∧ G.Adj y v₁ ∧ nonNbr G K' y = some x)))
  symm := ⟨fun x y h => by
    rcases h with h | ⟨hne, h1 | h2⟩
    · exact Or.inl h.symm
    · exact Or.inr ⟨hne.symm, Or.inr h1⟩
    · exact Or.inr ⟨hne.symm, Or.inl h2⟩⟩
  loopless := ⟨fun x h => by
    rcases h with h | ⟨hne, _⟩
    · exact G.ne_of_adj h rfl
    · exact hne rfl⟩

lemma nonNbr_mem {G : SimpleGraph V} {K : List V} {u y : V} (h : nonNbr G K u = some y) :
    y ∈ K :=
  List.mem_of_find?_eq_some h

lemma nonNbr_not_adj {G : SimpleGraph V} {K : List V} {u y : V} (h : nonNbr G K u = some y) :
    ¬ G.Adj u y := by
  have hp := List.find?_some h
  simpa using hp

lemma nonNbr_adj_of_idxOf_lt {G : SimpleGraph V} {K : List V} {u y z : V}
    (hnd : K.Nodup) (h : nonNbr G K u = some y) (hz : z ∈ K)
    (hlt : K.idxOf z < K.idxOf y) : G.Adj u z := by
  rw [nonNbr, List.find?_eq_some_iff_append] at h
  rcases h with ⟨_, l₁, l₂, hK, hbefore⟩
  have hz_l1 : z ∈ l₁ := by
    subst hK
    have hnd' := hnd
    rw [List.nodup_append] at hnd'
    have hyl1 : y ∉ l₁ := fun hm => hnd'.2.2 y hm y (by simp) rfl
    have hy_idx : (l₁ ++ y :: l₂).idxOf y = l₁.length := by
      rw [List.idxOf_append_of_notMem hyl1, List.idxOf_cons_self, Nat.add_zero]
    rw [hy_idx] at hlt
    by_contra hzl1
    rw [List.idxOf_append_of_notMem hzl1] at hlt
    omega
  have hf := hbefore z hz_l1
  simpa using hf

lemma nonNbr_exists_some {G : SimpleGraph V} {K : List V} {u : V}
    (h : ∃ v ∈ K, ¬ G.Adj u v) : ∃ y, nonNbr G K u = some y := by
  rcases h with ⟨v, hv, hna⟩
  have hne : nonNbr G K u ≠ none := by
    rw [nonNbr, ne_eq, List.find?_eq_none]
    push Not
    exact ⟨v, hv, by simp [hna]⟩
  exact Option.ne_none_iff_exists'.mp hne

lemma delGraph_adj_of_notMem {G : SimpleGraph V} {v₁ : V} {K' : List V} {x y : V}
    (hx : x ∉ K') (hy : y ∉ K') :
    (delGraph G v₁ K').Adj x y ↔ G.Adj x y := by
  constructor
  · rintro (h | ⟨_, ⟨_, _, hnb⟩ | ⟨_, _, hnb⟩⟩)
    · exact h
    · exact absurd (nonNbr_mem hnb) hy
    · exact absurd (nonNbr_mem hnb) hx
  · exact Or.inl

lemma delGraph_adj_of_mem {G : SimpleGraph V} {v₁ : V} {K' : List V} {x y : V}
    (hx : x ∈ K') (hy : y ∈ K') :
    (delGraph G v₁ K').Adj x y ↔ G.Adj x y := by
  constructor
  · rintro (h | ⟨_, ⟨hx', _, _⟩ | ⟨hy', _, _⟩⟩)
    · exact h
    · exact absurd hx hx'
    · exact absurd hy hy'
  · exact Or.inl

lemma delGraph_adj_of_notMem_mem {G : SimpleGraph V} {v₁ : V} {K' : List V} {x y : V}
    (hx : x ∉ K') (hy : y ∈ K') :
    (delGraph G v₁ K').Adj x y ↔ G.Adj x y ∨ (G.Adj x v₁ ∧ nonNbr G K' x = some y) := by
  constructor
  · rintro (h | ⟨_, ⟨_, h1, h2⟩ | ⟨hy', _, _⟩⟩)
    · exact Or.inl h
    · exact Or.inr ⟨h1, h2⟩
    · exact absurd hy hy'
  · rintro (h | ⟨h1, h2⟩)
    · exact Or.inl h
    · exact Or.inr ⟨fun heq => hx (heq ▸ hy), Or.inl ⟨hx, h1, h2⟩⟩

inductive Step : Finset V → SimpleGraph V → List V → Finset V → SimpleGraph V → List V → Prop
  | add {A G K} (w : V) (hwA : w ∈ A) (hwK : w ∉ K) (hadj : ∀ v ∈ K, G.Adj w v) :
      Step A G K A G (w :: K)
  | del {A G} (v₁ : V) (K' : List V)
      (hpre : ∀ u ∈ A, u ∉ v₁ :: K' → ∃ v ∈ v₁ :: K', ¬ G.Adj u v) :
      Step A G (v₁ :: K') (A.erase v₁) (delGraph G v₁ K') K'

inductive Derives :
    ℕ → Finset V → SimpleGraph V → List V → Finset V → SimpleGraph V → List V → Prop
  | refl (A G K) : Derives 0 A G K A G K
  | snoc {l A₀ G₀ K₀ A₁ G₁ K₁ A₂ G₂ K₂} :
      Derives l A₀ G₀ K₀ A₁ G₁ K₁ →
      Step A₁ G₁ K₁ A₂ G₂ K₂ →
      Derives (l + 1) A₀ G₀ K₀ A₂ G₂ K₂

lemma Step.isOrderedClique {A : Finset V} {G : SimpleGraph V} {K : List V}
    {A' : Finset V} {G' : SimpleGraph V} {K' : List V} (hs : Step A G K A' G' K')
    (hcl : IsOrderedClique A G K) : IsOrderedClique A' G' K' := by
  cases hs with
  | add w hwA hwK hadj =>
    refine ⟨List.nodup_cons.mpr ⟨hwK, hcl.1⟩, ?_, ?_⟩
    · intro v hv
      rcases List.mem_cons.mp hv with rfl | hv'
      · exact hwA
      · exact hcl.2.1 v hv'
    · intro x hx y hy hxy
      rcases List.mem_cons.mp hx with rfl | hx' <;> rcases List.mem_cons.mp hy with rfl | hy'
      · exact absurd rfl hxy
      · exact hadj y hy'
      · exact (hadj x hx').symm
      · exact hcl.2.2 x hx' y hy' hxy
  | del v₁ K' hpre =>
    rcases List.nodup_cons.mp hcl.1 with ⟨hv₁K', hnd'⟩
    refine ⟨hnd', ?_, ?_⟩
    · intro v hv
      exact Finset.mem_erase.mpr ⟨fun h => hv₁K' (h ▸ hv), hcl.2.1 v (List.mem_cons_of_mem _ hv)⟩
    · intro x hx y hy hxy
      exact Or.inl (hcl.2.2 x (List.mem_cons_of_mem _ hx) y (List.mem_cons_of_mem _ hy) hxy)

lemma Derives.isOrderedClique_of {l : ℕ} {A₀ : Finset V} {G₀ : SimpleGraph V} {K₀ : List V}
    {A : Finset V} {G : SimpleGraph V} {K : List V} (hd : Derives l A₀ G₀ K₀ A G K)
    (h0 : IsOrderedClique A₀ G₀ K₀) : IsOrderedClique A G K := by
  induction hd with
  | refl => exact h0
  | snoc _ hs ih => exact hs.isOrderedClique (ih h0)

lemma Derives.isOrderedClique {l : ℕ} {A₀ : Finset V} {G₀ : SimpleGraph V}
    {A : Finset V} {G : SimpleGraph V} {K : List V} (hd : Derives l A₀ G₀ [] A G K) :
    IsOrderedClique A G K :=
  hd.isOrderedClique_of ⟨List.nodup_nil, by simp, by simp⟩

lemma Step.subset {A : Finset V} {G : SimpleGraph V} {K : List V}
    {A' : Finset V} {G' : SimpleGraph V} {K' : List V} (hs : Step A G K A' G' K') : A' ⊆ A := by
  cases hs with
  | add => exact Finset.Subset.refl _
  | del => exact Finset.erase_subset _ _

lemma Derives.subset {l : ℕ} {A₀ : Finset V} {G₀ : SimpleGraph V} {K₀ : List V}
    {A : Finset V} {G : SimpleGraph V} {K : List V} (hd : Derives l A₀ G₀ K₀ A G K) : A ⊆ A₀ := by
  induction hd with
  | refl => exact Finset.Subset.refl _
  | snoc _ hs ih => exact hs.subset.trans ih

lemma Step.outside_subset {A : Finset V} {G : SimpleGraph V} {K : List V}
    {A' : Finset V} {G' : SimpleGraph V} {K' : List V} (hs : Step A G K A' G' K') :
    A' \ K'.toFinset ⊆ A \ K.toFinset := by
  intro x hx
  simp only [Finset.mem_sdiff, List.mem_toFinset] at hx ⊢
  cases hs with
  | add w _ _ _ =>
    exact ⟨hx.1, fun hm => hx.2 (List.mem_cons_of_mem _ hm)⟩
  | del v₁ K' _ =>
    rcases Finset.mem_erase.mp hx.1 with ⟨hxv, hxA⟩
    exact ⟨hxA, fun hm => (List.mem_cons.mp hm).elim hxv hx.2⟩

lemma Derives.outside_subset {l : ℕ} {A₀ : Finset V} {G₀ : SimpleGraph V} {K₀ : List V}
    {A : Finset V} {G : SimpleGraph V} {K : List V} (hd : Derives l A₀ G₀ K₀ A G K) :
    A \ K.toFinset ⊆ A₀ \ K₀.toFinset := by
  induction hd with
  | refl => exact Finset.Subset.refl _
  | snoc _ hs ih => exact hs.outside_subset.trans ih

lemma Step.adj_outside {A : Finset V} {G : SimpleGraph V} {K : List V}
    {A' : Finset V} {G' : SimpleGraph V} {K' : List V} (hs : Step A G K A' G' K') {x y : V}
    (hx : x ∉ K') (hy : y ∉ K') : G'.Adj x y ↔ G.Adj x y := by
  cases hs with
  | add => exact Iff.rfl
  | del => exact delGraph_adj_of_notMem hx hy

lemma Derives.adj_outside {l : ℕ} {A₀ : Finset V} {G₀ : SimpleGraph V} {K₀ : List V}
    {A : Finset V} {G : SimpleGraph V} {K : List V} (hd : Derives l A₀ G₀ K₀ A G K) {x y : V}
    (hxA : x ∈ A) (hyA : y ∈ A) (hxK : x ∉ K) (hyK : y ∉ K) :
    G.Adj x y ↔ G₀.Adj x y := by
  induction hd with
  | refl => exact Iff.rfl
  | @snoc _ _ _ _ A₁ G₁ K₁ _ _ _ hd₁ hs ih =>
    have hx' : x ∈ A₁ \ K₁.toFinset := hs.outside_subset (by simp [hxA, hxK])
    have hy' : y ∈ A₁ \ K₁.toFinset := hs.outside_subset (by simp [hyA, hyK])
    simp only [Finset.mem_sdiff, List.mem_toFinset] at hx' hy'
    rw [hs.adj_outside hxK hyK, ih hx'.1 hy'.1 hx'.2 hy'.2]

lemma Step.deg_eq {A G K A' G' K'} (hs : Step A G K A' G' K')
    (hcl : IsOrderedClique A G K) {u : V} (huA : u ∈ A') (huK : u ∉ K') :
    (A'.filter (G'.Adj u)).card = (A.filter (G.Adj u)).card := by
  cases hs with
  | add => rfl
  | del v₁ K' hpre =>
    rcases Finset.mem_erase.mp huA with ⟨huv₁, huA₀⟩
    have huK₀ : u ∉ v₁ :: K' := by simp [huv₁, huK]
    by_cases hadjv : G.Adj u v₁
    · have hex : ∃ v ∈ K', ¬ G.Adj u v := by
        rcases hpre u huA₀ huK₀ with ⟨v, hv, hna⟩
        rcases List.mem_cons.mp hv with rfl | hv'
        · exact absurd hadjv hna
        · exact ⟨v, hv', hna⟩
      obtain ⟨y₀, hy₀⟩ := nonNbr_exists_some hex
      have hy₀K' : y₀ ∈ K' := nonNbr_mem hy₀
      have hy₀_na : ¬ G.Adj u y₀ := nonNbr_not_adj hy₀
      have hv₁K' : v₁ ∉ K' := (List.nodup_cons.mp hcl.1).1
      have hy₀A' : y₀ ∈ A.erase v₁ :=
        Finset.mem_erase.mpr ⟨fun h => hv₁K' (h ▸ hy₀K'),
          hcl.2.1 y₀ (List.mem_cons_of_mem _ hy₀K')⟩
      have hset : (A.erase v₁).filter ((delGraph G v₁ K').Adj u) =
          insert y₀ ((A.filter (G.Adj u)).erase v₁) := by
        ext z
        simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_erase]
        constructor
        · rintro ⟨⟨hzv₁, hzA⟩, hadj⟩
          by_cases hzK' : z ∈ K'
          · rw [delGraph_adj_of_notMem_mem huK hzK'] at hadj
            rcases hadj with h | ⟨_, hnb⟩
            · exact Or.inr ⟨hzv₁, hzA, h⟩
            · rw [hy₀, Option.some.injEq] at hnb
              exact Or.inl hnb.symm
          · rw [delGraph_adj_of_notMem huK hzK'] at hadj
            exact Or.inr ⟨hzv₁, hzA, hadj⟩
        · rintro (rfl | ⟨hzv₁, hzA, hadj⟩)
          · exact ⟨Finset.mem_erase.mp hy₀A',
              (delGraph_adj_of_notMem_mem huK hy₀K').mpr (Or.inr ⟨hadjv, hy₀⟩)⟩
          · exact ⟨⟨hzv₁, hzA⟩, Or.inl hadj⟩
      have hy₀_not : y₀ ∉ (A.filter (G.Adj u)).erase v₁ := by
        simp [hy₀_na]
      have hv₁_mem : v₁ ∈ A.filter (G.Adj u) :=
        Finset.mem_filter.mpr ⟨hcl.2.1 v₁ (by simp), hadjv⟩
      rw [hset, Finset.card_insert_of_notMem hy₀_not, Finset.card_erase_of_mem hv₁_mem]
      have hpos : 1 ≤ (A.filter (G.Adj u)).card := Finset.card_pos.mpr ⟨v₁, hv₁_mem⟩
      omega
    · have hset : (A.erase v₁).filter ((delGraph G v₁ K').Adj u) = A.filter (G.Adj u) := by
        ext z
        simp only [Finset.mem_filter, Finset.mem_erase]
        constructor
        · rintro ⟨⟨_, hzA⟩, hadj⟩
          by_cases hzK' : z ∈ K'
          · rw [delGraph_adj_of_notMem_mem huK hzK'] at hadj
            rcases hadj with h | ⟨hv, _⟩
            · exact ⟨hzA, h⟩
            · exact absurd hv hadjv
          · rw [delGraph_adj_of_notMem huK hzK'] at hadj
            exact ⟨hzA, hadj⟩
        · rintro ⟨hzA, hadj⟩
          exact ⟨⟨fun h => hadjv (h ▸ hadj), hzA⟩, Or.inl hadj⟩
      rw [hset]

lemma Step.erase_set {A G K A' G' K'} (hs : Step A G K A' G' K') {S : Finset V}
    (hS : S ⊆ A' \ K'.toFinset) : Step (A \ S) G K (A' \ S) G' K' := by
  cases hs with
  | add w hwA hwK hadj =>
    have hwS : w ∉ S := fun hm => by
      have := hS hm
      simp at this
    exact Step.add w (Finset.mem_sdiff.mpr ⟨hwA, hwS⟩) hwK hadj
  | del v₁ K' hpre =>
    have heq : (A \ S).erase v₁ = (A.erase v₁) \ S := by
      ext x; simp only [Finset.mem_erase, Finset.mem_sdiff]; tauto
    rw [← heq]
    exact Step.del v₁ K' (fun u hu huK => hpre u (Finset.mem_sdiff.mp hu).1 huK)

lemma Derives.erase_set {l A₀ G₀ K₀ A G K} (hd : Derives l A₀ G₀ K₀ A G K) {S : Finset V}
    (hS : S ⊆ A \ K.toFinset) : Derives l (A₀ \ S) G₀ K₀ (A \ S) G K := by
  induction hd with
  | refl => exact Derives.refl _ _ _
  | snoc hd₁ hs ih =>
    exact Derives.snoc (ih (hS.trans hs.outside_subset)) (hs.erase_set hS)

lemma Step.deleteEdge {A G K A' G' K'} (hs : Step A G K A' G' K') {u₁ u₂ : V}
    (hu₁ : u₁ ∈ A' \ K'.toFinset) (hu₂ : u₂ ∈ A' \ K'.toFinset) :
    Step A (G.deleteEdges {s(u₁, u₂)}) K A' (G'.deleteEdges {s(u₁, u₂)}) K' := by
  simp only [Finset.mem_sdiff, List.mem_toFinset] at hu₁ hu₂
  cases hs with
  | add w hwA hwK hadj =>
    have hwu₁ : w ≠ u₁ := fun h => hu₁.2 (h ▸ List.mem_cons_self)
    have hwu₂ : w ≠ u₂ := fun h => hu₂.2 (h ▸ List.mem_cons_self)
    refine Step.add w hwA hwK (fun v hv => deleteEdges_adj.mpr ⟨hadj v hv, ?_⟩)
    simp only [Set.mem_singleton_iff, Sym2.eq_iff]
    rintro (⟨rfl, _⟩ | ⟨rfl, _⟩)
    · exact hwu₁ rfl
    · exact hwu₂ rfl
  | del v₁ K' hpre =>
    have hv₁u₁ : v₁ ≠ u₁ := (Finset.mem_erase.mp hu₁.1).1.symm
    have hv₁u₂ : v₁ ≠ u₂ := (Finset.mem_erase.mp hu₂.1).1.symm
    have hnb : ∀ x, nonNbr (G.deleteEdges {s(u₁, u₂)}) K' x = nonNbr G K' x := by
      intro x
      unfold nonNbr
      apply List.find?_congr
      intro v hv
      have hne : s(x, v) ≠ s(u₁, u₂) := by
        intro heq
        rcases Sym2.eq_iff.mp heq with ⟨_, rfl⟩ | ⟨_, rfl⟩
        · exact hu₂.2 hv
        · exact hu₁.2 hv
      simp [deleteEdges_adj, hne]
    have hGeq : delGraph (G.deleteEdges {s(u₁, u₂)}) v₁ K' =
        (delGraph G v₁ K').deleteEdges {s(u₁, u₂)} := by
      ext x y
      simp only [delGraph, deleteEdges_adj, Set.mem_singleton_iff, hnb]
      have hadj_v1 : ∀ z, (G.Adj z v₁ ∧ s(z, v₁) ≠ s(u₁, u₂)) ↔ G.Adj z v₁ := by
        intro z
        constructor
        · exact And.left
        · intro h
          refine ⟨h, ?_⟩
          intro heq
          rcases Sym2.eq_iff.mp heq with ⟨_, h2⟩ | ⟨_, h2⟩
          · exact hv₁u₂ h2
          · exact hv₁u₁ h2
      simp only [hadj_v1]
      by_cases hsxy : s(x, y) = s(u₁, u₂)
      · have hxK : x ∉ K' := by
          rcases Sym2.eq_iff.mp hsxy with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> [exact hu₁.2; exact hu₂.2]
        have hyK : y ∉ K' := by
          rcases Sym2.eq_iff.mp hsxy with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> [exact hu₂.2; exact hu₁.2]
        constructor
        · rintro (⟨_, hne⟩ | ⟨_, ⟨_, _, hnb1⟩ | ⟨_, _, hnb2⟩⟩)
          · exact absurd hsxy hne
          · exact absurd (nonNbr_mem hnb1) hyK
          · exact absurd (nonNbr_mem hnb2) hxK
        · rintro ⟨_, hne⟩
          exact absurd hsxy hne
      · simp [hsxy]
    rw [← hGeq]
    refine Step.del v₁ K' (fun u hu huK => ?_)
    rcases hpre u hu huK with ⟨v, hv, hna⟩
    exact ⟨v, hv, fun h => hna (deleteEdges_adj.mp h).1⟩

lemma Derives.deleteEdge {l A₀ G₀ K₀ A G K} (hd : Derives l A₀ G₀ K₀ A G K) {u₁ u₂ : V}
    (hu₁ : u₁ ∈ A \ K.toFinset) (hu₂ : u₂ ∈ A \ K.toFinset) :
    Derives l A₀ (G₀.deleteEdges {s(u₁, u₂)}) K₀ A (G.deleteEdges {s(u₁, u₂)}) K := by
  induction hd with
  | refl => exact Derives.refl _ _ _
  | snoc hd₁ hs ih =>
    exact Derives.snoc (ih (hs.outside_subset hu₁) (hs.outside_subset hu₂))
      (hs.deleteEdge hu₁ hu₂)

end Reduction

section JoinedDef

variable {V : Type} [Fintype V]

structure JoinedData {t : ℕ} (A : Finset V) (G : SimpleGraph V) (K : List V)
    (u : Fin t → V) (n : Fin t → ℕ) where
  inj_u : Function.Injective u
  u_mem : ∀ i, u i ∈ A
  u_notK : ∀ i, u i ∉ K
  endpt : ∀ i, Fin (n i) → V
  walk : ∀ i (j : Fin (n i)), G.Walk (u i) (endpt i j)
  isPath : ∀ i j, (walk i j).IsPath
  inSet : ∀ i j, InSet A (walk i j)
  endpt_mem : ∀ i j, endpt i j ∈ K
  avoid_K : ∀ i j v, v ∈ (walk i j).support → v ≠ endpt i j → v ∉ K
  avoid_u : ∀ i j i', u i' ∈ (walk i j).support → i' = i
  inj_endpt : ∀ i, Function.Injective (endpt i)
  inner_disj : ∀ i₁ j₁ i₂ j₂, (i₁ ≠ i₂ ∨ ¬ HEq j₁ j₂) →
    ∀ v, IsInner (walk i₁ j₁) v → ¬ IsInner (walk i₂ j₂) v

def Joined {t : ℕ} (A : Finset V) (G : SimpleGraph V) (K : List V)
    (u : Fin t → V) (n : Fin t → ℕ) : Prop :=
  Nonempty (JoinedData A G K u n)

lemma joined_of_del {t : ℕ} {A G v₁ K'} {u : Fin t → V} {n : Fin t → ℕ}
    (hcl : IsOrderedClique A G (v₁ :: K'))
    (hJ : Joined (A.erase v₁) (delGraph G v₁ K') K' u n) :
    Joined A G (v₁ :: K') u n := by
  obtain ⟨D⟩ := hJ
  have hndK' : K'.Nodup := (List.nodup_cons.mp hcl.1).2
  have hv₁K' : v₁ ∉ K' := (List.nodup_cons.mp hcl.1).1
  have decomp : ∀ i (j : Fin (n i)),
      ∃ (x : V) (q : G.Walk (u i) x) (hadj : (delGraph G v₁ K').Adj x (D.endpt i j)),
        q.IsPath ∧
        (∀ v, v ∈ (D.walk i j).support ↔ v ∈ q.support ∨ v = D.endpt i j) ∧
        D.endpt i j ∉ q.support ∧
        (∀ v ∈ q.support, v ∈ A.erase v₁ ∧ v ∉ K') := by
    intro i j
    have hne : u i ≠ D.endpt i j := fun h => D.u_notK i (h ▸ D.endpt_mem i j)
    obtain ⟨x, q', hadj, hq'p, hsupp, hnot⟩ := walk_decompose_last (D.walk i j) hne
    have hq'_out : ∀ v ∈ q'.support, v ∈ A.erase v₁ ∧ v ∉ K' := by
      intro v hv
      have hvm : v ∈ (D.walk i j).support := (hsupp v).mpr (Or.inl hv)
      have hvne : v ≠ D.endpt i j := fun h => hnot (D.isPath i j) (h ▸ hv)
      exact ⟨D.inSet i j v hvm, D.avoid_K i j v hvm hvne⟩
    have htr : ∀ a ∈ q'.support, ∀ b ∈ q'.support,
        (delGraph G v₁ K').Adj a b → G.Adj a b := fun a ha b hb h =>
      (delGraph_adj_of_notMem (hq'_out a ha).2 (hq'_out b hb).2).mp h
    let q := transferWalk q' htr
    refine ⟨x, q, hadj, transferWalk_isPath q' htr (hq'p (D.isPath i j)), ?_, ?_, ?_⟩
    · intro v; rw [transferWalk_support]; exact hsupp v
    · rw [transferWalk_support]; exact hnot (D.isPath i j)
    · intro v hv; rw [transferWalk_support] at hv; exact hq'_out v hv
  choose x q hadj hqp hsupp hnot hqout using decomp
  let pos (i : Fin t) (j : Fin (n i)) : ℕ := K'.idxOf (D.endpt i j)
  have pos_inj : ∀ i, Function.Injective (pos i) := by
    intro i j₁ j₂ heq
    have h1 := D.endpt_mem i j₁
    have h2 := D.endpt_mem i j₂
    have hk : D.endpt i j₁ = D.endpt i j₂ := by
      have := congrArg (K'[·]?) heq
      simpa [pos, List.getElem?_idxOf, h1, h2] using this
    exact D.inj_endpt i hk
  let isBad (i : Fin t) (j : Fin (n i)) : Prop := ¬ G.Adj (x i j) (D.endpt i j)
  let B (i : Fin t) : Finset (Fin (n i)) := Finset.univ.filter (isBad i)
  let smaller (i : Fin t) (j : Fin (n i)) : Finset (Fin (n i)) :=
    (B i).filter (fun j' => pos i j' < pos i j)
  have bad_prop : ∀ i j, isBad i j → G.Adj (x i j) v₁ ∧ nonNbr G K' (x i j) = some (D.endpt i j) := by
    intro i j hb
    have hxK' : x i j ∉ K' := (hqout i j (x i j) (Walk.end_mem_support _)).2
    have h := (delGraph_adj_of_notMem_mem hxK' (D.endpt_mem i j)).mp (hadj i j)
    exact h.resolve_left hb
  have pick_end : ∀ i (j : Fin (n i)),
      ∃ (e : V) (hG : G.Adj (x i j) e),
        e ∈ v₁ :: K' ∧
        (¬ isBad i j → e = D.endpt i j) ∧
        (isBad i j → (smaller i j = ∅ ∧ e = v₁) ∨
          ∃ j' ∈ smaller i j, e = D.endpt i j' ∧
            ∀ j'' ∈ smaller i j, pos i j'' ≤ pos i j') := by
    intro i j
    by_cases hb : isBad i j
    · by_cases hs : (smaller i j).Nonempty
      · obtain ⟨j', hj', hmax⟩ := Finset.exists_max_image (smaller i j) (pos i) hs
        have hlt : pos i j' < pos i j := (Finset.mem_filter.mp hj').2
        have hadj' : G.Adj (x i j) (D.endpt i j') :=
          nonNbr_adj_of_idxOf_lt hndK' (bad_prop i j hb).2 (D.endpt_mem i j') hlt
        refine ⟨D.endpt i j', hadj', List.mem_cons_of_mem _ (D.endpt_mem i j'),
          fun h => absurd hb h, fun _ => Or.inr ⟨j', hj', rfl, hmax⟩⟩
      · rw [Finset.not_nonempty_iff_eq_empty] at hs
        refine ⟨v₁, (bad_prop i j hb).1, List.mem_cons_self,
          fun h => absurd hb h, fun _ => Or.inl ⟨hs, rfl⟩⟩
    · have hadj' : G.Adj (x i j) (D.endpt i j) := not_not.mp hb
      exact ⟨D.endpt i j, hadj', List.mem_cons_of_mem _ (D.endpt_mem i j),
        fun _ => rfl, fun h => absurd h hb⟩
  choose newE hGadj hnewE_mem hgood hbad using pick_end
  have newE_not_q : ∀ i j, newE i j ∉ (q i j).support := by
    intro i j hm
    have ho := hqout i j (newE i j) hm
    rcases List.mem_cons.mp (hnewE_mem i j) with heq | hK'
    · exact (Finset.mem_erase.mp ho.1).1 heq
    · exact ho.2 hK'
  refine ⟨⟨D.inj_u, fun i => Finset.erase_subset _ _ (D.u_mem i), ?_, newE,
    fun i j => snocWalk (q i j) (hGadj i j), ?_, ?_, hnewE_mem, ?_, ?_, ?_, ?_⟩⟩
  · intro i hm
    rcases List.mem_cons.mp hm with heq | hK'
    · exact (Finset.mem_erase.mp (D.u_mem i)).1 heq
    · exact D.u_notK i hK'
  · intro i j
    exact snocWalk_isPath (q i j) (hGadj i j) (hqp i j) (newE_not_q i j)
  · intro i j v hv
    rcases (snocWalk_support_mem (q i j) (hGadj i j) v).mp hv with hqmem | rfl
    · exact Finset.erase_subset _ _ (hqout i j v hqmem).1
    · exact hcl.2.1 (newE i j) (hnewE_mem i j)
  · intro i j v hv hne
    rcases (snocWalk_support_mem (q i j) (hGadj i j) v).mp hv with hqmem | rfl
    · have ho := hqout i j v hqmem
      simp only [List.mem_cons, not_or]
      exact ⟨(Finset.mem_erase.mp ho.1).1, ho.2⟩
    · exact absurd rfl hne
  · intro i j i' hi'
    rcases (snocWalk_support_mem (q i j) (hGadj i j) (u i')).mp hi' with hqmem | heq
    · exact D.avoid_u i j i' ((hsupp i j (u i')).mpr (Or.inl hqmem))
    · exfalso
      rcases List.mem_cons.mp (heq ▸ hnewE_mem i j) with h1 | h2
      · exact (Finset.mem_erase.mp (D.u_mem i')).1 h1
      · exact D.u_notK i' h2
  · intro i j₁ j₂ heq
    by_cases hb1 : isBad i j₁ <;> by_cases hb2 : isBad i j₂
    · rcases hbad i j₁ hb1 with ⟨hs1, he1⟩ | ⟨p1, hp1, he1, hmax1⟩ <;>
      rcases hbad i j₂ hb2 with ⟨hs2, he2⟩ | ⟨p2, hp2, he2, hmax2⟩
      · by_contra hne
        have hpne : pos i j₁ ≠ pos i j₂ := fun h => hne (pos_inj i h)
        rcases lt_or_gt_of_ne hpne with hlt | hgt
        · have : j₁ ∈ smaller i j₂ :=
            Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hb1⟩, hlt⟩
          rw [hs2] at this; exact Finset.notMem_empty _ this
        · have : j₂ ∈ smaller i j₁ :=
            Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hb2⟩, hgt⟩
          rw [hs1] at this; exact Finset.notMem_empty _ this
      · rw [he1, he2] at heq
        exact absurd (heq.symm ▸ D.endpt_mem i p2) hv₁K'
      · rw [he1, he2] at heq
        exact absurd (heq ▸ D.endpt_mem i p1) hv₁K'
      · rw [he1, he2] at heq
        have hp_eq : p1 = p2 := D.inj_endpt i heq
        subst hp_eq
        by_contra hne
        have hpne : pos i j₁ ≠ pos i j₂ := fun h => hne (pos_inj i h)
        rcases lt_or_gt_of_ne hpne with hlt | hgt
        · have hj1 : j₁ ∈ smaller i j₂ :=
            Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hb1⟩, hlt⟩
          have hle := hmax2 j₁ hj1
          have hlt1 := (Finset.mem_filter.mp hp1).2
          omega
        · have hj2 : j₂ ∈ smaller i j₁ :=
            Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hb2⟩, hgt⟩
          have hle := hmax1 j₂ hj2
          have hlt2 := (Finset.mem_filter.mp hp2).2
          omega
    · rw [hgood i j₂ hb2] at heq
      rcases hbad i j₁ hb1 with ⟨_, he1⟩ | ⟨p1, hp1, he1, _⟩
      · rw [he1] at heq; exact absurd (heq.symm ▸ D.endpt_mem i j₂) hv₁K'
      · rw [he1] at heq
        have hp_eq : p1 = j₂ := D.inj_endpt i heq
        have hp_bad : isBad i p1 := (Finset.mem_filter.mp (Finset.mem_filter.mp hp1).1).2
        exact absurd (hp_eq ▸ hp_bad) hb2
    · rw [hgood i j₁ hb1] at heq
      rcases hbad i j₂ hb2 with ⟨_, he2⟩ | ⟨p2, hp2, he2, _⟩
      · rw [he2] at heq; exact absurd (heq ▸ D.endpt_mem i j₁) hv₁K'
      · rw [he2] at heq
        have hp_eq : j₁ = p2 := D.inj_endpt i heq
        have hp_bad : isBad i p2 := (Finset.mem_filter.mp (Finset.mem_filter.mp hp2).1).2
        exact absurd (hp_eq.symm ▸ hp_bad) hb1
    · rw [hgood i j₁ hb1, hgood i j₂ hb2] at heq
      exact D.inj_endpt i heq
  · intro i₁ j₁ i₂ j₂ hne v hv1 hv2
    have hinner : ∀ i j, IsInner (snocWalk (q i j) (hGadj i j)) v → IsInner (D.walk i j) v := by
      intro i j ⟨hvm, hvu, hve⟩
      have hqm : v ∈ (q i j).support :=
        ((snocWalk_support_mem (q i j) (hGadj i j) v).mp hvm).resolve_right hve
      refine ⟨(hsupp i j v).mpr (Or.inl hqm), hvu, ?_⟩
      intro heq
      exact hnot i j (heq ▸ hqm)
    exact D.inner_disj i₁ j₁ i₂ j₂ hne v (hinner i₁ j₁ hv1) (hinner i₂ j₂ hv2)

noncomputable def hitSet {t : ℕ} {A G K w} {u : Fin t → V} {n : Fin t → ℕ}
    (D : JoinedData A G (w :: K) u n) : Finset (Fin t) :=
  Finset.univ.filter (fun i => ∃ j : Fin (n i), D.endpt i j = w)

lemma joined_of_add_le_one {t : ℕ} {A G K w} {u : Fin t → V} {n : Fin t → ℕ}
    (hwK : w ∉ K) (hadj : ∀ v ∈ K, G.Adj w v) (hcl : IsOrderedClique A G K)
    (D : JoinedData A G (w :: K) u n)
    (hnomax : ∀ i, ∃ i', i' ≠ i ∧ n i ≤ n i')
    (hle : (hitSet D).card ≤ 1) :
    Joined A G K u n := by
  by_cases h0 : (hitSet D).card = 0
  · have hnow : ∀ i j, D.endpt i j ≠ w := by
      intro i j heq
      have hm : i ∈ hitSet D := Finset.mem_filter.mpr ⟨Finset.mem_univ _, j, heq⟩
      have hpos : 0 < (hitSet D).card := Finset.card_pos.mpr ⟨i, hm⟩
      omega
    refine ⟨⟨D.inj_u, D.u_mem, fun i hm => D.u_notK i (List.mem_cons_of_mem _ hm),
      D.endpt, D.walk, D.isPath, D.inSet,
      fun i j => (List.mem_cons.mp (D.endpt_mem i j)).resolve_left (hnow i j),
      fun i j v hv hne hm => D.avoid_K i j v hv hne (List.mem_cons_of_mem _ hm),
      D.avoid_u, D.inj_endpt, D.inner_disj⟩⟩
  · have h1 : (hitSet D).card = 1 := by omega
    obtain ⟨i₀, hi₀_eq⟩ := Finset.card_eq_one.mp h1
    have hi₀_mem : i₀ ∈ hitSet D := by rw [hi₀_eq]; simp
    obtain ⟨j₀, hj₀⟩ := (Finset.mem_filter.mp hi₀_mem).2
    have huniq : ∀ i j, D.endpt i j = w → i = i₀ ∧ HEq j j₀ := by
      intro i j heq
      have hi : i ∈ hitSet D := Finset.mem_filter.mpr ⟨Finset.mem_univ _, j, heq⟩
      rw [hi₀_eq, Finset.mem_singleton] at hi
      subst hi
      have hjeq : j = j₀ := D.inj_endpt i (heq.trans hj₀.symm)
      subst hjeq
      exact ⟨rfl, HEq.rfl⟩
    obtain ⟨i₁, hi₁ne, hni⟩ := hnomax i₀
    have hi₁_inK : ∀ j : Fin (n i₁), D.endpt i₁ j ∈ K.toFinset := by
      intro j
      rw [List.mem_toFinset]
      refine (List.mem_cons.mp (D.endpt_mem i₁ j)).resolve_left ?_
      intro heq
      exact hi₁ne (huniq i₁ j heq).1
    have hKcard : n i₀ ≤ K.toFinset.card := by
      have h1 : (Finset.univ.image (D.endpt i₁)).card = n i₁ := by
        rw [Finset.card_image_of_injective _ (D.inj_endpt i₁), Finset.card_fin]
      have hsub : Finset.univ.image (D.endpt i₁) ⊆ K.toFinset := by
        intro v hv
        rcases Finset.mem_image.mp hv with ⟨j, _, rfl⟩
        exact hi₁_inK j
      have h2 := Finset.card_le_card hsub
      omega
    let used : Finset V := (Finset.univ.erase j₀).image (D.endpt i₀)
    have hused_card : used.card < K.toFinset.card := by
      have h1 : used.card ≤ (Finset.univ.erase j₀).card := Finset.card_image_le
      have h2 : (Finset.univ.erase j₀).card = n i₀ - 1 := by
        rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_fin]
      have hpos : 0 < n i₀ := Fin.pos j₀
      omega
    have hdiff_ne : (K.toFinset \ used).Nonempty := by
      rw [Finset.nonempty_iff_ne_empty]
      intro hemp
      have hsub : K.toFinset ⊆ used := Finset.sdiff_eq_empty_iff_subset.mp hemp
      have := Finset.card_le_card hsub
      omega
    obtain ⟨v₀, hv₀⟩ := hdiff_ne
    rw [Finset.mem_sdiff, List.mem_toFinset] at hv₀
    rcases hv₀ with ⟨hv₀K, hv₀_notused⟩
    have hv₀_fresh : ∀ j : Fin (n i₀), j ≠ j₀ → D.endpt i₀ j ≠ v₀ := by
      intro j hj heq
      apply hv₀_notused
      exact Finset.mem_image.mpr ⟨j, Finset.mem_erase.mpr ⟨hj, Finset.mem_univ _⟩, heq⟩
    have hwv₀ : G.Adj w v₀ := hadj v₀ hv₀K
    have hv₀_not_walk : v₀ ∉ (D.walk i₀ j₀).support := by
      intro hm
      by_cases hvw : v₀ = w
      · exact hwK (hvw ▸ hv₀K)
      · exact D.avoid_K i₀ j₀ v₀ hm (by rw [hj₀]; exact hvw) (List.mem_cons_of_mem _ hv₀K)
    let newE : ∀ i, Fin (n i) → V := fun i j =>
      if D.endpt i j = w then v₀ else D.endpt i j
    let newW : ∀ i (j : Fin (n i)), G.Walk (u i) (newE i j) := fun i j =>
      if h : D.endpt i j = w then
        snocWalk ((D.walk i j).copy rfl h) hwv₀ |>.copy rfl (by simp [newE, h])
      else
        (D.walk i j).copy rfl (by simp [newE, h])
    have hmem_newW : ∀ i j v, v ∈ (newW i j).support ↔
        (D.endpt i j = w ∧ (v ∈ (D.walk i j).support ∨ v = v₀)) ∨
        (D.endpt i j ≠ w ∧ v ∈ (D.walk i j).support) := by
      intro i j v
      dsimp only [newW]
      split_ifs with h
      · rw [Walk.support_copy, snocWalk_support_mem, Walk.support_copy]
        simp [h]
      · rw [Walk.support_copy]
        simp [h]
    refine ⟨⟨D.inj_u, D.u_mem, fun i hm => D.u_notK i (List.mem_cons_of_mem _ hm),
      newE, newW, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩⟩
    · intro i j
      dsimp only [newW]
      split_ifs with h
      · obtain ⟨rfl, hj⟩ := huniq i j h
        cases hj
        refine isPath_copy (snocWalk_isPath ((D.walk i j).copy rfl h) hwv₀ ?_ ?_) _ _
        · exact isPath_copy (D.isPath i j) _ _
        · rw [Walk.support_copy]; exact hv₀_not_walk
      · exact isPath_copy (D.isPath i j) _ _
    · intro i j v hv
      rcases (hmem_newW i j v).mp hv with ⟨_, hvm | rfl⟩ | ⟨_, hvm⟩
      · exact D.inSet i j v hvm
      · exact hcl.2.1 v hv₀K
      · exact D.inSet i j v hvm
    · intro i j
      dsimp only [newE]
      split_ifs with h
      · exact hv₀K
      · exact (List.mem_cons.mp (D.endpt_mem i j)).resolve_left h
    · intro i j v hv hne hvK
      rcases (hmem_newW i j v).mp hv with ⟨heq, hvm | rfl⟩ | ⟨hneq, hvm⟩
      · by_cases hvw : v = w
        · exact hwK (hvw ▸ hvK)
        · exact D.avoid_K i j v hvm (by rw [heq]; exact hvw) (List.mem_cons_of_mem _ hvK)
      · exact hne (by simp [newE, heq])
      · exact D.avoid_K i j v hvm (by simpa [newE, hneq] using hne) (List.mem_cons_of_mem _ hvK)
    · intro i j i' hi'
      rcases (hmem_newW i j (u i')).mp hi' with ⟨_, hvm | heq⟩ | ⟨_, hvm⟩
      · exact D.avoid_u i j i' hvm
      · exact absurd (heq ▸ hv₀K) (fun hm => D.u_notK i' (List.mem_cons_of_mem _ hm))
      · exact D.avoid_u i j i' hvm
    · intro i j₁ j₂ heq
      dsimp only [newE] at heq
      by_cases h1 : D.endpt i j₁ = w <;> by_cases h2 : D.endpt i j₂ = w <;>
      simp only [h1, h2, ↓reduceIte] at heq
      · exact D.inj_endpt i (h1.trans h2.symm)
      · obtain ⟨rfl, hj⟩ := huniq i j₁ h1
        cases hj
        have hne : j₂ ≠ j₁ := fun h => h2 (h ▸ h1)
        exact absurd heq.symm (hv₀_fresh j₂ hne)
      · obtain ⟨rfl, hj⟩ := huniq i j₂ h2
        cases hj
        have hne : j₁ ≠ j₂ := fun h => h1 (h ▸ h2)
        exact absurd heq (hv₀_fresh j₁ hne)
      · exact D.inj_endpt i heq
    · intro i₁ j₁ i₂ j₂ hne v hv1 hv2
      have hinner_case : ∀ i j, IsInner (newW i j) v →
          IsInner (D.walk i j) v ∨ (D.endpt i j = w ∧ v = w) := by
        intro i j ⟨hvm, hvu, hve⟩
        rcases (hmem_newW i j v).mp hvm with ⟨heq, hwm | rfl⟩ | ⟨hneq, hwm⟩
        · by_cases hvw : v = w
          · exact Or.inr ⟨heq, hvw⟩
          · exact Or.inl ⟨hwm, hvu, by rw [heq]; exact hvw⟩
        · exact absurd (by simp [newE, heq]) hve
        · exact Or.inl ⟨hwm, hvu, by simpa [newE, hneq] using hve⟩
      rcases hinner_case i₁ j₁ hv1 with h1 | ⟨he1, rfl⟩ <;>
      rcases hinner_case i₂ j₂ hv2 with h2 | ⟨he2, heq⟩
      · exact D.inner_disj i₁ j₁ i₂ j₂ hne v h1 h2
      · subst heq
        exact D.avoid_K i₁ j₁ _ h1.1 h1.2.2 List.mem_cons_self
      · exact D.avoid_K i₂ j₂ _ h2.1 h2.2.2 List.mem_cons_self
      · obtain ⟨rfl, hj1⟩ := huniq i₁ j₁ he1
        obtain ⟨hi2, hj2⟩ := huniq i₂ j₂ he2
        subst hi2
        cases hj1; cases hj2
        rcases hne with hne | hne
        · exact hne rfl
        · exact hne HEq.rfl

end JoinedDef

section AddSplit

variable {V : Type} [Fintype V]

-- Given a JoinedData at an add step w :: K after Derives l A₀ G₀ [] A G K,
-- extract:
-- (1) internal vertex finset I' ⊆ A \ K.toFinset of all w-paths,
-- (2) for each i ∈ hitSet D, a G₀-walk from u i to w in A \ K.toFinset with inner ⊆ I',
-- (3) remaining walks in G ending in K avoiding I' ∪ {w}.
structure AddSplitData {t : ℕ} (G₀ : SimpleGraph V) {A : Finset V} {G : SimpleGraph V}
    {K : List V} {w : V} {u : Fin t → V} {n : Fin t → ℕ}
    (D : JoinedData A G (w :: K) u n) where
  I' : Finset V
  I'_sub : I' ⊆ A \ K.toFinset
  I'_not_w : w ∉ I'
  I'_not_u : ∀ i, u i ∉ I'
  wWalk : ∀ i, i ∈ hitSet D → G₀.Walk (u i) w
  wWalk_isPath : ∀ i hi, (wWalk i hi).IsPath
  wWalk_inSet : ∀ i hi, InSet A (wWalk i hi)
  wWalk_notK : ∀ i hi v, v ∈ (wWalk i hi).support → v ∉ K
  wWalk_inner_sub : ∀ i hi v, IsInner (wWalk i hi) v → v ∈ I'
  wWalk_avoid_u : ∀ i hi i', u i' ∈ (wWalk i hi).support → i' = i
  wWalk_inner_disj : ∀ i₁ hi₁ i₂ hi₂, i₁ ≠ i₂ →
    ∀ v, IsInner (wWalk i₁ hi₁) v → ¬ IsInner (wWalk i₂ hi₂) v
  rem_idx : ∀ i (k : ℕ), k < (if i ∈ hitSet D then n i - 1 else n i) → Fin (n i)
  rem_inj : ∀ i k₁ h₁ k₂ h₂, rem_idx i k₁ h₁ = rem_idx i k₂ h₂ → k₁ = k₂
  rem_not_w : ∀ i k h, D.endpt i (rem_idx i k h) ≠ w
  rem_avoid_I' : ∀ i k h v, v ∈ (D.walk i (rem_idx i k h)).support → v ∉ I'
  rem_avoid_w : ∀ i k h, w ∉ (D.walk i (rem_idx i k h)).support

lemma build_addSplit {t l : ℕ} {A₀ : Finset V} {G₀ : SimpleGraph V} {A : Finset V}
    {G : SimpleGraph V} {K : List V} {w : V} {u : Fin t → V} {n : Fin t → ℕ}
    (hd : Derives l A₀ G₀ [] A G K) (hwK : w ∉ K)
    (D : JoinedData A G (w :: K) u n) :
    Nonempty (AddSplitData G₀ D) := by
  have hit_j : ∀ i, i ∈ hitSet D → ∃ j : Fin (n i), D.endpt i j = w :=
    fun i hi => (Finset.mem_filter.mp hi).2
  choose jw hjw using hit_j
  let I' : Finset V := Finset.univ.filter (fun v =>
    ∃ (i : Fin t) (hi : i ∈ hitSet D), IsInner (D.walk i (jw i hi)) v)
  have hI'_sub : I' ⊆ A \ K.toFinset := by
    intro v hv
    rcases (Finset.mem_filter.mp hv).2 with ⟨i, hi, hvm, _, hve⟩
    refine Finset.mem_sdiff.mpr ⟨D.inSet i (jw i hi) v hvm, ?_⟩
    rw [List.mem_toFinset]
    exact fun hm => D.avoid_K i (jw i hi) v hvm hve (List.mem_cons_of_mem _ hm)
  have hI'_not_w : w ∉ I' := by
    intro hm
    rcases (Finset.mem_filter.mp hm).2 with ⟨i, hi, _, _, hve⟩
    exact hve (hjw i hi).symm
  have hI'_not_u : ∀ i, u i ∉ I' := by
    intro i hm
    rcases (Finset.mem_filter.mp hm).2 with ⟨i', hi', hvm, hvu, _⟩
    exact hvu (congrArg u (D.avoid_u i' (jw i' hi') i hvm))
  have hwWalk_tr : ∀ i (hi : i ∈ hitSet D) x, x ∈ (D.walk i (jw i hi)).support →
      ∀ y, y ∈ (D.walk i (jw i hi)).support → G.Adj x y → G₀.Adj x y := by
    intro i hi x hx y hy hxy
    have hxK : x ∉ K := by
      by_cases hxw : x = w
      · exact hxw ▸ hwK
      · exact fun hm => D.avoid_K i (jw i hi) x hx (by rw [hjw i hi]; exact hxw)
          (List.mem_cons_of_mem _ hm)
    have hyK : y ∉ K := by
      by_cases hyw : y = w
      · exact hyw ▸ hwK
      · exact fun hm => D.avoid_K i (jw i hi) y hy (by rw [hjw i hi]; exact hyw)
          (List.mem_cons_of_mem _ hm)
    exact (hd.adj_outside (D.inSet i (jw i hi) x hx) (D.inSet i (jw i hi) y hy) hxK hyK).mp hxy
  let wWalk : ∀ i, i ∈ hitSet D → G₀.Walk (u i) w := fun i hi =>
    (transferWalk (D.walk i (jw i hi)) (hwWalk_tr i hi)).copy rfl (hjw i hi)
  have hwSupp : ∀ i hi, (wWalk i hi).support = (D.walk i (jw i hi)).support := by
    intro i hi
    simp only [wWalk, Walk.support_copy, transferWalk_support]
  -- For remaining indices, map Fin (n i - 1) into Fin (n i) avoiding jw i hi
  let remIdx : ∀ i (k : ℕ), k < (if i ∈ hitSet D then n i - 1 else n i) → Fin (n i) :=
    fun i k hk =>
      if hi : i ∈ hitSet D then
        if hlt : k < (jw i hi).1 then ⟨k, by omega⟩
        else ⟨k + 1, by simp only [hi, ↓reduceIte] at hk; omega⟩
      else
        ⟨k, by simp only [hi, ↓reduceIte] at hk; exact hk⟩
  have hrem_ne_jw : ∀ i (hi : i ∈ hitSet D) k hk, remIdx i k hk ≠ jw i hi := by
    intro i hi k hk heq
    dsimp only [remIdx] at heq
    rw [dif_pos hi] at heq
    split_ifs at heq with hlt
    · have hval : k = (jw i hi).1 := congrArg Fin.val heq
      omega
    · have hval : k + 1 = (jw i hi).1 := congrArg Fin.val heq
      omega
  refine ⟨⟨I', hI'_sub, hI'_not_w, hI'_not_u, wWalk, ?_, ?_, ?_, ?_, ?_, ?_,
    remIdx, ?_, ?_, ?_, ?_⟩⟩
  · intro i hi
    exact isPath_copy (transferWalk_isPath _ _ (D.isPath i (jw i hi))) _ _
  · intro i hi v hv
    rw [hwSupp] at hv; exact D.inSet i (jw i hi) v hv
  · intro i hi v hv hvK
    rw [hwSupp] at hv
    by_cases hvw : v = w
    · exact hwK (hvw ▸ hvK)
    · exact D.avoid_K i (jw i hi) v hv (by rw [hjw i hi]; exact hvw) (List.mem_cons_of_mem _ hvK)
  · intro i hi v hv
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, i, hi, ?_⟩
    rcases hv with ⟨hvm, hvu, hvw⟩
    rw [hwSupp] at hvm
    exact ⟨hvm, hvu, by rw [hjw i hi]; exact hvw⟩
  · intro i hi i' hi'
    rw [hwSupp] at hi'; exact D.avoid_u i (jw i hi) i' hi'
  · intro i₁ hi₁ i₂ hi₂ hne v hv1 hv2
    rcases hv1 with ⟨h1, hu1, hw1⟩
    rcases hv2 with ⟨h2, hu2, hw2⟩
    rw [hwSupp] at h1 h2
    exact D.inner_disj i₁ (jw i₁ hi₁) i₂ (jw i₂ hi₂) (Or.inl hne) v
      ⟨h1, hu1, by rw [hjw i₁ hi₁]; exact hw1⟩ ⟨h2, hu2, by rw [hjw i₂ hi₂]; exact hw2⟩
  · intro i k₁ h₁ k₂ h₂ heq
    dsimp only [remIdx] at heq
    by_cases hi : i ∈ hitSet D
    · rw [dif_pos hi, dif_pos hi] at heq
      by_cases hlt1 : k₁ < (jw i hi).1 <;> by_cases hlt2 : k₂ < (jw i hi).1 <;>
      simp only [hlt1, hlt2, ↓reduceDIte] at heq
      · have hval : k₁ = k₂ := congrArg Fin.val heq; omega
      · have hval : k₁ = k₂ + 1 := congrArg Fin.val heq; omega
      · have hval : k₁ + 1 = k₂ := congrArg Fin.val heq; omega
      · have hval : k₁ + 1 = k₂ + 1 := congrArg Fin.val heq; omega
    · rw [dif_neg hi, dif_neg hi] at heq
      exact congrArg Fin.val heq
  · intro i k hk heq
    by_cases hi : i ∈ hitSet D
    · exact hrem_ne_jw i hi k hk (D.inj_endpt i (heq.trans (hjw i hi).symm))
    · exact hi (Finset.mem_filter.mpr ⟨Finset.mem_univ _, remIdx i k hk, heq⟩)
  · intro i k hk v hvm hvI
    rcases (Finset.mem_filter.mp hvI).2 with ⟨i', hi', hvm', hvu', hve'⟩
    have hneq_pair : i ≠ i' ∨ ¬ HEq (remIdx i k hk) (jw i' hi') := by
      by_cases hii : i = i'
      · subst hii
        refine Or.inr (fun h => hrem_ne_jw i hi' k hk (eq_of_heq h))
      · exact Or.inl hii
    have hv_ne_u : v ≠ u i := by
      rintro rfl
      exact hvu' (congrArg u (D.avoid_u i' (jw i' hi') i hvm'))
    have hv_ne_end : v ≠ D.endpt i (remIdx i k hk) := by
      intro h
      have hnotw : D.endpt i (remIdx i k hk) ≠ w := by
        by_cases hi : i ∈ hitSet D
        · exact fun heq => hrem_ne_jw i hi k hk (D.inj_endpt i (heq.trans (hjw i hi).symm))
        · exact fun heq => hi (Finset.mem_filter.mpr ⟨Finset.mem_univ _, remIdx i k hk, heq⟩)
      have hK : D.endpt i (remIdx i k hk) ∈ K :=
        (List.mem_cons.mp (D.endpt_mem i (remIdx i k hk))).resolve_left hnotw
      exact D.avoid_K i' (jw i' hi') v hvm' hve' (List.mem_cons_of_mem _ (h ▸ hK))
    exact D.inner_disj i (remIdx i k hk) i' (jw i' hi') hneq_pair v
      ⟨hvm, hv_ne_u, hv_ne_end⟩ ⟨hvm', hvu', hve'⟩
  · intro i k hk hwm
    have hnotw : D.endpt i (remIdx i k hk) ≠ w := by
      by_cases hi : i ∈ hitSet D
      · exact fun heq => hrem_ne_jw i hi k hk (D.inj_endpt i (heq.trans (hjw i hi).symm))
      · exact fun heq => hi (Finset.mem_filter.mpr ⟨Finset.mem_univ _, remIdx i k hk, heq⟩)
    exact D.avoid_K i (remIdx i k hk) w hwm hnotw.symm List.mem_cons_self

-- Helper: build Joined (A \ S) G K u' n' from AddSplitData by selecting old terminals
-- (from a map old : Fin t' → Option (Fin t), where `none` means the new terminal `w`).
lemma joined_from_split {t t' : ℕ} {G₀ : SimpleGraph V} {A : Finset V} {G : SimpleGraph V}
    {K : List V} {w : V} {u : Fin t → V} {n : Fin t → ℕ}
    (hwA : w ∈ A) (hwK : w ∉ K) (hadj : ∀ v ∈ K, G.Adj w v) (hcl : IsOrderedClique A G K)
    (D : JoinedData A G (w :: K) u n) (sp : AddSplitData G₀ D)
    (S : Finset V) (hS_sub : S ⊆ A \ K.toFinset) (hI'_sub : sp.I' ⊆ S)
    (u' : Fin t' → V) (n' : Fin t' → ℕ)
    (h_inj : Function.Injective u')
    (h_u'_S : ∀ i', u' i' ∉ S)
    (h_src : ∀ i',
      (u' i' = w ∧ n' i' ≤ K.length) ∨
      (∃ i : Fin t, u' i' = u i ∧ n' i' ≤ (if i ∈ hitSet D then n i - 1 else n i)))
    (h_S_avoid_rem : ∀ i' i, u' i' = u i →
      ∀ (k : Fin (n' i')) (hk : k.1 < (if i ∈ hitSet D then n i - 1 else n i)),
        ∀ v ∈ (D.walk i (sp.rem_idx i k.1 hk)).support, v ∉ S)
    (h_w_avoid_rem : ∀ i' i, u' i' = u i → ∀ i'', u' i'' = w →
      ∀ (k : Fin (n' i')) (hk : k.1 < (if i ∈ hitSet D then n i - 1 else n i)),
        w ∉ (D.walk i (sp.rem_idx i k.1 hk)).support) :
    Joined (A \ S) G K u' n' := by
  -- Helper: pick endpt and walk for each i'
  have pick : ∀ i' : Fin t',
      ∃ (ep : Fin (n' i') → V) (wk : ∀ j, G.Walk (u' i') (ep j)),
        Function.Injective ep ∧
        (∀ j, (wk j).IsPath) ∧
        (∀ j, InSet (A \ S) (wk j)) ∧
        (∀ j, ep j ∈ K) ∧
        (∀ j v, v ∈ (wk j).support → v ≠ ep j → v ∉ K) ∧
        (∀ j i'', u' i'' ∈ (wk j).support → i'' = i') ∧
        ((u' i' = w ∧ ∀ j v, ¬ IsInner (wk j) v) ∨
         (∃ (i : Fin t) (hi : u' i' = u i) (hle : n' i' ≤ if i ∈ hitSet D then n i - 1 else n i),
           ∀ j v, IsInner (wk j) v → IsInner (D.walk i (sp.rem_idx i j.1 (lt_of_lt_of_le j.2 hle))) v)) := by
    intro i'
    rcases h_src i' with ⟨hw_eq, hKlen⟩ | ⟨i, hu_eq, hle⟩
    · let ep : Fin (n' i') → V := fun j => K[j.1]'(lt_of_lt_of_le j.2 hKlen)
      have hep_mem : ∀ j, ep j ∈ K := fun j => List.getElem_mem _
      have hep_inj : Function.Injective ep := by
        intro j₁ j₂ heq
        exact Fin.ext ((List.Nodup.getElem_inj_iff hcl.1).mp heq)
      let wk : ∀ j, G.Walk (u' i') (ep j) := fun j =>
        (Walk.cons (hadj (ep j) (hep_mem j)) Walk.nil).copy hw_eq.symm rfl
      refine ⟨ep, wk, hep_inj, ?_, ?_, hep_mem, ?_, ?_, Or.inl ⟨hw_eq, ?_⟩⟩
      · intro j; exact isPath_copy (walk_edge_isPath _) _ _
      · intro j v hv
        rw [Walk.support_copy] at hv
        simp only [Walk.support_cons, Walk.support_nil, List.mem_cons, List.not_mem_nil,
          or_false] at hv
        rcases hv with rfl | rfl
        · exact Finset.mem_sdiff.mpr ⟨hwA, hw_eq ▸ h_u'_S i'⟩
        · refine Finset.mem_sdiff.mpr ⟨hcl.2.1 _ (hep_mem j), fun hm => ?_⟩
          exact (Finset.mem_sdiff.mp (hS_sub hm)).2 (List.mem_toFinset.mpr (hep_mem j))
      · intro j v hv hne
        rw [Walk.support_copy] at hv
        simp only [Walk.support_cons, Walk.support_nil, List.mem_cons, List.not_mem_nil,
          or_false] at hv
        rcases hv with rfl | rfl
        · exact hwK
        · exact absurd rfl hne
      · intro j i'' hi''
        rw [Walk.support_copy] at hi''
        simp only [Walk.support_cons, Walk.support_nil, List.mem_cons, List.not_mem_nil,
          or_false] at hi''
        rcases hi'' with heq | heq
        · exact h_inj (heq.trans hw_eq.symm)
        · exfalso
          rcases h_src i'' with ⟨h1, _⟩ | ⟨i0, h1, _⟩
          · exact hwK (h1 ▸ heq ▸ hep_mem j)
          · exact D.u_notK i0 (List.mem_cons_of_mem _ (h1 ▸ heq ▸ hep_mem j))
      · intro j v hv
        rcases hv with ⟨hvm, hva, hvb⟩
        rw [Walk.support_copy] at hvm
        exact walk_edge_not_isInner (hadj (ep j) (hep_mem j)) v ⟨hvm, hw_eq ▸ hva, hvb⟩
    · let idx (j : Fin (n' i')) : Fin (n i) := sp.rem_idx i j.1 (lt_of_lt_of_le j.2 hle)
      let ep : Fin (n' i') → V := fun j => D.endpt i (idx j)
      let wk : ∀ j, G.Walk (u' i') (ep j) := fun j =>
        (D.walk i (idx j)).copy hu_eq.symm rfl
      refine ⟨ep, wk, ?_, ?_, ?_, ?_, ?_, ?_, Or.inr ⟨i, hu_eq, hle, ?_⟩⟩
      · intro j₁ j₂ heq
        have h1 := D.inj_endpt i heq
        exact Fin.ext (sp.rem_inj i j₁.1 _ j₂.1 _ h1)
      · intro j; exact isPath_copy (D.isPath i (idx j)) _ _
      · intro j v hv
        rw [Walk.support_copy] at hv
        exact Finset.mem_sdiff.mpr ⟨D.inSet i (idx j) v hv,
          h_S_avoid_rem i' i hu_eq j (lt_of_lt_of_le j.2 hle) v hv⟩
      · intro j
        exact (List.mem_cons.mp (D.endpt_mem i (idx j))).resolve_left (sp.rem_not_w i j.1 _)
      · intro j v hv hne hvK
        rw [Walk.support_copy] at hv
        exact D.avoid_K i (idx j) v hv hne (List.mem_cons_of_mem _ hvK)
      · intro j i'' hi''
        rw [Walk.support_copy] at hi''
        rcases h_src i'' with ⟨h1, _⟩ | ⟨i0, h1, _⟩
        · exact absurd (h1 ▸ hi'') (h_w_avoid_rem i' i hu_eq i'' h1 j _)
        · have hi0 : i0 = i := D.avoid_u i (idx j) i0 (h1 ▸ hi'')
          exact h_inj (h1.trans (hi0 ▸ hu_eq.symm))
      · intro j v ⟨hvm, hva, hvb⟩
        rw [Walk.support_copy] at hvm
        exact ⟨hvm, hu_eq ▸ hva, hvb⟩
  choose ep wk hep_inj hwp hwin hepK havK havU hcase using pick
  refine ⟨⟨h_inj, ?_, ?_, ep, wk, hwp, hwin, hepK, havK, havU, hep_inj, ?_⟩⟩
  · intro i'
    refine Finset.mem_sdiff.mpr ⟨?_, h_u'_S i'⟩
    rcases h_src i' with ⟨h1, _⟩ | ⟨i, h1, _⟩
    · exact h1.symm ▸ hwA
    · exact h1.symm ▸ D.u_mem i
  · intro i' hm
    rcases h_src i' with ⟨h1, _⟩ | ⟨i, h1, _⟩
    · exact hwK (h1 ▸ hm)
    · exact D.u_notK i (List.mem_cons_of_mem _ (h1 ▸ hm))
  · intro i₁ j₁ i₂ j₂ hne v hv1 hv2
    rcases hcase i₁ with ⟨_, hno1⟩ | ⟨a₁, ha₁, hle₁, hin1⟩
    · exact hno1 j₁ v hv1
    rcases hcase i₂ with ⟨_, hno2⟩ | ⟨a₂, ha₂, hle₂, hin2⟩
    · exact hno2 j₂ v hv2
    have h1 := hin1 j₁ v hv1
    have h2 := hin2 j₂ v hv2
    have hpair : a₁ ≠ a₂ ∨
        ¬ HEq (sp.rem_idx a₁ j₁.1 (lt_of_lt_of_le j₁.2 hle₁))
              (sp.rem_idx a₂ j₂.1 (lt_of_lt_of_le j₂.2 hle₂)) := by
      by_cases hae : a₁ = a₂
      · subst hae
        have hi_eq : i₁ = i₂ := h_inj (ha₁.trans ha₂.symm)
        subst hi_eq
        refine Or.inr (fun heq => ?_)
        have hval : j₁.1 = j₂.1 := sp.rem_inj a₁ j₁.1 _ j₂.1 _ (eq_of_heq heq)
        have hjeq : j₁ = j₂ := Fin.ext hval
        subst hjeq
        exact hne.elim (fun h => h rfl) (fun h => h HEq.rfl)
      · exact Or.inl hae
    exact D.inner_disj a₁ _ a₂ _ hpair v h1 h2

lemma K_length_ge_of_rem {t : ℕ} {A G K w} {u : Fin t → V} {n : Fin t → ℕ}
    (hcl : IsOrderedClique A G K) (D : JoinedData A G (w :: K) u n)
    {i : Fin t} (hi : i ∉ hitSet D) : n i ≤ K.length := by
  have hsub : Finset.univ.image (D.endpt i) ⊆ K.toFinset := by
    intro v hv
    rcases Finset.mem_image.mp hv with ⟨j, _, rfl⟩
    rw [List.mem_toFinset]
    refine (List.mem_cons.mp (D.endpt_mem i j)).resolve_left ?_
    intro heq
    exact hi (Finset.mem_filter.mpr ⟨Finset.mem_univ _, j, heq⟩)
  have hc := Finset.card_le_card hsub
  rw [Finset.card_image_of_injective _ (D.inj_endpt i), Finset.card_fin,
    List.toFinset_card_of_nodup hcl.1] at hc
  exact hc

end AddSplit

section Configs

variable {V : Type} [Fintype V]

-- Config (1, 1)
lemma config_1_1 : ∀ l (A₀ : Finset V) (G₀ : SimpleGraph V) (A : Finset V) (G : SimpleGraph V)
    (K : List V) (u₁ u₂ : V),
    Derives l A₀ G₀ [] A G K →
    Joined A G K ![u₁, u₂] ![1, 1] →
    ∃ p : G₀.Walk u₁ u₂, p.IsPath ∧ InSet A₀ p := by
  intro l
  induction l with
  | zero =>
    intro A₀ G₀ A G K u₁ u₂ hd hJ
    cases hd
    obtain ⟨D⟩ := hJ
    exact absurd (D.endpt_mem 0 ⟨0, by decide⟩) (by simp)
  | succ l ih =>
    intro A₀ G₀ A G K_out u₁ u₂ hd hJ
    cases hd with
    | snoc hd₁ hs =>
      rename_i A₁ G₁ K
      have hcl₁ := hd₁.isOrderedClique
      cases hs with
      | del v₁ K' hpre =>
        exact ih A₀ G₀ _ _ _ u₁ u₂ hd₁ (joined_of_del hcl₁ hJ)
      | add w hwA hwK hadj =>
        obtain ⟨D⟩ := hJ
        by_cases hle : (hitSet D).card ≤ 1
        · have hnomax : ∀ i : Fin 2, ∃ i', i' ≠ i ∧ (![1, 1] : Fin 2 → ℕ) i ≤ ![1, 1] i' := by
            intro i; fin_cases i
            · exact ⟨1, by decide, by decide⟩
            · exact ⟨0, by decide, by decide⟩
          exact ih A₀ G₀ _ _ _ u₁ u₂ hd₁ (joined_of_add_le_one hwK hadj hcl₁ D hnomax hle)
        · have h2 : 2 ≤ (hitSet D).card := by omega
          have h0 : (0 : Fin 2) ∈ hitSet D := by
            by_contra h0
            have hsub : hitSet D ⊆ {1} := by
              intro i hi; fin_cases i
              · exact absurd hi h0
              · simp
            have := Finset.card_le_card hsub; simp at this; omega
          have h1 : (1 : Fin 2) ∈ hitSet D := by
            by_contra h1
            have hsub : hitSet D ⊆ {0} := by
              intro i hi; fin_cases i
              · simp
              · exact absurd hi h1
            have := Finset.card_le_card hsub; simp at this; omega
          obtain ⟨sp⟩ := build_addSplit hd₁ hwK D
          let p0 : G₀.Walk u₁ w := sp.wWalk 0 h0
          let p1 : G₀.Walk u₂ w := sp.wWalk 1 h1
          have hdisj : ∀ v ∈ p0.support, v ∈ p1.reverse.support → v = w := by
            intro v hv0 hv1
            rw [Walk.support_reverse, List.mem_reverse] at hv1
            by_contra hvw
            have hvu1 : v ≠ u₁ := by
              rintro rfl
              exact absurd (sp.wWalk_avoid_u 1 h1 0 hv1) (by decide : (0 : Fin 2) ≠ 1)
            have hvu2 : v ≠ u₂ := by
              rintro rfl
              exact absurd (sp.wWalk_avoid_u 0 h0 1 hv0) (by decide : (1 : Fin 2) ≠ 0)
            exact sp.wWalk_inner_disj 0 h0 1 h1 (by decide) v ⟨hv0, hvu1, hvw⟩ ⟨hv1, hvu2, hvw⟩
          refine ⟨p0.append p1.reverse,
            append_isPath (sp.wWalk_isPath 0 h0) (sp.wWalk_isPath 1 h1).reverse hdisj, ?_⟩
          intro v hv
          rcases mem_append_support.mp hv with hv0 | hv1
          · exact hd₁.subset (sp.wWalk_inSet 0 h0 v hv0)
          · rw [Walk.support_reverse, List.mem_reverse] at hv1
            exact hd₁.subset (sp.wWalk_inSet 1 h1 v hv1)

-- Config (1, 1, 1)
lemma config_1_1_1 : ∀ l (A₀ : Finset V) (G₀ : SimpleGraph V) (A : Finset V) (G : SimpleGraph V)
    (K : List V) (u : Fin 3 → V),
    Derives l A₀ G₀ [] A G K →
    Joined A G K u ![1, 1, 1] →
    ∃ (y : V) (P : ∀ i : Fin 3, G₀.Walk y (u i)),
      y ∈ A₀ ∧ (∀ i, y ≠ u i) ∧
      (∀ i, (P i).IsPath ∧ InSet A₀ (P i)) ∧
      (∀ i j, u j ∈ (P i).support → j = i) ∧
      (∀ i j, i ≠ j → ∀ v, IsInner (P i) v → ¬ IsInner (P j) v) := by
  intro l
  induction l with
  | zero =>
    intro A₀ G₀ A G K u hd hJ
    cases hd
    obtain ⟨D⟩ := hJ
    exact absurd (D.endpt_mem 0 ⟨0, by decide⟩) (by simp)
  | succ l ih =>
    intro A₀ G₀ A G K_out u hd hJ
    cases hd with
    | snoc hd₁ hs =>
      rename_i A₁ G₁ K
      have hcl₁ := hd₁.isOrderedClique
      cases hs with
      | del v₁ K' hpre =>
        exact ih A₀ G₀ _ _ _ u hd₁ (joined_of_del hcl₁ hJ)
      | add w hwA hwK hadj =>
        obtain ⟨D⟩ := hJ
        by_cases hle : (hitSet D).card ≤ 1
        · have hnomax : ∀ i : Fin 3, ∃ i', i' ≠ i ∧ (![1, 1, 1] : Fin 3 → ℕ) i ≤ ![1, 1, 1] i' := by
            intro i; fin_cases i
            · exact ⟨1, by decide, by decide⟩
            · exact ⟨0, by decide, by decide⟩
            · exact ⟨0, by decide, by decide⟩
          exact ih A₀ G₀ _ _ _ u hd₁ (joined_of_add_le_one hwK hadj hcl₁ D hnomax hle)
        · obtain ⟨sp⟩ := build_addSplit hd₁ hwK D
          have hw_not_u : ∀ i, w ≠ u i := fun i h => D.u_notK i (h ▸ List.mem_cons_self)
          by_cases h3 : (hitSet D).card = 3
          · have hall : ∀ i : Fin 3, i ∈ hitSet D := by
              have hu : hitSet D = Finset.univ :=
                Finset.eq_univ_of_card _ (by simp [h3])
              intro i; rw [hu]; exact Finset.mem_univ _
            refine ⟨w, fun i => (sp.wWalk i (hall i)).reverse, hd₁.subset hwA, hw_not_u, ?_, ?_, ?_⟩
            · intro i
              exact ⟨(sp.wWalk_isPath i (hall i)).reverse,
                inSet_reverse.mpr (inSet_mono hd₁.subset (sp.wWalk_inSet i (hall i)))⟩
            · intro i j hj
              rw [Walk.support_reverse, List.mem_reverse] at hj
              exact sp.wWalk_avoid_u i (hall i) j hj
            · intro i j hne v hv1 hv2
              exact sp.wWalk_inner_disj i (hall i) j (hall j) hne v
                (isInner_reverse.mp hv1) (isInner_reverse.mp hv2)
          · -- card = 2: one index i₀ is not in hitSet D, the other two are
            have h2 : (hitSet D).card = 2 := by
              have hle3 : (hitSet D).card ≤ 3 := by
                have := Finset.card_le_univ (hitSet D); simpa using this
              omega
            have hmiss : ∃ i₀ : Fin 3, i₀ ∉ hitSet D := by
              by_contra h
              push Not at h
              have hu : hitSet D = Finset.univ := Finset.eq_univ_iff_forall.mpr h
              rw [hu, Finset.card_univ, Fintype.card_fin] at h2
              omega
            obtain ⟨i₀, hi₀⟩ := hmiss
            have hhit : ∀ i : Fin 3, i ≠ i₀ → i ∈ hitSet D := by
              intro i hne
              by_contra hi
              have hsub : hitSet D ⊆ (Finset.univ.erase i₀).erase i := by
                intro x hx
                exact Finset.mem_erase.mpr ⟨fun h => hi (h ▸ hx),
                  Finset.mem_erase.mpr ⟨fun h => hi₀ (h ▸ hx), Finset.mem_univ _⟩⟩
              have hc := Finset.card_le_card hsub
              rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hne, Finset.mem_univ _⟩),
                Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ,
                Fintype.card_fin] at hc
              omega
            let S : Finset V := sp.I' ∪ (Finset.univ.erase i₀).image u
            have hS_sub : S ⊆ A \ K.toFinset := by
              intro v hv
              rcases Finset.mem_union.mp hv with hvI | hvU
              · exact sp.I'_sub hvI
              · rcases Finset.mem_image.mp hvU with ⟨i, _, rfl⟩
                exact Finset.mem_sdiff.mpr ⟨D.u_mem i,
                  by rw [List.mem_toFinset]; exact fun hm => D.u_notK i (List.mem_cons_of_mem _ hm)⟩
            have hu0_notS : u i₀ ∉ S := by
              intro hm
              rcases Finset.mem_union.mp hm with h1 | h2
              · exact sp.I'_not_u i₀ h1
              · rcases Finset.mem_image.mp h2 with ⟨i, hi, heq⟩
                exact (Finset.mem_erase.mp hi).1 (D.inj_u heq)
            have hw_notS : w ∉ S := by
              intro hm
              rcases Finset.mem_union.mp hm with h1 | h2
              · exact sp.I'_not_w h1
              · rcases Finset.mem_image.mp h2 with ⟨i, _, heq⟩
                exact hw_not_u i heq.symm
            have hKlen : 1 ≤ K.length := by
              have h := K_length_ge_of_rem hcl₁ D hi₀
              have h1 : (![1, 1, 1] : Fin 3 → ℕ) i₀ = 1 := by fin_cases i₀ <;> rfl
              omega
            have hJ11 : Joined (A \ S) G K ![u i₀, w] ![1, 1] := by
              refine joined_from_split hwA hwK hadj hcl₁ D sp S hS_sub Finset.subset_union_left
                ![u i₀, w] ![1, 1] ?_ ?_ ?_ ?_ ?_
              · intro a b hab
                fin_cases a <;> fin_cases b
                · rfl
                · exact absurd hab (hw_not_u i₀).symm
                · exact absurd hab (hw_not_u i₀)
                · rfl
              · intro a; fin_cases a <;> [exact hu0_notS; exact hw_notS]
              · intro a; fin_cases a
                · refine Or.inr ⟨i₀, rfl, ?_⟩
                  simp only [hi₀, ↓reduceIte]
                  fin_cases i₀ <;> decide
                · exact Or.inl ⟨rfl, hKlen⟩
              · intro a i ha k hk v hv hvs
                rcases Finset.mem_union.mp hvs with hvI | hvU
                · exact sp.rem_avoid_I' i k.1 hk v hv hvI
                · rcases Finset.mem_image.mp hvU with ⟨i', hi', rfl⟩
                  have hi'i : i' = i := D.avoid_u i (sp.rem_idx i k.1 hk) i' hv
                  have hii0 : i = i₀ := by
                    fin_cases a
                    · exact D.inj_u ha.symm
                    · exact absurd ha (hw_not_u i)
                  exact (Finset.mem_erase.mp hi').1 (hi'i.trans hii0)
              · intro a i _ _ _ k hk
                exact sp.rem_avoid_w i k.1 hk
            have hderS := hd₁.erase_set hS_sub
            obtain ⟨p0, hp0_path, hp0_in⟩ := config_1_1 l (A₀ \ S) G₀ (A \ S) G K (u i₀) w hderS hJ11
            let P : ∀ i : Fin 3, G₀.Walk w (u i) := fun i =>
              if h : i = i₀ then p0.reverse.copy rfl (by rw [h])
              else (sp.wWalk i (hhit i h)).reverse
            have hP_supp : ∀ i v, v ∈ (P i).support ↔
                (i = i₀ ∧ v ∈ p0.support) ∨
                (∃ h : i ≠ i₀, v ∈ (sp.wWalk i (hhit i h)).support) := by
              intro i v
              dsimp only [P]
              split_ifs with h
              · rw [Walk.support_copy, Walk.support_reverse, List.mem_reverse]; simp [h]
              · rw [Walk.support_reverse, List.mem_reverse]; simp [h]
            refine ⟨w, P, hd₁.subset hwA, hw_not_u, ?_, ?_, ?_⟩
            · intro i
              dsimp only [P]
              split_ifs with h
              · exact ⟨isPath_copy hp0_path.reverse _ _, fun v hv => by
                  rw [Walk.support_copy, Walk.support_reverse, List.mem_reverse] at hv
                  exact (Finset.mem_sdiff.mp (hp0_in v hv)).1⟩
              · exact ⟨(sp.wWalk_isPath i (hhit i h)).reverse,
                  inSet_reverse.mpr (inSet_mono hd₁.subset (sp.wWalk_inSet i (hhit i h)))⟩
            · intro i j hj
              rcases (hP_supp i (u j)).mp hj with ⟨rfl, hm⟩ | ⟨h, hm⟩
              · by_contra hne
                have huS : u j ∈ S := Finset.mem_union_right _
                  (Finset.mem_image.mpr ⟨j, Finset.mem_erase.mpr ⟨hne, Finset.mem_univ _⟩, rfl⟩)
                exact (Finset.mem_sdiff.mp (hp0_in (u j) hm)).2 huS
              · exact sp.wWalk_avoid_u i (hhit i h) j hm
            · intro i j hne v hv1 hv2
              rcases (hP_supp i v).mp hv1.1 with ⟨rfl, h1⟩ | ⟨hi, h1⟩ <;>
              rcases (hP_supp j v).mp hv2.1 with ⟨rfl, h2⟩ | ⟨hj, h2⟩
              · exact hne rfl
              · have hvI : v ∈ sp.I' := sp.wWalk_inner_sub j (hhit j hj) v ⟨h2, hv2.2.2, hv2.2.1⟩
                exact (Finset.mem_sdiff.mp (hp0_in v h1)).2 (Finset.mem_union_left _ hvI)
              · have hvI : v ∈ sp.I' := sp.wWalk_inner_sub i (hhit i hi) v ⟨h1, hv1.2.2, hv1.2.1⟩
                exact (Finset.mem_sdiff.mp (hp0_in v h2)).2 (Finset.mem_union_left _ hvI)
              · exact sp.wWalk_inner_disj i (hhit i hi) j (hhit j hj) hne v
                  ⟨h1, hv1.2.2, hv1.2.1⟩ ⟨h2, hv2.2.2, hv2.2.1⟩

-- Config (2, 2, 1)
-- Returns z ∈ A₀ (distinct from p, q, r) and 4 internally disjoint paths in A₀:
-- pq : p → q, zp : z → p, zq : z → q, zr : z → r, avoiding unused terminals of {p, q, r, z}.
structure Config221Out (A₀ : Finset V) (G₀ : SimpleGraph V) (p q r : V) where
  z : V
  z_mem : z ∈ A₀
  z_ne : z ≠ p ∧ z ≠ q ∧ z ≠ r
  pq : G₀.Walk p q
  zp : G₀.Walk z p
  zq : G₀.Walk z q
  zr : G₀.Walk z r
  paths_ok : pq.IsPath ∧ zp.IsPath ∧ zq.IsPath ∧ zr.IsPath
  inSet_ok : InSet A₀ pq ∧ InSet A₀ zp ∧ InSet A₀ zq ∧ InSet A₀ zr
  avoid_ok :
    (z ∉ pq.support ∧ r ∉ pq.support) ∧
    (q ∉ zp.support ∧ r ∉ zp.support) ∧
    (p ∉ zq.support ∧ r ∉ zq.support) ∧
    (p ∉ zr.support ∧ q ∉ zr.support)
  disj_ok :
    (∀ v, IsInner pq v → ¬ IsInner zp v ∧ ¬ IsInner zq v ∧ ¬ IsInner zr v) ∧
    (∀ v, IsInner zp v → ¬ IsInner zq v ∧ ¬ IsInner zr v) ∧
    (∀ v, IsInner zq v → ¬ IsInner zr v)

lemma config_2_2_1 : ∀ l (A₀ : Finset V) (G₀ : SimpleGraph V) (A : Finset V) (G : SimpleGraph V)
    (K : List V) (p q r : V),
    Derives l A₀ G₀ [] A G K →
    Joined A G K ![p, q, r] ![2, 2, 1] →
    Nonempty (Config221Out A₀ G₀ p q r) := by
  intro l
  induction l with
  | zero =>
    intro A₀ G₀ A G K p q r hd hJ
    cases hd
    obtain ⟨D⟩ := hJ
    exact absurd (D.endpt_mem 0 ⟨0, by decide⟩) (by simp)
  | succ l ih =>
    intro A₀ G₀ A G K_out p q r hd hJ
    cases hd with
    | snoc hd₁ hs =>
      rename_i A₁ G₁ K
      have hcl₁ := hd₁.isOrderedClique
      cases hs with
      | del v₁ K' hpre =>
        exact ih A₀ G₀ _ _ _ p q r hd₁ (joined_of_del hcl₁ hJ)
      | add w hwA hwK hadj =>
        obtain ⟨D⟩ := hJ
        by_cases hle : (hitSet D).card ≤ 1
        · have hnomax : ∀ i : Fin 3, ∃ i', i' ≠ i ∧ (![2, 2, 1] : Fin 3 → ℕ) i ≤ ![2, 2, 1] i' := by
            intro i; fin_cases i
            · exact ⟨1, by decide, by decide⟩
            · exact ⟨0, by decide, by decide⟩
            · exact ⟨0, by decide, by decide⟩
          exact ih A₀ G₀ _ _ _ p q r hd₁ (joined_of_add_le_one hwK hadj hcl₁ D hnomax hle)
        · obtain ⟨sp⟩ := build_addSplit hd₁ hwK D
          have hpq : p ≠ q := fun h => absurd (D.inj_u (show (![p, q, r] : Fin 3 → V) 0 = ![p, q, r] 1 from h)) (by decide)
          have hpr : p ≠ r := fun h => absurd (D.inj_u (show (![p, q, r] : Fin 3 → V) 0 = ![p, q, r] 2 from h)) (by decide)
          have hqr : q ≠ r := fun h => absurd (D.inj_u (show (![p, q, r] : Fin 3 → V) 1 = ![p, q, r] 2 from h)) (by decide)
          have hwp : w ≠ p := fun h => D.u_notK 0 (h ▸ List.mem_cons_self)
          have hwq : w ≠ q := fun h => D.u_notK 1 (h ▸ List.mem_cons_self)
          have hwr : w ≠ r := fun h => D.u_notK 2 (h ▸ List.mem_cons_self)
          have hpI : p ∉ sp.I' := sp.I'_not_u 0
          have hqI : q ∉ sp.I' := sp.I'_not_u 1
          have hrI : r ∉ sp.I' := sp.I'_not_u 2
          -- Case split on which elements of Fin 3 are in hitSet D
          by_cases h0 : (0 : Fin 3) ∈ hitSet D <;>
          by_cases h1 : (1 : Fin 3) ∈ hitSet D <;>
          by_cases h2 : (2 : Fin 3) ∈ hitSet D
          · -- Case 1: {0, 1, 2} all hit w
            let S : Finset V := sp.I' ∪ {r, w}
            have hS_sub : S ⊆ A \ K.toFinset := by
              intro v hv
              simp only [S, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at hv
              rcases hv with hvI | rfl | rfl
              · exact sp.I'_sub hvI
              · exact Finset.mem_sdiff.mpr ⟨D.u_mem 2, by
                  rw [List.mem_toFinset]; exact fun hm => D.u_notK 2 (List.mem_cons_of_mem _ hm)⟩
              · exact Finset.mem_sdiff.mpr ⟨hwA, by rw [List.mem_toFinset]; exact hwK⟩
            have hJ11 : Joined (A \ S) G K ![p, q] ![1, 1] := by
              refine joined_from_split hwA hwK hadj hcl₁ D sp S hS_sub Finset.subset_union_left
                ![p, q] ![1, 1] ?_ ?_ ?_ ?_ ?_
              · intro a b hab; fin_cases a <;> fin_cases b
                · rfl
                · exact absurd hab hpq
                · exact absurd hab hpq.symm
                · rfl
              · intro a; fin_cases a
                · simp [S, hpI, hpr, hwp.symm]
                · simp [S, hqI, hqr, hwq.symm]
              · intro a; fin_cases a
                · exact Or.inr ⟨0, rfl, by simp [h0]⟩
                · exact Or.inr ⟨1, rfl, by simp [h1]⟩
              · intro a i ha k hk v hv hvs
                simp only [S, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at hvs
                rcases hvs with hvI | rfl | rfl
                · exact sp.rem_avoid_I' i k.1 hk v hv hvI
                · have h2i : (2 : Fin 3) = i := D.avoid_u i (sp.rem_idx i k.1 hk) 2 hv
                  subst h2i
                  fin_cases a
                  · exact hpr ha
                  · exact hqr ha
                · exact sp.rem_avoid_w i k.1 hk hv
              · intro a _ _ b hb _ _
                fin_cases b
                · exact absurd hb hwp.symm
                · exact absurd hb hwq.symm
            obtain ⟨ppq, hppq_p, hppq_in⟩ :=
              config_1_1 l (A₀ \ S) G₀ (A \ S) G K p q (hd₁.erase_set hS_sub) hJ11
            refine ⟨⟨w, hd₁.subset hwA, ⟨hwp, hwq, hwr⟩,
              ppq, (sp.wWalk 0 h0).reverse, (sp.wWalk 1 h1).reverse, (sp.wWalk 2 h2).reverse,
              ⟨hppq_p, (sp.wWalk_isPath 0 h0).reverse, (sp.wWalk_isPath 1 h1).reverse,
               (sp.wWalk_isPath 2 h2).reverse⟩,
              ⟨fun v hv => (Finset.mem_sdiff.mp (hppq_in v hv)).1,
               inSet_reverse.mpr (inSet_mono hd₁.subset (sp.wWalk_inSet 0 h0)),
               inSet_reverse.mpr (inSet_mono hd₁.subset (sp.wWalk_inSet 1 h1)),
               inSet_reverse.mpr (inSet_mono hd₁.subset (sp.wWalk_inSet 2 h2))⟩,
              ?_, ?_⟩⟩
            · refine ⟨⟨fun hm => (Finset.mem_sdiff.mp (hppq_in w hm)).2 (by simp [S]),
                        fun hm => (Finset.mem_sdiff.mp (hppq_in r hm)).2 (by simp [S])⟩,
                ⟨fun hm => absurd (sp.wWalk_avoid_u 0 h0 1 (mem_reverse_support.mp hm)) (by decide),
                 fun hm => absurd (sp.wWalk_avoid_u 0 h0 2 (mem_reverse_support.mp hm)) (by decide)⟩,
                ⟨fun hm => absurd (sp.wWalk_avoid_u 1 h1 0 (mem_reverse_support.mp hm)) (by decide),
                 fun hm => absurd (sp.wWalk_avoid_u 1 h1 2 (mem_reverse_support.mp hm)) (by decide)⟩,
                ⟨fun hm => absurd (sp.wWalk_avoid_u 2 h2 0 (mem_reverse_support.mp hm)) (by decide),
                 fun hm => absurd (sp.wWalk_avoid_u 2 h2 1 (mem_reverse_support.mp hm)) (by decide)⟩⟩
            · refine ⟨fun v hv => ⟨?_, ?_, ?_⟩, fun v hv => ⟨?_, ?_⟩, fun v hv => ?_⟩
              · intro hw; exact (Finset.mem_sdiff.mp (hppq_in v hv.1)).2
                  (Finset.mem_union_left _ (sp.wWalk_inner_sub 0 h0 v (isInner_reverse.mp hw)))
              · intro hw; exact (Finset.mem_sdiff.mp (hppq_in v hv.1)).2
                  (Finset.mem_union_left _ (sp.wWalk_inner_sub 1 h1 v (isInner_reverse.mp hw)))
              · intro hw; exact (Finset.mem_sdiff.mp (hppq_in v hv.1)).2
                  (Finset.mem_union_left _ (sp.wWalk_inner_sub 2 h2 v (isInner_reverse.mp hw)))
              · intro hw; exact sp.wWalk_inner_disj 0 h0 1 h1 (by decide) v
                  (isInner_reverse.mp hv) (isInner_reverse.mp hw)
              · intro hw; exact sp.wWalk_inner_disj 0 h0 2 h2 (by decide) v
                  (isInner_reverse.mp hv) (isInner_reverse.mp hw)
              · intro hw; exact sp.wWalk_inner_disj 1 h1 2 h2 (by decide) v
                  (isInner_reverse.mp hv) (isInner_reverse.mp hw)
          · -- Case 2: {0, 1} hit w, 2 does not
            let S : Finset V := insert w sp.I'
            have hS_sub : S ⊆ A \ K.toFinset := by
              intro v hv
              rcases Finset.mem_insert.mp hv with rfl | hvI
              · exact Finset.mem_sdiff.mpr ⟨hwA, by rw [List.mem_toFinset]; exact hwK⟩
              · exact sp.I'_sub hvI
            have hJ111 : Joined (A \ S) G K ![p, q, r] ![1, 1, 1] := by
              refine joined_from_split hwA hwK hadj hcl₁ D sp S hS_sub (Finset.subset_insert _ _)
                ![p, q, r] ![1, 1, 1] D.inj_u ?_ ?_ ?_ ?_
              · intro a; fin_cases a
                · simp [S, hpI, hwp.symm]
                · simp [S, hqI, hwq.symm]
                · simp [S, hrI, hwr.symm]
              · intro a; fin_cases a
                · exact Or.inr ⟨0, rfl, by simp [h0]⟩
                · exact Or.inr ⟨1, rfl, by simp [h1]⟩
                · exact Or.inr ⟨2, rfl, by simp [h2]⟩
              · intro a i _ k hk v hv hvs
                rcases Finset.mem_insert.mp hvs with rfl | hvI
                · exact sp.rem_avoid_w i k.1 hk hv
                · exact sp.rem_avoid_I' i k.1 hk v hv hvI
              · intro _ _ _ b hb _ _
                exact absurd hb.symm (fun hm => D.u_notK b (hm ▸ List.mem_cons_self))
            obtain ⟨z, P, hz_mem, hz_ne, hP_ok, hP_av, hP_disj⟩ :=
              config_1_1_1 l (A₀ \ S) G₀ (A \ S) G K ![p, q, r] (hd₁.erase_set hS_sub) hJ111
            have hdisj01 : ∀ v ∈ (sp.wWalk 0 h0).support,
                v ∈ (sp.wWalk 1 h1).reverse.support → v = w := by
              intro v hv0 hv1
              rw [Walk.support_reverse, List.mem_reverse] at hv1
              by_contra hvw
              have hvu0 : v ≠ p := by
                rintro rfl; exact absurd (sp.wWalk_avoid_u 1 h1 0 hv1) (by decide)
              have hvu1 : v ≠ q := by
                rintro rfl; exact absurd (sp.wWalk_avoid_u 0 h0 1 hv0) (by decide)
              exact sp.wWalk_inner_disj 0 h0 1 h1 (by decide) v ⟨hv0, hvu0, hvw⟩ ⟨hv1, hvu1, hvw⟩
            let ppq : G₀.Walk p q := (sp.wWalk 0 h0).append (sp.wWalk 1 h1).reverse
            have hppq_inner : ∀ v, IsInner ppq v → v ∈ S := by
              intro v hv
              rcases isInner_append hv with h1' | h2' | rfl
              · exact Finset.mem_insert_of_mem (sp.wWalk_inner_sub 0 h0 v h1')
              · exact Finset.mem_insert_of_mem (sp.wWalk_inner_sub 1 h1 v (isInner_reverse.mp h2'))
              · exact Finset.mem_insert_self _ _
            have hzS : z ∉ S := (Finset.mem_sdiff.mp hz_mem).2
            refine ⟨⟨z, (Finset.mem_sdiff.mp hz_mem).1, ⟨hz_ne 0, hz_ne 1, hz_ne 2⟩,
              ppq, P 0, P 1, P 2,
              ⟨append_isPath (sp.wWalk_isPath 0 h0) (sp.wWalk_isPath 1 h1).reverse hdisj01,
               (hP_ok 0).1, (hP_ok 1).1, (hP_ok 2).1⟩,
              ⟨fun v hv => by
                 rcases mem_append_support.mp hv with hv0 | hv1
                 · exact hd₁.subset (sp.wWalk_inSet 0 h0 v hv0)
                 · exact hd₁.subset (sp.wWalk_inSet 1 h1 v (mem_reverse_support.mp hv1)),
               fun v hv => (Finset.mem_sdiff.mp ((hP_ok 0).2 v hv)).1,
               fun v hv => (Finset.mem_sdiff.mp ((hP_ok 1).2 v hv)).1,
               fun v hv => (Finset.mem_sdiff.mp ((hP_ok 2).2 v hv)).1⟩,
              ?_, ?_⟩⟩
            · refine ⟨⟨fun hm => hzS (hppq_inner z ⟨hm, hz_ne 0, hz_ne 1⟩),
                        fun hm => by
                          rcases mem_append_support.mp hm with h' | h'
                          · exact absurd (sp.wWalk_avoid_u 0 h0 2 h') (by decide)
                          · exact absurd (sp.wWalk_avoid_u 1 h1 2 (mem_reverse_support.mp h')) (by decide)⟩,
                ⟨fun hm => absurd (hP_av 0 1 hm) (by decide),
                 fun hm => absurd (hP_av 0 2 hm) (by decide)⟩,
                ⟨fun hm => absurd (hP_av 1 0 hm) (by decide),
                 fun hm => absurd (hP_av 1 2 hm) (by decide)⟩,
                ⟨fun hm => absurd (hP_av 2 0 hm) (by decide),
                 fun hm => absurd (hP_av 2 1 hm) (by decide)⟩⟩
            · refine ⟨fun v hv => ⟨?_, ?_, ?_⟩,
                fun v hv => ⟨hP_disj 0 1 (by decide) v hv, hP_disj 0 2 (by decide) v hv⟩,
                fun v hv => hP_disj 1 2 (by decide) v hv⟩
              · intro h'; exact (Finset.mem_sdiff.mp ((hP_ok 0).2 v h'.1)).2 (hppq_inner v hv)
              · intro h'; exact (Finset.mem_sdiff.mp ((hP_ok 1).2 v h'.1)).2 (hppq_inner v hv)
              · intro h'; exact (Finset.mem_sdiff.mp ((hP_ok 2).2 v h'.1)).2 (hppq_inner v hv)
          · -- Case 3: {0, 2} hit w, 1 does not
            let S : Finset V := insert r sp.I'
            have hS_sub : S ⊆ A \ K.toFinset := by
              intro v hv
              rcases Finset.mem_insert.mp hv with rfl | hvI
              · exact Finset.mem_sdiff.mpr ⟨D.u_mem 2, by
                  rw [List.mem_toFinset]; exact fun hm => D.u_notK 2 (List.mem_cons_of_mem _ hm)⟩
              · exact sp.I'_sub hvI
            have hKlen : 2 ≤ K.length := K_length_ge_of_rem hcl₁ D h1
            have hJ221 : Joined (A \ S) G K ![q, w, p] ![2, 2, 1] := by
              refine joined_from_split hwA hwK hadj hcl₁ D sp S hS_sub (Finset.subset_insert _ _)
                ![q, w, p] ![2, 2, 1] ?_ ?_ ?_ ?_ ?_
              · intro a b hab; fin_cases a <;> fin_cases b
                · rfl
                · exact absurd hab hwq.symm
                · exact absurd hab hpq.symm
                · exact absurd hab hwq
                · rfl
                · exact absurd hab hwp
                · exact absurd hab hpq
                · exact absurd hab hwp.symm
                · rfl
              · intro a; fin_cases a
                · simp [S, hqI, hqr]
                · simp [S, sp.I'_not_w, hwr]
                · simp [S, hpI, hpr]
              · intro a; fin_cases a
                · exact Or.inr ⟨1, rfl, by simp [h1]⟩
                · exact Or.inl ⟨rfl, hKlen⟩
                · exact Or.inr ⟨0, rfl, by simp [h0]⟩
              · intro a i ha k hk v hv hvs
                rcases Finset.mem_insert.mp hvs with rfl | hvI
                · have h2i : (2 : Fin 3) = i := D.avoid_u i (sp.rem_idx i k.1 hk) 2 hv
                  subst h2i
                  fin_cases a
                  · exact hqr ha
                  · exact hwr ha
                  · exact hpr ha
                · exact sp.rem_avoid_I' i k.1 hk v hv hvI
              · intro _ i _ _ _ k hk
                exact sp.rem_avoid_w i k.1 hk
            obtain ⟨out⟩ := ih (A₀ \ S) G₀ (A \ S) G K q w p (hd₁.erase_set hS_sub) hJ221
            have hdisj_pzq : ∀ v ∈ out.zr.reverse.support, v ∈ out.zp.support → v = out.z := by
              intro v hv1 hv2
              rw [Walk.support_reverse, List.mem_reverse] at hv1
              by_contra hvz
              have hvp : v ≠ p := by rintro rfl; exact out.avoid_ok.2.1.2 hv2
              have hvq : v ≠ q := by rintro rfl; exact out.avoid_ok.2.2.2.1 hv1
              exact (out.disj_ok.2.1 v ⟨hv2, hvz, hvq⟩).2 ⟨hv1, hvz, hvp⟩
            let ppq : G₀.Walk p q := out.zr.reverse.append out.zp
            have hppq_inS : InSet (A₀ \ S) ppq := by
              intro v hv
              rcases mem_append_support.mp hv with hv1 | hv2
              · rw [Walk.support_reverse, List.mem_reverse] at hv1
                exact out.inSet_ok.2.2.2 v hv1
              · exact out.inSet_ok.2.1 v hv2
            refine ⟨⟨w, hd₁.subset hwA, ⟨hwp, hwq, hwr⟩,
              ppq, (sp.wWalk 0 h0).reverse, out.pq.reverse, (sp.wWalk 2 h2).reverse,
              ⟨append_isPath out.paths_ok.2.2.2.reverse out.paths_ok.2.1 hdisj_pzq,
               (sp.wWalk_isPath 0 h0).reverse, out.paths_ok.1.reverse,
               (sp.wWalk_isPath 2 h2).reverse⟩,
              ⟨fun v hv => (Finset.mem_sdiff.mp (hppq_inS v hv)).1,
               inSet_reverse.mpr (inSet_mono hd₁.subset (sp.wWalk_inSet 0 h0)),
               inSet_reverse.mpr (fun v hv => (Finset.mem_sdiff.mp (out.inSet_ok.1 v hv)).1),
               inSet_reverse.mpr (inSet_mono hd₁.subset (sp.wWalk_inSet 2 h2))⟩,
              ?_, ?_⟩⟩
            · refine ⟨⟨fun hm => ?_, fun hm => (Finset.mem_sdiff.mp (hppq_inS r hm)).2 (by simp [S])⟩,
                ⟨fun hm => absurd (sp.wWalk_avoid_u 0 h0 1 (mem_reverse_support.mp hm)) (by decide),
                 fun hm => absurd (sp.wWalk_avoid_u 0 h0 2 (mem_reverse_support.mp hm)) (by decide)⟩,
                ⟨fun hm => out.avoid_ok.1.2 (mem_reverse_support.mp hm),
                 fun hm => (Finset.mem_sdiff.mp (out.inSet_ok.1 r (mem_reverse_support.mp hm))).2 (by simp [S])⟩,
                ⟨fun hm => absurd (sp.wWalk_avoid_u 2 h2 0 (mem_reverse_support.mp hm)) (by decide),
                 fun hm => absurd (sp.wWalk_avoid_u 2 h2 1 (mem_reverse_support.mp hm)) (by decide)⟩⟩
              rcases mem_append_support.mp hm with h1' | h2'
              · exact out.avoid_ok.2.2.2.2 (mem_reverse_support.mp h1')
              · exact out.avoid_ok.2.1.1 h2'
            · refine ⟨fun v hv => ⟨?_, ?_, ?_⟩, fun v hv => ⟨?_, ?_⟩, fun v hv => ?_⟩
              · intro hw
                have hvI := sp.wWalk_inner_sub 0 h0 v (isInner_reverse.mp hw)
                exact (Finset.mem_sdiff.mp (hppq_inS v hv.1)).2 (Finset.mem_insert_of_mem hvI)
              · intro hw
                have hw' := isInner_reverse.mp hw
                rcases isInner_append hv with h1' | h2' | rfl
                · exact (out.disj_ok.1 v hw').2.2 (isInner_reverse.mp h1')
                · exact (out.disj_ok.1 v hw').1 h2'
                · exact out.avoid_ok.1.1 hw'.1
              · intro hw
                have hvI := sp.wWalk_inner_sub 2 h2 v (isInner_reverse.mp hw)
                exact (Finset.mem_sdiff.mp (hppq_inS v hv.1)).2 (Finset.mem_insert_of_mem hvI)
              · intro hw
                have hvI := sp.wWalk_inner_sub 0 h0 v (isInner_reverse.mp hv)
                exact (Finset.mem_sdiff.mp (out.inSet_ok.1 v (mem_reverse_support.mp hw.1))).2
                  (Finset.mem_insert_of_mem hvI)
              · intro hw
                exact sp.wWalk_inner_disj 0 h0 2 h2 (by decide) v
                  (isInner_reverse.mp hv) (isInner_reverse.mp hw)
              · intro hw
                have hvI := sp.wWalk_inner_sub 2 h2 v (isInner_reverse.mp hw)
                exact (Finset.mem_sdiff.mp (out.inSet_ok.1 v (mem_reverse_support.mp hv.1))).2
                  (Finset.mem_insert_of_mem hvI)
          · -- Impossible: only 0 in hitSet D
            exfalso
            have hsub : hitSet D ⊆ {0} := by
              intro i hi; fin_cases i
              · simp
              · exact absurd hi h1
              · exact absurd hi h2
            have := Finset.card_le_card hsub; simp at this; omega
          · -- Case 4: {1, 2} hit w, 0 does not -> swap p, q and reuse Case 3 logic!
            -- Simply apply the same argument symmetrically via joined_swap01_221?
            -- Wait: we have hd₁, not hd; let's do the direct symmetric Case 4!
            let S : Finset V := insert r sp.I'
            have hS_sub : S ⊆ A \ K.toFinset := by
              intro v hv
              rcases Finset.mem_insert.mp hv with rfl | hvI
              · exact Finset.mem_sdiff.mpr ⟨D.u_mem 2, by
                  rw [List.mem_toFinset]; exact fun hm => D.u_notK 2 (List.mem_cons_of_mem _ hm)⟩
              · exact sp.I'_sub hvI
            have hKlen : 2 ≤ K.length := K_length_ge_of_rem hcl₁ D h0
            have hJ221 : Joined (A \ S) G K ![p, w, q] ![2, 2, 1] := by
              refine joined_from_split hwA hwK hadj hcl₁ D sp S hS_sub (Finset.subset_insert _ _)
                ![p, w, q] ![2, 2, 1] ?_ ?_ ?_ ?_ ?_
              · intro a b hab; fin_cases a <;> fin_cases b
                · rfl
                · exact absurd hab hwp.symm
                · exact absurd hab hpq
                · exact absurd hab hwp
                · rfl
                · exact absurd hab hwq
                · exact absurd hab hpq.symm
                · exact absurd hab hwq.symm
                · rfl
              · intro a; fin_cases a
                · simp [S, hpI, hpr]
                · simp [S, sp.I'_not_w, hwr]
                · simp [S, hqI, hqr]
              · intro a; fin_cases a
                · exact Or.inr ⟨0, rfl, by simp [h0]⟩
                · exact Or.inl ⟨rfl, hKlen⟩
                · exact Or.inr ⟨1, rfl, by simp [h1]⟩
              · intro a i ha k hk v hv hvs
                rcases Finset.mem_insert.mp hvs with rfl | hvI
                · have h2i : (2 : Fin 3) = i := D.avoid_u i (sp.rem_idx i k.1 hk) 2 hv
                  subst h2i
                  fin_cases a
                  · exact hpr ha
                  · exact hwr ha
                  · exact hqr ha
                · exact sp.rem_avoid_I' i k.1 hk v hv hvI
              · intro _ i _ _ _ k hk
                exact sp.rem_avoid_w i k.1 hk
            obtain ⟨out⟩ := ih (A₀ \ S) G₀ (A \ S) G K p w q (hd₁.erase_set hS_sub) hJ221
            have hdisj_pzq : ∀ v ∈ out.zp.reverse.support, v ∈ out.zr.support → v = out.z := by
              intro v hv1 hv2
              rw [Walk.support_reverse, List.mem_reverse] at hv1
              by_contra hvz
              have hvp : v ≠ p := by rintro rfl; exact out.avoid_ok.2.2.2.1 hv2
              have hvq : v ≠ q := by rintro rfl; exact out.avoid_ok.2.1.2 hv1
              exact (out.disj_ok.2.1 v ⟨hv1, hvz, hvp⟩).2 ⟨hv2, hvz, hvq⟩
            let ppq : G₀.Walk p q := out.zp.reverse.append out.zr
            have hppq_inS : InSet (A₀ \ S) ppq := by
              intro v hv
              rcases mem_append_support.mp hv with hv1 | hv2
              · rw [Walk.support_reverse, List.mem_reverse] at hv1
                exact out.inSet_ok.2.1 v hv1
              · exact out.inSet_ok.2.2.2 v hv2
            refine ⟨⟨w, hd₁.subset hwA, ⟨hwp, hwq, hwr⟩,
              ppq, out.pq.reverse, (sp.wWalk 1 h1).reverse, (sp.wWalk 2 h2).reverse,
              ⟨append_isPath out.paths_ok.2.1.reverse out.paths_ok.2.2.2 hdisj_pzq,
               out.paths_ok.1.reverse, (sp.wWalk_isPath 1 h1).reverse,
               (sp.wWalk_isPath 2 h2).reverse⟩,
              ⟨fun v hv => (Finset.mem_sdiff.mp (hppq_inS v hv)).1,
               inSet_reverse.mpr (fun v hv => (Finset.mem_sdiff.mp (out.inSet_ok.1 v hv)).1),
               inSet_reverse.mpr (inSet_mono hd₁.subset (sp.wWalk_inSet 1 h1)),
               inSet_reverse.mpr (inSet_mono hd₁.subset (sp.wWalk_inSet 2 h2))⟩,
              ?_, ?_⟩⟩
            · refine ⟨⟨fun hm => ?_, fun hm => (Finset.mem_sdiff.mp (hppq_inS r hm)).2 (by simp [S])⟩,
                ⟨fun hm => out.avoid_ok.1.2 (mem_reverse_support.mp hm),
                 fun hm => (Finset.mem_sdiff.mp (out.inSet_ok.1 r (mem_reverse_support.mp hm))).2 (by simp [S])⟩,
                ⟨fun hm => absurd (sp.wWalk_avoid_u 1 h1 0 (mem_reverse_support.mp hm)) (by decide),
                 fun hm => absurd (sp.wWalk_avoid_u 1 h1 2 (mem_reverse_support.mp hm)) (by decide)⟩,
                ⟨fun hm => absurd (sp.wWalk_avoid_u 2 h2 0 (mem_reverse_support.mp hm)) (by decide),
                 fun hm => absurd (sp.wWalk_avoid_u 2 h2 1 (mem_reverse_support.mp hm)) (by decide)⟩⟩
              rcases mem_append_support.mp hm with h1' | h2'
              · exact out.avoid_ok.2.1.1 (mem_reverse_support.mp h1')
              · exact out.avoid_ok.2.2.2.2 h2'
            · refine ⟨fun v hv => ⟨?_, ?_, ?_⟩, fun v hv => ⟨?_, ?_⟩, fun v hv => ?_⟩
              · intro hw
                have hw' := isInner_reverse.mp hw
                rcases isInner_append hv with h1' | h2' | rfl
                · exact (out.disj_ok.1 v hw').1 (isInner_reverse.mp h1')
                · exact (out.disj_ok.1 v hw').2.2 h2'
                · exact out.avoid_ok.1.1 hw'.1
              · intro hw
                have hvI := sp.wWalk_inner_sub 1 h1 v (isInner_reverse.mp hw)
                exact (Finset.mem_sdiff.mp (hppq_inS v hv.1)).2 (Finset.mem_insert_of_mem hvI)
              · intro hw
                have hvI := sp.wWalk_inner_sub 2 h2 v (isInner_reverse.mp hw)
                exact (Finset.mem_sdiff.mp (hppq_inS v hv.1)).2 (Finset.mem_insert_of_mem hvI)
              · intro hw
                have hvI := sp.wWalk_inner_sub 1 h1 v (isInner_reverse.mp hw)
                exact (Finset.mem_sdiff.mp (out.inSet_ok.1 v (mem_reverse_support.mp hv.1))).2
                  (Finset.mem_insert_of_mem hvI)
              · intro hw
                have hvI := sp.wWalk_inner_sub 2 h2 v (isInner_reverse.mp hw)
                exact (Finset.mem_sdiff.mp (out.inSet_ok.1 v (mem_reverse_support.mp hv.1))).2
                  (Finset.mem_insert_of_mem hvI)
              · intro hw
                exact sp.wWalk_inner_disj 1 h1 2 h2 (by decide) v
                  (isInner_reverse.mp hv) (isInner_reverse.mp hw)
          · exfalso
            have hsub : hitSet D ⊆ {1} := by
              intro i hi; fin_cases i
              · exact absurd hi h0
              · simp
              · exact absurd hi h2
            have := Finset.card_le_card hsub; simp at this; omega
          · exfalso
            have hsub : hitSet D ⊆ {2} := by
              intro i hi; fin_cases i
              · exact absurd hi h0
              · exact absurd hi h1
              · simp
            have := Finset.card_le_card hsub; simp at this; omega
          · exfalso
            have hsub : hitSet D ⊆ ∅ := by
              intro i hi; fin_cases i
              · exact absurd hi h0
              · exact absurd hi h1
              · exact absurd hi h2
            have h0c := Finset.card_le_card hsub
            simp only [Finset.card_empty] at h0c
            omega

-- Config (2, 2, 2)
-- Given a : Fin 3 → V (injective), produces distinct x, y ∈ A₀ \ range a and 6 internally disjoint
-- paths forming either K_{2,3} between {x, y} and range a, OR {x-a₀, x-a₁, x-a₂, y-x, y-a(σ 0), y-a(σ 1)}.
-- Even cleaner: formulate as a Fin 5 branch embedding `b` with `b 2, b 3, b 4` being a permutation of `a`,
-- missing edge {0, 1}, and providing the 6 paths NOT inside {2, 3, 4} (namely 0-2, 0-3, 0-4, 1-2, 1-3, 1-4)!
-- WAIT: Check Case 2!
-- In Case 1: b = ![x, y, a 0, a 1, a 2], missing {0, 1}. The 6 paths are ALL 6 edges touching {0, 1}:
--   (0,2), (0,3), (0,4), (1,2), (1,3), (1,4).
--   The 3 missing triangle edges are (2,3), (2,4), (3,4) = the triangle on {a 0, a 1, a 2}!
-- In Case 2: b = ![a_k, y, x, a_i, a_j], missing {0, 1} = {a_k, y}.
--   The 6 paths from Config (2, 2, 2) are:
--   (0,2) = a_k - x, (1,2) = y - x, (1,3) = y - a_i, (1,4) = y - a_j, (2,3) = x - a_i, (2,4) = x - a_j!
--   And the 3 triangle edges on {a_k, a_i, a_j} are (0,3) = a_k - a_i, (0,4) = a_k - a_j, (3,4) = a_i - a_j!
-- BOTH CASES give: a `b : Fin 5 ↪ V` whose range contains `range a`, where the 2 non-`a` vertices are in `A₀`,
-- AND for EVERY pair `p < q` with `¬(p = 0 ∧ q = 1)` that is NOT a pair of two `a`-vertices,
-- there is a path in `A₀`!

def K5m : SimpleGraph (Fin 5) :=
  (⊤ : SimpleGraph (Fin 5)).deleteEdges {s(0, 1)}

structure Config222Out (A₀ : Finset V) (G₀ : SimpleGraph V) (a : Fin 3 → V) where
  b : Fin 5 ↪ V
  tri : Fin 3 ↪ Fin 5
  b_tri : ∀ k : Fin 3, b (tri k) = a k
  not_both_01 : ¬ (∃ k₁ k₂, tri k₁ = 0 ∧ tri k₂ = 1)
  non_tri_mem : ∀ i : Fin 5, (∀ k : Fin 3, tri k ≠ i) → b i ∈ A₀
  -- For every edge (i, j) of K5m with i < j that is NOT between two tri-vertices:
  path : ∀ i j : Fin 5, i < j → K5m.Adj i j →
    (¬ ((∃ k₁, tri k₁ = i) ∧ (∃ k₂, tri k₂ = j))) → G₀.Walk (b i) (b j)
  isPath : ∀ i j hlt hadj hnt, (path i j hlt hadj hnt).IsPath
  inSet : ∀ i j hlt hadj hnt, InSet A₀ (path i j hlt hadj hnt)
  avoid_b : ∀ i j hlt hadj hnt m, b m ∈ (path i j hlt hadj hnt).support → m = i ∨ m = j
  inner_disj : ∀ i₁ j₁ i₂ j₂ h1 h2 ha1 ha2 hn1 hn2, (i₁ ≠ i₂ ∨ j₁ ≠ j₂) →
    ∀ v, IsInner (path i₁ j₁ h1 ha1 hn1) v → ¬ IsInner (path i₂ j₂ h2 ha2 hn2) v

lemma config_2_2_2 : ∀ l (A₀ : Finset V) (G₀ : SimpleGraph V) (A : Finset V) (G : SimpleGraph V)
    (K : List V) (a : Fin 3 → V),
    Derives l A₀ G₀ [] A G K →
    Joined A G K a ![2, 2, 2] →
    Nonempty (Config222Out A₀ G₀ a) := by
  intro l
  induction l with
  | zero =>
    intro A₀ G₀ A G K a hd hJ
    cases hd
    obtain ⟨D⟩ := hJ
    exact absurd (D.endpt_mem 0 ⟨0, by decide⟩) (by simp)
  | succ l ih =>
    intro A₀ G₀ A G K_out a hd hJ
    cases hd with
    | snoc hd₁ hs =>
      rename_i A₁ G₁ K
      have hcl₁ := hd₁.isOrderedClique
      cases hs with
      | del v₁ K' hpre =>
        exact ih A₀ G₀ _ _ _ a hd₁ (joined_of_del hcl₁ hJ)
      | add w hwA hwK hadj =>
        obtain ⟨D⟩ := hJ
        by_cases hle : (hitSet D).card ≤ 1
        · have hnomax : ∀ i : Fin 3, ∃ i', i' ≠ i ∧ (![2, 2, 2] : Fin 3 → ℕ) i ≤ ![2, 2, 2] i' := by
            intro i; fin_cases i
            · exact ⟨1, by decide, by decide⟩
            · exact ⟨0, by decide, by decide⟩
            · exact ⟨0, by decide, by decide⟩
          exact ih A₀ G₀ _ _ _ a hd₁ (joined_of_add_le_one hwK hadj hcl₁ D hnomax hle)
        · obtain ⟨sp⟩ := build_addSplit hd₁ hwK D
          have hw_not_a : ∀ i, w ≠ a i := fun i h => D.u_notK i (h ▸ List.mem_cons_self)
          by_cases h3 : (hitSet D).card = 3
          · -- Case 1: all 3 hit w -> K_{2,3} between {w, y} and {a 0, a 1, a 2}
            have hall : ∀ i : Fin 3, i ∈ hitSet D := by
              have hu : hitSet D = Finset.univ := Finset.eq_univ_of_card _ (by simp [h3])
              intro i; rw [hu]; exact Finset.mem_univ _
            let S : Finset V := insert w sp.I'
            have hS_sub : S ⊆ A \ K.toFinset := by
              intro v hv
              rcases Finset.mem_insert.mp hv with rfl | hvI
              · exact Finset.mem_sdiff.mpr ⟨hwA, by rw [List.mem_toFinset]; exact hwK⟩
              · exact sp.I'_sub hvI
            have hJ111 : Joined (A \ S) G K a ![1, 1, 1] := by
              refine joined_from_split hwA hwK hadj hcl₁ D sp S hS_sub (Finset.subset_insert _ _)
                a ![1, 1, 1] D.inj_u ?_ ?_ ?_ ?_
              · intro i; simp [S, sp.I'_not_u i, (hw_not_a i).symm]
              · intro i; refine Or.inr ⟨i, rfl, ?_⟩
                simp only [hall i, ↓reduceIte]
                fin_cases i <;> decide
              · intro _ i _ k hk v hv hvs
                rcases Finset.mem_insert.mp hvs with rfl | hvI
                · exact sp.rem_avoid_w i k.1 hk hv
                · exact sp.rem_avoid_I' i k.1 hk v hv hvI
              · intro _ _ _ i hi _ _
                exact absurd hi.symm (hw_not_a i)
            obtain ⟨y, Py, hy_mem, hy_ne, hPy_ok, hPy_av, hPy_disj⟩ :=
              config_1_1_1 l (A₀ \ S) G₀ (A \ S) G K a (hd₁.erase_set hS_sub) hJ111
            have hyS : y ∉ S := (Finset.mem_sdiff.mp hy_mem).2
            have hyw : y ≠ w := fun h => hyS (h ▸ Finset.mem_insert_self _ _)
            have hyI : y ∉ sp.I' := fun h => hyS (Finset.mem_insert_of_mem h)
            let bfun : Fin 5 → V := ![w, y, a 0, a 1, a 2]
            have hbinj : Function.Injective bfun := by
              intro i j hij
              fin_cases i <;> fin_cases j <;> simp [bfun] at hij ⊢
              · exact absurd hij hyw.symm
              · exact absurd hij (hw_not_a 0)
              · exact absurd hij (hw_not_a 1)
              · exact absurd hij (hw_not_a 2)
              · exact absurd hij hyw
              · exact absurd hij (hy_ne 0)
              · exact absurd hij (hy_ne 1)
              · exact absurd hij (hy_ne 2)
              · exact absurd hij (hw_not_a 0).symm
              · exact absurd hij (hy_ne 0).symm
              · exact absurd (D.inj_u (show a 0 = a 1 from hij)) (by decide)
              · exact absurd (D.inj_u (show a 0 = a 2 from hij)) (by decide)
              · exact absurd hij (hw_not_a 1).symm
              · exact absurd hij (hy_ne 1).symm
              · exact absurd (D.inj_u (show a 1 = a 0 from hij)) (by decide)
              · exact absurd (D.inj_u (show a 1 = a 2 from hij)) (by decide)
              · exact absurd hij (hw_not_a 2).symm
              · exact absurd hij (hy_ne 2).symm
              · exact absurd (D.inj_u (show a 2 = a 0 from hij)) (by decide)
              · exact absurd (D.inj_u (show a 2 = a 1 from hij)) (by decide)
            let b : Fin 5 ↪ V := ⟨bfun, hbinj⟩
            let tri : Fin 3 ↪ Fin 5 :=
              ⟨![2, 3, 4], by intro i j h; fin_cases i <;> fin_cases j <;> simp at h ⊢⟩
            have hpath : ∀ i j : Fin 5, i < j → K5m.Adj i j →
                (¬ ((∃ k₁, tri k₁ = i) ∧ (∃ k₂, tri k₂ = j))) →
                ∃ p : G₀.Walk (b i) (b j),
                  p.IsPath ∧ InSet A₀ p ∧
                  (∀ m, b m ∈ p.support → m = i ∨ m = j) ∧
                  ((i = 0 ∧ ∃ k : Fin 3, tri k = j ∧
                    ∀ v, IsInner p v → IsInner (sp.wWalk k (hall k)) v) ∨
                   (i = 1 ∧ ∃ k : Fin 3, tri k = j ∧
                    ∀ v, IsInner p v → IsInner (Py k) v)) := by
              intro i j hlt hadj hnt
              have hi01 : i = 0 ∨ i = 1 := by
                by_contra h
                have hi234 : i = 2 ∨ i = 3 ∨ i = 4 := by omega
                have hj234 : j = 2 ∨ j = 3 ∨ j = 4 := by omega
                have hex : ∀ x : Fin 5, (x = 2 ∨ x = 3 ∨ x = 4) → ∃ k : Fin 3, tri k = x := by
                  rintro x (rfl | rfl | rfl)
                  · exact ⟨0, rfl⟩
                  · exact ⟨1, rfl⟩
                  · exact ⟨2, rfl⟩
                exact hnt ⟨hex i hi234, hex j hj234⟩
              have hjtri : ∃ k : Fin 3, tri k = j := by
                have hj234 : j = 2 ∨ j = 3 ∨ j = 4 := by
                  rcases hi01 with rfl | rfl
                  · have hj1 : j ≠ 1 := fun h => by
                      subst h; exact (deleteEdges_adj.mp hadj).2 (by simp)
                    omega
                  · omega
                rcases hj234 with rfl | rfl | rfl
                · exact ⟨0, rfl⟩
                · exact ⟨1, rfl⟩
                · exact ⟨2, rfl⟩
              obtain ⟨k, hk⟩ := hjtri
              have hbj : b j = a k := by rw [← hk]; fin_cases k <;> rfl
              rcases hi01 with rfl | rfl
              · refine ⟨(sp.wWalk k (hall k)).reverse.copy rfl hbj.symm,
                  isPath_copy (sp.wWalk_isPath k (hall k)).reverse _ _,
                  fun v hv => hd₁.subset (sp.wWalk_inSet k (hall k) v
                    (mem_reverse_support.mp (mem_copy_support.mp hv))),
                  ?_, Or.inl ⟨rfl, k, hk, ?_⟩⟩
                · intro m hm
                  replace hm := mem_reverse_support.mp (mem_copy_support.mp hm)
                  fin_cases m
                  · exact Or.inl rfl
                  · exfalso
                    have hinner : IsInner (sp.wWalk k (hall k)) y :=
                      ⟨hm, hy_ne k, hyw⟩
                    exact hyI (sp.wWalk_inner_sub k (hall k) y hinner)
                  · have h0 := sp.wWalk_avoid_u k (hall k) 0 hm
                    exact Or.inr (by rw [← hk, ← h0]; rfl)
                  · have h1 := sp.wWalk_avoid_u k (hall k) 1 hm
                    exact Or.inr (by rw [← hk, ← h1]; rfl)
                  · have h2 := sp.wWalk_avoid_u k (hall k) 2 hm
                    exact Or.inr (by rw [← hk, ← h2]; rfl)
                · intro v hv
                  exact ⟨mem_reverse_support.mp (mem_copy_support.mp hv.1), hbj ▸ hv.2.2, hv.2.1⟩
              · refine ⟨(Py k).copy rfl hbj.symm,
                  isPath_copy (hPy_ok k).1 _ _,
                  fun v hv => (Finset.mem_sdiff.mp ((hPy_ok k).2 v (mem_copy_support.mp hv))).1,
                  ?_, Or.inr ⟨rfl, k, hk, ?_⟩⟩
                · intro m hm
                  replace hm := mem_copy_support.mp hm
                  fin_cases m
                  · exact absurd (Finset.mem_sdiff.mp ((hPy_ok k).2 w hm)).2
                      (by simp [S])
                  · exact Or.inl rfl
                  · have h0 := hPy_av k 0 hm
                    exact Or.inr (by rw [← hk, ← h0]; rfl)
                  · have h1 := hPy_av k 1 hm
                    exact Or.inr (by rw [← hk, ← h1]; rfl)
                  · have h2 := hPy_av k 2 hm
                    exact Or.inr (by rw [← hk, ← h2]; rfl)
                · intro v hv
                  exact ⟨mem_copy_support.mp hv.1, hv.2.1, hbj ▸ hv.2.2⟩
            choose P hPp hPin hPav hPcls using hpath
            refine ⟨⟨b, tri, fun k => by fin_cases k <;> rfl, ?_, ?_, P, hPp, hPin, hPav, ?_⟩⟩
            · rintro ⟨k₁, k₂, h1, _⟩; fin_cases k₁ <;> exact absurd h1 (by decide)
            · intro i hi
              fin_cases i
              · exact hd₁.subset hwA
              · exact (Finset.mem_sdiff.mp hy_mem).1
              · exact absurd rfl (hi 0)
              · exact absurd rfl (hi 1)
              · exact absurd rfl (hi 2)
            · intro i₁ j₁ i₂ j₂ h1 h2 ha1 ha2 hn1 hn2 hne v hv1 hv2
              rcases hPcls i₁ j₁ h1 ha1 hn1 with ⟨rfl, k₁, hk₁, hin1⟩ | ⟨rfl, k₁, hk₁, hin1⟩ <;>
              rcases hPcls i₂ j₂ h2 ha2 hn2 with ⟨rfl, k₂, hk₂, hin2⟩ | ⟨rfl, k₂, hk₂, hin2⟩
              · have hkne : k₁ ≠ k₂ := by
                  rintro rfl
                  exact hne.elim (fun h => h rfl) (fun h => h (hk₁.symm.trans hk₂))
                exact sp.wWalk_inner_disj k₁ (hall k₁) k₂ (hall k₂) hkne v (hin1 v hv1) (hin2 v hv2)
              · have hvI := sp.wWalk_inner_sub k₁ (hall k₁) v (hin1 v hv1)
                exact (Finset.mem_sdiff.mp ((hPy_ok k₂).2 v (hin2 v hv2).1)).2
                  (Finset.mem_insert_of_mem hvI)
              · have hvI := sp.wWalk_inner_sub k₂ (hall k₂) v (hin2 v hv2)
                exact (Finset.mem_sdiff.mp ((hPy_ok k₁).2 v (hin1 v hv1).1)).2
                  (Finset.mem_insert_of_mem hvI)
              · have hkne : k₁ ≠ k₂ := by
                  rintro rfl
                  exact hne.elim (fun h => h rfl) (fun h => h (hk₁.symm.trans hk₂))
                exact hPy_disj k₁ k₂ hkne v (hin1 v hv1) (hin2 v hv2)
          · -- Case 2: card = 2. Pick the unique k₀ ∉ hitSet D, and the other two k₁, k₂ ∈ hitSet D.
            have h2 : (hitSet D).card = 2 := by
              have hle3 : (hitSet D).card ≤ 3 := by
                have := Finset.card_le_univ (hitSet D); simpa using this
              omega
            have hperm : ∃ σ : Fin 3 ≃ Fin 3,
                σ 0 ∉ hitSet D ∧ σ 1 ∈ hitSet D ∧ σ 2 ∈ hitSet D := by
              have hex0 : ∃ k₀ : Fin 3, k₀ ∉ hitSet D := by
                by_contra h; push Not at h
                have hu : hitSet D = Finset.univ := Finset.eq_univ_iff_forall.mpr h
                rw [hu, Finset.card_univ, Fintype.card_fin] at h2; omega
              obtain ⟨k₀, hk₀⟩ := hex0
              have hoth : ∀ k : Fin 3, k ≠ k₀ → k ∈ hitSet D := by
                intro k hne; by_contra hk
                have hsub : hitSet D ⊆ (Finset.univ.erase k₀).erase k := by
                  intro x hx
                  exact Finset.mem_erase.mpr ⟨fun h => hk (h ▸ hx),
                    Finset.mem_erase.mpr ⟨fun h => hk₀ (h ▸ hx), Finset.mem_univ _⟩⟩
                have hc := Finset.card_le_card hsub
                rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hne, Finset.mem_univ _⟩),
                  Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ,
                  Fintype.card_fin] at hc
                omega
              fin_cases k₀
              · exact ⟨Equiv.refl _, hk₀, hoth 1 (by decide), hoth 2 (by decide)⟩
              · exact ⟨Equiv.swap 0 1, hk₀, hoth 0 (by decide), hoth 2 (by decide)⟩
              · exact ⟨Equiv.swap 0 2, hk₀, hoth 1 (by decide), hoth 0 (by decide)⟩
            obtain ⟨σ, hσ0, hσ1, hσ2⟩ := hperm
            let k₀ := σ 0; let k₁ := σ 1; let k₂ := σ 2
            have hk01 : k₀ ≠ k₁ := σ.injective.ne (by decide)
            have hk02 : k₀ ≠ k₂ := σ.injective.ne (by decide)
            have hk12 : k₁ ≠ k₂ := σ.injective.ne (by decide)
            have ha01 : a k₀ ≠ a k₁ := D.inj_u.ne hk01
            have ha02 : a k₀ ≠ a k₂ := D.inj_u.ne hk02
            have ha12 : a k₁ ≠ a k₂ := D.inj_u.ne hk12
            let S : Finset V := insert (a k₂) sp.I'
            have hS_sub : S ⊆ A \ K.toFinset := by
              intro v hv
              rcases Finset.mem_insert.mp hv with rfl | hvI
              · exact Finset.mem_sdiff.mpr ⟨D.u_mem k₂, by
                  rw [List.mem_toFinset]; exact fun hm => D.u_notK k₂ (List.mem_cons_of_mem _ hm)⟩
              · exact sp.I'_sub hvI
            have h2all : ∀ x : Fin 3, (![2, 2, 2] : Fin 3 → ℕ) x = 2 := fun x => by
              fin_cases x <;> rfl
            have hKlen : 2 ≤ K.length := by
              have h := K_length_ge_of_rem hcl₁ D hσ0
              change (![2, 2, 2] : Fin 3 → ℕ) k₀ ≤ K.length at h
              rw [h2all k₀] at h
              exact h
            have hJ221 : Joined (A \ S) G K ![a k₀, w, a k₁] ![2, 2, 1] := by
              refine joined_from_split hwA hwK hadj hcl₁ D sp S hS_sub (Finset.subset_insert _ _)
                ![a k₀, w, a k₁] ![2, 2, 1] ?_ ?_ ?_ ?_ ?_
              · intro i j hij; fin_cases i <;> fin_cases j <;> simp at hij ⊢
                · exact absurd hij (hw_not_a k₀).symm
                · exact absurd hij ha01
                · exact absurd hij (hw_not_a k₀)
                · exact absurd hij (hw_not_a k₁)
                · exact absurd hij ha01.symm
                · exact absurd hij (hw_not_a k₁).symm
              · intro i; fin_cases i
                · simp [S, sp.I'_not_u k₀, ha02]
                · simp [S, sp.I'_not_w, hw_not_a k₂]
                · simp [S, sp.I'_not_u k₁, ha12]
              · intro i; fin_cases i
                · refine Or.inr ⟨k₀, rfl, ?_⟩
                  change 2 ≤ if k₀ ∈ hitSet D then (![2, 2, 2] : Fin 3 → ℕ) k₀ - 1 else ![2, 2, 2] k₀
                  rw [if_neg hσ0, h2all k₀]
                · exact Or.inl ⟨rfl, hKlen⟩
                · refine Or.inr ⟨k₁, rfl, ?_⟩
                  change 1 ≤ if k₁ ∈ hitSet D then (![2, 2, 2] : Fin 3 → ℕ) k₁ - 1 else ![2, 2, 2] k₁
                  rw [if_pos hσ1, h2all k₁]
              · intro i₀ i hi k hk v hv hvs
                rcases Finset.mem_insert.mp hvs with rfl | hvI
                · have hk2i : k₂ = i := D.avoid_u i (sp.rem_idx i k.1 hk) k₂ hv
                  subst hk2i
                  fin_cases i₀
                  · exact ha02 hi
                  · exact hw_not_a k₂ hi
                  · exact ha12 hi
                · exact sp.rem_avoid_I' i k.1 hk v hv hvI
              · intro _ i _ _ _ k hk
                exact sp.rem_avoid_w i k.1 hk
            obtain ⟨out⟩ :=
              config_2_2_1 l (A₀ \ S) G₀ (A \ S) G K (a k₀) w (a k₁) (hd₁.erase_set hS_sub) hJ221
            have hyS : out.z ∉ S := (Finset.mem_sdiff.mp out.z_mem).2
            have hy_ne_a2 : out.z ≠ a k₂ := fun h => hyS (h ▸ Finset.mem_insert_self _ _)
            have hy_not_I' : out.z ∉ sp.I' := fun h => hyS (Finset.mem_insert_of_mem h)
            -- Branch embedding: b = ![a k₂, out.z, w, a k₀, a k₁]
            -- Missing edge {0, 1} = {a k₂, out.z}!
            -- Triangle vertices: tri (σ 0) = 3, tri (σ 1) = 4, tri (σ 2) = 0!
            let bfun : Fin 5 → V := ![a k₂, out.z, w, a k₀, a k₁]
            have hbinj : Function.Injective bfun := by
              intro i j hij
              fin_cases i <;> fin_cases j <;> simp [bfun] at hij ⊢
              · exact absurd hij hy_ne_a2.symm
              · exact absurd hij (hw_not_a k₂).symm
              · exact absurd hij ha02.symm
              · exact absurd hij ha12.symm
              · exact absurd hij hy_ne_a2
              · exact absurd hij out.z_ne.2.1
              · exact absurd hij out.z_ne.1
              · exact absurd hij out.z_ne.2.2
              · exact absurd hij (hw_not_a k₂)
              · exact absurd hij out.z_ne.2.1.symm
              · exact absurd hij (hw_not_a k₀)
              · exact absurd hij (hw_not_a k₁)
              · exact absurd hij ha02
              · exact absurd hij out.z_ne.1.symm
              · exact absurd hij (hw_not_a k₀).symm
              · exact absurd hij ha01
              · exact absurd hij ha12
              · exact absurd hij out.z_ne.2.2.symm
              · exact absurd hij (hw_not_a k₁).symm
              · exact absurd hij ha01.symm
            let b : Fin 5 ↪ V := ⟨bfun, hbinj⟩
            let tri_raw : Fin 3 → Fin 5 := ![3, 4, 0]
            have htri_inj : Function.Injective (fun k => tri_raw (σ.symm k)) := by
              have htr_inj : Function.Injective tri_raw := by
                intro x y hxy
                fin_cases x <;> fin_cases y <;> first | rfl | exact absurd hxy (by decide)
              intro i j hij
              exact σ.symm.injective (htr_inj hij)
            let tri : Fin 3 ↪ Fin 5 := ⟨fun k => tri_raw (σ.symm k), htri_inj⟩
            have htri0 : tri k₀ = 3 := by simp [tri, k₀, tri_raw]
            have htri1 : tri k₁ = 4 := by simp [tri, k₁, tri_raw]
            have htri2 : tri k₂ = 0 := by simp [tri, k₂, tri_raw]
            have htri_img : ∀ i : Fin 5, (∃ k, tri k = i) ↔ i = 0 ∨ i = 3 ∨ i = 4 := by
              intro i
              constructor
              · rintro ⟨k, rfl⟩
                change tri_raw (σ.symm k) = 0 ∨ tri_raw (σ.symm k) = 3 ∨ tri_raw (σ.symm k) = 4
                generalize σ.symm k = x; fin_cases x <;> simp [tri_raw]
              · rintro (rfl | rfl | rfl)
                · exact ⟨k₂, htri2⟩
                · exact ⟨k₀, htri0⟩
                · exact ⟨k₁, htri1⟩
            -- The 6 non-triangle edges of K5m are:
            -- (0, 2): a k₂ → w        [sp.wWalk k₂ hσ2]
            -- (1, 2): out.z → w       [out.zq]
            -- (1, 3): out.z → a k₀    [out.zp]
            -- (1, 4): out.z → a k₁    [out.zr]
            -- (2, 3): w → a k₀        [out.pq.reverse]
            -- (2, 4): w → a k₁        [(sp.wWalk k₁ hσ1).reverse]
            -- Notice the first 2 wWalks have inner in sp.I', the 4 out-walks lie in A₀ \ S!
            have hpath : ∀ i j : Fin 5, i < j → K5m.Adj i j →
                (¬ ((∃ k₁, tri k₁ = i) ∧ (∃ k₂, tri k₂ = j))) →
                ∃ p : G₀.Walk (b i) (b j),
                  p.IsPath ∧ InSet A₀ p ∧
                  (∀ m, b m ∈ p.support → m = i ∨ m = j) ∧
                  ((i = 0 ∧ j = 2 ∧ ∀ v, IsInner p v → IsInner (sp.wWalk k₂ hσ2) v) ∨
                   (i = 1 ∧ j = 2 ∧ ∀ v, IsInner p v → IsInner out.zq v) ∨
                   (i = 1 ∧ j = 3 ∧ ∀ v, IsInner p v → IsInner out.zp v) ∨
                   (i = 1 ∧ j = 4 ∧ ∀ v, IsInner p v → IsInner out.zr v) ∨
                   (i = 2 ∧ j = 3 ∧ ∀ v, IsInner p v → IsInner out.pq v) ∨
                   (i = 2 ∧ j = 4 ∧ ∀ v, IsInner p v → IsInner (sp.wWalk k₁ hσ1) v)) := by
              intro i j hlt hadj hnt
              have hcase : (i = 0 ∧ j = 2) ∨ (i = 1 ∧ j = 2) ∨ (i = 1 ∧ j = 3) ∨
                  (i = 1 ∧ j = 4) ∨ (i = 2 ∧ j = 3) ∨ (i = 2 ∧ j = 4) := by
                rw [htri_img i, htri_img j] at hnt
                fin_cases i <;> fin_cases j <;> simp_all [K5m]
              rcases hcase with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
                  ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
              · refine ⟨sp.wWalk k₂ hσ2, sp.wWalk_isPath k₂ hσ2,
                  inSet_mono hd₁.subset (sp.wWalk_inSet k₂ hσ2), ?_,
                  Or.inl ⟨rfl, rfl, fun _ h => h⟩⟩
                intro m hm
                fin_cases m
                · exact Or.inl rfl
                · exact absurd (sp.wWalk_inner_sub k₂ hσ2 out.z ⟨hm, hy_ne_a2, out.z_ne.2.1⟩) hy_not_I'
                · exact Or.inr rfl
                · exact absurd (sp.wWalk_avoid_u k₂ hσ2 k₀ hm) hk02
                · exact absurd (sp.wWalk_avoid_u k₂ hσ2 k₁ hm) hk12
              · refine ⟨out.zq, out.paths_ok.2.2.1,
                  fun v hv => (Finset.mem_sdiff.mp (out.inSet_ok.2.2.1 v hv)).1, ?_,
                  Or.inr (Or.inl ⟨rfl, rfl, fun _ h => h⟩)⟩
                intro m hm
                fin_cases m
                · exact absurd (Finset.mem_sdiff.mp (out.inSet_ok.2.2.1 (a k₂) hm)).2 (by simp [S])
                · exact Or.inl rfl
                · exact Or.inr rfl
                · exact absurd hm out.avoid_ok.2.2.1.1
                · exact absurd hm out.avoid_ok.2.2.1.2
              · refine ⟨out.zp, out.paths_ok.2.1,
                  fun v hv => (Finset.mem_sdiff.mp (out.inSet_ok.2.1 v hv)).1, ?_,
                  Or.inr (Or.inr (Or.inl ⟨rfl, rfl, fun _ h => h⟩))⟩
                intro m hm
                fin_cases m
                · exact absurd (Finset.mem_sdiff.mp (out.inSet_ok.2.1 (a k₂) hm)).2 (by simp [S])
                · exact Or.inl rfl
                · exact absurd hm out.avoid_ok.2.1.1
                · exact Or.inr rfl
                · exact absurd hm out.avoid_ok.2.1.2
              · refine ⟨out.zr, out.paths_ok.2.2.2,
                  fun v hv => (Finset.mem_sdiff.mp (out.inSet_ok.2.2.2 v hv)).1, ?_,
                  Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, fun _ h => h⟩)))⟩
                intro m hm
                fin_cases m
                · exact absurd (Finset.mem_sdiff.mp (out.inSet_ok.2.2.2 (a k₂) hm)).2 (by simp [S])
                · exact Or.inl rfl
                · exact absurd hm out.avoid_ok.2.2.2.2
                · exact absurd hm out.avoid_ok.2.2.2.1
                · exact Or.inr rfl
              · refine ⟨out.pq.reverse, out.paths_ok.1.reverse,
                  inSet_reverse.mpr (fun v hv => (Finset.mem_sdiff.mp (out.inSet_ok.1 v hv)).1), ?_,
                  Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, fun _ h => isInner_reverse.mp h⟩))))⟩
                intro m hm
                replace hm := mem_reverse_support.mp hm
                fin_cases m
                · exact absurd (Finset.mem_sdiff.mp (out.inSet_ok.1 (a k₂) hm)).2 (by simp [S])
                · exact absurd hm out.avoid_ok.1.1
                · exact Or.inl rfl
                · exact Or.inr rfl
                · exact absurd hm out.avoid_ok.1.2
              · refine ⟨(sp.wWalk k₁ hσ1).reverse, (sp.wWalk_isPath k₁ hσ1).reverse,
                  inSet_reverse.mpr (inSet_mono hd₁.subset (sp.wWalk_inSet k₁ hσ1)), ?_,
                  Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, rfl, fun _ h => isInner_reverse.mp h⟩))))⟩
                intro m hm
                replace hm := mem_reverse_support.mp hm
                fin_cases m
                · exact absurd (sp.wWalk_avoid_u k₁ hσ1 k₂ hm) hk12.symm
                · exact absurd (sp.wWalk_inner_sub k₁ hσ1 out.z ⟨hm, out.z_ne.2.2, out.z_ne.2.1⟩) hy_not_I'
                · exact Or.inl rfl
                · exact absurd (sp.wWalk_avoid_u k₁ hσ1 k₀ hm) hk01
                · exact Or.inr rfl
            choose P hPp hPin hPav hPcls using hpath
            refine ⟨⟨b, tri, ?_, ?_, ?_, P, hPp, hPin, hPav, ?_⟩⟩
            · intro k
              have hk := σ.apply_symm_apply k
              generalize hx : σ.symm k = x at hk ⊢
              fin_cases x <;> simp [b, bfun, tri, tri_raw, k₀, k₁, k₂, ← hk]
            · rintro ⟨m₁, m₂, _, h2'⟩
              have := (htri_img 1).mp ⟨m₂, h2'⟩
              omega
            · intro i hi
              fin_cases i
              · exact absurd htri2 (hi k₂)
              · exact (Finset.mem_sdiff.mp out.z_mem).1
              · exact hd₁.subset hwA
              · exact absurd htri0 (hi k₀)
              · exact absurd htri1 (hi k₁)
            · intro i₁ j₁ i₂ j₂ h1 h2 ha1 ha2 hn1 hn2 hne v hv1 hv2
              have hnotI_zq : ∀ x, IsInner out.zq x → x ∉ sp.I' := fun x hx hm =>
                (Finset.mem_sdiff.mp (out.inSet_ok.2.2.1 x hx.1)).2 (Finset.mem_insert_of_mem hm)
              have hnotI_zp : ∀ x, IsInner out.zp x → x ∉ sp.I' := fun x hx hm =>
                (Finset.mem_sdiff.mp (out.inSet_ok.2.1 x hx.1)).2 (Finset.mem_insert_of_mem hm)
              have hnotI_zr : ∀ x, IsInner out.zr x → x ∉ sp.I' := fun x hx hm =>
                (Finset.mem_sdiff.mp (out.inSet_ok.2.2.2 x hx.1)).2 (Finset.mem_insert_of_mem hm)
              have hnotI_pq : ∀ x, IsInner out.pq x → x ∉ sp.I' := fun x hx hm =>
                (Finset.mem_sdiff.mp (out.inSet_ok.1 x hx.1)).2 (Finset.mem_insert_of_mem hm)
              rcases hPcls i₁ j₁ h1 ha1 hn1 with
                  ⟨rfl, rfl, hin1⟩ | ⟨rfl, rfl, hin1⟩ | ⟨rfl, rfl, hin1⟩ |
                  ⟨rfl, rfl, hin1⟩ | ⟨rfl, rfl, hin1⟩ | ⟨rfl, rfl, hin1⟩ <;>
              rcases hPcls i₂ j₂ h2 ha2 hn2 with
                  ⟨rfl, rfl, hin2⟩ | ⟨rfl, rfl, hin2⟩ | ⟨rfl, rfl, hin2⟩ |
                  ⟨rfl, rfl, hin2⟩ | ⟨rfl, rfl, hin2⟩ | ⟨rfl, rfl, hin2⟩
              · exact hne.elim (fun h => h rfl) (fun h => h rfl)
              · exact hnotI_zq v (hin2 v hv2) (sp.wWalk_inner_sub k₂ hσ2 v (hin1 v hv1))
              · exact hnotI_zp v (hin2 v hv2) (sp.wWalk_inner_sub k₂ hσ2 v (hin1 v hv1))
              · exact hnotI_zr v (hin2 v hv2) (sp.wWalk_inner_sub k₂ hσ2 v (hin1 v hv1))
              · exact hnotI_pq v (hin2 v hv2) (sp.wWalk_inner_sub k₂ hσ2 v (hin1 v hv1))
              · exact sp.wWalk_inner_disj k₂ hσ2 k₁ hσ1 hk12.symm v (hin1 v hv1) (hin2 v hv2)
              · exact hnotI_zq v (hin1 v hv1) (sp.wWalk_inner_sub k₂ hσ2 v (hin2 v hv2))
              · exact hne.elim (fun h => h rfl) (fun h => h rfl)
              · exact (out.disj_ok.2.1 v (hin2 v hv2)).1 (hin1 v hv1)
              · exact out.disj_ok.2.2 v (hin1 v hv1) (hin2 v hv2)
              · exact (out.disj_ok.1 v (hin2 v hv2)).2.1 (hin1 v hv1)
              · exact hnotI_zq v (hin1 v hv1) (sp.wWalk_inner_sub k₁ hσ1 v (hin2 v hv2))
              · exact hnotI_zp v (hin1 v hv1) (sp.wWalk_inner_sub k₂ hσ2 v (hin2 v hv2))
              · exact (out.disj_ok.2.1 v (hin1 v hv1)).1 (hin2 v hv2)
              · exact hne.elim (fun h => h rfl) (fun h => h rfl)
              · exact (out.disj_ok.2.1 v (hin1 v hv1)).2 (hin2 v hv2)
              · exact (out.disj_ok.1 v (hin2 v hv2)).1 (hin1 v hv1)
              · exact hnotI_zp v (hin1 v hv1) (sp.wWalk_inner_sub k₁ hσ1 v (hin2 v hv2))
              · exact hnotI_zr v (hin1 v hv1) (sp.wWalk_inner_sub k₂ hσ2 v (hin2 v hv2))
              · exact out.disj_ok.2.2 v (hin2 v hv2) (hin1 v hv1)
              · exact (out.disj_ok.2.1 v (hin2 v hv2)).2 (hin1 v hv1)
              · exact hne.elim (fun h => h rfl) (fun h => h rfl)
              · exact (out.disj_ok.1 v (hin2 v hv2)).2.2 (hin1 v hv1)
              · exact hnotI_zr v (hin1 v hv1) (sp.wWalk_inner_sub k₁ hσ1 v (hin2 v hv2))
              · exact hnotI_pq v (hin1 v hv1) (sp.wWalk_inner_sub k₂ hσ2 v (hin2 v hv2))
              · exact (out.disj_ok.1 v (hin1 v hv1)).2.1 (hin2 v hv2)
              · exact (out.disj_ok.1 v (hin1 v hv1)).1 (hin2 v hv2)
              · exact (out.disj_ok.1 v (hin1 v hv1)).2.2 (hin2 v hv2)
              · exact hne.elim (fun h => h rfl) (fun h => h rfl)
              · exact hnotI_pq v (hin1 v hv1) (sp.wWalk_inner_sub k₁ hσ1 v (hin2 v hv2))
              · exact sp.wWalk_inner_disj k₁ hσ1 k₂ hσ2 hk12 v (hin1 v hv1) (hin2 v hv2)
              · exact hnotI_zq v (hin2 v hv2) (sp.wWalk_inner_sub k₁ hσ1 v (hin1 v hv1))
              · exact hnotI_zp v (hin2 v hv2) (sp.wWalk_inner_sub k₁ hσ1 v (hin1 v hv1))
              · exact hnotI_zr v (hin2 v hv2) (sp.wWalk_inner_sub k₁ hσ1 v (hin1 v hv1))
              · exact hnotI_pq v (hin2 v hv2) (sp.wWalk_inner_sub k₁ hσ1 v (hin1 v hv1))
              · exact hne.elim (fun h => h rfl) (fun h => h rfl)

-- Assemble ContainsSubdivision G K5m from Config222Out on A₀ \ I' and a triangle on {a 0, a 1, a 2}
-- whose internal vertices lie outside A₀ \ I' (and are pairwise internally disjoint and avoid other a k).
lemma assemble_subdivision {G_full G₀ : SimpleGraph V} (hle : G₀ ≤ G_full)
    {A_sub : Finset V} {a : Fin 3 → V}
    (out : Config222Out A_sub G₀ a)
    (triW : ∀ k₁ k₂ : Fin 3, k₁ < k₂ → G_full.Walk (a k₁) (a k₂))
    (htri_path : ∀ k₁ k₂ h, (triW k₁ k₂ h).IsPath)
    (htri_avoid_a : ∀ k₁ k₂ h k, a k ∈ (triW k₁ k₂ h).support → k = k₁ ∨ k = k₂)
    (htri_inner_out : ∀ k₁ k₂ h v, IsInner (triW k₁ k₂ h) v → v ∉ A_sub)
    (htri_disj : ∀ k₁ k₂ l₁ l₂ h1 h2, (k₁ ≠ l₁ ∨ k₂ ≠ l₂) →
      ∀ v, IsInner (triW k₁ k₂ h1) v → ¬ IsInner (triW l₁ l₂ h2) v) :
    ContainsSubdivision G_full K5m := by
  have hbuild : ∀ (i j : Fin 5) (hlt : i < j) (hadj : K5m.Adj i j),
      ∃ p : G_full.Walk (out.b i) (out.b j),
        p.IsPath ∧
        (∀ m, out.b m ∈ p.support → m = i ∨ m = j) ∧
        ((∃ (hnt : ¬ ((∃ k₁, out.tri k₁ = i) ∧ (∃ k₂, out.tri k₂ = j))),
            InSet A_sub p ∧ ∀ v, IsInner p v → IsInner (out.path i j hlt hadj hnt) v) ∨
         (∃ (k₁ k₂ : Fin 3) (hkl : k₁ < k₂),
            ((out.tri k₁ = i ∧ out.tri k₂ = j) ∨ (out.tri k₁ = j ∧ out.tri k₂ = i)) ∧
            ∀ v, IsInner p v → IsInner (triW k₁ k₂ hkl) v)) := by
    intro i j hlt hadj
    by_cases htri : (∃ k₁, out.tri k₁ = i) ∧ (∃ k₂, out.tri k₂ = j)
    · rcases htri with ⟨⟨k₁, hk₁⟩, ⟨k₂, hk₂⟩⟩
      have hne : k₁ ≠ k₂ := fun h => hlt.ne (hk₁.symm.trans (h ▸ hk₂))
      rcases lt_or_gt_of_ne hne with hkl | hlk
      · let p : G_full.Walk (out.b i) (out.b j) :=
          (triW k₁ k₂ hkl).copy (hk₁ ▸ out.b_tri k₁).symm (hk₂ ▸ out.b_tri k₂).symm
        refine ⟨p, isPath_copy (htri_path k₁ k₂ hkl) _ _, ?_,
          Or.inr ⟨k₁, k₂, hkl, Or.inl ⟨hk₁, hk₂⟩, ?_⟩⟩
        · intro m hm
          rw [Walk.support_copy] at hm
          by_cases hmt : ∃ k, out.tri k = m
          · obtain ⟨k, rfl⟩ := hmt
            rw [out.b_tri k] at hm
            rcases htri_avoid_a k₁ k₂ hkl k hm with rfl | rfl
            · exact Or.inl hk₁
            · exact Or.inr hk₂
          · exfalso
            push Not at hmt
            have hm_in : out.b m ∈ A_sub := out.non_tri_mem m hmt
            have hm_ne1 : out.b m ≠ a k₁ := by
              rw [← out.b_tri k₁]; exact out.b.injective.ne (hmt k₁).symm
            have hm_ne2 : out.b m ≠ a k₂ := by
              rw [← out.b_tri k₂]; exact out.b.injective.ne (hmt k₂).symm
            exact htri_inner_out k₁ k₂ hkl (out.b m) ⟨hm, hm_ne1, hm_ne2⟩ hm_in
        · intro v ⟨hvm, hvs, hve⟩
          rw [Walk.support_copy] at hvm
          exact ⟨hvm, (hk₁ ▸ out.b_tri k₁) ▸ hvs, (hk₂ ▸ out.b_tri k₂) ▸ hve⟩
      · let p : G_full.Walk (out.b i) (out.b j) :=
          (triW k₂ k₁ hlk).reverse.copy (hk₁ ▸ out.b_tri k₁).symm (hk₂ ▸ out.b_tri k₂).symm
        refine ⟨p, isPath_copy (htri_path k₂ k₁ hlk).reverse _ _, ?_,
          Or.inr ⟨k₂, k₁, hlk, Or.inr ⟨hk₂, hk₁⟩, ?_⟩⟩
        · intro m hm
          rw [Walk.support_copy, Walk.support_reverse, List.mem_reverse] at hm
          by_cases hmt : ∃ k, out.tri k = m
          · obtain ⟨k, rfl⟩ := hmt
            rw [out.b_tri k] at hm
            rcases htri_avoid_a k₂ k₁ hlk k hm with rfl | rfl
            · exact Or.inr hk₂
            · exact Or.inl hk₁
          · exfalso
            push Not at hmt
            have hm_in : out.b m ∈ A_sub := out.non_tri_mem m hmt
            have hm_ne1 : out.b m ≠ a k₁ := by
              rw [← out.b_tri k₁]; exact out.b.injective.ne (hmt k₁).symm
            have hm_ne2 : out.b m ≠ a k₂ := by
              rw [← out.b_tri k₂]; exact out.b.injective.ne (hmt k₂).symm
            exact htri_inner_out k₂ k₁ hlk (out.b m) ⟨hm, hm_ne2, hm_ne1⟩ hm_in
        · intro v ⟨hvm, hvs, hve⟩
          rw [Walk.support_copy, Walk.support_reverse, List.mem_reverse] at hvm
          exact ⟨hvm, (hk₂ ▸ out.b_tri k₂) ▸ hve, (hk₁ ▸ out.b_tri k₁) ▸ hvs⟩
    · let p0 := out.path i j hlt hadj htri
      let p : G_full.Walk (out.b i) (out.b j) := p0.mapLe hle
      refine ⟨p, isPath_mapLe hle (out.isPath i j hlt hadj htri), ?_,
        Or.inl ⟨htri, ?_, ?_⟩⟩
      · intro m hm
        rw [support_mapLe] at hm
        exact out.avoid_b i j hlt hadj htri m hm
      · intro v hv
        rw [support_mapLe] at hv
        exact out.inSet i j hlt hadj htri v hv
      · intro v ⟨hvm, hvs, hve⟩
        rw [support_mapLe] at hvm
        exact ⟨hvm, hvs, hve⟩
  choose P hPp hPav hPcls using hbuild
  refine ⟨out.b, P, hPp, hPav, ?_⟩
  intro a₁ b₁ c₁ e₁ hab hce ha1 ha2 hne v hv hva hvb hvc
  have hvc_ne_c : v ≠ out.b c₁ := by
    rintro rfl
    rcases hPav a₁ b₁ hab ha1 c₁ hv with rfl | rfl
    · exact hva rfl
    · exact hvb rfl
  have hvc_ne_e : v ≠ out.b e₁ := by
    rintro rfl
    rcases hPav a₁ b₁ hab ha1 e₁ hv with rfl | rfl
    · exact hva rfl
    · exact hvb rfl
  have hin1 : IsInner (P a₁ b₁ hab ha1) v := ⟨hv, hva, hvb⟩
  have hin2 : IsInner (P c₁ e₁ hce ha2) v := ⟨hvc, hvc_ne_c, hvc_ne_e⟩
  rcases hPcls a₁ b₁ hab ha1 with ⟨hn1, hsub1, h1⟩ | ⟨k₁, k₂, hkl1, hord1, h1⟩ <;>
  rcases hPcls c₁ e₁ hce ha2 with ⟨hn2, hsub2, h2⟩ | ⟨l₁, l₂, hkl2, hord2, h2⟩
  · exact out.inner_disj a₁ b₁ c₁ e₁ hab hce ha1 ha2 hn1 hn2 hne v (h1 v hin1) (h2 v hin2)
  · exact htri_inner_out l₁ l₂ hkl2 v (h2 v hin2) (hsub1 v hv)
  · exact htri_inner_out k₁ k₂ hkl1 v (h1 v hin1) (hsub2 v hvc)
  · have hpair : k₁ ≠ l₁ ∨ k₂ ≠ l₂ := by
      by_contra h
      push Not at h
      rcases h with ⟨rfl, rfl⟩
      rcases hord1 with ⟨h11, h12⟩ | ⟨h11, h12⟩ <;> rcases hord2 with ⟨h21, h22⟩ | ⟨h21, h22⟩
      · exact hne.elim (fun h => h (h11.symm.trans h21)) (fun h => h (h12.symm.trans h22))
      · have ha : a₁ = e₁ := h11.symm.trans h21
        have hb : b₁ = c₁ := h12.symm.trans h22
        omega
      · have ha : a₁ = e₁ := h12.symm.trans h22
        have hb : b₁ = c₁ := h11.symm.trans h21
        omega
      · exact hne.elim (fun h => h (h12.symm.trans h22)) (fun h => h (h11.symm.trans h21))
    exact htri_disj k₁ k₂ l₁ l₂ hkl1 hkl2 hpair v (h1 v hin1) (h2 v hin2)

-- Config (3, 3): given a G_full-path p12 between u₁, u₂ whose internal vertices avoid A₀,
-- and a derivation in G₀ ≤ G_full to a (3, 3)-joined state, build ContainsSubdivision G_full K5m!
lemma config_3_3 : ∀ l (A₀ : Finset V) (G_full G₀ : SimpleGraph V) (A : Finset V) (G : SimpleGraph V)
    (K : List V) (u₁ u₂ : V),
    G₀ ≤ G_full →
    Derives l A₀ G₀ [] A G K →
    Joined A G K ![u₁, u₂] ![3, 3] →
    ∀ (p12 : G_full.Walk u₁ u₂),
      p12.IsPath → (∀ v, IsInner p12 v → v ∉ A₀) →
      ContainsSubdivision G_full K5m := by
  intro l
  induction l with
  | zero =>
    intro A₀ G_full G₀ A G K u₁ u₂ _ hd hJ _ _ _
    cases hd
    obtain ⟨D⟩ := hJ
    exact absurd (D.endpt_mem 0 ⟨0, by decide⟩) (by simp)
  | succ l ih =>
    intro A₀ G_full G₀ A G K_out u₁ u₂ hleG hd hJ p12 hp12 hp12_out
    cases hd with
    | snoc hd₁ hs =>
      rename_i A₁ G₁ K
      have hcl₁ := hd₁.isOrderedClique
      cases hs with
      | del v₁ K' hpre =>
        exact ih A₀ G_full G₀ _ _ _ u₁ u₂ hleG hd₁ (joined_of_del hcl₁ hJ) p12 hp12 hp12_out
      | add w hwA hwK hadj =>
        obtain ⟨D⟩ := hJ
        by_cases hle : (hitSet D).card ≤ 1
        · have hnomax : ∀ i : Fin 2, ∃ i', i' ≠ i ∧ (![3, 3] : Fin 2 → ℕ) i ≤ ![3, 3] i' := by
            intro i; fin_cases i
            · exact ⟨1, by decide, by decide⟩
            · exact ⟨0, by decide, by decide⟩
          exact ih A₀ G_full G₀ _ _ _ u₁ u₂ hleG hd₁
            (joined_of_add_le_one hwK hadj hcl₁ D hnomax hle) p12 hp12 hp12_out
        · have h0 : (0 : Fin 2) ∈ hitSet D := by
            by_contra h0
            have hsub : hitSet D ⊆ {1} := by
              intro i hi; fin_cases i
              · exact absurd hi h0
              · simp
            have := Finset.card_le_card hsub; simp at this; omega
          have h1 : (1 : Fin 2) ∈ hitSet D := by
            by_contra h1
            have hsub : hitSet D ⊆ {0} := by
              intro i hi; fin_cases i
              · simp
              · exact absurd hi h1
            have := Finset.card_le_card hsub; simp at this; omega
          obtain ⟨sp⟩ := build_addSplit hd₁ hwK D
          have hu12 : u₁ ≠ u₂ := fun h => absurd (D.inj_u (show (![u₁, u₂] : Fin 2 → V) 0 = ![u₁, u₂] 1 from h)) (by decide)
          have hwu1 : w ≠ u₁ := fun h => D.u_notK 0 (h ▸ List.mem_cons_self)
          have hwu2 : w ≠ u₂ := fun h => D.u_notK 1 (h ▸ List.mem_cons_self)
          have hKlen : 2 ≤ K.length := by
            -- u₁ has 2 remaining distinct endpoints in K
            let f : Fin 2 → V := fun k => D.endpt 0 (sp.rem_idx 0 k.1 (by simp only [h0, ↓reduceIte]; exact k.2))
            have hfinj : Function.Injective f := by
              intro a b hab
              exact Fin.ext (sp.rem_inj 0 a.1 _ b.1 _ (D.inj_endpt 0 hab))
            have hfsub : Finset.univ.image f ⊆ K.toFinset := by
              intro v hv
              rcases Finset.mem_image.mp hv with ⟨k, _, rfl⟩
              rw [List.mem_toFinset]
              exact (List.mem_cons.mp (D.endpt_mem 0 _)).resolve_left (sp.rem_not_w 0 k.1 _)
            have hc := Finset.card_le_card hfsub
            rw [Finset.card_image_of_injective _ hfinj, Finset.card_fin,
              List.toFinset_card_of_nodup hcl₁.1] at hc
            exact hc
          have hJ222 : Joined (A \ sp.I') G K ![u₁, u₂, w] ![2, 2, 2] := by
            refine joined_from_split hwA hwK hadj hcl₁ D sp sp.I' sp.I'_sub Finset.Subset.rfl
              ![u₁, u₂, w] ![2, 2, 2] ?_ ?_ ?_ ?_ ?_
            · intro i j hij; fin_cases i <;> fin_cases j <;> simp at hij ⊢
              · exact absurd hij hu12
              · exact absurd hij hwu1.symm
              · exact absurd hij hu12.symm
              · exact absurd hij hwu2.symm
              · exact absurd hij hwu1
              · exact absurd hij hwu2
            · intro i; fin_cases i
              · exact sp.I'_not_u 0
              · exact sp.I'_not_u 1
              · exact sp.I'_not_w
            · intro i; fin_cases i
              · exact Or.inr ⟨0, rfl, by simp [h0]⟩
              · exact Or.inr ⟨1, rfl, by simp [h1]⟩
              · exact Or.inl ⟨rfl, hKlen⟩
            · intro _ i _ k hk v hv hvI
              exact sp.rem_avoid_I' i k.1 hk v hv hvI
            · intro _ i _ _ _ k hk
              exact sp.rem_avoid_w i k.1 hk
          obtain ⟨out⟩ :=
            config_2_2_2 l (A₀ \ sp.I') G₀ (A \ sp.I') G K ![u₁, u₂, w]
              (hd₁.erase_set sp.I'_sub) hJ222
          -- Build the triangle on ![u₁, u₂, w] in G_full:
          -- (0, 1): p12, (0, 2): (sp.wWalk 0 h0).mapLe hleG, (1, 2): (sp.wWalk 1 h1).mapLe hleG
          let triW : ∀ k₁ k₂ : Fin 3, k₁ < k₂ → G_full.Walk (![u₁, u₂, w] k₁) (![u₁, u₂, w] k₂) :=
            fun k₁ k₂ hlt =>
              if h01 : k₁ = 0 ∧ k₂ = 1 then
                p12.copy (by rw [h01.1]; rfl) (by rw [h01.2]; rfl)
              else if h02 : k₁ = 0 ∧ k₂ = 2 then
                ((sp.wWalk 0 h0).mapLe hleG).copy (by rw [h02.1]; rfl) (by rw [h02.2]; rfl)
              else
                ((sp.wWalk 1 h1).mapLe hleG).copy
                  (by
                    have hk1 : k₁ = 1 := by
                      have hne0 : k₁ ≠ 0 := by
                        intro h0'
                        have hk2 : k₂ = 1 ∨ k₂ = 2 := by omega
                        rcases hk2 with h1' | h2'
                        · exact h01 ⟨h0', h1'⟩
                        · exact h02 ⟨h0', h2'⟩
                      omega
                    rw [hk1]; rfl)
                  (by
                    have hk2 : k₂ = 2 := by
                      have hne0 : k₁ ≠ 0 := by
                        intro h0'
                        have hk2' : k₂ = 1 ∨ k₂ = 2 := by omega
                        rcases hk2' with h1' | h2'
                        · exact h01 ⟨h0', h1'⟩
                        · exact h02 ⟨h0', h2'⟩
                      omega
                    rw [hk2]; rfl)
          have htri_eq_01 : ∀ hlt, triW 0 1 hlt = p12 := fun hlt => by
            dsimp only [triW]; rw [dif_pos ⟨rfl, rfl⟩]; rfl
          have htri_eq_02 : ∀ hlt, triW 0 2 hlt = (sp.wWalk 0 h0).mapLe hleG := fun hlt => by
            dsimp only [triW]; rw [dif_neg (by decide), dif_pos ⟨rfl, rfl⟩]; rfl
          have htri_eq_12 : ∀ hlt, triW 1 2 hlt = (sp.wWalk 1 h1).mapLe hleG := fun hlt => by
            dsimp only [triW]; rw [dif_neg (by decide), dif_neg (by decide)]; rfl
          have fin3_lt_cases : ∀ (k₁ k₂ : Fin 3), k₁ < k₂ →
              (k₁ = 0 ∧ k₂ = 1) ∨ (k₁ = 0 ∧ k₂ = 2) ∨ (k₁ = 1 ∧ k₂ = 2) := by
            intro a b hab; omega
          refine assemble_subdivision hleG out triW ?_ ?_ ?_ ?_
          · intro k₁ k₂ hlt
            rcases fin3_lt_cases k₁ k₂ hlt with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · rw [htri_eq_01 hlt]; exact hp12
            · rw [htri_eq_02 hlt]; exact isPath_mapLe hleG (sp.wWalk_isPath 0 h0)
            · rw [htri_eq_12 hlt]; exact isPath_mapLe hleG (sp.wWalk_isPath 1 h1)
          · intro k₁ k₂ hlt k hk
            rcases fin3_lt_cases k₁ k₂ hlt with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · rw [htri_eq_01 hlt] at hk
              fin_cases k
              · exact Or.inl rfl
              · exact Or.inr rfl
              · exfalso
                exact hp12_out w ⟨hk, hwu1, hwu2⟩ (hd₁.subset hwA)
            · rw [htri_eq_02 hlt] at hk
              replace hk := mem_mapLe_support.mp hk
              fin_cases k
              · exact Or.inl rfl
              · exact absurd (sp.wWalk_avoid_u 0 h0 1 hk) (by decide)
              · exact Or.inr rfl
            · rw [htri_eq_12 hlt] at hk
              replace hk := mem_mapLe_support.mp hk
              fin_cases k
              · exact absurd (sp.wWalk_avoid_u 1 h1 0 hk) (by decide)
              · exact Or.inl rfl
              · exact Or.inr rfl
          · intro k₁ k₂ hlt v hv hmem
            rcases Finset.mem_sdiff.mp hmem with ⟨hvA₀, hvI'⟩
            rcases fin3_lt_cases k₁ k₂ hlt with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · rw [htri_eq_01 hlt] at hv; exact hp12_out v hv hvA₀
            · rw [htri_eq_02 hlt] at hv
              exact hvI' (sp.wWalk_inner_sub 0 h0 v ⟨mem_mapLe_support.mp hv.1, hv.2.1, hv.2.2⟩)
            · rw [htri_eq_12 hlt] at hv
              exact hvI' (sp.wWalk_inner_sub 1 h1 v ⟨mem_mapLe_support.mp hv.1, hv.2.1, hv.2.2⟩)
          · intro k₁ k₂ l₁ l₂ hlt1 hlt2 hne v hv1 hv2
            rcases fin3_lt_cases k₁ k₂ hlt1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
            rcases fin3_lt_cases l₁ l₂ hlt2 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · exact hne.elim (fun h => h rfl) (fun h => h rfl)
            · rw [htri_eq_01 hlt1] at hv1; rw [htri_eq_02 hlt2] at hv2
              exact hp12_out v hv1 (hd₁.subset (sp.wWalk_inSet 0 h0 v (mem_mapLe_support.mp hv2.1)))
            · rw [htri_eq_01 hlt1] at hv1; rw [htri_eq_12 hlt2] at hv2
              exact hp12_out v hv1 (hd₁.subset (sp.wWalk_inSet 1 h1 v (mem_mapLe_support.mp hv2.1)))
            · rw [htri_eq_02 hlt1] at hv1; rw [htri_eq_01 hlt2] at hv2
              exact hp12_out v hv2 (hd₁.subset (sp.wWalk_inSet 0 h0 v (mem_mapLe_support.mp hv1.1)))
            · exact hne.elim (fun h => h rfl) (fun h => h rfl)
            · rw [htri_eq_02 hlt1] at hv1; rw [htri_eq_12 hlt2] at hv2
              exact sp.wWalk_inner_disj 0 h0 1 h1 (by decide) v
                ⟨mem_mapLe_support.mp hv1.1, hv1.2.1, hv1.2.2⟩
                ⟨mem_mapLe_support.mp hv2.1, hv2.2.1, hv2.2.2⟩
            · rw [htri_eq_12 hlt1] at hv1; rw [htri_eq_01 hlt2] at hv2
              exact hp12_out v hv2 (hd₁.subset (sp.wWalk_inSet 1 h1 v (mem_mapLe_support.mp hv1.1)))
            · rw [htri_eq_12 hlt1] at hv1; rw [htri_eq_02 hlt2] at hv2
              exact sp.wWalk_inner_disj 1 h1 0 h0 (by decide) v
                ⟨mem_mapLe_support.mp hv1.1, hv1.2.1, hv1.2.2⟩
                ⟨mem_mapLe_support.mp hv2.1, hv2.2.1, hv2.2.2⟩
            · exact hne.elim (fun h => h rfl) (fun h => h rfl)

-- Config (4, 4): produces ContainsSubdivision G₀ K5m directly!
lemma config_4_4 : ∀ l (A₀ : Finset V) (G₀ : SimpleGraph V) (A : Finset V) (G : SimpleGraph V)
    (K : List V) (u₁ u₂ : V),
    Derives l A₀ G₀ [] A G K →
    Joined A G K ![u₁, u₂] ![4, 4] →
    ContainsSubdivision G₀ K5m := by
  intro l
  induction l with
  | zero =>
    intro A₀ G₀ A G K u₁ u₂ hd hJ
    cases hd
    obtain ⟨D⟩ := hJ
    exact absurd (D.endpt_mem 0 ⟨0, by decide⟩) (by simp)
  | succ l ih =>
    intro A₀ G₀ A G K_out u₁ u₂ hd hJ
    cases hd with
    | snoc hd₁ hs =>
      rename_i A₁ G₁ K
      have hcl₁ := hd₁.isOrderedClique
      cases hs with
      | del v₁ K' hpre =>
        exact ih A₀ G₀ _ _ _ u₁ u₂ hd₁ (joined_of_del hcl₁ hJ)
      | add w hwA hwK hadj =>
        obtain ⟨D⟩ := hJ
        by_cases hle : (hitSet D).card ≤ 1
        · have hnomax : ∀ i : Fin 2, ∃ i', i' ≠ i ∧ (![4, 4] : Fin 2 → ℕ) i ≤ ![4, 4] i' := by
            intro i; fin_cases i
            · exact ⟨1, by decide, by decide⟩
            · exact ⟨0, by decide, by decide⟩
          exact ih A₀ G₀ _ _ _ u₁ u₂ hd₁ (joined_of_add_le_one hwK hadj hcl₁ D hnomax hle)
        · have h0 : (0 : Fin 2) ∈ hitSet D := by
            by_contra h0
            have hsub : hitSet D ⊆ {1} := by
              intro i hi; fin_cases i
              · exact absurd hi h0
              · simp
            have := Finset.card_le_card hsub; simp at this; omega
          have h1 : (1 : Fin 2) ∈ hitSet D := by
            by_contra h1
            have hsub : hitSet D ⊆ {0} := by
              intro i hi; fin_cases i
              · simp
              · exact absurd hi h1
            have := Finset.card_le_card hsub; simp at this; omega
          obtain ⟨sp⟩ := build_addSplit hd₁ hwK D
          let S : Finset V := insert w sp.I'
          have hS_sub : S ⊆ A \ K.toFinset := by
            intro v hv
            rcases Finset.mem_insert.mp hv with rfl | hvI
            · exact Finset.mem_sdiff.mpr ⟨hwA, by rw [List.mem_toFinset]; exact hwK⟩
            · exact sp.I'_sub hvI
          have hwu1 : w ≠ u₁ := fun h => D.u_notK 0 (h ▸ List.mem_cons_self)
          have hwu2 : w ≠ u₂ := fun h => D.u_notK 1 (h ▸ List.mem_cons_self)
          have hu1I : u₁ ∉ sp.I' := sp.I'_not_u 0
          have hu2I : u₂ ∉ sp.I' := sp.I'_not_u 1
          have hJ33 : Joined (A \ S) G K ![u₁, u₂] ![3, 3] := by
            refine joined_from_split hwA hwK hadj hcl₁ D sp S hS_sub (Finset.subset_insert _ _)
              ![u₁, u₂] ![3, 3] D.inj_u ?_ ?_ ?_ ?_
            · intro i; fin_cases i
              · simp [S, hu1I, hwu1.symm]
              · simp [S, hu2I, hwu2.symm]
            · intro i; fin_cases i
              · exact Or.inr ⟨0, rfl, by simp [h0]⟩
              · exact Or.inr ⟨1, rfl, by simp [h1]⟩
            · intro _ i _ k hk v hv hvs
              rcases Finset.mem_insert.mp hvs with rfl | hvI
              · exact sp.rem_avoid_w i k.1 hk hv
              · exact sp.rem_avoid_I' i k.1 hk v hv hvI
            · intro _ _ _ i hi _ _
              fin_cases i
              · exact absurd hi.symm hwu1
              · exact absurd hi.symm hwu2
          have hdisj01 : ∀ v ∈ (sp.wWalk 0 h0).support,
              v ∈ (sp.wWalk 1 h1).reverse.support → v = w := by
            intro v hv0 hv1
            rw [Walk.support_reverse, List.mem_reverse] at hv1
            by_contra hvw
            have hvu1 : v ≠ u₁ := by
              rintro rfl; exact absurd (sp.wWalk_avoid_u 1 h1 0 hv1) (by decide)
            have hvu2 : v ≠ u₂ := by
              rintro rfl; exact absurd (sp.wWalk_avoid_u 0 h0 1 hv0) (by decide)
            exact sp.wWalk_inner_disj 0 h0 1 h1 (by decide) v ⟨hv0, hvu1, hvw⟩ ⟨hv1, hvu2, hvw⟩
          let p12 : G₀.Walk u₁ u₂ := (sp.wWalk 0 h0).append (sp.wWalk 1 h1).reverse
          refine config_3_3 l (A₀ \ S) G₀ G₀ (A \ S) G K u₁ u₂ le_rfl
            (hd₁.erase_set hS_sub) hJ33 p12
            (append_isPath (sp.wWalk_isPath 0 h0) (sp.wWalk_isPath 1 h1).reverse hdisj01) ?_
          intro v hv hm
          have hvS : v ∈ S := by
            rcases isInner_append hv with h1' | h2' | rfl
            · exact Finset.mem_insert_of_mem (sp.wWalk_inner_sub 0 h0 v h1')
            · exact Finset.mem_insert_of_mem (sp.wWalk_inner_sub 1 h1 v (isInner_reverse.mp h2'))
            · exact Finset.mem_insert_self _ _
          exact (Finset.mem_sdiff.mp hm).2 hvS

end Configs

section MainReduction

variable {V : Type} [Fintype V]

lemma joined_of_direct_nbrs {A : Finset V} {G : SimpleGraph V} {K : List V}
    {u₁ u₂ : V} {m : ℕ}
    (hu₁A : u₁ ∈ A) (hu₂A : u₂ ∈ A) (hne : u₁ ≠ u₂) (hu₁K : u₁ ∉ K) (hu₂K : u₂ ∉ K)
    (hKsub : ∀ v ∈ K, v ∈ A)
    (h1 : m ≤ (K.toFinset.filter (G.Adj u₁)).card)
    (h2 : m ≤ (K.toFinset.filter (G.Adj u₂)).card) :
    Joined A G K ![u₁, u₂] ![m, m] := by
  have pick : ∀ i : Fin 2, ∃ f : Fin m ↪ V,
      ∀ j, f j ∈ K ∧ G.Adj (![u₁, u₂] i) (f j) := by
    intro i
    have hc : m ≤ (K.toFinset.filter (G.Adj (![u₁, u₂] i))).card := by
      fin_cases i <;> assumption
    obtain ⟨T, hTsub, hTcard⟩ := Finset.exists_subset_card_eq hc
    have heq := (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, hTcard])).symm
    let f : Fin m ↪ V := ⟨fun j => (heq j).1, fun a b hab => heq.injective (Subtype.ext hab)⟩
    refine ⟨f, fun j => ?_⟩
    have hm := hTsub (heq j).2
    rw [Finset.mem_filter, List.mem_toFinset] at hm
    exact hm
  choose f hf using pick
  let castJ : ∀ (i : Fin 2), Fin (![m, m] i) → Fin m :=
    fun i j => j.cast (by fin_cases i <;> rfl)
  refine ⟨⟨?_, ?_, ?_, fun i j => f i (castJ i j),
    fun i j => Walk.cons (hf i (castJ i j)).2 Walk.nil,
    fun i j => walk_edge_isPath _,
    fun i j => walk_edge_inSet _ (by fin_cases i <;> assumption) (hKsub _ (hf i (castJ i j)).1),
    fun i j => (hf i (castJ i j)).1, ?_, ?_,
    fun i j₁ j₂ heq => by
      have h := (f i).injective heq
      exact Fin.ext (by simpa [castJ] using congrArg Fin.val h), ?_⟩⟩
  · intro a b hab; fin_cases a <;> fin_cases b <;> simp_all
  · intro i; fin_cases i <;> assumption
  · intro i; fin_cases i <;> assumption
  · intro i j v hv hne'
    simp only [Walk.support_cons, Walk.support_nil, List.mem_cons, List.not_mem_nil,
      or_false] at hv
    rcases hv with rfl | rfl
    · fin_cases i <;> assumption
    · exact absurd rfl hne'
  · intro i j i' hi'
    simp only [Walk.support_cons, Walk.support_nil, List.mem_cons, List.not_mem_nil,
      or_false] at hi'
    rcases hi' with heq | heq
    · fin_cases i <;> fin_cases i' <;> simp_all
    · exfalso
      have hmK : (![u₁, u₂] i') ∈ K := heq ▸ (hf i (castJ i j)).1
      fin_cases i' <;> simp_all
  · intro i₁ j₁ _ _ _ v hv
    exact absurd hv (walk_edge_not_isInner _ v)

lemma exists_joined_33_or_44 {G₀ : SimpleGraph V} :
    ∀ M (l : ℕ) (A : Finset V) (G : SimpleGraph V) (K : List V),
      A.card + (A \ K.toFinset).card ≤ M →
      Derives l Finset.univ G₀ [] A G K →
      (∀ u ∈ A, u ∉ K → 4 ≤ (A.filter (G.Adj u)).card) →
      2 ≤ (A \ K.toFinset).card →
      ∃ l' A' G' K', Derives l' Finset.univ G₀ [] A' G' K' ∧
        ∃ u₁ u₂, u₁ ∈ A' ∧ u₂ ∈ A' ∧ u₁ ≠ u₂ ∧ u₁ ∉ K' ∧ u₂ ∉ K' ∧
          ((G₀.Adj u₁ u₂ ∧ Joined A' (G'.deleteEdges {s(u₁, u₂)}) K' ![u₁, u₂] ![3, 3]) ∨
           Joined A' G' K' ![u₁, u₂] ![4, 4]) := by
  intro M
  induction M with
  | zero =>
    intro l A G K hM _ _ h2
    omega
  | succ M ih =>
    intro l A G K hM hder hdeg h2
    have hcl := hder.isOrderedClique
    by_cases hadd : ∃ w ∈ A, w ∉ K ∧ ∀ v ∈ K, G.Adj w v
    · obtain ⟨w, hwA, hwK, hwadj⟩ := hadd
      have hw_diff : w ∈ A \ K.toFinset := Finset.mem_sdiff.mpr ⟨hwA, by simpa using hwK⟩
      by_cases h3 : 3 ≤ (A \ K.toFinset).card
      · have hstep : Step A G K A G (w :: K) := Step.add w hwA hwK hwadj
        have hdiff_eq : A \ (w :: K).toFinset = (A \ K.toFinset).erase w := by
          ext x; simp only [Finset.mem_sdiff, List.toFinset_cons, Finset.mem_insert,
            Finset.mem_erase, not_or]; tauto
        have hcard_lt : (A \ (w :: K).toFinset).card = (A \ K.toFinset).card - 1 := by
          rw [hdiff_eq, Finset.card_erase_of_mem hw_diff]
        exact ih (l + 1) A G (w :: K) (by omega) (Derives.snoc hder hstep)
          (fun u hu huK => hdeg u hu (fun hm => huK (List.mem_cons_of_mem _ hm)))
          (by omega)
      · have hcard2 : (A \ K.toFinset).card = 2 := by omega
        have herase1 : ((A \ K.toFinset).erase w).card = 1 := by
          rw [Finset.card_erase_of_mem hw_diff, hcard2]
        obtain ⟨u, hu_eq⟩ := Finset.card_eq_one.mp herase1
        have hu_mem : u ∈ (A \ K.toFinset).erase w := by rw [hu_eq]; simp
        rcases Finset.mem_erase.mp hu_mem with ⟨huw, hu_diff⟩
        rcases Finset.mem_sdiff.mp hu_diff with ⟨huA, huK'⟩
        have huK : u ∉ K := by simpa using huK'
        have hpair : ∀ x ∈ A, x ∉ K → x = w ∨ x = u := by
          intro x hxA hxK
          by_cases hxw : x = w
          · exact Or.inl hxw
          · have hx_er : x ∈ (A \ K.toFinset).erase w :=
              Finset.mem_erase.mpr ⟨hxw, Finset.mem_sdiff.mpr ⟨hxA, by simpa using hxK⟩⟩
            rw [hu_eq, Finset.mem_singleton] at hx_er
            exact Or.inr hx_er
        refine ⟨l, A, G, K, hder, w, u, hwA, huA, huw.symm, hwK, huK, ?_⟩
        by_cases hwu : G.Adj w u
        · left
          refine ⟨(hder.adj_outside hwA huA hwK huK).mp hwu, ?_⟩
          have hdeg_in_K : ∀ z ∈ A, z ∉ K →
              3 ≤ (K.toFinset.filter ((G.deleteEdges {s(w, u)}).Adj z)).card := by
            intro z hzA hzK
            have h4 := hdeg z hzA hzK
            have hsub' : (A.filter (G.Adj z)) ⊆
                insert (if z = w then u else w) (K.toFinset.filter ((G.deleteEdges {s(w, u)}).Adj z)) := by
              intro y hy
              rcases Finset.mem_filter.mp hy with ⟨hyA, hzy⟩
              by_cases hyK : y ∈ K
              · refine Finset.mem_insert_of_mem ?_
                refine Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr hyK, deleteEdges_adj.mpr ⟨hzy, ?_⟩⟩
                simp only [Set.mem_singleton_iff, Sym2.eq_iff]
                rintro (⟨_, rfl⟩ | ⟨_, rfl⟩)
                · exact huK hyK
                · exact hwK hyK
              · rcases hpair y hyA hyK with hyw | hyu
                · rw [hyw]
                  have hzw : z ≠ w := hyw ▸ hzy.ne
                  rw [if_neg hzw]
                  exact Finset.mem_insert_self _ _
                · rw [hyu]
                  have hzu : z ≠ u := hyu ▸ hzy.ne
                  rcases hpair z hzA hzK with hzw | hzu'
                  · rw [if_pos hzw]
                    exact Finset.mem_insert_self _ _
                  · exact absurd hzu' hzu
            have hc := Finset.card_le_card hsub'
            have hc2 := Finset.card_insert_le (if z = w then u else w)
              (K.toFinset.filter ((G.deleteEdges {s(w, u)}).Adj z))
            omega
          exact joined_of_direct_nbrs hwA huA huw.symm hwK huK hcl.2.1
            (by convert hdeg_in_K w hwA hwK) (by convert hdeg_in_K u huA huK)
        · right
          have hdeg_in_K : ∀ z ∈ A, z ∉ K → 4 ≤ (K.toFinset.filter (G.Adj z)).card := by
            intro z hzA hzK
            have h4 := hdeg z hzA hzK
            have hsub : A.filter (G.Adj z) ⊆ K.toFinset.filter (G.Adj z) := by
              intro y hy
              rcases Finset.mem_filter.mp hy with ⟨hyA, hzy⟩
              by_cases hyK : y ∈ K
              · exact Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr hyK, hzy⟩
              · exfalso
                rcases hpair z hzA hzK with rfl | rfl <;> rcases hpair y hyA hyK with rfl | rfl
                · exact G.ne_of_adj hzy rfl
                · exact hwu hzy
                · exact hwu hzy.symm
                · exact G.ne_of_adj hzy rfl
            have hc := Finset.card_le_card hsub
            omega
          exact joined_of_direct_nbrs hwA huA huw.symm hwK huK hcl.2.1
            (hdeg_in_K w hwA hwK) (hdeg_in_K u huA huK)
    · push Not at hadd
      cases K with
      | nil =>
        exfalso
        have hne : (A \ ([] : List V).toFinset).Nonempty := Finset.card_pos.mp (by omega)
        obtain ⟨w, hw⟩ := hne
        obtain ⟨v, hv, _⟩ := hadd w (Finset.mem_sdiff.mp hw).1 (by simp)
        simp at hv
      | cons v₁ K' =>
        have hstep : Step A G (v₁ :: K') (A.erase v₁) (delGraph G v₁ K') K' :=
          Step.del v₁ K' hadd
        have hv₁A : v₁ ∈ A := hcl.2.1 v₁ List.mem_cons_self
        have hdiff_eq : A.erase v₁ \ K'.toFinset = A \ (v₁ :: K').toFinset := by
          ext x
          simp only [Finset.mem_sdiff, Finset.mem_erase, List.toFinset_cons, Finset.mem_insert,
            not_or]
          tauto
        have hcard_lt : (A.erase v₁).card + (A.erase v₁ \ K'.toFinset).card <
            A.card + (A \ (v₁ :: K').toFinset).card := by
          rw [hdiff_eq, Finset.card_erase_of_mem hv₁A]
          have hpos : 0 < A.card := Finset.card_pos.mpr ⟨v₁, hv₁A⟩
          omega
        exact ih (l + 1) (A.erase v₁) (delGraph G v₁ K') K' (by omega)
          (Derives.snoc hder hstep)
          (fun u huA huK => by
            rw [hstep.deg_eq hcl huA huK]
            rcases Finset.mem_erase.mp huA with ⟨huv₁, huA'⟩
            exact hdeg u huA' (by simp [huv₁, huK]))
          (by rw [hdiff_eq]; exact h2)

end MainReduction

end PelikanDiwan

theorem OMA.solution : OMA.R_arxiv_2004_08528_R1_H2_R1.H1 := by
  classical
  intro V _ _ G hmin
  have hdeg : ∀ v : V, 4 ≤ (Finset.univ.filter (G.Adj v)).card := by
    intro v
    have hset : G.neighborSet v = ((Finset.univ.filter (G.Adj v) : Finset V) : Set V) := by
      ext u; simp [SimpleGraph.mem_neighborSet]
    have h4 := hmin v
    rw [hset, Set.ncard_coe_finset] at h4
    exact h4
  have hcard2 : 2 ≤ (Finset.univ \ ([] : List V).toFinset).card := by
    obtain ⟨v₀⟩ := ‹Nonempty V›
    have h4 := hdeg v₀
    have hle : (Finset.univ.filter (G.Adj v₀)).card ≤ (Finset.univ : Finset V).card :=
      Finset.card_le_card (Finset.filter_subset _ _)
    simp only [List.toFinset_nil, Finset.sdiff_empty]
    omega
  obtain ⟨l, A, G', K, hder, u₁, u₂, hu₁A, hu₂A, hne, hu₁K, hu₂K, hcase⟩ :=
    PelikanDiwan.exists_joined_33_or_44
      ((Finset.univ : Finset V).card + (Finset.univ \ ([] : List V).toFinset).card)
      0 Finset.univ G [] le_rfl (PelikanDiwan.Derives.refl _ _ _)
      (fun u _ _ => hdeg u) hcard2
  rcases hcase with ⟨hadj, hJ33⟩ | hJ44
  · have hder_del := hder.deleteEdge
      (Finset.mem_sdiff.mpr ⟨hu₁A, by simpa using hu₁K⟩)
      (Finset.mem_sdiff.mpr ⟨hu₂A, by simpa using hu₂K⟩)
    exact PelikanDiwan.config_3_3 l Finset.univ G (G.deleteEdges {s(u₁, u₂)})
      A (G'.deleteEdges {s(u₁, u₂)}) K u₁ u₂ (SimpleGraph.deleteEdges_le {s(u₁, u₂)}) hder_del hJ33
      (SimpleGraph.Walk.cons hadj SimpleGraph.Walk.nil)
      (PelikanDiwan.walk_edge_isPath hadj)
      (fun v hv _ => PelikanDiwan.walk_edge_not_isInner hadj v hv)
  · exact PelikanDiwan.config_4_4 l Finset.univ G A G' K u₁ u₂ hder hJ44
