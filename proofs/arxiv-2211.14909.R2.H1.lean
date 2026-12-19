import OMAReductions.R_arxiv_2211_14909_R2

-- Credit: @longvvy

open OMA.S_arxiv_2211_14909 Finset

namespace PolySeam

abbrev Cell := ℤ × ℤ
abbrev Shape := Finset Cell
abbrev Conn (S : Shape) := (grid.induce (S : Set Cell)).Connected

variable {S B T : Shape} {u v : Cell} {x y : ℤ}

lemma edge (u v : Cell) : grid.Adj u v ↔
    (u.1 = v.1 ∧ (u.2 - v.2 = 1 ∨ v.2 - u.2 = 1)) ∨
    (u.2 = v.2 ∧ (u.1 - v.1 = 1 ∨ v.1 - u.1 = 1)) := by
  simp only [grid, SimpleGraph.fromRel_adj, ne_eq, Prod.ext_iff]
  constructor <;> intro h <;> omega

lemma walk_bound {a b : ↥(S : Set Cell)}
    (p : (grid.induce (S : Set Cell)).Walk a b) :
    |a.val.1 - b.val.1| ≤ (p.length : ℤ) ∧ |a.val.2 - b.val.2| ≤ (p.length : ℤ) := by
  induction p with
  | nil => simp
  | @cons a c b h p ih =>
    have := (edge a.val c.val).mp h
    simp only [SimpleGraph.Walk.length_cons, abs_le] at ih ⊢
    omega

abbrev Poly (n : ℕ) := {S : Shape // S.card = n ∧ IsPoly S}

instance finitePoly (n : ℕ) : Finite (Poly n) := by
  let box := (Icc (-(n : ℤ)) (n : ℤ)) ×ˢ (Icc (-(n : ℤ)) (n : ℤ))
  have bound (A : Poly n) : A.val ∈ box.powerset := by
    apply mem_powerset.mpr
    intro z hz
    obtain ⟨p⟩ := A.property.2.2.2.preconnected ⟨z, hz⟩ ⟨(0,0), A.property.2.1⟩
    have h := walk_bound p.toPath.val
    have hl := p.toPath.property.length_lt
    change p.toPath.val.length < Fintype.card ↥A.val at hl
    rw [Fintype.card_coe] at hl
    have hc := A.property.1
    simp only [sub_zero, abs_le] at h
    simp only [box, mem_product, mem_Icc]
    omega
  exact Finite.of_injective (fun A : Poly n => (⟨A.val, bound A⟩ : ↥box.powerset))
    (fun _ _ h => Subtype.ext (congrArg (fun q : ↥box.powerset => q.val) h))

-- A property closed under a single grid step propagates across a connected shape.
lemma propagate (h : Conn S) (hu : u ∈ S) (Q : Cell → Prop) (base : Q u)
    (step : ∀ a ∈ S, ∀ b ∈ S, grid.Adj a b → Q a → Q b) (v : Cell) (hv : v ∈ S) : Q v := by
  have aux {a b : ↥(S : Set Cell)} (p : (grid.induce (S : Set Cell)).Walk a b) :
      Q b.val → Q a.val := by
    induction p with
    | nil => exact id
    | @cons a c b e p ih =>
      exact fun hb => step c.val c.property a.val a.property
        (SimpleGraph.Adj.symm (show grid.Adj a.val c.val from e)) (ih hb)
  obtain ⟨p⟩ := h.preconnected ⟨v,hv⟩ ⟨u,hu⟩
  exact aux p base

lemma connected_of (hu : u ∈ S)
    (all : ∀ Q : Cell → Prop, Q u →
      (∀ a ∈ S, ∀ b ∈ S, grid.Adj a b → Q a → Q b) → ∀ v ∈ S, Q v) : Conn S := by
  let G := grid.induce (S : Set Cell)
  let r : ↥(S : Set Cell) := ⟨u,hu⟩
  have reach (v : ↥(S : Set Cell)) : G.Reachable r v := by
    apply all (fun z => ∀ hz : z ∈ S, G.Reachable r ⟨z,hz⟩) _ _ v.val v.property v.property
    · exact fun _ => SimpleGraph.Reachable.refl _
    · intro a ha b hb e qa hb'
      exact (qa ha).trans (SimpleGraph.Adj.reachable (G := G) (u := ⟨a,ha⟩) (v := ⟨b,hb'⟩) e)
  let : Nonempty ↥(S : Set Cell) := ⟨r⟩
  exact ⟨fun a b => (reach a).symm.trans (reach b)⟩

lemma side_conn (h : Conn S) (sub : B ⊆ S) (hu : u ∈ B)
    (gate : ∀ b ∈ B, ∀ a ∈ S, a ∉ B → grid.Adj b a → b = u) : Conn B := by
  apply connected_of hu
  intro Q base step v hv
  refine propagate h (sub hu) (fun z => z ∈ B → Q z) (fun _ => base) ?_ v (sub hv) hv
  intro a ha b _ e qa hb
  by_cases h' : a ∈ B
  · exact step a h' b hb e (qa h')
  · rw [gate b hb a ha h' e.symm]
    exact base

def shift (d : Cell) (S : Shape) := S.image (· + d)

lemma shift_mem (d : Cell) (hu : u ∈ S) : u + d ∈ shift d S :=
  mem_image.mpr ⟨u,hu,rfl⟩

lemma unshift (d : Cell) (S : Shape) : shift (-d) (shift d S) = S := by
  unfold shift
  rw [image_image]
  have e : (fun z : Cell => z + d + -d) = id := by
    funext z
    exact add_neg_cancel_right z d
  rw [Function.comp_def, e, image_id]

lemma shift_card (d : Cell) (S : Shape) : (shift d S).card = S.card :=
  card_image_of_injective _ (fun _ _ he => add_right_cancel he)

lemma shift_adj (d : Cell) (e : grid.Adj u v) : grid.Adj (u + d) (v + d) := by
  rw [edge] at e ⊢
  simp only [Prod.fst_add, Prod.snd_add]
  omega

lemma on_shift (d : Cell) (h : Conn T) (ht : u ∈ T) (sub : shift d T ⊆ S)
    (Q : Cell → Prop) (base : Q (u + d))
    (step : ∀ a ∈ S, ∀ b ∈ S, grid.Adj a b → Q a → Q b) : ∀ z ∈ shift d T, Q z := by
  intro z hz
  obtain ⟨v,hv,rfl⟩ := mem_image.mp hz
  refine propagate h ht (fun a => Q (a + d)) base ?_ v hv
  · intro a ha b hb e
    exact step _ (sub (shift_mem d ha)) _ (sub (shift_mem d hb)) (shift_adj d e)

lemma shift_conn (d : Cell) (h : Conn T) (ht : u ∈ T) : Conn (shift d T) :=
  connected_of (shift_mem d ht) (on_shift d h ht (Subset.refl _))

def Seam (S : Shape) (x y : ℤ) : Prop :=
  (x,y) ∈ S ∧ (x,y+1) ∈ S ∧
  (∀ z ∈ S, z.2 = y → z.1 ≤ x) ∧ (∀ z ∈ S, z.2 = y+1 → x ≤ z.1)

def Irr (S : Shape) := ¬ ∃ x y, Seam S x y

def Peak (B : Shape) (x y : ℤ) : Prop :=
  (x,y) ∈ B ∧ (∀ z ∈ B, z.2 ≤ y) ∧ (∀ z ∈ B, z.2 = y → z.1 ≤ x)

def low (S : Shape) (y : ℤ) := S.filter (fun z => z.2 ≤ y)
def high (S : Shape) (y : ℤ) := S.filter (fun z => y < z.2)

lemma crossing (h : Seam S x y) (hu : u ∈ S) (hv : v ∈ S)
    (lu : u.2 ≤ y) (lv : y < v.2) (e : grid.Adj u v) :
    u = (x,y) ∧ v = (x,y+1) := by
  rw [edge] at e
  have := h.2.2.1 u hu (by omega)
  have := h.2.2.2 v hv (by omega)
  simp only [Prod.ext_iff]
  omega

lemma split_poly (p : IsPoly S) (h : Seam S x y) :
    IsPoly (low S y) ∧ IsPoly (shift (-(x,y+1)) (high S y)) := by
  have hy : 0 ≤ y := by
    have := p.2.1 _ h.1
    dsimp at this
    omega
  have hb : (x,y) ∈ low S y := mem_filter.mpr ⟨h.1, le_rfl⟩
  have ht : (x,y+1) ∈ high S y := mem_filter.mpr ⟨h.2.1, by simp⟩
  have cb : Conn (low S y) := by
    apply side_conn p.2.2 (filter_subset _ _) hb
    intro b hb a ha out e
    simp only [mem_filter, ha, true_and, not_le] at hb out
    exact (crossing h hb.1 ha hb.2 out e).1
  have ct : Conn (high S y) := by
    apply side_conn p.2.2 (filter_subset _ _) ht
    intro b hb a ha out e
    simp only [mem_filter, ha, true_and, not_lt] at hb out
    exact (crossing h ha hb.1 out hb.2 e.symm).2
  refine ⟨⟨mem_filter.mpr ⟨p.1,hy⟩, fun z hz => p.2.1 z (mem_filter.mp hz).1, cb⟩,
    ?_, ?_, shift_conn _ ct ht⟩
  · have hz := shift_mem (-(x,y+1)) ht
    rw [add_neg_cancel] at hz
    exact hz
  · intro z hz
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hz
    obtain ⟨ha,ay⟩ := mem_filter.mp ha
    have := h.2.2.2 a ha
    simp only [Prod.fst_add, Prod.snd_add, Prod.fst_neg, Prod.snd_neg]
    omega

lemma seam_low {a b : ℤ} (lt : b < y) : Seam (low S y) a b ↔ Seam S a b := by
  constructor
  · rintro ⟨ha,hb,l,r⟩
    exact ⟨(mem_filter.mp ha).1, (mem_filter.mp hb).1,
      fun z hz e => l z (mem_filter.mpr ⟨hz, by omega⟩) e,
      fun z hz e => r z (mem_filter.mpr ⟨hz, by omega⟩) e⟩
  · rintro ⟨ha,hb,l,r⟩
    exact ⟨mem_filter.mpr ⟨ha, lt.le⟩, mem_filter.mpr ⟨hb, show b+1 ≤ y by omega⟩,
      fun z hz => l z (mem_filter.mp hz).1, fun z hz => r z (mem_filter.mp hz).1⟩

lemma first_seam (h : ¬ Irr S) : ∃ x y, Seam S x y ∧ Irr (low S y) := by
  classical
  obtain ⟨a,b,hab⟩ := not_not.mp h
  let F := S.filter (fun z => Seam S z.1 z.2)
  obtain ⟨⟨x,y⟩,hz,hm⟩ := exists_min_image F Prod.snd
    ⟨(a,b),mem_filter.mpr ⟨hab.1,hab⟩⟩
  refine ⟨x,y,(mem_filter.mp hz).2,?_⟩
  rintro ⟨c,d,hd⟩
  have le : d+1 ≤ y := (mem_filter.mp hd.2.1).2
  have hs := (seam_low (show d < y by omega)).mp hd
  have : y ≤ d := hm (c,d) (mem_filter.mpr ⟨hs.1,hs⟩)
  omega

lemma peak_exists (p : IsPoly B) : ∃ x y, Peak B x y := by
  obtain ⟨b,hb,mb⟩ := exists_max_image B Prod.snd ⟨_,p.1⟩
  obtain ⟨⟨x,y⟩,hz,mz⟩ := exists_max_image (B.filter (fun z => z.2 = b.2)) Prod.fst
    ⟨b,mem_filter.mpr ⟨hb,rfl⟩⟩
  have e : y = b.2 := (mem_filter.mp hz).2
  exact ⟨x,y,(mem_filter.mp hz).1, fun z h => (mb z h).trans_eq e.symm,
    fun z h he => mz z (mem_filter.mpr ⟨h,he.trans e⟩)⟩

-- The relation includes the case where the whole shape is irreducible.
def Cut (S B T : Shape) : Prop :=
  (S = B ∧ T = ∅) ∨ ∃ x y, Seam S x y ∧ B = low S y ∧ T = shift (-(x,y+1)) (high S y)

lemma cut_unique {B' T' : Shape} (i : Irr B) (i' : Irr B')
    (h : Cut S B T) (h' : Cut S B' T') : B = B' ∧ T = T' := by
  rcases h with ⟨rfl,rfl⟩ | ⟨x,y,h,rfl,rfl⟩ <;>
    rcases h' with ⟨rfl,rfl⟩ | ⟨a,b,h',rfl,rfl⟩
  · exact ⟨rfl,rfl⟩
  · exact (i ⟨_,_,h'⟩).elim
  · exact (i' ⟨_,_,h⟩).elim
  · rcases lt_trichotomy y b with lt | rfl | gt
    · exact (i' ⟨x,y,(seam_low lt).mpr h⟩).elim
    · have he := le_antisymm (h'.2.2.1 _ h.1 rfl) (h.2.2.1 _ h'.1 rfl)
      change x = a at he
      subst a
      exact ⟨rfl,rfl⟩
    · exact (i ⟨a,b,(seam_low gt).mpr h'⟩).elim

lemma reconstruct (p : IsPoly B) (h : Cut S B T) :
    ∃ x y, Peak B x y ∧ S = B ∪ shift (x,y+1) T := by
  rcases h with ⟨rfl,rfl⟩ | ⟨x,y,h,rfl,rfl⟩
  · obtain ⟨x,y,hp⟩ := peak_exists p
    exact ⟨x,y,hp,by simp [shift]⟩
  · refine ⟨x,y,⟨mem_filter.mpr ⟨h.1,le_rfl⟩, fun z hz => (mem_filter.mp hz).2,
      fun z hz => h.2.2.1 z (mem_filter.mp hz).1⟩, ?_⟩
    have e := unshift (-(x,y+1)) (high S y)
    rw [neg_neg] at e
    rw [e]
    ext z
    simp only [mem_union, low, high, mem_filter]
    grind

lemma join_unique {S' : Shape} (p : IsPoly B)
    (h : Cut S B T) (h' : Cut S' B T) : S = S' := by
  obtain ⟨x,y,hp,rfl⟩ := reconstruct p h
  obtain ⟨a,b,hq,rfl⟩ := reconstruct p h'
  have hy : y = b := le_antisymm (hq.2.1 _ hp.1) (hp.2.1 _ hq.1)
  subst b
  have hx : x = a := le_antisymm (hq.2.2 _ hp.1 rfl) (hp.2.2 _ hq.1 rfl)
  subst a
  rfl

lemma cut_exists (p : IsPoly S) :
    ∃ B T : Shape, IsPoly B ∧ Irr B ∧ (T = ∅ ∨ IsPoly T) ∧
      B.card + T.card = S.card ∧ Cut S B T := by
  by_cases i : Irr S
  · exact ⟨S,∅,p,i,.inl rfl,by simp,.inl ⟨rfl,rfl⟩⟩
  obtain ⟨x,y,h,hi⟩ := first_seam i
  obtain ⟨pb,pt⟩ := split_poly p h
  refine ⟨_,_,pb,hi,.inr pt,?_,.inr ⟨x,y,h,rfl,rfl⟩⟩
  rw [shift_card]
  simpa only [low, high, not_le] using
    (card_filter_add_card_filter_not (s := S) (fun z => z.2 ≤ y))

lemma join_exists (p : IsPoly B) (t : T = ∅ ∨ IsPoly T) :
    ∃ S : Shape, IsPoly S ∧ S.card = B.card + T.card ∧ Cut S B T := by
  rcases t with rfl | t
  · exact ⟨B,p,by simp,.inl ⟨rfl,rfl⟩⟩
  obtain ⟨x,y,hp⟩ := peak_exists p
  let U := shift (x,y+1) T
  let A := B ∪ U
  have hy : 0 ≤ y := hp.2.1 _ p.1
  have above (z) (hz : z ∈ U) : y < z.2 ∧ (z.2 = y+1 → x ≤ z.1) := by
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hz
    have := t.2.1 _ ha
    simp only [Prod.fst_add, Prod.snd_add]
    omega
  have dis : Disjoint B U := disjoint_left.mpr fun z hb hu =>
    (above z hu).1.not_ge (hp.2.1 z hb)
  have lo : low A y = B := by
    ext z
    simp only [low, A, mem_filter, mem_union]
    exact ⟨fun ⟨h,l⟩ => h.resolve_right (fun hu => (above z hu).1.not_ge l),
      fun hb => ⟨.inl hb, hp.2.1 z hb⟩⟩
  have up : high A y = U := by
    ext z
    simp only [high, A, mem_filter, mem_union]
    exact ⟨fun ⟨h,l⟩ => h.resolve_left (fun hb => l.not_ge (hp.2.1 z hb)),
      fun hu => ⟨.inr hu, (above z hu).1⟩⟩
  have sb : B ⊆ A := subset_union_left
  have su : U ⊆ A := subset_union_right
  have top : (x,y+1) ∈ U := by
    have h := shift_mem (x,y+1) t.1
    change (0 : Cell) + (x,y+1) ∈ U at h
    rwa [zero_add] at h
  have seam : Seam A x y := by
    refine ⟨sb hp.1,su top,?_,?_⟩
    · intro z hz e
      exact hp.2.2 z (lo ▸ (show z ∈ low A y from mem_filter.mpr ⟨hz,e.le⟩)) e
    · intro z hz e
      have hz' : z ∈ high A y := mem_filter.mpr ⟨hz,by omega⟩
      rw [up] at hz'
      exact (above z hz').2 e
  refine ⟨A,⟨sb p.1,?_,?_⟩,?_,.inr ⟨x,y,seam,lo.symm,?_⟩⟩
  · intro z hz
    rcases mem_union.mp hz with hb | hu
    · exact p.2.1 z hb
    · exact .inl (lt_of_le_of_lt hy (above z hu).1)
  · apply connected_of (sb p.1)
    intro Q base step z hz
    have bot := propagate p.2.2 p.1 Q base
      (fun a ha b hb => step a (sb ha) b (sb hb))
    have e : grid.Adj (x,y) (x,y+1) := by rw [edge]; dsimp; omega
    have q := step _ (sb hp.1) _ (su top) e (bot _ hp.1)
    rcases mem_union.mp hz with hb | hu
    · exact bot z hb
    · apply on_shift (x,y+1) t.2.2 t.1 su Q _ step z hu
      change Q ((0 : Cell) + (x,y+1))
      rwa [zero_add]
  · exact (card_union_of_disjoint dis).trans (congrArg (B.card + ·) (shift_card _ _))
  · rw [up]
    exact (unshift _ _).symm

abbrev Base (i : ℕ) := {B : Shape // B.card = i+1 ∧ IsPoly B ∧ Irr B}
abbrev Tail (m : ℕ) := {T : Shape // T.card = m ∧ (T = ∅ ∨ IsPoly T)}
abbrev Parts (n : ℕ) := Σ i : Fin (n+1), Base i.val × Tail (n-i.val)

instance finiteBase (i : ℕ) : Finite (Base i) :=
  Finite.of_injective (fun B : Base i =>
    (⟨B.val,B.property.1,B.property.2.1⟩ : Poly (i+1)))
    (fun _ _ h => Subtype.ext (congrArg (fun q : Poly (i+1) => q.val) h))

instance zeroTail : Subsingleton (Tail 0) :=
  ⟨fun a b => Subtype.ext ((card_eq_zero.mp a.property.1).trans
    (card_eq_zero.mp b.property.1).symm)⟩

def tailEquiv {m : ℕ} (h : m ≠ 0) : Tail m ≃ Poly m :=
  Equiv.subtypeEquivRight fun T => by
    refine ⟨fun ⟨e,t⟩ => ⟨e,t.resolve_left ?_⟩,fun ⟨e,t⟩ => ⟨e,.inr t⟩⟩
    intro he
    exact h (e.symm.trans (card_eq_zero.mpr he))

instance finiteTail (m : ℕ) : Finite (Tail m) := by
  by_cases h : m = 0
  · subst m
    infer_instance
  · exact Finite.of_injective (tailEquiv h) (tailEquiv h).injective

lemma tail_count (m : ℕ) : (Nat.card (Tail m) : ℤ) = if m = 0 then 1 else (P m : ℤ) := by
  split
  · subst m
    let : Nonempty (Tail 0) := ⟨⟨∅,rfl,.inl rfl⟩⟩
    rw [Nat.card_unique, Nat.cast_one]
  · rename_i h
    exact congrArg Nat.cast (Nat.card_congr (tailEquiv h))

variable {n : ℕ}

lemma parts_ext (a b : Parts n) (hb : a.2.1.val = b.2.1.val)
    (ht : a.2.2.val = b.2.2.val) : a = b := by
  rcases a with ⟨i,B,T⟩
  rcases b with ⟨j,B',T'⟩
  change B.val = B'.val at hb
  change T.val = T'.val at ht
  have hi : i = j := Fin.ext (Nat.succ.inj
    (B.property.1.symm.trans ((congrArg Finset.card hb).trans B'.property.1)))
  subst j
  rw [show B = B' from Subtype.ext hb, show T = T' from Subtype.ext ht]

lemma parts_exist (A : Poly (n+1)) :
    ∃ q : Parts n, Cut A.val q.2.1.val q.2.2.val := by
  obtain ⟨B,T,p,i,t,c,h⟩ := cut_exists A.property.2
  have pos : 0 < B.card := card_pos.mpr ⟨_,p.1⟩
  have := A.property.1
  let j : Fin (n+1) := ⟨B.card-1,by omega⟩
  have bj : B.card = j.val + 1 := by dsimp [j]; omega
  have tj : T.card = n - j.val := by omega
  exact ⟨⟨j,⟨B,bj,p,i⟩,⟨T,tj,t⟩⟩,h⟩

noncomputable def decomposition (n : ℕ) : Poly (n+1) ≃ Parts n := by
  choose f hf using (parts_exist (n := n))
  apply Equiv.ofBijective f
  constructor
  · intro A A' e
    have h := hf A
    rw [e] at h
    exact Subtype.ext (join_unique (f A').2.1.property.2.1 h (hf A'))
  · intro q
    obtain ⟨S,p,c,h⟩ := join_exists q.2.1.property.2.1 q.2.2.property.2
    rw [q.2.1.property.1,q.2.2.property.1] at c
    let A : Poly (n+1) := ⟨S, by omega, p⟩
    obtain ⟨hb,ht⟩ := cut_unique (f A).2.1.property.2.2 q.2.1.property.2.2 (hf A) h
    exact ⟨A,parts_ext _ _ hb ht⟩

lemma count (n : ℕ) :
    (P (n+1) : ℤ) = ∑ i ∈ range (n+1), (Nat.card (Base i) : ℤ) *
      (if n-i = 0 then 1 else (P (n-i) : ℤ)) := by
  change (Nat.card (Poly (n+1)) : ℤ) = _
  rw [Nat.card_congr (decomposition n), Nat.card_sigma, Nat.cast_sum,
    ← Fin.sum_univ_eq_sum_range]
  apply sum_congr rfl
  intro i _
  rw [Nat.card_prod, Nat.cast_mul, tail_count]

end PolySeam

theorem OMA.solution : OMA.R_arxiv_2211_14909_R2.H1 := by
  dsimp only [OMA.R_arxiv_2211_14909_R2.H1]
  intro n
  rw [if_neg (Nat.succ_ne_zero n)]
  exact PolySeam.count n
