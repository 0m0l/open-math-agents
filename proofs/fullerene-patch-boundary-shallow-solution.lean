import OMAStatements.S_fullerene_patch_boundary_shallow_solution

namespace OMA.S_fullerene_patch_boundary_shallow_solution

open List

/- Elementary operations on ordered rims and oriented face cycles. -/

variable {α β : Type}

lemma counts {l m : List α} [BEq α] [LawfulBEq α] (h : l.Perm m) (x : α) :
    l.count x = m.count x := List.perm_iff_count.mp h x

lemma ndL {l m : List α} (h : (l ++ m).Nodup) : l.Nodup :=
  (List.nodup_append.mp h).1

lemma ndR {l m : List α} (h : (l ++ m).Nodup) : m.Nodup :=
  (List.nodup_append.mp h).2.1

lemma sep {l m : List α} (h : (l ++ m).Nodup) {a : α} (ha : a ∈ l) : a ∉ m :=
  fun hb => (List.nodup_append.mp h).2.2 a ha a hb rfl

lemma ndJoin {l m : List α} (a : l.Nodup) (b : m.Nodup)
    (c : ∀ x ∈ l, x ∉ m) : (l ++ m).Nodup := by
  refine List.nodup_append.mpr ⟨a,b,?_⟩
  intro x hx y hy e
  subst y
  exact c x hx hy

lemma onlyImage {l : List α} {g : α → β} {a b : α}
    (n : (l.map g).Nodup) (ha : a ∈ l) (hb : b ∈ l) (e : g a = g b) : a = b :=
  List.inj_on_of_nodup_map n ha hb e

lemma splitLength (l : List α) {a b : ℕ} (h : l.length = a+b) :
    ∃ u v, l = u ++ v ∧ u.length = a ∧ v.length = b := by
  refine ⟨l.take a,l.drop a,(take_append_drop a l).symm,?_,?_⟩
  · rw [length_take,h]
    omega
  · rw [length_drop,h]
    omega

@[simp] lemma names_nil : names [] = [] := rfl
@[simp] lemma names_cons (z : ℕ × Bool) (r : Rim) : names (z::r) = z.1 :: names r := rfl
@[simp] lemma names_cat (r t : Rim) : names (r++t) = names r ++ names t := map_append
@[simp] lemma names_len (r : Rim) : (names r).length = r.length := length_map _
@[simp] lemma code_nil : code [] = [] := rfl
@[simp] lemma code_cons (z : ℕ × Bool) (r : Rim) : code (z::r) = z.2 :: code r := rfl
@[simp] lemma code_cat (r t : Rim) : code (r++t) = code r ++ code t := map_append
@[simp] lemma code_len (r : Rim) : (code r).length = r.length := length_map _
@[simp] lemma ports_nil : ports [] = [] := rfl
@[simp] lemma ports_lo (x : ℕ) (r : Rim) : ports ((x,false)::r) = ports r := rfl
@[simp] lemma ports_hi (x : ℕ) (r : Rim) : ports ((x,true)::r) = x :: ports r := rfl
@[simp] lemma ports_cat (r t : Rim) : ports (r++t) = ports r ++ ports t := by
  simp [ports]

lemma ports_sub (r : Rim) : ports r ⊆ names r := by
  induction r with
  | nil => exact fun _ h => h
  | cons z r ih =>
    rcases z with ⟨x,b⟩
    cases b
    · exact fun _ h => mem_cons_of_mem _ (ih h)
    · intro y h
      exact mem_cons.mpr ((mem_cons.mp h).imp_right (fun hy => ih hy))

lemma ports_len (r : Rim) : (ports r).length = (code r).count true := by
  induction r with
  | nil => rfl
  | cons z r ih =>
    rcases z with ⟨x,b⟩
    cases b <;> simp [ih]

def tagged (b : Bool) (l : List ℕ) : Rim := l.map (fun x => (x,b))

@[simp] lemma names_tag (b : Bool) (l : List ℕ) : names (tagged b l) = l := by
  induction l with
  | nil => rfl
  | cons x l ih => exact congrArg (List.cons x) ih

@[simp] lemma code_tag (b : Bool) (l : List ℕ) : code (tagged b l) = replicate l.length b := by
  induction l with
  | nil => rfl
  | cons x l ih =>
    change b :: code (tagged b l) = _
    rw [ih,length_cons,replicate_succ]

@[simp] lemma ports_tag_low (l : List ℕ) : ports (tagged false l) = [] := by
  induction l with
  | nil => rfl
  | cons x l ih => exact ih

@[simp] lemma ports_tag_high (l : List ℕ) : ports (tagged true l) = l := by
  induction l with
  | nil => rfl
  | cons x l ih => exact congrArg (List.cons x) ih

@[simp] lemma tagged_len (b : Bool) (l : List ℕ) : (tagged b l).length = l.length :=
  length_map _

lemma cutCode {r : Rim} {s t : Word} (h : code r = s ++ t) :
    ∃ u v, r = u ++ v ∧ code u = s ∧ code v = t :=
  List.map_eq_append_iff.mp h

lemma unconsCode {r : Rim} {a : Bool} {s : Word} (h : code r = a::s) :
    ∃ x t, r = (x,a)::t ∧ code t = s := by
  obtain ⟨⟨x,b⟩,t,hr,hb,ht⟩ := List.map_eq_cons_iff.mp h
  change b = a at hb
  subst b
  exact ⟨x,t,hr,ht⟩

lemma tagCode {r : Rim} {a : Bool} {n : ℕ} (h : code r = replicate n a) :
    ∃ l, r = tagged a l ∧ l.length = n := by
  induction n generalizing r with
  | zero =>
    have hr : r = [] := by simpa [code] using h
    exact ⟨[],hr,rfl⟩
  | succ n ih =>
    rw [replicate_succ] at h
    obtain ⟨x,t,rfl,ht⟩ := unconsCode h
    obtain ⟨l,rfl,hl⟩ := ih ht
    exact ⟨x::l,rfl,by simp [hl]⟩

variable {x y z : ℕ} {l m u v i : List ℕ} {r t : Rim} {d : List Edge} {f : Faces}

@[simp] lemma along_len (x : ℕ) (l : List ℕ) (y : ℕ) :
    (along x l y).length = l.length + 1 := by
  induction l generalizing x <;> simp_all [along]

@[simp] lemma along_out (x : ℕ) (l : List ℕ) (y : ℕ) :
    (along x l y).map Prod.fst = x::l := by
  induction l generalizing x <;> simp_all [along]

@[simp] lemma along_in (x : ℕ) (l : List ℕ) (y : ℕ) :
    (along x l y).map Prod.snd = l ++ [y] := by
  induction l generalizing x <;> simp_all [along]

lemma along_cat (x : ℕ) (l : List ℕ) (y : ℕ) (m : List ℕ) (z : ℕ) :
    along x (l ++ y :: m) z = along x l y ++ along y m z := by
  induction l generalizing x <;> simp_all [along]

lemma along_flip (x : ℕ) (l : List ℕ) (y : ℕ) :
    along y l.reverse x = ((along x l y).map Prod.swap).reverse := by
  induction l generalizing x with
  | nil => rfl
  | cons a l ih =>
    rw [reverse_cons,along_cat,ih]
    simp [along]

lemma circuit_cut (x : ℕ) (l : List ℕ) (y : ℕ) (m : List ℕ) :
    circuit (x :: (l ++ y :: m)) = along x l y ++ along y m x :=
  along_cat x l y m x

@[simp] lemma circuit_out (l : List ℕ) : (circuit l).map Prod.fst = l := by
  cases l <;> simp [circuit]

lemma circuit_in (l : List ℕ) : ((circuit l).map Prod.snd).Perm l := by
  cases l with
  | nil => exact .refl _
  | cons x l =>
    rw [circuit,along_in]
    exact List.perm_append_comm (l₁ := l) (l₂ := [x])

@[simp] lemma circuit_len (l : List ℕ) : (circuit l).length = l.length := by
  cases l <;> simp [circuit]

lemma circuit_rot (l m : List ℕ) : (circuit (l ++ m)).Perm (circuit (m ++ l)) := by
  cases l with
  | nil => simp
  | cons x l =>
    cases m with
    | nil => simp
    | cons y m =>
      rw [cons_append,cons_append,circuit_cut,circuit_cut]
      exact List.perm_append_comm

lemma ends {e : Edge} (h : e ∈ circuit l) : e.1 ∈ l ∧ e.2 ∈ l := by
  constructor
  · have h' := mem_map_of_mem (f := Prod.fst) h
    rwa [circuit_out] at h'
  · exact (circuit_in l).mem_iff.mp (mem_map_of_mem (f := Prod.snd) h)

lemma outAt (h : x ∈ l) : ∃ y, (x,y) ∈ circuit l := by
  rw [← circuit_out l] at h
  obtain ⟨⟨a,b⟩,hab,ha⟩ := mem_map.mp h
  exact ⟨b,by simpa [← ha] using hab⟩

lemma inAt (h : x ∈ l) : ∃ y, (y,x) ∈ circuit l := by
  obtain ⟨⟨a,b⟩,hab,hb⟩ := mem_map.mp ((circuit_in l).mem_iff.mpr h)
  exact ⟨a,by simpa [← hb] using hab⟩

lemma outUnique {a b c : ℕ} (n : l.Nodup) (h : (a,b) ∈ circuit l)
    (k : (a,c) ∈ circuit l) : b = c := by
  have m : ((circuit l).map Prod.fst).Nodup := by rwa [circuit_out]
  exact congrArg Prod.snd (onlyImage m h k rfl)

lemma inUnique {a b c : ℕ} (n : l.Nodup) (h : (b,a) ∈ circuit l)
    (k : (c,a) ∈ circuit l) : b = c := by
  exact congrArg Prod.fst (onlyImage ((circuit_in l).symm.nodup n) h k rfl)

lemma frontEdge {a b : ℕ} (hl : l.Nodup) (sz : 2 ≤ l.length) (h : (a,b) ∈ circuit l) :
    ∃ t, l.Perm (a::b::t) ∧ (circuit l).Perm (circuit (a::b::t)) := by
  obtain ⟨q,s,rfl⟩ := List.mem_iff_append.mp (ends h).1
  have k := (circuit_rot q (a::s)).mem_iff.mp h
  have w := List.perm_append_comm (l₁ := q) (l₂ := a::s)
  have e := circuit_rot q (a::s)
  rw [cons_append] at k w e
  have hn := w.nodup hl
  cases ht : s++q with
  | nil =>
    rw [ht] at w
    have hlen := w.length_eq
    dsimp only at sz
    simp only [length_cons,length_nil] at hlen
    omega
  | cons x t =>
    rw [ht] at k w e hn
    have he : b=x := outUnique hn k (by simp [circuit,along])
    subst b
    exact ⟨t,w,e⟩

lemma circuit_ne (hl : l.Nodup) (sz : 2 ≤ l.length) {e : Edge} (h : e ∈ circuit l) :
    e.1 ≠ e.2 := by
  rcases e with ⟨a,b⟩
  obtain ⟨t,p,_⟩ := frontEdge hl sz h
  exact fun he => (nodup_cons.mp (p.nodup hl)).1 (mem_cons.mpr (.inl he))

lemma noBack (hl : l.Nodup) (sz : 3 ≤ l.length) {e : Edge} (h : e ∈ circuit l) :
    e.swap ∉ circuit l := by
  rcases e with ⟨a,b⟩
  obtain ⟨t,p,w⟩ := frontEdge hl (by omega) h
  intro hb
  cases t with
  | nil =>
    have hh := p.length_eq
    simp only [length_cons,length_nil] at hh
    omega
  | cons z t =>
    have h1 : (b,a) ∈ circuit (a::b::z::t) := w.mem_iff.mp hb
    have h2 : (b,z) ∈ circuit (a::b::z::t) := by simp [circuit,along]
    have eq := outUnique (p.nodup hl) h1 h2
    exact (nodup_cons.mp (p.nodup hl)).1 (by simp [eq])

lemma circSimple (hl : l.Nodup) (sz : 3 ≤ l.length) :
    (circuit l ++ (circuit l).map Prod.swap).Nodup := by
  have hd : (circuit l).Nodup :=
    List.Nodup.of_map Prod.fst (by rwa [circuit_out])
  refine ndJoin hd (hd.map (fun a b e => by simpa using congrArg Prod.swap e)) ?_
  intro e he hh
  obtain ⟨w,hw,rfl⟩ := mem_map.mp hh
  exact noBack hl sz hw he

def sameEnds (d : List Edge) (c : ℕ → ℕ) : Prop := ∀ e ∈ d, c e.1 = c e.2

lemma alongSame {c : ℕ → ℕ} (h : sameEnds (along x l y) c) :
    c x = c y ∧ ∀ z ∈ l, c z = c x := by
  induction l generalizing x with
  | nil => exact ⟨h (x,y) (by simp [along]),by simp⟩
  | cons a l ih =>
    have e : c x = c a := h (x,a) (by simp [along])
    obtain ⟨t,u⟩ := ih (x := a) (fun _ h' => h _ (mem_cons_of_mem _ h'))
    refine ⟨e.trans t,?_⟩
    intro z hz
    rcases mem_cons.mp hz with rfl|hz
    · exact e.symm
    · exact (u z hz).trans e.symm

lemma circSame {c : ℕ → ℕ} (h : sameEnds (circuit l) c) (hx : x ∈ l) (hy : y ∈ l) :
    c x = c y := by
  cases l with
  | nil => simp at hx
  | cons a l =>
    have t := (alongSame (x := a) (l := l) (y := a) h).2
    rcases mem_cons.mp hx with rfl|hx'
    · rcases mem_cons.mp hy with rfl|hy'
      · rfl
      · exact (t _ hy').symm
    · rcases mem_cons.mp hy with rfl|hy'
      · exact t _ hx'
      · exact (t _ hx').trans (t _ hy').symm

@[simp] lemma sides_nil : sides [] = [] := rfl
@[simp] lemma sides_cons (w : List ℕ) (f : Faces) : sides (w::f) = circuit w ++ sides f := rfl
@[simp] lemma sides_cat (f g : Faces) : sides (f++g) = sides f ++ sides g := by simp [sides]

lemma inSides {e : Edge} : e ∈ sides f ↔ ∃ l ∈ f, e ∈ circuit l := mem_flatMap

lemma Exposed.sub {g : Faces} (h : Exposed f) (hg : g ⊆ f) : Exposed g :=
  fun t ht => h t (fun _ hm => hg (ht hm))

lemma Exposed.add {u : List ℕ} (h : Exposed f) {e : Edge}
    (he : e ∈ circuit u) (hr : e.swap ∉ sides (u::f)) : Exposed (u::f) := by
  intro g hg ne
  by_cases t : u ∈ g
  · refine ⟨e,inSides.mpr ⟨u,t,he⟩,?_⟩
    intro h'
    obtain ⟨v,hv,hv'⟩ := inSides.mp h'
    exact hr (inSides.mpr ⟨v,hg hv,hv'⟩)
  · refine h g ?_ ne
    intro v hv
    exact (mem_cons.mp (hg hv)).resolve_left (fun e => t (e ▸ hv))

/- Rank inequality for a collection of faces. Removing an exposed edge
together with its face does not change any connected component. -/

structure SymDarts (d : List Edge) : Prop where
  nd : d.Nodup
  noLoop : ∀ e ∈ d, e.1 ≠ e.2
  rev : ∀ e ∈ d, e.swap ∈ d

lemma SymDarts.takePair (H : SymDarts d) {e : Edge} (he : e ∈ d) :
    ∃ w : List Edge, d.Perm (e :: e.swap :: w) ∧ SymDarts w := by
  have h1 := List.perm_cons_erase he
  have hne : e.swap ≠ e := fun h => H.noLoop e he (congrArg Prod.snd h)
  have h2 := List.perm_cons_erase ((mem_erase_of_ne hne).mpr (H.rev e he))
  let w := (d.erase e).erase e.swap
  have h : d.Perm (e :: e.swap :: w) := h1.trans (h2.cons e)
  have n := h.nodup H.nd
  have a := nodup_cons.mp n
  have b := nodup_cons.mp a.2
  have sub : w ⊆ d := fun _ hx => h.mem_iff.mpr (by simp [hx])
  refine ⟨w,h,⟨b.2,fun x hx => H.noLoop x (sub hx),?_⟩⟩
  intro x hx
  have hx' := h.mem_iff.mp (H.rev x (sub hx))
  simp only [mem_cons] at hx'
  rcases hx' with he'|he'|hs
  · have t : x = e.swap := by simpa using congrArg Prod.swap he'
    exact (b.1 (t ▸ hx)).elim
  · have t : x = e := by simpa using congrArg Prod.swap he'
    exact (a.1 (mem_cons_of_mem _ (t ▸ hx))).elim
  · exact hs

lemma mergeCount (c : ℕ → ℕ) (x y : ℕ) (v : List ℕ) :
    (v.map c).toFinset.card ≤
      (v.map (fun z => if c z = x then y else c z)).toFinset.card + 1 := by
  let b := fun z => if c z = x then y else c z
  have sub : (v.map c).toFinset ⊆ insert x (v.map b).toFinset := by
    intro u hu
    obtain ⟨z,hz,rfl⟩ := mem_map.mp (mem_toFinset.mp hu)
    by_cases e : c z = x
    · simp [e]
    · exact Finset.mem_insert_of_mem (mem_toFinset.mpr
        (mem_map.mpr ⟨z,hz,by simp [b,e]⟩))
  exact (Finset.card_le_card sub).trans (Finset.card_insert_le _ _)

def Tiles (f : Faces) : Prop :=
  ∀ l ∈ f, l.Nodup ∧ (l.length = 5 ∨ l.length = 6)

set_option maxHeartbeats 1400000 in
lemma colorRank (V : List ℕ) (nv : V.Nodup) (hD : SymDarts d)
    (hF : Tiles f) (ex : Exposed f) (s : sides f ⊆ d) (nd : (sides f).Nodup) :
    ∃ c : ℕ → ℕ, sameEnds d c ∧
      2 * (V.length + f.length) ≤ 2 * (V.map c).toFinset.card + d.length := by
  induction h : d.length using Nat.strong_induction_on generalizing d f with
  | h n ih =>
    by_cases hf : f = []
    · subst f
      by_cases hd : d = []
      · subst d
        exact ⟨id,by simp [sameEnds],by simp [List.toFinset_card_of_nodup nv]⟩
      obtain ⟨e,t,ht⟩ := exists_cons_of_ne_nil hd
      have he : e ∈ d := by simp [ht]
      obtain ⟨w,p,H⟩ := hD.takePair he
      have hp := p.length_eq
      simp only [length_cons] at hp
      obtain ⟨c,hc,q⟩ := ih w.length (by omega) (d := w) (f := []) H
        (by simp [Tiles]) (by intro g hg ne; exact (ne (by simpa using hg)).elim)
        (by simp) (by simp) rfl
      let b := fun z => if c z = c e.1 then c e.2 else c z
      refine ⟨b,?_,?_⟩
      · intro a ha
        have eq : b e.1 = b e.2 := by simp [b]
        rcases mem_cons.mp (p.mem_iff.mp ha) with rfl|hh
        · exact eq
        rcases mem_cons.mp hh with rfl|hh
        · exact eq.symm
        · simp [b,hc a hh]
      · have m : (V.map c).toFinset.card ≤ (V.map b).toFinset.card + 1 :=
          mergeCount c _ _ V
        omega
    obtain ⟨e,he,hr⟩ := ex f (fun _ hx => hx) hf
    obtain ⟨l,hl,hel⟩ := inSides.mp he
    obtain ⟨w,p,H⟩ := hD.takePair (s he)
    have hp := p.length_eq
    simp only [length_cons] at hp
    obtain ⟨u,t,hut⟩ := mem_iff_append.mp hl
    let g := u ++ t
    have pg : f.Perm (l :: g) := by rw [hut]; exact List.perm_middle
    have pf : (sides f).Perm (circuit l ++ sides g) := pg.flatMap_right circuit
    have sub : g ⊆ f := fun _ hx => pg.mem_iff.mpr (mem_cons_of_mem _ hx)
    have sg : sides g ⊆ w := by
      intro a ha
      have ht := pf.mem_iff.mpr (mem_append.mpr (.inr ha))
      rcases mem_cons.mp (p.mem_iff.mp (s ht)) with heq|hh
      · subst a
        exact (sep (pf.nodup nd) hel ha).elim
      rcases mem_cons.mp hh with heq|hh
      · subst a
        exact (hr ht).elim
      exact hh
    obtain ⟨c,hc,q⟩ := ih w.length (by omega) (d := w) (f := g) H
      (fun a ha => hF a (sub ha)) (ex.sub sub) sg (ndR (pf.nodup nd)) rfl
    have hn := (hF l hl).1
    have sz := (hF l hl).2
    have ec : c e.1 = c e.2 := by
      obtain ⟨z,pz,pd⟩ := frontEdge hn (by omega) (a := e.1) (b := e.2) hel
      have nt := pd.nodup (ndL (pf.nodup nd))
      change (e :: along e.2 z e.1).Nodup at nt
      apply Eq.symm
      refine (alongSame (x := e.2) (y := e.1) (l := z) (c := c) ?_).1
      intro a ha
      have hal := pd.mem_iff.mpr (mem_cons_of_mem _ ha)
      have hf' := pf.mem_iff.mpr (mem_append.mpr (.inl hal))
      apply hc
      rcases mem_cons.mp (p.mem_iff.mp (s hf')) with heq|hh
      · subst a
        exact ((nodup_cons.mp nt).1 ha).elim
      rcases mem_cons.mp hh with heq|hh
      · subst a
        exact (hr hf').elim
      exact hh
    refine ⟨c,?_,?_⟩
    · intro a ha
      rcases mem_cons.mp (p.mem_iff.mp ha) with rfl|hh
      · exact ec
      rcases mem_cons.mp hh with rfl|hh
      · exact ec.symm
      · exact hc a hh
    · have hg := pg.length_eq
      simp only [length_cons] at hg
      omega

/- Connectivity and cut vertices. A color propagates along each simple
facial cycle after omitting a prescribed point. -/

def passes (C : List Edge) (b : ℕ) (P : ℕ → Prop) : Prop :=
  ∀ e ∈ C, e.1 ≠ b → e.2 ≠ b → (P e.1 ↔ P e.2)

lemma passesPath {b : ℕ} {P : ℕ → Prop} (h : passes (along x l y) b P)
    (hx : x ≠ b) (hl : b ∉ l) :
    (∀ a ∈ l, P a ↔ P x) ∧ (y ≠ b → (P y ↔ P x)) := by
  induction l generalizing x with
  | nil =>
    exact ⟨by simp,fun hy => (h (x,y) (by simp [along]) hx hy).symm⟩
  | cons z l ih =>
    have hz : z ≠ b := fun e => hl (mem_cons.mpr (.inl e.symm))
    have e := (h (x,z) (by simp [along]) hx hz).symm
    obtain ⟨a,c⟩ := ih (x := z) (fun _ ha => h _ (mem_cons_of_mem _ ha)) hz
      (fun t => hl (mem_cons_of_mem _ t))
    refine ⟨?_,fun hy => (c hy).trans e⟩
    intro w hw
    rcases mem_cons.mp hw with rfl|hw
    · exact e
    · exact (a w hw).trans e

lemma passesCycle {b : ℕ} {P : ℕ → Prop} (n : l.Nodup) (h : passes (circuit l) b P)
    (hx : x ∈ l) (hy : y ∈ l) (nx : x ≠ b) (ny : y ≠ b) : P x ↔ P y := by
  by_cases hb : b ∈ l
  · obtain ⟨a,t,rfl⟩ := mem_iff_append.mp hb
    have p := List.perm_append_comm (l₁ := a) (l₂ := b::t)
    have q := circuit_rot a (b::t)
    rw [cons_append] at p q
    have u := (mem_cons.mp (p.mem_iff.mp hx)).resolve_left nx
    have v := (mem_cons.mp (p.mem_iff.mp hy)).resolve_left ny
    have nb := (nodup_cons.mp (p.nodup n)).1
    have g : passes (circuit (b::(t++a))) b P := fun e he => h e (q.mem_iff.mpr he)
    cases e : t++a with
    | nil => simp [e] at u
    | cons z l =>
      rw [e] at u v nb g
      have hz : z ≠ b := fun he => nb (mem_cons.mpr (.inl he.symm))
      have H := (passesPath (x := z) (l := l) (y := b) (b := b) (P := P)
        (fun w hw => g w (mem_cons_of_mem _ hw)) hz
        (fun t => nb (mem_cons_of_mem _ t))).1
      have k : ∀ w ∈ z::l, P w ↔ P z := by
        intro w hw
        rcases mem_cons.mp hw with rfl|hw
        · exact Iff.rfl
        · exact H w hw
      exact (k x u).trans (k y v).symm
  · cases l with
    | nil => simp at hx
    | cons z l =>
      have hz : z ≠ b := fun e => hb (mem_cons.mpr (.inl e.symm))
      have H := (passesPath (x := z) (l := l) (y := z) h hz
        (fun t => hb (mem_cons_of_mem _ t))).1
      have k : ∀ w ∈ z::l, P w ↔ P z := by
        intro w hw
        rcases mem_cons.mp hw with rfl|hw
        · exact Iff.rfl
        · exact H w hw
      exact (k x hx).trans (k y hy).symm

lemma transfer {C : List Edge} (T : Tiles f) (E : Exposed f)
    (inc : (sides f).Perm (C ++ d)) (rev : ∀ e ∈ d, e.swap ∈ d)
    {b : ℕ} {P : ℕ → Prop} (h : passes (C ++ d) b P)
    (bound : ∀ e ∈ C, (e.1 ≠ b → ¬P e.1) ∧ (e.2 ≠ b → ¬P e.2))
    {a : Edge} (ha : a ∈ C ++ d) (hn : a.1 ≠ b) : ¬P a.1 := by
  classical
  intro hp
  let mark := fun l : List ℕ => ∃ x ∈ l, x ≠ b ∧ P x
  let g := f.filter fun l => decide (mark l)
  have hg : ∀ l, l ∈ g ↔ l ∈ f ∧ mark l := by simp [g]
  obtain ⟨l,hl,hal⟩ := inSides.mp (inc.mem_iff.mpr ha)
  have ne : g ≠ [] := ne_nil_of_mem ((hg l).mpr ⟨hl,a.1,(ends hal).1,hn,hp⟩)
  obtain ⟨e,he,hu⟩ := E g (fun w hw => ((hg w).mp hw).1) ne
  obtain ⟨k,hk,hek⟩ := inSides.mp he
  obtain ⟨hkf,x,hx,nx,px⟩ := (hg k).mp hk
  have sub : circuit k ⊆ C ++ d :=
    fun _ hw => inc.mem_iff.mp (inSides.mpr ⟨k,hkf,hw⟩)
  have pass : passes (circuit k) b P := fun a' ha' => h a' (sub ha')
  have n := (T k hkf).1
  have sz := (T k hkf).2
  have eq := circuit_ne n (by omega) hek
  obtain ⟨w,hw,nw,pw⟩ : ∃ w, (w = e.1 ∨ w = e.2) ∧ w ≠ b ∧ P w := by
    by_cases t : e.1 = b
    · have t' : e.2 ≠ b := fun e' => eq (t.trans e'.symm)
      exact ⟨e.2,.inr rfl,t',(passesCycle n pass hx (ends hek).2 nx t').mp px⟩
    · exact ⟨e.1,.inl rfl,t,(passesCycle n pass hx (ends hek).1 nx t).mp px⟩
  rcases mem_append.mp (sub hek) with hC|hd
  · rcases hw with rfl|rfl
    · exact (bound e hC).1 nw pw
    · exact (bound e hC).2 nw pw
  obtain ⟨u,hum,hue⟩ := inSides.mp
    (inc.mem_iff.mpr (mem_append.mpr (.inr (rev _ hd))))
  have hwu : w ∈ u := by
    rcases hw with rfl|rfl
    · exact (ends hue).2
    · exact (ends hue).1
  exact hu (inSides.mpr ⟨u,(hg u).mpr ⟨hum,w,hwu,nw,pw⟩,hue⟩)

lemma MapOK.base (H : MapOK r i d f) : (names r).Nodup := ndL H.vertices

lemma MapOK.start (H : MapOK r i d f) {e : Edge} (he : e ∈ d) :
    e.1 ∈ names r ++ i := by
  have t := H.valence.mem_iff.mp (mem_map_of_mem (f := Prod.fst) he)
  simp only [mem_append] at t ⊢
  exact t.elim (fun w => w.elim (fun u => u.elim (fun v => .inl (ports_sub r v))
    Or.inr) Or.inr) Or.inr

lemma MapOK.cover (H : MapOK r i d f) (hx : x ∈ names r ++ i) :
    ∃ e ∈ circuit (names r) ++ d, e.1 = x := by
  rcases mem_append.mp hx with hx|hx
  · obtain ⟨y,h⟩ := outAt hx
    exact ⟨(x,y),mem_append.mpr (.inl h),rfl⟩
  · have t := H.valence.mem_iff.mpr (mem_append.mpr (.inr hx))
    obtain ⟨e,he,h'⟩ := mem_map.mp t
    exact ⟨e,mem_append.mpr (.inr he),h'⟩

lemma MapOK.edge (H : MapOK r i d f) {e : Edge}
    (he : e ∈ circuit (names r) ++ d) :
    e.1 ∈ names r ++ i ∧ e.2 ∈ names r ++ i ∧ e.1 ≠ e.2 := by
  rcases mem_append.mp he with he|he
  · exact ⟨mem_append.mpr (.inl (ends he).1),mem_append.mpr (.inl (ends he).2),
      circuit_ne H.base (by rw [names_len]; have := H.size; omega) he⟩
  · exact ⟨H.start he,H.start (H.reverse _ he),H.loopless _ he⟩

lemma MapOK.connectedOff (H : MapOK r i d f) {b : ℕ} {P : ℕ → Prop}
    (pass : passes (circuit (names r) ++ d) b P)
    (hx : x ∈ names r ++ i) (hy : y ∈ names r ++ i)
    (nx : x ≠ b) (ny : y ≠ b) (px : P x) : P y := by
  have initial : ∃ z ∈ names r, z ≠ b ∧ P z := by
    by_contra h
    obtain ⟨a,ha,rfl⟩ := H.cover hx
    refine transfer H.polygons H.dual H.incidence H.reverse pass ?_ ha nx px
    intro e he
    exact ⟨fun n p => h ⟨_,(ends he).1,n,p⟩,fun n p => h ⟨_,(ends he).2,n,p⟩⟩
  obtain ⟨z,hz,nz,pz⟩ := initial
  have all : ∀ w ∈ names r, w ≠ b → P w := fun w hw nw =>
    (passesCycle (P := P) (b := b) H.base
      (fun e he => pass _ (mem_append.mpr (.inl he))) hz hw nz nw).mp pz
  obtain ⟨a,ha,rfl⟩ := H.cover hy
  by_contra n
  refine transfer H.polygons H.dual H.incidence H.reverse (P := fun z => ¬P z) (b := b)
    (fun e he u v => not_congr (pass e he u v)) ?_ ha ny n
  intro e he
  exact ⟨fun t q => q (all _ (ends he).1 t),fun t q => q (all _ (ends he).2 t)⟩

lemma MapOK.noCut (H : MapOK r i d f) : NoCut (graph r i d) := by
  intro b u v
  let X := {w : Vertex r i | w ≠ b}
  let G := (graph r i d).induce X
  let P := fun x : ℕ => ∃ w : X, w.val.val = x ∧ G.Reachable u w
  have pp : passes (circuit (names r) ++ d) b.val P := by
    intro e he nx ny
    obtain ⟨a,t,h⟩ := H.edge he
    let x : X := ⟨⟨e.1,a⟩,fun eq => nx (congrArg Subtype.val eq)⟩
    let y : X := ⟨⟨e.2,t⟩,fun eq => ny (congrArg Subtype.val eq)⟩
    have adj : G.Adj x y := ⟨fun eq => h (congrArg Subtype.val eq),.inl he⟩
    constructor
    · rintro ⟨w,hw,p⟩
      have eq : w = x := Subtype.ext (Subtype.ext hw)
      subst w
      exact ⟨y,rfl,p.trans adj.reachable⟩
    · rintro ⟨w,hw,p⟩
      have eq : w = y := Subtype.ext (Subtype.ext hw)
      subst w
      exact ⟨x,rfl,p.trans adj.symm.reachable⟩
  obtain ⟨w,hw,h⟩ := H.connectedOff pp u.val.property v.val.property
    (fun eq => u.property (Subtype.ext eq)) (fun eq => v.property (Subtype.ext eq))
    ⟨u,rfl,SimpleGraph.Reachable.refl _⟩
  have eq : w = v := Subtype.ext (Subtype.ext hw)
  subst w
  exact h

/- The same accounting works before separating the two rims of a cut. -/

structure Sheet (C : List Edge) (p i : List ℕ) (d : List Edge) (f : Faces) : Prop where
  simple : (C ++ C.map Prod.swap ++ d).Nodup
  loopless : ∀ e ∈ d, e.1 ≠ e.2
  reverse : ∀ e ∈ d, e.swap ∈ d
  valence : (d.map Prod.fst).Perm (p ++ i ++ i ++ i)
  polygons : Tiles f
  incidence : (sides f).Perm (C ++ d)
  dual : Exposed f

variable {C K : List Edge} {p : List ℕ}

lemma MapOK.sheet (H : MapOK r i d f) : Sheet (circuit (names r)) (ports r) i d f :=
  ⟨H.simple,H.loopless,H.reverse,H.valence,H.polygons,H.incidence,H.dual⟩

lemma Sheet.close (H : Sheet (circuit (names r)) (ports r) i d f)
    (n : (names r ++ i).Nodup) (sz : 3 ≤ r.length)
    (e : 2*(i.length+f.length) = d.length+2) : MapOK r i d f :=
  ⟨sz,n,H.simple,H.loopless,H.reverse,H.valence,H.polygons,H.incidence,H.dual,e⟩

lemma Sheet.reorder {p' i' : List ℕ} {d' : List Edge}
    (H : Sheet C p i d f) (hc : C.Perm K) (hp : p.Perm p') (hi : i.Perm i')
    (hd : d.Perm d') : Sheet K p' i' d' f := by
  refine ⟨((hc.append (hc.map Prod.swap)).append hd).nodup H.simple,
    fun a ha => H.loopless a (hd.mem_iff.mpr ha),
    fun a ha => hd.mem_iff.mp (H.reverse a (hd.mem_iff.mpr ha)),
    (hd.symm.map Prod.fst).trans (H.valence.trans (((hp.append hi).append hi).append hi)),
    H.polygons,H.incidence.trans (hc.append hd),H.dual⟩

lemma MapOK.rot (H : MapOK (r++t) i d f) : MapOK (t++r) i d f := by
  have a := H.sheet
  rw [names_cat,ports_cat] at a
  have b := a.reorder (circuit_rot _ _) List.perm_append_comm (.refl _) (.refl _)
  rw [← names_cat,← ports_cat] at b
  refine b.close ?_ ?_ H.euler
  · have n := H.vertices
    rw [names_cat] at n ⊢
    exact (List.perm_append_comm.append_right _).nodup n
  · simpa [add_comm] using H.size

lemma Sheet.color (H : Sheet C p i d f) (hl : ∀ e ∈ C, e.1 ≠ e.2)
    (V : List ℕ) (nv : V.Nodup) :
    ∃ c : ℕ → ℕ, sameEnds (C++d) c ∧
      2*(V.length+f.length) ≤ 2*(V.map c).toFinset.card + 2*C.length + d.length := by
  have dd : SymDarts (C ++ C.map Prod.swap ++ d) := by
    refine ⟨H.simple,?_,?_⟩
    · intro e he
      simp only [mem_append] at he
      rcases he with (he|he)|he
      · exact hl _ he
      · obtain ⟨a,ha,rfl⟩ := mem_map.mp he
        exact (hl a ha).symm
      · exact H.loopless e he
    · intro e he
      simp only [mem_append] at he ⊢
      rcases he with (he|he)|he
      · exact .inl (.inr (mem_map_of_mem he))
      · obtain ⟨a,ha,rfl⟩ := mem_map.mp he
        exact .inl (.inl ha)
      · exact .inr (H.reverse _ he)
  have sub : C++d ⊆ C ++ C.map Prod.swap ++ d := by
    intro a h
    rcases mem_append.mp h with h|h <;> simp [h]
  have n : (C++d).Nodup := by
    apply ndJoin (ndL (ndL H.simple)) (ndR H.simple)
    exact fun _ hx => sep H.simple (mem_append.mpr (.inl hx))
  obtain ⟨c,hc,w⟩ := colorRank V nv dd H.polygons H.dual
    (fun a ha => sub (H.incidence.mem_iff.mp ha)) (H.incidence.symm.nodup n)
  simp only [length_append,length_map] at w
  exact ⟨c,(fun a ha => hc _ (sub ha)),by omega⟩

lemma Sheet.fewColors (H : Sheet C p i d f) {c : ℕ → ℕ} (hc : sameEnds (C++d) c)
    (t : ℕ) (h : ∀ e ∈ C, c e.1 = t) :
    (((C.map Prod.fst ++ i).map c).toFinset.card ≤ 1) := by
  have mono : ∀ x ∈ C.map Prod.fst ++ i, c x = t := by
    intro a ha
    rcases mem_append.mp ha with ha|ha
    · obtain ⟨e,he,rfl⟩ := mem_map.mp ha
      exact h _ he
    · have hin := H.valence.mem_iff.mpr (mem_append.mpr (.inr ha))
      obtain ⟨e,he,rfl⟩ := mem_map.mp hin
      by_contra bad
      refine transfer H.polygons H.dual H.incidence H.reverse (P := fun a => c a ≠ t)
        (b := e.1+1) (fun a h' _ _ => by dsimp only; rw [hc a h']) ?_
        (a := e) (mem_append.mpr (.inr he)) (by omega) bad
      intro a h'
      exact ⟨fun _ hn => hn (h _ h'),fun _ hn =>
        hn ((hc _ (mem_append.mpr (.inl h'))).symm.trans (h _ h'))⟩
  apply Finset.card_le_one.mpr
  intro a ha b hb
  obtain ⟨u,hu,rfl⟩ := mem_map.mp (mem_toFinset.mp ha)
  obtain ⟨v,hv,rfl⟩ := mem_map.mp (mem_toFinset.mp hb)
  exact (mono _ hu).trans (mono _ hv).symm

lemma Sheet.eulerLe (H : Sheet (circuit (names r)) (ports r) i d f)
    (n : (names r ++ i).Nodup) (sz : 3 ≤ r.length) :
    2*(i.length+f.length) ≤ d.length+2 := by
  have k : 3 ≤ (names r).length := by simpa using sz
  obtain ⟨c,hc,h⟩ := H.color (fun _ he => circuit_ne (ndL n) (by omega) he) _ n
  obtain ⟨z,hz⟩ := exists_mem_of_ne_nil (names r) (ne_nil_of_length_pos (by omega))
  have q := H.fewColors hc (c z) (fun a ha => circSame (c := c) (l := names r)
    (fun e he => hc e (mem_append.mpr (.inl he))) (ends ha).1 hz)
  rw [circuit_out] at q
  simp only [circuit_len,length_append] at h
  omega

def chooseFace (b : ℕ → Bool) (l : List ℕ) : Bool := b (l.headD 0)
def chooseEdge (b : ℕ → Bool) (e : Edge) : Bool := b e.1

lemma filterSides (b : ℕ → Bool)
    (h : ∀ e ∈ sides f, b e.1 = b e.2) :
    (sides f).filter (chooseEdge b) = sides (f.filter (chooseFace b)) := by
  induction f with
  | nil => rfl
  | cons l f ih =>
    have hf : ∀ e ∈ sides f, b e.1 = b e.2 :=
      fun e he => h e (mem_append.mpr (.inr he))
    have ht : ∀ e ∈ circuit l, chooseEdge b e = chooseFace b l := by
      intro e he
      have hm := (ends he).1
      have hd : l.headD 0 ∈ l := by
        cases l with
        | nil => simp at hm
        | cons x l => exact mem_cons_self
      let c := fun x => if b x then (1 : ℕ) else 0
      have hl : sameEnds (circuit l) c :=
        fun a ha => by simp [c,h _ (mem_append.mpr (.inl ha))]
      have q := circSame hl hm hd
      change b e.1 = b (l.headD 0)
      unfold c at q
      cases u : b e.1 <;> cases v : b (l.headD 0) <;> (try rfl) <;> simp only [u, v] at q <;> simp at q
    rw [sides_cons,filter_append,ih hf]
    by_cases hv : chooseFace b l = true
    · have hx : (circuit l).filter (chooseEdge b) = circuit l :=
        List.filter_eq_self.mpr (fun e he => (ht e he).trans hv)
      rw [filter_cons_of_pos hv,hx,sides_cons]
    · have hx : (circuit l).filter (chooseEdge b) = [] :=
        List.filter_eq_nil_iff.mpr fun e he h' => hv ((ht e he).symm.trans h')
      rw [filter_cons_of_neg hv,hx,nil_append]

lemma Sheet.restrict (H : Sheet (circuit (names r) ++ K) (ports r ++ p) i d f)
    (b : ℕ → Bool)
    (hc : ∀ e ∈ (circuit (names r) ++ K) ++ d, b e.1 = b e.2)
    (hy : ∀ x ∈ names r, b x = true)
    (hn : ∀ e ∈ K, b e.1 = false) (hp : ∀ x ∈ p, b x = false) :
    Sheet (circuit (names r)) (ports r) (i.filter b) (d.filter (chooseEdge b))
      (f.filter (chooseFace b)) := by
  have hc1 : (circuit (names r)).filter (chooseEdge b) = circuit (names r) :=
    List.filter_eq_self.mpr fun e he => hy _ (ends he).1
  have hc2 : K.filter (chooseEdge b) = [] :=
    List.filter_eq_nil_iff.mpr fun e he ht => Bool.false_ne_true ((hn e he).symm.trans ht)
  have hp1 : (ports r).filter b = ports r :=
    List.filter_eq_self.mpr fun e he => hy _ (ports_sub r he)
  have hp2 : p.filter b = [] :=
    List.filter_eq_nil_iff.mpr fun e he ht => Bool.false_ne_true ((hp e he).symm.trans ht)
  refine ⟨?_,fun _ he => H.loopless _ (mem_filter.mp he).1,?_,?_,
    fun _ he => H.polygons _ (mem_filter.mp he).1,?_,H.dual.sub filter_sublist.subset⟩
  · have ns := H.simple
    rw [map_append] at ns
    have sub : (circuit (names r) ++ (circuit (names r)).map Prod.swap ++
        d.filter (chooseEdge b)).Sublist
        ((circuit (names r) ++ K) ++ ((circuit (names r)).map Prod.swap ++ K.map Prod.swap) ++ d) :=
      ((List.sublist_append_left _ _).append (List.sublist_append_left _ _)).append filter_sublist
    exact sub.nodup ns
  · intro e he
    obtain ⟨hd,hb⟩ := mem_filter.mp he
    exact mem_filter.mpr ⟨H.reverse e hd,(hc e (mem_append.mpr (.inr hd))).symm.trans hb⟩
  · have w := H.valence.filter b
    rw [filter_map] at w
    simp only [filter_append,hp1,hp2,append_nil] at w
    exact w
  · have w := H.incidence.filter (chooseEdge b)
    rw [filterSides b (fun e he => hc _ (H.incidence.mem_iff.mp he))] at w
    simpa only [filter_append,hc1,hc2,append_nil] using w

lemma filterSum (l : List α) (b : α → Bool) :
    (l.filter b).length + (l.filter (fun x => !b x)).length = l.length := by
  simpa only [length_append] using (filter_append_perm b l).length_eq

set_option maxHeartbeats 1400000 in
lemma Sheet.split (H : Sheet (circuit (names r) ++ circuit (names t))
    (ports r ++ ports t) i d f)
    (nv : (names r ++ names t ++ i).Nodup) (sr : 3 ≤ r.length) (st : 3 ≤ t.length)
    (eul : 2*(i.length+f.length) = d.length+4) :
    ∃ a b j k u v, MapOK r a j u ∧ MapOK t b k v ∧ u.length+v.length=f.length := by
  have nr := ndL (ndL nv)
  have nt := ndR (ndL nv)
  have lr : 3 ≤ (names r).length := by simpa only [names_len] using sr
  have lt : 3 ≤ (names t).length := by simpa only [names_len] using st
  have loop : ∀ e ∈ circuit (names r) ++ circuit (names t), e.1 ≠ e.2 := by
    intro e he
    rcases mem_append.mp he with h|h
    · exact circuit_ne nr (by omega) h
    · exact circuit_ne nt (by omega) h
  obtain ⟨c,hc,hnum⟩ := H.color loop _ nv
  obtain ⟨x,hx⟩ := exists_mem_of_ne_nil (names r) (ne_nil_of_length_pos (by omega))
  obtain ⟨y,hy⟩ := exists_mem_of_ne_nil (names t) (ne_nil_of_length_pos (by omega))
  have left : ∀ a ∈ names r, c a = c x := fun a ha =>
    circSame (l := names r) (c := c)
      (fun e he => hc _ (mem_append.mpr (.inl (mem_append.mpr (.inl he))))) ha hx
  have right : ∀ a ∈ names t, c a = c y := fun a ha =>
    circSame (l := names t) (c := c)
      (fun e he => hc _ (mem_append.mpr (.inl (mem_append.mpr (.inr he))))) ha hy
  have diff : c x ≠ c y := by
    intro e
    have m := H.fewColors hc (c x) (by
      intro a ha
      rcases mem_append.mp ha with ha|ha
      · exact left _ (ends ha).1
      · exact (right _ (ends ha).1).trans e.symm)
    rw [map_append (f := Prod.fst),circuit_out,circuit_out] at m
    simp only [length_append,circuit_len] at hnum
    omega
  let b := fun a => decide (c a = c x)
  let bb := fun a => !b a
  have hL : ∀ a ∈ names r, b a = true := fun a ha => by simp [b,left _ ha]
  have hR : ∀ a ∈ names t, b a = false := fun a ha => by simp [b,right _ ha,diff.symm]
  have A := H.restrict b (fun e he => by simp [b,hc _ he]) hL
    (fun e he => hR _ (ends he).1) (fun a ha => hR _ (ports_sub t ha))
  have H' := H.reorder List.perm_append_comm List.perm_append_comm (.refl _) (.refl _)
  have B := H'.restrict bb (by
    intro e he
    have he' := (List.perm_append_comm.append_right d).mem_iff.mp he
    simp [bb,b,hc _ he'])
    (fun a ha => by simp [bb,hR a ha])
    (fun e he => by simp [bb,hL _ (ends he).1])
    (fun a ha => by simp [bb,hL _ (ports_sub r ha)])
  have av := ((List.sublist_append_left (names r) (names t)).append
    (filter_sublist (p := b) (l := i))).nodup nv
  have bv := ((List.sublist_append_right (names r) (names t)).append
    (filter_sublist (p := bb) (l := i))).nodup nv
  have ea := A.eulerLe av sr
  have eb := B.eulerLe bv st
  have wi : (i.filter b).length+(i.filter bb).length=i.length := filterSum i b
  have wd : (d.filter (chooseEdge b)).length+(d.filter (chooseEdge bb)).length=d.length :=
    filterSum d (chooseEdge b)
  have wf : (f.filter (chooseFace b)).length+(f.filter (chooseFace bb)).length=f.length :=
    filterSum f (chooseFace b)
  exact ⟨_,_,_,_,_,_,A.close av sr (by omega),B.close bv st (by omega),wf⟩

/- A seam consists of exposed darts A, a retained part T of the rim,
and a new part B. This calculus is shared by disks and pairs of disks. -/

def paired (C : List Edge) := C ++ C.map Prod.swap
def slots (p i : List ℕ) := p ++ i ++ i ++ i

@[simp] lemma swap_out (A : List Edge) :
    (A.map Prod.swap).map Prod.fst = A.map Prod.snd := by
  induction A with
  | nil => rfl
  | cons e A ih => exact congrArg (List.cons e.2) ih

lemma flipMem {e : Edge} {A : List Edge} : e ∈ A.map Prod.swap ↔ e.swap ∈ A := by
  constructor
  · intro h
    obtain ⟨z,hz,rfl⟩ := mem_map.mp h
    exact hz
  · exact fun h => mem_map.mpr ⟨_,h,rfl⟩

lemma paired_rev (A : List Edge) (e : Edge) (he : e ∈ paired A) : e.swap ∈ paired A := by
  rcases mem_append.mp he with h|h
  · exact mem_append.mpr (.inr (mem_map_of_mem h))
  · exact mem_append.mpr (.inl (flipMem.mp h))

structure Seam (C : List Edge) (p i : List ℕ) (K : List Edge) (q j : List ℕ)
    (A B T : List Edge) : Prop where
  oldRim : C.Perm (A ++ T)
  newRim : K.Perm (B ++ T)
  consumption : (slots p i).Perm (B.map Prod.fst ++ B.map Prod.snd ++ slots q j)

variable {A B T D : List Edge} {q j : List ℕ} {g : Faces}

lemma Seam.order (h : Seam C p i K q j A B T) (hd : d.Perm (paired B ++ D)) :
    (paired C ++ d).Perm (paired A ++ (paired K ++ D)) := by
  apply List.perm_iff_count.mpr
  intro e
  have a := counts h.oldRim e
  have b := counts h.newRim e
  have c := counts (h.oldRim.map Prod.swap) e
  have t := counts (h.newRim.map Prod.swap) e
  have w := counts hd e
  simp only [paired,map_append,count_append] at a b c t w ⊢
  omega

lemma Seam.balance (h : Seam C p i K q j A B T) (hd : d.Perm (paired B ++ D)) :
    (d.map Prod.fst).Perm (slots p i) ↔ (D.map Prod.fst).Perm (slots q j) := by
  have hp := hd.map Prod.fst
  rw [paired,map_append,map_append,swap_out] at hp
  exact ⟨fun w => (List.perm_append_left_iff _).mp
      (hp.symm.trans (w.trans h.consumption)),
    fun w => hp.trans ((w.append_left _).trans h.consumption.symm)⟩

lemma Seam.faces (h : Seam C p i K q j A B T) (hd : d.Perm (paired B ++ D))
    (hf : (sides f).Perm (A ++ B.map Prod.swap ++ sides g)) :
    (sides f).Perm (C++d) ↔ (sides g).Perm (K++D) := by
  simp only [List.perm_iff_count]
  have hx : ∀ e, (sides f).count e + (K++D).count e =
      (C++d).count e + (sides g).count e := by
    intro e
    have a := counts h.oldRim e
    have b := counts h.newRim e
    have t := counts hf e
    have w := counts hd e
    simp only [paired,count_append] at a b t w ⊢
    omega
  constructor <;> intro w e <;> have := w e <;> have := hx e <;> omega

lemma Sheet.remove (H : Sheet C p i d f) (h : Seam C p i K q j A B T)
    (hd : d.Perm (paired B ++ D)) (hf : (sides f).Perm (A ++ B.map Prod.swap ++ sides g))
    (sub : g ⊆ f) : Sheet K q j D g := by
  have ns := (h.order hd).nodup H.simple
  have nd := hd.nodup (ndR H.simple)
  have inc : D ⊆ d := fun _ he => hd.mem_iff.mpr (mem_append.mpr (.inr he))
  refine ⟨ndR ns,fun _ he => H.loopless _ (inc he),?_,
    (h.balance hd).mp H.valence,fun _ hl => H.polygons _ (sub hl),
    (h.faces hd hf).mp H.incidence,H.dual.sub sub⟩
  intro e he
  rcases mem_append.mp (hd.mem_iff.mp (H.reverse _ (inc he))) with w|w
  · exact (sep nd (paired_rev _ _ w) he).elim
  · exact w

lemma Sheet.add (H : Sheet K q j D g) (h : Seam C p i K q j A B T)
    (hd : d.Perm (paired B ++ D)) (hl : l.Nodup) (sz : l.length = 5 ∨ l.length = 6)
    (hf : (circuit l).Perm (A ++ B.map Prod.swap))
    (ha : A ≠ []) (loop : ∀ e ∈ B, e.1 ≠ e.2)
    (nd : (paired A ++ (paired K ++ D)).Nodup) : Sheet C p i d (l::g) := by
  have hs := (h.order hd).symm.nodup nd
  have he := (h.faces hd (f := l::g) (hf.append_right (sides g))).mpr H.incidence
  refine ⟨hs,?_,?_,(h.balance hd).mpr H.valence,?_,he,?_⟩
  · intro e hw
    rcases mem_append.mp (hd.mem_iff.mp hw) with t|t
    · rcases mem_append.mp t with v|v
      · exact loop _ v
      · exact (loop _ (flipMem.mp v)).symm
    · exact H.loopless _ t
  · intro e hw
    apply hd.mem_iff.mpr
    rcases mem_append.mp (hd.mem_iff.mp hw) with t|t
    · exact mem_append.mpr (.inl (paired_rev _ _ t))
    · exact mem_append.mpr (.inr (H.reverse _ t))
  · intro w hw
    rcases mem_cons.mp hw with rfl|v
    · exact ⟨hl,sz⟩
    · exact H.polygons _ v
  · obtain ⟨e,hw⟩ := exists_mem_of_ne_nil A ha
    have ec := h.oldRim.mem_iff.mpr (mem_append.mpr (.inl hw))
    have es : e.swap ∈ C.map Prod.swap := mem_map_of_mem ec
    apply H.dual.add (hf.mem_iff.mpr (mem_append.mpr (.inl hw)))
    intro k
    rcases mem_append.mp (he.mem_iff.mp k) with w|w
    · exact sep (ndL hs) w es
    · exact sep hs (mem_append.mpr (.inr es)) w

def oldArc (x : ℕ) (l : List ℕ) (y : ℕ) (r : Rim) : Rim :=
  (x,true) :: (tagged false l ++ (y,true) :: r)

def newArc (x : ℕ) (m : List ℕ) (y : ℕ) (r : Rim) : Rim :=
  (x,false) :: (tagged true m ++ (y,false) :: r)

def tile (x : ℕ) (l : List ℕ) (y : ℕ) (m : List ℕ) := x :: (l ++ y :: m.reverse)

@[simp] lemma oldNames (x l y r) : names (oldArc x l y r) = x :: (l ++ y :: names r) := by
  simp [oldArc]
@[simp] lemma newNames (x m y r) : names (newArc x m y r) = x :: (m ++ y :: names r) := by
  simp [newArc]
@[simp] lemma oldPorts (x l y r) : ports (oldArc x l y r) = x::y::ports r := by simp [oldArc]
@[simp] lemma newPorts (x m y r) : ports (newArc x m y r) = m++ports r := by simp [newArc]
@[simp] lemma oldLen (x l y r) : (oldArc x l y r).length = l.length+r.length+2 := by
  simp [oldArc] <;> omega
@[simp] lemma newLen (x m y r) : (newArc x m y r).length = m.length+r.length+2 := by
  simp [newArc] <;> omega
@[simp] lemma tileLen (x l y m) : (tile x l y m).length = l.length+m.length+2 := by
  simp [tile] <;> omega

lemma tileSides (x l y m) :
    (circuit (tile x l y m)).Perm (along x l y ++ (along x m y).map Prod.swap) := by
  rw [tile,circuit_cut,along_flip]
  exact (List.reverse_perm _).append_left _

lemma singleSeam (x l m y r j) :
    Seam (circuit (names (oldArc x l y r))) (ports (oldArc x l y r)) (m++j)
      (circuit (names (newArc x m y r))) (ports (newArc x m y r)) j
      (along x l y) (along x m y) (along y (names r) x) := by
  constructor
  · rw [oldNames,circuit_cut] <;> exact .refl _
  · rw [newNames,circuit_cut] <;> exact .refl _
  · rw [List.perm_iff_count]
    intro a
    simp only [slots,oldPorts,newPorts,along_out,along_in,count_append,count_cons,count_nil]
    omega

def joinRim (x : ℕ) (l : List ℕ) (y : ℕ) (r : Rim)
    (z : ℕ) (m : List ℕ) (w : ℕ) (t : Rim) : Rim :=
  oldArc x l y (r ++ oldArc z m w t)

def piece (x : ℕ) (r : Rim) (y : ℕ) : Rim := (x,false) :: (r ++ [(y,false)])

def twoTile (x : ℕ) (l : List ℕ) (y z : ℕ) (m : List ℕ) (w : ℕ) :=
  x :: (l ++ y :: z :: (m ++ [w]))

@[simp] lemma pieceNames (x r y) : names (piece x r y) = x::(names r ++ [y]) := by
  simp [piece]
@[simp] lemma piecePorts (x r y) : ports (piece x r y) = ports r := by simp [piece]
@[simp] lemma pieceLen (x r y) : (piece x r y).length = r.length+2 := by simp [piece]
@[simp] lemma joinNames (x l y r z m w t) :
    names (joinRim x l y r z m w t) =
      x :: (l ++ y :: (names r ++ z :: (m ++ w :: names t))) := by simp [joinRim]
@[simp] lemma joinLen (x l y r z m w t) : (joinRim x l y r z m w t).length =
    l.length+r.length+m.length+t.length+4 := by simp [joinRim] <;> omega
@[simp] lemma twoLen (x l y z m w) : (twoTile x l y z m w).length =
    l.length+m.length+4 := by simp [twoTile] <;> omega

lemma twoSides (x l y z m w) : (circuit (twoTile x l y z m w)).Perm
    (along x l y ++ along z m w ++ [(z,y),(x,w)].map Prod.swap) := by
  rw [twoTile,circuit_cut,along,along_cat]
  rw [List.perm_iff_count]
  intro a
  simp only [along,map_cons,map_nil,Prod.swap_prod_mk,count_append,count_cons,count_nil]
  omega

lemma doubleSeam (x l y r z m w t i) :
    Seam (circuit (names (joinRim x l y r z m w t))) (ports (joinRim x l y r z m w t)) i
      (circuit (names (piece y r z)) ++ circuit (names (piece w t x)))
      (ports (piece y r z) ++ ports (piece w t x)) i
      (along x l y ++ along z m w) [(z,y),(x,w)]
      (along y (names r) z ++ along w (names t) x) := by
  constructor
  · rw [joinNames,circuit_cut,along_cat,along_cat]
    rw [List.perm_iff_count]
    intro a
    simp only [count_append]
    omega
  · rw [pieceNames,pieceNames,circuit_cut,circuit_cut]
    rw [List.perm_iff_count]
    intro a
    simp only [along,count_append,count_cons,count_nil]
    omega
  · rw [List.perm_iff_count]
    intro a
    simp only [slots,joinRim,oldPorts,piecePorts,ports_cat,map_cons,map_nil,
      count_append,count_cons,count_nil]
    omega

/- Local tracing. At a port the two bounded sectors each use one
boundary edge. At a low vertex the next edge of the face is forced. -/

lemma ports_nd (h : (names r).Nodup) : (ports r).Nodup := by
  induction r with
  | nil => simp
  | cons z r ih =>
    obtain ⟨x,b⟩ := z
    obtain ⟨n,hn⟩ := nodup_cons.mp h
    cases b
    · exact ih hn
    · exact nodup_cons.mpr ⟨fun t => n (ports_sub r t),ih hn⟩

lemma MapOK.disj (H : MapOK r i d f) {a : Edge} (ha : a ∈ circuit (names r)) :
    a ∉ d := sep H.simple (mem_append.mpr (.inl ha))

lemma MapOK.uniq (H : MapOK r i d f) {a : Edge} (h : a ∈ d)
    (hb : a.1 ∈ names r) {w : Edge} (k : w ∈ d) (e : a.1 = w.1) : a = w := by
  have no := sep H.vertices hb
  have eq := counts H.valence a.1
  have le := List.nodup_iff_count.mp (ports_nd H.base) a.1
  simp only [count_append,count_eq_zero_of_not_mem no] at eq
  have one : (d.map Prod.fst).count a.1 ≤ 1 := by omega
  have pe := List.perm_cons_erase h
  by_contra ne
  have t := (mem_erase_of_ne (Ne.symm ne)).mpr k
  have pos : 0 < ((d.erase a).map Prod.fst).count a.1 :=
    count_pos_iff.mpr (mem_map.mpr ⟨w,t,e.symm⟩)
  rw [(pe.map Prod.fst).count_eq a.1,map_cons,count_cons_self] at one
  omega

lemma MapOK.port (H : MapOK r i d f) {x : ℕ} (b : x ∈ names r) :
    x ∈ ports r ↔ ∃ y, (x,y) ∈ d := by
  constructor
  · intro p
    have hz : x ∈ ports r ++ i ++ i ++ i := by simp [p]
    obtain ⟨⟨a,y⟩,h,e⟩ := mem_map.mp (H.valence.mem_iff.mpr hz)
    change a = x at e
    subst a
    exact ⟨y,h⟩
  · rintro ⟨y,h⟩
    have hz : x ∈ ports r ++ i ++ i ++ i := H.valence.mem_iff.mp
      (mem_map.mpr ⟨(x,y),h,rfl⟩)
    simpa [sep H.vertices b] using hz

lemma Sheet.sidesND (H : Sheet C p i d f) : (sides f).Nodup := by
  apply H.incidence.symm.nodup
  exact ndJoin (ndL (ndL H.simple)) (ndR H.simple)
    (fun _ he => sep H.simple (mem_append.mpr (.inl he)))

lemma uniqueTile (n : (sides f).Nodup) {a : Edge} (hl : l ∈ f) (hm : m ∈ f)
    (ea : a ∈ circuit l) (eb : a ∈ circuit m) : l=m := by
  induction f with
  | nil => simp at hl
  | cons k f ih =>
    rw [sides_cons] at n
    rcases mem_cons.mp hl with rfl|hl' <;> rcases mem_cons.mp hm with rfl|hm'
    · rfl
    · exact (sep n ea (inSides.mpr ⟨_,hm',eb⟩)).elim
    · exact (sep n eb (inSides.mpr ⟨_,hl',ea⟩)).elim
    · exact ih (ndR n) hl' hm'

lemma MapOK.locate (H : MapOK r i d f) (hl : l ∈ f) {e : Edge}
    (h : e ∈ circuit l) : e ∈ circuit (names r) ∨ e ∈ d :=
  mem_append.mp (H.incidence.mem_iff.mp (inSides.mpr ⟨_,hl,h⟩))

lemma MapOK.noTwo (H : MapOK r i d f) (hl : l ∈ f) (b : x ∈ names r)
    (a : (y,x) ∈ circuit l) (c : (x,z) ∈ circuit l)
    (u : (y,x) ∈ d) (v : (x,z) ∈ d) : False := by
  have eq : (x,y) = (x,z) := H.uniq (H.reverse _ u) b v rfl
  have n := H.polygons l hl
  have c' : (x,y) ∈ circuit l := eq.symm ▸ c
  exact noBack n.1 (by rcases n.2 with h|h <;> omega) a c'

lemma MapOK.turn (H : MapOK r i d f) (hl : l ∈ f) (b : x ∈ ports r)
    (a : (y,x) ∈ circuit l) (c : (x,z) ∈ circuit l)
    (u : (y,x) ∈ circuit (names r)) (v : (x,z) ∈ circuit (names r)) : False := by
  have hx := ports_sub r b
  obtain ⟨t,ht⟩ := (H.port hx).mp b
  obtain ⟨m,hm,hmt⟩ := inSides.mp (H.incidence.mem_iff.mpr (mem_append.mpr (.inr ht)))
  obtain ⟨s,hs⟩ := inAt (x := x) (l := m) (ends hmt).1
  rcases H.locate hm hs with h'|h'
  · have eq := inUnique H.base u h'
    subst s
    have em := uniqueTile H.sheet.sidesND hl hm a hs
    subst m
    have et := outUnique (H.polygons _ hl).1 c hmt
    subst t
    exact H.disj v ht
  · exact H.noTwo hm hx hs hmt h' ht

set_option maxHeartbeats 1000000 in
lemma MapOK.noSingle (H : MapOK r i d f) : (ports r).length ≠ 1 := by
  intro h
  obtain ⟨x,t,e⟩ := exists_of_length_succ (n := 0) (ports r) h
  have ht : t = [] := by rw [e,length_cons] at h; exact length_eq_zero_iff.mp (by omega)
  subst t
  have p : x ∈ ports r := by simp [e]
  obtain ⟨y,hy⟩ := (H.port (ports_sub _ p)).mp p
  have hd := H.reverse _ hy
  -- All internal darts based on boundary vertices start at x.
  have st : ∀ a ∈ d, a.1 = x ∨ a.1 ∈ i := by
    intro a ha
    have k := H.valence.mem_iff.mp (mem_map_of_mem (f := Prod.fst) ha)
    simp only [e,mem_append,mem_cons,not_mem_nil,or_false] at k
    tauto
  obtain ⟨l,hl,he⟩ := inSides.mp (H.incidence.mem_iff.mpr (mem_append.mpr (.inr hy)))
  obtain ⟨n,sz⟩ := H.polygons l hl
  obtain ⟨s,hp,hq⟩ := frontEdge n (by omega) he
  have nr := hp.nodup n
  have hx := (nodup_cons.mp nr).1
  have nb : ∀ z ∈ y::s, z ∉ names r := by
    have hh : ∀ a ∈ along y s x, a ∈ circuit (names r) ∨ a ∈ d :=
      fun a ha => H.locate hl (hq.mem_iff.mpr (mem_cons_of_mem _ ha))
    have ny : y ∈ i := (st _ hd).resolve_left
      (fun e' => H.loopless _ hy (Eq.symm e'))
    have aux : ∀ (t : List ℕ) (w : ℕ), w ∈ i → x ∉ w::t →
        (∀ a ∈ along w t x, a ∈ circuit (names r) ∨ a ∈ d) → ∀ z ∈ w::t, z ∉ names r := by
      intro t
      induction t with
      | nil =>
        intro w hw _ _ z hz
        have hz' : z=w := by simpa using hz
        subst z
        exact fun e' => sep H.vertices e' hw
      | cons v t ih =>
        intro w hw hn hh' z hz
        have nn : w ∉ names r := fun e' => sep H.vertices e' hw
        have ad : (w,v) ∈ d :=
          (hh' _ (by simp [along])).resolve_left (fun e' => nn (ends e').1)
        have vi : v ∈ i := (st _ (H.reverse _ ad)).resolve_left
          (fun eq => hn (by simp [← eq]))
        rcases mem_cons.mp hz with rfl|hz
        · exact nn
        · exact ih v vi (fun t => hn (mem_cons_of_mem _ t))
            (fun a ha => hh' a (mem_cons_of_mem _ ha)) z hz
    exact aux s y ny hx hh
  obtain ⟨z,hz⟩ := inAt (x := x) (l := x::y::s) (by simp)
  have nz : z ≠ x := circuit_ne nr (by have := hp.length_eq; omega) hz
  have nh := nb z ((mem_cons.mp (ends hz).1).resolve_left nz)
  rcases H.locate hl (hq.mem_iff.mpr hz) with h'|h'
  · exact nh (ends h').1
  · exact H.noTwo hl (ports_sub _ p) (hq.mem_iff.mpr hz) he h' hy

lemma follow {k : List ℕ} (n : (x::k).Nodup) (a0 : (x::l).Nodup) (hz : z ∉ l)
    (s : along x l y ⊆ along x k z) :
    (∃ t, k = l ++ y::t) ∨ (y=z ∧ k=l) := by
  induction l generalizing x k with
  | nil =>
    have a := s (show (x,y) ∈ along x [] y by simp [along])
    cases k with
    | nil =>
      have eq : y=z := by simpa [along] using a
      exact .inr ⟨eq,rfl⟩
    | cons v k =>
      have t : ((along x (v::k) z).map Prod.fst).Nodup := by rwa [along_out]
      have eq : (x,y) = (x,v) := onlyImage t a (by simp [along]) rfl
      have e : y=v := congrArg Prod.snd eq
      exact .inl ⟨k,by simp [e]⟩
  | cons u l ih =>
    have a := s (show (x,u) ∈ along x (u::l) y by simp [along])
    cases k with
    | nil =>
      have eq : u=z := by simpa [along] using a
      exact (hz (mem_cons.mpr (.inl eq.symm))).elim
    | cons v k =>
      have t : ((along x (v::k) z).map Prod.fst).Nodup := by rwa [along_out]
      have eq : (x,u) = (x,v) := onlyImage t a (by simp [along]) rfl
      have e : u=v := congrArg Prod.snd eq
      subst v
      have nn := nodup_cons.mp n
      have sub : along u l y ⊆ along u k z := by
        intro a ha
        have h := s (mem_cons_of_mem (x,u) ha)
        rcases mem_cons.mp h with he|he
        · have hm := mem_map_of_mem (f := Prod.fst) ha
          rw [along_out,he] at hm
          exact ((nodup_cons.mp a0).1 hm).elim
        · exact he
      rcases ih nn.2 (nodup_cons.mp a0).2 (fun e => hz (mem_cons_of_mem _ e)) sub with ⟨t',rfl⟩|⟨e,rfl⟩
      · exact .inl ⟨t',rfl⟩
      · exact .inr ⟨e,rfl⟩

lemma MapOK.trace (H : MapOK r i d f) {l : List ℕ}
    (s : along x l y ⊆ circuit (names r))
    (lo : ∀ a ∈ l, a ∉ ports r) :
    ∃ w ∈ f, along x l y ⊆ circuit w := by
  induction l generalizing x with
  | nil =>
    have h := s (show (x,y) ∈ along x [] y by simp [along])
    obtain ⟨w,hw,he⟩ := inSides.mp (H.incidence.mem_iff.mpr (mem_append.mpr (.inl h)))
    exact ⟨w,hw,by simpa [along] using he⟩
  | cons a l ih =>
    obtain ⟨w,hw,sub⟩ := ih (x := a) (fun _ h => s (mem_cons_of_mem _ h))
      (fun _ h => lo _ (mem_cons_of_mem _ h))
    have hxa := s (show (x,a) ∈ along x (a::l) y by simp [along])
    have aw : a ∈ w := by
      have hm : a ∈ (along a l y).map Prod.fst := by simp
      obtain ⟨e,he,eq⟩ := mem_map.mp hm
      exact eq ▸ (ends (sub he)).1
    obtain ⟨z,hz⟩ := inAt aw
    have hr : (z,a) ∈ circuit (names r) := by
      rcases H.locate hw hz with hv|hv
      · exact hv
      · exact (lo a (by simp) ((H.port (ends hxa).2).mpr ⟨z,H.reverse _ hv⟩)).elim
    have eq := inUnique H.base hxa hr
    subst z
    refine ⟨w,hw,?_⟩
    intro e he
    rcases mem_cons.mp he with ee|ee
    · subst e
      exact hz
    · exact sub ee

lemma MapOK.emptyPorts (H : MapOK r i d f) (h : ports r = []) :
    r.length = 5 ∨ r.length = 6 := by
  have n := H.base
  have k : 3 ≤ (names r).length := by rw [names_len]; exact H.size
  generalize ht : names r = t at n k
  cases t with
  | nil => simp at k
  | cons x l =>
    have sub : along x l x ⊆ circuit (names r) := by
      rw [ht,circuit] <;> exact fun _ hh => hh
    obtain ⟨w,hw,hs⟩ := H.trace sub (by simp [h])
    obtain ⟨hn,sz⟩ := H.polygons w hw
    have hx : x ∈ w := by
      obtain ⟨y,hy⟩ := outAt (x := x) (l := x::l) (by simp)
      exact (ends (hs hy)).1
    obtain ⟨a,b,hb⟩ := mem_iff_append.mp hx
    have u : w.Perm (x::(b++a)) := by rw [hb]; exact List.perm_append_comm
    have v : (circuit w).Perm (along x (b++a) x) := by rw [hb]; exact circuit_rot _ _
    have nt := u.nodup hn
    have eq := follow nt n (nodup_cons.mp n).1
      (show along x l x ⊆ along x (b++a) x from fun _ hh => v.mem_iff.mp (hs hh))
    have hw' := u.length_eq
    have hr := names_len r
    rw [ht] at hr
    rcases eq with ⟨t,e⟩|⟨_,e⟩
    · exact ((nodup_cons.mp nt).1 (by simp [e])).elim
    · rw [e] at hw'
      omega

structure Contact (x : ℕ) (l : List ℕ) (y : ℕ) (m : List ℕ)
    (f g : Faces) : Prop where
  nd : (tile x l y m).Nodup
  sz : (tile x l y m).length = 5 ∨ (tile x l y m).length = 6
  sub : g ⊆ f
  len : f.length = g.length + 1
  inc : (sides f).Perm (circuit (tile x l y m) ++ sides g)
  actual : ∃ a ∈ f, (circuit a).Perm (circuit (tile x l y m))

lemma MapOK.contact (H : MapOK (oldArc x l y r) i d f) : ∃ m g, Contact x l y m f g := by
  have hn := H.base
  rw [oldNames] at hn
  have low : ∀ a ∈ l, a ∉ ports (oldArc x l y r) := by
    intro a ha
    have ne : x ≠ a := fun e => (nodup_cons.mp hn).1 (mem_append.mpr (.inl (e.symm ▸ ha)))
    have no := sep (nodup_cons.mp hn).2 ha
    simp only [oldPorts,mem_cons]
    rintro (rfl|rfl|hp)
    · exact ne rfl
    · exact no (by simp)
    · exact no (mem_cons_of_mem _ (ports_sub r hp))
  have arcsub : along x l y ⊆ circuit (names (oldArc x l y r)) := by
    rw [oldNames,circuit_cut]
    exact (sublist_append_left _ _).subset
  obtain ⟨a,ha,hs⟩ := H.trace arcsub low
  obtain ⟨na,sa⟩ := H.polygons a ha
  have hx : x ∈ a := by
    have h' : x ∈ (along x l y).map Prod.fst := by simp
    obtain ⟨e,he,t⟩ := mem_map.mp h'
    exact t ▸ (ends (hs he)).1
  obtain ⟨u,v,hu⟩ := mem_iff_append.mp hx
  have p : a.Perm (x::(v++u)) := by rw [hu]; exact List.perm_append_comm
  have k : (circuit a).Perm (along x (v++u) x) := by rw [hu]; exact circuit_rot _ _
  have s : along x l y ⊆ along x (v++u) x := fun _ t => k.mem_iff.mp (hs t)
  have nx : (x::l).Nodup := ndL (l := x::l) (m := y::names r) hn
  rcases follow (p.nodup na) nx (nodup_cons.mp nx).1 s with ⟨b,hb⟩|⟨e,_⟩
  · have pe : a.Perm (tile x l y b.reverse) := by simpa only [tile,reverse_reverse,← hb] using p
    have pk : (circuit a).Perm (circuit (tile x l y b.reverse)) := by
      simpa only [tile,reverse_reverse,← hb,circuit] using k
    have pf := List.perm_cons_erase ha
    have eq := pf.length_eq
    rw [length_cons] at eq
    refine ⟨b.reverse,f.erase a,pe.nodup na,?_,erase_subset,eq,?_,a,ha,pk⟩
    · rw [← pe.length_eq]
      exact sa
    · exact (pf.flatMap_right circuit).trans (pk.append_right _)
  · exact ((nodup_cons.mp hn).1 (by simp [e])).elim

lemma alongEnds {a : Edge} (h : a ∈ along x l y) :
    a.1 ∈ x::l ∧ a.2 ∈ l++[y] := by
  have u := mem_map_of_mem (f := Prod.fst) h
  have v := mem_map_of_mem (f := Prod.snd) h
  rw [along_out] at u
  rw [along_in] at v
  exact ⟨u,v⟩

lemma alongStart (x l y) : ∃ b, (x,b) ∈ along x l y := by
  cases l with
  | nil => exact ⟨y,by simp [along]⟩
  | cons a t => exact ⟨a,by simp [along]⟩

lemma alongEnd (x l y) : ∃ b, (b,y) ∈ along x l y := by
  have h : y ∈ (along x l y).map Prod.snd := by simp
  obtain ⟨⟨a,b⟩,ha,hb⟩ := mem_map.mp h
  change b = y at hb
  subst b
  exact ⟨a,ha⟩

lemma Contact.firstLast (Z : Contact x l y m f g) (H : MapOK (oldArc x l y r) i d f) :
    (∀ a, (y,a) ∈ along y m.reverse x → (y,a) ∈ d) ∧
    (∀ a, (a,x) ∈ along y m.reverse x → (a,x) ∈ d) := by
  obtain ⟨w,hw,hc⟩ := Z.actual
  have ht : (circuit w).Perm (along x l y ++ along y m.reverse x) := by
    rw [tile,circuit_cut] at hc
    exact hc
  have hb : along x l y ⊆ circuit (names (oldArc x l y r)) := by
    rw [oldNames,circuit_cut]
    exact (sublist_append_left _ _).subset
  constructor
  · intro a ha
    obtain ⟨b,hb'⟩ := alongEnd x l y
    have he := ht.mem_iff.mpr (mem_append.mpr (.inr ha))
    exact (H.locate hw he).resolve_left
      (H.turn hw (by simp) (ht.mem_iff.mpr (mem_append.mpr (.inl hb'))) he (hb hb'))
  · intro a ha
    obtain ⟨b,hb'⟩ := alongStart x l y
    have he := ht.mem_iff.mpr (mem_append.mpr (.inr ha))
    exact (H.locate hw he).resolve_left fun hh =>
      H.turn hw (by simp) he (ht.mem_iff.mpr (mem_append.mpr (.inl hb'))) hh (hb hb')

lemma Contact.inside (Z : Contact x l y m f g) (H : MapOK (oldArc x l y r) i d f)
    (s : along y m.reverse x ⊆ d) : m ⊆ i := by
  obtain ⟨w,hw,hc⟩ := Z.actual
  rw [tile,circuit_cut] at hc
  intro a ha
  have start : a ∈ (along y m.reverse x).map Prod.fst := by rw [along_out]; simp [ha]
  have stop : a ∈ (along y m.reverse x).map Prod.snd := by rw [along_in]; simp [ha]
  obtain ⟨⟨u,v⟩,he,eq⟩ := mem_map.mp start
  obtain ⟨⟨b,c⟩,hk,ec⟩ := mem_map.mp stop
  change u = a at eq
  change c = a at ec
  subst u c
  rcases mem_append.mp (H.start (s he)) with h|h
  · exact (H.noTwo hw h (hc.mem_iff.mpr (mem_append.mpr (.inr hk)))
      (hc.mem_iff.mpr (mem_append.mpr (.inr he))) (s hk) (s he)).elim
  · exact h

lemma peelList {u v : List α} (n : u.Nodup) (s : u ⊆ v) :
    ∃ w, v.Perm (u++w) := by
  classical
  induction u generalizing v with
  | nil => exact ⟨v,.refl _⟩
  | cons a u ih =>
    obtain ⟨no,nu⟩ := nodup_cons.mp n
    have p := List.perm_cons_erase (s (mem_cons_self (a := a) (l := u)))
    have h : u ⊆ v.erase a := by
      intro x hx
      have ne : x ≠ a := fun e => no (e ▸ hx)
      exact (mem_erase_of_ne ne).mpr (s (mem_cons_of_mem _ hx))
    obtain ⟨w,hw⟩ := ih nu h
    exact ⟨w,p.trans (hw.cons _)⟩

lemma pairedTile (h : (tile x l y m).Nodup) (sz : 3 ≤ (tile x l y m).length) :
    (paired (along x m y)).Nodup := by
  have u := tileSides x l y m
  have t := (u.append (u.map Prod.swap)).nodup (circSimple h sz)
  rw [map_append,map_map,Prod.swap_swap_eq,map_id] at t
  have s := ((sublist_append_right _ _).append (sublist_append_right _ _)).nodup t
  exact nodup_append_comm.mp s

lemma Contact.single (Z : Contact x l y m f g) (H : MapOK (oldArc x l y r) i d f)
    (s : along y m.reverse x ⊆ d) :
    ∃ j D, MapOK (newArc x m y r) j D g := by
  have sz := Z.sz
  have pm := pairedTile Z.nd (by omega)
  have sd : paired (along x m y) ⊆ d := by
    rw [along_flip] at s
    intro e h
    rcases mem_append.mp h with h|h
    · exact H.reverse _ (s (mem_reverse.mpr (mem_map_of_mem h)))
    · exact s (mem_reverse.mpr h)
  obtain ⟨D,hd⟩ := peelList pm sd
  have hn := Z.nd
  rw [tile] at hn
  have nm : m.Nodup := List.nodup_reverse.mp
    (nodup_cons.mp (ndR (nodup_cons.mp hn).2)).2
  obtain ⟨j,hj⟩ := peelList nm (Z.inside H s)
  have sheet := H.sheet.reorder (.refl _) (.refl _) hj (.refl _)
  have sh := sheet.remove (singleSeam x l m y r j) hd
    (Z.inc.trans ((tileSides _ _ _ _).append_right _)) Z.sub
  have he := H.euler
  have hp := hd.length_eq
  have hi := hj.length_eq
  have hg := Z.len
  simp only [paired,length_append,length_map,along_len] at hp hi
  have nk := ((List.Perm.refl _).append hj).nodup H.vertices
  rw [oldNames] at nk
  refine ⟨j, D, sh.close ?_ ?_ (by omega)⟩
  · have eq : ((x::(l ++ y::names r)) ++ (m ++ j)).Perm
        (l ++ (names (newArc x m y r) ++ j)) := by
      rw [List.perm_iff_count]
      intro a
      simp only [newNames,count_cons,count_append]
      omega
    exact ndR (eq.nodup nk)
  · have hnd := ndL sh.simple
    rw [newNames,circuit_cut] at hnd
    rw [newLen]
    by_contra h
    have hm : m=[] := length_eq_zero_iff.mp (by omega)
    have hr : r=[] := length_eq_zero_iff.mp (by omega)
    subst m r
    simp [along,List.nodup_cons] at hnd

lemma pairedPart {a b : List Edge} (h : l.Nodup) (sz : 3 ≤ l.length)
    (p : (circuit l).Perm (a ++ b.map Prod.swap)) : (paired b).Nodup := by
  have t := (p.append (p.map Prod.swap)).nodup (circSimple h sz)
  rw [map_append,map_map,Prod.swap_swap_eq,map_id] at t
  exact nodup_append_comm.mp
    (((sublist_append_right _ _).append (sublist_append_right _ _)).nodup t)

lemma pieceMin {w : ℕ} (h : (paired (circuit (names (piece x r w)))).Nodup) :
    3 ≤ (piece x r w).length := by
  rw [pieceLen]
  cases r with
  | nil => simp [piece,paired,circuit,along] at h
  | cons => simp <;> omega

set_option maxHeartbeats 1500000 in
lemma doubleCut {w : ℕ} (H : MapOK (joinRim x l y r z m w t) i d f)
    (hn : (twoTile x l y z m w).Nodup)
    (sz : (twoTile x l y z m w).length = 5 ∨ (twoTile x l y z m w).length = 6)
    (hy : (y,z) ∈ d) (hw : (w,x) ∈ d)
    (inc : (sides f).Perm (circuit (twoTile x l y z m w) ++ sides g)) (su : g ⊆ f)
    (e : f.length = g.length+1) :
    ∃ a b j k U V, MapOK (piece y r z) a j U ∧ MapOK (piece w t x) b k V ∧
      U.length + V.length = g.length := by
  have hB := pairedPart hn (by omega) (twoSides _ _ _ _ _ _)
  have sd : paired [(z,y),(x,w)] ⊆ d := by
    intro e he
    simp only [paired,map_cons,map_nil,cons_append,nil_append,mem_cons,not_mem_nil,
      or_false] at he
    rcases he with rfl|rfl|rfl|rfl
    · exact H.reverse _ hy
    · exact H.reverse _ hw
    · exact hy
    · exact hw
  obtain ⟨D,hd⟩ := peelList hB sd
  have a := H.sheet.remove (doubleSeam _ _ _ _ _ _ _ _ _) hd
    (inc.trans ((twoSides _ _ _ _ _ _).append_right _)) su
  have hd' := hd.length_eq
  have he := H.euler
  have ns := ndL a.simple
  rw [map_append] at ns
  have ha := pieceMin (((sublist_append_left _ _).append (sublist_append_left _ _)).nodup ns)
  have hb := pieceMin (((sublist_append_right _ _).append (sublist_append_right _ _)).nodup ns)
  have perm : (names (joinRim x l y r z m w t) ++ i).Perm
      ((l++m) ++ (names (piece y r z) ++ names (piece w t x) ++ i)) := by
    rw [List.perm_iff_count]
    intro p
    simp only [joinNames,pieceNames,count_append,count_cons,count_nil]
    omega
  have nv := ndR (perm.nodup H.vertices)
  change d.length = ([(z,y),(x,w),(y,z),(w,x)] ++ D).length at hd'
  simp only [length_append,length_cons,length_nil] at hd'
  exact a.split nv ha hb (by omega)

def apart (s : Word) := ∀ a b : Word, s ≠ a ++ true :: true :: b

lemma findConsecutive {a b : ℕ} (nd : (y::names r).Nodup) (h : (a,b) ∈ along y (names r) x)
    (hy : a ≠ y) (hx : b ≠ x) :
    ∃ s t : Rim, ∃ i j, r = s ++ (a,i) :: (b,j) :: t := by
  induction r generalizing y with
  | nil =>
    have eq : (a,b) = (y,x) := by simpa only [names_nil,along,mem_singleton] using h
    exact (hy (congrArg Prod.fst eq)).elim
  | cons z r ih =>
    rcases z with ⟨z,u⟩
    rw [names_cons,along] at h
    rcases mem_cons.mp h with e|e
    · exact (hy (congrArg Prod.fst e)).elim
    by_cases ha : a=z
    · subst z
      cases r with
      | nil =>
        have eq : (a,b) = (a,x) := by simpa only [names_nil,along,mem_singleton] using e
        exact (hx (congrArg Prod.snd eq)).elim
      | cons v r =>
        obtain ⟨w,j⟩ := v
        rw [names_cons,along] at e
        rcases mem_cons.mp e with e|e
        · have eq : b=w := congrArg Prod.snd e
          subst w
          exact ⟨[],r,u,j,rfl⟩
        · have hm := (alongEnds e).1
          exact ((nodup_cons.mp (nodup_cons.mp nd).2).1 hm).elim
    · obtain ⟨s,t,i,j,h⟩ := ih (nodup_cons.mp nd).2 e ha
      exact ⟨(z,u)::s,t,i,j,congrArg (List.cons _) h⟩

lemma findTriple {a b c : ℕ} (nd : (y::names r).Nodup)
    (h : (a,b) ∈ along y (names r) x) (h' : (b,c) ∈ along y (names r) x)
    (hy : a ≠ y) (hx : b ≠ x) (hx' : c ≠ x) :
    ∃ s t : Rim, ∃ i j k, r = s ++ (a,i) :: (b,j) :: (c,k) :: t := by
  obtain ⟨s,t,i,j,hr⟩ := findConsecutive nd h hy hx
  subst r
  have hu : ((along y (names (s ++ (a,i) :: (b,j) :: t)) x).map Prod.fst).Nodup :=
    by rwa [along_out]
  cases t with
  | nil =>
    have e : (b,x) ∈ along y (names (s ++ [(a,i),(b,j)])) x := by
      rw [names_cat,names_cons,names_cons,names_nil,along_cat]
      simp [along]
    exact (hx' (congrArg Prod.snd (onlyImage hu h' e rfl))).elim
  | cons z t =>
    rcases z with ⟨w,k⟩
    have e : (b,w) ∈ along y (names (s ++ (a,i) :: (b,j) :: (w,k) :: t)) x := by
      rw [names_cat,names_cons,names_cons,names_cons,along_cat]
      simp [along]
    have eq : c=w := congrArg Prod.snd (onlyImage hu h' e rfl)
    subst w
    exact ⟨s,t,i,j,k,rfl⟩

lemma portLabel {a : ℕ} {b : Bool} (nd : (names r).Nodup) (ha : (a,b) ∈ r) :
    a ∈ ports r ↔ b = true := by
  have pp : a ∈ ports r ↔ (a,true) ∈ r := by
    constructor
    · intro h
      obtain ⟨⟨x,b⟩,hm,hh⟩ := mem_flatMap.mp h
      cases b
      · simp at hh
      · have e : a=x := by simpa using hh
        subst x
        exact hm
    · intro h
      exact mem_flatMap.mpr ⟨(a,true),h,by simp⟩
  rw [pp]
  exact ⟨fun h => congrArg Prod.snd (onlyImage nd ha h rfl),fun e => e ▸ ha⟩

lemma oldMem {a : ℕ × Bool} (h : a ∈ r) (x l y) : a ∈ oldArc x l y r := by
  simp [oldArc,h]

lemma midEdge {a b : ℕ} {k : List ℕ}
    (H : MapOK (oldArc x l y r) i d f) (Z : Contact x l y m f g)
    (e : m.reverse = k) (ha : a ∈ k)
    (h : (a,b) ∈ circuit (names (oldArc x l y r))) :
    (a,b) ∈ along y (names r) x := by
  have n := Z.nd
  rw [tile,e] at n
  rw [oldNames,circuit_cut] at h
  rcases mem_append.mp h with h|h
  · have h' : ((x::l) ++ y::k).Nodup := n
    exact (sep h' (alongEnds h).1 (mem_cons_of_mem _ ha)).elim
  · exact h

lemma oldTailND (H : MapOK (oldArc x l y r) i d f) : (y::names r).Nodup := by
  have n := H.base
  rw [oldNames] at n
  exact ndR (nodup_cons.mp n).2

lemma forbidHH {a b : ℕ} (H : MapOK (oldArc x l y r) i d f)
    (alt : apart (code r)) (he : (a,b) ∈ along y (names r) x) (na : a≠y) (nb : b≠x)
    (pa : ∃ w, (a,w) ∈ d) (pb : ∃ w, (b,w) ∈ d) : False := by
  obtain ⟨s,t,u,v,rfl⟩ := findConsecutive (oldTailND H) he na nb
  have ha := oldMem (show (a,u) ∈ s ++ (a,u)::(b,v)::t by simp) x l y
  have hb := oldMem (show (b,v) ∈ s ++ (a,u)::(b,v)::t by simp) x l y
  have eu := (portLabel H.base ha).mp
    ((H.port (mem_map.mpr ⟨_,ha,rfl⟩)).mpr pa)
  have ev := (portLabel H.base hb).mp
    ((H.port (mem_map.mpr ⟨_,hb,rfl⟩)).mpr pb)
  subst u v
  exact alt (code s) (code t) (by simp)

def OtherArc (r : Rim) (x y : ℕ) (m : List ℕ) (d : List Edge) (n : ℕ) : Prop :=
  ∃ s t : Rim, ∃ z w k, r = s ++ oldArc z k w t ∧ m.reverse = z::(k++[w]) ∧
    (y,z) ∈ d ∧ (w,x) ∈ d ∧ n+k.length = 2

set_option maxHeartbeats 2200000 in
lemma Contact.analyze (Z : Contact x l y m f g) (H : MapOK (oldArc x l y r) i d f)
    (hl : 2 ≤ l.length ∨ l.length = 1 ∧ apart (code r)) :
    along y m.reverse x ⊆ d ∨ OtherArc r x y m d l.length := by
  have hsz := Z.sz
  simp only [tileLen] at hsz
  have sz : m.reverse.length ≤ 3 := by rw [length_reverse]; omega
  obtain ⟨first,last⟩ := Z.firstLast H
  obtain ⟨F,hF,pF⟩ := Z.actual
  rw [tile,circuit_cut] at pF
  have n := Z.nd
  rw [tile] at n
  have n' := nodup_cons.mp n
  have ny := nodup_cons.mp (ndR n'.2)
  have nx : x ∉ m.reverse := fun hx => n'.1 (mem_append.mpr (.inr (mem_cons_of_mem _ hx)))
  have sub : along y m.reverse x ⊆ circuit F := fun _ hv =>
    pF.mem_iff.mpr (mem_append.mpr (.inr hv))
  have ne := ny.1
  generalize e : m.reverse = k at first last sub ne nx sz ⊢
  have len : k.length = m.length := by rw [← e,length_reverse]
  cases k with
  | nil =>
    left
    have t := first x (by simp [along])
    simpa [along] using t
  | cons a k =>
    have fy := first a (by simp [along])
    have na : a≠y := fun h => ne (by simp [h])
    cases k with
    | nil =>
      left
      have t := last a (by simp [along])
      simpa [along] using And.intro fy t
    | cons b k =>
      have nb : b≠x := fun h => nx (by simp [h])
      have ab := sub (show (a,b) ∈ along y (a::b::k) x by simp [along])
      have mab : (a,b) ∈ d ∨ (a,b) ∈ along y (names r) x := by
        rcases H.locate hF ab with a'|a'
        · exact .inr (midEdge H Z e (by simp) a')
        · exact .inl a'
      cases k with
      | nil =>
        have bx := last b (by simp [along])
        rcases mab with h|h
        · left
          simp [along,fy,h,bx]
        right
        have l2 : l.length = 2 := by
          rcases hl with h'|h'
          · simp only [length_cons,length_nil] at len
            omega
          · exact (forbidHH H h'.2 h na nb ⟨y,H.reverse _ fy⟩ ⟨x,bx⟩).elim
        obtain ⟨u,v,i',j',hr⟩ := findConsecutive (oldTailND H) h na nb
        subst r
        have ha := oldMem (show (a,i') ∈ u ++ (a,i')::(b,j')::v by simp) x l y
        have hb := oldMem (show (b,j') ∈ u ++ (a,i')::(b,j')::v by simp) x l y
        have ia := (portLabel H.base ha).mp
          ((H.port (mem_map.mpr ⟨_,ha,rfl⟩)).mpr ⟨y,H.reverse _ fy⟩)
        have jb := (portLabel H.base hb).mp
          ((H.port (mem_map.mpr ⟨_,hb,rfl⟩)).mpr ⟨x,bx⟩)
        subst i' j'
        exact ⟨u,v,a,b,[],rfl,e,fy,bx,by simp [l2]⟩
      | cons c k =>
        have nk : k=[] := by
          simp only [length_cons] at sz
          exact length_eq_zero_iff.mp (by omega)
        subst k
        simp only [length_cons,length_nil] at len
        have alt := (hl.resolve_left (by omega)).2
        have nb' : b≠y := fun h => ne (by simp [h])
        have nc : c≠x := fun h => nx (by simp [h])
        have cx := last c (by simp [along])
        have bc := sub (show (b,c) ∈ along y [a,b,c] x by simp [along])
        have mbc : (b,c) ∈ d ∨ (b,c) ∈ along y (names r) x := by
          rcases H.locate hF bc with v|v
          · exact .inr (midEdge H Z e (by simp) v)
          · exact .inl v
        rcases mab with a'|a' <;> rcases mbc with b'|b'
        · left; simp [along,fy,a',b',cx]
        · exact (forbidHH H alt b' nb' nc ⟨a,H.reverse _ a'⟩ ⟨x,cx⟩).elim
        · exact (forbidHH H alt a' na nb ⟨y,H.reverse _ fy⟩ ⟨c,b'⟩).elim
        right
        obtain ⟨u,v,i',j',k',hr⟩ := findTriple (oldTailND H) a' b' na nb nc
        have occ : along y (names r) x ⊆ circuit (names (oldArc x l y r)) := by
          rw [oldNames,circuit_cut]
          exact (sublist_append_right _ _).subset
        subst r
        have ha := oldMem
          (show (a,i') ∈ u ++ (a,i')::(b,j')::(c,k')::v by simp) x l y
        have hb := oldMem
          (show (b,j') ∈ u ++ (a,i')::(b,j')::(c,k')::v by simp) x l y
        have hc := oldMem
          (show (c,k') ∈ u ++ (a,i')::(b,j')::(c,k')::v by simp) x l y
        have ia := (portLabel H.base ha).mp
          ((H.port (mem_map.mpr ⟨_,ha,rfl⟩)).mpr ⟨y,H.reverse _ fy⟩)
        have kc := (portLabel H.base hc).mp
          ((H.port (mem_map.mpr ⟨_,hc,rfl⟩)).mpr ⟨x,cx⟩)
        have jb : j'=false := by
          cases j'
          · rfl
          · exact (H.turn hF ((portLabel H.base hb).mpr rfl) ab bc (occ a') (occ b')).elim
        subst i' j' k'
        exact ⟨u,v,a,c,[b],rfl,e,fy,cx,by simp <;> omega⟩

/- Interface of the deletion lemmas to cyclic words. -/

def tw (s : Word) := s.count false
def th (s : Word) := s.count true

@[simp] lemma twNil : tw [] = 0 := rfl
@[simp] lemma thNil : th [] = 0 := rfl
@[simp] lemma tw2 (s : Word) : tw (false::s) = tw s + 1 := count_cons_self
@[simp] lemma th2 (s : Word) : th (false::s) = th s :=
  count_cons_of_ne (a := true) (b := false) (by decide)
@[simp] lemma tw3 (s : Word) : tw (true::s) = tw s :=
  count_cons_of_ne (a := false) (b := true) (by decide)
@[simp] lemma th3 (s : Word) : th (true::s) = th s + 1 := count_cons_self
@[simp] lemma twCat (s t : Word) : tw (s++t) = tw s + tw t := count_append
@[simp] lemma thCat (s t : Word) : th (s++t) = th s + th t := count_append
@[simp] lemma twLo (n : ℕ) : tw (replicate n false) = n := by
  induction n <;> simp_all [replicate_succ]
@[simp] lemma thLo (n : ℕ) : th (replicate n false) = 0 := by
  induction n <;> simp_all [replicate_succ]
@[simp] lemma twHi (n : ℕ) : tw (replicate n true) = 0 := by
  induction n <;> simp_all [replicate_succ]
@[simp] lemma thHi (n : ℕ) : th (replicate n true) = n := by
  induction n <;> simp_all [replicate_succ]

lemma letters (s : Word) : s.length = tw s + th s := by
  induction s with
  | nil => rfl
  | cons a s ih => cases a <;> simp <;> omega

def Wit (s : Word) (k : ℕ) : Prop :=
  ∃ r i d f, code r = s ∧ MapOK r i d f ∧ f.length = k

def gap (a : ℕ) (s : Word) : Word := true :: (replicate a false ++ true :: s)
def hollow (b : ℕ) (s : Word) : Word := false :: (replicate b true ++ false :: s)
def closeWord (s : Word) : Word := false :: (s ++ [false])

@[simp] lemma codeOld (x l y r) : code (oldArc x l y r) = gap l.length (code r) := by
  simp [oldArc,gap]
@[simp] lemma codeNew (x m y r) : code (newArc x m y r) = hollow m.length (code r) := by
  simp [newArc,hollow]
@[simp] lemma codePiece (x r y) : code (piece x r y) = closeWord (code r) := by
  simp [piece,closeWord]

variable {s a b : Word} {n k : ℕ}

lemma Wit.rot (h : Wit (a++b) n) : Wit (b++a) n := by
  obtain ⟨r,i,d,f,u,hf,e⟩ := h
  obtain ⟨x,y,rfl,hx,hy⟩ := cutCode u
  exact ⟨y++x,i,d,f,by rw [code_cat,hy,hx],hf.rot,e⟩

lemma Wit.size (h : Wit s n) : 3 ≤ s.length := by
  obtain ⟨r,i,d,f,rfl,H,_⟩ := h
  rw [code_len]
  exact H.size

lemma Wit.notOne (h : Wit s n) : th s ≠ 1 := by
  obtain ⟨r,i,d,f,rfl,H,_⟩ := h
  simpa only [th,ports_len] using H.noSingle

lemma Wit.noThrees (h : Wit s n) (a : th s = 0) : s.length = 5 ∨ s.length = 6 := by
  obtain ⟨r,i,d,f,rfl,H,_⟩ := h
  rw [code_len]
  exact H.emptyPorts (length_eq_zero_iff.mp (by rw [ports_len]; exact a))

lemma sideBound (h : Tiles f) : (sides f).length ≤ 6*f.length := by
  induction f with
  | nil => simp
  | cons l f ih =>
    have w := (h l (by simp)).2
    have u := ih (fun k hk => h k (mem_cons_of_mem _ hk))
    rw [sides_cons,length_append,circuit_len,length_cons]
    omega

lemma Wit.curvature (h : Wit s n) : tw s ≤ th s + 6 := by
  obtain ⟨r,i,d,f,rfl,H,_⟩ := h
  have w := letters (code r)
  have a := H.valence.length_eq
  have b := H.incidence.length_eq
  have c := sideBound H.polygons
  have e := H.euler
  simp only [length_map,length_append,circuit_len,names_len,code_len,ports_len] at a b w
  unfold th at *
  omega

lemma oldOfCode {h : ℕ} (e : code r = gap h s) :
    ∃ x l y t, r = oldArc x l y t ∧ l.length = h ∧ code t = s := by
  obtain ⟨x,u,rfl,he⟩ := unconsCode e
  obtain ⟨z,v,rfl,hz,hv⟩ := cutCode he
  obtain ⟨l,rfl,hl⟩ := tagCode hz
  obtain ⟨y,t,rfl,ht⟩ := unconsCode hv
  exact ⟨x,l,y,t,rfl,hl,ht⟩

lemma Wit.peel {h : ℕ} (W : Wit (gap h s) n)
    (Hh : 2 ≤ h ∨ h=1 ∧ apart s) :
    (∃ m j, (h+m = 3 ∨ h+m = 4) ∧ n = j+1 ∧ Wit (hollow m s) j) ∨
    (∃ a b m u v, s = a ++ gap m b ∧ h+m = 2 ∧ n = u+v+1 ∧
      Wit (closeWord a) u ∧ Wit (closeWord b) v) := by
  obtain ⟨r,i,d,f,hr,H,rfl⟩ := W
  obtain ⟨x,l,y,t,rfl,rfl,rfl⟩ := oldOfCode hr
  obtain ⟨m,g,Z⟩ := H.contact
  rcases Z.analyze H Hh with one | ⟨u,v,z,w,k,rfl,ek,hy,hw,hh⟩
  · obtain ⟨j,D,hj⟩ := Z.single H one
    have sz := Z.sz
    simp only [tileLen] at sz
    exact .inl ⟨m.length,g.length,by omega,Z.len,
      _,_,_,_,codeNew x m y t,hj,rfl⟩
  · have ht : tile x l y m = twoTile x l y z k w := by rw [tile,ek] <;> rfl
    have nd := Z.nd
    have sz := Z.sz
    have inc := Z.inc
    rw [ht] at nd sz inc
    obtain ⟨a,b,j,D,F,G,ha,hb,hg⟩ := doubleCut
      (r := u) (t := v) (m := k) H nd sz hy hw inc Z.sub Z.len
    exact .inr ⟨code u,code v,k.length,F.length,G.length,by simp,hh,
      by rw [hg]; exact Z.len,⟨_,_,_,_,codePiece _ _ _,ha,rfl⟩,
      ⟨_,_,_,_,codePiece _ _ _,hb,rfl⟩⟩

/- Restoring an outside polygon. -/

lemma pairedCat {U R S : List Edge} (p : U.Perm (R++S)) :
    (paired U).Perm (paired R ++ paired S) := by
  have q := p.append (p.map Prod.swap)
  rw [map_append] at q
  refine q.trans ?_
  rw [List.perm_iff_count]
  intro a
  simp only [paired,count_append]
  omega

lemma pairedFlip (U : List Edge) : (paired (U.map Prod.swap)).Perm (paired U) := by
  rw [paired,map_map,Prod.swap_swap_eq,map_id]
  exact List.perm_append_comm

lemma Seam.fresh (h : Seam C p i K q j A B T)
    (H : Sheet K q j D g) (nC : (paired C).Nodup) (nl : (paired A ++ paired B).Nodup)
    (fresh : ∀ e ∈ A, e ∉ D) :
    (paired A ++ (paired K ++ D)).Nodup := by
  have hC := (pairedCat h.oldRim).nodup nC
  have hK := pairedCat h.newRim
  apply ndJoin (ndL hC) H.simple
  intro e he hm
  rcases mem_append.mp hm with hm|hm
  · rcases mem_append.mp (hK.mem_iff.mp hm) with hm|hm
    · exact sep nl he hm
    · exact sep hC he hm
  · rcases mem_append.mp he with he|he
    · exact fresh e he hm
    · exact fresh e.swap (flipMem.mp he) (H.reverse _ hm)

lemma tileND (n : (names (oldArc x l y r) ++ (m++i)).Nodup) :
    (tile x l y m).Nodup := by
  have p : (names (oldArc x l y r) ++ (m++i)).Perm (tile x l y m ++ (names r ++ i)) := by
    rw [List.perm_iff_count]
    intro a
    have z := counts (reverse_perm m) a
    simp only [oldNames,tile,count_cons,count_append]
    omega
  exact ndL (p.nodup n)

lemma MapOK.restore (H : MapOK (newArc x m y r) i d f)
    (n : (names (oldArc x l y r) ++ (m++i)).Nodup)
    (sz : 3 ≤ (oldArc x l y r).length) (h : l.length+m.length=3 ∨ l.length+m.length=4) :
    MapOK (oldArc x l y r) (m++i) (paired (along x m y) ++ d) (tile x l y m :: f) := by
  have a := singleSeam x l m y r i
  have nt := tileND n
  have st : (tile x l y m).length=5 ∨ (tile x l y m).length=6 := by rw [tileLen]; omega
  have ct := circSimple nt (by omega)
  have p := (pairedCat (tileSides x l y m)).trans
    ((pairedFlip (along x m y)).append_left _)
  have fa : ∀ e ∈ along x l y, e ∉ d := by
    intro e he hd
    have u := H.valence.mem_iff.mp (mem_map_of_mem (f := Prod.fst) hd)
    rw [newPorts] at u
    have w := (alongEnds he).1
    rw [oldNames] at n
    have w' : e.1 ∈ x::(l ++ y::names r) := by
      rcases mem_cons.mp w with w|w <;> simp [w]
    have no := sep n w'
    have nt' : e.1 ∉ names r := by
      have n' : ((x::l) ++ y::names r).Nodup := ndL n
      exact fun e' => sep n' w (mem_cons_of_mem _ e')
    have hnp : e.1 ∉ ports r := fun hx => nt' (ports_sub r hx)
    simp only [mem_append] at no u
    tauto
  have simpD := a.fresh H.sheet (circSimple (ndL n) (by rw [names_len]; exact sz)) (p.nodup ct) fa
  have loop : ∀ e ∈ along x m y, e.1 ≠ e.2 := by
    intro e he
    apply circuit_ne H.base (by rw [names_len]; have := H.size; omega)
    rw [newNames,circuit_cut]
    exact mem_append.mpr (.inl he)
  have ne : along x l y ≠ [] := ne_nil_of_length_pos (by simp)
  have K := H.sheet.add a (.refl _) nt st (tileSides _ _ _ _) ne loop simpD
  refine K.close n sz ?_
  have eq := H.euler
  simp only [length_append,paired,length_map,along_len,length_cons]
  omega

lemma MapOK.both (H : MapOK r i d f) {e : Edge}
    (he : e ∈ paired (circuit (names r)) ++ d) :
    e.1 ∈ names r ++ i ∧ e.2 ∈ names r ++ i := by
  rcases mem_append.mp he with h|h
  · rcases mem_append.mp h with h|h
    · exact ⟨mem_append.mpr (.inl (ends h).1),mem_append.mpr (.inl (ends h).2)⟩
    · exact ⟨mem_append.mpr (.inl (ends (flipMem.mp h)).2),
        mem_append.mpr (.inl (ends (flipMem.mp h)).1)⟩
  · exact ⟨H.start h,H.start (H.reverse _ h)⟩

lemma Exposed.join (a : Exposed f) (b : Exposed g)
    (dis : ∀ e ∈ sides f, e.swap ∉ sides g) : Exposed (f++g) := by
  intro t ht ne
  let u := t.filter (fun l => decide (l ∈ f))
  have hu : ∀ l, l ∈ u ↔ l ∈ t ∧ l ∈ f := by simp [u]
  by_cases nu : u = []
  · refine b t ?_ ne
    intro l hl
    rcases mem_append.mp (ht hl) with h|h
    · exact (ne_nil_of_mem ((hu l).mpr ⟨hl,h⟩) nu).elim
    · exact h
  obtain ⟨e,he,hn⟩ := a u (fun l h => ((hu l).mp h).2) nu
  obtain ⟨l,hl,el⟩ := inSides.mp he
  obtain ⟨lt,lf⟩ := (hu l).mp hl
  refine ⟨e,inSides.mpr ⟨l,lt,el⟩,?_⟩
  intro hm
  obtain ⟨k,hk,ek⟩ := inSides.mp hm
  rcases mem_append.mp (ht hk) with h|h
  · exact hn (inSides.mpr ⟨k,(hu k).mpr ⟨hk,h⟩,ek⟩)
  · exact dis e (inSides.mpr ⟨l,lf,el⟩) (inSides.mpr ⟨k,h,ek⟩)

lemma MapOK.joinSheet (H : MapOK r i d f) (J : MapOK t j D g)
    (n : ((names r ++ i) ++ (names t ++ j)).Nodup) :
    Sheet (circuit (names r) ++ circuit (names t))
      (ports r ++ ports t) (i++j) (d++D) (f++g) := by
  constructor
  · have nd : ((paired (circuit (names r)) ++ d) ++
        (paired (circuit (names t)) ++ D)).Nodup :=
      ndJoin H.simple J.simple fun _ he he' => sep n (H.both he).1 (J.both he').1
    have p := ((pairedCat (U := circuit (names r) ++ circuit (names t))
      (R := circuit (names r)) (S := circuit (names t)) (.refl _)).append_right (d++D))
    apply p.symm.nodup
    refine List.Perm.nodup ?_ nd
    rw [List.perm_iff_count]
    intro e
    simp only [count_append]
    omega
  · intro e he
    exact (mem_append.mp he).elim (H.loopless e) (J.loopless e)
  · intro e he
    exact mem_append.mpr ((mem_append.mp he).imp (H.reverse e) (J.reverse e))
  · rw [map_append]
    refine (H.valence.append J.valence).trans ?_
    rw [List.perm_iff_count]
    intro e
    simp only [count_append]
    omega
  · intro l hl
    exact (mem_append.mp hl).elim (H.polygons l) (J.polygons l)
  · rw [sides_cat]
    refine (H.incidence.append J.incidence).trans ?_
    rw [List.perm_iff_count]
    intro e
    simp only [count_append]
    omega
  · apply H.dual.join J.dual
    intro e he he'
    exact sep n (H.edge (H.incidence.mem_iff.mp he)).1
      (J.edge (J.incidence.mem_iff.mp he')).2.1

set_option maxHeartbeats 1500000 in
lemma MapOK.restoreTwo {w : ℕ} (H : MapOK (piece y r z) i d f)
    (J : MapOK (piece w t x) j D g)
    (n : (names (joinRim x l y r z m w t) ++ (i++j)).Nodup)
    (sz : l.length+m.length=2) :
    MapOK (joinRim x l y r z m w t) (i++j)
      (paired [(z,y),(x,w)] ++ (d++D)) (twoTile x l y z m w :: (f++g)) := by
  have pv : (names (joinRim x l y r z m w t) ++ (i++j)).Perm
      ((l++m) ++ ((names (piece y r z) ++ i) ++ (names (piece w t x) ++ j))) := by
    rw [List.perm_iff_count]
    intro a
    simp only [joinNames,pieceNames,count_append,count_cons,count_nil]
    omega
  have pf : (names (joinRim x l y r z m w t) ++ (i++j)).Perm
      (twoTile x l y z m w ++ ((names r ++ names t) ++ (i++j))) := by
    rw [List.perm_iff_count]
    intro a
    simp only [joinNames,twoTile,count_append,count_cons,count_nil]
    omega
  have nt := ndL (pf.nodup n)
  have K := H.joinSheet J (ndR (pv.nodup n))
  have s := doubleSeam x l y r z m w t (i++j)
  have st : (twoTile x l y z m w).length = 6 := by rw [twoLen]; omega
  have sa : 3 ≤ (joinRim x l y r z m w t).length := by rw [joinLen]; omega
  have u := twoSides x l y z m w
  have pn := ((pairedCat u).trans ((pairedFlip _).append_left _)).nodup
    (circSimple nt (by omega))
  have fr : ∀ e ∈ along x l y ++ along z m w, e ∉ d++D := by
    intro e he hv
    have hm : e.1 ∈ twoTile x l y z m w := by
      have he' := u.mem_iff.mpr (mem_append.mpr (.inl he))
      exact (ends he').1
    have no := sep (pf.nodup n) hm
    have av := K.valence.mem_iff.mp (mem_map_of_mem (f := Prod.fst) hv)
    rw [piecePorts,piecePorts] at av
    have pr : e.1 ∉ ports r := fun e' => no (by simp [ports_sub _ e'])
    have pt : e.1 ∉ ports t := fun e' => no (by simp [ports_sub _ e'])
    simp only [mem_append] at no av
    tauto
  have sm := s.fresh K (circSimple (ndL n) (by rw [names_len]; exact sa)) pn fr
  have loop : ∀ e ∈ [(z,y),(x,w)], e.1 ≠ e.2 := by
    intro e he
    have ht := u.mem_iff.mpr (mem_append.mpr (.inr (mem_map_of_mem (f := Prod.swap) he)))
    exact (circuit_ne nt (by omega) ht).symm
  have sh := K.add s (.refl _) nt (.inr st) u (by
    intro he
    have hlen := congrArg List.length he
    simp only [length_append,along_len,length_nil] at hlen
    omega) loop sm
  refine sh.close n sa ?_
  have hu := H.euler
  have hv := J.euler
  simp only [length_append,paired,length_map,length_cons,length_nil]
  omega

/- Heights are tested against arbitrary graph functions that change by
at most one on an edge. Only the ports need boundary heights. -/

def Under (c : ℕ → ℕ) : List ℕ → List ℕ → Prop
  | [], [] => True
  | x::u, y::v => c x ≤ y ∧ Under c u v
  | _, _ => False

lemma underCat {c : ℕ → ℕ} (h : u.length = v.length) (l m : List ℕ) :
    Under c (u++l) (v++m) ↔ Under c u v ∧ Under c l m := by
  induction u generalizing v with
  | nil => cases v <;> simp_all [Under]
  | cons x u ih =>
    cases v with
    | nil => simp at h
    | cons y v =>
      have e : u.length = v.length := by simpa using h
      simp only [cons_append,Under,ih e,and_assoc]

lemma underMax {c : ℕ → ℕ} (h : Under c l m) (a : ℕ) (b : ∀ y ∈ m, y ≤ a) :
    ∀ x ∈ l, c x ≤ a := by
  induction l generalizing m with
  | nil => simp
  | cons x l ih =>
    cases m with
    | nil => exact False.elim h
    | cons y m =>
      change c x ≤ y ∧ Under c l m at h
      intro z hz
      rcases mem_cons.mp hz with rfl|hz
      · exact le_trans h.1 (b y (by simp))
      · exact ih h.2 (fun u hu => b u (mem_cons_of_mem _ hu)) z hz

lemma underConst {c : ℕ → ℕ} {a : ℕ} (l : List ℕ) (h : ∀ x ∈ l, c x ≤ a) :
    Under c l (replicate l.length a) := by
  induction l with
  | nil => trivial
  | cons x l ih =>
    rw [length_cons,replicate_succ]
    exact ⟨h x (by simp),ih (fun y hy => h y (mem_cons_of_mem _ hy))⟩

def Lip (d : List Edge) (c : ℕ → ℕ) : Prop := ∀ e ∈ d, c e.2 ≤ c e.1+1
def Away (l avoid : List ℕ) : Prop := ∀ x ∈ l, x ∉ avoid

def Build (s : Word) (w : List ℕ) (k : ℕ) : Prop :=
  ∀ r : Rim, code r = s → (names r).Nodup → ∀ avoid : List ℕ,
    ∃ i d f, MapOK r i d f ∧ Away i avoid ∧
      ∀ c : ℕ → ℕ, Lip d c → Under c (ports r) w → ∀ x ∈ i, c x ≤ k

def Small (s : Word) (h : ℕ) : Prop :=
  ∀ k : ℕ, Build s (replicate (th s) k) (k+h)

lemma Build.mono {j : ℕ} (H : Build s l k) (e : k ≤ j) : Build s l j := by
  intro r h n avoid
  obtain ⟨i,d,f,M,U,c⟩ := H r h n avoid
  exact ⟨i,d,f,M,U,fun v a b x hx => le_trans (c v a b x hx) e⟩

lemma Small.mono {j : ℕ} (H : Small s k) (e : k ≤ j) : Small s j :=
  fun t => (H t).mono (by omega)

lemma Small.useAt {h w : ℕ} (H : Small s h) (len : l.length = th s)
    (ub : ∀ y ∈ l, y ≤ w) (e : w+h ≤ k) : Build s l k := by
  intro r hr n avoid
  obtain ⟨i,d,f,M,U,c⟩ := H w r hr n avoid
  refine ⟨i,d,f,M,U,?_⟩
  intro v t p x hx
  have hp := underConst (ports r) (underMax p w ub)
  rw [ports_len] at hp
  change Under v (ports r) (replicate (th (code r)) w) at hp
  rw [hr] at hp
  exact le_trans (c v t hp x hx) e

lemma Build.rotate (H : Build (a++b) (l++m) k) (len : l.length=th a)
    (len' : m.length=th b) : Build (b++a) (m++l) k := by
  intro r hr n avoid
  obtain ⟨x,y,rfl,hx,hy⟩ := cutCode hr
  rw [names_cat] at n
  obtain ⟨i,d,f,M,U,c⟩ := H (y++x) (by simp [hx,hy])
    (by rw [names_cat]; exact nodup_append_comm.mp n) avoid
  have tx : (ports x).length=m.length := by simpa only [ports_len,hx,th] using len'.symm
  have ty : (ports y).length=l.length := by simpa only [ports_len,hy,th] using len.symm
  refine ⟨i,d,f,M.rot,U,?_⟩
  intro z e h
  rw [ports_cat,underCat tx] at h
  refine c z e ?_
  rw [ports_cat,underCat ty]
  exact ⟨h.2,h.1⟩

lemma Small.rot (H : Small (a++b) k) : Small (b++a) k := by
  intro t
  have g := H t
  rw [thCat,replicate_add] at g ⊢
  exact g.rotate length_replicate length_replicate

lemma fresh (avoid : List ℕ) (n : ℕ) :
    ∃ u : List ℕ, u.length = n ∧ u.Nodup ∧ Away u avoid := by
  refine ⟨List.range' (avoid.sum+1) n,length_range',List.nodup_range' 1,?_⟩
  intro x hx hm
  have le : ∀ l : List ℕ, x ∈ l → x ≤ l.sum := by
    intro l
    induction l with
    | nil => simp
    | cons z l ih =>
      intro he
      rw [sum_cons]
      rcases mem_cons.mp he with rfl|he
      · omega
      · have := ih he
        omega
  have h := le avoid hm
  have h' := (List.mem_range'_1.mp hx).1
  omega

lemma Build.base (e : th s = 0) (sz : s.length=5 ∨ s.length=6) : Build s [] k := by
  intro r hr n avoid
  subst s
  rw [code_len] at sz
  have t : (names r).length=5 ∨ (names r).length=6 := by simpa only [names_len] using sz
  have p : ports r = [] := length_eq_zero_iff.mp ((ports_len _).trans e)
  refine ⟨[],[],[names r],?_,by simp [Away],by simp⟩
  refine ⟨by omega,by simpa using n,by simpa using circSimple n (by omega),
    by simp,by simp,by simp [p],?_,by simp,?_,by simp⟩
  · simpa using And.intro n t
  · obtain ⟨z,hz⟩ := exists_mem_of_ne_nil (names r) (ne_nil_of_length_pos (by omega))
    obtain ⟨y,hy⟩ := outAt hz
    have u : Exposed [] := fun l hl ne => (ne (List.subset_nil.mp hl)).elim
    exact u.add hy (by simpa using noBack n (by omega) hy)

def Span (x y : ℕ) (w : List ℕ) (k : ℕ) : Prop :=
  ∀ (a b : ℕ) (m : List ℕ), m.length=w.length →
    ∀ c : ℕ → ℕ, Lip (paired (along a m b)) c → c a ≤ x → c b ≤ y →
      Under c m w ∧ ∀ z ∈ m, c z ≤ k

lemma Build.ear {w : List ℕ} {h : ℕ} (S : Span x y w k)
    (sz : h+w.length=3 ∨ h+w.length=4) (outer : 3 ≤ (gap h s).length)
    (H : Build (hollow w.length s) (w++l) k) : Build (gap h s) (x::y::l) k := by
  intro r hr n avoid
  obtain ⟨a,u,b,t,rfl,hu,rfl⟩ := oldOfCode hr
  let R := oldArc a u b t
  obtain ⟨m,hm,nm,am⟩ := fresh (names R ++ avoid) w.length
  have n1 : (names R ++ m).Nodup := by
    rw [nodup_append_comm]
    exact ndJoin nm n (fun z hz h => am z hz (mem_append.mpr (.inl h)))
  have P : (names R ++ m).Perm (u ++ names (newArc a m b t)) := by
    rw [List.perm_iff_count]
    intro z
    simp only [R,oldNames,newNames,count_append,count_cons]
    omega
  obtain ⟨i,d,f,J,U,Q⟩ := H (newArc a m b t) (by rw [codeNew,hm]) (ndR (P.nodup n1))
    (names R ++ m ++ avoid)
  have n2 : (names R ++ (m++i)).Nodup := by
    rw [← append_assoc,nodup_append_comm]
    exact ndJoin (ndR J.vertices) n1
      (fun z hz h => U z hz (mem_append.mpr (.inl h)))
  have sr : 3 ≤ R.length := by
    have eq := code_len R
    rw [show code R = gap h (code t) from by simp [R,hu]] at eq
    omega
  refine ⟨_,_,_,J.restore n2 sr (by omega),?_,?_⟩
  · intro z hz e
    rcases mem_append.mp hz with h|h
    · exact am z h (mem_append.mpr (.inr e))
    · exact U z h (mem_append.mpr (.inr e))
  · intro c lip cap z hz
    rw [oldPorts] at cap
    change c a ≤ x ∧ c b ≤ y ∧ Under c (ports t) l at cap
    obtain ⟨um,bd⟩ := S a b m hm c
      (fun e he => lip e (mem_append.mpr (.inl he))) cap.1 cap.2.1
    rcases mem_append.mp hz with hz|hz
    · exact bd z hz
    · refine Q c (fun e he => lip e (mem_append.mpr (.inr he))) ?_ z hz
      rw [newPorts,underCat hm]
      exact ⟨um,cap.2.2⟩

lemma span0 (x y k : ℕ) : Span x y [] k := by
  intro a b m h c _ _ _
  have hm : m=[] := length_eq_zero_iff.mp h
  subst m
  simp [Under]

lemma span1 {u : ℕ}
    (h : (x+1 ≤ u ∨ y+1 ≤ u))
    (hk : u ≤ k) : Span x y [u] k := by
  intro a b m eq c lip ha hb
  simp only [length_cons,length_nil] at eq
  obtain ⟨p,m,rfl⟩ := exists_cons_of_ne_nil (l := m) (by intro e; simp [e] at eq)
  have hm : m=[] := by simp only [length_cons] at eq; exact length_eq_zero_iff.mp (by omega)
  subst m
  have e0 : c p ≤ c a+1 := lip (a,p) (by simp [paired,along])
  have f0 : c p ≤ c b+1 := lip (b,p) (by simp [paired,along])
  simp only [Under,mem_cons,not_mem_nil,or_false]
  constructor
  · exact ⟨by omega,trivial⟩
  · intro t ht
    rcases ht with rfl <;> omega

lemma span2 {u v : ℕ}
    (h : x+1 ≤ u ∧ y+1 ≤ v)
    (hk : u ≤ k ∧ v ≤ k) : Span x y [u,v] k := by
  intro a b m eq c lip ha hb
  simp only [length_cons,length_nil] at eq
  obtain ⟨p,m,rfl⟩ := exists_cons_of_ne_nil (l := m) (by intro e; simp [e] at eq)
  obtain ⟨q,m,rfl⟩ := exists_cons_of_ne_nil (l := m) (by intro e; simp [e] at eq)
  have hm : m=[] := by simp only [length_cons] at eq; exact length_eq_zero_iff.mp (by omega)
  subst m
  have e0 : c p ≤ c a+1 := lip (a,p) (by simp [paired,along])
  have f0 : c p ≤ c q+1 := lip (q,p) (by simp [paired,along])
  have e1 : c q ≤ c p+1 := lip (p,q) (by simp [paired,along])
  have f1 : c q ≤ c b+1 := lip (b,q) (by simp [paired,along])
  simp only [Under,mem_cons,not_mem_nil,or_false]
  constructor
  · simp only [and_true]
    omega
  · intro t ht
    rcases ht with rfl|rfl <;> omega

lemma span3 {u v w : ℕ}
    (h : x+1 ≤ u ∧ (x+2 ≤ v ∨ y+2 ≤ v) ∧ y+1 ≤ w)
    (hk : u ≤ k ∧ v ≤ k ∧ w ≤ k) : Span x y [u,v,w] k := by
  intro a b m eq c lip ha hb
  simp only [length_cons,length_nil] at eq
  obtain ⟨p,m,rfl⟩ := exists_cons_of_ne_nil (l := m) (by intro e; simp [e] at eq)
  obtain ⟨q,m,rfl⟩ := exists_cons_of_ne_nil (l := m) (by intro e; simp [e] at eq)
  obtain ⟨r,m,rfl⟩ := exists_cons_of_ne_nil (l := m) (by intro e; simp [e] at eq)
  have hm : m=[] := by simp only [length_cons] at eq; exact length_eq_zero_iff.mp (by omega)
  subst m
  have e0 : c p ≤ c a+1 := lip (a,p) (by simp [paired,along])
  have f0 : c p ≤ c q+1 := lip (q,p) (by simp [paired,along])
  have e1 : c q ≤ c p+1 := lip (p,q) (by simp [paired,along])
  have f1 : c q ≤ c r+1 := lip (r,q) (by simp [paired,along])
  have e2 : c r ≤ c q+1 := lip (q,r) (by simp [paired,along])
  have f2 : c r ≤ c b+1 := lip (b,r) (by simp [paired,along])
  simp only [Under,mem_cons,not_mem_nil,or_false]
  constructor
  · simp only [and_true]
    omega
  · intro t ht
    rcases ht with rfl|rfl|rfl <;> omega

lemma span4 {u v w z : ℕ}
    (h : x+1 ≤ u ∧ x+2 ≤ v ∧ y+2 ≤ w ∧ y+1 ≤ z)
    (hk : u ≤ k ∧ v ≤ k ∧ w ≤ k ∧ z ≤ k) : Span x y [u,v,w,z] k := by
  intro a b m eq c lip ha hb
  simp only [length_cons,length_nil] at eq
  obtain ⟨p,m,rfl⟩ := exists_cons_of_ne_nil (l := m) (by intro e; simp [e] at eq)
  obtain ⟨q,m,rfl⟩ := exists_cons_of_ne_nil (l := m) (by intro e; simp [e] at eq)
  obtain ⟨r,m,rfl⟩ := exists_cons_of_ne_nil (l := m) (by intro e; simp [e] at eq)
  obtain ⟨s,m,rfl⟩ := exists_cons_of_ne_nil (l := m) (by intro e; simp [e] at eq)
  have hm : m=[] := by simp only [length_cons] at eq; exact length_eq_zero_iff.mp (by omega)
  subst m
  have e0 : c p ≤ c a+1 := lip (a,p) (by simp [paired,along])
  have f0 : c p ≤ c q+1 := lip (q,p) (by simp [paired,along])
  have e1 : c q ≤ c p+1 := lip (p,q) (by simp [paired,along])
  have f1 : c q ≤ c r+1 := lip (r,q) (by simp [paired,along])
  have e2 : c r ≤ c q+1 := lip (q,r) (by simp [paired,along])
  have f2 : c r ≤ c s+1 := lip (s,r) (by simp [paired,along])
  have e3 : c s ≤ c r+1 := lip (r,s) (by simp [paired,along])
  have f3 : c s ≤ c b+1 := lip (b,s) (by simp [paired,along])
  simp only [Under,mem_cons,not_mem_nil,or_false]
  constructor
  · simp only [and_true]
    omega
  · intro t ht
    rcases ht with rfl|rfl|rfl|rfl <;> omega

set_option maxHeartbeats 1200000 in
lemma Build.bridge {u v w z : ℕ} (A : Build (closeWord a) l k)
    (B : Build (closeWord b) m k) (hl : l.length = th a) :
    Build (gap 2 (a ++ gap 0 b)) (u::v::(l ++ w::z::m)) k := by
  intro R e n avoid
  obtain ⟨x,L,y,r,rfl,hL,hr⟩ := oldOfCode e
  obtain ⟨s,t,rfl,hs,ht⟩ := cutCode hr
  obtain ⟨X,M,Y,t,rfl,hM,ht⟩ := oldOfCode ht
  let R := joinRim x L y s X M Y t
  change (names R).Nodup at n
  have pv : (names R).Perm ((L++M) ++ (names (piece y s X) ++ names (piece Y t x))) := by
    rw [List.perm_iff_count]
    intro p
    simp only [R,joinNames,pieceNames,count_cons,count_append,count_nil]
    omega
  have nb := ndR (pv.nodup n)
  obtain ⟨i,d,f,H,hi,q⟩ := A (piece y s X) (by simp [hs]) (ndL nb) (names R ++ avoid)
  obtain ⟨j,D,g,J,hj,Q⟩ := B (piece Y t x) (by simp [ht]) (ndR nb) (names R ++ i ++ avoid)
  have ni : (names R ++ i).Nodup := by
    rw [nodup_append_comm]
    exact ndJoin (ndR H.vertices) n (fun _ h h' => hi _ h (mem_append.mpr (.inl h')))
  have nj : (names R ++ (i++j)).Nodup := by
    rw [← append_assoc,nodup_append_comm]
    exact ndJoin (ndR J.vertices) ni (fun _ h h' => hj _ h (mem_append.mpr (.inl h')))
  refine ⟨_,_,_,H.restoreTwo (l := L) (m := M) J nj (by omega),?_,?_⟩
  · intro p hp ha
    rcases mem_append.mp hp with hp|hp
    · exact hi _ hp (mem_append.mpr (.inr ha))
    · exact hj _ hp (mem_append.mpr (.inr ha))
  · intro c lip cap p hp
    change Under c (ports (joinRim x L y s X M Y t)) _ at cap
    rw [joinRim,oldPorts,ports_cat,oldPorts] at cap
    have he : (ports s).length = l.length := by simpa only [ports_len,hs,th] using hl.symm
    change c x ≤ u ∧ c y ≤ v ∧ Under c (ports s ++ X::Y::ports t) (l++w::z::m) at cap
    have hh := cap.2.2
    rw [underCat he] at hh
    change Under c (ports s) l ∧ c X ≤ w ∧ c Y ≤ z ∧ Under c (ports t) m at hh
    rcases mem_append.mp hp with hp|hp
    · exact q c (fun e he => lip e (mem_append.mpr (.inr (mem_append.mpr (.inl he)))))
        (by rw [piecePorts]; exact hh.1) p hp
    · exact Q c (fun e he => lip e (mem_append.mpr (.inr (mem_append.mpr (.inr he)))))
        (by rw [piecePorts]; exact hh.2.2.2) p hp

lemma Small.realize (H : Small s k) :
    ∃ r i d f, Realizes s r i d f ∧ Shallow r i d k := by
  let r : Rim := (List.range s.length).zip s
  have nr : names r = List.range s.length := by
    exact List.map_fst_zip (l₂ := s) (by simp)
  have cr : code r = s := by
    exact List.map_snd_zip (l₁ := List.range s.length) (by simp)
  obtain ⟨i,d,f,M,_,Q⟩ := H 0 r cr (by rw [nr]; exact nodup_range) []
  refine ⟨r,i,d,f,⟨cr,M,M.noCut⟩,?_⟩
  intro v
  by_contra h
  let G := graph r i d
  let c := fun x => if t : x ∈ names r ++ i then k+1-G.dist v ⟨x,t⟩ else 0
  have val : ∀ w : Vertex r i, c w.val = k+1-G.dist v w := by
    intro w
    dsimp only [c]
    rw [dif_pos w.property]
  have bd : ∀ x ∈ names r, c x ≤ 0 := by
    intro x hx
    let w : Vertex r i := ⟨x,mem_append.mpr (.inl hx)⟩
    have e : ¬ G.dist v w ≤ k := fun t => h ⟨w,hx,t⟩
    change c w.val ≤ 0
    rw [val]
    omega
  have lip : Lip d c := by
    intro e he
    let a : Vertex r i := ⟨e.1,M.start he⟩
    let b : Vertex r i := ⟨e.2,M.start (M.reverse _ he)⟩
    have hG : G.Adj a b := ⟨fun eq => M.loopless e he (congrArg Subtype.val eq),
      .inl (mem_append.mpr (.inr he))⟩
    have q := hG.diff_dist_adj (u := v)
    change c b.val ≤ c a.val+1
    rw [val,val]
    omega
  have cap := underConst (a := 0) (c := c) (ports r) (fun x hx => bd x (ports_sub _ hx))
  rw [ports_len,cr] at cap
  have result : c v.val ≤ k := by
    rcases mem_append.mp v.property with a|a
    · exact le_trans (bd _ a) (Nat.zero_le _)
    · simpa using Q c lip cap v.val a
  rw [val,SimpleGraph.dist_self] at result
  omega

/- Rings. A gap g counts twos between outer ports. Its corresponding
entry b counts threes between consecutive spoke ends on the inner rim.
The face size is g+b+4. -/

def outer : List ℕ → Word
  | [] => []
  | a::u => true :: (replicate a false ++ outer u)
def inner : List ℕ → Word
  | [] => []
  | a::u => false :: (replicate a true ++ inner u)

@[simp] lemma outCat (l m : List ℕ) : outer (l++m) = outer l ++ outer m := by
  induction l <;> simp_all [outer]
@[simp] lemma inCat (l m : List ℕ) : inner (l++m) = inner l ++ inner m := by
  induction l <;> simp_all [inner]
@[simp] lemma thOuter (l : List ℕ) : th (outer l) = l.length := by
  induction l <;> simp_all [outer]
@[simp] lemma twOuter (l : List ℕ) : tw (outer l) = l.sum := by
  induction l <;> simp_all [outer]
@[simp] lemma thInner (l : List ℕ) : th (inner l) = l.sum := by
  induction l <;> simp_all [inner]
@[simp] lemma twInner (l : List ℕ) : tw (inner l) = l.length := by
  induction l <;> simp_all [inner]

inductive Fits : List ℕ → List ℕ → Prop
  | nil : Fits [] []
  | step {x y : ℕ} {l m : List ℕ} :
      (x+y=1 ∨ x+y=2) → Fits l m → Fits (x::l) (y::m)

lemma Fits.cat (p : Fits l m) (q : Fits u v) : Fits (l++u) (m++v) := by
  induction p with
  | nil => exact q
  | step h _ ih => exact .step h ih

lemma Fits.len (p : Fits l m) : l.length = m.length := by
  induction p <;> simp_all

lemma Fits.one (h : x+y=1 ∨ x+y=2) : Fits [x] [y] := .step h .nil

lemma Fits.many (h : x+y=1 ∨ x+y=2) (n : ℕ) :
    Fits (replicate n x) (replicate n y) := by
  induction n with
  | zero => exact .nil
  | succ n ih => exact .step h ih

lemma Fits.peel (h : Fits (x::l) m) :
    ∃ y t, m=y::t ∧ (x+y=1 ∨ x+y=2) ∧ Fits l t := by
  cases h with | step w q => exact ⟨_,_,rfl,w,q⟩

lemma ringFirst {base b cost : ℕ}
    (hb : b ≤ 2) (hc : 1 ≤ cost) (p : b=0 ∨ 2≤cost)
    (e : base+cost ≤ k) :
    Span base base ((base+1) :: (replicate b (base+cost) ++ [base+1])) k := by
  interval_cases b
  · exact span2 (by omega) (by omega)
  · exact span3 (by omega) (by omega)
  · exact span4 (by omega) (by omega)

lemma ringMiddle {base b cost : ℕ}
    (hb : b ≤ 2) (hc : 1 ≤ cost) (p : b=0 ∨ 2≤cost)
    (e : base+cost ≤ k) :
    Span (base+1) base (replicate b (base+cost) ++ [base+1]) k := by
  interval_cases b
  · exact span1 (by omega) (by omega)
  · exact span2 (by omega) (by omega)
  · exact span3 (by omega) (by omega)

lemma ringLast {base b cost : ℕ}
    (hb : b ≤ 2) (hc : 1 ≤ cost) (p : b=0 ∨ 2≤cost)
    (e : base+cost ≤ k) :
    Span (base+1) (base+1) (replicate b (base+cost)) k := by
  interval_cases b
  · exact span0 _ _ _
  · exact span1 (by omega) (by omega)
  · exact span2 (by omega) (by omega)

set_option maxHeartbeats 1400000 in
lemma finishRing {cost h base : ℕ} (hc : 1 ≤ cost) (R : Word) (T : Fits (x::l) (y::m))
    (pr : ∀ b ∈ y::m, b=0 ∨ 2≤cost) (cap : Small (false :: (R ++ inner (y::m))) h) :
    Build (true :: false :: (replicate x false ++ outer l ++ [false,true] ++ R))
      ((base+1) :: (replicate l.length base ++ (base+1) :: replicate (th R) (base+cost)))
      (base+cost+h) := by
  induction l generalizing x y m R with
  | nil =>
    have len := T.len
    have e : m=[] := by simpa using len.symm
    subst m
    have hy : x+y=1 ∨ x+y=2 := by cases T with | step u _ => exact u
    have last := ringLast (base := base) (b := y) (by omega) hc (pr _ (by simp))
      (k := base+cost+h) (by omega)
    have bld : Build (hollow y R)
        (replicate y (base+cost) ++ replicate (th R) (base+cost)) (base+cost+h) := by
      have r := (Small.rot (a := false::R) (b := inner [y]) cap) (base+cost)
      simpa [inner,hollow] using r
    have out := Build.ear (h := x+2) (s := R) (l := replicate (th R) (base+cost)) last
      (by simp only [length_replicate] <;> omega) (by simp [gap] <;> omega)
      (by rw [length_replicate]; exact bld)
    have rep : replicate (x+2) false = false :: (replicate x false ++ [false]) := by
      exact congrArg (List.cons false) (replicate_add x 1 false)
    simpa [gap,rep,outer] using out
  | cons z l ih =>
    have hy : x+y=1 ∨ x+y=2 := by cases T with | step u _ => exact u
    have tm : Fits (z::l) m := by cases T with | step _ v => exact v
    obtain ⟨w,t,rfl,_,_⟩ := tm.peel
    let U : Word := false :: replicate y true
    let V : Word := true :: false :: (replicate z false ++ outer l ++ [false,true] ++ R)
    let ws := (base+1) :: (replicate l.length base ++ (base+1)::replicate (th R) (base+cost))
    have subcap : Small (false :: ((R++U) ++ inner (w::t))) h := by
      simpa [U,inner] using cap
    have sub := ih (x := z) (y := w) (m := t) (R++U) tm
      (fun _ hu => pr _ (mem_cons_of_mem _ hu)) subcap
    have hv : Build (V++U) (ws++replicate y (base+cost)) (base+cost+h) := by
      simpa [V,U,ws] using sub
    have hlen : ws.length = th V := by simp [ws,V] <;> omega
    have hu : (replicate y (base+cost)).length = th U := by simp [U]
    have rot := hv.rotate hlen hu
    let S := replicate z false ++ outer l ++ [false,true] ++ R
    let W := replicate l.length base ++ (base+1)::replicate (th R) (base+cost)
    have build : Build (hollow (y+1) S)
        ((replicate y (base+cost) ++ [base+1]) ++ W) (base+cost+h) := by
      have rep : replicate (y+1) true = replicate y true ++ [true] := by
        exact replicate_add y 1 true
      simpa [hollow,rep,U,V,S,W,ws] using rot
    have md := ringMiddle (base := base) (b := y) (by omega) hc
      (pr y (by simp)) (k := base+cost+h) (by omega)
    have out := Build.ear (h := x+1) (s := S) (l := W) md
      (by simp only [length_append,length_replicate,length_cons,length_nil] <;> omega)
      (by simp [gap] <;> omega) (by
        rw [length_append,length_replicate]
        exact build)
    simpa [gap,outer,replicate_succ,S,W] using out

set_option maxHeartbeats 1200000 in
lemma Small.ring {cost h : ℕ} (T : Fits l m) (cnt : 2 ≤ l.length)
    (sz : 3 ≤ (outer l).length) (hc : 1 ≤ cost) (pr : ∀ b ∈ m, b=0 ∨ 2≤cost)
    (cap : Small (inner m) h) : Small (outer l) (cost+h) := by
  intro base
  obtain ⟨x,l,rfl⟩ := exists_cons_of_ne_nil (l := l) (by intro h; simp [h] at cnt)
  obtain ⟨z,l,rfl⟩ := exists_cons_of_ne_nil (l := l) (by intro h; simp [h] at cnt)
  obtain ⟨y,m,rfl,hy,hm⟩ := T.peel
  obtain ⟨w,m,rfl,_,_⟩ := hm.peel
  let U : Word := false :: true :: replicate y true
  let S : Word := replicate z false ++ outer l
  let V : Word := true :: false :: S
  let W := (base+1) :: replicate y (base+cost)
  let Z := (base+1) :: replicate l.length base
  have hR := finishRing (base := base) hc (replicate y true) hm
    (fun _ h => pr _ (mem_cons_of_mem _ h)) cap
  have mid : Build (V++U) (Z++W) (base+cost+h) := by
    simpa [V,U,S,W,Z] using hR
  have hz : Z.length = th V := by simp [V,S,Z]
  have hw : W.length = th U := by simp [W,U]
  have rot := mid.rotate hz hw
  have ini := ringFirst (base := base) (b := y) (by omega) hc
    (pr y (by simp)) (k := base+cost+h) (by omega)
  have e : replicate (y+2) true = true::(replicate y true ++ [true]) := by
    exact congrArg (List.cons true) (replicate_add y 1 true)
  have built : Build (hollow (y+2) S) ((W++[base+1]) ++ replicate l.length base)
      (base+cost+h) := by
    simpa [hollow,e,U,V,Z] using rot
  have out := Build.ear (h := x) (s := S) (l := replicate l.length base) ini
    (by simp only [length_cons,length_nil,length_append,length_replicate] <;> omega)
    sz (by
      rw [length_cons,length_append,length_replicate]
      exact built)
  rw [thOuter,length_cons,length_cons,replicate_succ,replicate_succ,← Nat.add_assoc]
  exact out

lemma ring2 {h : ℕ} (T : Fits l m) (cnt : 2 ≤ l.length) (sz : 3 ≤ (outer l).length)
    (cap : Small (inner m) h) : Small (outer l) (2+h) :=
  Small.ring (cost := 2) T cnt sz (by omega) (fun _ _ => .inr le_rfl) cap

/- Thin strips with straight sides and with one bend. -/

def rise : ℕ → Word
  | 0 => []
  | n+1 => false :: true :: rise n

def fall : ℕ → Word
  | 0 => []
  | n+1 => true :: false :: fall n

@[simp] lemma rise0 : rise 0 = [] := rfl
@[simp] lemma fall0 : fall 0 = [] := rfl
lemma riseS (n : ℕ) : rise (n+1) = false::true::rise n := rfl
lemma fallS (n : ℕ) : fall (n+1) = true::false::fall n := rfl
lemma riseEnd (n : ℕ) : rise (n+1) = rise n ++ [false,true] := by
  induction n with
  | zero => rfl
  | succ n ih => exact congrArg (fun s => false::true::s) ih
lemma fallEnd (n : ℕ) : fall (n+1) = fall n ++ [true,false] := by
  induction n with
  | zero => rfl
  | succ n ih => exact congrArg (fun s => true::false::s) ih

@[simp] lemma riseTh (n : ℕ) : th (rise n) = n := by induction n <;> simp_all [riseS]
@[simp] lemma riseTw (n : ℕ) : tw (rise n) = n := by induction n <;> simp_all [riseS]
@[simp] lemma fallTh (n : ℕ) : th (fall n) = n := by induction n <;> simp_all [fallS]
@[simp] lemma fallTw (n : ℕ) : tw (fall n) = n := by induction n <;> simp_all [fallS]
@[simp] lemma riseLen (n : ℕ) : (rise n).length = 2*n := by
  rw [letters,riseTw,riseTh]; omega
@[simp] lemma fallLen (n : ℕ) : (fall n).length = 2*n := by
  rw [letters,fallTw,fallTh]; omega

lemma riseFall (n : ℕ) : rise n ++ [false] = false :: fall n := by
  induction n <;> simp_all [riseS,fallS]
lemma fallRise (n : ℕ) : fall n ++ [true] = true :: rise n := by
  induction n <;> simp_all [riseS,fallS]

@[simp] lemma outerOnes (n : ℕ) : outer (replicate n 1) = fall n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [replicate_succ,outer,ih] <;> rfl

@[simp] lemma innerOnes (n : ℕ) : inner (replicate n 1) = rise n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [replicate_succ,inner,ih] <;> rfl

@[simp] lemma innerZeros (n : ℕ) : inner (replicate n 0) = replicate n false := by
  induction n with
  | zero => rfl
  | succ n ih => rw [replicate_succ,inner,ih,replicate_succ] <;> rfl

@[simp] lemma outerZeros (n : ℕ) : outer (replicate n 0) = replicate n true := by
  induction n with
  | zero => rfl
  | succ n ih => rw [replicate_succ,outer,ih,replicate_succ] <;> rfl

lemma Small.edge {h : ℕ} (e : h=3 ∨ h=4) (H : Small (false::false::s) k) :
    Small (gap h s) k := by
  intro w
  have q := H w
  simp only [th2] at q
  have a := Build.ear (h := h) (s := s) (l := replicate (th s) w)
    (span0 w w (w+k)) (by simp only [length_nil,add_zero]; exact e)
    (by simp [gap] <;> omega) q
  simpa only [gap,th3,thCat,thLo,zero_add,replicate_succ] using a

lemma Small.face {n : ℕ} (h : n=5 ∨ n=6) : Small (replicate n false) 0 := by
  intro k
  rw [thLo]
  exact Build.base (by simp) (by simpa only [length_replicate] using h)

lemma armStep {e : ℕ} (he : e=2 ∨ e=3) (H : Small (false::false::false::s) 0) :
    Small (replicate e false ++ [false,true] ++ s ++ [false,true]) 0 := by
  have u : Small (false::false::(s++[false])) 0 := by
    simpa using (Small.rot (a := [false]) (b := false::false::s) H)
  have v := Small.edge (h := e+1) (by omega) u
  have p := Small.rot (a := [true]) (b := replicate (e+1) false ++ true::(s++[false])) v
  rw [replicate_add e 1] at p
  simpa only [show replicate 1 false = [false] from rfl,append_assoc,cons_append,nil_append] using p

lemma arm {e : ℕ} (he : e=2 ∨ e=3) {t : ℕ} (ht : 1 ≤ t)
    (H : Small (false::false::false::s) 0) :
    Small (replicate e false ++ rise t ++ s ++ rise t) 0 := by
  induction t generalizing e with
  | zero => omega
  | succ t ih =>
    have u : Small (false :: false :: false :: (rise t ++ s ++ rise t)) 0 := by
      cases t with
      | zero => simpa using H
      | succ t =>
        have p := ih (e := 3) (.inr rfl) (by omega)
        rw [show replicate 3 false = [false,false,false] from rfl] at p
        simpa only [cons_append,nil_append] using p
    have v := armStep he u
    have a : replicate e false ++ rise (t+1) =
        replicate e false ++ [false,true] ++ rise t := by simp [riseS]
    rw [a,riseEnd]
    simpa only [append_assoc,cons_append,nil_append] using v

lemma straight {e t : ℕ} (he : e=2 ∨ e=3) (ht : 1≤t) :
    Small (inner (replicate 2 0 ++ replicate t 1 ++ replicate e 0 ++ replicate t 1)) 0 := by
  have h : Small (false::false::false::replicate e false) 0 :=
    Small.face (n := e+3) (by omega)
  have a := arm (e := 2) (.inl rfl) ht h
  simpa only [inCat,innerOnes,innerZeros] using a

def wing (e t : ℕ) := rise t ++ replicate e false ++ rise t
def bendTop : Word := [false,true,true]
def bendBottom : Word := [false,true,false,false,true]

lemma wingBuild {e : ℕ} (t : ℕ) (he : e=2 ∨ e=3)
    (H : ∀ j, j=2 ∨ j=3 → Small (replicate j false ++ s) 0) :
    Small (wing e t ++ s) 0 := by
  cases t with
  | zero => simpa [wing] using H e he
  | succ t =>
    have b : Small (false::false::false::s) 0 := H 3 (.inr rfl)
    have a := arm he (t := t+1) (by omega) b
    simpa only [wing,append_assoc] using
      (Small.rot (a := replicate e false ++ rise (t+1) ++ s) (b := rise (t+1)) a)

lemma bentBase {e z : ℕ} (he : e=2 ∨ e=3) (hz : z=2 ∨ z=3) :
    Small (bendTop ++ replicate e false ++ bendBottom ++ replicate z false) 0 := by
  have h := Small.edge (h := z+1) (s := [false,false,false,false])
    (by omega) (Small.face (n := 6) (.inr rfl))
  let E := true :: (replicate (z+1) false ++ [true])
  have a : Small (E ++ [false,false,false,false]) 0 := by simpa [E,gap] using h
  have b := Small.rot a
  have c := Small.edge (h := e+1) (s := false::false::E) (by omega) b
  let Z := true :: (replicate e false ++ bendBottom ++ replicate z false)
  have d : Small (Z ++ [false,true]) 0 := by
    rw [gap,replicate_add e 1] at c
    unfold E at c
    rw [replicate_add z 1] at c
    simpa only [Z,bendBottom,show replicate 1 false = [false] from rfl,
      append_assoc,cons_append,nil_append] using c
  simpa only [Z,bendTop,append_assoc,cons_append,nil_append] using Small.rot d

lemma bentWord {e : ℕ} (he : e=2 ∨ e=3) (t : ℕ) :
    Small (bendTop ++ wing e t ++ bendBottom ++ wing e t) 0 := by
  have u : Small (wing e t ++ (bendTop ++ wing e t ++ bendBottom)) 0 := by
    apply wingBuild t he
    intro j hj
    have z : Small (wing e t ++ (bendBottom ++ replicate j false ++ bendTop)) 0 := by
      apply wingBuild t he
      intro h hh
      simpa only [append_assoc] using
        (Small.rot (k := 0) (a := bendTop) (b := replicate h false ++ bendBottom ++ replicate j false)
          (by simpa only [append_assoc] using bentBase hh hj))
    simpa only [append_assoc] using
      (Small.rot (k := 0) (a := wing e t ++ bendBottom) (b := replicate j false ++ bendTop)
        (by simpa only [append_assoc] using z))
  exact Small.rot u

def halfArm (e t : ℕ) := replicate t 1 ++ replicate e 0 ++ replicate (t+1) 1

lemma bent {e : ℕ} (he : e=2 ∨ e=3) (t : ℕ) :
    Small (inner (2::(halfArm e t ++ 0 :: (halfArm e t).reverse))) 0 := by
  have ha : inner (halfArm e t) = wing e t ++ [false,true] := by
    simp only [halfArm,wing,inCat,innerOnes,innerZeros,riseEnd,append_assoc]
  have hb : inner (halfArm e t).reverse = [false,true] ++ wing e t := by
    simp only [halfArm,wing,reverse_append,reverse_replicate,inCat,innerOnes,
      innerZeros,riseS,append_assoc,cons_append,nil_append]
  rw [inner,inCat,ha,inner,hb]
  simpa only [show replicate 2 true = [true,true] from rfl,replicate_zero,bendTop,
    bendBottom,append_assoc,cons_append,nil_append] using bentWord he t

lemma smallPent {h : ℕ} (H : Small (hollow 1 s) h) :
    Small (gap 2 s) (1+h) := by
  intro w
  have A := H.useAt (l := (w+1) :: replicate (th s) w)
    (w := w+1) (k := w+(1+h))
    (by simp [hollow] <;> omega)
    (by intro z hz; simp at hz; rcases hz with rfl|⟨_,rfl⟩ <;> omega) (by omega)
  have t := Build.ear (h := 2) (s := s) (l := replicate (th s) w)
    (span1 (x := w) (y := w) (u := w+1) (k := w+(1+h)) (by omega) (by omega))
    (by simp) (by simp [gap] <;> omega) A
  simpa only [gap,th2,th3,thCat,thLo,zero_add,replicate_succ] using t

lemma threeAtCenter : Small (inner [1,0,1,0,1,0]) 1 := by
  have h : Small (gap 3 [false,false,false]) 0 :=
    Small.edge (.inl rfl) (Small.face (n := 5) (.inl rfl))
  have a : Small (hollow 1 [false,false,true,false,false]) 0 :=
    Small.rot (a := [true,false,false,false,true,false,false]) (b := [false]) h
  exact Small.rot (a := [true,false,false,true,false,false,true,false]) (b := [false])
    (smallPent a)

lemma innerRot (H : Small (inner (l++m)) k) : Small (inner (m++l)) k := by
  rw [inCat] at H ⊢
  exact H.rot

lemma outerRot (H : Small (outer (l++m)) k) : Small (outer (m++l)) k := by
  rw [outCat] at H ⊢
  exact H.rot

lemma soft {l : List ℕ} (h : ∀ x ∈ l, x≤1) : Fits (replicate l.length 1) l := by
  induction l with
  | nil => exact .nil
  | cons z l ih =>
    rw [length_cons,replicate_succ]
    exact .step (by have := h z (by simp); omega) (ih (fun _ hv => h _ (mem_cons_of_mem _ hv)))

lemma armSoft (e n : ℕ) : ∀ a ∈ halfArm e n, a≤1 := by
  intro a ha
  simp [halfArm] at ha
  omega

def critical (a b : ℕ) := outer (2 :: (replicate a 1 ++ 0 :: replicate b 1))

lemma criticalFit {a b : ℕ} (u v : List ℕ)
    (hu : u.length=a) (hv : v.length=b) (su : ∀ x ∈ u, x≤1) (sv : ∀ x ∈ v, x≤1)
    {c z : ℕ} (hc : c≤1) (hz : 1≤z ∧ z≤2)
    (H : Small (inner (0::(u ++ z::v))) c) :
    Small (critical a b) 3 := by
  subst a b
  have T : Fits (2::(replicate u.length 1 ++ 0::replicate v.length 1))
      (0::(u++z::v)) := .step (.inr rfl) ((soft su).cat (.step (by omega) (soft sv)))
  exact (ring2 T (by simp <;> omega) (by simp [outer] <;> omega) H).mono (by omega)

lemma opposite {a : ℕ} (h : 2≤a) : Small (critical a a) 3 := by
  by_cases h2 : a=2
  · subst a
    exact criticalFit [1,0] [0,1] rfl rfl
      (by simp) (by simp) (c := 1) (z := 1) (by omega) (by omega)
      (innerRot (l := [1]) (m := [0,1,0,1,0]) threeAtCenter)
  obtain ⟨e,t,he,eq⟩ : ∃ e t : ℕ, (e=2 ∨ e=3) ∧ a=2*t+e+1 := by
    by_cases p : a%2=0
    · exact ⟨3,(a-4)/2,.inr rfl,by omega⟩
    · exact ⟨2,(a-3)/2,.inl rfl,by omega⟩
  let u := halfArm e t
  have len : u.length=a := by simp [u,halfArm] <;> omega
  have H := innerRot (l := 2::u) (m := 0::u.reverse) (bent he t)
  exact criticalFit u.reverse u (by simpa only [length_reverse] using len) len
    (fun z hz => armSoft e t z (mem_reverse.mp hz)) (armSoft e t)
    (c := 0) (z := 2) (by omega) (by omega) H

lemma markStrip {a b n : ℕ} (u v : List ℕ) (len : u.length + n + v.length = a+b+1)
    (pos : u.length ≤ a ∧ a < u.length+n)
    (su : ∀ x ∈ u, x≤1) (sv : ∀ x ∈ v, x≤1)
    (H : Small (inner (0::(u ++ replicate n 1 ++ v))) 0) : Small (critical a b) 3 := by
  let r := a-u.length
  let s := n-r-1
  have eq : n = r+(s+1) := by unfold s r; omega
  refine criticalFit (u++replicate r 1) (replicate s 1++v)
    (by simp only [length_append,length_replicate]; unfold r; omega)
    (by simp only [length_append,length_replicate]; unfold s r; omega)
    ?_ ?_ (c := 0) (z := 1) (by omega) (by omega) ?_
  · intro x hx
    rcases mem_append.mp hx with h|h
    · exact su _ h
    · exact le_of_eq (mem_replicate.mp h).2
  · intro x hx
    rcases mem_append.mp hx with h|h
    · exact le_of_eq (mem_replicate.mp h).2
    · exact sv _ h
  · rw [eq,replicate_add,replicate_succ] at H
    simpa only [append_assoc,cons_append] using H

set_option maxHeartbeats 2000000 in
lemma staggered {a b t e : ℕ} (he : e=2 ∨ e=3) (ht : 1≤t) (sz : a+b=2*t+e) :
    Small (critical a b) 3 := by
  let I := replicate t 1
  let Z := replicate e 0
  have hi : I.length = t := length_replicate
  have hz : Z.length = e := length_replicate
  have si : ∀ x ∈ I, x≤1 := fun _ hx => le_of_eq (mem_replicate.mp hx).2
  have szero : ∀ x ∈ Z, x≤1 := by
    intro x h
    have := (mem_replicate.mp h).2
    omega
  have h : Small (inner (0::0::(I++Z++I))) 0 := by
    simpa only [I,Z,show replicate 2 (0:ℕ) = [0,0] from rfl,cons_append,nil_append] using straight he ht
  have shifted : Small (inner (0::(I++Z++I++[0]))) 0 := by
    exact innerRot (l := [0]) (m := 0::(I++Z++I)) h
  by_cases p0 : a=0
  · refine markStrip (n := t) [] (Z++I++[0]) (by simp <;> omega)
      (by simp <;> omega) (by simp) ?_ ?_
    · intro x hx
      simp [Z,I] at hx
      omega
    · simpa only [I,nil_append,append_assoc] using shifted
  by_cases p1 : a≤t
  · refine markStrip (n := t) [0] (Z++I) (by simp <;> omega)
      (by simp <;> omega) (by simp) ?_ ?_
    · intro x hx
      exact (mem_append.mp hx).elim (szero x) (si x)
    · simpa only [I,cons_append,nil_append,append_assoc] using h
  by_cases p2 : t+e<a
  · refine markStrip (n := t) (0::(I++Z)) [] (by simp <;> omega)
      (by simp <;> omega) ?_ (by simp) ?_
    · intro x hx
      simp [Z,I] at hx
      omega
    · simpa only [I,cons_append,append_nil] using h
  by_cases p3 : t+e=a
  · refine markStrip (n := t) (I++Z) [0] (by simp <;> omega)
      (by simp <;> omega) ?_ (by simp) shifted
    intro x hx
    exact (mem_append.mp hx).elim (si x) (szero x)
  rcases he with e2|e3
  · have u : b=a := by omega
    subst b
    exact opposite (by omega)
  have vz : Z = [0,0,0] := by unfold Z; rw [e3] <;> rfl
  rw [vz] at h
  by_cases p : a=t+1
  · have u : Small (inner (([0,0]++I) ++ ([0,0,0]++I))) 0 := by
      simpa only [cons_append,nil_append,append_assoc] using h
    refine markStrip (n := t) [0,0] ([0,0]++I) (by simp <;> omega)
      (by simp <;> omega) (by simp) ?_ ?_
    · intro x hx
      simp [I] at hx
      omega
    · simpa only [cons_append,nil_append,append_assoc,I] using innerRot u
  · have u : Small (inner (([0,0]++I++[0,0]) ++ (0::I))) 0 := by
      simpa only [cons_append,nil_append,append_assoc] using h
    refine markStrip (n := t) (I++[0,0]) [0,0] (by simp <;> omega)
      (by simp <;> omega) ?_ (by simp) ?_
    · intro x hx
      simp [I] at hx
      omega
    · simpa only [cons_append,nil_append,append_assoc,I] using innerRot u

lemma criticalCap {a b : ℕ} (h : 4≤a+b) : Small (critical a b) 3 := by
  by_cases e : (a+b)%2=0
  · exact staggered (e := 2) (t := (a+b-2)/2) (.inl rfl) (by omega) (by omega)
  · exact staggered (e := 3) (t := (a+b-3)/2) (.inr rfl) (by omega) (by omega)

lemma alternatingLarge {n : ℕ} (h : 6≤n) : Small (fall n) 2 := by
  obtain ⟨e,t,he,ht,sz⟩ :
      ∃ e t : ℕ, (e=2 ∨ e=3) ∧ 1≤t ∧ n=2+2*t+e := by
    by_cases a : n%2=0
    · exact ⟨2,(n-4)/2,.inl rfl,by omega,by omega⟩
    · exact ⟨3,(n-5)/2,.inr rfl,by omega,by omega⟩
  let L := replicate 2 0 ++ replicate t 1 ++ replicate e 0 ++ replicate t 1
  have hl : L.length=n := by simp [L] <;> omega
  have T : Fits (replicate n 1) L := by
    rw [← hl]
    apply soft
    intro a ha
    simp [L] at ha
    omega
  simpa only [outerOnes,Nat.add_zero] using
    ring2 T (by simp <;> omega) (by simp <;> omega) (straight he ht)

lemma alternatingFive : Small (fall 5) 1 := by
  have h : Small (inner (replicate 5 0)) 0 := by
    rw [innerZeros]; exact Small.face (.inl rfl)
  have T : Fits (replicate 5 1) (replicate 5 0) := Fits.many (.inl rfl) 5
  simpa only [outerOnes] using Small.ring (cost := 1) T
    (by decide) (by decide) (by decide) (by simp) h

lemma sortedCap {a b : ℕ} (h : 6 ≤ a+b) : Small (rise a ++ fall b) 3 := by
  cases a with
  | zero =>
    have hb : 6≤b := by omega
    exact (alternatingLarge hb).mono (by omega)
  | succ a =>
    cases b with
    | zero =>
      have ha := alternatingLarge (n := a+1) (by omega)
      have hh := Small.rot (a := [true]) (b := false::fall a) ha
      simpa [fallRise,riseS] using hh.mono (j := 3) (by omega)
    | succ b =>
      have ht := criticalCap (a := a) (b := b) (by omega)
      have hu : Small ([true,false] ++ (rise (a+1) ++ fall b)) 3 := by
        have p := outCat (replicate a 1) (0::replicate b 1)
        change Small (true::false::false::outer (replicate a 1 ++ 0::replicate b 1)) 3 at ht
        rw [p,outerOnes,outer,outerOnes] at ht
        have q : fall a ++ true::fall b = (fall a ++ [true]) ++ fall b := by simp
        change Small (true::false::false::(fall a ++ true::fall b)) 3 at ht
        rw [q,fallRise] at ht
        exact ht
      rw [fallEnd,← append_assoc]
      exact Small.rot hu

lemma Fits.softLeft (p : ∀ x ∈ l, x ≤ 1) : Fits l (replicate l.length 1) := by
  induction l with
  | nil => exact .nil
  | cons x l ih =>
    rw [length_cons,replicate_succ]
    exact .step (by have := p x (by simp); omega) (ih fun _ h => p _ (mem_cons_of_mem _ h))

def collar (n : ℕ) : ℕ := if n≤5 then 13-2*n else 4

lemma sparseLarge (h : ∀ x ∈ l, x≤1) (le : 5≤l.length) :
    Small (outer l) (collar l.length) := by
  have fit := Fits.softLeft h
  have sz : 3 ≤ (outer l).length := by rw [letters,thOuter]; omega
  by_cases e : l.length=5
  · have bs : Small (inner (replicate l.length 1)) 1 := by
      rw [e,innerOnes]
      exact Small.rot (a := [true]) (b := [false,true,false,true,false,true,false,true,false])
        alternatingFive
    rw [collar,if_pos (show l.length≤5 by omega)]
    exact (ring2 fit (by omega) sz bs).mono (by omega)
  have bs : Small (inner (replicate l.length 1)) 2 := by
    rw [innerOnes]
    obtain ⟨z,hz⟩ := Nat.exists_eq_succ_of_ne_zero (show l.length ≠ 0 by omega)
    rw [hz]
    have ht := Small.rot (a := [true]) (b := false::fall z)
      (alternatingLarge (n := z+1) (by omega))
    simpa [riseS,fallRise] using ht
  rw [collar,if_neg (show ¬l.length≤5 by omega)]
  exact ring2 fit (by omega) sz bs

lemma zeroOfSum (h : ∀ x ∈ l, x≤1) (lt : l.sum < l.length) : 0 ∈ l := by
  induction l with
  | nil => simp at lt
  | cons a l ih =>
    have := h a (by simp)
    by_cases e : a=0
    · simp [e]
    simp only [sum_cons,length_cons] at lt
    exact mem_cons_of_mem _ (ih (fun _ v => h _ (mem_cons_of_mem _ v)) (by omega))

set_option maxHeartbeats 1200000 in
lemma sparseAux (n : ℕ) (h : ∀ x ∈ l, x≤1) (lt : l.sum < l.length)
    (le : 2≤l.length) (sz : 3 ≤ (outer l).length) (bound : 5 ≤ n + l.length) :
    Small (outer l) (collar l.length) := by
  induction n generalizing l with
  | zero => exact sparseLarge h (by omega)
  | succ n ih =>
    by_cases lg : 5≤l.length
    · exact sparseLarge h lg
    obtain ⟨u,v,rfl⟩ := mem_iff_append.mp (zeroOfSum h lt)
    let w := v++u
    have hw : ∀ x ∈ w, x≤1 := by
      intro x hx
      apply h
      rcases mem_append.mp hx with t|t <;> simp [t]
    have len : (u++0::v).length=w.length+1 := by simp [w] <;> omega
    have fit := (Fits.softLeft hw).cat (Fits.one (x := 0) (y := 2) (.inr rfl))
    have wc : (outer (w++[0])).length = (outer (u++0::v)).length := by
      simp [w,outer] <;> omega
    let L := replicate (w.length+1) 1 ++ [0]
    have eq : L.length=w.length+2 := by simp [L]
    have ne : L.sum < L.length := by
      simp [L,List.sum_replicate] <;> omega
    have z : ∀ x ∈ L, x≤1 := by intro x hx; simp [L] at hx; omega
    have zs : 3 ≤ (outer L).length := by rw [letters,thOuter]; omega
    have H := ih z ne (by omega) zs (by omega)
    have cap : Small (inner (replicate w.length 1 ++ [2])) (collar L.length) := by
      have H' : Small ([true] ++ rise (w.length+1)) (collar L.length) := by
        change Small (outer (replicate (w.length+1) 1 ++ [0])) _ at H
        rw [outCat,outerOnes,show outer [0]=[true] from rfl,fallRise] at H
        exact H
      rw [inCat,innerOnes,show inner [2]=[false,true,true] from rfl]
      have t := H'.rot
      rw [riseEnd] at t
      simpa using t
    have p := ring2 fit (by simp only [length_append,length_cons,length_nil]; omega)
      (by omega) cap
    have b : Small (outer (v ++ (u++[0]))) (collar (u++0::v).length) := by
      rw [← append_assoc]
      apply p.mono
      unfold collar
      split_ifs <;> omega
    simpa only [append_assoc,cons_append,nil_append] using outerRot b

lemma sparse (h : ∀ x ∈ l, x≤1) (lt : l.sum < l.length)
    (le : 2≤l.length) (sz : 3 ≤ (outer l).length) :
    Small (outer l) (collar l.length) := sparseAux 5 h lt le sz (by omega)

/- Pair sorting with explicitly controlled port heights. -/

structure Move (K : ℕ) (s : Word) (l : List ℕ) (t : Word) (m : List ℕ) : Prop where
  src : l.length = th s
  dst : m.length = th t
  go : ∀ (a : Word) (u : List ℕ), u.length = th a →
    Build (t++a) (m++u) K → Build (s++a) (l++u) K

lemma Move.run (h : Move k a l b m) (H : Build b m k) : Build a l k := by
  simpa only [append_nil] using h.go [] [] rfl (by simpa only [append_nil] using H)

lemma Move.trans {c : Word} (h : Move k a l b m) (g : Move k b m c u) :
    Move k a l c u :=
  ⟨h.src,g.dst,fun w z n t => h.go w z n (g.go w z n t)⟩

lemma Move.back (h : Move k a l b m) (s : Word) (w : List ℕ) (e : w.length=th s) :
    Move k (a++s) (l++w) (b++s) (m++w) := by
  refine ⟨by simp [h.src,e],by simp [h.dst,e],?_⟩
  intro t z f H
  simp only [append_assoc] at H ⊢
  exact h.go (s++t) (w++z) (by simp [e,f]) H

lemma Move.front (h : Move k a l b m) (s : Word) (w : List ℕ) (e : w.length=th s) :
    Move k (s++a) (w++l) (s++b) (w++m) := by
  refine ⟨by simp [h.src,e],by simp [h.dst,e],?_⟩
  intro t z f H
  simp only [append_assoc] at H
  have u := H.rotate e (by simp [h.dst,f])
  simp only [append_assoc] at u
  have v := h.go (t++s) (z++w) (by simp [f,e]) u
  rw [← append_assoc,← append_assoc] at v
  have q := v.rotate (by simp [h.src,f]) e
  simpa only [append_assoc] using q

def relax (l m : List ℕ) : Prop :=
  ∀ (c : ℕ → ℕ) (u : List ℕ), Under c u l → Under c u m

lemma relaxAdd (a : x≤y) (b : relax l m) : relax (x::l) (y::m) := by
  intro c u h
  cases u with
  | nil => exact False.elim h
  | cons z u =>
    change c z ≤ x ∧ Under c u l at h
    exact ⟨le_trans h.1 a,b c u h.2⟩

lemma Move.loosen (e : l.length=th a) (f : m.length=th a) (h : relax l m) :
    Move k a l a m := by
  refine ⟨e,f,?_⟩
  intro s z _ H r hr n avoid
  obtain ⟨x,y,rfl,hx,hy⟩ := cutCode hr
  obtain ⟨i,d,F,M,A,q⟩ := H (x++y) (by simp [hx,hy]) n avoid
  refine ⟨i,d,F,M,A,?_⟩
  intro c p u
  have le : (ports x).length=l.length := by simpa only [ports_len,hx,th] using e.symm
  have lf : (ports x).length=m.length := by simpa only [ports_len,hx,th] using f.symm
  rw [ports_cat,underCat le] at u
  refine q c p ?_
  rw [ports_cat,underCat lf]
  exact ⟨h _ _ u.1,u.2⟩

lemma Move.level (e : l.length=th a) (h : ∀ z ∈ l, z ≤ x) :
    Move k a l a (replicate (th a) x) := by
  refine .loosen e length_replicate ?_
  intro c u b
  have hu : u.length=l.length := by
    clear e h
    induction l generalizing u with
    | nil => cases u <;> simp_all [Under]
    | cons y l ih =>
      cases u with
      | nil => exact False.elim b
      | cons z u =>
        change c z ≤ y ∧ Under c u l at b
        rw [length_cons,length_cons,ih u b.2]
  rw [← e,← hu]
  exact underConst _ (underMax b _ h)

lemma Move.uniform (s : Word) (h : x ≤ y) :
    Move k s (replicate (th s) x) s (replicate (th s) y) := by
  refine .level length_replicate ?_
  intro z hz
  exact le_trans (le_of_eq (mem_replicate.mp hz).2) h

def ladder (x : ℕ) : ℕ → List ℕ
  | 0 => []
  | n+1 => (x+n) :: ladder x n

lemma ladderStep (x n : ℕ) : ladder x (n+1) = (x+n)::ladder x n := rfl

@[simp] lemma ladderLen (x n : ℕ) : (ladder x n).length=n := by
  induction n <;> simp_all [ladder]

lemma ladderBound {M : ℕ} (h : x+n ≤ M+1) : ∀ z ∈ ladder x n, z≤M := by
  induction n with
  | zero => simp [ladder]
  | succ n ih =>
    intro z hz
    rw [ladder] at hz
    rcases mem_cons.mp hz with rfl|hz
    · omega
    · exact ih (by omega) _ hz

lemma ladderMore (x n : ℕ) : relax (ladder x n ++ [x]) (ladder x (n+1)) := by
  induction n with
  | zero => exact fun _ _ h => h
  | succ n ih => exact relaxAdd (Nat.le_succ _) ih

lemma cross (h : x+1≤k) : Move k [true,false,false,true] [x,x]
    [false,true,true,false] [x+1,x+1] := by
  refine ⟨by simp,by simp,?_⟩
  intro a u _ H
  exact Build.ear (h := 2) (s := a) (l := u)
    (span2 (x := x) (y := x) (u := x+1) (v := x+1) (by omega) (by omega))
    (by simp) (by simp [gap] <;> omega) H

lemma slide (n : ℕ) (h : x+n≤k) :
    Move k (fall n ++ [false,true]) (ladder x n ++ [x])
      ([false,true] ++ fall n) ((x+n)::ladder (x+1) n) := by
  induction n with
  | zero => exact ⟨rfl,rfl,fun _ _ _ H => H⟩
  | succ n ih =>
    have a := (ih (by omega)).front [true,false] [x+n] (by simp)
    have b := (cross (x := x+n) (k := k) (by omega)).back (fall n) (ladder (x+1) n)
      (by simp)
    rw [fallS,ladderStep x n,ladderStep (x+1) n,show x+1+n=x+n+1 from by omega]
    exact a.trans b

inductive Packed : Word → Prop
  | nil : Packed []
  | lone {s : Word} : Packed s → Packed (true::s)
  | up {s : Word} : Packed s → Packed (false::true::s)
  | down {s : Word} : Packed s → Packed (true::false::s)

lemma Packed.cat (h : Packed a) (t : Packed b) : Packed (a++b) := by
  induction h with
  | nil => exact t
  | lone _ ih => exact .lone ih
  | up _ ih => exact .up ih
  | down _ ih => exact .down ih

lemma Packed.le (h : Packed s) : tw s ≤ th s := by
  induction h <;> simp <;> omega

lemma Packed.extra (h : Packed s) (lt : tw s < th s) :
    ∃ u v : Word, s = u ++ true::v ∧ Packed u ∧ Packed v := by
  induction h with
  | nil => simp at lt
  | lone h _ => exact ⟨[],_,rfl,.nil,h⟩
  | up _ ih =>
    obtain ⟨u,v,h,hu,hv⟩ := ih (by simpa using lt)
    exact ⟨false::true::u,v,by rw [h] <;> rfl,.up hu,hv⟩
  | down _ ih =>
    obtain ⟨u,v,h,hu,hv⟩ := ih (by simpa using lt)
    exact ⟨true::false::u,v,by rw [h] <;> rfl,.down hu,hv⟩

def Clear (s : Word) : Prop := ∃ l, true::s = outer l ∧ ∀ a ∈ l, a≤1

lemma Clear.hi (h : Clear s) : Clear (true::s) := by
  obtain ⟨l,e,b⟩ := h
  exact ⟨0::l,congrArg (List.cons true) e,by
    intro a ha; rcases mem_cons.mp ha with rfl|ha
    · omega
    · exact b _ ha⟩

lemma Clear.up (h : Clear s) : Clear (false::true::s) := by
  obtain ⟨l,e,b⟩ := h
  exact ⟨1::l,congrArg (fun u => true::false::u) e,by
    intro a ha; rcases mem_cons.mp ha with rfl|ha
    · omega
    · exact b _ ha⟩

lemma Clear.rises (h : Clear s) (n : ℕ) : Clear (rise n ++ s) := by
  induction n with
  | zero => exact h
  | succ n ih => exact ih.up

lemma Clear.after (h : Clear s) (n : ℕ) : Clear (fall n ++ true::s) := by
  have e : fall n ++ true::s = true :: (rise n ++ s) := by
    calc
      _ = (fall n ++ [true]) ++ s := by simp
      _ = _ := by rw [fallRise] <;> rfl
  rw [e]
  exact (h.rises n).hi

lemma clearFall (n : ℕ) : Clear (fall n) := by
  refine ⟨0::replicate n 1,by simp [outer],?_⟩
  intro a ha
  simp at ha
  omega

lemma Clear.fill (h : Clear s) (lt : tw (true::s) < th (true::s))
    (le : 2≤th (true::s)) (size : 3≤(true::s).length) :
    Small (true::s) (collar (th (true::s))) := by
  obtain ⟨l,e,b⟩ := h
  rw [e] at lt le size ⊢
  rw [twOuter,thOuter] at lt
  rw [thOuter] at le ⊢
  exact sparse b lt le size

def Ordered (s : Word) : Prop :=
  Clear s ∧ (tw s = th s → ∃ a b : ℕ, s = rise a ++ fall b)

lemma Ordered.up (h : Ordered s) : Ordered (false::true::s) := by
  refine ⟨h.1.up,?_⟩
  intro e
  obtain ⟨u,v,rfl⟩ := h.2 (by simpa using e)
  exact ⟨u+1,v,rfl⟩

lemma Move.pass {M : ℕ} (h : Move k a l b (replicate (th b) M))
    (s : Word) (w : List ℕ) (len : w.length = th s) (ub : ∀ u ∈ w, u ≤ M) :
    Move k (s++a) (w++l) (s++b) (replicate (th (s++b)) M) := by
  have g := (Move.level (k := k) len ub).back b (replicate (th b) M) length_replicate
  rw [replicate_append_replicate,← thCat] at g
  exact (h.front s w len).trans g

set_option maxHeartbeats 1600000 in
lemma Packed.sort (P : Packed s) {x b M K : ℕ} (hx : x≤M)
    (bd : x+b+tw s ≤ M+1) (mk : M≤K) :
    ∃ t : Word, Ordered t ∧ tw t = b+tw s ∧ th t = b+th s ∧
      Move K (fall b ++ s) (ladder x b ++ replicate (th s) x) t (replicate (th t) M) := by
  induction P generalizing x b with
  | nil =>
    refine ⟨fall b,⟨clearFall b,fun _ => ⟨0,b,rfl⟩⟩,by simp,by simp,?_⟩
    simp only [append_nil,thNil,replicate_zero]
    exact Move.level (by simp) (ladderBound (by simpa using bd))
  | @lone s ps ih =>
    obtain ⟨t,ord,p,q,move⟩ := ih (x := x) (b := 0) hx (by simp at bd; omega)
    simp only [zero_add] at p q
    have l := ps.le
    let u := fall b ++ [true]
    have h : Move K s (replicate (th s) x) t (replicate (th t) M) := move
    have w := h.pass u (ladder x b ++ [x]) (by simp [u]) (by
      intro a ha
      rcases mem_append.mp ha with h'|h'
      · exact ladderBound (x := x) (n := b) (M := M) (by omega) _ h'
      · exact (mem_singleton.mp h').le.trans hx)
    refine ⟨u++t,⟨?_,?_⟩,?_,?_,?_⟩
    · simpa [u] using ord.1.after b
    · simp only [u,twCat,thCat,fallTw,fallTh,tw3,th3,twNil,thNil]
      intro e
      omega
    · simp [u,p]
    · simp [u,q] <;> omega
    · simpa only [u,th3,replicate_succ,append_assoc,cons_append,nil_append] using w
  | @down s ps ih =>
    obtain ⟨t,ord,p,q,mv⟩ := ih (x := x) (b := b+1) hx (by simp at bd; omega)
    have m := (Move.loosen (a := fall (b+1)) (k := K) (by simp) (by simp)
      (ladderMore x b)).back s (replicate (th s) x) length_replicate
    refine ⟨t,ord,by simp <;> omega,by simp <;> omega,?_⟩
    have v := m.trans mv
    rw [fallEnd] at v
    simpa only [th3,th2,replicate_succ,append_assoc,cons_append,nil_append] using v
  | @up s ps ih =>
    have bnd : x+b+tw s ≤ M := by simp at bd; omega
    let j := if b=0 then x else x+1
    have jx : x≤j := by unfold j; split <;> omega
    have hj : j≤M := by unfold j; split <;> omega
    have lj : ladder (x+1) b = ladder j b := by
      by_cases h : b=0
      · subst b; rfl
      · simp [j,h]
    obtain ⟨t,ord,p,q,mv⟩ := ih (x := j) (b := b) hj (by unfold j; split <;> omega)
    have w := (slide (x := x) b (k := K) (by omega)).back s (replicate (th s) x)
      length_replicate
    rw [lj] at w
    have v := ((Move.uniform (k := K) s jx).front (fall b) (ladder j b)
      (by simp)).trans mv
    have u := v.pass [false,true] [x+b] (by simp) (by
      intro a ha
      have : a=x+b := by simpa using ha
      omega)
    refine ⟨false::true::t,ord.up,by simp <;> omega,by simp <;> omega,?_⟩
    have w' : Move K (fall b ++ false::true::s) (ladder x b ++ replicate (th (false::true::s)) x)
        ([false,true] ++ (fall b ++ s)) ([x+b] ++ (ladder j b ++ replicate (th s) x)) := by
      simpa only [th2,th3,replicate_succ,append_assoc,cons_append,nil_append] using w
    exact w'.trans u

lemma Packed.critical (P : Packed s) (e : tw s = th s) (h : 6 ≤ th s) :
    Small s (th s + 2) := by
  intro x
  let M := x+(th s-1)
  let K := x+(th s+2)
  obtain ⟨t,o,p,q,m⟩ := P.sort (b := 0) (x := x) (M := M) (K := K)
    (by unfold M; omega) (by unfold M; omega) (by unfold M K; omega)
  have mm : Move K s (replicate (th s) x) t (replicate (th t) M) := m
  refine mm.run ?_
  obtain ⟨a,b,rfl⟩ := o.2 (by omega)
  simp only [thCat,riseTh,fallTh] at q
  exact ((sortedCap (a := a) (b := b) (by omega)) M).mono (by unfold K M; omega)

lemma Packed.excess (P : Packed s) (lt : tw s < th s) (lo : 2 ≤ th s) (sz : 3 ≤ s.length) :
    Small s (tw s-1+collar (th s)) := by
  obtain ⟨u,v,rfl,hu,hv⟩ := P.extra lt
  let a := v++u
  have Pa : Packed a := hv.cat hu
  have p : tw (u++true::v) = tw a := by simp [a,add_comm]
  have q : th (u++true::v) = th a+1 := by simp [a] <;> omega
  rw [p,q]
  apply Small.rot (a := true::v) (b := u)
  change Small (true::a) _
  intro x
  let M := x+(tw a-1)
  let K := x+(tw a-1+collar (th a+1))
  have xM : x ≤ M := by unfold M; omega
  obtain ⟨t,o,pt,qt,m⟩ := Pa.sort (b := 0) (x := x) (M := M) (K := K)
    xM (by unfold M; omega) (by unfold M K; omega)
  simp only [zero_add] at pt qt
  have mm : Move K a (replicate (th a) x) t (replicate (th t) M) := m
  have w := mm.pass [true] [x] (by simp) (by simpa using xM)
  rw [th3]
  change Build (true :: a) (replicate (th a+1) x) K
  refine w.run ?_
  have H := o.1.fill (by simp only [tw3,th3]; omega)
    (by rw [th3]; omega) (by
      have h := letters t
      have b := letters (u++true::v)
      simp only [length_cons]
      omega)
  have eq : K = M+collar (th (true::t)) := by
    rw [th3,qt]
    exact (Nat.add_assoc x _ _).symm
  rw [eq]
  exact H M

/- Classifying a cyclic word, without choosing a preferred starting dart. -/

lemma rotatedParts {l m : List α} (h : l.IsRotated m) :
    ∃ u v, l=u++v ∧ m=v++u := by
  obtain ⟨j,hj,e⟩ := isRotated_iff_mod.mp h
  rw [rotate_eq_drop_append_take hj] at e
  exact ⟨l.take j,l.drop j,(take_append_drop _ _).symm,e.symm⟩

lemma Wit.shift (H : Wit a n) (e : a.IsRotated b) : Wit b n := by
  obtain ⟨u,v,rfl,rfl⟩ := rotatedParts e
  exact H.rot

lemma Small.shift (H : Small a n) (e : a.IsRotated b) : Small b n := by
  obtain ⟨u,v,rfl,rfl⟩ := rotatedParts e
  exact H.rot

lemma turns (h : a.IsRotated b) : tw a = tw b ∧ th a = th b :=
  ⟨counts h.perm false,counts h.perm true⟩

lemma turnGaps (h : l.IsRotated m) : (outer l).IsRotated (outer m) := by
  obtain ⟨u,v,rfl,rfl⟩ := rotatedParts h
  rw [outCat,outCat]
  exact List.isRotated_append

lemma gapsOf (s : Word) : ∃ x t, true::s = outer (x::t) := by
  induction s with
  | nil => exact ⟨0,[],rfl⟩
  | cons a s ih =>
    obtain ⟨x,t,h⟩ := ih
    cases a with
    | true => exact ⟨0,x::t,congrArg (List.cons true) h⟩
    | false =>
      rw [outer] at h
      have e := (List.cons.inj h).2
      exact ⟨x+1,t,by rw [e,outer,replicate_succ] <;> rfl⟩

lemma toGaps (p : 0<th s) : ∃ l : List ℕ, s.IsRotated (outer l) := by
  have ht : true ∈ s := count_pos_iff.mp p
  obtain ⟨a,b,rfl⟩ := mem_iff_append.mp ht
  obtain ⟨x,t,h⟩ := gapsOf (b++a)
  exact ⟨x::t,by rw [← h]; exact List.isRotated_append (l := a) (l' := true::b)⟩

lemma atGap {h : ℕ} (mem : h ∈ l) (len : 2≤l.length) :
    ∃ s, (outer l).IsRotated (gap h s) := by
  obtain ⟨u,v,rfl⟩ := mem_iff_append.mp mem
  have w := turnGaps (List.isRotated_append (l := u) (l' := h::v))
  rw [cons_append] at w
  obtain ⟨x,t,e⟩ := exists_cons_of_ne_nil (l := v++u) (by
    intro he
    have e := congrArg List.length he
    simp only [length_append,length_cons,length_nil] at len e
    omega)
  rw [e,outer,outer] at w
  exact ⟨_,w⟩

lemma gapBound (H : Wit (gap k s) n) (p : 2≤k) : k≤4 := by
  rcases H.peel (.inl p) with ⟨m,j,h,_⟩ | ⟨a,b,m,u,v,_,e,_⟩ <;> omega

lemma gapAccess (H : Wit s n) (le : 2≤th s) (L : s.IsRotated (outer l)) :
    ∀ x ∈ l, x≤4 := by
  intro x hx
  have len := (turns L).2
  rw [thOuter] at len
  obtain ⟨a,h⟩ := atGap hx (by omega)
  by_cases e : 2≤x
  · exact gapBound (H.shift (L.trans h)) e
  · omega

lemma allOne (lo : ∀ x ∈ l, x≤1) (e : l.length≤l.sum) :
    l = replicate l.length 1 := by
  have le : ∀ v : List ℕ, (∀ x ∈ v, x≤1) → v.sum ≤ v.length := by
    intro v
    induction v with
    | nil => simp
    | cons a v ih =>
      intro hv
      have u := ih (fun x hx => hv _ (mem_cons_of_mem _ hx))
      have t := hv a (by simp)
      rw [sum_cons,length_cons]
      omega
  induction l with
  | nil => rfl
  | cons a l ih =>
    have s := lo a (by simp)
    have h : ∀ x ∈ l, x≤1 := fun x hx => lo x (mem_cons_of_mem _ hx)
    have t := le l h
    rw [sum_cons,length_cons] at e
    rw [length_cons,replicate_succ]
    exact congrArg₂ List.cons (by omega : a=1) (ih h (by omega))

lemma oneRun (l : List ℕ) (h : ∀ x ∈ l, x≤2) :
    l = replicate l.length 1 ∨
    ∃ a : ℕ, ∃ x t, l = replicate a 1 ++ x::t ∧ (x=0 ∨ x=2) := by
  induction l with
  | nil => exact .inl rfl
  | cons x l ih =>
    by_cases e : x=1
    · subst x
      rcases ih (fun _ he => h _ (mem_cons_of_mem _ he)) with e|⟨a,y,t,eq,hy⟩
      · exact .inl (congrArg (List.cons 1) e)
      · exact .inr ⟨a+1,y,t,congrArg (List.cons 1) eq,hy⟩
    · have := h x (by simp)
      exact .inr ⟨0,x,l,rfl,by omega⟩

lemma packedRise (n : ℕ) : Packed (rise n) := by
  induction n with
  | zero => exact .nil
  | succ n ih => exact .up ih

lemma pairRun (n : ℕ) : Packed (outer (2::(replicate n 1 ++ [0]))) := by
  rw [outer,outCat,outerOnes,show outer [0]=[true] from rfl,fallRise]
  exact .down (.up (packedRise n))

set_option maxHeartbeats 1000000 in
lemma zeroEnd (L : List ℕ) (h : ∀ x ∈ L, x≤2) :
    Packed (outer (L++[0])) ∨
    ∃ u n v, L = u ++ 2 :: (replicate n 1 ++ 2::v) := by
  induction hn : L.length using Nat.strong_induction_on generalizing L with
  | h n ih =>
    cases L with
    | nil => exact .inl (.lone .nil)
    | cons x l =>
      have hx := h x (by simp)
      have hl : ∀ a ∈ l, a≤2 := fun _ ha => h _ (mem_cons_of_mem _ ha)
      rw [length_cons] at hn
      by_cases e : x=2
      · subst x
        rcases oneRun l hl with w|⟨j,a,v,w,ha⟩
        · left
          rw [cons_append,w]
          exact pairRun _
        rcases ha with rfl|rfl
        · subst l
          have hv : ∀ x ∈ v, x≤2 := fun x hx => hl x (by simp [hx])
          have lt : v.length<n := by simp only [length_append,length_replicate,length_cons] at hn; omega
          rcases ih v.length lt v hv rfl with q|⟨u,k,w,eq⟩
          · left
            simpa only [← outCat,cons_append,append_assoc,nil_append] using (pairRun j).cat q
          · exact .inr ⟨2::(replicate j 1 ++ 0::u),k,w,by simp [eq]⟩
        · exact .inr ⟨[],j,v,congrArg (List.cons 2) w⟩
      rcases ih l.length (by omega) l hl rfl with q|⟨u,k,w,eq⟩
      · left
        rcases (show x=0 ∨ x=1 by omega) with rfl|rfl
        · exact .lone q
        · exact .down q
      · exact .inr ⟨x::u,k,w,congrArg (List.cons x) eq⟩

def train (n : ℕ) (s : Word) : Word := gap 2 (rise n ++ false::false::true::s)
def wrap (n : ℕ) : Word := gap 2 (rise (n+1) ++ [false])

lemma trainGap (t : List ℕ) (n : ℕ) (x : ℕ) :
    outer (2::(replicate n 1 ++ 2 :: x :: t)) =
      train n (replicate x false ++ outer t) := by
  rw [outer,outCat,outerOnes,outer,outer]
  have h (u : Word) : fall n ++ true :: u = true :: (rise n ++ u) := by
    calc
      _ = (fall n ++ [true]) ++ u := by simp
      _ = _ := by rw [fallRise] <;> rfl
  rw [h] <;> rfl

lemma wrapGap (n : ℕ) : outer (2::replicate (n+2) 1) = wrap n := by
  change outer (2::replicate (n+1+1) 1) = wrap n
  rw [outer,outerOnes,fallS,wrap,riseFall] <;> rfl

inductive Kind (s : Word) (B : ℕ) : Prop
  | paired {a : Word} : s.IsRotated a → Packed a → Kind s B
  | long {k : ℕ} {a : Word} : 3≤k → k≤B → s.IsRotated (gap k a) → Kind s B
  | wave {k : ℕ} {a : Word} : s.IsRotated (train k a) → Kind s B
  | around {k : ℕ} : s.IsRotated (wrap k) → Kind s B

lemma Kind.turn {B : ℕ} (h : a.IsRotated b) (m : Kind b B) : Kind a B := by
  cases m with
  | paired u v => exact .paired (h.trans u) v
  | long p w u => exact .long p w (h.trans u)
  | wave u => exact .wave (h.trans u)
  | around u => exact .around (h.trans u)

set_option maxHeartbeats 1300000 in
lemma gapCases (l : List ℕ) (ll : 2≤l.length)
    (ok : 6≤l.sum ∨ l.sum<l.length) {B : ℕ} (up : ∀ x ∈ l, x≤B) : Kind (outer l) B := by
  by_cases big : ∃ x ∈ l, 3≤x
  · obtain ⟨x,hx,h⟩ := big
    obtain ⟨s,e⟩ := atGap hx ll
    exact .long h (up _ hx) e
  have ub : ∀ x ∈ l, x≤2 := by
    intro x hx
    by_contra h
    exact big ⟨x,hx,by omega⟩
  by_cases zero : 0 ∈ l
  · obtain ⟨u,v,rfl⟩ := mem_iff_append.mp zero
    have p : (u ++ 0::v).IsRotated ((v++u)++[0]) := by
      have h1 : u ++ 0 :: v = (u ++ [0]) ++ v := by simp
      have h2 : (v ++ u) ++ [0] = v ++ (u ++ [0]) := by simp
      rw [h1, h2]
      exact List.isRotated_append
    have bd : ∀ x ∈ v++u, x≤2 := by
      intro x hx
      apply ub
      rcases mem_append.mp hx with hx|hx <;> simp [hx]
    apply Kind.turn (turnGaps p)
    rcases zeroEnd _ bd with H|⟨a,k,b,e⟩
    · exact .paired (.refl _) H
    rw [e]
    have rot := List.isRotated_append (l := a)
      (l' := 2::(replicate k 1 ++ 2::(b++[0])))
    have h := turnGaps rot
    obtain ⟨x,t,he⟩ := exists_cons_of_ne_nil (l := b++[0]++a) (by simp)
    simp only [cons_append,append_assoc,nil_append] at he h
    rw [he,trainGap] at h
    exact .wave (by simpa only [cons_append,append_assoc] using h)
  rcases oneRun l ub with e|⟨a,x,v,e,hx⟩
  · rw [e,outerOnes]
    have pk (n : ℕ) : Packed (fall n) := by
      induction n with
      | zero => exact .nil
      | succ n ih => exact .down ih
    exact .paired (.refl _) (pk _)
  have x2 : x=2 := hx.resolve_left (fun hz => zero (by simp [e,hz]))
  subst x
  let w := v++replicate a 1
  have ro : l.IsRotated (2::w) := by
    rw [e]
    exact List.isRotated_append
  have rt := turnGaps ro
  have nd : 0 ∉ w := fun h => zero (ro.mem_iff.mpr (mem_cons_of_mem _ h))
  have b : ∀ x ∈ w, x≤2 := fun x h => ub x (ro.mem_iff.mpr (mem_cons_of_mem _ h))
  have ne : 3 ≤ (2::w).length := by
    have le := ro.perm.length_eq
    have su : l.sum = (2::w).sum := ro.perm.sum_eq
    have k : w.sum ≤ 2*w.length := by
      have aux (u : List ℕ) (t : ∀ x ∈ u, x≤2) : u.sum ≤ 2*u.length := by
        induction u with
        | nil => simp
        | cons z u ih =>
          have q := ih (fun _ h => t _ (mem_cons_of_mem _ h))
          have := t z (by simp)
          rw [sum_cons,length_cons]
          omega
      exact aux w b
    have low : (2::w).length ≤ (2::w).sum := by
      have aux (u : List ℕ) (t : 0 ∉ u) : u.length ≤ u.sum := by
        induction u with
        | nil => simp
        | cons z u ih =>
          simp only [mem_cons,not_or] at t
          have := ih t.2
          rw [sum_cons,length_cons]
          omega
      have := aux w nd
      rw [sum_cons,length_cons]
      omega
    rw [sum_cons] at su
    simp only [length_cons] at le low ⊢
    rw [sum_cons] at low
    omega
  apply Kind.turn rt
  rcases oneRun w b with he|⟨k,y,t,he,hy⟩
  · have eq : w=replicate (w.length-2+2) 1 := by
      have : w.length-2+2=w.length := by rw [length_cons] at ne; omega
      rwa [this]
    have ep : outer (2::w) = wrap (w.length-2) := by
      exact (congrArg (fun u => outer (2::u)) eq).trans (wrapGap _)
    rw [ep]
    exact .around (.refl _)
  have y2 : y=2 := hy.resolve_left (fun e' => nd (by simp [he,e']))
  subst y
  rw [he]
  cases t with
  | cons z t =>
    rw [trainGap]
    exact .wave (.refl _)
  | nil =>
    have hk : k≠0 := by
      rw [he] at ne
      simp only [length_append,length_cons,length_replicate,length_nil] at ne
      omega
    obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk
    have h := turnGaps (List.isRotated_append (l := 2::replicate (j+1) 1) (l' := [2]))
    have e' : outer ([2] ++ 2::replicate (j+1) 1) =
        train 0 (replicate 1 false ++ outer (replicate j 1)) := trainGap _ 0 1
    rw [e'] at h
    exact .wave h

/- The only disks with at most five twos and at least as many twos
as threes are a pentagon and the alternating ten-cycle cap. -/

def Tiny (s : Word) : Prop := tw s = 5 ∧ (th s = 0 ∨ s.IsRotated (fall 5))

lemma rotFive (h : s.IsRotated (fall 5)) : s=fall 5 ∨ s=rise 5 := by
  obtain ⟨k,rfl⟩ := h.symm
  have aux : ∀ n : ℕ, ∀ a : Word, a=fall 5 ∨ a=rise 5 →
      a.rotate n=fall 5 ∨ a.rotate n=rise 5 := by
    intro n
    induction n with
    | zero => intro a e; simpa using e
    | succ n ih =>
      intro a e
      rcases e with rfl|rfl
      · change (true::false::fall 4).rotate (n+1)=fall 5 ∨
          (true::false::fall 4).rotate (n+1)=rise 5
        rw [rotate_cons_succ]
        exact ih _ (.inr rfl)
      · change (false::true::rise 4).rotate (n+1)=fall 5 ∨
          (false::true::rise 4).rotate (n+1)=rise 5
        rw [rotate_cons_succ]
        exact ih _ (.inl rfl)
  exact aux k _ (.inl rfl)

lemma apartLow (h : apart s) : apart (false::s) := by
  intro a b e
  cases a with
  | nil => simp at e
  | cons z a => exact h a b (List.cons.inj e).2

lemma apartFall (n : ℕ) : apart (fall n) := by
  induction n with
  | zero =>
    intro a b e
    simp at e
  | succ n ih =>
    intro a b e
    cases a with
    | nil => simp [fallS] at e
    | cons z a => exact apartLow ih a b (List.cons.inj e).2

set_option maxHeartbeats 1400000 in
lemma tinyPeel {h : ℕ}
    (ind : ∀ j<n, ∀ s, Wit s j → tw s≤5 → th s≤tw s → Tiny s)
    (W : Wit (gap h s) n) (le : tw (gap h s)≤5) (bal : th (gap h s)≤tw (gap h s))
    (test : 2≤h ∨ h=1 ∧ apart s ∧ tw (gap h s)≤4) : False := by
  have hp : 2≤h ∨ h=1 ∧ apart s := by
    rcases test with t|⟨e,p,_⟩
    · exact .inl t
    · exact .inr ⟨e,p⟩
  simp only [gap,tw3,twCat,twLo,th3,thCat,thLo] at le bal test
  rcases W.peel hp with ⟨m,j,sz,len,w⟩ | ⟨a,b,m,u,v,rfl,em,eq,ha,hb⟩
  · have ok := ind j (by omega) _ w
      (by simp [hollow] <;> omega) (by simp [hollow] <;> omega)
    obtain ⟨p,q⟩ := ok
    simp only [hollow,tw2,twCat,twHi] at p
    rcases q with q|q
    · simp only [hollow,th2,thCat,thHi] at q
      omega
    have a := (turns q).2
    simp only [hollow,th2,thCat,thHi,fallTh] at a
    have mm : 2 ≤ m := by omega
    have first : (hollow m s).take 3 = [false,true,true] := by
      obtain ⟨t,rfl⟩ := Nat.exists_eq_add_of_le mm
      rw [hollow,replicate_add] <;> rfl
    rcases rotFive q with e|e <;> rw [e] at first <;> revert first <;> decide
  · have x := ha.curvature
    have y := hb.curvature
    simp only [closeWord,gap,tw2,tw3,twCat,twNil,twLo,th2,th3,thCat,thNil,thLo] at le bal x y
    have A := (ind u (by omega) _ ha
      (by simp [closeWord] <;> omega) (by simp [closeWord] <;> omega)).1
    have B := (ind v (by omega) _ hb
      (by simp [closeWord] <;> omega) (by simp [closeWord] <;> omega)).1
    simp only [closeWord,tw2,twCat,twNil] at A B
    omega

lemma Wit.tiny (W : Wit s n) (le : tw s≤5) (bal : th s≤tw s) : Tiny s := by
  induction n using Nat.strong_induction_on generalizing s with
  | h n ih =>
    have ne := W.notOne
    by_cases z : th s=0
    · have a := W.noThrees z
      have b := letters s
      exact ⟨by omega,.inl z⟩
    obtain ⟨u,e⟩ := toGaps (s := s) (by omega)
    obtain ⟨p,q⟩ := turns e
    rw [twOuter] at p
    rw [thOuter] at q
    have small : ∀ x ∈ u, x≤1 := by
      intro x hx
      by_contra h
      obtain ⟨a,t⟩ := atGap hx (by omega)
      have H := e.trans t
      have j := turns H
      exact tinyPeel (fun k lt b hb hp hq => ih k lt (s := b) hb hp hq) (W.shift H)
        (by omega) (by omega) (.inl (by omega))
    have A := allOne small (by omega)
    have r : s.IsRotated (fall u.length) := e.trans
      (by rw [← outerOnes,← A] <;> exact .refl _)
    have x := (turns r).1
    rw [fallTw] at x
    by_cases a : u.length=5
    · rw [a] at r
      exact ⟨by omega,.inr r⟩
    have h : ∃ j, u.length=j+2 := ⟨u.length-2,by omega⟩
    obtain ⟨j,hj⟩ := h
    rw [hj] at r
    have v : Wit (gap 1 (false::fall j)) n := W.shift r
    have h' : tw (gap 1 (false::fall j)) ≤ 4 := by simp [gap] <;> omega
    exact (tinyPeel (fun k lt b hb hp hq => ih k lt (s := b) hb hp hq) v (by omega)
      (by simp [gap] <;> omega) (.inr ⟨rfl,apartLow (apartFall j),h'⟩)).elim

/- A strip of faces between two double gaps. The two moving ends
have separate height budgets. A long strip costs just two. -/

def stub (z : ℕ) : Word := false :: replicate z true
def nextRim (n : ℕ) (s : Word) : Word :=
  true::false::(rise n ++ false::false::true::s)
def shorter (n : ℕ) (s : Word) : Word := rise (n+2) ++ false::s

lemma nextTail (n : ℕ) (s a : Word) :
    nextRim n (s++a) = nextRim n s ++ a := by simp [nextRim]

lemma stripWord (n z : ℕ) (s : Word) :
    hollow (z+1) (rise n ++ false::false::true::s) = stub z ++ nextRim n s := by
  rw [hollow,replicate_add]
  simp only [stub,nextRim,cons_append,append_assoc]
  <;> rfl

lemma trainTh (n : ℕ) (s : Word) : th (train n s) = 2+(n+(1+th s)) := by
  simp [train,gap] <;> omega

lemma advance {base cost z : ℕ} {w : List ℕ}
    (hz : z≤1) (hc : 1≤cost) (hx : x+1≤base+cost) (hK : base+cost≤k)
    (len : w.length=th s)
    (H : Build (nextRim n (s++stub z))
      ((base+1)::(replicate n base ++ y::(w++replicate z (base+cost)))) k) :
    Build (train n s) (x::base::(replicate n base ++ y::w)) k := by
  have A : Build (nextRim n s ++ stub z)
      (((base+1)::(replicate n base ++ y::w)) ++ replicate z (base+cost)) k := by
    rw [nextTail] at H
    simpa only [cons_append,append_assoc] using H
  have R := A.rotate (by simp [nextRim,len] <;> omega) (by simp [stub])
  have P : Span x base (replicate z (base+cost) ++ [base+1]) k := by
    rcases (show z=0 ∨ z=1 by omega) with rfl | rfl
    · exact span1 (.inr le_rfl) (by omega)
    · exact span2 ⟨hx,le_rfl⟩ ⟨hK,by omega⟩
  refine Build.ear (s := rise n ++ false::false::true::s) (h := 2) P
    (by simp <;> omega) (by simp [gap] <;> omega) ?_
  rw [length_append,length_replicate,show [base+1].length=1 from rfl,stripWord]
  simpa only [append_assoc,cons_append,nil_append] using R

lemma hexFinal {base cost h : ℕ} {w : List ℕ} (hc : 1≤cost)
    (len : w.length=th s) (hw : ∀ z ∈ w, z≤base+cost) (H : Small (hollow 1 s) h) :
    Build (gap 3 s) ((base+1)::base::w) (base+cost+h) := by
  refine Build.ear (s := s) (h := 3) (w := [base+1]) (l := w)
    (span1 (.inr le_rfl) (by omega)) (.inr rfl) (by simp [gap] <;> omega) ?_
  refine H.useAt (w := base+cost) ?_ ?_ le_rfl
  · simp [hollow,len] <;> omega
  · intro z hz
    change z ∈ (base+1)::w at hz
    rcases mem_cons.mp hz with rfl|hz
    · omega
    · exact hw z hz

lemma shortHex {h : ℕ} (H : Small (hollow 1 s) h) : Small (gap 3 s) (1+h) := by
  intro b
  have A : Build (gap 3 s) (b::b::replicate (th s) b) (b+(1+h)) := by
    refine Build.ear (s := s) (h := 3) (w := [b+1]) (l := replicate (th s) b)
      (span1 (.inr le_rfl) (by omega)) (.inr rfl) (by simp [gap] <;> omega) ?_
    refine H.useAt (w := b+1) (by simp [hollow] <;> omega) ?_ (by omega)
    intro z hz
    simp at hz
    rcases hz with rfl|⟨_,rfl⟩ <;> omega
  rw [show th (gap 3 s) = th s+1+1 by simp [gap],replicate_succ,replicate_succ]
  exact A

lemma shortTail (n : ℕ) (s : Word) :
    shorter (n+1) s = stub 1 ++ shorter n s := rfl

lemma hexTrainWork {base cost h : ℕ} {w : List ℕ} (hc : 1≤cost)
    (hc' : n=0 ∨ 2≤cost) (hx : x+1≤base+cost) (len : w.length=th s)
    (hw : ∀ z ∈ w, z≤base+cost) (H : Small (shorter n s) h) :
    Build (train n s) (x::base::(replicate n base ++ base::w)) (base+cost+h) := by
  induction n generalizing s x w with
  | zero =>
    refine advance (z := 1) le_rfl hc hx (by omega) len ?_
    have T : Small (stub 1 ++ hollow 1 s) h := H
    have R : Small (hollow 1 (s++stub 1)) h := by
      simpa only [hollow,append_assoc,cons_append] using T.rot
    exact hexFinal hc (by simp [len,stub] <;> omega)
      (by
        intro z hz
        rcases mem_append.mp hz with hz|hz
        · exact hw z hz
        · exact le_of_eq (mem_singleton.mp hz)) R
  | succ n ih =>
    refine advance (z := 1) le_rfl hc hx (by omega) len ?_
    rw [shortTail] at H
    have R : Small (shorter n (s++stub 1)) h := by
      simpa only [shorter,append_assoc,cons_append] using H.rot
    exact ih (s := s++stub 1) (x := base+1) (w := w++replicate 1 (base+cost))
      (by omega) (by omega) (by simp [len,stub] <;> omega)
      (by
        intro z hz
        rcases mem_append.mp hz with hz|hz
        · exact hw z hz
        · exact le_of_eq (mem_singleton.mp hz)) R

lemma hexTrain {cost h : ℕ} (hc : 1≤cost) (hc' : n=0 ∨ 2≤cost)
    (H : Small (shorter n s) h) : Small (train n s) (cost+h) := by
  intro b
  have A := hexTrainWork (base := b) (w := replicate (th s) b) (x := b) hc hc'
    (by omega) (by simp) (by intro z hz; exact (mem_replicate.mp hz).2.le.trans (by omega)) H
  rw [trainTh,replicate_add 2 (n+(1+th s)),replicate_add n (1+th s),
    replicate_add 1 (th s),← Nat.add_assoc b cost h]
  exact A

/- Control short rims by the number of twos and the longest gap. -/

lemma entryLe (h : x∈l) : x≤l.sum := by
  obtain ⟨a,b,rfl⟩ := mem_iff_append.mp h
  rw [sum_append,sum_cons]
  omega

def GapsAtMost (s : Word) (b : ℕ) :=
  ∃ l : List ℕ, s.IsRotated (outer l) ∧ ∀ x ∈ l, x≤b

lemma genericGaps (p : 0<th s) : GapsAtMost s (tw s) := by
  obtain ⟨l,h⟩ := toGaps p
  refine ⟨l,h,?_⟩
  rw [(turns h).1,twOuter]
  exact fun _ hx => entryLe hx

lemma twoGaps (p : 2≤th (false::true::false::s)) :
    GapsAtMost (false::true::false::s) (tw (false::true::false::s)-1) := by
  have ht : true ∈ s := count_pos_iff.mp (show 0<th s by simp only [th2,th3] at p; omega)
  obtain ⟨a,b,rfl⟩ := mem_iff_append.mp ht
  obtain ⟨x,l,e⟩ := gapsOf (false::a)
  obtain ⟨y,m,f⟩ := gapsOf (b++[false])
  refine ⟨(x::l)++(y::m),?_,?_⟩
  · rw [outCat,← e,← f]
    have r := isRotated_concat false (true::false::(a++true::b))
    simpa only [append_assoc,cons_append] using r.symm
  · have A := congrArg tw e
    have B := congrArg tw f
    simp only [twOuter,tw3,tw2,twCat,twNil] at A B ⊢
    intro z hz
    rcases mem_append.mp hz with u|u
    · have L := entryLe u
      omega
    · have L := entryLe u
      omega

lemma noTwos (h : tw s=0) : s=replicate s.length true := by
  refine eq_replicate_length.mpr ?_
  intro z hz
  cases z with
  | false => exact absurd hz (count_eq_zero.mp h)
  | true => rfl

lemma onlyTwos (h : th s=0) : s=replicate s.length false := by
  refine eq_replicate_length.mpr ?_
  intro z hz
  cases z with
  | false => rfl
  | true => exact absurd hz (count_eq_zero.mp h)

lemma packZero (h : tw s=0) : Packed s := by
  rw [noTwos h]
  generalize s.length = n
  induction n with
  | zero => exact .nil
  | succ n ih => exact .lone ih

lemma packOne (h : tw s≤1) (p : 1≤th s) : Packed s := by
  induction s with
  | nil => simp at p
  | cons z s ih =>
    cases z with
    | false =>
      simp only [tw2,th2] at h p
      cases s with
      | nil => simp at p
      | cons z s =>
        cases z with
        | false => simp only [tw2] at h; omega
        | true =>
          simp only [tw3] at h
          exact .up (packZero (by omega))
    | true =>
      simp only [tw3,th3] at h p
      by_cases pos : 1≤th s
      · exact .lone (ih h pos)
      have l := letters s
      have e := onlyTwos (s := s) (by omega)
      rcases (show s.length=0 ∨ s.length=1 by omega) with u|u
      · rw [u] at e
        rw [e]
        exact .lone .nil
      · rw [u] at e
        rw [e]
        exact .down .nil

lemma packedFall (n : ℕ) : Packed (fall n) := by
  induction n with
  | zero => exact .nil
  | succ n ih => exact .down ih

lemma shortPacked (h : tw s≤1) (p : tw s+2≤th s) (n : ℕ) :
    ∃ a, (shorter n s).IsRotated a ∧ Packed a := by
  cases s with
  | nil => simp at p
  | cons z s =>
    cases z with
    | true =>
      simp only [tw3,th3] at h p
      refine ⟨_,.refl _,?_⟩
      exact (packedRise (n+2)).cat (.up (packOne h (by omega)))
    | false =>
      simp only [tw2,th2] at h p
      have l := letters s
      obtain ⟨j,hj⟩ : ∃ j : ℕ, s.length=j+2 := ⟨s.length-2,by omega⟩
      have e := noTwos (s := s) (by omega)
      rw [hj,show j+2=j+1+1 from rfl,replicate_succ'] at e
      let u := rise (n+2) ++ false::false::replicate (j+1) true
      have E : shorter n (false::s) = u++[true] := by
        rw [e]
        simp only [shorter,u,cons_append,append_assoc]
      refine ⟨true::u,by rw [E]; exact isRotated_concat _ _,?_⟩
      have R : true::u = fall (n+3) ++ (false::replicate (j+1) true) := by
        have F : true::(rise (n+2)++[false])=fall (n+3) := by rw [riseFall] <;> rfl
        rw [← F]
        simp only [u,cons_append,append_assoc,nil_append]
      rw [R]
      exact (packedFall (n+3)).cat
        (packOne (s := false::replicate (j+1) true) (by simp) (by simp <;> omega))

def fee (p B : ℕ) : ℕ :=
  if p=1 then 9 else if p=0 ∨ p≤3 ∧ B<p then 7 else if p≤4 then 8 else p+4

lemma feeBound {p B : ℕ} (hp : p≤6) : fee p B≤10 := by
  unfold fee
  split_ifs <;> omega

lemma feePair {p B q : ℕ} (lt : p<q) (lo : 2≤p) (hi : 2≤B) :
    p-1+collar q ≤ fee p B := by
  unfold collar fee
  split_ifs <;> omega

lemma feeCut {p B : ℕ} (lo : 4≤p) (hi : p≤6) : fee (p-2) (p-2) ≤ fee p B := by
  unfold fee
  split_ifs <;> omega

lemma feeStep {p B : ℕ} (lo : 3≤p) (hi : p≤6) (u : 4≤p ∨ 3≤B) :
    1+fee (p-1) (p-1-1) ≤ fee p B := by
  unfold fee
  split_ifs <;> omega

lemma feeTrain {p B q : ℕ} (lo : 5≤p) (hi : p≤6) (lt : p≤q) :
    2+(p-1-1+collar q) ≤ fee p B := by
  unfold collar fee
  split_ifs <;> omega

def Few (p : ℕ) := ∀ (s : Word) (B : ℕ), tw s=p → p<th s → 3 ≤ s.length →
  B≤4 → GapsAtMost s B → Small s (fee p B)

lemma fewStep {p B : ℕ} (ih : ∀ j<p, j≤6 → Few j)
    (hi : p≤6) (lt : p-1<th s) (eq : tw s=p-1) (pos : 3≤p) (u : 4≤p ∨ 3≤B)
    (g : 2≤th s → GapsAtMost s (tw s-1)) :
    1+fee (p-1) (p-1-1) ≤ fee p B ∧ Small s (fee (p-1) (p-1-1)) := by
  have sz := letters s
  refine ⟨feeStep pos hi u,ih (p-1) (by omega) (by omega) s (p-1-1) eq lt
    (by omega) (by omega) ?_⟩
  rw [← eq]
  exact g (by omega)

lemma fewLong {p B h : ℕ} (ih : ∀ j<p, j≤6 → Few j)
    (hi : p≤6) (eq : tw (gap h s)=p) (lt : p<th (gap h s)) (lo : 3≤h)
    (ub : h≤B) (bound : B≤4) : Small (gap h s) (fee p B) := by
  simp only [gap,tw3,twCat,twLo,th3,thCat,thLo] at eq lt
  rcases (show h=3 ∨ h=4 by omega) with rfl|rfl
  · obtain ⟨le,A⟩ := fewStep (s := hollow 1 s) (B := B) ih hi
      (by simp [hollow] <;> omega) (by simp [hollow] <;> omega) (by omega)
      (.inr ub) (fun g => twoGaps (s := s) g)
    exact (shortHex A).mono le
  · have q : tw (false::false::s)=p-2 := by simp <;> omega
    have r : p-2<th (false::false::s) := by simp <;> omega
    have l := letters (false::false::s)
    have A := ih (p-2) (by omega) (by omega) (false::false::s) (p-2) q r
      (by omega) (by omega) (by rw [← q]; exact genericGaps (by omega))
    exact (Small.edge (h := 4) (.inr rfl) A).mono (feeCut (by omega) hi)

lemma fewWave {p B : ℕ} (ih : ∀ j<p, j≤6 → Few j)
    (hi : p≤6) (eq : tw (train n s)=p) (lt : p<th (train n s)) :
    Small (train n s) (fee p B) := by
  simp only [train,gap,tw3,twCat,twLo,tw2,riseTw,th3,thCat,thLo,th2,riseTh] at eq lt
  cases n with
  | zero =>
    obtain ⟨le,A⟩ := fewStep (s := shorter 0 s) (B := B) ih hi
      (by simp [shorter] <;> omega) (by simp [shorter] <;> omega) (by omega)
      (.inl (by omega)) (fun g => twoGaps (s := true::false::s) g)
    exact (hexTrain le_rfl (.inl rfl) A).mono le
  | succ n =>
    obtain ⟨a,r,P⟩ := shortPacked (s := s) (by omega) (by omega) (n+1)
    obtain ⟨u,v⟩ := turns r
    simp only [shorter,twCat,tw2,riseTw,thCat,th2,riseTh] at u v
    have sz := letters a
    have A := P.excess (by omega) (by omega) (by omega)
    have L := hexTrain (cost := 2) (by omega) (.inr le_rfl) (A.shift r.symm)
    apply L.mono
    rw [show tw a=p-1 by omega]
    exact feeTrain (by omega) hi (by omega)

set_option maxHeartbeats 1600000 in
lemma few (p : ℕ) (hi : p≤6) : Few p := by
  induction p using Nat.strong_induction_on with
  | h p ih =>
    intro s B eq lt sz bound L
    obtain ⟨l,h,ub⟩ := L
    obtain ⟨u,v⟩ := turns h
    rw [twOuter] at u
    rw [thOuter] at v
    have len := letters s
    have lo : 2≤l.length := by omega
    by_cases low : p≤1 ∨ B≤1
    · have A := sparse (l := l)
        (by intro x hx; have e := ub x hx; have z := entryLe hx; omega)
        (by omega) lo (by rw [← h.perm.length_eq]; exact sz)
      apply (A.shift h.symm).mono
      unfold collar fee
      split_ifs <;> omega
    have K := Kind.turn h (gapCases l lo (.inr (by omega)) ub)
    cases K with
    | paired r P =>
      obtain ⟨w,z⟩ := turns r
      have A := P.excess (by omega) (by omega) (by rw [← r.perm.length_eq]; exact sz)
      apply (A.shift r.symm).mono
      rw [← w,eq]
      exact feePair (by omega) (by omega) (by omega)
    | long a b r =>
      obtain ⟨w,z⟩ := turns r
      exact (fewLong ih hi (w.symm.trans eq) (by omega) a b bound).shift r.symm
    | wave r =>
      obtain ⟨w,z⟩ := turns r
      exact (fewWave (B := B) ih hi (w.symm.trans eq) (by omega)).shift r.symm
    | around r =>
      obtain ⟨w,z⟩ := turns r
      simp only [wrap,gap,tw2,tw3,twCat,twNil,twLo,riseTw,th2,th3,thCat,thNil,thLo,riseTh] at w z
      omega

/- Induction hypotheses available to every shorter disk in a strip. -/

def Pool (s : Word) (D : ℕ) : Prop :=
  ∀ (t : Word) (j : ℕ), Wit t j → t.length+2 ≤ s.length →
    (th s≤tw s → th t≤tw t) → Small t D

lemma Pool.narrow (P : Pool a k) (le : b.length≤a.length)
    (bal : th a≤tw a → th b≤tw b) : Pool b k :=
  fun t j W h g => P t j W (by omega) (fun p => g (bal p))

lemma Pool.turn (P : Pool a k) (r : a.IsRotated b) : Pool b k :=
  P.narrow r.perm.length_eq.ge (by obtain ⟨u,v⟩ := turns r; omega)

lemma Pool.long {h base : ℕ} {w : List ℕ} (P : Pool (gap h s) k)
    (W : Wit (gap h s) n) (lo : 3≤h) (hx : x≤base+1)
    (len : w.length=th s) (hw : ∀ z ∈ w, z≤base+2) (y : ℕ) :
    Build (gap h s) (x::y::w) (base+2+k) := by
  rcases W.peel (.inl (by omega)) with ⟨m,j,sz,_,A⟩ | ⟨a,b,m,u,v,_,em,_⟩
  · have R := P _ j A (by simp [hollow,gap] <;> omega)
      (by simp [hollow,gap] <;> omega)
    rcases (show m=0 ∨ m=1 by omega) with rfl|rfl
    · refine Build.ear (h := h) (s := s) (l := w) (span0 x y _) sz W.size ?_
      exact R.useAt (by simp [hollow,len]) hw le_rfl
    · refine Build.ear (h := h) (s := s) (l := w) (w := [base+2])
        (span1 (.inl (by omega)) (by omega)) sz W.size ?_
      refine R.useAt (w := base+2) (by simp [hollow,len] <;> omega) ?_ le_rfl
      intro z hz
      change z ∈ (base+2)::w at hz
      rcases mem_cons.mp hz with rfl|hz
      · exact le_rfl
      · exact hw _ hz
  · omega

lemma splitWeights (w : List ℕ) (e : w.length=th (a++gap 0 b)) :
    ∃ l m u v, w=l++u::v::m ∧ l.length=th a ∧ m.length=th b := by
  obtain ⟨l,m,rfl,h,g⟩ := splitLength w (a := th a) (b := th b+2)
    (by simp [gap] at e <;> omega)
  cases m with
  | nil => simp at g <;> omega
  | cons u m =>
    cases m with
    | nil => simp only [length_cons,length_nil] at g; omega
    | cons v m =>
      simp only [length_cons] at g
      exact ⟨l,m,u,v,rfl,h,by omega⟩

lemma Pool.splitDisk {u v base : ℕ} {w : List ℕ}
    (P : Pool (gap 2 (a++gap 0 b)) k)
    (A : Wit (closeWord a) u) (B : Wit (closeWord b) v)
    (len : w.length=th (a++gap 0 b)) (hw : ∀ z ∈ w, z≤base+2) (x : ℕ) :
    Build (gap 2 (a++gap 0 b)) (x::base::w) (base+2+k) := by
  have U := A.curvature
  have V := B.curvature
  simp only [closeWord,tw2,twCat,twNil,th2,thCat,thNil] at U V
  have L := P _ u A (by simp [gap,closeWord] <;> omega)
    (by simp [gap,closeWord] <;> omega)
  have R := P _ v B (by simp [gap,closeWord] <;> omega)
    (by simp [gap,closeWord] <;> omega)
  obtain ⟨l,m,c,d,rfl,hl,hm⟩ := splitWeights w len
  exact Build.bridge
    (L.useAt (l := l) (w := base+2) (by simp [closeWord,hl])
      (by intro z hz; exact hw z (mem_append.mpr (.inl hz))) le_rfl)
    (R.useAt (l := m) (w := base+2) (by simp [closeWord,hm])
      (by intro z hz; exact hw z (mem_append.mpr (.inr (by simp [hz])))) le_rfl) hl

lemma nextPool {z : ℕ} (P : Pool (train n s) k) (hz : z≤1) :
    Pool (nextRim n (s++stub z)) k := by
  apply P.narrow
  · simp [nextRim,train,gap,stub] <;> omega
  · simp [nextRim,train,gap,stub] <;> omega

lemma nextWit {z j : ℕ}
    (H : Wit (hollow (z+1) (rise n ++ false::false::true::s)) j) :
    Wit (nextRim n (s++stub z)) j := by
  rw [stripWord] at H
  rw [nextTail]
  exact H.rot

set_option maxHeartbeats 1600000 in
lemma stripStep {j base : ℕ} {w : List ℕ}
    (P : Pool (train n s) k) (W : Wit (train n s) j)
    (hx : x≤base+1) (hy : y≤base+1) (len : w.length=th s)
    (hw : ∀ z ∈ w, z≤base+2)
    (cont : ∀ (a : Word) (t : ℕ) (l : List ℕ), Pool (nextRim n a) k →
      Wit (nextRim n a) t → l.length=th a → (∀ u ∈ l, u≤base+2) →
      Build (nextRim n a) ((base+1)::(replicate n base ++ y::l)) (base+2+k)) :
    Build (train n s) (x::base::(replicate n base ++ y::w)) (base+2+k) := by
    unfold train at W
    rcases W.peel (.inl le_rfl) with ⟨m,t,sz,_,A⟩ | ⟨a,b,m,u,v,e,em,_,A,B⟩
    · obtain ⟨z,rfl,hz⟩ : ∃ z, m=z+1 ∧ z≤1 := ⟨m-1,by omega,by omega⟩
      refine advance (z := z) (cost := 2) hz (by omega) (by omega) (by omega) len ?_
      have Q := nextPool P hz
      have F := nextWit A
      have E : (w++replicate z (base+2)).length=th (s++stub z) := by
        simp [stub,len]
      have G : ∀ a ∈ w++replicate z (base+2), a≤base+2 := by
        intro a ha
        rcases mem_append.mp ha with h | h
        · exact hw _ h
        · exact (mem_replicate.mp h).2.le
      exact cont _ _ _ Q F E G
    · have hm : m=0 := by omega
      subst m
      unfold train at P ⊢
      rw [e] at P ⊢
      refine P.splitDisk A B ?_ ?_ x
      · rw [← e]
        simp [len] <;> omega
      · intro a ha
        rcases mem_append.mp ha with h | h
        · have eq := (mem_replicate.mp h).2
          omega
        · rcases mem_cons.mp h with rfl|h
          · exact le_trans hy (by omega)
          · exact hw _ h

lemma strip {j base : ℕ} {w : List ℕ}
    (P : Pool (train n s) k) (W : Wit (train n s) j)
    (hx : x≤base+1) (hy : y≤base+1) (len : w.length=th s)
    (hw : ∀ z ∈ w, z≤base+2) :
    Build (train n s) (x::base::(replicate n base ++ y::w)) (base+2+k) := by
  induction n generalizing s j x w with
  | zero =>
    refine stripStep P W hx hy len hw ?_
    intro a t l Q F E G
    exact Pool.long (h := 3) (s := a) (base := base)
      (x := base+1) Q F le_rfl le_rfl E G y
  | succ n ih =>
    refine stripStep P W hx hy len hw ?_
    intro a t l Q F E G
    exact ih (s := a) (j := t) (w := l) (x := base+1) Q F le_rfl E G

lemma stripSmall (P : Pool (train n s) k) {j : ℕ} (W : Wit (train n s) j) :
    Small (train n s) (2+k) := by
  intro b
  rw [trainTh,replicate_add 2 (n+(1+th s)),replicate_add n (1+th s),
    replicate_add 1 (th s),← Nat.add_assoc b 2 k]
  exact strip (x := b) (y := b) (base := b) (w := replicate (th s) b)
    P W (by omega) (by omega) (by simp)
    (by intro a ha; have e := (mem_replicate.mp ha).2; omega)

lemma longSmall {h j : ℕ} (P : Pool (gap h s) k) (W : Wit (gap h s) j)
    (lo : 3≤h) : Small (gap h s) (2+k) := by
  intro b
  have A := P.long (base := b) (w := replicate (th s) b) (x := b) W lo (by omega)
    (by simp) (by intro a ha; have e := (mem_replicate.mp ha).2; omega) b
  rw [show th (gap h s)=th s+1+1 by simp [gap],replicate_succ,replicate_succ,
    ← Nat.add_assoc b 2 k]
  exact A

def tailWrap (n : ℕ) := rise (n+1) ++ [false]
def openWrap (n : ℕ) := true::false::tailWrap n

lemma unwrap (n : ℕ) : train n [] = openWrap n ++ [false,true] := by
  simp only [openWrap,tailWrap,riseS,cons_append,append_assoc,nil_append]
  <;> rfl

lemma wrapHex {j : ℕ} (P : Pool (wrap n) k) (W : Wit (hollow 2 (tailWrap n)) j) :
    Small (wrap n) (2+k) := by
  have Q : Pool (train n []) k := by
    apply P.narrow
    · simp [train,wrap,gap] <;> omega
    · simp [train,wrap,gap] <;> omega
  have F : Wit (train n []) j := by
    rw [unwrap]
    exact Wit.rot (a := [false,true]) (b := openWrap n) W
  intro b
  have R := strip (w := []) (x := b+1) (y := b+1) (base := b)
    Q F le_rfl le_rfl rfl (by simp)
  have T : Build (openWrap n ++ [false,true])
      (((b+1)::b::replicate n b)++[b+1]) (b+2+k) := by
    rw [← unwrap]
    simpa only [cons_append] using R
  have U := T.rotate (by simp [openWrap,tailWrap] <;> omega) (by simp)
  have H := Build.ear (s := tailWrap n) (h := 2) (l := b::replicate n b)
    (span2 (x := b) (y := b) (u := b+1) (v := b+1) (k := b+2+k)
      ⟨le_rfl,le_rfl⟩ (by omega))
    (.inr rfl) (by simp [gap] <;> omega) U
  rw [show th (wrap n) = n+1+1+1 by simp [wrap,gap] <;> omega,← Nat.add_assoc]
  exact H

lemma wrapSmall {j : ℕ} (P : Pool (wrap n) k) (W : Wit (wrap n) j)
    (short : ∀ t, Wit (hollow 1 (tailWrap n)) t → Small (hollow 1 (tailWrap n)) (1+k)) :
    Small (wrap n) (2+k) := by
  change Wit (gap 2 (tailWrap n)) j at W
  rcases W.peel (.inl le_rfl) with ⟨m,t,sz,_,H⟩ | ⟨a,b,m,u,v,e,em,_⟩
  · rcases (show m=1 ∨ m=2 by omega) with rfl|rfl
    · exact (smallPent (short t H)).mono (by omega)
    · exact wrapHex P H
  · have hm : m=0 := by omega
    subst m
    have h : apart (tailWrap n) := by
      rw [tailWrap,riseFall]
      exact apartLow (apartFall _)
    exact (h a b e).elim

/- The main induction. The stronger estimate when th ≤ tw avoids
losing two units in small disks obtained by splitting. -/

def budget (s : Word) : ℕ :=
  if th s ≤ tw s then s.length-3 else max (s.length-3) 10

def Before (s : Word) : Prop :=
  ∀ (t : Word) (j : ℕ), Wit t j → t.length<s.length → Small t (budget t)

lemma Before.makePool (ih : Before s) (enough : th s≤tw s ∨ 15 ≤ s.length) :
    Pool s (s.length-5) := by
  intro t j W h g
  apply (ih t j W (by omega)).mono
  have ht := W.size
  by_cases b : th t≤tw t
  · rw [budget,if_pos b] <;> omega
  · have nn : 15 ≤ s.length := enough.resolve_left (fun e => b (g e))
    rw [budget,if_neg b] <;> omega

lemma Before.wrapped (ih : Before s) (r : s.IsRotated (wrap n)) {j : ℕ}
    (W : Wit (hollow 1 (tailWrap n)) j) : Small (hollow 1 (tailWrap n)) (1+(s.length-5)) := by
  have eq := r.perm.length_eq
  simp only [wrap,gap,length_cons,length_append,length_replicate,riseLen,length_nil] at eq
  apply (ih _ j W (by simp [hollow,tailWrap] <;> omega)).mono
  have b : th (hollow 1 (tailWrap n))≤tw (hollow 1 (tailWrap n)) := by
    simp [hollow,tailWrap] <;> omega
  rw [budget,if_pos b]
  simp [hollow,tailWrap] <;> omega

lemma solveLarge {j : ℕ} (W : Wit s j) (ih : Before s)
    (lo : 2≤th s) (hi : 6≤tw s) (enough : th s≤tw s ∨ 15 ≤ s.length)
    (K : Kind s 4) : Small s (budget s) := by
  have eq := letters s
  have P := ih.makePool enough
  have ub : 2+(s.length-5)≤budget s := by unfold budget; split <;> omega
  cases K with
  | @paired a r H =>
    obtain ⟨u,v⟩ := turns r
    have e := H.le
    by_cases b : th s≤tw s
    · apply ((H.critical (by omega) (by omega)).shift r.symm).mono
      rw [budget,if_pos b]
      omega
    · apply ((H.excess (by omega) (by omega) (by rw [← r.perm.length_eq]; exact W.size)).shift
        r.symm).mono
      rw [budget,if_neg b,collar,if_neg (show ¬th a≤5 by omega)]
      omega
  | long a _ r =>
    exact ((longSmall (P.turn r) (W.shift r) a).shift r.symm).mono ub
  | wave r =>
    exact ((stripSmall (P.turn r) (W.shift r)).shift r.symm).mono ub
  | around r =>
    exact ((wrapSmall (P.turn r) (W.shift r) (fun _ w => ih.wrapped r w)).shift r.symm).mono ub

lemma solveStep {j : ℕ} (W : Wit s j) (ih : Before s) : Small s (budget s) := by
  have sz := W.size
  have h1 := W.notOne
  have len := letters s
  by_cases zero : th s=0
  · have A := Small.face (W.noThrees zero)
    have E : Small s 0 := by rw [onlyTwos zero]; exact A
    exact E.mono (Nat.zero_le _)
  have lo : 2≤th s := by omega
  by_cases tiny : tw s≤5 ∧ th s≤tw s
  · obtain ⟨_,z|r⟩ := W.tiny tiny.1 tiny.2
    · exact (zero z).elim
    · have u := (turns r).1
      rw [fallTw] at u
      apply (alternatingFive.shift r.symm).mono
      rw [budget,if_pos tiny.2]
      omega
  obtain ⟨l,h⟩ := toGaps (s := s) (by omega)
  have up := gapAccess W lo h
  by_cases small : tw s≤6 ∧ tw s<th s
  · apply (few _ small.1 s 4 rfl small.2 sz le_rfl ⟨l,h,up⟩).mono
    rw [budget,if_neg (not_le.mpr small.2)]
    exact le_trans (feeBound small.1) (le_max_right _ _)
  obtain ⟨u,v⟩ := turns h
  rw [twOuter] at u
  rw [thOuter] at v
  exact solveLarge W ih lo (by omega) (by omega)
    (Kind.turn h (gapCases l (by omega) (.inl (by omega)) up))

lemma allLengths (n : ℕ) : ∀ (s : Word) (j : ℕ), s.length=n → Wit s j → Small s (budget s) := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro s j e W
    refine solveStep W ?_
    intro t u H lt
    exact ih t.length (by omega) t u rfl H

lemma shallowOfWit (W : Wit s n) : Small s (max (s.length-3) 10) := by
  apply (allLengths _ s n rfl W).mono
  unfold budget
  split <;> omega

end OMA.S_fullerene_patch_boundary_shallow_solution

open OMA.S_fullerene_patch_boundary_shallow_solution

theorem OMA.solution : type_of% @OMA.S_fullerene_patch_boundary_shallow_solution.main := by
  intro s H
  obtain ⟨r,i,d,f,e,M,_⟩ := H
  have W : Wit s f.length := ⟨r,i,d,f,e,M,rfl⟩
  exact (shallowOfWit W).realize
