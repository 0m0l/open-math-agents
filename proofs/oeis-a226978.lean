import OMAStatements.S_oeis_a226978

open OMA.S_oeis_a226978

namespace TilingCount
open scoped Classical
noncomputable section

abbrev Tile := ℕ × ℕ × ℕ
abbrev Board := Finset Tile

def turn (n : ℕ) (q : Tile) : Tile := (q.2.1, n-q.1-q.2.2, q.2.2)
def flip (q : Tile) : Tile := (q.2.1,q.1,q.2.2)
def Fits (n : ℕ) (q : Tile) := 0 < q.2.2 ∧ q.1 + q.2.2 ≤ n ∧ q.2.1 + q.2.2 ≤ n
def Sym (n : ℕ) (D : Board) := ∀ q ∈ D, turn n q ∈ D ∧ flip q ∈ D
def Pack (D : Board) := ∀ q ∈ D, ∀ r ∈ D, ∀ i j, Covers q i j → Covers r i j → q = r
def Full (n : ℕ) (D : Board) := ∀ i < n, ∀ j < n, ∃ q ∈ D, Covers q i j
def Tiled (n : ℕ) (D : Board) := (∀ q ∈ D, Fits n q) ∧ Sym n D ∧ Pack D ∧ Full n D

lemma piece_iff {n q} : q ∈ pieces n ↔ Fits n q := by
  rcases q with ⟨x,y,s⟩
  simp [pieces,Fits,Finset.mem_product]
  omega

lemma packed_iff {n D} : D ∈ (pieces n).powerset.filter (IsSymDissection n) ↔ Tiled n D := by
  classical
  simp only [Finset.mem_filter,Finset.mem_powerset]
  constructor
  · rintro ⟨hs,hc,hy⟩
    have fit : ∀ q ∈ D, Fits n q := fun q h => piece_iff.mp (hs h)
    refine ⟨fit,hy,?_,?_⟩
    · intro q hq r hr i j a b
      have f := fit q hq
      obtain ⟨u,hu⟩ := Finset.card_eq_one.mp (hc i (by unfold Fits at f; unfold Covers at a; omega) j (by unfold Fits at f; unfold Covers at a; omega))
      have one : ∀ t ∈ D, Covers t i j → t = u := by
        intro t ht c
        have h : t ∈ D.filter (fun v => Covers v i j) := Finset.mem_filter.mpr ⟨ht,c⟩
        simpa [hu] using h
      exact (one _ hq a).trans (one _ hr b).symm
    · intro i hi j hj
      obtain ⟨u,hu⟩ := Finset.card_eq_one.mp (hc i hi j hj)
      have : u ∈ D.filter (fun v => Covers v i j) := by simp [hu]
      exact ⟨u, Finset.mem_filter.mp this⟩
  · rintro ⟨fit,hy,pk,full⟩
    refine ⟨fun q h => piece_iff.mpr (fit q h),?_,hy⟩
    intro i hi j hj
    obtain ⟨q,hq,c⟩ := full i hi j hj
    apply Finset.card_eq_one.mpr
    refine ⟨q,Finset.ext fun r => ?_⟩
    simp only [Finset.mem_filter,Finset.mem_singleton]
    exact ⟨fun ⟨hr,b⟩ => pk r hr q hq i j b c, fun e => e ▸ ⟨hq,c⟩⟩

-- Consecutive cuts determine the intervals occupied by diagonal squares.
def Block (C : Finset ℕ) (a b : ℕ) := a ∈ C ∧ b ∈ C ∧ a < b ∧ ∀ k ∈ C, k ≤ a ∨ b ≤ k
def Ruler (n : ℕ) (C : Finset ℕ) := 0 ∈ C ∧ n ∈ C ∧
  ∀ k ∈ C, k ≤ n ∧ n-k ∈ C

lemma block_unique {C a b c d i} (h : Block C a b) (g : Block C c d)
    (ha : a ≤ i) (hb : i < b) (hc : c ≤ i) (hd : i < d) : a = c ∧ b = d := by
  obtain ⟨aC,bC,_,sep⟩ := h
  obtain ⟨cC,dC,_,sep'⟩ := g
  have := sep c cC; have := sep d dC; have := sep' a aC; have := sep' b bC
  omega

lemma block_at {n C} (h : Ruler n C) {i} (hi : i < n) :
    ∃ a b, Block C a b ∧ a ≤ i ∧ i < b := by
  let L := C.filter (· ≤ i)
  let R := C.filter (i < ·)
  have hl : L.Nonempty := ⟨0, Finset.mem_filter.mpr ⟨h.1,Nat.zero_le _⟩⟩
  have hr : R.Nonempty := ⟨n, Finset.mem_filter.mpr ⟨h.2.1,hi⟩⟩
  have l := Finset.mem_filter.mp (Finset.max'_mem L hl)
  have r := Finset.mem_filter.mp (Finset.min'_mem R hr)
  refine ⟨L.max' hl, R.min' hr, ⟨l.1,r.1,lt_of_le_of_lt l.2 r.2,?_⟩,l.2,r.2⟩
  intro k hk
  by_cases hk' : k ≤ i
  · exact Or.inl (Finset.le_max' L k (Finset.mem_filter.mpr ⟨hk,hk'⟩))
  · exact Or.inr (Finset.min'_le R k (Finset.mem_filter.mpr ⟨hk,by omega⟩))

lemma block_mirror {n C a b} (r : Ruler n C) (h : Block C a b) : Block C (n-b) (n-a) := by
  obtain ⟨ha,hb,hab,hs⟩ := h
  have a' := r.2.2 a ha; have b' := r.2.2 b hb
  refine ⟨b'.2,a'.2,by omega,?_⟩
  intro k hk
  have k' := r.2.2 k hk
  have := hs (n-k) k'.2
  omega

lemma both_mem {n D} (h : Sym n D) {x y s} (hq : (x,y,s) ∈ D) :
    (n-x-s,n-y-s,s) ∈ D := (h _ (h _ hq).1).1

lemma xmir_mem {n D} (h : Sym n D) {x y s} (hq : (x,y,s) ∈ D) :
    (n-x-s,y,s) ∈ D := (h _ (h _ hq).1).2

lemma ymir_mem {n D} (h : Sym n D) {x y s} (hq : (x,y,s) ∈ D) :
    (x,n-y-s,s) ∈ D := (h _ (h _ hq).2).1

def cuts (n : ℕ) (D : Board) := insert n ((D.filter (fun q => q.1 = q.2.1)).image Prod.fst)

lemma cut_mem {n D k} : k ∈ cuts n D ↔ k = n ∨ ∃ s, (k,k,s) ∈ D := by
  simp only [cuts,Finset.mem_insert,Finset.mem_image,Finset.mem_filter]
  constructor
  · rintro (hn|⟨⟨x,y,s⟩,⟨hq,h⟩,hk⟩)
    · exact Or.inl hn
    · change x = y at h
      change x = k at hk
      subst y; subst k
      exact Or.inr ⟨_,hq⟩
  · rintro (hn|⟨s,h⟩)
    · exact Or.inl hn
    · exact Or.inr ⟨(_,_,s),⟨h,rfl⟩,rfl⟩

lemma diag_at {n D} (t : Tiled n D) {i} (hi : i < n) :
    ∃ x s, (x,x,s) ∈ D ∧ x ≤ i ∧ i < x+s := by
  obtain ⟨⟨x,y,s⟩,h,c⟩ := t.2.2.2 i hi i hi
  obtain ⟨a,b,d,e⟩ := c
  have eq := t.2.2.1 _ h _ (t.2.1 _ h).2 i i ⟨a,b,d,e⟩ ⟨d,e,a,b⟩
  have : x = y := congrArg Prod.fst eq
  subst y
  exact ⟨x,s,h,a,b⟩

lemma disjoint_diag {n D} (t : Tiled n D) {x s y u} (q : (x,x,s) ∈ D) (r : (y,y,u) ∈ D)
    (h : x < y) : x+s ≤ y := by
  by_contra! hh
  have fit : 0 < u := (t.1 _ r).1
  have eq := t.2.2.1 _ q _ r y y (by change x ≤ y ∧ y < x+s ∧ x ≤ y ∧ y < x+s; omega)
    ⟨le_rfl,by change y < y+u; omega,le_rfl,by change y < y+u; omega⟩
  have : x = y := congrArg Prod.fst eq
  omega

lemma diag_block {n D} (t : Tiled n D) {x s} (q : (x,x,s) ∈ D) : Block (cuts n D) x (x+s) := by
  obtain ⟨hs,hx,_⟩ : 0 < s ∧ x+s ≤ n ∧ x+s ≤ n := t.1 _ q
  refine ⟨cut_mem.mpr (.inr ⟨s,q⟩),?_,by omega,?_⟩
  · apply cut_mem.mpr
    by_cases h : x+s = n
    · exact Or.inl h
    obtain ⟨y,u,r,hy,hu⟩ := diag_at t (lt_of_le_of_ne hx h)
    have : x < y := by
      by_cases e : y < x
      · have := disjoint_diag t r q e; omega
      by_cases e' : y = x
      · subst y
        have eq := t.2.2.1 _ q _ r x x
          ⟨le_rfl,by change x < x+s; omega,le_rfl,by change x < x+s; omega⟩
          ⟨le_rfl,by change x < x+u; omega,le_rfl,by change x < x+u; omega⟩
        have : s = u := congrArg (fun p : Tile => p.2.2) eq
        omega
      omega
    have := disjoint_diag t q r this
    exact Or.inr ⟨u,by simpa [show x+s=y by omega] using r⟩
  · intro k hk
    rcases cut_mem.mp hk with rfl|⟨u,r⟩
    · exact Or.inr hx
    by_cases e : x < k
    · exact Or.inr (disjoint_diag t q r e)
    · exact Or.inl (by omega)

lemma cuts_ruler {n D} (t : Tiled n D) (hn : 0 < n) : Ruler n (cuts n D) := by
  obtain ⟨x,s,q,h,_⟩ := diag_at t hn
  have : x = 0 := by omega
  subst x
  have zero := (diag_block t q).1
  refine ⟨zero,cut_mem.mpr (.inl rfl),?_⟩
  intro k hk
  rcases cut_mem.mp hk with rfl|⟨u,r⟩
  · exact ⟨le_rfl,by simpa using zero⟩
  have f : k+u ≤ n := (t.1 _ r).2.1
  have e := (diag_block t (both_mem t.2.1 r)).2.1
  exact ⟨by omega,by simpa [show n-k-u+u=n-k by omega] using e⟩

def Axis (n : ℕ) (C : Finset ℕ) (q : Tile) :=
  Block C q.1 (q.1+q.2.2) ∧ (q.2.1=q.1 ∨ q.2.1=n-q.1-q.2.2)

lemma axis_mem {n D} (t : Tiled n D) {x y s} (f : Fits n (x,y,s)) :
    Axis n (cuts n D) (x,y,s) → (x,y,s) ∈ D := by
  rintro ⟨bl,hy⟩
  obtain ⟨a,u,q,ha,hu⟩ := diag_at t (i:=x) (by change 0 < s ∧ x+s ≤ n ∧ y+s ≤ n at f; omega)
  obtain ⟨e,b⟩ := block_unique (a:=x) (b:=x+s) bl (diag_block t q) le_rfl bl.2.2.1 ha hu
  subst a
  have : s=u := by omega
  subst u
  change y=x ∨ y=n-x-s at hy
  rcases hy with rfl|rfl
  · exact q
  · exact ymir_mem t.2.1 q

-- Once both diagonal families are known, only off-diagonal nonunit pieces need recording.
def Extra (n : ℕ) (q : Tile) := 1 < q.2.2 ∧ q.2.1 ≠ q.1 ∧ q.2.1 ≠ n-q.1-q.2.2
def extras (n : ℕ) (D : Board) := D.filter (Extra n)

lemma old_split {n D} (t : Tiled n D) {x y s} (q : (x,y,s) ∈ D) (hs : 1 < s) :
    (x,y,s) ∈ extras n D ∨ Axis n (cuts n D) (x,y,s) := by
  by_cases e : y=x
  · subst y; exact Or.inr ⟨diag_block t q,Or.inl rfl⟩
  by_cases g : y=n-x-s
  · have hy : y+s ≤ n := (t.1 _ q).2.2
    have hx : x+s ≤ n := (t.1 _ q).2.1
    have r := ymir_mem t.2.1 q
    rw [show n-y-s=x by omega] at r
    exact Or.inr ⟨diag_block t r,Or.inr g⟩
  exact Or.inl (Finset.mem_filter.mpr ⟨q,hs,e,g⟩)

lemma extras_sym {n D} (t : Tiled n D) : Sym n (extras n D) := by
  rintro ⟨x,y,s⟩ h
  obtain ⟨q,e⟩ := Finset.mem_filter.mp h
  change 1 < s ∧ y≠x ∧ y≠n-x-s at e
  obtain ⟨_,hx,hy⟩ : 0 < s ∧ x+s ≤ n ∧ y+s ≤ n := t.1 _ q
  obtain ⟨a,b⟩ := t.2.1 _ q
  constructor
  · exact Finset.mem_filter.mpr ⟨a,e.1,by change n-x-s≠y; omega,by change n-x-s≠n-y-s; omega⟩
  · exact Finset.mem_filter.mpr ⟨b,e.1,by change x≠y; omega,by change x≠n-y-s; omega⟩

def Sep (C : Finset ℕ) (x y s : ℕ) :=
  ∃ k ∈ C, (x+s ≤ k ∧ k ≤ y) ∨ (y+s ≤ k ∧ k ≤ x)

lemma old_sep_sorted {n D} (t : Tiled n D) (hn : 0 < n) {x y s}
    (hq : (x,y,s) ∈ extras n D) (xy : x ≤ y) :
    ∃ k ∈ cuts n D, x+s ≤ k ∧ k ≤ y := by
  obtain ⟨q,e⟩ := Finset.mem_filter.mp hq
  obtain ⟨hs,_,hy⟩ : 0 < s ∧ x+s ≤ n ∧ y+s ≤ n := t.1 _ q
  obtain ⟨a,b,bl,ay,yb⟩ := block_at (cuts_ruler t hn) (i:=y) (by omega)
  refine ⟨a,bl.1,?_,ay⟩
  by_contra! h
  have bn := ((cuts_ruler t hn).2.2 b bl.2.1).1
  have ab := bl.2.2.1
  have d : (a,a,b-a) ∈ D := axis_mem t (by change 0 < b-a ∧ a+(b-a) ≤ n ∧ a+(b-a) ≤ n; omega)
    ⟨by simpa [Nat.add_sub_of_le (Nat.le_of_lt ab)] using bl,Or.inl rfl⟩
  have eq := t.2.2.1 _ q _ d (max x a) y
    (by change x ≤ max x a ∧ max x a < x+s ∧ y ≤ y ∧ y < y+s; omega)
    (by change a ≤ max x a ∧ max x a < a+(b-a) ∧ a ≤ y ∧ y < a+(b-a); omega)
  have ex : x=a := congrArg Prod.fst eq
  have ey : y=a := congrArg (fun z : Tile => z.2.1) eq
  exact e.2.1 (ey.trans ex.symm)

-- Reflect each coordinate independently to put the tile nearest the lower-left corner.
lemma normalized_mem {n D} (t : Tiled n D) {x y s} (q : (x,y,s) ∈ extras n D) :
    (min x (n-x-s), min y (n-y-s),s) ∈ extras n D := by
  rcases le_total x (n-x-s) with h|h <;> rcases le_total y (n-y-s) with g|g
  · simpa [min_eq_left h,min_eq_left g] using q
  · simpa [min_eq_left h,min_eq_right g] using ymir_mem (extras_sym t) q
  · simpa [min_eq_right h,min_eq_left g] using xmir_mem (extras_sym t) q
  · simpa [min_eq_right h,min_eq_right g] using both_mem (extras_sym t) q

lemma lift_gap {n C x y s k} (r : Ruler n C) (hx : x+s ≤ n) (hy : y+s ≤ n)
    (hk : k ∈ C) (a : min x (n-x-s)+s ≤ k) (b : k ≤ min y (n-y-s)) : Sep C x y s := by
  by_cases h : x ≤ n-x-s
  · exact ⟨k,hk,Or.inl ⟨by omega,by omega⟩⟩
  · exact ⟨n-k,(r.2.2 k hk).2,Or.inr ⟨by omega,by omega⟩⟩

-- For a normalized extra tile, a separating cut is at least 2 and strictly before the middle.
-- Therefore changing the first or middle cut, together with its mirror, preserves separation.
lemma transfer_sep {n D C} (t : Tiled n D) (hn : 0 < n) (r : Ruler n C)
    (stay : ∀ k ∈ cuts n D, 2 ≤ k → 2*k+2 ≤ n → k ∈ C)
    {x y s} (q : (x,y,s) ∈ extras n D) : Sep C x y s := by
  have p := normalized_mem t q
  have f := t.1 _ (Finset.mem_filter.mp q).1
  obtain ⟨_,hx,hy⟩ : 0 < s ∧ x+s ≤ n ∧ y+s ≤ n := f
  have hs : 1 < s := (Finset.mem_filter.mp q).2.1
  rcases le_total (min x (n-x-s)) (min y (n-y-s)) with h|h
  · obtain ⟨k,hk,a,b⟩ := old_sep_sorted t hn p h
    exact lift_gap r hx hy (stay k hk (by omega) (by omega)) a b
  · obtain ⟨k,hk,a,b⟩ := old_sep_sorted t hn ((extras_sym t _ p).2) h
    change min y (n-y-s)+s ≤ k at a
    change k ≤ min x (n-x-s) at b
    obtain ⟨j,hj,hj'⟩ := lift_gap r hy hx (stay k hk (by omega) (by omega)) a b
    exact ⟨j,hj,hj'.symm⟩

lemma sep_diag {C x y s a b i j} (h : Sep C x y s) (bl : Block C a b)
    (q : Covers (x,y,s) i j) (u : a ≤ i ∧ i < b ∧ a ≤ j ∧ j < b) : False := by
  obtain ⟨k,hk,h⟩ := h
  have := bl.2.2.2 k hk
  change x ≤ i ∧ i < x+s ∧ y ≤ j ∧ j < y+s at q
  omega

def solid (n : ℕ) (C : Finset ℕ) (E : Board) := (pieces n).filter (fun q => Axis n C q ∨ q ∈ E)

lemma axis_sym {n C x y s} (r : Ruler n C) (f : Fits n (x,y,s)) (h : Axis n C (x,y,s)) :
    Axis n C (turn n (x,y,s)) ∧ Axis n C (flip (x,y,s)) := by
  obtain ⟨b,e⟩ := h
  change Block C x (x+s) at b
  change y=x ∨ y=n-x-s at e
  obtain ⟨_,hx,hy⟩ : 0 < s ∧ x+s ≤ n ∧ y+s ≤ n := f
  have bm : Block C (n-x-s) (n-x-s+s) := by
    simpa [show n-(x+s)=n-x-s by omega,show n-x-s+s=n-x by omega] using block_mirror r b
  change (Block C y (y+s) ∧ (n-x-s=y ∨ n-x-s=n-y-s)) ∧ Block C y (y+s) ∧ (x=y ∨ x=n-y-s)
  rcases e with rfl|rfl <;> first | exact ⟨⟨b,by omega⟩,b,by omega⟩ | exact ⟨⟨bm,by omega⟩,bm,by omega⟩

lemma fits_sym {n q} (f : Fits n q) : Fits n (turn n q) ∧ Fits n (flip q) := by
  rcases q with ⟨x,y,s⟩
  simp only [Fits,turn,flip] at *
  omega

lemma solid_sym {n C E} (r : Ruler n C) (e : Sym n E) : Sym n (solid n C E) := by
  rintro ⟨x,y,s⟩ h
  obtain ⟨hq,h⟩ := Finset.mem_filter.mp h
  have f := piece_iff.mp hq
  have ⟨ft,ff⟩ := fits_sym f
  rcases h with a|m
  · have ⟨at',af⟩ := axis_sym r f a
    exact ⟨Finset.mem_filter.mpr ⟨piece_iff.mpr ft,Or.inl at'⟩,
      Finset.mem_filter.mpr ⟨piece_iff.mpr ff,Or.inl af⟩⟩
  · exact ⟨Finset.mem_filter.mpr ⟨piece_iff.mpr ft,Or.inr (e _ m).1⟩,
      Finset.mem_filter.mpr ⟨piece_iff.mpr ff,Or.inr (e _ m).2⟩⟩

lemma axis_pack {n C q v i j} (r : Ruler n C) (fq : Fits n q) (fv : Fits n v)
    (aq : Axis n C q) (av : Axis n C v) (cq : Covers q i j) (cv : Covers v i j) : q=v := by
  rcases q with ⟨x,y,s⟩; rcases v with ⟨z,w,u⟩
  have ⟨ex,es⟩ := block_unique aq.1 av.1 cq.1 cq.2.1 cv.1 cv.2.1
  have ⟨ey,_⟩ := block_unique (axis_sym r fq aq).2.1 (axis_sym r fv av).2.1
    cq.2.2.1 cq.2.2.2 cv.2.2.1 cv.2.2.2
  change x=z at ex; change y=w at ey; change x+s=z+u at es
  simp [ex,ey,show s=u by omega]

lemma no_meet {n C E} (symE : Sym n E) (sep : ∀ x y s, (x,y,s) ∈ E → Sep C x y s)
    {x y s a b u i j} (eq' : (x,y,s) ∈ E) (f : Fits n (x,y,s)) (g : Fits n (a,b,u))
    (h : Axis n C (a,b,u)) (cq : Covers (x,y,s) i j) (ca : Covers (a,b,u) i j) : False := by
  obtain ⟨bl,e⟩ := h
  change b=a ∨ b=n-a-u at e
  rcases e with rfl|rfl
  · exact sep_diag (sep _ _ _ eq') bl cq ca
  apply sep_diag (sep _ _ _ (ymir_mem symE eq')) bl (i:=i) (j:=n-1-j)
  · simp only [Fits, Covers] at *; omega
  · simp only [Fits, Covers] at *; omega

lemma solid_pack {n C E} (r : Ruler n C) (p : Pack E) (e : Sym n E)
    (sep : ∀ x y s, (x,y,s) ∈ E → Sep C x y s) : Pack (solid n C E) := by
  rintro ⟨x,y,s⟩ hq ⟨a,b,u⟩ hv i j c d
  obtain ⟨fq,aq⟩ := Finset.mem_filter.mp hq
  obtain ⟨fv,av⟩ := Finset.mem_filter.mp hv
  rcases aq with aq|eq' <;> rcases av with av|ev
  · exact axis_pack r (piece_iff.mp fq) (piece_iff.mp fv) aq av c d
  · exact (no_meet e sep ev (piece_iff.mp fv) (piece_iff.mp fq) aq d c).elim
  · exact (no_meet e sep eq' (piece_iff.mp fq) (piece_iff.mp fv) av c d).elim
  · exact p _ eq' _ ev i j c d

def Blank (S : Board) (i j : ℕ) := ∀ q ∈ S, ¬ Covers q i j
-- Unit squares are forced wherever the prescribed pieces leave a cell uncovered.
def fill (n : ℕ) (S : Board) := S ∪ (pieces n).filter
    (fun q => q.2.2=1 ∧ Blank S q.1 q.2.1)

lemma unit_at {x y i j : ℕ} (h : Covers (x,y,1) i j) : i=x ∧ j=y := by
  change x ≤ i ∧ i < x+1 ∧ y ≤ j ∧ j < y+1 at h
  omega

lemma fill_tiled {n S} (fit : ∀ q ∈ S, Fits n q) (symS : Sym n S) (pk : Pack S) :
    Tiled n (fill n S) := by
  refine ⟨?_,?_,?_,?_⟩
  · intro q h
    rcases Finset.mem_union.mp h with h|h
    · exact fit q h
    · exact piece_iff.mp (Finset.mem_filter.mp h).1
  · rintro ⟨x,y,s⟩ h
    rcases Finset.mem_union.mp h with h|h
    · exact ⟨Finset.mem_union_left _ (symS _ h).1,Finset.mem_union_left _ (symS _ h).2⟩
    obtain ⟨fq,hs,blank⟩ := Finset.mem_filter.mp h
    change s=1 at hs; subst s
    have f := piece_iff.mp fq
    have ⟨ft,ff⟩ := fits_sym f
    constructor
    · apply Finset.mem_union_right
      refine Finset.mem_filter.mpr ⟨piece_iff.mpr ft,rfl,?_⟩
      rintro ⟨a,b,u⟩ hw c
      have h := (symS _ ((symS _ ((symS _ hw).1)).1)).1
      have g := fit _ hw
      apply blank _ h
      simp only [Fits,Covers,turn] at *
      omega
    · apply Finset.mem_union_right
      refine Finset.mem_filter.mpr ⟨piece_iff.mpr ff,rfl,?_⟩
      rintro ⟨a,b,u⟩ hw c
      exact blank _ (symS _ hw).2 ⟨c.2.2.1,c.2.2.2,c.1,c.2.1⟩
  · rintro ⟨x,y,s⟩ h ⟨a,b,u⟩ g i j c d
    rcases Finset.mem_union.mp h with h|h <;> rcases Finset.mem_union.mp g with g|g
    · exact pk _ h _ g i j c d
    · obtain ⟨_,hs,v⟩ := Finset.mem_filter.mp g
      change u=1 at hs; subst u
      obtain ⟨rfl,rfl⟩ := unit_at d
      exact (v _ h c).elim
    · obtain ⟨_,hs,v⟩ := Finset.mem_filter.mp h
      change s=1 at hs; subst s
      obtain ⟨rfl,rfl⟩ := unit_at c
      exact (v _ g d).elim
    · obtain ⟨_,hs,_⟩ := Finset.mem_filter.mp h
      obtain ⟨_,hu,_⟩ := Finset.mem_filter.mp g
      change s=1 at hs; change u=1 at hu; subst s; subst u
      obtain ⟨rfl,rfl⟩ := unit_at c
      obtain ⟨rfl,rfl⟩ := unit_at d
      rfl
  · intro i hi j hj
    by_cases h : Blank S i j
    · refine ⟨(i,j,1),Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨piece_iff.mpr ?_,rfl,h⟩),?_⟩
      · change 0 < 1 ∧ i+1 ≤ n ∧ j+1 ≤ n; omega
      · change i ≤ i ∧ i < i+1 ∧ j ≤ j ∧ j < j+1; omega
    · unfold Blank at h
      push Not at h
      obtain ⟨q,hq,c⟩ := h
      exact ⟨q,Finset.mem_union_left _ hq,c⟩

def make (n : ℕ) (C : Finset ℕ) (E : Board) := fill n (solid n C E)

lemma make_tiled {n D C} (t : Tiled n D) (hn : 0 < n) (r : Ruler n C)
    (stay : ∀ k ∈ cuts n D, 2 ≤ k → 2*k+2 ≤ n → k ∈ C) : Tiled n (make n C (extras n D)) :=
  fill_tiled (fun _ h => piece_iff.mp (Finset.mem_filter.mp h).1) (solid_sym r (extras_sym t))
    (solid_pack r (fun _ h _ g => t.2.2.1 _ (Finset.mem_filter.mp h).1 _ (Finset.mem_filter.mp g).1)
      (extras_sym t) (fun _ _ _ => transfer_sep t hn r stay))

lemma axis_in_make {n C E q} (f : Fits n q) (a : Axis n C q) : q ∈ make n C E :=
  Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨piece_iff.mpr f,Or.inl a⟩)

lemma big_make {n C E q} (h : 1 < q.2.2) : q ∈ make n C E ↔ Fits n q ∧ (Axis n C q ∨ q ∈ E) := by
  constructor
  · intro hm
    rcases Finset.mem_union.mp hm with hs|hu
    · obtain ⟨f,b⟩ := Finset.mem_filter.mp hs
      exact ⟨piece_iff.mp f,b⟩
    · have he : q.2.2 = 1 := (Finset.mem_filter.mp hu).2.1
      omega
  · rintro ⟨f,b⟩
    exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨piece_iff.mpr f,b⟩)

lemma extras_make {n D} (t : Tiled n D) (C : Finset ℕ) :
    extras n (make n C (extras n D)) = extras n D := by
  ext q
  change (q ∈ (make n C (extras n D)).filter (Extra n)) ↔ _
  rw [Finset.mem_filter]
  constructor
  · rintro ⟨h,e⟩
    rcases ((big_make e.1).mp h).2 with ax|hq
    · exact (ax.2.elim e.2.1 e.2.2).elim
    · exact hq
  · intro h
    obtain ⟨hq,e⟩ := Finset.mem_filter.mp h
    exact ⟨(big_make e.1).mpr ⟨t.1 _ hq,Or.inr h⟩,e⟩

lemma cuts_make {n C E} (r : Ruler n C) (t : Tiled n (make n C E)) : cuts n (make n C E) = C := by
  have mk {a b} (bl : Block C a b) : (a,a,b-a) ∈ make n C E := by
    have bn := (r.2.2 _ bl.2.1).1
    have ab := bl.2.2.1
    apply axis_in_make
    · change 0 < b-a ∧ a+(b-a) ≤ n ∧ a+(b-a) ≤ n; omega
    · exact ⟨by simpa [Nat.add_sub_of_le (Nat.le_of_lt ab)] using bl,Or.inl rfl⟩
  ext k
  rw [cut_mem]
  constructor
  · rintro (rfl|⟨u,q⟩)
    · exact r.2.1
    obtain ⟨hu,hk,_⟩ : 0 < u ∧ k+u ≤ n ∧ k+u ≤ n := t.1 _ q
    obtain ⟨a,b,bl,ak,kb⟩ := block_at r (i:=k) (by omega)
    have ab := bl.2.2.1
    have eq := t.2.2.1 _ q _ (mk bl) k k
      (by change k ≤ k ∧ k < k+u ∧ k ≤ k ∧ k < k+u; omega)
      (by change a ≤ k ∧ k < a+(b-a) ∧ a ≤ k ∧ k < a+(b-a); omega)
    have e : k=a := congrArg Prod.fst eq
    exact e ▸ bl.1
  · intro hk
    by_cases h : k=n
    · exact Or.inl h
    obtain ⟨a,b,bl,ak,kb⟩ := block_at r (i:=k) (lt_of_le_of_ne (r.2.2 _ hk).1 h)
    have := bl.2.2.2 k hk
    have : a=k := by omega
    subst a
    exact Or.inr ⟨_,mk bl⟩

-- The diagonal cuts and extra pieces together uniquely specify a dissection.
lemma tiled_ext {n D B} (d : Tiled n D) (b : Tiled n B)
    (hc : cuts n D = cuts n B) (he : extras n D = extras n B) : D=B := by
  have big {U V} (u : Tiled n U) (v : Tiled n V)
      (c : cuts n U=cuts n V) (e : extras n U=extras n V)
      {x y s} (hq : (x,y,s) ∈ U) (hs : 1 < s) : (x,y,s) ∈ V := by
    rcases old_split u hq hs with h|h
    · rw [e] at h; exact (Finset.mem_filter.mp h).1
    · rw [c] at h; exact axis_mem v (u.1 _ hq) h
  have incl {U V} (u : Tiled n U) (v : Tiled n V) (c : cuts n U=cuts n V)
      (e : extras n U=extras n V) : U ⊆ V := by
    rintro ⟨x,y,s⟩ hq
    by_cases hs : 1 < s
    · exact big u v c e hq hs
    obtain ⟨f,hx,hy⟩ : 0 < s ∧ x+s ≤ n ∧ y+s ≤ n := u.1 _ hq
    have one : s=1 := by omega
    subst s
    obtain ⟨⟨a,z,m⟩,hr,cv⟩ := v.2.2.2 x (by omega) y (by omega)
    by_cases hm : 1 < m
    · have eq := u.2.2.1 _ hq _ (big v u c.symm e.symm hr hm) x y
        (by change x ≤ x ∧ x < x+1 ∧ y ≤ y ∧ y < y+1; omega) cv
      exact eq ▸ hr
    · have pos : 0 < m := (v.1 _ hr).1
      have : m=1 := by omega
      subst m
      obtain ⟨rfl,rfl⟩ := unit_at cv
      exact hr
  exact Finset.Subset.antisymm (incl d b hc he) (incl b d hc.symm he.symm)

-- The two independently optional orbits of cut positions.
def adjust (n : ℕ) (C : Finset ℕ) (b c : Bool) :=
  (Finset.range (n+1)).filter (fun k => if min k (n-k)=1 then b=true
    else if min k (n-k)=n/2 then c=true else k ∈ C)

lemma adj_mem {n C b c k} : k ∈ adjust n C b c ↔
    k ≤ n ∧ (if min k (n-k)=1 then b=true else if min k (n-k)=n/2 then c=true else k ∈ C) := by
  simp [adjust]

lemma adj_ruler {n C} (hn : 3 < n) (r : Ruler n C) (b c : Bool) : Ruler n (adjust n C b c) := by
  have ne : 0 ≠ n/2 := by omega
  refine ⟨adj_mem.mpr ⟨Nat.zero_le _,by simpa [ne] using r.1⟩,
    adj_mem.mpr ⟨le_rfl,by simpa [ne] using r.2.1⟩,?_⟩
  intro k hk
  obtain ⟨h,m⟩ := adj_mem.mp hk
  refine ⟨h,adj_mem.mpr ⟨by omega,?_⟩⟩
  rw [show n-(n-k)=k by omega,min_comm (n-k) k]
  by_cases a : min k (n-k)=1 <;> by_cases b : min k (n-k)=n/2 <;> simp [a,b] at m ⊢ <;> first | exact m | exact (r.2.2 _ m).2

lemma adj_stay {n C b c k} (h : k ∈ C) (lo : 2 ≤ k) (hi : 2*k+2 ≤ n) : k ∈ adjust n C b c := by
  apply adj_mem.mpr
  have h1 : min k (n-k) ≠ 1 := by omega
  have h2 : min k (n-k) ≠ n/2 := by omega
  simpa [h1,h2] using And.intro (show k ≤ n by omega) h

lemma adj_comp {n C b c d e} : adjust n (adjust n C b c) d e = adjust n C d e := by
  ext k
  simp only [adj_mem]
  by_cases a : min k (n-k)=1 <;> by_cases b : min k (n-k)=n/2 <;> simp [a,b]

lemma adj_bit_one {n C b c} (hn : 3 < n) : (1 ∈ adjust n C b c) ↔ b=true := by
  simp [adj_mem,show 1 ≤ n by omega,show 1 ≤ n-1 by omega]

lemma adj_bit_mid {n C b c} (hn : 3 < n) : (n/2 ∈ adjust n C b c) ↔ c=true := by
  simp [adj_mem,show n/2 ≤ n by omega,show n/2 ≤ n-n/2 by omega,show n/2 ≠ 1 by omega]

lemma adj_original {n C} (r : Ruler n C) :
    adjust n C (decide (1 ∈ C)) (decide (n/2 ∈ C)) = C := by
  ext k
  rw [adj_mem]
  by_cases hk : k ≤ n
  · have eq : min k (n-k) ∈ C ↔ k ∈ C := by
      rcases le_total k (n-k) with h|h
      · simp [min_eq_left h]
      · rw [min_eq_right h]
        exact ⟨fun hm => by simpa [show n-(n-k)=k by omega] using (r.2.2 _ hm).2,
          fun hm => (r.2.2 _ hm).2⟩
    simp only [hk,true_and,decide_eq_true_eq]
    split <;> rename_i hh
    · simpa [hh] using eq
    · split <;> rename_i hm
      · simpa [hm] using eq
      · rfl
  · exact ⟨fun h => (hk h.1).elim,fun h => (hk (r.2.2 _ h).1).elim⟩

def boards (n : ℕ) := (pieces n).powerset.filter (IsSymDissection n)
abbrev T (n : ℕ) := ↥(boards n)
lemma valid {n} (x : T n) : Tiled n x.val := packed_iff.mp x.property
def changeCuts {n} (hn : 3 < n) (x : T n) (b c : Bool) : T n :=
  ⟨make n (adjust n (cuts n x.val) b c) (extras n x.val),
    packed_iff.mpr (make_tiled (valid x) (by omega)
      (adj_ruler hn (cuts_ruler (valid x) (by omega)) b c) (fun _ => adj_stay))⟩

lemma change_cuts {n} (hn : 3 < n) (x : T n) (b c : Bool) :
    cuts n (changeCuts hn x b c).val = adjust n (cuts n x.val) b c :=
  cuts_make (adj_ruler hn (cuts_ruler (valid x) (by omega)) b c) (valid (changeCuts hn x b c))

lemma change_extras {n} (hn : 3 < n) (x : T n) (b c : Bool) :
    extras n (changeCuts hn x b c).val = extras n x.val := extras_make (valid x) _

lemma change_comp {n} (hn : 3 < n) (x : T n) (b c d e : Bool) :
    changeCuts hn (changeCuts hn x b c) d e = changeCuts hn x d e := by
  apply Subtype.ext
  apply tiled_ext (valid _) (valid _)
  · simp only [change_cuts,adj_comp]
  · simp only [change_extras]

lemma change_orig {n} (hn : 3 < n) (x : T n) :
    changeCuts hn x (decide (1 ∈ cuts n x.val)) (decide (n/2 ∈ cuts n x.val)) = x := by
  apply Subtype.ext
  apply tiled_ext (valid _) (valid _)
  · rw [change_cuts,adj_original (cuts_ruler (valid x) (by omega))]
  · exact change_extras _ _ _ _

abbrev Base (n : ℕ) := {x : T n // 1 ∉ cuts n x.val ∧ n/2 ∉ cuts n x.val}

-- Normalize both distinguished cuts to absent, remembering their original states as two bits.
def fourChoices {n} (hn : 3 < n) : T n ≃ Base n × Bool × Bool where
  toFun x := (⟨changeCuts hn x false false,by simp [change_cuts,adj_bit_one hn,adj_bit_mid hn]⟩,
    decide (1 ∈ cuts n x.val), decide (n/2 ∈ cuts n x.val))
  invFun z := changeCuts hn z.1.val z.2.1 z.2.2
  left_inv x := by simp only [change_comp,change_orig]
  right_inv := by
    rintro ⟨⟨x,h1,h2⟩,b,c⟩
    apply Prod.ext
    · apply Subtype.ext
      change changeCuts hn (changeCuts hn x b c) false false = x
      simpa only [change_comp,decide_eq_false h1,decide_eq_false h2] using
        (show changeCuts hn (changeCuts hn x b c) (decide (1 ∈ cuts n x.val))
          (decide (n/2 ∈ cuts n x.val)) = x by rw [change_comp,change_orig])
    · change (decide (1 ∈ cuts n (changeCuts hn x b c).val),
        decide (n/2 ∈ cuts n (changeCuts hn x b c).val)) = (b,c)
      simp [change_cuts,adj_bit_one hn,adj_bit_mid hn]

lemma count {n} (hn : 3 < n) : 4 ∣ a n := by
  have eq := Nat.card_congr (fourChoices hn)
  have e : Nat.card (T n) = a n := by
    rw [Nat.card_eq_fintype_card]
    exact Fintype.card_coe _
  rw [e,Nat.card_prod,Nat.card_prod] at eq
  simp only [Nat.card_eq_fintype_card,Fintype.card_bool] at eq
  exact ⟨_,eq.trans (by ring)⟩

end
end TilingCount

theorem OMA.solution : type_of% @OMA.S_oeis_a226978.main := by
  exact fun _ h => TilingCount.count h
