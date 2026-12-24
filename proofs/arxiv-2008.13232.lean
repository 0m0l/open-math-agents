import OMAStatements.S_arxiv_2008_13232

/-!
# Centered chains for arbitrary fences

Source problem: McConville, Sagan and Smyth, arXiv:2008.13232, Conjecture 1.5.
Credit: @asieke.

The key operation on a directed path replaces any subword X Yᵏ X (opposite
letters, k positive) by a straight run or by the one letter Y. In the second
piece one also takes a product with a k-element chain and shifts rank by one.
Both end bits are preserved, so the operation works inside any surrounding
word. We keep a witness for each nonzero center shift to distinguish exact
symmetry from interlacing.

Here is the local bijection for X an ascent. Bits indicate membership in
the ideal and decrease along X. Write x, y for the boundary bits and i, j
for the first and last interior bits. The interior increases from i to j.
If x ≥ j and i ≥ y, reverse the interior to obtain an entirely decreasing
block. Otherwise i = 0, j = 1 and x ≤ y. Remove i, j and separate the
remaining increasing interior as a chain factor. Bit complementation
describes the opposite orientation. These tests are exhaustive and disjoint.

A one-run word is a chain. Two nonempty runs form a rectangle with an
extra extreme point, accounting for a shift of one. The inductive type Code
records which cuts preserve the prescribed bias. Its closure under adjoining
two exterior letters proves that the first unequal pair of letters read from
opposite ends determines the bias. For a palindrome every chain is symmetric.
Finally, the number of ideals at a rank is the number of chain intervals
containing that rank. This yields both the required interlacing inequalities
and a strict inequality whenever the construction carries a shifted chain.
-/

namespace FenceChains

open OMA.S_arxiv_2008_13232

abbrev Bits := List Bool

def Below (v w : Bits) : Prop := ∀ i : ℕ, v[i]? = some true → w[i]? = some true

theorem Below.refl (x : Bits) : Below x x := fun _ p => p

theorem Below.join {x y u v : Bits} (h : Below x y) (l : x.length = y.length)
    (g : Below u v) : Below (x ++ u) (y ++ v) := by
  intro i
  by_cases e : i < x.length
  · rw [List.getElem?_append_left e, List.getElem?_append_left (l ▸ e : i < y.length)]
    exact h _
  · rw [List.getElem?_append_right (by omega : x.length ≤ i),
      List.getElem?_append_right (by omega : y.length ≤ i), l]
    exact g _

theorem Below.cut {x y u v : Bits} (h : Below (x ++ u) (y ++ v)) (l : x.length = y.length) :
    Below x y ∧ Below u v := by
  constructor
  · intro i e
    have hi := (List.getElem?_eq_some_iff.mp e).choose
    have t := h i
    rw [List.getElem?_append_left hi, List.getElem?_append_left (l ▸ hi : i < y.length)] at t
    exact t e
  · intro i
    have t := h (x.length + i)
    rw [List.getElem?_append_right (by omega : x.length ≤ x.length + i),
      List.getElem?_append_right (by omega : y.length ≤ x.length + i), l, Nat.add_sub_cancel_left] at t
    exact t

/-- The chain indexed by i has ranks lo i through lo i + len i. -/
structure Cover (P : Bits → Prop) (N : ℕ) (s : ℤ) where
  Idx : Type
  lo : Idx → ℕ
  len : Idx → ℕ
  word : Idx → ℕ → Bits
  valid : ∀ i t, t ≤ len i → P (word i t)
  rank : ∀ i t, t ≤ len i → (word i t).count true = lo i + t
  mono : ∀ i t u, t ≤ u → u ≤ len i → Below (word i t) (word i u)
  onto : ∀ x, P x → ∃ i t, t ≤ len i ∧ word i t = x
  sep : ∀ i j t u, t ≤ len i → u ≤ len j → word i t = word j u → i = j
  center : ∀ i, (2 : ℤ) * lo i + len i = N ∨ (2 : ℤ) * lo i + len i = N + s
  witness : s ≠ 0 → ∃ i, (2 : ℤ) * lo i + len i = N + s

abbrev Packed (P : Bits → Prop) (N : ℕ) (s : ℤ) := Nonempty (Cover P N s)

theorem combine {P Q R : Bits → Prop} {N : ℕ} {a b s : ℤ}
    (hP : Packed P N a) (hQ : Packed Q N b)
    (h : ∀ x, R x ↔ P x ∨ Q x) (apart : ∀ x, P x → Q x → False)
    (ha : a = 0 ∨ a = s) (hb : b = 0 ∨ b = s) (hs : s = a ∨ s = b) :
    Packed R N s := by
  obtain ⟨A⟩ := hP
  obtain ⟨B⟩ := hQ
  refine ⟨{ Idx := A.Idx ⊕ B.Idx
            lo := Sum.elim A.lo B.lo
            len := Sum.elim A.len B.len
            word := Sum.elim A.word B.word
            valid := ?_
            rank := ?_
            mono := ?_
            onto := ?_
            sep := ?_
            center := ?_
            witness := ?_ }⟩
  · rintro (i|j) t ht
    · exact (h _).mpr (.inl (A.valid i t ht))
    · exact (h _).mpr (.inr (B.valid j t ht))
  · rintro (i|j)
    · exact A.rank i
    · exact B.rank j
  · rintro (i|j)
    · exact A.mono i
    · exact B.mono j
  · intro x hx
    rcases (h x).mp hx with p|q
    · obtain ⟨i,t,ht,e⟩ := A.onto x p
      exact ⟨.inl i,t,ht,e⟩
    · obtain ⟨i,t,ht,e⟩ := B.onto x q
      exact ⟨.inr i,t,ht,e⟩
  · rintro (i|i) (j|j) t u ht hu e
    · exact congrArg Sum.inl (A.sep i j t u ht hu e)
    · change A.word i t = B.word j u at e
      exact (apart _ (A.valid i t ht) (e.symm ▸ B.valid j u hu)).elim
    · change B.word i t = A.word j u at e
      exact (apart _ (A.valid j u hu) (e ▸ B.valid i t ht)).elim
    · exact congrArg Sum.inr (B.sep i j t u ht hu e)
  · rintro (i|i) <;> simp only [Sum.elim_inl, Sum.elim_inr]
    · have := A.center i
      omega
    · have := B.center i
      omega
  · intro hn
    rcases hs with rfl|rfl
    · obtain ⟨i,e⟩ := A.witness hn
      exact ⟨.inl i,e⟩
    · obtain ⟨i,e⟩ := B.witness hn
      exact ⟨.inr i,e⟩

/-- Increasing coordinates along layer q of the usual symmetric chains
in the rectangle [0,m] × [0,k]. The layer is recovered as min(y,m-x). -/
def hor (m q t : ℕ) := min t (m - q)
def ver (m q t : ℕ) := q + (t - (m - q))

theorem grid {m k q t : ℕ} (hm : q ≤ m) (hk : q ≤ k) (ht : t ≤ m + k - 2*q) :
    hor m q t ≤ m ∧ ver m q t ≤ k ∧ hor m q t + ver m q t = q+t ∧
    min (ver m q t) (m - hor m q t) = q := by
  unfold hor ver
  omega

def Image (P : Bits → Prop) (k : ℕ) (f : Bits → ℕ → Bits) (z : Bits) : Prop :=
  ∃ x t, P x ∧ t ≤ k ∧ f x t = z

theorem rectangle {P : Bits → Prop} {N : ℕ} {s : ℤ} (C : Packed P N s)
    (k d : ℕ) (f : Bits → ℕ → Bits)
    (weight : ∀ x t, P x → t ≤ k → (f x t).count true = x.count true + t + d)
    (order : ∀ x y t u, P x → P y → Below x y → t ≤ u → u ≤ k → Below (f x t) (f y u))
    (inj : ∀ x y t u, P x → P y → t ≤ k → u ≤ k → f x t = f y u → x = y ∧ t = u) :
    Packed (Image P k f) (N + k + 2*d) s := by
  obtain ⟨A⟩ := C
  let I := {p : A.Idx × ℕ // p.2 ≤ A.len p.1 ∧ p.2 ≤ k}
  let L (p : I) := A.len p.val.1 + k - 2*p.val.2
  let X (p : I) (t : ℕ) := hor (A.len p.val.1) p.val.2 t
  let Y (p : I) (t : ℕ) := ver (A.len p.val.1) p.val.2 t
  have props (p : I) (t : ℕ) (ht : t ≤ L p) :
      X p t ≤ A.len p.val.1 ∧ Y p t ≤ k ∧ X p t + Y p t = p.val.2 + t ∧
        min (Y p t) (A.len p.val.1 - X p t) = p.val.2 :=
    grid p.property.1 p.property.2 ht
  refine ⟨{ Idx := I
            lo := fun p => A.lo p.val.1 + p.val.2 + d
            len := L
            word := fun p t => f (A.word p.val.1 (X p t)) (Y p t)
            valid := ?_
            rank := ?_
            mono := ?_
            onto := ?_
            sep := ?_
            center := ?_
            witness := ?_ }⟩
  · intro p t ht
    obtain ⟨hx,hy,_⟩ := props p t ht
    exact ⟨_,_,A.valid _ _ hx,hy,rfl⟩
  · intro p t ht
    obtain ⟨hx,hy,hxy,_⟩ := props p t ht
    rw [weight _ _ (A.valid _ _ hx) hy, A.rank _ _ hx]
    omega
  · intro p t u ht hu
    obtain ⟨hx,_,_⟩ := props p t (ht.trans hu)
    obtain ⟨hz,hw,_⟩ := props p u hu
    apply order _ _ _ _ (A.valid _ _ hx) (A.valid _ _ hz) _ _ hw
    · exact A.mono _ _ _ (by unfold X hor; omega) hz
    · unfold Y ver
      omega
  · rintro _ ⟨x,y,hx,hy,rfl⟩
    obtain ⟨i,t,ht,rfl⟩ := A.onto x hx
    let q := min y (A.len i - t)
    let p : I := ⟨(i,q), by dsimp [q]; omega⟩
    refine ⟨p,t+y-q,?_,?_⟩
    · dsimp [L,p,q]
      omega
    · have ex : X p (t+y-q) = t := by dsimp [X,p,hor,q]; omega
      have ey : Y p (t+y-q) = y := by dsimp [Y,p,ver,q]; omega
      rw [ex,ey]
  · intro p r t u ht hu eq
    obtain ⟨hx,hy,_,ep⟩ := props p t ht
    obtain ⟨hz,hw,_,er⟩ := props r u hu
    obtain ⟨e₁,e₂⟩ := inj _ _ _ _ (A.valid _ _ hx) (A.valid _ _ hz) hy hw eq
    have ei := A.sep _ _ _ _ hx hz e₁
    have ex := congrArg (List.count true) e₁
    rw [A.rank _ _ hx, A.rank _ _ hz, ei] at ex
    apply Subtype.ext
    apply Prod.ext ei
    rw [← ep, ← er, ei, e₂, Nat.add_left_cancel ex]
  · intro p
    have := A.center p.val.1
    have := p.property
    dsimp [L]
    omega
  · intro hs
    obtain ⟨i,hi⟩ := A.witness hs
    refine ⟨⟨(i,0),Nat.zero_le _,Nat.zero_le _⟩,?_⟩
    dsimp [L]
    omega

end FenceChains

/-! ## Encoding orientations and sorted strings -/

namespace FenceChains

abbrev copies (x : Bool) (n : ℕ) := List.replicate n x

def Rel (a x y : Bool) : Prop := x = a ∨ y = !a

theorem flip_rel (a x y : Bool) : Rel (!a) x y ↔ Rel a y x := by
  cases a <;> cases x <;> cases y <;> simp [Rel]

theorem rel_trans {a x y z : Bool} (e : Rel a x y) (f : Rel a y z) : Rel a x z := by
  unfold Rel at *
  rcases e with e|e
  · exact Or.inl e
  · rcases f with f|f
    · rw [f] at e
      simp at e
    · exact Or.inr f

/-- Words of edges represent ideals by putting a bit on each vertex. -/
def Good : Bits → Bits → Prop
  | [], v => v.length = 1
  | a::w, x::y::v => Rel a x y ∧ Good w (y::v)
  | _::_, _ => False

theorem good_len {w z : Bits} (h : Good w z) : z.length = w.length + 1 := by
  induction w generalizing z with
  | nil => exact h
  | cons b w ih =>
    match z with
    | [] | [_] => simp [Good] at h
    | x::y::v => exact congrArg Nat.succ (ih (show _ ∧ Good w (y::v) from h).2)

theorem good_cut (u v p q : Bits) (x : Bool) (l : p.length = u.length) :
    Good (u ++ v) (p ++ x::q) ↔ Good u (p ++ [x]) ∧ Good v (x::q) := by
  induction u generalizing p with
  | nil =>
    have : p = [] := List.length_eq_zero_iff.mp l
    simp [this, Good]
  | cons a u ih =>
    cases p with
    | nil => simp at l
    | cons b p =>
      have lp : p.length = u.length := Nat.succ.inj l
      have g := ih p lp
      cases p with
      | nil =>
        have : u = [] := List.length_eq_zero_iff.mp lp.symm
        simp [this, Good]
      | cons c r =>
        simp only [List.cons_append,Good, and_assoc] at g ⊢
        rw [g]

theorem good_pair (a : Bool) (x y : Bool) : Good [a] [x,y] ↔ Rel a x y := by
  simp [Good]

theorem pair_next (a x y : Bool) (v : Bits) :
    (x::y::v).Pairwise (Rel a) ↔ Rel a x y ∧ (y::v).Pairwise (Rel a) := by
  rw [List.pairwise_cons]
  constructor
  · intro h
    exact ⟨h.1 _ (by simp),h.2⟩
  · rintro ⟨h,g⟩
    refine ⟨?_,g⟩
    intro z hz
    rcases List.mem_cons.mp hz with rfl|hz
    · exact h
    · exact rel_trans h ((List.pairwise_cons.mp g).1 z hz)

theorem good_run (a : Bool) (n : ℕ) (v : Bits) :
    Good (copies a n) v ↔ v.length = n+1 ∧ v.Pairwise (Rel a) := by
  induction n generalizing v with
  | zero =>
    cases v with
    | nil => simp [copies,Good]
    | cons b l =>
      cases l <;> simp [copies,Good]
  | succ n ih =>
    rw [show copies a (n+1) = a :: copies a n from List.replicate_succ]
    match v with
    | [] | [_] => simp [Good]
    | x::y::v =>
      rw [Good, ih, pair_next]
      simp only [List.length_cons, Nat.succ.injEq]
      tauto

def block (a : Bool) (n t : ℕ) : Bits :=
  if a then copies true t ++ copies false (n-t)
  else copies false (n-t) ++ copies true t

theorem block_len {a : Bool} {n t : ℕ} (ht : t ≤ n) : (block a n t).length = n := by
  cases a <;> simp [block,copies] <;> omega

theorem block_count (a : Bool) (n t : ℕ) : (block a n t).count true = t := by
  cases a <;> simp [block,copies,List.count_replicate]

theorem block_sort (a : Bool) (n t : ℕ) : (block a n t).Pairwise (Rel a) := by
  cases a <;> simp [block,copies,List.pairwise_append,List.pairwise_replicate,
    List.mem_replicate, Rel]

theorem below_rev {x y : Bits} (h : Below x y) (hl : x.length = y.length) :
    Below x.reverse y.reverse := by
  intro i hi
  have lt := (List.getElem?_eq_some_iff.mp hi).choose
  rw [List.length_reverse] at lt
  rw [List.getElem?_reverse lt] at hi
  rw [List.getElem?_reverse (hl ▸ lt : i < y.length), ← hl]
  exact h _ hi

theorem block_mono {a : Bool} {t u n : ℕ} (e : t ≤ u) : Below (block a n t) (block a n u) := by
  have f : Below (block true n t) (block true n u) := by
    intro i hi
    simp only [block, if_true, copies] at hi ⊢
    by_cases it : i < t
    · rw [List.getElem?_append_left (by simpa using it.trans_le e),List.getElem?_replicate,
        if_pos (it.trans_le e)]
    · rw [List.getElem?_append_right (by simpa using le_of_not_gt it),
        List.getElem?_replicate] at hi
      split at hi <;> contradiction
  cases a with
  | true => exact f
  | false =>
    by_cases h : u ≤ n
    · have g := below_rev f ((block_len (e.trans h)).trans (block_len h).symm)
      simpa [block,copies] using g
    · intro i hi
      have it := (List.getElem?_eq_some_iff.mp hi).choose
      simp only [block,Bool.false_eq_true,if_false,copies,List.length_append,
        List.length_replicate] at it ⊢
      rw [Nat.sub_eq_zero_of_le (by omega : n ≤ u),List.replicate_zero,List.nil_append,
        List.getElem?_replicate, if_pos (by omega)]

theorem sorted_block {a : Bool} {x : Bits} (h : x.Pairwise (Rel a)) :
    ∃ t, t ≤ x.length ∧ block a x.length t = x := by
  have aux (v : Bits) (hv : v.Pairwise (Rel true)) :
      ∃ t, t ≤ v.length ∧ block true v.length t = v := by
    induction v with
    | nil => exact ⟨0,le_rfl,rfl⟩
    | cons b v ih =>
      rw [List.pairwise_cons] at hv
      cases b with
      | false =>
        have z : v = copies false v.length := List.eq_replicate_iff.mpr
          ⟨rfl,fun x hx => by simpa [Rel] using hv.1 x hx⟩
        refine ⟨0,Nat.zero_le _,?_⟩
        simp only [block,if_true,copies,List.replicate_zero,List.nil_append,
          List.length_cons,Nat.sub_zero,List.replicate_succ]
        exact congrArg (List.cons false) z.symm
      | true =>
        obtain ⟨t,ht,e⟩ := ih hv.2
        refine ⟨t+1,Nat.succ_le_succ ht,?_⟩
        simp only [block,if_true,copies,List.length_cons,List.replicate_succ,
          Nat.succ_sub_succ_eq_sub,List.cons_append] at e ⊢
        exact congrArg (List.cons true) e
  cases a with
  | true => exact aux _ h
  | false =>
    have g : x.reverse.Pairwise (Rel true) := by
      rw [List.pairwise_reverse]
      exact h.imp (fun {y z} hyz => (flip_rel true y z).mp hyz)
    obtain ⟨t,ht,e⟩ := aux _ g
    rw [List.length_reverse] at e ht
    refine ⟨t,ht,?_⟩
    simpa [block,copies] using congrArg List.reverse e

theorem one_run (a : Bool) (n : ℕ) : Packed (Good (copies a n)) (n+1) 0 := by
  refine ⟨{ Idx := Unit
            lo := fun _ => 0
            len := fun _ => n+1
            word := fun _ => block a (n+1)
            valid := fun _ t ht => (good_run _ _ _).mpr ⟨block_len ht,block_sort _ _ _⟩
            rank := fun _ t _ => by simp [block_count]
            mono := fun _ _ _ h _ => block_mono h
            onto := ?_
            sep := fun _ _ _ _ _ _ _ => Subsingleton.elim _ _
            center := fun _ => Or.inl (by simp)
            witness := fun h => (h rfl).elim }⟩
  intro x h
  obtain ⟨e,g⟩ := (good_run _ _ _).mp h
  obtain ⟨t,ht,p⟩ := sorted_block g
  rw [e] at ht p
  exact ⟨(),t,ht,p⟩

end FenceChains

/-! ## Substitution with two boundary vertices -/

namespace FenceChains

/-- A word on vertices, displayed with a block of interior vertices separated
from its two boundary vertices. -/
def place (p : Bits) (x : Bool) (m : Bits) (y : Bool) (q : Bits) : Bits :=
  (p ++ [x]) ++ (m ++ y::q)

theorem place_unique {p p' m m' q q' : Bits} {x x' y y' : Bool}
    (e : place p x m y q = place p' x' m' y' q')
    (ep : p.length = p'.length) (em : m.length = m'.length) :
    p = p' ∧ x = x' ∧ m = m' ∧ y = y' ∧ q = q' := by
  unfold place at e
  obtain ⟨e,f⟩ := List.append_inj e (by simp [ep])
  obtain ⟨r,s⟩ := List.append_inj e ep
  obtain ⟨t,u⟩ := List.append_inj f em
  exact ⟨r,(List.cons.inj s).1,t,List.cons.inj u⟩

theorem split_at (z : Bits) (a b : ℕ) (h : a+b+2 ≤ z.length) :
    ∃ p x m y q, p.length = a ∧ m.length = b ∧ place p x m y q = z := by
  obtain ⟨x,t,e⟩ := List.exists_cons_of_length_pos
    (show 0 < (z.drop a).length by rw [List.length_drop]; omega)
  have ht := congrArg List.length e
  simp only [List.length_cons,List.length_drop] at ht
  obtain ⟨y,q,f⟩ := List.exists_cons_of_length_pos
    (show 0 < (t.drop b).length by rw [List.length_drop]; omega)
  refine ⟨z.take a,x,t.take b,y,q,List.length_take_of_le (by omega),
    List.length_take_of_le (by omega),?_⟩
  unfold place
  rw [← f,List.take_append_drop,List.append_assoc,List.singleton_append,← e,List.take_append_drop]

theorem place_good {u v d p m q : Bits} {x y : Bool}
    (ep : p.length = u.length) (em : m.length + 1 = d.length) :
    Good (u ++ d ++ v) (place p x m y q) ↔
      Good u (p ++ [x]) ∧ Good d (x :: (m ++ [y])) ∧ Good v (y::q) := by
  unfold place
  rw [List.append_assoc,List.append_assoc,List.singleton_append,good_cut _ _ _ _ _ ep]
  have e := good_cut d v (x::m) q y em
  simp only [List.cons_append] at e
  rw [e]

abbrev LocalTest := Bool → Bits → Bool → Prop

def Wrap (u v : Bits) (b : ℕ) (T : LocalTest) (z : Bits) : Prop :=
  ∃ p x m y q, p.length = u.length ∧ m.length = b ∧ place p x m y q = z ∧
    Good u (p ++ [x]) ∧ T x m y ∧ Good v (y::q)

theorem wrap_place {u v p m : Bits} {b : ℕ} (T : LocalTest)
    (x y : Bool) (q : Bits) (ep : p.length = u.length) (em : m.length = b) :
    Wrap u v b T (place p x m y q) ↔ Good u (p ++ [x]) ∧ T x m y ∧ Good v (y::q) := by
  constructor
  · rintro ⟨p',x',m',y',q',hp,hm,e,h⟩
    obtain ⟨rfl,rfl,rfl,rfl,rfl⟩ := place_unique e (hp.trans ep.symm) (hm.trans em.symm)
    exact h
  · exact fun h => ⟨p,x,m,y,q,ep,em,rfl,h⟩

theorem wrap_good (u v d : Bits) {b : ℕ} (hd : d.length = b + 1) (z : Bits) :
    Good (u ++ d ++ v) z ↔ Wrap u v b (fun x m y => Good d (x :: (m ++ [y]))) z := by
  constructor
  · intro h
    have l := good_len h
    simp only [List.length_append,hd] at l
    obtain ⟨p,x,m,y,q,hp,hm,rfl⟩ := split_at z u.length b (by omega)
    exact ⟨p,x,m,y,q,hp,hm,rfl,(place_good hp (by omega : m.length+1 = d.length)).mp h⟩
  · rintro ⟨p,x,m,y,q,hp,hm,rfl,h⟩
    exact (place_good hp (by omega : m.length + 1 = d.length)).mpr h

theorem combine_wrap {u v d : Bits} {b : ℕ} {P Q : LocalTest} {s a c : ℤ}
    (hd : d.length = b + 1)
    (A : Packed (Wrap u v b P) (u.length + b + v.length + 2) a)
    (B : Packed (Wrap u v b Q) (u.length + b + v.length + 2) c)
    (split : ∀ x m y, m.length = b → (Good d (x::(m ++ [y])) ↔ P x m y ∨ Q x m y))
    (disj : ∀ x m y, m.length = b → P x m y → Q x m y → False)
    (ha : a = 0 ∨ a = s) (hc : c = 0 ∨ c = s) (hs : s = a ∨ s = c) :
    Packed (Good (u ++ d ++ v)) ((u ++ d ++ v).length+1) s := by
  rw [show (u ++ d ++ v).length + 1 = u.length+b+v.length+2 by
    simp only [List.length_append,hd]; omega]
  apply combine A B _ _ ha hc hs
  · intro z
    rw [wrap_good _ _ _ hd]
    constructor
    · rintro ⟨p,x,m,y,q,hp,hm,rfl,l,g,r⟩
      rcases (split x m y hm).mp g with h|h
      · exact .inl ⟨p,x,m,y,q,hp,hm,rfl,l,h,r⟩
      · exact .inr ⟨p,x,m,y,q,hp,hm,rfl,l,h,r⟩
    · rintro (⟨p,x,m,y,q,hp,hm,rfl,l,g,r⟩|⟨p,x,m,y,q,hp,hm,rfl,l,g,r⟩)
      · exact ⟨p,x,m,y,q,hp,hm,rfl,l,(split x m y hm).mpr (.inl g),r⟩
      · exact ⟨p,x,m,y,q,hp,hm,rfl,l,(split x m y hm).mpr (.inr g),r⟩
  · rintro _ ⟨p,x,m,y,q,hp,hm,rfl,_,g,_⟩ h
    exact disj x m y hm g ((wrap_place Q x y q hp hm).mp h).2.1

def splice (p m : ℕ) (f : Bits → ℕ → Bits) (z : Bits) (t : ℕ) : Bits :=
  z.take (p+1) ++ (f ((z.drop (p+1)).take m) t ++ (z.drop (p+1)).drop m)

theorem splice_place {p m : Bits} {a b : ℕ} (f : Bits → ℕ → Bits) (t : ℕ)
    (x y : Bool) (q : Bits) (hp : p.length = a) (hm : m.length = b) :
    splice a b f (place p x m y q) t = place p x (f m t) y q := by
  unfold splice place
  have e : (p ++ [x]).length = a+1 := by simp [hp]
  rw [List.take_left' e,List.drop_left' e,List.take_left' hm,List.drop_left' hm]

/-- Lift a rank-preserving replacement of the interior bits, possibly
including an extra chain and a fixed rank offset, to a path with arbitrary ends. -/
theorem lift_piece {u v d : Bits} {b k r : ℕ} {s : ℤ} {P : LocalTest}
    (hd : d.length = b+1)
    (A : Packed (Good (u ++ d ++ v)) ((u ++ d ++ v).length+1) s)
    (f : Bits → ℕ → Bits)
    (flen : ∀ m t, m.length = b → t ≤ k → (f m t).length = b+k+2*r)
    (fw : ∀ m t, m.length = b → t ≤ k → (f m t).count true = m.count true + t + r)
    (fo : ∀ m n t z, m.length = b → n.length = b → Below m n → t ≤ z → z ≤ k →
        Below (f m t) (f n z))
    (fi : ∀ m n t z, m.length = b → n.length = b → t ≤ k → z ≤ k →
        f m t = f n z → m = n ∧ t = z)
    (local_iff : ∀ x m y, m.length = b+k+2*r → (P x m y ↔
      ∃ a t, a.length = b ∧ Good d (x :: (a ++ [y])) ∧ t ≤ k ∧ f a t = m)) :
    Packed (Wrap u v (b+k+2*r) P) (u.length+(b+k+2*r)+v.length+2) s := by
  let F := splice u.length b f
  have decomp (z) (h : Good (u ++ d ++ v) z) := (wrap_good u v d hd z).mp h
  have img : Image (Good (u ++ d ++ v)) k F = Wrap u v (b+k+2*r) P := by
    funext z
    apply propext
    constructor
    · rintro ⟨w,t,g,ht,rfl⟩
      obtain ⟨p,x,m,y,q,hp,hm,rfl,l,g',r'⟩ := decomp w g
      have hf := flen m t hm ht
      exact ⟨p,x,f m t,y,q,hp,hf,(splice_place f t x y q hp hm).symm,l,
        (local_iff x _ y hf).mpr ⟨m,t,hm,g',ht,rfl⟩,r'⟩
    · rintro ⟨p,x,m,y,q,hp,hm,rfl,l,g,r'⟩
      obtain ⟨a,t,ha,hg,ht,rfl⟩ := (local_iff x m y hm).mp g
      exact ⟨place p x a y q,t,(place_good hp (by omega : a.length + 1 = d.length)).mpr
        ⟨l,hg,r'⟩,ht,splice_place f t x y q hp ha⟩
  rw [← img,show u.length+(b+k+2*r)+v.length+2 =
      (u ++ d ++ v).length+1+k+2*r by simp only [List.length_append,hd]; omega]
  apply rectangle A k r F
  · intro w t g ht
    obtain ⟨p,x,m,y,q,hp,hm,rfl,_⟩ := decomp w g
    unfold F
    rw [splice_place f t x y q hp hm]
    simp only [place,List.count_append,fw m t hm ht]
    omega
  · intro w z t j g h o et ej
    obtain ⟨p,x,m,y,q,hp,hm,rfl,_⟩ := decomp w g
    obtain ⟨p',x',n,y',q',hp',hn,rfl,_⟩ := decomp z h
    have len : (p ++ [x]).length = (p' ++ [x']).length := by simp [hp,hp']
    obtain ⟨o₁,o₂⟩ := o.cut len
    obtain ⟨o₃,o₄⟩ := o₂.cut (hm.trans hn.symm)
    unfold F
    rw [splice_place f t x y q hp hm,splice_place f j x' y' q' hp' hn]
    exact o₁.join len ((fo _ _ _ _ hm hn o₃ et ej).join
      ((flen m t hm (et.trans ej)).trans (flen n j hn ej).symm) o₄)
  · intro w z t j g h et ej e
    obtain ⟨p,x,m,y,q,hp,hm,rfl,_⟩ := decomp w g
    obtain ⟨p',x',n,y',q',hp',hn,rfl,_⟩ := decomp z h
    unfold F at e
    rw [splice_place f t x y q hp hm,splice_place f j x' y' q' hp' hn] at e
    obtain ⟨rfl,rfl,e',rfl,rfl⟩ := place_unique e (hp.trans hp'.symm)
      ((flen _ _ hm et).trans (flen _ _ hn ej).symm)
    obtain ⟨rfl,rfl⟩ := fi _ _ _ _ hm hn et ej e'
    exact ⟨rfl,rfl⟩

end FenceChains

/-! ## The local two-piece decomposition -/

namespace FenceChains

def turn (a : Bool) (k : ℕ) := a :: (copies (!a) (k+1) ++ [a])

theorem turn_len (a : Bool) (k : ℕ) : (turn a k).length = k+2+1 := by
  simp [turn,copies]

def Straight (a : Bool) (k : ℕ) : LocalTest :=
  fun x m y => Good (copies a (k+3)) (x :: (m.reverse ++ [y]))

def Extra (a : Bool) : LocalTest :=
  fun x m y => Rel (!a) x y ∧ ∃ l, m = (!a) :: (l ++ [a]) ∧ l.Pairwise (Rel (!a))

theorem middle (a b x i j y : Bool) (m : Bits) :
    Good (a :: (copies b (m.length + 1) ++ [a])) (x :: i :: (m ++ [j,y])) ↔
      Rel a x i ∧ (i::(m ++ [j])).Pairwise (Rel b) ∧ Rel a j y := by
  rw [Good]
  have h := good_cut (copies b (m.length+1)) [a] (i::m) [y] j
    (by simp [copies])
  rw [good_run,good_pair] at h
  simp only [List.cons_append, List.length_cons, List.length_append, List.length_nil,
    true_and, Nat.zero_add, eq_self] at h
  exact and_congr_right (fun _ => h)

theorem straight_iff (a x i j y : Bool) (m : Bits) :
    Straight a m.length x (i::(m ++ [j])) y ↔
      Rel a x j ∧ (i::(m ++ [j])).Pairwise (Rel (!a)) ∧ Rel a i y := by
  have e : copies a (m.length+3) = a :: (copies a (m.reverse.length+1) ++ [a]) := by
    rw [List.length_reverse]
    exact List.replicate_succ.trans (congrArg (List.cons a) List.replicate_succ')
  unfold Straight
  rw [e]
  simp only [List.reverse_cons,List.reverse_append,List.reverse_nil,
    List.nil_append,List.cons_append,List.append_assoc]
  rw [middle]
  have f : j::(m.reverse ++ [i]) = (i::(m ++ [j])).reverse := by simp
  rw [f,List.pairwise_reverse]
  have eq : (fun x y => Rel a y x) = Rel (!a) := by
    funext b c
    exact propext (flip_rel a b c).symm
  rw [eq]

theorem extra_iff (a x i j y : Bool) (m : Bits) :
    Extra a x (i::(m ++ [j])) y ↔
      Rel (!a) x y ∧ i = !a ∧ j = a ∧ (i::(m ++ [j])).Pairwise (Rel (!a)) := by
  unfold Extra
  constructor
  · rintro ⟨h,l,e,g⟩
    rw [List.cons.injEq,List.append_singleton_inj] at e
    obtain ⟨rfl,rfl,rfl⟩ := e
    refine ⟨h,rfl,rfl,?_⟩
    simp [List.pairwise_append, List.pairwise_cons, g, Rel]
  · rintro ⟨h,rfl,rfl,g⟩
    exact ⟨h,m,rfl,(List.pairwise_append.mp (List.pairwise_cons.mp g).2).1⟩

theorem two_pieces (a x i j y : Bool) (m : Bits) :
    (Good (turn a m.length) (x::((i::(m ++ [j])) ++ [y])) ↔
      Straight a m.length x (i::(m ++ [j])) y ∨ Extra a x (i::(m ++ [j])) y) ∧
    (Straight a m.length x (i::(m ++ [j])) y → Extra a x (i::(m ++ [j])) y → False) := by
  rw [straight_iff,extra_iff]
  unfold turn
  rw [List.cons_append,List.append_assoc,List.singleton_append,middle]
  by_cases h : (i::(m ++ [j])).Pairwise (Rel (!a))
  · have ij := (List.pairwise_cons.mp h).1 j (by simp)
    simp only [h,true_and,and_true]
    revert ij
    clear h
    cases a <;> cases i <;> cases j <;> cases x <;> cases y <;> simp [Rel]
  · simp [h]

theorem local_split (a : Bool) (k : ℕ) (x : Bool) (m : Bits) (y : Bool) (hm : m.length = k+2) :
    (Good (turn a k) (x::(m ++ [y])) ↔ Straight a k x m y ∨ Extra a x m y) ∧
      (Straight a k x m y → Extra a x m y → False) := by
  obtain ⟨p,i,l,j,q,hp,hl,rfl⟩ := split_at m 0 k (by omega)
  have pe := List.length_eq_zero_iff.mp hp
  subst p k
  simp only [place,List.length_append,List.length_cons,List.length_nil] at hm
  have qe : q = [] := List.length_eq_zero_iff.mp (by omega)
  subst q
  exact two_pieces a x i j y l

theorem straight_piece (u v : Bits) (a : Bool) (k : ℕ) {s : ℤ}
    (A : Packed (Good (u ++ copies a (k+3) ++ v)) ((u ++ copies a (k+3) ++ v).length+1) s) :
    Packed (Wrap u v (k+2) (Straight a k)) (u.length+(k+2)+v.length+2) s := by
  apply lift_piece (b := k+2) (k := 0) (r := 0) (by simp [copies]) A (fun m _ => m.reverse)
  · intro m t hm _
    simpa using hm
  · intro m t _ ht
    simp [show t = 0 by omega]
  · intro m n t z hm hn h _ _
    exact below_rev h (hm.trans hn.symm)
  · intro m n t z _ _ ht hz e
    exact ⟨List.reverse_inj.mp e,by omega⟩
  · intro x m y hm
    constructor
    · intro h
      exact ⟨m.reverse,0,by simpa using hm,h,le_rfl,List.reverse_reverse m⟩
    · rintro ⟨l,_,_,h,_,rfl⟩
      simpa [Straight] using h

def inside (a : Bool) (k t : ℕ) := (!a) :: (block (!a) k t ++ [a])

theorem extra_piece (u v : Bits) (a : Bool) (k : ℕ) {s : ℤ}
    (A : Packed (Good (u ++ [!a] ++ v)) ((u ++ [!a] ++ v).length+1) s) :
    Packed (Wrap u v (k+2) (Extra a)) (u.length+(k+2)+v.length+2) s := by
  have e : 0+k+2*1=k+2 := by omega
  rw [← e]
  apply lift_piece (b := 0) (k := k) (r := 1) (by simp) A (fun _ t => inside a k t)
  · intro m t _ ht
    simp [inside,block_len ht]
  · intro m t hm _
    have := List.length_eq_zero_iff.mp hm
    cases a <;> simp [inside,block_count,this]
  · intro m n t z _ _ _ h hz
    have g : Below (block (!a) k t ++ [a]) (block (!a) k z ++ [a]) :=
      (block_mono h).join ((block_len (h.trans hz)).trans (block_len hz).symm) (.refl _)
    exact (Below.refl [!a]).join rfl g
  · intro m n t z hm hn _ _ h
    have eq := (List.append_singleton_inj.mp (List.cons.inj h).2).1
    have same := congrArg (List.count true) eq
    simp only [block_count] at same
    exact ⟨(List.length_eq_zero_iff.mp hm).trans (List.length_eq_zero_iff.mp hn).symm,same⟩
  · intro x m y hm
    constructor
    · rintro ⟨h,l,rfl,hl⟩
      obtain ⟨t,ht,et⟩ := sorted_block hl
      simp only [List.length_cons,List.length_append,List.length_nil] at hm
      have el : l.length = k := by omega
      rw [el] at et ht
      exact ⟨[],t,rfl,(good_pair _ _ _).mpr h,ht,by simp [inside,et]⟩
    · rintro ⟨l,t,hl,h,_,rfl⟩
      have := List.length_eq_zero_iff.mp hl
      subst l
      exact ⟨(good_pair _ _ _).mp h,_,rfl,block_sort _ _ _⟩

theorem move (u v : Bits) (a : Bool) (k : ℕ) {s r t : ℤ}
    (A : Packed (Good (u ++ copies a (k+3) ++ v)) ((u ++ copies a (k+3) ++ v).length+1) r)
    (B : Packed (Good (u ++ [!a] ++ v)) ((u ++ [!a] ++ v).length+1) t)
    (hr : r = 0 ∨ r = s) (ht : t = 0 ∨ t = s) (hs : s = r ∨ s = t) :
    Packed (Good (u ++ turn a k ++ v)) ((u ++ turn a k ++ v).length+1) s :=
  combine_wrap (turn_len a k) (straight_piece u v a k A) (extra_piece u v a k B)
    (fun x m y h => (local_split a k x m y h).1)
    (fun x m y h => (local_split a k x m y h).2) hr ht hs

end FenceChains

/-! ## Duality and the peak shape -/

namespace FenceChains

def peak (m n : ℕ) := copies true m ++ copies false n

def flat (z : Bits) := z.map Bool.not

theorem flat_flat (z : Bits) : flat (flat z) = z := by
  simp [flat,Function.comp_def]

theorem flat_good (w z : Bits) : Good (flat w) (flat z) ↔ Good w z := by
  induction w generalizing z with
  | nil => simp [flat,Good]
  | cons b w ih =>
    match z with
    | [] | [_] => simp [flat,Good]
    | x::y::v =>
      have h : Rel (!b) (!x) (!y) ↔ Rel b x y := by simp [Rel]
      change Good ((!b)::flat w) ((!x)::(!y)::flat v) ↔ _
      rw [Good,Good,h]
      exact and_congr_right (fun _ => ih (y::v))

theorem flat_rank (z : Bits) : (flat z).count true + z.count true = z.length := by
  induction z with
  | nil => rfl
  | cons a l ih =>
    cases a <;> simp [flat] at ih ⊢ <;> omega

theorem flat_below {x y : Bits} (e : x.length = y.length) (h : Below x y) :
    Below (flat y) (flat x) := by
  intro i g
  unfold flat at *
  rw [List.getElem?_map] at g ⊢
  have lt := (List.getElem?_eq_some_iff.mp
    (show (y.map Bool.not)[i]? = some true by rw [List.getElem?_map]; exact g)).choose
  rw [List.length_map,← e] at lt
  have ly : i < y.length := by omega
  have fx := List.getElem?_eq_getElem lt
  have fy := List.getElem?_eq_getElem (show i < y.length by omega)
  specialize h i
  rw [fy] at g h
  rw [fx] at h ⊢
  cases ex : x[i] <;> cases ey : y[i] <;> simp [ex,ey] at h g ⊢

theorem dualize {w : Bits} {s : ℤ} (C : Packed (Good w) (w.length + 1) s) :
    Packed (Good (flat w)) ((flat w).length+1) (-s) := by
  obtain ⟨A⟩ := C
  have l i t ht := good_len (A.valid i t ht)
  have bound i : A.lo i + A.len i ≤ w.length + 1 := by
    rw [← A.rank i (A.len i) le_rfl]
    exact List.count_le_length.trans_eq (l i (A.len i) le_rfl)
  rw [show (flat w).length = w.length by simp [flat]]
  refine ⟨{ Idx := A.Idx
            lo := fun i => w.length + 1 - (A.lo i + A.len i)
            len := A.len
            word := fun i t => flat (A.word i (A.len i - t))
            valid := fun i t _ => (flat_good _ _).mpr (A.valid i _ (Nat.sub_le _ _))
            rank := ?_
            mono := ?_
            onto := ?_
            sep := ?_
            center := ?_
            witness := ?_ }⟩
  · intro i t ht
    have e := flat_rank (A.word i (A.len i - t))
    rw [A.rank i _ (Nat.sub_le _ _), l i _ (Nat.sub_le _ _)] at e
    have := bound i
    omega
  · intro i t u h hu
    apply flat_below ((l i _ (Nat.sub_le _ _)).trans (l i _ (Nat.sub_le _ _)).symm)
    exact A.mono i _ _ (by omega) (Nat.sub_le _ _)
  · intro x hx
    have h : Good w (flat x) := by simpa [flat_flat] using (flat_good _ _).mpr hx
    obtain ⟨i,t,ht,e⟩ := A.onto _ h
    refine ⟨i,A.len i - t,Nat.sub_le _ _,?_⟩
    rw [Nat.sub_sub_self ht,e,flat_flat]
  · intro i j t u _ _ e
    have g := congrArg flat e
    rw [flat_flat,flat_flat] at g
    exact A.sep _ _ _ _ (Nat.sub_le _ _) (Nat.sub_le _ _) g
  · intro i
    have := A.center i
    have := bound i
    omega
  · intro h
    obtain ⟨i,e⟩ := A.witness (by omega)
    have := bound i
    exact ⟨i, by omega⟩

def yard (m n x y : ℕ) := block true m x ++ false :: block false n y

theorem yard_weight (m n x y : ℕ) : (yard m n x y).count true = x+y := by
  simp [yard,block_count]

theorem yard_mono {m n x y x' y' : ℕ} (hx : x ≤ x') (hy : y ≤ y') (hm : x' ≤ m) :
    Below (yard m n x y) (yard m n x' y') :=
  (block_mono hx).join ((block_len (hx.trans hm)).trans (block_len hm).symm)
    ((Below.refl [false]).join rfl (block_mono hy))

theorem yard_inj {m n x y x' y' : ℕ} (hx : x ≤ m) (hx' : x' ≤ m)
    (e : yard m n x y = yard m n x' y') : x = x' ∧ y = y' := by
  obtain ⟨a,b⟩ := List.append_inj e ((block_len hx).trans (block_len hx').symm)
  have c := congrArg (List.count true) a
  have d := congrArg (List.count true) (List.cons.inj b).2
  simp only [block_count] at c d
  exact ⟨c,d⟩

theorem peak_split (m n : ℕ) (z : Bits) :
    Good (peak m n) z ↔ z = copies true (m+n+1) ∨
    ∃ x y, x ≤ m ∧ y ≤ n ∧ z = yard m n x y := by
  constructor
  · intro h
    have l := good_len h
    simp only [peak,copies,List.length_append,List.length_replicate] at l
    obtain ⟨b,q,eq⟩ := List.exists_cons_of_length_pos (show 0 < (z.drop m).length by
      rw [List.length_drop]; omega)
    let p := z.take m
    have ep : p.length = m := List.length_take_of_le (by omega)
    have ez : z = p ++ b::q := by rw [← eq]; exact (List.take_append_drop _ _).symm
    rw [ez] at h
    have g := (good_cut (copies true m) (copies false n) p q b (by simp [ep,copies])).mp h
    rw [good_run,good_run,List.pairwise_append] at g
    obtain ⟨⟨_,hp,_,pc⟩,hq,tq⟩ := g
    obtain ⟨bq,gq⟩ := List.pairwise_cons.mp tq
    have eqn := Nat.succ.inj hq
    cases b with
    | true =>
      have a : p = copies true m := List.eq_replicate_iff.mpr
        ⟨ep, fun i hi => by simpa [Rel] using pc i hi true (by simp)⟩
      have c : q = copies true n := List.eq_replicate_iff.mpr
        ⟨eqn, fun i hi => by simpa [Rel] using bq i hi⟩
      left
      rw [ez,a,c,Nat.add_assoc]
      unfold copies
      rw [List.replicate_add,List.replicate_succ]
    | false =>
      obtain ⟨x,hx,ex⟩ := sorted_block hp
      obtain ⟨y,hy,ey⟩ := sorted_block gq
      rw [ep] at hx ex
      rw [eqn] at hy ey
      exact Or.inr ⟨x,y,hx,hy,by rw [ez,yard,ex,ey]⟩
  · rintro (rfl|⟨x,y,hx,hy,rfl⟩)
    · have e : copies true (m+n+1) = copies true m ++ true :: copies true n := by
        rw [Nat.add_assoc]
        unfold copies
        rw [List.replicate_add,List.replicate_succ]
      rw [e,peak,good_cut _ _ _ _ _ (by simp [copies]),good_run,good_run]
      simp [copies,List.pairwise_append,List.pairwise_replicate,List.mem_replicate,Rel]
    · rw [peak,yard,good_cut _ _ _ _ _ (by simp [copies,block_len hx]),good_run,good_run]
      simp [block_len hx,block_len hy,List.pairwise_append,block_sort,Rel]

end FenceChains

/-! ## The two-run base case -/

namespace FenceChains

theorem below_all {z : Bits} {n : ℕ} (h : z.length = n) : Below z (copies true n) := by
  intro i hi
  have g := (List.getElem?_eq_some_iff.mp hi).choose
  unfold copies
  rw [List.getElem?_replicate,if_pos (by omega)]

theorem peak_cover (m n : ℕ) (hm : 0 < m) (hn : 0 < n) :
    Packed (Good (peak m n)) ((peak m n).length+1) (-1) := by
  let I := {q : ℕ // q ≤ m ∧ q ≤ n}
  let L (i : I) := m+n-2*i.val
  let T (i : I) := L i + if i.val = 0 then 1 else 0
  let f (i : I) (t : ℕ) := if t ≤ L i then yard m n (hor m i.val t) (ver m i.val t)
                          else copies true (m+n+1)
  have props (i : I) (t : ℕ) (ht : t ≤ L i) :=
    grid i.property.1 i.property.2 ht
  have last (i : I) (t : ℕ) (ht : t ≤ T i) (g : ¬ t ≤ L i) : i.val = 0 ∧ t = m+n+1 := by
    dsimp [T,L] at *
    split at ht <;> omega
  have e : (peak m n).length = m+n := by simp [peak,copies]
  rw [e]
  refine ⟨{ Idx := I
            lo := Subtype.val
            len := T
            word := f
            valid := ?_
            rank := ?_
            mono := ?_
            onto := ?_
            sep := ?_
            center := ?_
            witness := ?_ }⟩
  · intro i t _
    rw [peak_split]
    unfold f
    split
    · next h =>
      obtain ⟨a,b,_⟩ := props i t h
      exact .inr ⟨_,_,a,b,rfl⟩
    · exact .inl rfl
  · intro i t ht
    unfold f
    split
    · next h =>
      rw [yard_weight]
      exact (props i t h).2.2.1
    · next h =>
      obtain ⟨a,b⟩ := last i t ht h
      simp [copies,a,b]
  · intro i t u h _
    unfold f
    split
    · next ht =>
      split
      · next hu =>
        exact yard_mono (by unfold hor; omega) (by unfold ver; omega) (props i u hu).1
      · obtain ⟨a,b,_⟩ := props i t ht
        apply below_all
        simp [yard,block_len a,block_len b,Nat.add_assoc]
    · split
      · omega
      · exact .refl _
  · intro z hz
    rcases (peak_split m n z).mp hz with rfl|⟨x,y,hx,hy,rfl⟩
    · refine ⟨⟨0,Nat.zero_le _,Nat.zero_le _⟩,m+n+1,?_,?_⟩
      · simp [T,L]
      · simp [f,L]
    · let q : I := ⟨min y (m-x),by omega⟩
      have hl : x+y-q.val ≤ L q := by dsimp [L,q]; omega
      have a : hor m q.val (x+y-q.val) = x := by dsimp [hor,q]; omega
      have b : ver m q.val (x+y-q.val) = y := by dsimp [ver,q]; omega
      refine ⟨q,x+y-q.val,hl.trans (Nat.le_add_right _ _),?_⟩
      simp only [f,if_pos hl,a,b]
  · intro i j t u ht hu h
    apply Subtype.ext
    unfold f at h
    split at h
    · next ti =>
      obtain ⟨a,b,_,g⟩ := props i t ti
      split at h
      · next uj =>
        obtain ⟨c,_,_,r⟩ := props j u uj
        obtain ⟨e₁,e₂⟩ := yard_inj a c h
        rw [← g,← r,e₁,e₂]
      · have eq := congrArg (List.count true) h
        simp only [yard_weight,copies,List.count_replicate,beq_self_eq_true,if_true] at eq
        omega
    · next ti =>
      split at h
      · next uj =>
        obtain ⟨a,b,_⟩ := props j u uj
        have eq := congrArg (List.count true) h
        simp only [yard_weight,copies,List.count_replicate,beq_self_eq_true,if_true] at eq
        omega
      · next uj => exact (last i t ht ti).1.trans (last j u hu uj).1.symm
  · intro i
    have := i.property
    dsimp [T,L]
    split <;> omega
  · intro _
    refine ⟨⟨1,hm,hn⟩,?_⟩
    dsimp [T,L]
    omega

def bias (a : Bool) : ℤ := if a then -1 else 1

theorem two_runs (a : Bool) (m n : ℕ) :
    let w := copies a (m+1) ++ copies (!a) (n+1)
    Packed (Good w) (w.length+1) (bias a) := by
  cases a
  · simpa [flat,peak,bias,copies] using
      dualize (peak_cover (m+1) (n+1) (Nat.succ_pos _) (Nat.succ_pos _))
  · exact peak_cover (m+1) (n+1) (Nat.succ_pos _) (Nat.succ_pos _)

end FenceChains

/-! ## Induction from the ends -/

namespace FenceChains

/-- A construction records whether a shifted chain occurs, as well as the
allowed shift. If both branches are symmetric the result is symmetric. -/
inductive Code : Bits → ℤ → Prop
  | run (a : Bool) (m : ℕ) : Code (copies a m) 0
  | bend (a : Bool) (m n : ℕ) :
      Code (copies a (m+1) ++ copies (!a) (n+1)) (bias a)
  | cut (u v : Bits) (a : Bool) (k : ℕ) {s r t : ℤ}
      (straight : Code (u ++ copies a (k+3) ++ v) r)
      (extra : Code (u ++ [!a] ++ v) t)
      (hr : r = 0 ∨ r = s) (ht : t = 0 ∨ t = s) (hs : s = r ∨ s = t) :
      Code (u ++ turn a k ++ v) s

theorem Code.cover {w : Bits} {s : ℤ} (h : Code w s) :
    Packed (Good w) (w.length+1) s := by
  induction h with
  | run a m => simpa [copies] using one_run a m
  | bend a m n => exact two_runs a m n
  | cut u v a k _ _ hr ht hs ih jh => exact move u v a k ih jh hr ht hs

theorem Code.values {w : Bits} {s : ℤ} (h : Code w s) :
    s = 0 ∨ s = 1 ∨ s = -1 := by
  induction h with
  | run => simp
  | bend a => cases a <;> simp [bias]
  | cut _ _ _ _ _ _ _ _ hs ih jh => omega

theorem copies_left (x : Bool) (n : ℕ) : copies x (n+1) = x :: copies x n :=
  List.replicate_succ
theorem copies_right (x : Bool) (n : ℕ) : copies x (n+1) = copies x n ++ [x] :=
  List.replicate_succ'
theorem copies_join (x : Bool) (m n : ℕ) :
    copies x (m+n) = copies x m ++ copies x n := List.replicate_add _ _ _

theorem short_turn (x : Bool) (n : ℕ) : Code (x :: (copies (!x) n ++ [x])) 0 := by
  cases n with
  | zero => exact Code.run x 2
  | succ k =>
    have h := Code.cut [] [] x k (s := 0)
      (by simpa using Code.run x (k+3)) (by simpa using Code.run (!x) 1)
      (.inl rfl) (.inl rfl) (.inl rfl)
    simpa [turn] using h

theorem run_outer (x : Bool) (n : ℕ) (a b : Bool) :
    Code (a :: (copies x n ++ [b])) (if a = b then 0 else bias a) := by
  have alternatives (y : Bool) : y = x ∨ y = !x := by cases y <;> cases x <;> simp
  rcases alternatives a with ha|ha <;> rcases alternatives b with hb|hb <;> subst a b
  · rw [if_pos rfl,← copies_right,← copies_left]
    exact Code.run _ _
  · rw [← List.cons_append,← copies_left,if_neg (show x ≠ !x by simp)]
    exact Code.bend x n 0
  · have h := Code.bend (!x) 0 n
    rw [Bool.not_not,copies_right x n] at h
    simpa using h
  · rw [if_pos rfl]
    simpa using short_turn (!x) n

theorem bend_outer (x : Bool) (m n : ℕ) (a b : Bool) :
    Code (a :: ((copies x (m+1) ++ copies (!x) (n+1)) ++ [b]))
      (if a = b then bias x else bias a) := by
  have alternatives (y : Bool) : y = x ∨ y = !x := by cases y <;> cases x <;> simp
  rcases alternatives a with ha|ha <;> rcases alternatives b with hb|hb <;> subst a b
  · have A : Code (copies x (m+1) ++ copies x (n+3) ++ []) 0 := by
      rw [List.append_nil,← copies_join]
      exact Code.run _ _
    have B : Code (copies x (m+1) ++ [!x] ++ []) (bias x) := by
      rw [List.append_nil]
      exact Code.bend x m 0
    have h := Code.cut (copies x (m+1)) [] x n A B (.inl rfl) (.inr rfl) (.inr rfl)
    have eq : x :: copies x (m+1) = copies x (m+1) ++ [x] :=
      (copies_left _ _).symm.trans (copies_right _ _)
    rw [if_pos rfl, ← List.cons_append,← List.cons_append,eq]
    simpa [turn] using h
  · have h := Code.bend x (m+1) (n+1)
    rw [copies_left x (m+1), copies_right (!x) (n+1)] at h
    simpa using h
  · let v := copies (!x) n ++ [x]
    have A : Code ([] ++ copies (!x) (m+3) ++ v) (bias (!x)) := by
      have h := Code.bend (!x) (m+2+n) 0
      rw [Bool.not_not,show m+2+n+1=m+3+n by omega,copies_join (!x) (m+3) n] at h
      rw [List.append_assoc] at h
      exact h
    have B : Code ([] ++ [!!x] ++ v) 0 := by simpa [v] using short_turn x n
    have h := Code.cut [] v (!x) m A B (.inr rfl) (.inl rfl) (.inl rfl)
    rw [copies_left (!x) n]
    simpa [turn,v] using h
  · have A : Code ([] ++ copies (!x) (m+3) ++ copies (!x) (n+1)) 0 := by
      rw [List.nil_append,← copies_join]
      exact Code.run _ _
    have B : Code ([] ++ [!!x] ++ copies (!x) (n+1)) (bias x) := by
      rw [Bool.not_not]
      exact Code.bend x 0 n
    have h := Code.cut [] (copies (!x) (n+1)) (!x) m A B (.inl rfl) (.inr rfl) (.inr rfl)
    have e := (copies_right (!x) (n+1)).symm.trans (copies_left _ _)
    rw [List.append_assoc,e]
    simpa [turn] using h

/-- Surrounding a word by equal letters preserves its shift. Different
letters prescribe the shift by the first letter alone. -/
theorem Code.outside {w : Bits} {s : ℤ} (h : Code w s) (a b : Bool) :
    Code (a :: (w ++ [b])) (if a = b then s else bias a) := by
  induction h with
  | run x n => exact run_outer x n a b
  | bend x m n => exact bend_outer x m n a b
  | cut u v x k _ _ hr ht hs ih jh =>
    rw [List.append_assoc _ v [b]] at ih jh ⊢
    exact Code.cut (a::u) (v ++ [b]) x k ih jh
      (by split; exact hr; exact .inr rfl)
      (by split; exact ht; exact .inr rfl)
      (by split; exact hs; exact .inl rfl)

theorem some_code (w : Bits) : ∃ s, Code w s := by
  induction w using List.bidirectionalRec with
  | nil => exact ⟨0,Code.run true 0⟩
  | singleton x => exact ⟨0,Code.run x 1⟩
  | cons_append x w y ih =>
    obtain ⟨s,h⟩ := ih
    exact ⟨_,h.outside x y⟩

theorem different (a : Bool) (w : Bits) : Code (a :: (w ++ [!a])) (bias a) := by
  obtain ⟨_,h⟩ := some_code w
  simpa using h.outside a (!a)

theorem same_many {w : Bits} {s : ℤ} (h : Code w s) (a : Bool) (n : ℕ) :
    Code (copies a n ++ w ++ copies a n) s := by
  induction n with
  | zero => simpa [copies] using h
  | succ n ih =>
    rw [copies_left a n]
    have e : a :: copies a n = copies a n ++ [a] :=
      (copies_left _ _).symm.trans (copies_right _ _)
    simpa only [List.cons_append,List.append_assoc, if_true, ← e] using ih.outside a a

end FenceChains

/-! ## Conversion to the given fence ideals -/

namespace FenceChains

open OMA.S_arxiv_2008_13232

def valAt (w : Bits) (i : ℕ) := (w[i]?).getD false

theorem good_index (w z : Bits) :
    Good w z ↔ z.length = w.length+1 ∧
      ∀ i < w.length, Rel (valAt w i) (valAt z i) (valAt z (i+1)) := by
  induction w generalizing z with
  | nil => simp [Good]
  | cons b w ih =>
    match z with
    | [] | [_] => simp [Good]
    | x::y::v =>
      rw [Good,ih]
      simp only [List.length_cons,Nat.succ.injEq]
      constructor
      · rintro ⟨e,g,f⟩
        refine ⟨g,?_⟩
        rintro (_|i) h
        · exact e
        · exact f i (Nat.lt_of_succ_lt_succ h)
      · rintro ⟨g,f⟩
        exact ⟨f 0 (Nat.zero_lt_succ _),g,
          fun i h => f (i+1) (Nat.succ_lt_succ h)⟩

def expand : List ℕ → Bool → Bits
  | [], _ => []
  | a::l, b => copies b a ++ expand l (!b)

theorem expand_len (l : List ℕ) (b : Bool) : (expand l b).length = l.sum := by
  induction l generalizing b with
  | nil => rfl
  | cons a l ih => simp [expand,copies,ih]

def alt (b : Bool) (j : ℕ) := if j % 2 = 0 then b else !b

theorem alt_step (b : Bool) (j : ℕ) : alt b (j+1) = alt (!b) j := by
  unfold alt
  split <;> split
  · omega
  · simp
  · rfl
  · omega

theorem expand_app (l r : List ℕ) (b : Bool) :
    expand (l ++ r) b = expand l b ++ expand r (alt b l.length) := by
  induction l generalizing b with
  | nil => simp [expand,alt]
  | cons a l ih => simp [expand,ih,List.append_assoc,alt_step]

theorem expand_flip (l : List ℕ) (b : Bool) : expand l (!b) = flat (expand l b) := by
  induction l generalizing b with
  | nil => rfl
  | cons a l ih =>
    rw [expand,expand,ih (!b)]
    simp [flat,copies]

theorem Code.flip {w : Bits} {s : ℤ} (h : Code w s) : Code (flat w) (-s) := by
  induction h with
  | run a m => simpa [flat,copies] using Code.run (!a) m
  | bend a m n =>
    have hb : bias (!a) = -bias a := by cases a <;> simp [bias]
    simpa [flat,copies,hb] using Code.bend (!a) m n
  | @cut u v a k s r t _ _ hr ht hs ih jh =>
    have h := Code.cut (flat u) (flat v) (!a) k (s := -s) (r := -r) (t := -t)
    simp only [flat,turn,copies,List.map_append,List.map_replicate,List.map_cons,List.map_nil] at ih jh h ⊢
    exact h ih jh (by omega) (by omega) (by omega)

theorem on_runs (l : List ℕ) (b : Bool) (P : ℕ → Bool → Prop) :
    (∀ i < l.sum, P i (valAt (expand l b) i)) ↔
    ∀ j : Fin l.length, ∀ i, (l.take j.val).sum ≤ i →
      i < (l.take j.val).sum + l.get j → P i (alt b j.val) := by
  induction l generalizing b P with
  | nil => simp
  | cons a l ih =>
    have small (i : ℕ) (hi : i < a) : valAt (expand (a::l) b) i = b := by
      unfold valAt
      rw [expand,List.getElem?_append_left (by simpa [copies] using hi)]
      simp [copies,hi]
    have big (i : ℕ) : valAt (expand (a::l) b) (a+i) = valAt (expand l (!b)) i := by
      unfold valAt
      rw [expand,List.getElem?_append_right (by simp [copies])]
      simp [copies]
    have sub := ih (!b) (fun i c => P (a+i) c)
    rw [List.sum_cons]
    constructor
    · intro h j i
      refine Fin.cases ?_ (fun t => ?_) j
      · simp only [Fin.val_zero,List.take_zero,List.sum_nil,List.get_eq_getElem,
          List.getElem_cons_zero,zero_add]
        intro _ hi
        simpa [small i hi,alt] using h i (by omega)
      · simp only [Fin.val_succ,List.take_succ_cons,List.sum_cons,List.get_eq_getElem,
          List.getElem_cons_succ,alt_step]
        intro lo hi
        have h' : ∀ k < l.sum, P (a+k) (valAt (expand l (!b)) k) := by
          intro k hk
          rw [← big]
          exact h _ (by omega)
        have e := sub.mp h' t (i-a)
        rw [List.get_eq_getElem,Nat.add_sub_of_le (by omega : a ≤ i)] at e
        exact e (by omega) (by omega)
    · intro h i hi
      by_cases e : i < a
      · rw [small _ e]
        have f := h ⟨0,Nat.zero_lt_succ _⟩ i
        simpa [alt,e] using f
      · have e' : a ≤ i := by omega
        have g : ∀ k < l.sum, P (a+k) (valAt (expand l (!b)) k) := by
          apply sub.mpr
          intro t k lo hi'
          have f := h t.succ (a+k)
          simp only [Fin.val_succ,List.take_succ_cons,List.sum_cons,List.get_eq_getElem,
            List.getElem_cons_succ,alt_step] at f lo hi' ⊢
          exact f (by omega) (by omega)
        have f := g (i-a) (by omega)
        rw [← big,Nat.add_sub_of_le e'] at f
        exact f

def encode {l : List ℕ} (A : Finset (Vertex l)) : Bits :=
  List.ofFn (fun i : Vertex l => decide (i ∈ A))

theorem encode_at {l : List ℕ} (A : Finset (Vertex l)) (i : Vertex l) :
    (encode A)[i.val]? = some true ↔ i ∈ A := by
  rw [encode,List.getElem?_ofFn,dif_pos i.isLt]
  simp

theorem encode_val {l : List ℕ} (A : Finset (Vertex l)) (i : Vertex l) :
    valAt (encode A) i.val = true ↔ i ∈ A := by
  rw [valAt,encode,List.getElem?_ofFn,dif_pos i.isLt]
  simp

theorem encode_rank {l : List ℕ} (A : Finset (Vertex l)) : (encode A).count true = A.card := by
  rw [encode,List.ofFn_eq_map,List.count_eq_countP,List.countP_map,List.countP_eq_length_filter,
    ← List.toFinset_card_of_nodup ((List.nodup_finRange _).filter _)]
  congr 1
  ext i
  simp

theorem encode_inj {l : List ℕ} {A B : Finset (Vertex l)} (e : encode A = encode B) : A = B := by
  ext i
  rw [← encode_at A i, ← encode_at B i,e]

theorem encode_onto (l : List ℕ) (z : Bits) (e : z.length = l.sum+1) :
    ∃ A : Finset (Vertex l), encode A = z := by
  refine ⟨Finset.univ.filter (fun i => valAt z i.val = true),?_⟩
  unfold encode
  apply List.ext_getElem (by simp [e])
  intro i hi hz
  rw [List.getElem_ofFn]
  apply Bool.eq_iff_iff.mpr
  rw [decide_eq_true_eq,Finset.mem_filter, and_iff_right (Finset.mem_univ _)]
  change valAt z i = true ↔ _
  rw [valAt,List.getElem?_eq_getElem hz]
  rfl

theorem encode_ideal {l : List ℕ} (A : Finset (Vertex l)) :
    Good (expand l true) (encode A) ↔ IsFenceIdeal l A := by
  rw [good_index,expand_len,and_iff_right (show (encode A).length = l.sum+1 by simp [encode])]
  rw [on_runs l true (fun i b => Rel b (valAt (encode A) i) (valAt (encode A) (i+1)))]
  have change_rel (j : ℕ) (x y : Vertex l) :
      Rel (alt true j) (valAt (encode A) x.val) (valAt (encode A) y.val) ↔
      if j % 2 = 0 then (y ∈ A → x ∈ A) else (x ∈ A → y ∈ A) := by
    rw [← encode_val A x,← encode_val A y]
    unfold alt
    split <;> cases valAt (encode A) x.val <;> cases valAt (encode A) y.val <;> simp [Rel]
  constructor
  · intro h j x y start lo hi e
    apply (change_rel j.val x y).mp
    rw [e]
    exact h j x.val lo hi
  · intro h j i lo hi
    have hbound : (l.take j.val).sum + l.get j ≤ l.sum := by
      have g := List.sum_take_add_sum_drop l j.val
      rw [List.drop_eq_getElem_cons j.isLt,List.sum_cons] at g
      rw [List.get_eq_getElem]
      omega
    let x : Vertex l := ⟨i,by omega⟩
    let y : Vertex l := ⟨i+1,by omega⟩
    exact (change_rel j.val x y).mpr (h j x y lo hi rfl)

end FenceChains

/-! ## Counting chains at a given rank -/

namespace FenceChains

open OMA.S_arxiv_2008_13232

/-- The certificate in the finite-set notation of the question. -/
structure Cert (l : List ℕ) (s : ℤ) where
  c : ℕ
  label : FenceIdeal l → Fin c
  lo : Fin c → ℕ
  hi : Fin c → ℕ
  nested : ∀ A B : FenceIdeal l, label A = label B →
    A.val.card ≤ B.val.card → A.val ⊆ B.val
  ranges : ∀ i, lo i ≤ hi i ∧
    (((lo i : ℤ) + hi i = (l.sum : ℤ)+1) ∨ ((lo i : ℤ) + hi i = (l.sum : ℤ)+1+s)) ∧
    ∀ k, (lo i ≤ k ∧ k ≤ hi i) ↔ ∃ A, label A = i ∧ A.val.card = k
  shifted : s ≠ 0 → ∃ i, (lo i : ℤ) + hi i = (l.sum : ℤ)+1+s

theorem certify {l : List ℕ} {s : ℤ} (h : Code (expand l true) s) :
    Nonempty (Cert l s) := by
  classical
  obtain ⟨C⟩ := h.cover
  have w (A : FenceIdeal l) := C.onto _ ((encode_ideal _).mpr A.property)
  choose ind t ht eq using w
  have card (A : FenceIdeal l) : A.val.card = C.lo (ind A) + t A := by
    rw [← encode_rank, ← eq A,C.rank _ _ (ht A)]
  have member (i : C.Idx) (k : ℕ) (hk : k ≤ C.len i) :
      ∃ A, ind A = i ∧ A.val.card = C.lo i + k := by
    have g := C.valid i k hk
    have len := (good_len g).trans (congrArg Nat.succ (expand_len l true))
    obtain ⟨a,ea⟩ := encode_onto l _ len
    let A : FenceIdeal l := ⟨a,(encode_ideal _).mp (ea.symm ▸ g)⟩
    have e : C.word (ind A) (t A) = C.word i k := (eq A).trans ea
    refine ⟨A,C.sep _ _ _ _ (ht A) hk e,?_⟩
    rw [← encode_rank]
    rw [show A.val = a from rfl,ea]
    exact C.rank i k hk
  have sur : Function.Surjective ind := by
    intro i
    obtain ⟨A,hi,_⟩ := member i 0 (Nat.zero_le _)
    exact ⟨A,hi⟩
  let _ : Finite C.Idx := Finite.of_surjective ind sur
  let _ := Fintype.ofFinite C.Idx
  let e := Fintype.equivFin C.Idx
  refine ⟨{ c := Fintype.card C.Idx
            label := fun A => e (ind A)
            lo := fun j => C.lo (e.symm j)
            hi := fun j => C.lo (e.symm j) + C.len (e.symm j)
            nested := ?_
            ranges := ?_
            shifted := ?_ }⟩
  · intro A B lab le
    have i := e.injective lab
    have ca := card A
    have cb := card B
    have ea := eq A
    rw [i] at ca ea
    have f := C.mono (ind B) (t A) (t B) (by omega) (ht B)
    rw [ea,eq B] at f
    intro x hx
    exact (encode_at _ x).mp (f _ ((encode_at _ x).mpr hx))
  · intro j
    refine ⟨Nat.le_add_right _ _,?_,?_⟩
    · have g := C.center (e.symm j)
      have len := expand_len l true
      omega
    · intro k
      constructor
      · rintro ⟨lo,hi⟩
        obtain ⟨A,ha,ca⟩ := member (e.symm j) (k-C.lo (e.symm j)) (by omega)
        exact ⟨A,by rw [ha,e.apply_symm_apply],by omega⟩
      · rintro ⟨A,rfl,rfl⟩
        rw [e.symm_apply_apply,card A]
        exact ⟨Nat.le_add_right _ _,Nat.add_le_add_left (ht A) _⟩
  · intro ns
    obtain ⟨i,hi⟩ := C.witness ns
    have len := expand_len l true
    refine ⟨e i,?_⟩
    rw [e.symm_apply_apply]
    omega

variable {l : List ℕ} {s : ℤ}

def active (D : Cert l s) (k : ℕ) := {i | D.lo i ≤ k ∧ k ≤ D.hi i}

theorem Cert.rank_formula (D : Cert l s) (k : ℕ) :
    rankCount l k = (active D k).ncard := by
  unfold rankCount
  apply Set.ncard_congr (fun A _ => D.label A)
  · intro A hA
    exact ((D.ranges _).2.2 _).mpr ⟨A,rfl,hA⟩
  · intro A B hA hB e
    change A.val.card = k at hA
    change B.val.card = k at hB
    exact Subtype.ext (Finset.eq_of_subset_of_card_le (D.nested _ _ e (by omega)) (by omega))
  · intro i hi
    obtain ⟨A,ha,g⟩ := ((D.ranges i).2.2 k).mp hi
    exact ⟨A,g,ha⟩

theorem Cert.bound (D : Cert l s) (i : Fin D.c) : D.hi i ≤ l.sum+1 := by
  obtain ⟨A,_,eq⟩ := ((D.ranges i).2.2 (D.hi i)).mp ⟨(D.ranges i).1,le_rfl⟩
  rw [← eq]
  simpa [Vertex] using Finset.card_le_univ A.val

theorem Cert.symmetry (D : Cert l 0) : SymmetricRanks l := by
  intro k h
  rw [D.rank_formula,D.rank_formula]
  congr 1
  ext i
  change (D.lo i ≤ k ∧ k ≤ D.hi i) ↔ _
  have := (D.ranges i).2.1
  simp only [active,Set.mem_ofPred_eq]
  omega

theorem Cert.lopsided (D : Cert l s) (dir : s = -1 ∨ s = 1) : ¬ SymmetricRanks l := by
  obtain ⟨i,hi⟩ := D.shifted (by omega)
  have e := (D.ranges i).1
  have b := D.bound i
  intro sym
  suffices ∃ k ≤ l.sum+1, active D (l.sum+1-k) ⊂ active D k by
    obtain ⟨k,hk,g⟩ := this
    have eq := sym k hk
    rw [D.rank_formula,D.rank_formula] at eq
    exact (Set.ncard_lt_ncard g).ne eq.symm
  rcases dir with h|h
  · refine ⟨D.lo i,by omega,?_,?_⟩
    · intro j hj
      have := (D.ranges j).2.1
      simp only [active,Set.mem_ofPred_eq] at hj ⊢
      omega
    · intro bad
      have g := bad (show i ∈ active D (D.lo i) from ⟨le_rfl,e⟩)
      simp only [active,Set.mem_ofPred_eq] at g
      omega
  · refine ⟨D.hi i,b,?_,?_⟩
    · intro j hj
      have := (D.ranges j).2.1
      simp only [active,Set.mem_ofPred_eq] at hj ⊢
      omega
    · intro bad
      have g := bad (show i ∈ active D (D.hi i) from ⟨e,le_rfl⟩)
      simp only [active,Set.mem_ofPred_eq] at g
      omega

theorem Cert.interlace (D : Cert l s) (b : Bool)
    (dir : s = if b then -1 else 1) : Interlacing l b := by
  intro i hi
  rw [D.rank_formula,D.rank_formula]
  apply Set.ncard_mono
  intro j h
  have g := (D.ranges j).2.1
  simp only [active,Set.mem_ofPred_eq,interlacedRank] at h ⊢
  cases b <;> simp only [Bool.false_eq_true,if_false,if_true] at dir h ⊢ <;>
    split_ifs at h ⊢ <;> omega

end FenceChains

/-! ## The prescribed shift -/

namespace FenceChains

open OMA.S_arxiv_2008_13232

theorem first_bit (l : List ℕ) (h : l ≠ []) (p : ∀ a ∈ l, 0 < a) :
    ∃ w, expand l false = false :: w := by
  cases l with
  | nil => contradiction
  | cons a l =>
    have s := p a (by simp)
    obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : a ≠ 0)
    rw [expand,copies_left,List.cons_append]
    exact ⟨_,rfl⟩

theorem last_bit (l : List ℕ) (h : l.length % 2 ≠ 0) (p : ∀ a ∈ l, 0 < a) :
    ∃ w, expand l false = w ++ [false] := by
  induction l using List.reverseRecOn with
  | nil => contradiction
  | append_singleton l a _ =>
    have s := p a (by simp)
    simp only [List.length_append,List.length_singleton] at h
    have e : alt false l.length = false := if_pos (by omega)
    obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : a ≠ 0)
    rw [expand_app,e,expand,expand,List.append_nil,copies_right,← List.append_assoc]
    exact ⟨_,rfl⟩

theorem sides (a b : ℕ) (l : List ℕ) :
    expand (a::(l ++ [b])) true =
      copies true a ++ expand l false ++ copies (alt false l.length) b := by
  rw [expand,expand_app,expand,expand,List.append_nil,List.append_assoc]
  rfl

theorem odd_left {l : List ℕ} {a b : ℕ} (odd : l.length % 2 ≠ 0)
    (p : ∀ t ∈ l, 0 < t) (gt : b < a) :
    Code (expand (a::(l ++ [b])) true) (-1) := by
  obtain ⟨v,hv⟩ := last_bit _ odd p
  have g := same_many (different true (copies true (a-b-1) ++ v)) true b
  rw [sides, show alt false l.length = true from if_neg odd,hv,
    show a=b+(a-b-1+1) by omega, copies_join true b, copies_left true (a-b-1)]
  simpa [bias,List.append_assoc] using g

theorem odd_right {l : List ℕ} {a b : ℕ} (odd : l.length % 2 ≠ 0)
    (p : ∀ t ∈ l, 0 < t) (lt : a < b) :
    Code (expand (a::(l ++ [b])) true) 1 := by
  obtain ⟨v,hv⟩ := first_bit l (by rintro rfl; simp at odd) p
  have g := same_many (different false (v ++ copies true (b-a-1))) true a
  rw [sides, show alt false l.length = true from if_neg odd,hv,
    show b=(b-a-1+1)+a by omega, copies_join true (b-a-1+1),copies_right true (b-a-1)]
  simpa [bias,List.append_assoc] using g

theorem prescribed (l : List ℕ) (nonempty : l ≠ []) (pos : ∀ t ∈ l, 0 < t) :
    ∃ s, Code (expand l true) s ∧ PrescribedShift l s := by
  induction l using List.bidirectionalRec with
  | nil => contradiction
  | singleton a =>
    refine ⟨0,?_,by simp [PrescribedShift]⟩
    simpa [expand] using Code.run true a
  | cons_append a l b ih =>
    have ha := pos a (by simp)
    have hb := pos b (by simp)
    have p : ∀ t ∈ l, 0 < t := fun t h => pos t (by simp [h])
    have long : (a::(l ++ [b])).length ≠ 1 := by simp
    have eq : (a::(l ++ [b])).length % 2 = 0 ↔ l.length % 2 = 0 := by
      simp only [List.length_cons,List.length_append,List.length_nil]
      omega
    by_cases even : l.length % 2 = 0
    · refine ⟨-1,?_,?_⟩
      · have altb : alt false l.length = false := if_pos even
        obtain ⟨x,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : a ≠ 0)
        obtain ⟨y,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : b ≠ 0)
        rw [sides,altb,copies_left true x,copies_right false y]
        simpa [bias,List.append_assoc] using
          different true (copies true x ++ expand l false ++ copies false y)
      · rw [PrescribedShift,if_neg long,if_pos (eq.mpr even)]
    have ne := mt eq.mp even
    have first : (a::(l ++ [b])).headD 0 = a := rfl
    have last : ((a::(l ++ [b])).getLast?).getD 0 = b := by
      rw [← List.cons_append,List.getLast?_concat]
      rfl
    rcases lt_trichotomy a b with lt|rfl|gt
    · refine ⟨1,odd_right even p lt,?_⟩
      rw [PrescribedShift,if_neg long,if_neg ne,first,last,if_neg (by omega),if_pos lt]
    · obtain ⟨s,hc,_⟩ := ih (by rintro rfl; simp at even) p
      obtain ⟨D⟩ := certify hc
      refine ⟨-s,?_,?_⟩
      · rw [sides,show alt false l.length = true from if_neg even,
          show expand l false = flat (expand l true) from expand_flip l true]
        exact same_many hc.flip true a
      · rw [PrescribedShift,if_neg long,if_neg ne,first,last,if_neg (by omega),if_neg (by omega)]
        simp only [List.drop_succ_cons,List.drop_zero,List.dropLast_concat]
        rcases hc.values with rfl|rfl|rfl
        · exact Or.inl ⟨D.symmetry,by decide⟩
        · exact Or.inr ⟨D.lopsided (.inr rfl),Or.inl ⟨D.interlace false rfl,by decide⟩⟩
        · exact Or.inr ⟨D.lopsided (.inl rfl),Or.inr ⟨D.interlace true rfl,by decide⟩⟩
    · refine ⟨-1,odd_left even p gt,?_⟩
      rw [PrescribedShift,if_neg long,if_neg ne,first,last,if_pos gt]

end FenceChains

theorem OMA.solution : type_of% @OMA.S_arxiv_2008_13232.main := by
  intro α h p
  obtain ⟨s,hc,hp⟩ := FenceChains.prescribed α h p
  obtain ⟨D⟩ := FenceChains.certify hc
  exact ⟨s,D.c,D.label,D.lo,D.hi,hp,D.nested,D.ranges⟩
