import OMAStatements.S_mo_248266

/-!
# A space built from a rectangular coloring

We use the partition theorem of J. T. Moore, A solution to the L space
problem, Theorem 5.4, in the case of a single column. We prove that case
below. For each coordinate α we use the coloring on the tail above α,
but on the countable initial segment up to α we assign distinct natural
numbers. This ensures that all countable subsets are closed and discrete.
The tail coloring still rules out uncountable right separated sequences.

The combinatorics follows Sections 2–5 of
https://pi.math.cornell.edu/~justin/Ftp/Lspace.pdf .
We use countable closure under specific witness bounds in place of
elementary submodels and a Baire argument in place of Kronecker's theorem.
-/

namespace RectSpace
open Set Cardinal

noncomputable abbrev W : Type := (aleph 1).ord.ToType

instance : Uncountable W := by
  rw [← not_countable_iff, ← mk_le_aleph0_iff, mk_ord_toType]
  exact aleph0_lt_aleph_one.not_ge

theorem small (a : W) : (Iio a).Countable := by
  have h := mk_Iio_lt a (by rw [mk_ord_toType, Ordinal.type_toType])
  rw [mk_ord_toType] at h
  exact countable_coe_iff.mp (mk_le_aleph0_iff.mp (lt_aleph_one_iff.mp h))

theorem small' (a : W) : (Iic a).Countable := by
  rw [← Iio_union_right]
  exact (small a).union (countable_singleton _)

theorem bound {s : Set W} (hs : s.Countable) : ∃ b : W, ∀ a ∈ s, a < b := by
  by_contra! h
  have H := hs.biUnion fun a _ => small' a
  apply not_countable_univ (α := W)
  apply H.mono
  intro b _
  obtain ⟨a,ha,k⟩ := h b
  exact mem_biUnion ha k

instance : NoMaxOrder W := by
  refine ⟨fun a => ?_⟩
  obtain ⟨b,h⟩ := bound (countable_singleton a)
  exact ⟨b,h a rfl⟩

noncomputable def start : W := Classical.arbitrary W

theorem boundRange {ι : Type} [Countable ι] (f : ι → W) : ∃ b, ∀ i, f i < b := by
  obtain ⟨b,h⟩ := bound (countable_range f)
  exact ⟨b,fun i => h _ (mem_range_self _)⟩

/-- The properties of a countable limit cut needed below. -/
structure Limit (d : W) : Prop where
  pos : start < d
  step : ∀ x, x < d → ∃ y, x < y ∧ y < d

theorem Limit.above {d : W} (l : Limit d) {ι : Type} {s : Set ι} (hs : s.Finite)
    (f : ι → W) (hf : ∀ i ∈ s, f i < d) :
    ∃ b < d, ∀ i ∈ s, f i < b := by
  induction s, hs using Set.Finite.induction_on with
  | empty => exact ⟨start,l.pos,by simp⟩
  | @insert x s _ _ ih =>
    obtain ⟨a,ha,h⟩ := ih (fun i hi => hf i (Or.inr hi))
    obtain ⟨b,hb,hbd⟩ := l.step (f x) (hf x (Or.inl rfl))
    refine ⟨max a b,max_lt ha hbd,?_⟩
    rintro i (rfl | hi)
    · exact hb.trans_le (le_max_right ..)
    · exact (h i hi).trans_le (le_max_left ..)

theorem cut (f : W → W) (a : W) :
    ∃ d, a < d ∧ Limit d ∧ ∀ x, x < d → f x < d := by
  choose g hg using fun b : W =>
    bound ((small' b).insert start |>.union ((small' b).image f))
  let u : ℕ → W := Nat.rec a (fun _ b => g b)
  let S : Set W := {b | ∀ n, u n < b}
  have hS : S.Nonempty := boundRange u
  let d := wellFounded_lt.min S hS
  have hd : ∀ n, u n < d := wellFounded_lt.min_mem S hS
  have co (x) (hx : x < d) : ∃ n, x ≤ u n := by
    by_contra! h
    exact hx.not_ge (wellFounded_lt.min_le (s := S) (x := x) h)
  refine ⟨d,hd 0,⟨lt_trans (hg (u 0) start (Or.inl (Or.inl rfl))) (hd 1),?_⟩,?_⟩
  · intro x hx
    obtain ⟨n,hn⟩ := co x hx
    exact ⟨u (n+1),hg (u n) x (Or.inl (Or.inr hn)),hd (n+1)⟩
  · intro x hx
    obtain ⟨n,hn⟩ := co x hx
    exact lt_trans (hg (u n) (f x) (Or.inr ⟨x,hn,rfl⟩)) (hd (n+1))

def Large (s : Set W) : Prop := ∀ b : W, ∃ x ∈ s, b < x

theorem large_iff {s : Set W} : Large s ↔ ¬ s.Countable := by
  constructor
  · intro h c
    obtain ⟨b,hb⟩ := bound c
    obtain ⟨x,hx,e⟩ := h b
    exact e.not_ge (hb x hx).le
  · intro h b
    by_contra! he
    exact h ((small' b).mono fun x hx => he x hx)

theorem reflect (D : W → Set (Set W)) (hD : ∀ b, (D b).Countable) (a : W) :
    ∃ d, a < d ∧ Limit d ∧ ∀ b < d, ∀ s ∈ D b,
      (d ∈ s → Large s) ∧ (s.Nonempty → ∃ x ∈ s, x < d) := by
  classical
  have aux (s : Set W) : ∃ y : W, (∀ d > y, d ∈ s → Large s) ∧
      (s.Nonempty → ∃ x ∈ s, x ≤ y) := by
    by_cases h : Large s
    · obtain ⟨x,hx,_⟩ := h start
      exact ⟨x,fun _ _ _ => h,fun _ => ⟨_,hx,le_rfl⟩⟩
    · obtain ⟨b,hb⟩ := bound (not_not.mp (mt large_iff.mpr h))
      exact ⟨b,fun d hd he => False.elim (hd.not_ge (hb _ he).le),
        fun ⟨x,hx⟩ => ⟨_,hx,(hb _ hx).le⟩⟩
  choose y hy using aux
  choose f hf using fun b => bound ((hD b).image y)
  obtain ⟨d,ad,lim,h⟩ := cut f a
  refine ⟨d,ad,lim,?_⟩
  intro b bd s hs
  have yd := lt_trans (hf b _ (mem_image_of_mem _ hs)) (h b bd)
  refine ⟨(hy s).1 d yd,fun hn => ?_⟩
  obtain ⟨x,hx,hxy⟩ := (hy s).2 hn
  exact ⟨_,hx,hxy.trans_lt yd⟩

end RectSpace

namespace RectSpace
open Set

noncomputable section

/-- Enumerate each countable initial segment by distinct natural numbers. -/
theorem labels (b : W) : ∃ f : W → ℕ, InjOn f (Iic b) := by
  let := (small' b).to_subtype
  obtain ⟨f,h⟩ := Countable.exists_injective_nat (Iic b)
  refine ⟨fun x => if hx : x ≤ b then f ⟨x,hx⟩ else 0,?_⟩
  intro x hx y hy he
  dsimp at he
  rw [dif_pos (show x ≤ b from hx),dif_pos (show y ≤ b from hy)] at he
  exact congrArg Subtype.val (h he)

def lab (b : W) : W → ℕ := (labels b).choose

theorem lab_inj (b : W) : InjOn (lab b) (Iic b) := (labels b).choose_spec

def early (b : W) (n : ℕ) : Set W := {y | y < b ∧ lab b y ≤ n}

theorem early_fin (b : W) (n : ℕ) : (early b n).Finite :=
  Set.Finite.of_injOn (f := lab b) (t := Iic n) (fun _ h => h.2)
    ((lab_inj b).mono (fun _ h => h.1.le)) (finite_Iic _)

theorem first_step {a b : W} (h : a < b) :
    ∃ y ∈ Ico a b, ∀ z ∈ Ico a b, lab b y ≤ lab b z := by
  let s := lab b '' Ico a b
  have hs : s.Nonempty := ⟨_,a,⟨le_rfl,h⟩,rfl⟩
  obtain ⟨y,hy,ey⟩ := wellFounded_lt.min_mem s hs
  exact ⟨y,hy,fun z hz => ey.symm ▸ wellFounded_lt.min_le (mem_image_of_mem _ hz : lab b z ∈ s)⟩

def step (a b : W) := if h : a < b then (first_step h).choose else b

theorem step_spec {a b : W} (h : a < b) :
    step a b ∈ Ico a b ∧ ∀ z ∈ Ico a b, lab b (step a b) ≤ lab b z := by
  rw [step,dif_pos h]
  exact (first_step h).choose_spec

def weight (b x : W) : ℕ :=
  if _h : x < b then
    max (lab b (step x b)) (weight (step x b) x)
  else 0
termination_by b
decreasing_by exact (step_spec _h).1.2

theorem weight_low (b : W) (n : ℕ) :
    {x | x < b ∧ weight b x ≤ n}.Finite := by
  induction b using (wellFounded_lt (α := W)).induction with
  | h b ih =>
    have H := (early_fin b n).biUnion fun y hy => ih y hy.1
    apply ((early_fin b n).union H).subset
    rintro x ⟨xb,hx⟩
    rw [weight,dif_pos xb,max_le_iff] at hx
    have hs := (step_spec xb).1
    have he : step x b ∈ early b n := ⟨hs.2,hx.1⟩
    rcases hs.1.eq_or_lt with e | e
    · exact Or.inl (e.symm ▸ he)
    · exact Or.inr (mem_biUnion he ⟨e,hx.2⟩)

/-- The weights agree off a finite set on the common part of their domains. -/
theorem coherent (b c : W) (bc : b ≤ c) :
    {x | x < b ∧ weight c x ≠ weight b x}.Finite := by
  induction c using (wellFounded_lt (α := W)).induction generalizing b with
  | h c ih =>
    rcases bc.eq_or_lt with rfl | bc
    · simp
    let n := lab c b
    have short (y : W) (hy : y ∈ early c n) :
        {x | x < b ∧ x < y ∧ weight y x ≠ weight b x}.Finite := by
      rcases le_total b y with h | h
      · exact (ih y hy.1 b h).subset fun _ hx => ⟨hx.1,hx.2.2⟩
      · exact (ih b bc y h).subset fun _ hx => ⟨hx.2.1,Ne.symm hx.2.2⟩
    have H := (early_fin c n).biUnion short
    apply ((weight_low b n).union ((early_fin c n).union H)).subset
    rintro x ⟨xb,hx⟩
    have xc := xb.trans bc
    obtain ⟨⟨xs,sc⟩,m⟩ := step_spec xc
    have hs : step x c ∈ early c n := ⟨sc,m b ⟨xb.le,bc⟩⟩
    by_cases h : weight b x ≤ n
    · exact Or.inl ⟨xb,h⟩
    right
    rcases xs.eq_or_lt with e | e
    · exact Or.inl (e.symm ▸ hs)
    right
    refine mem_biUnion hs ⟨xb,e,?_⟩
    intro he
    apply hx
    rw [weight,dif_pos xc,he,max_eq_right (hs.2.trans (le_of_not_ge h))]

def marks (b : W) (n : ℕ) : Set W := insert start {x | x < b ∧ lab b x < n}

theorem topMark (b : W) (n : ℕ) : ∃ y ∈ marks b n, ∀ x ∈ marks b n, x ≤ y := by
  have h : (marks b n).Finite :=
    ((early_fin b n).subset fun x (hx : x ∈ {x | x < b ∧ lab b x < n}) =>
      (show x ∈ early b n from ⟨hx.1,hx.2.le⟩)).insert start
  exact Set.exists_max_image _ id h ⟨start,Or.inl rfl⟩

def mark (a b : W) : W := (topMark b (lab b (step a b))).choose

theorem mark_lt {a b : W} (ha : start < a) (ab : a < b) : mark a b < a := by
  rcases (topMark b (lab b (step a b))).choose_spec.1 with h | ⟨hb,h⟩
  · exact lt_of_eq_of_lt h ha
  · exact lt_of_not_ge fun he => h.not_ge ((step_spec ab).2 _ ⟨he,hb⟩)

theorem step_eq {a b c : W} (ab : a ≤ b) (bc : b < c) (h : mark b c < a) :
    step a c = step b c := by
  obtain ⟨ha,hm⟩ := step_spec (ab.trans_lt bc)
  obtain ⟨hb,hn⟩ := step_spec bc
  have le := hm _ ⟨ab.trans hb.1,hb.2⟩
  refine lab_inj c ha.2.le hb.2.le (le_antisymm le (le_of_not_gt ?_))
  intro hl
  have he : step a c ≤ mark b c :=
    (topMark c (lab c (step b c))).choose_spec.2 _ (Or.inr ⟨ha.2,hl⟩)
  exact h.not_ge (ha.1.trans he)

end
end RectSpace


namespace RectSpace
open Set

/-- Lower trace of a minimal walk, retaining repetitions.
Only the order in the list matters when counting oscillations. -/
noncomputable def trail (a b : W) : List W :=
  if _h : a < b then
    mark a b :: (trail a (step a b)).map (max (mark a b))
  else []
termination_by b
decreasing_by exact (step_spec _h).1.2

theorem trail_cons {a b : W} (ab : a < b) :
    trail a b = mark a b :: (trail a (step a b)).map (max (mark a b)) := by
  rw [trail,dif_pos ab]

theorem trail_start {a b : W} (ab : a < b) : mark a b ∈ trail a b := by
  rw [trail,dif_pos ab]
  exact List.mem_cons_self

theorem trail_lt {a b : W} (ha : start < a) (x : W) (hx : x ∈ trail a b) : x < a := by
  induction b using (wellFounded_lt (α := W)).induction generalizing x with
  | h b ih =>
    rw [trail] at hx
    split at hx
    next ab =>
      rcases List.mem_cons.mp hx with rfl | h
      · exact mark_lt ha ab
      · obtain ⟨y,hy,rfl⟩ := List.mem_map.mp h
        exact max_lt (mark_lt ha ab) (ih _ (step_spec ab).1.2 _ hy)
    next => simp at hx

theorem trail_splice {a b c q : W} (qa : q < a) (ab : a ≤ b) (bc : b ≤ c)
    (left : ∀ x ∈ trail b c, x < q) (right : ∀ x ∈ trail a b, q < x) :
    trail a c = trail b c ++ trail a b := by
  induction c using (wellFounded_lt (α := W)).induction with
  | h c ih =>
    rcases bc.eq_or_lt with rfl | bc
    · have e : trail b b = [] := by rw [trail,dif_neg (lt_irrefl _)]
      rw [e,List.nil_append]
    have hq := left _ (trail_start bc)
    have eq := step_eq ab bc (hq.trans qa)
    have eq' : mark a c = mark b c := congrArg (fun z => (topMark c (lab c z)).choose) eq
    have hsmall (x) (hx : x ∈ trail b (step b c)) : x < q := by
      refine lt_of_le_of_lt (le_max_right (mark b c) x) (left _ ?_)
      rw [trail,dif_pos bc]
      exact List.mem_cons_of_mem _ (List.mem_map_of_mem hx)
    have hlarge : (trail a b).map (max (mark b c)) = trail a b := by
      conv => rhs; rw [← List.map_id' (trail a b)]
      exact List.map_congr_left fun x hx => max_eq_right (hq.trans (right _ hx)).le
    have hs := (step_spec bc).1
    rw [trail_cons (ab.trans_lt bc),eq',eq,ih _ hs.2 hs.1 hsmall,
      List.map_append,hlarge,trail_cons bc,List.cons_append]

def High (q a b : W) : Prop := ∀ x ∈ trail a b, q < x

/-- The first mark tends to the limit of the walk destinations. -/
theorem Limit.rise {b : W} (lim : Limit b) {q : W} (qb : q < b) :
    ∃ r < b, ∀ a, r < a → a < b → High q a b := by
  obtain ⟨y,qy,yb⟩ := lim.step _ qb
  obtain ⟨r,rb,hr⟩ := lim.above (early_fin b (lab b y)) id (fun _ h => h.1)
  refine ⟨r,rb,?_⟩
  intro a ra ab
  have h : lab b y < lab b (RectSpace.step a b) := by
    obtain ⟨l,m⟩ := (step_spec ab).1
    exact lt_of_not_ge fun e => (hr _ ⟨m,e⟩).not_ge (ra.le.trans l)
  have k : q < mark a b :=
    lt_of_lt_of_le qy ((topMark b _).choose_spec.2 y (Or.inr ⟨yb,h⟩))
  intro x hx
  rw [trail,dif_pos ab] at hx
  rcases List.mem_cons.mp hx with rfl | h'
  · exact k
  obtain ⟨z,_,rfl⟩ := List.mem_map.mp h'
  exact k.trans_le (le_max_left ..)

theorem Limit.list_bound {d : W} (lim : Limit d) (L : List W)
    (smallL : ∀ x ∈ L, x < d) : ∃ q < d, ∀ x ∈ L, x < q := by
  induction L with
  | nil => exact ⟨start,lim.pos,by simp⟩
  | cons a l ih =>
    obtain ⟨q,hq,h⟩ := ih (fun x hx => smallL x (List.mem_cons_of_mem _ hx))
    obtain ⟨r,ar,rd⟩ := lim.step _ (smallL a List.mem_cons_self)
    refine ⟨max q r,max_lt hq rd,?_⟩
    intro x hx
    rcases List.mem_cons.mp hx with rfl | h'
    · exact ar.trans_le (le_max_right ..)
    · exact (h _ h').trans_le (le_max_left ..)

theorem Limit.agree {d : W} (lim : Limit d) (b : W) (db : d ≤ b) :
    ∃ q < d, ∀ x, q < x → x < d → weight b x = weight d x := by
  obtain ⟨q,hq,h⟩ := lim.above (coherent _ _ db) id (fun _ h => h.1)
  exact ⟨q,hq,fun x hx xd => by_contra fun e => hx.not_ge (h x ⟨xd,e⟩).le⟩

end RectSpace


namespace RectSpace
open Set

def Short (L : List W) (d : W) : Prop := ∀ x ∈ L, x < d

abbrev Request (C : Type) := List W → W → W → C → Set W

def family {C : Type} (P : Request C) (b : W) : Set (Set W) :=
  {s | ∃ (L : List W) (q r : W) (z : C), (∀ x ∈ L, x ≤ b) ∧ q ≤ b ∧ r ≤ b ∧ s = P L q r z}

theorem family_count {C : Type} [Countable C] (P : Request C) (b : W) :
    (family P b).Countable := by
  have := (small' b).to_subtype
  let F : List (Iic b) × Iic b × Iic b × C → Set W := fun p =>
    P (p.1.map Subtype.val) p.2.1.val p.2.2.1.val p.2.2.2
  refine (countable_range F).mono ?_
  rintro _ ⟨L,q,r,z,hL,hq,hr,rfl⟩
  refine ⟨(L.attach.map (fun v => (⟨v.val,hL _ v.property⟩ : Iic b)),
    ⟨q,hq⟩,⟨r,hr⟩,z),?_⟩
  simp only [F,List.map_map,Function.comp_def]
  exact congrArg (fun l => P l q r z) (show L.attach.unattach = L by simp)

def Good (d : W) (s : Set W) : Prop :=
  (d ∈ s → Large s) ∧ (s.Nonempty → ∃ x ∈ s, x < d)

def Scope {C : Type} (P : Request C) (d : W) : Prop :=
  ∀ L, Short L d → ∀ q < d, ∀ r < d, ∀ z, Good d (P L q r z)

theorem scope_of {C : Type} (P : Request C) {d : W} (lim : Limit d)
    (h : ∀ b < d, ∀ s ∈ family P b, Good d s) : Scope P d := by
  intro L hL q hq r hr z
  obtain ⟨t,ht,h'⟩ := lim.list_bound L hL
  refine h (max t (max q r)) (max_lt ht (max_lt hq hr)) _
    ⟨L,q,r,z,fun x hx => (h' x hx).le.trans (le_max_left ..),?_,?_,rfl⟩
  · exact le_trans (le_max_left ..) (le_max_right ..)
  · exact le_trans (le_max_right ..) (le_max_right ..)

theorem scope_exists {C : Type} [Countable C] (P : Request C) (a : W) :
    ∃ d, a < d ∧ Limit d ∧ Scope P d := by
  obtain ⟨d,ad,l,h⟩ := reflect _ (family_count P) a
  exact ⟨d,ad,l,scope_of P l h⟩

variable {k : ℕ} (A : W → Fin k → W) (B : W → W)

noncomputable def readings (a : W) (L : List W) := L.map fun x i => weight (A a i) x

theorem readings_eq {a a' : W} {L : List W}
    (h : readings A a' L = readings A a L) (x) (hx : x ∈ L) (i) :
    weight (A a' i) x = weight (A a i) x :=
  congrFun (List.map_inj_left.mp h _ hx) i

def riseRequest : Request (List (Fin k → ℕ) × ℕ) := fun L q _ p =>
  {d | ∃ a, d ≤ a ∧ readings A a L = p.1 ∧
    ∀ i, ∀ x, q < x → x < d → p.2 < weight (A a i) x}

def raised (A : W → Fin k → W) : Set W :=
  {d | Limit d ∧ Scope (riseRequest A) d}

theorem raised_large : Large (raised A) := by
  intro b
  obtain ⟨d,bd,lim,h⟩ := scope_exists (riseRequest A) b
  exact ⟨d,⟨lim,h⟩,bd⟩

theorem raise_weights (ha : ∀ a i, a ≤ A a i) {q : W} (hq : q ∈ raised A)
    {L : List W} (hL : Short L q) {a : W} (qa : q ≤ a) (d : W) (n : ℕ) :
    ∃ a', d < a' ∧ readings A a' L = readings A a L ∧
      ∀ i, ∀ x, q < x → x < d → n < weight (A a' i) x := by
  obtain ⟨lim,h⟩ := hq
  let S := {x | x < q ∧ ∃ i, weight (A a i) x ≤ n}
  have fin : S.Finite := by
    apply (Set.finite_iUnion fun i => weight_low (A a i) n).subset
    rintro x ⟨hx,i,hi⟩
    exact mem_iUnion.mpr ⟨i,hx.trans_le (qa.trans (ha _ _)),hi⟩
  obtain ⟨t,tq,ht⟩ := lim.above fin id (fun _ h => h.1)
  have hmem : q ∈ riseRequest A L t t (readings A a L,n) := by
    refine ⟨a,qa,rfl,?_⟩
    exact fun i x hx xq => lt_of_not_ge fun e => hx.not_ge (ht x ⟨xq,i,e⟩).le
  obtain ⟨v,⟨a',va',he,e⟩,dv⟩ := (h L hL t tq t tq _).1 hmem d
  exact ⟨a',dv.trans_le va',he,fun i x qx xd => e i x (tq.trans qx) (xd.trans dv)⟩

/-- If the flag is set, replicate both tuples with equal weights above q.
Otherwise replicate only the column. -/
def walkRequest : Request (List ℕ × List (Fin k → ℕ) × Bool) := fun L q r p =>
  {d | ∃ b, d ≤ b ∧ trail d (B b) = L ∧ L.map (weight (B b)) = p.1 ∧
    (∀ x, r < x → x < d → High q x d) ∧
    (p.2.2 = true → ∃ a, d ≤ a ∧ readings A a L = p.2.1 ∧
      ∀ i, ∀ x, q < x → x < d → weight (A a i) x = weight (B b) x)}

def lowerRequest : Request (List (Fin k → ℕ)) := fun L q _ p =>
  {d | ∃ a, q < a ∧ readings A a L = p ∧ ∀ i, A a i ≤ d}

structure Ready (d : W) : Prop where
  lim : Limit d
  fresh : ∀ x < d, ∃ q ∈ raised A, x < q ∧ q < d
  walk : Scope (walkRequest A B) d
  lower : Scope (lowerRequest A) d

theorem ready : ∃ d, Ready A B d := by
  let D (b : W) := insert {q | q ∈ raised A ∧ b < q}
    (family (walkRequest A B) b ∪ family (lowerRequest A) b)
  have hD (b : W) : (D b).Countable := ((family_count _ b).union (family_count _ b)).insert _
  obtain ⟨d,_,lim,h⟩ := reflect D hD start
  refine ⟨d,lim,?_,scope_of _ lim ?_,scope_of _ lim ?_⟩
  · intro x xd
    obtain ⟨q,hq,eq⟩ := raised_large A x
    obtain ⟨t,⟨ht,xt⟩,td⟩ := (h x xd _ (Or.inl rfl)).2 ⟨q,hq,eq⟩
    exact ⟨t,ht,xt,td⟩
  · exact fun b hb s hs => h b hb s (Or.inr (Or.inl hs))
  · exact fun b hb s hs => h b hb s (Or.inr (Or.inr hs))

end RectSpace

namespace RectSpace
open Set

theorem Limit.aboveAll {d : W} (h : Limit d) {ι : Type} [Finite ι]
    {P : ι → W → Prop} (e : ∀ i, ∃ b < d, P i b) :
    ∃ q < d, ∀ i, ∃ b < q, P i b := by
  choose b hb h' using e
  obtain ⟨q,qd,hq⟩ := h.above (finite_univ (α := ι)) b (fun i _ => hb i)
  exact ⟨q,qd,fun i => ⟨_,hq i trivial,h' i⟩⟩

noncomputable def bit (u v x : W) : Bool := decide (weight v x < weight u x)

noncomputable def bits (u v : W) (L : List W) := L.map (bit u v)

variable {k : ℕ} {A : W → Fin k → W} {B : W → W} {d : W}

theorem sameBits {a a' b b' : W} {L : List W}
    (ha : readings A a' L = readings A a L)
    (hb : L.map (weight b') = L.map (weight b)) (i) :
    bits (A a' i) b' L = bits (A a i) b L := by
  apply List.map_congr_left
  intro x hx
  unfold bit
  rw [readings_eq A ha _ hx i, List.map_inj_left.mp hb x hx]

theorem list_weight_bound (b : W) (L : List W) :
    ∃ n, ∀ x ∈ L, weight b x ≤ n := by
  induction L with
  | nil => exact ⟨0,by simp⟩
  | cons a L ih =>
    obtain ⟨n,h⟩ := ih
    exact ⟨max (weight b a) n,by simp; exact fun x hx => Or.inr (h x hx)⟩

/-- One half of the oscillation step. The new part of the trace has a
prescribed constant comparison bit simultaneously for all the rows. -/
theorem Ready.advance (R : Ready A B d) (ha : ∀ a i, a ≤ A a i) (hb : ∀ b, b ≤ B b)
    {a b : W} (da : d ≤ a) (db : d ≤ b) (flag : Bool) :
    ∃ a' b' T, d ≤ a' ∧ d ≤ b' ∧ readings A a' (trail d (B b)) = readings A a (trail d (B b)) ∧
      trail d (B b') = trail d (B b) ++ T ∧ T ≠ [] ∧
      ∀ i, bits (A a' i) (B b') (trail d (B b')) =
        bits (A a i) (B b) (trail d (B b)) ++ List.replicate T.length flag := by
  let L := trail d (B b)
  have lim := R.lim
  have ld : Short L d := trail_lt lim.pos
  obtain ⟨t,td,ht⟩ := lim.list_bound L ld
  obtain ⟨v,vd,hv⟩ := lim.aboveAll fun i => lim.agree (A a i) (da.trans (ha a i))
  obtain ⟨u,ud,hu⟩ := lim.agree (B b) (db.trans (hb b))
  obtain ⟨q,hq,hbig,qd⟩ := R.fresh _ (max_lt td (max_lt vd ud))
  obtain ⟨tq,vq,uq⟩ := (max_lt_iff.mp hbig).imp_right max_lt_iff.mp
  have lq : Short L q := fun x hx => (ht x hx).trans tq
  obtain ⟨r,rd,hr⟩ := lim.rise qd
  let z := (L.map (weight (B b)), readings A a L, !flag)
  have mem : d ∈ walkRequest A B L q r z := by
    refine ⟨b,db,rfl,rfl,hr,fun _ => ⟨a,da,rfl,?_⟩⟩
    intro i x qx xd
    obtain ⟨w,wv,hw⟩ := hv i
    exact (hw x (wv.trans (vq.trans qx)) xd).trans (hu _ (uq.trans qx) xd).symm
  obtain ⟨d',⟨b',bd',eL,eb',rise,equal⟩,dd'⟩ := (R.walk L ld q qd r rd z).1 mem d
  let T := trail d d'
  have Tne : T ≠ [] := List.ne_nil_of_mem (trail_start dd')
  have Th : High q d d' := rise d rd dd'
  have Tb : Short T d := trail_lt lim.pos
  have sp : trail d (B b') = L ++ T := by
    rw [trail_splice qd dd'.le (bd'.trans (hb _)) (eL.symm ▸ lq) Th, eL]
  have E : ∃ a', d ≤ a' ∧ readings A a' L = readings A a L ∧
      ∀ i, ∀ x ∈ T, bit (A a' i) (B b') x = flag := by
    cases flag with
    | false =>
      obtain ⟨a',ad',ea',ex⟩ := equal rfl
      refine ⟨a',dd'.le.trans ad',ea',?_⟩
      intro i x hx
      simp [bit,ex i x (Th _ hx) ((Tb _ hx).trans dd')]
    | true =>
      obtain ⟨n,hn⟩ := list_weight_bound (B b') T
      obtain ⟨a',ad',ea',ex⟩ := raise_weights A ha hq lq (qd.le.trans da) d n
      refine ⟨a',ad'.le,ea',?_⟩
      intro i x hx
      exact decide_eq_true ((hn _ hx).trans_lt (ex i x (Th _ hx) (Tb _ hx)))
  obtain ⟨a',ad',ea',e'⟩ := E
  refine ⟨a',b',T,ad',dd'.le.trans bd',ea',sp,Tne,?_⟩
  intro i
  have old : bits (A a' i) (B b') L = bits (A a i) (B b) L :=
    sameBits ea' eb' i
  have new : bits (A a' i) (B b') T = List.replicate T.length flag := by
    calc
      _ = T.map (fun _ => flag) := List.map_congr_left (e' i)
      _ = _ := by simp
  rw [sp]
  exact (List.map_append ..).trans (congrArg₂ List.append old new)

end RectSpace


namespace RectSpace
open Set

def score (s : Bool) : List Bool → ℕ
  | [] => 0
  | t :: ts => (if t && !s then 1 else 0) + score t ts

def Ends (l : List Bool) (n : ℕ) : Prop :=
  ∀ u, score false (l ++ u) = n + score true u

theorem score_flat (t : Bool) (u : List Bool) (n : ℕ) :
    score t (List.replicate n t ++ u) = score t u := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [List.replicate_succ,List.cons_append,score,ih]
    cases t <;> simp

theorem score_end (s : Bool) (l : List Bool) (u : List Bool) (n : ℕ) (hn : n ≠ 0) :
    score s ((l ++ List.replicate n true) ++ u) =
    score s (l ++ List.replicate n true) + score true u := by
  induction l generalizing s with
  | nil =>
    obtain _ | n := n
    · contradiction
    rw [List.nil_append,List.replicate_succ,List.cons_append,score,score,score_flat]
    have e := score_flat true [] n
    rw [List.append_nil,score] at e
    rw [e,Nat.add_zero]
  | cons t l ih =>
    rw [List.cons_append,List.cons_append,score,score,ih,Nat.add_assoc]

theorem Ends.next {l : List Bool} {v : ℕ} (E : Ends l v)
    (m n : ℕ) (hm : m ≠ 0) (hn : n ≠ 0) :
    Ends ((l ++ List.replicate m false) ++ List.replicate n true) (v+1) := by
  intro u
  cases m with
  | zero => contradiction
  | succ m =>
    cases n with
    | zero => contradiction
    | succ n =>
      rw [List.append_assoc,List.append_assoc,E,List.replicate_succ,
        List.cons_append,score,score_flat,List.replicate_succ,List.cons_append,score,score_flat]
      simp [Nat.add_assoc]

noncomputable def osc (u v : W) : ℕ := score false (bits u v (trail u v))

variable {k : ℕ} {A : W → Fin k → W} {B : W → W} {d : W}

/-- Alternating the two trace extensions creates one new oscillation in
each row. The last bit is true to make the subsequent splice uniform. -/
theorem Ready.stair (R : Ready A B d) (ha : ∀ a i, a ≤ A a i) (hb : ∀ b, b ≤ B b) (n : ℕ) :
    ∃ (z : Fin k → ℕ) (a b : W), d ≤ a ∧ d ≤ b ∧
      (∀ i, Ends (bits (A a i) (B b) (trail d (B b))) (z i + n)) ∧
      ∀ m ≤ n, ∃ j, d ≤ j ∧ (∀ x ∈ trail d (B j), x ∈ trail d (B b)) ∧
        ∀ i, Ends (bits (A a i) (B j) (trail d (B j))) (z i + m) := by
  induction n with
  | zero =>
    obtain ⟨a,b,T,da,db,_,_,nt,h⟩ := R.advance ha hb le_rfl le_rfl true
    let z (i) := score false (bits (A a i) (B b) (trail d (B b)))
    have hz (i) : Ends (bits (A a i) (B b) (trail d (B b))) (z i + 0) := by
      intro u
      dsimp [z]
      rw [h i]
      exact score_end _ _ _ _ (mt List.length_eq_zero_iff.mp nt)
    refine ⟨z,a,b,da,db,hz,?_⟩
    intro m hm
    obtain rfl : m = 0 := by omega
    exact ⟨b,db,fun _ h => h,hz⟩
  | succ n ih =>
    obtain ⟨z,a,b,da,db,h,old⟩ := ih
    obtain ⟨a',b',T,da',db',ea,eT,nt,hT⟩ := R.advance ha hb da db false
    obtain ⟨a'',b'',U,da'',db'',ea',eU,nu,hU⟩ := R.advance ha hb da' db' true
    have step (i) : Ends (bits (A a'' i) (B b'') (trail d (B b''))) (z i + (n+1)) := by
      rw [hU i,hT i,← Nat.add_assoc]
      exact (h i).next _ _ (mt List.length_eq_zero_iff.mp nt) (mt List.length_eq_zero_iff.mp nu)
    refine ⟨z,a'',b'',da'',db'',step,?_⟩
    intro m hm
    rcases hm.eq_or_lt with rfl | he
    · exact ⟨_,db'',fun _ h => h,step⟩
    obtain ⟨j,dj,sub,ej⟩ := old m (by omega)
    have sub' (x) (hx : x ∈ trail d (B j)) : x ∈ trail d (B b') := by
      rw [eT]
      exact List.mem_append_left _ (sub x hx)
    refine ⟨j,dj,fun x hx => eU.symm ▸ List.mem_append_left _ (sub' x hx),?_⟩
    intro i
    have eq : bits (A a'' i) (B j) (trail d (B j)) = bits (A a i) (B j) (trail d (B j)) := by
      apply List.map_congr_left
      intro x hx
      unfold bit
      rw [readings_eq A ea' _ (sub' x hx) i,readings_eq A ea _ (sub x hx) i]
    rw [eq]
    exact ej i

theorem progression (A : W → Fin k → W) (B : W → W)
    (ha : ∀ a i, a ≤ A a i) (hb : ∀ b, b ≤ B b) (n : ℕ) :
    ∃ (a : W) (v : Fin k → ℕ), ∀ m ≤ n, ∃ b, (∀ i, A a i < B b) ∧ a < b ∧
      ∀ i, osc (A a i) (B b) = v i + m := by
  obtain ⟨d,R⟩ := ready A B
  obtain ⟨z,a,b,da,_,_,old⟩ := R.stair ha hb n
  choose j dj sub ends using fun m : Fin (n+1) => old m.val (Nat.le_of_lt_succ m.isLt)
  have lim := R.lim
  obtain ⟨p,pd,hp⟩ := lim.list_bound (trail d (B b)) (trail_lt lim.pos)
  obtain ⟨t,td,ht⟩ := lim.aboveAll fun m => lim.agree (B (j m)) ((dj m).trans (hb _))
  let q := max p t
  have qd : q < d := max_lt pd td
  obtain ⟨r,rd,hr⟩ := lim.rise qd
  let L := trail d (B b)
  have ld : Short L d := trail_lt lim.pos
  let s := max start (max r q)
  have sd : s < d := max_lt lim.pos (max_lt rd qd)
  obtain ⟨w,hw⟩ := boundRange (A a)
  have mem : w ∈ lowerRequest A L s s (readings A a L) :=
    ⟨a,sd.trans_le da,rfl,fun i => (hw i).le⟩
  obtain ⟨u,⟨c,sc,ec,hc⟩,ud⟩ := (R.lower L ld s sd s sd _).2 ⟨w,mem⟩
  -- Ensure the selected row index itself is below d even for the empty tuple.
  by_cases hk : Nonempty (Fin k)
  · obtain ⟨i₀⟩ := hk
    let v (i) := z i + score true (bits (A c i) d (trail (A c i) d))
    refine ⟨c,v,?_⟩
    intro m hm
    let t' : Fin (n+1) := ⟨m,by omega⟩
    have cd (i) := (hc i).trans_lt ud
    have db := (dj t').trans (hb _)
    refine ⟨j t',fun i => (cd i).trans_le db,(ha _ i₀).trans_lt ((cd i₀).trans_le (dj t')),?_⟩
    intro i
    have sc' := sc.trans_le (ha c i)
    have K := (le_max_right start (max r q)).trans_lt sc'
    have hi := hr _ ((le_max_left ..).trans_lt K) (cd i)
    have hq := (le_max_right ..).trans_lt K
    have lo : Short (trail d (B (j t'))) q :=
      fun x hx => (hp x (sub t' x hx)).trans_le (le_max_left ..)
    have E : bits (A c i) (B (j t')) (trail d (B (j t'))) =
        bits (A a i) (B (j t')) (trail d (B (j t'))) := by
      apply List.map_congr_left
      intro x hx
      unfold bit
      rw [readings_eq A ec _ (sub t' x hx) i]
    have F : bits (A c i) (B (j t')) (trail (A c i) d) = bits (A c i) d (trail (A c i) d) := by
      obtain ⟨y,yt,hy⟩ := ht t'
      apply List.map_congr_left
      intro x hx
      unfold bit
      rw [hy _ ((yt.trans_le (le_max_right ..)).trans (hi _ hx))
        ((trail_lt ((le_max_left ..).trans_lt sc') x hx).trans (cd i))]
    have sp := trail_splice hq (cd i).le db lo hi
    unfold osc
    rw [sp,show bits (A c i) (B (j t')) (trail d (B (j t')) ++ trail (A c i) d) =
      bits (A a i) (B (j t')) (trail d (B (j t'))) ++ bits (A c i) d (trail (A c i) d)
      from (List.map_append ..).trans (congrArg₂ List.append E F),ends t' i]
    dsimp [v,t']
    omega
  · obtain ⟨b',hb'⟩ := exists_gt start
    exact ⟨start,fun _ => 0,fun _ _ => ⟨b',fun i => (hk ⟨i⟩).elim,hb',fun i => (hk ⟨i⟩).elim⟩⟩

end RectSpace


namespace RectSpace
open Set TopologicalSpace

abbrev Tor := AddCircle (1 : ℝ)
abbrev Window := ↥(countableBasis Tor)

def Repeats (P : ℕ → Prop) : Prop := ∀ n, ∃ m ≥ n, P m

noncomputable def rot (n : ℕ) (v : ℝ) : Tor := n • (v : Tor)

theorem rot_open (U : Window) (n : ℕ) : IsOpen (rot n ⁻¹' U.val) := by
  have h : Continuous (fun v : ℝ => (v : Tor)) := AddCircle.continuous_mk' 1
  exact (isOpen_of_mem_countableBasis U.property).preimage (h.const_smul n)

theorem rot_dense {P : ℕ → Prop} (h : Repeats P) (U : Window) (n : ℕ) :
    Dense {v | ∃ m ≥ n, P m ∧ rot m v ∈ U.val} := by
  obtain ⟨y,hy⟩ := nonempty_of_mem_countableBasis U.property
  obtain ⟨z,hz⟩ := QuotientAddGroup.mk_surjective y
  rw [dense_iff_exists_between]
  intro a b ab
  obtain ⟨k,hk⟩ := exists_nat_gt (1 / (b - a))
  obtain ⟨m,hm,hp⟩ := h (max (max k n) 1)
  obtain ⟨⟨km,nm⟩,pm⟩ := (max_le_iff.mp hm).imp_left max_le_iff.mp
  have pm' : (0:ℝ) < m := Nat.cast_pos.mpr pm
  have w := (div_lt_iff₀ (sub_pos.mpr ab)).mp
    (hk.trans_le (Nat.cast_le.mpr km : (k:ℝ) ≤ m))
  let j := ⌊(m:ℝ)*a - z⌋ + 1
  let v : ℝ := (z + j) / m
  have e : (m:ℝ)*v = z + j := mul_div_cancel₀ _ pm'.ne'
  have e' : rot m v = y := by
    have zj : ((j : ℝ) : Tor) = 0 := (AddCircle.coe_eq_zero_iff _).mpr ⟨j,by simp⟩
    unfold rot
    rw [← AddCircle.coe_nsmul, nsmul_eq_mul,e,AddCircle.coe_add,zj,add_zero]
    exact hz
  refine ⟨v,⟨m,nm,hp,e'.symm ▸ hy⟩,?_⟩
  unfold v j
  rw [lt_div_iff₀ pm', div_lt_iff₀ pm']
  push_cast
  constructor
  · linarith [Int.lt_floor_add_one ((m:ℝ)*a-z)]
  · linarith [Int.floor_le ((m:ℝ)*a-z)]

theorem simultaneous {ι : Type} [Countable ι] (P : ι → ℕ → Prop) :
    ∃ v : ℝ, ∀ i, Repeats (P i) → ∀ U : Window,
      Repeats fun m => P i m ∧ rot m v ∈ U.val := by
  classical
  have := (countable_countableBasis Tor).to_subtype
  let D (s : {i // Repeats (P i)} × Window × ℕ) : Set ℝ :=
    {v | ∃ m ≥ s.2.2, P s.1.val m ∧ rot m v ∈ s.2.1.val}
  have ho (s) : IsOpen (D s) := by
    rw [show D s = ⋃ m : ℕ, ⋃ (_ : s.2.2 ≤ m), ⋃ (_ : P s.1.val m),
      rot m ⁻¹' s.2.1.val by ext; simp [D,and_left_comm]]
    exact isOpen_iUnion fun _ => isOpen_iUnion fun _ => isOpen_iUnion fun _ => rot_open _ _
  have hd (s) : Dense (D s) := rot_dense s.1.property _ _
  obtain ⟨v,hv⟩ := (dense_iInter_of_isOpen ho hd).nonempty
  exact ⟨v,fun i h U n => mem_iInter.mp hv (⟨i,h⟩,U,n)⟩

abbrev Previous (b : W) := ∀ y : W, y < b → ℝ
abbrev Demands (b : W) := Finset (Iio b × Window)

def Meets {b : W} (u : Previous b) (s : Demands b) (n : ℕ) : Prop :=
  ∀ p ∈ s, rot n (u p.1.val p.1.property) ∈ p.2.val

noncomputable def pick (b : W) (u : Previous b) : ℝ := by
  have := (small b).to_subtype
  have := (countable_countableBasis Tor).to_subtype
  exact (simultaneous (Meets u)).choose

theorem pick_spec (b : W) (u : Previous b) (s : Demands b) (h : Repeats (Meets u s))
    (U : Window) : Repeats fun m => Meets u s m ∧ rot m (pick b u) ∈ U.val := by
  have := (small b).to_subtype
  have := (countable_countableBasis Tor).to_subtype
  exact (simultaneous (Meets u)).choose_spec s h U

noncomputable def speed : W → ℝ := wellFounded_lt.fix (C := fun _ : W => ℝ) pick

theorem speeds (s : Finset W) (U : W → Window) :
    Repeats fun m => ∀ i ∈ s, rot m (speed i) ∈ (U i).val := by
  classical
  refine Finset.strongInductionOn s ?_
  · intro s ih
    rcases s.eq_empty_or_nonempty with rfl | hs
    · exact fun n => ⟨n,le_rfl,by simp⟩
    let b := s.max' hs
    have hb : b ∈ s := Finset.max'_mem s hs
    have hi := ih (s.erase b) (Finset.erase_ssubset hb)
    have lt (x : ↥(s.erase b)) : x.val < b := by
      obtain ⟨ne,mem⟩ := Finset.mem_erase.mp x.property
      exact lt_of_le_of_ne (Finset.le_max' _ _ mem) ne
    let g (x : ↥(s.erase b)) : Iio b × Window := (⟨x.val,lt x⟩,U x.val)
    let T : Demands b := Finset.univ.image g
    let u : Previous b := fun y _ => speed y
    have h : Repeats (Meets u T) := by
      intro n
      obtain ⟨m,nm,em⟩ := hi n
      refine ⟨m,nm,?_⟩
      intro p hp
      obtain ⟨x,_,rfl⟩ := Finset.mem_image.mp hp
      exact em x.val x.property
    intro n
    obtain ⟨m,nm,em,em'⟩ := pick_spec _ _ _ h (U b) n
    refine ⟨m,nm,?_⟩
    intro x hx
    by_cases e : x = b
    · subst x
      have eq : speed b = pick b u := WellFounded.fix_eq _ pick _
      rw [eq]
      exact em'
    · let y : ↥(s.erase b) := ⟨x,Finset.mem_erase.mpr ⟨e,hx⟩⟩
      exact em (g y) (Finset.mem_image.mpr ⟨y,Finset.mem_univ _,rfl⟩)

end RectSpace


namespace RectSpace

open Set TopologicalSpace

theorem visit {k : ℕ} (a : Fin k → W) (inj : Function.Injective a)
    (U : Fin k → Set Tor) (ho : ∀ i, IsOpen (U i)) (hne : ∀ i, (U i).Nonempty) :
    ∃ n, ∀ i, rot n (speed (a i)) ∈ U i := by
  classical
  have windows (i) : ∃ u : Window, u.val ⊆ U i := by
    obtain ⟨x,hx⟩ := hne i
    obtain ⟨s,hs,_,sub⟩ := (isBasis_countableBasis Tor).exists_subset_of_mem_open hx (ho i)
    exact ⟨⟨s,hs⟩,sub⟩
  choose V hv using windows
  obtain ⟨s,hs,_,_⟩ := (isBasis_countableBasis Tor).exists_subset_of_mem_open
    (mem_univ (0 : Tor)) isOpen_univ
  let f := Function.extend a V (fun _ => (⟨s,hs⟩ : Window))
  obtain ⟨n,_,h⟩ := speeds (Finset.univ.image a) f 0
  refine ⟨n,fun i => hv i ?_⟩
  have m := h (a i) (Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩)
  rwa [show f (a i) = V i from inj.extend_apply _ _ _] at m

theorem visits {k : ℕ} (a : Fin k → W) (inj : Function.Injective a)
    (U : Fin k → Set Tor) (ho : ∀ i, IsOpen (U i)) (hne : ∀ i, (U i).Nonempty) :
    ∃ n : ℕ, ∀ v : Fin k → ℕ, ∃ m ≤ n, ∀ i, rot (v i + m) (speed (a i)) ∈ U i := by
  let O (m : ℕ) := ⋂ i, {z : Fin k → Tor | z i + rot m (speed (a i)) ∈ U i}
  have o (m) : IsOpen (O m) :=
    isOpen_iInter_of_finite fun i => (ho i).preimage ((continuous_apply i).add continuous_const)
  have cover : univ ⊆ ⋃ m, O m := by
    intro z _
    obtain ⟨m,h⟩ := visit a inj (fun i => (fun x => z i + x) ⁻¹' U i)
      (fun i => (ho i).preimage (continuous_const.add continuous_id)) (by
        intro i
        obtain ⟨y,hy⟩ := hne i
        exact ⟨y-z i,by simpa using (show z i + (y-z i) ∈ U i by simpa using hy)⟩)
    exact mem_iUnion.mpr ⟨m,mem_iInter.mpr h⟩
  obtain ⟨s,hs⟩ := isCompact_univ.elim_finite_subcover O o cover
  refine ⟨s.sup id,fun v => ?_⟩
  let z := fun i => rot (v i) (speed (a i))
  obtain ⟨m,hm,h⟩ := mem_iUnion₂.mp (hs (mem_univ z))
  refine ⟨m,Finset.le_sup (f := id) hm,?_⟩
  intro i
  rw [rot,add_smul]
  exact mem_iInter.mp h i

theorem unbounded_value {ι : Type} [Countable ι] (f : W → ι) :
    ∃ u, ∀ x : W, ∃ y, x < y ∧ f y = u := by
  by_contra! h
  choose b hb using h
  obtain ⟨d,hd⟩ := boundRange b
  exact hb (f d) d (hd _) rfl

/-- A version adapted to finding a repeated neighborhood. The row labels
and a lower bound on the eventual column index may both vary. -/
def Rectangular (F : W → W → ℕ) : Prop :=
  ∀ k (A : W → Fin k → W) (B : W → W) (v : W → Fin k → ℕ) (r : W → W),
    (∀ a i, a ≤ A a i) → (∀ a, Function.Injective (A a)) → (∀ b, b ≤ B b) →
    ∃ a b, r a < b ∧ ∀ i, A a i < B b ∧ F (A a i) (B b) = v a i

theorem rectangular_exists : ∃ F, Rectangular F := by
  classical
  have : Infinite Tor := by
    have := (Ico_infinite (show (0:ℝ) < 0 + 1 by norm_num)).to_subtype
    exact Infinite.of_injective _ (AddCircle.equivIco (1:ℝ) 0).symm.injective
  obtain ⟨U,hu,ho,hd⟩ := exists_seq_infinite_isOpen_pairwise_disjoint Tor
  let read (z : Tor) := if h : ∃ n, z ∈ U n then h.choose else (0 : ℕ)
  have recovers (n) (z) (hz : z ∈ U n) : read z = n := by
    have h : ∃ k, z ∈ U k := ⟨_,hz⟩
    rw [show read z = h.choose by simp [read,h]]
    exact by_contra fun e => disjoint_left.mp (hd e) h.choose_spec hz
  refine ⟨fun a b => read (rot (osc a b) (speed a)),?_⟩
  intro k A B v r ha hinj hb
  choose n hn using fun a => visits (A a) (hinj a) (U ∘ v a)
    (fun i => ho _) (fun i => (hu _).nonempty)
  obtain ⟨N,hN⟩ := unbounded_value n
  choose f hf ef using hN
  have bounds (b : W) : ∃ y, b < y ∧ ∀ a < b, r (f a) < y := by
    obtain ⟨y,h⟩ := bound (((small b).image (r ∘ f)).insert b)
    exact ⟨y,h _ (Or.inl rfl),fun a ab => h _ (Or.inr (mem_image_of_mem _ ab))⟩
  choose g hg hgf using bounds
  obtain ⟨a,z,hz⟩ := progression (A ∘ f) (B ∘ g)
    (fun i j => (hf i).le.trans (ha _ _)) (fun b => (hg b).le.trans (hb _)) N
  obtain ⟨m,hm,e⟩ := hn (f a) z
  obtain ⟨b,lt,ab,h⟩ := hz m (hm.trans_eq (ef a))
  refine ⟨f a,g b,hgf _ _ ab,fun i => ⟨lt i,?_⟩⟩
  apply recovers
  rw [show osc (A (f a) i) (B (g b)) = z i + m from h i]
  exact e i

end RectSpace

namespace RectSpace
open Set

/-- Use Moore colors above the coordinate and an injection elsewhere. -/
noncomputable def entry (F : W → W → ℕ) (b a : W) : ℕ :=
  if a < b then F a b else lab a b

theorem early_inj (F : W → W → ℕ) (a : W) :
    InjOn (fun b => entry F b a) (Iic a) := by
  intro x hx y hy h
  dsimp [entry] at h
  rw [if_neg (not_lt_of_ge hx),if_neg (not_lt_of_ge hy)] at h
  exact lab_inj _ hx hy h

theorem entry_inj (F : W → W → ℕ) : Function.Injective (entry F) := by
  intro x y h
  exact early_inj F (max x y) (le_max_left x y) (le_max_right x y) (congrFun h _)

variable {F : W → W → ℕ}

/-- Repeated coordinates can be eliminated inductively by passing to
an unbounded subfamily on which the coordinate and its value agree. -/
theorem Rectangular.meet (hf : Rectangular F) (n : ℕ)
    (S : W → Finset W) (hS : ∀ a, (S a).card = n)
    (B g : W → W) (hb : ∀ a, a ≤ B a) (hg : ∀ a, a ≤ g a) :
    ∃ a b, g a < g b ∧ ∀ x ∈ S a, entry F (B b) x = entry F (B a) x := by
  classical
  induction n generalizing S B g with
  | zero =>
    obtain ⟨b,eb⟩ := exists_gt (g start)
    exact ⟨start,b,eb.trans_le (hg _),by simp [Finset.card_eq_zero.mp (hS start)]⟩
  | succ n ih =>
    by_cases high : ∀ c : W, ∃ a, ∀ x ∈ S a, c ≤ x
    · choose f hf' using high
      let e (c) := (Finset.equivFinOfCardEq (hS (f c))).symm
      let A (c : W) (i : Fin (n+1)) := (e c i).val
      let v (c : W) (i : Fin (n+1)) := entry F (B (f c)) (A c i)
      obtain ⟨c,b,cb,h⟩ := hf _ A B v (g ∘ f)
        (fun _ _ => hf' _ _ (e _ _).property)
        (fun c _ _ eq => (e c).injective (Subtype.ext eq)) hb
      refine ⟨f c,b,cb.trans_le (hg _),?_⟩
      intro x hx
      obtain ⟨i,hi⟩ := (e c).surjective ⟨x,hx⟩
      have eq : A c i = x := congrArg Subtype.val hi
      rw [← eq,entry,if_pos (h i).1]
      exact (h i).2
    push Not at high
    obtain ⟨c,hc⟩ := high
    choose x hx hxc using hc
    have := (small c).to_subtype
    let data (a : W) : Iio c × ℕ := (⟨x a,hxc a⟩,entry F (B a) (x a))
    obtain ⟨⟨q,j⟩,hit⟩ := unbounded_value data
    choose f hlt he using hit
    have eq (i) : x (f i) = q.val := congrArg (fun y => y.1.val) (he i)
    have same (i) : entry F (B (f i)) q.val = j := by
      rw [← eq i]
      exact congrArg Prod.snd (he i)
    let T (i) := (S (f i)).erase q.val
    have sub (i) : (T i).card = n := by
      have mem : q.val ∈ S (f i) := (eq i) ▸ hx (f i)
      unfold T; rw [Finset.card_erase_of_mem mem,hS,Nat.add_sub_cancel]
    obtain ⟨a,b,ab,ha⟩ := ih T sub (B ∘ f) (g ∘ f)
      (fun i => (hlt i).le.trans (hb _)) (fun i => (hlt i).le.trans (hg _))
    refine ⟨_,_,ab,?_⟩
    intro y hy
    by_cases e : y = q.val
    · rw [e,same,same]
    · exact ha y (Finset.mem_erase.mpr ⟨e,hy⟩)

theorem Rectangular.repeatAt (hf : Rectangular F) (S : W → Finset W)
    (B : W → W) (hb : ∀ a, a ≤ B a) :
    ∃ a b, a < b ∧ ∀ x ∈ S a, entry F (B b) x = entry F (B a) x := by
  obtain ⟨n,h⟩ := unbounded_value (fun a => (S a).card)
  choose f hlt he using h
  obtain ⟨a,b,ab,e⟩ := hf.meet n (S ∘ f) he (B ∘ f) f
    (fun i => (hlt i).le.trans (hb _)) (fun i => (hlt i).le)
  exact ⟨_,_,ab,e⟩

/-- If an open cover has no countable subcover, recursively choose a
right separated sequence, avoiding also all points below the index. -/
theorem separate {ι : Type} (s : Set W) (U : ι → Set W) (cov : s ⊆ ⋃ i, U i)
    (bad : ¬ ∃ t : Set ι, t.Countable ∧ s ⊆ ⋃ i ∈ t, U i) :
    ∃ (B : W → W) (v : W → ι), (∀ a, a ≤ B a) ∧
      (∀ a, B a ∈ U (v a)) ∧ (∀ a b, a < b → B b ∉ U (v a)) := by
  classical
  have hn : s.Nonempty := by
    by_contra! he
    exact bad ⟨∅,countable_empty,by simp [he]⟩
  obtain ⟨x,hx⟩ := hn
  obtain ⟨i,hi⟩ := mem_iUnion.mp (cov hx)
  have loc (u : W) : ∃ j, u ∈ s → u ∈ U j := by
    by_cases h : u ∈ s
    · obtain ⟨j,hj⟩ := mem_iUnion.mp (cov h)
      exact ⟨_,fun _ => hj⟩
    · exact ⟨i,by simp [h]⟩
  choose v hv using loc
  have pick (a : W) (p : ∀ b : W, b < a → W) :
      ∃ y ∈ s, a ≤ y ∧ ∀ b (h : b < a), y ∉ U (v (p b h)) := by
    have := (small a).to_subtype
    let t := (v '' Iio a) ∪ range (fun b : Iio a => v (p b.val b.property))
    have ht : t.Countable := ((small a).image v).union (countable_range _)
    have h := not_subset.mp (show ¬ s ⊆ ⋃ j ∈ t, U j from fun e => bad ⟨_,ht,e⟩)
    obtain ⟨y,hy,out⟩ := h
    refine ⟨y,hy,le_of_not_gt ?_,?_⟩
    · intro e
      exact out (mem_biUnion (Or.inl (mem_image_of_mem _ e) : v y ∈ t) (hv _ hy))
    · intro b ba e
      exact out (mem_biUnion (Or.inr ⟨⟨b,ba⟩,rfl⟩ : v (p b ba) ∈ t) e)
  choose f h using pick
  let B := wellFounded_lt.fix (C := fun _ : W => W) f
  have sel (a : W) : B a ∈ s ∧ a ≤ B a ∧ ∀ b, b < a → B a ∉ U (v (B b)) := by
    have e : B a = f a (fun y _ => B y) := WellFounded.fix_eq _ f a
    rw [e]
    exact h a (fun y _ => B y)
  exact ⟨B,v ∘ B,fun a => (sel a).2.1,fun a => hv _ (sel a).1,fun a b ab => (sel b).2.2 _ ab⟩

end RectSpace

open RectSpace Set Filter TopologicalSpace Topology

theorem OMA.solution : type_of% @OMA.S_mo_248266.main := by
  classical
  obtain ⟨F,hF⟩ := rectangular_exists
  let : TopologicalSpace W := induced (entry F) inferInstance
  have emb : IsEmbedding (entry F) := IsEmbedding.induced (entry_inj F)
  have cyl (a : W) (n : ℕ) : IsOpen {x | entry F x a = n} :=
    (continuous_apply a |>.comp emb.continuous).isOpen_preimage {n} (isOpen_discrete _)
  refine ⟨W,_,⟨emb.t3Space,⟨?_⟩,?_⟩,?_⟩
  · intro s _
    rw [isLindelof_iff_countable_subcover]
    intro ι U ho cov
    by_contra bad
    obtain ⟨B,v,hb,hv,sep⟩ := separate s U cov bad
    have base (a : W) : ∃ S : Finset W, ∀ y : W,
        (∀ i ∈ S, entry F y i = entry F (B a) i) → y ∈ U (v a) := by
      obtain ⟨t,ht,e⟩ := isOpen_induced_iff.mp (ho (v a))
      have hm := hv a
      rw [← e] at hm
      obtain ⟨I,u,hu,sub⟩ := isOpen_pi_iff.mp ht _ hm
      refine ⟨I,?_⟩
      intro y hy
      rw [← e]
      apply sub
      intro i hi
      rw [hy i hi]
      exact (hu i hi).2
    choose S hs using base
    obtain ⟨a,b,ab,h⟩ := hF.repeatAt S B hb
    exact sep a b ab (hs a _ h)
  · intro h
    have := h (univ : Set W)
    obtain ⟨s,hs,hd⟩ := exists_countable_dense (↥(univ : Set W))
    obtain ⟨a,ha⟩ := bound (hs.image Subtype.val)
    have ho := (cyl a (entry F a a)).preimage
      (continuous_subtype_val (p := fun x : W => x ∈ univ))
    obtain ⟨x,hx,he⟩ := hd.exists_mem_open ho ⟨⟨a,trivial⟩,rfl⟩
    have lt := ha _ (mem_image_of_mem _ hx)
    exact lt.ne (early_inj F a lt.le (show a ≤ a from le_rfl) he)
  · intro u x h
    obtain ⟨a,ha⟩ := bound ((countable_range u).insert x)
    have hx := ha x (Or.inl rfl)
    have e : ∀ᶠ n in atTop, entry F (u n) a = entry F x a :=
      h ((cyl a (entry F x a)).mem_nhds (show x ∈ {t | entry F t a = entry F x a} from rfl))
    exact e.mono fun n hn =>
      early_inj F a (ha _ (Or.inr (mem_range_self n))).le hx.le hn
