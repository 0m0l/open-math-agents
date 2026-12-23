import OMAStatements.S_mo_512896

/-!
Binary but not countable compact intersections. Credit: @damred.
Source: kzy, MathOverflow 512896. This is a direct proof of the root.

The points lie on a binary tree of height κ = (beth_ω)⁺. There is a data
point at every node below the top, and a countable row at every node,
including the top. Each tier consists of all the data points and a uniform
tail of each row. The countable intersection has no top points and so fails
compactness by a nested family of closed cones.

The issue is to force enough common limits in *arbitrary* compact subsets.
We prescribe ultrafilter limits (Rule, Land); the resulting topology need
not have only the prescribed limits. Instead, we use closed stars, tracks
and bounded fields to prove the necessary implications of compactness.
At the top, cofinal data in a compact set force an entire tail of a row
(tops), so two compact sets can agree on a limit even there.

The first part, through binary and tower, uses just the abstract conditions
Ready. The final part constructs them: a stationary partition marks tree
depths, finite words on these depths code jumps via countable words, and
small hulls control all jumps below a proper limit of uncountable cofinality.
-/

open Set Filter Order Cardinal
noncomputable section
namespace TallFans

section

/- A convergence prescription determines a topology. Only one implication is
needed: the prescribed points really are limits. For necessity, we use
closed charts on which a prescribed limit is the only possible limit. -/
variable {A : Type}

def Free (p : Ultrafilter A) : Prop := ∀ a, ∀ᶠ x in p.toFilter, x ≠ a

abbrev space (R : Ultrafilter A → A → Prop) : TopologicalSpace A where
  IsOpen U := ∀ p y, R p y → y ∈ U → U ∈ p
  isOpen_univ := fun _ _ _ _ => univ_mem
  isOpen_inter _ _ h g p y r hy := inter_mem (h p y r hy.1) (g p y r hy.2)
  isOpen_sUnion s hs p y r hy := by
    obtain ⟨U, hU, hy⟩ := mem_sUnion.mp hy
    exact mem_of_superset (hs U hU p y r hy) (subset_sUnion_of_mem hU)

def Stable (R : Ultrafilter A → A → Prop) (s : Set A) : Prop :=
  ∀ ⦃p a⦄, R p a → s ∈ p → a ∈ s

variable {R : Ultrafilter A → A → Prop} {B : Set A}

theorem compact_of (h : ∀ (p : Ultrafilter A), Free p → B ∈ p → ∃ a ∈ B, R p a) :
    @IsCompact A (space R) B := by
  let _ := space R
  apply isCompact_iff_ultrafilter_le_nhds.mpr
  intro p hB
  have hp : B ∈ p := le_principal_iff.mp hB
  by_cases f : Free p
  · obtain ⟨a, ha, e⟩ := h p f hp
    exact ⟨a, ha, le_nhds_iff.mpr fun U hU hO => hO p a e hU⟩
  unfold Free at f
  rw [not_forall] at f
  obtain ⟨a, ha⟩ := f
  have g : ∀ᶠ x in p.toFilter, x = a := Ultrafilter.frequently_iff_eventually.mp ha
  have h' : ∀ᶠ x in p.toFilter, x ∈ B := hp
  obtain ⟨x, ex, hx⟩ := (g.and h').exists
  exact ⟨a, ex ▸ hx, le_nhds_iff.mpr fun U hu _ => g.mono fun y hy => hy.symm ▸ hu⟩

theorem capture (h : @IsCompact A (space R) B) (p : Ultrafilter A) (hB : B ∈ p) :
    ∃ a ∈ B, ∀ S ∈ p, Stable R S → a ∈ S := by
  let _ := space R
  obtain ⟨a, ha, l⟩ := isCompact_iff_ultrafilter_le_nhds.mp h p (le_principal_iff.mpr hB)
  refine ⟨a, ha, fun S hS hs => ?_⟩
  have ho : IsOpen Sᶜ := by
    intro q y r hy
    exact Ultrafilter.compl_mem_iff_notMem.mpr fun t => hy (hs r t)
  by_contra he
  exact Ultrafilter.compl_mem_iff_notMem.mp (le_nhds_iff.mp l Sᶜ he ho) hS

theorem take_star (fr : ∀ ⦃q a⦄, R q a → Free q)
    (h : @IsCompact A (space R) B) (s : ℕ → A) (hb : ∀ n, s n ∈ B)
    (thin : ∀ a, ∀ᶠ n in atTop, s n ≠ a)
    (r : A) (uniq : ∀ ⦃q a⦄, R q a → range s ∈ q → a = r) : r ∈ B := by
  let p := (Ultrafilter.of (atTop : Filter ℕ)).map s
  have ev : ∀ T : Set A, (∀ᶠ n in atTop, s n ∈ T) → T ∈ p :=
    fun _ e => Ultrafilter.mem_map.mpr (Ultrafilter.of_le _ e)
  obtain ⟨a, ha, H⟩ := capture h p (ev B (Eventually.of_forall hb))
  have e := thin a
  · have m : a ∈ insert r (range s \ {a}) := by
      apply H _ (ev _ (e.mono fun n he => .inr ⟨mem_range_self n, he⟩))
      intro q b t m
      have hq : ∀ᶠ x in q.toFilter, x ∈ insert r (range s \ {a}) := m
      have mq : range s ∈ q := (hq.and (fr t r)).mono fun x hx =>
        (hx.1.resolve_left hx.2).1
      exact .inl (uniq t mq)
    exact (m.resolve_right fun he => he.2 rfl) ▸ ha

end

/- Points and cones. A set of indices below a given depth is a binary word. -/
section

abbrev U {A : Type} (p : Ultrafilter A) := p.toFilter

theorem along {A : Type} {q : Ultrafilter A} (fq : Free q) {s : ℕ → A}
    (mq : range s ∈ q) {P : A → Prop} (e : ∀ᶠ n in atTop, P (s n)) : ∀ᶠ a in U q, P a := by
  obtain ⟨k, hk⟩ := eventually_atTop.1 e
  have b : ∀ m : ℕ, ∀ᶠ a in U q, ∀ i < m, a ≠ s i := by
    intro m
    induction m with
    | zero => exact Eventually.of_forall fun _ _ h => False.elim (Nat.not_lt_zero _ h)
    | succ n ih =>
      filter_upwards [ih, fq (s n)] with x hx h'
      intro i hi
      obtain rfl | l := (Nat.lt_succ_iff.mp hi).eq_or_lt
      · exact h'
      · exact hx _ l
  have m : ∀ᶠ a in U q, a ∈ range s := mq
  filter_upwards [b k, m] with a ha ma
  obtain ⟨i, rfl⟩ := ma
  exact hk _ (le_of_not_gt fun h => ha i h rfl)

theorem avoid {A : Type} {q : Ultrafilter A} {P : A → Prop}
    (h : ¬ ∀ᶠ a in U q, P a) : ∀ᶠ a in U q, ¬ P a :=
  Ultrafilter.compl_mem_iff_notMem.mpr h

theorem atom {A : Type} {p : Ultrafilter A}
    (nf : ¬ Free p) : ∃ a, ∀ᶠ b in U p, b = a := by
  unfold Free at nf
  obtain ⟨a, h⟩ := not_forall.mp nf
  exact ⟨a, Ultrafilter.frequently_iff_eventually.mp h⟩

structure Pt (I : Type) [LinearOrder I] [OrderTop I] where
  d : I
  bits : Set I
  level : Option ℕ
  sub : bits ⊆ Iio d
  live : level = none → d < ⊤

variable {I M : Type} [LinearOrder I] [OrderTop I]

variable {i j l k : I} {x y : Set I} {a b : Pt I} {p : Ultrafilter (Pt I)}

def trim (x : Set I) (i : I) := x ∩ Iio i

def datum (x : Set I) {i : I} (h : i < ⊤) : Pt I :=
  ⟨i, trim x i, none, inter_subset_right, fun _ => h⟩

def row (x : Set I) (i : I) (n : ℕ) : Pt I :=
  ⟨i, trim x i, some n, inter_subset_right, by simp⟩

def signal (x : Set I) (i : I) : Set I := insert i (trim x i)

theorem Pt.uniq (d : a.d = b.d) (w : a.bits = b.bits) (r : a.level = b.level) : a = b := by
  cases a; cases b; cases d; cases w; cases r; rfl

def EqOn (x y : Set I) (l : I) : Prop := ∀ j < l, (j ∈ x ↔ j ∈ y)

omit [OrderTop I] in
theorem EqOn.mono (h : EqOn x y l) (e : i ≤ l) : EqOn x y i :=
  fun _ hj => h _ (hj.trans_le e)

omit [OrderTop I] in
theorem EqOn.symm (h : EqOn x y l) : EqOn y x l := fun _ h' => (h _ h').symm

omit [OrderTop I] in
theorem EqOn.trans {z : Set I} (h : EqOn x y l) (g : EqOn y z l) : EqOn x z l :=
  fun _ h' => (h _ h').trans (g _ h')

omit [OrderTop I] in
theorem EqOn.trim_eq (h : EqOn x y l) : trim x l = trim y l := by
  ext i
  exact ⟨fun hi => ⟨(h i hi.2).mp hi.1, hi.2⟩,
    fun hi => ⟨(h i hi.2).mpr hi.1, hi.2⟩⟩

omit [OrderTop I] in
theorem EqOn.signal_eq (h : EqOn x y l) : signal x l = signal y l :=
  congrArg (insert l) h.trim_eq

theorem EqOn.datum_eq (h : EqOn x y l) (e : l < ⊤) :
    datum x e = datum y e := Pt.uniq rfl h.trim_eq rfl

theorem EqOn.row_eq (h : EqOn x y l) (n : ℕ) :
    row x l n = row y l n := Pt.uniq rfl h.trim_eq rfl

omit [OrderTop I] in
theorem trim_on (x : Set I) (i : I) : EqOn (trim x i) x i :=
  fun _ h => ⟨fun u => u.1, fun u => ⟨u,h⟩⟩

omit [OrderTop I] in
theorem signal_on (x : Set I) (i : I) : EqOn (signal x i) x i :=
  fun _ h => ⟨fun u => (u.resolve_left h.ne).1, fun u => .inr ⟨u,h⟩⟩

theorem bits_eq (h : EqOn a.bits x a.d) : a.bits = trim x a.d :=
  (inter_eq_self_of_subset_left a.sub).symm.trans h.trim_eq

def cone (x : Set I) (l : I) : Set (Pt I) := {a | l ≤ a.d ∧ EqOn a.bits x l}

def chain (x : Set I) (a : Pt I) : Prop := EqOn a.bits x a.d

def arm (x : Set I) (i : I) (a : Pt I) : Prop :=
  i < a.d ∧ EqOn a.bits x i ∧ ¬ (i ∈ a.bits ↔ i ∈ x)

theorem arm.not_chain (h : arm x i a) : ¬ chain x a := fun e => h.2.2 (e _ h.1)

theorem cone_mono (e : i ≤ j) : cone x j ⊆ cone x i :=
  fun _ h => ⟨e.trans h.1, h.2.mono e⟩

theorem cone_disjoint (h : a ∈ cone x i) (g : a ∈ cone y i) : EqOn x y i :=
  h.2.symm.trans g.2

theorem chain_iff (d : a.d = i) : chain x a ↔ a ∈ cone x i := by
  subst i
  exact ⟨fun h => ⟨le_rfl, h⟩, fun h => h.2⟩

theorem datum_chain (x : Set I) (h : i < ⊤) : chain x (datum x h) := trim_on _ _

theorem row_chain (x : Set I) (i : I) (n : ℕ) : chain x (row x i n) := trim_on _ _

end

/- An ultrafilter stays over one node or approaches a first missing cone. -/
section

variable {I M : Type} [LinearOrder I] [OrderTop I]
variable {i j l k : I} {x y : Set I} {a b : Pt I} {p q : Ultrafilter (Pt I)}

def Border (l : I) := (∃ i, i < l) ∧ ∀ i < l, ∃ j, i < j ∧ j < l

def Short (l : I) := ∃ t : ℕ → I, (∀ n, t n < l) ∧ ∀ i < l, ∃ n, i < t n

def Long (l : I) := Border l ∧ ¬ Short l

def Cof (s : Set I) (l : I) := ∀ i < l, ∃ j ∈ s, i < j ∧ j < l

structure Near (p : Ultrafilter (Pt I)) (x : Set I) (l : I) : Prop where
  lim : Border l
  starts : ∀ i < l, ∀ᶠ a in U p, a ∈ cone x i
  miss : ∀ᶠ a in U p, a ∉ cone x l

theorem Near.past (h : Near p x l) (e : i < l) :
    ∀ᶠ a in U p, i < a.d ∧ (i ∈ a.bits ↔ i ∈ x) := by
  obtain ⟨j, ij, jl⟩ := h.lim.2 i e
  exact (h.starts _ jl).mono fun _ ha => ⟨ij.trans_le ha.1, ha.2 i ij⟩

theorem Near.common (h : Near p x l) (g : ∀ᶠ a in U p, a ∈ cone y i) :
    i < l ∧ EqOn x y i := by
  have eq : ∀ j < l, j < i → (j ∈ x ↔ j ∈ y) := by
    intro j jl ji
    obtain ⟨a, ha, ga⟩ := ((h.past jl).and g).exists
    exact ha.2.symm.trans (ga.2 j ji)
  have il : i < l := by
    by_contra! e
    obtain ⟨a, ha, ga⟩ := (h.miss.and g).exists
    exact ha ⟨e.trans ga.1, fun j jl => (ga.2 _ (jl.trans_le e)).trans
      (eq _ jl (jl.trans_le e)).symm⟩
  exact ⟨il, fun j ji => eq _ (ji.trans il) ji⟩

theorem Near.uniq (h : Near p x l) (g : Near p y k) : l = k := by
  apply le_antisymm
  · exact le_of_not_gt fun e => lt_irrefl _ (g.common (h.starts _ e)).1
  · exact le_of_not_gt fun e => lt_irrefl _ (h.common (g.starts _ e)).1

theorem Near.compare (h : Near p x l) (g : Near p y l) : EqOn x y l := by
  intro i hi
  obtain ⟨a, hx, hy⟩ := ((h.past hi).and (g.past hi)).exists
  exact hx.2.symm.trans hy.2

theorem Near.on_chain (h : Near p x l) (c : ∀ᶠ a in U p, chain x a) :
    ∀ᶠ a in U p, a.d < l := by
  filter_upwards [h.miss, c] with a ha ca
  exact lt_of_not_ge fun g => ha (cone_mono g ((chain_iff rfl).mp ca))

theorem Near.chain_iff (h : Near p x l) (g : Near p y l) :
    (∀ᶠ a in U p, chain x a) ↔ ∀ᶠ a in U p, chain y a := by
  have f : ∀ {w z}, Near p w l → Near p z l → (∀ᶠ a in U p, chain w a) →
      ∀ᶠ a in U p, chain z a := by
    intro w z hw hz c
    filter_upwards [c, hw.on_chain c] with a ha ea
    exact EqOn.trans ha ((hw.compare hz).mono ea.le)
  exact ⟨f h g, f g h⟩

theorem Near.unfixed (h : Near p x l) (b : Pt I) :
    ∀ᶠ a in U p, a.d ≠ b.d ∨ a.bits ≠ b.bits := by
  by_contra bad
  have e := avoid bad
  have eq : ∀ᶠ a in U p, a.d = b.d ∧ a.bits = b.bits := e.mono (by simp)
  have d : l ≤ b.d := by
    by_contra! g
    obtain ⟨a, hh, ea⟩ := ((h.past g).and eq).exists
    exact hh.1.ne ea.1.symm
  have bits : EqOn b.bits x l := by
    intro i hi
    obtain ⟨a, hh, ea⟩ := ((h.past hi).and eq).exists
    rw [← ea.2]
    exact hh.2
  obtain ⟨a, ha, ea⟩ := (h.miss.and eq).exists
  exact ha ⟨ea.1.symm ▸ d, ea.2.symm ▸ bits⟩

theorem Near.free (h : Near p x l) : Free p :=
  fun b => (h.unfixed b).mono fun a ha e => by subst a; simp at ha

def AtNode (p : Ultrafilter (Pt I)) (x : Set I) (l : I) : Prop :=
  ∀ᶠ a in U p, a.d = l ∧ a.bits = trim x l

theorem AtNode.not_near (f : AtNode p x l) (h : Near p y k) : False := by
  obtain ⟨a, da, wa⟩ := f.exists
  obtain ⟨b, ⟨db, wb⟩, h⟩ := (f.and (h.unfixed a)).exists
  exact h.elim (fun h => h (db.trans da.symm)) (fun h => h (wb.trans wa.symm))

theorem locate [WellFoundedLT I] (p : Ultrafilter (Pt I)) :
    ∃ x l, AtNode p x l ∨ Near p x l := by
  let x : Set I := {i | ∀ᶠ a in U p, i ∈ a.bits}
  have bit (i : I) : ∀ᶠ a in U p, (i ∈ a.bits ↔ i ∈ x) := by
    by_cases h : i ∈ x
    · simpa [h] using (show ∀ᶠ a in U p, i ∈ a.bits from h)
    · simpa [h] using avoid (show ¬ ∀ᶠ a in U p, i ∈ a.bits from h)
  have exact_d (i : I) (h : ∀ᶠ a in U p, a ∈ cone x i)
      (e : ∀ᶠ a in U p, a.d = i) : AtNode p x i := by
    filter_upwards [h,e] with a ha da
    refine ⟨da, ?_⟩
    subst i
    exact bits_eq ha.2
  by_cases hn : ∃ i, AtNode p x i
  · obtain ⟨i, hi⟩ := hn
    exact ⟨x, i, .inl hi⟩
  let s := {i | ¬ ∀ᶠ a in U p, a ∈ cone x i}
  have ne : s.Nonempty := by
    refine ⟨⊤, fun h => hn ⟨⊤, exact_d ⊤ h ?_⟩⟩
    exact h.mono fun _ ha => top_unique ha.1
  let l := wellFounded_lt.min s ne
  have sm : ¬ ∀ᶠ a in U p, a ∈ cone x l := wellFounded_lt.min_mem s ne
  have start (i) (e : i < l) : ∀ᶠ a in U p, a ∈ cone x i := by
    by_contra b
    exact wellFounded_lt.not_lt_min s (show i ∈ s from b) e
  have low : ∃ i, i < l := by
    by_contra! h
    exact sm (Eventually.of_forall fun a => ⟨h a.d, fun i e =>
      False.elim (e.not_ge (h i))⟩)
  refine ⟨x, l, .inr ⟨⟨low, ?_⟩, start, avoid sm⟩⟩
  intro i hi
  by_contra! bad
  have neq : ¬ ∀ᶠ a in U p, a.d = i := fun e => hn ⟨i,exact_d i (start _ hi) e⟩
  apply sm
  filter_upwards [start i hi, avoid neq, bit i] with a ha da ba
  refine ⟨bad _ (lt_of_le_of_ne ha.1 (Ne.symm da)), ?_⟩
  intro j hj
  obtain h | rfl | h := lt_trichotomy j i
  · exact ha.2 j h
  · exact ba
  · exact False.elim (hj.not_ge (bad j h))

end

/- Abstract combinatorial data and the prescribed limits. -/
section

variable {I M : Type} [LinearOrder I] [OrderTop I]
variable {i j l k : I} {x y : Set I} {a b : Pt I} {p q : Ultrafilter (Pt I)}

structure Wheel (I : Type) where
  fire : Set I
  shade : I → ℕ
  tag : I → ℕ → I
  code : I → ℕ → I

variable {F : Wheel I} {m n : ℕ}

def Shows (F : Wheel I) (l : I) (n : ℕ) :=
  ∀ s, Cof s l → Cof {k | Short k ∧ F.shade k = n ∧ Cof s k} l

structure Hull (F : Wheel I) (x : Set I) (W : Set I) : Prop where
  closed : ∀ l, Border l → Cof W l → l ∈ W
  stop : ⊤ ∉ W
  decode : ∀ j < ⊤, (∀ n, ∃ t ∈ W, F.tag t n = F.code j n) → j ∈ W
  mark : ∀ u ∈ W, Short u → ∀ i ∈ x, i < ⊤ → u < i → (∀ t, u < t → t < i → t ∉ x) → i ∈ W

structure Ready (F : Wheel I) : Prop where
  long : Long (⊤ : I)
  inj : ∀ i j, i < ⊤ → j < ⊤ → F.code i = F.code j → i = j
  spark : ∀ l ∈ F.fire, Short l
  reflect : ∀ l, Long l → ∃ n, Shows F l n
  many : ∀ n, Shows F ⊤ n
  calibrate : ∀ s, Cof s ⊤ →
    (∀ i, Short i → Cof s i → i ∉ F.fire → i ∈ s) →
    Cof {k | k ∈ F.fire ∧ ∀ j < ⊤, ∀ n : ℕ,
      Cof {t | t ∈ s ∧ ∀ r ≤ n, F.tag t r = F.code j r} k} ⊤
  chart : ∀ l < ⊤, Long l → ∀ s, Cof s l → ∀ x, ∃ W, Hull F x W ∧ Cof (s ∩ W) l

def Data (p : Ultrafilter (Pt I)) := ∀ᶠ a in U p, a.level = none

def Fixed (p : Ultrafilter (Pt I)) (m : ℕ) := ∀ᶠ a in U p, a.level = some m

def Rising (p : Ultrafilter (Pt I)) :=
  ∀ n : ℕ, ∀ᶠ a in U p, ∃ m > n, a.level = some m

def Line (p : Ultrafilter (Pt I)) (x : Set I) := ∀ᶠ a in U p, chain x a

def Jumps (F : Wheel I) (p : Ultrafilter (Pt I)) (x : Set I) (l j : I) :=
  l ∈ F.fire ∧ l < j ∧ j < ⊤ ∧ Line p x ∧
    ∀ n, ∀ᶠ a in U p, F.tag a.d n = F.code j n

theorem Data.not_fixed (d : Data p) (e : Fixed p m) : False := by
  obtain ⟨a, ha, ga⟩ := (d.and e).exists
  simp [ha] at ga

theorem Rising.not_data (r : Rising p) (e : Data p) : False := by
  obtain ⟨a, ha, m, _, h⟩ := (e.and (r 0)).exists
  simp [ha] at h

theorem Rising.not_fixed (r : Rising p) (e : Fixed p m) : False := by
  obtain ⟨a, ha, k, hk, h⟩ := (e.and (r m)).exists
  exact hk.ne (Option.some.inj (ha.symm.trans h))

theorem Fixed.unique (d : Fixed p m) (e : Fixed p n) : m = n := by
  obtain ⟨a, ha, ga⟩ := (d.and e).exists
  exact Option.some.inj (ha.symm.trans ga)

theorem categorize (p : Ultrafilter (Pt I)) : Data p ∨ (∃ n, Fixed p n) ∨ Rising p := by
  by_cases d : Data p
  · exact .inl d
  by_cases e : ∃ n, Fixed p n
  · exact .inr (.inl e)
  right; right
  intro n
  have b : ∀ k, ∀ᶠ a in U p, ∀ i ≤ k, a.level ≠ some i := by
    intro k
    induction k with
    | zero =>
      filter_upwards [avoid (show ¬ Fixed p 0 from fun h => e ⟨0,h⟩)] with a ha
      simpa
    | succ k ih =>
      filter_upwards [ih, avoid (show ¬ Fixed p (k+1) from fun h => e ⟨_,h⟩)] with a ha h'
      intro i hi
      obtain rfl | l := hi.eq_or_lt
      · exact h'
      · exact ha i (Nat.le_of_lt_succ l)
  filter_upwards [avoid d, b n] with a ha he
  obtain ⟨m, hm⟩ := Option.ne_none_iff_exists'.mp ha
  exact ⟨m, lt_of_not_ge fun g => he m g hm, hm⟩

theorem Jumps.unique (r : Ready F) (e : Jumps F p x l i) (d : Jumps F p y l j) : i = j := by
  apply r.inj _ _ e.2.2.1 d.2.2.1
  funext n
  obtain ⟨a, ha, ga⟩ := ((e.2.2.2.2 n).and (d.2.2.2.2 n)).exists
  exact ha.symm.trans ga

theorem Jumps.transfer (e : Jumps F p x l i) (h : Near p x l) (g : Near p y l) :
    Jumps F p y l i :=
  ⟨e.1,e.2.1,e.2.2.1,(h.chain_iff g).mp e.2.2.2.1,e.2.2.2.2⟩

inductive Land (F : Wheel I) (p : Ultrafilter (Pt I)) (x : Set I) (l : I) : Pt I → Prop
  | plain (d : Data p) (u : l < ⊤) (e : ¬ ∃ j, Jumps F p x l j) : Land F p x l (datum x u)
  | leap (d : Data p) {j : I} (e : Jumps F p x l j) : Land F p x l (datum (signal x l) e.2.2.1)
  | summit (d : Data p) (t : l = ⊤) (m : ℕ) : Land F p x l (row x l m)
  | line {m : ℕ} (f : Fixed p m) (c : Line p x) : Land F p x l (row x l m)
  | low {m : ℕ} (f : Fixed p m) (c : ¬ Line p x) (s : Short l) :
      Land F p x l (row x l (max m (F.shade l)))
  | high {m n : ℕ} (f : Fixed p m) (c : ¬ Line p x) (s : Long l) (g : Shows F l n) :
      Land F p x l (row x l (max m n))
  | up (r : Rising p) (s : Short l) (u : l < ⊤) : Land F p x l (datum x u)
  | free (r : Rising p) (s : Long l) (m : ℕ) : Land F p x l (row x l m)

def Rule (F : Wheel I) (p : Ultrafilter (Pt I)) (a : Pt I) : Prop :=
  (Free p ∧ ∃ x l m, AtNode p x l ∧ a = row x l m) ∨
    ∃ x l, Near p x l ∧ Land F p x l a

abbrev Good (F : Wheel I) (B : Set (Pt I)) := @IsCompact _ (space (Rule F)) B

theorem free_rule (h : Rule F p a) : Free p := by
  rcases h with h | ⟨_,_,u,_⟩
  · exact h.1
  · exact u.free

theorem Land.above (h : Land F p x l a) : a ∈ cone x l := by
  cases h with
  | leap _ e =>
    exact ⟨e.2.1.le, ((trim_on _ _).mono e.2.1.le).trans (signal_on _ _)⟩
  | _ => exact ⟨le_rfl,trim_on _ _⟩

theorem cone_stable (F : Wheel I) (x : Set I) (i : I) : Stable (Rule F) (cone x i) := by
  rintro p a (⟨_,y,l,m,e,rfl⟩ | ⟨y,l,h,g⟩) (ha : ∀ᶠ a in U p, a ∈ cone x i)
  · obtain ⟨b, ⟨d,w⟩, hb⟩ := (e.and ha).exists
    exact ⟨d ▸ hb.1, (show EqOn (trim y l) x i from w ▸ hb.2)⟩
  · obtain ⟨il,c⟩ := h.common ha
    exact ⟨il.le.trans g.above.1,(g.above.2.mono il.le).trans c⟩

end

/- Control of a prescribed limit when the branch or the ultrafilter varies. -/
section

variable {I M : Type} [LinearOrder I] [OrderTop I]
variable {i j l k : I} {x y : Set I} {a b : Pt I} {p q : Ultrafilter (Pt I)}
variable {F : Wheel I} {B : Set (Pt I)} {m n : ℕ}

theorem Land.move (g : Land F p x l a) (h : Near p x l) (e : Near p y l) :
    Land F p y l a := by
  have eq := h.compare e
  have ln : Line p x ↔ Line p y := h.chain_iff e
  cases g with
  | plain d u nj =>
    rw [eq.datum_eq]
    exact .plain d u fun ⟨_,j⟩ => nj ⟨_, j.transfer e h⟩
  | leap d r =>
    rw [eq.signal_eq]
    exact .leap d (r.transfer h e)
  | summit d t m => rw [eq.row_eq]; exact .summit d t m
  | line f c => rw [eq.row_eq]; exact .line f (ln.mp c)
  | low f c s => rw [eq.row_eq]; exact .low f (mt ln.mpr c) s
  | high f c s g => rw [eq.row_eq]; exact .high f (mt ln.mpr c) s g
  | up r s u => rw [eq.datum_eq]; exact .up r s u
  | free r s m => rw [eq.row_eq]; exact .free r s m

theorem Near.land (h : Near p x l) (g : Rule F p a) : Land F p x l a := by
  rcases g with ⟨_,_,_,_,u,_⟩ | ⟨y,k,e,f⟩
  · exact (u.not_near h).elim
  · have eq := h.uniq e
    subst k
    exact f.move e h

theorem Land.data_cases (g : Land F p x l a) (d : Data p) (u : l < ⊤) :
    ((¬∃ j, Jumps F p x l j) ∧ a = datum x u) ∨
    (∃ j, ∃ h : Jumps F p x l j, a = datum (signal x l) h.2.2.1) := by
  cases g with
  | plain _ _ e => exact .inl ⟨e, rfl⟩
  | leap _ e => exact .inr ⟨_,e,rfl⟩
  | summit _ t => exact (u.ne t).elim
  | line f | low f | high f => exact (d.not_fixed f).elim
  | up r | free r => exact (r.not_data d).elim

theorem Land.normal (g : Land F p x l a) (d : Data p) (u : l < ⊤)
    (nj : ¬∃ j, Jumps F p x l j) : a = datum x u := by
  rcases g.data_cases d u with h | ⟨j,e,_⟩
  · exact h.2
  · exact (nj ⟨j,e⟩).elim

theorem Land.coded (r : Ready F) (g : Land F p x l a) (d : Data p)
    (j : Jumps F p x l i) : a = datum (signal x l) j.2.2.1 := by
  rcases g.data_cases d (j.2.1.trans j.2.2.1) with h | ⟨k,e,ea⟩
  · exact (h.1 ⟨i,j⟩).elim
  have eq := j.unique r e
  subst k
  exact ea

theorem Land.sharp (g : Land F p x l a) (f : Fixed p m) (c : ¬ Line p x)
    (s : Short l) : a = row x l (max m (F.shade l)) := by
  cases g with
  | plain d | leap d | summit d => exact (d.not_fixed f).elim
  | line _ e => exact (c e).elim
  | low h => rw [f.unique h]
  | high _ _ t => exact (t.2 s).elim
  | up r | free r => exact (r.not_fixed f).elim

theorem Land.rises (g : Land F p x l a) (f : Rising p) (s : Short l)
    (u : l < ⊤) : a = datum x u := by
  cases g with
  | plain d | leap d | summit d => exact (f.not_data d).elim
  | line e | low e | high e => exact (f.not_fixed e).elim
  | up => rfl
  | free _ t => exact (t.2 s).elim

structure Shaft (s : ℕ → Pt I) (x : Set I) (l : I) : Prop where
  lim : Short l
  starts : ∀ i < l, ∀ᶠ n in atTop, s n ∈ cone x i
  miss : ∀ n, s n ∉ cone x l

omit [OrderTop I] in
theorem Short.border (h : Short l) : Border l := by
  obtain ⟨f,e,g⟩ := h
  refine ⟨⟨_,e 0⟩, fun i hi => ?_⟩
  obtain ⟨n, hn⟩ := g i hi
  exact ⟨_,hn,e n⟩

omit [OrderTop I] in
theorem Short.ramp (h : Short l) :
    ∃ t : ℕ → I, (∀ n, t n < l) ∧ ∀ i < l, ∀ᶠ n in atTop, i < t n := by
  obtain ⟨f,e,g⟩ := h
  let t (n : ℕ) := (Finset.range (n+1)).sup' (by simp) f
  refine ⟨t, fun n => by simp [t,e], fun i hi => ?_⟩
  obtain ⟨k, hk⟩ := g _ hi
  filter_upwards [eventually_ge_atTop k] with n hn
  exact hk.trans_le (Finset.le_sup' f (Finset.mem_range.mpr (Nat.lt_succ_of_le hn)))

theorem Shaft.thin {s : ℕ → Pt I} (h : Shaft s x l) (a : Pt I) :
    ∀ᶠ n in atTop, s n ≠ a := by
  by_cases e : ∀ i < l, a ∈ cone x i
  · have ha : a ∈ cone x l := by
      constructor
      · by_contra! bad
        obtain ⟨j,hj,hk⟩ := h.lim.border.2 _ bad
        exact hj.not_ge (e _ hk).1
      · intro i hi
        obtain ⟨j,hj,hk⟩ := h.lim.border.2 _ hi
        exact (e _ hk).2 i hj
    exact Eventually.of_forall fun n eq => h.miss n (eq.symm ▸ ha)
  · push Not at e
    obtain ⟨i,hi,e⟩ := e
    exact (h.starts _ hi).mono fun n hn eq => e (eq ▸ hn)

theorem Shaft.force {s : ℕ → Pt I} (h : Shaft s x l) (g : Good F B) (sb : ∀ n, s n ∈ B)
    (b : Pt I) (uniq : ∀ ⦃q a⦄, Free q → range s ∈ q → Land F q x l a → a = b) :
    b ∈ B := by
  apply take_star (R := Rule F) (fun {_ _} r => free_rule r) g s sb h.thin b
  intro q a r mq
  have f := free_rule r
  have ne : Near q x l := ⟨h.lim.border, fun i hi => along f mq (h.starts i hi),
    along f mq (Eventually.of_forall h.miss)⟩
  exact uniq f mq (ne.land r)

end

/- Thin a countable approach so that all limits of the resulting star agree on its jump. -/
section

variable {I M : Type} [LinearOrder I] [OrderTop I]
variable {i j l k : I} {x y : Set I} {a b : Pt I} {p q : Ultrafilter (Pt I)}
variable {F : Wheel I} {B : Set (Pt I)} {m n : ℕ}

theorem match_seq {A : Type} {q : Ultrafilter A} (P : ℕ → A → Prop)
    (ev : ∀ i, ∀ᶠ a in U q, P i a) (r : A → A → Prop)
    (sep : ∀ b, ∀ᶠ a in U q, r b a) :
    ∃ s : ℕ → A, (∀ n i, i ≤ n → P i (s n)) ∧ ∀ i j, i < j → r (s i) (s j) := by
  let T (a : ℕ × A) := ∀ i ≤ a.1, P i a.2
  let D (a b : ℕ × A) := a.1 < b.1 ∧ r a.2 b.2
  have ex (S : Finset (ℕ × A)) (_ : ∀ x ∈ S, T x) : ∃ y, T y ∧ ∀ x ∈ S, D x y := by
    let n := S.sup Prod.fst + 1
    have d : ∀ᶠ a in U q, ∀ i ∈ Finset.range (n+1), P i a :=
      (eventually_all_finset _).mpr fun i _ => ev i
    have h : ∀ᶠ a in U q, ∀ b ∈ S, r b.2 a :=
      (eventually_all_finset _).mpr fun b _ => sep b.2
    obtain ⟨a, ha, ga⟩ := (d.and h).exists
    exact ⟨(n,a), fun i hi => ha i (Finset.mem_range.mpr (Nat.lt_succ_of_le hi)),
      fun x hx => ⟨Nat.lt_succ_of_le (Finset.le_sup (f := Prod.fst) hx), ga x hx⟩⟩
  obtain ⟨f, hf, g⟩ := exists_seq_of_forall_finset_exists T D ex
  have st : StrictMono (fun i => (f i).1) := fun i j h => (g i j h).1
  exact ⟨fun i => (f i).2, fun n i hi => hf n i (hi.trans (st.id_le n)),
    fun i j h => (g i j h).2⟩

theorem Near.extract (h : Near p x l) (s : Short l) (hB : B ∈ p) (P : ℕ → Pt I → Prop)
    (ev : ∀ i, ∀ᶠ a in U p, P i a) (r : Pt I → Pt I → Prop)
    (sep : ∀ b, ∀ᶠ a in U p, r b a) :
    ∃ t : ℕ → Pt I, Shaft t x l ∧ (∀ n, t n ∈ B) ∧
      (∀ i, ∀ᶠ n in atTop, P i (t n)) ∧ ∀ i j, i < j → r (t i) (t j) := by
  obtain ⟨g, lt, hi⟩ := s.ramp
  have hb : ∀ᶠ a in U p, a ∈ B := hB
  obtain ⟨t, ht, et⟩ := match_seq (fun i a => a ∈ B ∧ a ∉ cone x l ∧
      a ∈ cone x (g i) ∧ P i a) (q := p)
    (fun i => hb.and (h.miss.and ((h.starts _ (lt i)).and (ev i)))) r sep
  refine ⟨t, ⟨s, ?_, fun n => (ht n n le_rfl).2.1⟩,
    fun n => (ht n n le_rfl).1, ?_, et⟩
  · intro j hj
    exact (hi j hj).mono fun n hn => cone_mono hn.le (ht n n le_rfl).2.2.1
  · intro i
    exact (eventually_ge_atTop i).mono fun n hn => (ht n i hn).2.2.2

theorem Near.data_force (h : Near p x l) (s : Short l) (hB : B ∈ p) (g : Good F B)
    (d : Data p) (a : Pt I)
    (choose : ∀ q : Ultrafilter (Pt I), (∀ j, Jumps F p x l j ↔ Jumps F q x l j) →
      Data q → ∀ b, Land F q x l b → b = a) : a ∈ B := by
  classical
  by_cases sel : ∀ n : ℕ, ∃ t, ∀ᶠ b in U p, F.tag b.d n = t
  · choose z ez using sel
    have c : ∀ᶠ b in U p, (chain x b ↔ Line p x) := by
      by_cases ep : Line p x
      · simpa [ep] using (show ∀ᶠ b in U p, chain x b from ep)
      · simpa [ep] using avoid ep
    obtain ⟨t, st, bt, et, _⟩ := h.extract s hB
      (fun i b => b.level = none ∧ (chain x b ↔ Line p x) ∧ F.tag b.d i = z i)
      (fun i => d.and (c.and (ez i))) (fun _ _ => True) (fun _ => Eventually.of_forall fun _ => trivial)
    apply st.force g bt a
    intro q b f mq w
    have e (i : ℕ) : ∀ᶠ b in U q, b.level = none ∧ (chain x b ↔ Line p x) ∧
        F.tag b.d i = z i := along f mq (et i)
    apply choose q _ ((e 0).mono fun _ hb => hb.1) _ w
    have cl : Line p x ↔ Line q x := by
      constructor
      · exact fun hp => (e 0).mono fun _ ha => ha.2.1.mpr hp
      · intro hq
        obtain ⟨y, hy, cy⟩ := ((e 0).and hq).exists
        exact hy.2.1.mp cy
    intro j
    have eq (i : ℕ) :
        (∀ᶠ b in U p, F.tag b.d i = F.code j i) ↔ (∀ᶠ b in U q, F.tag b.d i = F.code j i) := by
      constructor
      · intro hp
        obtain ⟨y, hy, cy⟩ := ((ez i).and hp).exists
        exact (e i).mono fun _ h' => h'.2.2.trans (hy.symm.trans cy)
      · intro hq
        obtain ⟨y, hy, cy⟩ := ((e i).and hq).exists
        exact (ez i).mono fun _ h' => h'.trans (hy.2.2.symm.trans cy)
    simp only [Jumps, cl, eq]
  · obtain ⟨n, mn⟩ := not_forall.mp sel
    have miss := not_exists.mp mn
    obtain ⟨t, st, bt, et, neq⟩ := h.extract s hB (fun _ b => b.level = none)
      (fun _ => d) (fun a b => F.tag b.d n ≠ F.tag a.d n)
      (fun a => avoid (miss _))
    apply st.force g bt a
    intro q b f mq w
    apply choose q _ (along f mq (et 0)) _ w
    intro j
    have hp : ¬Jumps F p x l j := fun e => miss _ (e.2.2.2.2 n)
    have hq : ¬Jumps F q x l j := by
      intro c
      have mt : ∀ᶠ y in U q, y ∈ range t := mq
      have eq := c.2.2.2.2 n
      obtain ⟨_,⟨i,rfl⟩,hi⟩ := (mt.and eq).exists
      obtain ⟨_,⟨k,rfl⟩,hk,hne⟩ := (mt.and (eq.and (f (t i)))).exists
      obtain hlt | rfl | hgt := lt_trichotomy i k
      · exact neq i k hlt (hk.trans hi.symm)
      · exact hne rfl
      · exact neq k i hgt (hi.trans hk.symm)
    exact iff_of_false hp hq

end

/- Limits of rows and capture by closed cones and tracks. -/
section

variable {I M : Type} [LinearOrder I] [OrderTop I]
variable {i j l k : I} {x y : Set I} {a b : Pt I} {p q : Ultrafilter (Pt I)}
variable {F : Wheel I} {B : Set (Pt I)} {m n : ℕ}

theorem Near.up_force (h : Near p x l) (s : Short l) (hB : B ∈ p) (g : Good F B)
    (r : Rising p) (u : l < ⊤) : datum x u ∈ B := by
  obtain ⟨t, st, bt, et, _⟩ := h.extract s hB
    (fun n b => ∃ m > n, b.level = some m) r (fun _ _ => True) (fun _ => Eventually.of_forall fun _ => trivial)
  apply st.force g bt _
  exact fun q _ f mq e => e.rises (fun n => along f mq (et n)) s u

theorem Near.off_force (h : Near p x l) (s : Short l) (hB : B ∈ p) (g : Good F B)
    (r : Fixed p m) (c : ¬ Line p x) : row x l (max m (F.shade l)) ∈ B := by
  obtain ⟨t, st, bt, et, _⟩ := h.extract s hB (fun _ b => b.level = some m ∧ ¬chain x b)
    (fun _ => r.and (avoid c)) (fun _ _ => True) (fun _ => Eventually.of_forall fun _ => trivial)
  apply st.force g bt _
  intro q a f mq e
  have E : ∀ᶠ b in U q, b.level = some m ∧ ¬chain x b := along f mq (et 0)
  apply e.sharp (E.mono fun _ he => he.1) _ s
  intro lq
  obtain ⟨b, hb, cb⟩ := (E.and lq).exists
  exact hb.2 cb

theorem cone_all (h : Border l) (e : ∀ i < l, a ∈ cone x i) : a ∈ cone x l := by
  constructor
  · by_contra! bad
    obtain ⟨j,hj,hk⟩ := h.2 _ bad
    exact hj.not_ge (e _ hk).1
  · intro i hi
    obtain ⟨j,hj,hk⟩ := h.2 _ hi
    exact (e _ hk).2 i hj

theorem meet_tip (g : Good F B) (h : Border l) {S : Set (Pt I)} (hs : Stable (Rule F) S)
    (f : ∀ i < l, ∃ a ∈ B, a ∈ S ∧ a ∈ cone x i) :
    ∃ a ∈ B, a ∈ S ∧ a ∈ cone x l := by
  let _ : Nonempty (Iio l) := by
    obtain ⟨i,hi⟩ := h.1
    exact ⟨⟨i,hi⟩⟩
  choose v bv sv cv using fun i : Iio l => f i.1 i.2
  let p := (Ultrafilter.of (atTop : Filter (Iio l))).map v
  have ev : ∀ T : Set (Pt I), (∀ᶠ i in atTop, v i ∈ T) → T ∈ p :=
    fun _ e => Ultrafilter.mem_map.mpr (Ultrafilter.of_le _ e)
  obtain ⟨a, ha, e⟩ := capture g p (ev B (Eventually.of_forall bv))
  refine ⟨a,ha,e S (ev S (Eventually.of_forall sv)) hs, cone_all h ?_⟩
  intro i hi
  apply e _ _ (cone_stable _ _ _)
  apply ev
  filter_upwards [eventually_ge_atTop (⟨i,hi⟩ : Iio l)] with j hj
  exact cone_mono (show i ≤ j.1 from hj) (cv j)

theorem span (g : Good F B) (h : Border l)
    (f : ∀ i < l, ∃ a ∈ B, a ∈ cone x i) : ∃ a ∈ B, a ∈ cone x l := by
  obtain ⟨a, ha, _, c⟩ := meet_tip (x := x) g h (S := univ) (fun {_ _} _ _ => trivial)
    (fun i hi => let ⟨a, ha, c⟩ := f i hi; ⟨a,ha,trivial,c⟩)
  exact ⟨a,ha,c⟩

theorem Near.of_chain (e : Near p y k) (c : Line p x) : EqOn y x k := by
  intro i hi
  obtain ⟨a, ⟨d,w⟩, h⟩ := ((e.past hi).and c).exists
  exact w.symm.trans (h i d)

theorem Near.change (h : Near p x l) (e : EqOn x y l) : Near p y l := by
  refine ⟨h.lim, fun i hi => ?_, ?_⟩
  · exact (h.starts _ hi).mono fun _ ha => ⟨ha.1,ha.2.trans (e.mono hi.le)⟩
  · exact h.miss.mono fun _ ha hy => ha ⟨hy.1,hy.2.trans e.symm⟩

theorem Land.fixed_line (e : Land F p x k a) (f : Fixed p m) (c : Line p x) :
    a = row x k m := by
  cases e with
  | plain d | leap d | summit d => exact (d.not_fixed f).elim
  | line g => rw [f.unique g]
  | low _ h | high _ h => exact (h c).elim
  | up r | free r => exact (r.not_fixed f).elim

theorem track (F : Wheel I) (x : Set I) (l : I) (m : ℕ) :
    Stable (Rule F) {a | a.d ≤ l ∧ chain x a ∧ a.level = some m} := by
  intro p a r (e : ∀ᶠ a in U p, a.d ≤ l ∧ chain x a ∧ a.level = some m)
  have f : Fixed p m := e.mono fun _ h => h.2.2
  have c : Line p x := e.mono fun _ h => h.2.1
  rcases r with ⟨fr,y,k,_,u,_⟩ | ⟨y,k,h,t⟩
  · obtain ⟨a, ⟨d,w⟩, l', ne⟩ := (u.and (f.and (fr (row y k m)))).exists
    exact (ne (Pt.uniq d w l')).elim
  · have kl : k ≤ l := by
      by_contra! b
      obtain ⟨v,hv,gv⟩ := ((h.past b).and e).exists
      exact hv.1.not_ge gv.1
    have H := h.change (h.of_chain c)
    rw [((H.land (.inr ⟨_,_,h,t⟩ : Rule F p a)).fixed_line f c)]
    exact ⟨kl,row_chain _ _ _,rfl⟩

theorem track_limit (g : Good F B) (h : Border l)
    (c : Cof {i | row x i m ∈ B} l) : row x l m ∈ B := by
  obtain ⟨a, ha, ⟨d,s,t⟩, da, w⟩ := meet_tip (x := x) g h (track F x l m) (by
    intro i hi
    obtain ⟨j,hj,e,v⟩ := c i hi
    exact ⟨_,hj,⟨v.le,row_chain _ _ _,rfl⟩,e.le,(trim_on x j).mono e.le⟩)
  have e := le_antisymm d da
  have aeq : a = row x l m := Pt.uniq e (by rw [bits_eq s,e];rfl) t
  exact aeq ▸ ha

theorem Near.track_force (h : Near p x l) (hB : B ∈ p) (g : Good F B)
    (r : Fixed p m) (c : Line p x) : row x l m ∈ B := by
  apply track_limit g h.lim
  intro i hi
  have b : ∀ᶠ a in U p, a ∈ B := hB
  obtain ⟨a,ha,⟨d,_⟩,ca,dl,la⟩ :=
    (b.and ((h.past hi).and (c.and ((h.on_chain c).and r)))).exists
  have e : a = row x a.d m := Pt.uniq rfl (bits_eq ca) la
  exact ⟨a.d, (show row x a.d m ∈ B by rw [← e];exact ha), d, dl⟩

end

/- Off-branch inputs give cofinal on-branch data or rows via reflected shades. -/
section

variable {I M : Type} [LinearOrder I] [OrderTop I]
variable {i j l k : I} {x y : Set I} {a b : Pt I} {p q : Ultrafilter (Pt I)}
variable {F : Wheel I} {B : Set (Pt I)} {m n : ℕ}

theorem Short.below (r : Ready F) (s : Short l) : l < ⊤ :=
  lt_of_le_of_ne le_top fun e => r.long.2 (e ▸ s)

theorem arm.exists_of [WellFoundedLT I] (e : ¬ chain x a) :
    ∃ i, arm x i a := by
  let s := {i | i < a.d ∧ ¬(i ∈ a.bits ↔ i ∈ x)}
  have ne : s.Nonempty := by
    by_contra h
    exact e fun i hi => by_contra fun g => h ⟨i,hi,g⟩
  let i := wellFounded_lt.min s ne
  have hi : i ∈ s := wellFounded_lt.min_mem s ne
  refine ⟨i,hi.1,fun j hj => ?_,hi.2⟩
  exact by_contra fun g => wellFounded_lt.not_lt_min s
    (show j ∈ s from ⟨hj.trans hi.1,g⟩) hj

theorem arm.before (h : arm x i a) (e : j ≤ i) : a ∈ cone x j :=
  ⟨e.trans h.1.le, h.2.1.mono e⟩

theorem arm.after (h : arm x i a) (e : i < j) : a ∉ cone x j :=
  fun hc => h.2.2 (hc.2 _ e)

def wings (x : Set I) (r : Option ℕ) (B : Set (Pt I)) : Set I :=
  {i | ∃ a ∈ B, a.level = r ∧ arm x i a}

theorem Near.wings [WellFoundedLT I] (h : Near p x l)
    (hB : B ∈ p) {r : Option ℕ} (f : ∀ᶠ a in U p, a.level = r) (c : ¬ Line p x) :
    Cof (TallFans.wings x r B) l := by
  intro i hi
  obtain ⟨j,ij,jl⟩ := h.lim.2 i hi
  have b : ∀ᶠ a in U p, a ∈ B := hB
  obtain ⟨a,ha,la,ca,na,ma⟩ := (b.and (f.and ((h.starts _ jl).and
    ((avoid c).and h.miss)))).exists
  obtain ⟨k,ak⟩ := arm.exists_of na
  exact ⟨k,⟨a,ha,la,ak⟩,ij.trans_le (le_of_not_gt fun e => ak.after e ca),
    lt_of_not_ge fun e => ma (ak.before e)⟩

theorem wing_shaft {d : Option ℕ} (s : Short l) (e : Cof (wings x d B) l) :
    ∃ t : ℕ → Pt I, Shaft t x l ∧ (∀ n, t n ∈ B) ∧
      ∀ n, (t n).level = d ∧ ¬ chain x (t n) := by
  obtain ⟨g,lt,hi⟩ := s.ramp
  have data (n : ℕ) : ∃ a ∈ B, a.level = d ∧ ∃ i, g n < i ∧ i < l ∧ arm x i a := by
    obtain ⟨i,⟨a,ha,da,ia⟩,gi,il⟩ := e _ (lt n)
    exact ⟨a,ha,da,i,gi,il,ia⟩
  choose t bt dt i gi il ia using data
  refine ⟨t, ⟨s,fun j hj => ?_, fun n => (ia n).after (il n)⟩,
    bt,fun n => ⟨dt n,(ia n).not_chain⟩⟩
  exact (hi _ hj).mono fun n hn => (ia n).before (hn.trans (gi n)).le

theorem wing_row (g : Good F B) (s : Short l) (e : Cof (wings x (some m) B) l) :
    row x l (max m (F.shade l)) ∈ B := by
  obtain ⟨t,st,bt,et⟩ := wing_shaft s e
  apply st.force g bt _
  intro q a f mq r
  have h : ∀ᶠ b in U q, b.level = some m ∧ ¬chain x b :=
    along f mq (Eventually.of_forall et)
  apply r.sharp (h.mono fun _ he => he.1) _ s
  intro lq
  obtain ⟨b,hb,cb⟩ := (h.and lq).exists
  exact hb.2 cb

theorem wing_data (g : Good F B) (s : Short l) (e : Cof (wings x none B) l)
    (u : l < ⊤) : datum x u ∈ B := by
  obtain ⟨t,st,bt,et⟩ := wing_shaft s e
  apply st.force g bt _
  intro q a f mq r
  have h : ∀ᶠ b in U q, b.level = none ∧ ¬chain x b :=
    along f mq (Eventually.of_forall et)
  apply r.normal (h.mono fun _ he => he.1) u
  rintro ⟨_,j⟩
  obtain ⟨b,hb,cb⟩ := (h.and j.2.2.2.1).exists
  exact hb.2 cb

theorem fan_row (g : Good F B) (s : Long l) (e : Cof (wings x (some m) B) l)
    (v : Shows F l n) : row x l (max m n) ∈ B := by
  apply track_limit g s.1
  intro i hi
  obtain ⟨j,⟨sj,e',cj⟩,ij,jl⟩ := v _ e _ hi
  exact ⟨j, (show row x j (max m n) ∈ B by rw [← e'];exact wing_row g sj cj),ij,jl⟩

def trunk (x : Set I) (B : Set (Pt I)) := {i : I | ∃ h : i < ⊤, datum x h ∈ B}

theorem fan_data (r : Ready F) (g : Good F B) (s : Long l)
    (e : Cof (wings x none B) l) : Cof (trunk x B) l := by
  obtain ⟨_,v⟩ := r.reflect l s
  intro i hi
  obtain ⟨j,⟨sj,_,cj⟩,ij,jl⟩ := v _ e _ hi
  exact ⟨j,⟨sj.below r,wing_data g sj cj _⟩,ij,jl⟩

theorem Near.trunk [WellFoundedLT I] (h : Near p x l)
    (r : Ready F) (g : Good F B) (s : Long l) (hB : B ∈ p)
    (d : Data p) : Cof (TallFans.trunk x B) l := by
  by_cases c : Line p x
  · intro i hi
    have b : ∀ᶠ a in U p, a ∈ B := hB
    obtain ⟨a,ha,⟨ia,_⟩,ca,al,da⟩ :=
      (b.and ((h.past hi).and (c.and ((h.on_chain c).and d)))).exists
    have e : a = datum x (a.live da) := Pt.uniq rfl (bits_eq ca) da
    exact ⟨a.d,⟨a.live da,(show datum x (a.live da) ∈ B by rw [←e];exact ha)⟩,ia,al⟩
  · exact fan_data r g s (h.wings hB d c)

end

/- Unbounded row indices, unmarked depths and coded jumps. -/
section

variable {I M : Type} [LinearOrder I] [OrderTop I]
variable {i j l k : I} {x y : Set I} {a b : Pt I} {p q : Ultrafilter (Pt I)}
variable {F : Wheel I} {B : Set (Pt I)} {m n : ℕ}

theorem Near.sparse [WellFoundedLT I] (h : Near p x l)
    (r : Ready F) (s : Long l) (hB : B ∈ p) (e : Rising p) :
    ∃ m, ∀ ⦃A⦄, Good F A → B ⊆ A → row x l m ∈ A := by
  have ex : ∃ m, ∀ i < l, ∃ a ∈ B, a ∈ cone x i ∧ a ∉ cone x l ∧ a.level = some m := by
    by_contra! h'
    choose u hu eu using h'
    have b : ∃ k < l, ∀ m, u m ≤ k := by
      by_contra! c
      exact s.2 ⟨u,hu,c⟩
    obtain ⟨k,kl,gk⟩ := b
    have H : ∀ᶠ a in U p, a ∈ B := hB
    obtain ⟨a,ha,ca,na,m,_,ma⟩ :=
      (H.and ((h.starts _ kl).and (h.miss.and (e 0)))).exists
    exact eu m _ ha (cone_mono (gk m) ca) na ma
  obtain ⟨m,em⟩ := ex
  let _ : Nonempty (Iio l) := by
    obtain ⟨i,hi⟩ := s.1.1
    exact ⟨⟨i,hi⟩⟩
  choose v bv cv nv mv using fun i : Iio l => em i.1 i.2
  let q := (Ultrafilter.of (atTop : Filter (Iio l))).map v
  have ev : ∀ P : Pt I → Prop, (∀ᶠ i in atTop, P (v i)) → ∀ᶠ b in U q, P b :=
    fun _ e => Ultrafilter.mem_map.mpr (Ultrafilter.of_le _ e)
  have f : Fixed q m := ev _ (Eventually.of_forall mv)
  have hb : B ∈ q := ev (· ∈ B) (Eventually.of_forall bv)
  have n : Near q x l := by
    refine ⟨s.1,fun i hi => ev _ ?_,ev _ (Eventually.of_forall nv)⟩
    filter_upwards [eventually_ge_atTop (⟨i,hi⟩ : Iio l)] with j hj
    exact cone_mono (show i ≤ j.1 from hj) (cv j)
  by_cases c : Line q x
  · exact ⟨m,fun {_} g sub => n.track_force (mem_of_superset hb sub) g f c⟩
  obtain ⟨_,v⟩ := r.reflect l s
  exact ⟨_,fun {_} g sub => fan_row g s (n.wings (mem_of_superset hb sub) f c) v⟩

theorem data_unlit (g : Good F B) (s : Short l) (e : Cof (trunk x B) l)
    (nl : l ∉ F.fire) (u : l < ⊤) : datum x u ∈ B := by
  obtain ⟨v,hv,gv⟩ := s.ramp
  have ex (n : ℕ) : ∃ i, ∃ h : i < ⊤, datum x h ∈ B ∧ v n < i ∧ i < l := by
    obtain ⟨i,⟨h,f⟩,ij,jl⟩ := e _ (hv n)
    exact ⟨i,h,f,ij,jl⟩
  choose i ih ib vi il using ex
  let t (n : ℕ) := datum x (ih n)
  have sh : Shaft t x l := by
    refine ⟨s,fun j hj => ?_,fun n h => (il n).not_ge h.1⟩
    exact (gv _ hj).mono fun n hn =>
      cone_mono (hn.trans (vi n)).le ((chain_iff rfl).mp (datum_chain _ _))
  apply sh.force g ib _
  intro q a f mq d
  exact d.normal (along f mq (Eventually.of_forall fun _ => rfl)) u
    fun ⟨_,j⟩ => nl j.1

theorem data_coded (r : Ready F) (g : Good F B) (w : l ∈ F.fire)
    (ij : l < j) (u : j < ⊤)
    (e : ∀ n : ℕ, Cof {t | t ∈ trunk x B ∧ ∀ k ≤ n, F.tag t k = F.code j k} l) :
    datum (signal x l) u ∈ B := by
  have s := r.spark _ w
  obtain ⟨v,hv,gv⟩ := s.ramp
  have ex (n : ℕ) : ∃ i, ∃ h : i < ⊤, datum x h ∈ B ∧ v n < i ∧ i < l ∧
      ∀ k ≤ n, F.tag i k = F.code j k := by
    obtain ⟨i,⟨⟨h,f⟩,tags⟩,ij,jl⟩ := e n _ (hv n)
    exact ⟨i,h,f,ij,jl,tags⟩
  choose i ih ib vi il tags using ex
  let t (n : ℕ) := datum x (ih n)
  have sh : Shaft t x l := by
    refine ⟨s,fun j hj => ?_,fun n h => (il n).not_ge h.1⟩
    exact (gv _ hj).mono fun n hn =>
      cone_mono (hn.trans (vi n)).le ((chain_iff rfl).mp (datum_chain _ _))
  apply sh.force g ib _
  intro q a f mq d
  have jump : Jumps F q x l j := by
    refine ⟨w,ij,u,along f mq (Eventually.of_forall fun _ => datum_chain _ _),fun k => ?_⟩
    exact along f mq ((eventually_ge_atTop k).mono fun n hn => tags n k hn)
  exact d.coded r (along f mq (Eventually.of_forall fun _ => rfl)) jump

end

/- At the top, jumps to cofinal lengths on distinct marked branches force a full row tail. -/
section

variable {I M : Type} [LinearOrder I] [OrderTop I]
variable {i j l k : I} {x y : Set I} {a b : Pt I} {p q : Ultrafilter (Pt I)}
variable {F : Wheel I} {B : Set (Pt I)} {m n : ℕ}

theorem terminal (r : Ready F) (g : Good F B) (e : Cof (trunk x B) ⊤) :
    ∃ n, row x ⊤ n ∈ B := by
  obtain ⟨a,ha,da,wa⟩ := span (x := x) g r.long.1 (by
    intro i hi
    obtain ⟨j,⟨u,h⟩,ij,_⟩ := e i hi
    exact ⟨_,h,ij.le,(trim_on x j).mono ij.le⟩)
  have d := top_unique da
  have n : a.level ≠ none := fun h => (a.live h).ne d
  obtain ⟨m,hm⟩ := Option.ne_none_iff_exists'.mp n
  have h : a = row x ⊤ m := Pt.uniq d ((inter_eq_self_of_subset_left
    (show a.bits ⊆ Iio ⊤ from a.sub.trans (Iio_subset_Iio le_top))).symm.trans wa.trim_eq) hm
  exact ⟨m,h ▸ ha⟩

omit [OrderTop I] in
theorem signal_inj (x : Set I) (il : i < j) : signal x i ≠ signal x j := by
  intro h
  have e : j ∈ signal x i := h.symm ▸ (mem_insert j (trim x j))
  exact il.not_ge ((show j < i from (e.resolve_left il.ne.symm).2).le)

theorem signal_arm [WellFoundedLT I] (ij : i < j) (u : j < ⊤)
    (diff : signal x j ≠ x) (t : ⊤ ∉ x) (m : ℕ) :
    ∃ a : I, i < a ∧ a < ⊤ ∧ arm x a (row (signal x j) ⊤ m) := by
  have e : ¬ chain x (row (signal x j) ⊤ m) := by
    intro c
    apply diff
    ext k
    rcases lt_or_eq_of_le (le_top : k ≤ ⊤) with h | rfl
    · exact (trim_on (signal x j) ⊤ _ h).symm.trans (c k h)
    · exact iff_of_false (fun h => u.ne.symm (h.resolve_right (fun g => not_lt_of_ge le_top g.2))) t
  obtain ⟨a,ha⟩ := arm.exists_of e
  have ja : j ≤ a := by
    by_contra! h
    exact ha.2.2 (((trim_on _ _).mono u.le).trans (signal_on x j) _ h)
  exact ⟨a,ij.trans_le ja,ha.1,ha⟩

theorem tops [WellFoundedLT I] (r : Ready F) (g : Good F B) (e : Cof (trunk x B) ⊤)
    (t : ⊤ ∉ x) : ∃ m, ∀ n ≥ m, row x ⊤ n ∈ B := by
  have z := r.calibrate _ e fun i s c nl => ⟨s.below r,data_unlit g s c nl _⟩
  have wide (i : I) (hi : i < ⊤) : ∃ m j, j ∈ wings x (some m) B ∧ i < j ∧ j < ⊤ := by
    obtain ⟨k, hk, ik, kt⟩ := z i hi
    obtain ⟨a,ha,ka,at'⟩ := z k kt
    have d : ∃ l > i, l < ⊤ ∧ signal x l ≠ x ∧ l ∈ F.fire ∧
        ∀ j < ⊤, ∀ n : ℕ, Cof {b | b ∈ trunk x B ∧ ∀ u ≤ n, F.tag b u = F.code j u} l := by
      by_cases h : signal x k = x
      · exact ⟨a,ik.trans ka,at',fun e => signal_inj x ka (h.trans e.symm),ha⟩
      · exact ⟨k,ik,kt,h,hk⟩
    obtain ⟨l,il,u,d,f,cf⟩ := d
    have b : Cof (trunk (signal x l) B) ⊤ := by
      intro q hq
      obtain ⟨j,hj,jt⟩ := r.long.1.2 _ (max_lt hq u)
      exact ⟨j,⟨jt,data_coded r g f ((le_max_right _ _).trans_lt hj) jt (cf _ jt)⟩,
        (le_max_left _ _).trans_lt hj,jt⟩
    obtain ⟨m,hm⟩ := terminal r g b
    obtain ⟨j,ij,jt,w⟩ := signal_arm il u d t m
    exact ⟨m,j,⟨_,hm,rfl,w⟩,ij,jt⟩
  have ex : ∃ m, Cof (wings x (some m) B) ⊤ := by
    by_contra! no
    unfold Cof at no
    push Not at no
    choose b hb eb using no
    apply r.long.2
    refine ⟨b,hb,fun i hi => ?_⟩
    obtain ⟨j,ij,jt⟩ := r.long.1.2 _ hi
    obtain ⟨m,k,hk,jk,kt⟩ := wide j jt
    exact ⟨m,ij.trans_le (jk.le.trans (le_of_not_gt fun h => kt.not_ge (eb m k hk h)))⟩
  obtain ⟨m,hm⟩ := ex
  exact ⟨m,fun n h => (max_eq_right h) ▸ fan_row g r.long hm (r.many n)⟩

theorem Near.top_capture [WellFoundedLT I] (h : Near p x ⊤) (r : Ready F) (g : Good F B)
    (hB : B ∈ p) (d : Data p) : ∃ m, ∀ n ≥ m, row x ⊤ n ∈ B := by
  let y := trim x ⊤
  have e : EqOn y x ⊤ := trim_on x _
  obtain ⟨m,hm⟩ := tops r g ((h.change e.symm).trunk r g r.long hB d)
    (fun t => lt_irrefl _ t.2)
  exact ⟨m,fun n hn => (e.row_eq n) ▸ hm n hn⟩

end

/- Below the top, control a closed chart by restricting variation to a small set of depths. -/
section

variable {I M : Type} [LinearOrder I] [OrderTop I]
variable {i j l k : I} {x y : Set I} {a b : Pt I} {p q : Ultrafilter (Pt I)}
variable {F : Wheel I} {B : Set (Pt I)} {m n : ℕ}

variable {W : Set I} {d : I}

/- A small chart follows x up to a bounded cut l. Away from the allowed
coordinates W the next bit is a deterministic function of the earlier
bits. Consequently every branching coordinate belongs to W. -/
def Managed (W x y : Set I) (l : I) :=
  ∀ i < l, i ∉ W → (i ∈ y ↔ i ∈ x ∧ EqOn y x i)

def LastFree (x : Set I) (d l : I) :=
  ∀ i ∈ x, d ≤ i → i < l → ∃ j ∈ x, i < j ∧ j < l

omit [OrderTop I] in
theorem get_cut (x : Set I) (s : Border l) : ∃ d < l, LastFree x d l := by
  by_cases e : ∃ j < l, j ∈ x ∧ ¬∃ k ∈ x, j < k ∧ k < l
  · obtain ⟨j,hj,hx,h⟩ := e
    obtain ⟨d,jd,dl⟩ := s.2 _ hj
    exact ⟨d,dl,fun i hi di il => (h ⟨i,hi,jd.trans_le di,il⟩).elim⟩
  obtain ⟨d,dl⟩ := s.1
  exact ⟨d,dl,fun i hi _ il => by_contra fun h => e ⟨i,il,hi,h⟩⟩

omit [OrderTop I] in
theorem managed_base (W x : Set I) (l : I) : Managed W x x l :=
  fun _ _ _ => ⟨fun h => ⟨h,fun _ _ => Iff.rfl⟩,fun h => h.1⟩

omit [OrderTop I] in
theorem Managed.trans {z : Set I} (e : Managed W x y l) (c : EqOn z y l) :
    Managed W x z l := by
  intro i hi iw
  have r := c.mono hi.le
  exact (c _ hi).trans ((e _ hi iw).trans (and_congr_right fun _ =>
    ⟨fun cy => r.trans cy,fun cz => r.symm.trans cz⟩))

omit [OrderTop I] in
theorem Managed.mono (e : Managed W x y l) (c : i ≤ l) : Managed W x y i :=
  fun _ hj => e _ (hj.trans_le c)

theorem Managed.signal (e : Managed W x y k) (w : Hull F x W) (kw : k ∈ W)
    (sk : Short k) : Managed W x (TallFans.signal y k) j := by
  intro i ij iw
  rcases lt_trichotomy i k with ik | rfl | ki
  · exact (e.trans (signal_on y k)) _ ik iw
  · exact (iw kw).elim
  · have g : i ∉ TallFans.signal y k := fun h =>
      ki.not_ge (show i < k from (h.resolve_left ki.ne.symm).2).le
    refine iff_of_false g ?_
    rintro ⟨ix,eq⟩
    exact iw (w.mark _ kw sk _ ix (ij.trans_le le_top) ki (by
      intro t kt ti tx
      have st := (eq _ ti).mpr tx
      exact kt.not_ge (show t < k from (st.resolve_left kt.ne.symm).2).le))

def Field (W x : Set I) (d l : I) : Set (Pt I) :=
  {a | a.level = none ∧ a.d ∈ W ∧ a ∈ cone x d ∧
    Managed W x a.bits a.d ∧ (l < a.d → ¬ EqOn a.bits x l)}

theorem Near.managed (h : Near p y k) (e : ∀ᶠ a in U p, a ∈ Field W x d l) :
    Managed W x y k := by
  intro i hi iw
  obtain ⟨j,ij,jk⟩ := h.lim.2 _ hi
  obtain ⟨a,ha,ca⟩ := (e.and (h.starts _ jk)).exists
  exact (((ha.2.2.2.1).mono ca.1).trans ca.2.symm) _ ij iw

theorem Near.depth_in [WellFoundedLT I] (h : Near p y k) (w : Hull F x W)
    (e : ∀ᶠ a in U p, a ∈ Field W x d l) : k ∈ W := by
  apply w.closed _ h.lim
  intro i hi
  obtain ⟨j,ij,jk⟩ := h.lim.2 _ hi
  obtain ⟨a,ha,ca,na⟩ := (e.and ((h.starts _ jk).and h.miss)).exists
  by_cases c : chain y a
  · exact ⟨a.d,ha.2.1,ij.trans_le ca.1,lt_of_not_ge
      (fun b => na (cone_mono b ((TallFans.chain_iff rfl).mp c)))⟩
  obtain ⟨t,ta⟩ := arm.exists_of c
  have jt : j ≤ t := le_of_not_gt fun h => ta.after h ca
  have tk : t < k := lt_of_not_ge fun h => na (ta.before h)
  refine ⟨t,?_,ij.trans_le jt,tk⟩
  by_contra tw
  apply ta.2.2
  have z := ta.2.1
  exact (ha.2.2.2.1 _ ta.1 tw).trans
    ((and_congr_right (a := t ∈ x) fun _ =>
      ⟨fun az => z.symm.trans az,fun yz => z.trans yz⟩).trans
    ((h.managed e) _ tk tw).symm)

end

/- Compactness inside the chart forces the unique tip. -/
section

variable {I M : Type} [LinearOrder I] [OrderTop I]
variable {i j l k : I} {x y : Set I} {a b : Pt I} {p q : Ultrafilter (Pt I)}
variable {F : Wheel I} {B : Set (Pt I)} {m n : ℕ}

variable {W : Set I} {d : I}

theorem field_stable [WellFoundedLT I] (r : Ready F) (w : Hull F x W)
    (s : Long l) (cut : LastFree x d l) : Stable (Rule F) (Field W x d l) := by
  intro p a rule (e : ∀ᶠ a in U p, a ∈ Field W x d l)
  have f : Data p := e.mono fun _ ha => ha.1
  have g : a ∈ cone x d := cone_stable F _ _ rule (e.mono fun _ ha => ha.2.2.1)
  rcases rule with ⟨fr,y,k,_,u,_⟩ | ⟨y,k,h,t⟩
  · have eq : ∀ᶠ b in U p, b.d = k ∧ b.bits = trim y k ∧ b.level = none :=
      (u.and f).mono fun _ hb => ⟨hb.1.1,hb.1.2,hb.2⟩
    obtain ⟨b, hb, wb, db⟩ := eq.exists
    obtain ⟨a, ⟨ha,wa,da⟩, ab⟩ := (eq.and (fr b)).exists
    exact (ab (Pt.uniq (ha.trans hb.symm) (wa.trans wb.symm) (da.trans db.symm))).elim
  have kw := h.depth_in w e
  have km := h.managed e
  have kt : k < ⊤ := lt_of_le_of_ne le_top fun v => w.stop (v ▸ kw)
  have stop (kl : l < k) : ¬ EqOn y x l := by
    intro z
    obtain ⟨b, hb, ⟨lb,_⟩, cb⟩ := (e.and ((h.past kl).and (h.starts _ kl))).exists
    exact hb.2.2.2.2 lb (cb.2.trans z)
  rcases t.data_cases f kt with ⟨_,rfl⟩ | ⟨j,J,rfl⟩
  · refine ⟨rfl,kw,g,km.trans (trim_on _ _),fun lk b => stop lk ?_⟩
    exact ((trim_on y k).symm.mono lk.le).trans b
  · have jw : j ∈ W := by
      apply w.decode _ J.2.2.1
      intro n
      obtain ⟨b,hb,eb⟩ := (e.and (J.2.2.2.2 n)).exists
      exact ⟨_,hb.2.1,eb⟩
    refine ⟨rfl,jw,g,(km.signal w kw (r.spark _ J.1)).trans
      (trim_on _ _),fun lj eq => ?_⟩
    have z : EqOn (signal y k) x l := ((trim_on _ j).symm.mono lj.le).trans eq
    rcases lt_trichotomy k l with kl | rfl | lk
    · have dk := (h.common (show ∀ᶠ a in U p, a ∈ cone x d from
        e.mono fun _ ha => ha.2.2.1)).1
      obtain ⟨i,ix,ki,il⟩ := cut k ((z _ kl).mp (mem_insert _ _)) dk.le kl
      exact ki.not_ge (show i < k from ((z _ il).mpr ix).resolve_left ki.ne.symm |>.2).le
    · exact s.2 (r.spark _ J.1)
    · exact stop lk (((signal_on _ _).symm.mono lk.le).trans z)

theorem close_trunk [WellFoundedLT I] (r : Ready F) (g : Good F B)
    (s : Long l) (u : l < ⊤) (e : Cof (trunk x B) l) : datum x u ∈ B := by
  obtain ⟨d,dl,cut⟩ := get_cut x s.1
  obtain ⟨W,w,co⟩ := r.chart _ u s _ e x
  obtain ⟨a,ha,⟨da,_,_,_,stop⟩,la,ca⟩ := meet_tip (x := x) g s.1 (field_stable r w s cut) (by
    intro i hi
    obtain ⟨k,⟨⟨kt,hk⟩,kw⟩,lt,kl⟩ := co _ (max_lt hi dl)
    have ik := (le_max_left _ _).trans_lt lt
    have dk := (le_max_right _ _).trans_lt lt
    exact ⟨_,hk,⟨rfl,kw,⟨dk.le,(trim_on x k).mono dk.le⟩,
      (managed_base W x k).trans (trim_on _ _),fun h => (kl.not_ge h.le).elim⟩,
      ik.le,(trim_on x k).mono ik.le⟩)
  have d := le_antisymm (le_of_not_gt fun h => stop h ca) la
  have eq : a = datum x u := Pt.uniq d (by
    show a.bits = trim x l
    rw [←d] at ca ⊢
    exact bits_eq ca) da
  exact eq ▸ ha

end

/- Verification of the two compactness assertions given Ready. -/
section

variable {I M : Type} [LinearOrder I] [OrderTop I]
variable {i j l k : I} {x y : Set I} {a b : Pt I} {p q : Ultrafilter (Pt I)}
variable {F : Wheel I} {B : Set (Pt I)} {m n : ℕ}

theorem enough [WellFoundedLT I] (e : ∀ (p : Ultrafilter (Pt I)) x l,
    Near p x l → B ∈ p → ∃ a ∈ B, Land F p x l a) : Good F B := by
  apply compact_of
  intro p fr hb
  obtain ⟨x,l,d|h⟩ := locate p
  · have g : ∀ᶠ a in U p, a ∈ B := hb
    obtain ⟨a,ha,da,wa⟩ := (g.and d).exists
    obtain ⟨b,hb',⟨db,wb⟩,ne⟩ := (g.and (d.and (fr a))).exists
    rcases la : a.level with _|m
    · rcases lb : b.level with _|m
      · exact (ne (Pt.uniq (db.trans da.symm) (wb.trans wa.symm)
          (lb.trans la.symm))).elim
      · exact ⟨b,hb',.inl ⟨fr,x,l,m,d,Pt.uniq db wb lb⟩⟩
    · exact ⟨a,ha,.inl ⟨fr,x,l,m,d,Pt.uniq da wa la⟩⟩
  · obtain ⟨a,ha,t⟩ := e p x l h hb
    exact ⟨a,ha,.inr ⟨_,_,h,t⟩⟩

def tier (I : Type) [LinearOrder I] [OrderTop I] (n : ℕ) :=
  {a : Pt I | ∀ m, a.level = some m → n ≤ m}

theorem tier_row (x : Set I) (l : I) (h : n ≤ m) : row x l m ∈ tier I n :=
  fun _ e => Option.some.inj e ▸ h

theorem tier_data (x : Set I) (u : l < ⊤) : datum x u ∈ tier I n := by
  intro m e
  cases e

theorem tier_compact [WellFoundedLT I] (r : Ready F) (n : ℕ) : Good F (tier I n) := by
  apply enough
  intro p x l h hp
  rcases categorize p with d | ⟨m,f⟩ | rise
  · by_cases eq : l = ⊤
    · exact ⟨_,tier_row _ _ le_rfl,.summit d eq n⟩
    have u := lt_of_le_of_ne le_top eq
    by_cases J : ∃ j, Jumps F p x l j
    · obtain ⟨j,J⟩ := J
      exact ⟨_,tier_data _ _,.leap d J⟩
    · exact ⟨_,tier_data _ u,.plain d u J⟩
  · have hp' : ∀ᶠ a in U p, a ∈ tier I n := hp
    obtain ⟨a,ha,fa⟩ := (hp'.and f).exists
    have nm := ha _ fa
    by_cases c : Line p x
    · exact ⟨_,tier_row _ _ nm,.line f c⟩
    by_cases s : Short l
    · exact ⟨_,tier_row _ _ (nm.trans (le_max_left _ _)),.low f c s⟩
    obtain ⟨k,sk⟩ := r.reflect _ ⟨h.lim,s⟩
    exact ⟨_,tier_row _ _ (nm.trans (le_max_left _ _)),.high f c ⟨h.lim,s⟩ sk⟩
  · by_cases s : Short l
    · exact ⟨_,tier_data _ (s.below r),.up rise s _⟩
    · exact ⟨_,tier_row _ _ le_rfl,.free rise ⟨h.lim,s⟩ n⟩

theorem binary [WellFoundedLT I] (r : Ready F) {A C : Set (Pt I)}
    (g : Good F A) (f : Good F C) : Good F (A ∩ C) := by
  apply enough
  intro p x l h hp
  obtain ⟨ha,hc⟩ := inter_mem_iff.mp (show A ∩ C ∈ U p from hp)
  rcases categorize p with d | ⟨m,u⟩ | rise
  · by_cases eq : l = ⊤
    · subst l
      obtain ⟨m,hm⟩ := h.top_capture r g ha d
      obtain ⟨n,hn⟩ := h.top_capture r f hc d
      exact ⟨_,⟨hm _ (le_max_left m n),hn _ (le_max_right m n)⟩,.summit d rfl _⟩
    have lt := lt_of_le_of_ne le_top eq
    by_cases J : ∃ j, Jumps F p x l j
    · obtain ⟨j,J⟩ := J
      have t := r.spark _ J.1
      have both : ∀ {B}, Good F B → B ∈ p → datum (signal x l) J.2.2.1 ∈ B := by
        intro B b hb
        apply h.data_force t hb b d
        intro q eq dq a w
        exact w.coded r dq ((eq _).mp J)
      exact ⟨_,⟨both g ha,both f hc⟩,.leap d J⟩
    have both : ∀ {B}, Good F B → B ∈ p → datum x lt ∈ B := by
      intro B b hb
      by_cases t : Short l
      · apply h.data_force t hb b d
        intro q eq dq a w
        exact w.normal dq lt fun ⟨j,z⟩ => J ⟨j,(eq j).mpr z⟩
      have s : Long l := ⟨h.lim,t⟩
      exact close_trunk r b s lt (h.trunk r b s hb d)
    exact ⟨_,⟨both g ha,both f hc⟩,.plain d lt J⟩
  · by_cases c : Line p x
    · exact ⟨_,⟨h.track_force ha g u c,h.track_force hc f u c⟩,.line u c⟩
    by_cases t : Short l
    · exact ⟨_,⟨h.off_force t ha g u c,h.off_force t hc f u c⟩,.low u c t⟩
    have s : Long l := ⟨h.lim,t⟩
    obtain ⟨n,v⟩ := r.reflect _ s
    exact ⟨_,⟨fan_row g s (h.wings ha u c) v,fan_row f s (h.wings hc u c) v⟩,
      .high u c s v⟩
  · by_cases t : Short l
    · have lt := t.below r
      exact ⟨_,⟨h.up_force t ha g rise lt,h.up_force t hc f rise lt⟩,.up rise t lt⟩
    have s : Long l := ⟨h.lim,t⟩
    obtain ⟨m,hm⟩ := h.sparse r s hp rise
    exact ⟨_,⟨hm g inter_subset_left,hm f inter_subset_right⟩,.free rise s m⟩

theorem tower [WellFoundedLT I] (r : Ready F) : ¬ Good F (⋂ n, tier I n) := by
  intro g
  obtain ⟨a,ha,da,_⟩ := span (x := (∅ : Set I)) g r.long.1 (by
    intro i hi
    exact ⟨_,mem_iInter.mpr (fun _ => tier_data _ hi),le_rfl,trim_on _ _⟩)
  rcases e : a.level with _|m
  · exact (a.live e).not_ge da
  · exact Nat.not_succ_le_self m (mem_iInter.mp ha (m+1) m e)

end

/- Countable versus uncountable cofinality. -/
section

variable {I : Type} [LinearOrder I] [WellFoundedLT I] {l i : I} {s : Set I}

omit [WellFoundedLT I] in
theorem Border.ne (h : Border l) : Nonempty (Iio l) :=
  let ⟨i,hi⟩ := h.1; ⟨⟨i,hi⟩⟩

omit [WellFoundedLT I] in
theorem Border.up (h : Border l) : NoMaxOrder (Iio l) :=
  ⟨fun i => let ⟨j,ij,jl⟩ := h.2 _ i.2; ⟨⟨j,jl⟩,ij⟩⟩

omit [WellFoundedLT I] in
theorem big_cof (h : Long l) : ℵ₀ < Order.cof (Iio l) := by
  let _ := h.1.ne
  let _ := h.1.up
  by_contra! e
  obtain ⟨s,hs,ns⟩ := Order.exists_cof_eq (Iio l)
  have cs : s.Countable := le_aleph0_iff_set_countable.mp (ns.trans_le e)
  obtain ⟨f,rfl⟩ := cs.exists_eq_range hs.nonempty
  apply h.2
  refine ⟨fun n => (f n).1,fun n => (f n).2,fun i hi => ?_⟩
  obtain ⟨k,ik,kl⟩ := h.1.2 _ hi
  obtain ⟨j,⟨n,rfl⟩,e⟩ := hs (⟨k,kl⟩ : Iio l)
  exact ⟨n,ik.trans_le e⟩

omit [WellFoundedLT I] in
theorem of_big_cof (h : ℵ₀ < Order.cof (Iio l)) : Long l := by
  have b : Border l := by
    constructor
    · by_contra! e
      have u : IsEmpty (Iio l) := ⟨fun i => i.2.not_ge (e _)⟩
      simp at h
    · intro i hi
      by_contra! e
      have u : IsTop (⟨i,hi⟩ : Iio l) :=
        fun j => le_of_not_gt fun g => j.2.not_ge (e _ g)
      exact h.not_ge ((Order.cof_eq_one_iff.mpr ⟨_,u⟩).trans_le one_lt_aleph0.le)
  refine ⟨b,fun ⟨f,e,r⟩ => ?_⟩
  let u (n : ℕ) : Iio l := ⟨f n,e n⟩
  have c : IsCofinal (range u) := fun i =>
    let ⟨n,hn⟩ := r _ i.2; ⟨_,mem_range_self n,hn.le⟩
  exact h.not_ge ((Order.cof_le c).trans (mk_range_le.trans (by simp)))

theorem span_seq (h : Long l) (f : ℕ → I) (sm : StrictMono f)
    (lt : ∀ n, f n < l) : ∃ k < l, Short k ∧ IsLUB (range f) k := by
  have : Nonempty I := ⟨l⟩
  let _ := WellFoundedLT.toOrderBot I
  let _ := WellFoundedLT.conditionallyCompleteLinearOrderBot I
  have b : ∃ i < l, ∀ n, f n ≤ i := by
    by_contra! h'
    exact h.2 ⟨f,lt,h'⟩
  obtain ⟨i,il,e⟩ := b
  have ub : i ∈ upperBounds (range f) := by
    rintro _ ⟨n,rfl⟩
    exact e n
  have g := isLUB_csSup (range_nonempty f) (show BddAbove (range f) from ⟨i,ub⟩)
  refine ⟨_,(g.2 ub).trans_lt il,⟨f, fun n => ?_, fun k hk => ?_⟩,g⟩
  · exact (sm (Nat.lt_succ_self n)).trans_le (g.1 (mem_range_self _))
  · by_contra! ne
    apply hk.not_ge
    apply g.2
    rintro _ ⟨n,rfl⟩
    exact ne n

end

/- Stationary sets of short points, their clubs of accumulation and reflection. -/
section

variable {I : Type} [LinearOrder I] [WellFoundedLT I] {l i : I} {s : Set I}

theorem walk (h : Long l) (start : I) (hs : start < l) (e : Cof s l) :
    ∃ k < l, Short k ∧ start < k ∧ Cof s k ∧
      ∃ f : ℕ → I, (∀ n, f n ∈ s) ∧ IsLUB (range f) k := by
  let a : Iio l := ⟨start,hs⟩
  have move (t : Iio l) : ∃ j : Iio l, j.1 ∈ s ∧ t < j := by
    obtain ⟨j,hj,tj,jl⟩ := e _ t.2
    exact ⟨⟨j,jl⟩,hj,tj⟩
  choose v hv tv using move
  let f (n : ℕ) := ((v^[n+1]) a).1
  have fe (n) : f n = (v ((v^[n]) a)).1 := by unfold f; rw [Function.iterate_succ_apply']
  have st : StrictMono f := strictMono_nat_of_lt_succ fun n => by
    rw [fe (n+1)]
    exact tv _
  obtain ⟨k,kl,⟨u,eu,gu⟩,b⟩ := span_seq h f st (fun n => ((v^[n+1]) a).2)
  have vf (n) : f n ∈ s := by rw [fe]; exact hv _
  refine ⟨k,kl,⟨u,eu,gu⟩,?_,?_,f,vf,b⟩
  · have t0 : start < f 0 := by rw [fe]; exact tv a
    exact t0.trans_le (b.1 (mem_range_self 0))
  · intro j jk
    obtain ⟨_,⟨n,rfl⟩,jn,_⟩ := b.exists_between jk
    exact ⟨_,vf n,jn,(st (Nat.lt_succ_self n)).trans_le (b.1 (mem_range_self _))⟩

theorem limit_club (h : Long l) (e : Cof s l) :
    IsClub {t : Iio l | Border t.1 ∧ Cof s t.1} := by
  constructor
  · intro T sub ne _ k h
    obtain ⟨a,ha⟩ := ne
    obtain ⟨i,hi⟩ := (sub ha).1.1
    have c : Cof s k.1 := by
      intro j jk
      obtain ⟨w,hw,jw,wk⟩ := h.exists_between (show (⟨j,jk.trans k.2⟩ : Iio l) < k from jk)
      obtain ⟨i,hi,ji,iw⟩ := (sub hw).2 j jw
      exact ⟨_,hi,ji,iw.trans_le wk⟩
    exact ⟨⟨⟨i,hi.trans_le (h.1 ha)⟩,fun j jk =>
      let ⟨a,_,ja,ak⟩ := c j jk; ⟨a,ja,ak⟩⟩,c⟩
  · intro a
    obtain ⟨k,kl,sk,ak,ck,_⟩ := walk h _ a.2 e
    exact ⟨⟨k,kl⟩,⟨sk.border,ck⟩,ak.le⟩

theorem short_stationary (h : Long l) :
    IsStationary {t : Iio l | Short t.1} := by
  intro T c
  obtain ⟨i,hi⟩ := h.1.1
  let s := (fun k : Iio l => k.1) '' T
  have cv : Cof s l := by
    intro j hj
    obtain ⟨k,jk,kl⟩ := h.1.2 j hj
    obtain ⟨v,hv,kv⟩ := c.isCofinal (⟨k,kl⟩ : Iio l)
    exact ⟨v.1,⟨v,hv,rfl⟩,jk.trans_le kv,v.2⟩
  obtain ⟨k,kl,sk,_,_,f,hf,b⟩ := walk h i hi cv
  choose v hv ev using hf
  change ∀ n, (v n).1 = f n at ev
  refine ⟨⟨k,kl⟩,sk,c.isLUB_mem (t := range v) (range_subset_iff.mpr hv) (range_nonempty _) ?_⟩
  constructor
  · rintro _ ⟨n,rfl⟩
    exact show (v n).1 ≤ k by rw [ev n]; exact b.1 (mem_range_self n)
  · intro j hj
    apply b.2
    rintro _ ⟨n,rfl⟩
    rw [← ev n]
    exact hj (mem_range_self n)

theorem stationary_cof (h : Long l) {T : Set (Iio l)} (c : IsStationary T) :
    IsCofinal T := by
  intro i
  have e : Cof (Ioi i.1) l := by
    intro j hj
    obtain ⟨k,g,p⟩ := h.1.2 _ (max_lt i.2 hj)
    exact ⟨k,(le_max_left _ _).trans_lt g,(le_max_right _ _).trans_lt g,p⟩
  obtain ⟨k,hk,hb,ck⟩ := c (limit_club h e)
  obtain ⟨a,ha⟩ := hb.1
  obtain ⟨b,ib,_,bk⟩ := ck a ha
  exact ⟨k,hk,(show i.1 < b from ib).le.trans bk.le⟩

theorem station_plus (h : Long l) {T : Set (Iio l)} (c : IsStationary T)
    {G : Set (Iio l)} (g : IsClub G) : IsStationary (T ∩ G) := by
  intro V v
  obtain ⟨a,ha,hg,hv⟩ := c (IsClub.inter (big_cof h).ne' g v)
  exact ⟨a,⟨ha,hg⟩,hv⟩

theorem station_hit (h : Long l) {T : Set (Iio l)} (c : IsStationary T)
    {G : Set (Iio l)} (g : IsClub G) (hi : i < l) : ∃ t ∈ T ∩ G, i < t.1 := by
  obtain ⟨j,ij,jl⟩ := h.1.2 _ hi
  obtain ⟨t,ht,jt⟩ := stationary_cof h (station_plus h c g) (⟨j,jl⟩ : Iio l)
  exact ⟨t,ht,ij.trans_le jt⟩

variable {F : Wheel I}

theorem seen (h : Long l) (n : ℕ)
    (e : IsStationary {t : Iio l | Short t.1 ∧ F.shade t.1 = n}) : Shows F l n := by
  intro s cs i hi
  obtain ⟨t,⟨⟨st,c⟩,_,ct⟩,it⟩ := station_hit h e (limit_club h cs) hi
  exact ⟨t.1,⟨st,c,ct⟩,it,t.2⟩

theorem reflection (F : Wheel I) (h : Long l) : ∃ n, Shows F l n := by
  let S := fun n => {t : Iio l | Short t.1 ∧ F.shade t.1 = n}
  have e : IsStationary (⋃ n, S n) := (short_stationary h).mono
    fun t ht => mem_iUnion.mpr ⟨_,ht,rfl⟩
  obtain ⟨n,hn⟩ := (isStationary_iUnion_iff_of_countable (big_cof h).ne').mp e
  exact ⟨n,seen h n hn⟩

end

section

variable {I A : Type} [LinearOrder I] [WellFoundedLT I] {l : I}

/- Ulam's matrix, at successor cofinality. -/
theorem split_colors {μ : Cardinal.{0}} (h : Long l) (co : Order.cof (Iio l) = succ μ)
    (low : ∀ i : Iio l, #(Iio i) ≤ μ) [Nonempty A] (sz : #A ≤ μ) :
    ∃ c : Iio l → A, ∀ a, IsStationary {t : Iio l | Short t.1 ∧ c t = a} := by
  classical
  let M := μ.out
  have sm : #M < Order.cof (Iio l) := by
    change #μ.out < _
    rw [mk_out,co]
    exact lt_succ _
  have f (i : Iio l) : Nonempty (Iio i ↪ M) := by
    change #(Iio i) ≤ #μ.out
    rw [mk_out]
    exact low i
  let e (j) := (f j).some
  let C (i : Iio l) (m : M) := {j : Iio l | Short j.1 ∧ ∃ ij : i < j, e j ⟨i,ij⟩ = m}
  have ext (i : Iio l) : ∃ m, IsStationary (C i m) := by
    apply (isStationary_iUnion_iff (big_cof h).ne' (by simpa using sm)).mp
    have e' : Cof (Ioi i.1) l := by
      intro j hj
      obtain ⟨t,tj,tl⟩ := h.1.2 _ (max_lt i.2 hj)
      exact ⟨t,(le_max_left _ _).trans_lt tj,(le_max_right _ _).trans_lt tj,tl⟩
    apply (station_plus h (short_stationary h) (limit_club h e')).mono
    rintro j ⟨sj,bj,cj⟩
    obtain ⟨k,kl⟩ := bj.1
    obtain ⟨w,iw,_,wj⟩ := cj k kl
    have ij : i < j := (show i.1 < w from iw).trans wj
    exact mem_iUnion.mpr ⟨_,sj,ij,rfl⟩
  choose m hm using ext
  have thick : ∃ b : M, IsStationary {i : Iio l | m i = b} := by
    apply (isStationary_iUnion_iff (big_cof h).ne' (by simpa using sm)).mp
    exact (short_stationary h).mono fun t _ => mem_iUnion.mpr ⟨m t,rfl⟩
  obtain ⟨b,hb⟩ := thick
  let T := {i : Iio l | m i = b}
  have emb : Nonempty (A ↪ T) := by
    change #A ≤ #T
    exact (sz.trans (le_succ _)).trans (co.symm.trans_le (Order.cof_le (stationary_cof h hb)))
  obtain ⟨g⟩ := emb
  let Z (a : A) := C (g a).1 b
  have yes (a) : IsStationary (Z a) := by
    have ea : m (g a).1 = b := (g a).2
    unfold Z
    rw [←ea]
    exact hm (g a).1
  have dis (a a' : A) (j : Iio l) (h1 : j ∈ Z a) (h2 : j ∈ Z a') : a = a' := by
    obtain ⟨h1,e1⟩ := h1.2
    obtain ⟨h2,e2⟩ := h2.2
    exact g.injective (Subtype.ext (congrArg (fun v : Iio j => v.1)
      ((e j).injective (e1.trans e2.symm))))
  have assign (j : Iio l) : ∃ a : A, ∀ a', j ∈ Z a' → a = a' := by
    by_cases q : ∃ a, j ∈ Z a
    · obtain ⟨a,ha⟩ := q
      exact ⟨a,fun u hu => dis _ _ j ha hu⟩
    · exact ⟨Classical.arbitrary A,fun u hu => (q ⟨u,hu⟩).elim⟩
  choose c hc using assign
  exact ⟨c,fun a => (yes a).mono fun j hj => ⟨hj.1,hc j _ hj⟩⟩

end

/- Turn stationary colors into tags and calibrate all jump codes simultaneously. -/
section

abbrev Block (M : Type) := Σ n : ℕ, Fin n → M

variable {M I : Type}

theorem blocks (h : ℵ₀ ≤ #M) : #(Block M) ≤ #M := by
  unfold Block
  rw [mk_sigma]
  apply (sum_le_sum _ (fun _ : ℕ => #M) _).trans
  · rw [sum_const',mk_nat]
    exact (mul_le_mul' h le_rfl).trans (mul_eq_self h).le
  · intro n
    simpa [mk_arrow] using (power_nat_le (n := n) h)

variable [LinearOrder I] [OrderTop I] [WellFoundedLT I]

def paint (c : I → Option (Block M)) (e : M ↪ I) (w : I → ℕ → M) : Wheel I where
  fire := {i | Short i ∧ c i = none}
  shade := fun i => (c i).elim 0 Sigma.fst
  tag := by
    classical
    exact fun i n => if Short i then (c i).elim ⊤
      (fun z => if h : n < z.1 then e (z.2 ⟨n,h⟩) else ⊤) else ⊤
  code := fun i n => e (w i n)

structure Painted (c : I → Option (Block M)) : Prop where
  thick : ∀ a, IsStationary {t : Iio (⊤ : I) | Short t.1 ∧ c t.1 = a}

variable {c : I → Option (Block M)} {e : M ↪ I} {w : I → ℕ → M}

omit [WellFoundedLT I] in
theorem paint_tag {i : I} (s : ¬Short i) (n) : (paint c e w).tag i n = ⊤ := by
  simp [paint,s]

theorem paint_shade [Nonempty M] (h : Long (⊤ : I)) (g : Painted c) (n : ℕ) :
    Shows (paint c e w) ⊤ n := by
  apply seen h
  let z : Block M := ⟨n,fun _ => Classical.arbitrary M⟩
  apply (g.thick (some z)).mono
  rintro t ⟨st,ct⟩
  exact ⟨st,by simp [paint,ct,z]⟩

theorem lit (e : M ↪ I) (w : I → ℕ → M) (g : Painted c) (h : Long (⊤ : I))
    (small : #(Block M) < Order.cof (Iio (⊤ : I)))
    (s : Set I) (co : Cof s ⊤)
    (close : ∀ i, Short i → Cof s i → i ∉ (paint c e w).fire → i ∈ s) :
    Cof {k | k ∈ (paint c e w).fire ∧ ∀ j < ⊤, ∀ n : ℕ,
      Cof {t | t ∈ s ∧ ∀ r ≤ n, (paint c e w).tag t r = (paint c e w).code j r} k} ⊤ := by
  let A (b : Block M) := {i | i ∈ s ∧ Short i ∧ c i = some b}
  have stage (b : Block M) : Cof (A b) ⊤ := by
    intro i hi
    obtain ⟨t,⟨⟨sh,th⟩,_,ct⟩,it⟩ := station_hit h (g.thick (some b)) (limit_club h co) hi
    exact ⟨t.1,⟨close _ sh ct (fun a => (Option.some_ne_none b) (th.symm.trans a.2)),
      sh,th⟩,it,t.2⟩
  have club := IsClub.iInter (big_cof h).ne' (by simpa using small)
    (fun b => limit_club h (stage b))
  intro i hi
  obtain ⟨t,⟨ht,ct⟩,it⟩ := station_hit h (g.thick none) club hi
  refine ⟨t.1,⟨ht,fun j _ n => ?_⟩,it,t.2⟩
  let b : Block M := ⟨n+1, fun k => w j k.1⟩
  intro u hu
  obtain ⟨a,⟨sa,sh,ca⟩,ua,at'⟩ := (mem_iInter.mp ct b).2 u hu
  refine ⟨a,⟨sa,fun r hr => ?_⟩,ua,at'⟩
  have l : r < n + 1 := Nat.lt_succ_of_le hr
  simp [paint,sh,ca,b,l]

end

/- A hull closed under countably many countable-arity operations. -/
section

variable {A J : Type} {ρ : Cardinal.{0}}

theorem unions_le (h : ℵ₀ ≤ ρ) (j : #J ≤ ρ) (s : Set A) (hs : #s ≤ ρ)
    (f : J → Set A) (hf : ∀ i, #(f i) ≤ ρ) : #↥(s ∪ ⋃ i, f i) ≤ ρ := by
  have b : #↥(⋃ i, f i) ≤ ρ := by
    refine (mk_iUnion_le_sum_mk (f := f)).trans ?_
    apply (sum_le_sum _ (fun _ : J => ρ) hf).trans
    rw [sum_const']
    exact (mul_le_mul' j le_rfl).trans (mul_eq_self h).le
  exact (mk_union_le _ _).trans ((add_le_add hs b).trans (add_eq_self h).le)

theorem hull_of_countable_ops (h : ℵ₀ < ρ) (exp0 : ρ ^ ℵ₀ ≤ ρ)
    (s : Set A) (hs : #s ≤ ρ) (G : (ℕ → A) → ℕ → A) :
    ∃ T : Set A, s ⊆ T ∧ #T ≤ ρ ∧
      ∀ f : ℕ → A, (∀ i, f i ∈ T) → ∀ n, G f n ∈ T := by
  classical
  let β := (succ ℵ₀ : Cardinal.{0}).ord.ToType
  have bj : #β ≤ ρ := (mk_ord_toType _).trans_le (succ_le_of_lt h)
  have bc : ℵ₀ < Order.cof β := by
    unfold β
    rw [Ordinal.cof_toType,(isRegular_succ le_rfl).cof_ord]
    exact lt_succ _
  have : Nonempty β := by
    by_contra! e
    simp at bc
  let stage (X : Set A) := range fun a : (ℕ → X) × ℕ => G (fun n => (a.1 n).1) a.2
  have size (X : Set A) (hx : #X ≤ ρ) : #(stage X) ≤ ρ := by
    apply mk_range_le.trans
    rw [mk_prod,mk_arrow]
    simp only [lift_id,mk_nat]
    exact (mul_le_mul' ((power_le_power_right hx).trans exp0) h.le).trans (mul_eq_self h.le).le
  let g (b : β) (prev : ∀ j : β, j < b → Set A) :=
    stage (s ∪ ⋃ j : Iio b, prev j.1 j.2)
  let Y : β → Set A := wellFounded_lt.fix (C := fun _ => Set A) g
  have fix (b : β) : Y b = stage (s ∪ ⋃ j : Iio b, Y j.1) :=
    wellFounded_lt.fix_eq g b
  have sz (b : β) : #(Y b) ≤ ρ := by
    have wf : WellFounded ((· < ·) : β → β → Prop) := wellFounded_lt
    induction b using wf.induction with
    | h b ih =>
      rw [fix]
      exact size _ (unions_le h.le (J := Iio b) ((mk_subtype_le _).trans bj)
        s hs _ (fun j => ih j.1 j.2))
  refine ⟨s ∪ ⋃ j, Y j, subset_union_left, unions_le h.le bj _ hs _ sz, ?_⟩
  intro f hf n
  have ex (i) : ∃ j, f i ∈ s ∨ f i ∈ Y j := by
    rcases hf i with m | m
    · exact ⟨Classical.arbitrary β,.inl m⟩
    · obtain ⟨j,hj⟩ := mem_iUnion.mp m
      exact ⟨j,.inr hj⟩
  choose v hv using ex
  have nb : ¬ IsCofinal (range v) :=
    fun ht => bc.not_ge ((Order.cof_le ht).trans (mk_range_le.trans (by simp)))
  obtain ⟨b, hb⟩ := not_isCofinal_iff.mp nb
  apply Or.inr
  apply mem_iUnion.mpr
  refine ⟨b,?_⟩
  rw [fix]
  have ok (i) : f i ∈ s ∪ ⋃ j : Iio b, Y j.1 := by
    exact (hv i).imp_right fun hi => mem_iUnion.mpr
      ⟨⟨v i,hb _ (mem_range_self i)⟩,hi⟩
  exact ⟨(fun i => ⟨f i,ok i⟩,n),rfl⟩

end

/- A bounded closed set of depths, responsible for decoding and the next nonzero bit. -/
section

variable {I : Type} [LinearOrder I] [OrderTop I] [WellFoundedLT I] {F : Wheel I}
variable {ρ : Cardinal.{0}} {l : I}

def NextOne (x : Set I) (u i : I) := i ∈ x ∧ u < i ∧ ∀ t, u < t → t < i → t ∉ x

omit [WellFoundedLT I] [OrderTop I] in
theorem NextOne.unique {x : Set I} {u i j : I} (a : NextOne x u i) (b : NextOne x u j) :
    i = j :=
  le_antisymm (le_of_not_gt fun h => a.2.2 _ b.2.1 h b.1)
    (le_of_not_gt fun h => b.2.2 _ a.2.1 h a.1)

omit [WellFoundedLT I] in
theorem sketch_hull (h : ℵ₀ < ρ) (exp0 : ρ ^ ℵ₀ ≤ ρ)
    (lt : ρ < Order.cof (Iio (⊤ : I))) (x : Set I) (s : Set I) (hs : #s ≤ ρ)
    (dflt : ∀ i j, ¬Short i → ¬Short j → F.tag i = F.tag j)
    (inj : ∀ i j, i < ⊤ → j < ⊤ → F.code i = F.code j → i = j)
    (nl : ¬Short l) :
    ∃ W, Hull F x W ∧ ∀ i ∈ s, i < ⊤ → i ∈ W := by
  classical
  let G (f : ℕ → I) (n : ℕ) : I :=
    if n = 0 then Classical.epsilon (IsLUB (range f))
    else if n = 1 then Classical.epsilon (NextOne x (f 0))
    else Classical.epsilon fun j => j < ⊤ ∧ ∀ n, F.tag (f n) n = F.code j n
  have si : #↥(s ∪ {l}) ≤ ρ :=
    (mk_union_le _ _).trans ((add_le_add hs (show #↥({l} : Set I) ≤ ρ by
      simpa using one_lt_aleph0.le.trans h.le)).trans (add_eq_self h.le).le)
  obtain ⟨T,st,small,ops⟩ := hull_of_countable_ops h exp0 _ si G
  let W := {i : I | i < ⊤ ∧ (i ∈ T ∨ (Border i ∧ Cof T i))}
  have shrink (k) (e : Cof W k) : Cof T k := by
    intro i hi
    obtain ⟨j,⟨_,jt⟩,ij,jk⟩ := e i hi
    rcases jt with jt | ⟨_,c⟩
    · exact ⟨j,jt,ij,jk⟩
    · obtain ⟨t,ht,it,tj⟩ := c i ij
      exact ⟨t,ht,it,tj.trans jk⟩
  have short (i) (hi : i ∈ W) (p : Short i) : i ∈ T := by
    rcases hi.2 with m | ⟨_,c⟩
    · exact m
    obtain ⟨v,hv,gv⟩ := p
    choose f tf vf fi using fun n => c _ (hv n)
    have ub : IsLUB (range f) i := by
      constructor
      · rintro _ ⟨n,rfl⟩; exact (fi n).le
      · intro j hj
        by_contra! hji
        obtain ⟨n,hn⟩ := gv _ hji
        exact (hn.trans (vf n)).not_ge (hj (mem_range_self n))
    have bs := ops f tf 0
    have e : IsLUB (range f) (G f 0) := by
      simpa [G] using (Classical.epsilon_spec (show ∃ a, IsLUB (range f) a from ⟨i,ub⟩))
    exact e.unique ub ▸ bs
  refine ⟨W,⟨?_,fun h => lt_irrefl _ h.1,?_,?_⟩,fun i hi it => ⟨it,.inl (st (.inl hi))⟩⟩
  · intro j b c
    have a := shrink j c
    refine ⟨?_,.inr ⟨b,a⟩⟩
    by_contra! nt
    have jt : j = ⊤ := top_unique nt
    subst j
    let V := {u : Iio (⊤ : I) | u.1 ∈ T}
    have cofV : IsCofinal V := by
      intro i
      obtain ⟨j,hj,ij,jt⟩ := a _ i.2
      exact ⟨⟨j,jt⟩,hj,ij.le⟩
    have g : #V ≤ #T := by
      apply mk_le_of_injective (f := fun u : V => (⟨u.1.1,u.2⟩ : T))
      exact fun _ _ e => Subtype.ext (Subtype.ext (congrArg (fun t : T => t.1) e))
    exact lt.not_ge ((Order.cof_le cofV).trans (g.trans small))
  · intro j jt e
    have seen (n : ℕ) : ∃ t ∈ T, F.tag t n = F.code j n := by
      obtain ⟨i,hi,ti⟩ := e n
      by_cases sh : Short i
      · exact ⟨i,short i hi sh,ti⟩
      · exact ⟨l,st (.inr rfl),by rw [dflt l i nl sh];exact ti⟩
    choose f tf ef using seen
    have valid : G f 2 < ⊤ ∧ ∀ n, F.tag (f n) n = F.code (G f 2) n := by
      simpa [G] using (Classical.epsilon_spec
        (show ∃ k, k < ⊤ ∧ ∀ n, F.tag (f n) n = F.code k n from ⟨j,jt,ef⟩))
    have eq := inj (G f 2) _ valid.1 jt (funext fun n => (valid.2 n).symm.trans (ef n))
    exact ⟨jt,.inl (eq ▸ ops f tf 2)⟩
  · intro u hu sh i ix it ui gap
    let f : ℕ → I := fun _ => u
    have p : NextOne x u i := ⟨ix,ui,gap⟩
    have e : NextOne x u (G f 1) := by
      simpa [G,f] using (Classical.epsilon_spec (show ∃ k, NextOne x u k from ⟨i,p⟩))
    exact ⟨it,.inl (e.unique p ▸ ops f (fun _ => short u hu sh) 1)⟩

end

section

/- A strong limit of countable cofinality makes every proper
subinterval cheap to close, yet admits enough countable words
to encode the points of the successor cardinal. -/
abbrev baseCard : Cardinal.{0} := beth Ordinal.omega0

theorem base_big : ℵ₀ < baseCard := by
  change ℵ₀ < beth Ordinal.omega0
  rw [← beth_zero, beth_lt_beth]
  exact Ordinal.omega0_pos

theorem base_sing : baseCard.ord.cof = ℵ₀ := by
  have h := Ordinal.cof_map_of_isNormal (isNormal_ord.comp isNormal_beth)
    Ordinal.isSuccLimit_omega0
  simpa [Function.comp_def,baseCard] using h

theorem base_pwr : baseCard < baseCard ^ ℵ₀ := by
  have h := lt_power_cof_ord base_big.le
  rwa [base_sing] at h

theorem base_strong : IsStrongLimit baseCard :=
  isStrongLimit_beth.mpr Ordinal.isSuccLimit_omega0.isSuccPrelimit

variable {I : Type} [LinearOrder I] [OrderTop I] [WellFoundedLT I] {F : Wheel I}

theorem chart_gen (co : Order.cof (Iio (⊤ : I)) = succ baseCard)
    (low : ∀ l < (⊤ : I), #(Iio l) ≤ baseCard)
    (dflt : ∀ i j, ¬Short i → ¬Short j → F.tag i = F.tag j)
    (inj : ∀ i j, i < ⊤ → j < ⊤ → F.code i = F.code j → i = j)
    (l : I) (lt : l < ⊤) (h : Long l) (s : Set I) (cs : Cof s l) (x : Set I) :
    ∃ W, Hull F x W ∧ Cof (s ∩ W) l := by
  let ν := Order.cof (Iio l)
  have high : ℵ₀ < ν := big_cof h
  have lo : ν < baseCard := by
    have le : ν ≤ baseCard := (Order.cof_le_cardinalMk _).trans (low l lt)
    apply lt_of_le_of_ne le
    intro eq
    have clash := Order.cof_ord_cof (Iio l)
    change ν.ord.cof = ν at clash
    rw [eq, base_sing] at clash
    exact base_big.ne clash
  let ρ := (2 : Cardinal.{0}) ^ ν
  have hi : ℵ₀ < ρ := high.trans (Cardinal.cantor ν)
  have exp0 : ρ ^ ℵ₀ ≤ ρ := by
    unfold ρ
    rw [← Cardinal.power_mul]
    apply Cardinal.power_le_power_left (by norm_num)
    exact (mul_le_mul' le_rfl high.le).trans (Cardinal.mul_eq_self high.le).le
  have ltρ : ρ < Order.cof (Iio (⊤ : I)) := by
    rw [co]
    exact (base_strong.isStrongPrelimit lo).trans (lt_succ _)
  obtain ⟨A,ca,sz⟩ := Order.exists_cof_eq (Iio l)
  choose f sf jf fl using fun i : A => cs i.1.1 i.1.2
  have bound : #(range f) ≤ ρ := mk_range_le.trans (sz.trans_le (cantor ν).le)
  obtain ⟨W,hw,sw⟩ := sketch_hull hi exp0 ltρ x (range f) bound dflt inj h.2
  refine ⟨W,hw,fun i il => ?_⟩
  obtain ⟨j,hj,ij⟩ := ca (⟨i,il⟩ : Iio l)
  let u : A := ⟨j,hj⟩
  exact ⟨f u,⟨sf u,sw _ (mem_range_self u) ((fl u).trans lt)⟩,
    (show i ≤ j.val from ij).trans_lt (jf u), fl u⟩

end

/- Assemble the combinatorial data. -/
section

variable {I : Type} [LinearOrder I] [OrderTop I] [WellFoundedLT I]

theorem design (co : Order.cof (Iio (⊤ : I)) = succ baseCard)
    (sz : #(Iio (⊤ : I)) = succ baseCard)
    (low : ∀ l < (⊤ : I), #(Iio l) ≤ baseCard) : ∃ F : Wheel I, Ready F := by
  classical
  let M := baseCard.out
  have m : #M = baseCard := mk_out _
  have mx : ℵ₀ ≤ #M := by rw [m]; exact base_big.le
  have : Nonempty M := by
    by_contra! e
    exact aleph0_ne_zero (by simpa using mx)
  have coLong : Long (⊤ : I) := of_big_cof (by rw [co]; exact base_big.trans (lt_succ _))
  have low' (i : Iio (⊤ : I)) : #(Iio i) ≤ baseCard := by
    apply le_trans _ (low _ i.2)
    apply mk_le_of_injective (f := fun a : Iio i => (⟨a.1.1,a.2⟩ : Iio i.1))
    exact fun _ _ e => Subtype.ext (Subtype.ext (congrArg (fun u : Iio i.1 => u.1) e))
  have bl : #(Block M) ≤ baseCard := (blocks mx).trans m.le
  have opt : #(Option (Block M)) ≤ baseCard := by
    rw [mk_option]
    exact (add_le_add bl (one_lt_aleph0.le.trans base_big.le)).trans
      (add_eq_self base_big.le).le
  obtain ⟨v,hv⟩ := split_colors coLong co low' opt
  let c (i : I) := if h : i < ⊤ then v ⟨i,h⟩ else none
  have pc : Painted c := by
    refine ⟨fun a => (hv a).mono fun t ht => ⟨ht.1,?_⟩⟩
    unfold c
    rw [dif_pos (show ↑t < (⊤ : I) from t.2)]
    exact ht.2
  have e' : Nonempty (M ↪ Iio (⊤ : I)) := by
    change #M ≤ #(Iio (⊤ : I))
    rw [m,sz]
    exact le_succ _
  let e : M ↪ I := e'.some.trans (Function.Embedding.subtype _)
  have w' : Nonempty (Iio (⊤ : I) ↪ (ℕ → M)) := by
    change #(Iio (⊤ : I)) ≤ #(ℕ → M)
    rw [sz,mk_arrow]
    simp only [lift_id,mk_nat,m]
    exact succ_le_of_lt base_pwr
  let w (i : I) := if h : i < ⊤ then w'.some ⟨i,h⟩ else Classical.arbitrary (ℕ → M)
  let F := paint c e w
  have inj : ∀ i j, i < ⊤ → j < ⊤ → F.code i = F.code j → i = j := by
    intro i j hi hj eq
    have ew : w i = w j := funext fun n => e.injective (congrFun eq n)
    have ew' : w'.some ⟨i,hi⟩ = w'.some ⟨j,hj⟩ := by simpa [w,hi,hj] using ew
    exact congrArg (fun t : Iio (⊤ : I) => t.1) (w'.some.injective ew')
  have dflt : ∀ i j, ¬Short i → ¬Short j → F.tag i = F.tag j :=
    fun i j ni nj => funext fun n => (paint_tag ni n).trans (paint_tag nj n).symm
  exact ⟨F,⟨coLong,inj,fun _ e => e.1, fun _ h => reflection F h,
    paint_shade coLong pc, lit e w pc coLong (by rw [co]; exact bl.trans_lt (lt_succ _)),
    chart_gen co low dflt inj⟩⟩

end

/- Use the initial ordinal of the successor cardinal, with an endpoint adjoined. -/
section

open scoped Ordinal

abbrev Rank := (succ baseCard).ord.ToType

theorem joined : ∃ F : Wheel (WithTop Rank), Ready F := by
  let I := WithTop Rank
  have eq : typeLT (Iio (⊤ : I)) = (succ baseCard).ord := by
    rw [← WithTop.range_coe]
    have sm : StrictMono (WithTop.some : Rank → I) :=
      fun _ _ h => WithTop.coe_lt_coe.mpr h
    exact sm.orderIso.ordinalType_congr.symm.trans (Ordinal.type_toType _)
  apply design
  · rw [← Ordinal.cof_type,eq,(isRegular_succ base_big.le).cof_ord]
  · rw [← Ordinal.card_type LT.lt,eq,card_ord]
  intro l lt
  obtain ⟨j,rfl⟩ := WithTop.ne_top_iff_exists.mp lt.ne
  rw [WithTop.Iio_coe]
  apply mk_image_le.trans
  have ord : (#Rank).ord = typeLT Rank := by
    unfold Rank
    rw [mk_ord_toType,Ordinal.type_toType]
  have e := mk_Iio_lt j ord
  unfold Rank at e
  rw [mk_ord_toType] at e
  exact lt_succ_iff.mp e

end

end TallFans
end

open TallFans
theorem OMA.solution : type_of% @OMA.S_mo_512896.main := by
  obtain ⟨F,h⟩ := joined
  exact ⟨Pt (WithTop Rank), space (Rule F), fun _ _ a b => binary h a b,
    tier (WithTop Rank), tier_compact h, tower h⟩
