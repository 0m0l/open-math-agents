import OMAStatements.S_mo_485353
open Set Cardinal Order OMA.S_mo_485353
namespace MC
noncomputable section

/-
Motivation: Shelah and Shioya, "Nonreflecting stationary sets in P_{κ,λ}",
sections 3 and 4 (https://shelah.logic.at/papers/764/).
Here the chain need not cover the smaller ordinal. We use the color image
as the trace and prove strict growth for *every* proper inclusion of bad sets.

M and L have sizes continuum⁺ and continuum⁺⁺. Color L so that each color
occurs at countable limits closed under any prescribed unary function.
For a generalized club, build a matrix of chains in it. Synchronize countably
many rows at a common trace of uncountable cofinality. A branching argument
then produces a countable path whose supremum has exactly that trace endpoint
as color. Its union witnesses stationarity (meets). On the other hand, along
a continuous chain, a limit of bad stages cannot be bad: countable cofinality
in L would force countable cofinality in the trace (growth and avoid).
-/

section Color
variable {M L : Type} [LinearOrder L] [WellFoundedLT L] [IsRegularCardinalOrder L]
  [Nonempty L] [NoMaxOrder L] [Nonempty M]

omit [Nonempty L] [NoMaxOrder L] in
private theorem colBound {I : Type} (h : #I < #L) (f : I → L) :
    ∃ b : L, ∀ i, f i < b := by
  have hn : ¬ IsCofinal (range f) := by
    intro hc
    have hz := cof_le hc
    rw [cof_eq_cardinalMk] at hz
    exact h.not_ge (hz.trans mk_range_le)
  obtain ⟨b, hb⟩ := not_isCofinal_iff.mp hn
  exact ⟨b, fun i => hb (f i) (mem_range_self i)⟩

private def colGood (g : L → L) (b : L) : Prop :=
  (∀ a < b, g a < b) ∧ ∃ u : ℕ → L, (∀ n, u n < b) ∧ ∀ a < b, ∃ n, a < u n

omit [Nonempty L] in
private theorem colLimit (h : ℵ₀ < #L) (a : L) (g : L → L) :
    ∃ b : L, a < b ∧ colGood g b := by
  have step (x : L) : ∃ y : L, x < y ∧ ∀ t < x, g t < y := by
    obtain ⟨p, hp⟩ := colBound (mk_Iio_lt x ord_cardinalMk) (fun t : Iio x => g t.1)
    obtain ⟨q, hq⟩ := exists_gt x
    exact ⟨max p q, hq.trans_le (le_max_right _ _),
      fun t ht => (hp ⟨t, ht⟩).trans_le (le_max_left _ _)⟩
  choose f hf using step
  let u : ℕ → L := Nat.rec a (fun _ x => f x)
  obtain ⟨z, hz⟩ := colBound (show #ℕ < #L by simpa using h) u
  obtain ⟨b, hb, hmin⟩ := wellFounded_lt.has_min (upperBounds (range u))
    ⟨z, by rintro _ ⟨n, rfl⟩; exact (hz n).le⟩
  have hu (n : ℕ) : u n < b :=
    (hf (u n)).1.trans_le (hb (mem_range_self (n + 1)))
  have hc (t : L) (ht : t < b) : ∃ n, t < u n := by
    by_contra! hle
    exact hmin t (by rintro _ ⟨n, rfl⟩; exact hle n) ht
  refine ⟨b, hu 0, ?_, u, hu, hc⟩
  intro t ht
  obtain ⟨n, hn⟩ := hc t ht
  exact ((hf (u n)).2 t hn).trans (hu (n + 1))

-- Ulam's matrix: each row has a positive cell, and cofinally many rows
-- have their chosen positive cell in one and the same column.
theorem coloring (hm : ℵ₀ < #M) (hl : #L = Order.succ (#M)) :
    ∃ F : L → M, ∀ i : M, ∀ g : L → L, ∃ b : L, F b = i ∧
      (∀ a < b, g a < b) ∧ ∃ u : ℕ → L, (∀ n, u n < b) ∧ ∀ a < b, ∃ n, a < u n := by
  classical
  have hml : #M < #L := by rw [hl]; exact Order.lt_succ _
  have he (b : L) : Nonempty (Iio b ↪ M) := by
    apply (Cardinal.le_def _ _).mp
    exact Order.le_of_lt_succ ((mk_Iio_lt b ord_cardinalMk).trans_eq hl)
  let e (b : L) := (he b).some
  have row (a : L) : ∃ j : M, ∀ g : L → L, ∃ b : L,
      (∃ h : a < b, e b ⟨a, h⟩ = j) ∧ colGood g b := by
    by_contra no
    have fail (j : M) : ∃ g : L → L, ¬ ∃ b : L,
        (∃ h : a < b, e b ⟨a, h⟩ = j) ∧ colGood g b :=
      not_forall.mp (fun hj => no ⟨j, hj⟩)
    choose g hg using fail
    choose G hG using fun t : L => colBound hml (fun j => g j t)
    obtain ⟨b, hab, hb, hu⟩ := colLimit (hm.trans hml) a G
    let j := e b ⟨a, hab⟩
    exact hg j ⟨b, ⟨hab, rfl⟩, fun t ht => (hG t j).trans (hb t ht), hu⟩
  choose c hc using row
  have many : ∃ j : M, IsCofinal {a : L | c a = j} := by
    by_contra no
    choose f hf using fun j : M => not_isCofinal_iff.mp
      (show ¬ IsCofinal {a : L | c a = j} from fun h => no ⟨j, h⟩)
    obtain ⟨b, hb⟩ := colBound hml f
    exact (hb (c b)).not_ge (hf (c b) b rfl).le
  obtain ⟨j, hj⟩ := many
  have hcard := cof_le hj
  rw [cof_eq_cardinalMk] at hcard
  obtain ⟨r⟩ := (Cardinal.le_def _ _).mp (hml.le.trans hcard)
  let P (b : L) (i : M) := ∃ h : (r i).1 < b, e b ⟨(r i).1, h⟩ = j
  let F (b : L) := if h : ∃ i, P b i then h.choose else Classical.arbitrary M
  refine ⟨F, fun i g => ?_⟩
  obtain ⟨b, ⟨lt, heq⟩, good⟩ := hc (r i).1 g
  have hp : ∃ k, P b k := ⟨i, lt, heq.trans (r i).2⟩
  refine ⟨b, ?_, good⟩
  have hfb : P b (F b) := by
    dsimp only [F]
    rw [dif_pos hp]
    exact hp.choose_spec
  obtain ⟨h, hh⟩ := hfb
  exact r.injective (Subtype.ext (congrArg (fun x : Iio b => x.val)
    ((e b).injective (hh.trans (heq.trans (r i).2).symm))))
end Color
section
variable {M L : Type}

inductive trTree (L : Type) where
  | leaf
  | node (bound : L) (child : L → trTree L)

def trBelow (u : trTree L) : trTree L → Prop
  | .leaf => False
  | .node _ k => ∃ c, k c = u

theorem trNoPath (f : ℕ → trTree L) (hf : ∀ n, trBelow (f (n+1)) (f n)) : False := by
  suffices ∀ t : trTree L, ∀ n, f n = t → False from this (f 0) 0 rfl
  intro t
  induction t with
  | leaf =>
    intro n hn
    have h := hf n
    rw [hn] at h
    exact h
  | node b k ih =>
    intro n hn
    have h := hf n
    rw [hn] at h
    obtain ⟨c, hc⟩ : ∃ c, k c = f (n+1) := h
    exact ih c (n+1) hc.symm

variable [LinearOrder L]

inductive trBad (R : L → L → Prop) : L → trTree L → Prop where
  | step (a b : L) (k : L → trTree L)
      (h : ∀ c, b < c → R a c → trBad R c (k c)) :
      trBad R a (.node b k)

theorem trInfo {r : L → L → Prop} {a : L} {t : trTree L} (h : trBad r a t) :
    ∃ b : L, ∀ c, b < c → r a c → ∃ u, trBad r c u ∧ trBelow u t := by
  cases h with
  | step a b k h => exact ⟨b, fun c hc hr => ⟨k c, h c hc hr, c, rfl⟩⟩

variable [WellFoundedLT L] [IsRegularCardinalOrder L] [Nonempty L] [NoMaxOrder L]
  [Nonempty M]

omit [Nonempty M] in
theorem branch (hl : #L = Order.succ (#M)) (R : M → L → L → Prop)
    (h : ∀ f : ℕ → L, StrictMono f → ∃ i, ∀ n, R i (f n) (f (n+1))) :
    ∃ i : M, ∃ D : Set L, D.Nonempty ∧ ∀ a ∈ D, ∀ b : L, ∃ c ∈ D, b < c ∧ R i a c := by
  classical
  let D := fun i => {a : L | ¬ ∃ t, trBad (R i) a t}
  by_cases good : ∃ i, (D i).Nonempty
  · obtain ⟨i, hi⟩ := good
    refine ⟨i, D i, hi, ?_⟩
    intro a ha b
    by_contra hc
    have hk : ∀ c, ∃ t, b < c → R i a c → trBad (R i) c t := by
      intro c
      by_cases e : ∃ t, trBad (R i) c t
      · obtain ⟨t, ht⟩ := e
        exact ⟨t, fun _ _ => ht⟩
      · exact ⟨.leaf, fun hbc hr => False.elim (hc ⟨c, e, hbc, hr⟩)⟩
    choose k hκ using hk
    exact ha ⟨_, trBad.step a b k hκ⟩
  have bad : ∀ (i : M) (a : L), ∃ t, trBad (R i) a t := by
    intro i a
    by_contra he
    exact good ⟨i, a, he⟩
  let S := {p : L × (M → trTree L) // ∀ i, trBad (R i) p.1 (p.2 i)}
  have nextStep : ∀ p : S, ∃ q : S, p.val.1 < q.val.1 ∧
      ∀ i, R i p.val.1 q.val.1 → trBelow (q.val.2 i) (p.val.2 i) := by
    intro p
    choose b hb using fun i => trInfo (p.property i)
    have hml : #M < Order.cof L := by
      rw [Order.cof_eq_cardinalMk, hl]
      exact Order.lt_succ _
    have hbdd : BddAbove (Set.range b) :=
      not_isCofinal_iff_bddAbove.mp fun he => (cof_le he).not_gt (mk_range_le.trans_lt hml)
    obtain ⟨d, hd⟩ := hbdd
    obtain ⟨c, hc⟩ := exists_gt (max p.val.1 d)
    have he : ∀ i, ∃ u, trBad (R i) c u ∧ (R i p.val.1 c → trBelow u (p.val.2 i)) := by
      intro i
      by_cases hr : R i p.val.1 c
      · obtain ⟨u, hu, ht⟩ := hb i c (lt_of_le_of_lt (hd (mem_range_self i)) (max_lt_iff.mp hc).2) hr
        exact ⟨u, hu, fun _ => ht⟩
      · obtain ⟨u, hu⟩ := bad i c
        exact ⟨u, hu, fun hri => False.elim (hr hri)⟩
    choose u hu using he
    exact ⟨⟨(c, u), fun i => (hu i).1⟩, (max_lt_iff.mp hc).1, fun i => (hu i).2⟩
  choose step hs using nextStep
  obtain ⟨a⟩ := (inferInstance : Nonempty L)
  choose v hv using fun i => bad i a
  let f : ℕ → S := Nat.rec (motive := fun _ => S) ⟨(a,v), hv⟩ (fun _ p => step p)
  obtain ⟨i, hi⟩ := h (fun n => (f n).val.1) (strictMono_nat_of_lt_succ fun n => (hs (f n)).1)
  exact False.elim <| trNoPath (fun n => (f n).val.2 i) (fun n => (hs (f n)).2 i (hi n))

end
section Path
variable {M L : Type} [LinearOrder L] [WellFoundedLT L] [IsRegularCardinalOrder L]
  [Nonempty L] [NoMaxOrder L] [Nonempty M]

omit [Nonempty M] in
theorem path (hl : #L = Order.succ (#M)) (R : M → L → L → Prop)
    (h : ∀ f : ℕ → L, StrictMono f → ∃ i, ∀ n, R i (f n) (f (n+1)))
    (F : L → M)
    (hF : ∀ i : M, ∀ g : L → L, ∃ b : L, F b = i ∧
      (∀ a < b, g a < b) ∧ ∃ u : ℕ → L, (∀ n, u n < b) ∧ ∀ a < b, ∃ n, a < u n)
    (B : L → L) :
    ∃ (b : L) (f : ℕ → L), (∀ n, R (F b) (f n) (f (n+1))) ∧
      (∀ n, B (f n) < b) ∧ ∀ a < b, ∃ n, a < f n := by
  classical
  obtain ⟨i, D, ⟨d, hd⟩, extD⟩ := branch hl R h
  have bound (t : L) : ∃ y : L, ∀ a ∈ D, a < t → ∃ c ∈ D, t < c ∧ R i a c ∧ c < y := by
    have pick (a : Iio t) : ∃ c : L, a.val ∈ D → c ∈ D ∧ t < c ∧ R i a.val c := by
      by_cases ha : a.val ∈ D
      · obtain ⟨c, hc, ht, hr⟩ := extD _ ha t
        exact ⟨c, fun _ => ⟨hc, ht, hr⟩⟩
      · exact ⟨a.val, fun e => False.elim (ha e)⟩
    choose p hp using pick
    obtain ⟨y, hy⟩ := colBound (mk_Iio_lt t ord_cardinalMk) p
    refine ⟨y, ?_⟩
    intro a ha hlt
    obtain ⟨hc, ht, hr⟩ := hp ⟨a, hlt⟩ ha
    exact ⟨_, hc, ht, hr, hy ⟨a, hlt⟩⟩
  choose g hg using bound
  obtain ⟨b, hfb, hb, u, hu, hco⟩ := hF i (fun t => max (max d (B t)) (g t))
  have hstart : d < b := (max_lt_iff.mp (max_lt_iff.mp (hb _ (hu 0))).1).1
  let S := {x : L // x ∈ D ∧ x < b}
  have step (n : ℕ) (x : S) : ∃ y : S, u n < y.val ∧ R i x.val y.val := by
    obtain ⟨m, hm⟩ := hco x.val x.property.2
    let t := max (u n) (u m)
    have ht : t < b := max_lt (hu n) (hu m)
    obtain ⟨c, hc, htc, hr, hcg⟩ := hg t x.val x.property.1 (hm.trans_le (le_max_right _ _))
    exact ⟨⟨c, hc, hcg.trans (max_lt_iff.mp (hb t ht)).2⟩,
      lt_of_le_of_lt (le_max_left _ _) htc, hr⟩
  choose k hk using step
  let f : ℕ → S := Nat.rec (motive := fun _ => S) ⟨d, hd, hstart⟩ k
  refine ⟨b, fun n => (f n).val, ?_, ?_, ?_⟩
  · rw [hfb]
    exact fun n => (hk n (f n)).2
  · exact fun n => (max_lt_iff.mp (max_lt_iff.mp (hb _ (f n).property.2)).1).2
  · intro a ha
    obtain ⟨n, hn⟩ := hco a ha
    exact ⟨n+1, hn.trans (hk n (f n)).1⟩

end Path

section
variable {M L : Type} [LinearOrder M] [WellFoundedLT M] [IsRegularCardinalOrder M]

private theorem syBound {A B : Type} [LinearOrder B] (f : A → B)
    (h : #A < Order.cof B) : ∃ b, ∀ a, f a < b := by
  have hn : ¬IsCofinal (Set.range f) := fun hc =>
    h.not_ge ((Order.cof_le hc).trans mk_range_le)
  obtain ⟨b, hb⟩ := not_isCofinal_iff.mp hn
  exact ⟨b, fun a => hb (f a) ⟨a, rfl⟩⟩

-- Close under the prescribed operation along a sequence of length ω₁.
private theorem syClose (hm : ℵ₁ < #M) (g : M → M) (hg : ∀ a, a < g a) :
    ∃ i : M, (∀ a < i, ∃ b < i, a ≤ b ∧ g b < i) ∧
      (∀ u : ℕ → Set.Iio i, ∃ j : Set.Iio i, ∀ n, u n < j) ∧
      (Set.Iio i).Nonempty := by
  classical
  let J : Type := (ℵ₁ : Cardinal.{0}).ord.ToType
  have hj : #J < Order.cof M := by
    rw [Order.cof_eq_cardinalMk]
    simpa only [J, mk_toType, card_ord] using hm
  have hc : #ℕ < Order.cof J := by
    dsimp only [J]
    rw [mk_nat, Ordinal.cof_toType, isRegular_aleph_one.cof_ord]
    exact aleph0_lt_aleph_one
  have hn : Nonempty J := Ordinal.nonempty_toType_iff.mpr isRegular_aleph_one.ord_pos.ne'
  have hb : ∀ j : J, ∀ v : Set.Iio j → M, ∃ b : M, ∀ a, g (v a) < b :=
    fun j v => syBound (fun a => g (v a)) ((mk_set_le _).trans_lt hj)
  choose B hB using hb
  let step : ∀ j : J, (∀ a : J, a < j → M) → M :=
    fun j prev => B j (fun a => prev a.val a.property)
  let f : J → M := wellFounded_lt.fix (C := fun _ => M) step
  have hf : ∀ a b : J, a < b → g (f a) < f b := by
    intro a b hab
    have eq : f b = B b (fun z => f z.val) := by
      change wellFounded_lt.fix (C := fun _ => M) step b = _
      rw [WellFounded.fix_eq]
    rw [eq]
    exact hB b (fun z => f z.val) ⟨a, hab⟩
  let s : Set M := {b | ∀ a, f a < b}
  have hs : s.Nonempty := syBound f hj
  let i := wellFounded_lt.min s hs
  have hi : ∀ a, f a < i := wellFounded_lt.min_mem s hs
  have ha : ∀ y < i, ∃ a, y ≤ f a := by
    intro y hy
    by_contra! h
    exact hy.not_ge (wellFounded_lt.min_le (s := s) (x := y) h)
  refine ⟨i, ?_, ?_, ⟨f hn.some, hi _⟩⟩
  · intro y hy
    obtain ⟨a, hay⟩ := ha y hy
    obtain ⟨b, hb'⟩ := syBound (fun _ : ℕ => a) hc
    exact ⟨f a, hi a, hay, (hf a b (hb' 0)).trans (hi b)⟩
  · intro u
    choose v hv using fun n => ha (u n).val (u n).property
    obtain ⟨b, hb'⟩ := syBound v hc
    exact ⟨⟨f b, hi b⟩, fun n => (hv n).trans_lt ((hg _).trans (hf _ b (hb' n)))⟩

theorem sync (hm : ℵ₁ < #M) (x : ℕ → M → Set L) (t : ℕ → M → Set M)
    (hx : ∀ n, Monotone (x n)) (ht : ∀ n, Monotone (t n))
    (hs : ∀ n i, #(x n i) < #M) (hu : ∀ n i, #(t n i) < #M)
    (hc : ∀ n i, i ∈ t n i) (hy : ∀ n i, x n i ⊆ ⋃ j, x (n+1) j) :
    ∃ i : M, (∀ n, (⋃ j : Set.Iio i, x n j.val) ⊆ ⋃ j : Set.Iio i, x (n+1) j.val) ∧
      (∀ n, (⋃ j : Set.Iio i, t n j.val) = Set.Iio i) ∧
      (∀ u : ℕ → Set.Iio i, ∃ j : Set.Iio i, ∀ n, u n < j) ∧ (Set.Iio i).Nonempty := by
  classical
  have hw : ∀ i : M, ∀ n : ℕ, ∃ b : M,
      x n i ⊆ x (n+1) b ∧ t n i ⊆ Set.Iio b := by
    intro i n
    choose f hf using fun y : x n i => Set.mem_iUnion.mp (hy n i y.property)
    obtain ⟨b, hb⟩ := syBound f (by rw [Order.cof_eq_cardinalMk]; exact hs n i)
    obtain ⟨c, htc⟩ := syBound (fun y : t n i => y.val)
      (by rw [Order.cof_eq_cardinalMk]; exact hu n i)
    refine ⟨max b c, ?_, ?_⟩
    · intro y h
      exact hx (n+1) ((hb ⟨y, h⟩).le.trans (le_max_left b c)) (hf ⟨y, h⟩)
    · intro y h
      exact (htc ⟨y, h⟩).trans_le (le_max_right b c)
  choose w hw' using hw
  have hn : #ℕ < Order.cof M := by
    rw [mk_nat, Order.cof_eq_cardinalMk]
    exact aleph0_lt_aleph_one.trans hm
  choose g hg using fun i => syBound (w i) hn
  have hgt : ∀ i, i < g i :=
    fun i => lt_trans ((hw' i 0).2 (hc 0 i)) (hg i 0)
  obtain ⟨i, hi, hcount, hne⟩ := syClose hm g hgt
  refine ⟨i, ?_, ?_, hcount, hne⟩
  · intro n y hy'
    obtain ⟨a, ha⟩ := Set.mem_iUnion.mp hy'
    obtain ⟨b, _, hab, hgb⟩ := hi a.val a.property
    exact Set.mem_iUnion.mpr ⟨⟨w b n, (hg b n).trans hgb⟩, (hw' b n).1 (hx n hab ha)⟩
  · intro n
    apply Set.Subset.antisymm
    · intro y hy'
      obtain ⟨a, ha⟩ := Set.mem_iUnion.mp hy'
      obtain ⟨b, _, hab, hgb⟩ := hi a.val a.property
      exact lt_trans ((hw' b n).2 (ht n hab ha)) ((hg b n).trans hgb)
    · intro y hy'
      exact Set.mem_iUnion.mpr ⟨⟨y, hy'⟩, hc n y⟩
end

section Matrix

private theorem mxRec {I A : Type} [LinearOrder I] [WellFoundedLT I]
    (P : ∀ i : I, (Set.Iio i → A) → A → Prop)
    (h : ∀ i v, ∃ a, P i v a) :
    ∃ f : I → A, ∀ i, P i (fun j => f j.val) (f i) := by
  classical
  choose B hB using h
  let step : ∀ i : I, (∀ a : I, a < i → A) → A :=
    fun i prev => B i (fun a => prev a.val a.property)
  let f : I → A := wellFounded_lt.fix (C := fun _ => A) step
  refine ⟨f, fun i => ?_⟩
  have eq : f i = B i (fun z => f z.val) := by
    change wellFounded_lt.fix (C := fun _ => A) step i = _
    rw [WellFounded.fix_eq]
  rw [eq]
  exact hB _ _

private theorem mxUnion {I A : Type} {k : Cardinal.{0}}
    (hk : ℵ₀ ≤ k) (hi : #I ≤ k) (s : I → Set A) (hs : ∀ i, #(s i) ≤ k) :
    #(⋃ i, s i) ≤ k :=
  ((mk_iUnion_le s).trans (mul_le_mul' hi (ciSup_le' hs))).trans_eq (Cardinal.mul_eq_self hk)

private theorem mxJoin {A : Type} {s t : Set A} (hs : #s ≤ 𝔠) (ht : #t ≤ 𝔠) :
    #(s ∪ t : Set A) ≤ 𝔠 :=
  ((mk_union_le s t).trans (add_le_add hs ht)).trans_eq continuum_add_self

private theorem mxInsert {A : Type} (a : A) {s : Set A} (hs : #s ≤ 𝔠) :
    #(insert a s : Set A) ≤ 𝔠 :=
  (mk_insert_le.trans (add_le_add hs (one_lt_aleph0.le.trans aleph0_le_continuum))).trans_eq
    continuum_add_self

variable {M L : Type} [LinearOrder M] [WellFoundedLT M] [IsRegularCardinalOrder M]
  [LinearOrder L] [WellFoundedLT L] [IsRegularCardinalOrder L]

set_option maxHeartbeats 800000 in
theorem matrix (hm : #M = Order.succ 𝔠) (hl : #L = Order.succ (#M))
    (F : L → M) (hf : Function.Surjective F) (C : Set (Set L)) (hC : GeneralizedClub 𝔠 C)
    (G : Set L → Set L) (hs : ∀ s : Set L, #s ≤ 𝔠 → #(G s) ≤ 𝔠) :
    ∃ x : L → M → Set L, (∀ a, Monotone (x a)) ∧ (∀ a i, x a i ∈ C) ∧
      (∀ a i, i ∈ F '' x a i) ∧ (∀ a i, a ∈ x a i) ∧
      (∀ a b, a < b → ∀ i, x a i ⊆ ⋃ j, x b j) ∧
      ∀ a i j, i < j → G (x a i) ⊆ x a j := by
  classical
  have hcm : 𝔠 ≤ #M := by rw [hm]; exact Order.le_succ 𝔠
  have hml : #M ≤ #L := by rw [hl]; exact Order.le_succ (#M)
  obtain ⟨seed, hseed⟩ := le_mk_iff_exists_set.mp (hcm.trans hml)
  have ext (s : Set L) (h : #s ≤ 𝔠) : ∃ y : C, s ⊆ y.val := by
    have heq : #(seed ∪ s : Set L) = 𝔠 :=
      le_antisymm (mxJoin hseed.le h)
        (hseed.ge.trans (mk_le_mk_of_subset Set.subset_union_left))
    obtain ⟨y, hy, hsub⟩ := hC.unbounded _ heq
    exact ⟨⟨y, hy⟩, Set.subset_union_right.trans hsub⟩
  choose r hr using hf
  let P (b : L) (v : Set.Iio b → M → C) (y : M → C) : Prop :=
    Monotone (fun i => (y i).val) ∧ (∀ i, i ∈ F '' (y i).val) ∧
    (∀ i, b ∈ (y i).val) ∧ (∀ a i, (v a i).val ⊆ ⋃ j, (y j).val) ∧
    ∀ i j, i < j → G (y i).val ⊆ (y j).val
  have step : ∀ b v, ∃ y, P b v y := by
    intro b v
    let allPrev : Set L := ⋃ a : Set.Iio b, ⋃ i : M, (v a i).val
    have hprev : #allPrev ≤ #M := by
      have hm0 := aleph0_le_continuum.trans hcm
      have hlt : #(Set.Iio b) ≤ #M :=
        Order.le_of_lt_succ ((mk_Iio_lt b ord_cardinalMk).trans_eq hl)
      exact mxUnion hm0 hlt _ (fun a => mxUnion hm0 le_rfl _
        (fun i => (hC.size _ (v a i).property).le.trans hcm))
    obtain ⟨e⟩ := (Cardinal.le_def _ _).mp hprev
    let pick : M → L := Function.extend e (fun z => z.val) (fun _ => b)
    have hpick (z : allPrev) : pick (e z) = z.val :=
      e.injective.extend_apply (fun z => z.val) (fun _ => b) z
    let Q (i : M) (w : Set.Iio i → C) (z : C) : Prop :=
      b ∈ z.val ∧ r i ∈ z.val ∧ pick i ∈ z.val ∧
        ∀ j, (w j).val ∪ G (w j).val ⊆ z.val
    have inner : ∀ i w, ∃ z, Q i w z := by
      intro i w
      let s : Set L := ⋃ j : Set.Iio i, (w j).val ∪ G (w j).val
      have hlt : #(Set.Iio i) ≤ 𝔠 :=
        Order.le_of_lt_succ ((mk_Iio_lt i ord_cardinalMk).trans_eq hm)
      have hsize : #s ≤ 𝔠 := mxUnion aleph0_le_continuum hlt _ fun j =>
        mxJoin (hC.size _ (w j).property).le (hs _ (hC.size _ (w j).property).le)
      obtain ⟨z, hz⟩ := ext _ (mxInsert b (mxInsert (r i) (mxInsert (pick i) hsize)))
      refine ⟨z, hz (Or.inl rfl), hz (Or.inr (Or.inl rfl)), hz (Or.inr (Or.inr (Or.inl rfl))), ?_⟩
      intro j p hp
      exact hz (Or.inr (Or.inr (Or.inr (Set.mem_iUnion.mpr ⟨j, hp⟩))))
    obtain ⟨y, hy⟩ := mxRec Q inner
    refine ⟨y, ?_, fun i => ⟨r i, (hy i).2.1, hr i⟩, fun i => (hy i).1, ?_, ?_⟩
    · intro i j hij
      rcases hij.eq_or_lt with rfl | h
      · exact le_rfl
      · exact Set.subset_union_left.trans ((hy j).2.2.2 ⟨i, h⟩)
    · intro a i p hp
      let z : allPrev := ⟨p, Set.mem_iUnion.mpr ⟨a, Set.mem_iUnion.mpr ⟨i, hp⟩⟩⟩
      refine Set.mem_iUnion.mpr ⟨e z, ?_⟩
      have hz := (hy (e z)).2.2.1
      rw [hpick z] at hz
      exact hz
    · intro i j h
      exact Set.subset_union_right.trans ((hy j).2.2.2 ⟨i, h⟩)
  obtain ⟨x, hx⟩ := mxRec P step
  exact ⟨fun a i => (x a i).val, fun a => (hx a).1, fun a i => (x a i).property,
    fun a => (hx a).2.1, fun a => (hx a).2.2.1,
    fun a b hab => (hx b).2.2.2.1 ⟨a, hab⟩, fun a => (hx a).2.2.2.2⟩

end Matrix
section Avoid
variable {M L : Type} [LinearOrder L]
  [LinearOrder M] [WellFoundedLT M] [IsRegularCardinalOrder M] [Nonempty M] [NoMaxOrder M]

private theorem avoidLimits (hm : ℵ₀ < #M) {S : Set M} (hs : IsCofinal S) :
    IsClub {i : M | (Iio i).Nonempty ∧ ∀ j < i, ∃ k ∈ S, j < k ∧ k < i} := by
  constructor
  · intro s hsub hne _ i hi
    obtain ⟨z, hz⟩ := hne
    obtain ⟨y, hy⟩ := (hsub hz).1
    refine ⟨⟨y, lt_of_lt_of_le hy (hi.1 hz)⟩, ?_⟩
    intro j hj
    obtain ⟨b, hb, hjb, hbi⟩ := hi.exists_between hj
    obtain ⟨k, hk, hjk, hkb⟩ := (hsub hb).2 j hjb
    exact ⟨k, hk, hjk, hkb.trans_le hbi⟩
  · have nextS (x : M) : ∃ y ∈ S, x < y := by
      obtain ⟨w, hw⟩ := exists_gt x
      obtain ⟨y, hy, hwy⟩ := hs w
      exact ⟨y, hy, hw.trans_le hwy⟩
    choose g hg using nextS
    intro z
    obtain ⟨b, hzb, hb, _⟩ := colLimit hm z g
    exact ⟨b, ⟨⟨z, hzb⟩, fun j hj => ⟨g j, (hg j).1, (hg j).2, hb j hj⟩⟩, hzb.le⟩

theorem avoid (hm : ℵ₀ < #M) (F : L → M) (a : M → Set L) (ha : StrictMono a)
    (hc : ∀ i, (Iio i).Nonempty → (∀ j < i, ∃ k < i, j < k) → a i = ⋃ j : Iio i, a j.val)
    (S : Set M)
    (ht : ∀ i ∈ S, ∀ u : ℕ → a i, ∃ j : M, j ∈ F '' a i ∧ ∀ n, F (u n) < j)
    (hb : ∀ i ∈ S, ∃ u : ℕ → a i, ∀ x ∈ a i, ∃ n, x < (u n).val)
    (hg : ∀ i ∈ S, ∀ j ∈ S, i < j → (∃ x ∈ a j, ∀ y ∈ a i, y < x) ∧
      (∃ x ∈ a j, ∀ y ∈ a i, F y < F x)) :
    ∃ U : Set M, IsClub U ∧ ∀ i ∈ U, i ∉ S := by
  by_cases hs : IsCofinal S
  · refine ⟨_, avoidLimits hm hs, ?_⟩
    rintro i ⟨hn, hl⟩ hi
    have cont := hc i hn (by
      intro j hj
      obtain ⟨k, _, hjk, hki⟩ := hl j hj
      exact ⟨k, hki, hjk⟩)
    have prev (x : a i) : ∃ k ∈ S, k < i ∧ x.val ∈ a k := by
      have hx : x.val ∈ ⋃ j : Iio i, a j.val := Set.ext_iff.mp cont x.val |>.mp x.property
      obtain ⟨j, hj⟩ := mem_iUnion.mp hx
      obtain ⟨k, hk, hjk, hki⟩ := hl j.val j.property
      exact ⟨k, hk, hki, ha.monotone hjk.le hj⟩
    obtain ⟨u, hu⟩ := hb i hi
    choose k hk hki hmem using fun n => prev (u n)
    have bump (n : ℕ) : ∃ v : a i, ∀ y ∈ a (k n), F y < F v := by
      obtain ⟨v, hv, h⟩ := (hg _ (hk n) _ hi (hki n)).2
      exact ⟨⟨v, hv⟩, h⟩
    choose v hv using bump
    obtain ⟨_, ⟨x, hx, rfl⟩, hbound⟩ := ht i hi v
    obtain ⟨j, hj, hji, hxj⟩ := prev ⟨x, hx⟩
    obtain ⟨z, hz, hmax⟩ := (hg _ hj _ hi hji).1
    obtain ⟨n, hnz⟩ := hu z hz
    have hkj : k n < j := by
      by_contra! hle
      exact (hbound n).not_ge (hv n x (ha.monotone hle hxj)).le
    exact hnz.not_ge (hmax _ (ha.monotone hkj.le (hmem n))).le
  · obtain ⟨b, hbnd⟩ := not_isCofinal_iff.mp hs
    refine ⟨Ici b, ⟨?_, ?_⟩, fun i hi h => (hbnd i h).not_ge hi⟩
    · intro s hsub hne _ i hi
      obtain ⟨z, hz⟩ := hne
      exact le_trans (hsub hz : b ≤ z) (hi.1 hz)
    · exact fun i => ⟨max b i, le_max_left _ _, le_max_right _ _⟩
end Avoid
section Nodes
variable {M L : Type} [LinearOrder M] [LinearOrder L]

def Approaches (u : ℕ → L) (b : L) : Prop :=
  (∀ n, u n < b) ∧ ∀ a < b, ∃ n, a < u n

structure Node (F : L → M) (E : L → L → M) (D : L → M → L)
    (i : M) (s : Set L) : Prop where
  traceEq : F '' s = Iio i
  enc : ∀ a ∈ s, ∀ b ∈ s, E a b < i
  dec : ∀ a ∈ s, ∀ j < i, D a j ∈ s
  lim : ∀ u : ℕ → L, (∀ n, u n ∈ s) → ∀ b, Approaches u b → b ∈ s

def BadSet (F : L → M) (E : L → L → M) (D : L → M → L) (s : Set L) : Prop :=
  ∃ b : L, (∀ u : ℕ → Iio (F b), ∃ j : Iio (F b), ∀ n, u n < j) ∧
    (∀ a ∈ s, a < b) ∧ (∃ u : ℕ → s, Approaches (fun n => (u n).val) b) ∧
    ∃ x : ℕ → Set L, Monotone x ∧ (∀ n, Node F E D (F b) (x n)) ∧ s = ⋃ n, x n
end Nodes
section Operations

private theorem opUnique {L : Type} [LinearOrder L] {u : ℕ → L} {a b : L}
    (ha : Approaches u a) (hb : Approaches u b) : a = b := by
  apply le_antisymm
  · by_contra! h
    obtain ⟨n, hn⟩ := ha.2 b h
    exact (hb.1 n).not_ge hn.le
  · by_contra! h
    obtain ⟨n, hn⟩ := hb.2 a h
    exact (ha.1 n).not_ge hn.le

theorem operations {M L : Type} [LinearOrder M] [LinearOrder L] [Nonempty L]
    (F : L → M) (hf : Function.Surjective F) (E : L → L → M) (D : L → M → L) :
    ∃ G : Set L → Set L, (∀ s : Set L, #s ≤ 𝔠 → #(G s) ≤ 𝔠) ∧
    ∀ s : Set L, (∀ a ∈ s, ∀ b ∈ s, E a b ∈ F '' G s) ∧
      (∀ a ∈ s, ∀ b ∈ s, D a (F b) ∈ G s) ∧
      (∀ u : ℕ → L, (∀ n, u n ∈ s) → ∀ b, Approaches u b → b ∈ G s) := by
  classical
  choose r hr using hf
  let p (s : Set L) (x : s × s) := r (E x.1.val x.2.val)
  let q (s : Set L) (x : s × s) := D x.1.val (F x.2.val)
  let U (s : Set L) : Set (ℕ → s) := {v | ∃ b, Approaches (fun n => (v n).val) b}
  let lim (s : Set L) (v : U s) : L := Classical.choose v.property
  refine ⟨fun s => range (p s) ∪ range (q s) ∪ range (lim s), ?_, ?_⟩
  · intro s hs
    have hp : #(s × s) ≤ 𝔠 := by
      simp only [mk_prod, lift_id]
      exact (mul_le_mul' hs hs).trans_eq (Cardinal.mul_eq_self aleph0_le_continuum)
    have hu : #(U s) ≤ 𝔠 := by
      apply (mk_set_le _).trans
      simp only [mk_arrow, lift_id, mk_nat]
      exact (power_le_power_right hs).trans_eq continuum_power_aleph0
    have join {A B : Set L} (ha : #A ≤ 𝔠) (hb : #B ≤ 𝔠) : #(A ∪ B : Set L) ≤ 𝔠 :=
      ((mk_union_le A B).trans (add_le_add ha hb)).trans_eq continuum_add_self
    exact join (join (mk_range_le.trans hp) (mk_range_le.trans hp)) (mk_range_le.trans hu)
  · intro s
    refine ⟨?_, ?_, ?_⟩
    · intro a ha b hb
      exact ⟨r (E a b), Or.inl (Or.inl ⟨(⟨a, ha⟩, ⟨b, hb⟩), rfl⟩), hr _⟩
    · intro a ha b hb
      exact Or.inl (Or.inr ⟨(⟨a, ha⟩, ⟨b, hb⟩), rfl⟩)
    · intro u hu b hb
      let v : U s := ⟨fun n => ⟨u n, hu n⟩, b, hb⟩
      have hv : Approaches u (lim s v) := Classical.choose_spec v.property
      exact Or.inr ⟨v, opUnique hv hb⟩

end Operations
section NodeUnion
variable {M L : Type} [LinearOrder M] [LinearOrder L] {F : L → M}
  {E : L → L → M} {D : L → M → L}

theorem nodeUnion {G : Set L → Set L}
    (ho : ∀ s : Set L, (∀ a ∈ s, ∀ b ∈ s, E a b ∈ F '' G s) ∧
      (∀ a ∈ s, ∀ b ∈ s, D a (F b) ∈ G s) ∧
      (∀ u : ℕ → L, (∀ n, u n ∈ s) → ∀ b, Approaches u b → b ∈ G s))
    (i : M) (hi : ∀ u : ℕ → Iio i, ∃ j : Iio i, ∀ n, u n < j)
    (x : M → Set L) (hx : Monotone x)
    (hg : ∀ j k, j < k → G (x j) ⊆ x k)
    (ht : (⋃ j : Iio i, F '' x j.val) = Iio i) :
    Node F E D i (⋃ j : Iio i, x j.val) := by
  classical
  let s := ⋃ j : Iio i, x j.val
  have traceEq : F '' s = Iio i := Set.image_iUnion.trans ht
  have sub (j : Iio i) : G (x j.val) ⊆ s := by
    obtain ⟨k, hk⟩ := hi (fun _ => j)
    exact (hg _ _ (show j.val < k.val from hk 0)).trans (Set.subset_iUnion (fun z : Iio i => x z.val) k)
  have pair (a : L) (ha : a ∈ s) (b : L) (hb : b ∈ s) :
      ∃ j : Iio i, a ∈ x j.val ∧ b ∈ x j.val := by
    obtain ⟨u, hu⟩ := Set.mem_iUnion.mp ha
    obtain ⟨v, hv⟩ := Set.mem_iUnion.mp hb
    exact ⟨⟨max u.val v.val, max_lt u.property v.property⟩,
      hx (le_max_left _ _) hu, hx (le_max_right _ _) hv⟩
  refine ⟨traceEq, ?_, ?_, ?_⟩
  · intro a ha b hb
    obtain ⟨j, hja, hjb⟩ := pair a ha b hb
    have hm : E a b ∈ F '' s := Set.image_mono (sub j) ((ho _).1 a hja b hjb)
    rw [traceEq] at hm
    exact hm
  · intro a ha m hm
    have hm' : m ∈ F '' s := by rw [traceEq]; exact hm
    obtain ⟨b, hb, rfl⟩ := hm'
    obtain ⟨j, hja, hjb⟩ := pair a ha b hb
    exact sub j ((ho _).2.1 a hja b hjb)
  · intro u hu b hb
    choose v hv using fun n => Set.mem_iUnion.mp (hu n)
    obtain ⟨j, hj⟩ := hi v
    have hju (n : ℕ) : u n ∈ x j.val :=
      hx (show (v n).val ≤ j.val from (hj n).le) (hv n)
    exact sub j ((ho _).2.2 u hju b hb)

end NodeUnion
section Props
variable {M L : Type} [LinearOrder M] [LinearOrder L]
variable {F : L → M} {E : L → L → M} {D : L → M → L}

theorem properties (inv : ∀ a b, b < a → D a (E a b) = b)
    {s : Set L} (hs : BadSet F E D s) :
    ∃ b : L, (∀ a ∈ s, a < b) ∧ (∃ u : ℕ → s, Approaches (fun n => (u n).val) b) ∧
      F '' s = Iio (F b) ∧ (∀ u : ℕ → s, ∃ j ∈ F '' s, ∀ n, F (u n) < j) ∧
      (∀ a ∈ s, ∀ c ∈ s, E a c < F b) ∧ (∀ a ∈ s, ∀ j < F b, D a j ∈ s) ∧
      ∀ a ∈ s, ∀ u : ℕ → s, ∀ c < a, Approaches (fun n => (u n).val) c → c ∈ s := by
  obtain ⟨b,hi,hb,hu,x,hx,hn,rfl⟩ := hs
  have ht : F '' (⋃ n, x n) = Iio (F b) := by
    rw [image_iUnion]
    simp only [fun n => (hn n).traceEq, iUnion_const]
  have enc (a) (ha : a ∈ ⋃ n, x n) (c) (hc : c ∈ ⋃ n, x n) : E a c < F b := by
    obtain ⟨p,hp⟩ := mem_iUnion.mp ha
    obtain ⟨q,hq⟩ := mem_iUnion.mp hc
    exact (hn (max p q)).enc a (hx (le_max_left _ _) hp) c (hx (le_max_right _ _) hq)
  refine ⟨b,hb,hu,ht,?_,enc,?_,?_⟩
  · intro u
    have h (n) : F (u n) ∈ Iio (F b) := by rw [← ht]; exact mem_image_of_mem F (u n).property
    obtain ⟨j,hj⟩ := hi (fun n => ⟨_,h n⟩)
    exact ⟨j.val, (Set.ext_iff.mp ht _).mpr j.property, hj⟩
  · intro a ha j hj
    obtain ⟨p,hp⟩ := mem_iUnion.mp ha
    exact mem_iUnion.mpr ⟨p,(hn p).dec a hp j hj⟩
  · intro a ha u c hc h
    obtain ⟨p,hp⟩ := mem_iUnion.mp ha
    refine mem_iUnion.mpr ⟨p,(hn p).lim _ (fun n => ?_) c h⟩
    have hh := (hn p).dec a hp _ (enc a (mem_iUnion.mpr ⟨p,hp⟩) _ (u n).property)
    rwa [inv _ _ ((h.1 n).trans hc)] at hh

theorem growth (inv : ∀ a b, b < a → D a (E a b) = b)
    {s t : Set L} (hs : BadSet F E D s) (ht : BadSet F E D t) (h : s < t) :
    (∃ x ∈ t, ∀ y ∈ s, y < x) ∧ (∃ x ∈ t, ∀ y ∈ s, F y < F x) := by
  obtain ⟨b,hb,⟨u,hu⟩,hs',_,_,dec,_⟩ := properties inv hs
  obtain ⟨c,hc,⟨v,hv⟩,_,_,enc,_,lim⟩ := properties inv ht
  have bc : b < c := by
    by_contra! hcb
    apply h.2
    intro y hy
    obtain ⟨n,hn⟩ := hu.2 y ((hc y hy).trans_le hcb)
    have hh := enc _ (h.1 (u n).property) y hy
    have eq : c = b := by
      apply hcb.eq_or_lt.resolve_right
      intro e
      obtain ⟨k,hk⟩ := hu.2 c e
      exact hk.not_ge (hc _ (h.1 (u k).property)).le
    rw [eq] at hh
    have mem := dec _ (u n).property _ hh
    rwa [inv _ _ hn] at mem
  obtain ⟨n,hn⟩ := hv.2 b bc
  have mem := lim _ (v n).property (fun k => ⟨_,h.1 (u k).property⟩) b hn hu
  refine ⟨⟨b,mem,hb⟩, b,mem,fun y hy => ?_⟩
  exact (Set.ext_iff.mp hs' _).mp (mem_image_of_mem F hy)
end Props
section Stationary
variable {M L : Type} [LinearOrder M] [WellFoundedLT M] [IsRegularCardinalOrder M]
  [Nonempty M] [NoMaxOrder M] [LinearOrder L] [WellFoundedLT L]
  [IsRegularCardinalOrder L] [Nonempty L] [NoMaxOrder L]

omit [NoMaxOrder M] in
set_option maxHeartbeats 800000 in
theorem meets (hm : #M = Order.succ 𝔠) (hl : #L = Order.succ (#M))
    (F : L → M) (hF : ∀ i : M, ∀ g : L → L, ∃ b : L, F b = i ∧
      (∀ a < b, g a < b) ∧ ∃ u : ℕ → L, (∀ n, u n < b) ∧ ∀ a < b, ∃ n, a < u n)
    (E : L → L → M) (D : L → M → L) (C : Set (Set L)) (hC : GeneralizedClub 𝔠 C) :
    ∃ s ∈ C, BadSet F E D s := by
  classical
  have hf : Function.Surjective F := fun i => (hF i id).imp fun _ h => h.1
  obtain ⟨G,hs,ho⟩ := operations F hf E D
  obtain ⟨x,hx,hc,ht,ha,hy,hg⟩ := matrix hm hl F hf C hC G hs
  have cm : 𝔠 < #M := by rw [hm]; exact Order.lt_succ _
  have ml : #M < #L := by rw [hl]; exact Order.lt_succ _
  have size (a i) : #(x a i) < #M := (hC.size _ (hc a i)).trans_lt cm
  let y (i : M) (a : L) := ⋃ j : Iio i, x a j.val
  let R (i : M) (a b : L) := y i a ⊆ y i b ∧ Node F E D i (y i a) ∧
    (∀ u : ℕ → Iio i, ∃ j : Iio i, ∀ n, u n < j) ∧ (Iio i).Nonempty
  have chain (f : ℕ → L) (h : StrictMono f) : ∃ i, ∀ n, R i (f n) (f (n+1)) := by
    obtain ⟨i,hsub,he,hi,hne⟩ := sync (aleph_one_le_continuum.trans_lt cm)
      (fun n => x (f n)) (fun n j => F '' x (f n) j)
      (fun n => hx _) (fun n _ _ h' => image_mono (hx _ h'))
      (fun n j => size _ _) (fun n j => mk_image_le.trans_lt (size _ _))
      (fun n => ht _) (fun n => hy _ _ (h (Nat.lt_succ_self n)))
    exact ⟨i, fun n => ⟨hsub n,nodeUnion ho i hi _ (hx _) (hg _) (he n),hi,hne⟩⟩
  have bound (a : L) : ∃ b : L, ∀ i, ∀ z ∈ x a i, z < b := by
    have small := mxUnion (aleph0_le_continuum.trans cm.le) le_rfl (x a)
      (fun i => (size a i).le)
    have hn : ¬ IsCofinal (⋃ i, x a i) := by
      intro h
      exact ml.not_ge (cof_eq_cardinalMk.symm.le.trans ((cof_le h).trans small))
    obtain ⟨b,hb⟩ := not_isCofinal_iff.mp hn
    exact ⟨b,fun i z hz => hb z (mem_iUnion.mpr ⟨i,hz⟩)⟩
  choose B hB using bound
  obtain ⟨b,f,hr,hlt,hco⟩ := path hl R chain F hF B
  let z (n : ℕ) := y (F b) (f n)
  have mono : Monotone z := monotone_nat_of_le_succ fun n => (hr n).1
  obtain ⟨j,hj⟩ := (hr 0).2.2.2
  have : Nonempty (Iio (F b)) := ⟨⟨j,hj⟩⟩
  have mem (n : ℕ) : z n ∈ C := by
    have hs' := Order.le_of_lt_succ ((mk_Iio_lt (F b) ord_cardinalMk).trans_eq hm)
    exact hC.closed (Iio (F b)) hs' (fun k => x (f n) k.val)
      (fun _ _ h => hx _ h) (fun k => hc _ _)
  have below (a) (ha' : a ∈ ⋃ n, z n) : a < b := by
    obtain ⟨n,hn⟩ := mem_iUnion.mp ha'
    obtain ⟨k,hk⟩ := mem_iUnion.mp hn
    exact (hB _ _ a hk).trans (hlt n)
  have here (n) : f n ∈ ⋃ n, z n :=
    mem_iUnion.mpr ⟨n,mem_iUnion.mpr ⟨⟨j,hj⟩,ha _ _⟩⟩
  exact ⟨_,hC.closed ℕ (by rw [mk_nat]; exact aleph0_le_continuum) z mono mem,
    b,(hr 0).2.2.1,below,⟨fun n => ⟨_,here n⟩,fun n => below _ (here n),hco⟩,
    z,mono,fun n => (hr n).2.1,rfl⟩

set_option maxHeartbeats 800000 in
theorem counter (hm : #M = Order.succ 𝔠) (hl : #L = Order.succ (#M)) :
    ¬ (type_of% @OMA.S_mo_485353.main) := by
  classical
  intro H
  have cm : 𝔠 < #M := by rw [hm]; exact Order.lt_succ _
  have om := aleph0_le_continuum.trans_lt cm
  obtain ⟨F,hF⟩ := coloring om hl
  have code (a : L) : Nonempty (Iio a ↪ M) :=
    (Cardinal.le_def _ _).mp (Order.le_of_lt_succ ((mk_Iio_lt a ord_cardinalMk).trans_eq hl))
  let e (a : L) := (code a).some
  let E (a b : L) := if h : b < a then e a ⟨b,h⟩ else F a
  let D (a : L) (i : M) := if h : ∃ b : Iio a, e a b = i then h.choose.val else a
  have inv (a b : L) (h : b < a) : D a (E a b) = b := by
    have ex : ∃ c : Iio a, e a c = E a b := ⟨⟨b,h⟩,by simp [E,h]⟩
    unfold D
    rw [dif_pos ex]
    have eq : ex.choose = (⟨b,h⟩ : Iio a) :=
      (e a).injective (ex.choose_spec.trans (by simp [E,h]))
    exact congrArg (fun z : Iio a => z.val) eq
  let A := {s : Set L | #s = 𝔠 ∧ ¬ BadSet F E D s}
  have big : Order.succ 𝔠 < #L := by rw [← hm,hl]; exact Order.lt_succ _
  refine (show (∃ C : Set (Set L), C ⊆ A ∧ GeneralizedClub 𝔠 C) → False from ?_)
    (H 𝔠 aleph0_le_continuum L big M hm A (fun _ h => h.1) ?_)
  · rintro ⟨C,sub,hC⟩
    obtain ⟨s,hs,hbad⟩ := meets hm hl F hF E D C hC
    exact (sub hs).2 hbad
  · intro a size ha hc
    let S := {i | BadSet F E D (a i)}
    have tr (i) (hi : i ∈ S) := properties inv (show BadSet F E D (a i) from hi)
    have hb (i) (hi : i ∈ S) : ∃ u : ℕ → a i, ∀ x ∈ a i, ∃ n, x < (u n).val := by
      obtain ⟨b,hb,⟨u,hu⟩,_⟩ := tr i hi
      exact ⟨u,fun x hx => hu.2 x (hb x hx)⟩
    obtain ⟨U,club,disj⟩ := avoid om F a ha hc S
      (fun i hi => (tr i hi).choose_spec.2.2.2.1) hb
      (fun i hi j hj hij => growth inv hi hj (ha hij))
    exact ⟨U,club,fun i h => ⟨size i,disj i h⟩⟩
end Stationary

theorem regularCopy {c : Cardinal.{0}} (hc : c.IsRegular) :
    IsRegularCardinalOrder c.ord.ToType := by
  constructor
  rw [Ordinal.type_toType,Ordinal.cof_toType,hc.cof_ord]

theorem noLast {c : Cardinal.{0}} (hc : c.IsRegular) : NoMaxOrder c.ord.ToType := by
  rw [← Ordinal.isSuccPrelimit_type_lt_iff,Ordinal.type_toType]
  exact (Cardinal.isSuccLimit_ord hc.aleph0_le).isSuccPrelimit

end
end MC

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_485353.main) := by
  let m : Cardinal.{0} := Order.succ 𝔠
  let l := Order.succ m
  have hm : m.IsRegular := isRegular_succ aleph0_le_continuum
  have hl : l.IsRegular := isRegular_succ hm.aleph0_le
  have : IsRegularCardinalOrder m.ord.ToType := MC.regularCopy hm
  have : IsRegularCardinalOrder l.ord.ToType := MC.regularCopy hl
  have : Nonempty m.ord.ToType := Ordinal.nonempty_toType_iff.mpr hm.ord_pos.ne'
  have : Nonempty l.ord.ToType := Ordinal.nonempty_toType_iff.mpr hl.ord_pos.ne'
  have : NoMaxOrder m.ord.ToType := MC.noLast hm
  have : NoMaxOrder l.ord.ToType := MC.noLast hl
  exact MC.counter (M := m.ord.ToType) (L := l.ord.ToType)
    (by rw [mk_toType,card_ord]) (by rw [mk_toType,card_ord,mk_toType,card_ord])
