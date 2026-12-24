import OMAStatements.S_mo_508677

/-!
# Bounding the number of branches by the size of the forcing
Source: https://mathoverflow.net/questions/508677/existence-of-kurepa-trees-in-the-generic-extension-of-size-larger-than-the-for
Credit: @Cameron-Lyons

Yes. Work below a condition forcing a counterexample, with names
b indexed by λ⁺ for distinct branches and R the relation of forcing
a node number at a given level. See the statement for the translation.
Every higher level gives a countable list of possible restrictions.
A stronger condition can decide the whole list on any specified
countable set of lower levels, since no countable sequences of
ordinals are added. Thus R satisfies Thin. These uses of forcing
semantics are outside Lean. Everything from Thin and the cardinal
and order hypotheses to the cardinal bound is proved below.

Here is the structure of the argument. Conditions increase in
strength. For a list v of rows on levels s, take the least row
consistent with the readings of b at p, with an arbitrary default
if none works. Rank p by extensions that force the use of v and
exclude this row. An infinite succession would push the least
index above every integer, contradicting closure at a common
extension. Call this ordinal rank f(p).

Fix a set U of conditions. A minimum at p in U is certified by r
if p ≤ r and f(p) is least among all conditions in U compatible
with r. Such minima can be secured by strengthening, provided
some member of U is already below us. Distinct certified values
have incompatible certificates. Rank again, this time allowing
only steps to strictly smaller certified values. This gives a
score below ω₂ by the chain condition. If p is certified and
f(p) < f(q), its score is strictly less than that of q.

Write P as an increasing union of ω₁ sets H(i) of size < λ.
Close each under small predense families of common refinements
deciding lists. Let U range over unions of selected H(i)'s.
For each i, record scores and first rows on H(i) for all U, s, v.
There are < λ profiles by the strong limit property. If there are
more than λ names, discard all profile classes of size ≤ λ at
all i. Each surviving name has another survivor matching at i.

Countable closure now gives a countable set of names and a
countable set d of indices and levels. For each selected name and
i in d there is a matching name in the set, with a disagreement
recorded on a level in d at a condition in U = ⋃ i ∈ d, H(i).
All these conditions have a common extension. At that extension
arrange one list and certify minima for the selected names.
Pick a certified minimizer p of least score, lying in some H(i)
with i in d. Its matching name has the same score and first row
at p. A common refinement in U must exclude this row for at
least one of them. That lowers the first minimum or gives the
second name a strictly smaller certified score. Both are impossible.
-/

namespace OMA.S_mo_508677

open Set Function Cardinal
open scoped Classical Cardinal Ordinal

noncomputable section

/-! ## Countably many dense requirements and small predense families -/

section

variable {P B : Type} [Preorder P]

def common (p q : P) := ∃ r, p ≤ r ∧ q ≤ r

lemma meetCountable (hc : closedP P) {A : Type} (s : Set A) (hs : s.Countable)
    (D : A → P → Prop) (density : ∀ a ∈ s, ∀ p, ∃ q ≥ p, D a q)
    (up : ∀ a ∈ s, ∀ p q, p ≤ q → D a p → D a q) (p : P) :
    ∃ q ≥ p, ∀ a ∈ s, D a q := by
  rcases s.eq_empty_or_nonempty with he|he
  · exact ⟨p,le_rfl,by simp [he]⟩
  obtain ⟨f,hf⟩ := hs.exists_surjective he
  choose step hstep hD using fun (n : ℕ) (r : P) => density (f n) (f n).property r
  let run : ℕ → P := Nat.rec p step
  obtain ⟨q,hq⟩ := hc run (fun n => hstep n (run n))
  refine ⟨q,hq 0,?_⟩
  intro a ha
  obtain ⟨n,hn⟩ := hf ⟨a,ha⟩
  have e : (f n).val = a := congrArg Subtype.val hn
  rw [← e]
  exact up _ (f n).property _ _ (hq (n+1)) (hD n (run n))

lemma getMin {A : Type} {Z : Type 1} [LinearOrder Z] [WellFoundedLT Z]
    (f : A → Z) (s : Set A) (hs : s.Nonempty) :
    ∃ a ∈ s, ∀ b ∈ s, f a ≤ f b := by
  obtain ⟨a,ha,e⟩ := wellFounded_lt.min_mem _ (hs.image f)
  refine ⟨a,ha,?_⟩
  intro b hb
  rw [e]
  exact le_of_not_gt (wellFounded_lt.not_lt_min _ (mem_image_of_mem f hb))

def smallPack (D : Set P) (A : Set P) :=
  A ⊆ D ∧ #A ≤ ℵ₁ ∧ ∀ p ∈ D, ∃ q ∈ A, common p q

lemma packExists (cc : chainBound P) (D : Set P) : ∃ A, smallPack D A := by
  let S := {A : Set P | A ⊆ D ∧ ∀ p ∈ A, ∀ q ∈ A, common p q → p = q}
  have hu : ∀ c ⊆ S, IsChain (· ⊆ ·) c → c.Nonempty → ∃ ub ∈ S, ∀ s ∈ c, s ⊆ ub := by
    intro c hs hch _
    refine ⟨⋃₀ c,⟨sUnion_subset (fun t ht => (hs ht).1),?_⟩,fun t ht => subset_sUnion_of_mem ht⟩
    intro p hp q hq e
    obtain ⟨s,hsc,hps⟩ := mem_sUnion.1 hp
    obtain ⟨t,htc,hqt⟩ := mem_sUnion.1 hq
    rcases hch.total hsc htc with h|h
    · exact (hs htc).2 _ (h hps) _ hqt e
    · exact (hs hsc).2 _ hps _ (h hqt) e
  obtain ⟨A,_,hA⟩ := zorn_subset_nonempty S hu ∅ (by simp [S])
  refine ⟨A,hA.1.1,cc _ (fun p hp q hq r a b => hA.1.2 _ hp _ hq ⟨r,a,b⟩),?_⟩
  intro p hp
  by_contra! bad
  have hi : insert p A ∈ S := by
    refine ⟨insert_subset hp hA.1.1,?_⟩
    rintro x (rfl|hx) y (hy|hy) h
    · exact hy.symm
    · exact (bad _ hy h).elim
    · subst y
      exact (bad _ hx (by obtain ⟨r,a,b⟩ := h; exact ⟨r,b,a⟩)).elim
    · exact hA.1.2 x hx y hy h
  exact bad p (hA.2 hi (subset_insert p A) (mem_insert _ _)) ⟨p,le_rfl,le_rfl⟩

end

/-! ## Ranks for excluding the least remaining row -/

section

variable {P B : Type} [Preorder P]
variable {R : Reading P B} {s : Set I} {v : Table} {p q : P} {b : B}

lemma matchesRow.down (h : Thin R) {n : ℕ} (e : matchesRow R s v q b n) (a : p ≤ q) :
    matchesRow R s v p b n := fun i hi k hv => e i hi k (h.persist a hv)

lemma listsAt.up (e : listsAt R s v p) (a : p ≤ q) : listsAt R s v q :=
  fun _ le => e _ (a.trans le)

def firstRow (R : Reading P B) (s : Set I) (v : Table) (b : B) (p : P) : ℕ :=
  if h : ∃ n, matchesRow R s v p b n then Nat.find h else 0

omit [Preorder P] in
lemma firstRow_spec (a : ∃ n, matchesRow R s v p b n) :
    matchesRow R s v p b (firstRow R s v b p) := by
  rw [firstRow,dif_pos a]
  exact Nat.find_spec a

omit [Preorder P] in
lemma firstRow_min {n} (a : matchesRow R s v p b n) : firstRow R s v b p ≤ n := by
  rw [firstRow,dif_pos (show ∃ n, matchesRow R s v p b n from ⟨n,a⟩)]
  exact Nat.find_min' _ a

def reject (R : Reading P B) (s : Set I) (v : Table) (b : B) (q p : P) :=
  p ≤ q ∧ listsAt R s v q ∧ ¬ matchesRow R s v q b (firstRow R s v b p)

lemma reject.more (h : Thin R) (e : reject R s v b q p) :
    firstRow R s v b p < firstRow R s v b q := by
  have a := firstRow_spec (e.2.1 q le_rfl b)
  refine lt_of_le_of_ne (firstRow_min (a.down h e.1)) ?_
  intro he
  exact e.2.2 (he.symm ▸ a)

lemma rankExists (hc : closedP P) (h : Thin R) (s : Set I) (v : Table) (b : B) :
    ∃ f : P → Ordinal.{0}, ∀ p q, reject R s v b q p → f q < f p := by
  have wf : WellFounded (reject R s v b) := by
    rw [wellFounded_iff_isEmpty_descending_chain]
    constructor
    rintro ⟨a,ha⟩
    obtain ⟨r,hr⟩ := hc a fun n => (ha n).1
    obtain ⟨n,hn⟩ := (ha 0).2.1 r (hr 1) b
    have big : ∀ m, m ≤ firstRow R s v b (a m) := by
      intro m
      induction m with
      | zero => exact Nat.zero_le _
      | succ m ih => exact Nat.succ_le_of_lt (lt_of_le_of_lt ih ((ha m).more h))
    exact (Nat.not_succ_le_self n) ((big (n+1)).trans (firstRow_min (hn.down h (hr _))))
  let : IsWellFounded P (reject R s v b) := ⟨wf⟩
  exact ⟨IsWellFounded.rank (reject R s v b),fun _ _ he => IsWellFounded.rank_lt_of_rel he⟩

end

/-! ## Simultaneous certificates of local minima -/

section

variable {P B : Type} [Preorder P]

abbrev Ord := Ordinal.{0}

def finalFor (U : Set P) (f : P → Ord) (r p : P) :=
  p ∈ U ∧ p ≤ r ∧ ∀ q ∈ U, common q r → f p ≤ f q

lemma finalFor.up {U : Set P} {f : P → Ord} {r p t : P}
    (a : finalFor U f r p) (e : r ≤ t) : finalFor U f t p := by
  refine ⟨a.1,a.2.1.trans e,?_⟩
  rintro q hq ⟨u,hu,htu⟩
  exact a.2.2 q hq ⟨u,hu,e.trans htu⟩

lemma finalFor.eq {U : Set P} {f : P → Ord} {r p t q : P}
    (a : finalFor U f r p) (b : finalFor U f t q) (e : common r t) : f p = f q := by
  obtain ⟨u,h,k⟩ := e
  exact le_antisymm (a.2.2 q b.1 ⟨u,b.2.1.trans k,h⟩)
    (b.2.2 p a.1 ⟨u,a.2.1.trans h,k⟩)

lemma settle (hc : closedP P) (U : Set P) (A : Set B) (ha : A.Countable)
    (f : B → P → Ord) {x r : P} (hx : x ∈ U) (hxr : x ≤ r) :
    ∃ t ≥ r, ∀ b ∈ A, ∃ p, finalFor U (f b) t p := by
  let D := fun b (t : P) => ¬ common x t ∨ ∃ p, finalFor U (f b) t p
  have dense : ∀ b ∈ A, ∀ t, ∃ u ≥ t, D b u := by
    intro b _ t
    by_cases he : common x t
    · obtain ⟨p,⟨hp,w,hw,ht⟩,hmin⟩ := getMin (f b) {y ∈ U | common y t} ⟨x,hx,he⟩
      refine ⟨w,ht,Or.inr ⟨p,hp,hw,?_⟩⟩
      rintro q hq ⟨z,hz,hwz⟩
      exact hmin _ ⟨hq,z,hz,ht.trans hwz⟩
    · exact ⟨t,le_rfl,Or.inl he⟩
  have up : ∀ b ∈ A, ∀ t u, t ≤ u → D b t → D b u := by
    rintro b _ t u e (a|⟨p,a⟩)
    · left
      rintro ⟨w,hw,hu⟩
      exact a ⟨w,hw,e.trans hu⟩
    · exact Or.inr ⟨p,a.up e⟩
  obtain ⟨t,ht,h⟩ := meetCountable hc A ha D dense up r
  exact ⟨t,ht,fun b hb => (h b hb).resolve_left (not_not.mpr ⟨t,hxr.trans ht,le_rfl⟩)⟩

end

/-! ## Compressing certified values into the second uncountable ordinal -/

section

variable {P B : Type} [Preorder P]

abbrev Scale := (Order.succ (ℵ₁ : Cardinal.{0})).ord.ToType

def cuts (U : Set P) (f : P → Ord) (p q : P) :=
  (∃ r, finalFor U f r p) ∧ f p < f q

lemma calibrate (cc : chainBound P) (U : Set P) (f : P → Ord) :
    ∃ g : P → Scale, ∀ p q, cuts U f p q → g p < g q := by
  have wf : WellFounded (cuts U f) :=
    (wellFounded_lt.onFun (f := f)).mono fun _ _ h => h.2
  let : IsWellFounded P (cuts U f) := ⟨wf⟩
  let g := IsWellFounded.rank (cuts U f)
  have same : ∀ p q, f p = f q → g p = g q := by
    intro p q he
    suffices ∀ x y, f x = f y → g x ≤ g y from
      le_antisymm (this p q he) (this q p he.symm)
    intro x y h
    unfold g
    rw [IsWellFounded.rank_eq]
    apply Ordinal.iSup_le
    rintro ⟨a,ha⟩
    exact Order.succ_le_iff.mpr (IsWellFounded.rank_lt_of_rel
      (show cuts U f a y from ⟨ha.1,ha.2.trans_eq h⟩))
  have rep : ∀ p, ∀ o < g p, ∃ x r, finalFor U f r x ∧ g x = o := by
    intro p
    induction p using wf.induction with
    | h p ih =>
      intro o ho
      unfold g at ho
      rw [IsWellFounded.rank_eq,Ordinal.lt_iSup_iff] at ho
      obtain ⟨⟨q,hq⟩,h⟩ := ho
      rcases (Order.lt_succ_iff.1 h : o ≤ g q).eq_or_lt with e|e
      · obtain ⟨r,hr⟩ := hq.1
        exact ⟨q,r,hr,e.symm⟩
      · exact ih q hq o e
  have small : ∀ p, g p < (Order.succ (ℵ₁ : Cardinal.{0})).ord := by
    intro p
    choose x r hx hr using fun i : (g p).ToType => rep p _ (Ordinal.typein_lt_self i)
    have sep : ∀ i j, common (r i) (r j) → i = j := by
      intro i j e
      apply (Ordinal.typein (· < ·)).injective
      exact (hr i).symm.trans ((same _ _ ((hx i).eq (hx j) e)).trans (hr j))
    rw [lt_ord,Order.lt_succ_iff,← Cardinal.mk_toType]
    rw [← mk_range_eq r (show Injective r from fun i j he => sep i j ⟨r j,he.le,le_rfl⟩)]
    apply cc
    rintro _ ⟨i,rfl⟩ _ ⟨j,rfl⟩ t a b
    exact congrArg r (sep i j ⟨t,a,b⟩)
  refine ⟨fun p => Ordinal.ToType.mk ⟨g p,small p⟩,?_⟩
  intro p q h
  exact Ordinal.ToType.mk.strictMono (show g p < g q from IsWellFounded.rank_lt_of_rel h)

end

/-! ## Counting possible profiles -/

section

lemma indexSize : #I = ℵ₁ := by
  rw [I, mk_toType,Ordinal.card_omega]

lemma indexBound : (ℵ₁ : Cardinal.{0}) < target := by
  exact aleph_lt_aleph.mpr (Ordinal.one_lt_omega0.trans Ordinal.omega0_lt_omega_one)

lemma natBound : (ℵ₀ : Cardinal.{0}) < target := aleph0_lt_aleph_one.trans indexBound

variable {A Z : Type} {k : Cardinal.{0}}

lemma prodBound (hk : ℵ₀ ≤ k) (a : #A ≤ k) (b : #Z ≤ k) : #(A × Z) ≤ k := by
  rw [mk_prod,lift_id,lift_id]
  exact (mul_le_mul' a b).trans (mul_eq_self hk).le

lemma unionBound (hk : ℵ₀ ≤ k) {s t : Set A} (a : #s ≤ k) (b : #t ≤ k) :
    #(s ∪ t : Set A) ≤ k :=
  (mk_union_le s t).trans ((add_le_add a b).trans (add_eq_self hk).le)

lemma familyBound (hk : ℵ₀ ≤ k) {s : Z → Set A} (a : #Z ≤ k) (b : ∀ i, #(s i) ≤ k) :
    #(⋃ i, s i) ≤ k :=
  (mk_iUnion_le s).trans ((mul_le_mul' a (ciSup_le' b)).trans (mul_eq_self hk).le)

lemma prodSmall (a : #A < target) (b : #Z < target) : #(A × Z) < target := by
  rw [mk_prod,lift_id,lift_id]
  exact mul_lt_of_lt natBound.le a b

lemma arrowSmall (h : IsStrongLimit target) (a : #A < target) (b : #Z < target) :
    #(A → Z) < target := by
  rw [mk_arrow,lift_id,lift_id]
  apply lt_of_le_of_lt (power_le_power_right (cantor #Z).le)
  rw [← power_mul]
  exact h.isStrongPrelimit (mul_lt_of_lt natBound.le b a)

abbrev Profiles (A : Type) := Set I → Set I → Table → A → Scale × ℕ

lemma profileSize (h : IsStrongLimit target) (a : #A < target) : #(Profiles A) < target := by
  have hi : #I < target := indexSize.trans_lt indexBound
  have hs : #(Set I) < target := by rw [mk_set]; exact h.isStrongPrelimit hi
  have hn : #ℕ < target := mk_nat.trans_lt natBound
  have ht : #Table < target := arrowSmall h hn (arrowSmall h hi hn)
  have he : #Scale < target := by
    rw [Scale,mk_toType,card_ord]
    exact (Order.succ_le_iff.mpr (cantor _)).trans_lt (h.isStrongPrelimit indexBound)
  exact arrowSmall h hs (arrowSmall h hs (arrowSmall h ht (arrowSmall h a (prodSmall he hn))))

end

/-! ## An increasing cover by small sets -/

section

variable {P : Type}

lemma rawBands (h : #P ≤ target) : ∃ D : I → Set P, Monotone D ∧
    (∀ i, #(D i) < target) ∧ ∀ p, ∃ i, p ∈ D i := by
  obtain ⟨e⟩ := (Cardinal.le_def P target.ord.ToType).mp
    (by rw [mk_toType,card_ord]; exact h)
  let a (p : P) := Ordinal.ToType.mk.symm (e p)
  let u (i : I) := Ordinal.ToType.mk.symm i
  let d (i : I) : Ord := ω_ (u i).val
  let D (i : I) := {p | (a p).val < d i}
  have inj : Injective a := Ordinal.ToType.mk.symm.injective.comp e.injective
  refine ⟨D,?_,?_,?_⟩
  · intro i j hij p hp
    change (a p).val < ω_ (u i).val at hp
    change (a p).val < ω_ (u j).val
    exact lt_of_lt_of_le hp (Ordinal.isNormal_omega.monotone
      (show (u i).val ≤ (u j).val from Ordinal.ToType.mk.symm.monotone hij))
  · intro i
    let f : D i → (d i).ToType := fun p => Ordinal.ToType.mk ⟨(a p.val).val,p.property⟩
    have fi : Injective f := by
      intro p q he
      have hh : (⟨(a p.val).val,p.property⟩ : Iio (d i)) = ⟨(a q.val).val,q.property⟩ :=
        Ordinal.ToType.mk.injective he
      exact Subtype.ext (inj (Subtype.ext (congrArg (fun z : Iio (d i) => z.val) hh)))
    apply lt_of_le_of_lt (mk_le_of_injective fi)
    rw [mk_toType]
    change (ω_ (u i).val).card < target
    rw [Ordinal.card_omega]
    exact aleph_lt_aleph.mpr (u i).property
  · intro p
    have hl : Order.IsSuccLimit (ω₁ : Ord) := by
      rw [← ord_aleph]
      exact isSuccLimit_ord aleph0_lt_aleph_one.le
    have hp := (a p).property
    change (a p).val < target.ord at hp
    change (a p).val < (ℵ_ (ω₁ : Ord)).ord at hp
    rw [ord_aleph,Ordinal.isNormal_omega.apply_of_isSuccLimit hl,Ordinal.lt_iSup_iff] at hp
    obtain ⟨j,hj⟩ := hp
    refine ⟨Ordinal.ToType.mk j,?_⟩
    change (a p).val < ω_ (Ordinal.ToType.mk.symm (Ordinal.ToType.mk j)).val
    simpa using hj

end

/-! ## Closing the pieces under predense families -/

section

variable {P : Type}

abbrev Packs (P : Type) := P → P → Set I → Set P

def enlarge (W : Packs P) (D : Set P) :=
  D ∪ ⋃ j : D × D × Set I, W j.1.val j.2.1.val j.2.2

lemma enlarge_mono (W : Packs P) : Monotone (enlarge W) := by
  intro D E he p hp
  rcases hp with hp|hp
  · exact Or.inl (he hp)
  · obtain ⟨⟨x,y,s⟩,h⟩ := mem_iUnion.1 hp
    exact Or.inr (mem_iUnion.2 ⟨(⟨x,he x.property⟩,⟨y,he y.property⟩,s),h⟩)

def grow (W : Packs P) (D : Set P) : ℕ → Set P := Nat.rec D (fun _ a => enlarge W a)
def enlargeAll (W : Packs P) (D : Set P) := ⋃ n, grow W D n

lemma grow_inc (W : Packs P) (D : Set P) : Monotone (grow W D) :=
  monotone_nat_of_le_succ fun _ _ h => Or.inl h

lemma enlargeAll_inc (W : Packs P) : Monotone (enlargeAll W) := by
  intro D E h
  apply iUnion_mono
  intro n
  induction n with
  | zero => exact h
  | succ _ ih => exact enlarge_mono W ih

lemma enlargeAll_pack (W : Packs P) {D : Set P} {p q}
    (hp : p ∈ enlargeAll W D) (hq : q ∈ enlargeAll W D) (s) :
    W p q s ⊆ enlargeAll W D := by
  obtain ⟨n,hn⟩ := mem_iUnion.1 hp
  obtain ⟨m,hm⟩ := mem_iUnion.1 hq
  let k := max n m
  have a : p ∈ grow W D k := grow_inc W D (le_max_left n m) hn
  have b : q ∈ grow W D k := grow_inc W D (le_max_right n m) hm
  intro x hx
  apply mem_iUnion.mpr
  exact ⟨k+1,Or.inr (mem_iUnion.2 ⟨(⟨p,a⟩,⟨q,b⟩,s),hx⟩)⟩

lemma enlargeAll_small (lim : IsStrongLimit target) {W : Packs P}
    (hw : ∀ p q s, #(W p q s) ≤ ℵ₁) {D : Set P} (hd : #D < target) :
    #(enlargeAll W D) < target := by
  let k := max #D (2 ^ (ℵ₁ : Cardinal.{0}))
  have hi : ℵ₁ ≤ k := (cantor _).le.trans (le_max_right _ _)
  have hk : ℵ₀ ≤ k := aleph0_lt_aleph_one.le.trans hi
  have small : k < target := max_lt hd (lim.isStrongPrelimit indexBound)
  have growSize : ∀ n, #(grow W D n) ≤ k := by
    intro n
    induction n with
    | zero => exact le_max_left _ _
    | succ n ih =>
      have hs : #(Set I) ≤ k := by
        rw [mk_set,indexSize]
        exact le_max_right _ _
      change #(enlarge W (grow W D n)) ≤ k
      exact unionBound hk ih (familyBound hk (prodBound hk ih (prodBound hk ih hs))
        (fun j => (hw _ _ _).trans hi))
  exact lt_of_le_of_lt (familyBound hk (mk_nat.trans_le hk) growSize) small

end

/-! ## Common refinements that decide lists -/

section

variable {P B : Type} [Preorder P]

def pick (H : I → Set P) (d : Set I) := ⋃ i ∈ d, H i

omit [Preorder P] in
lemma mem_pick {H : I → Set P} {d p} : p ∈ pick H d ↔ ∃ i ∈ d, p ∈ H i := by
  simp [pick]

structure Ladder (R : Reading P B) (H : I → Set P) : Prop where
  small : ∀ i, #(H i) < target
  covers : ∀ p, ∃ i, p ∈ H i
  refine : ∀ {d p q r}, p ∈ pick H d → q ∈ pick H d → p ≤ r → q ≤ r →
    ∀ s : Set I, s.Countable → ∃ x ∈ pick H d, p ≤ x ∧ q ≤ x ∧ common x r ∧ ∃ v, listsAt R s v x

lemma ladderExists (lim : IsStrongLimit target) (size : #P ≤ target)
    (cc : chainBound P) {R : Reading P B} (h : Thin R) :
    ∃ H, Ladder R H := by
  let F := fun p q s => {x : P | p ≤ x ∧ q ≤ x ∧ ∃ v, listsAt R s v x}
  choose W hw using fun p q s => packExists cc (F p q s)
  obtain ⟨D,hd,hs,he⟩ := rawBands size
  let H := fun i => enlargeAll W (D i)
  have inc : Monotone H := (enlargeAll_inc W).comp hd
  refine ⟨H,fun i => enlargeAll_small lim (fun p q s => (hw p q s).2.1) (hs i),?_,?_⟩
  · intro p
    obtain ⟨i,hi⟩ := he p
    exact ⟨i,mem_iUnion.2 ⟨0,hi⟩⟩
  · intro d p q r hp hq pr qr s cs
    obtain ⟨y,ry,v,hv⟩ := h.thin s cs r
    obtain ⟨x,hx,z,yz,xz⟩ := (hw p q s).2.2 y ⟨pr.trans ry,qr.trans ry,v,hv⟩
    obtain ⟨px,qx,hv'⟩ := (hw p q s).1 hx
    refine ⟨x,?_,px,qx,⟨z,xz,ry.trans yz⟩,hv'⟩
    obtain ⟨i,hi,pi⟩ := mem_pick.mp hp
    obtain ⟨j,hj,qj⟩ := mem_pick.mp hq
    rcases le_total i j with a|a
    · exact mem_pick.mpr ⟨j,hj,enlargeAll_pack W (inc a pi) qj s hx⟩
    · exact mem_pick.mpr ⟨i,hi,enlargeAll_pack W pi (inc a qj) s hx⟩

end

/-! ## Discarding all small classes at once -/

section

variable {B : Type}

lemma outside {A : Set B} (h : target < #B) (ha : #A ≤ target) : ∃ b, b ∉ A := by
  by_contra! bad
  have e : (univ : Set B) ⊆ A := fun b _ => bad b
  exact h.not_ge ((mk_univ.symm.trans_le (mk_le_mk_of_subset e)).trans ha)

lemma peers {Y : I → Type} (h : target < #B) (sizes : ∀ i, #(Y i) ≤ target)
    (f : ∀ i, B → Y i) :
    ∃ K : Set B, K.Nonempty ∧ ∀ b ∈ K, ∀ i, ∃ c ∈ K, b ≠ c ∧ f i b = f i c := by
  let fiber := fun i (y : Y i) => {b | f i b = y}
  let drop := fun i (y : Y i) => if #(fiber i y) ≤ target then fiber i y else ∅
  let A := ⋃ i, ⋃ y : Y i, drop i y
  have small : #A ≤ target := by
    refine familyBound natBound.le (indexSize.trans_le indexBound.le) fun i =>
      familyBound natBound.le (sizes i) ?_
    intro y
    dsimp only [drop]
    split
    · assumption
    · simp
  refine ⟨Aᶜ,outside h small,?_⟩
  intro b hb i
  change b ∉ A at hb
  have large : ¬ #(fiber i (f i b)) ≤ target := by
    intro hl
    apply hb
    refine mem_iUnion.2 ⟨i,mem_iUnion.2 ⟨f i b,?_⟩⟩
    simp only [drop,if_pos hl]
    exact rfl
  by_contra! no
  have sub : fiber i (f i b) ⊆ A ∪ {b} := by
    intro c hc
    by_cases ha : c ∈ A
    · exact Or.inl ha
    · exact Or.inr (by
        change c = b
        by_contra he
        exact no c ha (Ne.symm he) (Eq.symm hc))
  apply large
  exact (mk_le_mk_of_subset sub).trans (unionBound natBound.le small
    (by rw [mk_singleton]; exact one_le_aleph0.trans natBound.le))

end

/-! ## Matching scores and first rows -/

section

variable {P B : Type} [Preorder P]

abbrev Values (P B : Type) (Z : Type*) := Set I → Set I → Table → B → P → Z

structure Data (R : Reading P B) (H : I → Set P)
    (f : Values P B Ord) (g : Values P B Scale) (K : Set B) : Prop where
  drops : ∀ d s v b p q, reject R s v b q p → f d s v b q < f d s v b p
  compare : ∀ d s v b p q, cuts (pick H d) (f d s v b) p q → g d s v b p < g d s v b q
  start : K.Nonempty
  pair : ∀ b ∈ K, ∀ i, ∃ c ∈ K, b ≠ c ∧ ∀ d s v, ∀ p ∈ H i,
    g d s v b p = g d s v c p ∧ firstRow R s v b p = firstRow R s v c p

lemma dataExists (lim : IsStrongLimit target) (hc : closedP P) (cc : chainBound P)
    {R : Reading P B} (h : Thin R) {H} (hH : Ladder R H) (size : target < #B) :
    ∃ f g K, Data R H f g K := by
  choose raw hd using rankExists hc h
  let f : Values P B Ord := fun _ => raw
  choose g hg using fun d s v b => calibrate cc (pick H d) (f d s v b)
  let color : ∀ i, B → Profiles (H i) :=
    fun _ b d s v p => (g d s v b p.val,firstRow R s v b p.val)
  obtain ⟨K,hK,hp⟩ := peers size (fun i => (profileSize lim (hH.small i)).le) color
  refine ⟨f,g,K,fun _ => hd,hg,hK,?_⟩
  intro b hb i
  obtain ⟨c,hc,ne,e⟩ := hp b hb i
  refine ⟨c,hc,ne,?_⟩
  intro d s v p hpi
  have he := congrFun (congrFun (congrFun (congrFun e d) s) v) ⟨p,hpi⟩
  exact Prod.mk.inj he

end

/-! ## Recording disagreements -/

section

variable {P B : Type} [Preorder P]
variable {R : Reading P B} {H : I → Set P} {f : Values P B Ord}
    {g : Values P B Scale} {K : Set B}

def twin (R : Reading P B) (H : I → Set P) (g : Values P B Scale) (b : B) (i : I) (c : B) :=
  ∀ d s v, ∀ p ∈ H i, g d s v b p = g d s v c p ∧ firstRow R s v b p = firstRow R s v c p

def apart (R : Reading P B) (b c : B) (i : I) (x : P) :=
  ∃ k l, R x b i k ∧ R x c i l ∧ k ≠ l

structure Stage (P : Type) (K : Set B) where
  p : P
  A : Set B
  sub : A ⊆ K
  few : A.Countable
  d : Set I
  small : d.Countable

def active (R : Reading P B) (H : I → Set P) (g : Values P B Scale)
    (a z : Stage P K) :=
  a.p ≤ z.p ∧ a.A ⊆ z.A ∧ a.d ⊆ z.d ∧ z.p ∈ pick H z.d ∧
    ∀ b ∈ a.A, ∀ i ∈ a.d, ∃ c ∈ z.A, twin R H g b i c ∧ ∃ j ∈ z.d, apart R b c j z.p

lemma advance (hc : closedP P) (h : Thin R) (hH : Ladder R H) (t : Data R H f g K)
    (a : Stage P K) : ∃ z, active R H g a z := by
  let J := a.A ×ˢ a.d
  let : Countable J := (a.few.prod a.small).to_subtype
  choose c hcK ne ht using fun z : J => t.pair z.val.1 (a.sub z.property.1) z.val.2
  let D := fun (z : J) (q : P) => ∃ j, apart R z.val.1 (c z) j q
  have density : ∀ z ∈ (univ : Set J), ∀ p, ∃ q ≥ p, D z q :=
    fun z _ p => h.different _ _ (ne z) p
  have up : ∀ z ∈ (univ : Set J), ∀ p q, p ≤ q → D z p → D z q := by
    rintro z _ p q e ⟨j,k,l,a₁,a₂,a₃⟩
    exact ⟨j,k,l,h.persist e a₁,h.persist e a₂,a₃⟩
  obtain ⟨q,hq,hq'⟩ := meetCountable hc univ (countable_univ) D density up a.p
  choose j hj using fun z => hq' z (mem_univ z)
  obtain ⟨u,hu⟩ := hH.covers q
  let A := a.A ∪ range c
  let d := insert u (a.d ∪ range j)
  have sub : A ⊆ K := union_subset a.sub (range_subset_iff.2 hcK)
  let z : Stage P K := ⟨q,A,sub,a.few.union (countable_range _),d,
    (a.small.union (countable_range _)).insert u⟩
  refine ⟨z,hq,subset_union_left,fun _ hi => Or.inr (Or.inl hi),
    mem_pick.mpr ⟨u,mem_insert _ _,hu⟩,?_⟩
  intro b hb i hi
  let w : J := ⟨(b,i),hb,hi⟩
  exact ⟨c w,Or.inr (mem_range_self w),ht w,j w,Or.inr (Or.inr (mem_range_self w)),hj w⟩

end

/-! ## A simultaneous countable record -/

section

variable {P B : Type} [Preorder P]
variable {R : Reading P B} {H : I → Set P} {f : Values P B Ord}
    {g : Values P B Scale} {K : Set B}

structure Record (R : Reading P B) (H : I → Set P) (g : Values P B Scale) where
  A : Set B
  d : Set I
  r : P
  few : A.Countable
  small : d.Countable
  first : A.Nonempty
  base : ∃ p ∈ pick H d, p ≤ r
  test : ∀ b ∈ A, ∀ i ∈ d, ∃ c ∈ A, twin R H g b i c ∧
    ∃ u ∈ pick H d, u ≤ r ∧ ∃ j ∈ d, apart R b c j u

lemma recordExists [Nonempty P] (hc : closedP P) (h : Thin R)
    (hH : Ladder R H) (t : Data R H f g K) : Nonempty (Record R H g) := by
  obtain ⟨b,hb⟩ := t.start
  obtain ⟨p⟩ := ‹Nonempty P›
  choose next hnext using advance hc h hH t
  let start : Stage P K := ⟨p,{b},singleton_subset_iff.2 hb,countable_singleton _,∅,countable_empty⟩
  let a : ℕ → Stage P K := Nat.rec start (fun _ => next)
  have go : ∀ n, active R H g (a n) (a (n+1)) := fun _ => hnext _
  have ma : Monotone fun n => (a n).A := monotone_nat_of_le_succ fun n => (go n).2.1
  have md : Monotone fun n => (a n).d := monotone_nat_of_le_succ fun n => (go n).2.2.1
  let A := ⋃ n, (a n).A
  let d := ⋃ n, (a n).d
  have sub : ∀ n, (a n).d ⊆ d := fun n => subset_iUnion (fun j => (a j).d) n
  have inc : ∀ n, (a (n+1)).p ∈ pick H d := by
    intro n
    obtain ⟨i,hi,hp⟩ := mem_pick.mp (go n).2.2.2.1
    exact mem_pick.mpr ⟨i,sub (n+1) hi,hp⟩
  obtain ⟨r,hr⟩ := hc (fun n => (a n).p) (fun n => (go n).1)
  refine ⟨A,d,r,countable_iUnion (fun n => (a n).few),countable_iUnion (fun n => (a n).small),
    ⟨b,mem_iUnion.2 ⟨0,mem_singleton _⟩⟩,⟨_,inc 0,hr 1⟩,?_⟩
  intro x hx i hi
  obtain ⟨n,hn⟩ := mem_iUnion.1 hx
  obtain ⟨m,hm⟩ := mem_iUnion.1 hi
  let k := max n m
  obtain ⟨c,hc',tw,j,hj,ap⟩ := (go k).2.2.2.2 x (ma (le_max_left n m) hn)
    i (md (le_max_right n m) hm)
  exact ⟨c,mem_iUnion.2 ⟨k+1,hc'⟩,tw,_,inc k,hr (k+1),j,sub (k+1) hj,ap⟩

end

/-! ## A pair cannot share the least certified score -/

section

variable {P B : Type} [Preorder P]
variable {R : Reading P B} {H : I → Set P} {f : Values P B Ord}
    {g : Values P B Scale} {K : Set B}

lemma minScale {A : Type} [Nonempty A] (u : A → Scale) : ∃ a, ∀ b, u a ≤ u b := by
  obtain ⟨a,_,ha⟩ := getMin (fun a => (Ordinal.ToType.mk.symm (u a)).val) univ univ_nonempty
  refine ⟨a,fun b => ?_⟩
  exact (Ordinal.ToType.mk.symm.le_iff_le).mp (ha b (mem_univ _))

lemma incompatible (hc : closedP P) (h : Thin R) (hH : Ladder R H)
    (t : Data R H f g K) (w : Record R H g) : False := by
  let U := pick H w.d
  obtain ⟨x,hx,xr⟩ := w.base
  obtain ⟨a,ha,_,_,⟨r,ar,wr⟩,v,hv⟩ := hH.refine hx hx xr xr w.d w.small
  let F := f w.d w.d v
  let G := g w.d w.d v
  obtain ⟨z,rz,hz⟩ := settle hc U w.A w.few F ha ar
  choose p hp using fun b : w.A => hz b.val b.property
  let : Nonempty w.A := w.first.to_subtype
  obtain ⟨b,hmin⟩ := minScale (fun b : w.A => G b.val (p b))
  obtain ⟨i,hi,hpi⟩ := mem_pick.mp (hp b).1
  obtain ⟨c,hc',he,u,hu,ur,j,hj,k,l,hk,hl,ne⟩ := w.test b b.property i hi
  let y : w.A := ⟨c,hc'⟩
  obtain ⟨eg,en⟩ := he w.d w.d v _ hpi
  obtain ⟨m,hm,pm,am,⟨r',mr,zr'⟩,_⟩ :=
    hH.refine (hp b).1 ha (hp b).2.1 (ar.trans rz) w.d w.small
  obtain ⟨q,hq,mq,uq,qz',_⟩ :=
    hH.refine hm hu mr (ur.trans (wr.trans (rz.trans zr'))) w.d w.small
  have qz : common q z := by
    obtain ⟨s,qs,rs⟩ := qz'
    exact ⟨s,qs,zr'.trans rs⟩
  have atq : listsAt R w.d v q := hv.up (am.trans mq)
  have pq : p b ≤ q := pm.trans mq
  have ok : matchesRow R w.d v q b.val (firstRow R w.d v b.val (p b)) := by
    by_contra e
    exact ((hp b).2.2 q hq qz).not_gt (t.drops _ _ _ _ _ _ ⟨pq,atq,e⟩)
  have no : ¬ matchesRow R w.d v q c (firstRow R w.d v c (p b)) := by
    intro ok'
    rw [en] at ok
    exact ne ((ok j hj k (h.persist uq hk)).trans (ok' j hj l (h.persist uq hl)).symm)
  have lt : F c (p y) < F c (p b) :=
    lt_of_le_of_lt ((hp y).2.2 q hq qz) (t.drops _ _ _ _ _ _ ⟨pq,atq,no⟩)
  have smaller : G c (p y) < G c (p b) := t.compare _ _ _ _ _ _ ⟨⟨z,hp y⟩,lt⟩
  exact (hmin y).not_gt (smaller.trans_eq eg.symm)

end

end

end OMA.S_mo_508677

open OMA.S_mo_508677

theorem OMA.solution : type_of% @OMA.S_mo_508677.main := by
  intro lim P B ordP neP size hc cc R h
  by_contra! large
  obtain ⟨H,hH⟩ := ladderExists lim size cc h
  obtain ⟨f,g,K,t⟩ := dataExists lim hc cc h hH large
  obtain ⟨w⟩ := recordExists hc h hH t
  exact incompatible hc h hH t w
