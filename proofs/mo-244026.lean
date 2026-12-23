import OMAStatements.S_mo_244026

/-!
# The first limit sort that breaks compactness
Source: https://mathoverflow.net/questions/244026/compactness-beyond-extendibility
Credit: @Cameron-Lyons

Under the full cumulative interpretation with typed constants, the
cutoff really is κ. No large-cardinal hypothesis can raise it. The
question does not specify how types at limits or vocabularies are
handled. For the conventions used here see the discussion of type
indices, constants and cumulative languages at
https://web.mit.edu/arayo/www/tt-g.pdf (pp. 5–6), and for the finite
order compactness argument see Kanamori, The Higher Infinite, §16.
No compactness or large-cardinal theorem is used as a premise.

Use type indices strictly below the order. Write T(i) for the domain
at type i over a nonempty individual set D. At successor steps keep
all old objects and add all collections of preceding objects. At a
limit take the union. In the code atoms and sets use tags 0 and 1.

For regular κ, one constant C of type κ suffices. Include, for each
i < κ, the single sentence ∀ x of type i, C(x). A subtheory of size
less than κ mentions only boundedly many types. Interpret C as all
objects of a sufficiently high level still below κ. This is an object
of the next level, also below κ. A full model would require C to
apply to itself, since every member of the limit domain belongs to
some lower level. The offending sentence is perfectly well typed.
It only quantifies over the lower level. This is also why moving
the type index κ in an elementary embedding matters here.

There is a separate obstruction using only ordinary individual
constants once full binary relation quantification over T(κ) is
available, as in the usual polyadic version at order κ+2. Put
W = T(κ). Use the sentence

  For every function F from W to D there is a d in D and an
  injection G from W to W such that F(G(z)) = d for all z in W.

Functions here abbreviate quantified binary graphs. Totality, single
valuedness, injectivity and the displayed equality have finite
first-order definitions on these sorts. For a graph on W × D one
may use a binary relation on W × W and consider its restriction to
arguments of types κ and 0. Under full semantics every such graph
is available, so the truth condition is exactly partitionSentence.

By Cantor's theorem the level sizes increase strictly. Their
supremum at κ has cofinality κ and hence is at least κ. Thus the
union has this same cardinality. If |D| < κ the infinite pigeonhole
principle proves the sentence. Otherwise color each object by one
of the earlier levels it belongs to, using distinct elements of D
for the colors. No fibre can have full size. Add individual constants
c_i, i < κ, and require at stage i that all constants up through i be
different. Each instance needs only a conjunction of size below κ.
These requirements are locally compatible with the fixed partition
sentence but jointly demand |D| ≥ κ.

At singular κ the first-order disjunction that c is one of d_j for
j < κ can be grouped into fewer than κ disjunctions each of length
below κ, using initial segments ending at a cofinal set of indices.
Take this sentence together with the individual inequalities.
No subtheory of size below κ can exclude all possible choices.
The Lean proof checks all of these counterexamples directly.
-/

namespace OMA.S_mo_244026

open Set Function Cardinal Order
open scoped Classical Cardinal ZFSet

noncomputable section

/-! ## The cumulative domains with tagged individuals and collections -/

section

variable {κ : Cardinal.{0}} {α β γ : O} {D : Z}

theorem level_mem (x : Z) :
    x ∈ level D α ↔ (∃ d ∈ D, x = ZFSet.pair atomTag d) ∨
      ∃ β < α, ∃ Y : Z, Y ⊆ level D β ∧ x = ZFSet.pair setTag Y := by
  rw [level]
  simp only [ZFSet.mem_union, ZFSet.mem_iUnion, ZFSet.mem_prod, ZFSet.mem_singleton,
    ZFSet.mem_powerset, exists_eq_left, Subtype.exists, mem_Iio, exists_prop]

theorem level_mono (h : α ≤ β) : level D α ⊆ level D β := by
  intro x hx
  rw [level_mem] at hx ⊢
  rcases hx with h | ⟨γ, hγ, hs⟩
  · exact .inl h
  · exact .inr ⟨γ, hγ.trans_le h, hs⟩

theorem collect_mem {Y : Z} (h : α < β) (hy : Y ⊆ level D α) :
    ZFSet.pair setTag Y ∈ level D β :=
  (level_mem _).mpr (.inr ⟨α, h, Y, hy, rfl⟩)

theorem limit_mem (hk : ℵ₀ ≤ κ) (x : Z) :
    x ∈ level D κ.ord ↔ ∃ i : Index κ, x ∈ level D (pos i) := by
  have he (β : O) (hβ : β < κ.ord) (h : x ∈ level D β) :
      ∃ i : Index κ, x ∈ level D (pos i) := by
    refine ⟨Ordinal.ToType.mk ⟨β, hβ⟩, ?_⟩
    simpa [pos] using h
  constructor
  · intro hx
    rcases (level_mem _).mp hx with ha | ⟨β, hβ, Y, hy, rfl⟩
    · exact he 0 (isSuccLimit_ord hk).bot_lt ((level_mem _).mpr (.inl ha))
    · exact he (succ β) ((isSuccLimit_ord hk).succ_lt hβ) (collect_mem (lt_succ β) hy)
  · rintro ⟨i, hi⟩
    exact level_mono (Ordinal.ToType.mk.symm i).property.le hi

theorem no_self (x : Z) : ¬ applies x x := by
  rintro ⟨S, heq, hx⟩
  have hs : S ∈ ({setTag, S} : Z) := ZFSet.mem_pair.mpr (.inr rfl)
  have hp : ({setTag, S} : Z) ∈ x := by
    rw [heq]
    exact ZFSet.mem_pair.mpr (.inr rfl)
  exact lt_irrefl x.rank ((ZFSet.rank_lt_of_mem hx).trans
    ((ZFSet.rank_lt_of_mem hs).trans (ZFSet.rank_lt_of_mem hp)))

end

/-! ## The one-constant theory -/

section

variable {κ : Cardinal.{0}} {α β γ : O} {D : Z}

theorem bounded (hk : κ.IsRegular) {s : Set (Index κ)} (hs : #s < κ) :
    ∃ δ : O, δ < κ.ord ∧ ∀ i ∈ s, pos i < δ := by
  let f : s → O := fun i => pos i.val
  have hm : #s < κ.ord.cof := by rwa [hk.cof_ord]
  refine ⟨⨆ i : s, f i + 1, Ordinal.iSup_add_one_lt_of_lt_cof hm
    (fun i => (Ordinal.ToType.mk.symm i.val).property), ?_⟩
  intro i hi
  exact lt_of_lt_of_le (Order.lt_succ (pos i))
    (le_ciSup_of_le Ordinal.bddAbove_of_small (⟨i, hi⟩ : s) le_rfl)

theorem typed_fails (hk : κ.IsRegular) (h : κ.ord < α) : Fails (Theory.typed h) := by
  constructor
  · intro s hs
    obtain ⟨δ, hd, hb⟩ := bounded hk hs
    let D : Z := {∅}
    refine ⟨D, fun e => (ZFSet.eq_empty D).mp e ∅ (ZFSet.mem_singleton.mpr rfl), ZFSet.pair setTag (level D δ),
      collect_mem hd (fun _ h => h), ?_⟩
    intro i hi x hx
    exact ⟨_, rfl, level_mono (hb i hi).le hx⟩
  · rintro ⟨D, _, p, hp, hall⟩
    obtain ⟨i, hi⟩ := (limit_mem hk.1 _).mp hp
    exact no_self p (hall i (mem_univ _) p hi)

end

/-! ## Strict growth and cofinality of the supremum -/

section

variable {κ : Cardinal.{0}} {α β γ : O} {D : Z}

theorem sizes_strict (D : Z) : StrictMono fun a : O => (level D a).card := by
  intro a b hab
  let g : (level D a).powerset → level D b := fun S =>
    ⟨ZFSet.pair setTag S.val, collect_mem hab (ZFSet.mem_powerset.mp S.property)⟩
  have hg : Injective g := by
    intro S T h
    exact Subtype.ext (ZFSet.pair_inj.mp (congrArg Subtype.val h)).2
  have h := mk_le_of_injective hg
  rw [ZFSet.cardinalMk_coe_sort, ZFSet.cardinalMk_coe_sort, lift_le, ZFSet.card_powerset] at h
  exact (cantor _).trans_le h

theorem lim_eq (hk : ℵ₀ ≤ κ) (D : Z) :
    level D κ.ord = ⋃ i : Index κ, level D (pos i) := by
  apply ZFSet.ext
  intro x
  rw [limit_mem hk, ZFSet.mem_iUnion]

theorem cofinal_sup (hk : κ.IsRegular) (D : Z) :
    (⨆ i : Index κ, (level D (pos i)).card).ord.cof = κ := by
  rw [Ordinal.iSup_ord]
  let f : Iio κ.ord → O := fun i => (level D i.val).card.ord
  have hf : StrictMono f :=
    fun _ _ h => ord_strictMono (sizes_strict D h)
  have h : (⨆ i : Index κ, (level D (pos i)).card.ord) = ⨆ i, f i :=
    Ordinal.ToType.mk.symm.toEquiv.iSup_comp (g := f)
  rw [h, Ordinal.cof_iSup_Iio hf (isSuccLimit_ord hk.1).isSuccPrelimit, hk.cof_ord]

end

/-! ## The cardinality of the limit domain and the pigeonhole implication -/

section

variable {κ : Cardinal.{0}} {α β γ : O} {D : Z}

theorem size_limit (hk : κ.IsRegular) (D : Z) :
    (level D κ.ord).card = ⨆ i : Index κ, (level D (pos i)).card := by
  let W := fun i : Index κ => level D (pos i)
  let c := ⨆ i, (W i).card
  have hkc : κ ≤ c := (cofinal_sup hk D).symm.trans_le (Ordinal.cof_ord_le c)
  rw [lim_eq hk.1]
  apply le_antisymm _ ZFSet.iSup_card_le_card_iUnion
  have h := ZFSet.lift_card_iUnion_le_sum_card (f := W)
  rw [lift_id] at h
  refine h.trans ((sum_le_mk_mul_iSup (fun i => (W i).card)).trans ?_)
  change #κ.ord.ToType * c ≤ c
  rw [mk_ord_toType, mul_eq_max hk.1 (hk.1.trans hkc), max_eq_right hkc]

theorem size_cof (hk : κ.IsRegular) (D : Z) :
    (level D κ.ord).card.ord.cof = κ := by
  rw [size_limit hk]
  exact cofinal_sup hk D

theorem full_fiber (hk : κ.IsRegular) (hd : D.card < κ) :
    partitionSentence κ D := by
  intro f
  have h : κ ≤ (level D κ.ord).card :=
    (size_cof hk D).symm.trans_le (Ordinal.cof_ord_le _)
  obtain ⟨d, hd⟩ := infinite_pigeonhole f (hk.1.trans h)
    (hd.trans_eq (size_cof hk D).symm)
  obtain ⟨e⟩ := Cardinal.eq.mp hd.symm
  refine ⟨d, fun z => (e z).val, Subtype.val_injective.comp e.injective, ?_⟩
  intro z
  exact (e z).property

end

/-! ## The coloring by levels -/

section

variable {κ : Cardinal.{0}} {α β γ : O} {D : Z}

theorem small_domain (hk : κ.IsRegular) (hp : partitionSentence κ D) : D.card < κ := by
  by_contra! h
  have hle : #(Index κ) ≤ #(Shrink.{0} D) := (mk_ord_toType κ).trans_le h
  obtain ⟨e⟩ := (Cardinal.le_def _ _).mp hle
  have : Nonempty (Index κ) :=
    Ordinal.nonempty_toType_iff.mpr (fun hz => hk.ne_zero (ord_eq_zero.mp hz))
  obtain ⟨r, hr⟩ := e.injective.hasLeftInverse
  let W := level D κ.ord
  let b := (equivShrink.{0} W).symm
  have hc : ∀ z : Shrink.{0} W, ∃ i : Index κ, (b z).val ∈ level D (pos i) :=
    fun z => (limit_mem hk.1 _).mp (b z).property
  choose color hcolor using hc
  obtain ⟨d, g, hg, hφ⟩ := hp (fun z => e (color z))
  have hi : ∀ z, (b (g z)).val ∈ level D (pos (r d)) := by
    intro z
    have he : e (color (g z)) = d := hφ z
    rw [← he, hr (color (g z))]
    exact hcolor (g z)
  let j : W → level D (pos (r d)) := fun z =>
    ⟨(b (g (b.symm z))).val, hi (b.symm z)⟩
  have hj : Injective j := by
    intro x y hxy
    have hh := congrArg Subtype.val hxy
    exact b.symm.injective (hg (b.injective (Subtype.ext hh)))
  have hsize := mk_le_of_injective hj
  rw [ZFSet.cardinalMk_coe_sort, ZFSet.cardinalMk_coe_sort, lift_le] at hsize
  have hl : pos (r d) < κ.ord := (Ordinal.ToType.mk.symm (r d)).property
  exact (sizes_strict D hl).not_ge hsize

end

/-! ## The theory with only individual constants -/

section

variable {κ : Cardinal.{0}} {α β γ : O} {D : Z}

theorem pos_mono : StrictMono (pos (κ := κ)) :=
  fun _ _ h => Ordinal.ToType.mk.symm.strictMono h

theorem ordinary_fails (hk : κ.IsRegular) (h : succ κ.ord < α) :
    Fails (Theory.ordinary h) := by
  constructor
  · intro s hs
    obtain ⟨δ, hd, hb⟩ := bounded hk hs
    let D := (succ δ).toZFSet
    have hD : D ≠ ∅ := by
      intro hs
      exact (ZFSet.eq_empty D).mp hs δ.toZFSet
        (Ordinal.toZFSet_mem_toZFSet_iff.mpr (lt_succ δ))
    have hd' : D.card < κ := by
      unfold D
      rw [Ordinal.card_toZFSet]
      exact lt_ord.mp ((isSuccLimit_ord hk.1).succ_lt hd)
    let u : Index κ → D := fun i =>
      ⟨(min (pos i) δ).toZFSet, Ordinal.toZFSet_mem_toZFSet_iff.mpr
        ((min_le_right _ δ).trans_lt (lt_succ δ))⟩
    refine ⟨D, (equivShrink.{0} D) ∘ u, hD, ?_⟩
    intro i hi
    refine ⟨?_, full_fiber hk hd'⟩
    intro x hx y hy hxy
    have e : u x = u y := (equivShrink.{0} D).injective hxy
    have eq : min (pos x) δ = min (pos y) δ :=
      Ordinal.toZFSet_injective (congrArg Subtype.val e)
    rw [min_eq_left ((pos_mono.monotone hx).trans (hb i hi).le),
      min_eq_left ((pos_mono.monotone hy).trans (hb i hi).le)] at eq
    exact pos_mono.injective eq
  · rintro ⟨D, c, _, hc⟩
    have hi : Injective c := by
      intro x y hxy
      exact (hc (max x y) (mem_univ _)).1 (le_max_left x y) (le_max_right x y) hxy
    obtain ⟨i⟩ := Ordinal.nonempty_toType_iff.mpr (show κ.ord ≠ 0 from
      fun hz => hk.ne_zero (ord_eq_zero.mp hz))
    have hlt := small_domain hk (hc i (mem_univ _)).2
    exact hlt.not_ge ((mk_ord_toType κ).symm.trans_le (mk_le_of_injective hi))

end

/-! ## The singular case already fails in first-order infinitary logic -/

section

variable {κ : Cardinal.{0}} {α β γ : O} {D : Z}

theorem singular_fails (hk : κ.IsSingular) : SingFails κ := by
  obtain ⟨t, ht, he⟩ := Order.exists_cof_eq (Index κ)
  refine ⟨t, he.trans_lt ((Ordinal.cof_toType κ.ord).trans_lt hk.cof_ord_lt), ?_, ?_, ?_⟩
  · intro i _
    have ho : (#(Index κ)).ord = Ordinal.type (α := κ.ord.ToType) (· < ·) := by
      rw [mk_ord_toType, Ordinal.type_toType]
    have h1 : #(Iio i) < κ := (mk_Iio_lt i ho).trans_eq (mk_ord_toType κ)
    rw [← Iio_union_right, union_comm, ← insert_eq]
    exact mk_insert_le.trans_lt (add_lt_of_lt hk.1 h1 (one_lt_aleph0.trans_le hk.1))
  · intro s hs
    have hn : ¬ (univ : Set (Index κ)) ⊆ s := by
      intro h
      have hu := (mk_le_mk_of_subset h).trans_lt hs
      rw [mk_univ, mk_ord_toType] at hu
      exact lt_irrefl _ hu
    obtain ⟨j, _, hj⟩ := not_subset.mp hn
    obtain ⟨i, hi, hji⟩ := ht j
    refine ⟨Index κ, j, id, ⟨i, hi, j, hji, rfl⟩, ?_⟩
    intro k hk h
    exact hj ((show j = k from h).symm ▸ hk)
  · rintro ⟨X, c, d, ⟨i, _, j, _, hj⟩, h⟩
    exact h j (mem_univ j) hj

end

end

end OMA.S_mo_244026

open OMA.S_mo_244026

theorem OMA.solution : type_of% @OMA.S_mo_244026.main := by
  intro κ
  exact ⟨fun hk => ⟨fun _ h => typed_fails hk h, fun _ h => ordinary_fails hk h,
    fun _ => ⟨small_domain hk, full_fiber hk⟩⟩, singular_fails⟩
