import OMAStatements.S_mo_330808

/-!
# An L-space with a selectively d-separable square

Problem: https://mathoverflow.net/questions/330808 (Santi Spadaro)
Statement: @romechenko
Credit: @Cameron-Lyons

Each countable ordinal has a visible natural-number label, displayed
as a point of a countable dense subset of the circle. At layer k the
first k labels share one rotation, while all remaining labels have
independent rotations. We allow prescribed finite edits to the rows.
Every label occurs cofinally with every edit.

An arbitrary dense set in the square supplies separated ordinal pairs
with two different, arbitrarily high labels. On low layers both columns
can then approximate prescribed windows simultaneously, past a bounded
initial segment. On a high shared layer the gap between the ordinals of
a pair displays an odd turn. All other pairs display differences from
a fixed finite set of even turns. This gives discrete selections. In
successive rounds we absorb the bounded initial segments, using only
countably many dense sets per round.

The walk and progression argument adapts J. T. Moore, A solution to the
L space problem, J. Amer. Math. Soc. 19 (2006), 717–736, §§2–5, especially
Lemma 4.4 and Theorem 4.3. We replace the elementary submodels by closure
under explicitly specified functions on the index order. Our enumerations
give the walk ranks directly. The uniform discrepancy bound follows by
examining each limit of the common initial segment.
https://justintatchmoore.github.io/homepage/Ftp/Lspace.pdf

For the ordinary d-separable square see Moore, Topology Appl. 155 (2008),
304–307. The selective question is Question 59 of Bella, Matveev and
Spadaro, Variations of selective separability II, arXiv:1101.4615.
Some general ordinal and delta-system lemmas are reused from our own
proof of MO 312642, https://lefttosolve.com/r/90757.
-/

noncomputable section
namespace LayeredMoore

open Filter Topology Set OMA.S_mo_330808
open scoped Classical Cardinal

/-! ## Small sets, delta systems and cuts -/

section

open Cardinal

variable {α β : Type} {μ : Cardinal.{0}}

theorem pick_class {s : Set α} (hs : μ < #s) (hm : ℵ₀ ≤ μ)
    (f : α → β) (hf : #β ≤ μ) :
    ∃ b t, t ⊆ s ∧ μ < #t ∧ ∀ x ∈ t, f x = b := by
  have reg := isRegular_succ hm
  obtain ⟨b,t,ht,hl,h⟩ := infinite_pigeonhole_set (s := s) (fun x => f x.val)
    (Order.succ μ) (Order.succ_le_iff.mpr hs) (hm.trans (Order.le_succ _))
      (by rw [reg.cof_ord]; exact Order.lt_succ_iff.mpr hf)
  exact ⟨b,t,ht,Order.succ_le_iff.mp hl,fun _ h' => h h'⟩

theorem small_sub {s t : Set α} (h : s ⊆ t) : #s ≤ #t :=
  mk_le_of_injective (Set.inclusion_injective h)

theorem small_biUnion {s : Set α} (hs : #s ≤ μ) (hm : ℵ₀ ≤ μ) (f : α → Set β)
    (h : ∀ a ∈ s, #(f a) ≤ μ) : #(⋃ a ∈ s, f a) ≤ μ := by
  refine (mk_biUnion_le f s).trans ?_
  exact (mul_le_mul' hs (ciSup_le' fun a : s => h a.val a.property)).trans (mul_eq_self hm).le

theorem small_union {s t : Set α} (hm : ℵ₀ ≤ μ) (hs : #s ≤ μ) (ht : #t ≤ μ) :
    #(s ∪ t : Set α) ≤ μ :=
  (mk_union_le s t).trans ((add_le_add hs ht).trans (add_eq_self hm).le)

theorem fin_small (s : Finset α) (hm : ℵ₀ ≤ μ) : #(s : Set α) ≤ μ :=
  (lt_aleph0_of_finite _).le.trans hm

theorem avoids {s t : Set α} (hs : μ < #s) (ht : #t ≤ μ) : ∃ a ∈ s, a ∉ t := by
  by_contra! h
  exact hs.not_ge ((small_sub h).trans ht)

theorem maximal_free (s : Set α) (r : α → α → Prop) (sym : ∀ i j, r i j → r j i) :
    ∃ t ⊆ s, t.Pairwise r ∧ ∀ a ∈ s, a ∉ t → ∃ b ∈ t, ¬r a b := by
  let M := {t : Set α | t ⊆ s ∧ t.Pairwise r}
  have hc (c : Set (Set α)) (h : c ⊆ M) (hc : IsChain (· ⊆ ·) c) :
      ∃ ub ∈ M, ∀ x ∈ c, x ⊆ ub := by
    refine ⟨⋃₀ c,⟨sUnion_subset (fun x hx => (h hx).1),?_⟩,fun x hx => subset_sUnion_of_mem hx⟩
    intro x hx y hy hxy
    obtain ⟨a,ha,hx⟩ := mem_sUnion.mp hx
    obtain ⟨b,hb,hy⟩ := mem_sUnion.mp hy
    rcases hc.total ha hb with k | k
    · exact (h hb).2 (k hx) hy hxy
    · exact (h ha).2 hx (k hy) hxy
  obtain ⟨t,ht,hmax⟩ := zorn_subset M hc
  refine ⟨t,ht.1,ht.2,?_⟩
  intro a ha hnot
  by_contra! h
  let _ : Std.Symm r := ⟨sym⟩
  exact hnot (hmax (y := insert a t) ⟨Set.insert_subset ha ht.1,
    ht.2.insert_of_symm fun b hb _ => h b hb⟩ (Set.subset_insert _ _) (mem_insert _ _))

def CoreAt (f : α → Finset β) (t : Set α) (R : Finset β) : Prop :=
  (∀ i ∈ t, R ⊆ f i) ∧
  ∀ i ∈ t, ∀ j ∈ t, i ≠ j → ∀ a ∈ f i, a ∈ f j → a ∈ R

theorem thin_fixed (hm : ℵ₀ ≤ μ) (n : ℕ) (s : Set α) (hs : μ < #s)
    (f : α → Finset β) (hsize : ∀ i ∈ s, (f i).card ≤ n) :
    ∃ t ⊆ s, μ < #t ∧ ∃ R, CoreAt f t R := by
  induction n generalizing f s with
  | zero =>
    refine ⟨s,Subset.rfl,hs,∅,fun _ _ => Finset.empty_subset _,?_⟩
    intro i hi j _ _ a ha _
    exact ((Finset.card_pos.mpr ⟨a,ha⟩).not_ge (hsize i hi)).elim
  | succ n ih =>
    obtain ⟨t,ht,hp,hmax⟩ := maximal_free s (fun i j => Disjoint (f i) (f j))
      (fun _ _ h => h.symm)
    rcases lt_or_ge μ #t with hbig | hsm
    · refine ⟨t,ht,hbig,∅,fun _ _ => Finset.empty_subset _,?_⟩
      exact fun _ hi _ hj hn _ ha hb => (Finset.disjoint_left.mp (hp hi hj hn) ha hb).elim
    let B := ⋃ i ∈ t, (f i : Set β)
    have hB : #B ≤ μ := small_biUnion hsm hm _ fun i _ => fin_small (f i) hm
    have hpiece (a : β) : μ < #{i ∈ s | a ∈ f i} → ∃ t ⊆ s, μ < #t ∧ ∃ R, CoreAt f t R := by
      intro hh
      obtain ⟨u,hu,hb,R,hr,hw⟩ := ih _ hh (fun i => (f i).erase a) (by
        intro i hi
        rw [Finset.card_erase_of_mem hi.2]
        exact Nat.sub_le_iff_le_add.mpr (hsize i hi.1))
      refine ⟨u,fun i hi => (hu hi).1,hb,insert a R,?_,?_⟩
      · intro i hi x hx
        rcases Finset.mem_insert.mp hx with rfl | hx
        · exact (hu hi).2
        · exact (Finset.mem_erase.mp (hr i hi hx)).2
      · intro i hi j hj hn x hx hy
        by_cases h : x = a
        · exact Finset.mem_insert.mpr (.inl h)
        exact Finset.mem_insert.mpr (.inr (hw i hi j hj hn x
          (Finset.mem_erase.mpr ⟨h,hx⟩) (Finset.mem_erase.mpr ⟨h,hy⟩)))
    by_cases e : ∃ a ∈ B, μ < #{i ∈ s | a ∈ f i}
    · obtain ⟨a,_,ha⟩ := e
      exact hpiece a ha
    push Not at e
    have small := small_biUnion hB hm (fun a => {i ∈ s | a ∈ f i}) e
    refine (hs.not_ge ((small_sub ?_).trans (small_union hm hsm small))).elim
    intro i hi
    by_cases h : i ∈ t
    · exact .inl h
    obtain ⟨j,hj,hnd⟩ := hmax i hi h
    obtain ⟨a,ha,hb⟩ := Finset.not_disjoint_iff.mp hnd
    exact .inr (mem_biUnion (mem_biUnion hj hb : a ∈ B) (show i ∈ {i ∈ s | a ∈ f i} from ⟨hi,ha⟩))

theorem thin_core (hm : ℵ₀ ≤ μ) {s : Set α} (hs : μ < #s) (f : α → Finset β) :
    ∃ t ⊆ s, μ < #t ∧ ∃ R, CoreAt f t R := by
  obtain ⟨n,u,hu,hb,hn⟩ := pick_class hs hm (fun i => (f i).card) (mk_le_aleph0.trans hm)
  obtain ⟨t,ht,hl,hr⟩ := thin_fixed hm n u hb f fun i hi => (hn i hi).le
  exact ⟨t,ht.trans hu,hl,hr⟩

structure Scale (I : Type) [LinearOrder I] (μ : Cardinal.{0}) : Prop where
  inf : ℵ₀ ≤ μ
  large : μ < #I
  before : ∀ i : I, #(Iic i) ≤ μ

variable {I : Type} [LinearOrder I] {μ : Cardinal.{0}} {K : Type}

theorem Scale.all (L : Scale I μ) : μ < #(Set.univ : Set I) := by
  rw [mk_univ]; exact L.large

theorem Scale.above (L : Scale I μ) {s : Set I} (hs : μ < #s) (i : I) :
    ∃ x ∈ s, i < x := by
  obtain ⟨x,hx,he⟩ := avoids hs (L.before i)
  exact ⟨x,hx,lt_of_not_ge he⟩

theorem Scale.some (L : Scale I μ) : Nonempty I :=
  (aleph0_le_mk_iff.mp (L.inf.trans L.large.le)).nonempty

theorem Scale.bound (L : Scale I μ) {s : Set I} (hs : #s ≤ μ) :
    ∃ a : I, ∀ i ∈ s, i < a := by
  have h := small_biUnion hs L.inf Iic fun i _ => L.before i
  obtain ⟨a,_,ha⟩ := avoids L.all h
  exact ⟨a,fun i hi => lt_of_not_ge fun le => ha (mem_biUnion hi le)⟩

variable {J : Type} [LinearOrder J]

structure Short (J : Type) [LinearOrder J] (μ : Cardinal.{0}) : Prop where
  size : #J = μ
  before : ∀ j : J, #(Iio j) < μ
  bound : ∀ s : Set J, #s < μ → ∃ j, ∀ i ∈ s, i < j

theorem small_initial {c : Cardinal.{0}} (x : c.ord.ToType) : #(Iio x) < c := by
  simpa only [mk_ord_toType] using mk_Iio_lt x (by rw [mk_ord_toType,Ordinal.type_toType])

theorem scale_succ (hm : ℵ₀ ≤ μ) : Scale (Order.succ μ).ord.ToType μ := by
  refine ⟨hm, by rw [mk_ord_toType]; exact Order.lt_succ _,?_⟩
  intro x
  have hb := Order.lt_succ_iff.mp (small_initial x)
  have h : Iic x ⊆ Iio x ∪ ({x} : Set _) := fun y h' => lt_or_eq_of_le (show y ≤ x from h')
  exact (small_sub h).trans (small_union hm hb (mk_le_aleph0.trans hm))

theorem short_cof (hJ : #J = μ) (hc : Order.cof J = μ) (hl : ∀ j : J, #(Iio j) < μ) :
    Short J μ := by
  refine ⟨hJ,hl,?_⟩
  intro S hs
  by_contra! h
  exact hs.not_ge (hc ▸ Order.cof_le (α := J) (s := S) h)

theorem short_nat : Short ℕ ℵ₀ :=
  short_cof mk_nat Order.cof_nat fun _ => lt_aleph0_of_finite _

theorem Scale.bigger {B : Type} (L : Scale I μ) (f : B → I) (h : #B ≤ μ) :
    ∃ a : I, ∀ x, f x < a := by
  obtain ⟨a,ha⟩ := L.bound ((mk_range_le (f := f)).trans h)
  exact ⟨a,fun x => ha _ ⟨x,rfl⟩⟩

theorem Scale.next (L : Scale I μ) (i : I) : ∃ j, i < j := by
  obtain ⟨j,_,hj⟩ := L.above L.all i
  exact ⟨j,hj⟩

theorem Scale.above_set (L : Scale I μ) {s : Set I} (hs : #s ≤ μ) (p : I → I) :
    ∃ a : I, ∀ x ∈ s, p x < a := by
  obtain ⟨a,ha⟩ := L.bigger (fun x : s => p x.val) hs
  exact ⟨a,fun x hx => ha ⟨x,hx⟩⟩

/-- Cofinality at least μ, in the strict form used at limit stages. -/
def High (μ : Cardinal.{0}) (δ : I) : Prop :=
  ∀ s : Set I, s ⊆ Iio δ → #s < μ → ∃ b < δ, ∀ x ∈ s, x < b

theorem High.below {δ : I} (h : High μ δ) (hm : ℵ₀ ≤ μ) : ∃ x, x < δ := by
  obtain ⟨x,hx,_⟩ := h ∅ (empty_subset _) ((lt_aleph0_of_finite _).trans_le hm)
  exact ⟨x,hx⟩

theorem High.between {δ x : I} (h : High μ δ) (hm : ℵ₀ ≤ μ) (hx : x < δ) :
    ∃ y, x < y ∧ y < δ := by
  obtain ⟨y,hy,h⟩ := h {x} (Set.singleton_subset_iff.mpr hx)
    ((lt_aleph0_of_finite _).trans_le hm)
  exact ⟨y,h x rfl,hy⟩

theorem High.bound {B : Type} {δ : I} (h : High μ δ) (hb : #B < μ) (f : B → I)
    (hf : ∀ i, f i < δ) : ∃ b < δ, ∀ i, f i < b := by
  obtain ⟨x,hx,h⟩ := h (Set.range f) (Set.range_subset_iff.mpr hf) (mk_range_le.trans_lt hb)
  exact ⟨x,hx,fun i => h _ ⟨i,rfl⟩⟩

/-- It suffices to use the club of closure points of a single function. -/
def Closes (δ : I) (f : I → I) : Prop := ∀ x < δ, f x < δ

def Frequent (S : Set I) : Prop :=
  ∀ f : I → I, ∃ δ ∈ S, Closes δ f

theorem upper_chain [WellFoundedLT J] (L : Scale I μ) (D : Short J μ) (f : I → I) :
    ∃ g : J → I, ∀ i j, i < j → ∀ x ≤ g i, max (g i) (f x) < g j := by
  have step (j : J) (prev : Iio j → I) :
      ∃ a : I, ∀ i : Iio j, ∀ x ≤ prev i, max (prev i) (f x) < a := by
    choose b hb using fun i : Iio j =>
      L.above_set (L.before (prev i)) (fun x => max (prev i) (f x))
    obtain ⟨a,ha⟩ := L.bigger b (D.before j).le
    exact ⟨a,fun i x hx => (hb i x hx).trans (ha i)⟩
  choose pick hp using step
  let step' (j : J) (recFn : ∀ i : J, i < j → I) :=
    pick j fun i => recFn i.val i.property
  let g : J → I := wellFounded_lt.fix (C := fun _ : J => I) step'
  refine ⟨g,?_⟩
  intro i j hij x hx
  have he : g j = pick j (fun k => g k.val) := WellFounded.fix_eq _ _ _
  rw [he]
  exact hp j (fun k => g k.val) ⟨i,hij⟩ x hx

theorem freq_high [WellFoundedLT I] [WellFoundedLT J] (L : Scale I μ)
    (D : Short J μ) : Frequent {δ : I | High μ δ} := by
  intro f
  obtain ⟨g,hg⟩ := upper_chain L D f
  let S := {a : I | ∀ j, g j < a}
  have hn : S.Nonempty := L.bigger g D.size.le
  let δ := wellFounded_lt.min S hn
  have hub : ∀ j, g j < δ := wellFounded_lt.min_mem S hn
  have coz (x : I) (hx : x < δ) : ∃ j, x ≤ g j := by
    by_contra! h
    exact wellFounded_lt.not_lt_min S (show x ∈ S from h) hx
  refine ⟨δ,?_,?_⟩
  · change High μ δ
    intro s hs hsmall
    choose e he using fun x : s => coz x.val (hs x.property)
    obtain ⟨j,hj⟩ := D.bound (Set.range e) (mk_range_le.trans_lt hsmall)
    refine ⟨g j,hub _,?_⟩
    intro x hx
    have ha := hg _ _ (hj _ ⟨⟨x,hx⟩,rfl⟩) x (he ⟨x,hx⟩)
    exact (he ⟨x,hx⟩).trans_lt (max_lt_iff.mp ha).1
  · intro x hx
    obtain ⟨i,hi⟩ := coz x hx
    obtain ⟨j,hj⟩ := D.bound {i} ((lt_aleph0_of_finite _).trans_le L.inf)
    exact (max_lt_iff.mp (hg i j (hj i rfl) x hi)).2.trans (hub _)

end

/-! ## Ladders from enumerations -/

section

open Cardinal

variable {I : Type} [LinearOrder I]

structure Stair (I : Type) [LinearOrder I] where
  j : I → I → I
  r : I → I → ℕ
  p : I → I → I
  jump : ∀ {x y}, x < y → x ≤ j x y ∧ j x y < y
  low : ∀ {w x y}, w < x → x < y → p x y < x
  hold : ∀ {x d y}, x < d → d < y → p d y < x →
    j x y = j d y ∧ r x y = r d y ∧ p x y = p d y
  reach : ∀ {d}, High ℵ₀ d → ∀ a < d, ∀ n : ℕ, ∃ b < d, ∀ x, b < x → x < d →
    a < p x d ∧ n < r x d

theorem stairs [WellFoundedLT I] (L : Scale I ℵ₀) : Nonempty (Stair I) := by
  have ne : (Set.univ : Set I).Nonempty := @univ_nonempty _ L.some
  let z := wellFounded_lt.min _ ne
  have hz (x : I) : z ≤ x := wellFounded_lt.min_le (mem_univ x)
  have h (y : I) : #(Iio y) ≤ #ℕ :=
    (small_sub Iio_subset_Iic_self).trans ((L.before y).trans mk_nat.ge)
  let f := fun y => Classical.choice ((Cardinal.le_def _ _).mp (h y))
  let e (y x : I) := if h : x < y then f y ⟨x,h⟩ else 0
  have inj (y : I) : Set.InjOn (e y) (Iio y) := by
    intro a ha b hb eq
    rw [show e y a = f y ⟨a,ha⟩ from dif_pos ha,
      show e y b = f y ⟨b,hb⟩ from dif_pos hb] at eq
    exact congrArg Subtype.val ((f y).injective eq)
  have small (y : I) (n : ℕ) : {t | t < y ∧ e y t ≤ n}.Finite := by
    let s := {t | t < y ∧ e y t ≤ n}
    apply Set.Finite.of_finite_image (f := e y) _ ((inj y).mono (fun _ ht => ht.1))
    exact (finite_Iic n).subset (Set.image_subset_iff.mpr fun _ ht => ht.2)
  have hmin (x y : I) : ∃ w, x < y → w ∈ Ico x y ∧ ∀ v ∈ Ico x y, e y w ≤ e y v := by
    by_cases hxy : x < y
    · let s := e y '' Ico x y
      have hs : s.Nonempty := (nonempty_Ico.mpr hxy).image _
      obtain ⟨w,hw,he⟩ := wellFounded_lt.min_mem _ hs
      exact ⟨w,fun _ => ⟨hw,fun v hv => he ▸ wellFounded_lt.min_le (mem_image_of_mem _ hv)⟩⟩
    exact ⟨z,fun h => (hxy h).elim⟩
  choose j hj using hmin
  let r (x y : I) := e y (j x y)
  let s (x y : I) := insert z {t | t < x ∧ e y t < r x y}
  have hmax (x y : I) : ∃ w, x < y → w ∈ s x y ∧ ∀ v ∈ s x y, v ≤ w := by
    by_cases hxy : x < y
    · have hf : (s x y).Finite := ((small y (r x y)).subset
        (show {t | t < x ∧ e y t < r x y} ⊆ {t | t < y ∧ e y t ≤ r x y} from
          fun _ ht => ⟨ht.1.trans hxy,ht.2.le⟩)).insert _
      obtain ⟨w,hw,he⟩ := hf.toFinset.exists_max_image id
        ⟨z,hf.mem_toFinset.mpr (.inl rfl)⟩
      exact ⟨w,fun _ => ⟨hf.mem_toFinset.mp hw,fun v hv => he v (hf.mem_toFinset.mpr hv)⟩⟩
    exact ⟨z,fun h => (hxy h).elim⟩
  choose p hp using hmax
  refine ⟨j,r,p,fun h => (hj _ _ h).1,?_,?_,?_⟩
  · intro w x y hw hxy
    rcases (hp x y hxy).1 with eq | hw'
    · exact eq.symm ▸ (hz w).trans_lt hw
    exact hw'.1
  · intro x d y hxd hdy hx
    have hxy := hxd.trans hdy
    obtain ⟨ha,hm⟩ := hj x y hxy
    obtain ⟨hb,hn⟩ := hj d y hdy
    have he := hm _ ⟨hxd.le.trans hb.1,hb.2⟩
    have hd : d ≤ j x y := by
      by_contra! ht
      have hne : r x y ≠ r d y := fun he => ht.not_ge ((inj y ha.2 hb.2 he).symm ▸ hb.1)
      have hl := (hp d y hdy).2 (j x y) (.inr ⟨ht,lt_of_le_of_ne he hne⟩)
      exact hx.not_ge (ha.1.trans hl)
    have er := le_antisymm he (hn _ ⟨hd,ha.2⟩)
    refine ⟨inj y ha.2 hb.2 er,er,le_antisymm ((hp d y hdy).2 _ ?_) ((hp x y hxy).2 _ ?_)⟩
    · rcases (hp _ _ hxy).1 with eq | h
      · exact .inl eq
      exact .inr ⟨h.1.trans hxd,h.2.trans_le er.le⟩
    · rcases (hp _ _ hdy).1 with eq | h
      · exact .inl eq
      exact .inr ⟨hx,h.2.trans_le er.ge⟩
  · intro d hd a ha n
    obtain ⟨v,hv,hvd⟩ := hd.between le_rfl ha
    let m := max n (e d v)
    obtain ⟨b,hb,hu⟩ := hd _ (show {t | t < d ∧ e d t ≤ m} ⊆ Iio d from fun _ h => h.1)
      (mk_lt_aleph0_iff.mpr (small d m).to_subtype)
    refine ⟨b,hb,?_⟩
    intro x hx hxd
    have hr : m < r x d := lt_of_not_ge fun h =>
      (hu _ ⟨(hj x d hxd).1.2,h⟩).not_ge (hx.le.trans (hj x d hxd).1.1)
    have hvx := (hu v ⟨hvd,le_max_right _ _⟩).trans hx
    exact ⟨hv.trans_le ((hp x d hxd).2 v (.inr ⟨hvx,(le_max_right _ _).trans_lt hr⟩)),
      (le_max_left _ _).trans_lt hr⟩

end

/-! ## Lower traces and maximum ranks -/

section

open Cardinal

variable {I : Type} [LinearOrder I]

/-- A lower trace listed with repetitions, together with the maximum walk rank.
Only the four splitting and convergence facts below will be needed. -/
structure Trace (I : Type) [LinearOrder I] where
  tr : I → I → List I
  e : I → I → ℕ
  ne : ∀ {x y}, x < y → tr x y ≠ []
  low : ∀ {w x y}, w < x → ∀ z ∈ tr x y, z < x
  high : ∀ {d}, High ℵ₀ d → ∀ a < d, ∀ n, ∃ b < d, ∀ x, b < x → x < d →
    (∀ z ∈ tr x d, a < z) ∧ n < e d x
  split : ∀ {x d y a}, x < d → d ≤ y → a < x →
    (∀ z ∈ tr d y, z < a) → (∀ z ∈ tr x d, a < z) →
    tr x y = tr d y ++ tr x d ∧ e y x = max (e y d) (e d x)

/-- Walk down by taking the first element of each fixed enumeration that
is still above or at the target. The lower trace records running maxima
of the preceding smaller ordinals. -/
theorem trace_exists [WellFoundedLT I] (L : Scale I ℵ₀) : Nonempty (Trace I) := by
  obtain ⟨S⟩ := stairs L
  let step (x y : I) (prev : ∀ t : I, t < y → List I × ℕ) : List I × ℕ :=
    if h : x < y then
      let u := prev (S.j x y) (S.jump h).2
      (S.p x y :: u.1.map (max (S.p x y)),max (S.r x y) u.2)
    else ([],0)
  let walk (x : I) := wellFounded_lt.fix (C := fun _ : I => List I × ℕ) (step x)
  let f (x y : I) := (walk x y).1
  let e (y x : I) := (walk x y).2
  have w (x y : I) : walk x y = step x y (fun i _ => walk x i) :=
    WellFounded.fix_eq _ _ _
  have rec' {x y : I} (h : x < y) :
      f x y = S.p x y :: (f x (S.j x y)).map (max (S.p x y)) ∧
      e y x = max (S.r x y) (e (S.j x y) x) := by
    have hstep := w x y
    simp only [step,dif_pos h] at hstep
    exact ⟨congrArg Prod.fst hstep,congrArg Prod.snd hstep⟩
  have stop {x y : I} (h : ¬ x < y) : f x y = [] ∧ e y x = 0 := by
    have hstep := w x y
    simp only [step,dif_neg h] at hstep
    exact ⟨congrArg Prod.fst hstep,congrArg Prod.snd hstep⟩
  refine ⟨f,e,fun h => by rw [(rec' h).1]; exact List.cons_ne_nil _ _,?_,?_,?_⟩
  · intro a x y ha
    induction y using (wellFounded_lt (α := I)).induction with
    | h y ih =>
      by_cases h : x < y
      · rw [(rec' h).1]
        intro z hz
        have hp := S.low ha h
        rcases List.mem_cons.mp hz with rfl | hz
        · exact hp
        obtain ⟨t,ht,rfl⟩ := List.mem_map.mp hz
        exact max_lt hp (ih _ (S.jump h).2 t ht)
      rw [(stop h).1]
      simp
  · intro d hd a ha n
    obtain ⟨b,hb,hu⟩ := S.reach hd _ ha n
    refine ⟨b,hb,?_⟩
    intro x hx hxd
    have ⟨hp,hr⟩ := hu x hx hxd
    rw [(rec' hxd).1,(rec' hxd).2]
    refine ⟨?_,hr.trans_le (le_max_left _ _)⟩
    intro z hz
    rcases List.mem_cons.mp hz with rfl | hz
    · exact hp
    obtain ⟨t,_,rfl⟩ := List.mem_map.mp hz
    exact hp.trans_le (le_max_left _ _)
  · intro x d y a hx hy ha hb hc
    induction y using (wellFounded_lt (α := I)).induction with
    | h y ih =>
      rcases eq_or_lt_of_le hy with rfl | h
      · rw [(stop (lt_irrefl d)).1,(stop (lt_irrefl d)).2,List.nil_append,Nat.zero_max]
        exact ⟨rfl,rfl⟩
      have hxy := hx.trans h
      rw [(rec' h).1] at hb
      have hp := hb _ List.mem_cons_self
      obtain ⟨hj,hr,he⟩ := S.hold hx h (hp.trans ha)
      obtain ⟨u,v⟩ := ih _ (S.jump h).2 (S.jump h).1 (by
        intro z hz
        exact (le_max_right _ z).trans_lt (hb _ (List.mem_cons_of_mem _
          (List.mem_map_of_mem (f := max (S.p d y)) hz))))
      have hm : (f x d).map (max (S.p d y)) = f x d :=
        List.map_congr_left (g := id) (fun z hz =>
          max_eq_right (hp.trans (hc _ hz)).le) |>.trans (List.map_id _)
      rw [(rec' hxy).1,(rec' hxy).2,(rec' h).1,(rec' h).2,hj,hr,he,u,v,
        List.map_append,hm,List.cons_append,max_assoc]
      exact ⟨rfl,rfl⟩

end

/-! ## Compactness along the ordinal -/

section

open Cardinal

variable {I : Type} [LinearOrder I]

theorem below_finite {d : I} (hd : High ℵ₀ d) {s : Set I} (hf : s.Finite)
    (h : ∀ z ∈ s, z < d) : ∃ a < d, ∀ z ∈ s, z < a :=
  hd _ (fun z hz => h z hz) (mk_lt_aleph0_iff.mpr hf.to_subtype)

theorem below_list {d : I} (hd : High ℵ₀ d) {l : List I}
    (h : ∀ z ∈ l, z < d) : ∃ a < d, ∀ z ∈ l, z < a :=
  below_finite hd l.finite_toSet h

theorem below_family {d : I} (hd : High ℵ₀ d) {K : Type} [Finite K]
    (P : K → I → Prop) (h : ∀ i, ∃ a < d, ∀ x, a < x → x < d → P i x) :
    ∃ a < d, ∀ x, a < x → x < d → ∀ i, P i x := by
  choose f hf hh using h
  obtain ⟨a,ha,hh'⟩ := hd.bound (lt_aleph0_of_finite K) f hf
  exact ⟨a,ha,fun x hx hx' i => hh i x ((hh' i).trans hx) hx'⟩

/-- Compactness of a bounded ordinal interval, in a form that does
not require putting the order topology on the index set. -/
theorem local_finite [WellFoundedLT I] {Y : Type} (R : I → Y → Prop)
    (d : I) (single : ∀ x, {y | R x y}.Finite)
    (lim : ∀ u ≤ d, High ℵ₀ u → ∃ b < u, ∃ s : Set Y, s.Finite ∧
      ∀ x, b < x → x < u → ∀ y, R x y → y ∈ s) :
    {y | ∃ x < d, R x y}.Finite := by
  induction d using (wellFounded_lt (α := I)).induction with
  | h d ih =>
    have step (b : I) (hb : b < d) (s : Set Y) (hs : s.Finite)
        (h : ∀ x, b < x → x < d → ∀ y, R x y → y ∈ s) :
        {y | ∃ x < d, R x y}.Finite := by
      have hf := ih _ hb (fun u hu => lim u (hu.trans hb.le))
      apply ((hf.union (single b)).union hs).subset
      rintro y ⟨x,hx,hy⟩
      rcases lt_trichotomy x b with ht | rfl | ht
      · exact .inl (.inl ⟨x,ht,hy⟩)
      · exact .inl (.inr hy)
      exact .inr (h x ht hx y hy)
    by_cases hi : High ℵ₀ d
    · obtain ⟨b,hb,s,hs,hh⟩ := lim _ le_rfl hi
      exact step _ hb _ hs hh
    unfold High at hi
    push Not at hi
    obtain ⟨s,hs,hf,h⟩ := hi
    have fin := mk_lt_aleph0_iff.mp hf
    have small := Set.finite_coe_iff.mp fin
    rcases s.eq_empty_or_nonempty with rfl | hn
    · apply (finite_empty (α := Y)).subset
      rintro _ ⟨x,hx,_⟩
      obtain ⟨z,hz,_⟩ := h x hx
      exact (notMem_empty _ hz).elim
    obtain ⟨b,hb,hm⟩ := small.toFinset.exists_max_image id
      (by simpa using hn)
    refine step b (hs (small.mem_toFinset.mp hb)) ∅ finite_empty ?_
    intro x hx hxd
    obtain ⟨z,hz,hle⟩ := h x hxd
    exact (hx.not_ge (hle.trans (hm z (small.mem_toFinset.mpr hz)))).elim

theorem finite_bad [WellFoundedLT I] (d : I) (P : I → Prop)
    (lim : ∀ u ≤ d, High ℵ₀ u → ∃ b < u, ∀ x, b < x → x < u → ¬ P x) :
    {x | x < d ∧ P x}.Finite := by
  have h := local_finite (fun x y => y = x ∧ P x) d
    (fun x => (finite_singleton x).subset fun _ h => h.1) (by
      intro u hu hi
      obtain ⟨b,hb,h⟩ := lim u hu hi
      exact ⟨b,hb,∅,finite_empty,fun x hx hx' _ hy => (h x hx hx' hy.2).elim⟩)
  exact h.subset fun x hx => ⟨x,hx.1,rfl,hx.2⟩

theorem local_bound [WellFoundedLT I] (d : I) (f : I → ℕ)
    (lim : ∀ u ≤ d, High ℵ₀ u → ∃ b < u, ∃ n, ∀ x, b < x → x < u → f x ≤ n) :
    ∃ n, ∀ x < d, f x ≤ n := by
  have h := local_finite (fun x y => y = f x) d (fun x => finite_singleton (f x)) (by
    intro u hu hi
    obtain ⟨b,hb,n,h⟩ := lim u hu hi
    exact ⟨b,hb,Iic n,finite_Iic _,fun x hx hx' y hy => hy.symm ▸ h x hx hx'⟩)
  obtain ⟨n,hn⟩ := h.bddAbove
  exact ⟨n,fun x hx => hn ⟨x,hx,rfl⟩⟩

end

/-! ## Finite-to-one coherent ranks -/

section

open Cardinal

variable {I : Type} [LinearOrder I]

namespace Trace

variable (T : Trace I)

theorem cut {d y : I} (hd : High ℵ₀ d) (hy : d ≤ y) :
    ∃ b < d, ∀ x, b < x → x < d →
      T.tr x y = T.tr d y ++ T.tr x d ∧ T.e y x = T.e d x := by
  obtain ⟨w,hw⟩ := hd.below le_rfl
  obtain ⟨a,ha,h⟩ := below_list hd (T.low (y := y) hw)
  obtain ⟨b,hb,hu⟩ := T.high hd _ ha (T.e y d)
  refine ⟨max a b,max_lt ha hb,?_⟩
  intro x hx hxd
  obtain ⟨hax,hbx⟩ := max_lt_iff.mp hx
  obtain ⟨hc,he⟩ := hu x hbx hxd
  obtain ⟨hf,hr⟩ := T.split hxd hy hax h hc
  exact ⟨hf,hr.trans (max_eq_right he.le)⟩

variable [WellFoundedLT I]

/-- The walk ranks are finite-to-one on each initial segment. -/
theorem small (y : I) (n : ℕ) : {x | x < y ∧ T.e y x ≤ n}.Finite := by
  apply finite_bad
  intro d hdy hd
  obtain ⟨b,hb,hu⟩ := T.cut hd hdy
  obtain ⟨c,hc,h⟩ := T.high hd _ hb n
  refine ⟨max b c,max_lt hb hc,?_⟩
  intro x hx hxd
  obtain ⟨h1,h2⟩ := max_lt_iff.mp hx
  rw [(hu x h1 hxd).2]
  exact (h x h2 hxd).2.not_ge

/-- Any two walk ranks disagree on only finitely many points in their
common domain. -/
theorem coherent {d y z : I} (hy : d ≤ y) (hz : d ≤ z) :
    {x | x < d ∧ T.e y x ≠ T.e z x}.Finite := by
  apply finite_bad
  intro u hu hi
  obtain ⟨b,hb,hu'⟩ := T.cut hi (hu.trans hy)
  obtain ⟨c,hc,h⟩ := T.cut hi (hu.trans hz)
  refine ⟨max b c,max_lt hb hc,?_⟩
  intro x hx hxd
  obtain ⟨h1,h2⟩ := max_lt_iff.mp hx
  exact not_not.mpr ((hu' x h1 hxd).2.trans (h x h2 hxd).2.symm)

theorem agree {d y z : I} (hd : High ℵ₀ d) (hy : d ≤ y) (hz : d ≤ z) :
    ∃ a < d, ∀ x, a < x → x < d → T.e y x = T.e z x := by
  obtain ⟨a,ha,h⟩ := below_finite hd (T.coherent hy hz) (fun _ h => h.1)
  exact ⟨a,ha,fun x hx hxd => by
    by_contra hne
    exact hx.not_gt (h _ ⟨hxd,hne⟩)⟩

theorem avoid {d y : I} (hd : High ℵ₀ d) (hy : d ≤ y) (n : ℕ) :
    ∃ a < d, ∀ x, a < x → x < d → n < T.e y x := by
  have hf : {x | x < d ∧ T.e y x ≤ n}.Finite :=
    (T.small y n).subset (fun x h => ⟨h.1.trans_le hy,h.2⟩)
  obtain ⟨a,ha,h⟩ := below_finite hd hf (fun _ h => h.1)
  exact ⟨a,ha,fun x hx hxd => lt_of_not_ge fun hn => hx.not_gt (h _ ⟨hxd,hn⟩)⟩

end Trace

end

/-! ## Oscillations and bounded discrepancies -/

section

open Cardinal

variable {I : Type} [LinearOrder I]

def score (p : Bool) : List Bool → ℕ
  | [] => 0
  | b :: l => (if p = false ∧ b = true then 1 else 0) + score b l

def finish (p : Bool) : List Bool → Bool
  | [] => p
  | b :: l => finish b l

theorem score_append (p : Bool) (u v : List Bool) :
    score p (u ++ v) = score p u + score (finish p u) v := by
  induction u generalizing p with
  | nil => simp [score,finish]
  | cons b u ih => simp only [List.cons_append,score,finish,ih,add_assoc]

theorem finish_append (p : Bool) (u v : List Bool) :
    finish p (u ++ v) = finish (finish p u) v := by
  induction u generalizing p with
  | nil => rfl
  | cons b u ih => exact ih b

theorem uniform_bits {b : Bool} {u : List Bool} (h : ∀ v ∈ u, v = b) :
    score b u = 0 ∧ finish b u = b := by
  induction u with
  | nil => exact ⟨rfl,rfl⟩
  | cons c u ih =>
    rw [h _ List.mem_cons_self]
    obtain ⟨hs,hf⟩ := ih fun _ hv => h _ (List.mem_cons_of_mem _ hv)
    simp [score,finish,hs,hf]

theorem uniform_run {b : Bool} {u : List Bool} (hne : u ≠ []) (h : ∀ v ∈ u, v = b) (p) :
    score p u = (if p = false ∧ b = true then 1 else 0) ∧ finish p u = b := by
  cases u with
  | nil => exact (hne rfl).elim
  | cons c u =>
    obtain ⟨hs,hf⟩ := uniform_bits (u := u) (b := b) fun _ hv =>
      h _ (List.mem_cons_of_mem _ hv)
    rw [h _ List.mem_cons_self]
    simp [score,finish,hs,hf]

theorem score_le (b : Bool) (l : List Bool) : score b l ≤ l.length := by
  induction l generalizing b with
  | nil => exact le_rfl
  | cons c l ih =>
    have := ih c
    simp only [score,List.length_cons]
    split <;> omega

theorem score_diff (a b : Bool) (l : List Bool) : score a l ≤ score b l + 1 := by
  cases l with
  | nil => simp [score]
  | cons c l => simp only [score]; split_ifs <;> omega

variable (T : Trace I)

def Trace.bits (x y : I) (l : List I) : List Bool :=
  l.map fun z => decide (T.e y z < T.e x z)

def Trace.osc (x y : I) := score true (T.bits x y (T.tr x y))

theorem Trace.bits_eq {x y x' y' : I} {l : List I}
    (h : ∀ z ∈ l, T.e x z = T.e x' z ∧ T.e y z = T.e y' z) :
    T.bits x y l = T.bits x' y' l := by
  apply List.map_congr_left
  intro z hz
  rw [(h _ hz).1,(h _ hz).2]

theorem Trace.bits_append (x y : I) (l u : List I) :
    T.bits x y (l ++ u) = T.bits x y l ++ T.bits x y u :=
  List.map_append

/-- Near a limit the two comparisons have the same final word.
The prefixes have fixed lengths, so their scores are uniformly close. -/
theorem Trace.osc_bound [WellFoundedLT I] {y z : I} :
    ∃ m, ∀ x, x < y → x < z → T.osc x y ≤ T.osc x z + m := by
  have aux : ∃ m, ∀ x < min y z, T.osc x y - T.osc x z ≤ m := by
    apply local_bound
    intro d hd hi
    obtain ⟨hdy,hdz⟩ := le_min_iff.mp hd
    obtain ⟨b,hb,h⟩ := T.cut hi hdy
    obtain ⟨c,hc,h'⟩ := T.cut hi hdz
    obtain ⟨a,ha,he⟩ := T.agree hi hdy hdz
    obtain ⟨t,ht,hh⟩ := T.high hi _ ha 0
    obtain ⟨w,hw⟩ := hi.below le_rfl
    refine ⟨max (max b c) (max t w),max_lt (max_lt hb hc) (max_lt ht hw),
      (T.tr d y).length + 1,?_⟩
    intro x hx hxd
    simp only [max_lt_iff] at hx
    have hc' : T.bits x y (T.tr x d) = T.bits x z (T.tr x d) := by
      apply T.bits_eq
      intro u hu
      exact ⟨rfl,he _ ((hh _ hx.2.1 hxd).1 u hu) ((T.low hx.2.2 u hu).trans hxd)⟩
    unfold Trace.osc
    rw [(h _ hx.1.1 hxd).1,(h' _ hx.1.2 hxd).1,T.bits_append,T.bits_append,hc',
      score_append,score_append]
    have hl : score true (T.bits x y (T.tr d y)) ≤ (T.tr d y).length := by
      simpa only [Trace.bits,List.length_map] using score_le true (T.bits x y (T.tr d y))
    have := score_diff (finish true (T.bits x y (T.tr d y)))
      (finish true (T.bits x z (T.tr d z))) (T.bits x z (T.tr x d))
    omega
  obtain ⟨m,hm⟩ := aux
  exact ⟨m,fun x hx hx' => by have := hm _ (lt_min hx hx'); omega⟩

end

/-! ## Countable codes and reflection without elementary submodels -/

section

open Cardinal

variable {I : Type} [LinearOrder I]

theorem Scale.cnt (L : Scale I ℵ₀) (b : I) : Countable (Iio b) :=
  mk_le_aleph0_iff.mp ((small_sub Iio_subset_Iic_self).trans (L.before b))

/-- Code a rank on a short initial segment by the graph of its exceptional
values relative to the rank at the cut. -/
abbrev Key {I : Type} [LinearOrder I] (b : I) := Finset (Iio b × ℕ)

variable (T : Trace I)

def Trace.rep {b : I} (k : Key b) (y : I) : Prop :=
  ∀ x : Iio b, ∀ n, (x,n) ∈ k ↔ T.e y x ≠ T.e b x ∧ T.e y x = n

theorem Trace.code [WellFoundedLT I] {b y : I} (h : b ≤ y) :
    ∃ k : Key b, T.rep k y := by
  let R := {x : Iio b | T.e y x ≠ T.e b x}
  have hf : R.Finite := by
    apply Set.Finite.of_injOn (f := Subtype.val) _ Subtype.val_injective.injOn
      (T.coherent h (le_refl b))
    exact fun x hx => ⟨x.property,hx⟩
  let f (x : Iio b) := (x,T.e y x)
  refine ⟨(hf.image f).toFinset,?_⟩
  intro x n
  rw [Set.Finite.mem_toFinset]
  constructor
  · rintro ⟨t,ht,he⟩
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj he
    exact ⟨ht,rfl⟩
  · rintro ⟨h,rfl⟩
    exact ⟨x,h,rfl⟩

theorem Trace.matching {b y z : I} {k : Key b} (h : T.rep k y) (g : T.rep k z)
    {x : I} (hx : x < b) : T.e y x = T.e z x := by
  by_cases h1 : T.e y x = T.e b x
  · by_cases h2 : T.e z x = T.e b x
    · exact h1.trans h2.symm
    exact ((h ⟨x,hx⟩ _).mp ((g ⟨x,hx⟩ _).mpr ⟨h2,rfl⟩)).1.elim h1
  exact ((g ⟨x,hx⟩ _).mp ((h ⟨x,hx⟩ _).mpr ⟨h1,rfl⟩)).2.symm

theorem list_code {b : I} {l : List I} (h : ∀ x ∈ l, x < b) :
    ∃ k : List (Iio b), k.map Subtype.val = l := by
  exact ⟨l.attachWith (· < b) h,(List.attachWith_map_val (f := id) h).trans (List.map_id _)⟩

/-- One closure function gives both directions of reflection for countably
many tests per cut. A test realized at a closed point recurs arbitrarily
high. A test realized anywhere has a witness below the closed point. -/
def Reflects {C : I → Type} (P : ∀ b : I, C b → I → Prop) (d : I) : Prop :=
  ∀ b < d, ∀ c : C b,
    (P b c d → ∀ t, ∃ x, t < x ∧ P b c x) ∧
    ((∃ x, P b c x) → ∃ x < d, P b c x)

theorem reflection (L : Scale I ℵ₀) {C : I → Type} (hc : ∀ b, Countable (C b))
    (P : ∀ b : I, C b → I → Prop) : ∃ g, ∀ d, Closes d g → Reflects P d := by
  have bound (b : I) (c : C b) : ∃ u v : I,
      ((¬ ∀ t, ∃ x, t < x ∧ P b c x) → ∀ x, P b c x → x ≤ u) ∧
      ((∃ x, P b c x) → P b c v) := by
    have f : ∃ u, (¬ ∀ t, ∃ x, t < x ∧ P b c x) → ∀ x, P b c x → x ≤ u := by
      by_cases h : ∀ t, ∃ x, t < x ∧ P b c x
      · exact ⟨b,fun hn => (hn h).elim⟩
      push Not at h
      obtain ⟨u,hu⟩ := h
      exact ⟨u,fun _ x hx => le_of_not_gt (fun h => hu x h hx)⟩
    obtain ⟨u,hu⟩ := f
    by_cases h : ∃ x, P b c x
    · exact ⟨u,h.choose,hu,fun _ => h.choose_spec⟩
    exact ⟨u,b,hu,fun hn => (h hn).elim⟩
  choose u v hu hv using bound
  choose g hg using fun b => L.bigger (fun c => max (u b c) (v b c))
    (mk_le_aleph0_iff.mpr (hc b))
  refine ⟨g,?_⟩
  intro d hd b hb c
  obtain ⟨h1,h2⟩ := max_lt_iff.mp ((hg b c).trans (hd b hb))
  exact ⟨fun hp => by
    by_contra h
    exact h1.not_ge (hu b c h _ hp),fun h => ⟨_,h2,hv b c h⟩⟩

/-- A family of finite rows above their indices. Coordinates may repeat. -/
structure Rows (I K : Type) [LinearOrder I] where
  atRow : I → K → I
  up : ∀ a i, a < atRow a i

instance {K : Type} : CoeFun (Rows I K) (fun _ => I → K → I) := ⟨Rows.atRow⟩

end

/-! ## Raising the lower ranks -/

section

open Cardinal

variable {I : Type} [LinearOrder I]
variable {K J : Type} [Finite K] [Finite J] [WellFoundedLT I]
variable (T : Trace I) (A : Rows I K) (B : Rows I J)

/-- The lower row can be changed far out so all its ranks are large on a
given bounded interval, while keeping an earlier initial segment. -/
def CanRaise (T : Trace I) (A : Rows I K) (d : I) : Prop :=
  ∀ a, d ≤ a → ∀ c < d, ∀ n : ℕ, ∀ t : I,
    ∃ a', t < a' ∧ (∀ i x, x < c → T.e (A a i) x = T.e (A a' i) x) ∧
      ∀ i x, d ≤ x → x < t → n < T.e (A a' i) x

theorem can_raise (L : Scale I ℵ₀) :
    ∃ g, ∀ d, High ℵ₀ d → Closes d g → CanRaise T A d := by
  let P := fun (b : I) (k : ℕ × (K → Key b)) (u : I) =>
    ∃ a, u ≤ a ∧ (∀ i, T.rep (k.2 i) (A a i)) ∧
      ∀ i x, b < x → x < u → k.1 < T.e (A a i) x
  obtain ⟨g,hg⟩ := reflection L (C := fun b => ℕ × (K → Key b))
    (fun b => by have := L.cnt b; infer_instance) P
  refine ⟨g,?_⟩
  intro d hd hcl a ha c hc n t
  obtain ⟨b,hb,h⟩ := below_family hd (fun i x => n < T.e (A a i) x)
    (fun i => T.avoid hd (ha.trans (A.up _ _).le) n)
  let r := max b c
  have hr := max_lt hb hc
  choose k hk using fun i => T.code (hr.le.trans (ha.trans (A.up a i).le))
  have pp : P r (n,k) d := ⟨a,ha,hk,fun i x hx hx' =>
    h x (max_lt_iff.mp hx).1 hx' i⟩
  obtain ⟨u,hu,a',ha',hk',hh⟩ := (hg d hcl _ hr (n,k)).1 pp t
  exact ⟨a',hu.trans_le ha',fun i x hx =>
    T.matching (hk i) (hk' i) (hx.trans_le (le_max_right _ _)),
    fun i x hx hx' => hh i x (hr.trans_le hx) (hx'.trans hu)⟩

/-- There are arbitrarily large good cuts, so a further closure function
lets us find good cuts cofinally below the chosen limit as well. -/
theorem interior_raise (L : Scale I ℵ₀) :
    ∃ g, ∀ d, Closes d g → ∀ a < d, ∃ u, a < u ∧ u < d ∧ CanRaise T A u := by
  obtain ⟨f,h⟩ := can_raise T A L
  have pick (a : I) : ∃ u, a < u ∧ CanRaise T A u := by
    obtain ⟨u,hu,hcl⟩ := freq_high L short_nat fun x => max a (f x)
    obtain ⟨x,hx⟩ := (show High ℵ₀ u from hu).below le_rfl
    exact ⟨u,(max_lt_iff.mp (hcl _ hx)).1,h u hu fun y hy => (max_lt_iff.mp (hcl y hy)).2⟩
  choose g hg hh using pick
  exact ⟨g,fun d hd a ha => ⟨g a,hg a,hd a ha,hh a⟩⟩

/-- Reflection down for the last step in the progression argument. -/
theorem final_row (L : Scale I ℵ₀) :
    ∃ g, ∀ d, Closes d g → ∀ a, d ≤ a → ∀ b < d,
      ∃ r, b < r ∧ (∀ i, A r i < d) ∧
        ∀ i x, x < b → T.e (A a i) x = T.e (A r i) x := by
  let P := fun (b : I) (k : K → Key b) (u : I) =>
    ∃ r, b < r ∧ (∀ i, A r i < u) ∧ ∀ i, T.rep (k i) (A r i)
  obtain ⟨g,hg⟩ := reflection L (C := fun b => K → Key b)
    (fun b => by have := L.cnt b; infer_instance) P
  refine ⟨g,?_⟩
  intro d hd a ha b hb
  choose k hk using fun i => T.code (hb.le.trans (ha.trans (A.up a i).le))
  obtain ⟨u,hu⟩ := L.bigger (A a) mk_le_aleph0
  obtain ⟨v,hv,r,hr,hr',h⟩ := (hg d hd b hb k).2 ⟨u,a,hb.trans_le ha,hu,hk⟩
  exact ⟨r,hr,fun i => (hr' i).trans hv,fun i x hx => T.matching (hk i) (h i) hx⟩

end

/-! ## Repeating upper traces -/

section

open Cardinal

variable {I : Type} [LinearOrder I]
variable {K J : Type} [Finite K] [Finite J] [WellFoundedLT I]
variable (T : Trace I) (A : Rows I K) (B : Rows I J)

def Together (T : Trace I) (A : Rows I K) (B : Rows I J)
    (a b c d : I) : Prop :=
  ∀ i j x, c < x → x < d → T.e (A a i) x = T.e (B b j) x

/-- Repeat the old, short traces at a higher cut. The new part of each
walk, back to the original cut, then lies strictly above the old traces. -/
def CanRepeat (T : Trace I) (A : Rows I K) (B : Rows I J) (d : I) : Prop :=
  ∀ a b, d ≤ a → d ≤ b → ∀ c < d, (∀ j z, z ∈ T.tr d (B b j) → z < c) →
    ∀ q : Bool, (q = false → Together T A B a b c d) →
    ∃ u a' b', d < u ∧ u ≤ a' ∧ u ≤ b' ∧
      (∀ j, T.tr d (B b' j) = T.tr d (B b j) ++ T.tr d u) ∧
      (∀ i x, x < c → T.e (A a i) x = T.e (A a' i) x) ∧
      (∀ j x, x < c → T.e (B b j) x = T.e (B b' j) x) ∧
      (∀ z ∈ T.tr d u, c < z) ∧
      (q = false → Together T A B a' b' c u)

theorem repeat_cut (L : Scale I ℵ₀) :
    ∃ g, ∀ d, High ℵ₀ d → Closes d g → CanRepeat T A B d := by
  let C := fun r : I =>
    Iio r × Bool × (K → Key r) × (J → Key r) × (J → List (Iio r))
  let P := fun (r : I) (v : C r) (u : I) =>
    ∃ a b, u ≤ a ∧ u ≤ b ∧
      (∀ i, T.rep (v.2.2.1 i) (A a i)) ∧
      (∀ j, T.rep (v.2.2.2.1 j) (B b j)) ∧
      (∀ j, (v.2.2.2.2 j).map Subtype.val = T.tr u (B b j)) ∧
      (∀ x, r < x → x < u → ∀ z ∈ T.tr x u, v.1.val < z) ∧
      (v.2.1 = false → Together T A B a b v.1.val u)
  obtain ⟨g,hg⟩ := reflection L (C := C)
    (fun r => by have := L.cnt r; unfold C; infer_instance) P
  refine ⟨g,?_⟩
  intro d hd hcl a b ha hb c hc ht q he
  obtain ⟨s,hs,hs'⟩ := T.high hd _ hc 0
  obtain ⟨r,hr,hrd⟩ := hd.between le_rfl (max_lt hs hc)
  obtain ⟨hsr,hcr⟩ := max_lt_iff.mp hr
  choose ka hka using fun i => T.code (hrd.le.trans (ha.trans (A.up a i).le))
  choose kb hkb using fun j => T.code (hrd.le.trans (hb.trans (B.up b j).le))
  choose l hl using fun j => list_code (l := T.tr d (B b j)) (b := r)
    (fun z hz => (ht _ z hz).trans hcr)
  let v : C r := (⟨c,hcr⟩,q,ka,kb,l)
  have pp : P r v d := ⟨a,b,ha,hb,hka,hkb,hl,fun x hx hxd =>
    (hs' x (hsr.trans hx) hxd).1,he⟩
  obtain ⟨u,hu,a',b',ha',hb',hka',hkb',hl',hs',he'⟩ := (hg d hcl r hrd v).1 pp d
  have hh : ∀ z ∈ T.tr d u, c < z := hs' d hrd hu
  refine ⟨u,a',b',hu,ha',hb',?_,fun i x hx => T.matching (hka i) (hka' i) (hx.trans hcr),
    fun j x hx => T.matching (hkb j) (hkb' j) (hx.trans hcr),hh,he'⟩
  intro j
  have hsame : T.tr u (B b' j) = T.tr d (B b j) := (hl' j).symm.trans (hl j)
  rw [← hsame]
  exact (T.split hu (hb'.trans (B.up _ _).le) hc (by rw [hsame]; exact ht j) hh).1

theorem together_cut {d a b : I} (hd : High ℵ₀ d) (ha : d ≤ a) (hb : d ≤ b) :
    ∃ c < d, Together T A B a b c d := by
  obtain ⟨c,hc,h⟩ := below_family hd (K := K × J)
    (fun p x => T.e (A a p.1) x = T.e (B b p.2) x)
    (fun p => T.agree hd (ha.trans (A.up _ _).le) (hb.trans (B.up _ _).le))
  exact ⟨c,hc,fun i j x hx hx' => h x hx hx' (i,j)⟩

omit [WellFoundedLT I] in
theorem short_traces {d : I} (hd : High ℵ₀ d) (b : I) :
    ∃ c < d, ∀ j z, z ∈ T.tr d (B b j) → z < c := by
  obtain ⟨w,hw⟩ := hd.below le_rfl
  choose g hg hh using fun j => below_list hd (T.low (y := B b j) hw)
  obtain ⟨c,hc,h⟩ := hd.bound (lt_aleph0_of_finite J) g hg
  exact ⟨c,hc,fun j z hz => (hh j z hz).trans (h j)⟩

end

/-! ## Prescribing comparison runs -/

section

open Cardinal

variable {I : Type} [LinearOrder I]
variable {K J : Type} [Finite K] [Finite J] [WellFoundedLT I]
variable (T : Trace I) (A : Rows I K) (B : Rows I J)

/-- Comparison word on the old part of a trace, before the final descent
from the chosen limit. -/
def headWord (T : Trace I) (A : Rows I K) (B : Rows I J) (d a b : I) (i : K) (j : J) :=
  T.bits (A a i) (B b j) (T.tr d (B b j))

def CanExtend (T : Trace I) (A : Rows I K) (B : Rows I J) (d : I) : Prop :=
  ∀ a b, d ≤ a → d ≤ b → ∀ r < d, ∀ q : Bool,
    ∃ a' b', d ≤ a' ∧ d ≤ b' ∧
      (∀ i x, x < r → T.e (A a i) x = T.e (A a' i) x) ∧
      ∀ i j, ∃ l : List Bool, l ≠ [] ∧ (∀ z ∈ l, z = q) ∧
        headWord T A B d a' b' i j = headWord T A B d a b i j ++ l

/-- Adaptation of Moore's extension lemma. The false run is enforced
by agreement. For the true run we raise the lower ranks, keeping an
arbitrarily long prescribed initial segment of them. -/
theorem can_extend {d : I} (hd : High ℵ₀ d) (hrep : CanRepeat T A B d)
    (hra : ∀ r < d, ∃ c, r < c ∧ c < d ∧ CanRaise T A c) :
    CanExtend T A B d := by
  intro a b ha hb r hr q
  obtain ⟨g,hg,ht⟩ := short_traces T B hd b
  obtain ⟨w,hw,hw'⟩ := together_cut T A B hd ha hb
  let v := max (max r g) w
  have hv : v < d := max_lt (max_lt hr hg) hw
  have h1 : r ≤ v := (le_max_left _ _).trans (le_max_left _ _)
  have h2 : g ≤ v := (le_max_right _ _).trans (le_max_left _ _)
  obtain ⟨c,hvc,hc,hraise⟩ := hra v hv
  obtain ⟨u,s,t,hu,hs,hb',hsplit,hs',ht',hh,he⟩ :=
    hrep a b ha hb c hc (fun j z hz => (ht j z hz).trans_le (h2.trans hvc.le)) q
      (fun _ i j x hx hx' => hw' i j x ((le_max_right _ _).trans_lt (hvc.trans hx)) hx')
  have next : ∃ s', d ≤ s' ∧ (∀ i x, x < v → T.e (A a i) x = T.e (A s' i) x) ∧
      ∀ i j z, z ∈ T.tr d u → decide (T.e (B t j) z < T.e (A s' i) z) = q := by
    obtain ⟨w',hw'⟩ := hd.below le_rfl
    cases q with
    | false =>
      refine ⟨s,hu.le.trans hs,fun i x hx => hs' i x (hx.trans hvc),?_⟩
      intro i j z hz
      rw [he rfl i j z (hh _ hz) ((T.low hw' _ hz).trans hu)]
      simp
    | true =>
      let F := fun j => T.e (B t j) '' {z | z ∈ T.tr d u}
      obtain ⟨n,hn⟩ := (Set.finite_iUnion (f := F)
        (fun j => (T.tr d u).finite_toSet.image _)).bddAbove
      obtain ⟨s',hs'',hsame,hhigh⟩ := hraise a (hc.le.trans ha) _ hvc n d
      refine ⟨s',hs''.le,hsame,?_⟩
      intro i j z hz
      have hle : T.e (B t j) z ≤ n := hn (mem_iUnion.mpr ⟨j,⟨z,hz,rfl⟩⟩)
      exact decide_eq_true (hle.trans_lt (hhigh i z (hh z hz).le (T.low hw' _ hz)))
  obtain ⟨s',hds,heq,hq⟩ := next
  refine ⟨s',t,hds,hu.le.trans hb',fun i x hx => heq i x (hx.trans_le h1),?_⟩
  intro i j
  refine ⟨T.bits (A s' i) (B t j) (T.tr d u),?_,?_,?_⟩
  · exact fun hn => T.ne hu (List.map_eq_nil_iff.mp hn)
  · intro z hz
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hz
    exact hq _ _ _ hx
  · unfold headWord
    rw [hsplit,T.bits_append]
    apply congrArg (· ++ _)
    symm
    apply T.bits_eq
    intro z hz
    have hz' := (ht j z hz).trans_le h2
    exact ⟨heq i z hz',ht' j z (hz'.trans hvc)⟩

omit [WellFoundedLT I] [Finite K] [Finite J] in
/-- Appending a false run followed by a true run adds exactly one
oscillation, with last bit true. -/
theorem add_one {d : I} (hex : CanExtend T A B d) {a b r : I}
    (ha : d ≤ a) (hb : d ≤ b) (hr : r < d) :
    ∃ a' b', d ≤ a' ∧ d ≤ b' ∧
      (∀ i x, x < r → T.e (A a i) x = T.e (A a' i) x) ∧
      ∀ i j, score true (headWord T A B d a' b' i j) =
        score true (headWord T A B d a b i j) + 1 ∧
        finish true (headWord T A B d a' b' i j) = true := by
  obtain ⟨a₀,b₀,ha₀,hb₀,he₀,hh₀⟩ := hex a b ha hb r hr false
  obtain ⟨a',b',ha',hb',he',hh'⟩ := hex a₀ b₀ ha₀ hb₀ r hr true
  refine ⟨a',b',ha',hb',fun i x hx => (he₀ _ _ hx).trans (he' _ _ hx),?_⟩
  intro i j
  obtain ⟨v,hv,hu,ev⟩ := hh₀ i j
  obtain ⟨w,hw,hz,ew⟩ := hh' i j
  have ⟨s₁,f₁⟩ := uniform_run hv hu (finish true (headWord T A B d a b i j))
  have ⟨s₂,f₂⟩ := uniform_run hw hz false
  simp only [ew,ev,score_append,finish_append,s₁,f₁,s₂,f₂]
  simp

end

/-! ## Building the progression -/

section

open Cardinal

variable {I : Type} [LinearOrder I]
variable {K J : Type} [Finite K] [Finite J] [WellFoundedLT I]
variable (T : Trace I) (A : Rows I K) (B : Rows I J)

omit [WellFoundedLT I] [Finite K] in
theorem blocks_short {d : I} (hd : High ℵ₀ d) {M : Type} [Finite M] (b : M → I) :
    ∃ r < d, ∀ m j x, x ∈ T.tr d (B (b m) j) → x < r := by
  choose v hv hh using fun m => short_traces T B hd (b m)
  obtain ⟨r,hr,hr'⟩ := hd.bound (lt_aleph0_of_finite M) v hv
  exact ⟨r,hr,fun m j x hx => (hh m j x hx).trans (hr' m)⟩

omit [WellFoundedLT I] [Finite K] in
theorem head_chain {d : I} (hd : High ℵ₀ d) (hex : CanExtend T A B d) (n : ℕ) :
    ∃ (a : I) (b : Fin (n + 1) → I) (s : K → J → ℕ), d ≤ a ∧ (∀ m, d ≤ b m) ∧
      ∀ m i j, score true (headWord T A B d a (b m) i j) = s i j + m.val ∧
        finish true (headWord T A B d a (b m) i j) = true := by
  induction n with
  | zero =>
    obtain ⟨r,hr⟩ := hd.below le_rfl
    obtain ⟨a,b,ha,hb,_,h⟩ := add_one T A B hex (le_refl d) (le_refl d) hr
    refine ⟨a,fun _ => b,fun i j => score true (headWord T A B d a b i j),
      ha,fun _ => hb,?_⟩
    intro m i j
    have hv : m.val = 0 := by omega
    rw [hv]
    exact ⟨rfl,(h i j).2⟩
  | succ n ih =>
    obtain ⟨a,b,s,ha,hb,h⟩ := ih
    obtain ⟨r,hr,hh⟩ := blocks_short T B hd b
    obtain ⟨a',b',ha',hb',he,hs⟩ := add_one T A B hex ha (hb (Fin.last n)) hr
    refine ⟨a',Fin.snoc (α := fun _ => I) b b',s,ha',?_,?_⟩
    · intro m
      refine Fin.lastCases ?_ (fun i => ?_) m
      · rw [Fin.snoc_last]; exact hb'
      · rw [Fin.snoc_castSucc]; exact hb i
    · intro m
      refine Fin.lastCases ?_ (fun u => ?_) m
      · intro i j
        rw [Fin.snoc_last,(hs i j).1,(h (Fin.last n) i j).1]
        exact ⟨rfl,(hs i j).2⟩
      · intro i j
        have hi : headWord T A B d a (b u) i j = headWord T A B d a' (b u) i j :=
          T.bits_eq fun x hx => ⟨he i x (hh u j _ hx),rfl⟩
        rw [Fin.snoc_castSucc,← hi]
        exact h u i j

theorem common_tail {d : I} (hd : High ℵ₀ d) {M : Type} [Finite M] (b : M → I)
    (hb : ∀ m, d ≤ b m) :
    ∃ r < d, ∀ x, r < x → x < d → ∀ m j, T.e (B (b m) j) x = T.e d x := by
  obtain ⟨r,hr,h⟩ := below_family hd (K := M × J)
    (fun p x => T.e (B (b p.1) p.2) x = T.e d x)
    (fun p => T.agree hd ((hb p.1).trans (B.up _ _).le) le_rfl)
  exact ⟨r,hr,fun x hx hx' m j => h x hx hx' (m,j)⟩

def LastRow (T : Trace I) (A : Rows I K) (d : I) : Prop :=
  ∀ a, d ≤ a → ∀ b < d, ∃ r, b < r ∧ (∀ i, A r i < d) ∧
    ∀ i x, x < b → T.e (A a i) x = T.e (A r i) x

theorem pick_cut (L : Scale I ℵ₀) :
    ∃ d, High ℵ₀ d ∧ CanExtend T A B d ∧ LastRow T A d := by
  obtain ⟨f,hf⟩ := final_row T A L
  obtain ⟨g,hg⟩ := interior_raise T A L
  obtain ⟨h,hh⟩ := repeat_cut T A B L
  obtain ⟨d,hd,hcl⟩ := freq_high L short_nat fun x => max (max (f x) (g x)) (h x)
  have hc (x) (hx : x < d) : (f x < d ∧ g x < d) ∧ h x < d := by
    simpa only [max_lt_iff] using hcl x hx
  exact ⟨d,hd,can_extend T A B hd (hh d hd fun x hx => (hc x hx).2)
    (hg d fun x hx => (hc x hx).1.2),hf d (fun x hx => (hc x hx).1.1)⟩

end

/-! ## Simultaneous oscillations -/

section

open Cardinal

variable {I : Type} [LinearOrder I]
variable {K J : Type} [Finite K] [Finite J] [WellFoundedLT I]
variable (T : Trace I) (A : Rows I K) (B : Rows I J)

/-- Moore's simultaneous progression lemma, with repeated coordinates
allowed and arbitrary finite index types. The same lower row is used for
the whole progression. -/
theorem progression (L : Scale I ℵ₀) (n : ℕ) :
    ∃ (r : I) (b : Fin (n+1) → I) (s : K → J → ℕ),
      (∀ m i, A r i < b m) ∧
      ∀ m i j, T.osc (A r i) (B (b m) j) = s i j + m.val := by
  obtain ⟨d,hd,hex,hrow⟩ := pick_cut T A B L
  obtain ⟨a,b,s,ha,hb,h⟩ := head_chain T A B hd hex n
  obtain ⟨v,hv,hh⟩ := blocks_short T B hd b
  obtain ⟨w,hw,he⟩ := common_tail T B hd b hb
  let c := max v w
  have hc : c < d := max_lt hv hw
  obtain ⟨g,hg,ht⟩ := T.high hd _ hc 0
  obtain ⟨r,hr,hr',he'⟩ := hrow a ha _ (max_lt hg hc)
  obtain ⟨hgr,hcr⟩ := max_lt_iff.mp hr
  refine ⟨r,b,fun i j => s i j + score true (T.bits (A r i) d (T.tr (A r i) d)),
    fun m i => (hr' i).trans_le (hb m),?_⟩
  intro m i j
  have hx := hr' i
  have hrx := A.up r i
  have hpre : ∀ z ∈ T.tr d (B (b m) j), z < c :=
    fun z hz => (hh m j _ hz).trans_le (le_max_left _ _)
  have hpost := (ht _ (hgr.trans hrx) hx).1
  have hsplit := (T.split hx ((hb m).trans (B.up _ _).le)
    (hcr.trans hrx) hpre hpost).1
  have hp : T.bits (A r i) (B (b m) j) (T.tr d (B (b m) j)) =
      headWord T A B d a (b m) i j := by
    apply T.bits_eq
    intro z hz
    exact ⟨(he' i z ((hpre _ hz).trans_le (le_max_right _ _))).symm,rfl⟩
  have hu : T.bits (A r i) (B (b m) j) (T.tr (A r i) d) =
      T.bits (A r i) d (T.tr (A r i) d) := by
    apply T.bits_eq
    intro z hz
    exact ⟨rfl,he z ((le_max_right _ _).trans_lt (hpost _ hz))
      ((T.low hrx z hz).trans hx) m j⟩
  unfold Trace.osc
  rw [hsplit,T.bits_append,hp,hu,score_append,(h m i j).1,(h m i j).2,add_right_comm]

end

/-! ## A Fourier argument for dense rotations -/

section

open UnitAddTorus MeasureTheory Metric
variable {K : Type} [Fintype K]

def FreeAngle (v : UnitAddTorus K) : Prop :=
  ∀ n : K → ℤ, (∑ i, n i • v i) = 0 → n = 0

theorem mono_add (n : K → ℤ) (x y : UnitAddTorus K) :
    mFourier n (x + y) = mFourier n x * mFourier n y := by
  simp only [mFourier,ContinuousMap.coe_mk,fourier_apply,Pi.add_apply,smul_add,
    AddCircle.toCircle_add,Circle.coe_mul,Finset.prod_mul_distrib]

theorem mono_trivial {v : UnitAddTorus K} (hv : FreeAngle v) (n : K → ℤ)
    (hn : mFourier n v = 1) : n = 0 := by
  have hp (s : Finset K) :
      ∏ i ∈ s, fourier (n i) (v i) =
      ((AddCircle.toCircle (∑ i ∈ s, n i • v i)) : ℂ) := by
    induction s using Finset.induction_on with
    | empty => simp
    | @insert a s ha ih =>
      rw [Finset.prod_insert ha,Finset.sum_insert ha,AddCircle.toCircle_add,
        Circle.coe_mul,ih,fourier_apply]
  apply hv
  apply AddCircle.injective_toCircle one_ne_zero
  apply Circle.coe_injective
  rw [← hp,AddCircle.toCircle_zero,Circle.coe_one]
  exact hn

/-- A continuous function invariant under a free translation is constant:
translation kills every nonconstant Fourier coefficient. -/
theorem invariant_constant {v : UnitAddTorus K} (hv : FreeAngle v)
    (f : C(UnitAddTorus K, ℂ)) (h : ∀ x, f (v + x) = f x)
    (x y : UnitAddTorus K) : f x = f y := by
  let : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩
  have : Measure.IsAddHaarMeasure (volume : Measure UnitAddCircle) :=
    inferInstanceAs (Measure.IsAddHaarMeasure AddCircle.haarAddCircle)
  have hz (n : K → ℤ) (hn : n ≠ 0) : mFourierCoeff f n = 0 := by
    have e : mFourier (-n) v * mFourierCoeff f n = mFourierCoeff f n := by
      unfold mFourierCoeff
      rw [← integral_const_mul]
      have hs := integral_add_left_eq_self (μ := volume)
        (fun t => mFourier (-n) t • f t) v
      simp only [mono_add,h,smul_eq_mul,mul_assoc] at hs
      exact hs
    by_contra hne
    have he := mul_right_cancel₀ hne (e.trans (one_mul _).symm)
    exact hn (neg_eq_zero.mp (mono_trivial hv _ he))
  have hs : Summable (mFourierCoeff f) :=
    summable_of_ne_finset_zero (s := {0}) (fun n hn => hz n (by simpa using hn))
  have hx := hasSum_mFourier_series_apply_of_summable (f := f) hs x
  have hy := hasSum_mFourier_series_apply_of_summable (f := f) hs y
  apply hx.unique
  apply hy.congr_fun
  intro n
  by_cases hn : n = 0
  · simp [hn,mFourier_zero]
  simp [hz n hn]

theorem dense_turns {v : UnitAddTorus K} (hv : FreeAngle v) :
    DenseRange (fun m : ℤ => m • v) := by
  let s := range (fun m : ℤ => m • v)
  have h0 : (0 : UnitAddTorus K) ∈ s := ⟨0,zero_zsmul v⟩
  have him : (fun x => v + x) '' s = s := by
    ext x
    constructor
    · rintro ⟨_,⟨n,rfl⟩,rfl⟩
      exact ⟨n+1,by simp [add_smul,add_comm]⟩
    · rintro ⟨n,rfl⟩
      exact ⟨(n-1) • v,⟨n-1,rfl⟩,by simp [sub_smul]⟩
  let f : C(UnitAddTorus K, ℂ) := ⟨fun x => (infDist x s : ℂ),
    Complex.continuous_ofReal.comp (continuous_infDist_pt s)⟩
  have h (x : UnitAddTorus K) : f (v + x) = f x := by
    have he := infDist_image (t := s) (x := x) (isometry_add_left v)
    rw [him] at he
    exact congrArg Complex.ofReal he
  intro x
  apply (mem_closure_iff_infDist_zero (s := s) ⟨_,h0⟩).mpr
  exact (Complex.ofReal_injective (invariant_constant hv f h x 0)).trans (infDist_zero_of_mem h0)

end

/-! ## Uniform approximation and independent phases -/

section

open Cardinal
variable {K F : Type} [Fintype K]

theorem uniform_turns {v : UnitAddTorus K} (hv : FreeAngle v)
    {U : Set (UnitAddTorus K)} (ho : IsOpen U) (hn : U.Nonempty) :
    ∃ n : ℕ, ∀ x, ∃ m : Fin (n+1), x + m.val • v ∈ U := by
  let W := fun k : ℤ => {x | x + k • v ∈ U}
  have hw (k) : IsOpen (W k) := ho.preimage (continuous_id.add continuous_const)
  have hc : Set.univ ⊆ ⋃ k, W k := by
    intro x _
    obtain ⟨y,hy⟩ := hn
    obtain ⟨k,hk⟩ := (dense_turns hv).exists_mem_open
      (ho.preimage (continuous_const.add continuous_id : Continuous (fun z => x + z)))
      ⟨y-x,by simpa using hy⟩
    exact mem_iUnion.mpr ⟨k,hk⟩
  obtain ⟨s,hs⟩ := isCompact_univ.elim_finite_subcover W hw hc
  obtain ⟨N,hN⟩ := (s.finite_toSet.image Int.natAbs).bddAbove
  refine ⟨2*N,?_⟩
  intro x
  obtain ⟨k,hk,hu⟩ := mem_iUnion₂.mp (hs (mem_univ (x + N • v)))
  have hb : k.natAbs ≤ N := hN ⟨k,hk,rfl⟩
  let m := ((N : ℤ) + k).toNat
  have he : (m : ℤ) = (N : ℤ) + k := by unfold m; omega
  refine ⟨⟨m,by omega⟩,?_⟩
  change x + m • v ∈ U
  rw [← natCast_zsmul,he,add_smul,natCast_zsmul,← add_assoc]
  exact hu

structure Phases (F : Type) where
  val : F → UnitAddCircle
  free : ∀ {K : Type} [Fintype K] (r : K → F), Function.Injective r →
    FreeAngle (val ∘ r)

theorem real_free (w : Option K → ℝ) (hw : LinearIndependent ℚ w) :
    FreeAngle (fun i => ((w (some i) / w none : ℝ) : UnitAddCircle)) := by
  intro n hn
  have hs (s : Finset K) :
      (∑ i ∈ s, n i • ((w (some i) / w none : ℝ) : UnitAddCircle)) =
      (((∑ i ∈ s, (n i : ℝ) * w (some i)) / w none : ℝ) : UnitAddCircle) := by
    induction s using Finset.induction_on with
    | empty => simp
    | @insert i s hi ih =>
      rw [Finset.sum_insert hi,Finset.sum_insert hi,ih,add_div,AddCircle.coe_add,
        ← AddCircle.coe_zsmul,zsmul_eq_mul,mul_div_assoc]
  rw [hs] at hn
  obtain ⟨m,hm⟩ := (AddCircle.coe_eq_zero_iff _).mp hn
  rw [zsmul_eq_mul,mul_one,eq_div_iff (hw.ne_zero none)] at hm
  let g : Option K → ℚ
    | none => -m
    | some i => n i
  have he : ∑ i, g i • w i = 0 := by
    rw [Fintype.sum_option]
    simp only [g,Rat.smul_def,Rat.cast_neg,Rat.cast_intCast,neg_mul,← hm,neg_add_cancel]
  funext i
  have hi : (n i : ℚ) = 0 := Fintype.linearIndependent_iff.mp hw g he (some i)
  exact_mod_cast hi

theorem phases (h : #F ≤ 𝔠) : Nonempty (Phases F) := by
  have hh : #(Option F) ≤ Module.rank ℚ ℝ := by
    rw [Real.rank_rat_real,mk_option]
    exact (add_le_add h le_rfl).trans (add_one_eq aleph0_le_continuum).le
  obtain ⟨s,hs,hl⟩ := le_rank_iff_exists_linearIndependent.mp hh
  obtain ⟨f⟩ := (Cardinal.le_def _ _).mp hs.ge
  let w : Option F → ℝ := fun i => (f i).val
  have hw : LinearIndependent ℚ w := hl.comp f f.injective
  refine ⟨fun i => ((w (some i) / w none : ℝ) : UnitAddCircle),?_⟩
  intro K _ r hr
  exact real_free (w ∘ Option.map r) (hw.comp _ (Option.map_injective hr))

end

/-! ## Odd turns and even differences -/

section

variable {F K : Type}

def oddTurn (v : UnitAddCircle) (n : ℕ) := (2*n+1) • v

theorem odd_add (v : UnitAddCircle) (a b : ℕ) :
    oddTurn v (a+b) = oddTurn v a + b • ((2 : ℕ) • v) := by
  unfold oddTurn
  rw [smul_smul,← add_smul]
  congr 1
  omega

theorem free_double [Fintype K] {v : UnitAddTorus K} (hv : FreeAngle v) :
    FreeAngle ((2 : ℕ) • v) := by
  intro n hn
  have h : (fun i => n i * 2) = 0 := hv _ (by
    simpa only [Pi.smul_apply,← natCast_zsmul,Nat.cast_two,smul_smul] using hn)
  funext i
  have hh : n i * 2 = 0 := congrFun h i
  change n i = 0
  omega

namespace Phases

variable (P : Phases F)

theorem uniform [Fintype K] {r : K → F} (hr : Function.Injective r)
    (U : K → Set UnitAddCircle) (ho : ∀ i, IsOpen (U i)) (hn : ∀ i, (U i).Nonempty) :
    ∃ n : ℕ, ∀ a : K → ℕ, ∃ m : Fin (n+1), ∀ i,
      oddTurn (P.val (r i)) (a i + m.val) ∈ U i := by
  let V := Set.univ.pi U
  have hv : IsOpen V := isOpen_set_pi (finite_univ) (fun i _ => ho i)
  choose y hy using hn
  obtain ⟨n,h⟩ := uniform_turns (free_double (P.free _ hr)) hv ⟨y,fun i _ => hy i⟩
  refine ⟨n,?_⟩
  intro a
  obtain ⟨m,hm⟩ := h (fun i => oddTurn (P.val (r i)) (a i))
  refine ⟨m,?_⟩
  intro i
  rw [odd_add]
  exact hm i (mem_univ _)

theorem frequent (r : F) {U : Set UnitAddCircle} (ho : IsOpen U) (hn : U.Nonempty)
    (a : ℕ) : ∃ n ≥ a, oddTurn (P.val r) n ∈ U := by
  obtain ⟨_,h⟩ := P.uniform (r := fun _ : Unit => r) (fun _ _ _ => Subsingleton.elim _ _)
    (fun _ => U) (fun _ => ho) (fun _ => hn)
  obtain ⟨m,hm⟩ := h (fun _ => a)
  exact ⟨_,Nat.le_add_right _ _,hm ()⟩

theorem cancel (r : F) {n : ℤ} (h : n • P.val r = 0) : n = 0 := by
  have hh := P.free (fun _ : Unit => r) (fun _ _ _ => Subsingleton.elim _ _) (fun _ => n)
    (by simpa using h)
  exact congrFun hh ()

theorem inject (r : F) {m n : ℤ} (h : m • P.val r = n • P.val r) : m = n :=
  sub_eq_zero.mp (P.cancel r (n := m-n) (by rw [sub_smul,h,sub_self]))

theorem separate (r : F) {a b : ℕ} (h : oddTurn (P.val r) a = oddTurn (P.val r) b) :
    a = b := by
  unfold oddTurn at h
  rw [← natCast_zsmul,← natCast_zsmul _ (2*b+1)] at h
  have := P.inject r h
  omega

end Phases

def evenWindow (v : UnitAddCircle) (M : ℕ) :=
  (fun z : ℤ => (2*z) • v) '' Set.Icc (-(M : ℤ)) (M : ℤ)

theorem even_closed (v : UnitAddCircle) (M : ℕ) : IsClosed (evenWindow v M) :=
  ((Set.finite_Icc _ _).image _).isClosed

theorem even_zero (v : UnitAddCircle) (M : ℕ) : 0 ∈ evenWindow v M :=
  ⟨0,⟨by omega,by omega⟩,by simp⟩

theorem even_diff (v : UnitAddCircle) {a b M : ℕ} (h : a ≤ b + M) (g : b ≤ a + M) :
    oddTurn v a - oddTurn v b ∈ evenWindow v M := by
  refine ⟨(a : ℤ) - b,⟨by omega,by omega⟩,?_⟩
  change (2 * ((a : ℤ) - b)) • v = (2*a+1) • v - (2*b+1) • v
  rw [← natCast_zsmul,← natCast_zsmul _ (2*b+1),← sub_smul]
  congr 1
  omega

theorem Phases.odd_out (P : Phases F) (r : F) (n M : ℕ) :
    oddTurn (P.val r) n ∉ evenWindow (P.val r) M := by
  rintro ⟨z,_,h⟩
  unfold oddTurn at h
  rw [← natCast_zsmul] at h
  have := P.inject r h
  omega

theorem Phases.nonzero (P : Phases F) (r : F) (n : ℕ) : oddTurn (P.val r) n ≠ 0 :=
  fun h => P.odd_out r n 0 (h.symm ▸ even_zero _ _)

end

/-! ## Simultaneous realization beyond a cut -/

section

open Cardinal

variable {I : Type} [LinearOrder I]
variable {J F : Type} [Finite J]
variable (L : Scale I ℵ₀) (T : Trace I) (P : Phases F) (B : Rows I J)

theorem Scale.thin {Y : Type} [Countable Y] (L : Scale I ℵ₀) (f : I → Y) :
    ∃ y, ∀ c, ∃ x, c < x ∧ f x = y := by
  obtain ⟨y,s,_,hs,h⟩ := pick_class L.all le_rfl f mk_le_aleph0
  refine ⟨y,?_⟩
  intro c
  obtain ⟨x,hx,ht⟩ := L.above hs c
  exact ⟨x,ht,h _ hx⟩

/-- One row of requests on separated phases. U depends on the row too. -/
structure Test (I J F K : Type) where
  pos : K → I
  side : K → J
  phase : K → F
  inj : Function.Injective phase
  U : K → Set UnitAddCircle
  op : ∀ k, IsOpen (U k)
  ne : ∀ k, (U k).Nonempty

def Meets {K : Type} (T : Trace I) (P : Phases F) (B : Rows I J)
    (t : Test I J F K) (b : I) : Prop :=
  ∀ i, oddTurn (P.val (t.phase i)) (T.osc (t.pos i) (B b (t.side i))) ∈ t.U i

include L in
/-- Simultaneously hit one of an unbounded family of finite requests.
The extra coordinate of the lower row forces an arbitrary lateness bound. -/
theorem hit [WellFoundedLT I] {K : Type} [Fintype K]
    (t : I → Test I J F K) (ht : ∀ a i, a < (t a).pos i) (f : I → I) :
    ∃ a b, f a < b ∧ Meets T P B (t a) b := by
  choose g hg using fun a => P.uniform (t a).inj (t a).U (t a).op (t a).ne
  obtain ⟨n,hn⟩ := L.thin g
  choose e he he' using hn
  choose w hw using L.next
  let A : Rows I (Option K) := {
    atRow := fun a k => Option.elim k (w (max a (f (e a)))) ((t (e a)).pos)
    up := by
      intro a i
      cases i with
      | none => exact (le_max_left _ _).trans_lt (hw _)
      | some i => exact (he a).trans (ht _ i) }
  obtain ⟨a,b,s,ha,hs⟩ := progression T A B L n
  have hN := hg (e a) (fun i => s (some i) ((t (e a)).side i))
  rw [he' a] at hN
  obtain ⟨m,hm⟩ := hN
  refine ⟨e a,b m,((le_max_right _ _).trans_lt (hw _)).trans (ha m none),?_⟩
  intro i
  change oddTurn _ (T.osc (A a (some i)) (B (b m) ((t (e a)).side i))) ∈ _
  rw [hs]
  exact hm i

include L in
/-- Every finite set of requests strictly above a single cut is met
arbitrarily far out. Otherwise select counterexamples above every cut,
and thin them to a common finite size. -/
theorem mesh_fin [WellFoundedLT I] :
    ∃ c : I, ∀ (n : ℕ) (t : Test I J F (Fin n)), (∀ i, c < t.pos i) →
      ∀ u : I, ∃ b, u < b ∧ Meets T P B t b := by
  by_contra! h
  choose n t ht f hf using h
  obtain ⟨k,hk⟩ := L.thin n
  have bad (a : I) : ∃ (v : Test I J F (Fin k)) (u : I),
      (∀ i, a < v.pos i) ∧ ∀ b, u < b → ¬ Meets T P B v b := by
    obtain ⟨c,hc,he⟩ := hk a
    rw [← he]
    exact ⟨t c,f c,fun i => hc.trans (ht _ i),hf c⟩
  choose v u hv hu using bad
  obtain ⟨a,b,ha,hb⟩ := hit L T P B v hv u
  exact hu a b ha hb

include L in
theorem mesh [WellFoundedLT I] :
    ∃ c : I, ∀ (K : Type) [Finite K] (t : Test I J F K), (∀ i, c < t.pos i) →
      ∀ u : I, ∃ b, u < b ∧ Meets T P B t b := by
  obtain ⟨c,h⟩ := mesh_fin L T P B
  refine ⟨c,?_⟩
  intro K hk t ht u
  let _ := Fintype.ofFinite K
  let e := (Fintype.equivFin K).symm
  let t' : Test I J F (Fin (Fintype.card K)) :=
    ⟨t.pos ∘ e,t.side ∘ e,t.phase ∘ e,t.inj.comp e.injective,t.U ∘ e,
      fun i => t.op _,fun i => t.ne _⟩
  obtain ⟨b,hb,hh⟩ := h _ t' (fun i => ht _) u
  refine ⟨b,hb,?_⟩
  intro i
  obtain ⟨j,rfl⟩ := e.surjective i
  exact hh j

end

/-! ## The layered space -/

section

open Cardinal

abbrev Slot (I : Type) := I × ℕ
abbrev Axis (I : Type) := Option (Slot I × ℕ)
abbrev Patch (I : Type) := Finset (Slot I × ℕ)

/-- Layers k ≤ l use a phase specific to label l. Higher layers use
the common phase indexed by zero. -/
def phase {I : Type} (l : ℕ) (p : Slot I) : Axis I :=
  some (p,if p.2 ≤ l then l + 1 else 0)

theorem phase_slot {I : Type} {l l' : ℕ} {p p' : Slot I} (h : phase l p = phase l' p') :
    p = p' :=
  (Prod.mk.inj (Option.some.inj h)).1

theorem phase_low {I : Type} {l l' : ℕ} {p p' : Slot I}
    (h : phase l p = phase l' p') (ha : p.2 ≤ l) (hb : p'.2 ≤ l') : l = l' := by
  unfold phase at h
  rw [if_pos ha,if_pos hb] at h
  exact Nat.succ.inj (Prod.mk.inj (Option.some.inj h)).2

def install {I : Type} (u : Patch I) (p : Slot I) (n : ℕ) : ℕ :=
  if h : ∃ a, (p,a) ∈ u then h.choose else n

theorem install_image {I : Type} [DecidableEq (Slot I × ℕ)] {s : Finset (Slot I)} {p : Slot I} (hp : p ∈ s)
    (f : Slot I → ℕ) (n : ℕ) :
    install (s.image (fun t => (t,f t))) p n = f p := by
  have h : ∃ a, (p,a) ∈ s.image (fun t => (t,f t)) :=
    ⟨f p,Finset.mem_image.mpr ⟨p,hp,rfl⟩⟩
  rw [install,dif_pos h]
  obtain ⟨t,_,he⟩ := Finset.mem_image.mp h.choose_spec
  obtain ⟨ht,hf⟩ := Prod.mk.inj he
  exact hf.symm.trans (congrArg f ht)

structure Board (I : Type) [LinearOrder I] where
  T : Trace I
  P : Phases (Axis I)
  label : I → ℕ
  patch : I → Patch I
  rich : ∀ a l u, ∃ b, a < b ∧ label b = l ∧ patch b = u

variable {I : Type} [LinearOrder I]

theorem board_exists [WellFoundedLT I] (L : Scale I ℵ₀) (h : #I ≤ 𝔠) :
    Nonempty (Board I) := by
  have hi := L.large.le
  have : Infinite I := aleph0_le_mk_iff.mp hi
  have mul (a b : Cardinal.{0}) (ha : a ≤ #I) (hb : b ≤ #I) : a * b ≤ #I :=
    (mul_le_mul' ha hb).trans (mul_eq_self hi).le
  have hs : #(Slot I × ℕ) ≤ #I := by
    simp only [Slot,mk_prod,lift_id,mk_nat]
    exact mul _ _ (mul _ _ le_rfl hi) hi
  have hp : #(Axis I) ≤ 𝔠 := by
    rw [Axis,mk_option]
    exact (add_le_add (hs.trans h) le_rfl).trans (add_one_eq aleph0_le_continuum).le
  obtain ⟨P⟩ := phases hp
  obtain ⟨T⟩ := trace_exists L
  have hsize : #(I × ℕ × Patch I) ≤ #I := by
    rw [Patch,mk_prod,mk_prod,mk_finset_of_infinite]
    simp only [lift_id,mk_nat]
    exact mul _ _ le_rfl (mul _ _ hi hs)
  obtain ⟨j⟩ := (Cardinal.le_def _ _).mp hsize
  have ne := L.some
  let f := Function.invFun j
  refine ⟨T,P,fun b => (f b).2.1,fun b => (f b).2.2,?_⟩
  intro a l u
  let q (x : I) := j (x,l,u)
  have hq : Function.Injective q := fun _ _ e => (Prod.mk.inj (j.injective e)).1
  have hr : ℵ₀ < #(range q) := by rw [mk_range_eq q hq]; exact L.large
  obtain ⟨_,⟨x,rfl⟩,hx⟩ := L.above hr a
  have hiq : f (q x) = (x,l,u) := Function.leftInverse_invFun j.injective _
  exact ⟨_,hx,congrArg (fun v : I × ℕ × Patch I => v.2.1) hiq,
    congrArg (fun v : I × ℕ × Patch I => v.2.2) hiq⟩

namespace Board

variable (X : Board I)

def index (b : I) (p : Slot I) := install (X.patch b) p (X.T.osc p.1 b)

def cell (b : I) (p : Slot I) : UnitAddCircle :=
  if p.1 < b then oddTurn (X.P.val (phase (X.label b) p)) (X.index b p) else 0

def mark (l : ℕ) : UnitAddCircle := oddTurn (X.P.val none) l

def point (b : I) : Option (Slot I) → UnitAddCircle
  | none => X.mark (X.label b)
  | some p => X.cell b p

theorem cell_zero {b : I} {p : Slot I} (h : b ≤ p.1) : X.cell b p = 0 :=
  if_neg (not_lt.mpr h)

theorem cell_ne {b : I} {p : Slot I} (h : p.1 < b) : X.cell b p ≠ 0 := by
  rw [cell,if_pos h]
  exact X.P.nonzero _ _

theorem inj : Function.Injective X.point := by
  have hk {a b : I} (h : a < b) (e : X.point a = X.point b) : False :=
    X.cell_ne (p := (a,0)) h ((congrFun e (some (a,0))).symm.trans (X.cell_zero le_rfl))
  intro a b e
  exact le_antisymm (le_of_not_gt (fun h => hk h e.symm)) (le_of_not_gt fun h => hk h e)

end Board

end

/-! ## Separating odd and even turns -/

section

open Cardinal

variable {I : Type} [LinearOrder I]
variable (X : Board I)

namespace Board

def except (X : Board I) (b : I) : Finset (Slot I) := (X.patch b).image Prod.fst

theorem unchanged {b : I} {p : Slot I} (h : p ∉ X.except b) :
    X.index b p = X.T.osc p.1 b := by
  apply dif_neg
  rintro ⟨a,ha⟩
  exact h (Finset.mem_image.mpr ⟨(p,a),ha,rfl⟩)

def Near (X : Board I) (a b : I) (M : ℕ) : Prop :=
  ∀ p : Slot I, p.1 < a → p.1 < b → X.index a p ≤ X.index b p + M

theorem near [WellFoundedLT I] (a b : I) : ∃ M, X.Near a b M := by
  obtain ⟨n,hn⟩ := X.T.osc_bound (y := a) (z := b)
  let S := X.except a ∪ X.except b
  obtain ⟨m,hm⟩ := (S.finite_toSet.image (X.index a)).bddAbove
  refine ⟨max m n,?_⟩
  intro p hp hp'
  by_cases h : p ∈ S
  · have : X.index a p ≤ m := hm ⟨p,h,rfl⟩
    omega
  have ha : p ∉ X.except a := fun hk => h (Finset.mem_union_left _ hk)
  have hb : p ∉ X.except b := fun hk => h (Finset.mem_union_right _ hk)
  rw [X.unchanged ha,X.unchanged hb]
  exact (hn _ hp hp').trans (Nat.add_le_add_left (le_max_right m n) _)

theorem bounded_pair [WellFoundedLT I] (a b : I) :
    ∃ M, X.Near a b M ∧ X.Near b a M := by
  obtain ⟨n,hn⟩ := X.near a b
  obtain ⟨m,hm⟩ := X.near b a
  exact ⟨max n m,fun p h h' => (hn _ h h').trans (Nat.add_le_add_left (le_max_left _ _) _),
    fun p h h' => (hm _ h h').trans (Nat.add_le_add_left (le_max_right _ _) _)⟩

omit [LinearOrder I] in
theorem shared (l : ℕ) (p : Slot I) (h : l < p.2) : phase l p = some (p,0) := by
  rw [phase,if_neg h.not_ge]

theorem wall {M : ℕ} {a b : I} (h : X.Near a b M) (g : X.Near b a M)
    {p : Slot I} (ha : p.1 < a) (hb : p.1 < b)
    (h1 : X.label a < p.2) (h2 : X.label b < p.2) :
    X.cell a p - X.cell b p ∈ evenWindow (X.P.val (some (p,0))) M := by
  rw [cell,cell,if_pos ha,if_pos hb,shared _ p h1,shared _ p h2]
  exact even_diff _ (h p ha hb) (g p hb ha)

theorem gap {M : ℕ} {a b : I} {p : Slot I} (ha : p.1 < a) (hb : b ≤ p.1)
    (h1 : X.label a < p.2) :
    X.cell a p - X.cell b p ∉ evenWindow (X.P.val (some (p,0))) M := by
  rw [cell_zero _ hb,sub_zero,cell,if_pos ha,shared _ p h1]
  exact X.P.odd_out _ _ _

end Board

end

/-! ## Finite changes and projections onto fresh coordinates -/

section

open Cardinal

variable {I : Type} [LinearOrder I]
variable (X : Board I)

/-- Outside a bounded root the finite exceptions in a thinned family
eventually disappear at each fixed coordinate. -/
theorem clean_tail (L : Scale I ℵ₀) (f : I → Finset (Slot I)) :
    ∃ (r : I) (q : I → I), (∀ i, i < q i) ∧
      ∀ p : Slot I, r < p.1 → ∃ t : I, ∀ b, t < b → p ∉ f (q b) := by
  obtain ⟨s,_,hs,R,hr⟩ := thin_core le_rfl L.all f
  obtain ⟨r,h⟩ := L.bigger (fun x : R => x.val.1) mk_le_aleph0
  choose q hq hq' using L.above hs
  refine ⟨r,q,hq',?_⟩
  intro p hp
  by_cases ex : ∃ i ∈ s, p ∈ f i
  · obtain ⟨i,hi,hf⟩ := ex
    refine ⟨i,?_⟩
    intro b hb hh
    have hm := hr.2 i hi _ (hq b) (hb.trans (hq' b)).ne p hf hh
    exact hp.not_gt (h ⟨p,hm⟩)
  exact ⟨r,fun b _ hh => ex ⟨_,hq b,hh⟩⟩

variable {J : Type} [Finite J]

/-- If the phase indices of a finite list of requested coordinates
are distinct, they can be realized together arbitrarily late. -/
def Flexible (X : Board I) (B : Rows I J) (l : J → ℕ) (c : I) : Prop :=
  ∀ (K : Type) [Finite K] (p : K → Slot I) (j : K → J),
    (∀ i, c < (p i).1) → Function.Injective (fun i => phase (l (j i)) (p i)) →
    ∀ U : K → Set UnitAddCircle, (∀ i, IsOpen (U i)) → (∀ i, (U i).Nonempty) →
    ∀ t, ∃ b, t < b ∧ ∀ i, X.cell (B b (j i)) (p i) ∈ U i

theorem flexible [WellFoundedLT I] (L : Scale I ℵ₀) (B : Rows I J) (l : J → ℕ)
    (hl : ∀ b j, X.label (B b j) = l j) : ∃ c, Flexible X B l c := by
  let _ := Fintype.ofFinite J
  let f (i : I) := Finset.univ.biUnion fun j => X.except (B i j)
  obtain ⟨r,q,hq,h⟩ := clean_tail L f
  let B' : Rows I J := ⟨fun i => B (q i),fun i j => (hq i).trans (B.up _ j)⟩
  obtain ⟨c,hc⟩ := mesh L X.T X.P B'
  refine ⟨max r c,?_⟩
  intro K hk p j hp hin U ho hn t
  choose u hu using fun i => h (p i) (max_lt_iff.mp (hp i)).1
  obtain ⟨z,hz⟩ := L.bigger (fun i => max (u i) (p i).1) mk_le_aleph0
  let T : Test I J (Axis I) K :=
    ⟨fun i => (p i).1,j,fun i => phase (l (j i)) (p i),hin,U,ho,hn⟩
  obtain ⟨b,hb,hh⟩ := hc K T (fun i => (max_lt_iff.mp (hp i)).2) (max z t)
  obtain ⟨hzb,htb⟩ := max_lt_iff.mp hb
  refine ⟨q b,htb.trans (hq b),?_⟩
  intro i
  obtain ⟨hu',hp'⟩ := max_lt_iff.mp ((hz i).trans hzb)
  have he : p i ∉ X.except (B (q b) (j i)) := fun hi =>
    hu i b hu' (Finset.mem_biUnion.mpr ⟨_,Finset.mem_univ _,hi⟩)
  rw [Board.cell,if_pos (hp'.trans (B'.up b (j i))),X.unchanged he,hl]
  exact hh i

end

/-! ## Basic neighborhoods and nonseparability -/

section

open TopologicalSpace

/-- A countable basis of nonempty windows. -/
structure Windows where
  U : ℕ → Set UnitAddCircle
  op : ∀ n, IsOpen (U n)
  ne : ∀ n, (U n).Nonempty
  inside : ∀ (x : UnitAddCircle) (s : Set UnitAddCircle), IsOpen s → x ∈ s →
    ∃ n, x ∈ U n ∧ U n ⊆ s

theorem windows : Nonempty Windows := by
  obtain ⟨s,hs,h0,hb⟩ := exists_countable_basis UnitAddCircle
  obtain ⟨u,hu,_⟩ := hb.exists_subset_of_mem_open (mem_univ (0 : UnitAddCircle)) isOpen_univ
  obtain ⟨f,rfl⟩ := hs.exists_eq_range ⟨u,hu⟩
  refine ⟨f,fun n => hb.isOpen (mem_range_self n),fun n =>
    Set.nonempty_iff_ne_empty.mpr (fun he => h0 (he ▸ mem_range_self n)),?_⟩
  intro x s ho hx
  obtain ⟨_,⟨n,rfl⟩,hx',hu⟩ := hb.exists_subset_of_mem_open hx ho
  exact ⟨n,hx',hu⟩

structure Box (I : Type) where
  tag : ℕ
  sites : Finset (Slot I)
  color : Slot I → ℕ

variable {I : Type} [LinearOrder I] (X : Board I) (W : Windows)

def Box.region (U : Box I) (X : Board I) (W : Windows) : Set I :=
  {b | X.mark (X.label b) ∈ W.U U.tag ∧ ∀ p ∈ U.sites, X.cell b p ∈ W.U (U.color p)}

variable [TopologicalSpace I] (hX : IsInducing X.point)
include hX

theorem cont_mark : Continuous (fun b => X.mark (X.label b)) :=
  (continuous_apply none).comp hX.continuous

theorem cont_cell (p : Slot I) : Continuous (fun b => X.cell b p) :=
  (continuous_apply (some p)).comp hX.continuous

theorem open_region (U : Box I) : IsOpen (U.region X W) := by
  have h : U.region X W = (fun b => X.mark (X.label b)) ⁻¹' W.U U.tag ∩
      ⋂ p ∈ U.sites, (fun b => X.cell b p) ⁻¹' W.U (U.color p) := by
    ext x
    simp only [Box.region,Set.mem_ofPred_eq,mem_inter_iff,mem_preimage,mem_iInter]
  rw [h]
  exact ((W.op _).preimage (cont_mark X hX)).inter (isOpen_biInter_finset fun p _ =>
    (W.op _).preimage (cont_cell X hX p))

theorem find_box {s : Set I} (hs : IsOpen s) {x : I} (hx : x ∈ s) :
    ∃ U : Box I, x ∈ U.region X W ∧ U.region X W ⊆ s := by
  obtain ⟨v,hv,rfl⟩ := hX.isOpen_iff.mp hs
  obtain ⟨F,u,ho,h⟩ := isOpen_pi_iff.mp hv (X.point x) hx
  have hw (p : Option (Slot I)) : ∃ n,
      X.point x p ∈ W.U n ∧ (p ∈ F → W.U n ⊆ u p) := by
    by_cases hp : p ∈ F
    · obtain ⟨n,hn,hs⟩ := W.inside _ _ (ho p hp).1 (ho p hp).2
      exact ⟨n,hn,fun _ => hs⟩
    obtain ⟨n,hn,_⟩ := W.inside (X.point x p) _ isOpen_univ (mem_univ _)
    exact ⟨n,hn,fun h' => (hp h').elim⟩
  choose n hn hu using hw
  have hi : Set.InjOn some (some ⁻¹' (F : Set (Option (Slot I)))) := fun _ _ _ _ e => Option.some.inj e
  let T := F.preimage some hi
  refine ⟨⟨n none,T,fun p => n (some p)⟩,⟨hn none,fun p _ => hn (some p)⟩,?_⟩
  intro b hb
  apply h
  intro p hp
  apply hu p hp
  cases p with
  | none => exact hb.1
  | some p => exact hb.2 p ((Finset.mem_preimage (hf := hi)).mpr hp)

theorem nonsep (L : Scale I ℵ₀) : ¬ SeparableSpace I := by
  intro hs
  obtain ⟨s,hc,hd⟩ := exists_countable_dense I
  obtain ⟨r,hr⟩ := L.bound (Cardinal.mk_le_aleph0_iff.mpr hc.to_subtype)
  obtain ⟨a,ha⟩ := L.next r
  let p : Slot I := (r,0)
  obtain ⟨x,hx,h⟩ := hd.exists_mem_open
    (isOpen_compl_singleton.preimage (cont_cell X hX p)) ⟨a,X.cell_ne ha⟩
  exact h (X.cell_zero (hr _ hx).le)

end

/-! ## Hereditary Lindelöfness -/

section

open Cardinal

variable {I : Type} [LinearOrder I]
variable (X : Board I)
variable (W : Windows)

variable {μ : Cardinal.{0}} {K : Type}

theorem CoreAt.avoid {f : I → Finset K} {t : Set I} {R : Finset K}
    (h : CoreAt f t R) (L : Scale I μ) {s : Set K} (hs : #s ≤ μ) :
    ∃ a : I, ∀ i ∈ t, a < i → ∀ k ∈ f i, k ∈ s → k ∈ R := by
  let B (k : K) := {i ∈ t | k ∈ f i ∧ k ∉ R}
  have small (k : K) (_ : k ∈ s) : #(B k) ≤ μ := by
    have hh : (B k).Subsingleton := by
      rintro i ⟨hi,hik,hn⟩ j ⟨hj,hjk,_⟩
      exact by_contra fun ne => hn (h.2 i hi j hj ne k hik hjk)
    have _ := hh.finite.to_subtype
    exact (lt_aleph0_of_finite _).le.trans L.inf
  obtain ⟨a,ha⟩ := L.bound (small_biUnion hs L.inf B small)
  refine ⟨a, fun i hi hlt k hk hs' => ?_⟩
  by_contra hn
  exact hlt.not_gt (ha i (mem_biUnion hs' (show i ∈ B k from ⟨hi,hk,hn⟩)))

def lowSlots (b : I) : Set (Slot I) := {p | p.1 ≤ b}

theorem slot_count (L : Scale I ℵ₀) (b : I) : (lowSlots b).Countable := by
  have h : (Iic b).Countable := countable_coe_iff.mp (mk_le_aleph0_iff.mp (L.before b))
  have he : lowSlots b = Iic b ×ˢ (Set.univ : Set ℕ) := by
    ext p
    simp [lowSlots]
  rw [he]
  exact h.prod countable_univ

/-- A later row must enter an earlier prescribed neighborhood. On the
root we make the requests identical. Off the root, use the tail theorem
with just one column. -/
theorem later [WellFoundedLT I] (L : Scale I ℵ₀) (f : I → I) (U : I → Box I)
    (hf : ∀ i, i < f i) (hu : ∀ i, f i ∈ (U i).region X W) :
    ∃ i j, f i < j ∧ f j ∈ (U i).region X W := by
  obtain ⟨t,_,ht,R,hR⟩ := thin_core le_rfl L.all (fun i => (U i).sites)
  let key := fun i => (X.label (f i),(U i).tag,fun p : R => (U i).color p.val)
  obtain ⟨k,s,hs,hb,hk⟩ := pick_class ht le_rfl key mk_le_aleph0
  choose q hq hq' using L.above hb
  let B : Rows I Unit := ⟨fun r _ => f (q r),fun r _ => (hq' r).trans (hf _)⟩
  have hl (b : I) (j : Unit) : X.label (B b j) = k.1 :=
    congrArg Prod.fst (hk _ (hq b))
  obtain ⟨c,hc⟩ := flexible X L B (fun _ => k.1) hl
  obtain ⟨a,ha⟩ := hR.avoid L (mk_le_aleph0_iff.mpr (slot_count L c).to_subtype)
  obtain ⟨i,hi,hai⟩ := L.above hb a
  let F := (U i).sites \ R
  have high (p : F) : c < p.val.1 := by
    have ⟨h1,h2⟩ := Finset.mem_sdiff.mp p.property
    exact lt_of_not_ge (fun h => h2 (ha _ (hs hi) hai _ h1 h))
  obtain ⟨b,hb',h⟩ := hc F Subtype.val (fun _ => ()) high
    (fun _ _ he => Subtype.ext (phase_slot he)) (fun p => W.U ((U i).color p.val))
    (fun _ => W.op _) (fun _ => W.ne _) (f i)
  have he := (hk i hi).trans (hk _ (hq b)).symm
  obtain ⟨htag,hcol⟩ := Prod.mk.inj (Prod.mk.inj he).2
  refine ⟨i,q b,hb'.trans (hq' b),?_,?_⟩
  · rw [htag]
    exact (hu _).1
  intro p hp
  by_cases hmem : p ∈ R
  · have eq : (U i).color p = (U (q b)).color p := congrFun hcol ⟨p,hmem⟩
    rw [eq]
    exact (hu _).2 _ (hR.1 _ (hs (hq b)) hmem)
  exact h ⟨p,Finset.mem_sdiff.mpr ⟨hp,hmem⟩⟩

include W in
theorem hereditary [WellFoundedLT I] [TopologicalSpace I] (hX : IsInducing X.point)
    (L : Scale I ℵ₀) (s : Set I) : IsLindelof s := by
  apply isLindelof_iff_countable_subcover.mpr
  intro Y U ho hcover
  rcases s.eq_empty_or_nonempty with rfl | hn
  · exact ⟨∅,countable_empty,empty_subset _⟩
  obtain ⟨x,hx⟩ := hn
  obtain ⟨y,hy⟩ := mem_iUnion.mp (hcover hx)
  have point (z : I) : ∃ (i : Y) (V : Box I), z ∈ s →
      z ∈ V.region X W ∧ V.region X W ⊆ U i := by
    by_cases hz : z ∈ s
    · obtain ⟨i,hi⟩ := mem_iUnion.mp (hcover hz)
      obtain ⟨V,hv,hu⟩ := find_box X W hX (ho i) hi
      exact ⟨i,V,fun _ => ⟨hv,hu⟩⟩
    exact ⟨y,⟨0,∅,fun _ => 0⟩,fun h => (hz h).elim⟩
  choose k V h using point
  by_contra hbad
  have miss (a : I) : ∃ b ∈ s, ∀ z ≤ a, b ∉ U (k z) := by
    by_contra! h'
    have hc : (Iic a).Countable := countable_coe_iff.mp (mk_le_aleph0_iff.mp (L.before a))
    apply hbad
    refine ⟨_,hc.image k,?_⟩
    intro b hb
    obtain ⟨z,hz,hu⟩ := h' b hb
    exact mem_biUnion (mem_image_of_mem k (show z ∈ Iic a from hz)) hu
  choose f hf hg using miss
  have gt (i) : i < f i := lt_of_not_ge (fun hle =>
    hg i _ hle ((h _ (hf i)).2 (h _ (hf i)).1))
  obtain ⟨i,j,hij,hm⟩ := later X W L f (V ∘ f) gt (fun i => (h _ (hf i)).1)
  exact hg j _ hij.le ((h _ (hf i)).2 hm)

end

/-! ## What can be required inside a dense set -/

section

def side {A : Type} (i : Bool) (x : A × A) := if i then x.2 else x.1

def join {A : Type} (g : Bool → A) := (g false,g true)

theorem side_join {A : Type} (g : Bool → A) (i : Bool) : side i (join g) = g i := by
  cases i <;> rfl

theorem join_side {A : Type} (x : A × A) : join (fun i => side i x) = x := rfl

theorem side_cont {A : Type} [TopologicalSpace A] (i : Bool) :
    Continuous (side (A := A) i) := by
  cases i
  · exact continuous_fst
  exact continuous_snd

open Cardinal

variable {I : Type} [LinearOrder I]
variable (X : Board I)
variable (W : Windows)

/-- The finite edits make any finite pattern available arbitrarily high
at every label compatible with the label window. -/
theorem realize (L : Scale I ℵ₀) (U : Box I) (a : I) {l : ℕ}
    (hl : X.mark l ∈ W.U U.tag) :
    ∃ b, a < b ∧ X.label b = l ∧ b ∈ U.region X W := by
  choose f _ hf using fun p => X.P.frequent (phase l p)
    (W.op (U.color p)) (W.ne _) 0
  obtain ⟨t,ht⟩ := L.bigger (fun p : U.sites => p.val.1) mk_le_aleph0
  obtain ⟨b,hb,hbl,hp⟩ := X.rich (max a t) l (U.sites.image fun p => (p,f p))
  obtain ⟨hab,htb⟩ := max_lt_iff.mp hb
  refine ⟨b,hab,hbl,hbl.symm ▸ hl,?_⟩
  intro p h
  rw [Board.cell,if_pos ((ht ⟨p,h⟩).trans htb),hbl,Board.index,hp,install_image h f (X.T.osc p.1 b)]
  exact hf p

variable [TopologicalSpace I] (hX : IsInducing X.point)

/-- Open requirements that force the ordinal to exceed a and the label
to be at least N. -/
def above (X : Board I) (W : Windows) (U : Box I) (a : I) (N : ℕ) : Set I :=
  U.region X W ∩ {b | X.mark (X.label b) ∉ X.mark '' Iio N} ∩
    {b | X.cell b (a,0) ≠ 0}

include hX in
theorem open_above (U : Box I) (a : I) (N : ℕ) : IsOpen (above X W U a N) := by
  have h := ((finite_Iio N).image X.mark).isClosed.isOpen_compl
  exact ((open_region X W hX U).inter (h.preimage (cont_mark X hX))).inter
    (isOpen_ne_fun (cont_cell X hX _) continuous_const)

omit [TopologicalSpace I] in
theorem above_label (L : Scale I ℵ₀) (U : Box I) (a : I) (N : ℕ) (M : ℕ) :
    ∃ x ∈ above X W U a N, M ≤ X.label x := by
  obtain ⟨l,hl,hh⟩ := X.P.frequent none (W.op U.tag) (W.ne _) (max N M)
  obtain ⟨x,hx,hxl,hr⟩ := realize X W L U a hh
  refine ⟨x,⟨⟨hr,?_⟩,X.cell_ne hx⟩,hxl.symm ▸ ((le_max_right N M).trans hl)⟩
  rintro ⟨m,hm,he⟩
  have h : m = X.label x := X.P.separate none he
  exact (show m < N from hm).not_ge (h.trans hxl ▸ (le_max_left N M).trans hl)

include hX in
theorem dense_choice (L : Scale I ℵ₀) (Q : Bool → Box I) (a : I) (N : ℕ)
    {D : Set (I × I)} (hd : Dense D) :
    ∃ x ∈ D, X.label x.1 ≠ X.label x.2 ∧
      ∀ i, a < side i x ∧ N ≤ X.label (side i x) ∧ side i x ∈ (Q i).region X W := by
  obtain ⟨b,hb,_⟩ := above_label X W L (Q false) a N N
  obtain ⟨c,hc,hl⟩ := above_label X W L (Q true) a N (X.label b + 1)
  have ho := ((open_above X W hX (Q false) a N).prod (open_above X W hX (Q true) a N)).inter
    (isOpen_ne_fun ((cont_mark X hX).comp continuous_fst) ((cont_mark X hX).comp continuous_snd))
  have neq : X.mark (X.label b) ≠ X.mark (X.label c) :=
    fun e => (Nat.lt_of_succ_le hl).ne (X.P.separate none e)
  obtain ⟨x,hx,⟨h1,h2⟩,h3⟩ := hd.exists_mem_open ho ⟨(b,c),⟨hb,hc⟩,neq⟩
  refine ⟨x,hx,fun e => h3 (congrArg X.mark e),?_⟩
  intro i
  have h : side i x ∈ above X W (Q i) a N := by
    cases i
    · exact h1
    exact h2
  exact ⟨lt_of_not_ge (fun h' => h.2 (X.cell_zero h')),
    le_of_not_gt fun h' => h.1.2 ⟨_,h',rfl⟩,h.1.1⟩

end

/-! ## Choosing separated pairs -/

section

open Cardinal

variable {I : Type} [LinearOrder I]
variable (X : Board I)
variable (W : Windows)

theorem spread [WellFoundedLT I] (L : Scale I ℵ₀) (f : I → I) :
    ∃ q : I → I, (∀ a, a < q a) ∧ ∀ a b, a < b → f (q a) < q b := by
  have step (b : I) (prev : Iio b → I) :
      ∃ c, b < c ∧ ∀ i, f (prev i) < c := by
    obtain ⟨c,h⟩ := L.bigger (f ∘ prev) (mk_le_aleph0_iff.mpr (L.cnt b))
    obtain ⟨u,hu⟩ := L.next (max b c)
    exact ⟨u,(le_max_left _ _).trans_lt hu,
      fun i => (h i).trans ((le_max_right _ _).trans_lt hu)⟩
  choose pick h1 h2 using step
  let go (b : I) (recFn : ∀ i : I, i < b → I) :=
    pick b fun i => recFn i.val i.property
  let q := wellFounded_lt.fix (C := fun _ : I => I) go
  have eq (b) : q b = pick b (fun i => q i.val) := WellFounded.fix_eq _ _ _
  refine ⟨q,fun a => (h1 a _).trans_eq (eq a).symm,?_⟩
  intro a b h
  exact (h2 b (fun i => q i.val) ⟨a,h⟩).trans_eq (eq b).symm

structure Band {I : Type} [LinearOrder I] (X : Board I) where
  row : Rows I Bool
  l : Bool → ℕ
  distinct : Function.Injective l
  same : ∀ b i, X.label (row b i) = l i
  M : ℕ
  near : ∀ b i j, X.Near (row b i) (row b j) M
  before : ∀ a b, a < b → ∀ i j, row a i < row b j

theorem bands [WellFoundedLT I] [TopologicalSpace I] (hX : IsInducing X.point)
    (L : Scale I ℵ₀) (Q : Bool → Box I) (N : ℕ) {D : Set (I × I)} (hd : Dense D) :
    ∃ Y : Band X, (∀ i, N ≤ Y.l i) ∧
      ∀ b, join (Y.row b) ∈ D ∧ ∀ i, Y.row b i ∈ (Q i).region X W := by
  choose x hx hn hh using fun a => dense_choice X W hX L Q a N hd
  choose M hM hM' using fun a => X.bounded_pair (x a).1 (x a).2
  let key := fun a => (M a,fun i => X.label (side i (x a)))
  obtain ⟨⟨m,l⟩,hm⟩ := L.thin key
  choose g hg he using hm
  obtain ⟨q,hq,hb⟩ := spread L (fun i => max (x (g i)).1 (x (g i)).2)
  let r := g ∘ q
  have hr (i) : i < r i := (hq _).trans (hg _)
  have heq (i) : M (r i) = m ∧ (fun k => X.label (side k (x (r i)))) = l :=
    Prod.mk.inj (he (q i))
  let B : Rows I Bool :=
    ⟨fun i k => side k (x (r i)),fun i k => (hr i).trans (hh _ k).1⟩
  have hl (b i) : X.label (B b i) = l i := congrFun (heq b).2 i
  obtain ⟨a⟩ := L.some
  have hi : Function.Injective l := by
    intro i j e
    have h := (hl a i).trans (e.trans (hl a j).symm)
    cases i <;> cases j
    · rfl
    · exact (hn _ h).elim
    · exact (hn _ h.symm).elim
    · rfl
  have before (a b : I) (h : a < b) (i j) : B a i < B b j := by
    have h1 := (hb a b h).trans (hg (q b))
    have h2 : B a i < r b := by
      cases i
      · exact (max_lt_iff.mp h1).1
      exact (max_lt_iff.mp h1).2
    exact h2.trans (hh _ _).1
  have near (b : I) (i j) : X.Near (B b i) (B b j) m := by
    rw [← (heq b).1]
    cases i <;> cases j
    · exact fun _ _ _ => Nat.le_add_right _ _
    · exact hM _
    · exact hM' _
    exact fun _ _ _ => Nat.le_add_right _ _
  refine ⟨⟨B,l,hi,hl,m,near,before⟩,?_,?_⟩
  · intro i
    exact (hh (r a) i).2.1.trans_eq (hl a i)
  exact fun b => ⟨hx _,fun i => (hh _ _).2.2⟩

end

/-! ## Discreteness and simultaneous approximation in the square -/

section

open Cardinal

variable {I : Type} [LinearOrder I]
variable (X : Board I)
variable (W : Windows)

namespace Band

variable {X : Board I} (Y : Band X)
def selected := range (fun a => join (Y.row a))

theorem strict (a : I) : ∃ i j, Y.row a i < Y.row a j := by
  rcases lt_trichotomy (Y.row a false) (Y.row a true) with h | h | h
  · exact ⟨false,true,h⟩
  · have he := (Y.same a false).symm.trans ((congrArg X.label h).trans (Y.same a true))
    exact Bool.false_ne_true (Y.distinct he) |>.elim
  exact ⟨true,false,h⟩

/-- The marker at the lower ordinal of a chosen pair sees a nonzero
odd multiple. All other pairs have difference in one fixed finite set
of even multiples at that same coordinate. -/
theorem discrete [TopologicalSpace I] (hX : IsInducing X.point) :
    DiscreteTopology Y.selected := by
  apply discreteTopology_subtype_iff'.mpr
  rintro _ ⟨a,rfl⟩
  obtain ⟨i,j,h⟩ := Y.strict a
  let p : Slot I := (Y.row a i,max (Y.l i) (Y.l j) + 1)
  have h1 (b) : X.label (Y.row b i) < p.2 := by
    rw [Y.same]
    exact Nat.lt_succ_of_le (le_max_left _ _)
  have h2 (b) : X.label (Y.row b j) < p.2 := by
    rw [Y.same]
    exact Nat.lt_succ_of_le (le_max_right _ _)
  let D (z : I × I) := X.cell (side j z) p - X.cell (side i z) p
  let V := evenWindow (X.P.val (some (p,0))) Y.M
  have hc : Continuous D := ((cont_cell X hX p).comp (side_cont j)).sub
    ((cont_cell X hX p).comp (side_cont i))
  have eq (b : I) : D (join (Y.row b)) = X.cell (Y.row b j) p - X.cell (Y.row b i) p := by
    simp only [D,side_join]
  refine ⟨D ⁻¹' Vᶜ,(even_closed _ _).isOpen_compl.preimage hc,?_⟩
  apply Set.Subset.antisymm
  · rintro _ ⟨hm,⟨b,rfl⟩⟩
    change D (join (Y.row b)) ∉ V at hm
    rw [eq] at hm
    rcases lt_trichotomy b a with hb | rfl | hb
    · rw [X.cell_zero (Y.before b a hb j i).le,X.cell_zero (Y.before b a hb i i).le,
        sub_zero] at hm
      exact (hm (even_zero _ _)).elim
    · exact rfl
    exact (hm (X.wall (Y.near b j i) (Y.near b i j)
      (Y.before a b hb i j) (Y.before a b hb i i) (h2 b) (h1 b))).elim
  · apply singleton_subset_iff.mpr
    refine ⟨?_,mem_range_self _⟩
    change D (join (Y.row a)) ∉ V
    rw [eq]
    exact X.gap h le_rfl (h2 a)

end Band

def BoundedLayer (Q : Bool → Box I) (N : ℕ) : Prop :=
  ∀ i, ∀ p ∈ (Q i).sites, p.2 ≤ N

def HitsTail (X : Board I) (W : Windows) (E : Set (I × I)) (c : I) (N : ℕ) : Prop :=
  ∀ Q : Bool → Box I, BoundedLayer Q N →
    ∃ z ∈ E, ∀ i, ∀ p ∈ (Q i).sites,
      c < p.1 → X.cell (side i z) p ∈ W.U ((Q i).color p)

theorem tail_hit [WellFoundedLT I] (L : Scale I ℵ₀) (Y : Band X) {N : ℕ}
    (hm : ∀ i, N ≤ Y.l i) : ∃ c, HitsTail X W Y.selected c N := by
  obtain ⟨c,h⟩ := flexible X L Y.row Y.l Y.same
  refine ⟨c,?_⟩
  intro Q hQ
  let S (i : Bool) := (Q i).sites.filter (fun p => c < p.1)
  let K := Σ i, ↥(S i)
  let p : K → Slot I := fun k => k.2.val
  have gt (k : K) : c < (p k).1 := (Finset.mem_filter.mp k.2.property).2
  have low (k : K) : (p k).2 ≤ Y.l k.1 :=
    (hQ k.1 _ (Finset.mem_filter.mp k.2.property).1).trans (hm k.1)
  have inj : Function.Injective (fun k : K => phase (Y.l k.1) (p k)) := by
    rintro ⟨i,a⟩ ⟨j,b⟩ e
    have he : i = j := Y.distinct (phase_low e (low ⟨i,a⟩) (low ⟨j,b⟩))
    subst j
    have ha : a = b := Subtype.ext (phase_slot e)
    rw [ha]
  obtain ⟨b,_,hb⟩ := h K p Sigma.fst gt inj
    (fun k => W.U ((Q k.1).color (p k))) (fun _ => W.op _) (fun _ => W.ne _) c
  refine ⟨join (Y.row b),mem_range_self b,?_⟩
  intro i z hz hzc
  rw [side_join]
  exact hb ⟨i,⟨z,Finset.mem_filter.mpr ⟨hz,hzc⟩⟩⟩

end

/-! ## One round of the selection argument -/

section

open Cardinal

variable {I : Type} [LinearOrder I]
variable (X : Board I)
variable (W : Windows)

/-- A label window and a finite graph giving requests in a bounded
initial segment. -/
abbrev Low (b : I) := {u : Patch I // ∀ p ∈ u, p.1.1 ≤ b}

theorem low_count (L : Scale I ℵ₀) (b : I) : Countable (Low b) := by
  have hc := countable_ofPred_finite_subset ((slot_count L b).prod
    (countable_univ (α := ℕ)))
  have f : ((fun u : Low b => (u.val : Set (Slot I × ℕ))) ''
      (Set.univ : Set (Low b))).Countable := by
    apply hc.mono
    rintro _ ⟨u,_,rfl⟩
    exact ⟨u.val.finite_toSet,fun p hp => ⟨u.property _ hp,mem_univ _⟩⟩
  have h : Function.Injective (fun u : Low b => (u.val : Set (Slot I × ℕ))) :=
    fun _ _ e => Subtype.ext (Finset.coe_injective e)
  exact countable_univ_iff.mp (by simpa only [Set.preimage_image_eq _ h] using f.preimage h)

theorem enumerate (L : Scale I ℵ₀) (b : I) :
    ∃ (V : ℕ → Bool → Box I) (n : ℕ → ℕ),
      ∀ (Q : Bool → Box I) (N : ℕ), ∃ m, n m = N ∧
        ∀ i x, x ∈ (V m i).region X W → X.mark (X.label x) ∈ W.U (Q i).tag ∧
          ∀ p ∈ (Q i).sites, p.1 ≤ b → X.cell x p ∈ W.U ((Q i).color p) := by
  have := low_count L b
  have ne : Nonempty (Low b) := ⟨⟨∅,by simp⟩⟩
  obtain ⟨f,hf⟩ := exists_surjective_nat (ℕ × (Bool → ℕ × Low b))
  let unpack (u : ℕ × Low b) : Box I :=
    ⟨u.1,u.2.val.image Prod.fst,fun p => install u.2.val p 0⟩
  refine ⟨fun m i => unpack ((f m).2 i),fun m => (f m).1,?_⟩
  intro Q N
  let S (i : Bool) := (Q i).sites.filter fun p => p.1 ≤ b
  let u (i : Bool) : Low b :=
    ⟨(S i).image (fun p => (p,(Q i).color p)),by
      intro v hv
      obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp hv
      exact (Finset.mem_filter.mp hp).2⟩
  obtain ⟨m,hm⟩ := hf (N,fun i => ((Q i).tag,u i))
  refine ⟨m,?_,?_⟩
  · exact congrArg Prod.fst hm
  intro i x
  simp only [hm]
  intro h
  refine ⟨h.1,?_⟩
  intro p hp hpb
  have ha : p ∈ S i := Finset.mem_filter.mpr ⟨hp,hpb⟩
  have hb : p ∈ (u i).val.image Prod.fst :=
    Finset.mem_image.mpr ⟨(p,(Q i).color p),Finset.mem_image.mpr ⟨p,ha,rfl⟩,rfl⟩
  have he : install (u i).val p 0 = (Q i).color p := install_image ha (Q i).color 0
  rw [← he]
  exact h.2 _ hb

def Selections [TopologicalSpace I] (D E : ℕ → Set (I × I)) :=
  ∀ n, E n ⊆ D n ∧ DiscreteTopology (E n)

def Round (X : Board I) (W : Windows) (b c : I) (E : ℕ → Set (I × I)) :=
  ∀ (Q : Bool → Box I) (N : ℕ), ∃ m, HitsTail X W (E m) c N ∧
    ∀ z ∈ E m, ∀ i, X.mark (X.label (side i z)) ∈ W.U (Q i).tag ∧
      ∀ p ∈ (Q i).sites, p.1 ≤ b → X.cell (side i z) p ∈ W.U ((Q i).color p)

theorem one_round [WellFoundedLT I] [TopologicalSpace I] (hX : IsInducing X.point)
    (L : Scale I ℵ₀) (D : ℕ → Set (I × I)) (hd : ∀ n, Dense (D n)) (b : I) :
    ∃ (c : I) (E : ℕ → Set (I × I)), b < c ∧ Selections D E ∧ Round X W b c E := by
  obtain ⟨V,n,h⟩ := enumerate X W L b
  choose Y hl hy using fun m => bands X W hX L (V m) (n m) (hd m)
  choose g hg using fun m => tail_hit X W L (Y m) (hl m)
  obtain ⟨c,hc⟩ := L.bigger (fun i => max b (g i)) mk_le_aleph0
  refine ⟨c,fun m => (Y m).selected,(max_lt_iff.mp (hc 0)).1,?_,?_⟩
  · intro m
    refine ⟨?_,(Y m).discrete hX⟩
    rintro _ ⟨a,rfl⟩
    exact (hy m a).1
  intro Q N
  obtain ⟨m,hm,hh⟩ := h Q N
  refine ⟨m,?_,?_⟩
  · rw [← hm]
    intro U hU
    obtain ⟨z,hz,hu⟩ := hg m U hU
    exact ⟨z,hz,fun i p hp hx => hu i p hp (((max_lt_iff.mp (hc m)).2).trans hx)⟩
  rintro _ ⟨a,rfl⟩ i
  rw [side_join]
  exact hh i _ ((hy m a).2 i)

end

/-! ## Countably many rounds and the example -/

section

open Cardinal

variable {I : Type} [LinearOrder I]
variable (X : Board I)
variable (W : Windows)

theorem finite_request {f : ℕ → I} (hf : Monotone f) (Q : Bool → Box I) :
    ∃ r N : ℕ, BoundedLayer Q N ∧ ∀ i, ∀ p ∈ (Q i).sites,
      p.1 ≤ f r ∨ f (r+1) < p.1 := by
  have step (x : I) : ∃ t : ℕ, ∀ u ≥ t, x ≤ f u ∨ f (u+1) < x := by
    by_cases h : ∃ k, x ≤ f k
    · obtain ⟨k,hk⟩ := h
      exact ⟨k,fun _ hu => .inl (hk.trans (hf hu))⟩
    exact ⟨0,fun u _ => .inr (lt_of_not_ge (fun hh => h ⟨_,hh⟩))⟩
  choose t ht using step
  let S := (Q false).sites ∪ (Q true).sites
  have hs (i) (p) (hp : p ∈ (Q i).sites) : p ∈ S := by
    cases i
    · exact Finset.mem_union_left _ hp
    exact Finset.mem_union_right _ hp
  obtain ⟨r,hr⟩ := (S.finite_toSet.image (fun p => t p.1)).bddAbove
  obtain ⟨N,hN⟩ := (S.finite_toSet.image Prod.snd).bddAbove
  exact ⟨r,N,fun i p hp => hN ⟨p,hs i p hp,rfl⟩,
    fun i p hp => ht _ _ (hr ⟨p,hs i p hp,rfl⟩)⟩

variable [TopologicalSpace I]

theorem rounds_dense (hX : IsInducing X.point)
    {f : ℕ → I} (hf : Monotone f) (E : ℕ → ℕ → Set (I × I))
    (h : ∀ n, Round X W (f n) (f (n+1)) (E n)) :
    Dense (⋃ m, E (Nat.unpair m).1 (Nat.unpair m).2) := by
  apply dense_iff_inter_open.mpr
  rintro U ho ⟨⟨x,y⟩,hu⟩
  obtain ⟨s,t,hs,ht,hx,hy,hst⟩ := isOpen_prod_iff.mp ho _ _ hu
  obtain ⟨A,_,ha⟩ := find_box X W hX hs hx
  obtain ⟨B,_,hb⟩ := find_box X W hX ht hy
  let Q : Bool → Box I := fun i => if i then B else A
  obtain ⟨r,N,hl,hf'⟩ := finite_request hf Q
  obtain ⟨m,hm,hb'⟩ := h r Q N
  obtain ⟨z,hz,hz'⟩ := hm Q hl
  have mem (i : Bool) : side i z ∈ (Q i).region X W := by
    obtain ⟨ht,hs⟩ := hb' z hz i
    refine ⟨ht,?_⟩
    intro p hp
    exact (hf' i p hp).elim (hs p hp) (hz' i p hp)
  refine ⟨z,hst ⟨ha (mem false),hb (mem true)⟩,mem_iUnion.mpr ⟨Nat.pair r m,?_⟩⟩
  rw [Nat.unpair_pair]
  exact hz

include W in
/-- Split the dense sets into countably many infinite sequences.
Each round can handle all bounded requests from earlier rounds
together with arbitrary fresh requests above its output cut. -/
theorem selective [WellFoundedLT I] (hX : IsInducing X.point)
    (L : Scale I ℵ₀) : IsDSeparable (I × I) := by
  intro D hd
  choose c E hc he hh using fun n => one_round X W hX L (fun m => D (Nat.pair n m))
    (fun _ => hd _)
  obtain ⟨a⟩ := L.some
  let f : ℕ → I := Nat.rec a c
  have hm : Monotone f := (strictMono_nat_of_lt_succ (f := f) fun n => hc n (f n)).monotone
  let G (n) := E n (f n)
  refine ⟨fun m => G (Nat.unpair m).1 (Nat.unpair m).2,?_,
    rounds_dense X W hX hm G (fun n => hh n (f n))⟩
  intro m
  have h := he (Nat.unpair m).1 (f (Nat.unpair m).1) (Nat.unpair m).2
  simpa only [Nat.pair_unpair] using h

omit [TopologicalSpace I] [LinearOrder I] in
theorem witness : ∃ (Y : Type) (t : TopologicalSpace Y),
    letI : TopologicalSpace Y := t
    RegularSpace Y ∧ (∀ S : Set Y, IsLindelof S) ∧
      ¬ TopologicalSpace.SeparableSpace Y ∧ IsDSeparable (Y × Y) := by
  let Z := (Order.succ ℵ₀).ord.ToType
  have L : Scale Z ℵ₀ := scale_succ le_rfl
  have hsize : #Z ≤ 𝔠 := by
    rw [show Z = (Order.succ ℵ₀).ord.ToType from rfl,mk_ord_toType]
    exact Order.succ_le_iff.mpr aleph0_lt_continuum
  obtain ⟨Y⟩ := board_exists L hsize
  obtain ⟨W'⟩ := windows
  let : TopologicalSpace Z := TopologicalSpace.induced Y.point inferInstance
  have hY : IsInducing Y.point := IsInducing.induced _
  exact ⟨Z,inferInstance,hY.regularSpace,hereditary Y W' hY L,
    nonsep Y hY L,selective Y W' hY L⟩

end

end LayeredMoore

end

theorem OMA.solution : type_of% @OMA.S_mo_330808.main := by
  exact LayeredMoore.witness
