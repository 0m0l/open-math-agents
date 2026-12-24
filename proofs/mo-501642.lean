import OMAStatements.S_mo_501642
import Mathlib

namespace OMA_H_O
open OMA.S_mo_501642.PrikryCollapse

variable {K L : Type} [LinearOrder K]

theorem crefl (c : Col K L) : c ≤ c := fun _ _ h => h
theorem ctrans {e d c : Col K L} (h1 : e ≤ d) (h2 : d ≤ c) : e ≤ c :=
  fun x v h => h1 x v (h2 x v h)

open Classical in
noncomputable def fill (hm : ∀ a : K, ∃ b, a < b) (c : Col K L) (S : Finset K) (v : Bool × L) :
    Col K L :=
  ⟨fun y => if c.val y = none ∧ y ∈ S then some v else c.val y, by
    obtain ⟨a, ha⟩ := c.bounded
    have hne : (insert a S).Nonempty := ⟨a, Finset.mem_insert_self _ _⟩
    obtain ⟨b, hb⟩ := hm ((insert a S).max' hne)
    refine ⟨b, fun x hx => ?_⟩
    have h1 : ∀ z ∈ insert a S, z < x := fun z hz =>
      lt_of_le_of_lt (Finset.le_max' _ z hz) (lt_of_lt_of_le hb hx)
    have h2 : x ∉ S := fun h => lt_irrefl x (h1 x (Finset.mem_insert_of_mem h))
    have h3 := ha x (h1 a (Finset.mem_insert_self _ _)).le
    simp [h2, h3]⟩

theorem fill_le (hm : ∀ a : K, ∃ b, a < b) (c : Col K L) (S : Finset K) (v : Bool × L) :
    fill hm c S v ≤ c := by
  intro x u h
  simp [fill, h]

theorem fill_val (hm : ∀ a : K, ∃ b, a < b) (c : Col K L) (S : Finset K) (v : Bool × L)
    (y : K) (h : c.val y = none) (hy : y ∈ S) : (fill hm c S v).val y = some v := by
  simp [fill, h, hy]

theorem fill_none (hm : ∀ a : K, ∃ b, a < b) (c : Col K L) (S : Finset K) (v : Bool × L)
    (y : K) (h : c.val y = none) (hy : y ∉ S) : (fill hm c S v).val y = none := by
  simp [fill, h, hy]

def T (b : Bool) : Name K L := fun c y => ∃ l, c.val y = some (b, l)

theorem T_mono {b : Bool} {d c : Col K L} (h : d ≤ c) {y : K} (hy : T b c y) : T b d y := by
  obtain ⟨l, hl⟩ := hy
  exact ⟨l, h _ _ hl⟩

theorem T_excl {b b' : Bool} {c : Col K L} {y : K} (h : T b c y) (h' : T b' c y) : b = b' := by
  obtain ⟨l, hl⟩ := h
  obtain ⟨m, hm⟩ := h'
  rw [hl] at hm
  simp at hm
  exact hm.1

theorem T_of (hm : ∀ a : K, ∃ b, a < b) (l : L) (b : Bool) (c : Col K L) (y : K)
    (h : ∀ d ≤ c, ¬ T (!b) d y) : T b c y := by
  rcases hv : c.val y with _ | ⟨b', m⟩
  · exact absurd ⟨l, fill_val hm c {y} (!b, l) y hv (by simp)⟩ (h _ (fill_le hm c {y} (!b, l)))
  · by_cases hb : b' = b
    · subst hb; exact ⟨m, hv⟩
    · have : b' = !b := by cases b <;> cases b' <;> simp_all
      subst this
      exact absurd ⟨m, hv⟩ (h c (crefl c))

theorem T_reg (hm : ∀ a : K, ∃ b, a < b) (l : L) (b : Bool) : RegularName (T b : Name K L) := by
  intro c x
  refine ⟨fun h d hd => ⟨d, crefl d, T_mono hd h⟩, fun h => T_of hm l b c x ?_⟩
  intro d hd hT
  obtain ⟨e, he, hh⟩ := h d hd
  have := T_excl hh (T_mono he hT)
  cases b <;> simp at this

theorem T_neg (hm : ∀ a : K, ∃ b, a < b) (l : L) :
    negName (T true : Name K L) = T false := by
  funext c x
  apply propext
  constructor
  · intro h
    exact T_of hm l false c x h
  · intro h d hd h'
    have := T_excl (T_mono hd h) h'
    simp at this

theorem g_reg (A : Set K) : RegularName (ground A : Name K L) := fun c _ =>
  ⟨fun h d _ => ⟨d, crefl d, h⟩, fun h => (h c (crefl c)).choose_spec.2⟩

theorem and_reg (b : Bool) (hT : RegularName (T b : Name K L)) (A : Set K) :
    RegularName (fun d x => (T b : Name K L) d x ∧ (ground A : Name K L) d x) := by
  intro c x
  refine ⟨fun h d hd => ⟨d, crefl d, T_mono hd h.1, h.2⟩, fun h => ⟨(hT c x).2 ?_, ?_⟩⟩
  · intro d hd
    obtain ⟨e, he, h1, _⟩ := h d hd
    exact ⟨e, he, h1⟩
  · exact (h c (crefl c)).choose_spec.2.2

variable {U : Measure K}

theorem big_mono (W : Extension U L) {d c : Col K L} (h : d ≤ c) {A : Name K L}
    (hA : W.big c A) : W.big d A :=
  (W.regular d A).2 fun e he => (W.regular c A).1 hA e (ctrans he h)

theorem big_excl (hm : ∀ a : K, ∃ b, a < b) (l : L) (W : Extension U L) {c : Col K L}
    {b b' : Bool} (h : W.big c (T b)) (h' : W.big c (T b')) : b = b' := by
  by_contra hne
  have h1 := W.meet c _ _ (T_reg hm l b) (T_reg hm l b') h h'
  have h2 : (fun d x => (T b : Name K L) d x ∧ (T b' : Name K L) d x) = ground ∅ := by
    funext d x
    apply propext
    exact ⟨fun h => hne (T_excl h.1 h.2), fun h => False.elim h⟩
  rw [h2] at h1
  exact W.proper c h1

theorem nomax (U : Measure K) : ∀ a : K, ∃ b, a < b := by
  intro a
  by_contra h
  push_neg at h
  apply U.proper
  refine U.up _ _ (U.tails a) ?_
  intro x hx
  exact absurd hx (not_lt.2 (h x))

def D [Nonempty K] (W : Extension U L) (enum : L → Col K L) (i : L) (p : P U) (q : Iter W) :
    Prop :=
  q.base ≤ enum i ∧ InQuot p q ∧ ∃ b x, x ∈ p.stem ∧ W.big q.base (T b) ∧
    q.base.val x = some (!b, i) ∧
    (∀ c ≤ q.base, ∀ s, q.stem c s → ∀ y ∈ s, y ≤ x) ∧
    ∀ c ≤ q.base, ∀ y, q.tail c y → T b c y

theorem key [Nonempty K] (W : Extension U L) (h : P U) (w q : Iter W) (hw : w ≤ q)
    (hq : InQuot h w) (b : Bool) (x y : K) (hy : y ∈ h.stem) (hxy : x < y)
    (hs : ∀ c ≤ q.base, ∀ s, q.stem c s → ∀ y ∈ s, y ≤ x)
    (ht : ∀ c ≤ q.base, ∀ y, q.tail c y → T b c y) :
    ∃ c ≤ w.base, T b c y := by
  obtain ⟨v, hv1, hv2⟩ := hq h ⟨⟨fun _ h => h, fun x h1 h2 => absurd h1 h2⟩, fun _ h => h⟩
  obtain ⟨d1, hd1, u, hu⟩ := v.dense v.base (crefl _)
  obtain ⟨d2, hd2, sw, hsw⟩ := w.dense d1 (ctrans hd1 hv1.1)
  have h2w : d2 ≤ w.base := ctrans hd2 (ctrans hd1 hv1.1)
  obtain ⟨d3, hd3, sq, hsq⟩ := q.dense d2 (ctrans h2w hw.1)
  have h3w : d3 ≤ w.base := ctrans hd3 h2w
  have h3v : d3 ≤ v.base := ctrans hd3 (ctrans hd2 hd1)
  have hu3 : v.stem d3 u := v.mono d1 hd1 d3 (ctrans hd3 hd2) u hu
  have hw3 : w.stem d3 sw := w.mono d2 h2w d3 hd3 sw hsw
  have e1 := hv2.2 d3 h3v u h.stem hu3 rfl
  have e2 := hv1.2 d3 h3v u sw hu3 hw3
  have e3 := hw.2 d3 h3w sw sq hw3 hsq
  have hyu : y ∈ u := e1.1.1 hy
  have h3q := ctrans h3w hw.1
  have hyq : y ∉ sq := fun hh => absurd (hs d3 h3q sq hsq y hh) (not_le.2 hxy)
  refine ⟨d3, h3w, ht d3 h3q y ?_⟩
  by_cases hyw : y ∈ sw
  · exact (e3.1.2 y hyw hyq).1
  · exact e3.2 y (e2.1.2 y hyu hyw).1

theorem dens [Nonempty K] (W : Extension U L) (enum : L → Col K L) (i : L) (p : P U) :
    ∃ r ≤ p, ∃ q, D W enum i r q := by
  have hm := nomax U
  obtain ⟨d, hd, b, hb⟩ : ∃ d ≤ enum i, ∃ b, W.big d (T b) := by
    obtain ⟨d, hd, h⟩ := W.ultra (enum i) (T true) (T_reg hm i true)
    rw [T_neg hm i] at h
    rcases h with h | h
    · exact ⟨d, hd, _, h⟩
    · exact ⟨d, hd, _, h⟩
  obtain ⟨a, ha⟩ := d.bounded
  obtain ⟨x, hxp, hax⟩ : ∃ x, x ∈ p.tail ∧ a < x := by
    by_contra hne
    push_neg at hne
    apply U.proper
    refine U.up _ _ (U.meet _ _ p.large (U.tails a)) ?_
    rintro x ⟨h1, h2⟩
    exact absurd h2 (not_lt.2 (hne x h1))
  let r : P U :=
    { stem := insert x p.stem
      tail := p.tail ∩ {y | x < y}
      large := U.meet _ _ p.large (U.tails x)
      above := by
        rintro y ⟨h1, h2⟩ z hz
        rcases Finset.mem_insert.1 hz with rfl | hz
        · exact h2
        · exact p.above y h1 z hz }
  have hrp : r ≤ p := by
    refine ⟨⟨Finset.subset_insert _ _, ?_⟩, fun _ h => h.1⟩
    intro z hz hz'
    rcases Finset.mem_insert.1 hz with rfl | hz
    · exact ⟨hxp, p.above _ hxp⟩
    · exact absurd hz hz'
  let d' := fill hm d {x} (!b, i)
  have hd' : d' ≤ d := fill_le _ _ _ _
  have hreg := T_reg (K := K) hm i b
  let q : Iter W := fixed W d' r.stem _ (and_reg b hreg r.tail)
    (W.meet _ _ _ hreg (g_reg _) (big_mono W hd' hb) (W.extendsU _ _ r.large))
    (fun _ _ y hy => r.above y hy.2)
  refine ⟨r, hrp, q, ctrans hd' hd, ?_, b, x, Finset.mem_insert_self _ _, big_mono W hd' hb,
    fill_val hm d {x} _ x (ha x hax.le) (by simp), ?_, fun c _ y hy => hy.1⟩
  · intro r' hr'
    let d2 := fill hm d' r'.stem (b, i)
    have hd2 : d2 ≤ d' := fill_le _ _ _ _
    refine ⟨fixed W d2 r'.stem _ (and_reg b hreg r'.tail)
      (W.meet _ _ _ hreg (g_reg _) (big_mono W (ctrans hd2 hd') hb) (W.extendsU _ _ r'.large))
      (fun _ _ y hy => r'.above y hy.2), ⟨hd2, ?_⟩, ⟨?_, ?_⟩⟩
    · intro c hc t s ht hs
      have ht' : t = r'.stem := ht
      have hs' : s = r.stem := hs
      subst ht' hs'
      refine ⟨⟨hr'.1.1, ?_⟩, fun y hy => ⟨hy.1, hr'.2 hy.2⟩⟩
      intro y hy hyr
      obtain ⟨h1, h2⟩ := hr'.1.2 y hy hyr
      have hxy : x < y := h1.2
      refine ⟨⟨⟨i, hc _ _ (fill_val hm d' r'.stem _ y ?_ hy)⟩, h1⟩, h2⟩
      exact fill_none hm d {x} _ y (ha y (hax.trans hxy).le) (by simpa using hxy.ne')
    · intro y v h
      exact absurd h (by simp [embed, fixed, emptyCol])
    · intro c hc t s ht hs
      have ht' : t = r'.stem := ht
      have hs' : s = r'.stem := hs
      subst ht' hs'
      exact ⟨⟨fun _ h => h, fun y h1 h2 => absurd h1 h2⟩, fun y hy => hy.2⟩
  · intro c _ s hs y hy
    have hs' : s = insert x p.stem := hs
    subst hs'
    rcases Finset.mem_insert.1 hy with rfl | hy
    · exact le_rfl
    · exact (p.above x hxp y hy).le

theorem fin [Nonempty K] (W : Extension U L) (enum : L → Col K L) : Refines W enum := by
  have hm := nomax U
  refine ⟨D W enum, dens W enum, fun i p q h => ⟨h.1, h.2.1⟩, ?_⟩
  rintro i j hij p q r t ⟨_, _, b, x, hx, hb, hv, hs, ht⟩ ⟨_, _, b', y, hy, hb', hv', hs', ht'⟩
    h hp hr w hq hwt hin
  have hbb : b = b' := big_excl hm i W (big_mono W hq.1 hb) (big_mono W hwt.1 hb')
  subst hbb
  have h1 := hq.1 _ _ hv
  have h2 := hwt.1 _ _ hv'
  rcases lt_trichotomy x y with hxy | hxy | hxy
  · obtain ⟨c, hc, hT⟩ := key W h w q hq hin b x y (hr.1.1 hy) hxy hs ht
    have := T_excl hT ⟨j, hc _ _ h2⟩
    cases b <;> simp at this
  · subst hxy
    rw [h1] at h2
    simp at h2
    exact hij h2
  · obtain ⟨c, hc, hT⟩ := key W h w t hwt hin b y x (hp.1.1 hx) hxy hs' ht'
    have := T_excl hT ⟨i, hc _ _ h1⟩
    cases b <;> simp at this

end OMA_H_O

theorem OMA.solution : type_of% @OMA.S_mo_501642.main := by
  intro K L _ _ _ _ _ _ _ U W enum _
  exact OMA_H_O.fin W enum
