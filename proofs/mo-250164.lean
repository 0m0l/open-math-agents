/-
SPDX-License-Identifier: Apache-2.0
Formal statement by @petepp2 (upstream commit 9b270d40f230dc83af2b3bf507c5cde01932bc32).
Proof from @bufoproover (PR #201393, commit 5506b5607e98fd48f5206d10fb100523f7261e74).
Source: https://github.com/bufoproover/open-math-agents/blob/5506b5607e98fd48f5206d10fb100523f7261e74/proofs/mo-250164.lean
Changes: added source attribution and normalized line endings.
-/

import OMAStatements.S_mo_250164

namespace OMA.S_mo_250164

open Ordinal Cardinal
universe u
abbrev O := (Ordinal.omega (1 : Ordinal.{u})).ToType

lemma smallPred (i : O) : (Set.Iio i).Countable := by
  change Countable {y : O // y < i}
  apply Cardinal.mk_le_aleph0_iff.mp
  have e := Ordinal.typein_lt_type (LT.lt (α := O)) i
  rw [Ordinal.type_toType] at e
  simpa only [Cardinal.lt_omega_iff_card_lt, Ordinal.card_typein, Cardinal.lt_aleph_one_iff] using e

lemma smallIic (x : O) : (Set.Iic x).Countable := by
  rw [← Set.Iio_insert]
  exact (smallPred x).insert x

lemma countBound (s : Set O) (hs : s.Countable) : ∃ x : O, ∀ y ∈ s, y < x := by
  by_contra! h
  have hC : (Set.univ : Set O).Countable := by
    have heq : (Set.univ : Set O) = ⋃ y ∈ s, Set.Iic y := by ext x; simpa using h x
    rw [heq]
    exact hs.biUnion (fun x _ => smallIic x)
  have small : Cardinal.mk O ≤ ℵ₀ := Cardinal.mk_le_aleph0_iff.mpr (Set.countable_univ_iff.mp hC)
  simp [O] at small

def Stat (s : Set O) := ∀ F : O → O, ∃ d ∈ s, (∃ b, b < d) ∧ ∀ a < d, F a < d

lemma statTail (i : O) : Stat (Set.Ioi i) := by
  classical
  intro F
  have h (x : O) : ∃ z, x < z ∧ ∀ y ≤ x, F y < z := by
    obtain ⟨z,hz⟩ := countBound _ (((smallIic x).image F).insert x)
    exact ⟨z,hz _ (Set.mem_insert _ _), fun y hy => hz _ (Set.mem_insert_of_mem _ ⟨y,hy,rfl⟩)⟩
  choose step hinc hstep using h
  let a : ℕ → O := fun n => step^[n] i
  have ha (n : ℕ) : a (n+1) = step (a n) := Function.iterate_succ_apply' ..
  let B := {z : O | ∀ n, a n < z}
  obtain ⟨u,hu⟩ := countBound _ (Set.countable_range a)
  obtain ⟨d,hd,hmin⟩ := wellFounded_lt.has_min B ⟨u, fun n => hu _ ⟨n,rfl⟩⟩
  refine ⟨d,hd 0,⟨i,hd 0⟩,fun y hy => ?_⟩
  have hn := fun hb => hmin y hb hy
  change ¬∀ n, a n < y at hn
  push Not at hn
  obtain ⟨n,hn⟩ := hn
  exact (hstep _ _ hn).trans (ha n ▸ hd (n+1))

lemma statUnion {s : ℕ → Set O} {t : Set O} (ht : Stat t) (h : t ⊆ ⋃ n, s n) : ∃ n, Stat (s n) := by
  classical
  by_contra! hn
  simp only [Stat, not_forall] at hn
  choose fs hfs using hn
  choose F hF using fun x => countBound _ (Set.countable_range (fun n => fs n x))
  obtain ⟨d,hd,hb,hFd⟩ := ht F
  obtain ⟨n,hdn⟩ := Set.mem_iUnion.mp (h hd)
  exact hfs n ⟨d,hdn,hb,fun a ha => (hF a _ ⟨n,rfl⟩).trans (hFd a ha)⟩

lemma pairEmb {s : Set O.{u}} (hn : ¬s.Countable) : Nonempty ((O.{u} × Bool) ↪ s) := by
  change Cardinal.mk (O × Bool) ≤ Cardinal.mk s
  have h2 : (2 : Cardinal.{u}) ≤ ℵ_ 1 := le_trans (Cardinal.natCast_le_aleph0 (n := 2)) Cardinal.aleph0_lt_aleph_one.le
  simp [Cardinal.mk_prod, O, Cardinal.mul_eq_left (Cardinal.aleph0_lt_aleph_one.le) h2 (by norm_num), lt_iff_not_ge, Cardinal.mk_le_aleph0_iff, hn]

lemma splitStat : ∃ S : (O.{u} × Bool) → Set O.{u}, (∀ i, Stat (S i)) ∧ Pairwise (fun i j => Disjoint (S i) (S j)) := by
  classical
  have hh (x : O.{u}) : Nonempty ((Set.Iio x) ↪ ℕ) := by
    obtain ⟨f,hf⟩ := (smallPred x).to_subtype.exists_injective_nat
    exact ⟨⟨f,hf⟩⟩
  let e := fun x => Classical.choice (hh x)
  let P (i : O) (n : ℕ) : Set O := {x | ∃ h : i < x, e x ⟨i,h⟩ = n}
  have hi (i : O) : ∃ n, Stat (P i n) := by
    apply statUnion (statTail i)
    intro x hx
    exact Set.mem_iUnion.mpr ⟨_,hx,rfl⟩
  choose num hnum using hi
  have hU : ∃ n, ¬ (num ⁻¹' {n}).Countable := by
    by_contra! hN
    have h : (Set.univ : Set O).Countable := (Set.countable_iUnion hN).mono (by intro x _; exact Set.mem_iUnion.mpr ⟨num x,rfl⟩)
    obtain ⟨d,hd⟩ := countBound _ h
    exact (lt_irrefl d) (hd d trivial)
  obtain ⟨n,hn⟩ := hU
  obtain ⟨g⟩ := pairEmb hn
  refine ⟨fun i => P (g i) n, fun i => ?_, ?_⟩
  · have e' : num (g i) = n := (g i).property
    simpa only [e'] using hnum (g i)
  intro i j hij
  apply Set.disjoint_left.mpr
  rintro k ⟨hi,ei⟩ ⟨hj,ej⟩
  apply hij
  apply g.injective
  apply Subtype.ext
  exact congrArg (fun z : Set.Iio k => z.val) ((e k).injective (ei.trans ej.symm))

lemma play {S : Set O.{u}} (hS : Stat S) (base : O) (v : List O → O) :
    ∃ d ∈ S, base < d ∧ (∀ l : List O, (∀ p ∈ l, p < d) → v l < d) ∧
      ∃ seq : ℕ → Set.Iio d, Function.Surjective seq := by
  classical
  have h (x : O) : ∃ z, base < z ∧ ∀ l : List (Set.Iic x), v (l.map Subtype.val) < z := by
    let _ := (smallIic x).to_subtype
    obtain ⟨z,hz⟩ := countBound _ ((Set.countable_range (fun l : List (Set.Iic x) => v (l.map Subtype.val))).insert base)
    exact ⟨z,hz base (Set.mem_insert ..),fun l => hz _ (Set.mem_insert_of_mem _ ⟨l,rfl⟩)⟩
  choose F Fb Fv using h
  obtain ⟨d,hd,⟨b,hb⟩,hF⟩ := hS F
  refine ⟨d,hd,(Fb b).trans (hF _ hb),?_,?_⟩
  · intro l hl
    obtain ⟨x,hx,hle⟩ : ∃ x < d, ∀ a ∈ l, a ≤ x := by
      induction l with
      | nil => exact ⟨b,hb,by simp⟩
      | cons a l ih =>
        obtain ⟨x,hx,hx'⟩ := ih (fun z hz => hl z (.tail _ hz))
        exact ⟨max a x, max_lt (hl a (.head _)) hx, fun z hz => (List.mem_cons.mp hz).elim (fun h => h ▸ le_max_left _ _) (fun h => (hx' z h).trans (le_max_right ..))⟩
    let l' := l.attach.map (fun a => (⟨a.val, hle _ a.property⟩ : Set.Iic x))
    simpa [l',List.map_map,Function.comp_def] using (Fv x l').trans (hF x hx)
  · have hc := (smallPred d).to_subtype
    let _ : Nonempty (Set.Iio d) := ⟨⟨b,hb⟩⟩
    exact exists_surjective_nat _

def Clim (A : Set O) (q : O) := (∃ p, p < q) ∧ ∀ p < q, ∃ a ∈ A, p < a ∧ a < q
structure Tw (S : (O × Bool) → Set O) where
  cap : O
  bits : Set O
  hit : cap ∈ bits
  bound : ∀ a ∈ bits, a ≤ cap
  good : ∀ q ≤ cap, Clim bits q → ∀ i : O × Bool, q ∈ S i → i.1 < q → (i.1 ∈ bits ↔ i.2 = true)
variable {S : (O.{u} × Bool) → Set O.{u}}
instance : PartialOrder (Tw S) where
  le a b := a.cap ≤ b.cap ∧ ∀ i ≤ a.cap, i ∈ a.bits ↔ i ∈ b.bits
  le_refl a := ⟨le_rfl,by simp⟩
  le_trans a b c hab hbc := ⟨hab.1.trans hbc.1,fun i hi => (hab.2 i hi).trans (hbc.2 i (hi.trans hab.1))⟩
  le_antisymm a b hab hba := by
    obtain ⟨ac,A,_,_,_⟩ := a
    obtain ⟨bc,B,_,_,_⟩ := b
    obtain rfl : ac = bc := le_antisymm hab.1 hba.1
    have he : A = B := by ext i; by_cases hh : i ≤ ac; exact hab.2 i hh; grind
    cases he; rfl

lemma twCap {a b : Tw S} (h : a < b) : a.cap < b.cap := by
  apply lt_of_le_of_ne h.le.1
  intro e
  apply h.not_ge
  exact ⟨e.ge,fun i hi => (h.le.2 i (hi.trans e.ge)).symm⟩
instance : WellFoundedLT (Tw S) := ⟨Subrelation.wf (fun h => twCap h) (InvImage.wf Tw.cap wellFounded_lt)⟩
lemma twTree {a b c : Tw S} (ha : a ≤ c) (hb : b ≤ c) : a ≤ b ∨ b ≤ a := by
  have impl {x y : Tw S} (hx : x ≤ c) (hy : y ≤ c) (h : x.cap ≤ y.cap) : x ≤ y :=
    ⟨h,fun i hi => (hx.2 _ hi).trans (hy.2 _ (hi.trans h)).symm⟩
  exact (le_total a.cap b.cap).elim (fun h => Or.inl (impl ha hb h)) (fun h => Or.inr (impl hb ha h))

def twSingle (c : O) : Tw S := ⟨c,{c},rfl,fun i hi => le_of_eq hi,by
  intro q hq h
  obtain ⟨p,hp⟩ := h.1
  obtain ⟨a,rfl,_,h'⟩ := h.2 _ hp
  exact (h'.not_ge hq).elim⟩

def twAdd (x : Tw S) (c : O) (hc : x.cap < c) : Tw S where
  cap := c
  bits := insert c x.bits
  hit := Set.mem_insert ..
  bound i hi := (Set.mem_insert_iff.mp hi).elim le_of_eq (fun h => (x.bound i h).trans hc.le)
  good q hq h i hi hil := by
    have hcq : q ≤ x.cap := by
      by_contra! hn
      obtain ⟨a,ha,hl,hr⟩ := h.2 _ hn
      rcases Set.mem_insert_iff.mp ha with rfl | h'
      · exact hr.not_ge hq
      · exact hl.not_ge (x.bound _ h')
    have h' : Clim x.bits q := ⟨h.1, fun p hp => by
      obtain ⟨a,ha,hl,hr⟩ := h.2 p hp
      exact ⟨a,(Set.mem_insert_iff.mp ha).resolve_left (hr.trans_le hq).ne,hl,hr⟩⟩
    simpa only [Set.mem_insert_iff, (hil.trans_le hq).ne, false_or] using x.good q hcq h' i hi hil

lemma leAdd (x : Tw S) (c : O) (h : x.cap < c) : x ≤ twAdd x c h :=
  ⟨h.le,fun i hi => by change i ∈ x.bits ↔ i ∈ insert c x.bits; simp [(hi.trans_lt h).ne]⟩

lemma twGap (x : Tw S) (q : O) : ∃ z ≥ x, q < z.cap ∧ (x.cap < q → q ∉ z.bits) := by
  obtain ⟨b,hb⟩ := countBound _ ((Set.countable_singleton q).insert x.cap)
  have hx := hb x.cap (Set.mem_insert ..)
  have hq := hb q (Set.mem_insert_of_mem _ rfl)
  refine ⟨twAdd x b hx,leAdd ..,hq,fun h' h => ?_⟩
  exact (Set.mem_insert_iff.mp h).elim hq.ne (fun h => h'.not_ge (x.bound _ h))

lemma twLimit (hdj : Pairwise (fun i j => Disjoint (S i) (S j))) (i : O × Bool) (a : ℕ → Tw S)
    (ha : Monotone a) (hi : i.1 ≤ (a 0).cap) (hb : i.1 ∈ (a 0).bits ↔ i.2 = true)
    (d : O) (hd : d ∈ S i) (hc : ∀ n, (a n).cap < d) (hco : ∀ p < d, ∃ n, p ≤ (a n).cap) :
    ∃ t : Tw S, t.cap = d ∧ ∀ n, a n ≤ t := by
  let A := insert d (⋃ n, (a n).bits)
  have eqAt (m : ℕ) (k : O) (hk : k ≤ (a m).cap) : k ∈ (a m).bits ↔ k ∈ A := by
    simp only [A,Set.mem_insert_iff, (hk.trans_lt (hc m)).ne, false_or,Set.mem_iUnion]
    refine ⟨fun h => ⟨m,h⟩, ?_⟩
    rintro ⟨n,hn⟩
    have hm : a m ≤ a (max m n) := ha (le_max_left ..)
    have hn' : a n ≤ a (max m n) := ha (le_max_right ..)
    exact (hm.2 _ hk).mpr ((hn'.2 _ ((a n).bound _ hn)).mp hn)
  refine ⟨⟨d,A,Set.mem_insert ..,?_,?_⟩,rfl,fun n => ⟨(hc n).le,eqAt n⟩⟩
  · intro k hk
    rcases Set.mem_insert_iff.mp hk with rfl | h
    · exact le_rfl
    · obtain ⟨n,hn⟩ := Set.mem_iUnion.mp h
      exact ((a n).bound _ hn).trans (hc n).le
  · intro q hq cl j hj hlt
    rcases hq.lt_or_eq with hh | rfl
    · obtain ⟨m,hm⟩ := hco _ hh
      have cl' : Clim (a m).bits q := ⟨cl.1, fun p hp => by
        obtain ⟨k,hk,l,r⟩ := cl.2 _ hp
        exact ⟨_,(eqAt _ _ (r.le.trans hm)).mpr hk,l,r⟩⟩
      exact (eqAt _ _ (hlt.le.trans hm)).symm.trans ((a m).good q hm cl' j hj hlt)
    · obtain rfl : j = i := by by_contra hn; exact Set.disjoint_left.mp (hdj hn) hj hd
      exact (eqAt _ _ hi).symm.trans hb

def runFrom {α β : Type*} (s : α) (e : ℕ → β → α → α) : List β → α
  | [] => s
  | q :: l => e l.length q (runFrom s e l)
def hist {β : Type*} (q : ℕ → β) : ℕ → List β
  | 0 => []
  | n+1 => q n :: hist q n
@[simp] lemma hist_length {β : Type*} (q : ℕ → β) (n : ℕ) : (hist q n).length = n := by
  induction n <;> simp_all [hist]

abbrev Fuse (S : (O.{u} × Bool) → Set O.{u}) := ∀ (i : O × Bool) (s : Tw S), i.1 ≤ s.cap → (i.1 ∈ s.bits ↔ i.2 = true) →
    ∀ (E : ℕ → O → Tw S → Tw S), (∀ n q t, t ≤ E n q t) → (∀ n q t, q < (E n q t).cap) → ∀ aux : Tw S → O,
    ∃ d ∈ S i, s.cap < d ∧ ∃ (qs : ℕ → O) (a : ℕ → Tw S) (t : Tw S),
    (∀ p < d, ∃ n, qs n = p) ∧ a 0 = s ∧ (∀ n, a (n+1) = E n (qs n) (a n)) ∧
    (∀ n, aux (a n) < d) ∧ (∀ n, a n < t)

lemma fusion (hS : ∀ i, Stat (S i)) (hdj : Pairwise (fun i j => Disjoint (S i) (S j))) : Fuse S := by
  intro i s hi hb E hm hp aux
  let run := runFrom s E
  obtain ⟨d,hd,hbase,hv,q,hq⟩ := play (hS i) s.cap (fun l => max (run l).cap (aux (run l)))
  let qs := fun n => (q n).val
  let a := fun n => run (hist qs n)
  have ae (n : ℕ) : a (n+1) = E n (qs n) (a n) := by simp [a,run,hist,runFrom]
  have hm' : Monotone a := monotone_nat_of_le_succ (fun n => ae n ▸ hm ..)
  have hqs (p : O) (hp' : p < d) : ∃ n, qs n = p := by
    obtain ⟨n,hn⟩ := hq ⟨p,hp'⟩
    exact ⟨n, congrArg Subtype.val hn⟩
  have hl (n : ℕ) : ∀ z ∈ hist qs n, z < d := by
    induction n with
    | zero => simp [hist]
    | succ n ih =>
      intro z hz
      rcases List.mem_cons.mp hz with rfl | h
      · exact (q n).property
      · exact ih _ h
  have hv' (n : ℕ) := hv (hist qs n) (hl n)
  have hc (n : ℕ) : (a n).cap < d := lt_of_le_of_lt (le_max_left ..) (hv' n)
  obtain ⟨t,ht,ha⟩ := twLimit hdj i a hm' hi hb d hd hc (fun p hpd => by
    obtain ⟨n,rfl⟩ := hqs p hpd
    exact ⟨n+1,ae n ▸ (hp ..).le⟩)
  exact ⟨d,hd,hbase,qs,a,t,hqs,rfl,ae,fun n => lt_of_le_of_lt (le_max_right ..) (hv' n),fun n => (ha n).lt_of_ne (fun e => (hc n).ne ((congrArg Tw.cap e).trans ht))⟩

lemma grow (s : Tw S) (q : O) : ∃ t ≥ s, q < t.cap := by
  obtain ⟨t,h,l,_⟩ := twGap s q
  exact ⟨t,h,l⟩

lemma noSpecial (fu : Fuse S) (s : Tw S) (c : Tw S → ℕ) : ¬∀ x y, s ≤ x → x < y → c x ≠ c y := by
  classical
  intro sep
  have hh (n : ℕ) (q : O) (x : Tw S) : ∃ w ≥ x, q < w.cap ∧ (s ≤ x → ∀ z > w, c z ≠ n) := by
    by_cases ex : ∃ y ≥ x, c y = n
    · obtain ⟨y,hy,he⟩ := ex
      obtain ⟨w,hw,hw'⟩ := grow y q
      exact ⟨w,hy.trans hw,hw',fun hs z hz => he ▸ (sep y z (hs.trans hy) (hw.trans_lt hz)).symm⟩
    · obtain ⟨w,hw,hw'⟩ := grow x q
      exact ⟨w,hw,hw',fun _ z hz eq => ex ⟨z,hw.trans hz.le,eq⟩⟩
  choose E hm hp hsep using hh
  obtain ⟨_,_,_,qs,a,t,_,hz,ha,_,ht⟩ := fu (s.cap,true) s le_rfl (by simp [s.hit]) E hm hp Tw.cap
  have sa (n : ℕ) : s ≤ a n := by induction n with | zero => rw [hz] | succ n ih => rw [ha]; exact ih.trans (hm ..)
  have := hsep (c t) (qs (c t)) (a (c t)) (sa _) t (ha (c t) ▸ ht (c t + 1))
  exact this rfl

def treeGraph (T : Type u) [PartialOrder T] : SimpleGraph T where
  Adj a b := a < b ∨ b < a
  symm := ⟨fun _ _ => Or.symm⟩

lemma imageUnbounded (fu : Fuse S) (f : treeGraph (Tw S) →g treeGraph (Tw S)) (s : Tw S) (q : O) : ∃ t ≥ s, q < (f t).cap := by
  classical
  by_contra! h
  obtain ⟨e,he⟩ := (smallIic q).to_subtype.exists_injective_nat
  let c (t : Tw S) := if h : (f t).cap ≤ q then e ⟨(f t).cap,h⟩ else 0
  apply noSpecial fu s c
  intro x y hx hy eq
  simp only [c,dif_pos (h _ hx),dif_pos (h _ (hx.trans hy.le))] at eq
  have eq' := congrArg Subtype.val (he eq)
  have hadj := f.map_rel (show (treeGraph (Tw S)).Adj x y from Or.inl hy)
  exact hadj.elim (fun h => (twCap h).ne eq') (fun h => (twCap h).ne eq'.symm)

lemma separate (x y : Tw S) (hn : ¬y ≤ x) :
    ∃ s ≥ x, ∃ k, k ≤ s.cap ∧ k ≤ y.cap ∧ ¬ (k ∈ s.bits ↔ k ∈ y.bits) := by
  by_cases hc : y.cap ≤ x.cap
  · have h : ¬ ∀ i ≤ y.cap, i ∈ y.bits ↔ i ∈ x.bits := fun h => hn ⟨hc,h⟩
    push Not at h
    obtain ⟨k,hk,h⟩ := h
    exact ⟨x,le_rfl,k,hk.trans hc,hk,by tauto⟩
  · obtain ⟨s,hs,hc',hm⟩ := twGap x y.cap
    exact ⟨s,hs,y.cap,hc'.le,le_rfl,fun e => hm (lt_of_not_ge hc) (e.mpr y.hit)⟩

lemma forceBack (fu : Fuse S) (f : treeGraph (Tw S) →g treeGraph (Tw S)) : ∀ x, f x ≤ x := by
  classical
  intro x
  by_contra hn
  obtain ⟨s,hxs,k,hks,hky,hneq⟩ := separate x (f x) hn
  let i : O × Bool := (k,decide (k ∈ s.bits))
  have hb : k ∈ s.bits ↔ i.2 = true := by simp [i]
  have he (q : O) (a : Tw S) : ∃ b ≥ a, q < b.cap ∧ q < (f b).cap := by
    obtain ⟨t,ht,hq⟩ := grow a q
    obtain ⟨b,hh,hf⟩ := imageUnbounded fu f t q
    exact ⟨b,ht.trans hh,hq.trans_le hh.1,hf⟩
  choose E hm hp hi using he
  obtain ⟨d,hd,hs,qs,a,t,hqs,h0,ha,haux,ht⟩ := fu i s hks hb (fun _ => E) (fun _ => hm) (fun _ => hp) (fun z => (f z).cap)
  obtain ⟨u,htu,hu⟩ := imageUnbounded fu f t (max d (f x).cap)
  have preserve {a b : Tw S} (hab : a < b) (hh : (f a).cap < (f b).cap) : f a ≤ f b := by
    have hf := f.map_rel (show (treeGraph (Tw S)).Adj a b from Or.inl hab)
    exact hf.elim le_of_lt (fun e => (hh.not_ge e.le.1).elim)
  have leU (n : ℕ) : f (a n) ≤ f u := preserve ((ht n).trans_le htu) ((haux n).trans ((le_max_left ..).trans_lt hu))
  have leX : f x ≤ f u := preserve (hxs.trans_lt ((h0 ▸ ht 0).trans_le htu)) ((le_max_right ..).trans_lt hu)
  have cl : Clim (f u).bits d := ⟨⟨s.cap,hs⟩,fun p hpd => by
    obtain ⟨n,rfl⟩ := hqs p hpd
    let b := a (n+1)
    have hh := leU (n+1)
    have hl : qs n < (f b).cap := by dsimp [b]; rw [ha]; exact hi ..
    exact ⟨_,(hh.2 _ le_rfl).mp (f b).hit,hl,haux _⟩⟩
  have hy := (f u).good d ((le_max_left ..).trans hu.le) cl i hd (hks.trans_lt hs)
  exact hneq (hb.trans (hy.symm.trans (leX.2 k hky).symm))

variable {T : Type u} [PartialOrder T]
lemma connectedMin [WellFoundedLT T]
    (bt : ∀ {x y z : T}, x ≤ z → y ≤ z → x ≤ y ∨ y ≤ x)
    {B : Set T} (hB : ((treeGraph T).induce B).Connected) : ∃ x ∈ B, ∀ y ∈ B, x ≤ y := by
  obtain ⟨b⟩ := hB.nonempty
  obtain ⟨m,hm,hmin⟩ := wellFounded_lt.has_min B ⟨b,b.property⟩
  let s : B := ⟨m,hm⟩
  have hr (z : B) (r : Relation.ReflTransGen ((treeGraph T).induce B).Adj s z) : m ≤ (z : T) := by
    induction r with
    | refl => exact le_rfl
    | @tail a b _ hab ih =>
      change (a : T) < b ∨ (b : T) < a at hab
      rcases hab with hh | hh
      · exact le_trans ih hh.le
      · rcases bt ih hh.le with hh' | hh'
        · exact hh'
        · exact (lt_or_eq_of_le hh').elim (fun hl => (hmin b b.property hl).elim) (fun he => he.ge)
  refine ⟨m,hm,fun y hy => hr ⟨y,hy⟩ ?_⟩
  rw [← SimpleGraph.reachable_iff_reflTransGen]
  exact hB.preconnected s ⟨y,hy⟩

lemma minMap [WellFoundedLT T]
    (bt : ∀ {x y z : T}, x ≤ z → y ≤ z → x ≤ y ∨ y ≤ x)
    {W : Type u} {M : SimpleGraph W} {B : W → Set T}
    (hB : ∀ w, ((treeGraph T).induce (B w)).Connected)
    (hd : Pairwise (fun w w' => Disjoint (B w) (B w')))
    (he : ∀ w w', M.Adj w w' → ∃ x ∈ B w, ∃ y ∈ B w', (treeGraph T).Adj x y) :
    ∃ f : M →g treeGraph T, Function.Injective f := by
  classical
  choose p hp hle using fun w => connectedMin bt (hB w)
  have hi : Function.Injective p := by
    intro a b eq
    by_contra hn
    exact Set.disjoint_left.mp (hd hn) (hp a) (eq ▸ hp b)
  refine ⟨⟨p, ?_⟩, hi⟩
  intro x y h
  obtain ⟨a,ha,b,hb,hab⟩ := he x y h
  have hpq := hi.ne h.ne
  change a < b ∨ b < a at hab
  have hc : p x ≤ p y ∨ p y ≤ p x := by
    rcases hab with hh | hh
    · exact bt ((hle x a ha).trans hh.le) (hle y b hb)
    · exact bt (hle x a ha) ((hle y b hb).trans hh.le)
  exact hc.imp (fun h => h.lt_of_ne hpq) (fun h => h.lt_of_ne hpq.symm)

lemma isoOfRigid {V W : Type u} {G : SimpleGraph V} {M : SimpleGraph W}
    (hr : ∀ f : G →g G, ∀ x, f x = x) (i : M →g G) (hi : Function.Injective i) (f : G →g M) :
    Nonempty (M ≃g G) := by
  have hf : Function.RightInverse f i := hr (i.comp f)
  have he : ∀ y, f (i y) = y := fun y => hi (hf (i y))
  refine ⟨{ toEquiv := ⟨i,f,he,hf⟩, map_rel_iff' := ?_ }⟩
  exact ⟨fun h => by simpa only [Equiv.coe_fn_mk, he] using f.map_rel h, i.map_rel⟩

lemma regressiveRigid [WellFoundedLT T] (f : treeGraph T →g treeGraph T) (hf : ∀ x, f x ≤ x) : ∀ x, f x = x := by
  intro x
  induction x using WellFoundedLT.induction with
  | ind x ih =>
    rcases (hf x).lt_or_eq with h | h
    · have hn := f.map_rel (show (treeGraph T).Adj (f x) x from Or.inl h)
      exact (hn.ne (ih _ h)).elim
    · exact h

lemma twNoncomplete (c q : O.{u}) (hc : c < q) : ∃ x y, x ≠ y ∧ ¬ (treeGraph (Tw S)).Adj x y := by
  let x : Tw S := twSingle c
  let y : Tw S := twSingle q
  refine ⟨x,y,fun e => hc.ne (congrArg Tw.cap e),?_⟩
  rintro (hh | hh)
  · have hb := (hh.le.2 c le_rfl).mp x.hit
    exact hc.ne hb
  · exact hc.not_gt (twCap hh)

end OMA.S_mo_250164

open OMA.S_mo_250164

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_250164.main) := by
  intro hall
  obtain ⟨S,hS,hdj⟩ := splitStat
  have fu := fusion hS hdj
  obtain ⟨c,_⟩ := countBound (∅ : Set O) Set.countable_empty
  obtain ⟨q,hq⟩ := countBound {c} (Set.countable_singleton _)
  have ht := twNoncomplete (S := S) c q (hq _ rfl)
  have hc (n : ℕ) : ¬ (treeGraph (Tw S)).Colorable n := by
    rintro ⟨f⟩
    apply noSpecial fu (twSingle c) (fun t => (f t).val)
    intro x y _ h e
    exact (f.map_rel (show (treeGraph (Tw S)).Adj x y from Or.inl h)).ne (Fin.ext e)
  obtain ⟨W,M,B,_,hdis,hconn,hedge,hi,⟨f⟩⟩ := hall (Tw S) (treeGraph _) hc ht
  obtain ⟨i,hh⟩ := minMap twTree hconn hdis hedge
  obtain ⟨e⟩ := isoOfRigid (fun g => regressiveRigid g (forceBack fu g)) i hh f
  exact hi.false e.symm
