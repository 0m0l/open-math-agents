import OMAStatements.S_mo_284838
import Mathlib

-- Credit: @pankajarm
-- Proof: a diamond construction (standard Jensen/Todorcevic style): build levels by
-- recursion on omega_1, sealing against guessed antichain colourings on S-complement levels,
-- and specializing the S-levels with rational labels that strictly increase there.

open scoped Ordinal
open OMA.S_mo_284838

namespace MO284838

lemma card_O : Cardinal.mk OmegaOne = Cardinal.aleph 1 := by
  rw [Cardinal.mk_toType, Ordinal.card_omega]

lemma iio_countable (b : OmegaOne) : (Set.Iio b).Countable := by
  rw [Cardinal.countable_iff_lt_aleph_one, ← card_O]
  apply Cardinal.mk_Iio_lt
  rw [card_O, Cardinal.ord_aleph, Ordinal.type_toType]

lemma not_countable_univ : ¬ (Set.univ : Set OmegaOne).Countable := by
  rw [Cardinal.countable_iff_lt_aleph_one, Cardinal.mk_univ, card_O]
  exact lt_irrefl _

lemma bounded_of_countable (s : Set OmegaOne) (hs : s.Countable) :
    ∃ g : OmegaOne, ∀ x ∈ s, x < g := by
  by_contra h
  push Not at h
  apply not_countable_univ
  have : (Set.univ : Set OmegaOne) ⊆ ⋃ x ∈ s, Set.Iic x := by
    intro g _
    obtain ⟨x, hx, hgx⟩ := h g
    exact Set.mem_biUnion hx hgx
  refine Set.Countable.mono this (hs.biUnion fun x _ => ?_)
  rw [← Set.Iio_union_right]
  exact (iio_countable x).union (Set.countable_singleton x)


lemma exists_lub (b : ℕ → OmegaOne) : ∃ a : OmegaOne, (∀ k, b k < a) ∧
    ∀ d < a, ∃ k, d ≤ b k := by
  obtain ⟨g, hg⟩ := bounded_of_countable (Set.range b) (Set.countable_range b)
  obtain ⟨a, ha, hmin⟩ := (wellFounded_lt (α := OmegaOne)).has_min {x | ∀ k, b k < x}
    ⟨g, fun k => hg _ ⟨k, rfl⟩⟩
  refine ⟨a, ha, fun d hd => ?_⟩
  by_contra h
  push Not at h
  exact hmin d h hd

def closurePts (F : OmegaOne → Set OmegaOne) : Set OmegaOne :=
  {a | IsLimitPointOf Set.univ a ∧ ∀ b < a, ∀ g ∈ F b, g < a}

lemma closurePts_club (F : OmegaOne → Set OmegaOne) (hF : ∀ b, (F b).Countable) :
    IsClubInOmegaOne (closurePts F) := by
  constructor
  · intro b0
    have hstep : ∀ x : OmegaOne, ∃ y : OmegaOne, x < y ∧ ∀ d ≤ x, ∀ g ∈ F d, g < y := by
      intro x
      have hc : (Set.Iic x ∪ ⋃ d ∈ Set.Iic x, F d).Countable := by
        refine Set.Countable.union ?_ ?_
        · rw [← Set.Iio_union_right]
          exact (iio_countable x).union (Set.countable_singleton x)
        · refine Set.Countable.biUnion ?_ (fun d _ => hF d)
          rw [← Set.Iio_union_right]
          exact (iio_countable x).union (Set.countable_singleton x)
      obtain ⟨y, hy⟩ := bounded_of_countable _ hc
      refine ⟨y, hy x (Or.inl (Set.mem_Iic.mpr le_rfl)), fun d hd g hg => hy g (Or.inr ?_)⟩
      exact Set.mem_biUnion (show d ∈ Set.Iic x from hd) hg
    choose nx hnx using hstep
    let b : ℕ → OmegaOne := fun k => Nat.rec b0 (fun _ x => nx x) k
    have hb : ∀ k, b (k + 1) = nx (b k) := fun k => rfl
    obtain ⟨a, ha1, ha2⟩ := exists_lub b
    refine ⟨a, ⟨⟨⟨b0, ha1 0⟩, fun d hd => ?_⟩, fun d hd g hg => ?_⟩, ha1 0⟩
    · obtain ⟨k, hk⟩ := ha2 d hd
      refine ⟨b (k + 1), trivial, lt_of_le_of_lt hk ?_, ha1 (k + 1)⟩
      rw [hb]; exact (hnx _).1
    · obtain ⟨k, hk⟩ := ha2 d hd
      have := (hnx (b k)).2 d hk g hg
      rw [← hb] at this
      exact this.trans (ha1 (k + 1))
  · intro a ha
    refine ⟨⟨ha.1, fun d hd => ?_⟩, fun d hd g hg => ?_⟩
    · obtain ⟨g, _, h1, h2⟩ := ha.2 d hd
      exact ⟨g, trivial, h1, h2⟩
    · obtain ⟨c, hc, h1, h2⟩ := ha.2 d hd
      exact (hc.2 d h1 g hg).trans h2

lemma stat_unbounded (S : Set OmegaOne) (hS : StationaryInOmegaOne S) (g : OmegaOne) :
    ∃ a ∈ S, g < a := by
  obtain ⟨a, ha, hc⟩ := hS (closurePts (fun _ => {g})) (closurePts_club _ fun _ => Set.countable_singleton _)
  refine ⟨a, ha, ?_⟩
  obtain ⟨⟨b, hb⟩, _⟩ := hc.1
  exact hc.2 b hb g rfl

lemma stat_not_countable (S : Set OmegaOne) (hS : StationaryInOmegaOne S) : ¬ S.Countable := by
  intro hc
  obtain ⟨g, hg⟩ := bounded_of_countable S hc
  obtain ⟨a, ha, hga⟩ := stat_unbounded S hS g
  exact lt_asymm hga (hg a ha)


lemma ne_O : Nonempty OmegaOne := by
  rw [← Cardinal.mk_ne_zero_iff, card_O]
  exact (Cardinal.aleph_pos 1).ne'

noncomputable def bot0 : OmegaOne :=
  (wellFounded_lt (α := OmegaOne)).min Set.univ ⟨Classical.choice ne_O, trivial⟩

lemma bot0_le (x : OmegaOne) : bot0 ≤ x :=
  by
  have := (wellFounded_lt (α := OmegaOne)).not_lt_min Set.univ (Set.mem_univ x)
  exact not_lt.mp this

lemma le_bot0 {x : OmegaOne} (h : x ≤ bot0) : x = bot0 := le_antisymm h (bot0_le x)

abbrev Lab := OmegaOne × ℚ
abbrev N := OmegaOne × (OmegaOne → Lab)

noncomputable def dflt : Lab := (bot0, 0)

def NLe (s t : N) : Prop := s.1 ≤ t.1 ∧ ∀ g ≤ s.1, s.2 g = t.2 g

open Classical in
noncomputable def trunc (t : N) (d : OmegaOne) : N := (d, fun g => if g ≤ d then t.2 g else dflt)

noncomputable def root : N := (bot0, fun _ => dflt)

structure Prm where
  S : Set OmegaOne
  A : OmegaOne → Set OmegaOne
  pi : OmegaOne × ℕ × ℕ → OmegaOne

noncomputable def eP (P : N → Option ℝ) (t : N) : ℝ := (P t).getD 0

open Classical in
noncomputable def sq (a : OmegaOne) : ℕ → OmegaOne :=
  if h : (Set.Iio a).Nonempty then Classical.choose ((iio_countable a).exists_eq_range h)
  else fun _ => a

lemma sq_lt {a : OmegaOne} (ha : a ≠ bot0) (k : ℕ) : sq a k < a := by
  have h : (Set.Iio a).Nonempty := ⟨bot0, lt_of_le_of_ne (bot0_le a) (Ne.symm ha)⟩
  have hs := Classical.choose_spec ((iio_countable a).exists_eq_range h)
  unfold sq; rw [dif_pos h]
  exact (Set.ext_iff.mp hs _).mpr ⟨k, rfl⟩

lemma sq_surj {a d : OmegaOne} (hd : d < a) : ∃ k, sq a k = d := by
  have h : (Set.Iio a).Nonempty := ⟨d, hd⟩
  have hs := Classical.choose_spec ((iio_countable a).exists_eq_range h)
  unfold sq; rw [dif_pos h]
  exact (Set.ext_iff.mp hs d).mp hd

open Classical in
noncomputable def enumL (L : Set N) : ℕ → N :=
  if h : ∃ f : ℕ → N, L ⊆ Set.range f then Classical.choose h else fun _ => root

lemma enumL_spec (L : Set N) (hL : L.Countable) : L ⊆ Set.range (enumL L) := by
  have : Nonempty N := ⟨root⟩
  have h := Set.countable_iff_exists_subset_range.mp hL
  unfold enumL; rw [dif_pos h]; exact Classical.choose_spec h

open Classical in
noncomputable def cgOf (p : Prm) (P : N → Option ℝ) (a : OmegaOne) (z : N) : ℕ :=
  if hm : ∃ m, enumL {t | t.1 = z.1 ∧ (P t).isSome} m = z then
    if hn : ∃ n, p.pi (z.1, Nat.find hm, n) ∈ p.A a then Nat.find hn else 0
  else 0

open Classical in
noncomputable def stepZ (p : Prm) (P : N → Option ℝ) (a : OmegaOne) (y : N) (b : ℚ) (k : ℕ) : N :=
  if h : ∃ z, (P z).isSome ∧ NLe y z ∧ cgOf p P a z = k.unpair.1 ∧ eP P z < b then
    Classical.choose h else y

open Classical in
noncomputable def stepY (P : N → Option ℝ) (z : N) (b : ℚ) (L : OmegaOne) : N :=
  if h : ∃ y, (P y).isSome ∧ y.1 = L ∧ NLe z y ∧ eP P y < b then Classical.choose h else z

open Classical in
noncomputable def stepB (P : N → Option ℝ) (y : N) (b : ℚ) : ℚ :=
  if h : ∃ r : ℚ, eP P y < r ∧ r < b then Classical.choose h else b

open Classical in
noncomputable def ub (P : N → Option ℝ) (x : N) (q : ℚ) : ℝ :=
  if eP P x < q then (q : ℝ) else eP P x + 1

open Classical in
noncomputable def b0 (P : N → Option ℝ) (x : N) (q : ℚ) : ℚ :=
  if h : ∃ r : ℚ, eP P x < r ∧ (r : ℝ) < ub P x q then Classical.choose h else 0

noncomputable def nxt (p : Prm) (P : N → Option ℝ) (a : OmegaOne) (k : ℕ) (st : N × ℚ) : N × ℚ :=
  (stepY P (stepZ p P a st.1 st.2 k) st.2 (max (stepZ p P a st.1 st.2 k).1 (sq a k)),
   stepB P (stepY P (stepZ p P a st.1 st.2 k) st.2 (max (stepZ p P a st.1 st.2 k).1 (sq a k))) st.2)

noncomputable def sqn (p : Prm) (P : N → Option ℝ) (a : OmegaOne) (x : N) (q : ℚ) : ℕ → N × ℚ
  | 0 => (x, b0 P x q)
  | k + 1 => nxt p P a k (sqn p P a x q k)

open Classical in
noncomputable def pathP (p : Prm) (P : N → Option ℝ) (a : OmegaOne) (x : N) (q : ℚ)
    (g : OmegaOne) : Lab :=
  if h : ∃ k, g ≤ (sqn p P a x q k).1.1 then (sqn p P a x q (Nat.find h)).1.2 g else dflt

open Classical in
noncomputable def mkNode (p : Prm) (P : N → Option ℝ) (a : OmegaOne) (x : N) (q : ℚ) : N :=
  (a, fun g => if g < a then pathP p P a x q g else if g = a then (x.1, q) else dflt)

open Classical in
noncomputable def valP (p : Prm) (P : N → Option ℝ) (a : OmegaOne) (x : N) (q : ℚ) : ℝ :=
  if a ∈ p.S then (b0 P x q : ℝ) else ⨅ k, ((sqn p P a x q k).2 : ℝ)

open Classical in
noncomputable def G (p : Prm) (a : OmegaOne) (P : N → Option ℝ) (t : N) : Option ℝ :=
  if t.1 = a then
    if a = bot0 then (if t = root then some 0 else none)
    else if (t.2 a).1 < a ∧ (P (trunc t (t.2 a).1)).isSome ∧
        t = mkNode p P a (trunc t (t.2 a).1) (t.2 a).2
      then some (valP p P a (trunc t (t.2 a).1) (t.2 a).2) else none
  else none

open Classical in
noncomputable def R (p : Prm) : OmegaOne → N → Option ℝ :=
  (wellFounded_lt (α := OmegaOne)).fix
    (fun a rec => G p a (fun t => if h : t.1 < a then rec t.1 h t else none))

open Classical in
noncomputable def Pb (p : Prm) (a : OmegaOne) : N → Option ℝ :=
  fun t => if t.1 < a then R p t.1 t else none

lemma R_eq (p : Prm) (a : OmegaOne) : R p a = G p a (Pb p a) := by
  unfold R
  rw [WellFounded.fix_eq]
  congr 1

def InT (p : Prm) (t : N) : Prop := (R p t.1 t).isSome
noncomputable def E (p : Prm) (t : N) : ℝ := (R p t.1 t).getD 0

lemma Pb_some {p : Prm} {a : OmegaOne} {t : N} : (Pb p a t).isSome ↔ t.1 < a ∧ InT p t := by
  unfold Pb InT; split_ifs with h <;> simp [h]

lemma eP_Pb {p : Prm} {a : OmegaOne} {t : N} (h : t.1 < a) : eP (Pb p a) t = E p t := by
  unfold eP Pb E; rw [if_pos h]

lemma inT_W {p : Prm} {t : N} (ht : InT p t) (g : OmegaOne) (hg : t.1 < g) : t.2 g = dflt := by
  unfold InT at ht
  rw [R_eq] at ht
  unfold G at ht
  rw [if_pos rfl] at ht
  by_cases h1 : t.1 = bot0
  · rw [if_pos h1] at ht
    by_cases h2 : t = root
    · rw [h2]; rfl
    · rw [if_neg h2] at ht; simp at ht
  · rw [if_neg h1] at ht
    split_ifs at ht with h3
    · rw [h3.2.2]; unfold mkNode
      simp only
      rw [if_neg (not_lt.mpr hg.le), if_neg (ne_of_gt hg)]
    · simp at ht

lemma trunc_self {p : Prm} {t : N} (ht : InT p t) : trunc t t.1 = t := by
  unfold trunc
  ext g
  · rfl
  · simp only; split_ifs with h
    · rfl
    · rw [inT_W ht g (not_le.mp h)]
  · simp only; split_ifs with h
    · rfl
    · rw [inT_W ht g (not_le.mp h)]

lemma inT_dest {p : Prm} {t : N} (ht : InT p t) (ha : t.1 ≠ bot0) :
    ∃ x q, InT p x ∧ x.1 < t.1 ∧ t = mkNode p (Pb p t.1) t.1 x q ∧
      E p t = valP p (Pb p t.1) t.1 x q := by
  unfold InT at ht
  have hE : E p t = (R p t.1 t).getD 0 := rfl
  rw [R_eq] at ht hE
  unfold G at ht hE
  rw [if_pos rfl, if_neg ha] at ht hE
  split_ifs at ht hE with h3
  · obtain ⟨h1, h2, h4⟩ := h3
    rw [Pb_some] at h2
    refine ⟨_, _, h2.2, h2.1, h4, hE⟩
  · simp at ht


lemma NLe_refl (s : N) : NLe s s := ⟨le_rfl, fun _ _ => rfl⟩

lemma NLe_trans {s t u : N} (h1 : NLe s t) (h2 : NLe t u) : NLe s u :=
  ⟨h1.1.trans h2.1, fun g hg => (h1.2 g hg).trans (h2.2 g (hg.trans h1.1))⟩

lemma trunc_fst (t : N) (d : OmegaOne) : (trunc t d).1 = d := rfl

lemma NLe_trunc (t : N) {d : OmegaOne} (hd : d ≤ t.1) : NLe (trunc t d) t := by
  refine ⟨hd, fun g hg => ?_⟩
  unfold trunc; simp only; rw [if_pos (show g ≤ d from hg)]

lemma trunc_congr {t t' : N} {d : OmegaOne} (h : ∀ g ≤ d, t.2 g = t'.2 g) :
    trunc t d = trunc t' d := by
  unfold trunc; ext g
  · rfl
  · simp only; split_ifs with hg
    · rw [h g hg]
    · rfl
  · simp only; split_ifs with hg
    · rw [h g hg]
    · rfl

lemma eq_trunc_of_NLe {p : Prm} {s t : N} (hs : InT p s) (h : NLe s t) : s = trunc t s.1 := by
  conv_lhs => rw [← trunc_self hs]
  exact trunc_congr h.2

lemma trunc_trunc (t : N) {d d' : OmegaOne} (h : d ≤ d') : trunc (trunc t d') d = trunc t d :=
  trunc_congr (fun g hg => by unfold trunc; simp only; rw [if_pos (hg.trans h)])

def Good (p : Prm) (a : OmegaOne) : Prop :=
  (∀ t, InT p t → t.1 = a → ∀ d ≤ a, InT p (trunc t d) ∧ E p (trunc t d) ≤ E p t) ∧
  (∀ x, InT p x → x.1 ≤ a → ∀ q : ℚ, E p x < q →
    ∃ y, InT p y ∧ y.1 = a ∧ NLe x y ∧ E p y < q)

lemma stepZ_spec (p : Prm) (a : OmegaOne) (y : N) (b : ℚ) (k : ℕ)
    (hy : InT p y) (hya : y.1 < a) (hyb : E p y < b) :
    InT p (stepZ p (Pb p a) a y b k) ∧ (stepZ p (Pb p a) a y b k).1 < a ∧
    NLe y (stepZ p (Pb p a) a y b k) ∧ E p (stepZ p (Pb p a) a y b k) < b ∧
    ((∃ z, InT p z ∧ z.1 < a ∧ NLe y z ∧ cgOf p (Pb p a) a z = k.unpair.1 ∧ E p z < b) →
      cgOf p (Pb p a) a (stepZ p (Pb p a) a y b k) = k.unpair.1) := by
  unfold stepZ
  split_ifs with h
  · obtain ⟨h1, h2, h3, h4⟩ := Classical.choose_spec h
    rw [Pb_some] at h1
    rw [eP_Pb h1.1] at h4
    exact ⟨h1.2, h1.1, h2, h4, fun _ => h3⟩
  · refine ⟨hy, hya, NLe_refl y, hyb, fun ⟨z, hz1, hz2, hz3, hz4, hz5⟩ => ?_⟩
    exact absurd ⟨z, Pb_some.mpr ⟨hz2, hz1⟩, hz3, hz4, by rw [eP_Pb hz2]; exact hz5⟩ h

lemma stepY_spec (p : Prm) (a : OmegaOne) (IH : ∀ c < a, Good p c) (z : N) (b : ℚ) (L : OmegaOne)
    (hz : InT p z) (hzL : z.1 ≤ L) (hLa : L < a) (hzb : E p z < b) :
    InT p (stepY (Pb p a) z b L) ∧ (stepY (Pb p a) z b L).1 = L ∧
    NLe z (stepY (Pb p a) z b L) ∧ E p (stepY (Pb p a) z b L) < b := by
  obtain ⟨y, hy1, hy2, hy3, hy4⟩ := (IH L hLa).2 z hz hzL b hzb
  have h : ∃ y, (Pb p a y).isSome ∧ y.1 = L ∧ NLe z y ∧ eP (Pb p a) y < b :=
    ⟨y, Pb_some.mpr ⟨hy2 ▸ hLa, hy1⟩, hy2, hy3, by rw [eP_Pb (hy2 ▸ hLa)]; exact hy4⟩
  unfold stepY
  rw [dif_pos h]
  obtain ⟨h1, h2, h3, h4⟩ := Classical.choose_spec h
  rw [Pb_some] at h1
  rw [eP_Pb h1.1] at h4
  exact ⟨h1.2, h2, h3, h4⟩

lemma stepB_spec (P : N → Option ℝ) (y : N) (b : ℚ) (h : eP P y < b) :
    eP P y < stepB P y b ∧ stepB P y b < b := by
  obtain ⟨r, hr1, hr2⟩ := exists_rat_btwn h
  have h' : ∃ r : ℚ, eP P y < r ∧ r < b := ⟨r, hr1, by exact_mod_cast hr2⟩
  unfold stepB
  rw [dif_pos h']
  exact Classical.choose_spec h'

structure StepOK (p : Prm) (a : OmegaOne) (k : ℕ) (y : N) (b : ℚ) : Prop where
  inT : InT p (nxt p (Pb p a) a k (y, b)).1
  lt : (nxt p (Pb p a) a k (y, b)).1.1 < a
  eb : E p (nxt p (Pb p a) a k (y, b)).1 < (nxt p (Pb p a) a k (y, b)).2
  bb : (nxt p (Pb p a) a k (y, b)).2 < b
  le : NLe y (nxt p (Pb p a) a k (y, b)).1
  cof : sq a k ≤ (nxt p (Pb p a) a k (y, b)).1.1
  zle : NLe (stepZ p (Pb p a) a y b k) (nxt p (Pb p a) a k (y, b)).1
  zin : InT p (stepZ p (Pb p a) a y b k)
  zlt : (stepZ p (Pb p a) a y b k).1 < a
  zge : NLe y (stepZ p (Pb p a) a y b k)
  zc : (∃ z, InT p z ∧ z.1 < a ∧ NLe y z ∧ cgOf p (Pb p a) a z = k.unpair.1 ∧ E p z < b) →
      cgOf p (Pb p a) a (stepZ p (Pb p a) a y b k) = k.unpair.1

lemma step_ok (p : Prm) (a : OmegaOne) (ha : a ≠ bot0) (IH : ∀ c < a, Good p c) (k : ℕ)
    (y : N) (b : ℚ) (hy : InT p y) (hya : y.1 < a) (hyb : E p y < b) : StepOK p a k y b := by
  obtain ⟨z1, z2, z3, z4, z5⟩ := stepZ_spec p a y b k hy hya hyb
  have hL : max (stepZ p (Pb p a) a y b k).1 (sq a k) < a := max_lt z2 (sq_lt ha k)
  obtain ⟨y1, y2, y3, y4⟩ := stepY_spec p a IH _ b _ z1 (le_max_left _ _) hL z4
  have hy' := y2 ▸ hL
  have hb := stepB_spec (Pb p a) (stepY (Pb p a) (stepZ p (Pb p a) a y b k) b
    (max (stepZ p (Pb p a) a y b k).1 (sq a k))) b (by rw [eP_Pb hy']; exact y4)
  rw [eP_Pb hy'] at hb
  exact { inT := y1, lt := hy', eb := hb.1, bb := hb.2, le := NLe_trans z3 y3,
          cof := by show sq a k ≤ (stepY _ _ _ _).1; rw [y2]; exact le_max_right _ _,
          zle := y3, zin := z1, zlt := z2, zge := z3, zc := z5 }


lemma b0_spec (P : N → Option ℝ) (x : N) (q : ℚ) :
    eP P x < b0 P x q ∧ ((b0 P x q : ℝ) < ub P x q) := by
  have hlt : eP P x < ub P x q := by
    unfold ub; split_ifs with h
    · exact h
    · linarith
  obtain ⟨r, hr1, hr2⟩ := exists_rat_btwn hlt
  have h' : ∃ r : ℚ, eP P x < r ∧ (r : ℝ) < ub P x q := ⟨r, hr1, hr2⟩
  unfold b0
  rw [dif_pos h']
  exact Classical.choose_spec h'

section Br

variable (p : Prm) (a : OmegaOne) (ha : a ≠ bot0) (IH : ∀ c < a, Good p c)
  (x : N) (hx : InT p x) (hxa : x.1 < a) (q : ℚ)

include ha IH hx hxa in
lemma seq_inv (k : ℕ) : InT p (sqn p (Pb p a) a x q k).1 ∧ (sqn p (Pb p a) a x q k).1.1 < a ∧
    E p (sqn p (Pb p a) a x q k).1 < (sqn p (Pb p a) a x q k).2 := by
  induction k with
  | zero =>
    refine ⟨hx, hxa, ?_⟩
    have := (b0_spec (Pb p a) x q).1
    rw [eP_Pb hxa] at this
    exact this
  | succ k ih =>
    have h := step_ok p a ha IH k _ _ ih.1 ih.2.1 ih.2.2
    exact ⟨h.inT, h.lt, h.eb⟩

include ha IH hx hxa in
lemma seq_step (k : ℕ) : StepOK p a k (sqn p (Pb p a) a x q k).1 (sqn p (Pb p a) a x q k).2 :=
  step_ok p a ha IH k _ _ (seq_inv p a ha IH x hx hxa q k).1 (seq_inv p a ha IH x hx hxa q k).2.1
    (seq_inv p a ha IH x hx hxa q k).2.2

lemma seq_succ (k : ℕ) : sqn p (Pb p a) a x q (k + 1) =
    nxt p (Pb p a) a k ((sqn p (Pb p a) a x q k).1, (sqn p (Pb p a) a x q k).2) := rfl

include ha IH hx hxa in
lemma seq_chain {j k : ℕ} (hjk : j ≤ k) :
    NLe (sqn p (Pb p a) a x q j).1 (sqn p (Pb p a) a x q k).1 := by
  induction k, hjk using Nat.le_induction with
  | base => exact NLe_refl _
  | succ k _ ih =>
    rw [seq_succ]
    exact NLe_trans ih (seq_step p a ha IH x hx hxa q k).le

include ha IH hx hxa in
lemma seq_banti {j k : ℕ} (hjk : j ≤ k) :
    (sqn p (Pb p a) a x q k).2 ≤ (sqn p (Pb p a) a x q j).2 := by
  induction k, hjk using Nat.le_induction with
  | base => exact le_rfl
  | succ k _ ih =>
    rw [seq_succ]
    exact (seq_step p a ha IH x hx hxa q k).bb.le.trans ih

include ha IH hx hxa in
lemma seq_Emono {j k : ℕ} (hjk : j ≤ k) :
    E p (sqn p (Pb p a) a x q j).1 ≤ E p (sqn p (Pb p a) a x q k).1 := by
  have hc := seq_chain p a ha IH x hx hxa q hjk
  have hk := seq_inv p a ha IH x hx hxa q k
  have hj := seq_inv p a ha IH x hx hxa q j
  have := ((IH _ hk.2.1).1 _ hk.1 rfl _ hc.1).2
  rwa [← eq_trunc_of_NLe hj.1 hc] at this

include ha IH hx hxa in
lemma seq_cover (d : OmegaOne) (hd : d < a) : ∃ k, d ≤ (sqn p (Pb p a) a x q k).1.1 := by
  obtain ⟨j, hj⟩ := sq_surj hd
  refine ⟨j + 1, ?_⟩
  rw [seq_succ, ← hj]
  exact (seq_step p a ha IH x hx hxa q j).cof

include ha IH hx hxa in
lemma pathP_eq (g : OmegaOne) (k : ℕ) (hg : g ≤ (sqn p (Pb p a) a x q k).1.1) :
    pathP p (Pb p a) a x q g = (sqn p (Pb p a) a x q k).1.2 g := by
  classical
  have h : ∃ k, g ≤ (sqn p (Pb p a) a x q k).1.1 := ⟨k, hg⟩
  unfold pathP
  rw [dif_pos h]
  have hle : Nat.find h ≤ k := Nat.find_min' h hg
  exact (seq_chain p a ha IH x hx hxa q hle).2 g (Nat.find_spec h)

include ha IH hx hxa in
lemma mk_ge (k : ℕ) : NLe (sqn p (Pb p a) a x q k).1 (mkNode p (Pb p a) a x q) := by
  have hk := seq_inv p a ha IH x hx hxa q k
  refine ⟨hk.2.1.le, fun g hg => ?_⟩
  unfold mkNode
  simp only
  rw [if_pos (lt_of_le_of_lt hg hk.2.1), pathP_eq p a ha IH x hx hxa q g k hg]

include ha IH hx hxa in
lemma mk_trunc_x : trunc (mkNode p (Pb p a) a x q) x.1 = x :=
  (eq_trunc_of_NLe hx (mk_ge p a ha IH x hx hxa q 0)).symm

lemma mk_fst : (mkNode p (Pb p a) a x q).1 = a := rfl

lemma mk_lab : (mkNode p (Pb p a) a x q).2 a = (x.1, q) := by
  unfold mkNode; simp

include ha IH hx hxa in
lemma inT_mk : InT p (mkNode p (Pb p a) a x q) ∧
    E p (mkNode p (Pb p a) a x q) = valP p (Pb p a) a x q := by
  have key : G p a (Pb p a) (mkNode p (Pb p a) a x q) = some (valP p (Pb p a) a x q) := by
    have h1 := mk_trunc_x p a ha IH x hx hxa q
    unfold G
    rw [if_pos (show (mkNode p (Pb p a) a x q).1 = a from rfl), if_neg ha, mk_lab]
    dsimp only
    rw [h1, if_pos ⟨hxa, Pb_some.mpr ⟨hxa, hx⟩, rfl⟩]
  unfold InT E
  rw [mk_fst, R_eq, key]
  simp

include ha IH hx hxa in
lemma seq_bdd : BddBelow (Set.range fun k => ((sqn p (Pb p a) a x q k).2 : ℝ)) := by
  refine ⟨E p x, ?_⟩
  rintro _ ⟨k, rfl⟩
  have h1 := seq_Emono p a ha IH x hx hxa q (Nat.zero_le k)
  have h2 := (seq_inv p a ha IH x hx hxa q k).2.2
  exact (h1.trans h2.le)

include ha IH hx hxa in
lemma val_ge (k : ℕ) : E p (sqn p (Pb p a) a x q k).1 ≤ valP p (Pb p a) a x q := by
  unfold valP
  split_ifs with hS
  · have h1 := seq_banti p a ha IH x hx hxa q (Nat.zero_le k)
    have h2 := (seq_inv p a ha IH x hx hxa q k).2.2
    have h3 : ((sqn p (Pb p a) a x q k).2 : ℝ) ≤ (b0 (Pb p a) x q : ℝ) := by exact_mod_cast h1
    exact (h2.le.trans h3)
  · refine le_ciInf fun j => ?_
    rcases le_total j k with hjk | hkj
    · have h1 := seq_banti p a ha IH x hx hxa q hjk
      have h2 := (seq_inv p a ha IH x hx hxa q k).2.2
      have h3 : ((sqn p (Pb p a) a x q k).2 : ℝ) ≤ ((sqn p (Pb p a) a x q j).2 : ℝ) := by
        exact_mod_cast h1
      exact h2.le.trans h3
    · exact (seq_Emono p a ha IH x hx hxa q hkj).trans (seq_inv p a ha IH x hx hxa q j).2.2.le

include ha IH hx hxa in
lemma val_le_b0 : valP p (Pb p a) a x q ≤ (b0 (Pb p a) x q : ℝ) := by
  unfold valP
  split_ifs with hS
  · exact le_rfl
  · exact ciInf_le (seq_bdd p a ha IH x hx hxa q) 0

include ha IH hx hxa in
lemma val_lt (hS : a ∉ p.S) (k : ℕ) : valP p (Pb p a) a x q < (sqn p (Pb p a) a x q k).2 := by
  unfold valP
  rw [if_neg hS]
  have h1 := (seq_step p a ha IH x hx hxa q k).bb
  rw [← seq_succ] at h1
  have h2 : ((sqn p (Pb p a) a x q (k + 1)).2 : ℝ) < (sqn p (Pb p a) a x q k).2 := by
    exact_mod_cast h1
  exact lt_of_le_of_lt (ciInf_le (seq_bdd p a ha IH x hx hxa q) (k + 1)) h2

include ha IH hx hxa in
lemma val_S (hS : a ∈ p.S) (k : ℕ) : E p (sqn p (Pb p a) a x q k).1 < valP p (Pb p a) a x q := by
  unfold valP
  rw [if_pos hS]
  have h1 := seq_banti p a ha IH x hx hxa q (Nat.zero_le k)
  have h2 := (seq_inv p a ha IH x hx hxa q k).2.2
  have h3 : ((sqn p (Pb p a) a x q k).2 : ℝ) ≤ (b0 (Pb p a) x q : ℝ) := by exact_mod_cast h1
  exact lt_of_lt_of_le h2 h3

end Br


lemma root_inT (p : Prm) : InT p root ∧ E p root = 0 := by
  have key : R p bot0 root = some 0 := by
    rw [R_eq]; unfold G
    simp [root]
  unfold InT E
  rw [show root.1 = bot0 from rfl, key]
  simp

lemma bot_level {p : Prm} {t : N} (ht : InT p t) (h : t.1 = bot0) : t = root := by
  unfold InT at ht
  rw [R_eq] at ht
  unfold G at ht
  rw [if_pos rfl, if_pos h] at ht
  by_contra hne
  rw [if_neg hne] at ht
  simp at ht

lemma good_all (p : Prm) (a : OmegaOne) : Good p a := by
  induction a using (wellFounded_lt (α := OmegaOne)).induction with
  | _ a IH =>
  by_cases ha : a = bot0
  · refine ⟨fun t ht hta d hd => ?_, fun x hx hxa q hq => ?_⟩
    · have hd' : d = t.1 := by rw [hta, ha] at *; exact le_bot0 hd
      rw [hd', trunc_self ht]
      exact ⟨ht, le_rfl⟩
    · have : x.1 = a := by rw [ha] at *; exact le_bot0 hxa
      exact ⟨x, hx, this, NLe_refl x, hq⟩
  · refine ⟨fun t ht hta d hd => ?_, fun x hx hxa q hq => ?_⟩
    · rcases eq_or_lt_of_le hd with hda | hda
      · rw [hda, ← hta, trunc_self ht]
        exact ⟨ht, le_rfl⟩
      · obtain ⟨x, q, hx, hxa, ht1, ht2⟩ := inT_dest ht (hta ▸ ha)
        rw [hta] at hxa ht1 ht2
        obtain ⟨k, hk⟩ := seq_cover p a ha IH x hx hxa q d hda
        have hge := mk_ge p a ha IH x hx hxa q k
        rw [← ht1] at hge
        have htr : trunc t d = trunc (sqn p (Pb p a) a x q k).1 d :=
          trunc_congr (fun g hg => ((hge.2 g (hg.trans hk)).symm))
        have hinv := seq_inv p a ha IH x hx hxa q k
        obtain ⟨h1, h2⟩ := (IH _ hinv.2.1).1 _ hinv.1 rfl d hk
        rw [htr]
        refine ⟨h1, h2.trans ?_⟩
        rw [ht2]
        exact val_ge p a ha IH x hx hxa q k
    · rcases eq_or_lt_of_le hxa with hxa' | hxa'
      · exact ⟨x, hx, hxa', NLe_refl x, hq⟩
      · obtain ⟨hin, hE⟩ := inT_mk p a ha IH x hx hxa' q
        refine ⟨_, hin, rfl, mk_ge p a ha IH x hx hxa' q 0, ?_⟩
        rw [hE]
        have h1 := val_le_b0 p a ha IH x hx hxa' q
        have h2 := (b0_spec (Pb p a) x q).2
        have h3 : ub (Pb p a) x q = q := by
          unfold ub; rw [eP_Pb hxa', if_pos hq]
        rw [h3] at h2
        exact lt_of_le_of_lt h1 h2


def Lev (p : Prm) (b : OmegaOne) : Set N := {t | t.1 = b ∧ InT p t}

lemma lev_countable (p : Prm) (a : OmegaOne) : (Lev p a).Countable := by
  induction a using (wellFounded_lt (α := OmegaOne)).induction with
  | _ a IH =>
  by_cases ha : a = bot0
  · refine (Set.countable_singleton root).mono ?_
    rintro t ⟨h1, h2⟩
    exact bot_level h2 (h1.trans ha)
  · have hc : ((⋃ b ∈ Set.Iio a, Lev p b) ×ˢ (Set.univ : Set ℚ)).Countable :=
      ((iio_countable a).biUnion fun b hb => IH b hb).prod Set.countable_univ
    refine (hc.image fun xq => mkNode p (Pb p a) a xq.1 xq.2).mono ?_
    rintro t ⟨h1, h2⟩
    obtain ⟨x, q, hx, hxa, ht1, -⟩ := inT_dest h2 (h1 ▸ ha)
    rw [h1] at hxa ht1
    exact ⟨(x, q), ⟨Set.mem_biUnion (show x.1 ∈ Set.Iio a from hxa) ⟨rfl, hx⟩, trivial⟩, ht1.symm⟩

def TT (p : Prm) : Type := {t : N // InT p t}

def mkT (p : Prm) (t : N) (h : InT p t) : TT p := ⟨t, h⟩

instance instPOTT (p : Prm) : PartialOrder (TT p) where
  le s t := NLe s.1 t.1
  le_refl s := NLe_refl s.1
  le_trans _ _ _ h1 h2 := NLe_trans h1 h2
  le_antisymm s t h1 h2 := by
    have hl : s.1.1 = t.1.1 := le_antisymm h1.1 h2.1
    apply Subtype.ext
    rw [eq_trunc_of_NLe s.2 h1, hl, trunc_self t.2]

lemma TT_le {p : Prm} {s t : TT p} : s ≤ t ↔ NLe s.1 t.1 := Iff.rfl

lemma TT_eq_of_le {p : Prm} {s t : TT p} (h : s ≤ t) (hl : s.1.1 = t.1.1) : s = t := by
  apply Subtype.ext
  rw [eq_trunc_of_NLe s.2 h, hl, trunc_self t.2]

lemma TT_lt {p : Prm} {s t : TT p} : s < t ↔ NLe s.1 t.1 ∧ s.1.1 < t.1.1 := by
  rw [lt_iff_le_and_ne]
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨h1, lt_of_le_of_ne h1.1 fun h => h2 (TT_eq_of_le h1 h)⟩
  · rintro ⟨h1, h2⟩
    exact ⟨h1, fun h => by rw [h] at h2; exact lt_irrefl _ h2⟩

noncomputable def truncT {p : Prm} (t : TT p) (g : OmegaOne) (hg : g ≤ t.1.1) : TT p :=
  ⟨trunc t.1 g, ((good_all p t.1.1).1 t.1 t.2 rfl g hg).1⟩

noncomputable def isoIio {p : Prm} (t : TT p) : Set.Iio t ≃o Set.Iio t.1.1 where
  toFun s := ⟨s.1.1.1, (TT_lt.mp s.2).2⟩
  invFun g := ⟨truncT t g.1 g.2.le, TT_lt.mpr ⟨NLe_trunc t.1 g.2.le, g.2⟩⟩
  left_inv s := by
    apply Subtype.ext; apply Subtype.ext
    exact (eq_trunc_of_NLe s.1.2 (TT_lt.mp s.2).1).symm
  right_inv g := rfl
  map_rel_iff' {s s'} := by
    show s.1.1.1 ≤ s'.1.1.1 ↔ NLe s.1.1 s'.1.1
    constructor
    · intro h
      refine ⟨h, fun g hg => ?_⟩
      rw [(TT_lt.mp s.2).1.2 g hg, (TT_lt.mp s'.2).1.2 g (hg.trans h)]
    · intro h; exact h.1


lemma S_strict {p : Prm} {s t : TT p} (h : s < t) (hS : t.1.1 ∈ p.S) : E p s.1 < E p t.1 := by
  obtain ⟨hle, hlt⟩ := TT_lt.mp h
  have ha : t.1.1 ≠ bot0 := ne_of_gt (lt_of_le_of_lt (bot0_le _) hlt)
  have IH : ∀ c < t.1.1, Good p c := fun c _ => good_all p c
  obtain ⟨x, q, hx, hxa, ht1, ht2⟩ := inT_dest t.2 ha
  obtain ⟨k, hk⟩ := seq_cover p _ ha IH x hx hxa q _ hlt
  have hge := mk_ge p _ ha IH x hx hxa q k
  rw [← ht1] at hge
  have hs : s.1 = trunc (sqn p (Pb p t.1.1) t.1.1 x q k).1 s.1.1 := by
    rw [eq_trunc_of_NLe s.2 hle]
    exact trunc_congr (fun g hg => ((hge.2 g (hg.trans hk)).symm))
  have hinv := seq_inv p _ ha IH x hx hxa q k
  have h2 := ((good_all p _).1 _ hinv.1 rfl _ hk).2
  rw [← hs] at h2
  rw [ht2]
  exact lt_of_le_of_lt h2 (val_S p _ ha IH x hx hxa q hS k)

def BS (p : Prm) (r : ℚ) : Set (TT p) := {t | t.1.1 ∈ p.S ∧ E p t.1 = r}

lemma BS_anti (p : Prm) (r : ℚ) : IsAntichain (· ≤ ·) (BS p r) := by
  intro s hs t ht hne hle
  have := S_strict (lt_of_le_of_ne hle hne) ht.1
  rw [hs.2, ht.2] at this
  exact lt_irrefl _ this

lemma E_rat {p : Prm} (t : TT p) (hS : t.1.1 ∈ p.S) : ∃ r : ℚ, E p t.1 = r := by
  by_cases ha : t.1.1 = bot0
  · refine ⟨0, ?_⟩
    rw [bot_level t.2 ha, (root_inT p).2]; simp
  · obtain ⟨x, q, -, -, -, ht2⟩ := inT_dest t.2 ha
    refine ⟨b0 (Pb p t.1.1) x q, ?_⟩
    rw [ht2]; unfold valP; rw [if_pos hS]

lemma special_of_sub {p : Prm} (A : Set (TT p)) (hA : A ⊆ {t | t.1.1 ∈ p.S}) : IsSpecial A := by
  obtain ⟨g, hg⟩ := exists_surjective_nat ℚ
  refine ⟨fun n => A ∩ BS p (g n), fun n => (BS_anti p (g n)).subset Set.inter_subset_right, ?_⟩
  ext t
  simp only [Set.mem_iUnion, Set.mem_inter_iff]
  constructor
  · intro ht
    obtain ⟨r, hr⟩ := E_rat t (hA ht)
    obtain ⟨n, hn⟩ := hg r
    exact ⟨n, ht, hA ht, by rw [hn]; exact hr⟩
  · rintro ⟨n, ht, -⟩; exact ht

lemma chain_S_countable {p : Prm} (D : Set (TT p)) (hD : IsChain (· ≤ ·) D)
    (hDS : D ⊆ {t | t.1.1 ∈ p.S}) : D.Countable := by
  have hsub : D ⊆ ⋃ r : ℚ, D ∩ BS p r := by
    intro t ht
    obtain ⟨r, hr⟩ := E_rat t (hDS ht)
    exact Set.mem_iUnion.mpr ⟨r, ht, hDS ht, hr⟩
  refine (Set.countable_iUnion fun r => ?_).mono hsub
  refine Set.Subsingleton.countable ?_
  intro s hs t ht
  by_contra hne
  rcases hD hs.1 ht.1 hne with h | h
  · exact BS_anti p r hs.2 ht.2 hne h
  · exact BS_anti p r ht.2 hs.2 (Ne.symm hne) h

lemma chain_countable {p : Prm} (hS : StationaryInOmegaOne p.S) (C : Set (TT p))
    (hC : IsChain (· ≤ ·) C) : C.Countable := by
  by_contra hnc
  have hunb : ∀ a : OmegaOne, ∃ c ∈ C, a ≤ c.1.1 := by
    intro a
    by_contra h
    push Not at h
    apply hnc
    refine Set.MapsTo.countable_of_injOn (f := fun c : TT p => c.1.1) (t := Set.Iio a)
      (fun c hc => h c hc) ?_ (iio_countable a)
    intro c hc c' hc' hl
    by_contra hne
    rcases hC hc hc' hne with h1 | h1
    · exact hne (TT_eq_of_le h1 hl)
    · exact hne (TT_eq_of_le h1 hl.symm).symm
  choose cf hcf hcl using hunb
  let d : OmegaOne → TT p := fun a => truncT (cf a) a (hcl a)
  have hdl : ∀ a, (d a).1.1 = a := fun a => rfl
  have hdle : ∀ a, d a ≤ cf a := fun a => NLe_trunc _ (hcl a)
  -- d a ≤ c whenever cf a ≤ c
  have key : ∀ a b, cf a ≤ cf b → d a ≤ d b ∨ d b ≤ d a := by
    intro a b hab
    have hda : d a ≤ cf b := le_trans (hdle a) hab
    rcases le_total a b with h | h
    · left
      refine ⟨h, fun g hg => ?_⟩
      rw [hda.2 g hg, (hdle b).2 g (hg.trans h)]
    · right
      refine ⟨h, fun g hg => ?_⟩
      rw [hda.2 g (hg.trans h), (hdle b).2 g hg]
  have hDc : IsChain (· ≤ ·) (d '' p.S) := by
    rintro _ ⟨a, -, rfl⟩ _ ⟨b, -, rfl⟩ hne
    by_cases hab : cf a = cf b
    · exact key a b (le_of_eq hab)
    · rcases hC (hcf a) (hcf b) hab with h | h
      · exact key a b h
      · exact (key b a h).symm
  have hDS : d '' p.S ⊆ {t | t.1.1 ∈ p.S} := by
    rintro _ ⟨a, ha, rfl⟩; exact ha
  have hcount := chain_S_countable _ hDc hDS
  apply stat_not_countable p.S hS
  refine Set.MapsTo.countable_of_injOn (f := d) (Set.mapsTo_image d p.S) ?_ hcount
  intro a _ b _ hab
  rw [← hdl a, ← hdl b, hab]


lemma exists_pi : ∃ f : OmegaOne × ℕ × ℕ → OmegaOne, Function.Injective f := by
  have h : Cardinal.mk (OmegaOne × ℕ × ℕ) ≤ Cardinal.mk OmegaOne := by
    rw [Cardinal.mk_prod, Cardinal.mk_prod, Cardinal.lift_id, Cardinal.lift_id, Cardinal.lift_id,
      Cardinal.mk_nat, Cardinal.aleph0_mul_aleph0, card_O]
    exact (Cardinal.mul_eq_left (Cardinal.aleph0_le_aleph 1) (Cardinal.aleph0_le_aleph 1)
      Cardinal.aleph0_ne_zero).le
  obtain ⟨e⟩ := h
  exact ⟨e, e.injective⟩

def Xc (p : Prm) (c : TT p → ℕ) : Set OmegaOne :=
  {g | ∃ b m n, g = p.pi (b, m, n) ∧ ∃ h : InT p (enumL (Lev p b) m), c ⟨_, h⟩ = n}

lemma code_ok {p : Prm} (hpi : Function.Injective p.pi) (c : TT p → ℕ) (α : OmegaOne)
    (hA : p.A α = Xc p c ∩ Set.Iio α) (z : N) (hz : InT p z) (hza : z.1 < α)
    (hcl : ∀ m n, p.pi (z.1, m, n) < α) : cgOf p (Pb p α) α z = c ⟨z, hz⟩ := by
  classical
  have hset : {t : N | t.1 = z.1 ∧ (Pb p α t).isSome} = Lev p z.1 := by
    ext t
    simp only [Set.mem_setOf_eq, Lev]
    rw [Pb_some]
    constructor
    · rintro ⟨h1, -, h2⟩; exact ⟨h1, h2⟩
    · rintro ⟨h1, h2⟩; exact ⟨h1, h1 ▸ hza, h2⟩
  have hm : ∃ m, enumL (Lev p z.1) m = z := enumL_spec _ (lev_countable p _) ⟨rfl, hz⟩
  have memiff : ∀ n, p.pi (z.1, Nat.find hm, n) ∈ p.A α ↔ n = c ⟨z, hz⟩ := by
    intro n
    rw [hA]
    constructor
    · rintro ⟨⟨b, m, n', heq, h, hc⟩, -⟩
      have := hpi heq
      simp only [Prod.mk.injEq] at this
      obtain ⟨rfl, rfl, rfl⟩ := this
      have he : (⟨enumL (Lev p z.1) (Nat.find hm), h⟩ : TT p) = ⟨z, hz⟩ :=
        Subtype.ext (Nat.find_spec hm)
      rw [← hc, he]
    · rintro rfl
      refine ⟨⟨z.1, Nat.find hm, _, rfl, ⟨(Nat.find_spec hm).symm ▸ hz, ?_⟩⟩, hcl _ _⟩
      have he : (⟨enumL (Lev p z.1) (Nat.find hm), (Nat.find_spec hm).symm ▸ hz⟩ : TT p) =
        ⟨z, hz⟩ := Subtype.ext (Nat.find_spec hm)
      rw [he]
  unfold cgOf
  simp only [hset]
  rw [dif_pos hm]
  have hn : ∃ n, p.pi (z.1, Nat.find hm, n) ∈ p.A α := ⟨_, (memiff _).mpr rfl⟩
  rw [dif_pos hn]
  exact (memiff _).mp (Nat.find_spec hn)


lemma not_special (p : Prm) (hpi : Function.Injective p.pi)
    (hD : ∀ X : Set OmegaOne,
      StationaryInOmegaOne {α | α ∈ p.Sᶜ ∧ p.A α = X ∩ Set.Iio α}) :
    ¬ IsSpecial (Set.univ : Set (TT p)) := by
  classical
  rintro ⟨B, hB, hU⟩
  have hex : ∀ t : TT p, ∃ n, t ∈ B n := fun t => by
    have : t ∈ ⋃ n, B n := hU ▸ trivial
    simpa using this
  let c : TT p → ℕ := fun t => Nat.find (hex t)
  have hcB : ∀ t, t ∈ B (c t) := fun t => Nat.find_spec (hex t)
  let W : OmegaOne → ℕ × ℕ × ℚ → OmegaOne := fun b w =>
    if h : ∃ z : TT p, NLe (enumL (Lev p b) w.1) z.1 ∧ c z = w.2.1 ∧ E p z.1 < w.2.2 then
      (Classical.choose h).1.1 else b
  let F : OmegaOne → Set OmegaOne := fun b =>
    Set.range (fun mn : ℕ × ℕ => p.pi (b, mn.1, mn.2)) ∪ Set.range (W b)
  have hF : ∀ b, (F b).Countable := fun b =>
    (Set.countable_range _).union (Set.countable_range _)
  obtain ⟨α, ⟨hαS, hαA⟩, hαC⟩ := hD (Xc p c) (closurePts F) (closurePts_club F hF)
  have hα0 : α ≠ bot0 := by
    obtain ⟨⟨β, hβ⟩, -⟩ := hαC.1
    exact ne_of_gt (lt_of_le_of_lt (bot0_le β) hβ)
  have IH : ∀ c' < α, Good p c' := fun c' _ => good_all p c'
  obtain ⟨t, ht, htl, -, -⟩ := (good_all p α).2 root (root_inT p).1 (bot0_le α) 1
    (by rw [(root_inT p).2]; norm_num)
  obtain ⟨x, q, hx, hxa, ht1, ht2⟩ := inT_dest ht (htl ▸ hα0)
  rw [htl] at hxa ht1 ht2
  have hcode : ∀ z : N, ∀ hz : InT p z, z.1 < α → cgOf p (Pb p α) α z = c (mkT p z hz) := by
    intro z hz hza
    exact code_ok hpi c α hαA z hz hza (fun m n => hαC.2 z.1 hza _ (Or.inl ⟨(m, n), rfl⟩))
  let n := c (mkT p t ht)
  let k := Nat.pair n 0
  have hk : k.unpair.1 = n := by simp [k]
  have hinv := seq_inv p α hα0 IH x hx hxa q k
  have hst := seq_step p α hα0 IH x hx hxa q k
  have hyt : NLe (sqn p (Pb p α) α x q k).1 t := by
    rw [ht1]; exact mk_ge p α hα0 IH x hx hxa q k
  obtain ⟨m, hm⟩ := enumL_spec _ (lev_countable p (sqn p (Pb p α) α x q k).1.1)
    (show (sqn p (Pb p α) α x q k).1 ∈ Lev p _ from ⟨rfl, hinv.1⟩)
  have hw : ∃ z : TT p, NLe (enumL (Lev p (sqn p (Pb p α) α x q k).1.1) m) z.1 ∧
      c z = n ∧ E p z.1 < (sqn p (Pb p α) α x q k).2 := by
    refine ⟨mkT p t ht, by rw [hm]; exact hyt, rfl, ?_⟩
    show E p t < _
    rw [ht2]; exact val_lt p α hα0 IH x hx hxa q hαS k
  have hz := Classical.choose_spec hw
  have hWeq : W (sqn p (Pb p α) α x q k).1.1 (m, n, (sqn p (Pb p α) α x q k).2) =
      (Classical.choose hw).1.1 := by
    show (if h : _ then _ else _) = _
    rw [dif_pos hw]
  have hzlev : (Classical.choose hw).1.1 < α :=
    hαC.2 _ hinv.2.1 _ (Or.inr ⟨(m, n, (sqn p (Pb p α) α x q k).2), hWeq⟩)
  generalize Classical.choose hw = Z at hz hzlev
  have hzc : cgOf p (Pb p α) α Z.1 = k.unpair.1 := by
    rw [hcode _ Z.2 hzlev, hk]
    exact hz.2.1
  have hz1 : NLe (sqn p (Pb p α) α x q k).1 Z.1 := by
    have h := hz.1; rw [hm] at h; exact h
  have hzc2 := hst.zc ⟨Z.1, Z.2, hzlev, hz1, hzc, hz.2.2⟩
  have hwn : c (mkT p _ hst.zin) = n := by
    rw [← hcode _ hst.zin hst.zlt, hzc2, hk]
  have hlt : mkT p _ hst.zin < mkT p t ht := by
    refine TT_lt.mpr ⟨NLe_trans hst.zle ?_, ?_⟩
    · show NLe _ t
      rw [ht1]; exact mk_ge p α hα0 IH x hx hxa q (k + 1)
    · show _ < t.1; rw [htl]; exact hst.zlt
  have h1 := hcB (mkT p _ hst.zin)
  rw [hwn] at h1
  exact hB n h1 (hcB (mkT p t ht)) (ne_of_lt hlt) hlt.le

theorem solution_aux : type_of% @OMA.S_mo_284838.main := by
  intro S hS _ hD
  obtain ⟨A, _, hA2⟩ := hD
  obtain ⟨f, hf⟩ := exists_pi
  let p : Prm := ⟨S, A, f⟩
  have rootT_lt : ∀ t u : TT p, u < t → mkT p root (root_inT p).1 < t := by
    intro t u hu
    have hlt : bot0 < t.1.1 := lt_of_le_of_lt (bot0_le _) (TT_lt.mp hu).2
    refine TT_lt.mpr ⟨?_, hlt⟩
    have hr := bot_level (truncT t bot0 (bot0_le _)).2 rfl
    have : NLe (trunc t.1 bot0) t.1 := NLe_trunc t.1 (bot0_le _)
    rw [show trunc t.1 bot0 = root from hr] at this
    exact this
  refine ⟨TT p, instPOTT p, fun t => t.1.1, ⟨fun t => ⟨isoIio t⟩, fun α => ?_, fun α => ?_,
    chain_countable hS⟩, not_special p hf hA2, ?_⟩
  · obtain ⟨y, hy, hyl, -, -⟩ := (good_all p α).2 root (root_inT p).1 (bot0_le α) 1
      (by rw [(root_inT p).2]; norm_num)
    exact ⟨⟨y, hy⟩, hyl⟩
  · exact Set.MapsTo.countable_of_injOn (f := Subtype.val) (t := Lev p α)
      (fun t ht => ⟨ht, t.2⟩) Subtype.val_injective.injOn (lev_countable p α)
  · refine ⟨fun _ => mkT p root (root_inT p).1, fun t ⟨u, hu⟩ => rootT_lt _ u hu, fun u => ?_⟩
    apply special_of_sub
    rintro _ ⟨s, -, rfl⟩
    exact s.2

end MO284838

theorem OMA.solution : type_of% @OMA.S_mo_284838.main := MO284838.solution_aux
