import OMAStatements.S_mo_369529

open OMA.S_mo_369529
open Ordinal Order

namespace OMA.P_mo_369529

def exE (i : ℕ) (p : Formula) := Formula.not (.allElem i (.not p))
def exO (i : ℕ) (p : Formula) := Formula.not (.allOrd i (.not p))

def cert (x b : ℕ) : Formula :=
  .conj
    (.allElem 2 (.impl (.rel 2 x) (exO 2 (.conj (.lt 2 b) (.graphMem 2 2)))))
    (.allElem 2 (.impl (.rel 2 x) (.allOrd 2
      (.impl (.conj (.lt 2 b) (.graphMem 2 2))
        (.allElem 3 (.impl (.rel 3 2) (exO 3 (.conj (.lt 3 2) (.graphMem 3 3)))))))))

def ev (x b : ℕ) : Formula := .not (.allGraph (.not (cert x b)))
def graphFormula : Formula :=
  .conj (.rel 0 1) (.conj (ev 0 0) (.not (exO 1 (.conj (.lt 1 0) (ev 0 1)))))
def good (x : ℕ) : Formula := exO 1 (.conj (.lt 1 0) (ev x 1))
def sentence : Formula := exO 0 (.allOrder (.allElem 0
  (.impl (.allElem 1 (.impl (.rel 1 0) (good 1))) (good 0))))

def Rank {α : Type} (r : ElemRel α) (x : α) (b : Ordinal.{0}) (g : OrdGraph α) :=
  (∀ y, r y x → ∃ a < b, g y a) ∧
  (∀ y, r y x → ∀ a < b, g y a → ∀ z, r z y → ∃ c < a, g z c)

def Witness (L : AdmissibleLevel) (d : Ordinal.{0}) (r : ElemRel L.Carrier)
    (x : L.Carrier) (b : Ordinal.{0}) :=
  ∃ g ∈ L.graphs d, Rank r x b g

@[simp] theorem evalEv (L : AdmissibleLevel) (d : Ordinal.{0})
    (xs : ℕ → L.Carrier) (os : ℕ → Ordinal.{0}) (g) (r)
    (x b : ℕ) (hx : x ≠ 2) (hb : b ≠ 2) (hd : os b < d) :
    holds d L.recOrders (L.graphs d) (ev x b) xs os g r ↔ Witness L d r (xs x) (os b) := by
  classical
  simp only [ev, cert, exO, holds, Function.update_self, Function.update_of_ne hx,
    Function.update_of_ne hb, Function.update_of_ne (by decide : (2 : ℕ) ≠ 3),
    not_forall, Classical.not_imp, not_not, Witness, Rank]
  constructor <;> rintro ⟨g, hg, h₁, h₂⟩ <;> refine ⟨g, hg, ?_, ?_⟩
  · intro y hy
    obtain ⟨a, _, ha, h⟩ := h₁ y hy
    exact ⟨a, ha, h⟩
  · intro y hy a ha h z hz
    obtain ⟨c, _, hc, h'⟩ := h₂ y hy a (ha.trans hd) ⟨ha, h⟩ z hz
    exact ⟨c, hc, h'⟩
  · intro y hy
    obtain ⟨a, ha, h⟩ := h₁ y hy
    exact ⟨a, ha.trans hd, ha, h⟩
  · intro y hy a _ ha z hz
    obtain ⟨c, hc, h⟩ := h₂ y hy a ha.1 ha.2 z hz
    exact ⟨c, hc.trans (ha.1.trans hd), hc, h⟩

theorem evalExO {α : Type} (d : Ordinal.{0}) (rs : Set (ElemRel α))
    (gs : Set (OrdGraph α)) (i : ℕ) (p : Formula) (xs os g r) :
    holds d rs gs (exO i p) xs os g r ↔
      ∃ a < d, holds d rs gs p xs (Function.update os i a) g r := by
  classical
  simp only [exO, holds, not_forall, Classical.not_imp, not_not, exists_prop]

theorem evalGraph (L : AdmissibleLevel) (d : Ordinal.{0}) (r) (x y : L.Carrier)
    (b : Ordinal.{0}) (hb : b < d) :
    holds d L.recOrders (L.graphs d) graphFormula
      (Function.update (fun _ => x) 0 y) (fun _ => b) (fun _ _ => False) r ↔
      r y x ∧ Witness L d r y b ∧ ¬ ∃ a < b, Witness L d r y a := by
  classical
  simp only [graphFormula, holds, evalExO]
  simp only [evalEv, Function.update_self, Function.update_of_ne (by decide : (0 : ℕ) ≠ 1),
    Function.update_of_ne (by decide : (1 : ℕ) ≠ 0), hb, ne_eq, Nat.reduceEqDiff, not_false_eq_true]
  constructor <;> rintro ⟨hy, hw, hm⟩ <;> refine ⟨hy, hw, ?_⟩
  · rintro ⟨a, hab, ha⟩
    refine hm ⟨a, hab.trans hb, hab, ?_⟩
    rwa [evalEv L d _ _ _ _ 0 1 (by decide) (by decide) (by simpa using hab.trans hb)]
  · rintro ⟨a, had, hab, ha⟩
    refine hm ⟨a, hab, ?_⟩
    rwa [evalEv L d _ _ _ _ 0 1 (by decide) (by decide) (by simpa using had)] at ha

theorem evalSentence (L : AdmissibleLevel) (d : Ordinal.{0}) :
    L.Satisfies d sentence ↔ ∃ v < d, ∀ r ∈ L.recOrders,
      ∀ x, (∀ y, r y x → ∃ b < v, Witness L d r y b) → ∃ b < v, Witness L d r x b := by
  classical
  simp only [AdmissibleLevel.Satisfies, sentence, good, evalExO, holds]
  simp only [Function.update_self, Function.update_of_ne (by decide : (0 : ℕ) ≠ 1),
    Function.update_of_ne (by decide : (1 : ℕ) ≠ 0)]
  constructor <;> rintro ⟨v, hv, H⟩ <;> refine ⟨v, hv, ?_⟩ <;> intro r hr x h
  · obtain ⟨b, hb, hbv, hg⟩ := H r hr x (fun y hy => by
      obtain ⟨a, ha, hg⟩ := h y hy
      refine ⟨a, ha.trans hv, ha, ?_⟩
      rwa [evalEv L d _ _ _ _ 1 1 (by decide) (by decide) (by simpa using ha.trans hv)])
    refine ⟨b, hbv, ?_⟩
    rwa [evalEv L d _ _ _ _ 0 1 (by decide) (by decide) (by simpa using hb)] at hg
  · obtain ⟨b, hb, hg⟩ := H r hr x (fun y hy => by
      obtain ⟨a, ha, hav, hg⟩ := h y hy
      refine ⟨a, hav, ?_⟩
      rwa [evalEv L d _ _ _ _ 1 1 (by decide) (by decide) (by simpa using ha)] at hg)
    refine ⟨b, hb.trans hv, hb, ?_⟩
    rwa [evalEv L d _ _ _ _ 0 1 (by decide) (by decide) (by simpa using hb.trans hv)]

theorem rankAcc {α : Type} {r : ElemRel α} [IsTrans α r] {x b g}
    (h : Rank r x b g) : Acc r x := by
  constructor
  intro y hy
  obtain ⟨a, ha, hg⟩ := h.1 y hy
  induction a using (wellFounded_lt (α := Ordinal.{0})).induction generalizing y with
  | h a ih =>
    constructor
    intro z hz
    obtain ⟨c, hc, hgc⟩ := h.2 y hy a ha hg z hz
    exact ih c hc z (_root_.trans hz hy) (hc.trans ha) hgc

theorem rankBound {α : Type} {r : ElemRel α} [IsWellOrder α r] {x b g}
    (h : Rank r x b g) : typein r x ≤ b := by
  have aux : ∀ a, ∀ y, r y x → a < b → g y a → typein r y ≤ a := by
    intro a
    induction a using (wellFounded_lt (α := Ordinal.{0})).induction with
    | h a ih =>
      intro y hy ha hg
      by_contra! hn
      obtain ⟨z, hz⟩ := typein_surj r (hn.trans (typein_lt_type r y))
      have hzy := (typein_lt_typein r).mp (hz.symm ▸ hn)
      obtain ⟨c, hc, hgc⟩ := h.2 y hy a ha hg z hzy
      exact (not_lt_of_ge (hz ▸ ih c hc z (_root_.trans hzy hy) (hc.trans ha) hgc)) hc
  by_contra! hn
  obtain ⟨y, hy⟩ := typein_surj r (hn.trans (typein_lt_type r x))
  have hyx := (typein_lt_typein r).mp (hy.symm ▸ hn)
  obtain ⟨a, ha, hg⟩ := h.1 y hyx
  exact (not_lt_of_ge (hy ▸ aux a y hyx ha hg)) ha

theorem stageMono (h : Ordinal.{0}) : Monotone (padStage h) :=
  fun _ _ hab => add_le_add_right (mul_le_mul_of_nonneg_left hab (bot_le : 0 ≤ omega0)) (h + omega0)

theorem leStage (h b : Ordinal.{0}) : b ≤ padStage h b :=
  (le_mul_right b omega0_pos).trans (le_add_self)

theorem stageSucc (h b : Ordinal.{0}) :
    padStage h b + omega0 = padStage h (succ b) := by
  simp only [padStage, Ordinal.mul_succ, add_assoc]

theorem rankCode (L : AdmissibleLevel) {r} (hr : r ∈ L.recOrders)
    [IsWellOrder L.Carrier r] (x : L.Carrier) :
    (fun y a => r y x ∧ a = typein r y) ∈ L.graphs (padStage L.height (succ (typein r x))) := by
  induction x using (IsWellFounded.wf (r := r)).induction with
  | h x ih =>
    let d := padStage L.height (typein r x)
    have hd : L.height + omega0 ≤ d := le_self_add
    have hw : ∀ y, r y x → Witness L d r y (typein r y) := by
      intro y hy
      have hy' := (typein_lt_typein r).mpr hy
      exact ⟨_, L.graphs_mono (stageMono _ (succ_le_iff.mpr hy')) (ih y hy),
        fun z hz => ⟨_, (typein_lt_typein r).mpr hz, hz, rfl⟩,
        fun z hz a _ ha w hw => ⟨_, ha.2.symm ▸ (typein_lt_typein r).mpr hw, _root_.trans hw hz, rfl⟩⟩
    have hg := L.graphs_def d hd r hr x graphFormula
    rw [stageSucc] at hg
    convert hg using 1
    funext y a
    apply propext
    constructor
    · rintro ⟨hy, rfl⟩
      have ha := ((typein_lt_typein r).mpr hy).trans_le (leStage L.height _)
      exact ⟨ha, (evalGraph L d r x y _ ha).mpr ⟨hy, hw y hy, by
        rintro ⟨c, hc, g, _, h⟩
        exact (not_lt_of_ge (rankBound h)) hc⟩⟩
    · rintro ⟨ha, h⟩
      obtain ⟨hy, ⟨g, _, hg'⟩, hm⟩ := (evalGraph L d r x y a ha).mp h
      exact ⟨hy, le_antisymm (not_lt.mp (fun hn => hm ⟨_, hn, hw y hy⟩)) (rankBound hg')⟩

theorem spliceWf (L : AdmissibleLevel) (r : ElemRel L.Carrier) (x : L.Carrier)
    [IsTrans L.Carrier r] (hx : Acc r x) : WellFounded (spliceOrder L.baseOrd r x) := by
  classical
  have below : ∀ y, Acc r y → (r y x ∨ y = x) → Acc (spliceOrder L.baseOrd r x) y := by
    intro y hy
    induction hy with
    | intro y _ ih =>
      intro hy
      constructor
      intro z hz
      rw [spliceOrder, if_pos hy] at hz
      exact ih z hz (Or.inl (hy.elim (_root_.trans hz) (fun e => e ▸ hz)))
  constructor
  intro y
  induction y using L.baseOrd_wf.induction with
  | h y ih =>
    by_cases hy : r y x ∨ y = x
    · exact below y (hy.elim (fun h => hx.inv h) (fun e => e.symm ▸ hx)) hy
    · constructor
      intro z hz
      rw [spliceOrder, if_neg hy] at hz
      exact hz.elim (fun hz => below z (hz.elim (fun h => hx.inv h) (fun e => e.symm ▸ hx)) hz) (ih z)

end OMA.P_mo_369529

open OMA.P_mo_369529

theorem OMA.solution : type_of% @OMA.S_mo_369529.main := by
  classical
  refine ⟨sentence, by decide, fun levels d => ⟨?_, ?_⟩⟩
  · intro H L hL hd
    obtain ⟨v, hv, hp⟩ := (evalSentence L d).mp (H L hL hd)
    apply lt_of_le_of_lt (Ordinal.iSup_le ?_) hv
    rintro ⟨r, hr, hw⟩
    letI := hw
    by_contra! hn
    obtain ⟨x, hx⟩ := typein_surj r hn
    have all : ∀ y, ∃ b < v, Witness L d r y b := by
      intro y
      induction y using hw.wf.induction with
      | h y ih => exact hp r hr y ih
    obtain ⟨b, hb, g, _, hg⟩ := all x
    exact (not_lt_of_ge (hx ▸ rankBound hg)) hb
  · intro H L hL hd
    have hs := H L hL hd
    apply (evalSentence L d).mpr
    refine ⟨L.recSup, hs, fun r hr x hx => ?_⟩
    letI := L.recOrders_strict r hr
    have hacc : Acc r x := ⟨x, fun y hy => by
      obtain ⟨_, _, _, _, h⟩ := hx y hy
      exact rankAcc h⟩
    let s := spliceOrder L.baseOrd r x
    have hsr : s ∈ L.recOrders := L.recOrders_splice r hr x
    letI := L.recOrders_strict s hsr
    letI hsw : IsWellOrder L.Carrier s := {
      wf := spliceWf L r x hacc
      trichotomous := Std.Trichotomous.trichotomous (r := s) }
    have typeLe : ∀ t (ht : t ∈ L.recOrders) (hw : IsWellOrder L.Carrier t),
        @type _ t hw ≤ L.recSup := fun t ht hw =>
      Ordinal.le_iSup (fun u : {r : ElemRel L.Carrier // r ∈ L.recOrders ∧ IsWellOrder L.Carrier r} =>
        @type _ u.val u.property.2) ⟨t, ht, hw⟩
    obtain ⟨t, ht, hw, hp⟩ := L.recOrders_pad s hsr hsw
    have hxd : typein s x < type s := typein_lt_type s x
    refine ⟨_, hxd.trans_le (typeLe s hsr hsw), _, L.graphs_mono ?_ (rankCode L hsr x), ?_⟩
    · exact ((stageMono _ (succ_le_iff.mpr hxd)).trans (hp.trans (typeLe t ht hw))).trans hs.le
    · have he : ∀ {y z}, r z x ∨ z = x → (s y z ↔ r y z) := by
        intro y z hz
        exact iff_of_eq (if_pos hz)
      exact ⟨fun y hy => ⟨_, (typein_lt_typein s).mpr ((he (Or.inr rfl)).mpr hy),
        (he (Or.inr rfl)).mpr hy, rfl⟩,
        fun y hy a _ ha z hz => ⟨_, ha.2.symm ▸ (typein_lt_typein s).mpr ((he (Or.inl hy)).mpr hz),
          (he (Or.inr rfl)).mpr (_root_.trans hz hy), rfl⟩⟩
