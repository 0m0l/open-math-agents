import OMAStatements.S_mo_212683

open OMA.S_mo_212683

namespace OMA.P_mo_212683

variable {P : Type*} [PartialOrder P] {n : ℕ}
variable {w : Fin n ≃ P} {i j k : Fin n}

def Good (w : Fin n ≃ P) : Prop :=
  ∀ p q r a b c, OccursA w p q r → OccursB w a b c → r ≤ c

def BestB (w : Fin n ≃ P) (j k : Fin n) : Prop :=
  (∃ i, OccursB w i j k) ∧
  (∀ a b c, OccursB w a b c → k ≤ c ∧ (c = k → j ≤ b))

def BestA (w : Fin n ≃ P) (j k : Fin n) : Prop :=
  (∃ i, OccursA w i j k) ∧
  (∀ a b c, OccursA w a b c → c ≤ k ∧ (c = k → b ≤ j))

def sw (w : Fin n ≃ P) (j k : Fin n) : Fin n ≃ P :=
  (Equiv.swap j k).trans w

@[simp] lemma sw_left : sw w j k j = w k := by simp [sw]
@[simp] lemma sw_right : sw w j k k = w j := by simp [sw]
lemma sw_other {p : Fin n} (hp : p ≠ j) (hq : p ≠ k) :
    sw w j k p = w p := by simp [sw, Equiv.swap_apply_of_ne_of_ne hp hq]

lemma sw_twice : sw (sw w j k) j k = w := by
  simp [sw, ← Equiv.trans_assoc, Equiv.swap_swap]

lemma getBest (h : ∃ i j k, OccursB w i j k) : ∃ j k, BestB w j k := by
  obtain ⟨k, hk, hmin⟩ := wellFounded_lt.has_min {k | ∃ i j, OccursB w i j k}
    (by obtain ⟨i,j,k,h⟩ := h; exact ⟨k,i,j,h⟩)
  obtain ⟨j, hj, hjmin⟩ := wellFounded_lt.has_min {j | ∃ i, OccursB w i j k}
    (by obtain ⟨i,j,h⟩ := hk; exact ⟨j,i,h⟩)
  refine ⟨j,k,hj,fun a b c hc => ⟨le_of_not_gt (hmin c ⟨a,b,hc⟩), ?_⟩⟩
  rintro rfl
  exact le_of_not_gt (hjmin b ⟨a,hc⟩)

set_option maxHeartbeats 1000000 in
lemma swap_best (hg : Good w) (hb : BestB w j k) :
    Good (sw w j k) ∧ BestA (sw w j k) j k := by
  obtain ⟨⟨i, hi⟩, hmin⟩ := hb
  have hij := hi.1
  have hjk := hi.2.1
  have hik := hij.trans hjk
  have wi := hi.2.2.1
  have wj := hi.2.2.2.1
  have inc := hi.2.2.2.2
  have oldA : ∀ p q r, k < r → ¬ OccursA w p q r :=
    fun p q r hr ha => (not_le_of_gt hr) (hg p q r i j k ha hi)
  have oldB : ∀ p q r, r < k → ¬ OccursB w p q r :=
    fun p q r hr ha => (not_le_of_gt hr) (hmin p q r ha).1
  have laterB : ∀ p q r, OccursB (sw w j k) p q r → k ≤ r := by
    intro p q r hh
    by_contra! hr
    obtain ⟨hpq,hqr,hp,hq,hinc⟩ := hh
    have hpk : p ≠ k := (hpq.trans (hqr.trans hr)).ne
    have hqk : q ≠ k := (hqr.trans hr).ne
    have hrk : r ≠ k := hr.ne
    by_cases hrj : r = j
    · subst r
      rw [sw_other (hpq.trans hqr).ne hpk, sw_left] at hp
      rw [sw_other hqr.ne hqk, sw_left] at hq
      rw [sw_other (hpq.trans hqr).ne hpk, sw_other hqr.ne hqk] at hinc
      exact (not_le_of_gt hqr) ((hmin p q k ⟨hpq,hqr.trans hjk,hp,hq,hinc⟩).2 rfl)
    rw [sw_other hrj hrk] at hp hq
    by_cases hpj : p = j
    · subst p
      rw [sw_left] at hp
      exact oldB i j r hr ⟨hij,hpq.trans hqr,wi.trans hp,wj.trans hp,inc⟩
    by_cases hqj : q = j
    · subst q
      rw [sw_left] at hq
      exact oldB i j r hr ⟨hij,hqr,wi.trans hq,wj.trans hq,inc⟩
    rw [sw_other hpj hpk] at hp
    rw [sw_other hqj hqk] at hq
    rw [sw_other hpj hpk, sw_other hqj hqk] at hinc
    exact oldB p q r hr ⟨hpq,hqr,hp,hq,hinc⟩
  have earlierA : ∀ p q r, OccursA (sw w j k) p q r → r ≤ k := by
    intro p q r hh
    by_contra! hr
    obtain ⟨hpq,hqr,hp,hq,hinc⟩ := hh
    rw [sw_other (hjk.trans hr).ne.symm hr.ne.symm] at hq hinc
    by_cases hqj : q = j
    · subst q
      rw [sw_other hpq.ne (hpq.trans hjk).ne, sw_left] at hp
      rw [sw_left] at hq
      rw [sw_other hpq.ne (hpq.trans hjk).ne] at hinc
      exact oldA p k r hr ⟨hpq.trans hjk,hr,hp,hq,hinc⟩
    by_cases hqk : q = k
    · subst q
      rw [sw_right] at hp hq
      by_cases hpj : p = j
      · subst p
        rw [sw_left] at hp
        exact (lt_asymm hp wj)
      rw [sw_other hpj hpq.ne] at hp hinc
      exact oldA p k r hr ⟨hpq,hr,hp.trans wj,hq.trans wj,hinc⟩
    rw [sw_other hqj hqk] at hp hq
    by_cases hpj : p = j
    · subst p
      rw [sw_left] at hp hinc
      rcases lt_or_gt_of_ne hqk with hlt | hgt
      · exact oldB i j q hlt ⟨hij,hpq,wi.trans hp,wj.trans hp,inc⟩
      · exact oldA k q r hr ⟨hgt,hqr,hp,hq,hinc⟩
    by_cases hpk : p = k
    · subst p
      rw [sw_right] at hp hinc
      exact oldA j q r hr ⟨hjk.trans hpq,hqr,hp,hq,hinc⟩
    rw [sw_other hpj hpk] at hp hinc
    exact oldA p q r hr ⟨hpq,hqr,hp,hq,hinc⟩
  refine ⟨fun p q r a b c ha hb => (earlierA p q r ha).trans (laterB a b c hb),
    ⟨i, hij,hjk,?_,?_,?_⟩, fun p q r ha => ⟨earlierA p q r ha,?_⟩⟩
  · simpa [sw_other hij.ne hik.ne] using wi
  · simpa using wj
  · simpa [sw_other hij.ne hik.ne] using inc
  rintro rfl
  by_contra! h
  obtain ⟨hpq,hqk,hp,hq,hinc⟩ := ha
  rw [sw_other h.ne.symm hqk.ne, sw_right] at hq
  rw [sw_other h.ne.symm hqk.ne] at hp
  rw [sw_right] at hinc
  by_cases hpj : p = j
  · subst p
    rw [sw_left] at hp
    exact oldB i j q hqk ⟨hij,h,wi.trans hp,wj.trans hp,inc⟩
  rw [sw_other hpj (hpq.trans hqk).ne] at hp hinc
  rcases lt_or_gt_of_ne hpj with hlt | hgt
  · exact oldB p j q hqk ⟨hlt,h,hp,hq,hinc⟩
  · exact oldB j p q hqk ⟨hgt,hpq,hq,hp,hinc.2,hinc.1⟩

lemma uniqueA {j' k' : Fin n} (h : BestA w j k) (h' : BestA w j' k') :
    j = j' ∧ k = k' := by
  obtain ⟨i,hi⟩ := h.1
  obtain ⟨i',hi'⟩ := h'.1
  have e := le_antisymm (h'.2 i j k hi).1 (h.2 i' j' k' hi').1
  exact ⟨le_antisymm ((h'.2 i j k hi).2 e) ((h.2 i' j' k' hi').2 e.symm),e⟩

end OMA.P_mo_212683

open OMA.P_mo_212683

theorem OMA.solution : type_of% @OMA.S_mo_212683.main := by
  intro P _ _
  classical
  let W := Fin (Fintype.card P) ≃ P
  let G := {w : W // Good w}
  let a : G → Prop := fun w => ∀ i j k, ¬ OccursA w.val i j k
  let b : G → Prop := fun w => ∀ i j k, ¬ OccursB w.val i j k
  have ex (w : {w : G // ¬ b w}) : ∃ j k, BestB w.val.val j k := by
    apply getBest
    simpa [b] using w.property
  choose j k h using ex
  let f : {w : G // ¬ b w} → {w : G // ¬ a w} := fun w =>
    ⟨⟨sw w.val.val (j w) (k w), (swap_best w.val.property (h w)).1⟩,
     fun hn => by
       obtain ⟨i,hi⟩ := (swap_best w.val.property (h w)).2.1
       exact hn i (j w) (k w) hi⟩
  have inj : Function.Injective f := by
    intro u v e
    have eq : sw u.val.val (j u) (k u) = sw v.val.val (j v) (k v) :=
      congrArg (fun x => x.val.val) e
    have hu := (swap_best u.val.property (h u)).2
    have hv := (swap_best v.val.property (h v)).2
    rw [← eq] at hv
    obtain ⟨ej,ek⟩ := uniqueA hu hv
    rw [ej,ek] at eq
    exact Subtype.ext (Subtype.ext (by
      have he := congrArg (fun w => sw w (j v) (k v)) eq
      simpa only [sw_twice] using he))
  have hc := Fintype.card_le_of_injective f inj
  rw [Fintype.card_subtype_compl, Fintype.card_subtype_compl] at hc
  have ca : Fintype.card {w : G // a w} ≤ Fintype.card G :=
    Fintype.card_le_of_injective _ Subtype.coe_injective
  have cb : Fintype.card {w : G // b w} ≤ Fintype.card G :=
    Fintype.card_le_of_injective _ Subtype.coe_injective
  have ea : {w : W // ∀ i j k, ¬ OccursA w i j k} ≃ {w : G // a w} :=
    ⟨fun w => ⟨⟨w.val, fun p q r _ _ _ ha _ => (w.property p q r ha).elim⟩,w.property⟩,
     fun w => ⟨w.val.val,w.property⟩, fun _ => rfl, fun _ => rfl⟩
  have eb : {w : W // ∀ i j k, ¬ OccursB w i j k} ≃ {w : G // b w} :=
    ⟨fun w => ⟨⟨w.val, fun _ _ _ p q r _ hb => (w.property p q r hb).elim⟩,w.property⟩,
     fun w => ⟨w.val.val,w.property⟩, fun _ => rfl, fun _ => rfl⟩
  simp only [Nat.card_eq_fintype_card]
  rw [Fintype.card_congr ea, Fintype.card_congr eb]
  omega
