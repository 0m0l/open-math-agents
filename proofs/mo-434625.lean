import OMAStatements.S_mo_434625

/-!
Same-color cover neighbors on one side of a vertex form a chain joined by
opposite-color cover edges. This recovers the division into incoming and
outgoing neighbors up to reversal, so any disagreement between orientations
is constant on each monochromatic component. One color is connected and fixes
the half-turn. The components of the other color give the reflection blocks.
-/

open OMA.S_mo_434625

namespace OMA.Mo434625

variable {n : ℕ}

private def plotBefore (x y : Fin n → Fin n) (red : Bool) (a b : Fin n) : Prop :=
  x a < x b ∧ if red then y a < y b else y b < y a

private def plotCover (x y : Fin n → Fin n) (red : Bool) (a b : Fin n) : Prop :=
  plotBefore x y red a b ∧ ¬ ∃ t, plotBefore x y red a t ∧ plotBefore x y red t b

/-- A point above and to the right of `z` has a successor of `z` weakly below
and to its left. -/
private theorem successor_le {x y : Fin n → Fin n} {z t : Fin n}
    (ht : plotBefore x y true z t) :
    ∃ u, plotCover x y true z u ∧ x u ≤ x t ∧ y u ≤ y t := by
  induction ht_rank : (x t).val using Nat.strong_induction_on generalizing t with
  | h k ih =>
    by_cases h : ∃ v, plotBefore x y true z v ∧ plotBefore x y true v t
    · obtain ⟨v, hzv, hvt⟩ := h
      have hv : (x v).val < k := ht_rank ▸ hvt.1
      obtain ⟨u, hzu, hx, hy⟩ := ih (x v).val hv hzv rfl
      exact ⟨u, hzu, hx.trans hvt.1.le, hy.trans hvt.2.le⟩
    · exact ⟨t, ⟨ht, h⟩, le_rfl, le_rfl⟩

/-- All upper covers of a point can be joined using opposite-color cover edges
among those upper covers. -/
private theorem successor_side {x y : Fin n → Fin n} {z : Fin n}
    (hx : Function.Injective x) (hy : Function.Injective y) {S : Fin n → Prop}
    (edge : ∀ {a b}, plotCover x y true z a → plotCover x y true z b →
      plotCover x y false a b → (S a ↔ S b))
    {a b : Fin n}
    (ha : plotCover x y true z a) (hb : plotCover x y true z b) :
    S a ↔ S b := by
  suffices ordered : ∀ {a b}, x a < x b → plotCover x y true z a →
      plotCover x y true z b → (S a ↔ S b) by
    rcases lt_trichotomy (x a) (x b) with h | h | h
    · exact ordered h ha hb
    · rw [hx h]
    · exact (ordered h hb ha).symm
  clear a b ha hb
  intro a b hab ha hb
  induction hgap : (x b).val - (x a).val using Nat.strong_induction_on generalizing a b with
  | h k ih =>
    have hyba : y b < y a := by
      exact lt_of_not_ge fun hle =>
        hb.2 ⟨a, ha.1, ⟨hab, lt_of_le_of_ne hle (hy.ne (hab.ne ∘ congrArg x))⟩⟩
    by_cases h : ∃ t, plotBefore x y false a t ∧ plotBefore x y false t b
    · obtain ⟨t, hat, htb⟩ := h
      have hzt : plotBefore x y true z t :=
        ⟨ha.1.1.trans hat.1, hb.1.2.trans htb.2⟩
      obtain ⟨u, hu, hxu, hyu⟩ := successor_le hzt
      have hxu_b : x u < x b := hxu.trans_lt htb.1
      have hxa_u : x a < x u := by
        by_contra! hle
        have hyua : y u < y a := hyu.trans_lt hat.2
        have hxua : x u < x a :=
          lt_of_le_of_ne hle (hx.ne (hyua.ne ∘ congrArg y))
        exact ha.2 ⟨u, hu.1, ⟨hxua, hyua⟩⟩
      have hk₁ : (x u).val - (x a).val < k := by
        change (x a).val < (x u).val at hxa_u
        change (x u).val < (x b).val at hxu_b
        omega
      have hk₂ : (x b).val - (x u).val < k := by
        change (x a).val < (x u).val at hxa_u
        change (x u).val < (x b).val at hxu_b
        omega
      exact (ih _ hk₁ hxa_u ha hu rfl).trans (ih _ hk₂ hxu_b hu hb rfl)
    · exact edge ha hb ⟨⟨hab, hyba⟩, h⟩

private def rank (backwards : Bool) (a : Fin n) : Fin n :=
  if backwards then a.rev else a

private theorem rank_injective (backwards : Bool) :
    Function.Injective (rank (n := n) backwards) := by
  cases backwards
  · exact Function.injective_id
  · exact Fin.rev_injective

private theorem plotBefore_rank (p : Equiv.Perm (Fin n)) (c d red : Bool) (a b : Fin n) :
    plotBefore (rank d) (fun u => rank (if d then c else !c) (p u)) red a b ↔
      (if d then before p (if red then c else !c) b a
       else before p (if red then c else !c) a b) := by
  cases c <;> cases d <;> cases red <;> simp [plotBefore, rank, before, Fin.rev_lt_rev]

private theorem plotCover_rank (p : Equiv.Perm (Fin n)) (c d red : Bool) (a b : Fin n) :
    plotCover (rank d) (fun u => rank (if d then c else !c) (p u)) red a b ↔
      (if d then cover p (if red then c else !c) b a
       else cover p (if red then c else !c) a b) := by
  simp only [plotCover, cover, plotBefore_rank]
  cases d <;> simp [and_comm]

private def preservesVisible (p q labels : Equiv.Perm (Fin n)) : Prop :=
  ∀ c a b, visible p c a b ↔ visible q c (labels a) (labels b)

variable {p q labels : Equiv.Perm (Fin n)} {c : Bool} {a b z : Fin n}

private theorem before_trans (hab : before p c a z) (hzb : before p c z b) :
    before p c a b := by
  refine ⟨hab.1.trans hzb.1, ?_⟩
  cases c
  · exact hzb.2.trans hab.2
  · exact hab.2.trans hzb.2

private theorem visible_swap (h : visible p c a b) : visible p c b a :=
  h.symm

private theorem not_visible_other (h : before p c a b) : ¬ visible p (!c) a b := by
  rintro (hab | hba)
  · cases c <;> exact lt_asymm h.2 hab.1.2
  · exact lt_asymm h.1 hba.1.1

/-- Two incident edges of one color with an opposite-color edge between their
other endpoints cannot form a directed path. -/
private theorem side_of_triangle (ha : visible p c z a) (hb : visible p c z b)
    (hab : visible p (!c) a b) : z < a ↔ z < b := by
  rcases ha with hza | haz <;> rcases hb with hzb | hbz
  · exact iff_of_true hza.1.1 hzb.1.1
  · exact (not_visible_other (before_trans hbz.1 hza.1) (visible_swap hab)).elim
  · exact (not_visible_other (before_trans haz.1 hzb.1) hab).elim
  · exact iff_of_false haz.1.1.not_gt hbz.1.1.not_gt

private theorem visible_of_plotCover_rank (p : Equiv.Perm (Fin n)) (c d red : Bool)
    {a b : Fin n}
    (h : plotCover (rank d) (fun u => rank (if d then c else !c) (p u)) red a b) :
    visible p (if red then c else !c) a b := by
  have h' := (plotCover_rank p c d red a b).mp h
  cases d
  · exact Or.inl h'
  · exact Or.inr h'

private theorem side_of_covers (h : preservesVisible p q labels) (d : Bool)
    (ha : if d then cover p c a z else cover p c z a)
    (hb : if d then cover p c b z else cover p c z b) :
    labels z < labels a ↔ labels z < labels b := by
  refine successor_side (x := rank d) (y := fun u => rank (if d then c else !c) (p u))
    (rank_injective d) ((rank_injective _).comp p.injective) (S := fun t => labels z < labels t)
    ?_ ((plotCover_rank p c d true z a).mpr ha) ((plotCover_rank p c d true z b).mpr hb)
  intro u v hzu hzv huv
  exact side_of_triangle
    ((h c z u).mp (visible_of_plotCover_rank p c d true hzu))
    ((h c z v).mp (visible_of_plotCover_rank p c d true hzv))
    ((h (!c) u v).mp (visible_of_plotCover_rank p c d false huv))

private theorem side_forward (h : preservesVisible p q labels)
    (ha : visible p c z a) (hb : visible p c z b) (hs : z < a ↔ z < b) :
    labels z < labels a ↔ labels z < labels b := by
  rcases ha with hza | haz <;> rcases hb with hzb | hbz
  · exact side_of_covers h false hza hzb
  · exact (lt_asymm hbz.1.1 (hs.mp hza.1.1)).elim
  · exact (lt_asymm haz.1.1 (hs.mpr hzb.1.1)).elim
  · exact side_of_covers h true haz hbz

private theorem side_iff (h : preservesVisible p q labels)
    (ha : visible p c z a) (hb : visible p c z b) :
    (z < a ↔ z < b) ↔ (labels z < labels a ↔ labels z < labels b) := by
  refine ⟨side_forward h ha hb, fun hs => ?_⟩
  have hinv : preservesVisible q p labels.symm := by
    intro red u v
    simpa using (h red (labels.symm u) (labels.symm v)).symm
  simpa using side_forward hinv ((h c z a).mp ha) ((h c z b).mp hb) hs

private def agrees (labels : Equiv.Perm (Fin n)) (a b : Fin n) : Prop :=
  a < b ↔ labels a < labels b

private theorem reverse_lt_iff_not_lt {α : Type*} [LinearOrder α] {u v : α} (h : u ≠ v) :
    v < u ↔ ¬ u < v :=
  ⟨fun hlt => hlt.not_gt, fun hn => lt_of_le_of_ne (le_of_not_gt hn) h.symm⟩

private theorem agrees_swap : agrees labels a b ↔ agrees labels b a := by
  by_cases hab : a = b
  · subst b
    rfl
  · unfold agrees
    rw [reverse_lt_iff_not_lt hab, reverse_lt_iff_not_lt (labels.injective.ne hab)]
    tauto

private theorem agrees_at_vertex (h : preservesVisible p q labels)
    (ha : visible p c z a) (hb : visible p c z b) :
    agrees labels z a ↔ agrees labels z b := by
  have hs := side_iff h ha hb
  unfold agrees
  tauto

open scoped Classical in
private noncomputable def turn (p labels : Equiv.Perm (Fin n)) (c : Bool) (a : Fin n) : Bool :=
  decide (∃ b, visible p c a b ∧ ¬ agrees labels a b)

private theorem turn_iff (h : preservesVisible p q labels) (hab : visible p c a b) :
    turn p labels c a = true ↔ ¬ agrees labels a b := by
  classical
  unfold turn
  rw [decide_eq_true_eq]
  constructor
  · rintro ⟨t, ht, ht'⟩ hagrees
    exact ht' ((agrees_at_vertex h hab ht).mp hagrees)
  · exact fun hn => ⟨b, hab, hn⟩

private theorem turn_eq_of_visible (h : preservesVisible p q labels) (hab : visible p c a b) :
    turn p labels c a = turn p labels c b := by
  apply Bool.eq_iff_iff.mpr
  rw [turn_iff h hab, turn_iff h (visible_swap hab), agrees_swap]

private abbrev components (p : Equiv.Perm (Fin n)) (c : Bool) : Setoid (Fin n) :=
  Relation.EqvGen.setoid (visible p c)

private theorem before_transGen (h : before p c a b) :
    Relation.TransGen (cover p c) a b := by
  induction hgap : b.val - a.val using Nat.strong_induction_on generalizing a b with
  | h k ih =>
    by_cases hmid : ∃ t, before p c a t ∧ before p c t b
    · obtain ⟨t, hat, htb⟩ := hmid
      have hat' : a.val < t.val := hat.1
      have htb' : t.val < b.val := htb.1
      exact (ih (t.val - a.val) (by omega) hat rfl).trans
        (ih (b.val - t.val) (by omega) htb rfl)
    · exact .single ⟨h, hmid⟩

private theorem component_of_chain (h : Relation.TransGen (cover p c) a b) :
    (components p c).r a b := by
  induction h with
  | single h => exact .rel _ _ (Or.inl h)
  | tail _ h ih => exact .trans _ _ _ ih (.rel _ _ (Or.inl h))

private theorem component_of_before (h : before p c a b) : (components p c).r a b :=
  component_of_chain (before_transGen h)

/-- The reversal of an incident edge determines the reversal on its entire
monochromatic component. -/
private theorem turn_eq_of_component (h : preservesVisible p q labels)
    (hab : (components p c).r a b) : turn p labels c a = turn p labels c b := by
  change Relation.EqvGen (visible p c) a b at hab
  induction hab with
  | rel _ _ hab => exact turn_eq_of_visible h hab
  | refl _ => rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih₁ ih₂ => exact ih₁.trans ih₂

private theorem transport_cover (h : preservesVisible p q labels) (hab : cover p c a b) :
    if turn p labels c a then before q c (labels b) (labels a)
    else before q c (labels a) (labels b) := by
  have hv : visible p c a b := Or.inl hab
  rcases (h c a b).mp hv with hq | hq
  · have ht : turn p labels c a = false := Bool.eq_false_iff.mpr fun ht =>
      (turn_iff h hv).mp ht (iff_of_true hab.1.1 hq.1.1)
    rw [ht]
    exact hq.1
  · have ht : turn p labels c a = true := (turn_iff h hv).mpr fun ha =>
      lt_asymm hq.1.1 (ha.mp hab.1.1)
    rw [ht]
    exact hq.1

private theorem transport_before (h : preservesVisible p q labels) (hab : before p c a b) :
    if turn p labels c a then before q c (labels b) (labels a)
    else before q c (labels a) (labels b) := by
  have hchain := before_transGen hab
  clear hab
  induction hchain with
  | single hab => exact transport_cover h hab
  | tail h₁ h₂ ih =>
    have ht := turn_eq_of_component h (component_of_chain h₁)
    have hsecond := transport_cover h h₂
    rw [← ht] at hsecond
    split
    · rename_i ht'
      rw [if_pos ht'] at ih hsecond
      exact before_trans hsecond ih
    · rename_i ht'
      rw [if_neg ht'] at ih hsecond
      exact before_trans ih hsecond

private theorem before_either (p : Equiv.Perm (Fin n)) (c : Bool) (hab : a < b) :
    before p c a b ∨ before p (!c) a b := by
  have hne := p.injective.ne hab.ne
  rcases lt_or_gt_of_ne hne with hlt | hgt <;> cases c
  · exact Or.inr ⟨hab, hlt⟩
  · exact Or.inl ⟨hab, hlt⟩
  · exact Or.inl ⟨hab, hgt⟩
  · exact Or.inr ⟨hab, hgt⟩

private theorem before_of_outside (h : ¬ (components p c).r a b) (hab : a < b) :
    before p (!c) a b :=
  (before_either p c hab).resolve_left fun h' => h (component_of_before h')

/-- Each component is an interval of positions. An edge across an outside
vertex would have to have the opposite color, by transitivity through that vertex. -/
private theorem component_interval (hab : (components p c).r a b) (hat : a < z)
    (htb : z < b) : (components p c).r a z := by
  let B := components p c
  by_contra hz
  let S (u : Fin n) : Prop := B.r u z ∨ u < z
  have step {u v : Fin n} (huv : visible p c u v) (hu : S u) : S v := by
    by_contra hv
    have hnv : ¬ B.r v z := fun h => hv (Or.inl h)
    have hnu : ¬ B.r u z := fun h =>
      hnv (B.iseqv.trans (B.iseqv.symm (Relation.EqvGen.rel _ _ huv)) h)
    have huz : u < z := hu.resolve_left hnu
    have hne : v ≠ z := fun h => hnv (h ▸ B.iseqv.refl v)
    have hzv : z < v :=
      (reverse_lt_iff_not_lt hne).mpr fun h => hv (Or.inr h)
    have hbefore := before_trans (before_of_outside hnu huz)
      (before_of_outside (fun h => hnv (B.iseqv.symm h)) hzv)
    exact not_visible_other hbefore (by simpa using huv)
  have hequiv : Equivalence (fun u v => S u ↔ S v) :=
    ⟨fun _ => Iff.rfl, fun h => h.symm, fun h₁ h₂ => h₁.trans h₂⟩
  have hS : S a ↔ S b := hequiv.eqvGen_iff.mp
    (Relation.EqvGen.mono (fun _ _ h => ⟨step h, step (visible_swap h)⟩) _ _ hab)
  rcases hS.mp (Or.inr hat) with h | h
  · exact hz (B.iseqv.trans hab h)
  · exact lt_asymm h htb

private theorem component_of_outside (h : ¬ (components p c).r a b) :
    (components p (!c)).r a b := by
  rcases lt_trichotomy a b with hab | rfl | hba
  · exact component_of_before (before_of_outside h hab)
  · exact (h ((components p c).iseqv.refl _)).elim
  · exact (components p (!c)).iseqv.symm
      (component_of_before (before_of_outside
        (fun h' => h ((components p c).iseqv.symm h')) hba))

private theorem exists_connected_color (p : Equiv.Perm (Fin n)) :
    ∃ c : Bool, ∀ a b, (components p c).r a b := by
  classical
  by_cases h : ∀ a b, (components p true).r a b
  · exact ⟨true, h⟩
  · push Not at h
    obtain ⟨x, y, hxy⟩ := h
    let B := components p true
    let C := components p false
    have hxy' : C.r x y := component_of_outside hxy
    have from_x (a : Fin n) : C.r x a := by
      by_cases hxa : B.r x a
      · have hya : ¬ B.r y a := fun h => hxy (B.iseqv.trans hxa (B.iseqv.symm h))
        exact C.iseqv.trans hxy' (component_of_outside hya)
      · exact component_of_outside hxa
    exact ⟨false, fun a b => C.iseqv.trans (C.iseqv.symm (from_x a)) (from_x b)⟩

private theorem normal_orders (d : Bool) (hp : before p c a b)
    (hq : if d then before q c (labels b) (labels a) else before q c (labels a) (labels b)) :
    (orientedLT d (labels a) (labels b) ↔ a < b) ∧
    (orientedLT d (q (labels a)) (q (labels b)) ↔ p a < p b) := by
  cases c <;> cases d <;> simp [before, orientedLT] at hp hq ⊢
  all_goals
    refine ⟨iff_of_true hq.1 hp.1, ?_⟩
    first | exact iff_of_true hq.2 hp.2 | exact iff_of_false hq.2.not_gt hp.2.not_gt

private theorem matching_orders (skew : Bool) (h : before p (!skew) a b) :
    (a < b ↔ orientedLT skew (p a) (p b)) ∧ (p a < p b ↔ orientedLT skew a b) := by
  cases skew
  · exact ⟨iff_of_true h.1 h.2, iff_of_true h.2 h.1⟩
  · exact ⟨iff_of_true h.1 h.2, iff_of_false h.2.not_gt h.1.not_gt⟩

private theorem exchanged_orders (skew : Bool) (h : before p skew a b) :
    (¬ a < b ↔ orientedLT skew (p a) (p b)) ∧ (¬ p a < p b ↔ orientedLT skew a b) := by
  cases skew
  · exact ⟨iff_of_false (fun hn => hn h.1) h.2.not_gt, iff_of_true h.2.not_gt h.1⟩
  · exact ⟨iff_of_false (fun hn => hn h.1) h.2.not_gt,
      iff_of_false (fun hn => hn h.2) h.1.not_gt⟩

private theorem orientedLT_swap_iff_not (d : Bool) (h : a ≠ b) :
    orientedLT d b a ↔ ¬ orientedLT d a b := by
  cases d
  · exact reverse_lt_iff_not_lt h
  · exact reverse_lt_iff_not_lt h.symm

private theorem orientedLT_flip_iff_not (d : Bool) (h : a ≠ b) :
    orientedLT (!d) a b ↔ ¬ orientedLT d a b := by
  have heq : orientedLT (!d) a b ↔ orientedLT d b a := by cases d <;> rfl
  exact heq.trans (orientedLT_swap_iff_not d h)

private theorem comparison_swap (d e : Bool) {u v s t : Fin n} (huv : u ≠ v) (hst : s ≠ t)
    (h : orientedLT d v u ↔ orientedLT e t s) :
    orientedLT d u v ↔ orientedLT e s t := by
  rw [orientedLT_swap_iff_not d huv, orientedLT_swap_iff_not e hst] at h
  exact not_iff_not.mp h

private theorem related_of_lt {halfTurn skew : Bool} {B : Setoid (Fin n)} {f : Fin n → Bool}
    (hB : splitBlocks p skew B) (hf : ∀ a b, B.r a b → f a = f b)
    (h : ∀ a b, a < b →
      (B.r a b ∧ f a = true →
        (orientedLT halfTurn (labels a) (labels b) ↔ orientedLT skew (p a) (p b)) ∧
        (orientedLT halfTurn (q (labels a)) (q (labels b)) ↔ orientedLT skew a b)) ∧
      (¬ (B.r a b ∧ f a = true) →
        (orientedLT halfTurn (labels a) (labels b) ↔ a < b) ∧
        (orientedLT halfTurn (q (labels a)) (q (labels b)) ↔ p a < p b))) :
    relatedByReflections p q labels := by
  refine ⟨halfTurn, skew, B, f, hB, hf, fun a b => ?_⟩
  rcases lt_trichotomy a b with hab | rfl | hba
  · exact h a b hab
  · cases halfTurn <;> cases skew <;> simp [orientedLT]
  · have hab := hba.ne'
    have hlabels := labels.injective.ne hab
    have hvalue := q.injective.ne hlabels
    have hp := p.injective.ne hab
    have hf_swap : B.r a b ∧ f a = true ↔ B.r b a ∧ f b = true :=
      ⟨fun ⟨hr, hs⟩ => ⟨B.iseqv.symm hr, (hf a b hr).symm.trans hs⟩,
       fun ⟨hr, hs⟩ => ⟨B.iseqv.symm hr, (hf b a hr).symm.trans hs⟩⟩
    obtain ⟨href, hkeep⟩ := h b a hba
    constructor
    · intro hr
      obtain ⟨hx, hy⟩ := href (hf_swap.mp hr)
      exact ⟨comparison_swap halfTurn skew hlabels hp hx,
        comparison_swap halfTurn skew hvalue hab hy⟩
    · intro hr
      obtain ⟨hx, hy⟩ := hkeep (fun h' => hr (hf_swap.mpr h'))
      exact ⟨comparison_swap halfTurn false hlabels hab hx,
        comparison_swap halfTurn false hvalue hp hy⟩

private theorem reconstruction (h : preservesVisible p q labels) :
    relatedByReflections p q labels := by
  obtain ⟨skew, hconn⟩ : ∃ skew : Bool, ∀ a b, (components p (!skew)).r a b := by
    obtain ⟨c, hc⟩ := exists_connected_color p
    exact ⟨!c, by cases c <;> exact hc⟩
  obtain ⟨halfTurn, hhalf⟩ : ∃ d : Bool, ∀ a, turn p labels (!skew) a = d := by
    by_cases hn : Nonempty (Fin n)
    · obtain ⟨u⟩ := hn
      exact ⟨_, fun a => turn_eq_of_component h (hconn a u)⟩
    · exact ⟨false, fun a => (hn ⟨a⟩).elim⟩
  let B := components p skew
  let reflect (a : Fin n) : Bool := decide (turn p labels skew a ≠ halfTurn)
  have hB : splitBlocks p skew B := by
    refine ⟨fun _ _ _ hab hat htb => component_interval hab hat htb, ?_⟩
    intro a b hab hlt
    have hc := (before_of_outside hab hlt).2
    cases skew <;> exact hc
  have hf (a b : Fin n) (hab : B.r a b) : reflect a = reflect b :=
    congrArg (fun t : Bool => decide (t ≠ halfTurn)) (turn_eq_of_component h hab)
  refine related_of_lt (halfTurn := halfTurn) hB hf ?_
  intro a b hab
  rcases before_either p skew hab with hsk | hbase
  · have hcomp := component_of_before hsk
    have hn := normal_orders _ hsk (transport_before h hsk)
    constructor
    · intro hr
      have hne : turn p labels skew a ≠ halfTurn := by simpa [reflect] using hr.2
      have hflip : halfTurn = !(turn p labels skew a) := Bool.eq_not_of_ne hne.symm
      have he := exchanged_orders skew hsk
      rw [hflip]
      exact ⟨(orientedLT_flip_iff_not _ (labels.injective.ne hab.ne)).trans
          ((not_congr hn.1).trans he.1),
        (orientedLT_flip_iff_not _ (q.injective.ne (labels.injective.ne hab.ne))).trans
          ((not_congr hn.2).trans he.2)⟩
    · intro hr
      have heq : turn p labels skew a = halfTurn := by
        by_contra hne
        exact hr ⟨hcomp, by simp [reflect, hne]⟩
      simpa [heq] using hn
  · have ht := transport_before h hbase
    rw [hhalf a] at ht
    have hn := normal_orders halfTurn hbase ht
    have hm := matching_orders skew hbase
    exact ⟨fun _ => ⟨hn.1.trans hm.1, hn.2.trans hm.2⟩, fun _ => hn⟩

end OMA.Mo434625

theorem OMA.solution : type_of% @OMA.S_mo_434625.main := by
  intro n p q labels h
  exact OMA.Mo434625.reconstruction h
