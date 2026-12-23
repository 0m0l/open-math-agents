import OMAReductions.R_mo_417403_R1

open OMA.S_mo_417403
namespace LiftTower

theorem build {I : Type} {r : I → I → Prop} (wf : WellFounded r)
    (tr : ∀ {i j k}, r i j → r j k → r i k)
    {Y : I → Type} (P : ∀ i, Y i → Prop)
    (Q : ∀ i j, r i j → Y i → Y j → Prop)
    (step : ∀ j (a : ∀ i, r i j → Y i),
      (∀ i h, P i (a i h)) →
      (∀ i k (h : r i k) (g : r k j), Q i k h (a i (tr h g)) (a k g)) →
      ∃ b, P j b ∧ ∀ i h, Q i j h (a i h) b) :
    ∃ a : ∀ i, Y i, (∀ i, P i (a i)) ∧ ∀ i j h, Q i j h (a i) (a j) := by
  classical
  let Good := fun j (a : ∀ i, r i j → Option (Y i)) (b : Y j) =>
    P j b ∧ ∀ i h, ∃ x, a i h = some x ∧ Q i j h x b
  let F := fun j (a : ∀ i, r i j → Option (Y i)) =>
    if h : ∃ b, Good j a b then some h.choose else none
  let z : ∀ i, Option (Y i) := wf.fix F
  have hz : ∀ j, ∃ b, z j = some b ∧ Good j (fun i _ => z i) b := by
    intro j
    induction j using wf.induction with
    | h j ih =>
      let a := fun i h => (ih i h).choose
      have ha (i) (h : r i j) : z i = some (a i h) := (ih i h).choose_spec.1
      have ex : ∃ b, Good j (fun i _ => z i) b := by
        have hc : ∀ i k (h : r i k) (g : r k j), Q i k h (a i (tr h g)) (a k g) := by
          intro i k h g
          obtain ⟨x, hx, hq⟩ := (ih k g).choose_spec.2.2 i h
          rw [Option.some.inj ((ha i (tr h g)).symm.trans hx)]
          exact hq
        obtain ⟨b, hb, hq⟩ := step j a (fun i h => (ih i h).choose_spec.2.1) hc
        exact ⟨b, hb, fun i h => ⟨_, ha i h, hq i h⟩⟩
      refine ⟨ex.choose, ?_, ex.choose_spec⟩
      exact (wf.fix_eq F j).trans (dif_pos ex)
  refine ⟨fun i => (hz i).choose, fun i => (hz i).choose_spec.2.1, ?_⟩
  intro i j h
  obtain ⟨x, hx, hq⟩ := (hz j).choose_spec.2.2 i h
  dsimp only
  rw [Option.some.inj ((hz i).choose_spec.1.symm.trans hx)]
  exact hq

theorem assoc {A B C D : SSet} (g : SSetHom C D) (f : SSetHom B C) (a : SSetHom A B) :
    sComp (sComp g f) a = sComp g (sComp f a) := rfl

theorem descend {J : Type} {D : Diag J} {B X S : SSet}
    {c : Cocone D B} (hc : IsColimit D c) (p : SSetHom X S) (v : SSetHom B S)
    (a : ∀ i, SSetHom (D.obj i) X)
    (ha : ∀ i, sComp p (a i) = sComp v (c.leg i))
    (hq : ∀ {i j} (h : D.Hom i j), sComp (a j) (D.map h) = a i) :
    ∃ b, sComp p b = v ∧ ∀ i, sComp b (c.leg i) = a i := by
  obtain ⟨b, hb⟩ := (hc X ⟨a, hq⟩).1
  refine ⟨b, (hc S ⟨fun i => sComp v (c.leg i), ?_⟩).2 _ _ ?_ (fun _ => rfl), hb⟩
  · intro i j h
    rw [assoc, c.comm]
  · intro i
    rw [assoc, hb]
    exact ha i

theorem retract {A B C D X S : SSet} {F : SSetHom A B} {f : SSetHom C D}
    (hr : IsRetract F f) {p : SSetHom X S} (hf : HasLLP f p) : HasLLP F p := by
  obtain ⟨i, r, j, s, hi, hj, h, k⟩ := hr
  intro u v e
  obtain ⟨l, hl, pl⟩ := hf (sComp u r) (sComp v s) (by rw [← assoc, e, assoc, k, assoc])
  refine ⟨sComp l j, ?_, ?_⟩
  · rw [assoc, ← h, ← assoc, hl, assoc, hi]
    rfl
  · rw [← assoc, pl, assoc, hj]
    rfl

end LiftTower
open LiftTower
theorem OMA.solution : OMA.R_mo_417403_R1.H3 := by
  intro Fib
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro A B C D f g e hf X S p hp
    apply retract _ (hf p hp)
    refine ⟨e.domIso.invHom, e.domIso.toHom, e.codIso.invHom, e.codIso.toHom,
      e.domIso.right_inv, e.codIso.right_inv, ?_, e.comm.symm⟩
    have h := congrArg (fun k => sComp e.codIso.invHom (sComp k e.domIso.invHom)) e.comm
    rw [← assoc, ← assoc, e.codIso.left_inv, assoc, assoc, e.domIso.right_inv] at h
    exact h
  · intro A B C D f g h F sq hf X S p hp u v e
    obtain ⟨l, hl, pl⟩ := hf p hp (sComp u g) (sComp v h) (by
      rw [← assoc, e, assoc, ← sq.1, assoc])
    obtain ⟨w, hw, hw'⟩ := (sq.2 X u l hl).1
    refine ⟨w, hw, (sq.2 S (sComp v F) (sComp v h) (by rw [assoc, sq.1, assoc])).2
      _ _ ?_ ?_ rfl rfl⟩
    · rw [assoc, hw, e]
    · rw [assoc, hw', pl]
  · intro A B f ht X S p hp u v e
    obtain ⟨D,c,i,hc,rfl',hs⟩ := ht
    subst f
    let R := fun a b => D.le a b ∧ a ≠ b
    have tr : ∀ {a b d}, R a b → R b d → R a d := by
      intro a b d h k
      exact ⟨D.wo.le_trans _ _ _ h.1 k.1, fun eq => h.2
        (D.wo.le_antisymm _ _ h.1 (eq.symm ▸ k.1))⟩
    let P := fun j (l : SSetHom (D.obj j) X) =>
      sComp p l = sComp v (c.leg j) ∧ sComp l (sComp (D.map (D.bot_le j)) i.toHom) = u
    let Q := fun a b (h : R a b) (l : SSetHom (D.obj a) X) (k : SSetHom (D.obj b) X) =>
      sComp k (D.map h.1) = l
    have step : ∀ j (a : ∀ k, R k j → SSetHom (D.obj k) X),
        (∀ k h, P k (a k h)) →
        (∀ k t (h : R k t) (g : R t j), Q k t h (a k (tr h g)) (a t g)) →
        ∃ b, P j b ∧ ∀ k h, Q k j h (a k h) b := by
      intro j a ha hq
      have compat (k t) (h : D.le k t) (g : R t j) (d : R k j) :
          sComp (a t g) (D.map h) = a k d := by
        by_cases eq : k = t
        · subst k
          erw [D.map_id]
          rfl
        exact hq k t ⟨h, eq⟩ g
      by_cases hj : j = D.bot
      · subst j
        refine ⟨sComp u i.invHom, ⟨?_, ?_⟩, ?_⟩
        · erw [← assoc, e, assoc, assoc, i.right_inv]
          rfl
        · erw [D.map_id]
          change sComp u (sComp i.invHom i.toHom) = u
          erw [i.left_inv]
          rfl
        · intro k h
          exact (h.2 (D.wo.le_antisymm _ _ h.1 (D.bot_le k))).elim
      have extend (b : SSetHom (D.obj j) X) (hb : sComp p b = sComp v (c.leg j))
          (ht : ∀ k h, Q k j h (a k h) b) : P j b := by
        have d : R D.bot j := ⟨D.bot_le _, Ne.symm hj⟩
        have h := (ha D.bot d).2
        erw [D.map_id] at h
        refine ⟨hb, ?_⟩
        erw [← assoc, show sComp b (D.map (D.bot_le j)) = a D.bot d from ht _ d]
        exact h
      by_cases he : ∃ t, IsPred D.le t j
      · obtain ⟨t, h⟩ := he
        obtain ⟨b, hb, pb⟩ := hs t j h p hp (a t h.1) (sComp v (c.leg j)) (by
          erw [(ha t h.1).1]
          exact congrArg (sComp v) (c.comm (j := t) (k := j) ⟨h.1.1⟩).symm)
        have ht : ∀ k d, Q k j d (a k d) b := by
          intro k d
          unfold Q
          erw [D.map_comp (h.2 k d) h.1.1, ← assoc, hb]
          exact compat k t _ h.1 d
        exact ⟨b, extend b pb ht, ht⟩
      obtain ⟨b, pb, hb⟩ := descend (D.limit_colim j hj he) p (sComp v (c.leg j))
        (fun k => a k.val k.property) (by
          intro k
          exact (ha k.val k.property).1.trans (congrArg (sComp v)
            (c.comm (j := k.val) (k := j) ⟨k.property.1⟩).symm))
        (fun {k t} h => compat k.val t.val h.down t.property k.property)
      have ht : ∀ k d, Q k j d (a k d) b := fun k d => hb ⟨k,d⟩
      exact ⟨b, extend b pb ht, ht⟩
    obtain ⟨a, ha, hq⟩ := build D.wo.wf tr P Q step
    obtain ⟨l, pl, hl⟩ := descend hc p v a (fun k => (ha k).1) (by
      intro k j h
      by_cases eq : k = j
      · subst k
        change sComp (a j) (D.map _) = a j
        erw [D.map_id]
        rfl
      exact hq k j ⟨h.down, eq⟩)
    refine ⟨l, ?_, pl⟩
    erw [← assoc, hl]
    have h := (ha D.bot).2
    erw [D.map_id] at h
    exact h
  · intro A B C D F f hr hf X S p hp
    exact retract hr (hf p hp)
