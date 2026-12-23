import OMAStatements.S_mo_425376

open OMA.S_mo_425376

namespace OMA_Helpers
universe u

def one (C : Type u) (s t : C → C) (m : C → C → C)
    (ss : ∀ x, s (s x) = s x) (tt : ∀ x, t (t x) = t x)
    (st : ∀ x, s (t x) = t x) (ts : ∀ x, t (s x) = s x)
    (lu : ∀ x, m (s x) x = x) (ru : ∀ x, m x (t x) = x)
    (ends : ∀ x y, t x = s y → s (m x y) = s x ∧ t (m x y) = t y)
    (assoc : ∀ x y z, t x = s y → t y = s z → m (m x y) z = m x (m y z)) :
    Cat 1 where
  C := C
  s i x := if i = 0 then s x else x
  t i x := if i = 0 then t x else x
  m i x y := if i = 0 then m x y else x
  top := by rintro (_|i) h x <;> simp_all
  glob := by
    rintro (_|i) (_|j) x <;> simp [ss, tt, st, ts, Nat.succ_min_succ]
  unit := by rintro (_|i) x <;> simp [lu, ru]
  ends := by
    rintro (_|i) x y h
    · exact ends x y h
    · exact ⟨rfl, h⟩
  assoc := by
    rintro (_|i) x y z h k
    · exact assoc x y z h k
    · rfl
  faces := by
    rintro i (_|j) h x y e
    · omega
    · exact ⟨rfl, rfl⟩
  exchange := by
    rintro i (_|j) h a b c d _ _ _ _
    · omega
    · rfl

def pairCat (α : Type u) : Cat 1 :=
  one (α × α) (fun x => (x.1, x.1)) (fun x => (x.2, x.2))
    (fun x y => (x.1, y.2)) (fun _ => rfl) (fun _ => rfl)
    (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
    (fun _ _ _ => ⟨rfl, rfl⟩) (fun _ _ _ _ _ => rfl)

def bad : Cat.{u} 1 :=
  one (ULift.{u} Bool) (fun _ => ⟨true⟩) (fun _ => ⟨true⟩)
    (fun x y => ⟨x.down && y.down⟩) (fun _ => rfl) (fun _ => rfl)
    (fun _ => rfl) (fun _ => rfl) (by intro x; simp) (by intro x; simp)
    (fun _ _ _ => ⟨rfl, rfl⟩) (by intros; simp [Bool.and_assoc])

theorem bad_ng : ¬ bad.{u}.groupoid := by
  intro g
  obtain ⟨b, _, h, _⟩ := g 0 (by decide) (ULift.up false) rfl
  rw [show 1 - (0 + 1) = 0 by rfl, Cat.equiv] at h
  change ULift.up true = ULift.up (false && b.down) at h
  have e : true = false := congrArg ULift.down h
  cases e

abbrev pt := pairCat (ULift.{u} Unit)
abbrev interval := pairCat (ULift.{u} Bool)

def inc : Hom pt.{u} interval.{u} where
  f _ := (⟨false⟩, ⟨false⟩)
  faces := by rintro (_|i) x <;> exact ⟨rfl, rfl⟩
  comp := by rintro (_|i) x y h <;> rfl

theorem eqv0 {T : Cat.{u} 1} {i : ℕ} {a b : T.C} (h : a = b) :
    T.equiv 0 i a b := by
  rw [Cat.equiv]
  exact h

theorem eqv1 {T : Cat.{u} 1} {x y : T.C} (a b : T.C)
    (ha : T.arrow 0 x y a) (hb : T.arrow 0 y x b)
    (h : x = T.m 0 a b) (k : T.m 0 b a = y) : T.equiv 1 0 x y := by
  rw [Cat.equiv]
  exact ⟨a, b, ha, hb, eqv0 h, eqv0 k⟩

theorem inc_we : covers inc.{u} (fun i => interval.equiv (1-i) i) := by
  constructor
  · rintro ⟨a,b⟩ h
    change (a,a) = (a,b) at h
    have e : a = b := congrArg Prod.snd h
    subst b
    refine ⟨(⟨()⟩, ⟨()⟩), rfl, ?_⟩
    exact eqv1 (T := interval) (⟨false⟩,a) (a,⟨false⟩)
      ⟨rfl,rfl,rfl⟩ ⟨rfl,rfl,rfl⟩ rfl rfl
  · intro i hi x y hx hy _ b hb
    have e : x = y := Subsingleton.elim (α := ULift.{u} Unit × ULift.{u} Unit) x y
    subst y
    interval_cases i
    · have h1 : (b.1,b.1) = inc.f x := hb.2.1
      have h2 : (b.2,b.2) = inc.f x := hb.2.2
      refine ⟨x, ⟨rfl, hx, ?_⟩, ?_⟩
      · exact Subsingleton.elim (α := ULift.{u} Unit × ULift.{u} Unit) _ _
      · apply eqv0
        have e1 := congrArg Prod.fst h1.symm
        have e2 := congrArg Prod.snd h2.symm
        exact Prod.ext e1 e2
    · refine ⟨x, ⟨rfl, rfl, rfl⟩, ?_⟩
      apply eqv0
      exact hb.2.1.symm

variable {U V : Cat.{u} 1}

theorem faithful (p : Hom U V) (hp : covers p (fun _ => Eq))
    {x y : U.C} (hs : U.s 0 x = U.s 0 y) (ht : U.t 0 x = U.t 0 y)
    (he : p.f x = p.f y) : x = y := by
  have v := V.top 1 le_rfl (p.f x)
  obtain ⟨a, ha, _⟩ := hp.2 1 le_rfl x y (U.top 1 le_rfl x).1
    (U.top 1 le_rfl y).1 (by intro j hj; obtain rfl : j = 0 := (by omega); exact ⟨hs,ht⟩)
    (p.f x) ⟨(V.top 2 (by decide) _).1, v.1, v.2.trans he⟩
  have w := U.top 1 le_rfl a
  exact ha.2.1.symm.trans (w.1.trans (w.2.symm.trans ha.2.2))

theorem inc_cof : cofibration inc.{u} := by
  intro U V p hp g h comm
  let z : pt.{u}.C := (⟨()⟩, ⟨()⟩)
  let o : ULift.{u} Bool := ⟨false⟩
  have obj : ∀ a : ULift.{u} Bool, ∃ x, U.s 0 x = x ∧ p.f x = h.f (a,a) ∧
      (a = o → x = g.f z) := by
    intro a
    by_cases e : a = o
    · subst a
      exact ⟨g.f z, (g.faces 0 z).1.symm, congrFun comm z, fun _ => rfl⟩
    · obtain ⟨x, hx, ex⟩ := hp.1 (h.f (a,a)) (h.faces 0 (a,a)).1.symm
      exact ⟨x, hx, ex, fun k => (e k).elim⟩
  choose v vs vp vo using obj
  have arr : ∀ a b, ∃ x, U.arrow 0 (v a) (v b) x ∧ p.f x = h.f (a,b) := by
    intro a b
    apply hp.2 0 (by decide) _ _ (vs a) (vs b) (by intro j hj; omega)
    rw [vp, vp]
    exact ⟨(V.top 1 le_rfl _).1, (h.faces 0 (a,b)).1.symm, (h.faces 0 (a,b)).2.symm⟩
  choose f hf fp using arr
  have diag (a) : f a a = v a := by
    apply faithful p hp
    · exact (hf a a).2.1.trans (vs a).symm
    · have htv : U.t 0 (v a) = v a := by
        simpa [vs] using (U.glob 0 0 (v a)).2.2.2
      exact (hf a a).2.2.trans htv.symm
    · exact (fp a a).trans (vp a).symm
  let d : Hom interval.{u} U := {
    f := fun x => f x.1 x.2
    faces := by
      rintro (_|i) ⟨a,b⟩
      · exact ⟨(diag a).trans (hf a b).2.1.symm, (diag b).trans (hf a b).2.2.symm⟩
      · exact ⟨(U.top _ (Nat.succ_pos i) _).1.symm, (U.top _ (Nat.succ_pos i) _).2.symm⟩
    comp := by
      rintro (_|i) ⟨a,b⟩ ⟨c,d⟩ e
      · change (b,b) = (c,c) at e
        obtain rfl : b = c := congrArg Prod.fst e
        change f a d = U.m 0 (f a b) (f b d)
        have k := (hf a b).2.2.trans (hf b d).2.1.symm
        have w := U.ends 0 _ _ k
        apply faithful p hp
        · rw [w.1, (hf a d).2.1, (hf a b).2.1]
        · rw [w.2, (hf a d).2.2, (hf b d).2.2]
        · rw [p.comp 0 _ _ k, fp, fp, fp]
          exact h.comp 0 (a,b) (b,d) rfl
      · change (a,b) = (c,d) at e
        cases e
        change f a b = U.m (i+1) (f a b) (f a b)
        have w := (U.unit (i+1) (f a b)).1
        rw [(U.top _ (Nat.succ_pos i) _).1] at w
        exact w.symm
  }
  refine ⟨d, ?_, ?_⟩
  · funext x
    have e : x = z := Subsingleton.elim (α := ULift.{u} Unit × ULift.{u} Unit) _ _
    subst x
    exact (diag o).trans (vo o rfl)
  · funext x
    exact fp x.1 x.2

def collapse : Hom bad.{u} interval.{u} where
  f _ := (⟨false⟩, ⟨false⟩)
  faces := by rintro (_|i) x <;> exact ⟨rfl, rfl⟩
  comp := by rintro (_|i) x y h <;> rfl

def pick : Hom pt.{u} bad.{u} where
  f _ := ⟨true⟩
  faces := by rintro (_|i) x <;> exact ⟨rfl, rfl⟩
  comp := by rintro (_|i) x y h <;> rfl

def ident : Hom interval.{u} interval.{u} where
  f x := x
  faces _ _ := ⟨rfl, rfl⟩
  comp _ _ _ _ := rfl

theorem no_lift : ¬ folkFibration collapse.{u} := by
  intro hf
  obtain ⟨d, _, e⟩ := hf _ _ inc inc_cof inc_we pick ident rfl
  have k := congrFun e (ULift.up true, ULift.up true)
  change (ULift.up false, ULift.up false) = (ULift.up true, ULift.up true) at k
  cases k

end OMA_Helpers

open OMA_Helpers

-- The groupoid hypotheses belong to the left side of the biconditional.
-- Thus a category with a noninvertible arrow makes that side vacuous.
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_425376.main) := by
  intro h
  exact no_lift ((h 1 bad interval collapse).mp (fun g => (bad_ng g).elim))
