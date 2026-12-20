import OMAStatements.S_mo_419570
import Mathlib

-- Problem: mo-419570
-- Upstream: https://mathoverflow.net/questions/419570
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



namespace OMA.Aux_mo_419570
open OMA.S_mo_419570 OracleProg Filter

abbrev SetB := Nat → Bool
def bit (X : SetB) (x : Nat) : Nat := if X x then 1 else 0

def sub (p : OracleProg) : OracleProg → OracleProg
  | .zero => .zero
  | .succ => .succ
  | .id => .id
  | .pair a b => .pair (sub p a) (sub p b)
  | .fst a => .fst (sub p a)
  | .snd a => .snd (sub p a)
  | .cond a b c => .cond (sub p a) (sub p b) (sub p c)
  | .comp a b => .comp (sub p a) (sub p b)
  | .primrec a b => .primrec (sub p a) (sub p b)
  | .query a => .comp p (sub p a)
  | .mu a => .mu (sub p a)

def tr (P : Option OracleProg) (e : OracleProg) :=
  match P with
  | none => e
  | some p => sub p e

def ask (P : Option OracleProg) (X : SetB) (s x : Nat) : Option Nat :=
  match P with
  | none => some (bit X x)
  | some p => eval s p X x

lemma queryEq (P : Option OracleProg) (X : SetB) (s x : Nat) (a : OracleProg) :
    eval (s+1) (tr P (.query a)) X x =
      match eval s (tr P a) X x with
      | none => none
      | some q => ask P X s q := by
  cases P with
  | none => cases h : eval s a X x <;> simp only [tr, eval, h, ask, bit]
  | some p => cases h : eval s (sub p a) X x <;> simp only [tr, sub, eval, h, ask]
lemma tr_zero (P : Option OracleProg) : tr P (.zero) = .zero := by cases P <;> rfl
lemma tr_succ (P : Option OracleProg) : tr P (.succ) = .succ := by cases P <;> rfl
lemma tr_id (P : Option OracleProg) : tr P (.id) = .id := by cases P <;> rfl
lemma tr_pair (P : Option OracleProg) (a b : OracleProg) : tr P (.pair a b) = .pair (tr P a) (tr P b) := by cases P <;> rfl
lemma tr_fst (P : Option OracleProg) (a : OracleProg) : tr P (.fst a) = .fst (tr P a) := by cases P <;> rfl
lemma tr_snd (P : Option OracleProg) (a : OracleProg) : tr P (.snd a) = .snd (tr P a) := by cases P <;> rfl
lemma tr_cond (P : Option OracleProg) (a b c : OracleProg) : tr P (.cond a b c) = .cond (tr P a) (tr P b) (tr P c) := by cases P <;> rfl
lemma tr_comp (P : Option OracleProg) (a b : OracleProg) : tr P (.comp a b) = .comp (tr P a) (tr P b) := by cases P <;> rfl
lemma tr_primrec (P : Option OracleProg) (a b : OracleProg) : tr P (.primrec a b) = .primrec (tr P a) (tr P b) := by cases P <;> rfl
lemma tr_mu (P : Option OracleProg) (a : OracleProg) : tr P (.mu a) = .mu (tr P a) := by cases P <;> rfl

lemma sim {P Q : Option OracleProg} {X Y : SetB} {F : Filter Nat}
    (H : ∀ s x y, ask P X s x = some y → ∀ᶠ d in F, ask Q Y (s+d) x = some y)
    (s : Nat) :
    (∀ e x y, eval s (tr P e) X x = some y →
      ∀ᶠ d in F, eval (s+d) (tr Q e) Y x = some y) ∧
    (∀ e x n y, evalMu s (tr P e) X x n = some y →
      ∀ᶠ d in F, evalMu (s+d) (tr Q e) Y x n = some y) := by
  induction s with
  | zero => simp [eval, evalMu]
  | succ s ih =>
    obtain ⟨i,j⟩ := ih
    constructor
    · intro e x y h
      simp only [Nat.succ_add]
      cases e with
      | zero | succ | id =>
        simp only [tr_zero, tr_succ, tr_id, eval] at h ⊢
        exact Eventually.of_forall fun _ => h
      | pair a b =>
        simp only [tr_pair, eval] at h ⊢
        split at h <;> try contradiction
        next u v ha hb =>
          filter_upwards [i _ _ _ ha, i _ _ _ hb] with d da db
          rw [da, db]
          exact h
      | fst a | snd a =>
        simp only [tr_fst, tr_snd, eval] at h ⊢
        split at h <;> try contradiction
        next u ha =>
          filter_upwards [i _ _ _ ha] with d da
          rw [da]
          exact h
      | cond a b c =>
        simp only [tr_cond, eval] at h ⊢
        split at h <;> try contradiction
        all_goals
          rename_i ha
          filter_upwards [i _ _ _ ha, i _ _ _ h] with d da db
          rw [da]
          exact db
      | comp a b =>
        simp only [tr_comp, eval] at h ⊢
        split at h <;> try contradiction
        next u hb =>
          filter_upwards [i _ _ _ hb, i _ _ _ h] with d db da
          rw [db]
          exact da
      | primrec a b =>
        simp only [tr_primrec, eval] at h ⊢
        cases hn : (Nat.unpair x).2 with
        | zero =>
          simp only [hn] at h
          exact i _ _ _ h
        | succ k =>
          simp only [hn] at h
          rw [← tr_primrec] at h ⊢
          split at h <;> try contradiction
          next u hu =>
            filter_upwards [i _ _ _ hu, i _ _ _ h] with d du db
            rw [du]
            exact db
      | query a =>
        rw [queryEq] at h
        split at h <;> try contradiction
        next u ha =>
          filter_upwards [i _ _ _ ha, H _ _ _ h] with d da db
          rw [queryEq, da]
          exact db
      | mu a =>
        simp only [tr_mu, eval] at h ⊢
        exact j _ _ _ _ h
    · intro e x n y h
      simp only [Nat.succ_add, evalMu] at h ⊢
      split at h <;> try contradiction
      · rename_i he
        filter_upwards [i _ _ _ he] with d de
        rw [de]
        exact h
      · rename_i he
        filter_upwards [i _ _ _ he, j _ _ _ _ h] with d de dm
        rw [de]
        exact dm

variable {A B C D : SetB} {p e : OracleProg} {x y s t : Nat}

lemma more (h : eval s e A x = some y) (l : s ≤ t) : eval t e A x = some y := by
  obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le l
  exact (sim (P := none) (Q := none) (X := A) (Y := A) (F := pure d)
    (fun _ _ _ a => Eventually.of_forall fun _ => a) s).1 e x y h

def Runs (p : OracleProg) (A B : SetB) := ∀ x, ∃ s, eval s p A x = some (bit B x)

lemma forward (hp : Runs p A B) (h : eval s e B x = some y) :
    ∃ t, eval t (sub p e) A x = some y := by
  have H : ∀ s x y, ask none B s x = some y →
      ∀ᶠ d in atTop, ask (some p) A (s+d) x = some y := by
    intro s x y hy
    obtain ⟨t,ht⟩ := hp x
    filter_upwards [eventually_ge_atTop t] with d hd
    exact (more ht (show t ≤ s+d by omega)).trans hy
  obtain ⟨d,hd⟩ := ((sim H s).1 e x y h).exists
  exact ⟨_,hd⟩

lemma backward (hp : Runs p A B) (h : eval s (sub p e) A x = some y) :
    ∃ t, eval t e B x = some y := by
  have H : ∀ s x y, ask (some p) A s x = some y →
      ∀ᶠ d in atTop, ask none B (s+d) x = some y := by
    intro s x y hy
    obtain ⟨t,ht⟩ := hp x
    exact Eventually.of_forall fun _ =>
      (more ht (le_max_right s t)).symm.trans (more (show eval s p A x = some y from hy)
        (le_max_left s t))
  obtain ⟨d,hd⟩ := ((sim H s).1 e x y h).exists
  exact ⟨_,hd⟩

lemma trans (hc : TuringRed C B) (hb : TuringRed B A) : TuringRed C A := by
  obtain ⟨e,he⟩ := hc
  obtain ⟨p,hp⟩ := hb
  refine ⟨sub p e, fun x => ?_⟩
  obtain ⟨s,hs⟩ := he x
  exact forward (p := p) (B := B) hp hs

lemma liftCE (hc : CEIn C B) (hb : TuringRed B A) : CEIn C A := by
  obtain ⟨e,he⟩ := hc
  obtain ⟨p,hp⟩ := hb
  refine ⟨sub p e, fun x => (he x).trans ?_⟩
  constructor
  · rintro ⟨s,y,h⟩
    obtain ⟨t,ht⟩ := forward (p := p) (A := A) (B := B) hp h
    exact ⟨t,y,ht⟩
  · rintro ⟨s,y,h⟩
    obtain ⟨t,ht⟩ := backward (B := B) hp h
    exact ⟨t,y,ht⟩

def unionB (B C : SetB) (x : Nat) :=
  if x.unpair.1 = 0 then B x.unpair.2 else C x.unpair.2

def branch (b c : OracleProg) : OracleProg :=
  .cond (.fst .id) (.comp b (.snd .id)) (.comp c (.snd .id))

lemma branchEq (b c : OracleProg) (s : Nat) :
    eval (s+4) (branch b c) A x =
      if x.unpair.1 = 0 then eval (s+2) b A x.unpair.2 else eval (s+2) c A x.unpair.2 := by
  cases h : x.unpair.1 <;> simp [branch, eval, h]

lemma branchRun {b c : OracleProg}
    (h : eval s (if x.unpair.1 = 0 then b else c) A x.unpair.2 = some y) :
    ∃ t, eval t (branch b c) A x = some y := by
  refine ⟨s+4, ?_⟩
  rw [branchEq]
  split <;> rename_i hh <;> simp only [hh, ↓reduceIte] at h <;> exact more h (by omega)

lemma unionRed (hb : TuringRed B A) (hc : TuringRed C A) : TuringRed (unionB B C) A := by
  obtain ⟨b,hb⟩ := hb
  obtain ⟨c,hc⟩ := hc
  refine ⟨branch b c, fun x => ?_⟩
  by_cases h : x.unpair.1 = 0
  · obtain ⟨s,hs⟩ := hb x.unpair.2
    apply branchRun (s := s)
    simpa [unionB,h] using hs
  · obtain ⟨s,hs⟩ := hc x.unpair.2
    apply branchRun (s := s)
    simpa [unionB,h] using hs

lemma leftRed : TuringRed B (unionB B C) := by
  refine ⟨.query (.pair .zero .id), fun x => ⟨3, ?_⟩⟩
  simp [eval, unionB]

lemma rightRed : TuringRed C (unionB B C) := by
  refine ⟨.query (.pair (.comp .succ .zero) .id), fun x => ⟨4, ?_⟩⟩
  simp [eval, unionB]

lemma diverge (s n : Nat) : evalMu s .succ A x n = none := by
  induction s generalizing n with
  | zero => rfl
  | succ s ih =>
    rw [evalMu]
    cases s <;> simp [eval, ih]

lemma selfCE (B : SetB) : CEIn B B := by
  let b : OracleProg := .cond (.query .id) (.mu .succ) .zero
  have eqn (s x : Nat) : eval (s+3) b B x = if B x then some 0 else none := by
    cases h : B x <;> simp only [b, eval, h, Bool.false_eq_true, ↓reduceIte, diverge]
  refine ⟨b, fun x => ⟨fun h => ⟨3,0, by simpa [h] using eqn 0 x⟩, ?_⟩⟩
  rintro ⟨s,y,hy⟩
  have h := more hy (show s ≤ s+3 by omega)
  rw [eqn] at h
  split at h <;> simp_all

lemma unionCE (hb : CEIn B A) (hc : CEIn C A) : CEIn (unionB B C) A := by
  obtain ⟨b,hb⟩ := hb
  obtain ⟨c,hc⟩ := hc
  refine ⟨branch b c, fun x => ?_⟩
  have h : unionB B C x = true ↔
      ∃ s y, eval s (if x.unpair.1 = 0 then b else c) A x.unpair.2 = some y := by
    by_cases hx : x.unpair.1 = 0 <;> simp [unionB,hx,hb,hc]
  rw [h]
  constructor
  · rintro ⟨s,y,hy⟩
    obtain ⟨t,ht⟩ := branchRun hy
    exact ⟨t,y,ht⟩
  · rintro ⟨s,y,hy⟩
    have hh := more hy (show s ≤ s+4 by omega)
    rw [branchEq] at hh
    refine ⟨s+2,y,?_⟩
    split <;> rename_i hx <;> simpa [hx] using hh

lemma bottom (A : SetB) : TuringRed (fun _ => false) A :=
  ⟨.zero, fun _ => ⟨1, rfl⟩⟩

end OMA.Aux_mo_419570

open OMA.S_mo_419570 OMA.Aux_mo_419570

theorem OMA.solution : type_of% @OMA.S_mo_419570.main := by
  refine ⟨fun _ => ⟨.query .id, fun _ => ⟨2,rfl⟩⟩, fun _ _ _ => trans, ?_, ?_, ?_, ?_, ?_⟩
  · intro A
    constructor
    · intro h B C hb hc ce
      by_contra hn
      exact h (unionB B C) (unionRed hb hc)
        ⟨B, leftRed, fun r => hn (trans rightRed r), unionCE (selfCE B) ce⟩
    · rintro h D hd ⟨X,hx,hn,ce⟩
      exact hn (h X D (trans hx hd) hd ce)
  · intro A D h hd E he
    exact h E (trans he hd)
  · rintro A ha D hd ⟨X,_,hn,_⟩
    exact hn (trans (trans hd ha) (bottom X))
  · intro A E he hn ce h
    exact h E he ⟨_, bottom E, hn, ce⟩
  · rintro A ⟨_,hmin⟩ h D hd ⟨X,hx,hn,ce⟩
    rcases hmin D hd with hd0 | had
    · exact hn (trans hd0 (bottom X))
    rcases hmin X (trans hx hd) with hx0 | hax
    · exact h ⟨D,had,hd,liftCE ce hx0⟩
    · exact hn (trans hd hax)
