import OMAStatements.S_mo_302145

namespace OMA.S_mo_302145
open FirstOrder FirstOrder.Language

abbrev z {M : Type} [qLang.Structure M] : M := Structure.funMap (L := qLang) (⟨0, rfl⟩ : qLang.Functions 0) Fin.elim0
abbrev s {M : Type} [qLang.Structure M] (x : M) : M := Structure.funMap (L := qLang) (⟨1, rfl⟩ : qLang.Functions 1) ![x]
abbrev a {M : Type} [qLang.Structure M] (x y : M) : M := Structure.funMap (L := qLang) (⟨2, rfl⟩ : qLang.Functions 2) ![x,y]
abbrev m {M : Type} [qLang.Structure M] (x y : M) : M := Structure.funMap (L := qLang) (⟨3, rfl⟩ : qLang.Functions 2) ![x,y]

def num {M : Type} [qLang.Structure M] : ℕ → M
  | 0 => z
  | n+1 => s (num n)
def tnum {α : Type} : ℕ → qLang.Term α
  | 0 => qZero
  | n+1 => qSucc (tnum n)

@[simp] lemma evalZ {M α : Type} [qLang.Structure M] (v : α → M) : (qZero : qLang.Term α).realize v = z := by
  rw [qZero, Term.realize_func]; congr; funext i; exact i.elim0
@[simp] lemma evalS {M α : Type} [qLang.Structure M] (v : α → M) (x : qLang.Term α) : (qSucc x).realize v = s (x.realize v) := by
  rw [qSucc, Term.realize_func]; congr; funext i; fin_cases i; rfl
@[simp] lemma evalA {M α : Type} [qLang.Structure M] (v : α → M) (x y : qLang.Term α) : (qAdd x y).realize v = a (x.realize v) (y.realize v) := by
  rw [qAdd, Term.realize_func]; congr; funext i; fin_cases i <;> rfl
@[simp] lemma evalM {M α : Type} [qLang.Structure M] (v : α → M) (x y : qLang.Term α) : (qMul x y).realize v = m (x.realize v) (y.realize v) := by
  rw [qMul, Term.realize_func]; congr; funext i; fin_cases i <;> rfl
@[simp] lemma evalNum {M α : Type} [qLang.Structure M] (v : α → M) (n : ℕ) : (tnum n).realize v = num n := by
  induction n with
  | zero => simp [tnum, num]
  | succ n ih => simp [tnum, num, ih]

structure Six (M : Type) [qLang.Structure M] : Prop where
  nz : ∀ (x : M), s x ≠ z
  inj : Function.Injective (s : M → M)
  az : ∀ (x : M), a x z = x
  asu : ∀ (x y : M), a x (s y) = s (a x y)
  mz : ∀ (x : M), m x z = z
  msu : ∀ (x y : M), m x (s y) = a (m x y) x

abbrev bv {n : ℕ} (i : Fin n) : qLang.Term (Empty ⊕ Fin n) := Term.var (.inr i)
@[local simp] lemma oneZero {M : Type} (v : Fin 0 → M) (x : M) : Fin.snoc (α := fun _ => M) v x 0 = x := by
  change Fin.snoc (α := fun _ => M) v x (Fin.last 0) = x
  exact Fin.snoc_last (α := fun _ => M) x v
@[local simp] lemma twoZero {M : Type} (v : Fin 1 → M) (x : M) : Fin.snoc (α := fun _ => M) v x 0 = v 0 := by
  change Fin.snoc (α := fun _ => M) v x (Fin.castSucc (0 : Fin 1)) = v 0
  exact Fin.snoc_castSucc (α := fun _ => M) x v (0 : Fin 1)
@[local simp] lemma twoOne {M : Type} (v : Fin 1 → M) (x : M) : Fin.snoc (α := fun _ => M) v x 1 = x := by
  change Fin.snoc (α := fun _ => M) v x (Fin.last 1) = x
  exact Fin.snoc_last (α := fun _ => M) x v
lemma qfeq {n} (t u : qLang.Term (Empty ⊕ Fin n)) : (t.bdEqual u).IsQF := .of_isAtomic (.equal t u)

lemma getSix {M : Type} [qLang.Structure M] (pull : ∀ (p : qLang.Sentence), p.IsUniversal → p ∈ qAxioms → p.Realize M) : Six M := by
  constructor
  · have h := pull (((qSucc (bv 0)).bdEqual qZero).not.all) (.all ((qfeq _ _).not.isUniversal)) (by simp [qAxioms])
    simpa [Sentence.Realize, Formula.Realize, BoundedFormula.realize_all] using h
  · have h := pull ((((qSucc (bv 0)).bdEqual (qSucc (bv 1))).imp ((bv 0).bdEqual (bv 1))).all.all) (.all (.all (((qfeq _ _).imp (qfeq _ _)).isUniversal))) (by simp [qAxioms])
    simpa [Function.Injective, Sentence.Realize, Formula.Realize, BoundedFormula.realize_all] using h
  · have h := pull (((qAdd (bv 0) qZero).bdEqual (bv 0)).all) (.all (qfeq _ _).isUniversal) (by simp [qAxioms])
    simpa [Sentence.Realize, Formula.Realize, BoundedFormula.realize_all] using h
  · have h := pull (((qAdd (bv 0) (qSucc (bv 1))).bdEqual (qSucc (qAdd (bv 0) (bv 1)))).all.all) (.all (.all (qfeq _ _).isUniversal)) (by simp [qAxioms])
    simpa [Sentence.Realize, Formula.Realize, BoundedFormula.realize_all] using h
  · have h := pull (((qMul (bv 0) qZero).bdEqual qZero).all) (.all (qfeq _ _).isUniversal) (by simp [qAxioms])
    simpa [Sentence.Realize, Formula.Realize, BoundedFormula.realize_all] using h
  · have h := pull (((qMul (bv 0) (qSucc (bv 1))).bdEqual (qAdd (qMul (bv 0) (bv 1)) (bv 0))).all.all) (.all (.all (qfeq _ _).isUniversal)) (by simp [qAxioms])
    simpa [Sentence.Realize, Formula.Realize, BoundedFormula.realize_all] using h

lemma sixQ {M : Type} [qLang.Structure M] [M ⊨ qAxioms] : Six M :=
  getSix fun _ _ h => qAxioms.realize_sentence_of_mem h
lemma sixU {M : Type} [qLang.Structure M] [M ⊨ qUniversal] : Six M :=
  getSix fun _ hp hm => qUniversal.realize_sentence_of_mem ⟨hp, Theory.models_sentence_of_mem hm⟩
lemma predecessor {M : Type} [qLang.Structure M] [M ⊨ qAxioms] : ∀ x : M, x ≠ z → ∃ y, x = s y := by
  let p : qLang.Sentence := (((bv 0).bdEqual qZero).not.imp ((bv 0).bdEqual (qSucc (bv 1))).ex).all
  have h : p.Realize M := qAxioms.realize_sentence_of_mem (by simp [p, qAxioms])
  simpa [p, Sentence.Realize, Formula.Realize, BoundedFormula.realize_all] using h
lemma qSum {M : Type} [qLang.Structure M] [M ⊨ qAxioms] (n : ℕ) (x y : M) (h : a x y = num n) :
    ∃ i ≤ n, y = num i := by
  induction n generalizing y with
  | zero =>
    by_cases hy : y = z
    · exact ⟨0, le_rfl, hy⟩
    · obtain ⟨w, rfl⟩ := predecessor y hy
      rw [(sixQ (M := M)).asu] at h
      exact ((sixQ (M := M)).nz _ h).elim
  | succ n ih =>
    by_cases hy : y = z
    · exact ⟨0, Nat.zero_le _, hy⟩
    · obtain ⟨w, rfl⟩ := predecessor y hy
      rw [(sixQ (M := M)).asu, num] at h
      obtain ⟨i, hi, rfl⟩ := ih w ((sixQ (M := M)).inj h)
      exact ⟨i + 1, Nat.succ_le_succ hi, rfl⟩

def disjNum (t : qLang.Term (Empty ⊕ Fin 2)) : ℕ → qLang.BoundedFormula Empty 2
  | 0 => t.bdEqual qZero
  | n+1 => disjNum t n ⊔ t.bdEqual (tnum (n+1))
lemma disjNumQF (t : qLang.Term (Empty ⊕ Fin 2)) (n : ℕ) : (disjNum t n).IsQF := by
  induction n with
  | zero => exact qfeq _ _
  | succ n ih => exact ih.sup (qfeq _ _)
lemma disjNumSpec {M : Type} [qLang.Structure M] (v : Empty → M) (w : Fin 2 → M) (t : qLang.Term (Empty ⊕ Fin 2)) (n : ℕ) :
    (disjNum t n).Realize v w ↔ ∃ i ≤ n, t.realize (Sum.elim v w) = (num i : M) := by
  induction n with
  | zero => simp [disjNum, num]
  | succ n ih =>
    simp only [disjNum, BoundedFormula.realize_sup, ih, BoundedFormula.realize_bdEqual, evalNum]
    constructor
    · rintro (⟨i, hi, he⟩ | he)
      · exact ⟨i, Nat.le_succ_of_le hi, he⟩
      · exact ⟨n+1, le_rfl, he⟩
    · rintro ⟨i, hi, he⟩
      rcases Nat.lt_or_eq_of_le hi with hi | rfl
      · exact Or.inl ⟨i, Nat.le_of_lt_succ hi, he⟩
      · exact Or.inr he
lemma sumU {M : Type} [qLang.Structure M] [M ⊨ qUniversal] (n : ℕ) (x y : M) (h : a x y = num n) :
    ∃ i ≤ n, y = num i := by
  let p : qLang.Sentence := (((qAdd (bv 0) (bv 1)).bdEqual (tnum n)).imp (disjNum (bv 1) n)).all.all
  have hp : p.IsUniversal := .all (.all (((qfeq _ _).imp (disjNumQF _ _)).isUniversal))
  have hpM {N : Type} [qLang.Structure N] : p.Realize N ↔ ∀ u v : N, a u v = num n → ∃ i ≤ n, v = num i := by
    simp [p, Sentence.Realize, Formula.Realize, BoundedFormula.realize_all, disjNumSpec]
  exact (hpM.mp (qUniversal.realize_sentence_of_mem ⟨hp, Theory.models_sentence_iff.mpr (fun _ => hpM.mpr (qSum n))⟩)) x y h

section
variable {M : Type} [qLang.Structure M] [M ⊨ qUniversal]
lemma numInj : Function.Injective (num : ℕ → M) := by
  intro i
  induction i with
  | zero =>
    intro j h
    cases j with
    | zero => rfl
    | succ j => exact ((sixU (M := M)).nz _ h.symm).elim
  | succ i ih =>
    intro j h
    cases j with
    | zero => exact ((sixU (M := M)).nz _ h).elim
    | succ j => exact congrArg Nat.succ (ih ((sixU (M := M)).inj h))
lemma addNum (i j : ℕ) : a (num i : M) (num j) = num (i+j) := by
  induction j with
  | zero => exact (sixU (M := M)).az _
  | succ j ih =>
    change a (num i : M) (s (num j)) = s (num (i + j))
    rw [(sixU (M := M)).asu, ih]
lemma mulNum (i j : ℕ) : m (num i : M) (num j) = num (i*j) := by
  induction j with
  | zero => exact (sixU (M := M)).mz _
  | succ j ih => rw [num, (sixU (M := M)).msu, ih, addNum, Nat.mul_succ]
end

def mle {M : Type} [qLang.Structure M] (x y : M) : Prop := ∃ k, a k x = y
lemma belowNum {M : Type} [qLang.Structure M] [M ⊨ qUniversal] (x : M) (j : ℕ) :
    mle x (num j) ↔ ∃ i ≤ j, x = num i := by
  constructor
  · rintro ⟨k,h⟩; exact sumU j k x h
  · rintro ⟨i,hi,rfl⟩
    exact ⟨num (j-i), by rw [addNum, Nat.sub_add_cancel hi]⟩
lemma mleNum {M : Type} [qLang.Structure M] [M ⊨ qUniversal] (i j : ℕ) :
    mle (num i : M) (num j) ↔ i ≤ j := by
  rw [belowNum]
  simp [numInj.eq_iff]
lemma strictNum {M : Type} [qLang.Structure M] [M ⊨ qUniversal] (x : M) (j : ℕ) :
    mle (s x) (num j) ↔ ∃ i < j, x = num i := by
  rw [belowNum]
  constructor
  · rintro ⟨i,hi,h⟩
    cases i with
    | zero => exact ((sixU (M := M)).nz _ h).elim
    | succ i => exact ⟨i, hi, (sixU (M := M)).inj h⟩
  · rintro ⟨i,hi,rfl⟩; exact ⟨i+1,hi,rfl⟩

inductive E (α : Type)
  | v : α → E α
  | c : ℕ → E α
  | plus : E α → E α → E α
  | times : E α → E α → E α
@[simp] def E.eval {α : Type} (v : α → ℕ) : E α → ℕ
  | .v i => v i
  | .c k => k
  | .plus x y => x.eval v + y.eval v
  | .times x y => x.eval v * y.eval v
@[simp] def E.sub {α β : Type} (f : α → E β) : E α → E β
  | .v i => f i
  | .c k => .c k
  | .plus x y => .plus (x.sub f) (y.sub f)
  | .times x y => .times (x.sub f) (y.sub f)
@[simp] lemma E.eval_sub {α β : Type} (x : E α) (f : α → E β) (v : β → ℕ) :
    (x.sub f).eval v = x.eval (fun i => (f i).eval v) := by induction x <;> simp [*]

abbrev extV {α M : Type} (v : α → M) (x : M) : Option α → M := fun i => i.elim x v
@[local simp] lemma atNone {α M : Type} (v : α → M) (x : M) : extV v x none = x := rfl
@[local simp] lemma atSome {α M : Type} (v : α → M) (x : M) (i : α) : extV v x (some i) = v i := rfl
abbrev liftE {α : Type} (t : E α) : E (Option α) := t.sub (fun i => .v (some i))
abbrev fresh {α : Type} : E (Option α) := .v none
@[simp] lemma evalLift {α : Type} (t : E α) (v : α → ℕ) (w : ℕ) :
    (liftE t).eval (extV v w) = t.eval v := by simp [liftE]
@[simp] lemma evalFresh {α : Type} (v : α → ℕ) (w : ℕ) : fresh.eval (extV v w) = w := rfl
lemma evalExtVSub {α β : Type} (f : α → E β) (v : β → ℕ) (x : ℕ) :
    (fun i => (extV (liftE ∘ f) fresh i).eval (extV v x)) = extV (fun i => (f i).eval v) x := by
  funext i; cases i <;> simp [extV]

inductive C : Type → Type 1
  | eq {α : Type} : E α → E α → C α
  | le {α : Type} : E α → E α → C α
  | both {α : Type} : C α → C α → C α
  | either {α : Type} : C α → C α → C α
  | ex {α : Type} : C (Option α) → C α
  | smallAll {α : Type} : E α → C (Option α) → C α
abbrev C.lt {α : Type} (x y : E α) : C α := .le (.plus x (.c 1)) y
@[simp] def C.truth : {α : Type} → C α → (α → ℕ) → Prop
  | _, .eq x y, v => x.eval v = y.eval v
  | _, .le x y, v => x.eval v ≤ y.eval v
  | _, .both p q, v => p.truth v ∧ q.truth v
  | _, .either p q, v => p.truth v ∨ q.truth v
  | _, .ex p, v => ∃ x, p.truth (extV v x)
  | _, .smallAll t p, v => ∀ x < t.eval v, p.truth (extV v x)
@[simp] def C.sub : {α β : Type} → C α → (α → E β) → C β
  | _, _, .eq x y, f => .eq (x.sub f) (y.sub f)
  | _, _, .le x y, f => .le (x.sub f) (y.sub f)
  | _, _, .both p q, f => .both (p.sub f) (q.sub f)
  | _, _, .either p q, f => .either (p.sub f) (q.sub f)
  | _, _, .ex p, f => .ex (p.sub (extV (liftE ∘ f) fresh))
  | _, _, .smallAll t p, f => .smallAll (t.sub f) (p.sub (extV (liftE ∘ f) fresh))
termination_by structural _ _ p => p
@[simp] lemma C.truth_sub {α β : Type} (p : C α) (f : α → E β) (v : β → ℕ) :
    (p.sub f).truth v ↔ p.truth (fun i => (f i).eval v) := by
  induction p generalizing β with
  | ex p ih => simp only [C.sub, C.truth, ih, evalExtVSub]
  | smallAll t p ih => simp only [C.sub, C.truth, E.eval_sub, ih, evalExtVSub]
  | _ => simp [*]

abbrev seek {α : Type} (f : (E α → E (Option α)) → E (Option α) → C (Option α)) : C α :=
  .ex (f liftE fresh)
abbrev scan {α : Type} (t : E α) (f : (E α → E (Option α)) → E (Option α) → C (Option α)) : C α :=
  .smallAll t (f liftE fresh)
def pairC {α : Type} (x y z : E α) : C α :=
  .either (.both (.lt x y) (.eq z (.plus (.times y y) x)))
    (.both (.le y x) (.eq z (.plus (.plus (.times x x) x) y)))
@[simp] lemma pairC_spec {α : Type} (v : α → ℕ) (x y z : E α) :
    (pairC x y z).truth v ↔ Nat.pair (x.eval v) (y.eval v) = z.eval v := by
  simp only [pairC, C.lt, C.truth, E.eval, Nat.succ_le_iff]
  by_cases h : x.eval v < y.eval v
  · simp [Nat.pair, h, not_le_of_gt h, eq_comm]
  · simp [Nat.pair, h, le_of_not_gt h, eq_comm]
def modC {α : Type} (x y z : E α) : C α :=
  .both (.lt z y) (seek fun l i => .eq (l x) (.plus (l z) (.times (l y) i)))
@[simp] lemma modC_spec {α : Type} (v : α → ℕ) (x y z : E α) (hy : 0 < y.eval v) :
    (modC x y z).truth v ↔ x.eval v % y.eval v = z.eval v := by
  simp only [modC, C.lt, C.truth, E.eval, Nat.succ_le_iff, evalLift, atNone]
  constructor
  · rintro ⟨h, i, hi⟩; rw [hi, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt h]
  · intro h; rw [← h]; exact ⟨Nat.mod_lt _ hy, _, (Nat.mod_add_div _ _).symm⟩
def betaC {α : Type} (n i r : E α) : C α := seek fun l a => seek fun u b =>
  .both (pairC (u a) b (u (l n))) (modC (u a) (.plus (.times (.plus (u (l i)) (.c 1)) b) (.c 1)) (u (l r)))
@[simp] lemma betaC_spec {α : Type} (v : α → ℕ) (n i r : E α) :
    (betaC n i r).truth v ↔ Nat.beta (n.eval v) (i.eval v) = r.eval v := by
  simp only [betaC, C.truth, pairC_spec, modC_spec, Nat.zero_lt_succ, E.eval, evalLift, atNone]
  constructor
  · rintro ⟨a, b, h, hr⟩; simpa [Nat.beta, ← h] using hr
  · intro h; exact ⟨_, _, Nat.pair_unpair _, h⟩

abbrev bvN (x y : ℕ) : Bool → ℕ := fun b => cond b x y
abbrev graphC (p : C Bool) (f : ℕ → ℕ) : Prop := ∀ x y, p.truth (bvN x y) ↔ f x = y
abbrev useC {α : Type} (p : C Bool) (x y : E α) : C α := p.sub (fun b => cond b x y)
lemma useC_spec {α : Type} {p : C Bool} {f : ℕ → ℕ} (hp : graphC p f) (v : α → ℕ) (x y : E α) :
    (useC p x y).truth v ↔ f (x.eval v) = y.eval v := by
  rw [C.truth_sub, ← hp]
  have h : (fun b => (cond b x y).eval v) = bvN (x.eval v) (y.eval v) := by
    funext b; cases b <;> rfl
  rw [h]
def precStep {α : Type} (g : C Bool) (p c i : E α) : C α := seek fun l u => seek fun k j => seek fun t h => seek fun r w =>
  .both (betaC (r (t (k (l c)))) (r (t (k (l i)))) (r (t (k u))))
    (.both (pairC (r (t (k (l i)))) (r (t (k u))) (r (t j)))
    (.both (pairC (r (t (k (l p)))) (r (t j)) (r h))
    (.both (useC g (r h) w) (betaC (r (t (k (l c)))) (.plus (r (t (k (l i)))) (.c 1)) w))))
lemma precStep_spec {α : Type} {G : C Bool} {g : ℕ → ℕ} (hg : graphC G g) (v : α → ℕ) (p c i : E α) :
    (precStep G p c i).truth v ↔ Nat.beta (c.eval v) (i.eval v + 1) = g (Nat.pair (p.eval v) (Nat.pair (i.eval v) (Nat.beta (c.eval v) (i.eval v)))) := by
  simp only [precStep, C.truth, betaC_spec, pairC_spec, useC_spec hg, evalLift, E.eval, atNone]
  aesop

def precC {α : Type} (F G : C Bool) (x y : E α) : C α := seek fun l p => seek fun k n => seek fun t c =>
  .both (pairC (t (k p)) (t n) (t (k (l x))))
    (.both (seek fun r w => .both (useC F (r (t (k p))) w) (betaC (r c) (.c 0) w))
      (.both (betaC c (t n) (t (k (l y)))) (scan (t n) fun r i => precStep G (r (t (k p))) (r c) i)))
lemma precC_spec {α : Type} {F G : C Bool} {f g : ℕ → ℕ} (hf : graphC F f) (hg : graphC G g) (v : α → ℕ) (x y : E α) :
    (precC F G x y).truth v ↔ (x.eval v).unpair.2.rec (f (x.eval v).unpair.1)
       (fun i h => g (Nat.pair (x.eval v).unpair.1 (Nat.pair i h))) = y.eval v := by
  simp only [precC, C.truth, pairC_spec, useC_spec hf, betaC_spec, precStep_spec hg, evalLift, E.eval, atNone]
  constructor
  · rintro ⟨p,n,c,hx,⟨w,hw,hw'⟩,hy,hs⟩
    rw [← hx, Nat.unpair_pair]
    have H : ∀ i ≤ n, Nat.beta c i = i.rec (f p) (fun j h => g (Nat.pair p (Nat.pair j h))) := by
      intro i
      induction i with
      | zero => intro _; exact hw'.trans hw.symm
      | succ i ih =>
        intro hi
        rw [hs i (by omega), ih (by omega)]
    exact (H n le_rfl).symm.trans hy
  · generalize hx : (x.eval v).unpair = pn
    obtain ⟨p,n⟩ := pn
    intro hy
    let recV (i : ℕ) : ℕ := i.rec (f p) (fun j h => g (Nat.pair p (Nat.pair j h)))
    let data := List.ofFn fun j : Fin (n+1) => recV j.val
    let c := Nat.unbeta data
    have hB (i : ℕ) (hi : i ≤ n) : Nat.beta c i = recV i := by
      have hlt : i < data.length := by simp only [data, List.length_ofFn]; omega
      have hb := Nat.beta_unbeta_coe data ⟨i, hlt⟩
      change Nat.beta c i = data[i]'hlt at hb
      simpa only [data, List.getElem_ofFn] using hb
    refine ⟨p,n,c,Nat.pair_eq_of_unpair_eq hx,⟨f p,rfl,hB 0 (Nat.zero_le _)⟩,(hB _ le_rfl).trans hy,?_⟩
    intro i hi
    rw [hB (i+1) (by omega), hB i (by omega)]

lemma natPrimGraph {f : ℕ → ℕ} (h : Nat.Primrec f) : ∃ p : C Bool, graphC p f := by
  let x : E Bool := .v true
  let y : E Bool := .v false
  have vx (a b : ℕ) : x.eval (bvN a b) = a := rfl
  have vy (a b : ℕ) : y.eval (bvN a b) = b := rfl
  induction h with
  | zero => exact ⟨.eq (.c 0) y, fun _ _ => Iff.rfl⟩
  | succ => exact ⟨.eq (.plus x (.c 1)) y, fun _ _ => Iff.rfl⟩
  | left =>
    refine ⟨seek fun l z => pairC (l y) z (l x), fun i j => ?_⟩
    simp only [C.truth, pairC_spec, evalLift, evalFresh, vx, vy]
    exact ⟨fun ⟨k,hk⟩ => by rw [← hk,Nat.unpair_pair], fun h => ⟨i.unpair.2, h ▸ Nat.pair_unpair i⟩⟩
  | right =>
    refine ⟨seek fun l z => pairC z (l y) (l x), fun i j => ?_⟩
    simp only [C.truth, pairC_spec, evalLift, evalFresh, vx, vy]
    exact ⟨fun ⟨k,hk⟩ => by rw [← hk,Nat.unpair_pair], fun h => ⟨i.unpair.1, h ▸ Nat.pair_unpair i⟩⟩
  | pair hf hg ihf ihg =>
    obtain ⟨F,hF⟩ := ihf; obtain ⟨G,hG⟩ := ihg
    refine ⟨seek fun l u => seek fun k w => .both (useC F (k (l x)) (k u)) (.both (useC G (k (l x)) w) (pairC (k u) w (k (l y)))), fun i j => ?_⟩
    simp only [C.truth, useC_spec hF, useC_spec hG, pairC_spec, evalLift, evalFresh, vx, vy]
    aesop
  | comp hf hg ihf ihg =>
    obtain ⟨F,hF⟩ := ihf; obtain ⟨G,hG⟩ := ihg
    refine ⟨seek fun l u => .both (useC G (l x) u) (useC F u (l y)), fun i j => ?_⟩
    simp only [C.truth, useC_spec hF, useC_spec hG, evalLift, evalFresh, vx, vy]
    aesop
  | prec hf hg ihf ihg =>
    obtain ⟨F,hF⟩ := ihf; obtain ⟨G,hG⟩ := ihg
    exact ⟨precC F G x y, fun i j => by simpa only [vx,vy] using precC_spec hF hG (bvN i j) x y⟩

abbrev Fml (α : Type) := qLang.Formula α
abbrev Trm (α : Type) := qLang.Term α
abbrev tv {α : Type} (x : α) : Trm α := .var x
def optBinder {α : Type} : Option α → α ⊕ Fin 1
  | none => .inr 0
  | some i => .inl i
def ex1 {α : Type} (p : Fml (Option α)) : Fml α := (BoundedFormula.relabel optBinder p).ex
def all1 {α : Type} (p : Fml (Option α)) : Fml α := (BoundedFormula.relabel optBinder p).all
lemma mapBind {M α : Type} (v : α → M) (w : Fin 0 → M) (x : M) :
    Sum.elim v ((Fin.snoc (α := fun _ => M) w x) ∘ Fin.castAdd 0) ∘ optBinder = extV v x := by
  funext i
  cases i with
  | none => exact oneZero w x
  | some i => rfl
@[simp] lemma ex1_spec {M α : Type} [qLang.Structure M] (v : α → M) (p : Fml (Option α)) :
    (ex1 p).Realize v ↔ ∃ x, p.Realize (extV v x) := by
  simp only [ex1, Formula.Realize, BoundedFormula.realize_ex, BoundedFormula.realize_relabel, mapBind]
  exact exists_congr (fun _ => Formula.boundedFormula_realize_eq_realize _ _ _)
@[simp] lemma all1_spec {M α : Type} [qLang.Structure M] (v : α → M) (p : Fml (Option α)) :
    (all1 p).Realize v ↔ ∀ x, p.Realize (extV v x) := by
  simp only [all1, Formula.Realize, BoundedFormula.realize_all, BoundedFormula.realize_relabel, mapBind]
  exact forall_congr' (fun _ => Formula.boundedFormula_realize_eq_realize _ _ _)
def bump {α : Type} : Option (Option α) → Option (Option α)
  | none => some none
  | some none => none
  | some (some i) => some (some i)
lemma bump_spec {α M : Type} (v : α → M) (x b : M) : extV (extV v b) x ∘ bump = extV (extV v x) b := by
  funext i
  cases i with
  | none => rfl
  | some i => cases i <;> rfl
abbrev upT {α : Type} (t : Trm α) : Trm (Option α) := t.relabel some
def fle {α : Type} (x y : Trm α) : Fml α := ex1 ((qAdd (tv none) (upT x)).equal (upT y))
@[simp] lemma fle_spec {M α : Type} [qLang.Structure M] (v : α → M) (x y : Trm α) :
    (fle x y).Realize v ↔ mle (x.realize v) (y.realize v) := by
  simp [fle, mle, Function.comp_def]
def Good {M : Type} [qLang.Structure M] (b : M) : Prop := mle z b ∧ ∀ x, mle x b → x ≠ b → mle (s x) b
def goodF : Fml (Option Unit) :=
  fle qZero (tv none) ⊓ all1 ((fle (tv none) (tv (some none))).imp (((tv none).equal (tv (some none))).not.imp (fle (qSucc (tv none)) (tv (some none)))))
@[simp] lemma goodF_spec {M : Type} [qLang.Structure M] (v : Unit → M) (b : M) :
    goodF.Realize (extV v b) ↔ Good b := by simp [goodF, Good]

def E.term {α : Type} : E α → Trm (Option α)
  | .v i => tv (some i)
  | .c k => tnum k
  | .plus x y => qAdd x.term y.term
  | .times x y => qMul x.term y.term
def C.form : {α : Type} → C α → Fml (Option α)
  | _, .eq x y => x.term.equal y.term
  | _, .le x y => fle x.term y.term
  | _, .both p q => p.form ⊓ q.form
  | _, .either p q => p.form ⊔ q.form
  | _, .ex p => ex1 (fle (tv none) (tv (some none)) ⊓ p.form.relabel bump)
  | _, .smallAll t p => all1 ((fle (qSucc (tv none)) (upT t.term)).imp (p.form.relabel bump))

section
variable {M : Type} [qLang.Structure M]
@[simp] lemma termSpec [M ⊨ qUniversal] {α : Type} (t : E α) (v : α → ℕ) (b : M) :
    t.term.realize (extV (num ∘ v) b) = num (t.eval v) := by
  induction t <;> simp [E.term, addNum, mulNum, *]
lemma extMap {α : Type} (v : α → ℕ) (i : ℕ) : extV (num ∘ v) (num i) = (num : ℕ → M) ∘ extV v i := by
  funext j; cases j <;> rfl

lemma C.sound [M ⊨ qUniversal] {α : Type} (p : C α) (v : α → ℕ) (b : ℕ) :
    p.form.Realize (extV ((num : ℕ → M) ∘ v) (num b)) → p.truth v := by
  induction p with
  | eq x y => simp [C.form, (numInj (M := M)).eq_iff]
  | le x y => simp [C.form, mleNum (M := M)]
  | both p q ih ih' => simp only [C.form, Formula.realize_inf, C.truth]; exact fun h => ⟨ih v h.1, ih' v h.2⟩
  | either p q ih ih' => simp only [C.form, Formula.realize_sup, C.truth]; exact fun h => h.elim (Or.inl ∘ ih v) (Or.inr ∘ ih' v)
  | ex p ih =>
    simp only [C.form, ex1_spec, Formula.realize_inf, fle_spec, Term.realize_var, atNone, atSome, Formula.realize_relabel, bump_spec, C.truth]
    rintro ⟨x,hx,h⟩
    obtain ⟨i,_,rfl⟩ := (belowNum x b).mp hx
    exact ⟨i, ih _ (by rwa [← extMap])⟩
  | smallAll t p ih =>
    simp only [C.form, all1_spec, Formula.realize_imp, fle_spec, evalS, Term.realize_var, atNone, Term.realize_relabel, Formula.realize_relabel, bump_spec, C.truth]
    intro h i hi
    apply ih
    rw [← extMap]
    apply h
    have he : extV (extV ((num : ℕ → M) ∘ v) (num b)) (num i) ∘ some = extV (num ∘ v) (num b) := rfl
    rw [he, termSpec]
    exact (strictNum (M := M) _ _).mpr ⟨i,hi,rfl⟩

abbrev Large (b : M) (n : ℕ) := ∀ i ≤ n, mle (num i) b
lemma finiteUniform (n : ℕ) (P : ℕ → ℕ → Prop) (h : ∀ i < n, ∃ k, ∀ l ≥ k, P i l) :
    ∃ k, ∀ l ≥ k, ∀ i < n, P i l := by
  induction n with
  | zero => exact ⟨0, fun _ _ _ hi => (Nat.not_lt_zero _ hi).elim⟩
  | succ n ih =>
    obtain ⟨k,hk⟩ := ih (fun i hi => h i (Nat.lt_succ_of_lt hi))
    obtain ⟨j,hj⟩ := h n (Nat.lt_succ_self n)
    refine ⟨max k j, fun l hl i hi => ?_⟩
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi) with hii | rfl
    · exact hk l (le_trans (le_max_left _ _) hl) i hii
    · exact hj l (le_trans (le_max_right _ _) hl)

lemma C.complete [M ⊨ qUniversal] {α : Type} (p : C α) (v : α → ℕ) (h : p.truth v) :
    ∃ n, ∀ (b : M), Large b n → p.form.Realize (extV (num ∘ v) b) := by
  induction p with
  | eq x y => exact ⟨0, fun b _ => by simpa [C.form] using congrArg (num : ℕ → M) h⟩
  | le x y => exact ⟨0, fun b _ => by simpa [C.form, mleNum (M := M)] using h⟩
  | both p q ih ih' =>
    obtain ⟨i,hi⟩ := ih v h.1; obtain ⟨j,hj⟩ := ih' v h.2
    exact ⟨max i j, fun b hb => Formula.realize_inf.mpr
      ⟨hi b (fun k hk => hb k (le_trans hk (le_max_left _ _))), hj b (fun k hk => hb k (le_trans hk (le_max_right _ _)))⟩⟩
  | either p q ih ih' =>
    rcases h with hp | hq
    · obtain ⟨i,hi⟩ := ih v hp; exact ⟨i, fun b hb => Formula.realize_sup.mpr (Or.inl (hi b hb))⟩
    · obtain ⟨i,hi⟩ := ih' v hq; exact ⟨i, fun b hb => Formula.realize_sup.mpr (Or.inr (hi b hb))⟩
  | ex p ih =>
    obtain ⟨i,hi⟩ := h
    obtain ⟨j,hj⟩ := ih _ hi
    refine ⟨max i j, fun b hb => ?_⟩
    simp only [C.form, ex1_spec, Formula.realize_inf, fle_spec, Term.realize_var, atNone, atSome, Formula.realize_relabel, bump_spec]
    exact ⟨num i, hb _ (le_max_left _ _), by rw [extMap]; exact hj b (fun k hk => hb k (le_trans hk (le_max_right _ _)))⟩
  | smallAll t p ih =>
    have hu : ∀ i < t.eval v, ∃ k, ∀ l ≥ k, ∀ b : M, Large b l → p.form.Realize (extV (num ∘ extV v i) b) := by
      intro i hi
      obtain ⟨k,hk⟩ := ih _ (h i hi)
      exact ⟨k, fun l hl b hb => hk b (fun j hj => hb j (le_trans hj hl))⟩
    obtain ⟨n,hn⟩ := finiteUniform _ _ hu
    refine ⟨n, fun b hb => ?_⟩
    simp only [C.form, all1_spec, Formula.realize_imp, fle_spec, evalS, Term.realize_var, atNone, Term.realize_relabel, Formula.realize_relabel, bump_spec]
    intro x hx
    have he : extV (extV ((num : ℕ → M) ∘ v) b) x ∘ some = extV (num ∘ v) b := rfl
    rw [he, termSpec] at hx
    obtain ⟨i,hi,rfl⟩ := (strictNum (M := M) x (t.eval v)).mp hx
    rw [extMap]
    exact hn n le_rfl i hi b hb

lemma goodNum [M ⊨ qUniversal] (n : ℕ) : Good (num n : M) := by
  refine ⟨(mleNum (M := M) 0 n).mpr (Nat.zero_le _), ?_⟩
  intro x hx hne
  obtain ⟨i,hi,rfl⟩ := (belowNum x n).mp hx
  have hn : i ≠ n := fun e => hne (congrArg num e)
  exact (mleNum (M := M) (i+1) n).mpr (Nat.succ_le_of_lt (lt_of_le_of_ne hi hn))
end

abbrev nc (n : ℕ) : ℕ := termCode (F := qArity) (R := fun _ => none) (tnum (α := Empty ⊕ Fin 1) n)
lemma stepNC (n : ℕ) : nc (n+1) = Nat.pair (Nat.pair 1 (Nat.pair 1 1)) (nc n) + 1 := by
  unfold nc
  simp [tnum, termCode, qSucc, Term.listEncode, List.finRange_succ]
lemma ncPrim : Primrec nc := by
  refine (Primrec.nat_rec₁ (nc 0) (f := fun _ i => Nat.pair (Nat.pair 1 (Nat.pair 1 1)) i + 1) (Primrec.succ.comp (Primrec₂.natPair.comp (Primrec.const _) Primrec.snd))).of_eq ?_
  intro n
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [stepNC]
    exact congrArg (fun x => Nat.pair (Nat.pair 1 (Nat.pair 1 1)) x + 1) ih
abbrev closeN (p : qLang.BoundedFormula Empty 1) (n : ℕ) : qLang.Sentence :=
  (((bv 0).bdEqual (tnum n)) ⊓ p).ex
lemma closeSpec {M : Type} [qLang.Structure M] (f : Fml Unit) (n : ℕ) :
    (M ⊨ closeN (BoundedFormula.relabel Sum.inr (f.relabel fun _ => (0 : Fin 1))) n) ↔ f.Realize (fun _ => (num n : M)) := by
  change (((bv 0).bdEqual (tnum n) ⊓ BoundedFormula.relabel Sum.inr (f.relabel fun _ => (0 : Fin 1))).ex).Realize (default : Empty → M) (default : Fin 0 → M) ↔ _
  simp only [BoundedFormula.realize_ex, BoundedFormula.realize_inf, BoundedFormula.realize_bdEqual, evalNum,
    Term.realize_var, Sum.elim_inr, oneZero, Formula.realize_relabel_sumInr, Formula.realize_relabel, Function.comp_def, exists_eq_left]
lemma codepair {f g : ℕ → ℕ} (hf : Primrec f) (hg : Primrec g) : Primrec (fun n => Nat.pair (f n) (g n)) :=
  Primrec₂.natPair.comp hf hg
lemma closeComp (p : qLang.BoundedFormula Empty 1) : Computable (fun n => formulaCode (F := qArity) (R := fun _ => none) (closeN p n)) := by
  apply Primrec.to_comp
  exact codepair (Primrec.const 3) (codepair (codepair (Primrec.const 4) (codepair (Primrec.const 3)
    (codepair (codepair (Primrec.const 3) (codepair (codepair (Primrec.const 3)
    (codepair (codepair (Primrec.const 1) (codepair (Primrec.const (termCode (F := qArity) (R := fun _ => none) (bv (0 : Fin 1)))) ncPrim))
    (Primrec.const (formulaCode (p.not))))) (Primrec.const (Nat.pair 0 0)))) (Primrec.const (Nat.pair 0 0))))) (Primrec.const (Nat.pair 0 0)))

open Nat.Partrec (Code)
def WitnessA (i : ℕ) : Prop := 0 ∈ (Code.eval (Denumerable.ofNat Code i) i)
def WitnessB (i : ℕ) : Prop := 1 ∈ (Code.eval (Denumerable.ofNat Code i) i)
lemma inseparable {P : ℕ → Prop} (hP : ComputablePred P)
    (ha : ∀ i, WitnessA i → P i) (hb : ∀ i, WitnessB i → ¬ P i) : False := by
  obtain ⟨f, hf, he⟩ := ComputablePred.computable_iff.mp hP
  have hg := Computable.cond hf (Computable.const (1 : ℕ)) (Computable.const 0)
  have hnat : Nat.Partrec (fun n => Part.some (cond (f n) (1 : ℕ) 0)) := Partrec.nat_iff.mp hg
  obtain ⟨c, hc⟩ := Code.exists_code.mp hnat
  let i := Encodable.encode c
  have hi : Denumerable.ofNat Code i = c := Denumerable.ofNat_encode c
  cases h : f i
  · have h0 : WitnessA i := by simp [WitnessA, hi, hc, h]
    have hp := ha i h0
    rw [he] at hp
    simp [h] at hp
  · apply hb i (by simp [WitnessB, hi, hc, h])
    rw [he]
    exact h

def evalFuel (n : ℕ) : ℕ := Encodable.encode (Code.evaln n.unpair.2 (Denumerable.ofNat Code n.unpair.1) n.unpair.1)
lemma evalFuelPrim : Nat.Primrec evalFuel := by
  have h : Primrec (fun n : ℕ => Code.evaln n.unpair.2 (Denumerable.ofNat Code n.unpair.1) n.unpair.1) :=
    Code.primrec_evaln.comp ((Primrec.snd.pair ((Primrec.ofNat Code).comp Primrec.fst)).pair Primrec.fst |>.comp Primrec.unpair)
  exact Primrec.nat_iff.mp (Primrec.encode_iff.mpr h)
lemma evalFuelSpec (i o : ℕ) : (∃ k, evalFuel (Nat.pair i k) = o+1) ↔ o ∈ Code.eval (Denumerable.ofNat Code i) i := by
  rw [Code.evaln_complete]
  refine exists_congr (fun k => ?_)
  cases h : Code.evaln k (Denumerable.ofNat Code i) i <;> simp [evalFuel, h, Option.mem_def]

def acceptC (G : C Bool) (o : ℕ) : C Unit := seek fun l k => seek fun t p =>
  .both (pairC (t (l (.v ()))) (t k) p) (useC G p (.c (o+1)))
lemma acceptSpec {G : C Bool} (hg : graphC G evalFuel) (i o : ℕ) :
    (acceptC G o).truth (fun _ => i) ↔ o ∈ Code.eval (Denumerable.ofNat Code i) i := by
  rw [← evalFuelSpec]
  simp only [acceptC, C.truth, pairC_spec, useC_spec hg, evalLift, E.eval, atNone]
  aesop

def separateF (p q : C Unit) : Fml Unit := ex1 (goodF ⊓ (p.form ⊓ q.form.not))
lemma separateSpec {M : Type} [qLang.Structure M] [M ⊨ qUniversal] (p q : C Unit) (v : Unit → ℕ) :
    (p.truth v → ¬ q.truth v → (separateF p q).Realize (num ∘ v : Unit → M)) ∧
    (q.truth v → ¬ p.truth v → ¬ (separateF p q).Realize (num ∘ v : Unit → M)) := by
  simp only [separateF, ex1_spec, Formula.realize_inf, Formula.realize_not, goodF_spec]
  constructor
  · intro hp hq
    obtain ⟨k,hk⟩ := p.complete (M := M) v hp
    exact ⟨num k, goodNum k, hk _ (fun i hi => (mleNum (M := M) i k).mpr hi), fun h => hq (q.sound v k h)⟩
  · rintro hq hp ⟨b,hb,hy,hn⟩
    by_cases hs : ∃ k, b = num k
    · obtain ⟨k,rfl⟩ := hs
      exact hp (p.sound v k hy)
    · obtain ⟨k,hk⟩ := q.complete (M := M) v hq
      apply hn (hk b ?_)
      have hu (i : ℕ) : mle (num i) b := by
        induction i with
        | zero => exact hb.1
        | succ i ih => exact hb.2 _ ih (fun he => hs ⟨i,he.symm⟩)
      exact fun i _ => hu i

lemma separation : ∃ p : qLang.BoundedFormula Empty 1, ∀ i,
    (WitnessA i → qUniversal.ModelsBoundedFormula (closeN p i)) ∧
    (WitnessB i → qUniversal.ModelsBoundedFormula (closeN p i).not) := by
  obtain ⟨G,hG⟩ := natPrimGraph evalFuelPrim
  let f := separateF (acceptC G 0) (acceptC G 1)
  refine ⟨BoundedFormula.relabel Sum.inr (f.relabel fun _ => (0 : Fin 1)), fun i => ?_⟩
  have ha := acceptSpec hG i 0
  have hb := acceptSpec hG i 1
  constructor
  · intro hi
    apply Theory.models_sentence_iff.mpr
    intro M
    apply (closeSpec (M := M.Carrier) f i).mpr
    exact (separateSpec (M := M.Carrier) _ _ (fun _ => i)).1 (ha.mpr hi) (fun h => Nat.zero_ne_one (Part.mem_unique hi (hb.mp h)))
  · intro hi
    apply Theory.models_sentence_iff.mpr
    intro M
    rw [Sentence.realize_not, closeSpec]
    exact (separateSpec (M := M.Carrier) _ _ (fun _ => i)).2 (hb.mpr hi) (fun h => Nat.zero_ne_one (Part.mem_unique (ha.mp h) hi))

lemma termCodeInj {F R : ℕ → Option ℕ} {n : ℕ} : Function.Injective (@termCode F R n) := by
  intro t u h
  apply Term.listEncode_injective
  unfold termCode at h
  apply List.map_injective_iff.mpr _ (Encodable.encode_injective h)
  intro x y hxy
  rcases x with (e | i) | ⟨d,f⟩ <;> rcases y with (e' | j) | ⟨d',g⟩
  all_goals try contradiction
  all_goals simp only [Nat.pair_eq_pair] at hxy
  · congr; exact Fin.ext hxy.2
  · omega
  · omega
  · obtain ⟨_, rfl, hh⟩ := hxy
    congr
    exact Subtype.ext hh
lemma formulaCodeInj {F R : ℕ → Option ℕ} {n : ℕ} : Function.Injective (@formulaCode F R n) := by
  intro p
  induction p with
  | falsum =>
    intro q h; cases q <;> simp [formulaCode, Nat.pair_eq_pair] at h ⊢
  | equal l r =>
    intro q h; cases q <;> simp [formulaCode, Nat.pair_eq_pair, termCodeInj.eq_iff] at h ⊢
    exact h
  | rel r ts =>
    intro q h; cases q <;> simp [formulaCode, Nat.pair_eq_pair] at h
    next b r' ts' =>
      have ar := (r.property.symm.trans (congrArg R h.1)).trans r'.property
      have he : _ = b := Option.some.inj ar
      subst b
      have hrr : r = r' := Subtype.ext h.1
      subst r'
      have ht : ts = ts' := by
        funext j
        apply termCodeInj
        have hl' := congrArg (fun l : List ℕ => l[j.val]?) h.2
        simpa using hl'
      rw [ht]
  | imp p q hp hq =>
    intro r h; cases r <;> simp [formulaCode, Nat.pair_eq_pair] at h
    next p' q' => rw [hp h.1, hq h.2]
  | all p hp =>
    intro r h; cases r <;> simp [formulaCode, Nat.pair_eq_pair] at h
    next q => rw [hp h]

end OMA.S_mo_302145

open OMA.S_mo_302145 FirstOrder FirstOrder.Language

theorem OMA.solution : type_of% @OMA.S_mo_302145.main := by
  intro F R _ _ T hT hI hD
  obtain ⟨p,hp⟩ := separation
  obtain ⟨d, dom, e, g, tr, hd, ⟨c, hc, hct⟩, hm⟩ := hI
  let P (i : ℕ) := ∃ φ : (codedLanguage F R).Sentence,
    formulaCode (F := F) (R := R) φ = c (formulaCode (F := qArity) (R := fun _ => none) (closeN p i)) ∧
    T.ModelsBoundedFormula φ
  have hP : ComputablePred P := by
    obtain ⟨f,hf,he⟩ := ComputablePred.computable_iff.mp hD
    exact ComputablePred.computable_iff.mpr ⟨_,hf.comp (hc.comp (closeComp p)),by funext i; exact congrFun he _⟩
  have hEq (i : ℕ) : P i ↔ T.ModelsBoundedFormula (tr (closeN p i)) := by
    dsimp only [P]
    rw [hct (closeN p i)]
    simp [formulaCodeInj.eq_iff]
  apply inseparable hP
  · intro i hi
    apply (hEq i).2
    apply Theory.models_sentence_iff.mpr
    intro M
    obtain ⟨N,proj,hs,he,hg,ht⟩ := hm M
    exact (ht _).1 (Theory.models_sentence_iff.mp ((hp i).1 hi) N)
  · intro i hi hpi
    obtain ⟨M⟩ := hT
    obtain ⟨N,proj,hs,he,hg,ht⟩ := hm M
    have hn := Theory.models_sentence_iff.mp ((hp i).2 hi) N
    have hy := (ht _).2 (Theory.models_sentence_iff.mp ((hEq i).1 hpi) M)
    rw [Sentence.realize_not] at hn
    exact hn hy
