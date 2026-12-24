import OMAStatements.S_mo_152569
import Mathlib.Data.Finset.Card

namespace OMA.S_mo_152569.Helpers

variable {L : Type} {r : L → L → Prop}

private def ren (f : L → Nat) : Form L → Form Nat
  | .bot => .bot
  | .eq0 t u => .eq0 t u
  | .mem t a i => .mem t (f a) i
  | .imp p q => .imp (ren f p) (ren f q)
  | .all0 p => .all0 (ren f p)
  | .all2 a p => .all2 (f a) (ren f p)

private theorem renAr (f : L → Nat) (p : ArithForm) :
    ren f (liftArith p) = liftArith p := by
  induction p <;> simp_all [liftArith, ren]

private theorem renLift (f : L → Nat) (p : Form L) (c : Nat) :
    ren f (liftForm0 c p) = liftForm0 c (ren f p) := by
  induction p generalizing c <;> simp_all [liftForm0, ren]

private theorem renSub (f : L → Nat) (p : Form L) (c : Nat) (t : Term) :
    ren f (substForm0 c t p) = substForm0 c t (ren f p) := by
  induction p generalizing c t <;> simp_all [substForm0, ren]

variable [DecidableEq L]

private theorem renTwo (f : L → Nat) (b : L) (p : Form L)
    (h : ∀ a ∈ formLevels p, a = b ↔ f a = f b) (c v : Nat) :
    ren f (liftForm2 b c p) = liftForm2 (f b) c (ren f p) ∧
    ren f (substForm2 b c v p) = substForm2 (f b) c v (ren f p) := by
  induction p generalizing c v <;>
    simp only [formLevels, List.forall_mem_cons, List.forall_mem_append] at h
  case bot => exact ⟨rfl, rfl⟩
  case eq0 => exact ⟨rfl, rfl⟩
  case mem t a i => simp [ren, liftForm2, substForm2, h.1]
  case imp p q i j =>
    simp [ren, liftForm2, substForm2, (i h.1 c v).1, (i h.1 c v).2,
      (j h.2 c v).1, (j h.2 c v).2]
  case all0 p i => simp [ren, liftForm2, substForm2, (i h c v).1, (i h c v).2]
  case all2 a p i =>
    by_cases e : f a = f b
    · simp [ren, liftForm2, substForm2, h.1, e, (i h.2 (c+1) (v+1)).1,
        (i h.2 (c+1) (v+1)).2]
    · simp [ren, liftForm2, substForm2, h.1, e, (i h.2 c v).1, (i h.2 c v).2]

omit [DecidableEq L] in
private theorem renBelow (f : L → Nat) (b : L) (p : Form L)
    (h : ∀ a ∈ formLevels p, r a b → f a < f b) (hp : LevelsBelow r b p) :
    LevelsBelow (· < ·) (f b) (ren f p) := by
  induction p <;>
    simp only [formLevels, List.forall_mem_cons, List.forall_mem_append, LevelsBelow, ren] at *
  case mem => exact h.1 hp
  case imp _ _ i j => exact ⟨i h.1 hp.1, j h.2 hp.2⟩
  case all0 _ i => exact i h hp
  case all2 _ _ i => exact ⟨h.1 hp.1, i h.2 hp.2⟩

private noncomputable def translate (s : List L) (f : L → Nat)
    (ord : ∀ a ∈ s, ∀ b, r a b → f a < f b)
    (inj : ∀ a ∈ s, ∀ b ∈ s, a = b ↔ f a = f b)
    {p : Form L} (d : FinProof L r p) (h : ∀ a ∈ proofLevels d, a ∈ s) :
    FinProof Nat (· < ·) (ren f p) := by
  induction d <;> simp only [proofLevels, List.forall_mem_cons, List.forall_mem_append] at h
  case axK p q => exact .axK (ren f p) (ren f q)
  case axS p q t => exact .axS (ren f p) (ren f q) (ren f t)
  case axDNE p => exact .axDNE (ren f p)
  case axAll0Dist p q => exact .axAll0Dist (ren f p) (ren f q)
  case axAll0Vac p =>
    simp only [ren, renLift]
    exact .axAll0Vac _
  case axAll0Inst p t =>
    simp only [ren, renSub]
    exact .axAll0Inst _ t
  case axAll2Dist a p q => exact .axAll2Dist (f a) (ren f p) (ren f q)
  case axAll2Vac a p =>
    simp only [ren, (renTwo f a p (fun b hb => inj b (h.2 b hb) a h.1) 0 0).1]
    exact .axAll2Vac _ _
  case axAll2Inst a p v =>
    simp only [ren, (renTwo f a p (fun b hb => inj b (h.2 b hb) a h.1) 0 v).2]
    exact .axAll2Inst _ _ v
  case axEqRefl t => exact .axEqRefl t
  case axEqSymm t u => exact .axEqSymm t u
  case axEqTrans t u v => exact .axEqTrans t u v
  case axEqCongSucc t u => exact .axEqCongSucc t u
  case axEqCongAdd t u v w => exact .axEqCongAdd t u v w
  case axEqCongMul t u v w => exact .axEqCongMul t u v w
  case axEqCongMem t u a i => exact .axEqCongMem t u (f a) i
  case axZeroNeSucc t => exact .axZeroNeSucc t
  case axSuccInj t u => exact .axSuccInj t u
  case axAddZero t => exact .axAddZero t
  case axAddSucc t u => exact .axAddSucc t u
  case axMulZero t => exact .axMulZero t
  case axMulSucc t u => exact .axMulSucc t u
  case axInd p =>
    simp only [ren, renSub, renLift]
    exact .axInd (ren f p)
  case axComp b p hp =>
    exact .axComp (f b) (ren f p) (renBelow f b p (fun a ha => ord a (h.2 a ha) b) hp)
  case mp _ _ i j => exact .mp (i h.1) (j h.2)
  case gen0 _ i => exact .gen0 (i h)
  case gen2 _ _ i => exact .gen2 _ (i h.2)

private theorem collapse [DecidableRel r] (hr : IsStrictLinearOrder r)
    (p : ArithForm) (d : FinProof L r (liftArith p)) :
    ∃ (N : Nat) (e : FinProof Nat (· < ·) (liftArith p)), ∀ k ∈ proofLevels e, k < N := by
  let s := proofLevels d
  let low := fun b => s.toFinset.filter (fun a => r a b)
  let f := fun b => (low b).card
  have ord : ∀ a ∈ s, ∀ b, r a b → f a < f b := by
    intro a ha b hab
    apply Finset.card_lt_card
    constructor
    · intro x hx
      obtain ⟨hx, hxa⟩ := Finset.mem_filter.mp hx
      exact Finset.mem_filter.mpr ⟨hx, hr.2.1 x a b hxa hab⟩
    · intro H
      have ha' : a ∈ low b := Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr ha, hab⟩
      exact hr.1 a (Finset.mem_filter.mp (H ha')).2
  have inj : ∀ a ∈ s, ∀ b ∈ s, a = b ↔ f a = f b := by
    intro a ha b hb
    refine ⟨congrArg f, fun e => ?_⟩
    rcases hr.2.2 a b with h | h | h
    · exact absurd e (Nat.ne_of_lt (ord a ha b h))
    · exact h
    · exact absurd e.symm (Nat.ne_of_lt (ord b hb a h))
  have e := translate s f ord inj d (fun _ h => h)
  rw [renAr] at e
  have bound (l : List Nat) : ∃ n, ∀ k ∈ l, k < n := by
    induction l with
    | nil => exact ⟨0, by simp⟩
    | cons a l ih =>
      obtain ⟨n, hn⟩ := ih
      refine ⟨a + n + 1, fun k hk => ?_⟩
      rcases List.mem_cons.mp hk with h | h
      · omega
      · have := hn k h
        omega
  obtain ⟨n, hn⟩ := bound (proofLevels e)
  exact ⟨n, e, hn⟩

private theorem numVal (x : Nat → Nat) (n : Nat) : evalTerm x (numeral n) = n := by
  induction n <;> simp_all [numeral, evalTerm]

private theorem swap (x : Nat → Nat) (c a b : Nat) :
    shift0 (shift0 x c a) 0 b = shift0 (shift0 x 0 b) (c+1) a := by
  funext k
  cases k with
  | zero => simp [shift0]
  | succ k =>
    simp [shift0]
    repeat' first | rfl | split | omega

private theorem termLift (t : Term) (x : Nat → Nat) (c a : Nat) :
    evalTerm (shift0 x c a) (liftTerm c t) = evalTerm x t := by
  induction t <;> simp_all [liftTerm, evalTerm]
  case var i =>
    split <;> simp [evalTerm, shift0, *]
    repeat' first | rfl | split | omega

private theorem termSub (t : Term) (x : Nat → Nat) (c : Nat) (u : Term) :
    evalTerm x (substTerm c u t) = evalTerm (shift0 x c (evalTerm x u)) t := by
  induction t <;> simp_all [substTerm, evalTerm]
  case var i =>
    simp only [shift0]
    split <;> first | rfl | (split <;> rfl)

private theorem satLift (p : Form L) (x : Nat → Nat) (y : L → Nat → Nat → Prop)
    (c a : Nat) :
    RamSat (shift0 x c a) y (liftForm0 c p) ↔ RamSat x y p := by
  induction p generalizing x y c <;>
    simp_all only [liftForm0, RamSat, termLift, swap]

private theorem satSub (p : Form L) (x : Nat → Nat) (y : L → Nat → Nat → Prop)
    (c : Nat) (u : Term) :
    RamSat x y (substForm0 c u p) ↔ RamSat (shift0 x c (evalTerm x u)) y p := by
  induction p generalizing x y c u <;>
    simp_all only [substForm0, RamSat, termSub, termLift, swap]

private theorem swapSame (y : L → Nat → Nat → Prop) (b : L) (c : Nat) (X Z : Nat → Prop) :
    shift2 (shift2 y b c X) b 0 Z = shift2 (shift2 y b 0 Z) b (c+1) X := by
  funext a k
  by_cases h : a = b
  · subst a
    cases k with
    | zero => simp [shift2]
    | succ k =>
      simp [shift2]
      repeat' first | rfl | split | omega
  · simp [shift2, h]

private theorem swapDiff (y : L → Nat → Nat → Prop) {a b : L} (h : a ≠ b)
    (c : Nat) (X Z : Nat → Prop) :
    shift2 (shift2 y b c X) a 0 Z = shift2 (shift2 y a 0 Z) b c X := by
  funext d k
  by_cases ha : d = a <;> by_cases hb : d = b <;> simp_all [shift2, Ne.symm h]

private theorem satLiftTwo (p : Form L) (x : Nat → Nat) (y : L → Nat → Nat → Prop)
    (b : L) (c : Nat) (X : Nat → Prop) :
    RamSat x (shift2 y b c X) (liftForm2 b c p) ↔ RamSat x y p := by
  induction p generalizing x y c with
  | bot | eq0 => rfl
  | mem t a k =>
    by_cases h : a = b
    · subst a
      simp [RamSat, liftForm2, shift2, liftIdx]
      split <;> simp [*]
      repeat' first | rfl | split | omega
    · simp [RamSat, liftForm2, shift2, h]
  | imp p q i j => simp only [RamSat, liftForm2, i, j]
  | all0 p i => simp only [RamSat, liftForm2, i]
  | all2 a p i =>
    by_cases h : a = b
    · subst a
      simp [RamSat, liftForm2, swapSame, i]
    · simp [RamSat, liftForm2, h, swapDiff y h, i]

private theorem satSubTwo (p : Form L) (x : Nat → Nat) (y : L → Nat → Nat → Prop)
    (b : L) (c v : Nat) :
    RamSat x y (substForm2 b c v p) ↔ RamSat x (shift2 y b c (y b v)) p := by
  induction p generalizing x y c v with
  | bot | eq0 => rfl
  | mem t a k =>
    by_cases h : a = b
    · subst a
      simp [RamSat, substForm2, shift2, substIdx]
      split <;> first | rfl | (split <;> rfl)
    · simp [RamSat, substForm2, shift2, h]
  | imp p q i j => simp only [RamSat, substForm2, i, j]
  | all0 p i => simp only [RamSat, substForm2, i]
  | all2 a p i =>
    by_cases h : a = b
    · subst a
      have e (Z : Nat → Prop) : shift2 y b 0 Z b (v+1) = y b v := by simp [shift2]
      simp [substForm2, RamSat, i, e, swapSame]
    · have e (Z : Nat → Prop) : shift2 y a 0 Z b v = y b v := by simp [shift2, Ne.symm h]
      simp [substForm2, RamSat, h, i, e, swapDiff y h]

private theorem belowLift (hr : IsStrictLinearOrder r) (b : L) (p : Form L)
    (hp : LevelsBelow r b p) (c : Nat) : liftForm2 b c p = p := by
  have ne (a : L) (h : r a b) : a ≠ b := fun e => hr.1 b (e ▸ h)
  induction p generalizing c with
  | bot | eq0 => rfl
  | mem t a k => simp [liftForm2, ne a hp]
  | imp p q i j => simp [liftForm2, i hp.1, j hp.2]
  | all0 p i => simp [liftForm2, i hp]
  | all2 a p i => simp [liftForm2, i hp.2]

private theorem soundFin (hr : IsStrictLinearOrder r) {p : Form L}
    (d : FinProof L r p) (x : Nat → Nat) (y : L → Nat → Nat → Prop) : RamSat x y p := by
  induction d generalizing x y with
  | axK => exact fun a _ => a
  | axS => exact fun a b c => a c (b c)
  | axDNE => exact fun h => Classical.byContradiction h
  | axAll0Dist | axAll2Dist => exact fun f g z => f z (g z)
  | axAll0Vac p => exact fun h n => (satLift p x y 0 n).mpr h
  | axAll0Inst p t => exact fun h => (satSub p x y 0 t).mpr (h _)
  | axAll2Vac a p => exact fun h X => (satLiftTwo p x y a 0 X).mpr h
  | axAll2Inst a p v => exact fun h => (satSubTwo p x y a 0 v).mpr (h _)
  | axEqRefl => rfl
  | axEqSymm => exact Eq.symm
  | axEqTrans => exact Eq.trans
  | axEqCongSucc => exact fun h => congrArg Nat.succ h
  | axEqCongAdd => exact fun h k => congrArg₂ Nat.add h k
  | axEqCongMul => exact fun h k => congrArg₂ Nat.mul h k
  | axEqCongMem => simp only [RamSat]; exact fun h k => h ▸ k
  | axZeroNeSucc => exact fun h => Nat.noConfusion h
  | axSuccInj => exact Nat.succ.inj
  | axAddZero | axAddSucc | axMulZero | axMulSucc => rfl
  | axInd p =>
    simp only [RamSat, satSub]
    intro base step n
    induction n with
    | zero => exact base
    | succ k i =>
      have h := step k i
      have e : evalTerm (shift0 x 0 k) (.succ (.var 0)) = k+1 := by simp [evalTerm, shift0]
      rw [e, swap, satLift] at h
      exact h
  | axComp b p hp =>
    intro h
    let X := fun n => RamSat (shift0 x 0 n) y p
    apply h X
    intro n k
    have e := satLiftTwo p (shift0 x 0 n) y b 0 X
    rw [belowLift hr b p hp] at e
    have m : RamSat (shift0 x 0 n) (shift2 y b 0 X) (.mem (.var 0) b 0) ↔ X n := by
      simp [RamSat, evalTerm, shift0, shift2]
    exact k (fun a => e.mpr (m.mp a)) (fun a => m.mpr (e.mp a))
  | mp _ _ i j => exact i x y (j x y)
  | gen0 _ i => exact fun n => i (shift0 x 0 n) y
  | gen2 a _ i => exact fun X => i x (shift2 y a 0 X)

private theorem sound (hr : IsStrictLinearOrder r) {p : Form L}
    (d : OmegaProof L r p) (x : Nat → Nat) (y : L → Nat → Nat → Prop) : RamSat x y p := by
  induction d generalizing x y with
  | ofFin d => exact soundFin hr d x y
  | mp _ _ i j => exact i x y (j x y)
  | gen0 _ i => exact fun n => i (shift0 x 0 n) y
  | gen2 a _ i => exact fun X => i x (shift2 y a 0 X)
  | omegaRule p _ i =>
    intro n
    have h := (satSub p x y 0 (numeral n)).mp (i n x y)
    rwa [numVal] at h

private theorem satAr (p : ArithForm) (x : Nat → Nat) (y : L → Nat → Nat → Prop) :
    RamSat x y (liftArith p) ↔ evalArith x p := by
  have e (z : Nat → Nat) (n : Nat) :
      shift0 z 0 n = fun k => if k = 0 then n else z (k-1) := by
    funext k
    simp [shift0]
  induction p generalizing x <;> simp_all [liftArith, RamSat, evalArith]

variable {p q s : Form L}

private def ident (p : Form L) : OmegaProof L r (.imp p p) :=
  .ofFin (.mp (.mp (.axS p (.imp p p) p) (.axK p (.imp p p))) (.axK p p))

private def weaken (h : OmegaProof L r q) : OmegaProof L r (.imp p q) :=
  .mp (.ofFin (.axK q p)) h

private def combine (h : OmegaProof L r (.imp p (.imp q s))) (k : OmegaProof L r (.imp p q)) :
    OmegaProof L r (.imp p s) :=
  .mp (.mp (.ofFin (.axS p q s)) h) k

private def comp (h : OmegaProof L r (.imp p q)) (k : OmegaProof L r (.imp q s)) :
    OmegaProof L r (.imp p s) :=
  combine (weaken k) h

private def explode (h : OmegaProof L r (fNot p)) : OmegaProof L r (.imp p q) :=
  comp h (comp (.ofFin (.axK .bot (fNot q))) (.ofFin (.axDNE q)))

private def refuteImp (h : OmegaProof L r p) (k : OmegaProof L r (fNot q)) :
    OmegaProof L r (fNot (.imp p q)) :=
  comp (combine (ident (.imp p q)) (weaken h)) k

private def transEq {t u v : Term} (h : OmegaProof L r (.eq0 t u)) (k : OmegaProof L r (.eq0 u v)) :
    OmegaProof L r (.eq0 t v) :=
  .mp (.mp (.ofFin (.axEqTrans t u v)) h) k

private def numAdd (a : Nat) : ∀ b : Nat,
    OmegaProof L r (.eq0 (.add (numeral a) (numeral b)) (numeral (a+b)))
  | 0 => .ofFin (.axAddZero _)
  | b+1 => transEq (.ofFin (.axAddSucc (numeral a) (numeral b)))
      (.mp (.ofFin (.axEqCongSucc _ _)) (numAdd a b))

private def numMul (a : Nat) : ∀ b : Nat,
    OmegaProof L r (.eq0 (.mul (numeral a) (numeral b)) (numeral (a*b)))
  | 0 => .ofFin (.axMulZero _)
  | b+1 => transEq (.ofFin (.axMulSucc (numeral a) (numeral b)))
      (transEq (.mp (.mp (.ofFin (.axEqCongAdd _ _ _ _)) (numMul a b))
        (.ofFin (.axEqRefl (numeral a)))) (numAdd (a*b) a))

private def normalize (x : Nat → Nat) : ∀ t : Term, TermClosedBelow 0 t →
    OmegaProof L r (.eq0 t (numeral (evalTerm x t)))
  | .zero, _ => .ofFin (.axEqRefl .zero)
  | .var n, h => absurd h (Nat.not_lt_zero n)
  | .succ t, h => .mp (.ofFin (.axEqCongSucc _ _)) (normalize x t h)
  | .add t u, ⟨h, k⟩ =>
    transEq (.mp (.mp (.ofFin (.axEqCongAdd _ _ _ _)) (normalize x t h)) (normalize x u k))
      (numAdd (evalTerm x t) (evalTerm x u))
  | .mul t u, ⟨h, k⟩ =>
    transEq (.mp (.mp (.ofFin (.axEqCongMul _ _ _ _)) (normalize x t h)) (normalize x u k))
      (numMul (evalTerm x t) (evalTerm x u))

private def numNe : ∀ a b : Nat, a ≠ b →
    OmegaProof L r (fNot (.eq0 (numeral a) (numeral b)))
  | 0, 0, h => absurd rfl h
  | 0, b+1, _ => .ofFin (.axZeroNeSucc (numeral b))
  | a+1, 0, _ => comp (.ofFin (.axEqSymm _ _)) (.ofFin (.axZeroNeSucc (numeral a)))
  | a+1, b+1, h => comp (.ofFin (.axSuccInj (numeral a) (numeral b)))
      (numNe a b (fun e => h (congrArg Nat.succ e)))

private def Decides (r : L → L → Prop) (p : Form L) (P : Prop) : Prop :=
  (P → Nonempty (OmegaProof L r p)) ∧ (¬P → Nonempty (OmegaProof L r (fNot p)))

private theorem decideEq (t u : Term) (h : TermClosedBelow 0 t) (k : TermClosedBelow 0 u)
    (x : Nat → Nat) : Decides r (.eq0 t u) (evalTerm x t = evalTerm x u) := by
  let a := normalize (L := L) (r := r) x t h
  let b := normalize (L := L) (r := r) x u k
  constructor
  · intro e
    have d : OmegaProof L r (.eq0 t (numeral (evalTerm x u))) := e ▸ a
    exact ⟨transEq d (.mp (.ofFin (.axEqSymm _ _)) b)⟩
  · intro e
    let m := numeral (evalTerm x t)
    let n := numeral (evalTerm x u)
    have d : OmegaProof L r (.imp (.eq0 t u) (.eq0 m u)) :=
      .mp (.ofFin (.axEqTrans m t u)) (.mp (.ofFin (.axEqSymm _ _)) a)
    have g : OmegaProof L r (.imp (.eq0 m u) (.eq0 m n)) :=
      combine (.ofFin (.axEqTrans m u n)) (weaken b)
    exact ⟨comp (comp d g) (numNe _ _ e)⟩

private theorem decideImp {P Q : Prop} (h : Decides r p P) (k : Decides r q Q) :
    Decides r (.imp p q) (P → Q) := by
  constructor
  · intro f
    by_cases hp : P
    · exact ⟨weaken (Classical.choice (k.1 (f hp)))⟩
    · exact ⟨explode (Classical.choice (h.2 hp))⟩
  · intro f
    have hp : P := Classical.byContradiction fun g => f fun a => absurd a g
    have hq : ¬Q := fun b => f fun _ => b
    exact ⟨refuteImp (Classical.choice (h.1 hp)) (Classical.choice (k.2 hq))⟩

private theorem decideAll {P : Nat → Prop}
    (h : ∀ n, Decides r (substForm0 0 (numeral n) p) (P n)) :
    Decides r (.all0 p) (∀ n, P n) := by
  constructor
  · exact fun f => ⟨.omegaRule p (fun n => Classical.choice ((h n).1 (f n)))⟩
  · intro f
    obtain ⟨n, hn⟩ := not_forall.mp f
    exact ⟨comp (.ofFin (.axAll0Inst p (numeral n))) (Classical.choice ((h n).2 hn))⟩

-- Close the outermost remaining variable first.
private def Ready (r : L → L → Prop) : Nat → Form L → Prop
  | 0, p => ∀ x y, Decides r p (RamSat x y p)
  | c+1, p => ∀ n, Ready r c (substForm0 c (numeral n) p)

private theorem numClosed (c n : Nat) : TermClosedBelow c (numeral n) := by
  induction n <;> simp_all [numeral, TermClosedBelow]

private theorem closeTerm (t : Term) (c n : Nat) (h : TermClosedBelow (c+1) t) :
    TermClosedBelow c (substTerm c (numeral n) t) := by
  induction t <;> simp only [TermClosedBelow, substTerm] at *
  case var i =>
    split
    · assumption
    · split
      · exact numClosed c n
      · simp only [TermClosedBelow]
        omega
  case succ i => exact i h
  case add i j => exact ⟨i h.1, j h.2⟩
  case mul i j => exact ⟨i h.1, j h.2⟩

private theorem readyEq (c : Nat) (t u : Term) (h : TermClosedBelow c t)
    (k : TermClosedBelow c u) : Ready r c (.eq0 t u) := by
  induction c generalizing t u with
  | zero => exact fun x _ => decideEq t u h k x
  | succ c i => exact fun n => i _ _ (closeTerm t c n h) (closeTerm u c n k)

private theorem readyImp (c : Nat) (h : Ready r c p) (k : Ready r c q) :
    Ready r c (.imp p q) := by
  induction c generalizing p q with
  | zero => exact fun x y => decideImp (h x y) (k x y)
  | succ c i => exact fun n => i (h n) (k n)

private theorem readyAll (c : Nat) (h : Ready r (c+1) p) : Ready r c (.all0 p) := by
  induction c generalizing p with
  | zero =>
    intro x y
    apply decideAll (P := fun n => RamSat (shift0 x 0 n) y p)
    intro n
    have e := h n x y
    rwa [satSub, numVal] at e
  | succ c i =>
    intro n
    have e : liftTerm 0 (numeral n) = numeral n := by
      induction n <;> simp_all [numeral, liftTerm]
    rw [substForm0, e]
    exact i (h n)

private theorem readyAr (p : ArithForm) (c : Nat) (h : ArithClosedBelow c p) :
    Ready r c (liftArith p) := by
  induction p generalizing c with
  | bot =>
    induction c with
    | zero => exact fun _ _ => ⟨fun f => False.elim f, fun _ => ⟨ident .bot⟩⟩
    | succ c i => exact fun _ => i trivial
  | eq0 t u => exact readyEq c t u h.1 h.2
  | imp p q i j => exact readyImp c (i c h.1) (j c h.2)
  | all0 p i => exact readyAll c (i _ h)

private theorem complete (hr : IsStrictLinearOrder r) (p : ArithForm) (h : ClosedArith p) :
    Nonempty (OmegaProof L r (liftArith p)) ↔ evalArith (fun _ => 0) p := by
  let x := fun _ : Nat => 0
  let y := fun (_ : L) (_ _ : Nat) => False
  rw [← satAr p x y]
  exact ⟨fun ⟨d⟩ => sound hr d x y, (readyAr (r := r) p 0 h x y).1⟩

private def branch (n : Nat) :
    OmegaProof Nat (· < ·) (substForm0 0 (numeral n) (.eq0 .zero .zero)) :=
  .ofFin (.mp (.mp (.axK (.eq0 .zero .zero) (fEx2 n (.all0 (fIff (.mem (.var 0) n 0) .bot))))
    (.axEqRefl .zero)) (.axComp n .bot trivial))

private theorem unbounded :
    ∃ (p : Form Nat) (d : OmegaProof Nat (· < ·) p), ∀ N, ∃ k, N ≤ k ∧ UsesLevel k d := by
  refine ⟨.all0 (.eq0 .zero .zero), .omegaRule (.eq0 .zero .zero) branch, fun N => ?_⟩
  refine ⟨N, Nat.le_refl N, N, ?_⟩
  simp [UsesLevel, branch, proofLevels]

end OMA.S_mo_152569.Helpers

open OMA.S_mo_152569.Helpers

theorem OMA.solution : type_of% @OMA.S_mo_152569.main :=
  ⟨fun _ _ _ _ hr => collapse hr,
   fun _ _ _ hr _ d => sound hr d,
   fun _ _ _ hr =>
     ⟨fun d => sound hr d (fun _ => 0) (fun _ _ _ => False),
      fun d => soundFin hr d (fun _ => 0) (fun _ _ _ => False)⟩,
   fun _ _ _ hr => complete hr,
   unbounded⟩
