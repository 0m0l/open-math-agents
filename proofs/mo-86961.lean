import OMAStatements.S_mo_86961
import Mathlib.Data.Fin.VecNotation
import Mathlib.Algebra.Order.Monoid.Unbundled.WithTop
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Data.Fintype.Basic
import Mathlib.Order.Iterate
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Push
import Mathlib.Tactic.ByContra
import Mathlib.Tactic.Tauto
import Mathlib.Tactic.Choose

namespace OMA.S_mo_86961

open Function

universe u

namespace Clone

variable {X : Type u}

@[simp] theorem proj_apply (C : Clone X) {n : ℕ} (i : Fin n) (x : Fin n → X) :
    C.proj i x = x i := rfl

@[simp] theorem comp_apply (C : Clone X) {n m : ℕ} (f : C.Op n) (g : Fin n → C.Op m)
    (x : Fin m → X) : C.comp f g x = f (fun i => g i x) := rfl

theorem op_ext {C : Clone X} {n : ℕ} {f g : C.Op n} (h : ∀ x, f x = g x) :
    f = g := Subtype.ext (funext h)

end Clone

inductive Generated {X : Type u} (gen : (n : ℕ) → Set ((Fin n → X) → X)) :
    (n : ℕ) → ((Fin n → X) → X) → Prop
  | seed {n : ℕ} {f : (Fin n → X) → X} : f ∈ gen n → Generated gen n f
  | proj {n : ℕ} (i : Fin n) : Generated gen n (fun x => x i)
  | comp {n m : ℕ} {f : (Fin n → X) → X} {g : Fin n → ((Fin m → X) → X)} :
      Generated gen n f → (∀ i : Fin n, Generated gen m (g i)) →
      Generated gen m (fun x => f (fun i => g i x))

theorem Commutes.symm {X : Type u} {n m : ℕ} {f : (Fin n → X) → X}
    {g : (Fin m → X) → X} (h : Commutes f g) : Commutes g f :=
  fun a => (h fun i j => a j i).symm

theorem Commutes.proj {X : Type u} {n m : ℕ} (i : Fin n) (g : (Fin m → X) → X) :
    Commutes (fun x : Fin n → X => x i) g := fun _ => rfl

theorem Commutes.comp {X : Type u} {n m k : ℕ} {f : (Fin n → X) → X}
    {b : Fin n → (Fin m → X) → X} {g : (Fin k → X) → X}
    (hf : Commutes f g) (hb : ∀ i, Commutes (b i) g) :
    Commutes (fun x => f (fun i => b i x)) g := by
  intro a
  exact (congrArg f (funext fun i => hb i a)).trans
    (hf fun i l => b i (fun j => a j l))

theorem Generated.commutesRight {X : Type u}
    {gen : (n : ℕ) → Set ((Fin n → X) → X)} {n m : ℕ} {f : (Fin n → X) → X}
    {g : (Fin m → X) → X} (hg : Generated gen m g)
    (h : ∀ {k : ℕ} {b : (Fin k → X) → X}, b ∈ gen k → Commutes f b) : Commutes f g := by
  induction hg with
  | seed hb => exact h hb
  | proj i => exact (Commutes.proj i f).symm
  | comp _ _ ihf ihb => exact (Commutes.comp ihf.symm fun i => (ihb i).symm).symm

def generatedClone {X : Type u} (gen : (n : ℕ) → Set ((Fin n → X) → X))
    (h : ∀ {n m : ℕ} {f : (Fin n → X) → X} {g : (Fin m → X) → X},
      f ∈ gen n → g ∈ gen m → Commutes f g) : Clone X where
  ops n := {f | Generated gen n f}
  hasProj := Generated.proj
  hasComp := Generated.comp
  commutes hf hg :=
    Generated.commutesRight hg fun hs => (Generated.commutesRight hf fun ht => h hs ht).symm

/- The first witness detects and lowers one step in the successor chain.
Every properly identified pair of operations collapses the identity to zero. -/

private abbrev Q1Carrier := Option ℕ

private def q1Shift : Q1Carrier → Q1Carrier := Option.map Nat.succ

private def q1Divide (x y : Q1Carrier) : Q1Carrier :=
  if x = q1Shift y then y else none

private theorem q1Shift_injective : Function.Injective q1Shift := by
  intro x y h
  cases x <;> cases y <;> simp_all [q1Shift]

private theorem q1Divide_shift (x y : Q1Carrier) :
    q1Divide (q1Shift x) (q1Shift y) = q1Shift (q1Divide x y) := by
  by_cases h : x = q1Shift y
  · rw [q1Divide, if_pos (congrArg q1Shift h), q1Divide, if_pos h]
  · have h' : q1Shift x ≠ q1Shift (q1Shift y) := fun he => h (q1Shift_injective he)
    rw [q1Divide, if_neg h', q1Divide, if_neg h]
    rfl

private theorem q1Divide_some (x y : Q1Carrier) (k : ℕ) :
    q1Divide x y = some k ↔ x = some (k + 1) ∧ y = some k := by
  cases y with
  | none => simp [q1Divide]
  | some l =>
    change (if x = some (l + 1) then some l else none) = some k ↔
      x = some (k + 1) ∧ some l = some k
    by_cases h : x = some (l + 1)
    · subst x
      simp
    · simp only [if_neg h, reduceCtorEq, false_iff]
      rintro ⟨hx, hy⟩
      have he : l = k := Option.some.inj hy
      subst k
      exact h hx

private theorem q1Option_ext {x y : Q1Carrier}
    (h : ∀ k : ℕ, x = some k ↔ y = some k) : x = y := by
  cases x with
  | none =>
    cases y with
    | none => rfl
    | some k => have h' := (h k).2 rfl; contradiction
  | some k => exact ((h k).1 rfl).symm

private theorem q1Divide_medial (a b c d : Q1Carrier) :
    q1Divide (q1Divide a b) (q1Divide c d) =
      q1Divide (q1Divide a c) (q1Divide b d) := by
  apply q1Option_ext
  intro k
  simp only [q1Divide_some]
  tauto

private def q1Zero {n : ℕ} : (Fin n → Q1Carrier) → Q1Carrier := fun _ => none
private def q1S : (Fin 1 → Q1Carrier) → Q1Carrier := fun x => q1Shift (x 0)
private def q1D : (Fin 2 → Q1Carrier) → Q1Carrier := fun x => q1Divide (x 0) (x 1)

private inductive Q1Generators : (n : ℕ) → ((Fin n → Q1Carrier) → Q1Carrier) → Prop
  | zero : Q1Generators 0 q1Zero
  | shift : Q1Generators 1 q1S
  | divide : Q1Generators 2 q1D

private def q1Gen (n : ℕ) : Set ((Fin n → Q1Carrier) → Q1Carrier) := {f | Q1Generators n f}

private theorem q1Commutes {n m : ℕ} {f : (Fin n → Q1Carrier) → Q1Carrier}
    {g : (Fin m → Q1Carrier) → Q1Carrier} (hf : f ∈ q1Gen n) (hg : g ∈ q1Gen m) :
    Commutes f g := by
  change Q1Generators n f at hf
  change Q1Generators m g at hg
  cases hf <;> cases hg <;> intro a
  all_goals
    first
    | rfl
    | exact (q1Divide_shift (a 0 0) (a 0 1)).symm
    | exact q1Divide_shift (a 0 0) (a 1 0)
    | exact q1Divide_medial (a 0 0) (a 0 1) (a 1 0) (a 1 1)

private def q1Clone : Clone Q1Carrier := generatedClone q1Gen @q1Commutes
private def q1Z : q1Clone.Op 0 := ⟨q1Zero, Generated.seed Q1Generators.zero⟩
private def q1ShiftOp : q1Clone.Op 1 := ⟨q1S, Generated.seed Q1Generators.shift⟩
private def q1DivideOp : q1Clone.Op 2 := ⟨q1D, Generated.seed Q1Generators.divide⟩

private def q1NatOp : ℕ → q1Clone.Op 1
  | 0 => q1Clone.one
  | k + 1 => q1Clone.scale q1ShiftOp (q1NatOp k)

private def q1At : Q1Carrier → q1Clone.Op 1
  | none => q1Clone.zeroAt q1Z 1
  | some k => q1NatOp k

private def q1Eval (f : q1Clone.Op 1) := f (fun _ => some 0)

@[simp] private theorem q1Eval_at (a : Q1Carrier) : q1Eval (q1At a) = a := by
  cases a with
  | none => rfl
  | some k =>
    change q1Eval (q1NatOp k) = some k
    induction k with
    | zero => rfl
    | succ k ih =>
      change q1Shift (q1Eval (q1NatOp k)) = some (k + 1)
      rw [ih]
      rfl

private theorem q1Eval_injective : Function.Injective q1Eval := by
  intro f g h
  have shift (t : q1Clone.Op 1) (a : Q1Carrier) :
      t (fun _ => q1Shift a) = q1Shift (t (fun _ => a)) :=
    q1Clone.commutes t.property q1ShiftOp.property (fun _ _ => a)
  have zero (t : q1Clone.Op 1) : t (fun _ => none) = none :=
    q1Clone.commutes t.property q1Z.property (fun _ i => Fin.elim0 i)
  have eq (a : Q1Carrier) : f (fun _ => a) = g (fun _ => a) := by
    cases a with
    | none => rw [zero, zero]
    | some k =>
      induction k with
      | zero => exact h
      | succ k ih =>
        change f (fun _ => q1Shift (some k)) = g (fun _ => q1Shift (some k))
        rw [shift, shift, ih]
  apply Clone.op_ext
  intro x
  have hx : x = (fun _ => x 0) := by
    funext i
    rw [Fin.eq_zero i]
  calc
    f x = f (fun _ => x 0) := congrArg (fun u => f u) hx
    _ = g (fun _ => x 0) := eq (x 0)
    _ = g x := congrArg (fun u => g u) hx.symm

private theorem q1At_div (a b : Q1Carrier) :
    q1Clone.comp q1DivideOp ![q1At a, q1At b] = q1At (q1Divide a b) := by
  apply q1Eval_injective
  change q1Divide (q1Eval (q1At a)) (q1Eval (q1At b)) = q1Eval (q1At (q1Divide a b))
  simp

private theorem q1Related_div (R : q1Clone.Congruence) {a b c d : Q1Carrier}
    (ha : R.rel (q1At a) (q1At b)) (hc : R.rel (q1At c) (q1At d)) :
    R.rel (q1At (q1Divide a c)) (q1At (q1Divide b d)) := by
  rw [← q1At_div, ← q1At_div]
  apply R.comp (R.refl q1DivideOp)
  intro i
  fin_cases i
  · exact ha
  · exact hc

private theorem q1Collapse (R : q1Clone.Congruence) (k : ℕ)
    (h : R.rel (q1At (some k)) (q1At none)) : R.rel (q1At (some 0)) (q1At none) := by
  induction k with
  | zero => exact h
  | succ k ih =>
    apply ih
    have hr := q1Related_div R h (R.refl (q1At (some k)))
    simpa [q1Divide, q1Shift] using hr

private theorem q1Collapse_distinct (R : q1Clone.Congruence) {a b : Q1Carrier}
    (hne : a ≠ b) (h : R.rel (q1At a) (q1At b)) : R.rel (q1At (some 0)) (q1At none) := by
  have step {k : ℕ} {c : Q1Carrier} (hc : c ≠ some (k + 1))
      (hr : R.rel (q1At (some (k + 1))) (q1At c)) : R.rel (q1At (some 0)) (q1At none) := by
    apply q1Collapse R k
    have hh := q1Related_div R hr (R.refl (q1At (some k)))
    simpa [q1Divide, show q1Shift (some k) = some (k + 1) from rfl, hc] using hh
  cases a with
  | none =>
    cases b with
    | none => contradiction
    | some k => exact q1Collapse R k (R.symm h)
  | some k =>
    cases b with
    | none => exact q1Collapse R k h
    | some l =>
      cases k with
      | succ k => exact step (Ne.symm hne) h
      | zero =>
        cases l with
        | zero => contradiction
        | succ l => exact step hne (R.symm h)

private theorem q1Clone_isField : q1Clone.IsField := by
  constructor
  · intro h
    have he := congrArg (fun f : q1Clone.Op 2 => f ![some 0, none]) h
    change some 0 = none at he
    contradiction
  · intro R
    by_cases hall : ∀ n (f g : q1Clone.Op n), R.rel f g → f = g
    · exact Or.inl hall
    · right
      push Not at hall
      obtain ⟨n, f, g, hr, hne⟩ := hall
      obtain ⟨x, hx⟩ : ∃ x, f x ≠ g x := by
        by_contra! h
        exact hne (Clone.op_ext h)
      let a : Fin n → q1Clone.Op 1 := fun i => q1At (x i)
      have heval (t : q1Clone.Op n) : q1Eval (q1Clone.comp t a) = t x := by
        change t (fun i => q1Eval (q1At (x i))) = t x
        simp
      have hat (t : q1Clone.Op n) : q1Clone.comp t a = q1At (t x) := by
        apply q1Eval_injective
        rw [heval, q1Eval_at]
      have hc := R.comp hr (fun i => R.refl (a i))
      rw [hat, hat] at hc
      have ho := q1Collapse_distinct R hx hc
      have collapse (t : q1Clone.Op 2) : R.rel t (q1Clone.zeroAt q1Z 2) := by
        exact R.comp ho (fun _ => R.refl t)
      exact R.trans (collapse q1Clone.left) (R.symm (collapse q1Clone.right))

private theorem noninvertibleField : NoninvertibleField := by
  refine ⟨Q1Carrier, q1Clone, q1Z, q1ShiftOp, q1Clone_isField, ?_, ?_⟩
  · intro h
    have he := congrArg q1Eval h
    change some 1 = none at he
    contradiction
  · intro t h
    have he := congrArg q1Eval h
    change q1Shift (q1Eval t) = some 0 at he
    cases ht : q1Eval t <;> simp [ht, q1Shift] at he

/- The second witness joins elements in an ordered successor chain.
In any proposed field extension, mutual pointwise domination up to a
bounded number of successor steps gives a nontrivial strict quotient. -/

private abbrev T := WithBot ℕ
private def step (x : T) : T := WithBot.recBotCoe ⊥ (fun k => WithBot.some (k + 1)) x
private def botOp (_ : Fin 0 → T) : T := ⊥
private def stepOp (x : Fin 1 → T) : T := step (x 0)
private def joinOp (x : Fin 2 → T) : T := max (x 0) (x 1)

private theorem le_step (x : T) : x ≤ step x := by
  induction x using WithBot.recBotCoe with
  | bot => exact bot_le
  | coe k => exact WithBot.coe_le_coe.mpr (Nat.le_succ k)

private theorem step_mono : Monotone step := by
  intro x y h
  induction x using WithBot.recBotCoe with
  | bot => exact bot_le
  | coe a =>
    induction y using WithBot.recBotCoe with
    | bot => exact (WithBot.not_coe_le_bot a h).elim
    | coe b => exact WithBot.coe_le_coe.mpr (Nat.succ_le_succ (WithBot.coe_le_coe.mp h))

private theorem step_max (x y : T) : step (max x y) = max (step x) (step y) :=
  step_mono.map_max

private inductive TropicalGenerators : (n : ℕ) → ((Fin n → T) → T) → Prop
  | zero : TropicalGenerators 0 botOp
  | shift : TropicalGenerators 1 stepOp
  | join : TropicalGenerators 2 joinOp

private def tropicalGen (n : ℕ) : Set ((Fin n → T) → T) := {f | TropicalGenerators n f}

private theorem tropical_commutes {n m : ℕ} {f : (Fin n → T) → T} {g : (Fin m → T) → T}
    (hf : f ∈ tropicalGen n) (hg : g ∈ tropicalGen m) : Commutes f g := by
  change TropicalGenerators n f at hf
  change TropicalGenerators m g at hg
  cases hf <;> cases hg <;> intro a
  all_goals
    simp only [botOp, stepOp, joinOp, step_max, max_self]
    try first
    | rfl
    | simp [step]
    | ac_rfl

private def tropical : Clone T := generatedClone tropicalGen @tropical_commutes
private def tz : tropical.Op 0 := ⟨botOp, Generated.seed TropicalGenerators.zero⟩
private def ts : tropical.Op 1 := ⟨stepOp, Generated.seed TropicalGenerators.shift⟩
private def tj : tropical.Op 2 := ⟨joinOp, Generated.seed TropicalGenerators.join⟩

private theorem tropical_projections : tropical.left ≠ tropical.right := by
  intro h
  have hv := congrArg (fun f : tropical.Op 2 => f ![⊥, (0 : ℕ)]) h
  change (⊥ : T) = (0 : ℕ) at hv
  exact WithBot.bot_ne_coe hv

private theorem tropical_step_ne_id : ts ≠ tropical.one := by
  intro h
  have hv := congrArg (fun f : tropical.Op 1 => f (fun _ => ((0 : ℕ) : T))) h
  change ((1 : ℕ) : T) = ((0 : ℕ) : T) at hv
  norm_num at hv

private theorem tropical_domain : tropical.IsDomain := by
  intro s hn n f g hfg
  let val (x : T) := s (fun _ => x)
  have hzero : val ⊥ = ⊥ := by
    exact tropical.commutes s.property tz.property (fun _ i => Fin.elim0 i)
  have hstep (x : T) : val (step x) = step (val x) :=
    tropical.commutes s.property ts.property (fun _ _ => x)
  have hvalue (k : ℕ) : val (WithBot.some k) = step^[k] (val (WithBot.some 0)) := by
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [Function.iterate_succ_apply']
      change val (step (WithBot.some k)) = step (step^[k] (val (WithBot.some 0)))
      exact (hstep _).trans (congrArg step ih)
  have hz (k : ℕ) : step^[k] (⊥ : T) = ⊥ := by
    induction k with
    | zero => rfl
    | succ k ih => rw [Function.iterate_succ_apply', ih] <;> rfl
  have hnonzero : val (WithBot.some 0) ≠ ⊥ := by
    intro hbot
    apply hn tz
    apply Clone.op_ext
    intro x
    have hx : x = fun _ => x 0 := funext fun i => congrArg x (Subsingleton.elim i 0)
    conv_lhs => rw [hx]
    change val (x 0) = ⊥
    induction x 0 using WithBot.recBotCoe with
    | bot => exact hzero
    | coe k => exact (hvalue k).trans ((congrArg (step^[k]) hbot).trans (hz k))
  obtain ⟨b, hb⟩ := WithBot.ne_bot_iff_exists.mp hnonzero
  have hs (k : ℕ) : step^[k] (WithBot.some b) = WithBot.some (b + k) := by
    induction k with
    | zero => rfl
    | succ k ih => rw [Function.iterate_succ_apply', ih] <;> rfl
  have hcoe (k : ℕ) : val (WithBot.some k) = WithBot.some (b + k) :=
    (hvalue k).trans ((congrArg (step^[k]) hb.symm).trans (hs k))
  have hinj : Injective val := by
    intro x y hxy
    induction x using WithBot.recBotCoe with
    | bot =>
      induction y using WithBot.recBotCoe with
      | bot => rfl
      | coe j => exact (WithBot.bot_ne_coe (hzero.symm.trans (hxy.trans (hcoe j)))).elim
    | coe i =>
      induction y using WithBot.recBotCoe with
      | bot => exact (WithBot.coe_ne_bot ((hcoe i).symm.trans (hxy.trans hzero))).elim
      | coe j =>
        have h := WithBot.coe_injective ((hcoe i).symm.trans (hxy.trans (hcoe j)))
        exact congrArg WithBot.some (Nat.add_left_cancel h)
  apply Clone.op_ext
  intro x
  exact hinj (congrArg (fun h : tropical.Op n => h x) hfg)

universe v

set_option maxHeartbeats 1000000 in
private theorem tropical_no_embedding {Y : Type v} (D : Clone Y) (hD : D.IsField) :
    ¬ tropical.Embeds D := by
  rintro ⟨H, inj⟩
  let z : Y := H.map tz (fun i => Fin.elim0 i)
  let s (x : Y) : Y := H.map ts (fun _ => x)
  let j (x y : Y) : Y := H.map tj ![x,y]
  have transport {n : ℕ} (f g : tropical.Op n) (h : f = g) :
      ∀ x, H.map f x = H.map g x := fun x => congrArg (fun f : D.Op n => f x) (congrArg H.map h)
  have liftComp {n m : ℕ} (f : tropical.Op n) (a : Fin n → tropical.Op m) (x : Fin m → Y) :
      H.map (tropical.comp f a) x = H.map f (fun i => H.map (a i) x) := by
    rw [H.map_comp, Clone.comp_apply]
  have liftJoin {n : ℕ} (a b : tropical.Op n) (x : Fin n → Y) :
      H.map (tropical.comp tj ![a,b]) x = j (H.map a x) (H.map b x) := by
    rw [liftComp]
    apply congrArg (fun v => H.map tj v)
    funext i
    fin_cases i <;> rfl
  have liftStep {n : ℕ} (a : tropical.Op n) (x : Fin n → Y) :
      H.map (tropical.scale ts a) x = s (H.map a x) := liftComp ts _ x
  have liftZero (n : ℕ) (x : Fin n → Y) : H.map (tropical.zeroAt tz n) x = z := by
    rw [Clone.zeroAt, liftComp]
    apply congrArg (fun v => H.map tz v)
    funext i
    exact Fin.elim0 i
  have liftProj {n : ℕ} (i : Fin n) (x : Fin n → Y) :
      H.map (tropical.proj i) x = x i := by rw [H.map_proj, Clone.proj_apply]
  have jid (a : Y) : j a a = a := by
    have h : tropical.comp tj ![tropical.one, tropical.one] = tropical.one := by
      apply Clone.op_ext
      intro x
      change max (x 0) (x 0) = x 0
      exact max_self _
    simpa only [Clone.one, liftJoin, liftProj] using transport _ _ h (fun _ => a)
  have jc (a b : Y) : j a b = j b a := by
    let p (i : Fin 2) := tropical.proj i
    have h : tropical.comp tj ![p 0,p 1] = tropical.comp tj ![p 1,p 0] := by
      apply Clone.op_ext
      intro x
      exact max_comm (x 0) (x 1)
    simpa only [p, liftJoin, liftProj, Matrix.cons_val_zero, Matrix.cons_val_one] using
      transport _ _ h ![a,b]
  have ja (a b c : Y) : j (j a b) c = j a (j b c) := by
    let p (i : Fin 3) := tropical.proj i
    have h : tropical.comp tj ![tropical.comp tj ![p 0,p 1],p 2] =
        tropical.comp tj ![p 0,tropical.comp tj ![p 1,p 2]] := by
      apply Clone.op_ext
      intro x
      exact max_assoc (x 0) (x 1) (x 2)
    simpa [p, liftJoin, liftProj] using transport _ _ h ![a,b,c]
  have jz (a : Y) : j z a = a := by
    have h : tropical.comp tj ![tropical.zeroAt tz 1, tropical.one] = tropical.one := by
      apply Clone.op_ext
      intro x
      change max ⊥ (x 0) = x 0
      exact bot_sup_eq _
    simpa only [Clone.one, liftJoin, liftZero, liftProj] using transport _ _ h (fun _ => a)
  have sg (a : Y) : j a (s a) = s a := by
    have h : tropical.comp tj ![tropical.one, tropical.scale ts tropical.one] =
        tropical.scale ts tropical.one := by
      apply Clone.op_ext
      intro x
      change max (x 0) (step (x 0)) = step (x 0)
      exact max_eq_right (le_step _)
    simpa only [liftJoin, liftStep, Clone.one, liftProj] using transport _ _ h (fun _ => a)
  have sz : s z = z := by
    have h : tropical.scale ts (tropical.zeroAt tz 1) = tropical.zeroAt tz 1 := by
      apply Clone.op_ext
      intro x
      change step ⊥ = ⊥
      simp [step]
    simpa only [liftStep, liftZero] using transport _ _ h (fun _ => z)
  let le (a b : Y) : Prop := j a b = b
  have leR (a : Y) : le a a := jid a
  have leT {a b c : Y} (hab : le a b) (hbc : le b c) : le a c := by
    change j a b = b at hab
    change j b c = c at hbc
    change j a c = c
    calc
      j a c = j a (j b c) := congrArg (j a) hbc.symm
      _ = j (j a b) c := (ja a b c).symm
      _ = c := by rw [hab, hbc]
  have monot {n : ℕ} (f : D.Op n) {a b : Fin n → Y} (h : ∀ i, le (a i) (b i)) :
      le (f a) (f b) := by
    have hc := D.commutes f.property (H.map tj).property (fun i => ![a i,b i])
    change f (fun i => j (a i) (b i)) = H.map tj (fun k => f (fun i => ![a i,b i] k)) at hc
    have hv : (fun k : Fin 2 => f (fun i => ![a i,b i] k)) = ![f a,f b] := by
      funext k
      fin_cases k <;> rfl
    rw [hv] at hc
    change f (fun i => j (a i) (b i)) = j (f a) (f b) at hc
    exact hc.symm.trans (congrArg f (funext h))
  have shiftComm {n : ℕ} (f : D.Op n) (a : Fin n → Y) :
      f (fun i => s (a i)) = s (f a) :=
    D.commutes f.property (H.map ts).property (fun i _ => a i)
  have iterComm {n : ℕ} (f : D.Op n) (a : Fin n → Y) (k : ℕ) :
      f (fun i => s^[k] (a i)) = s^[k] (f a) := by
    induction k with
    | zero => rfl
    | succ k ih => simp only [Function.iterate_succ_apply', ← ih, shiftComm]
  have sMon {a b : Y} (h : le a b) : le (s a) (s b) :=
    monot (H.map ts) (a := fun _ => a) (b := fun _ => b) (fun _ => h)
  have iMon (k : ℕ) {a b : Y} (h : le a b) : le (s^[k] a) (s^[k] b) := by
    induction k with
    | zero => exact h
    | succ k ih => simpa only [Function.iterate_succ_apply'] using sMon ih
  have grows (a : Y) {k l : ℕ} (h : k ≤ l) : le (s^[k] a) (s^[l] a) := by
    induction h with
    | refl => exact leR _
    | step h ih =>
      exact leT ih (by simpa only [Function.iterate_succ_apply'] using sg (s^[ _ ] a))
  have iterZero (k : ℕ) : s^[k] z = z := by
    induction k with
    | zero => rfl
    | succ k ih => simp only [Function.iterate_succ_apply', ih, sz]
  let Dom {n : ℕ} (f g : D.Op n) : Prop := ∃ k : ℕ, ∀ x, le (f x) (s^[k] (g x))
  have domRefl {n : ℕ} (f : D.Op n) : Dom f f := ⟨0, fun x => leR (f x)⟩
  have domTrans {n : ℕ} {f g h : D.Op n} (fg : Dom f g) (gh : Dom g h) : Dom f h := by
    obtain ⟨k, hk⟩ := fg
    obtain ⟨l, hl⟩ := gh
    refine ⟨k + l, fun x => ?_⟩
    rw [Function.iterate_add_apply]
    exact leT (hk x) (iMon k (hl x))
  have domComp {n m : ℕ} {f g : D.Op n} {a b : Fin n → D.Op m}
      (fg : Dom f g) (ab : ∀ i, Dom (a i) (b i)) : Dom (D.comp f a) (D.comp g b) := by
    classical
    obtain ⟨k, hk⟩ := fg
    choose ks hs using ab
    let l := Finset.univ.sup ks
    have hks (i : Fin n) : ks i ≤ l := Finset.le_sup (f := ks) (Finset.mem_univ i)
    refine ⟨k + l, fun x => ?_⟩
    simp only [Clone.comp_apply, Function.iterate_add_apply]
    exact leT (hk _) (iMon k (by
      rw [← iterComm g]
      exact monot g (fun i => leT (hs i x) (grows (b i x) (hks i)))))
  let R : D.Congruence :=
    { rel := fun f g => Dom f g ∧ Dom g f
      refl := fun f => ⟨domRefl f, domRefl f⟩
      symm := fun h => h.symm
      trans := fun h h' => ⟨domTrans h.1 h'.1, domTrans h'.2 h.2⟩
      comp := fun h ha => ⟨domComp h.1 (fun i => (ha i).1), domComp h.2 (fun i => (ha i).2)⟩ }
  have hr : R.rel (H.map ts) D.one := by
    have hx (x : Fin 1 → Y) : H.map ts x = s (x 0) :=
      congrArg (fun a => H.map ts a) (funext fun i => congrArg x (Subsingleton.elim i 0))
    refine ⟨⟨1, fun x => ?_⟩, ⟨0, fun x => ?_⟩⟩
    · change le (H.map ts x) (s^[1] (x 0))
      rw [Function.iterate_one, hx]
      exact leR _
    · change le (x 0) (H.map ts x)
      rw [hx]
      exact sg _
  rcases hD.2 R with h | h
  · have hin : H.map tropical.one = D.one := H.map_proj 0
    exact tropical_step_ne_id (inj 1 ((h 1 _ _ hr).trans hin.symm))
  · apply hD.1
    apply Clone.op_ext
    intro x
    have hx (a : Y) : le a z → a = z := by
      change j a z = z → a = z
      rw [jc, jz]
      exact id
    have hAll (a : Y) : a = z := by
      obtain ⟨k, hk⟩ := h.1
      apply hx a
      simpa only [Clone.left, Clone.right, Clone.proj_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one, iterZero] using hk ![a,z]
    exact (hAll _).trans (hAll _).symm

private theorem domainWithoutFieldEmbedding : DomainWithoutFieldEmbedding.{v} :=
  ⟨T, tropical, tropical_projections, tropical_domain, fun _ D hD => tropical_no_embedding D hD⟩

end OMA.S_mo_86961

theorem OMA.solution : type_of% @OMA.S_mo_86961.main :=
  ⟨OMA.S_mo_86961.noninvertibleField, OMA.S_mo_86961.domainWithoutFieldEmbedding⟩
