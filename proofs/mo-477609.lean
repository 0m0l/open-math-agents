import OMAStatements.S_mo_477609
import Mathlib

open OMA.S_mo_477609
namespace Helper

def d : (A : Form) → ProofSpace A
  | .bot | .atom _ _ => (0 : Nat)
  | .and A B => (d A, d B)
  | .or A _ => Sum.inl (d A)
  | .imp _ B => fun _ => d B
  | .all _ A => fun _ => d A
  | .ex _ A => (0, d A)

def le (i j : Nat) := i = 0 ∨ i = j
def dom (i x : Nat) := i ≠ 0 ∨ x = 0
def atK (i r : Nat) (l : List Nat) :=
  (r = 3 ∧ (l = [0] ∨ i = 2)) ∨ (r = 1 ∧ i ≠ 0 ∧ i ≠ 2) ∨
  (r = 2 ∧ i = 2) ∨ (r = 0 ∧ i = 3)

def K (i : Nat) (s : Env) : Form → Prop
  | .bot => False
  | .atom r l => atK i r (l.map s)
  | .and A B => K i s A ∧ K i s B
  | .or A B => K i s A ∨ K i s B
  | .imp A B => ∀ j, le i j → K j s A → K j s B
  | .all v A => ∀ j, le i j → ∀ x, dom j x → K j (updateEnv s v x) A
  | .ex v A => ∃ x, dom i x ∧ K i (updateEnv s v x) A

structure Pack where
  T : Type
  R : ProofAssign → T → Prop

def pack (A : Form) (s : Env) : Pack :=
  ⟨ProofSpace A, fun p => Realizes p s A⟩

def same (A : Form) (s : Env) (B : Form) (t : Env) :=
  pack A s = pack B t ∧ ∀ i, K i s A ↔ K i t B

variable {A B C D : Form} {s t : Env} {v w : Nat}

lemma binary (h : same A s B t) (g : same C s D t) :
    same (.and A C) s (.and B D) t ∧ same (.or A C) s (.or B D) t ∧
    same (.imp A C) s (.imp B D) t := by
  obtain ⟨e,k⟩ := h
  obtain ⟨f,l⟩ := g
  unfold pack at e f
  simp only [same, pack, ProofSpace, Realizes, K, k, l, iff_self, implies_true, and_true]
  refine ⟨congrArg₂ (fun a b : Pack => Pack.mk (a.T × b.T)
    (fun p x => a.R p x.1 ∧ b.R p x.2)) e f,
    ?_,
    congrArg₂ (fun a b : Pack => Pack.mk (a.T → b.T)
      (fun p x => ∀ y, a.R p y → b.R p (x y))) e f⟩
  convert congrArg₂ (fun a b : Pack => Pack.mk (Sum a.T b.T)
      (fun p x => match x with | .inl y => a.R p y | .inr z => b.R p z)) e f using 1 <;>
    congr 1 <;> funext p x <;> cases x <;> rfl

lemma bindEq {X Y : Type} (r : Nat → ProofAssign → X → Prop)
    (q : Nat → ProofAssign → Y → Prop)
    (h : ∀ x, Pack.mk X (r x) = Pack.mk Y (q x)) :
    Pack.mk (Nat → X) (fun p f => ∀ x, r x p (f x)) =
      Pack.mk (Nat → Y) (fun p f => ∀ x, q x p (f x)) ∧
    Pack.mk (Nat × X) (fun p f => r f.1 p f.2) =
      Pack.mk (Nat × Y) (fun p f => q f.1 p f.2) := by
  have E : X = Y := congrArg Pack.T (h 0)
  subst Y
  have : r = q := funext fun x => eq_of_heq (Pack.mk.inj (h x)).2
  subst q
  exact ⟨rfl,rfl⟩

lemma binder (h : ∀ x, same A (updateEnv s v x) B (updateEnv t v x)) :
    same (.all v A) s (.all v B) t ∧ same (.ex v A) s (.ex v B) t := by
  have e := bindEq (fun x p => Realizes p (updateEnv s v x) A)
    (fun x p => Realizes p (updateEnv t v x) B) (fun x => (h x).1)
  have k := fun x => (h x).2
  exact ⟨⟨e.1, by simp only [K,k,iff_self,implies_true]⟩,
    ⟨e.2, by simp only [K,k,iff_self,implies_true]⟩⟩

lemma atoms {l m : List Nat} (r : Nat) (h : l.map s = m.map t) :
    same (.atom r l) s (.atom r m) t := by
  simp [same,pack,ProofSpace,Realizes,K,h]

lemma agree (h : ∀ i, freeIn i A = true → s i = t i) : same A s A t := by
  induction A generalizing s t with
  | bot => exact ⟨rfl, fun _ => Iff.rfl⟩
  | atom r l =>
    apply atoms
    exact List.map_congr_left fun y hy => h y (by simp [freeIn,hy])
  | and A B a b | or A B a b | imp A B a b =>
    have e := binary (a (s := s) (t := t) fun i hi => h i (by simp [freeIn,hi]))
      (b (s := s) (t := t) fun i hi => h i (by simp [freeIn,hi]))
    first | exact e.1 | exact e.2.1 | exact e.2.2
  | all u A a | ex u A a =>
    have e : ∀ y, same A (updateEnv s u y) A (updateEnv t u y) := by
      intro y
      apply a
      intro i hi
      by_cases g : u = i
      · simp [updateEnv,g]
      · simp [updateEnv,h i (by simp [freeIn,g,hi])]
    first | exact (binder e).1 | exact (binder e).2

lemma vac (h : freeIn v A = false) (s : Env) (x : Nat) :
    same A (updateEnv s v x) A s := by
  apply agree
  intro i hi
  unfold updateEnv
  grind

lemma unchanged (h : freeIn v A = false) : substVar v w A = A := by
  induction A with
  | bot => rfl
  | atom r l =>
    simp [freeIn] at h
    have e : substList v w l = l := by
      unfold substList
      conv => rhs; rw [← List.map_id l]
      exact List.map_congr_left fun y hy => if_neg (by grind)
    simp [substVar,e]
  | and A B a b | or A B a b | imp A B a b =>
    simp [freeIn] at h
    simp [substVar,a h.1,b h.2]
  | all u A a | ex u A a =>
    by_cases g : u = v
    · simp [substVar,g]
    · simp [freeIn,g] at h
      simp [substVar,g,a h]

lemma substitution (h : freeFor v w A = true) (s : Env) :
    same (substVar v w A) s A (updateEnv s v (s w)) := by
  induction A generalizing s with
  | bot => exact ⟨rfl, fun _ => Iff.rfl⟩
  | atom r l =>
    apply atoms
    simp only [substList,List.map_map]
    apply List.map_congr_left
    intro y _
    simp [Function.comp,updateEnv,apply_ite s]
  | and A B a b | or A B a b | imp A B a b =>
    simp [freeFor] at h
    have e := binary (a h.1 s) (b h.2 s)
    first | exact e.1 | exact e.2.1 | exact e.2.2
  | all u A a | ex u A a =>
    by_cases g : u = v ∨ freeIn v A = false
    · have aux : ∀ F, freeIn v F = false → same (substVar v w F) s F (updateEnv s v (s w)) := by
        intro F hf
        rw [unchanged hf]
        have e := vac hf s (s w)
        exact ⟨e.1.symm,fun i => (e.2 i).symm⟩
      apply aux; simp [freeIn]; grind
    · simp [not_or] at g
      simp [freeFor,g.1,g.2] at h
      have e : ∀ y, same (substVar v w A) (updateEnv s u y) A
          (updateEnv (updateEnv s v (s w)) u y) := by
        intro y
        have E : updateEnv (updateEnv s u y) v (updateEnv s u y w) =
            updateEnv (updateEnv s v (s w)) u y := by
          funext z; unfold updateEnv; grind
        rw [← E]
        exact a h.2 _
      simp only [substVar,if_neg g.1]
      first | exact (binder e).1 | exact (binder e).2

lemma transport {a b : Pack} (h : a = b) :
    ∃ f : a.T → b.T, ∀ p x, a.R p x → b.R p (f x) := by
  subst b
  exact ⟨id,fun _ _ h => h⟩

lemma rv (h : freeIn v A = false) (s : Env) (x : Nat) (p : ProofAssign) :
    Realizes p (updateEnv s v x) A = Realizes p s A := by
  exact congrFun (eq_of_heq (Pack.mk.inj (vac h s x).1).2) p

lemma sound (h : IQC A) (s : Env) :
    ∃ x : ProofSpace A, ∀ p, Realizes p s A x := by
  induction h generalizing s with
  | axK => exact ⟨fun x _ => x,fun _ _ h _ _ => h⟩
  | axS => exact ⟨fun f g x => f x (g x),fun _ _ f _ g x h => f x h _ (g x h)⟩
  | axAndI => exact ⟨fun x y => (x,y),fun _ _ h _ k => ⟨h,k⟩⟩
  | axAndEL => exact ⟨Prod.fst,fun _ _ h => h.1⟩
  | axAndER => exact ⟨Prod.snd,fun _ _ h => h.2⟩
  | axOrIL => exact ⟨Sum.inl,fun _ _ h => h⟩
  | axOrIR => exact ⟨Sum.inr,fun _ _ h => h⟩
  | axOrE A B C =>
    refine ⟨fun f g => Sum.elim f g,?_⟩
    intro p f hf g hg z hz
    change Sum (ProofSpace A) (ProofSpace B) at z
    cases z with
    | inl a => exact hf a hz
    | inr b => exact hg b hz
  | axBotE A => exact ⟨fun _ => d A,fun _ _ h => False.elim h⟩
  | axAllDist => exact ⟨fun f g x => f x (g x),fun _ _ f _ g x => f x _ (g x)⟩
  | axAllVac v A h =>
    refine ⟨fun a _ => a,fun p a ha x => ?_⟩
    exact (rv h s x p).symm ▸ ha
  | axAllElim v w A h =>
    obtain ⟨f,hf⟩ := transport (substitution h s).1.symm
    exact ⟨fun g => f (g (s w)),fun p g hg => hf p _ (hg _)⟩
  | axExIntro v w A h =>
    obtain ⟨f,hf⟩ := transport (substitution h s).1
    exact ⟨fun x => (s w,f x),fun p x hx => hf p x hx⟩
  | axExElim v A B h =>
    refine ⟨fun f x => f x.1 x.2,fun p f hf x hx => ?_⟩
    rw [← rv h s x.1 p]
    exact hf _ _ hx
  | mp _ _ f g =>
    obtain ⟨x,hx⟩ := f s
    obtain ⟨y,hy⟩ := g s
    exact ⟨x y,fun p => hx p _ (hy p)⟩
  | gen v _ ih =>
    choose f hf using fun x => ih (updateEnv s v x)
    exact ⟨f,fun p x => hf x p⟩

lemma closedSound (hc : Closed A) (h : IQC A) : LauchliInterm A := by
  obtain ⟨x,hx⟩ := sound h id
  refine ⟨x,fun p s => ?_⟩
  have e := (agree (A := A) (s := id) (t := s) (by intro i hi; simp [hc i] at hi)).1
  rw [← show Realizes p id A = Realizes p s A from
    congrFun (eq_of_heq (Pack.mk.inj e).2) p]
  exact hx p

lemma reflK (i : Nat) : le i i := Or.inr rfl
lemma tr {i j k} (a : le i j) (b : le j k) : le i k := by unfold le at *; grind
lemma up {i j x} (a : le i j) (b : dom i x) : dom j x := by unfold le dom at *; grind

lemma mono {i j} (a : le i j) (h : K i s A) : K j s A := by
  rcases a with rfl | rfl
  · induction A generalizing s with
    | bot => exact h
    | atom => simp [K,atK] at *; grind
    | and _ _ f g => exact ⟨f h.1,g h.2⟩
    | or _ _ f g => exact Or.imp (fun x => f x) (fun x => g x) h
    | imp | all => exact fun k _ => h k (Or.inl rfl)
    | ex v A f =>
      obtain ⟨x,hx,e⟩ := h
      exact ⟨x,up (Or.inl rfl) hx,f e⟩
  · exact h

lemma ks (h : IQC A) (i : Nat) (s : Env) (hs : ∀ x, dom i (s x)) : K i s A := by
  induction h generalizing i s with
  | axK => exact fun _ _ a _ e _ => mono e a
  | axS => exact fun _ _ f _ e g k l a => f k (tr e l) a k (reflK k) (g k l a)
  | axAndI => exact fun _ _ a _ e b => ⟨mono e a,b⟩
  | axAndEL => exact fun _ _ h => h.1
  | axAndER => exact fun _ _ h => h.2
  | axOrIL => exact fun _ _ h => Or.inl h
  | axOrIR => exact fun _ _ h => Or.inr h
  | axOrE => exact fun _ _ f _ e g k l h => Or.elim h (f k (tr e l)) (g k l)
  | axBotE => exact fun _ _ a => False.elim a
  | axAllDist => exact fun _ _ f _ e g k l x hx => f k (tr e l) x hx k (reflK k) (g k l x hx)
  | axAllVac _ _ h => exact fun _ _ a k e x _ => ((vac h s x).2 k).mpr (mono e a)
  | axAllElim v w A h => exact fun j e a =>
      ((substitution h s).2 j).mpr (a j (reflK j) _ (up e (hs w)))
  | axExIntro v w A h => exact fun j e a =>
      ⟨s w,up e (hs w),((substitution h s).2 j).mp a⟩
  | axExElim v A B h =>
    intro j _ f k e g
    obtain ⟨x,hx,a⟩ := g
    exact ((vac h s x).2 k).mp (f k e x hx k (reflK k) a)
  | mp _ _ f g => exact f i s hs i (reflK i) (g i s hs)
  | gen v _ f =>
    intro j e x hx
    apply f
    intro y
    unfold updateEnv
    split
    · exact hx
    · exact up e (hs y)

lemma refCD : ¬ IQC cdFormula := by
  intro h
  have H := ks h 0 (fun _ => 0) (fun _ => Or.inr rfl) 0 (reflK 0)
  simp only [predR,propQ,K,atK,List.map_cons,List.map_nil,updateEnv,
    le,dom] at H
  have e := H (by intro j _ x hx; grind)
  rcases e with f | f
  · have := f 1 (by decide) 1 (by decide)
    grind
  · grind

lemma refKP : ¬ IQC kpFormula := by
  intro h
  have H := ks h 0 (fun _ => 0) (fun _ => Or.inr rfl) 0 (reflK 0)
  simp [propP,propQ,propR,neg,K,atK,le] at H
  have e := H (by
    intro j hj
    by_cases g : j = 0
    · have := hj 3 (by grind)
      grind
    · grind)
  rcases e with f | f
  · have := f 2 (by grind)
    grind
  · have := f 1 (by grind)
    grind

def model (p : ProofAssign) : TarskiModel := fun r l => ∃ x, p r l x

lemma sat (p : ProofAssign) (s : Env) (A : Form) :
    (∃ x, Realizes p s A x) ↔ TarskiSat (model p) s A := by
  induction A generalizing s with
  | bot => simp [Realizes,TarskiSat]
  | atom => exact Iff.rfl
  | and A B a b =>
    rw [TarskiSat,← a,← b]
    constructor
    · rintro ⟨x,h⟩
      exact ⟨⟨_,h.1⟩,⟨_,h.2⟩⟩
    · rintro ⟨⟨x,h⟩,⟨y,g⟩⟩
      exact ⟨(x,y),h,g⟩
  | or A B a b =>
    rw [TarskiSat,← a,← b]
    constructor
    · rintro ⟨x,h⟩
      change Sum (ProofSpace A) (ProofSpace B) at x
      cases x with
      | inl x => exact Or.inl ⟨x,h⟩
      | inr y => exact Or.inr ⟨y,h⟩
    · rintro (⟨x,h⟩ | ⟨y,h⟩)
      · exact ⟨Sum.inl x,h⟩
      · exact ⟨Sum.inr y,h⟩
  | imp A B a b =>
    rw [TarskiSat,← a,← b]
    constructor
    · rintro ⟨f,h⟩ ⟨x,g⟩
      exact ⟨_,h x g⟩
    · intro h
      by_cases e : ∃ x, Realizes p s A x
      · obtain ⟨y,g⟩ := h e
        exact ⟨fun _ => y,fun _ _ => g⟩
      · exact ⟨fun _ => d B,fun x g => (e ⟨x,g⟩).elim⟩
  | all v A a =>
    simp only [TarskiSat,← a]
    constructor
    · rintro ⟨f,h⟩ x
      exact ⟨_,h x⟩
    · intro h
      choose f hf using h
      exact ⟨f,hf⟩
  | ex v A a =>
    simp only [TarskiSat,← a]
    constructor
    · rintro ⟨x,h⟩
      exact ⟨x.1,x.2,h⟩
    · rintro ⟨x,y,h⟩
      exact ⟨(x,y),h⟩

lemma classicalEq (A : Form) : ClassicalLauchliValid A ↔ TarskiValid A := by
  constructor
  · intro h M s
    let p : ProofAssign := fun r l _ => M r l
    have e : model p = M := by funext r l; simp [model,p]
    rw [← e]
    exact (sat p s A).mp (h p s)
  · exact fun h p s => (sat p s A).mpr (h _ _)

lemma valid (A : Form) (h : LauchliInterm A) : TarskiValid A := by
  obtain ⟨x,hx⟩ := h
  exact (classicalEq A).mp fun p s => ⟨x,hx p s⟩

lemma dp (A B : Form) (h : LauchliInterm (.or A B)) :
    LauchliInterm A ∨ LauchliInterm B := by
  obtain ⟨x,hx⟩ := h
  change Sum (ProofSpace A) (ProofSpace B) at x
  cases x with
  | inl x => exact Or.inl ⟨x,hx⟩
  | inr y => exact Or.inr ⟨y,hx⟩

lemma irr (h : IsNegative A) {p : ProofAssign} {x : ProofSpace A}
    (hx : Realizes p s A x) (y : ProofSpace A) : Realizes p s A y := by
  induction h generalizing s with
  | bot => exact False.elim hx
  | imp _ _ _ a => exact fun z hz => a (hx z hz) _
  | and _ _ _ _ a b => exact ⟨a hx.1 _,b hx.2 _⟩
  | all _ _ _ a => exact fun z => a (hx z) _

lemma negative (A : Form) (h : IsNegative A) :
    LauchliInterm A ↔ TarskiValid A := by
  refine ⟨valid A,fun g => ⟨d A,fun p s => ?_⟩⟩
  obtain ⟨x,hx⟩ := (classicalEq A).mpr g p s
  exact irr h hx _

lemma dns (v : Nat) (A : Form) :
    LauchliInterm (.imp (.all v (neg (neg A))) (neg (neg (.all v A)))) := by
  apply (negative _ (.imp _ _ (.imp _ _ .bot))).mpr
  intro M s
  simp [neg,TarskiSat]

lemma kp (H B C : Form) (h : IsNegative H) :
    LauchliInterm (.imp (.imp H (.or B C)) (.or (.imp H B) (.imp H C))) := by
  let k : Sum (ProofSpace B) (ProofSpace C) → ProofSpace (.or (.imp H B) (.imp H C)) :=
    fun z => match z with
    | .inl b => Sum.inl (fun _ => b)
    | .inr c => Sum.inr (fun _ => c)
  refine ⟨fun f => k (f (d H)),fun p s f hf => ?_⟩
  have aux (z : Sum (ProofSpace B) (ProofSpace C))
      (g : Realizes p s H (d H) → Realizes p s (.or B C) z) :
      Realizes p s (.or (.imp H B) (.imp H C)) (k z) := by
    cases z <;> exact fun x hx => g (irr h hx _)
  exact aux _ (hf _)

lemma ip (v : Nat) (H B : Form) (h : IsNegative H) (e : freeIn v H = false) :
    LauchliInterm (.imp (.imp H (.ex v B)) (.ex v (.imp H B))) := by
  refine ⟨fun f => ((f (d H)).1,fun _ => (f (d H)).2),?_⟩
  intro p s f hf x hx
  rw [rv e] at hx
  exact hf _ (irr h hx _)

lemma cd (v : Nat) (A B : Form) (h : freeIn v B = false) :
    LauchliInterm (.imp (.all v (.or A B)) (.or (.all v A) B)) := by
  suffices ∀ f : Nat → Sum (ProofSpace A) (ProofSpace B),
      ∃ z : ProofSpace (.or (.all v A) B), ∀ p s,
      Realizes p s (.all v (.or A B)) f → Realizes p s (.or (.all v A) B) z by
    choose g hg using this
    exact ⟨g,fun p s f hf => hg f p s hf⟩
  intro f
  by_cases e : ∃ x b, f x = Sum.inr b
  · obtain ⟨x,b,eb⟩ := e
    refine ⟨Sum.inr b,fun p s hf => ?_⟩
    have g := hf x
    rw [eb] at g
    change Realizes p s B b
    rw [← rv h s x p]
    exact g
  · have g (x : Nat) : ∃ a, f x = Sum.inl a := by
      cases eq : f x with
      | inl a => exact ⟨a,rfl⟩
      | inr b => exact (e ⟨x,b,eq⟩).elim
    choose a ha using g
    refine ⟨Sum.inl a,fun p s hf x => ?_⟩
    have r := hf x
    rw [ha] at r
    exact r

lemma scott (A : Form) :
    LauchliInterm (.imp (.imp (.imp (neg (neg A)) A) (.or A (neg A)))
      (.or (neg (neg A)) (neg A))) := by
  let N := neg A
  let D := neg N
  suffices ∀ f : ProofSpace (.imp D A) → Sum (ProofSpace A) (ProofSpace N),
      ∃ z : ProofSpace (.or D N), ∀ p s,
      Realizes p s (.imp (.imp D A) (.or A N)) f → Realizes p s (.or D N) z by
    choose g hg using this
    exact ⟨g,fun p s f hf => hg f p s hf⟩
  intro f
  by_cases e : ∃ x a, f x = Sum.inl a
  · obtain ⟨x,a,eq⟩ := e
    refine ⟨Sum.inl (d D),fun p s hf n hn => ?_⟩
    have g := hf x (fun y hy => False.elim (hy n hn))
    rw [eq] at g
    exact hn a g
  · refine ⟨Sum.inr (d N),fun p s hf a ha => ?_⟩
    have g := hf (fun _ => a) (fun _ _ => ha)
    cases eq : f (fun _ => a) with
    | inl b => exact (e ⟨_,_,eq⟩).elim
    | inr n =>
      rw [eq] at g
      exact g a ha

lemma splitFail (A B : Form) (a : ¬ TarskiValid A) (b : ¬ TarskiValid B) :
    ¬ LauchliInterm (.or A B) :=
  fun h => (dp A B h).elim (fun x => a (valid A x)) (fun y => b (valid B y))

lemma noDNE : ¬ LauchliInterm dneFormula := by
  rintro ⟨f,h⟩
  let u := d (neg (neg propQ))
  let p : ProofAssign := fun _ _ x => x ≠ f u
  have g : Realizes p id (neg (neg propQ)) u :=
    fun n hn => hn (Nat.succ (f u)) (Nat.succ_ne_self _)
  exact (show f u ≠ f u from h p id u g) rfl

lemma noPeirce : ¬ LauchliInterm peirceFormula := by
  rintro ⟨f,h⟩
  let u := d (.imp (.imp propP propQ) propP)
  let p : ProofAssign := fun r _ x => r = 0 ∧ x ≠ f u
  have g : Realizes p id (.imp (.imp propP propQ) propP) u := by
    intro n hn
    have e : 1 = (0 : Nat) ∧ n (Nat.succ (f u)) ≠ f u :=
      hn (Nat.succ (f u)) ⟨rfl,Nat.succ_ne_self _⟩
    exact absurd e.1 (by decide)
  exact (show 0 = (0 : Nat) ∧ f u ≠ f u from h p id u g).2 rfl

end Helper

open Helper

theorem OMA.solution : type_of% @OMA.S_mo_477609.main := by
  refine ⟨⟨classicalEq,valid⟩,⟨fun _ => closedSound,?_⟩,⟨dp,?_⟩,
    ⟨negative,dns,kp,ip,cd,scott⟩,
    ⟨⟨cd 0 (predR 0) propQ rfl,refCD⟩,
      ⟨kp (neg propP) propQ propR (.imp _ _ .bot),refKP⟩⟩,
    ⟨?_,?_⟩,⟨?_,?_⟩,⟨?_,noDNE⟩,⟨?_,noPeirce⟩,⟨?_,?_⟩⟩
  · rintro A B ⟨f,h⟩ ⟨a,g⟩
    exact ⟨f a,fun p s => h p s a (g p s)⟩
  · rintro v A ⟨x,h⟩
    exact ⟨x.1,x.2,h⟩
  · intro M s
    exact Classical.em (TarskiSat M s propQ)
  · apply splitFail propQ (neg propQ)
    · exact fun h => h (fun _ _ => False) id
    · exact fun h => h (fun _ _ => True) id trivial
  · intro M s
    exact Classical.em (TarskiSat M s (neg propQ))
  · apply splitFail (neg propQ) (neg (neg propQ))
    · exact fun h => h (fun _ _ => True) id trivial
    · exact fun h => h (fun _ _ => False) id (fun e => e)
  · intro M s
    exact Classical.byContradiction
  · intro M s
    simp only [peirceFormula,TarskiSat]
    tauto
  · intro M s
    simp only [dummettFormula,TarskiSat]
    tauto
  · apply splitFail (.imp propP propQ) (.imp propQ propP)
    · intro h
      have e : (1 : Nat) = 0 := h (fun r _ => r = 0) id rfl
      contradiction
    · intro h
      have e : (0 : Nat) = 1 := h (fun r _ => r = 1) id rfl
      contradiction
