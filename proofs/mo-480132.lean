import OMAStatements.S_mo_480132
import Mathlib

namespace OMA.Aux480132

open OMA.S_mo_480132

abbrev V {A : Type} (t s : Term) (f : A → A → A) :=
  ∀ v : ℕ → A, t.eval f v = s.eval f v

def N {A : Type} (f : A → A → A) : Prop :=
  ∀ a b c d e g, f (f a b) c = f d (f e g)

def K {A : Type} (f : A → A → A) : Prop :=
  ∀ a b c d, f a b = f c d

def weak : Equation :=
  ⟨.op (.op (.var 0) (.var 1)) (.var 2), .op (.var 3) (.op (.var 4) (.var 5))⟩

def strong : Equation :=
  ⟨.op (.var 0) (.var 1), .op (.var 2) (.var 3)⟩

def sq (t : Term) : Term := .op t t

def middle : QuasiEquation :=
  ⟨[(sq (.var 0), sq (.op (.var 4) (.var 5))),
    (sq (.var 3), sq (.op (.var 6) (.var 7)))], strong⟩

theorem asV {A : Type} (f : A → A → A) (t s : Term) :
    (asQuasi (t,s)).valid A f ↔ V t s f := by
  simp [asQuasi, QuasiEquation.valid, V, Equation.holds]

theorem weak_iff {A : Type} (f : A → A → A) :
    (asQuasi weak).valid A f ↔ N f := by
  rw [weak, asV]
  constructor
  · intro h a b c d e g
    exact h (fun i => [a,b,c,d,e,g].getD i a)
  · intro h v
    apply h

theorem strong_iff {A : Type} (f : A → A → A) :
    (asQuasi strong).valid A f ↔ K f := by
  rw [strong, asV]
  constructor
  · intro h a b c d
    exact h (fun i => [a,b,c,d].getD i a)
  · intro h v
    apply h

theorem mid_weak : implies middle (asQuasi weak) := by
  intro A f h
  apply (weak_iff f).2
  intro a b c d e g
  apply h (fun i => [f a b,c,d,f e g,a,b,e,g].getD i a)
  intro eq heq
  simp [middle] at heq
  rcases heq with rfl | rfl <;> rfl

theorem strong_mid : implies (asQuasi strong) middle := by
  intro A f h v _
  apply (strong_iff f).1 h

def sparse (x y : Fin 4) : Fin 4 := if x = 1 ∧ y = 2 then 3 else 0

def diagonal (x y : Fin 3) : Fin 3 := if x = 1 ∧ y = 1 then 2 else 0

theorem sep₁ : ¬ implies (asQuasi weak) middle := by
  intro hp
  have hN : N sparse := by unfold N; decide +kernel
  have h := hp (Fin 4) sparse ((weak_iff _).2 hN)
    (fun i => ([1,2,0,0,0,0,0,0] : List (Fin 4)).getD i 0)
  have hf := h (by intro eq heq; simp [middle] at heq; rcases heq with rfl | rfl <;> rfl)
  exact (by decide : sparse 1 2 ≠ sparse 0 0) hf

theorem sep₂ : ¬ implies middle (asQuasi strong) := by
  intro hp
  have hd : ∀ a b c d e f g h : Fin 3,
    diagonal a a = diagonal (diagonal e f) (diagonal e f) →
    diagonal d d = diagonal (diagonal g h) (diagonal g h) →
    diagonal a b = diagonal c d := by decide +kernel
  have hv : middle.valid (Fin 3) diagonal := by
    intro v h
    apply hd (v 0) (v 1) (v 2) (v 3) (v 4) (v 5) (v 6) (v 7)
    · exact h (sq (.var 0), sq (.op (.var 4) (.var 5))) (by simp [middle])
    · exact h (sq (.var 3), sq (.op (.var 6) (.var 7))) (by simp [middle])
  have hf := (strong_iff _).1 (hp _ _ hv) 1 1 0 0
  exact (by decide : diagonal 1 1 ≠ diagonal 0 0) hf

inductive Shape where
  | atom (i : ℕ)
  | flat (i j : ℕ)
  | deep (left : Bool)

def shape : Term → Shape
  | .var i => .atom i
  | .op (.var i) (.var j) => .flat i j
  | .op (.op _ _) _ => .deep true
  | .op (.var _) (.op _ _) => .deep false

theorem onAtom {A : Type} (f : A → A → A) (v : ℕ → A) {t i} (h : shape t = .atom i) :
    t.eval f v = v i := by
  unfold shape at h
  split at h <;> cases h
  rfl

theorem onFlat {A : Type} (f : A → A → A) (v : ℕ → A) {t i j} (h : shape t = .flat i j) :
    t.eval f v = f (v i) (v j) := by
  unfold shape at h
  split at h <;> cases h
  rfl

theorem left_eq {A : Type} {f : A → A → A} (h : N f) (a b c z : A) :
    f (f a b) c = f (f z z) z := (h a b c z z z).trans (h z z z z z z).symm

theorem right_eq {A : Type} {f : A → A → A} (h : N f) (a b c z : A) :
    f a (f b c) = f (f z z) z := (h z z z a b c).symm

theorem onDeep {A : Type} {f : A → A → A} (hn : N f) (v : ℕ → A)
    {t q} (h : shape t = .deep q) (z : A) : t.eval f v = f (f z z) z := by
  unfold shape at h
  split at h <;> cases h
  · apply left_eq hn
  · apply right_eq hn

theorem shake {A : Type} {f : A → A → A} (h : ∀ g : A → A, N (fun a b => g (f a b))) :
    K f := by
  classical
  have hl (a c b : A) : f a b = f c b := by
    by_contra ne
    let g : A → A := fun x => if x = f a b then a else c
    have ha : g (f a b) = a := by simp [g]
    have hc : g (f c b) = c := by simp [g, Ne.symm ne]
    have hx := (left_eq (h g) a b b b).trans (left_eq (h g) c b b b).symm
    change g (f (g (f a b)) b) = g (f (g (f c b)) b) at hx
    rw [ha,hc,ha,hc] at hx
    exact ne (congrArg (fun x => f x b) hx)
  have hr (a b d : A) : f a b = f a d := by
    by_contra ne
    let g : A → A := fun x => if x = f a b then b else d
    have hb : g (f a b) = b := by simp [g]
    have hd : g (f a d) = d := by simp [g, Ne.symm ne]
    have hx := (right_eq (h g) a a b a).trans (right_eq (h g) a a d a).symm
    change g (f a (g (f a b))) = g (f a (g (f a d))) at hx
    rw [hb,hd,hb,hd] at hx
    exact ne (congrArg (f a) hx)
  intro a b c d
  exact (hl a c b).trans (hr c b d)

def bad (side : Bool) (a b : Fin 4) : Fin 4 :=
  let p := if side then (a,b) else (b,a)
  if p.1 = 1 ∧ (p.2 = 2 ∨ p.2 = 3) then 3 else 0

theorem bad_sq (q : Bool) : ∀ a, bad q a a = 0 := by cases q <;> decide +kernel

theorem bad_N (q : Bool) : ¬ N (bad q) := by unfold N; cases q <;> decide +kernel

theorem bad_deep {t q} (h : shape t = .deep q) (v : ℕ → Fin 4) :
    t.eval (bad q) v = 0 := by
  unfold shape at h
  split at h <;> cases h
  · apply (by decide +kernel : ∀ a b c, bad true (bad true a b) c = 0)
  · apply (by decide +kernel : ∀ a b c, bad false a (bad false b c) = 0)

theorem mixed {t s i j q} (ht : shape t = .flat i j) (hs : shape s = .deep q)
    (hn : ∀ (A : Type) (f : A → A → A), V t s f → N f) :
    ∀ (A : Type) (f : A → A → A), V t s f → K f := by
  by_cases hij : i = j
  · subst j
    exfalso
    apply bad_N q
    apply hn
    intro v
    rw [onFlat _ _ ht, bad_sq, bad_deep hs]
  · intro A f hv a b c d
    have hx (u w : A) : f u w = f (f a a) a := by
      let v := fun k : ℕ => if k = i then u else w
      have hh := hv v
      rw [onFlat _ _ ht, onDeep (hn A f hv) _ hs a] at hh
      simpa [v, Ne.symm hij] using hh
    exact (hx a b).trans (hx c d).symm

def code : Shape → ℕ
  | .atom i => i+1
  | _ => 0

theorem code_eval (t : Term) :
    t.eval (fun _ _ : ℕ => 0) Nat.succ = code (shape t) := by
  unfold shape
  split <;> rfl

theorem cover (t s : Term)
    (hc : ∀ (A : Type) (f : A → A → A), K f → V t s f)
    (hn : ∀ (A : Type) (f : A → A → A), V t s f → N f) :
    (∀ (A : Type) (f : A → A → A), N f → V t s f) ∨
    (∀ (A : Type) (f : A → A → A), V t s f → K f) := by
  have he := hc ℕ (fun _ _ => 0) (fun _ _ _ _ => rfl) Nat.succ
  rw [code_eval, code_eval] at he
  cases ht : shape t with
  | atom i =>
    cases hs : shape s with
    | atom j =>
      simp [ht,hs,code] at he
      subst j
      exact Or.inl (fun _ f _ v => (onAtom f v ht).trans (onAtom f v hs).symm)
    | flat j k => simp [ht,hs,code] at he
    | deep q => simp [ht,hs,code] at he
  | flat i j =>
    cases hs : shape s with
    | atom k => simp [ht,hs,code] at he
    | deep q => exact Or.inr (mixed ht hs hn)
    | flat k l =>
      right
      intro A f hv
      apply shake
      intro g
      apply hn
      intro v
      rw [onFlat _ _ ht, onFlat _ _ hs]
      have hh := hv v
      rw [onFlat _ _ ht, onFlat _ _ hs] at hh
      exact congrArg g hh
  | deep p =>
    cases hs : shape s with
    | atom k => simp [ht,hs,code] at he
    | flat i j =>
      exact Or.inr (fun A f hv => mixed hs ht
        (fun B g hg => hn B g (fun v => (hg v).symm)) A f (fun v => (hv v).symm))
    | deep q =>
      exact Or.inl (fun _ _ h v => (onDeep h v ht (v 0)).trans (onDeep h v hs (v 0)).symm)

end OMA.Aux480132

open OMA.S_mo_480132 OMA.Aux480132

theorem OMA.solution : type_of% @OMA.S_mo_480132.main := by
  refine ⟨weak, strong, ⟨fun A f h => mid_weak A f (strong_mid A f h), ?_⟩, ?_,
    middle, ⟨mid_weak, sep₁⟩, strong_mid, sep₂⟩
  · intro h
    exact sep₁ (fun A f hw => strong_mid A f (h A f hw))
  · rintro ⟨⟨t,s⟩, h₁, h₂⟩
    have hc := fun A f (hk : K f) => (asV f t s).1 (h₂.1 A f ((strong_iff f).2 hk))
    have hn := fun A f (hv : V t s f) => (weak_iff f).1 (h₁.1 A f ((asV f t s).2 hv))
    rcases cover t s hc hn with hw | hs
    · exact h₁.2 (fun A f h => (asV f t s).2 (hw A f ((weak_iff f).1 h)))
    · exact h₂.2 (fun A f h => (strong_iff f).2 (hs A f ((asV f t s).1 h)))
