import OMAStatements.S_mo_364961
import Mathlib

open OMA.S_mo_364961

namespace OMA.P_mo_364961

structure Hil where
  F : Type
  imp : F → F → F
  bot : F
  P : F → Prop
  K : ∀ A B, P (imp A (imp B A))
  S : ∀ A B C, P (imp (imp A (imp B C)) (imp (imp A B) (imp A C)))
  DN : ∀ A, P (imp (imp (imp A bot) bot) A)
  mp : ∀ {A B}, P (imp A B) → P A → P B

namespace Hil

variable (H : Hil)

theorem kI {A B : H.F} (h : H.P B) : H.P (H.imp A B) := H.mp (H.K B A) h

theorem sR {A B C : H.F} (h1 : H.P (H.imp A (H.imp B C))) (h2 : H.P (H.imp A B)) :
    H.P (H.imp A C) := H.mp (H.mp (H.S A B C) h1) h2

theorem iI (A : H.F) : H.P (H.imp A A) := sR H (H.K A (H.imp A A)) (H.K A A)

theorem syl {A B C : H.F} (h1 : H.P (H.imp A B)) (h2 : H.P (H.imp B C)) :
    H.P (H.imp A C) := sR H (kI H h2) h1

theorem axB (A B C : H.F) :
    H.P (H.imp (H.imp B C) (H.imp (H.imp A B) (H.imp A C))) :=
  syl H (H.K (H.imp B C) A) (H.S A B C)

theorem mid {X Y Z : H.F} (h : H.P (H.imp X (H.imp Y Z))) (hy : H.P Y) : H.P (H.imp X Z) :=
  sR H h (kI H hy)

theorem axC (A B C : H.F) :
    H.P (H.imp (H.imp A (H.imp B C)) (H.imp B (H.imp A C))) :=
  mid H (syl H (H.S A B C) (axB H B (H.imp A B) (H.imp A C))) (H.K B A)

theorem perm {A B C : H.F} (h : H.P (H.imp A (H.imp B C))) : H.P (H.imp B (H.imp A C)) :=
  H.mp (axC H A B C) h

theorem pre {A B : H.F} (C : H.F) (h : H.P (H.imp A B)) :
    H.P (H.imp (H.imp B C) (H.imp A C)) := mid H (axB H A B C) h

theorem post {B C : H.F} (A : H.F) (h : H.P (H.imp B C)) :
    H.P (H.imp (H.imp A B) (H.imp A C)) := H.mp (axB H A B C) h

theorem axT (A X : H.F) : H.P (H.imp A (H.imp (H.imp A X) X)) := perm H (iI H (H.imp A X))

def cj (A B : H.F) : H.F := H.imp (H.imp A (H.imp B H.bot)) H.bot

theorem cI (A B : H.F) : H.P (H.imp A (H.imp B (cj H A B))) :=
  syl H (axT H A (H.imp B H.bot)) (axC H (H.imp A (H.imp B H.bot)) B H.bot)

theorem cL (A B : H.F) : H.P (H.imp (cj H A B) A) :=
  syl H (pre H H.bot (post H A (H.K H.bot B))) (H.DN A)

theorem cR (A B : H.F) : H.P (H.imp (cj H A B) B) :=
  syl H (pre H H.bot (H.K (H.imp B H.bot) A)) (H.DN B)

end Hil

abbrev GH : Hil := ⟨ModalFormula, ModalFormula.imp, ModalFormula.bot, GLProv,
  GLProv.axK, GLProv.axS, GLProv.axDN, GLProv.mp⟩

theorem gmono {A B : ModalFormula} (h : GLProv (.imp A B)) :
    GLProv (.imp (.box A) (.box B)) := GLProv.mp (GLProv.axDist A B) (GLProv.nec h)

theorem four (A : ModalFormula) : GLProv (.imp (.box A) (.box (.box A))) := by
  have c1 : GLProv (.imp (.box (Hil.cj GH A (ModalFormula.box A))) (.box A)) :=
    gmono (Hil.cL GH A (ModalFormula.box A))
  have c2 : GLProv (.imp A (.imp (.box (Hil.cj GH A (ModalFormula.box A)))
      (Hil.cj GH A (ModalFormula.box A)))) :=
    Hil.syl GH (Hil.cI GH A (ModalFormula.box A)) (Hil.pre GH _ c1)
  have c4 : GLProv (.imp (.box A) (.box (Hil.cj GH A (ModalFormula.box A)))) :=
    Hil.syl GH (gmono c2) (GLProv.axLob _)
  exact Hil.syl GH c4 (gmono (Hil.cR GH A (ModalFormula.box A)))

theorem lobrule (A : ModalFormula) (h : GLProv (.imp (.box A) A)) : GLProv A :=
  GLProv.mp h (GLProv.mp (GLProv.axLob A) (GLProv.nec h))

theorem g2 : GLProv (.imp (mNeg (.box .bot)) (mNeg (.box (mNeg (.box .bot))))) := by
  unfold mNeg
  exact Hil.pre GH ModalFormula.bot (GLProv.axLob ModalFormula.bot)

theorem allFin_iff (n : Nat) (p : Fin n → Bool) : allFin n p = true ↔ ∀ u, p u = true := by
  induction n with
  | zero =>
    constructor
    · intro _ u; exact u.elim0
    · intro _; rfl
  | succ n ih =>
    simp only [allFin, Bool.and_eq_true, ih]
    constructor
    · rintro ⟨h1, h2⟩ u
      by_cases hu : u.val = n
      · have : u = ⟨n, Nat.lt_succ_self n⟩ := Fin.ext hu
        subst this; exact h1
      · exact h2 ⟨u.val, by omega⟩
    · intro h; exact ⟨h _, fun i => h _⟩

theorem ev_imp (n : Nat) (R : Fin n → Fin n → Bool) (V : Nat → Fin n → Bool) (w : Fin n)
    (A B : ModalFormula) : evalModal n R V w (.imp A B) = true ↔
      (evalModal n R V w A = true → evalModal n R V w B = true) := by
  simp only [evalModal]
  generalize evalModal n R V w A = a
  generalize evalModal n R V w B = b
  cases a <;> cases b <;> simp

theorem ev_box (n : Nat) (R : Fin n → Fin n → Bool) (V : Nat → Fin n → Bool) (w : Fin n)
    (A : ModalFormula) : evalModal n R V w (.box A) = true ↔
      ∀ u, R w u = true → evalModal n R V u A = true := by
  simp only [evalModal, allFin_iff]
  apply forall_congr'
  intro u
  generalize R w u = a
  generalize evalModal n R V u A = b
  cases a <;> cases b <;> simp

theorem ev_bot (n : Nat) (R : Fin n → Fin n → Bool) (V : Nat → Fin n → Bool) (w : Fin n) :
    evalModal n R V w .bot = true ↔ False := by
  simp [evalModal]

theorem sound (n : Nat) (R : Fin n → Fin n → Bool) (hirr : ∀ i : Fin n, R i i = false)
    (htr : ∀ i j k : Fin n, R i j = true → R j k = true → R i k = true)
    (V : Nat → Fin n → Bool) (φ : ModalFormula) (h : GLProv φ) :
    ∀ w : Fin n, evalModal n R V w φ = true := by
  induction h with
  | axK A B => intro w; simp only [ev_imp]; intro a _; exact a
  | axS A B C => intro w; simp only [ev_imp]; intro h1 h2 h3; exact h1 h3 (h2 h3)
  | axDN A =>
    intro w; simp only [ev_imp, ev_bot]; intro h; by_contra hc; exact h hc
  | axDist A B =>
    intro w; simp only [ev_imp, ev_box]; intro h1 h2 u hu; exact h1 u hu (h2 u hu)
  | axLob A =>
    intro w
    simp only [ev_imp, ev_box]
    intro H
    haveI : IsTrans (Fin n) (fun a b => R b a = true) := ⟨fun a b c h1 h2 => htr _ _ _ h2 h1⟩
    haveI : Std.Irrefl (fun a b : Fin n => R b a = true) := ⟨fun a h => by simp [hirr] at h⟩
    have wf : WellFounded (fun a b : Fin n => R b a = true) :=
      Finite.wellFounded_of_trans_of_irrefl _
    intro u
    refine wf.induction (C := fun u => R w u = true → evalModal n R V u A = true) u ?_
    intro u ih hwu
    apply H u hwu
    intro v huv
    exact ih v huv (htr _ _ _ hwu huv)
  | @mp A B _ _ ih1 ih2 =>
    intro w
    have := ih1 w
    rw [ev_imp] at this
    exact this (ih2 w)
  | @nec A _ ih =>
    intro w; rw [ev_box]; intro u _; exact ih u

theorem conv (n : Nat) (R : Fin n → Fin n → Bool)
    (hL : ∀ (V : Nat → Fin n → Bool) (w : Fin n),
      evalModal n R V w (.imp (.box (.imp (.box (.var 0)) (.var 0))) (.box (.var 0))) = true) :
    (∀ i : Fin n, R i i = false) ∧
      (¬ ∃ f : Nat → Fin n, ∀ t : Nat, R (f t) (f (t + 1)) = true) := by
  classical
  have key : ¬ ∃ f : Nat → Fin n, ∀ t : Nat, R (f t) (f (t + 1)) = true := by
    rintro ⟨f, hf⟩
    let X : Fin n → Prop := fun u => ∃ g : Nat → Fin n, g 0 = u ∧ ∀ t, R (g t) (g (t+1)) = true
    let V : Nat → Fin n → Bool := fun _ u => decide (¬ X u)
    have h := hL V (f 0)
    simp only [ev_imp, ev_box] at h
    have hx : ∀ u, evalModal n R V u (.var 0) = true ↔ ¬ X u := by
      intro u; simp [evalModal, V]
    simp only [hx] at h
    have hmain := h ?_ (f 1) (hf 0)
    · exact hmain ⟨fun t => f (t+1), rfl, fun t => hf (t+1)⟩
    · intro u _ hbox hXu
      obtain ⟨g, hg0, hg⟩ := hXu
      have h01 : R u (g 1) = true := by rw [← hg0]; exact hg 0
      exact hbox (g 1) h01 ⟨fun t => g (t+1), rfl, fun t => hg (t+1)⟩
  refine ⟨fun i => ?_, key⟩
  cases hi : R i i
  · rfl
  · exact absurd ⟨fun _ => i, fun _ => hi⟩ key

theorem smono (S : ProvabilityStructure) {A B : S.Form} (h : S.Prv (S.imp A B)) :
    S.Prv (S.imp (S.box A) (S.box B)) := S.mp (S.hbl2 A B) (S.hbl1 h)

abbrev SH (S : ProvabilityStructure) : Hil :=
  ⟨S.Form, S.imp, S.bot, S.Prv, S.axK, S.axS, S.axDN, S.mp⟩

theorem slob (S : ProvabilityStructure) (A : S.Form) :
    S.Prv (S.imp (S.box (S.imp (S.box A) A)) (S.box A)) := by
  obtain ⟨D, h1, h2⟩ := S.diag A
  have e1 : S.Prv (S.imp (S.box D) (S.imp (S.box (S.box D)) (S.box A))) :=
    Hil.syl (SH S) (smono S h1) (S.hbl2 _ _)
  have e2 : S.Prv (S.imp (S.box D) (S.box A)) := Hil.sR (SH S) e1 (S.hbl3 D)
  have e3 : S.Prv (S.imp (S.imp (S.box A) A) (S.imp (S.box D) A)) := Hil.pre (SH S) A e2
  exact Hil.syl (SH S) (Hil.syl (SH S) (smono S e3) (smono S h2)) e2

theorem asound (S : ProvabilityStructure) (val : Nat → S.Form) (φ : ModalFormula)
    (h : GLProv φ) : S.Prv (realize S val φ) := by
  induction h with
  | axK A B => exact S.axK _ _
  | axS A B C => exact S.axS _ _ _
  | axDN A => exact S.axDN _
  | axDist A B => exact S.hbl2 _ _
  | axLob A => exact slob S _
  | @mp A B _ _ ih1 ih2 => exact S.mp ih1 ih2
  | @nec A _ ih => exact S.hbl1 ih

theorem nocollapse (k : Nat) : ¬ GLProv (iterBox k .bot) := by
  intro h
  have hs := sound (k+1) (fun i j => decide (i.val < j.val)) (by intro i; simp)
    (by intro i j l h1 h2; simp only [decide_eq_true_eq] at h1 h2 ⊢; omega)
    (fun _ _ => false) _ h
  have key : ∀ m (w : Fin (k+1)), w.val + m ≤ k →
      ¬ (evalModal (k+1) (fun i j => decide (i.val < j.val)) (fun _ _ => false) w
        (iterBox m .bot) = true) := by
    intro m
    induction m with
    | zero => intro w _ h; simp [iterBox, evalModal] at h
    | succ m ih =>
      intro w hw h
      simp only [iterBox, ev_box] at h
      exact ih ⟨w.val+1, by omega⟩ (by show w.val + 1 + m ≤ k; omega) (h _ (by simp))
  exact key k ⟨0, by omega⟩ (by simp) (hs _)

def Dg (A : Nat → Prop) (n : Nat) : Prop := (∀ m, m < n → Dg A m) → A n
termination_by n

theorem Dg_eq (A : Nat → Prop) (n : Nat) : Dg A n ↔ ((∀ m, m < n → Dg A m) → A n) := by
  rw [Dg]

abbrev chainS : ProvabilityStructure where
  Form := Nat → Prop
  bot := fun _ => False
  imp := fun A B n => A n → B n
  box := fun A n => ∀ m, m < n → A m
  Prv := fun A => ∀ n, A n
  axK := by intro A B n ha _; exact ha
  axS := by intro A B C n h1 h2 h3; exact h1 h3 (h2 h3)
  axDN := by intro A n h; exact Classical.byContradiction (fun hn => h hn)
  mp := by intro A B h1 h2 n; exact h1 n (h2 n)
  hbl1 := by intro A h n m _; exact h m
  hbl2 := by intro A B n h1 h2 m hm; exact h1 m hm (h2 m hm)
  hbl3 := by intro A n h m hm k hk; exact h k (Nat.lt_trans hk hm)
  diag := fun A => ⟨Dg A, fun n h1 h2 => (Dg_eq A n).1 h1 h2, fun n h => (Dg_eq A n).2 h⟩

theorem chain_np (k : Nat) : ∀ n, k ≤ n → ¬ (iterBoxS chainS k chainS.bot) n := by
  induction k with
  | zero => intro n _ h; exact h
  | succ k ih => intro n hn h; exact ih k (Nat.le_refl k) (h k (by omega))

end OMA.P_mo_364961

open OMA.P_mo_364961 in
theorem OMA.solution : type_of% @OMA.S_mo_364961.main := by
  refine ⟨⟨four, lobrule, g2⟩, ⟨sound, conv⟩, asound, nocollapse, ?_⟩
  exact ⟨chainS, fun k h => chain_np k k (Nat.le_refl k) (h k)⟩
