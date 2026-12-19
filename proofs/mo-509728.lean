import OMAStatements.S_mo_509728
import Mathlib

/-!
Quotient formulas by mutual entailment to obtain a canonical Heyting algebra.
The middle element of a three-element chain refutes excluded middle.
-/

open OMA.S_mo_509728 in
theorem OMA.solution : type_of% @OMA.S_mo_509728.main := by
  classical
  have sound (H : HeytingAlg) (v : ℕ → H.Carrier) {a b : Formula} (h : Entails a b) :
      H.le (eval H v a) (eval H v b) := by
    induction h with
    | refl => exact H.le_refl _
    | trans _ _ i j => exact H.le_trans i j
    | bot_elim => exact H.bot_le _
    | top_intro => exact H.le_top _
    | and_elim_l => exact H.inf_le_left _ _
    | and_elim_r => exact H.inf_le_right _ _
    | and_intro _ _ i j => exact H.le_inf i j
    | or_intro_l => exact H.le_sup_left _ _
    | or_intro_r => exact H.le_sup_right _ _
    | or_elim _ _ i j => exact H.sup_le i j
    | imp_intro _ i => exact H.le_himp_iff.mpr i
    | imp_elim _ i => exact H.le_himp_iff.mp i
  have valid {a : Formula} (h : Provable a) : ValidHeyting a :=
    fun H v => H.le_antisymm (H.le_top _) (sound H v h)
  constructor
  · intro φ
    refine ⟨valid, ?_⟩
    intro h
    let s : Setoid Formula :=
      { r := fun a b => Entails a b ∧ Entails b a
        iseqv := ⟨fun a => ⟨.refl a, .refl a⟩, fun h => h.symm,
          fun h k => ⟨h.1.trans k.1, k.2.trans h.2⟩⟩ }
    let mk := Quotient.mk s
    have meet {a b c d : Formula} (i : Entails a c) (j : Entails b d) :
        Entails (.and a b) (.and c d) :=
      .and_intro ((Entails.and_elim_l _ _).trans i) ((Entails.and_elim_r _ _).trans j)
    have join {a b c d : Formula} (i : Entails a c) (j : Entails b d) :
        Entails (.or a b) (.or c d) :=
      .or_elim (i.trans (.or_intro_l _ _)) (j.trans (.or_intro_r _ _))
    have arr {a b c d : Formula} (i : Entails c a) (j : Entails b d) :
        Entails (.imp a b) (.imp c d) :=
      .imp_intro (((meet (Entails.refl _) i).trans (.imp_elim (.refl _))).trans j)
    let ord : Quotient s → Quotient s → Prop := Quotient.lift₂ Entails (by
      intro a b c d i j
      exact propext ⟨fun k => i.2.trans (k.trans j.1), fun k => i.1.trans (k.trans j.2)⟩)
    let infi : Quotient s → Quotient s → Quotient s := Quotient.lift₂ (fun a b => mk (.and a b)) (by
      intro a b c d i j
      exact Quotient.sound (s := s) ⟨meet i.1 j.1, meet i.2 j.2⟩)
    let supi : Quotient s → Quotient s → Quotient s := Quotient.lift₂ (fun a b => mk (.or a b)) (by
      intro a b c d i j
      exact Quotient.sound (s := s) ⟨join i.1 j.1, join i.2 j.2⟩)
    let impi : Quotient s → Quotient s → Quotient s := Quotient.lift₂ (fun a b => mk (.imp a b)) (by
      intro a b c d i j
      exact Quotient.sound (s := s) ⟨arr i.2 j.1, arr i.1 j.2⟩)
    let H : HeytingAlg :=
      { Carrier := Quotient s
        le := ord
        bot := mk .bot
        top := mk .top
        inf := infi
        sup := supi
        himp := impi
        le_refl := fun x => Quotient.inductionOn x Entails.refl
        le_trans := by rintro ⟨a⟩ ⟨b⟩ ⟨c⟩ i j; exact Entails.trans i j
        le_antisymm := by rintro ⟨a⟩ ⟨b⟩ i j; exact Quotient.sound (s := s) ⟨i, j⟩
        bot_le := fun x => Quotient.inductionOn x Entails.bot_elim
        le_top := fun x => Quotient.inductionOn x Entails.top_intro
        inf_le_left := by rintro ⟨a⟩ ⟨b⟩; exact Entails.and_elim_l a b
        inf_le_right := by rintro ⟨a⟩ ⟨b⟩; exact Entails.and_elim_r a b
        le_inf := by rintro ⟨a⟩ ⟨b⟩ ⟨c⟩ i j; exact Entails.and_intro i j
        le_sup_left := by rintro ⟨a⟩ ⟨b⟩; exact Entails.or_intro_l a b
        le_sup_right := by rintro ⟨a⟩ ⟨b⟩; exact Entails.or_intro_r a b
        sup_le := by rintro ⟨a⟩ ⟨b⟩ ⟨c⟩ i j; exact Entails.or_elim i j
        le_himp_iff := by rintro ⟨a⟩ ⟨b⟩ ⟨c⟩; exact ⟨Entails.imp_elim, Entails.imp_intro⟩ }
    have ev (a : Formula) : eval H (fun n => mk (.var n)) a = mk a := by
      induction a with
      | var | bot | top => rfl
      | and a b i j | or a b i j | imp a b i j => simp only [eval, i, j]; rfl
    have e := (ev φ).symm.trans (h H _)
    exact (Quotient.exact (s := s) e).2
  · let H : HeytingAlg :=
      { Carrier := Fin 3
        le := (· ≤ ·)
        bot := 0
        top := 2
        inf := min
        sup := max
        himp := fun a b => if a ≤ b then 2 else b
        le_refl := by decide
        le_trans := by decide
        le_antisymm := by decide
        bot_le := by decide
        le_top := by decide
        inf_le_left := by decide
        inf_le_right := by decide
        le_inf := by decide
        le_sup_left := by decide
        le_sup_right := by decide
        sup_le := by decide
        le_himp_iff := by decide }
    intro h
    have bad : (1 : Fin 3) = 2 := valid h H (fun _ => 1)
    exact (by decide : (1 : Fin 3) ≠ 2) bad
