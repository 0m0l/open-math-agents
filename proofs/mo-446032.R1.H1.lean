import OMAReductions.R_mo_446032_R1
import Mathlib.Logic.Godel.GodelBetaFunction

namespace OMA.P_mo_446032_R1_H1

open FirstOrder FirstOrder.Language OMA.S_mo_446032

/-!
## Part 1: Arithmetic definability in `(ℕ, 0, 1, +, ·)`
-/

private abbrev ArithDef {α : Type} (R : (α → ℕ) → Prop) : Prop :=
  (∅ : Set ℕ).Definable arith {v | R v}

private abbrev ArithFun {α : Type} (F : (α → ℕ) → ℕ) : Prop :=
  (∅ : Set ℕ).DefinableFun arith F

private lemma arithDef_congr {α : Type} {P Q : (α → ℕ) → Prop}
    (h : ArithDef P) (heq : ∀ v, P v ↔ Q v) : ArithDef Q := by
  convert h using 1
  ext v
  exact (heq v).symm

private lemma arithFun_congr {α : Type} {F G : (α → ℕ) → ℕ}
    (h : ArithFun F) (heq : ∀ v, F v = G v) : ArithFun G := by
  have : F = G := funext heq
  rwa [← this]

private lemma arithFun_proj {α : Type} (i : α) : ArithFun (fun v : α → ℕ => v i) :=
  Set.DefinableFun.proj arith

private lemma arithFun_zero {α : Type} : ArithFun (fun _ : α → ℕ => (0 : ℕ)) := by
  have h0 : ArithFun (Structure.funMap (L := arith) (M := ℕ) ArithFunc.zero) :=
    Set.DefinableFun.fun_symbol (L := arith) ArithFunc.zero
  have hcomp : ArithFun (fun _ : α → ℕ =>
      Structure.funMap (L := arith) (M := ℕ) ArithFunc.zero (fun i : Fin 0 => Fin.elim0 i)) :=
    Set.DefinableFun.comp (α := Fin 0) (fun i => Fin.elim0 i) h0
  exact arithFun_congr hcomp (fun _ => rfl)

private lemma arithFun_one {α : Type} : ArithFun (fun _ : α → ℕ => (1 : ℕ)) := by
  have h1 : ArithFun (Structure.funMap (L := arith) (M := ℕ) ArithFunc.one) :=
    Set.DefinableFun.fun_symbol (L := arith) ArithFunc.one
  have hcomp : ArithFun (fun _ : α → ℕ =>
      Structure.funMap (L := arith) (M := ℕ) ArithFunc.one (fun i : Fin 0 => Fin.elim0 i)) :=
    Set.DefinableFun.comp (α := Fin 0) (fun i => Fin.elim0 i) h1
  exact arithFun_congr hcomp (fun _ => rfl)

private lemma arithFun_add {α : Type} {f g : (α → ℕ) → ℕ}
    (hf : ArithFun f) (hg : ArithFun g) : ArithFun (fun v => f v + g v) := by
  have hadd : ArithFun (Structure.funMap (L := arith) (M := ℕ) ArithFunc.add) :=
    Set.DefinableFun.fun_symbol (L := arith) ArithFunc.add
  have hmap : (∅ : Set ℕ).DefinableMap arith (fun v => ![f v, g v]) := by
    intro i
    fin_cases i
    · exact hf
    · exact hg
  exact arithFun_congr (Set.DefinableFun.comp hmap hadd) (fun _ => rfl)

private lemma arithFun_mul {α : Type} {f g : (α → ℕ) → ℕ}
    (hf : ArithFun f) (hg : ArithFun g) : ArithFun (fun v => f v * g v) := by
  have hmul : ArithFun (Structure.funMap (L := arith) (M := ℕ) ArithFunc.mul) :=
    Set.DefinableFun.fun_symbol (L := arith) ArithFunc.mul
  have hmap : (∅ : Set ℕ).DefinableMap arith (fun v => ![f v, g v]) := by
    intro i
    fin_cases i
    · exact hf
    · exact hg
  exact arithFun_congr (Set.DefinableFun.comp hmap hmul) (fun _ => rfl)

private lemma arithFun_const {α : Type} (c : ℕ) : ArithFun (fun _ : α → ℕ => c) := by
  induction c with
  | zero => exact arithFun_zero
  | succ k ih => exact arithFun_add ih arithFun_one

private lemma arithDef_true {α : Type} : ArithDef (fun _ : α → ℕ => True) := by
  show (∅ : Set ℕ).Definable arith {v : α → ℕ | True}
  have : {v : α → ℕ | True} = Set.univ := by ext; simp
  rw [this]
  exact Set.definable_univ

private lemma arithDef_and {α : Type} {P Q : (α → ℕ) → Prop}
    (hP : ArithDef P) (hQ : ArithDef Q) : ArithDef (fun v => P v ∧ Q v) :=
  hP.inter hQ

private lemma arithDef_or {α : Type} {P Q : (α → ℕ) → Prop}
    (hP : ArithDef P) (hQ : ArithDef Q) : ArithDef (fun v => P v ∨ Q v) :=
  hP.union hQ

private lemma arithDef_not {α : Type} {P : (α → ℕ) → Prop}
    (hP : ArithDef P) : ArithDef (fun v => ¬ P v) :=
  hP.compl

private lemma arithDef_imp {α : Type} {P Q : (α → ℕ) → Prop}
    (hP : ArithDef P) (hQ : ArithDef Q) : ArithDef (fun v => P v → Q v) :=
  arithDef_congr (arithDef_or (arithDef_not hP) hQ) (fun _ => imp_iff_not_or.symm)

private lemma arithDef_iff {α : Type} {P Q : (α → ℕ) → Prop}
    (hP : ArithDef P) (hQ : ArithDef Q) : ArithDef (fun v => P v ↔ Q v) :=
  arithDef_congr (arithDef_and (arithDef_imp hP hQ) (arithDef_imp hQ hP))
    (fun _ => iff_iff_implies_and_implies.symm)

private lemma arithDef_eq {α : Type} {f g : (α → ℕ) → ℕ}
    (hf : ArithFun f) (hg : ArithFun g) : ArithDef (fun v => f v = g v) :=
  hf.ofPred_eq hg

private lemma arithDef_ne {α : Type} {f g : (α → ℕ) → ℕ}
    (hf : ArithFun f) (hg : ArithFun g) : ArithDef (fun v => f v ≠ g v) :=
  arithDef_not (arithDef_eq hf hg)

private lemma arithDef_exists {α : Type} {P : (α → ℕ) → ℕ → Prop}
    (h : ArithDef (fun w : Option α → ℕ => P (w ∘ some) (w none))) :
    ArithDef (fun v : α → ℕ => ∃ x : ℕ, P v x) := by
  let e : Option α → α ⊕ Unit := fun o => match o with
    | none => Sum.inr ()
    | some a => Sum.inl a
  have hS : ArithDef (fun w : α ⊕ Unit → ℕ => P (w ∘ Sum.inl) (w (Sum.inr ()))) := by
    refine arithDef_congr (h.preimage_comp e) (fun w => ?_)
    rfl
  have hex := Set.Definable.exists_of_finite (β := Unit) hS
  refine arithDef_congr hex (fun v => ?_)
  constructor
  · rintro ⟨u, hu⟩
    exact ⟨u (), hu⟩
  · rintro ⟨x, hx⟩
    exact ⟨fun _ => x, hx⟩

private lemma arithDef_forall {α : Type} {P : (α → ℕ) → ℕ → Prop}
    (h : ArithDef (fun w : Option α → ℕ => P (w ∘ some) (w none))) :
    ArithDef (fun v : α → ℕ => ∀ x : ℕ, P v x) := by
  let e : Option α → α ⊕ Unit := fun o => match o with
    | none => Sum.inr ()
    | some a => Sum.inl a
  have hS : ArithDef (fun w : α ⊕ Unit → ℕ => P (w ∘ Sum.inl) (w (Sum.inr ()))) := by
    refine arithDef_congr (h.preimage_comp e) (fun w => ?_)
    rfl
  have hall := Set.Definable.forall_of_finite (β := Unit) hS
  refine arithDef_congr hall (fun v => ?_)
  constructor
  · intro hv x
    exact hv (fun _ => x)
  · intro hv u
    exact hv (u ())

private lemma arithFun_preimage_comp {α β : Type} (g : α → β) {F : (α → ℕ) → ℕ}
    (hF : ArithFun F) : ArithFun (fun v : β → ℕ => F (v ∘ g)) := by
  let g' : Option α → Option β := Option.map g
  show (∅ : Set ℕ).Definable arith (Function.tupleGraph (fun v : β → ℕ => F (v ∘ g)))
  have hpre : (∅ : Set ℕ).Definable arith ((fun w : Option β → ℕ => w ∘ g') ⁻¹' Function.tupleGraph F) :=
    hF.preimage_comp g'
  refine arithDef_congr hpre (fun w => ?_)
  rfl

private lemma arithFun_lift {α : Type} {F : (α → ℕ) → ℕ}
    (hF : ArithFun F) : ArithFun (fun w : Option α → ℕ => F (w ∘ some)) :=
  arithFun_preimage_comp some hF

private lemma arithDef_lift {α : Type} {P : (α → ℕ) → Prop}
    (hP : ArithDef P) : ArithDef (fun w : Option α → ℕ => P (w ∘ some)) :=
  hP.preimage_comp some

private lemma arithDef_of_fun_graph {α : Type} {F : (α → ℕ) → ℕ}
    (h : ArithDef (fun w : Option α → ℕ => F (w ∘ some) = w none)) : ArithFun F :=
  h

private lemma arithDef_comp2 {α : Type} {R : ℕ → ℕ → Prop}
    (hR : ArithDef (fun v : Fin 2 → ℕ => R (v 0) (v 1)))
    {f g : (α → ℕ) → ℕ} (hf : ArithFun f) (hg : ArithFun g) :
    ArithDef (fun v => R (f v) (g v)) := by
  have hmap : (∅ : Set ℕ).DefinableMap arith (fun v => ![f v, g v]) := by
    intro i; fin_cases i
    · exact hf
    · exact hg
  exact arithDef_congr (hR.preimage_map hmap) (fun _ => Iff.rfl)

private lemma arithDef_comp3 {α : Type} {R : ℕ → ℕ → ℕ → Prop}
    (hR : ArithDef (fun v : Fin 3 → ℕ => R (v 0) (v 1) (v 2)))
    {f₀ f₁ f₂ : (α → ℕ) → ℕ} (h₀ : ArithFun f₀) (h₁ : ArithFun f₁) (h₂ : ArithFun f₂) :
    ArithDef (fun v => R (f₀ v) (f₁ v) (f₂ v)) := by
  have hmap : (∅ : Set ℕ).DefinableMap arith (fun v => ![f₀ v, f₁ v, f₂ v]) := by
    intro i; fin_cases i <;> assumption
  exact arithDef_congr (hR.preimage_map hmap) (fun _ => Iff.rfl)

private lemma arithDef_comp4 {α : Type} {R : ℕ → ℕ → ℕ → ℕ → Prop}
    (hR : ArithDef (fun v : Fin 4 → ℕ => R (v 0) (v 1) (v 2) (v 3)))
    {f₀ f₁ f₂ f₃ : (α → ℕ) → ℕ}
    (h₀ : ArithFun f₀) (h₁ : ArithFun f₁) (h₂ : ArithFun f₂) (h₃ : ArithFun f₃) :
    ArithDef (fun v => R (f₀ v) (f₁ v) (f₂ v) (f₃ v)) := by
  have hmap : (∅ : Set ℕ).DefinableMap arith (fun v => ![f₀ v, f₁ v, f₂ v, f₃ v]) := by
    intro i; fin_cases i <;> assumption
  exact arithDef_congr (hR.preimage_map hmap) (fun _ => Iff.rfl)

private lemma arithDef_comp6 {α : Type} {R : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → Prop}
    (hR : ArithDef (fun v : Fin 6 → ℕ => R (v 0) (v 1) (v 2) (v 3) (v 4) (v 5)))
    {f₀ f₁ f₂ f₃ f₄ f₅ : (α → ℕ) → ℕ}
    (h₀ : ArithFun f₀) (h₁ : ArithFun f₁) (h₂ : ArithFun f₂)
    (h₃ : ArithFun f₃) (h₄ : ArithFun f₄) (h₅ : ArithFun f₅) :
    ArithDef (fun v => R (f₀ v) (f₁ v) (f₂ v) (f₃ v) (f₄ v) (f₅ v)) := by
  have hmap : (∅ : Set ℕ).DefinableMap arith (fun v => ![f₀ v, f₁ v, f₂ v, f₃ v, f₄ v, f₅ v]) := by
    intro i; fin_cases i <;> assumption
  exact arithDef_congr (hR.preimage_map hmap) (fun _ => Iff.rfl)

private lemma arithDef_comp7 {α : Type} {R : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → Prop}
    (hR : ArithDef (fun v : Fin 7 → ℕ => R (v 0) (v 1) (v 2) (v 3) (v 4) (v 5) (v 6)))
    {f₀ f₁ f₂ f₃ f₄ f₅ f₆ : (α → ℕ) → ℕ}
    (h₀ : ArithFun f₀) (h₁ : ArithFun f₁) (h₂ : ArithFun f₂) (h₃ : ArithFun f₃)
    (h₄ : ArithFun f₄) (h₅ : ArithFun f₅) (h₆ : ArithFun f₆) :
    ArithDef (fun v => R (f₀ v) (f₁ v) (f₂ v) (f₃ v) (f₄ v) (f₅ v) (f₆ v)) := by
  have hmap : (∅ : Set ℕ).DefinableMap arith
      (fun v => ![f₀ v, f₁ v, f₂ v, f₃ v, f₄ v, f₅ v, f₆ v]) := by
    intro i; fin_cases i <;> assumption
  exact arithDef_congr (hR.preimage_map hmap) (fun _ => Iff.rfl)

private lemma arithFun_comp1 {α : Type} {G : ℕ → ℕ}
    (hG : ArithFun (fun v : Fin 1 → ℕ => G (v 0)))
    {f : (α → ℕ) → ℕ} (hf : ArithFun f) : ArithFun (fun v => G (f v)) := by
  have hmap : (∅ : Set ℕ).DefinableMap arith (fun v => ![f v]) := by
    intro i; fin_cases i; exact hf
  exact arithFun_congr (Set.DefinableFun.comp hmap hG) (fun _ => rfl)

private lemma arithFun_comp2 {α : Type} {G : ℕ → ℕ → ℕ}
    (hG : ArithFun (fun v : Fin 2 → ℕ => G (v 0) (v 1)))
    {f g : (α → ℕ) → ℕ} (hf : ArithFun f) (hg : ArithFun g) :
    ArithFun (fun v => G (f v) (g v)) := by
  have hmap : (∅ : Set ℕ).DefinableMap arith (fun v => ![f v, g v]) := by
    intro i; fin_cases i
    · exact hf
    · exact hg
  exact arithFun_congr (Set.DefinableFun.comp hmap hG) (fun _ => rfl)

/-! Order, subtraction, division, modulus, pairing, Gödel β, powers of 2, and `testBit`. -/

private lemma arithDef_le {α : Type} {f g : (α → ℕ) → ℕ}
    (hf : ArithFun f) (hg : ArithFun g) : ArithDef (fun v => f v ≤ g v) := by
  refine arithDef_congr (arithDef_exists (P := fun v d => f v + d = g v) ?_) (fun v => ?_)
  · exact arithDef_eq (arithFun_add (arithFun_lift hf) (arithFun_proj none)) (arithFun_lift hg)
  · exact ⟨fun ⟨d, hd⟩ => Nat.le.intro hd, Nat.le.dest⟩

private lemma arithDef_lt {α : Type} {f g : (α → ℕ) → ℕ}
    (hf : ArithFun f) (hg : ArithFun g) : ArithDef (fun v => f v < g v) :=
  arithDef_le (arithFun_add hf arithFun_one) hg

private lemma arithFun_sub_base : ArithFun (fun v : Fin 2 → ℕ => v 0 - v 1) := by
  refine arithDef_of_fun_graph ?_
  refine arithDef_congr
    (arithDef_or
      (arithDef_and (arithDef_le (arithFun_proj (some 0)) (arithFun_proj (some 1)))
        (arithDef_eq (arithFun_proj none) arithFun_zero))
      (arithDef_and (arithDef_le (arithFun_proj (some 1)) (arithFun_proj (some 0)))
        (arithDef_eq (arithFun_add (arithFun_proj none) (arithFun_proj (some 1)))
          (arithFun_proj (some 0)))))
    (fun w => ?_)
  simp only [Function.comp_apply]
  omega

private lemma arithFun_sub {α : Type} {f g : (α → ℕ) → ℕ}
    (hf : ArithFun f) (hg : ArithFun g) : ArithFun (fun v => f v - g v) :=
  arithFun_comp2 arithFun_sub_base hf hg

private lemma arithFun_div_base : ArithFun (fun v : Fin 2 → ℕ => v 0 / v 1) := by
  refine arithDef_of_fun_graph ?_
  refine arithDef_congr
    (arithDef_or
      (arithDef_and (arithDef_eq (arithFun_proj (some 1)) arithFun_zero)
        (arithDef_eq (arithFun_proj none) arithFun_zero))
      (arithDef_and (arithDef_ne (arithFun_proj (some 1)) arithFun_zero)
        (arithDef_exists (P := fun w r => r < w (some 1) ∧ w (some 0) = w (some 1) * w none + r)
          (arithDef_and
            (arithDef_lt (arithFun_proj none) (arithFun_proj (some (some 1))))
            (arithDef_eq (arithFun_proj (some (some 0)))
              (arithFun_add (arithFun_mul (arithFun_proj (some (some 1)))
                (arithFun_proj (some none))) (arithFun_proj none)))))))
    (fun w => ?_)
  simp only [Function.comp_apply]
  by_cases h0 : w (some 1) = 0
  · simp [h0]; omega
  · constructor
    · rintro (⟨h, _⟩ | ⟨_, r, hr, heq⟩)
      · exact (h0 h).elim
      · have hpos : 0 < w (some 1) := Nat.pos_of_ne_zero h0
        have := congrArg (· / w (some 1)) heq
        rw [Nat.mul_add_div hpos, Nat.div_eq_of_lt hr, add_zero] at this
        exact this
    · intro hq
      right
      refine ⟨h0, w (some 0) % w (some 1), Nat.mod_lt _ (Nat.pos_of_ne_zero h0), ?_⟩
      rw [← hq]
      exact (Nat.div_add_mod (w (some 0)) (w (some 1))).symm

private lemma arithFun_div {α : Type} {f g : (α → ℕ) → ℕ}
    (hf : ArithFun f) (hg : ArithFun g) : ArithFun (fun v => f v / g v) :=
  arithFun_comp2 arithFun_div_base hf hg

private lemma arithFun_mod_base : ArithFun (fun v : Fin 2 → ℕ => v 0 % v 1) := by
  refine arithDef_of_fun_graph ?_
  refine arithDef_congr
    (arithDef_or
      (arithDef_and (arithDef_eq (arithFun_proj (some 1)) arithFun_zero)
        (arithDef_eq (arithFun_proj none) (arithFun_proj (some 0))))
      (arithDef_and (arithDef_ne (arithFun_proj (some 1)) arithFun_zero)
        (arithDef_and (arithDef_lt (arithFun_proj none) (arithFun_proj (some 1)))
          (arithDef_exists (P := fun w q => w (some 0) = w (some 1) * q + w none)
            (arithDef_eq (arithFun_proj (some (some 0)))
              (arithFun_add (arithFun_mul (arithFun_proj (some (some 1))) (arithFun_proj none))
                (arithFun_proj (some none))))))))
    (fun w => ?_)
  simp only [Function.comp_apply]
  by_cases h0 : w (some 1) = 0
  · simp [h0]; omega
  · constructor
    · rintro (⟨h, _⟩ | ⟨_, hr, q, heq⟩)
      · exact (h0 h).elim
      · have := congrArg (· % w (some 1)) heq
        rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hr] at this
        exact this
    · intro hr
      right
      refine ⟨h0, ?_, w (some 0) / w (some 1), ?_⟩
      · rw [← hr]; exact Nat.mod_lt _ (Nat.pos_of_ne_zero h0)
      · rw [← hr]; exact (Nat.div_add_mod (w (some 0)) (w (some 1))).symm

private lemma arithFun_mod {α : Type} {f g : (α → ℕ) → ℕ}
    (hf : ArithFun f) (hg : ArithFun g) : ArithFun (fun v => f v % g v) :=
  arithFun_comp2 arithFun_mod_base hf hg

private lemma arithFun_pair_base : ArithFun (fun v : Fin 2 → ℕ => Nat.pair (v 0) (v 1)) := by
  have hite : ArithFun (fun v : Fin 2 → ℕ =>
      if v 0 < v 1 then v 1 * v 1 + v 0 else v 0 * v 0 + v 0 + v 1) :=
    Set.DefinableFun.ite
      (arithDef_lt (arithFun_proj 0) (arithFun_proj 1))
      (arithFun_add (arithFun_mul (arithFun_proj 1) (arithFun_proj 1)) (arithFun_proj 0))
      (arithFun_add (arithFun_add (arithFun_mul (arithFun_proj 0) (arithFun_proj 0))
        (arithFun_proj 0)) (arithFun_proj 1))
  exact arithFun_congr hite (fun v => by simp [Nat.pair])

private lemma arithFun_pair {α : Type} {f g : (α → ℕ) → ℕ}
    (hf : ArithFun f) (hg : ArithFun g) : ArithFun (fun v => Nat.pair (f v) (g v)) :=
  arithFun_comp2 arithFun_pair_base hf hg

private lemma arithFun_unpair1_base : ArithFun (fun v : Fin 1 → ℕ => (Nat.unpair (v 0)).1) := by
  refine arithDef_of_fun_graph ?_
  refine arithDef_congr
    (arithDef_exists (P := fun w z => Nat.pair (w none) z = w (some 0))
      (arithDef_eq (arithFun_pair (arithFun_proj (some none)) (arithFun_proj none))
        (arithFun_proj (some (some 0)))))
    (fun w => ?_)
  simp only [Function.comp_apply]
  constructor
  · rintro ⟨z, hz⟩
    rw [← hz, Nat.unpair_pair]
  · intro h
    refine ⟨(Nat.unpair (w (some 0))).2, ?_⟩
    rw [← h, Nat.pair_unpair]

private lemma arithFun_unpair2_base : ArithFun (fun v : Fin 1 → ℕ => (Nat.unpair (v 0)).2) := by
  refine arithDef_of_fun_graph ?_
  refine arithDef_congr
    (arithDef_exists (P := fun w z => Nat.pair z (w none) = w (some 0))
      (arithDef_eq (arithFun_pair (arithFun_proj none) (arithFun_proj (some none)))
        (arithFun_proj (some (some 0)))))
    (fun w => ?_)
  simp only [Function.comp_apply]
  constructor
  · rintro ⟨z, hz⟩
    rw [← hz, Nat.unpair_pair]
  · intro h
    refine ⟨(Nat.unpair (w (some 0))).1, ?_⟩
    rw [← h, Nat.pair_unpair]

private lemma arithFun_unpair1 {α : Type} {f : (α → ℕ) → ℕ}
    (hf : ArithFun f) : ArithFun (fun v => (Nat.unpair (f v)).1) :=
  arithFun_comp1 (G := fun n => (Nat.unpair n).1) arithFun_unpair1_base hf

private lemma arithFun_unpair2 {α : Type} {f : (α → ℕ) → ℕ}
    (hf : ArithFun f) : ArithFun (fun v => (Nat.unpair (f v)).2) :=
  arithFun_comp1 (G := fun n => (Nat.unpair n).2) arithFun_unpair2_base hf

private lemma arithFun_beta {α : Type} {f g : (α → ℕ) → ℕ}
    (hf : ArithFun f) (hg : ArithFun g) : ArithFun (fun v => Nat.beta (f v) (g v)) := by
  refine arithFun_congr
    (arithFun_mod (arithFun_unpair1 hf)
      (arithFun_add (arithFun_mul (arithFun_add hg arithFun_one) (arithFun_unpair2 hf))
        arithFun_one))
    (fun _ => rfl)

private lemma exists_beta_of_fun (m : ℕ) (f : ℕ → ℕ) :
    ∃ s : ℕ, ∀ i, i < m → Nat.beta s i = f i := by
  let l : List ℕ := List.ofFn (fun i : Fin m => f i.val)
  refine ⟨Nat.unbeta l, fun i hi => ?_⟩
  have h := Nat.beta_unbeta_coe l ⟨i, by rw [List.length_ofFn]; exact hi⟩
  simpa [l] using h

private lemma arithFun_pow2_base : ArithFun (fun v : Fin 1 → ℕ => 2 ^ v 0) := by
  refine arithDef_of_fun_graph ?_
  refine arithDef_congr
    (arithDef_exists (P := fun w s =>
      Nat.beta s 0 = 1 ∧
      (∀ i, i < w (some 0) → Nat.beta s (i + 1) = 2 * Nat.beta s i) ∧
      Nat.beta s (w (some 0)) = w none)
      (arithDef_and
        (arithDef_eq (arithFun_beta (arithFun_proj none) arithFun_zero) arithFun_one)
        (arithDef_and
          (arithDef_forall (P := fun w i =>
            i < w (some (some 0)) →
              Nat.beta (w none) (i + 1) = 2 * Nat.beta (w none) i)
            (arithDef_imp
              (arithDef_lt (arithFun_proj none) (arithFun_proj (some (some (some 0)))))
              (arithDef_eq
                (arithFun_beta (arithFun_proj (some none))
                  (arithFun_add (arithFun_proj none) arithFun_one))
                (arithFun_mul (arithFun_const 2)
                  (arithFun_beta (arithFun_proj (some none)) (arithFun_proj none))))))
          (arithDef_eq (arithFun_beta (arithFun_proj none) (arithFun_proj (some (some 0))))
            (arithFun_proj (some none))))))
    (fun w => ?_)
  simp only [Function.comp_apply]
  constructor
  · rintro ⟨s, h0, hstep, hend⟩
    have hpow : ∀ k, k ≤ w (some 0) → Nat.beta s k = 2 ^ k := by
      intro k hk
      induction k with
      | zero => simpa using h0
      | succ k ih =>
        rw [hstep k (by omega), ih (by omega), pow_succ']
    rw [← hend, hpow (w (some 0)) le_rfl]
  · intro heq
    obtain ⟨s, hs⟩ := exists_beta_of_fun (w (some 0) + 1) (fun i => 2 ^ i)
    refine ⟨s, ?_, ?_, ?_⟩
    · simpa using hs 0 (Nat.zero_lt_succ _)
    · intro i hi
      rw [hs (i + 1) (by omega), hs i (by omega), pow_succ']
    · rw [hs (w (some 0)) (Nat.lt_succ_self _), heq]

private lemma arithFun_pow2 {α : Type} {f : (α → ℕ) → ℕ}
    (hf : ArithFun f) : ArithFun (fun v => 2 ^ f v) :=
  arithFun_comp1 (G := fun n => 2 ^ n) arithFun_pow2_base hf

private lemma arithDef_testBit {α : Type} {f g : (α → ℕ) → ℕ}
    (hf : ArithFun f) (hg : ArithFun g) :
    ArithDef (fun v => (f v).testBit (g v) = true) := by
  refine arithDef_congr
    (arithDef_eq (arithFun_mod (arithFun_div hf (arithFun_pow2 hg)) (arithFun_const 2))
      arithFun_one)
    (fun v => ?_)
  rw [Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.and_comm, Nat.and_one_is_mod]
  have hlt : (f v / 2 ^ g v) % 2 < 2 := Nat.mod_lt _ (by decide)
  cases h : (f v / 2 ^ g v) % 2 with
  | zero => simp
  | succ k =>
    have hk : k = 0 := by omega
    subst hk
    simp

/-!
## Part 2: Every `Nat.Partrec` function has an arithmetically definable graph
-/

private lemma arithDef_partrec {f : ℕ →. ℕ} (hf : Nat.Partrec f) :
    ArithDef (fun v : Fin 2 → ℕ => v 1 ∈ f (v 0)) := by
  induction hf with
  | zero =>
    refine arithDef_congr (arithDef_eq (arithFun_proj 1) arithFun_zero) (fun v => ?_)
    change v 1 = 0 ↔ v 1 ∈ Part.some 0
    rw [Part.mem_some_iff, eq_comm]
  | succ =>
    refine arithDef_congr
      (arithDef_eq (arithFun_proj 1) (arithFun_add (arithFun_proj 0) arithFun_one))
      (fun v => ?_)
    simp [eq_comm]
  | left =>
    refine arithDef_congr
      (arithDef_eq (arithFun_proj 1) (arithFun_unpair1 (arithFun_proj 0)))
      (fun v => ?_)
    simp [eq_comm]
  | right =>
    refine arithDef_congr
      (arithDef_eq (arithFun_proj 1) (arithFun_unpair2 (arithFun_proj 0)))
      (fun v => ?_)
    simp [eq_comm]
  | @pair f g _ _ ihf ihg =>
    refine arithDef_congr
      (arithDef_exists (P := fun v y₁ => ∃ y₂,
        y₁ ∈ f (v 0) ∧ y₂ ∈ g (v 0) ∧ v 1 = Nat.pair y₁ y₂)
        (arithDef_exists (P := fun w y₂ =>
          w none ∈ f (w (some 0)) ∧ y₂ ∈ g (w (some 0)) ∧ w (some 1) = Nat.pair (w none) y₂)
          (arithDef_and
            (arithDef_comp2 (R := fun x y => y ∈ f x) ihf
              (arithFun_proj (some (some 0))) (arithFun_proj (some none)))
            (arithDef_and
              (arithDef_comp2 (R := fun x y => y ∈ g x) ihg
                (arithFun_proj (some (some 0))) (arithFun_proj none))
              (arithDef_eq (arithFun_proj (some (some 1)))
                (arithFun_pair (arithFun_proj (some none)) (arithFun_proj none)))))))
      (fun v => ?_)
    simp [Seq.seq, Part.mem_bind_iff, Part.mem_map_iff, eq_comm]
  | @comp f g _ _ ihf ihg =>
    refine arithDef_congr
      (arithDef_exists (P := fun v z => z ∈ g (v 0) ∧ v 1 ∈ f z)
        (arithDef_and
          (arithDef_comp2 (R := fun x y => y ∈ g x) ihg
            (arithFun_proj (some 0)) (arithFun_proj none))
          (arithDef_comp2 (R := fun x y => y ∈ f x) ihf
            (arithFun_proj none) (arithFun_proj (some 1)))))
      (fun v => ?_)
    change (∃ z, z ∈ g (v 0) ∧ v 1 ∈ f z) ↔ v 1 ∈ (g (v 0)).bind f
    exact Part.mem_bind_iff.symm
  | @prec f g _ _ ihf ihg =>
    let step (a n : ℕ) : Part ℕ :=
      n.rec (f a) (fun y IH => IH.bind fun i => g (Nat.pair a (Nat.pair y i)))
    have hstep_iff : ∀ a n y, y ∈ step a n ↔
        ∃ s, Nat.beta s 0 ∈ f a ∧
          (∀ k, k < n → Nat.beta s (k + 1) ∈ g (Nat.pair a (Nat.pair k (Nat.beta s k)))) ∧
          Nat.beta s n = y := by
      intro a n
      induction n with
      | zero =>
        intro y
        constructor
        · intro hy
          obtain ⟨s, hs⟩ := exists_beta_of_fun 1 (fun _ => y)
          refine ⟨s, ?_, fun k hk => by omega, hs 0 (by omega)⟩
          rw [hs 0 (by omega)]
          exact hy
        · rintro ⟨s, h0, _, hend⟩
          simpa [step, hend] using h0
      | succ n ih =>
        intro y
        change y ∈ (step a n).bind (fun i => g (Nat.pair a (Nat.pair n i))) ↔ _
        rw [Part.mem_bind_iff]
        constructor
        · rintro ⟨i, hi, hy⟩
          obtain ⟨s, h0, hrec, hend⟩ := (ih i).mp hi
          obtain ⟨s', hs'⟩ := exists_beta_of_fun (n + 2)
            (fun k => if k ≤ n then Nat.beta s k else y)
          refine ⟨s', ?_, ?_, ?_⟩
          · simpa [hs' 0 (by omega)] using h0
          · intro k hk
            rw [hs' k (by omega), hs' (k + 1) (by omega), if_pos (by omega : k ≤ n)]
            by_cases hlt : k < n
            · rw [if_pos (by omega : k + 1 ≤ n)]
              exact hrec k hlt
            · have hkn : k = n := by omega
              subst hkn
              rw [if_neg (by omega : ¬ k + 1 ≤ k), hend]
              exact hy
          · rw [hs' (n + 1) (by omega), if_neg (by omega : ¬ n + 1 ≤ n)]
        · rintro ⟨s, h0, hrec, hend⟩
          refine ⟨Nat.beta s n,
            (ih (Nat.beta s n)).mpr ⟨s, h0, fun k hk => hrec k (by omega), rfl⟩, ?_⟩
          rw [← hend]
          exact hrec n (Nat.lt_succ_self n)
    refine arithDef_congr
      (arithDef_exists (P := fun v s =>
        Nat.beta s 0 ∈ f (Nat.unpair (v 0)).1 ∧
        (∀ k, k < (Nat.unpair (v 0)).2 →
          Nat.beta s (k + 1) ∈ g (Nat.pair (Nat.unpair (v 0)).1 (Nat.pair k (Nat.beta s k)))) ∧
        Nat.beta s (Nat.unpair (v 0)).2 = v 1)
        (arithDef_and
          (arithDef_comp2 (R := fun x y => y ∈ f x) ihf
            (arithFun_unpair1 (arithFun_proj (some 0)))
            (arithFun_beta (arithFun_proj none) arithFun_zero))
          (arithDef_and
            (arithDef_forall (P := fun w k =>
              k < (Nat.unpair (w (some 0))).2 →
                Nat.beta (w none) (k + 1) ∈
                  g (Nat.pair (Nat.unpair (w (some 0))).1 (Nat.pair k (Nat.beta (w none) k))))
              (arithDef_imp
                (arithDef_lt (arithFun_proj none)
                  (arithFun_unpair2 (arithFun_proj (some (some 0)))))
                (arithDef_comp2 (R := fun x y => y ∈ g x) ihg
                  (arithFun_pair (arithFun_unpair1 (arithFun_proj (some (some 0))))
                    (arithFun_pair (arithFun_proj none)
                      (arithFun_beta (arithFun_proj (some none)) (arithFun_proj none))))
                  (arithFun_beta (arithFun_proj (some none))
                    (arithFun_add (arithFun_proj none) arithFun_one)))))
            (arithDef_eq
              (arithFun_beta (arithFun_proj none) (arithFun_unpair2 (arithFun_proj (some 0))))
              (arithFun_proj (some 1))))))
      (fun v => ?_)
    exact (hstep_iff (Nat.unpair (v 0)).1 (Nat.unpair (v 0)).2 (v 1)).symm
  | @rfind f _ ihf =>
    refine arithDef_congr
      (arithDef_and
        (arithDef_comp2 (R := fun x y => y ∈ f x) ihf
          (arithFun_pair (arithFun_proj 0) (arithFun_proj 1)) arithFun_zero)
        (arithDef_forall (P := fun v m => m < v 1 → ∃ u, u ≠ 0 ∧ u ∈ f (Nat.pair (v 0) m))
          (arithDef_imp
            (arithDef_lt (arithFun_proj none) (arithFun_proj (some 1)))
            (arithDef_exists (P := fun w u => u ≠ 0 ∧ u ∈ f (Nat.pair (w (some 0)) (w none)))
              (arithDef_and
                (arithDef_ne (arithFun_proj none) arithFun_zero)
                (arithDef_comp2 (R := fun x y => y ∈ f x) ihf
                  (arithFun_pair (arithFun_proj (some (some 0))) (arithFun_proj (some none)))
                  (arithFun_proj none)))))))
      (fun v => ?_)
    change (0 ∈ f (Nat.pair (v 0) (v 1)) ∧
        ∀ m, m < v 1 → ∃ u, u ≠ 0 ∧ u ∈ f (Nat.pair (v 0) m)) ↔
      v 1 ∈ Nat.rfind (fun n => Part.map (fun m => decide (m = 0)) (f (Nat.pair (v 0) n)))
    have hrf := Nat.mem_rfind
      (p := fun n => Part.map (fun m => decide (m = 0)) (f (Nat.pair (v 0) n))) (n := v 1)
    rw [hrf]
    constructor
    · rintro ⟨h0, hlt⟩
      refine ⟨?_, fun {m} hm => ?_⟩
      · rw [Part.mem_map_iff]
        exact ⟨0, h0, by decide⟩
      · obtain ⟨u, hu0, hu⟩ := hlt m hm
        rw [Part.mem_map_iff]
        exact ⟨u, hu, by simp [hu0]⟩
    · rintro ⟨h0, hlt⟩
      rw [Part.mem_map_iff] at h0
      obtain ⟨u, hu, hu0⟩ := h0
      have hu_eq : u = 0 := by simpa using hu0
      subst hu_eq
      refine ⟨hu, fun m hm => ?_⟩
      have htm := hlt hm
      rw [Part.mem_map_iff] at htm
      obtain ⟨w, hw, hw0⟩ := htm
      exact ⟨w, by simpa using hw0, hw⟩

/-!
## Part 3: Encoding lists, finite sets, complexes, subdivisions, and contiguity in arithmetic
-/

private def inList (x l : ℕ) : Prop :=
  ∃ s k, Nat.beta s 0 = l ∧
    (∀ i, i < k → Nat.beta s i ≠ 0 ∧ Nat.beta s (i + 1) = (Nat.unpair (Nat.beta s i - 1)).2) ∧
    Nat.beta s k ≠ 0 ∧ (Nat.unpair (Nat.beta s k - 1)).1 = x

private lemma inList_iff_mem {α : Type*} [Encodable α] (a : α) (l : List α) :
    inList (Encodable.encode a) (Encodable.encode l) ↔ a ∈ l := by
  induction l with
  | nil =>
    constructor
    · rintro ⟨s, k, h0, hstep, hkne, _⟩
      exfalso
      cases k with
      | zero =>
        rw [h0] at hkne
        exact hkne rfl
      | succ k' =>
        have h00 : Nat.beta s 0 = 0 := h0
        exact (hstep 0 (Nat.zero_lt_succ k')).1 h00
    · simp
  | cons b bs ih =>
    have henc : Encodable.encode (b :: bs) =
        Nat.pair (Encodable.encode b) (Encodable.encode bs) + 1 := rfl
    constructor
    · rintro ⟨s, k, h0, hstep, hkne, hx⟩
      cases k with
      | zero =>
        rw [h0, henc, Nat.add_sub_cancel, Nat.unpair_pair] at hx
        exact List.mem_cons.mpr (Or.inl (Encodable.encode_injective hx.symm))
      | succ k' =>
        have h1 : Nat.beta s 1 = Encodable.encode bs := by
          have := (hstep 0 (Nat.zero_lt_succ k')).2
          rw [h0, henc, Nat.add_sub_cancel, Nat.unpair_pair] at this
          exact this
        obtain ⟨s', hs'⟩ := exists_beta_of_fun (k' + 1) (fun i => Nat.beta s (i + 1))
        have hmem : inList (Encodable.encode a) (Encodable.encode bs) := by
          refine ⟨s', k', ?_, ?_, ?_, ?_⟩
          · rw [hs' 0 (by omega)]; exact h1
          · intro i hi
            rw [hs' i (by omega), hs' (i + 1) (by omega)]
            exact hstep (i + 1) (by omega)
          · rw [hs' k' (by omega)]; exact hkne
          · rw [hs' k' (by omega)]; exact hx
        exact List.mem_cons.mpr (Or.inr (ih.mp hmem))
    · intro hmem
      rcases List.mem_cons.mp hmem with rfl | hmem
      · obtain ⟨s, hs⟩ := exists_beta_of_fun 1 (fun _ => Encodable.encode (a :: bs))
        refine ⟨s, 0, hs 0 (by omega), fun i hi => by omega, ?_, ?_⟩
        · rw [hs 0 (by omega), henc]; exact Nat.succ_ne_zero _
        · rw [hs 0 (by omega), henc, Nat.add_sub_cancel, Nat.unpair_pair]
      · obtain ⟨s, k, h0, hstep, hkne, hx⟩ := ih.mpr hmem
        obtain ⟨s', hs'⟩ := exists_beta_of_fun (k + 2)
          (fun i => match i with | 0 => Encodable.encode (b :: bs) | j + 1 => Nat.beta s j)
        refine ⟨s', k + 1, hs' 0 (by omega), ?_, ?_, ?_⟩
        · intro i hi
          rw [hs' i (by omega), hs' (i + 1) (by omega)]
          cases i with
          | zero =>
            dsimp only
            rw [h0, henc]
            exact ⟨Nat.succ_ne_zero _, by rw [Nat.add_sub_cancel, Nat.unpair_pair]⟩
          | succ j =>
            exact hstep j (by omega)
        · rw [hs' (k + 1) (by omega)]; exact hkne
        · rw [hs' (k + 1) (by omega)]; exact hx

private lemma arithDef_inList_base : ArithDef (fun v : Fin 2 → ℕ => inList (v 0) (v 1)) := by
  unfold inList
  refine arithDef_exists (P := fun v s => ∃ k,
    Nat.beta s 0 = v 1 ∧
    (∀ i, i < k → Nat.beta s i ≠ 0 ∧ Nat.beta s (i + 1) = (Nat.unpair (Nat.beta s i - 1)).2) ∧
    Nat.beta s k ≠ 0 ∧ (Nat.unpair (Nat.beta s k - 1)).1 = v 0) ?_
  refine arithDef_exists ?_
  refine arithDef_and
    (arithDef_eq (arithFun_beta (arithFun_proj (some none)) arithFun_zero)
      (arithFun_proj (some (some 1))))
    (arithDef_and
      (arithDef_forall
        (arithDef_imp
          (arithDef_lt (arithFun_proj none) (arithFun_proj (some none)))
          (arithDef_and
            (arithDef_ne (arithFun_beta (arithFun_proj (some (some none))) (arithFun_proj none))
              arithFun_zero)
            (arithDef_eq
              (arithFun_beta (arithFun_proj (some (some none)))
                (arithFun_add (arithFun_proj none) arithFun_one))
              (arithFun_unpair2
                (arithFun_sub
                  (arithFun_beta (arithFun_proj (some (some none))) (arithFun_proj none))
                  arithFun_one))))))
      (arithDef_and
        (arithDef_ne
          (arithFun_beta (arithFun_proj (some none)) (arithFun_proj none)) arithFun_zero)
        (arithDef_eq
          (arithFun_unpair1
            (arithFun_sub
              (arithFun_beta (arithFun_proj (some none)) (arithFun_proj none)) arithFun_one))
          (arithFun_proj (some (some 0))))))

private lemma arithDef_inList {α : Type} {f g : (α → ℕ) → ℕ}
    (hf : ArithFun f) (hg : ArithFun g) : ArithDef (fun v => inList (f v) (g v)) :=
  arithDef_comp2 arithDef_inList_base hf hg

/-! Simplicial complex codes and their arithmetic definability. -/

private def IsVertexCode (u k : ℕ) : Prop :=
  ∃ σ, k.testBit σ = true ∧ σ.testBit u = true

private def IsSdCode (k' k : ℕ) : Prop :=
  ∀ τ, k'.testBit τ = true ↔
    τ ≠ 0 ∧
    (∀ σ, τ.testBit σ = true → k.testBit σ = true) ∧
    (∀ σ₁ σ₂, τ.testBit σ₁ = true → τ.testBit σ₂ = true →
      (∀ v, σ₁.testBit v = true → σ₂.testBit v = true) ∨
      (∀ v, σ₂.testBit v = true → σ₁.testBit v = true))

private def IsSdIterCode (r k k' : ℕ) : Prop :=
  ∃ s, Nat.beta s 0 = k ∧ Nat.beta s r = k' ∧
    ∀ i, i < r → IsSdCode (Nat.beta s (i + 1)) (Nat.beta s i)

private def IsSimpMapCode (f a b : ℕ) : Prop :=
  (∀ u, IsVertexCode u a →
    ∃ v, IsVertexCode v b ∧ f.testBit (Nat.pair u v) = true ∧
      ∀ v', f.testBit (Nat.pair u v') = true → v' = v) ∧
  (∀ σ, a.testBit σ = true →
    ∃ τ, b.testBit τ = true ∧
      ∀ u, σ.testBit u = true → ∀ v, f.testBit (Nat.pair u v) = true → τ.testBit v = true)

private def IsSdMapCode (f' f a b : ℕ) : Prop :=
  IsSimpMapCode f a b ∧
  ∀ σ, a.testBit σ = true →
    ∃ τ, b.testBit τ = true ∧
      f'.testBit (Nat.pair σ τ) = true ∧
      (∀ τ', f'.testBit (Nat.pair σ τ') = true → τ' = τ) ∧
      (∀ w, τ.testBit w = true ↔ ∃ u, σ.testBit u = true ∧ f.testBit (Nat.pair u w) = true)

private def IsSdMapIterCode (r f f' a b a' b' : ℕ) : Prop :=
  ∃ sf sa sb,
    Nat.beta sf 0 = f ∧ Nat.beta sf r = f' ∧
    Nat.beta sa 0 = a ∧ Nat.beta sa r = a' ∧
    Nat.beta sb 0 = b ∧ Nat.beta sb r = b' ∧
    ∀ i, i < r →
      IsSdCode (Nat.beta sa (i + 1)) (Nat.beta sa i) ∧
      IsSdCode (Nat.beta sb (i + 1)) (Nat.beta sb i) ∧
      IsSdMapCode (Nat.beta sf (i + 1)) (Nat.beta sf i) (Nat.beta sa i) (Nat.beta sb i)

private def IsCompMapCode (h g f a b c : ℕ) : Prop :=
  IsSimpMapCode f a b ∧ IsSimpMapCode g b c ∧ IsSimpMapCode h a c ∧
  ∀ u v w, IsVertexCode u a →
    f.testBit (Nat.pair u v) = true → g.testBit (Nat.pair v w) = true →
    h.testBit (Nat.pair u w) = true

private def IsMinVert (c v : ℕ) : Prop :=
  (c = 0 ∧ v = 0) ∨ (c.testBit v = true ∧ ∀ u, u < v → ¬ c.testBit u = true)

private def IsMinVertIter (r u v : ℕ) : Prop :=
  ∃ s, Nat.beta s 0 = u ∧ Nat.beta s r = v ∧
    ∀ i, i < r → IsMinVert (Nat.beta s i) (Nat.beta s (i + 1))

private def IsIotaMapCode (r f a b : ℕ) : Prop :=
  IsSimpMapCode f a b ∧
  ∀ u v, IsVertexCode u a → f.testBit (Nat.pair u v) = true → IsMinVertIter r u v

private def IsContiguousCode (f₁ f₂ a b : ℕ) : Prop :=
  ∀ σ, a.testBit σ = true →
    ∃ τ, b.testBit τ = true ∧
      ∀ u, σ.testBit u = true →
        (∀ v, f₁.testBit (Nat.pair u v) = true → τ.testBit v = true) ∧
        (∀ v, f₂.testBit (Nat.pair u v) = true → τ.testBit v = true)

private def IsContigChainCode (f₀ f₁ a b : ℕ) : Prop :=
  ∃ s N, Nat.beta s 0 = f₀ ∧ Nat.beta s N = f₁ ∧
    (∀ i, i ≤ N → IsSimpMapCode (Nat.beta s i) a b) ∧
    (∀ i, i < N → IsContiguousCode (Nat.beta s i) (Nat.beta s (i + 1)) a b)

private def SimplicialHECode (k l : ℕ) : Prop :=
  (k = 0 ∧ l = 0) ∨
  (k ≠ 0 ∧ l ≠ 0 ∧
    ∃ u : Fin 22 → ℕ,
      let a := u 0; let b := u 1; let c := u 2; let d := u 3
      let ka := u 4; let lb := u 5; let kab := u 6; let lba := u 7
      let kabc := u 8; let lbad := u 9
      let φ := u 10; let ψ := u 11; let φ_b := u 12; let ψ_a := u 13
      let gf := u 14; let fg := u 15
      let ι_kc := u 16; let ι_ld := u 17; let ι_kabc := u 18; let ι_lbad := u 19
      let gf_c := u 20; let fg_d := u 21
      IsSdIterCode a k ka ∧
      IsSdIterCode b l lb ∧
      IsSdMapIterCode b φ φ_b ka l kab lb ∧
      IsSdMapIterCode a ψ ψ_a lb k lba ka ∧
      IsCompMapCode gf ψ φ_b kab lb k ∧
      IsCompMapCode fg φ ψ_a lba ka l ∧
      IsSdIterCode c kab kabc ∧
      IsSdIterCode d lba lbad ∧
      IsIotaMapCode c ι_kc kabc kab ∧
      IsIotaMapCode d ι_ld lbad lba ∧
      IsIotaMapCode (a + b + c) ι_kabc kabc k ∧
      IsIotaMapCode (a + b + d) ι_lbad lbad l ∧
      IsCompMapCode gf_c gf ι_kc kabc kab k ∧
      IsCompMapCode fg_d fg ι_ld lbad lba l ∧
      IsContigChainCode gf_c ι_kabc kabc k ∧
      IsContigChainCode fg_d ι_lbad lbad l)

private lemma arithDef_isVertexCode_base :
    ArithDef (fun v : Fin 2 → ℕ => IsVertexCode (v 0) (v 1)) := by
  unfold IsVertexCode
  exact arithDef_exists
    (arithDef_and
      (arithDef_testBit (arithFun_proj (some 1)) (arithFun_proj none))
      (arithDef_testBit (arithFun_proj none) (arithFun_proj (some 0))))

private lemma arithDef_isSdCode_base :
    ArithDef (fun v : Fin 2 → ℕ => IsSdCode (v 0) (v 1)) := by
  unfold IsSdCode
  refine arithDef_forall (arithDef_iff
    (arithDef_testBit (arithFun_proj (some 0)) (arithFun_proj none))
    (arithDef_and (arithDef_ne (arithFun_proj none) arithFun_zero)
      (arithDef_and
        (arithDef_forall (arithDef_imp
          (arithDef_testBit (arithFun_proj (some none)) (arithFun_proj none))
          (arithDef_testBit (arithFun_proj (some (some 1))) (arithFun_proj none))))
        (arithDef_forall (arithDef_forall (arithDef_imp
          (arithDef_testBit (arithFun_proj (some (some none))) (arithFun_proj (some none)))
          (arithDef_imp
            (arithDef_testBit (arithFun_proj (some (some none))) (arithFun_proj none))
            (arithDef_or
              (arithDef_forall (arithDef_imp
                (arithDef_testBit (arithFun_proj (some (some none))) (arithFun_proj none))
                (arithDef_testBit (arithFun_proj (some none)) (arithFun_proj none))))
              (arithDef_forall (arithDef_imp
                (arithDef_testBit (arithFun_proj (some none)) (arithFun_proj none))
                (arithDef_testBit (arithFun_proj (some (some none))) (arithFun_proj none))))))))))))

private lemma arithDef_isSdIterCode_base :
    ArithDef (fun v : Fin 3 → ℕ => IsSdIterCode (v 0) (v 1) (v 2)) := by
  unfold IsSdIterCode
  exact arithDef_exists (arithDef_and
    (arithDef_eq (arithFun_beta (arithFun_proj none) arithFun_zero) (arithFun_proj (some 1)))
    (arithDef_and
      (arithDef_eq (arithFun_beta (arithFun_proj none) (arithFun_proj (some 0)))
        (arithFun_proj (some 2)))
      (arithDef_forall (arithDef_imp
        (arithDef_lt (arithFun_proj none) (arithFun_proj (some (some 0))))
        (arithDef_comp2 arithDef_isSdCode_base
          (arithFun_beta (arithFun_proj (some none))
            (arithFun_add (arithFun_proj none) arithFun_one))
          (arithFun_beta (arithFun_proj (some none)) (arithFun_proj none)))))))

private lemma arithDef_isSimpMapCode_base :
    ArithDef (fun v : Fin 3 → ℕ => IsSimpMapCode (v 0) (v 1) (v 2)) := by
  unfold IsSimpMapCode
  refine arithDef_and
    (arithDef_forall (arithDef_imp
      (arithDef_comp2 arithDef_isVertexCode_base (arithFun_proj none) (arithFun_proj (some 1)))
      (arithDef_exists (arithDef_and
        (arithDef_comp2 arithDef_isVertexCode_base (arithFun_proj none)
          (arithFun_proj (some (some 2))))
        (arithDef_and
          (arithDef_testBit (arithFun_proj (some (some 0)))
            (arithFun_pair (arithFun_proj (some none)) (arithFun_proj none)))
          (arithDef_forall (arithDef_imp
            (arithDef_testBit (arithFun_proj (some (some (some 0))))
              (arithFun_pair (arithFun_proj (some (some none))) (arithFun_proj none)))
            (arithDef_eq (arithFun_proj none) (arithFun_proj (some none))))))))))
    (arithDef_forall (arithDef_imp
      (arithDef_testBit (arithFun_proj (some 1)) (arithFun_proj none))
      (arithDef_exists (arithDef_and
        (arithDef_testBit (arithFun_proj (some (some 2))) (arithFun_proj none))
        (arithDef_forall (arithDef_imp
          (arithDef_testBit (arithFun_proj (some (some none))) (arithFun_proj none))
          (arithDef_forall (arithDef_imp
            (arithDef_testBit (arithFun_proj (some (some (some (some 0)))))
              (arithFun_pair (arithFun_proj (some none)) (arithFun_proj none)))
            (arithDef_testBit (arithFun_proj (some (some none))) (arithFun_proj none))))))))))

private lemma arithDef_isSdMapCode_base :
    ArithDef (fun v : Fin 4 → ℕ => IsSdMapCode (v 0) (v 1) (v 2) (v 3)) := by
  unfold IsSdMapCode
  refine arithDef_and
    (arithDef_comp3 arithDef_isSimpMapCode_base
      (arithFun_proj 1) (arithFun_proj 2) (arithFun_proj 3))
    (arithDef_forall (arithDef_imp
      (arithDef_testBit (arithFun_proj (some 2)) (arithFun_proj none))
      (arithDef_exists (arithDef_and
        (arithDef_testBit (arithFun_proj (some (some 3))) (arithFun_proj none))
        (arithDef_and
          (arithDef_testBit (arithFun_proj (some (some 0)))
            (arithFun_pair (arithFun_proj (some none)) (arithFun_proj none)))
          (arithDef_and
            (arithDef_forall (arithDef_imp
              (arithDef_testBit (arithFun_proj (some (some (some 0))))
                (arithFun_pair (arithFun_proj (some (some none))) (arithFun_proj none)))
              (arithDef_eq (arithFun_proj none) (arithFun_proj (some none)))))
            (arithDef_forall (arithDef_iff
              (arithDef_testBit (arithFun_proj (some none)) (arithFun_proj none))
              (arithDef_exists (arithDef_and
                (arithDef_testBit (arithFun_proj (some (some (some none)))) (arithFun_proj none))
                (arithDef_testBit (arithFun_proj (some (some (some (some 1)))))
                  (arithFun_pair (arithFun_proj none) (arithFun_proj (some none))))))))))))))

private lemma arithDef_isSdMapIterCode_base :
    ArithDef (fun v : Fin 7 → ℕ =>
      IsSdMapIterCode (v 0) (v 1) (v 2) (v 3) (v 4) (v 5) (v 6)) := by
  unfold IsSdMapIterCode
  refine arithDef_exists (arithDef_exists (arithDef_exists ?_))
  refine arithDef_and
    (arithDef_eq (arithFun_beta (arithFun_proj (some (some none))) arithFun_zero)
      (arithFun_proj (some (some (some 1)))))
    (arithDef_and
      (arithDef_eq (arithFun_beta (arithFun_proj (some (some none)))
        (arithFun_proj (some (some (some 0)))))
        (arithFun_proj (some (some (some 2)))))
      (arithDef_and
        (arithDef_eq (arithFun_beta (arithFun_proj (some none)) arithFun_zero)
          (arithFun_proj (some (some (some 3)))))
        (arithDef_and
          (arithDef_eq (arithFun_beta (arithFun_proj (some none))
            (arithFun_proj (some (some (some 0)))))
            (arithFun_proj (some (some (some 5)))))
          (arithDef_and
            (arithDef_eq (arithFun_beta (arithFun_proj none) arithFun_zero)
              (arithFun_proj (some (some (some 4)))))
            (arithDef_and
              (arithDef_eq (arithFun_beta (arithFun_proj none)
                (arithFun_proj (some (some (some 0)))))
                (arithFun_proj (some (some (some 6)))))
              (arithDef_forall (arithDef_imp
                (arithDef_lt (arithFun_proj none)
                  (arithFun_proj (some (some (some (some 0))))))
                (arithDef_and
                  (arithDef_comp2 arithDef_isSdCode_base
                    (arithFun_beta (arithFun_proj (some (some none)))
                      (arithFun_add (arithFun_proj none) arithFun_one))
                    (arithFun_beta (arithFun_proj (some (some none))) (arithFun_proj none)))
                  (arithDef_and
                    (arithDef_comp2 arithDef_isSdCode_base
                      (arithFun_beta (arithFun_proj (some none))
                        (arithFun_add (arithFun_proj none) arithFun_one))
                      (arithFun_beta (arithFun_proj (some none)) (arithFun_proj none)))
                    (arithDef_comp4 arithDef_isSdMapCode_base
                      (arithFun_beta (arithFun_proj (some (some (some none))))
                        (arithFun_add (arithFun_proj none) arithFun_one))
                      (arithFun_beta (arithFun_proj (some (some (some none)))) (arithFun_proj none))
                      (arithFun_beta (arithFun_proj (some (some none))) (arithFun_proj none))
                      (arithFun_beta (arithFun_proj (some none)) (arithFun_proj none))))))))))))

private lemma arithDef_isCompMapCode_base :
    ArithDef (fun v : Fin 6 → ℕ =>
      IsCompMapCode (v 0) (v 1) (v 2) (v 3) (v 4) (v 5)) := by
  unfold IsCompMapCode
  refine arithDef_and
    (arithDef_comp3 arithDef_isSimpMapCode_base
      (arithFun_proj 2) (arithFun_proj 3) (arithFun_proj 4))
    (arithDef_and
      (arithDef_comp3 arithDef_isSimpMapCode_base
        (arithFun_proj 1) (arithFun_proj 4) (arithFun_proj 5))
      (arithDef_and
        (arithDef_comp3 arithDef_isSimpMapCode_base
          (arithFun_proj 0) (arithFun_proj 3) (arithFun_proj 5))
        (arithDef_forall (arithDef_forall (arithDef_forall (arithDef_imp
          (arithDef_comp2 arithDef_isVertexCode_base
            (arithFun_proj (some (some none))) (arithFun_proj (some (some (some 3)))))
          (arithDef_imp
            (arithDef_testBit (arithFun_proj (some (some (some 2))))
              (arithFun_pair (arithFun_proj (some (some none))) (arithFun_proj (some none))))
            (arithDef_imp
              (arithDef_testBit (arithFun_proj (some (some (some 1))))
                (arithFun_pair (arithFun_proj (some none)) (arithFun_proj none)))
              (arithDef_testBit (arithFun_proj (some (some (some 0))))
                (arithFun_pair (arithFun_proj (some (some none))) (arithFun_proj none)))))))))))

private lemma arithDef_isMinVert_base :
    ArithDef (fun v : Fin 2 → ℕ => IsMinVert (v 0) (v 1)) := by
  unfold IsMinVert
  exact arithDef_or
    (arithDef_and (arithDef_eq (arithFun_proj 0) arithFun_zero)
      (arithDef_eq (arithFun_proj 1) arithFun_zero))
    (arithDef_and (arithDef_testBit (arithFun_proj 0) (arithFun_proj 1))
      (arithDef_forall (arithDef_imp
        (arithDef_lt (arithFun_proj none) (arithFun_proj (some 1)))
        (arithDef_not (arithDef_testBit (arithFun_proj (some 0)) (arithFun_proj none))))))

private lemma arithDef_isMinVertIter_base :
    ArithDef (fun v : Fin 3 → ℕ => IsMinVertIter (v 0) (v 1) (v 2)) := by
  unfold IsMinVertIter
  exact arithDef_exists (arithDef_and
    (arithDef_eq (arithFun_beta (arithFun_proj none) arithFun_zero) (arithFun_proj (some 1)))
    (arithDef_and
      (arithDef_eq (arithFun_beta (arithFun_proj none) (arithFun_proj (some 0)))
        (arithFun_proj (some 2)))
      (arithDef_forall (arithDef_imp
        (arithDef_lt (arithFun_proj none) (arithFun_proj (some (some 0))))
        (arithDef_comp2 arithDef_isMinVert_base
          (arithFun_beta (arithFun_proj (some none)) (arithFun_proj none))
          (arithFun_beta (arithFun_proj (some none))
            (arithFun_add (arithFun_proj none) arithFun_one)))))))

private lemma arithDef_isIotaMapCode_base :
    ArithDef (fun v : Fin 4 → ℕ => IsIotaMapCode (v 0) (v 1) (v 2) (v 3)) := by
  unfold IsIotaMapCode
  exact arithDef_and
    (arithDef_comp3 arithDef_isSimpMapCode_base
      (arithFun_proj 1) (arithFun_proj 2) (arithFun_proj 3))
    (arithDef_forall (arithDef_forall (arithDef_imp
      (arithDef_comp2 arithDef_isVertexCode_base
        (arithFun_proj (some none)) (arithFun_proj (some (some 2))))
      (arithDef_imp
        (arithDef_testBit (arithFun_proj (some (some 1)))
          (arithFun_pair (arithFun_proj (some none)) (arithFun_proj none)))
        (arithDef_comp3 arithDef_isMinVertIter_base
          (arithFun_proj (some (some 0)))
          (arithFun_proj (some none)) (arithFun_proj none))))))

private lemma arithDef_isContiguousCode_base :
    ArithDef (fun v : Fin 4 → ℕ => IsContiguousCode (v 0) (v 1) (v 2) (v 3)) := by
  unfold IsContiguousCode
  exact arithDef_forall (arithDef_imp
    (arithDef_testBit (arithFun_proj (some 2)) (arithFun_proj none))
    (arithDef_exists (arithDef_and
      (arithDef_testBit (arithFun_proj (some (some 3))) (arithFun_proj none))
      (arithDef_forall (arithDef_imp
        (arithDef_testBit (arithFun_proj (some (some none))) (arithFun_proj none))
        (arithDef_and
          (arithDef_forall (arithDef_imp
            (arithDef_testBit (arithFun_proj (some (some (some (some 0)))))
              (arithFun_pair (arithFun_proj (some none)) (arithFun_proj none)))
            (arithDef_testBit (arithFun_proj (some (some none))) (arithFun_proj none))))
          (arithDef_forall (arithDef_imp
            (arithDef_testBit (arithFun_proj (some (some (some (some 1)))))
              (arithFun_pair (arithFun_proj (some none)) (arithFun_proj none)))
            (arithDef_testBit (arithFun_proj (some (some none))) (arithFun_proj none))))))))))

private lemma arithDef_isContigChainCode_base :
    ArithDef (fun v : Fin 4 → ℕ => IsContigChainCode (v 0) (v 1) (v 2) (v 3)) := by
  unfold IsContigChainCode
  exact arithDef_exists (arithDef_exists (arithDef_and
    (arithDef_eq (arithFun_beta (arithFun_proj (some none)) arithFun_zero)
      (arithFun_proj (some (some 0))))
    (arithDef_and
      (arithDef_eq (arithFun_beta (arithFun_proj (some none)) (arithFun_proj none))
        (arithFun_proj (some (some 1))))
      (arithDef_and
        (arithDef_forall (arithDef_imp
          (arithDef_le (arithFun_proj none) (arithFun_proj (some none)))
          (arithDef_comp3 arithDef_isSimpMapCode_base
            (arithFun_beta (arithFun_proj (some (some none))) (arithFun_proj none))
            (arithFun_proj (some (some (some 2)))) (arithFun_proj (some (some (some 3)))))))
        (arithDef_forall (arithDef_imp
          (arithDef_lt (arithFun_proj none) (arithFun_proj (some none)))
          (arithDef_comp4 arithDef_isContiguousCode_base
            (arithFun_beta (arithFun_proj (some (some none))) (arithFun_proj none))
            (arithFun_beta (arithFun_proj (some (some none)))
              (arithFun_add (arithFun_proj none) arithFun_one))
            (arithFun_proj (some (some (some 2)))) (arithFun_proj (some (some (some 3)))))))))))

private lemma arithDef_simplicialHECode :
    ArithDef (fun v : Fin 2 → ℕ => SimplicialHECode (v 0) (v 1)) := by
  unfold SimplicialHECode
  refine arithDef_or
    (arithDef_and (arithDef_eq (arithFun_proj 0) arithFun_zero)
      (arithDef_eq (arithFun_proj 1) arithFun_zero))
    (arithDef_and (arithDef_ne (arithFun_proj 0) arithFun_zero)
      (arithDef_and (arithDef_ne (arithFun_proj 1) arithFun_zero) ?_))
  have hbody : ArithDef (fun w : Fin 2 ⊕ Fin 22 → ℕ =>
      let k := w (Sum.inl 0); let l := w (Sum.inl 1)
      let a := w (Sum.inr 0); let b := w (Sum.inr 1); let c := w (Sum.inr 2); let d := w (Sum.inr 3)
      let ka := w (Sum.inr 4); let lb := w (Sum.inr 5); let kab := w (Sum.inr 6); let lba := w (Sum.inr 7)
      let kabc := w (Sum.inr 8); let lbad := w (Sum.inr 9)
      let φ := w (Sum.inr 10); let ψ := w (Sum.inr 11); let φ_b := w (Sum.inr 12); let ψ_a := w (Sum.inr 13)
      let gf := w (Sum.inr 14); let fg := w (Sum.inr 15)
      let ι_kc := w (Sum.inr 16); let ι_ld := w (Sum.inr 17); let ι_kabc := w (Sum.inr 18); let ι_lbad := w (Sum.inr 19)
      let gf_c := w (Sum.inr 20); let fg_d := w (Sum.inr 21)
      IsSdIterCode a k ka ∧
      IsSdIterCode b l lb ∧
      IsSdMapIterCode b φ φ_b ka l kab lb ∧
      IsSdMapIterCode a ψ ψ_a lb k lba ka ∧
      IsCompMapCode gf ψ φ_b kab lb k ∧
      IsCompMapCode fg φ ψ_a lba ka l ∧
      IsSdIterCode c kab kabc ∧
      IsSdIterCode d lba lbad ∧
      IsIotaMapCode c ι_kc kabc kab ∧
      IsIotaMapCode d ι_ld lbad lba ∧
      IsIotaMapCode (a + b + c) ι_kabc kabc k ∧
      IsIotaMapCode (a + b + d) ι_lbad lbad l ∧
      IsCompMapCode gf_c gf ι_kc kabc kab k ∧
      IsCompMapCode fg_d fg ι_ld lbad lba l ∧
      IsContigChainCode gf_c ι_kabc kabc k ∧
      IsContigChainCode fg_d ι_lbad lbad l) := by
    refine arithDef_and (arithDef_comp3 arithDef_isSdIterCode_base
      (arithFun_proj (Sum.inr 0)) (arithFun_proj (Sum.inl 0)) (arithFun_proj (Sum.inr 4))) ?_
    refine arithDef_and (arithDef_comp3 arithDef_isSdIterCode_base
      (arithFun_proj (Sum.inr 1)) (arithFun_proj (Sum.inl 1)) (arithFun_proj (Sum.inr 5))) ?_
    refine arithDef_and (arithDef_comp7 arithDef_isSdMapIterCode_base
      (arithFun_proj (Sum.inr 1)) (arithFun_proj (Sum.inr 10)) (arithFun_proj (Sum.inr 12))
      (arithFun_proj (Sum.inr 4)) (arithFun_proj (Sum.inl 1))
      (arithFun_proj (Sum.inr 6)) (arithFun_proj (Sum.inr 5))) ?_
    refine arithDef_and (arithDef_comp7 arithDef_isSdMapIterCode_base
      (arithFun_proj (Sum.inr 0)) (arithFun_proj (Sum.inr 11)) (arithFun_proj (Sum.inr 13))
      (arithFun_proj (Sum.inr 5)) (arithFun_proj (Sum.inl 0))
      (arithFun_proj (Sum.inr 7)) (arithFun_proj (Sum.inr 4))) ?_
    refine arithDef_and (arithDef_comp6 arithDef_isCompMapCode_base
      (arithFun_proj (Sum.inr 14)) (arithFun_proj (Sum.inr 11)) (arithFun_proj (Sum.inr 12))
      (arithFun_proj (Sum.inr 6)) (arithFun_proj (Sum.inr 5)) (arithFun_proj (Sum.inl 0))) ?_
    refine arithDef_and (arithDef_comp6 arithDef_isCompMapCode_base
      (arithFun_proj (Sum.inr 15)) (arithFun_proj (Sum.inr 10)) (arithFun_proj (Sum.inr 13))
      (arithFun_proj (Sum.inr 7)) (arithFun_proj (Sum.inr 4)) (arithFun_proj (Sum.inl 1))) ?_
    refine arithDef_and (arithDef_comp3 arithDef_isSdIterCode_base
      (arithFun_proj (Sum.inr 2)) (arithFun_proj (Sum.inr 6)) (arithFun_proj (Sum.inr 8))) ?_
    refine arithDef_and (arithDef_comp3 arithDef_isSdIterCode_base
      (arithFun_proj (Sum.inr 3)) (arithFun_proj (Sum.inr 7)) (arithFun_proj (Sum.inr 9))) ?_
    refine arithDef_and (arithDef_comp4 arithDef_isIotaMapCode_base
      (arithFun_proj (Sum.inr 2)) (arithFun_proj (Sum.inr 16))
      (arithFun_proj (Sum.inr 8)) (arithFun_proj (Sum.inr 6))) ?_
    refine arithDef_and (arithDef_comp4 arithDef_isIotaMapCode_base
      (arithFun_proj (Sum.inr 3)) (arithFun_proj (Sum.inr 17))
      (arithFun_proj (Sum.inr 9)) (arithFun_proj (Sum.inr 7))) ?_
    refine arithDef_and (arithDef_comp4 arithDef_isIotaMapCode_base
      (arithFun_add (arithFun_add (arithFun_proj (Sum.inr 0)) (arithFun_proj (Sum.inr 1)))
        (arithFun_proj (Sum.inr 2)))
      (arithFun_proj (Sum.inr 18))
      (arithFun_proj (Sum.inr 8)) (arithFun_proj (Sum.inl 0))) ?_
    refine arithDef_and (arithDef_comp4 arithDef_isIotaMapCode_base
      (arithFun_add (arithFun_add (arithFun_proj (Sum.inr 0)) (arithFun_proj (Sum.inr 1)))
        (arithFun_proj (Sum.inr 3)))
      (arithFun_proj (Sum.inr 19))
      (arithFun_proj (Sum.inr 9)) (arithFun_proj (Sum.inl 1))) ?_
    refine arithDef_and (arithDef_comp6 arithDef_isCompMapCode_base
      (arithFun_proj (Sum.inr 20)) (arithFun_proj (Sum.inr 14)) (arithFun_proj (Sum.inr 16))
      (arithFun_proj (Sum.inr 8)) (arithFun_proj (Sum.inr 6)) (arithFun_proj (Sum.inl 0))) ?_
    refine arithDef_and (arithDef_comp6 arithDef_isCompMapCode_base
      (arithFun_proj (Sum.inr 21)) (arithFun_proj (Sum.inr 15)) (arithFun_proj (Sum.inr 17))
      (arithFun_proj (Sum.inr 9)) (arithFun_proj (Sum.inr 7)) (arithFun_proj (Sum.inl 1))) ?_
    refine arithDef_and (arithDef_comp4 arithDef_isContigChainCode_base
      (arithFun_proj (Sum.inr 20)) (arithFun_proj (Sum.inr 18))
      (arithFun_proj (Sum.inr 8)) (arithFun_proj (Sum.inl 0))) ?_
    exact arithDef_comp4 arithDef_isContigChainCode_base
      (arithFun_proj (Sum.inr 21)) (arithFun_proj (Sum.inr 19))
      (arithFun_proj (Sum.inr 9)) (arithFun_proj (Sum.inl 1))
  exact Set.Definable.exists_of_finite (β := Fin 22) hbody

/-!
## Part 4: Bitmask coding of finite sets and simplicial complexes
-/

private def finsetCode (s : Finset ℕ) : ℕ := ∑ i ∈ s, 2 ^ i

private lemma testBit_eq_mod_two (n k : ℕ) : n.testBit k = decide ((n / 2 ^ k) % 2 = 1) := by
  rw [Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.and_comm, Nat.and_one_is_mod]
  have hlt : (n / 2 ^ k) % 2 < 2 := Nat.mod_lt _ (by decide)
  cases h : (n / 2 ^ k) % 2 with
  | zero => simp
  | succ m =>
    have hm : m = 0 := by omega
    subst hm
    simp

private lemma testBit_add_two_pow {n a : ℕ} (ha : n.testBit a = false) (i : ℕ) :
    (2 ^ a + n).testBit i = (decide (a = i) || n.testBit i) := by
  rw [testBit_eq_mod_two] at ha
  rw [testBit_eq_mod_two, testBit_eq_mod_two]
  have ha0 : (n / 2 ^ a) % 2 = 0 := by
    have hlt : (n / 2 ^ a) % 2 < 2 := Nat.mod_lt _ (by decide)
    have : (n / 2 ^ a) % 2 ≠ 1 := by simpa using ha
    omega
  rcases lt_trichotomy i a with hilt | rfl | higt
  · have hpow : 2 ^ a = 2 ^ i * 2 ^ (a - i) := by rw [← pow_add]; congr 1; omega
    have hpos : 0 < 2 ^ i := by positivity
    have hdiv : (2 ^ a + n) / 2 ^ i = 2 ^ (a - i) + n / 2 ^ i := by
      rw [hpow, Nat.mul_add_div hpos]
    have heven : 2 ∣ 2 ^ (a - i) := dvd_pow_self 2 (by omega)
    rcases heven with ⟨q, hq⟩
    rw [hdiv, hq, Nat.mul_add_mod]
    simp [Nat.ne_of_gt hilt]
  · have hpos : 0 < 2 ^ i := by positivity
    have hdiv : (2 ^ i + n) / 2 ^ i = 1 + n / 2 ^ i := by
      have : 2 ^ i + n = 2 ^ i * 1 + n := by ring
      rw [this, Nat.mul_add_div hpos]
    rw [hdiv, Nat.add_mod, ha0]
    simp
  · have hrem : n % 2 ^ a < 2 ^ a := Nat.mod_lt _ (by positivity)
    have hq : n / 2 ^ a = 2 * ((n / 2 ^ a) / 2) := by omega
    set q := (n / 2 ^ a) / 2
    have hn : n = n % 2 ^ a + 2 ^ (a + 1) * q := by
      have hdm := Nat.div_add_mod n (2 ^ a)
      rw [hq] at hdm
      have hmul : 2 ^ a * (2 * q) = 2 ^ (a + 1) * q := by rw [pow_succ]; ring
      omega
    have hstep : 2 ^ a + n = (2 ^ a + n % 2 ^ a) + 2 ^ (a + 1) * q := by omega
    have hpow : 2 ^ i = 2 ^ (a + 1) * 2 ^ (i - (a + 1)) := by rw [← pow_add]; congr 1; omega
    have hlt1 : 2 ^ a + n % 2 ^ a < 2 ^ (a + 1) := by rw [pow_succ]; omega
    have hlt2 : 2 ^ a + n % 2 ^ a < 2 ^ i :=
      lt_of_lt_of_le hlt1 (Nat.pow_le_pow_right (by decide) (by omega))
    have hlt3 : n % 2 ^ a < 2 ^ i := lt_trans hrem (Nat.pow_lt_pow_right (by decide) higt)
    have hdiv1 : (2 ^ a + n) / 2 ^ i = q / 2 ^ (i - (a + 1)) := by
      rw [hstep, add_comm, hpow, ← Nat.div_div_eq_div_mul,
        Nat.mul_add_div (by positivity : 0 < 2 ^ (a + 1)), Nat.div_eq_of_lt hlt1, add_zero]
    have hdiv2 : n / 2 ^ i = q / 2 ^ (i - (a + 1)) := by
      conv_lhs => rw [hn]
      rw [add_comm, hpow, ← Nat.div_div_eq_div_mul,
        Nat.mul_add_div (by positivity : 0 < 2 ^ (a + 1)),
        Nat.div_eq_of_lt (lt_of_lt_of_le hrem (Nat.le_of_lt (by rw [pow_succ]; omega))), add_zero]
    rw [hdiv1, hdiv2]
    simp [Nat.ne_of_lt higt]

private lemma testBit_finsetCode (s : Finset ℕ) (i : ℕ) :
    (finsetCode s).testBit i = decide (i ∈ s) := by
  classical
  revert i
  induction s using Finset.induction_on with
  | empty => intro i; simp [finsetCode]
  | insert a s ha ih =>
    intro i
    rw [finsetCode, Finset.sum_insert ha]
    have hfalse : (finsetCode s).testBit a = false := by
      rw [ih a]; simpa using ha
    change (2 ^ a + finsetCode s).testBit i = decide (i ∈ insert a s)
    rw [testBit_add_two_pow hfalse i, ih i]
    by_cases hia : i = a
    · subst hia; simp
    · have hai : a ≠ i := Ne.symm hia
      simp [hia, hai]

private lemma finsetCode_injective : Function.Injective finsetCode := by
  intro s t h
  ext i
  have hi := congrArg (fun n => n.testBit i) h
  simpa [testBit_finsetCode] using hi

private def codeToFinset (n : ℕ) : Finset ℕ :=
  (Finset.range n).filter (fun i => n.testBit i)

private lemma mem_codeToFinset {n i : ℕ} : i ∈ codeToFinset n ↔ n.testBit i = true := by
  simp only [codeToFinset, Finset.mem_filter, Finset.mem_range, and_iff_right_iff_imp]
  intro h
  have hle : 2 ^ i ≤ n := Nat.ge_two_pow_of_testBit h
  exact lt_of_lt_of_le Nat.lt_two_pow_self hle

private lemma finsetCode_codeToFinset (n : ℕ) : finsetCode (codeToFinset n) = n := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [testBit_finsetCode]
  cases h : n.testBit i with
  | true => simp [mem_codeToFinset, h]
  | false => simp [mem_codeToFinset, h]

private lemma codeToFinset_finsetCode (s : Finset ℕ) : codeToFinset (finsetCode s) = s := by
  ext i
  simp [mem_codeToFinset, testBit_finsetCode]

private lemma codeToFinset_zero : codeToFinset 0 = ∅ := by
  ext i; simp [mem_codeToFinset]

private lemma finsetCode_eq_zero_iff (s : Finset ℕ) : finsetCode s = 0 ↔ s = ∅ := by
  constructor
  · intro h
    have := congrArg codeToFinset h
    rwa [codeToFinset_finsetCode, codeToFinset_zero] at this
  · rintro rfl; simp [finsetCode]

private def complexCode (K : Finset (Finset ℕ)) : ℕ :=
  finsetCode (K.image finsetCode)

private lemma testBit_complexCode (K : Finset (Finset ℕ)) (c : ℕ) :
    (complexCode K).testBit c = true ↔ codeToFinset c ∈ K := by
  rw [complexCode, testBit_finsetCode]
  simp only [decide_eq_true_eq, Finset.mem_image]
  constructor
  · rintro ⟨σ, hσ, rfl⟩
    rwa [codeToFinset_finsetCode]
  · intro h
    exact ⟨codeToFinset c, h, finsetCode_codeToFinset c⟩

private lemma testBit_complexCode_finsetCode (K : Finset (Finset ℕ)) (σ : Finset ℕ) :
    (complexCode K).testBit (finsetCode σ) = true ↔ σ ∈ K := by
  rw [testBit_complexCode, codeToFinset_finsetCode]

private lemma complexCode_eq_zero_iff (K : Finset (Finset ℕ)) :
    complexCode K = 0 ↔ K = ∅ := by
  rw [complexCode, finsetCode_eq_zero_iff, Finset.image_eq_empty]

private def verts (K : Finset (Finset ℕ)) : Finset ℕ := K.biUnion id

private lemma mem_verts {K : Finset (Finset ℕ)} {u : ℕ} :
    u ∈ verts K ↔ ∃ σ ∈ K, u ∈ σ := by
  simp [verts]

private lemma isVertexCode_iff (K : Finset (Finset ℕ)) (u : ℕ) :
    IsVertexCode u (complexCode K) ↔ u ∈ verts K := by
  rw [IsVertexCode, mem_verts]
  constructor
  · rintro ⟨c, hc, hu⟩
    exact ⟨codeToFinset c, (testBit_complexCode K c).mp hc, mem_codeToFinset.mpr hu⟩
  · rintro ⟨σ, hσ, hu⟩
    exact ⟨finsetCode σ, (testBit_complexCode_finsetCode K σ).mpr hσ,
      by simp [testBit_finsetCode, hu]⟩

/-!
## Part 5: Barycentric subdivision, realization homeomorphism, and diameter shrinkage
-/

private def IsChain (C : Finset (Finset ℕ)) : Prop :=
  ∀ a ∈ C, ∀ b ∈ C, a ⊆ b ∨ b ⊆ a

private lemma chain_exists_max {C : Finset (Finset ℕ)} (hC : IsChain C) (hne : C.Nonempty) :
    ∃ m ∈ C, ∀ a ∈ C, a ⊆ m := by
  classical
  induction C using Finset.induction_on with
  | empty => exact absurd hne (by simp)
  | insert x s hxs ih =>
    by_cases hs : s.Nonempty
    · have hCs : IsChain s := fun a ha b hb =>
        hC a (Finset.mem_insert_of_mem ha) b (Finset.mem_insert_of_mem hb)
      obtain ⟨m, hm, hmax⟩ := ih hCs hs
      rcases hC x (Finset.mem_insert_self x s) m (Finset.mem_insert_of_mem hm) with hxm | hmx
      · refine ⟨m, Finset.mem_insert_of_mem hm, fun a ha => ?_⟩
        rcases Finset.mem_insert.mp ha with rfl | has
        · exact hxm
        · exact hmax a has
      · refine ⟨x, Finset.mem_insert_self x s, fun a ha => ?_⟩
        rcases Finset.mem_insert.mp ha with rfl | has
        · exact Finset.Subset.rfl
        · exact (hmax a has).trans hmx
    · rw [Finset.not_nonempty_iff_eq_empty] at hs
      subst hs
      exact ⟨x, Finset.mem_singleton_self x, fun a ha => by rw [Finset.mem_singleton.mp ha]⟩

private noncomputable def sd (K : Finset (Finset ℕ)) : Finset (Finset ℕ) := by
  classical
  exact (K.powerset.filter (fun C => C.Nonempty ∧ IsChain C)).image (fun C => C.image finsetCode)

private lemma mem_sd {K : Finset (Finset ℕ)} {τ : Finset ℕ} :
    τ ∈ sd K ↔ ∃ C ⊆ K, C.Nonempty ∧ IsChain C ∧ C.image finsetCode = τ := by
  classical
  simp [sd, Finset.mem_powerset, and_assoc]

private lemma isSimplicialComplex_sd {K : Finset (Finset ℕ)} (_hK : IsSimplicialComplex K) :
    IsSimplicialComplex (sd K) := by
  intro τ hτ
  obtain ⟨C, hCK, hCne, hCch, rfl⟩ := mem_sd.mp hτ
  refine ⟨hCne.image _, fun τ' hτ' hτ'ne => ?_⟩
  let C' : Finset (Finset ℕ) := τ'.image codeToFinset
  have hC'sub : C' ⊆ C := by
    intro σ hσ
    obtain ⟨c, hc, rfl⟩ := Finset.mem_image.mp hσ
    obtain ⟨σ₀, hσ₀, rfl⟩ := Finset.mem_image.mp (hτ' hc)
    rwa [codeToFinset_finsetCode]
  have hC'eq : C'.image finsetCode = τ' := by
    ext c
    simp only [C', Finset.mem_image]
    constructor
    · rintro ⟨_, ⟨c', hc', rfl⟩, rfl⟩
      rwa [finsetCode_codeToFinset]
    · intro hc
      exact ⟨codeToFinset c, ⟨c, hc, rfl⟩, finsetCode_codeToFinset c⟩
  exact mem_sd.mpr ⟨C', hC'sub.trans hCK, hτ'ne.image _,
    fun a ha b hb => hCch a (hC'sub ha) b (hC'sub hb), hC'eq⟩

private lemma isSimplicialComplex_sd_iter {K : Finset (Finset ℕ)} (hK : IsSimplicialComplex K) :
    ∀ r : ℕ, IsSimplicialComplex (sd^[r] K)
  | 0 => hK
  | r + 1 => by
    rw [Function.iterate_succ_apply']
    exact isSimplicialComplex_sd (isSimplicialComplex_sd_iter hK r)

private lemma isSdCode_iff (K : Finset (Finset ℕ)) (k' : ℕ) :
    IsSdCode k' (complexCode K) ↔ k' = complexCode (sd K) := by
  constructor
  · intro h
    apply Nat.eq_of_testBit_eq
    intro c
    apply Bool.eq_iff_iff.mpr
    rw [h c, testBit_complexCode, mem_sd]
    constructor
    · rintro ⟨hcne, hsub, hch⟩
      let C : Finset (Finset ℕ) := (codeToFinset c).image codeToFinset
      refine ⟨C, ?_, ?_, ?_, ?_⟩
      · intro σ hσ
        obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hσ
        exact (testBit_complexCode K u).mp (hsub u (mem_codeToFinset.mp hu))
      · have hne : (codeToFinset c).Nonempty := by
          by_contra hempty
          rw [Finset.not_nonempty_iff_eq_empty] at hempty
          have := congrArg finsetCode hempty
          rw [finsetCode_codeToFinset, (finsetCode_eq_zero_iff ∅).mpr rfl] at this
          exact hcne this
        exact hne.image _
      · intro a ha b hb
        obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp ha
        obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hb
        rcases hch u v (mem_codeToFinset.mp hu) (mem_codeToFinset.mp hv) with huv | hvu
        · left; intro x hx; exact mem_codeToFinset.mpr (huv x (mem_codeToFinset.mp hx))
        · right; intro x hx; exact mem_codeToFinset.mpr (hvu x (mem_codeToFinset.mp hx))
      · ext u
        simp only [C, Finset.mem_image]
        constructor
        · rintro ⟨_, ⟨v, hv, rfl⟩, rfl⟩
          rwa [finsetCode_codeToFinset]
        · intro hu
          exact ⟨codeToFinset u, ⟨u, hu, rfl⟩, finsetCode_codeToFinset u⟩
    · rintro ⟨C, hCK, hCne, hCch, hCeq⟩
      refine ⟨?_, ?_, ?_⟩
      · intro hc0
        rw [hc0, codeToFinset_zero] at hCeq
        exact (hCne.image finsetCode).ne_empty hCeq
      · intro u hu
        have hu' : u ∈ C.image finsetCode := hCeq.symm ▸ (mem_codeToFinset.mpr hu)
        obtain ⟨σ, hσ, rfl⟩ := Finset.mem_image.mp hu'
        exact (testBit_complexCode_finsetCode K σ).mpr (hCK hσ)
      · intro u v hu hv
        have hu' : u ∈ C.image finsetCode := hCeq.symm ▸ (mem_codeToFinset.mpr hu)
        have hv' : v ∈ C.image finsetCode := hCeq.symm ▸ (mem_codeToFinset.mpr hv)
        obtain ⟨σ₁, hσ₁, rfl⟩ := Finset.mem_image.mp hu'
        obtain ⟨σ₂, hσ₂, rfl⟩ := Finset.mem_image.mp hv'
        rcases hCch σ₁ hσ₁ σ₂ hσ₂ with h12 | h21
        · left; intro x hx
          simp only [testBit_finsetCode, decide_eq_true_eq] at hx ⊢
          exact h12 hx
        · right; intro x hx
          simp only [testBit_finsetCode, decide_eq_true_eq] at hx ⊢
          exact h21 hx
  · rintro rfl c
    rw [testBit_complexCode, mem_sd]
    constructor
    · rintro ⟨C, hCK, hCne, hCch, hCeq⟩
      refine ⟨?_, ?_, ?_⟩
      · intro hc0
        rw [hc0, codeToFinset_zero] at hCeq
        exact (hCne.image finsetCode).ne_empty hCeq
      · intro u hu
        have hu' : u ∈ C.image finsetCode := hCeq.symm ▸ (mem_codeToFinset.mpr hu)
        obtain ⟨σ, hσ, rfl⟩ := Finset.mem_image.mp hu'
        exact (testBit_complexCode_finsetCode K σ).mpr (hCK hσ)
      · intro u v hu hv
        have hu' : u ∈ C.image finsetCode := hCeq.symm ▸ (mem_codeToFinset.mpr hu)
        have hv' : v ∈ C.image finsetCode := hCeq.symm ▸ (mem_codeToFinset.mpr hv)
        obtain ⟨σ₁, hσ₁, rfl⟩ := Finset.mem_image.mp hu'
        obtain ⟨σ₂, hσ₂, rfl⟩ := Finset.mem_image.mp hv'
        rcases hCch σ₁ hσ₁ σ₂ hσ₂ with h12 | h21
        · left; intro x hx
          simp only [testBit_finsetCode, decide_eq_true_eq] at hx ⊢
          exact h12 hx
        · right; intro x hx
          simp only [testBit_finsetCode, decide_eq_true_eq] at hx ⊢
          exact h21 hx
    · rintro ⟨hcne, hsub, hch⟩
      let C : Finset (Finset ℕ) := (codeToFinset c).image codeToFinset
      refine ⟨C, ?_, ?_, ?_, ?_⟩
      · intro σ hσ
        obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hσ
        exact (testBit_complexCode K u).mp (hsub u (mem_codeToFinset.mp hu))
      · have hne : (codeToFinset c).Nonempty := by
          by_contra hempty
          rw [Finset.not_nonempty_iff_eq_empty] at hempty
          have := congrArg finsetCode hempty
          rw [finsetCode_codeToFinset, (finsetCode_eq_zero_iff ∅).mpr rfl] at this
          exact hcne this
        exact hne.image _
      · intro a ha b hb
        obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp ha
        obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hb
        rcases hch u v (mem_codeToFinset.mp hu) (mem_codeToFinset.mp hv) with huv | hvu
        · left; intro x hx; exact mem_codeToFinset.mpr (huv x (mem_codeToFinset.mp hx))
        · right; intro x hx; exact mem_codeToFinset.mpr (hvu x (mem_codeToFinset.mp hx))
      · ext u
        simp only [C, Finset.mem_image]
        constructor
        · rintro ⟨_, ⟨v, hv, rfl⟩, rfl⟩
          rwa [finsetCode_codeToFinset]
        · intro hu
          exact ⟨codeToFinset u, ⟨u, hu, rfl⟩, finsetCode_codeToFinset u⟩

private lemma isSdIterCode_iff (r : ℕ) (K : Finset (Finset ℕ)) (k' : ℕ) :
    IsSdIterCode r (complexCode K) k' ↔ k' = complexCode (sd^[r] K) := by
  constructor
  · rintro ⟨s, h0, hr, hstep⟩
    have hiter : ∀ i, i ≤ r → Nat.beta s i = complexCode (sd^[i] K) := by
      intro i hi
      induction i with
      | zero => simpa using h0
      | succ i ih =>
        have hsd := hstep i (by omega)
        rw [ih (by omega)] at hsd
        rw [Function.iterate_succ_apply']
        exact (isSdCode_iff (sd^[i] K) _).mp hsd
    rw [← hr, hiter r le_rfl]
  · rintro rfl
    obtain ⟨s, hs⟩ := exists_beta_of_fun (r + 1) (fun i => complexCode (sd^[i] K))
    refine ⟨s, hs 0 (by omega), hs r (by omega), fun i hi => ?_⟩
    rw [hs (i + 1) (by omega), hs i (by omega), Function.iterate_succ_apply']
    exact (isSdCode_iff (sd^[i] K) _).mpr rfl

private lemma sd_card_le {K : Finset (Finset ℕ)} {d : ℕ}
    (hK : IsSimplicialComplex K) (hd : ∀ σ ∈ K, σ.card ≤ d) :
    ∀ τ ∈ sd K, τ.card ≤ d := by
  intro τ hτ
  obtain ⟨C, hCK, _, hCch, rfl⟩ := mem_sd.mp hτ
  have hinj : Set.InjOn Finset.card (C : Set (Finset ℕ)) := by
    intro a ha b hb hcard
    rcases hCch a ha b hb with hab | hba
    · exact Finset.eq_of_subset_of_card_le hab (le_of_eq hcard.symm)
    · exact (Finset.eq_of_subset_of_card_le hba (le_of_eq hcard)).symm
  have hsub : C.image Finset.card ⊆ Finset.Icc 1 d := by
    intro n hn
    obtain ⟨σ, hσ, rfl⟩ := Finset.mem_image.mp hn
    rw [Finset.mem_Icc]
    exact ⟨Finset.card_pos.mpr (hK σ (hCK hσ)).1, hd σ (hCK hσ)⟩
  calc (C.image finsetCode).card
      ≤ C.card := Finset.card_image_le
    _ = (C.image Finset.card).card := (Finset.card_image_of_injOn hinj).symm
    _ ≤ (Finset.Icc 1 d).card := Finset.card_le_card hsub
    _ = d := by simp

private lemma sd_iter_card_le {K : Finset (Finset ℕ)} {d : ℕ}
    (hK : IsSimplicialComplex K) (hd : ∀ σ ∈ K, σ.card ≤ d) :
    ∀ r : ℕ, ∀ τ ∈ sd^[r] K, τ.card ≤ d
  | 0 => hd
  | r + 1 => by
    rw [Function.iterate_succ_apply']
    exact sd_card_le (isSimplicialComplex_sd_iter hK r) (sd_iter_card_le hK hd r)

private lemma realization_isCompact (K : Finset (Finset ℕ)) : IsCompact (realization K) := by
  let box : Set (ℕ → ℝ) := Set.pi Set.univ (fun i => if i ∈ verts K then Set.Icc 0 1 else {0})
  have hbox : IsCompact box := isCompact_univ_pi fun i => by
    split_ifs
    · exact isCompact_Icc
    · exact isCompact_singleton
  have hsub : realization K ⊆ box := by
    intro x hx i _
    rcases hx with ⟨hnn, σ, hσ, hzero, hsum⟩
    dsimp only
    split_ifs with hi
    · refine ⟨hnn i, ?_⟩
      by_cases his : i ∈ σ
      · calc x i ≤ ∑ j ∈ σ, x j :=
            Finset.single_le_sum (fun j _ => hnn j) his
          _ = 1 := hsum
      · rw [hzero i his]; norm_num
    · have his : i ∉ σ := fun his => hi (mem_verts.mpr ⟨σ, hσ, his⟩)
      exact hzero i his
  have hclosed : IsClosed (realization K) := by
    have heq : realization K =
        ⋃ σ ∈ K, ((⋂ i : ℕ, {x : ℕ → ℝ | 0 ≤ x i}) ∩
          (⋂ i : ℕ, ⋂ (_ : i ∉ σ), {x : ℕ → ℝ | x i = 0}) ∩
          {x : ℕ → ℝ | ∑ i ∈ σ, x i = 1}) := by
      ext x
      simp only [realization, Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_inter_iff, Set.mem_iInter]
      constructor
      · rintro ⟨hnn, σ, hσ, hzero, hsum⟩
        exact ⟨σ, hσ, ⟨hnn, hzero⟩, hsum⟩
      · rintro ⟨σ, hσ, ⟨hnn, hzero⟩, hsum⟩
        exact ⟨hnn, σ, hσ, hzero, hsum⟩
    rw [heq]
    refine K.finite_toSet.isClosed_biUnion fun σ _ => ?_
    refine ((isClosed_iInter fun i => isClosed_le continuous_const (continuous_apply i)).inter
      (isClosed_iInter fun i => isClosed_iInter fun _ =>
        isClosed_eq (continuous_apply i) continuous_const)).inter
      (isClosed_eq (continuous_finsetSum σ fun i _ => continuous_apply i) continuous_const)
  exact hbox.of_isClosed_subset hclosed hsub

private instance realization_compactSpace (K : Finset (Finset ℕ)) :
    CompactSpace (realization K) :=
  isCompact_iff_compactSpace.mp (realization_isCompact K)

/-! Barycentric map `|sd K| → |K|` and its homeomorphism. -/

private noncomputable def baryMap (K : Finset (Finset ℕ)) (y : ℕ → ℝ) (i : ℕ) : ℝ :=
  ∑ σ ∈ K, if i ∈ σ then y (finsetCode σ) / (σ.card : ℝ) else 0

private lemma baryMap_continuous (K : Finset (Finset ℕ)) : Continuous (baryMap K) := by
  refine continuous_pi fun i => continuous_finsetSum K fun σ _ => ?_
  by_cases hi : i ∈ σ
  · simp only [hi, ↓reduceIte]
    exact (continuous_apply (finsetCode σ)).div_const _
  · simp only [hi, ↓reduceIte]
    exact continuous_const

private lemma baryMap_mem {K : Finset (Finset ℕ)} (hK : IsSimplicialComplex K)
    {y : ℕ → ℝ} (hy : y ∈ realization (sd K)) : baryMap K y ∈ realization K := by
  rcases hy with ⟨hnn, τ, hτ, hzero, hsum⟩
  obtain ⟨C, hCK, hCne, hCch, rfl⟩ := mem_sd.mp hτ
  obtain ⟨σmax, hσmaxC, hσmax⟩ := chain_exists_max hCch hCne
  refine ⟨fun i => Finset.sum_nonneg fun σ _ => ?_, σmax, hCK hσmaxC, ?_, ?_⟩
  · split_ifs
    · exact div_nonneg (hnn _) (Nat.cast_nonneg _)
    · exact le_rfl
  · intro i hi
    refine Finset.sum_eq_zero fun σ hσ => ?_
    by_cases his : i ∈ σ
    · rw [if_pos his]
      have hσC : σ ∉ C := fun h => hi (hσmax σ h his)
      have hcode : finsetCode σ ∉ C.image finsetCode := by
        intro hc
        obtain ⟨σ', hσ', heq⟩ := Finset.mem_image.mp hc
        exact hσC (finsetCode_injective heq ▸ hσ')
      rw [hzero _ hcode, zero_div]
    · rw [if_neg his]
  · calc ∑ i ∈ σmax, baryMap K y i
        = ∑ i ∈ σmax, ∑ σ ∈ K, if i ∈ σ then y (finsetCode σ) / (σ.card : ℝ) else 0 := rfl
      _ = ∑ σ ∈ K, ∑ i ∈ σmax, if i ∈ σ then y (finsetCode σ) / (σ.card : ℝ) else 0 :=
          Finset.sum_comm
      _ = ∑ σ ∈ C, ∑ i ∈ σmax, if i ∈ σ then y (finsetCode σ) / (σ.card : ℝ) else 0 := by
          symm
          refine Finset.sum_subset hCK fun σ _ hσC => ?_
          have hcode : finsetCode σ ∉ C.image finsetCode := by
            intro hc
            obtain ⟨σ', hσ', heq⟩ := Finset.mem_image.mp hc
            exact hσC (finsetCode_injective heq ▸ hσ')
          simp [hzero _ hcode]
      _ = ∑ σ ∈ C, y (finsetCode σ) := by
          refine Finset.sum_congr rfl fun σ hσ => ?_
          have hsub : σ ⊆ σmax := hσmax σ hσ
          have hne : σ.Nonempty := (hK σ (hCK hσ)).1
          have hpos : (σ.card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Finset.card_pos.mpr hne).ne'
          rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.inter_eq_right.mpr hsub,
            Finset.sum_const, nsmul_eq_mul, mul_div_cancel₀ _ hpos]
      _ = ∑ c ∈ C.image finsetCode, y c := by
          rw [Finset.sum_image (fun a _ b _ h => finsetCode_injective h)]
      _ = 1 := hsum

private lemma chain_sum_unique :
    ∀ n : ℕ, ∀ C₁ C₂ : Finset (Finset ℕ), C₁.card + C₂.card = n →
      IsChain C₁ → IsChain C₂ →
      (∀ σ ∈ C₁, σ.Nonempty) → (∀ σ ∈ C₂, σ.Nonempty) →
      ∀ w₁ w₂ : Finset ℕ → ℝ,
        (∀ σ ∈ C₁, 0 < w₁ σ) → (∀ σ ∈ C₂, 0 < w₂ σ) →
        (∀ i, (∑ σ ∈ C₁, if i ∈ σ then w₁ σ else 0) = (∑ σ ∈ C₂, if i ∈ σ then w₂ σ else 0)) →
        C₁ = C₂ ∧ ∀ σ ∈ C₁, w₁ σ = w₂ σ := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro C₁ C₂ hcard hch₁ hch₂ hne₁ hne₂ w₁ w₂ hw₁ hw₂ heq
    by_cases h1 : C₁ = ∅
    · subst h1
      have h2 : C₂ = ∅ := by
        by_contra hne
        obtain ⟨σ, hσ⟩ := Finset.nonempty_iff_ne_empty.mpr hne
        obtain ⟨i, hi⟩ := hne₂ σ hσ
        have h0 := heq i
        simp only [Finset.sum_empty] at h0
        have hpos : 0 < ∑ τ ∈ C₂, if i ∈ τ then w₂ τ else 0 := by
          calc 0 < w₂ σ := hw₂ σ hσ
            _ = (if i ∈ σ then w₂ σ else 0) := by rw [if_pos hi]
            _ ≤ ∑ τ ∈ C₂, if i ∈ τ then w₂ τ else 0 :=
                Finset.single_le_sum (f := fun τ => if i ∈ τ then w₂ τ else 0)
                  (fun τ hτ => by split_ifs; exacts [(hw₂ τ hτ).le, le_rfl]) hσ
        linarith
      exact ⟨h2.symm, by simp⟩
    · by_cases h2 : C₂ = ∅
      · subst h2
        obtain ⟨σ, hσ⟩ := Finset.nonempty_iff_ne_empty.mpr h1
        obtain ⟨i, hi⟩ := hne₁ σ hσ
        have h0 := heq i
        simp only [Finset.sum_empty] at h0
        have hpos : 0 < ∑ τ ∈ C₁, if i ∈ τ then w₁ τ else 0 := by
          calc 0 < w₁ σ := hw₁ σ hσ
            _ = (if i ∈ σ then w₁ σ else 0) := by rw [if_pos hi]
            _ ≤ ∑ τ ∈ C₁, if i ∈ τ then w₁ τ else 0 :=
                Finset.single_le_sum (f := fun τ => if i ∈ τ then w₁ τ else 0)
                  (fun τ hτ => by split_ifs; exacts [(hw₁ τ hτ).le, le_rfl]) hσ
        linarith
      · obtain ⟨m₁, hm₁C, hm₁max⟩ := chain_exists_max hch₁ (Finset.nonempty_iff_ne_empty.mpr h1)
        obtain ⟨m₂, hm₂C, hm₂max⟩ := chain_exists_max hch₂ (Finset.nonempty_iff_ne_empty.mpr h2)
        have hm_eq : m₁ = m₂ := by
          ext i
          have hpos₁ : i ∈ m₁ ↔ 0 < ∑ σ ∈ C₁, if i ∈ σ then w₁ σ else 0 := by
            constructor
            · intro hi
              calc 0 < w₁ m₁ := hw₁ m₁ hm₁C
                _ = (if i ∈ m₁ then w₁ m₁ else 0) := by rw [if_pos hi]
                _ ≤ ∑ σ ∈ C₁, if i ∈ σ then w₁ σ else 0 :=
                    Finset.single_le_sum (f := fun τ => if i ∈ τ then w₁ τ else 0)
                      (fun τ hτ => by split_ifs; exacts [(hw₁ τ hτ).le, le_rfl]) hm₁C
            · intro hpos
              by_contra hi
              have hzero : (∑ σ ∈ C₁, if i ∈ σ then w₁ σ else 0) = 0 :=
                Finset.sum_eq_zero fun σ hσ => if_neg (fun his => hi (hm₁max σ hσ his))
              linarith
          have hpos₂ : i ∈ m₂ ↔ 0 < ∑ σ ∈ C₂, if i ∈ σ then w₂ σ else 0 := by
            constructor
            · intro hi
              calc 0 < w₂ m₂ := hw₂ m₂ hm₂C
                _ = (if i ∈ m₂ then w₂ m₂ else 0) := by rw [if_pos hi]
                _ ≤ ∑ σ ∈ C₂, if i ∈ σ then w₂ σ else 0 :=
                    Finset.single_le_sum (f := fun τ => if i ∈ τ then w₂ τ else 0)
                      (fun τ hτ => by split_ifs; exacts [(hw₂ τ hτ).le, le_rfl]) hm₂C
            · intro hpos
              by_contra hi
              have hzero : (∑ σ ∈ C₂, if i ∈ σ then w₂ σ else 0) = 0 :=
                Finset.sum_eq_zero fun σ hσ => if_neg (fun his => hi (hm₂max σ hσ his))
              linarith
          rw [hpos₁, heq i, ← hpos₂]
        subst hm_eq
        set C₁' := C₁.erase m₁
        set C₂' := C₂.erase m₁
        have hle12 : w₂ m₁ ≤ w₁ m₁ := by
          by_cases h1' : C₁'.Nonempty
          · have hch1' : IsChain C₁' := fun a ha b hb =>
              hch₁ a (Finset.mem_of_mem_erase ha) b (Finset.mem_of_mem_erase hb)
            obtain ⟨p₁, hp₁, hp₁max⟩ := chain_exists_max hch1' h1'
            have hp₁_ss : p₁ ⊂ m₁ :=
              lt_of_le_of_ne (hm₁max p₁ (Finset.mem_of_mem_erase hp₁)) (Finset.ne_of_mem_erase hp₁)
            obtain ⟨i, him, hip⟩ := Finset.exists_of_ssubset hp₁_ss
            have hlhs : (∑ σ ∈ C₁, if i ∈ σ then w₁ σ else 0) = w₁ m₁ := by
              rw [← Finset.add_sum_erase _ _ hm₁C, if_pos him]
              have : (∑ σ ∈ C₁', if i ∈ σ then w₁ σ else 0) = 0 :=
                Finset.sum_eq_zero fun σ hσ => if_neg (fun his => hip (hp₁max σ hσ his))
              linarith
            have hrhs : w₂ m₁ ≤ ∑ σ ∈ C₂, if i ∈ σ then w₂ σ else 0 := by
              calc w₂ m₁ = (if i ∈ m₁ then w₂ m₁ else 0) := by rw [if_pos him]
                _ ≤ ∑ σ ∈ C₂, if i ∈ σ then w₂ σ else 0 :=
                    Finset.single_le_sum (f := fun τ => if i ∈ τ then w₂ τ else 0)
                      (fun τ hτ => by split_ifs; exacts [(hw₂ τ hτ).le, le_rfl]) hm₂C
            linarith [heq i]
          · rw [Finset.not_nonempty_iff_eq_empty] at h1'
            obtain ⟨i, him⟩ := hne₁ m₁ hm₁C
            have hlhs : (∑ σ ∈ C₁, if i ∈ σ then w₁ σ else 0) = w₁ m₁ := by
              rw [← Finset.add_sum_erase _ _ hm₁C, if_pos him, show C₁.erase m₁ = ∅ from h1',
                Finset.sum_empty, add_zero]
            have hrhs : w₂ m₁ ≤ ∑ σ ∈ C₂, if i ∈ σ then w₂ σ else 0 := by
              calc w₂ m₁ = (if i ∈ m₁ then w₂ m₁ else 0) := by rw [if_pos him]
                _ ≤ ∑ σ ∈ C₂, if i ∈ σ then w₂ σ else 0 :=
                    Finset.single_le_sum (f := fun τ => if i ∈ τ then w₂ τ else 0)
                      (fun τ hτ => by split_ifs; exacts [(hw₂ τ hτ).le, le_rfl]) hm₂C
            linarith [heq i]
        have hle21 : w₁ m₁ ≤ w₂ m₁ := by
          by_cases h2' : C₂'.Nonempty
          · have hch2' : IsChain C₂' := fun a ha b hb =>
              hch₂ a (Finset.mem_of_mem_erase ha) b (Finset.mem_of_mem_erase hb)
            obtain ⟨p₂, hp₂, hp₂max⟩ := chain_exists_max hch2' h2'
            have hp₂_ss : p₂ ⊂ m₁ :=
              lt_of_le_of_ne (hm₂max p₂ (Finset.mem_of_mem_erase hp₂)) (Finset.ne_of_mem_erase hp₂)
            obtain ⟨i, him, hip⟩ := Finset.exists_of_ssubset hp₂_ss
            have hrhs : (∑ σ ∈ C₂, if i ∈ σ then w₂ σ else 0) = w₂ m₁ := by
              rw [← Finset.add_sum_erase _ _ hm₂C, if_pos him]
              have : (∑ σ ∈ C₂', if i ∈ σ then w₂ σ else 0) = 0 :=
                Finset.sum_eq_zero fun σ hσ => if_neg (fun his => hip (hp₂max σ hσ his))
              linarith
            have hlhs : w₁ m₁ ≤ ∑ σ ∈ C₁, if i ∈ σ then w₁ σ else 0 := by
              calc w₁ m₁ = (if i ∈ m₁ then w₁ m₁ else 0) := by rw [if_pos him]
                _ ≤ ∑ σ ∈ C₁, if i ∈ σ then w₁ σ else 0 :=
                    Finset.single_le_sum (f := fun τ => if i ∈ τ then w₁ τ else 0)
                      (fun τ hτ => by split_ifs; exacts [(hw₁ τ hτ).le, le_rfl]) hm₁C
            linarith [heq i]
          · rw [Finset.not_nonempty_iff_eq_empty] at h2'
            obtain ⟨i, him⟩ := hne₂ m₁ hm₂C
            have hrhs : (∑ σ ∈ C₂, if i ∈ σ then w₂ σ else 0) = w₂ m₁ := by
              rw [← Finset.add_sum_erase _ _ hm₂C, if_pos him, show C₂.erase m₁ = ∅ from h2',
                Finset.sum_empty, add_zero]
            have hlhs : w₁ m₁ ≤ ∑ σ ∈ C₁, if i ∈ σ then w₁ σ else 0 := by
              calc w₁ m₁ = (if i ∈ m₁ then w₁ m₁ else 0) := by rw [if_pos him]
                _ ≤ ∑ σ ∈ C₁, if i ∈ σ then w₁ σ else 0 :=
                    Finset.single_le_sum (f := fun τ => if i ∈ τ then w₁ τ else 0)
                      (fun τ hτ => by split_ifs; exacts [(hw₁ τ hτ).le, le_rfl]) hm₁C
            linarith [heq i]
        have hweq : w₁ m₁ = w₂ m₁ := le_antisymm hle21 hle12
        have hcard' : C₁'.card + C₂'.card < n := by
          have hc1 : C₁'.card < C₁.card := Finset.card_erase_lt_of_mem hm₁C
          have hc2 : C₂'.card < C₂.card := Finset.card_erase_lt_of_mem hm₂C
          omega
        have heq' : ∀ i, (∑ σ ∈ C₁', if i ∈ σ then w₁ σ else 0) =
            (∑ σ ∈ C₂', if i ∈ σ then w₂ σ else 0) := by
          intro i
          have h := heq i
          rw [← Finset.add_sum_erase _ _ hm₁C, ← Finset.add_sum_erase _ _ hm₂C, hweq] at h
          linarith
        obtain ⟨hCeq', hw'⟩ := ih (C₁'.card + C₂'.card) hcard' C₁' C₂' rfl
          (fun a ha b hb => hch₁ a (Finset.mem_of_mem_erase ha) b (Finset.mem_of_mem_erase hb))
          (fun a ha b hb => hch₂ a (Finset.mem_of_mem_erase ha) b (Finset.mem_of_mem_erase hb))
          (fun σ hσ => hne₁ σ (Finset.mem_of_mem_erase hσ))
          (fun σ hσ => hne₂ σ (Finset.mem_of_mem_erase hσ))
          w₁ w₂
          (fun σ hσ => hw₁ σ (Finset.mem_of_mem_erase hσ))
          (fun σ hσ => hw₂ σ (Finset.mem_of_mem_erase hσ))
          heq'
        refine ⟨?_, ?_⟩
        · rw [← Finset.insert_erase hm₁C, ← Finset.insert_erase hm₂C]
          exact congrArg (insert m₁) hCeq'
        · intro σ hσ
          by_cases hσm : σ = m₁
          · rw [hσm, hweq]
          · exact hw' σ (Finset.mem_erase.mpr ⟨hσm, hσ⟩)

private lemma baryMap_injOn {K : Finset (Finset ℕ)} (hK : IsSimplicialComplex K) :
    Set.InjOn (baryMap K) (realization (sd K)) := by
  classical
  intro y₁ hy₁ y₂ hy₂ hEq
  rcases hy₁ with ⟨hnn₁, τ₁, hτ₁, hzero₁, _⟩
  rcases hy₂ with ⟨hnn₂, τ₂, hτ₂, hzero₂, _⟩
  obtain ⟨C₁, hC₁K, _, hC₁ch, rfl⟩ := mem_sd.mp hτ₁
  obtain ⟨C₂, hC₂K, _, hC₂ch, rfl⟩ := mem_sd.mp hτ₂
  let P₁ := C₁.filter (fun σ => 0 < y₁ (finsetCode σ))
  let P₂ := C₂.filter (fun σ => 0 < y₂ (finsetCode σ))
  let w₁ (σ : Finset ℕ) : ℝ := y₁ (finsetCode σ) / (σ.card : ℝ)
  let w₂ (σ : Finset ℕ) : ℝ := y₂ (finsetCode σ) / (σ.card : ℝ)
  have hsum_eq : ∀ i, (∑ σ ∈ P₁, if i ∈ σ then w₁ σ else 0) =
      (∑ σ ∈ P₂, if i ∈ σ then w₂ σ else 0) := by
    intro i
    have h1 : (∑ σ ∈ P₁, if i ∈ σ then w₁ σ else 0) = baryMap K y₁ i := by
      refine Finset.sum_subset ((Finset.filter_subset _ C₁).trans hC₁K) fun σ _ hσP => ?_
      have hy0 : y₁ (finsetCode σ) = 0 := by
        by_cases hσC : σ ∈ C₁
        · have hle : ¬ 0 < y₁ (finsetCode σ) := fun hp => hσP (Finset.mem_filter.mpr ⟨hσC, hp⟩)
          linarith [hnn₁ (finsetCode σ)]
        · exact hzero₁ (finsetCode σ) (fun h => by
            obtain ⟨σ', hσ', heq⟩ := Finset.mem_image.mp h
            exact hσC (finsetCode_injective heq ▸ hσ'))
      simp [w₁, hy0]
    have h2 : (∑ σ ∈ P₂, if i ∈ σ then w₂ σ else 0) = baryMap K y₂ i := by
      refine Finset.sum_subset ((Finset.filter_subset _ C₂).trans hC₂K) fun σ _ hσP => ?_
      have hy0 : y₂ (finsetCode σ) = 0 := by
        by_cases hσC : σ ∈ C₂
        · have hle : ¬ 0 < y₂ (finsetCode σ) := fun hp => hσP (Finset.mem_filter.mpr ⟨hσC, hp⟩)
          linarith [hnn₂ (finsetCode σ)]
        · exact hzero₂ (finsetCode σ) (fun h => by
            obtain ⟨σ', hσ', heq⟩ := Finset.mem_image.mp h
            exact hσC (finsetCode_injective heq ▸ hσ'))
      simp [w₂, hy0]
    rw [h1, h2, hEq]
  obtain ⟨hPeq, hwEq⟩ := chain_sum_unique (P₁.card + P₂.card) P₁ P₂ rfl
    (fun a ha b hb => hC₁ch a (Finset.mem_filter.mp ha).1 b (Finset.mem_filter.mp hb).1)
    (fun a ha b hb => hC₂ch a (Finset.mem_filter.mp ha).1 b (Finset.mem_filter.mp hb).1)
    (fun σ hσ => (hK σ (hC₁K (Finset.mem_filter.mp hσ).1)).1)
    (fun σ hσ => (hK σ (hC₂K (Finset.mem_filter.mp hσ).1)).1)
    w₁ w₂
    (fun σ hσ => div_pos (Finset.mem_filter.mp hσ).2
      (Nat.cast_pos.mpr (Finset.card_pos.mpr (hK σ (hC₁K (Finset.mem_filter.mp hσ).1)).1)))
    (fun σ hσ => div_pos (Finset.mem_filter.mp hσ).2
      (Nat.cast_pos.mpr (Finset.card_pos.mpr (hK σ (hC₂K (Finset.mem_filter.mp hσ).1)).1)))
    hsum_eq
  funext c
  by_cases hc : codeToFinset c ∈ P₁
  · have hpos : (0 : ℝ) < ((codeToFinset c).card : ℝ) :=
      Nat.cast_pos.mpr (Finset.card_pos.mpr (hK _ (hC₁K (Finset.mem_filter.mp hc).1)).1)
    have hw := hwEq (codeToFinset c) hc
    simp only [w₁, w₂, finsetCode_codeToFinset] at hw
    exact (div_left_inj' hpos.ne').mp hw
  · have hc2 : codeToFinset c ∉ P₂ := hPeq ▸ hc
    have hy10 : y₁ c = 0 := by
      by_cases hmem : c ∈ C₁.image finsetCode
      · obtain ⟨σ, hσ, rfl⟩ := Finset.mem_image.mp hmem
        rw [codeToFinset_finsetCode] at hc
        have hle : ¬ 0 < y₁ (finsetCode σ) := fun hp => hc (Finset.mem_filter.mpr ⟨hσ, hp⟩)
        linarith [hnn₁ (finsetCode σ)]
      · exact hzero₁ c hmem
    have hy20 : y₂ c = 0 := by
      by_cases hmem : c ∈ C₂.image finsetCode
      · obtain ⟨σ, hσ, rfl⟩ := Finset.mem_image.mp hmem
        rw [codeToFinset_finsetCode] at hc2
        have hle : ¬ 0 < y₂ (finsetCode σ) := fun hp => hc2 (Finset.mem_filter.mpr ⟨hσ, hp⟩)
        linarith [hnn₂ (finsetCode σ)]
      · exact hzero₂ c hmem
    rw [hy10, hy20]

private lemma chain_decompose {K : Finset (Finset ℕ)} (hK : IsSimplicialComplex K) :
    ∀ n : ℕ, ∀ σ ∈ K, ∀ x : ℕ → ℝ, (∀ i, 0 ≤ x i) → (∀ i ∉ σ, x i = 0) →
      (σ.filter (fun i => 0 < x i)).card = n →
      ∃ (C : Finset (Finset ℕ)) (w : Finset ℕ → ℝ),
        C ⊆ K ∧ IsChain C ∧ (∀ τ ∈ C, τ ⊆ σ) ∧ (∀ τ ∈ C, 0 < w τ) ∧
        ∀ i, x i = ∑ τ ∈ C, if i ∈ τ then w τ else 0 := by
  classical
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro σ hσ x hnn hzero hcard
    set S := σ.filter (fun i => 0 < x i)
    by_cases hS : S.Nonempty
    · have hSsub : S ⊆ σ := Finset.filter_subset _ σ
      have hSK : S ∈ K := (hK σ hσ).2 S hSsub hS
      let μ : ℝ := S.inf' hS x
      obtain ⟨i₀, hi₀S, hμeq⟩ := Finset.exists_mem_eq_inf' hS x
      have hμpos : 0 < μ := by
        change 0 < S.inf' hS x
        rw [hμeq]
        exact (Finset.mem_filter.mp hi₀S).2
      let x' : ℕ → ℝ := fun i => if i ∈ S then x i - μ else 0
      have hnn' : ∀ i, 0 ≤ x' i := by
        intro i
        dsimp only [x']
        split_ifs with hi
        · exact sub_nonneg.mpr (Finset.inf'_le x hi)
        · exact le_rfl
      have hzero' : ∀ i ∉ S, x' i = 0 := fun i hi => by simp [x', hi]
      set S' := S.filter (fun i => 0 < x' i)
      have hS'ss : S' ⊂ S := by
        rw [Finset.ssubset_iff_of_subset (Finset.filter_subset _ S)]
        refine ⟨i₀, hi₀S, fun hi₀' => ?_⟩
        have hpos := (Finset.mem_filter.mp hi₀').2
        simp only [x', hi₀S, ↓reduceIte] at hpos
        have hμval : μ = x i₀ := hμeq
        linarith
      have hS'card : S'.card < n := by
        rw [← hcard]
        exact Finset.card_lt_card hS'ss
      obtain ⟨C', w', hC'K, hC'ch, hC'sub, hw'pos, hx'eq⟩ :=
        ih S'.card hS'card S hSK x' hnn' hzero' rfl
      have hSnotmem : S ∉ C' := by
        intro hSC'
        have h1 := hx'eq i₀
        simp only [x', hi₀S, ↓reduceIte] at h1
        have hpos : 0 < ∑ τ ∈ C', if i₀ ∈ τ then w' τ else 0 := by
          calc 0 < w' S := hw'pos S hSC'
            _ = (if i₀ ∈ S then w' S else 0) := by rw [if_pos hi₀S]
            _ ≤ ∑ τ ∈ C', if i₀ ∈ τ then w' τ else 0 :=
                Finset.single_le_sum (f := fun τ => if i₀ ∈ τ then w' τ else 0)
                  (fun τ hτ => by split_ifs; exacts [(hw'pos τ hτ).le, le_rfl]) hSC'
        linarith [hμeq]
      refine ⟨insert S C', Function.update w' S μ, ?_, ?_, ?_, ?_, ?_⟩
      · exact Finset.insert_subset_iff.mpr ⟨hSK, hC'K⟩
      · intro a ha b hb
        rcases Finset.mem_insert.mp ha with rfl | ha' <;>
        rcases Finset.mem_insert.mp hb with rfl | hb'
        · exact Or.inl Finset.Subset.rfl
        · exact Or.inr (hC'sub b hb')
        · exact Or.inl (hC'sub a ha')
        · exact hC'ch a ha' b hb'
      · intro τ hτ
        rcases Finset.mem_insert.mp hτ with rfl | hτ'
        · exact hSsub
        · exact (hC'sub τ hτ').trans hSsub
      · intro τ hτ
        rcases Finset.mem_insert.mp hτ with rfl | hτ'
        · simpa using hμpos
        · have hne : τ ≠ S := fun h => hSnotmem (h ▸ hτ')
          simpa [Function.update_of_ne hne] using hw'pos τ hτ'
      · intro i
        rw [Finset.sum_insert hSnotmem]
        have hrest : (∑ τ ∈ C', if i ∈ τ then Function.update w' S μ τ else 0) =
            ∑ τ ∈ C', if i ∈ τ then w' τ else 0 := by
          refine Finset.sum_congr rfl fun τ hτ => ?_
          have hne : τ ≠ S := fun h => hSnotmem (h ▸ hτ)
          simp [Function.update_of_ne hne]
        rw [hrest, ← hx'eq i, Function.update_self]
        by_cases hiS : i ∈ S
        · simp [x', hiS]
        · have hxi0 : x i = 0 := by
            by_cases hiσ : i ∈ σ
            · have : ¬ 0 < x i := fun hp => hiS (Finset.mem_filter.mpr ⟨hiσ, hp⟩)
              linarith [hnn i]
            · exact hzero i hiσ
          simp [x', hiS, hxi0]
    · rw [Finset.not_nonempty_iff_eq_empty] at hS
      refine ⟨∅, fun _ => 0, Finset.empty_subset _, by simp [IsChain], by simp, by simp, fun i => ?_⟩
      simp only [Finset.sum_empty]
      by_cases hiσ : i ∈ σ
      · have : ¬ 0 < x i := fun hp => by
          have : i ∈ S := Finset.mem_filter.mpr ⟨hiσ, hp⟩
          rw [hS] at this; exact Finset.notMem_empty i this
        linarith [hnn i]
      · exact hzero i hiσ

private lemma baryMap_surjOn {K : Finset (Finset ℕ)} (hK : IsSimplicialComplex K) :
    Set.SurjOn (baryMap K) (realization (sd K)) (realization K) := by
  classical
  intro x hx
  rcases hx with ⟨hnn, σ, hσ, hzero, hsum⟩
  obtain ⟨C, w, hCK, hCch, hCsub, hwpos, hxeq⟩ :=
    chain_decompose hK _ σ hσ x hnn hzero rfl
  have hCne : C.Nonempty := by
    by_contra hempty
    rw [Finset.not_nonempty_iff_eq_empty] at hempty
    have : ∑ i ∈ σ, x i = 0 := Finset.sum_eq_zero fun i _ => by simp [hxeq i, hempty]
    linarith
  let y : ℕ → ℝ := fun c =>
    if c ∈ C.image finsetCode then ((codeToFinset c).card : ℝ) * w (codeToFinset c) else 0
  have hy_mem : y ∈ realization (sd K) := by
    refine ⟨fun c => ?_, C.image finsetCode, mem_sd.mpr ⟨C, hCK, hCne, hCch, rfl⟩,
      fun c hc => if_neg hc, ?_⟩
    · dsimp only [y]
      split_ifs with hc
      · obtain ⟨τ, hτ, rfl⟩ := Finset.mem_image.mp hc
        rw [codeToFinset_finsetCode]
        exact mul_nonneg (Nat.cast_nonneg _) (hwpos τ hτ).le
      · exact le_rfl
    · rw [Finset.sum_image (fun a _ b _ h => finsetCode_injective h)]
      have h1 : ∑ τ ∈ C, y (finsetCode τ) = ∑ τ ∈ C, (τ.card : ℝ) * w τ := by
        refine Finset.sum_congr rfl fun τ hτ => ?_
        dsimp only [y]
        rw [if_pos (Finset.mem_image_of_mem finsetCode hτ), codeToFinset_finsetCode]
      rw [h1, ← hsum]
      calc ∑ τ ∈ C, (τ.card : ℝ) * w τ
          = ∑ τ ∈ C, ∑ i ∈ σ, if i ∈ τ then w τ else 0 := by
              refine Finset.sum_congr rfl fun τ hτ => ?_
              rw [← Finset.sum_filter, Finset.filter_mem_eq_inter,
                Finset.inter_eq_right.mpr (hCsub τ hτ), Finset.sum_const, nsmul_eq_mul]
        _ = ∑ i ∈ σ, ∑ τ ∈ C, if i ∈ τ then w τ else 0 := Finset.sum_comm
        _ = ∑ i ∈ σ, x i := Finset.sum_congr rfl fun i _ => (hxeq i).symm
  refine ⟨y, hy_mem, ?_⟩
  funext i
  rw [baryMap, hxeq i]
  symm
  refine Finset.sum_subset_zero_on_sdiff hCK (fun τ hτ => ?_) (fun τ hτ => ?_)
  · have hτC : τ ∉ C := (Finset.mem_sdiff.mp hτ).2
    have hnot : finsetCode τ ∉ C.image finsetCode := fun h => by
      obtain ⟨τ', hτ', heq⟩ := Finset.mem_image.mp h
      exact hτC (finsetCode_injective heq ▸ hτ')
    dsimp only [y]
    rw [if_neg hnot, zero_div, ite_self]
  · by_cases hi : i ∈ τ
    · simp only [hi, ↓reduceIte, y, if_pos (Finset.mem_image_of_mem finsetCode hτ),
        codeToFinset_finsetCode]
      have hpos : (τ.card : ℝ) ≠ 0 :=
        Nat.cast_ne_zero.mpr (Finset.card_pos.mpr (hK τ (hCK hτ)).1).ne'
      rw [mul_div_cancel_left₀ _ hpos]
    · simp [hi]

private noncomputable def baryHomeo (K : Finset (Finset ℕ)) (hK : IsSimplicialComplex K) :
    realization (sd K) ≃ₜ realization K :=
  let f : realization (sd K) → realization K :=
    fun y => ⟨baryMap K y.1, baryMap_mem hK y.2⟩
  have hf_cont : Continuous f :=
    Continuous.subtype_mk ((baryMap_continuous K).comp continuous_subtype_val) _
  have hf_bij : Function.Bijective f := by
    refine ⟨fun y₁ y₂ h => Subtype.ext (baryMap_injOn hK y₁.2 y₂.2 (congrArg Subtype.val h)),
      fun x => ?_⟩
    obtain ⟨y, hy, hxy⟩ := baryMap_surjOn hK x.2
    exact ⟨⟨y, hy⟩, Subtype.ext hxy⟩
  hf_cont.homeoOfEquivCompactToT2 (f := Equiv.ofBijective f hf_bij)

private noncomputable def baryMapIter (K : Finset (Finset ℕ)) : ℕ → (ℕ → ℝ) → (ℕ → ℝ)
  | 0 => id
  | r + 1 => baryMapIter K r ∘ baryMap (sd^[r] K)

private noncomputable def baryHomeoIter (K : Finset (Finset ℕ)) (hK : IsSimplicialComplex K) :
    ∀ r : ℕ, realization (sd^[r] K) ≃ₜ realization K
  | 0 => Homeomorph.refl _
  | r + 1 =>
    (Homeomorph.setCongr (congrArg realization (Function.iterate_succ_apply' sd r K))).trans
      ((baryHomeo (sd^[r] K) (isSimplicialComplex_sd_iter hK r)).trans (baryHomeoIter K hK r))

private lemma baryHomeoIter_val (K : Finset (Finset ℕ)) (hK : IsSimplicialComplex K) :
    ∀ (r : ℕ) (y : realization (sd^[r] K)),
      (baryHomeoIter K hK r y).1 = baryMapIter K r y.1
  | 0, _ => rfl
  | r + 1, y => by
    change (baryHomeoIter K hK r (baryHomeo (sd^[r] K) (isSimplicialComplex_sd_iter hK r)
      ⟨y.1, (Function.iterate_succ_apply' sd r K) ▸ y.2⟩)).1 = _
    rw [baryHomeoIter_val K hK r]
    rfl

private noncomputable def stdBasis (u : ℕ) : ℕ → ℝ := fun i => if i = u then 1 else 0

private noncomputable def baryCoord (K : Finset (Finset ℕ)) (r u : ℕ) : ℕ → ℝ :=
  baryMapIter K r (stdBasis u)

private lemma baryMapIter_add (K : Finset (Finset ℕ)) :
    ∀ (r : ℕ) (x y : ℕ → ℝ) (i : ℕ),
      baryMapIter K r (fun j => x j + y j) i = baryMapIter K r x i + baryMapIter K r y i
  | 0, _, _, _ => rfl
  | r + 1, x, y, i => by
    change baryMapIter K r (baryMap (sd^[r] K) (fun j => x j + y j)) i = _
    have hstep : baryMap (sd^[r] K) (fun j => x j + y j) =
        fun j => baryMap (sd^[r] K) x j + baryMap (sd^[r] K) y j := by
      funext j
      simp only [baryMap, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun σ _ => ?_
      split_ifs <;> ring
    rw [hstep, baryMapIter_add K r]
    rfl

private lemma baryMapIter_smul (K : Finset (Finset ℕ)) :
    ∀ (r : ℕ) (a : ℝ) (x : ℕ → ℝ) (i : ℕ),
      baryMapIter K r (fun j => a * x j) i = a * baryMapIter K r x i
  | 0, _, _, _ => rfl
  | r + 1, a, x, i => by
    change baryMapIter K r (baryMap (sd^[r] K) (fun j => a * x j)) i = _
    have hstep : baryMap (sd^[r] K) (fun j => a * x j) =
        fun j => a * baryMap (sd^[r] K) x j := by
      funext j
      simp only [baryMap, Finset.mul_sum]
      refine Finset.sum_congr rfl fun σ _ => ?_
      split_ifs <;> ring
    rw [hstep, baryMapIter_smul K r]
    rfl

private lemma baryMapIter_zero (K : Finset (Finset ℕ)) :
    ∀ (r : ℕ) (i : ℕ), baryMapIter K r (fun _ => 0) i = 0
  | 0, _ => rfl
  | r + 1, i => by
    have h := baryMapIter_smul K (r + 1) 0 (fun _ => 0) i
    simpa using h

private lemma baryMapIter_finset_sum (K : Finset (Finset ℕ)) {ι : Type*} (s : Finset ι)
    (f : ι → ℕ → ℝ) (r i : ℕ) :
    baryMapIter K r (fun j => ∑ a ∈ s, f a j) i = ∑ a ∈ s, baryMapIter K r (f a) i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [baryMapIter_zero]
  | insert a s ha ih =>
    have heq : (fun j => ∑ b ∈ insert a s, f b j) =
        fun j => f a j + ∑ b ∈ s, f b j := by
      funext j; exact Finset.sum_insert ha
    rw [heq, baryMapIter_add, ih, Finset.sum_insert ha]

private lemma baryMapIter_eq_sum (K : Finset (Finset ℕ)) (r : ℕ) (y : ℕ → ℝ) (τ : Finset ℕ)
    (hzero : ∀ u ∉ τ, y u = 0) (i : ℕ) :
    baryMapIter K r y i = ∑ u ∈ τ, y u * baryCoord K r u i := by
  have hy : y = fun j => ∑ u ∈ τ, y u * stdBasis u j := by
    funext j
    by_cases hj : j ∈ τ
    · rw [Finset.sum_eq_single j]
      · simp [stdBasis]
      · intro u _ hne; simp [stdBasis, Ne.symm hne]
      · intro h; exact absurd hj h
    · rw [hzero j hj]
      symm
      refine Finset.sum_eq_zero fun u hu => ?_
      have hne : j ≠ u := fun h => hj (h ▸ hu)
      simp [stdBasis, hne]
  conv_lhs => rw [hy]
  rw [baryMapIter_finset_sum]
  refine Finset.sum_congr rfl fun u _ => baryMapIter_smul K r (y u) (stdBasis u) i

private lemma baryCoord_succ (K : Finset (Finset ℕ)) (r : ℕ) {σ : Finset ℕ}
    (hσ : σ ∈ sd^[r] K) (i : ℕ) :
    baryCoord K (r + 1) (finsetCode σ) i = (∑ u ∈ σ, baryCoord K r u i) / (σ.card : ℝ) := by
  have hbm : baryMap (sd^[r] K) (stdBasis (finsetCode σ)) =
      fun j => ∑ u ∈ σ, (1 / (σ.card : ℝ)) * stdBasis u j := by
    funext j
    simp only [baryMap, stdBasis]
    rw [Finset.sum_eq_single σ]
    · by_cases hj : j ∈ σ
      · rw [if_pos hj, if_pos rfl, Finset.sum_eq_single j]
        · simp
        · intro u _ hne; simp [Ne.symm hne]
        · intro h; exact absurd hj h
      · rw [if_neg hj]
        symm
        refine Finset.sum_eq_zero fun u hu => ?_
        have hne : j ≠ u := fun h => hj (h ▸ hu)
        simp [hne]
    · intro τ _ hne
      have hne' : finsetCode τ ≠ finsetCode σ := fun h => hne (finsetCode_injective h)
      simp [hne']
    · intro h; exact absurd hσ h
  change baryMapIter K r (baryMap (sd^[r] K) (stdBasis (finsetCode σ))) i = _
  rw [hbm, baryMapIter_finset_sum]
  have h2 : ∑ u ∈ σ, baryMapIter K r (fun j => 1 / (σ.card : ℝ) * stdBasis u j) i =
      ∑ u ∈ σ, (1 / (σ.card : ℝ)) * baryCoord K r u i :=
    Finset.sum_congr rfl fun u _ => baryMapIter_smul K r _ _ i
  rw [h2, ← Finset.mul_sum, one_div_mul_eq_div]

private lemma avg_diff_le {σ₁ σ₂ : Finset ℕ} {d : ℕ} {D : ℝ} (f : ℕ → ℝ)
    (hsub : σ₁ ⊆ σ₂) (h1ne : σ₁.Nonempty) (hd : σ₂.card ≤ d) (hD : 0 ≤ D)
    (hbound : ∀ u ∈ σ₂, ∀ v ∈ σ₂, |f u - f v| ≤ D) :
    |(∑ u ∈ σ₁, f u) / (σ₁.card : ℝ) - (∑ u ∈ σ₂, f u) / (σ₂.card : ℝ)| ≤
      ((d - 1 : ℝ) / (d : ℝ)) * D := by
  have hc1_pos : (0 : ℝ) < (σ₁.card : ℝ) := Nat.cast_pos.mpr (Finset.card_pos.mpr h1ne)
  have hc1_le_c2 : σ₁.card ≤ σ₂.card := Finset.card_le_card hsub
  have hc2_pos : (0 : ℝ) < (σ₂.card : ℝ) :=
    Nat.cast_pos.mpr (lt_of_lt_of_le (Finset.card_pos.mpr h1ne) hc1_le_c2)
  have hd_pos : (0 : ℝ) < (d : ℝ) :=
    Nat.cast_pos.mpr (lt_of_lt_of_le (Finset.card_pos.mpr h1ne) (hc1_le_c2.trans hd))
  set a := (∑ u ∈ σ₁, f u) / (σ₁.card : ℝ)
  have hsum1 : ∑ u ∈ σ₁, (a - f u) = 0 := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul,
      mul_div_cancel₀ _ hc1_pos.ne', sub_self]
  have hdiff : a - (∑ u ∈ σ₂, f u) / (σ₂.card : ℝ) =
      (∑ u ∈ σ₂ \ σ₁, (a - f u)) / (σ₂.card : ℝ) := by
    have hsplit : ∑ u ∈ σ₂, (a - f u) =
        (∑ u ∈ σ₁, (a - f u)) + ∑ u ∈ σ₂ \ σ₁, (a - f u) :=
      (Finset.sum_sdiff hsub).symm.trans (add_comm _ _)
    rw [hsum1, zero_add] at hsplit
    rw [← hsplit, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul,
      sub_div, mul_div_cancel_left₀ _ hc2_pos.ne']
  have hpt : ∀ u ∈ σ₂, |a - f u| ≤ D := by
    intro u hu
    have h1 : a - f u = (∑ v ∈ σ₁, (f v - f u)) / (σ₁.card : ℝ) := by
      rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul,
        sub_div, mul_div_cancel_left₀ _ hc1_pos.ne']
    rw [h1, abs_div, abs_of_pos hc1_pos, div_le_iff₀ hc1_pos]
    calc |∑ v ∈ σ₁, (f v - f u)|
        ≤ ∑ v ∈ σ₁, |f v - f u| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _v ∈ σ₁, D := Finset.sum_le_sum fun v hv => hbound v (hsub hv) u hu
      _ = D * (σ₁.card : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
  rw [hdiff, abs_div, abs_of_pos hc2_pos]
  have hsum_le : |∑ u ∈ σ₂ \ σ₁, (a - f u)| ≤ ((σ₂ \ σ₁).card : ℝ) * D := by
    calc |∑ u ∈ σ₂ \ σ₁, (a - f u)|
        ≤ ∑ u ∈ σ₂ \ σ₁, |a - f u| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _u ∈ σ₂ \ σ₁, D := Finset.sum_le_sum fun u hu => hpt u (Finset.mem_sdiff.mp hu).1
      _ = ((σ₂ \ σ₁).card : ℝ) * D := by rw [Finset.sum_const, nsmul_eq_mul]
  have hfrac : ((σ₂ \ σ₁).card : ℝ) / (σ₂.card : ℝ) ≤ (d - 1 : ℝ) / (d : ℝ) := by
    rw [Finset.card_sdiff_of_subset hsub, Nat.cast_sub hc1_le_c2, div_le_div_iff₀ hc2_pos hd_pos]
    have h1 : (1 : ℝ) ≤ (σ₁.card : ℝ) := by exact_mod_cast Finset.card_pos.mpr h1ne
    have h2 : (σ₂.card : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
    nlinarith
  calc |∑ u ∈ σ₂ \ σ₁, (a - f u)| / (σ₂.card : ℝ)
      ≤ (((σ₂ \ σ₁).card : ℝ) * D) / (σ₂.card : ℝ) := div_le_div_of_nonneg_right hsum_le hc2_pos.le
    _ = (((σ₂ \ σ₁).card : ℝ) / (σ₂.card : ℝ)) * D := by ring
    _ ≤ ((d - 1 : ℝ) / (d : ℝ)) * D := mul_le_mul_of_nonneg_right hfrac hD

private lemma baryCoord_diam {K : Finset (Finset ℕ)} {d : ℕ}
    (hK : IsSimplicialComplex K) (hd : ∀ σ ∈ K, σ.card ≤ d) (hd1 : 1 ≤ d) :
    ∀ (r : ℕ), ∀ τ ∈ sd^[r] K, ∀ u ∈ τ, ∀ v ∈ τ, ∀ i : ℕ,
      |baryCoord K r u i - baryCoord K r v i| ≤ (((d : ℝ) - 1) / (d : ℝ)) ^ r := by
  intro r
  induction r with
  | zero =>
    intro τ _ u _ v _ i
    simp only [baryCoord, baryMapIter, id, stdBasis, pow_zero]
    split_ifs <;> norm_num
  | succ r ih =>
    intro τ hτ u hu v hv i
    rw [Function.iterate_succ_apply'] at hτ
    obtain ⟨C, hCK, _, hCch, rfl⟩ := mem_sd.mp hτ
    obtain ⟨σ₁, hσ₁C, rfl⟩ := Finset.mem_image.mp hu
    obtain ⟨σ₂, hσ₂C, rfl⟩ := Finset.mem_image.mp hv
    have hσ₁K : σ₁ ∈ sd^[r] K := hCK hσ₁C
    have hσ₂K : σ₂ ∈ sd^[r] K := hCK hσ₂C
    have hKr := isSimplicialComplex_sd_iter hK r
    have hdr := sd_iter_card_le hK hd r
    rw [baryCoord_succ K r hσ₁K i, baryCoord_succ K r hσ₂K i, pow_succ']
    have hDnn : 0 ≤ (((d : ℝ) - 1) / (d : ℝ)) ^ r := by
      apply pow_nonneg
      have : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd1
      exact div_nonneg (by linarith) (by linarith)
    rcases hCch σ₁ hσ₁C σ₂ hσ₂C with h12 | h21
    · exact avg_diff_le (fun w => baryCoord K r w i) h12 (hKr σ₁ hσ₁K).1 (hdr σ₂ hσ₂K) hDnn
        (fun a ha b hb => ih σ₂ hσ₂K a ha b hb i)
    · rw [abs_sub_comm]
      exact avg_diff_le (fun w => baryCoord K r w i) h21 (hKr σ₂ hσ₂K).1 (hdr σ₁ hσ₁K) hDnn
        (fun a ha b hb => ih σ₁ hσ₁K a ha b hb i)

private lemma baryMapIter_dist_vertex {K : Finset (Finset ℕ)} {d : ℕ}
    (hK : IsSimplicialComplex K) (hd : ∀ σ ∈ K, σ.card ≤ d) (hd1 : 1 ≤ d)
    (r : ℕ) {y : ℕ → ℝ} {τ : Finset ℕ} (hτ : τ ∈ sd^[r] K)
    (hnn : ∀ u, 0 ≤ y u) (hzero : ∀ u ∉ τ, y u = 0) (hsum : ∑ u ∈ τ, y u = 1)
    {u₀ : ℕ} (hu₀ : u₀ ∈ τ) (i : ℕ) :
    |baryMapIter K r y i - baryCoord K r u₀ i| ≤ (((d : ℝ) - 1) / (d : ℝ)) ^ r := by
  rw [baryMapIter_eq_sum K r y τ hzero i]
  have h1 : (∑ u ∈ τ, y u * baryCoord K r u i) - baryCoord K r u₀ i =
      ∑ u ∈ τ, y u * (baryCoord K r u i - baryCoord K r u₀ i) := by
    have hconst : ∑ u ∈ τ, y u * baryCoord K r u₀ i = baryCoord K r u₀ i := by
      rw [← Finset.sum_mul, hsum, one_mul]
    conv_lhs => rw [← hconst]
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun u _ => by ring
  rw [h1]
  calc |∑ u ∈ τ, y u * (baryCoord K r u i - baryCoord K r u₀ i)|
      ≤ ∑ u ∈ τ, |y u * (baryCoord K r u i - baryCoord K r u₀ i)| :=
        Finset.abs_sum_le_sum_abs _ _
    _ = ∑ u ∈ τ, y u * |baryCoord K r u i - baryCoord K r u₀ i| :=
        Finset.sum_congr rfl fun u _ => by rw [abs_mul, abs_of_nonneg (hnn u)]
    _ ≤ ∑ u ∈ τ, y u * (((d : ℝ) - 1) / (d : ℝ)) ^ r :=
        Finset.sum_le_sum fun u hu =>
          mul_le_mul_of_nonneg_left (baryCoord_diam hK hd hd1 r τ hτ u hu u₀ hu₀ i) (hnn u)
    _ = (((d : ℝ) - 1) / (d : ℝ)) ^ r := by rw [← Finset.sum_mul, hsum, one_mul]

private lemma baryMapIter_add_apply (K : Finset (Finset ℕ)) (a : ℕ) :
    ∀ (b : ℕ) (y : ℕ → ℝ),
      baryMapIter K (a + b) y = baryMapIter K a (baryMapIter (sd^[a] K) b y)
  | 0, _ => rfl
  | b + 1, y => by
    change baryMapIter K (a + b) (baryMap (sd^[a + b] K) y) = _
    rw [baryMapIter_add_apply K a b]
    have hsd : sd^[a + b] K = sd^[b] (sd^[a] K) := by
      rw [Nat.add_comm, Function.iterate_add_apply]
    rw [hsd]
    rfl

private lemma baryMapIter_nonneg (K : Finset (Finset ℕ)) :
    ∀ (r : ℕ) (y : ℕ → ℝ), (∀ u, 0 ≤ y u) → ∀ i, 0 ≤ baryMapIter K r y i
  | 0, _, hy, i => hy i
  | r + 1, y, hy, i => by
    change 0 ≤ baryMapIter K r (baryMap (sd^[r] K) y) i
    refine baryMapIter_nonneg K r _ (fun j => Finset.sum_nonneg fun σ _ => ?_) i
    split_ifs
    · exact div_nonneg (hy _) (Nat.cast_nonneg _)
    · exact le_rfl

private lemma baryMapIter_mem (K : Finset (Finset ℕ)) (hK : IsSimplicialComplex K) :
    ∀ (r : ℕ) {y : ℕ → ℝ}, y ∈ realization (sd^[r] K) → baryMapIter K r y ∈ realization K
  | 0, _, hy => hy
  | r + 1, y, hy => by
    rw [Function.iterate_succ_apply'] at hy
    exact baryMapIter_mem K hK r (baryMap_mem (isSimplicialComplex_sd_iter hK r) hy)

/-!
## Part 6: Simplicial maps, realizations, contiguity, `sdMap`, and `minVertex`
-/

private def SimpMap (K L : Finset (Finset ℕ)) (φ : ℕ → ℕ) : Prop :=
  ∀ σ ∈ K, σ.image φ ∈ L

private def Contiguous (K L : Finset (Finset ℕ)) (φ ψ : ℕ → ℕ) : Prop :=
  ∀ σ ∈ K, ∃ τ ∈ L, σ.image φ ⊆ τ ∧ σ.image ψ ⊆ τ

private noncomputable def simpMapReal (K : Finset (Finset ℕ)) (φ : ℕ → ℕ)
    (x : ℕ → ℝ) (j : ℕ) : ℝ :=
  ∑ i ∈ verts K, if φ i = j then x i else 0

private lemma simpMapReal_continuous (K : Finset (Finset ℕ)) (φ : ℕ → ℕ) :
    Continuous (simpMapReal K φ) := by
  refine continuous_pi fun j => continuous_finsetSum (verts K) fun i _ => ?_
  by_cases h : φ i = j
  · simp only [h, ↓reduceIte]; exact continuous_apply i
  · simp only [h, ↓reduceIte]; exact continuous_const

private lemma simpMapReal_mem {K L : Finset (Finset ℕ)} {φ : ℕ → ℕ}
    (hφ : SimpMap K L φ) {x : ℕ → ℝ} (hx : x ∈ realization K) :
    simpMapReal K φ x ∈ realization L := by
  rcases hx with ⟨hnn, σ, hσ, hzero, hsum⟩
  have hσv : σ ⊆ verts K := fun i hi => mem_verts.mpr ⟨σ, hσ, hi⟩
  refine ⟨fun j => Finset.sum_nonneg fun i _ => by split_ifs; exacts [hnn i, le_rfl],
    σ.image φ, hφ σ hσ, ?_, ?_⟩
  · intro j hj
    refine Finset.sum_eq_zero fun i _ => ?_
    by_cases hfi : φ i = j
    · rw [if_pos hfi]
      have hiσ : i ∉ σ := fun hi => hj (Finset.mem_image.mpr ⟨i, hi, hfi⟩)
      exact hzero i hiσ
    · rw [if_neg hfi]
  · calc ∑ j ∈ σ.image φ, simpMapReal K φ x j
        = ∑ j ∈ σ.image φ, ∑ i ∈ verts K, if φ i = j then x i else 0 := rfl
      _ = ∑ i ∈ verts K, ∑ j ∈ σ.image φ, if φ i = j then x i else 0 := Finset.sum_comm
      _ = ∑ i ∈ σ, ∑ j ∈ σ.image φ, if φ i = j then x i else 0 := by
          symm
          refine Finset.sum_subset hσv fun i _ hiσ => ?_
          simp [hzero i hiσ]
      _ = ∑ i ∈ σ, x i := by
          refine Finset.sum_congr rfl fun i hi => ?_
          rw [Finset.sum_eq_single (φ i)]
          · simp
          · intro j _ hne; exact if_neg (Ne.symm hne)
          · intro h; exact absurd (Finset.mem_image_of_mem φ hi) h
      _ = 1 := hsum

private noncomputable def simpMapCont (K L : Finset (Finset ℕ)) (φ : ℕ → ℕ)
    (hφ : SimpMap K L φ) : C(realization K, realization L) :=
  ⟨fun x => ⟨simpMapReal K φ x.1, simpMapReal_mem hφ x.2⟩,
    Continuous.subtype_mk ((simpMapReal_continuous K φ).comp continuous_subtype_val) _⟩

private lemma simpMapReal_zero_outside {K : Finset (Finset ℕ)} {φ : ℕ → ℕ}
    {x : ℕ → ℝ} {σ : Finset ℕ} (hzero : ∀ i ∉ σ, x i = 0) {j : ℕ} (hj : j ∉ σ.image φ) :
    simpMapReal K φ x j = 0 := by
  refine Finset.sum_eq_zero fun i _ => ?_
  by_cases h : φ i = j
  · rw [if_pos h]
    exact hzero i (fun hi => hj (Finset.mem_image.mpr ⟨i, hi, h⟩))
  · rw [if_neg h]

private lemma simpMapReal_comp {K L : Finset (Finset ℕ)} {φ ψ : ℕ → ℕ}
    (hφ : SimpMap K L φ) {x : ℕ → ℝ} (hx : x ∈ realization K) :
    simpMapReal L ψ (simpMapReal K φ x) = simpMapReal K (ψ ∘ φ) x := by
  rcases hx with ⟨_, σ, hσ, hzero, _⟩
  have hσv : σ ⊆ verts K := fun i hi => mem_verts.mpr ⟨σ, hσ, hi⟩
  have himg_v : σ.image φ ⊆ verts L := fun j hj => mem_verts.mpr ⟨σ.image φ, hφ σ hσ, hj⟩
  funext k
  unfold simpMapReal
  calc ∑ j ∈ verts L, (if ψ j = k then ∑ i ∈ verts K, (if φ i = j then x i else 0) else 0)
      = ∑ j ∈ verts L, ∑ i ∈ verts K, if ψ j = k ∧ φ i = j then x i else 0 := by
          refine Finset.sum_congr rfl fun j _ => ?_
          by_cases hj : ψ j = k
          · simp [hj]
          · simp [hj]
    _ = ∑ i ∈ verts K, ∑ j ∈ verts L, if ψ j = k ∧ φ i = j then x i else 0 := Finset.sum_comm
    _ = ∑ i ∈ σ, ∑ j ∈ verts L, if ψ j = k ∧ φ i = j then x i else 0 := by
          symm
          refine Finset.sum_subset hσv fun i _ hiσ => ?_
          simp [hzero i hiσ]
    _ = ∑ i ∈ σ, if ψ (φ i) = k then x i else 0 := by
          refine Finset.sum_congr rfl fun i hi => ?_
          have hmem : φ i ∈ verts L := himg_v (Finset.mem_image_of_mem φ hi)
          rw [Finset.sum_eq_single (φ i)]
          · simp
          · intro j _ hne; exact if_neg (fun h => hne h.2.symm)
          · intro h; exact absurd hmem h
    _ = ∑ i ∈ verts K, if ψ (φ i) = k then x i else 0 := by
          refine Finset.sum_subset hσv fun i _ hiσ => ?_
          simp [hzero i hiσ]

private lemma simpMapCont_comp {K L M : Finset (Finset ℕ)} {φ ψ : ℕ → ℕ}
    (hφ : SimpMap K L φ) (hψ : SimpMap L M ψ) :
    simpMapCont K M (ψ ∘ φ) (fun σ hσ => by
      rw [Finset.image_comp]; exact hψ _ (hφ σ hσ)) =
    (simpMapCont L M ψ hψ).comp (simpMapCont K L φ hφ) := by
  ext x i
  exact (congrFun (simpMapReal_comp hφ x.2) i).symm

private lemma simpMapCont_congr {K L : Finset (Finset ℕ)} {φ ψ : ℕ → ℕ}
    (hφ : SimpMap K L φ) (hψ : SimpMap K L ψ) (heq : ∀ u ∈ verts K, φ u = ψ u) :
    simpMapCont K L φ hφ = simpMapCont K L ψ hψ := by
  ext x j
  change simpMapReal K φ x.1 j = simpMapReal K ψ x.1 j
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [heq i hi]

/-! Straight-line homotopy in `realization L`. -/

private abbrev hC {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (h : X ≃ₜ Y) : C(X, Y) :=
  ⟨h, h.continuous⟩

private lemma homotopic_of_same_simplex {X : Type*} [TopologicalSpace X]
    {L : Finset (Finset ℕ)} {F G : C(X, realization L)}
    (hsame : ∀ x : X, ∃ τ ∈ L, (∀ i ∉ τ, (F x).1 i = 0) ∧ (∀ i ∉ τ, (G x).1 i = 0)) :
    F.Homotopic G := by
  let Hfun : unitInterval × X → ℕ → ℝ :=
    fun p i => (1 - (p.1 : ℝ)) * (F p.2).1 i + (p.1 : ℝ) * (G p.2).1 i
  have hmem : ∀ p : unitInterval × X, Hfun p ∈ realization L := by
    rintro ⟨t, x⟩
    obtain ⟨τ, hτ, hFz, hGz⟩ := hsame x
    have ht0 : 0 ≤ (t : ℝ) := t.2.1
    have ht1 : 0 ≤ 1 - (t : ℝ) := sub_nonneg.mpr t.2.2
    have hFnn : ∀ i, 0 ≤ (F x).1 i := (F x).2.1
    have hGnn : ∀ i, 0 ≤ (G x).1 i := (G x).2.1
    have hFsum : ∑ i ∈ τ, (F x).1 i = 1 := by
      rcases (F x).2 with ⟨_, σ, _, hσz, hσs⟩
      calc ∑ i ∈ τ, (F x).1 i
          = ∑ i ∈ τ ∪ σ, (F x).1 i :=
              Finset.sum_subset Finset.subset_union_left fun i _ hi => hFz i hi
        _ = ∑ i ∈ σ, (F x).1 i :=
              (Finset.sum_subset Finset.subset_union_right fun i _ hi => hσz i hi).symm
        _ = 1 := hσs
    have hGsum : ∑ i ∈ τ, (G x).1 i = 1 := by
      rcases (G x).2 with ⟨_, σ, _, hσz, hσs⟩
      calc ∑ i ∈ τ, (G x).1 i
          = ∑ i ∈ τ ∪ σ, (G x).1 i :=
              Finset.sum_subset Finset.subset_union_left fun i _ hi => hGz i hi
        _ = ∑ i ∈ σ, (G x).1 i :=
              (Finset.sum_subset Finset.subset_union_right fun i _ hi => hσz i hi).symm
        _ = 1 := hσs
    refine ⟨fun i => add_nonneg (mul_nonneg ht1 (hFnn i)) (mul_nonneg ht0 (hGnn i)),
      τ, hτ, fun i hi => by simp [Hfun, hFz i hi, hGz i hi], ?_⟩
    simp only [Hfun, Finset.sum_add_distrib, ← Finset.mul_sum, hFsum, hGsum]
    ring
  have hcont : Continuous (fun p : unitInterval × X => (⟨Hfun p, hmem p⟩ : realization L)) := by
    refine Continuous.subtype_mk (continuous_pi fun i => ?_) _
    have ht : Continuous (fun p : unitInterval × X => (p.1 : ℝ)) :=
      continuous_subtype_val.comp continuous_fst
    have hF : Continuous (fun p : unitInterval × X => (F p.2).1 i) :=
      (continuous_apply i).comp (continuous_subtype_val.comp (F.continuous.comp continuous_snd))
    have hG : Continuous (fun p : unitInterval × X => (G p.2).1 i) :=
      (continuous_apply i).comp (continuous_subtype_val.comp (G.continuous.comp continuous_snd))
    exact ((continuous_const.sub ht).mul hF).add (ht.mul hG)
  exact ⟨{
    toFun := fun p => ⟨Hfun p, hmem p⟩
    continuous_toFun := hcont
    map_zero_left := fun x => by ext i; simp [Hfun]
    map_one_left := fun x => by ext i; simp [Hfun]
  }⟩

private lemma homotopic_of_contiguous {K L : Finset (Finset ℕ)} {φ ψ : ℕ → ℕ}
    (hφ : SimpMap K L φ) (hψ : SimpMap K L ψ) (hcont : Contiguous K L φ ψ) :
    (simpMapCont K L φ hφ).Homotopic (simpMapCont K L ψ hψ) := by
  refine homotopic_of_same_simplex fun x => ?_
  rcases x.2 with ⟨_, σ, hσ, hzero, _⟩
  obtain ⟨τ, hτ, h1, h2⟩ := hcont σ hσ
  refine ⟨τ, hτ, fun j hj => simpMapReal_zero_outside hzero (fun h => hj (h1 h)),
    fun j hj => simpMapReal_zero_outside hzero (fun h => hj (h2 h))⟩

/-! `sdMap` and `minVertex` on iterated barycentric subdivisions. -/

private def sdMap (φ : ℕ → ℕ) (c : ℕ) : ℕ :=
  finsetCode ((codeToFinset c).image φ)

private lemma simpMap_sdMap {K L : Finset (Finset ℕ)} {φ : ℕ → ℕ} (hφ : SimpMap K L φ) :
    SimpMap (sd K) (sd L) (sdMap φ) := by
  intro τ hτ
  obtain ⟨C, hCK, hCne, hCch, rfl⟩ := mem_sd.mp hτ
  let D : Finset (Finset ℕ) := C.image (fun σ => σ.image φ)
  refine mem_sd.mpr ⟨D, ?_, hCne.image _, ?_, ?_⟩
  · intro σ' hσ'
    obtain ⟨σ, hσ, rfl⟩ := Finset.mem_image.mp hσ'
    exact hφ σ (hCK hσ)
  · intro a ha b hb
    obtain ⟨σ₁, hσ₁, rfl⟩ := Finset.mem_image.mp ha
    obtain ⟨σ₂, hσ₂, rfl⟩ := Finset.mem_image.mp hb
    rcases hCch σ₁ hσ₁ σ₂ hσ₂ with h12 | h21
    · exact Or.inl (Finset.image_subset_image h12)
    · exact Or.inr (Finset.image_subset_image h21)
  · ext c
    simp only [D, Finset.mem_image, sdMap]
    constructor
    · rintro ⟨_, ⟨σ, hσ, rfl⟩, rfl⟩
      exact ⟨finsetCode σ, ⟨σ, hσ, rfl⟩, by rw [codeToFinset_finsetCode]⟩
    · rintro ⟨_, ⟨σ, hσ, rfl⟩, rfl⟩
      exact ⟨σ.image φ, ⟨σ, hσ, rfl⟩, by rw [codeToFinset_finsetCode]⟩

private lemma simpMap_sdMap_iter {K L : Finset (Finset ℕ)} {φ : ℕ → ℕ} (hφ : SimpMap K L φ) :
    ∀ r : ℕ, SimpMap (sd^[r] K) (sd^[r] L) (sdMap^[r] φ)
  | 0 => hφ
  | r + 1 => by
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', Function.iterate_succ_apply']
    exact simpMap_sdMap (simpMap_sdMap_iter hφ r)

private lemma sdMap_homotopic {K L : Finset (Finset ℕ)} (hK : IsSimplicialComplex K)
    (hL : IsSimplicialComplex L) {φ : ℕ → ℕ} (hφ : SimpMap K L φ) :
    ((hC (baryHomeo L hL)).comp (simpMapCont (sd K) (sd L) (sdMap φ) (simpMap_sdMap hφ))).Homotopic
      ((simpMapCont K L φ hφ).comp (hC (baryHomeo K hK))) := by
  refine homotopic_of_same_simplex fun y => ?_
  rcases y.2 with ⟨_, τ, hτ, hzero, _⟩
  obtain ⟨C, hCK, hCne, hCch, rfl⟩ := mem_sd.mp hτ
  obtain ⟨σmax, hσmaxC, hσmax⟩ := chain_exists_max hCch hCne
  refine ⟨σmax.image φ, hφ σmax (hCK hσmaxC), ?_, ?_⟩
  · intro j hj
    change baryMap L (simpMapReal (sd K) (sdMap φ) y.1) j = 0
    refine Finset.sum_eq_zero fun ρ _ => ?_
    by_cases hjρ : j ∈ ρ
    · rw [if_pos hjρ]
      have hzero_ρ : simpMapReal (sd K) (sdMap φ) y.1 (finsetCode ρ) = 0 := by
        refine simpMapReal_zero_outside hzero fun hmem => ?_
        obtain ⟨c, hc, hce⟩ := Finset.mem_image.mp hmem
        obtain ⟨σ, hσC, rfl⟩ := Finset.mem_image.mp hc
        simp only [sdMap, codeToFinset_finsetCode] at hce
        have hρeq : σ.image φ = ρ := finsetCode_injective hce
        exact hj (Finset.image_subset_image (hσmax σ hσC) (hρeq ▸ hjρ))
      rw [hzero_ρ, zero_div]
    · rw [if_neg hjρ]
  · intro j hj
    change simpMapReal K φ (baryMap K y.1) j = 0
    refine simpMapReal_zero_outside ?_ hj
    intro i hi
    refine Finset.sum_eq_zero fun σ _ => ?_
    by_cases hiσ : i ∈ σ
    · rw [if_pos hiσ]
      have hσC : σ ∉ C := fun h => hi (hσmax σ h hiσ)
      have hnot : finsetCode σ ∉ C.image finsetCode := fun h => by
        obtain ⟨σ', hσ', heq⟩ := Finset.mem_image.mp h
        exact hσC (finsetCode_injective heq ▸ hσ')
      rw [hzero _ hnot, zero_div]
    · rw [if_neg hiσ]

private lemma sdMap_iter_homotopic {K L : Finset (Finset ℕ)} (hK : IsSimplicialComplex K)
    (hL : IsSimplicialComplex L) {φ : ℕ → ℕ} (hφ : SimpMap K L φ) :
    ∀ r : ℕ,
      ((hC (baryHomeoIter L hL r)).comp
        (simpMapCont (sd^[r] K) (sd^[r] L) (sdMap^[r] φ) (simpMap_sdMap_iter hφ r))).Homotopic
      ((simpMapCont K L φ hφ).comp (hC (baryHomeoIter K hK r)))
  | 0 => ContinuousMap.Homotopic.refl _
  | r + 1 => by
    let eK := Homeomorph.setCongr (congrArg realization (Function.iterate_succ_apply' sd r K))
    let eL := Homeomorph.setCongr (congrArg realization (Function.iterate_succ_apply' sd r L))
    have hK' := isSimplicialComplex_sd_iter hK r
    have hL' := isSimplicialComplex_sd_iter hL r
    have hφr := simpMap_sdMap_iter hφ r
    have hcomm_e : (hC eL).comp
        (simpMapCont (sd^[r + 1] K) (sd^[r + 1] L) (sdMap^[r + 1] φ) (simpMap_sdMap_iter hφ (r + 1))) =
        (simpMapCont (sd (sd^[r] K)) (sd (sd^[r] L)) (sdMap (sdMap^[r] φ)) (simpMap_sdMap hφr)).comp
          (hC eK) := by
      ext x j
      change simpMapReal (sd^[r + 1] K) (sdMap^[r + 1] φ) x.1 j =
        simpMapReal (sd (sd^[r] K)) (sdMap (sdMap^[r] φ)) x.1 j
      generalize x.1 = y
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    have h1 : ((hC (baryHomeo (sd^[r] L) hL')).comp
        (simpMapCont (sd (sd^[r] K)) (sd (sd^[r] L)) (sdMap (sdMap^[r] φ)) (simpMap_sdMap hφr))).Homotopic
        ((simpMapCont (sd^[r] K) (sd^[r] L) (sdMap^[r] φ) hφr).comp
          (hC (baryHomeo (sd^[r] K) hK'))) :=
      sdMap_homotopic hK' hL' hφr
    have h2 : ((hC (baryHomeoIter L hL r)).comp
        (simpMapCont (sd^[r] K) (sd^[r] L) (sdMap^[r] φ) hφr)).Homotopic
        ((simpMapCont K L φ hφ).comp (hC (baryHomeoIter K hK r))) :=
      sdMap_iter_homotopic hK hL hφ r
    have hstep1 : ((hC (baryHomeoIter L hL (r + 1))).comp
        (simpMapCont (sd^[r + 1] K) (sd^[r + 1] L) (sdMap^[r + 1] φ)
          (simpMap_sdMap_iter hφ (r + 1)))) =
        (hC (baryHomeoIter L hL r)).comp
          (((hC (baryHomeo (sd^[r] L) hL')).comp
            (simpMapCont (sd (sd^[r] K)) (sd (sd^[r] L)) (sdMap (sdMap^[r] φ))
              (simpMap_sdMap hφr))).comp (hC eK)) := by
      ext x j
      have hce := congrArg (fun f : C(realization (sd^[r + 1] K), realization (sd (sd^[r] L))) => f x) hcomm_e
      change (baryHomeoIter L hL r (baryHomeo (sd^[r] L) hL' (eL (simpMapCont _ _ _ _ x)))).1 j = _
      rw [show eL (simpMapCont (sd^[r + 1] K) (sd^[r + 1] L) (sdMap^[r + 1] φ)
          (simpMap_sdMap_iter hφ (r + 1)) x) =
        simpMapCont (sd (sd^[r] K)) (sd (sd^[r] L)) (sdMap (sdMap^[r] φ))
          (simpMap_sdMap hφr) (eK x) from hce]
      rfl
    rw [hstep1]
    have hA := (ContinuousMap.Homotopic.refl (hC (baryHomeoIter L hL r))).comp
      (h1.comp (ContinuousMap.Homotopic.refl (hC eK)))
    have hB := h2.comp (ContinuousMap.Homotopic.refl
      ((hC (baryHomeo (sd^[r] K) hK')).comp (hC eK)))
    have hassoc1 : (hC (baryHomeoIter L hL r)).comp
        (((simpMapCont (sd^[r] K) (sd^[r] L) (sdMap^[r] φ) hφr).comp
          (hC (baryHomeo (sd^[r] K) hK'))).comp (hC eK)) =
        ((hC (baryHomeoIter L hL r)).comp
          (simpMapCont (sd^[r] K) (sd^[r] L) (sdMap^[r] φ) hφr)).comp
          ((hC (baryHomeo (sd^[r] K) hK')).comp (hC eK)) := by
      ext x i; rfl
    have hassoc2 : ((simpMapCont K L φ hφ).comp (hC (baryHomeoIter K hK r))).comp
        ((hC (baryHomeo (sd^[r] K) hK')).comp (hC eK)) =
        (simpMapCont K L φ hφ).comp (hC (baryHomeoIter K hK (r + 1))) := by
      ext x i; rfl
    rw [hassoc1] at hA
    rw [hassoc2] at hB
    exact hA.trans hB

private def minVertex (c : ℕ) : ℕ :=
  if h : (codeToFinset c).Nonempty then (codeToFinset c).min' h else 0

private lemma isMinVert_iff (c v : ℕ) : IsMinVert c v ↔ v = minVertex c := by
  unfold IsMinVert minVertex
  by_cases hne : (codeToFinset c).Nonempty
  · rw [dif_pos hne]
    have hc0 : c ≠ 0 := by
      intro hc
      rw [hc, codeToFinset_zero] at hne
      exact Finset.not_nonempty_empty hne
    constructor
    · rintro (⟨h0, _⟩ | ⟨hb, hmin⟩)
      · exact absurd h0 hc0
      · apply le_antisymm
        · by_contra hlt
          push Not at hlt
          exact hmin _ hlt (mem_codeToFinset.mp (Finset.min'_mem _ hne))
        · exact Finset.min'_le _ _ (mem_codeToFinset.mpr hb)
    · rintro rfl
      right
      refine ⟨mem_codeToFinset.mp (Finset.min'_mem _ hne), fun u hu hbit => ?_⟩
      have hle := Finset.min'_le _ u (mem_codeToFinset.mpr hbit)
      omega
  · rw [dif_neg hne]
    rw [Finset.not_nonempty_iff_eq_empty] at hne
    have hc0 : c = 0 := by
      have := congrArg finsetCode hne
      rw [finsetCode_codeToFinset, finsetCode, Finset.sum_empty] at this
      exact this
    subst hc0
    simp

private lemma isMinVertIter_iff (r u v : ℕ) :
    IsMinVertIter r u v ↔ v = minVertex^[r] u := by
  constructor
  · rintro ⟨s, h0, hr, hstep⟩
    have hiter : ∀ i, i ≤ r → Nat.beta s i = minVertex^[i] u := by
      intro i hi
      induction i with
      | zero => simpa using h0
      | succ i ih =>
        have hst := (isMinVert_iff _ _).mp (hstep i (by omega))
        rw [hst, ih (by omega), Function.iterate_succ_apply']
    rw [← hr, hiter r le_rfl]
  · rintro rfl
    obtain ⟨s, hs⟩ := exists_beta_of_fun (r + 1) (fun i => minVertex^[i] u)
    refine ⟨s, hs 0 (by omega), hs r (by omega), fun i hi => ?_⟩
    rw [hs i (by omega), hs (i + 1) (by omega), isMinVert_iff, Function.iterate_succ_apply']

private lemma minVertex_mem {σ : Finset ℕ} (hσ : σ.Nonempty) :
    minVertex (finsetCode σ) ∈ σ := by
  unfold minVertex
  have hne : (codeToFinset (finsetCode σ)).Nonempty := by rwa [codeToFinset_finsetCode]
  rw [dif_pos hne]
  have hm := Finset.min'_mem (codeToFinset (finsetCode σ)) hne
  simpa [codeToFinset_finsetCode] using hm

private lemma simpMap_minVertex {K : Finset (Finset ℕ)} (hK : IsSimplicialComplex K) :
    SimpMap (sd K) K minVertex := by
  intro τ hτ
  obtain ⟨C, hCK, hCne, hCch, rfl⟩ := mem_sd.mp hτ
  obtain ⟨σmax, hσmaxC, hσmax⟩ := chain_exists_max hCch hCne
  have hsub : (C.image finsetCode).image minVertex ⊆ σmax := by
    intro v hv
    obtain ⟨c, hc, rfl⟩ := Finset.mem_image.mp hv
    obtain ⟨σ, hσC, rfl⟩ := Finset.mem_image.mp hc
    exact hσmax σ hσC (minVertex_mem (hK σ (hCK hσC)).1)
  exact (hK σmax (hCK hσmaxC)).2 _ hsub ((hCne.image _).image _)

private lemma simpMap_minVertex_iter {K : Finset (Finset ℕ)} (hK : IsSimplicialComplex K) :
    ∀ r : ℕ, SimpMap (sd^[r] K) K (minVertex^[r])
  | 0 => fun σ hσ => by simpa using hσ
  | r + 1 => by
    rw [Function.iterate_succ_apply', Function.iterate_succ]
    intro τ hτ
    rw [Finset.image_comp]
    exact simpMap_minVertex_iter hK r _ (simpMap_minVertex (isSimplicialComplex_sd_iter hK r) τ hτ)

private lemma minVertex_homotopic {K : Finset (Finset ℕ)} (hK : IsSimplicialComplex K) :
    (simpMapCont (sd K) K minVertex (simpMap_minVertex hK)).Homotopic
      (hC (baryHomeo K hK)) := by
  refine homotopic_of_same_simplex fun y => ?_
  rcases y.2 with ⟨_, τ, hτ, hzero, _⟩
  obtain ⟨C, hCK, hCne, hCch, rfl⟩ := mem_sd.mp hτ
  obtain ⟨σmax, hσmaxC, hσmax⟩ := chain_exists_max hCch hCne
  have hsub : (C.image finsetCode).image minVertex ⊆ σmax := by
    intro v hv
    obtain ⟨c, hc, rfl⟩ := Finset.mem_image.mp hv
    obtain ⟨σ, hσC, rfl⟩ := Finset.mem_image.mp hc
    exact hσmax σ hσC (minVertex_mem (hK σ (hCK hσC)).1)
  refine ⟨σmax, hCK hσmaxC,
    fun i hi => simpMapReal_zero_outside hzero (fun h => hi (hsub h)), fun i hi => ?_⟩
  change baryMap K y.1 i = 0
  refine Finset.sum_eq_zero fun σ _ => ?_
  by_cases hiσ : i ∈ σ
  · rw [if_pos hiσ]
    have hσC : σ ∉ C := fun h => hi (hσmax σ h hiσ)
    have hnot : finsetCode σ ∉ C.image finsetCode := fun h => by
      obtain ⟨σ', hσ', heq⟩ := Finset.mem_image.mp h
      exact hσC (finsetCode_injective heq ▸ hσ')
    rw [hzero _ hnot, zero_div]
  · rw [if_neg hiσ]

private lemma minVertex_iter_homotopic {K : Finset (Finset ℕ)} (hK : IsSimplicialComplex K) :
    ∀ r : ℕ,
      (simpMapCont (sd^[r] K) K (minVertex^[r]) (simpMap_minVertex_iter hK r)).Homotopic
        (hC (baryHomeoIter K hK r))
  | 0 => by
    refine homotopic_of_same_simplex fun x => ?_
    rcases x.2 with ⟨_, σ, hσ, hzero, _⟩
    refine ⟨σ, hσ, fun i hi => simpMapReal_zero_outside hzero (by simpa using hi), hzero⟩
  | r + 1 => by
    let eK := Homeomorph.setCongr (congrArg realization (Function.iterate_succ_apply' sd r K))
    have hKr := isSimplicialComplex_sd_iter hK r
    have hcomp : simpMapCont (sd^[r + 1] K) K (minVertex^[r + 1]) (simpMap_minVertex_iter hK (r + 1)) =
        ((simpMapCont (sd^[r] K) K (minVertex^[r]) (simpMap_minVertex_iter hK r)).comp
          (simpMapCont (sd (sd^[r] K)) (sd^[r] K) minVertex (simpMap_minVertex hKr))).comp
            (hC eK) := by
      have h1 := simpMapCont_comp (simpMap_minVertex hKr) (simpMap_minVertex_iter hK r)
      ext x i
      have h1x := congrArg (fun f : C(realization (sd (sd^[r] K)), realization K) => (f (eK x)).1 i) h1
      change (simpMapCont (sd^[r + 1] K) K (minVertex^[r + 1]) (simpMap_minVertex_iter hK (r + 1)) x).1 i =
        (((simpMapCont (sd^[r] K) K (minVertex^[r]) (simpMap_minVertex_iter hK r)).comp
          (simpMapCont (sd (sd^[r] K)) (sd^[r] K) minVertex (simpMap_minVertex hKr))) (eK x)).1 i
      rw [← h1x]
      change simpMapReal (sd^[r + 1] K) (minVertex^[r + 1]) x.1 i =
        simpMapReal (sd (sd^[r] K)) (minVertex^[r] ∘ minVertex) x.1 i
      generalize x.1 = y
      rw [Function.iterate_succ_apply', Function.iterate_succ]
    rw [hcomp]
    have hstep := (minVertex_iter_homotopic hK r).comp (minVertex_homotopic hKr)
    exact hstep.comp (ContinuousMap.Homotopic.refl (hC eK))

private lemma minVertex_iter_pos :
    ∀ (r : ℕ) (K : Finset (Finset ℕ)), IsSimplicialComplex K →
      ∀ (y : ℕ → ℝ), (∀ u, 0 ≤ y u) →
      ∀ τ ∈ sd^[r] K, (∀ u ∈ τ, 0 < y u) →
      ∀ u ∈ τ, 0 < baryMapIter K r y (minVertex^[r] u)
  | 0, _, _, y, _, τ, _, hpos, u, hu => hpos u hu
  | r + 1, K, hK, y, hnn, τ, hτ, hpos, u, hu => by
    rw [Function.iterate_succ_apply'] at hτ
    obtain ⟨C, hCK, hCne, hCch, rfl⟩ := mem_sd.mp hτ
    obtain ⟨σmax, hσmaxC, hσmax⟩ := chain_exists_max hCch hCne
    obtain ⟨σ, hσC, rfl⟩ := Finset.mem_image.mp hu
    have hKr := isSimplicialComplex_sd_iter hK r
    have hmin_mem : minVertex (finsetCode σ) ∈ σmax :=
      hσmax σ hσC (minVertex_mem (hKr σ (hCK hσC)).1)
    have hnn' : ∀ w, 0 ≤ baryMap (sd^[r] K) y w := fun w =>
      Finset.sum_nonneg fun ρ _ => by
        split_ifs
        · exact div_nonneg (hnn _) (Nat.cast_nonneg _)
        · exact le_rfl
    have hpos' : ∀ w ∈ σmax, 0 < baryMap (sd^[r] K) y w := by
      intro w hw
      have hcard_pos : (0 : ℝ) < (σmax.card : ℝ) :=
        Nat.cast_pos.mpr (Finset.card_pos.mpr (hKr σmax (hCK hσmaxC)).1)
      have hy_pos : 0 < y (finsetCode σmax) := hpos _ (Finset.mem_image_of_mem finsetCode hσmaxC)
      calc 0 < y (finsetCode σmax) / (σmax.card : ℝ) := div_pos hy_pos hcard_pos
        _ = (if w ∈ σmax then y (finsetCode σmax) / (σmax.card : ℝ) else 0) := by rw [if_pos hw]
        _ ≤ ∑ ρ ∈ sd^[r] K, if w ∈ ρ then y (finsetCode ρ) / (ρ.card : ℝ) else 0 :=
            Finset.single_le_sum (f := fun ρ => if w ∈ ρ then y (finsetCode ρ) / (ρ.card : ℝ) else 0)
              (fun ρ _ => by
                split_ifs
                · exact div_nonneg (hnn _) (Nat.cast_nonneg _)
                · exact le_rfl) (hCK hσmaxC)
    change 0 < baryMapIter K r (baryMap (sd^[r] K) y) (minVertex^[r + 1] (finsetCode σ))
    rw [Function.iterate_succ_apply]
    exact minVertex_iter_pos r K hK (baryMap (sd^[r] K) y) hnn' σmax (hCK hσmaxC) hpos'
      (minVertex (finsetCode σ)) hmin_mem

/-!
## Part 7: Simplicial approximation for continuous maps and homotopies
-/

private noncomputable def baryCenter (τ : Finset ℕ) : ℕ → ℝ :=
  fun u => if u ∈ τ then 1 / (τ.card : ℝ) else 0

private lemma baryCenter_mem {K : Finset (Finset ℕ)} {τ : Finset ℕ}
    (hτ : τ ∈ K) (hne : τ.Nonempty) : baryCenter τ ∈ realization K := by
  have hpos : (0 : ℝ) < (τ.card : ℝ) := Nat.cast_pos.mpr (Finset.card_pos.mpr hne)
  refine ⟨fun u => by unfold baryCenter; split_ifs; exacts [div_nonneg zero_le_one hpos.le, le_rfl],
    τ, hτ, fun u hu => if_neg hu, ?_⟩
  have : ∑ u ∈ τ, baryCenter τ u = ∑ _u ∈ τ, (1 / (τ.card : ℝ)) :=
    Finset.sum_congr rfl fun u hu => if_pos hu
  rw [this, Finset.sum_const, nsmul_eq_mul, mul_one_div_cancel hpos.ne']

private lemma supp_mem_complex {L : Finset (Finset ℕ)} (hL : IsSimplicialComplex L)
    {y : ℕ → ℝ} (hy : y ∈ realization L) {S : Finset ℕ} (hSne : S.Nonempty)
    (hpos : ∀ w ∈ S, 0 < y w) : S ∈ L := by
  rcases hy with ⟨_, σ, hσ, hzero, _⟩
  have hsub : S ⊆ σ := by
    intro w hw
    by_contra hwσ
    linarith [hpos w hw, hzero w hwσ]
  exact (hL σ hσ).2 S hsub hSne

private lemma exists_pow_lt {d : ℕ} (hd1 : 1 ≤ d) {δ : ℝ} (hδ : 0 < δ) :
    ∃ r : ℕ, (((d : ℝ) - 1) / (d : ℝ)) ^ r < δ := by
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd1
  have hq0 : 0 ≤ ((d : ℝ) - 1) / (d : ℝ) := by
    have : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd1
    exact div_nonneg (by linarith) hd_pos.le
  have hq1 : ((d : ℝ) - 1) / (d : ℝ) < 1 := by
    rw [div_lt_one hd_pos]; linarith
  exact exists_pow_lt_of_lt_one hδ hq1

private lemma realization_proj_homeo (K : Finset (Finset ℕ)) :
    let V := verts K
    let proj : (ℕ → ℝ) → (V → ℝ) := fun x v => x v.1
    IsCompact (proj '' realization K) ∧
      ∃ (e : realization K ≃ₜ proj '' realization K),
        ∀ x : realization K, (e x).1 = proj x.1 := by
  intro V proj
  have hproj_cont : Continuous proj := continuous_pi fun v => continuous_apply v.1
  have hcomp : IsCompact (proj '' realization K) := (realization_isCompact K).image hproj_cont
  have hinj : Set.InjOn proj (realization K) := by
    intro x hx y hy hxy
    funext i
    by_cases hi : i ∈ V
    · exact congrFun hxy ⟨i, hi⟩
    · rcases hx with ⟨_, σ₁, hσ₁, hz₁, _⟩
      rcases hy with ⟨_, σ₂, hσ₂, hz₂, _⟩
      rw [hz₁ i (fun h => hi (mem_verts.mpr ⟨σ₁, hσ₁, h⟩)),
        hz₂ i (fun h => hi (mem_verts.mpr ⟨σ₂, hσ₂, h⟩))]
  let f : realization K → proj '' realization K := fun x => ⟨proj x.1, ⟨x.1, x.2, rfl⟩⟩
  have hf_cont : Continuous f := Continuous.subtype_mk (hproj_cont.comp continuous_subtype_val) _
  have hf_bij : Function.Bijective f := by
    refine ⟨fun x y h => Subtype.ext (hinj x.2 y.2 (congrArg Subtype.val h)), ?_⟩
    rintro ⟨_, ⟨x, hx, rfl⟩⟩
    exact ⟨⟨x, hx⟩, rfl⟩
  exact ⟨hcomp, hf_cont.homeoOfEquivCompactToT2 (f := Equiv.ofBijective f hf_bij), fun _ => rfl⟩

private lemma simplicial_approx_map {K L : Finset (Finset ℕ)}
    (hK : IsSimplicialComplex K) (hL : IsSimplicialComplex L) (hKne : K.Nonempty)
    (F : C(realization K, realization L)) :
    ∃ (r : ℕ) (φ : ℕ → ℕ) (hφ : SimpMap (sd^[r] K) L φ),
      (simpMapCont (sd^[r] K) L φ hφ).Homotopic (F.comp (hC (baryHomeoIter K hK r))) := by
  classical
  let V := verts K
  let proj : (ℕ → ℝ) → (V → ℝ) := fun x v => x v.1
  obtain ⟨hcomp, eK, heK⟩ := realization_proj_homeo K
  let F' : (V → ℝ) → realization L := fun z =>
    if hz : z ∈ proj '' realization K then F (eK.symm ⟨z, hz⟩) else
      F ⟨baryCenter hKne.choose, baryCenter_mem hKne.choose_spec (hK _ hKne.choose_spec).1⟩
  let U : ℕ → Set (V → ℝ) := fun w =>
    {z | ∃ hz : z ∈ proj '' realization K, 0 < (F (eK.symm ⟨z, hz⟩)).1 w}
  have hU_open_sub : ∀ w : ℕ, IsOpen {z : proj '' realization K | 0 < (F (eK.symm z)).1 w} := by
    intro w
    exact isOpen_lt continuous_const
      ((continuous_apply w).comp (continuous_subtype_val.comp (F.continuous.comp eK.symm.continuous)))
  have hU_open : ∀ w : ℕ, ∃ O : Set (V → ℝ), IsOpen O ∧
      ∀ z (hz : z ∈ proj '' realization K), z ∈ O ↔ 0 < (F (eK.symm ⟨z, hz⟩)).1 w := by
    intro w
    obtain ⟨O, hOopen, hOeq⟩ := isOpen_induced_iff.mp (hU_open_sub w)
    refine ⟨O, hOopen, fun z hz => ?_⟩
    have := Set.ext_iff.mp hOeq ⟨z, hz⟩
    simpa using this
  choose O hOopen hOiff using hU_open
  have hcover : proj '' realization K ⊆ ⋃ w : ℕ, O w := by
    rintro z hz
    rcases (F (eK.symm ⟨z, hz⟩)).2 with ⟨hnn, σ, hσ, hzero, hsum⟩
    have hex : ∃ w ∈ σ, 0 < (F (eK.symm ⟨z, hz⟩)).1 w := by
      by_contra h
      push Not at h
      have : ∑ w ∈ σ, (F (eK.symm ⟨z, hz⟩)).1 w = 0 :=
        Finset.sum_eq_zero fun w hw => le_antisymm (h w hw) (hnn w)
      linarith
    obtain ⟨w, _, hw⟩ := hex
    exact Set.mem_iUnion.mpr ⟨w, (hOiff w z hz).mpr hw⟩
  obtain ⟨δ, hδpos, hleb⟩ :=
    Metric.uniformity_basis_dist.lebesgue_number_lemma hcomp hOopen hcover
  let d : ℕ := K.sup Finset.card
  have hd : ∀ σ ∈ K, σ.card ≤ d := fun σ hσ => Finset.le_sup hσ
  have hd1 : 1 ≤ d :=
    (Nat.succ_le_of_lt (Finset.card_pos.mpr (hK _ hKne.choose_spec).1)).trans
      (hd _ hKne.choose_spec)
  obtain ⟨r, hr⟩ := exists_pow_lt hd1 hδpos
  have hchoice : ∀ u ∈ verts (sd^[r] K), ∃ w : ℕ,
      Metric.ball (proj (baryCoord K r u)) δ ⊆ O w := by
    intro u hu
    obtain ⟨τ, hτ, huτ⟩ := mem_verts.mp hu
    have hbu_mem : baryCoord K r u ∈ realization K := by
      refine baryMapIter_mem K hK r ?_
      refine ⟨fun j => by unfold stdBasis; split_ifs <;> norm_num, τ, hτ,
        fun j hj => if_neg (fun (h : j = u) => hj (h ▸ huτ)), ?_⟩
      rw [Finset.sum_eq_single u]
      · simp [stdBasis]
      · intro j _ hne; simp [stdBasis, hne]
      · intro h; exact absurd huτ h
    obtain ⟨w, hw⟩ := hleb (proj (baryCoord K r u)) ⟨baryCoord K r u, hbu_mem, rfl⟩
    refine ⟨w, fun z hz => hw ?_⟩
    change dist (proj (baryCoord K r u)) z < δ
    simpa [Metric.mem_ball, dist_comm] using hz
  let φ : ℕ → ℕ := fun u => if hu : u ∈ verts (sd^[r] K) then (hchoice u hu).choose else 0
  have hφ_prop : ∀ u (hu : u ∈ verts (sd^[r] K)),
      Metric.ball (proj (baryCoord K r u)) δ ⊆ O (φ u) := by
    intro u hu
    simp only [φ, dif_pos hu]
    exact (hchoice u hu).choose_spec
  have hstar_pos : ∀ {y : realization (sd^[r] K)} {τ : Finset ℕ},
      τ ∈ sd^[r] K → (∀ u ∉ τ, y.1 u = 0) → (∑ u ∈ τ, y.1 u = 1) →
      ∀ u ∈ τ, 0 < (F (baryHomeoIter K hK r y)).1 (φ u) := by
    intro y τ hτ hyz hys u hu
    have huV : u ∈ verts (sd^[r] K) := mem_verts.mpr ⟨τ, hτ, hu⟩
    have hby_val : (baryHomeoIter K hK r y).1 = baryMapIter K r y.1 := baryHomeoIter_val K hK r y
    have hdist : dist (proj (baryMapIter K r y.1)) (proj (baryCoord K r u)) < δ := by
      rw [dist_pi_lt_iff hδpos]
      intro v
      rw [Real.dist_eq]
      exact lt_of_le_of_lt
        (baryMapIter_dist_vertex hK hd hd1 r hτ y.2.1 hyz hys hu v.1) hr
    have hmemO : proj (baryMapIter K r y.1) ∈ O (φ u) := hφ_prop u huV hdist
    have hz : proj (baryMapIter K r y.1) ∈ proj '' realization K :=
      ⟨(baryHomeoIter K hK r y).1, (baryHomeoIter K hK r y).2, by rw [hby_val]⟩
    have hpos := (hOiff (φ u) _ hz).mp hmemO
    have heq_pt : eK.symm ⟨proj (baryMapIter K r y.1), hz⟩ = baryHomeoIter K hK r y := by
      apply eK.injective
      rw [eK.apply_symm_apply]
      ext v
      exact (congrFun (heK (baryHomeoIter K hK r y)) v).trans (by rw [hby_val]) |>.symm
    rwa [heq_pt] at hpos
  have hφ_simp : SimpMap (sd^[r] K) L φ := by
    intro τ hτ
    have hτne : τ.Nonempty := (isSimplicialComplex_sd_iter hK r τ hτ).1
    let y : realization (sd^[r] K) := ⟨baryCenter τ, baryCenter_mem hτ hτne⟩
    have hys : ∑ u ∈ τ, y.1 u = 1 := by
      have hpos : (0 : ℝ) < (τ.card : ℝ) := Nat.cast_pos.mpr (Finset.card_pos.mpr hτne)
      have : ∑ u ∈ τ, y.1 u = ∑ _u ∈ τ, (1 / (τ.card : ℝ)) :=
        Finset.sum_congr rfl fun u hu => if_pos hu
      rw [this, Finset.sum_const, nsmul_eq_mul, mul_one_div_cancel hpos.ne']
    refine supp_mem_complex hL (F (baryHomeoIter K hK r y)).2 (hτne.image φ) ?_
    intro w hw
    obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hw
    exact hstar_pos hτ (fun v hv => if_neg hv) hys u hu
  refine ⟨r, φ, hφ_simp, homotopic_of_same_simplex fun y => ?_⟩
  rcases y.2 with ⟨_, τ, hτ, hyz, hys⟩
  rcases (F (baryHomeoIter K hK r y)).2 with ⟨_, σ, hσ, hFz, _⟩
  refine ⟨σ, hσ, ?_, hFz⟩
  intro w hw
  refine simpMapReal_zero_outside hyz fun hmem => ?_
  obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hmem
  have hpos := hstar_pos hτ hyz hys u hu
  linarith [hFz (φ u) hw]

private lemma simplicial_approx_homotopy {K L : Finset (Finset ℕ)}
    (hK : IsSimplicialComplex K) (hL : IsSimplicialComplex L) (hKne : K.Nonempty)
    (m : ℕ) {g₀ : ℕ → ℕ} (hg₀ : SimpMap (sd^[m] K) L g₀)
    {g₁ : ℕ → ℕ} (hg₁ : SimpMap (sd^[m] K) L g₁)
    (hHom : ((simpMapCont (sd^[m] K) L g₀ hg₀).comp (hC (baryHomeoIter K hK m).symm)).Homotopic
            ((simpMapCont (sd^[m] K) L g₁ hg₁).comp (hC (baryHomeoIter K hK m).symm))) :
    ∃ (c : ℕ) (N : ℕ) (fs : ℕ → ℕ → ℕ),
      (∀ i, i ≤ N → SimpMap (sd^[m + c] K) L (fs i)) ∧
      (∀ i, i < N → Contiguous (sd^[m + c] K) L (fs i) (fs (i + 1))) ∧
      Contiguous (sd^[m + c] K) L (g₀ ∘ minVertex^[c]) (fs 0) ∧
      Contiguous (sd^[m + c] K) L (fs N) (g₁ ∘ minVertex^[c]) := by
  classical
  obtain ⟨H⟩ := hHom
  let V := verts K
  let proj : (ℕ → ℝ) → (V → ℝ) := fun x v => x v.1
  obtain ⟨hcomp, eK, heK⟩ := realization_proj_homeo K
  have hcompP : IsCompact ((Set.univ : Set unitInterval) ×ˢ (proj '' realization K)) :=
    isCompact_univ.prod hcomp
  have hU_open_sub : ∀ w : ℕ,
      IsOpen {p : unitInterval × (proj '' realization K) | 0 < (H (p.1, eK.symm p.2)).1 w} := by
    intro w
    have hHcont : Continuous (fun p : unitInterval × (proj '' realization K) =>
        (H (p.1, eK.symm p.2)).1 w) :=
      (continuous_apply w).comp (continuous_subtype_val.comp
        (H.continuous.comp (continuous_fst.prodMk (eK.symm.continuous.comp continuous_snd))))
    exact isOpen_lt continuous_const hHcont
  have hU_open : ∀ w : ℕ, ∃ O : Set (unitInterval × (V → ℝ)), IsOpen O ∧
      ∀ (t : unitInterval) (z : V → ℝ) (hz : z ∈ proj '' realization K),
        (t, z) ∈ O ↔ 0 < (H (t, eK.symm ⟨z, hz⟩)).1 w := by
    intro w
    let eProd : (unitInterval × (proj '' realization K)) ≃ₜ
        ((Set.univ : Set unitInterval) ×ˢ (proj '' realization K)) :=
      { toFun := fun p => ⟨(p.1, p.2.1), Set.mem_univ _, p.2.2⟩
        invFun := fun q => (q.1.1, ⟨q.1.2, q.2.2⟩)
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl
        continuous_toFun := Continuous.subtype_mk
          (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd)) _
        continuous_invFun := (continuous_fst.comp continuous_subtype_val).prodMk
          (Continuous.subtype_mk (continuous_snd.comp continuous_subtype_val) _) }
    have hopen' : IsOpen {q : (Set.univ : Set unitInterval) ×ˢ (proj '' realization K) |
        0 < (H (q.1.1, eK.symm ⟨q.1.2, q.2.2⟩)).1 w} := by
      have := (hU_open_sub w).preimage eProd.symm.continuous
      exact this
    obtain ⟨O, hOopen, hOeq⟩ := isOpen_induced_iff.mp hopen'
    refine ⟨O, hOopen, fun t z hz => ?_⟩
    have := Set.ext_iff.mp hOeq ⟨(t, z), Set.mem_univ t, hz⟩
    simpa using this
  choose O hOopen hOiff using hU_open
  have hcover : (Set.univ : Set unitInterval) ×ˢ (proj '' realization K) ⊆ ⋃ w : ℕ, O w := by
    rintro ⟨t, z⟩ ⟨_, hz⟩
    rcases (H (t, eK.symm ⟨z, hz⟩)).2 with ⟨hnn, σ, hσ, _, hsum⟩
    have hex : ∃ w ∈ σ, 0 < (H (t, eK.symm ⟨z, hz⟩)).1 w := by
      by_contra h
      push Not at h
      have : ∑ w ∈ σ, (H (t, eK.symm ⟨z, hz⟩)).1 w = 0 :=
        Finset.sum_eq_zero fun w hw => le_antisymm (h w hw) (hnn w)
      linarith
    obtain ⟨w, _, hw⟩ := hex
    exact Set.mem_iUnion.mpr ⟨w, (hOiff w t z hz).mpr hw⟩
  obtain ⟨δ, hδpos, hleb⟩ :=
    Metric.uniformity_basis_dist.lebesgue_number_lemma hcompP hOopen hcover
  let d : ℕ := K.sup Finset.card
  have hd : ∀ σ ∈ K, σ.card ≤ d := fun σ hσ => Finset.le_sup hσ
  have hd1 : 1 ≤ d :=
    (Nat.succ_le_of_lt (Finset.card_pos.mpr (hK _ hKne.choose_spec).1)).trans
      (hd _ hKne.choose_spec)
  obtain ⟨r0, hr0⟩ := exists_pow_lt hd1 hδpos
  let c : ℕ := r0
  have hmc : (((d : ℝ) - 1) / (d : ℝ)) ^ (m + c) < δ := by
    have hq0 : 0 ≤ ((d : ℝ) - 1) / (d : ℝ) := by
      have : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd1
      exact div_nonneg (by linarith) (by positivity)
    have hq1 : ((d : ℝ) - 1) / (d : ℝ) ≤ 1 := by
      rw [div_le_one (by positivity : (0 : ℝ) < (d : ℝ))]; linarith
    calc (((d : ℝ) - 1) / (d : ℝ)) ^ (m + c)
        ≤ (((d : ℝ) - 1) / (d : ℝ)) ^ c := pow_le_pow_of_le_one hq0 hq1 (Nat.le_add_left c m)
      _ < δ := hr0
  obtain ⟨N, hN⟩ := exists_nat_gt (1 / δ)
  have hNpos : 1 ≤ N := by
    have : (0 : ℝ) < 1 / δ := by positivity
    have : (0 : ℝ) < (N : ℝ) := lt_trans this hN
    exact Nat.succ_le_of_lt (by exact_mod_cast this)
  have hNinv : (1 : ℝ) / (N : ℝ) < δ := by
    have hN0 : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hNpos
    rw [div_lt_iff₀ hN0]
    have := (div_lt_iff₀ hδpos).mp hN
    linarith
  let tPt (i : ℕ) : unitInterval :=
    ⟨min 1 ((i : ℝ) / (N : ℝ)),
      le_min zero_le_one (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)), min_le_left _ _⟩
  have htPt_eq : ∀ i, i ≤ N → (tPt i : ℝ) = (i : ℝ) / (N : ℝ) := by
    intro i hi
    have hN0 : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hNpos
    have hle : (i : ℝ) / (N : ℝ) ≤ 1 := by
      rw [div_le_one hN0]; exact_mod_cast hi
    exact min_eq_right hle
  have ht0 : tPt 0 = 0 := by ext; simp [tPt]
  have htN : tPt N = 1 := by
    ext
    rw [htPt_eq N le_rfl, div_self (by exact_mod_cast (Nat.pos_of_ne_zero (by omega)).ne')]
    rfl
  have hchoice : ∀ (i : ℕ) (u : ℕ), u ∈ verts (sd^[m + c] K) →
      ∃ w : ℕ, Metric.ball (tPt i, proj (baryCoord K (m + c) u)) δ ⊆ O w := by
    intro i u hu
    obtain ⟨τ, hτ, huτ⟩ := mem_verts.mp hu
    have hbu_mem : baryCoord K (m + c) u ∈ realization K := by
      refine baryMapIter_mem K hK (m + c) ?_
      refine ⟨fun j => by unfold stdBasis; split_ifs <;> norm_num, τ, hτ,
        fun j hj => if_neg (fun (h : j = u) => hj (h ▸ huτ)), ?_⟩
      rw [Finset.sum_eq_single u]
      · simp [stdBasis]
      · intro j _ hne; simp [stdBasis, hne]
      · intro h; exact absurd huτ h
    obtain ⟨w, hw⟩ := hleb (tPt i, proj (baryCoord K (m + c) u))
      ⟨Set.mem_univ _, baryCoord K (m + c) u, hbu_mem, rfl⟩
    refine ⟨w, fun q hq => hw ?_⟩
    change dist (tPt i, proj (baryCoord K (m + c) u)) q < δ
    simpa [Metric.mem_ball, dist_comm] using hq
  let fs : ℕ → ℕ → ℕ := fun i u =>
    if hu : u ∈ verts (sd^[m + c] K) then (hchoice i u hu).choose else 0
  have hfs_prop : ∀ i u (hu : u ∈ verts (sd^[m + c] K)),
      Metric.ball (tPt i, proj (baryCoord K (m + c) u)) δ ⊆ O (fs i u) := by
    intro i u hu
    simp only [fs, dif_pos hu]
    exact (hchoice i u hu).choose_spec
  have hH_pos : ∀ (i : ℕ) (t : unitInterval), |(t : ℝ) - (tPt i : ℝ)| < δ →
      ∀ {τ : Finset ℕ} (hτ : τ ∈ sd^[m + c] K) (y : realization (sd^[m + c] K)),
        (∀ u ∉ τ, y.1 u = 0) → (∑ u ∈ τ, y.1 u = 1) →
        ∀ u ∈ τ, 0 < (H (t, baryHomeoIter K hK (m + c) y)).1 (fs i u) := by
    intro i t ht τ hτ y hyz hys u hu
    have huV : u ∈ verts (sd^[m + c] K) := mem_verts.mpr ⟨τ, hτ, hu⟩
    have hby_val : (baryHomeoIter K hK (m + c) y).1 = baryMapIter K (m + c) y.1 :=
      baryHomeoIter_val K hK (m + c) y
    have hdist_x : dist (proj (baryMapIter K (m + c) y.1)) (proj (baryCoord K (m + c) u)) < δ := by
      rw [dist_pi_lt_iff hδpos]
      intro v
      rw [Real.dist_eq]
      exact lt_of_le_of_lt
        (baryMapIter_dist_vertex hK hd hd1 (m + c) hτ y.2.1 hyz hys hu v.1) hmc
    have hdist : dist (t, proj (baryMapIter K (m + c) y.1))
        (tPt i, proj (baryCoord K (m + c) u)) < δ := by
      rw [Prod.dist_eq, max_lt_iff]
      exact ⟨by simpa [Subtype.dist_eq, Real.dist_eq] using ht, hdist_x⟩
    have hmemO : (t, proj (baryMapIter K (m + c) y.1)) ∈ O (fs i u) := hfs_prop i u huV hdist
    have hz : proj (baryMapIter K (m + c) y.1) ∈ proj '' realization K :=
      ⟨(baryHomeoIter K hK (m + c) y).1, (baryHomeoIter K hK (m + c) y).2, by rw [hby_val]⟩
    have hpos := (hOiff (fs i u) t _ hz).mp hmemO
    have heq_pt : eK.symm ⟨proj (baryMapIter K (m + c) y.1), hz⟩ = baryHomeoIter K hK (m + c) y := by
      apply eK.injective
      rw [eK.apply_symm_apply]
      ext v
      exact (congrFun (heK (baryHomeoIter K hK (m + c) y)) v).trans (by rw [hby_val]) |>.symm
    rwa [heq_pt] at hpos
  have hfs_simp : ∀ i, i ≤ N → SimpMap (sd^[m + c] K) L (fs i) := by
    intro i _ τ hτ
    have hτne : τ.Nonempty := (isSimplicialComplex_sd_iter hK (m + c) τ hτ).1
    let y : realization (sd^[m + c] K) := ⟨baryCenter τ, baryCenter_mem hτ hτne⟩
    have hys : ∑ u ∈ τ, y.1 u = 1 := by
      have hpos : (0 : ℝ) < (τ.card : ℝ) := Nat.cast_pos.mpr (Finset.card_pos.mpr hτne)
      have : ∑ u ∈ τ, y.1 u = ∑ _u ∈ τ, (1 / (τ.card : ℝ)) :=
        Finset.sum_congr rfl fun u hu => if_pos hu
      rw [this, Finset.sum_const, nsmul_eq_mul, mul_one_div_cancel hpos.ne']
    refine supp_mem_complex hL (H (tPt i, baryHomeoIter K hK (m + c) y)).2 (hτne.image (fs i)) ?_
    intro w hw
    obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hw
    exact hH_pos i (tPt i) (by simpa using hδpos) hτ y (fun v hv => if_neg hv) hys u hu
  have hfs_contig : ∀ i, i < N → Contiguous (sd^[m + c] K) L (fs i) (fs (i + 1)) := by
    intro i hi τ hτ
    have hτne : τ.Nonempty := (isSimplicialComplex_sd_iter hK (m + c) τ hτ).1
    let y : realization (sd^[m + c] K) := ⟨baryCenter τ, baryCenter_mem hτ hτne⟩
    have hys : ∑ u ∈ τ, y.1 u = 1 := by
      have hpos : (0 : ℝ) < (τ.card : ℝ) := Nat.cast_pos.mpr (Finset.card_pos.mpr hτne)
      have : ∑ u ∈ τ, y.1 u = ∑ _u ∈ τ, (1 / (τ.card : ℝ)) :=
        Finset.sum_congr rfl fun u hu => if_pos hu
      rw [this, Finset.sum_const, nsmul_eq_mul, mul_one_div_cancel hpos.ne']
    have hN0 : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hNpos
    let tMid : unitInterval :=
      ⟨((i : ℝ) + 1 / 2) / (N : ℝ),
        div_nonneg (by positivity) hN0.le,
        by
          rw [div_le_one hN0]
          have : (i : ℝ) + 1 ≤ (N : ℝ) := by exact_mod_cast hi
          linarith⟩
    have ht1 : |(tMid : ℝ) - (tPt i : ℝ)| < δ := by
      rw [htPt_eq i (by omega)]
      have heq : ((i : ℝ) + 1 / 2) / (N : ℝ) - (i : ℝ) / (N : ℝ) = (1 / 2) * (1 / (N : ℝ)) := by ring
      change |((i : ℝ) + 1 / 2) / (N : ℝ) - (i : ℝ) / (N : ℝ)| < δ
      rw [heq, abs_of_pos (by positivity)]
      linarith
    have ht2 : |(tMid : ℝ) - (tPt (i + 1) : ℝ)| < δ := by
      rw [htPt_eq (i + 1) (by omega)]
      have heq : ((i : ℝ) + 1 / 2) / (N : ℝ) - ((i + 1 : ℕ) : ℝ) / (N : ℝ) =
          -((1 / 2) * (1 / (N : ℝ))) := by push_cast; ring
      change |((i : ℝ) + 1 / 2) / (N : ℝ) - ((i + 1 : ℕ) : ℝ) / (N : ℝ)| < δ
      rw [heq, abs_neg, abs_of_pos (by positivity)]
      linarith
    let S := τ.image (fs i) ∪ τ.image (fs (i + 1))
    have hSL : S ∈ L := by
      refine supp_mem_complex hL (H (tMid, baryHomeoIter K hK (m + c) y)).2
        ((hτne.image _).mono Finset.subset_union_left) ?_
      intro w hw
      rcases Finset.mem_union.mp hw with hw1 | hw2
      · obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hw1
        exact hH_pos i tMid ht1 hτ y (fun v hv => if_neg hv) hys u hu
      · obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hw2
        exact hH_pos (i + 1) tMid ht2 hτ y (fun v hv => if_neg hv) hys u hu
    exact ⟨S, hSL, Finset.subset_union_left, Finset.subset_union_right⟩
  have hend_pos : ∀ {g : ℕ → ℕ} (hg : SimpMap (sd^[m] K) L g) (τ : Finset ℕ) (hτ : τ ∈ sd^[m + c] K),
      let y : realization (sd^[m + c] K) := ⟨baryCenter τ, baryCenter_mem hτ
        (isSimplicialComplex_sd_iter hK (m + c) τ hτ).1⟩
      ∀ u ∈ τ, 0 < ((simpMapCont (sd^[m] K) L g hg).comp
        (hC (baryHomeoIter K hK m).symm) (baryHomeoIter K hK (m + c) y)).1
          (g (minVertex^[c] u)) := by
    intro g hg τ hτ y u hu
    have hτne : τ.Nonempty := (isSimplicialComplex_sd_iter hK (m + c) τ hτ).1
    have hsd : sd^[m + c] K = sd^[c] (sd^[m] K) := by rw [Nat.add_comm, Function.iterate_add_apply]
    have hτ' : τ ∈ sd^[c] (sd^[m] K) := hsd ▸ hτ
    have hy'mem : baryMapIter (sd^[m] K) c y.1 ∈ realization (sd^[m] K) :=
      baryMapIter_mem (sd^[m] K) (isSimplicialComplex_sd_iter hK m) c (hsd ▸ y.2)
    have hsymm_eq : (baryHomeoIter K hK m).symm (baryHomeoIter K hK (m + c) y) =
        ⟨baryMapIter (sd^[m] K) c y.1, hy'mem⟩ := by
      apply (baryHomeoIter K hK m).injective
      rw [(baryHomeoIter K hK m).apply_symm_apply]
      ext i
      rw [baryHomeoIter_val, baryHomeoIter_val, baryMapIter_add_apply]
    change 0 < simpMapReal (sd^[m] K) g
      ((baryHomeoIter K hK m).symm (baryHomeoIter K hK (m + c) y)).1 (g (minVertex^[c] u))
    rw [hsymm_eq]
    have hpos_v : 0 < baryMapIter (sd^[m] K) c y.1 (minVertex^[c] u) := by
      refine minVertex_iter_pos c (sd^[m] K) (isSimplicialComplex_sd_iter hK m) y.1 y.2.1 τ hτ' ?_ u hu
      intro v hv
      have hcard : (0 : ℝ) < (τ.card : ℝ) := Nat.cast_pos.mpr (Finset.card_pos.mpr hτne)
      change 0 < baryCenter τ v
      rw [baryCenter, if_pos hv]
      exact div_pos zero_lt_one hcard
    have hmv_v : minVertex^[c] u ∈ verts (sd^[m] K) := by
      have hmin_simp := simpMap_minVertex_iter (isSimplicialComplex_sd_iter hK m) c τ hτ'
      exact mem_verts.mpr ⟨τ.image (minVertex^[c]), hmin_simp, Finset.mem_image_of_mem _ hu⟩
    calc 0 < baryMapIter (sd^[m] K) c y.1 (minVertex^[c] u) := hpos_v
      _ = (if g (minVertex^[c] u) = g (minVertex^[c] u) then
            baryMapIter (sd^[m] K) c y.1 (minVertex^[c] u) else 0) := by rw [if_pos rfl]
      _ ≤ simpMapReal (sd^[m] K) g (baryMapIter (sd^[m] K) c y.1) (g (minVertex^[c] u)) :=
          Finset.single_le_sum
            (f := fun v => if g v = g (minVertex^[c] u) then baryMapIter (sd^[m] K) c y.1 v else 0)
            (fun v _ => by split_ifs; exacts [baryMapIter_nonneg _ _ _ y.2.1 v, le_rfl]) hmv_v
  have hcont0 : Contiguous (sd^[m + c] K) L (g₀ ∘ minVertex^[c]) (fs 0) := by
    intro τ hτ
    have hτne : τ.Nonempty := (isSimplicialComplex_sd_iter hK (m + c) τ hτ).1
    let y : realization (sd^[m + c] K) := ⟨baryCenter τ, baryCenter_mem hτ hτne⟩
    have hys : ∑ u ∈ τ, y.1 u = 1 := by
      have hpos : (0 : ℝ) < (τ.card : ℝ) := Nat.cast_pos.mpr (Finset.card_pos.mpr hτne)
      have : ∑ u ∈ τ, y.1 u = ∑ _u ∈ τ, (1 / (τ.card : ℝ)) :=
        Finset.sum_congr rfl fun u hu => if_pos hu
      rw [this, Finset.sum_const, nsmul_eq_mul, mul_one_div_cancel hpos.ne']
    let S := τ.image (g₀ ∘ minVertex^[c]) ∪ τ.image (fs 0)
    have hSL : S ∈ L := by
      refine supp_mem_complex hL (H (0, baryHomeoIter K hK (m + c) y)).2
        ((hτne.image _).mono Finset.subset_union_left) ?_
      intro w hw
      rcases Finset.mem_union.mp hw with hw1 | hw2
      · obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hw1
        have h0 := H.map_zero_left (baryHomeoIter K hK (m + c) y)
        change 0 < (H (0, baryHomeoIter K hK (m + c) y)).1 (g₀ (minVertex^[c] u))
        rw [show H (0, baryHomeoIter K hK (m + c) y) = _ from h0]
        exact hend_pos hg₀ τ hτ u hu
      · obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hw2
        rw [← ht0]
        exact hH_pos 0 (tPt 0) (by simpa using hδpos) hτ y (fun v hv => if_neg hv) hys u hu
    exact ⟨S, hSL, Finset.subset_union_left, Finset.subset_union_right⟩
  have hcontN : Contiguous (sd^[m + c] K) L (fs N) (g₁ ∘ minVertex^[c]) := by
    intro τ hτ
    have hτne : τ.Nonempty := (isSimplicialComplex_sd_iter hK (m + c) τ hτ).1
    let y : realization (sd^[m + c] K) := ⟨baryCenter τ, baryCenter_mem hτ hτne⟩
    have hys : ∑ u ∈ τ, y.1 u = 1 := by
      have hpos : (0 : ℝ) < (τ.card : ℝ) := Nat.cast_pos.mpr (Finset.card_pos.mpr hτne)
      have : ∑ u ∈ τ, y.1 u = ∑ _u ∈ τ, (1 / (τ.card : ℝ)) :=
        Finset.sum_congr rfl fun u hu => if_pos hu
      rw [this, Finset.sum_const, nsmul_eq_mul, mul_one_div_cancel hpos.ne']
    let S := τ.image (fs N) ∪ τ.image (g₁ ∘ minVertex^[c])
    have hSL : S ∈ L := by
      refine supp_mem_complex hL (H (1, baryHomeoIter K hK (m + c) y)).2
        ((hτne.image _).mono Finset.subset_union_left) ?_
      intro w hw
      rcases Finset.mem_union.mp hw with hw1 | hw2
      · obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hw1
        rw [← htN]
        exact hH_pos N (tPt N) (by simpa using hδpos) hτ y (fun v hv => if_neg hv) hys u hu
      · obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hw2
        have h1 := H.map_one_left (baryHomeoIter K hK (m + c) y)
        change 0 < (H (1, baryHomeoIter K hK (m + c) y)).1 (g₁ (minVertex^[c] u))
        rw [show H (1, baryHomeoIter K hK (m + c) y) = _ from h1]
        exact hend_pos hg₁ τ hτ u hu
    exact ⟨S, hSL, Finset.subset_union_left, Finset.subset_union_right⟩
  exact ⟨c, N, fs, hfs_simp, hfs_contig, hcont0, hcontN⟩

/-!
## Part 8: Bridging simplicial maps/chains with `SimplicialHECode` and proving `H1`
-/

private def mapCode (A : Finset (Finset ℕ)) (φ : ℕ → ℕ) : ℕ :=
  finsetCode ((verts A).image (fun u => Nat.pair u (φ u)))

private lemma testBit_mapCode (A : Finset (Finset ℕ)) (φ : ℕ → ℕ) (u v : ℕ) :
    (mapCode A φ).testBit (Nat.pair u v) = true ↔ u ∈ verts A ∧ φ u = v := by
  rw [mapCode, testBit_finsetCode, decide_eq_true_eq, Finset.mem_image]
  constructor
  · rintro ⟨u', hu', hp⟩
    have h := congrArg Nat.unpair hp
    rw [Nat.unpair_pair, Nat.unpair_pair] at h
    rcases Prod.mk.inj h with ⟨rfl, rfl⟩
    exact ⟨hu', rfl⟩
  · rintro ⟨hu, rfl⟩
    exact ⟨u, hu, rfl⟩

private lemma isSimpMapCode_of_simpMap {A B : Finset (Finset ℕ)} {φ : ℕ → ℕ}
    (hφ : SimpMap A B φ) : IsSimpMapCode (mapCode A φ) (complexCode A) (complexCode B) := by
  refine ⟨fun u hu => ?_, fun c hc => ?_⟩
  · have huV : u ∈ verts A := (isVertexCode_iff A u).mp hu
    obtain ⟨σ, hσ, huσ⟩ := mem_verts.mp huV
    refine ⟨φ u, (isVertexCode_iff B (φ u)).mpr (mem_verts.mpr ⟨σ.image φ, hφ σ hσ,
      Finset.mem_image_of_mem φ huσ⟩), (testBit_mapCode A φ u (φ u)).mpr ⟨huV, rfl⟩,
      fun v' hv' => ((testBit_mapCode A φ u v').mp hv').2.symm⟩
  · have hσ : codeToFinset c ∈ A := (testBit_complexCode A c).mp hc
    refine ⟨finsetCode ((codeToFinset c).image φ),
      (testBit_complexCode_finsetCode B _).mpr (hφ _ hσ), fun u hu v hv => ?_⟩
    have hu' : u ∈ codeToFinset c := mem_codeToFinset.mpr hu
    have hfv : φ u = v := ((testBit_mapCode A φ u v).mp hv).2
    rw [testBit_finsetCode, decide_eq_true_eq]
    exact Finset.mem_image.mpr ⟨u, hu', hfv⟩

private noncomputable def codeToFun (f _A_code : ℕ) (u : ℕ) : ℕ := by
  classical
  exact if h : ∃ v, f.testBit (Nat.pair u v) = true then h.choose else 0

private lemma codeToFun_spec {f : ℕ} {A B : Finset (Finset ℕ)}
    (hf : IsSimpMapCode f (complexCode A) (complexCode B)) {u v : ℕ}
    (hu : u ∈ verts A) (hbit : f.testBit (Nat.pair u v) = true) :
    codeToFun f (complexCode A) u = v := by
  classical
  have hex : ∃ w, f.testBit (Nat.pair u w) = true := ⟨v, hbit⟩
  have h1 : f.testBit (Nat.pair u (codeToFun f (complexCode A) u)) = true := by
    simp only [codeToFun, dif_pos hex]
    exact hex.choose_spec
  obtain ⟨v₀, _, _, huniq⟩ := hf.1 u ((isVertexCode_iff A u).mpr hu)
  exact (huniq _ h1).trans (huniq _ hbit).symm

private lemma codeToFun_bit {f : ℕ} {A B : Finset (Finset ℕ)}
    (hf : IsSimpMapCode f (complexCode A) (complexCode B)) {u : ℕ} (hu : u ∈ verts A) :
    f.testBit (Nat.pair u (codeToFun f (complexCode A) u)) = true := by
  obtain ⟨v, _, hbit, _⟩ := hf.1 u ((isVertexCode_iff A u).mpr hu)
  rwa [codeToFun_spec hf hu hbit]

private lemma simpMap_of_isSimpMapCode {f : ℕ} {A B : Finset (Finset ℕ)}
    (hA : IsSimplicialComplex A) (hB : IsSimplicialComplex B)
    (hf : IsSimpMapCode f (complexCode A) (complexCode B)) :
    SimpMap A B (codeToFun f (complexCode A)) := by
  intro σ hσ
  obtain ⟨τc, hτc, hsub⟩ := hf.2 (finsetCode σ) ((testBit_complexCode_finsetCode A σ).mpr hσ)
  have hτB : codeToFinset τc ∈ B := (testBit_complexCode B τc).mp hτc
  have himg : σ.image (codeToFun f (complexCode A)) ⊆ codeToFinset τc := by
    intro v hv
    obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hv
    have huV : u ∈ verts A := mem_verts.mpr ⟨σ, hσ, hu⟩
    have hbit := codeToFun_bit hf huV
    exact mem_codeToFinset.mpr
      (hsub u (by simp [testBit_finsetCode, hu]) _ hbit)
  exact (hB _ hτB).2 _ himg ((hA σ hσ).1.image _)

private lemma contiguous_of_isContiguousCode {f₁ f₂ : ℕ} {A B : Finset (Finset ℕ)}
    (hf₁ : IsSimpMapCode f₁ (complexCode A) (complexCode B))
    (hf₂ : IsSimpMapCode f₂ (complexCode A) (complexCode B))
    (hc : IsContiguousCode f₁ f₂ (complexCode A) (complexCode B)) :
    Contiguous A B (codeToFun f₁ (complexCode A)) (codeToFun f₂ (complexCode A)) := by
  intro σ hσ
  obtain ⟨τc, hτc, hsub⟩ := hc (finsetCode σ) ((testBit_complexCode_finsetCode A σ).mpr hσ)
  refine ⟨codeToFinset τc, (testBit_complexCode B τc).mp hτc, ?_, ?_⟩
  · intro v hv
    obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hv
    have huV : u ∈ verts A := mem_verts.mpr ⟨σ, hσ, hu⟩
    exact mem_codeToFinset.mpr
      ((hsub u (by simp [testBit_finsetCode, hu])).1 _ (codeToFun_bit hf₁ huV))
  · intro v hv
    obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hv
    have huV : u ∈ verts A := mem_verts.mpr ⟨σ, hσ, hu⟩
    exact mem_codeToFinset.mpr
      ((hsub u (by simp [testBit_finsetCode, hu])).2 _ (codeToFun_bit hf₂ huV))

private lemma isContiguousCode_of_contiguous {A B : Finset (Finset ℕ)} {φ ψ : ℕ → ℕ}
    (hc : Contiguous A B φ ψ) :
    IsContiguousCode (mapCode A φ) (mapCode A ψ) (complexCode A) (complexCode B) := by
  intro c hcA
  obtain ⟨τ, hτB, h1, h2⟩ := hc (codeToFinset c) ((testBit_complexCode A c).mp hcA)
  refine ⟨finsetCode τ, (testBit_complexCode_finsetCode B τ).mpr hτB, fun u hu => ?_⟩
  have hu' : u ∈ codeToFinset c := mem_codeToFinset.mpr hu
  refine ⟨fun v hv => ?_, fun v hv => ?_⟩
  · rw [testBit_finsetCode, decide_eq_true_eq]
    exact h1 (Finset.mem_image.mpr ⟨u, hu', ((testBit_mapCode A φ u v).mp hv).2⟩)
  · rw [testBit_finsetCode, decide_eq_true_eq]
    exact h2 (Finset.mem_image.mpr ⟨u, hu', ((testBit_mapCode A ψ u v).mp hv).2⟩)

private lemma isSdMapCode_of_simpMap {A B : Finset (Finset ℕ)} {φ : ℕ → ℕ}
    (hφ : SimpMap A B φ) :
    IsSdMapCode (mapCode (sd A) (sdMap φ)) (mapCode A φ) (complexCode A) (complexCode B) := by
  refine ⟨isSimpMapCode_of_simpMap hφ, fun c hc => ?_⟩
  have hσA : codeToFinset c ∈ A := (testBit_complexCode A c).mp hc
  have hcV : c ∈ verts (sd A) := by
    refine mem_verts.mpr ⟨{c}, ?_, Finset.mem_singleton_self c⟩
    refine mem_sd.mpr ⟨{codeToFinset c}, Finset.singleton_subset_iff.mpr hσA,
      Finset.singleton_nonempty _, by simp [IsChain], ?_⟩
    simp [finsetCode_codeToFinset]
  refine ⟨sdMap φ c, (testBit_complexCode_finsetCode B _).mpr (hφ _ hσA),
    (testBit_mapCode (sd A) (sdMap φ) c (sdMap φ c)).mpr ⟨hcV, rfl⟩,
    fun τ' hτ' => ((testBit_mapCode (sd A) (sdMap φ) c τ').mp hτ').2.symm, fun w => ?_⟩
  simp only [sdMap, testBit_finsetCode, decide_eq_true_eq, Finset.mem_image]
  constructor
  · rintro ⟨u, hu, rfl⟩
    have huV : u ∈ verts A := mem_verts.mpr ⟨codeToFinset c, hσA, hu⟩
    exact ⟨u, mem_codeToFinset.mp hu, (testBit_mapCode A φ u (φ u)).mpr ⟨huV, rfl⟩⟩
  · rintro ⟨u, hu, hv⟩
    exact ⟨u, mem_codeToFinset.mpr hu, ((testBit_mapCode A φ u w).mp hv).2⟩

private lemma isSdMapIterCode_of_simpMap {A B : Finset (Finset ℕ)} {φ : ℕ → ℕ}
    (hφ : SimpMap A B φ) (r : ℕ) :
    IsSdMapIterCode r (mapCode A φ) (mapCode (sd^[r] A) (sdMap^[r] φ))
      (complexCode A) (complexCode B) (complexCode (sd^[r] A)) (complexCode (sd^[r] B)) := by
  obtain ⟨sf, hsf⟩ := exists_beta_of_fun (r + 1) (fun i => mapCode (sd^[i] A) (sdMap^[i] φ))
  obtain ⟨sa, hsa⟩ := exists_beta_of_fun (r + 1) (fun i => complexCode (sd^[i] A))
  obtain ⟨sb, hsb⟩ := exists_beta_of_fun (r + 1) (fun i => complexCode (sd^[i] B))
  refine ⟨sf, sa, sb, hsf 0 (by omega), hsf r (by omega),
    hsa 0 (by omega), hsa r (by omega), hsb 0 (by omega), hsb r (by omega), fun i hi => ?_⟩
  rw [hsf i (by omega), hsf (i + 1) (by omega), hsa i (by omega), hsa (i + 1) (by omega),
    hsb i (by omega), hsb (i + 1) (by omega),
    Function.iterate_succ_apply' sd i A, Function.iterate_succ_apply' sd i B,
    Function.iterate_succ_apply' sdMap i φ]
  exact ⟨(isSdCode_iff _ _).mpr rfl, (isSdCode_iff _ _).mpr rfl,
    isSdMapCode_of_simpMap (simpMap_sdMap_iter hφ i)⟩

private lemma isSdMapCode_extract {f' f : ℕ} {A B : Finset (Finset ℕ)}
    (hA : IsSimplicialComplex A) (hB : IsSimplicialComplex B)
    (h : IsSdMapCode f' f (complexCode A) (complexCode B)) :
    IsSimpMapCode f' (complexCode (sd A)) (complexCode (sd B)) ∧
    ∀ c ∈ verts (sd A),
      codeToFun f' (complexCode (sd A)) c = sdMap (codeToFun f (complexCode A)) c := by
  rcases h with ⟨hf, hmap⟩
  have hφ : SimpMap A B (codeToFun f (complexCode A)) := simpMap_of_isSimpMapCode hA hB hf
  have hsd_vert : ∀ c, c ∈ verts (sd A) ↔ codeToFinset c ∈ A := by
    intro c
    constructor
    · intro hc
      obtain ⟨τ, hτ, hcτ⟩ := mem_verts.mp hc
      obtain ⟨C, hCA, _, _, rfl⟩ := mem_sd.mp hτ
      obtain ⟨σ, hσC, rfl⟩ := Finset.mem_image.mp hcτ
      rw [codeToFinset_finsetCode]
      exact hCA hσC
    · intro hσ
      refine mem_verts.mpr ⟨{c}, ?_, Finset.mem_singleton_self c⟩
      refine mem_sd.mpr ⟨{codeToFinset c}, Finset.singleton_subset_iff.mpr hσ,
        Finset.singleton_nonempty _, by simp [IsChain], by simp [finsetCode_codeToFinset]⟩
  have hsd_vertB : ∀ c, c ∈ verts (sd B) ↔ codeToFinset c ∈ B := by
    intro c
    constructor
    · intro hc
      obtain ⟨τ, hτ, hcτ⟩ := mem_verts.mp hc
      obtain ⟨C, hCB, _, _, rfl⟩ := mem_sd.mp hτ
      obtain ⟨σ, hσC, rfl⟩ := Finset.mem_image.mp hcτ
      rw [codeToFinset_finsetCode]
      exact hCB hσC
    · intro hσ
      refine mem_verts.mpr ⟨{c}, ?_, Finset.mem_singleton_self c⟩
      refine mem_sd.mpr ⟨{codeToFinset c}, Finset.singleton_subset_iff.mpr hσ,
        Finset.singleton_nonempty _, by simp [IsChain], by simp [finsetCode_codeToFinset]⟩
  have hval : ∀ c, c ∈ verts (sd A) →
      f'.testBit (Nat.pair c (sdMap (codeToFun f (complexCode A)) c)) = true ∧
      ∀ τ', f'.testBit (Nat.pair c τ') = true → τ' = sdMap (codeToFun f (complexCode A)) c := by
    intro c hc
    have hσA : codeToFinset c ∈ A := (hsd_vert c).mp hc
    obtain ⟨τ, _, hbit, huniq, hiff⟩ := hmap c ((testBit_complexCode A c).mpr hσA)
    have hτeq : τ = sdMap (codeToFun f (complexCode A)) c := by
      apply Nat.eq_of_testBit_eq
      intro w
      apply Bool.eq_iff_iff.mpr
      rw [hiff w, sdMap, testBit_finsetCode, decide_eq_true_eq, Finset.mem_image]
      constructor
      · rintro ⟨u, hu, hfw⟩
        have hu' : u ∈ codeToFinset c := mem_codeToFinset.mpr hu
        have huV : u ∈ verts A := mem_verts.mpr ⟨codeToFinset c, hσA, hu'⟩
        exact ⟨u, hu', codeToFun_spec hf huV hfw⟩
      · rintro ⟨u, hu, rfl⟩
        have huV : u ∈ verts A := mem_verts.mpr ⟨codeToFinset c, hσA, hu⟩
        exact ⟨u, mem_codeToFinset.mp hu, codeToFun_bit hf huV⟩
    rw [← hτeq]
    exact ⟨hbit, huniq⟩
  have hf' : IsSimpMapCode f' (complexCode (sd A)) (complexCode (sd B)) := by
    refine ⟨fun c hc => ?_, fun d hd => ?_⟩
    · have hcV : c ∈ verts (sd A) := (isVertexCode_iff (sd A) c).mp hc
      obtain ⟨hbit, huniq⟩ := hval c hcV
      have himgB : (codeToFinset c).image (codeToFun f (complexCode A)) ∈ B :=
        hφ _ ((hsd_vert c).mp hcV)
      refine ⟨sdMap (codeToFun f (complexCode A)) c,
        (isVertexCode_iff (sd B) _).mpr ((hsd_vertB _).mpr (by rwa [sdMap, codeToFinset_finsetCode])),
        hbit, huniq⟩
    · have hτ : codeToFinset d ∈ sd A := (testBit_complexCode (sd A) d).mp hd
      have himg : (codeToFinset d).image (sdMap (codeToFun f (complexCode A))) ∈ sd B :=
        simpMap_sdMap hφ _ hτ
      refine ⟨finsetCode ((codeToFinset d).image (sdMap (codeToFun f (complexCode A)))),
        (testBit_complexCode_finsetCode (sd B) _).mpr himg, fun c hc τ' hτ' => ?_⟩
      have hc' : c ∈ codeToFinset d := mem_codeToFinset.mpr hc
      have hcV : c ∈ verts (sd A) := mem_verts.mpr ⟨codeToFinset d, hτ, hc'⟩
      have hτeq : τ' = sdMap (codeToFun f (complexCode A)) c := (hval c hcV).2 τ' hτ'
      rw [testBit_finsetCode, decide_eq_true_eq, hτeq]
      exact Finset.mem_image_of_mem _ hc'
  refine ⟨hf', fun c hc => codeToFun_spec hf' hc (hval c hc).1⟩

private lemma isSdMapIterCode_extract {r f f' : ℕ} {A B : Finset (Finset ℕ)} {a' b' : ℕ}
    (hA : IsSimplicialComplex A) (hB : IsSimplicialComplex B)
    (hf : IsSimpMapCode f (complexCode A) (complexCode B))
    (h : IsSdMapIterCode r f f' (complexCode A) (complexCode B) a' b') :
    a' = complexCode (sd^[r] A) ∧ b' = complexCode (sd^[r] B) ∧
    IsSimpMapCode f' (complexCode (sd^[r] A)) (complexCode (sd^[r] B)) ∧
    ∀ u ∈ verts (sd^[r] A),
      codeToFun f' (complexCode (sd^[r] A)) u = sdMap^[r] (codeToFun f (complexCode A)) u := by
  rcases h with ⟨sf, sa, sb, hsf0, hsfr, hsa0, hsar, hsb0, hsbr, hstep⟩
  have hsa_eq : ∀ i, i ≤ r → Nat.beta sa i = complexCode (sd^[i] A) := by
    intro i hi
    induction i with
    | zero => simpa using hsa0
    | succ i ih =>
      have h1 := (hstep i (by omega)).1
      rw [ih (by omega)] at h1
      rw [Function.iterate_succ_apply']
      exact (isSdCode_iff _ _).mp h1
  have hsb_eq : ∀ i, i ≤ r → Nat.beta sb i = complexCode (sd^[i] B) := by
    intro i hi
    induction i with
    | zero => simpa using hsb0
    | succ i ih =>
      have h1 := (hstep i (by omega)).2.1
      rw [ih (by omega)] at h1
      rw [Function.iterate_succ_apply']
      exact (isSdCode_iff _ _).mp h1
  have hsf_prop : ∀ i, i ≤ r →
      IsSimpMapCode (Nat.beta sf i) (complexCode (sd^[i] A)) (complexCode (sd^[i] B)) ∧
      ∀ u ∈ verts (sd^[i] A),
        codeToFun (Nat.beta sf i) (complexCode (sd^[i] A)) u =
          sdMap^[i] (codeToFun f (complexCode A)) u := by
    intro i hi
    induction i with
    | zero =>
      refine ⟨by simpa [hsf0] using hf, fun _ _ => by simp [hsf0]⟩
    | succ i ih =>
      obtain ⟨_, hfun_i⟩ := ih (by omega)
      have hsdm := (hstep i (by omega)).2.2
      rw [hsa_eq i (by omega), hsb_eq i (by omega)] at hsdm
      obtain ⟨hsimp_next, hfun_next⟩ :=
        isSdMapCode_extract (isSimplicialComplex_sd_iter hA i)
          (isSimplicialComplex_sd_iter hB i) hsdm
      rw [Function.iterate_succ_apply' sd i A, Function.iterate_succ_apply' sd i B,
        Function.iterate_succ_apply' sdMap i]
      refine ⟨hsimp_next, fun u hu => ?_⟩
      rw [hfun_next u hu]
      have hσ : codeToFinset u ∈ sd^[i] A := by
        obtain ⟨τ, hτ, huτ⟩ := mem_verts.mp hu
        obtain ⟨C, hC, _, _, rfl⟩ := mem_sd.mp hτ
        obtain ⟨σ, hσC, rfl⟩ := Finset.mem_image.mp huτ
        rw [codeToFinset_finsetCode]
        exact hC hσC
      unfold sdMap
      congr 1
      refine Finset.image_congr fun x hx => ?_
      exact hfun_i x (mem_verts.mpr ⟨codeToFinset u, hσ, hx⟩)
  obtain ⟨hsimp_r, hfun_r⟩ := hsf_prop r le_rfl
  rw [hsfr] at hsimp_r hfun_r
  exact ⟨by rw [← hsar, hsa_eq r le_rfl], by rw [← hsbr, hsb_eq r le_rfl], hsimp_r, hfun_r⟩

private lemma simplicialHECode_iff {K L : Finset (Finset ℕ)}
    (hK : IsSimplicialComplex K) (hL : IsSimplicialComplex L) :
    Nonempty (ContinuousMap.HomotopyEquiv (realization K) (realization L)) ↔
      SimplicialHECode (complexCode K) (complexCode L) := by
  by_cases hK0 : K = ∅
  · subst hK0
    have hR0 : IsEmpty (realization ∅) := ⟨fun x => by rcases x.2 with ⟨_, σ, hσ, _⟩; simp at hσ⟩
    constructor
    · rintro ⟨e⟩
      have hL0 : L = ∅ := by
        by_contra hLne
        obtain ⟨σ, hσ⟩ := Finset.nonempty_iff_ne_empty.mpr hLne
        exact hR0.false (e.invFun ⟨baryCenter σ, baryCenter_mem hσ (hL σ hσ).1⟩)
      subst hL0
      exact Or.inl ⟨(complexCode_eq_zero_iff ∅).mpr rfl, (complexCode_eq_zero_iff ∅).mpr rfl⟩
    · rintro (⟨_, hl⟩ | ⟨hk, _⟩)
      · have hL0 : L = ∅ := (complexCode_eq_zero_iff L).mp hl
        subst hL0
        exact ⟨ContinuousMap.HomotopyEquiv.refl _⟩
      · exact absurd ((complexCode_eq_zero_iff ∅).mpr rfl) hk
  · by_cases hL0 : L = ∅
    · subst hL0
      have hR0 : IsEmpty (realization ∅) := ⟨fun x => by rcases x.2 with ⟨_, σ, hσ, _⟩; simp at hσ⟩
      have hKne : K.Nonempty := Finset.nonempty_iff_ne_empty.mpr hK0
      constructor
      · rintro ⟨e⟩
        exact (hR0.false (e.toFun ⟨baryCenter hKne.choose,
          baryCenter_mem hKne.choose_spec (hK _ hKne.choose_spec).1⟩)).elim
      · rintro (⟨hk, _⟩ | ⟨_, hl, _⟩)
        · exact absurd ((complexCode_eq_zero_iff K).mp hk) hK0
        · exact absurd ((complexCode_eq_zero_iff ∅).mpr rfl) hl
    · have hKne : K.Nonempty := Finset.nonempty_iff_ne_empty.mpr hK0
      have hLne : L.Nonempty := Finset.nonempty_iff_ne_empty.mpr hL0
      have hk_ne : complexCode K ≠ 0 := fun h => hK0 ((complexCode_eq_zero_iff K).mp h)
      have hl_ne : complexCode L ≠ 0 := fun h => hL0 ((complexCode_eq_zero_iff L).mp h)
      constructor
      · rintro ⟨e⟩
        obtain ⟨a, φ, hφ, hφ_hom⟩ := simplicial_approx_map hK hL hKne e.toFun
        obtain ⟨b, ψ, hψ, hψ_hom⟩ := simplicial_approx_map hL hK hLne e.invFun
        have hKa := isSimplicialComplex_sd_iter hK a
        have hLb := isSimplicialComplex_sd_iter hL b
        have hKab_eq : sd^[b] (sd^[a] K) = sd^[a + b] K := by
          rw [Nat.add_comm, Function.iterate_add_apply]
        have hLba_eq : sd^[a] (sd^[b] L) = sd^[b + a] L := by
          rw [Nat.add_comm, Function.iterate_add_apply]
        have hLba_eq' : sd^[a] (sd^[b] L) = sd^[a + b] L := by rw [hLba_eq, Nat.add_comm]
        have hφb : SimpMap (sd^[a + b] K) (sd^[b] L) (sdMap^[b] φ) := by
          rw [← hKab_eq]; exact simpMap_sdMap_iter hφ b
        have hψa : SimpMap (sd^[a + b] L) (sd^[a] K) (sdMap^[a] ψ) := by
          rw [← hLba_eq']; exact simpMap_sdMap_iter hψ a
        let gf : ℕ → ℕ := ψ ∘ (sdMap^[b] φ)
        let fg : ℕ → ℕ := φ ∘ (sdMap^[a] ψ)
        have hgf : SimpMap (sd^[a + b] K) K gf := fun σ hσ => by
          rw [Finset.image_comp]; exact hψ _ (hφb σ hσ)
        have hfg : SimpMap (sd^[a + b] L) L fg := fun σ hσ => by
          rw [Finset.image_comp]; exact hφ _ (hψa σ hσ)
        -- Show `|gf| ∘ bary_{K,a+b}^{-1} ≃ |minVertex^[a+b]| ∘ bary_{K,a+b}^{-1}`
        have hgf_hom : ((simpMapCont (sd^[a + b] K) K gf hgf).comp
            (hC (baryHomeoIter K hK (a + b)).symm)).Homotopic
            ((simpMapCont (sd^[a + b] K) K (minVertex^[a + b])
              (simpMap_minVertex_iter hK (a + b))).comp
              (hC (baryHomeoIter K hK (a + b)).symm)) := by
          have h1 : (simpMapCont (sd^[a + b] K) K gf hgf).Homotopic
              ((e.invFun.comp e.toFun).comp (hC (baryHomeoIter K hK (a + b)))) := by
            have hcomp_gf : simpMapCont (sd^[a + b] K) K gf hgf =
                (simpMapCont (sd^[b] L) K ψ hψ).comp
                  (simpMapCont (sd^[a + b] K) (sd^[b] L) (sdMap^[b] φ) hφb) :=
              simpMapCont_comp hφb hψ
            rw [hcomp_gf]
            have hstep1 : ((simpMapCont (sd^[b] L) K ψ hψ).comp
                (simpMapCont (sd^[a + b] K) (sd^[b] L) (sdMap^[b] φ) hφb)).Homotopic
                ((e.invFun.comp (hC (baryHomeoIter L hL b))).comp
                  (simpMapCont (sd^[a + b] K) (sd^[b] L) (sdMap^[b] φ) hφb)) :=
              hψ_hom.comp (ContinuousMap.Homotopic.refl _)
            let eKab := Homeomorph.setCongr (congrArg realization hKab_eq.symm)
            have hsd_hom : ((hC (baryHomeoIter L hL b)).comp
                (simpMapCont (sd^[a + b] K) (sd^[b] L) (sdMap^[b] φ) hφb)).Homotopic
                ((simpMapCont (sd^[a] K) L φ hφ).comp
                  ((hC (baryHomeoIter (sd^[a] K) hKa b)).comp (hC eKab))) := by
              have hbase := sdMap_iter_homotopic hKa hL hφ b
              have heq_l : (hC (baryHomeoIter L hL b)).comp
                  (simpMapCont (sd^[a + b] K) (sd^[b] L) (sdMap^[b] φ) hφb) =
                  ((hC (baryHomeoIter L hL b)).comp
                    (simpMapCont (sd^[b] (sd^[a] K)) (sd^[b] L) (sdMap^[b] φ)
                      (simpMap_sdMap_iter hφ b))).comp (hC eKab) := by
                ext x i
                refine congrFun (congrArg (fun z : realization (sd^[b] L) => (baryHomeoIter L hL b z).1)
                  (Subtype.ext ?_)) i
                funext j
                change simpMapReal (sd^[a + b] K) (sdMap^[b] φ) x.1 j =
                  simpMapReal (sd^[b] (sd^[a] K)) (sdMap^[b] φ) x.1 j
                generalize x.1 = y
                rw [hKab_eq]
              rw [heq_l]
              exact hbase.comp (ContinuousMap.Homotopic.refl (hC eKab))
            have hstep2 : ((e.invFun.comp (hC (baryHomeoIter L hL b))).comp
                (simpMapCont (sd^[a + b] K) (sd^[b] L) (sdMap^[b] φ) hφb)).Homotopic
                ((e.invFun.comp (simpMapCont (sd^[a] K) L φ hφ)).comp
                  ((hC (baryHomeoIter (sd^[a] K) hKa b)).comp (hC eKab))) := by
              exact (ContinuousMap.Homotopic.refl e.invFun).comp hsd_hom
            have hbary_comp : (hC (baryHomeoIter K hK a)).comp
                ((hC (baryHomeoIter (sd^[a] K) hKa b)).comp (hC eKab)) =
                (hC (baryHomeoIter K hK (a + b))) := by
              ext x i
              change (baryHomeoIter K hK a (baryHomeoIter (sd^[a] K) hKa b (eKab x))).1 i =
                (baryHomeoIter K hK (a + b) x).1 i
              rw [baryHomeoIter_val, baryHomeoIter_val, baryHomeoIter_val]
              exact (congrFun (baryMapIter_add_apply K a b x.1) i).symm
            have hstep3 : ((e.invFun.comp (simpMapCont (sd^[a] K) L φ hφ)).comp
                ((hC (baryHomeoIter (sd^[a] K) hKa b)).comp (hC eKab))).Homotopic
                ((e.invFun.comp e.toFun).comp (hC (baryHomeoIter K hK (a + b)))) := by
              rw [← hbary_comp]
              exact ((ContinuousMap.Homotopic.refl e.invFun).comp hφ_hom).comp
                (ContinuousMap.Homotopic.refl _)
            exact hstep1.trans (hstep2.trans hstep3)
          have h2 : ((e.invFun.comp e.toFun).comp (hC (baryHomeoIter K hK (a + b)))).Homotopic
              (hC (baryHomeoIter K hK (a + b))) := by
            exact e.left_inv.comp (ContinuousMap.Homotopic.refl _)
          have h3 : (simpMapCont (sd^[a + b] K) K gf hgf).Homotopic
              (simpMapCont (sd^[a + b] K) K (minVertex^[a + b])
                (simpMap_minVertex_iter hK (a + b))) :=
            h1.trans (h2.trans (minVertex_iter_homotopic hK (a + b)).symm)
          exact h3.comp (ContinuousMap.Homotopic.refl _)
        have hfg_hom : ((simpMapCont (sd^[a + b] L) L fg hfg).comp
            (hC (baryHomeoIter L hL (a + b)).symm)).Homotopic
            ((simpMapCont (sd^[a + b] L) L (minVertex^[a + b])
              (simpMap_minVertex_iter hL (a + b))).comp
              (hC (baryHomeoIter L hL (a + b)).symm)) := by
          have h1 : (simpMapCont (sd^[a + b] L) L fg hfg).Homotopic
              ((e.toFun.comp e.invFun).comp (hC (baryHomeoIter L hL (a + b)))) := by
            have hcomp_fg : simpMapCont (sd^[a + b] L) L fg hfg =
                (simpMapCont (sd^[a] K) L φ hφ).comp
                  (simpMapCont (sd^[a + b] L) (sd^[a] K) (sdMap^[a] ψ) hψa) :=
              simpMapCont_comp hψa hφ
            rw [hcomp_fg]
            have hstep1 : ((simpMapCont (sd^[a] K) L φ hφ).comp
                (simpMapCont (sd^[a + b] L) (sd^[a] K) (sdMap^[a] ψ) hψa)).Homotopic
                ((e.toFun.comp (hC (baryHomeoIter K hK a))).comp
                  (simpMapCont (sd^[a + b] L) (sd^[a] K) (sdMap^[a] ψ) hψa)) :=
              hφ_hom.comp (ContinuousMap.Homotopic.refl _)
            let eLba := Homeomorph.setCongr (congrArg realization hLba_eq'.symm)
            have hsd_hom : ((hC (baryHomeoIter K hK a)).comp
                (simpMapCont (sd^[a + b] L) (sd^[a] K) (sdMap^[a] ψ) hψa)).Homotopic
                ((simpMapCont (sd^[b] L) K ψ hψ).comp
                  ((hC (baryHomeoIter (sd^[b] L) hLb a)).comp (hC eLba))) := by
              have hbase := sdMap_iter_homotopic hLb hK hψ a
              have heq_l : (hC (baryHomeoIter K hK a)).comp
                  (simpMapCont (sd^[a + b] L) (sd^[a] K) (sdMap^[a] ψ) hψa) =
                  ((hC (baryHomeoIter K hK a)).comp
                    (simpMapCont (sd^[a] (sd^[b] L)) (sd^[a] K) (sdMap^[a] ψ)
                      (simpMap_sdMap_iter hψ a))).comp (hC eLba) := by
                ext x i
                refine congrFun (congrArg (fun z : realization (sd^[a] K) => (baryHomeoIter K hK a z).1)
                  (Subtype.ext ?_)) i
                funext j
                change simpMapReal (sd^[a + b] L) (sdMap^[a] ψ) x.1 j =
                  simpMapReal (sd^[a] (sd^[b] L)) (sdMap^[a] ψ) x.1 j
                generalize x.1 = y
                rw [hLba_eq']
              rw [heq_l]
              exact hbase.comp (ContinuousMap.Homotopic.refl (hC eLba))
            have hstep2 : ((e.toFun.comp (hC (baryHomeoIter K hK a))).comp
                (simpMapCont (sd^[a + b] L) (sd^[a] K) (sdMap^[a] ψ) hψa)).Homotopic
                ((e.toFun.comp (simpMapCont (sd^[b] L) K ψ hψ)).comp
                  ((hC (baryHomeoIter (sd^[b] L) hLb a)).comp (hC eLba))) := by
              exact (ContinuousMap.Homotopic.refl e.toFun).comp hsd_hom
            have hbary_comp : (hC (baryHomeoIter L hL b)).comp
                ((hC (baryHomeoIter (sd^[b] L) hLb a)).comp (hC eLba)) =
                (hC (baryHomeoIter L hL (a + b))) := by
              ext x i
              change (baryHomeoIter L hL b (baryHomeoIter (sd^[b] L) hLb a (eLba x))).1 i =
                (baryHomeoIter L hL (a + b) x).1 i
              rw [baryHomeoIter_val, baryHomeoIter_val, baryHomeoIter_val]
              change baryMapIter L b (baryMapIter (sd^[b] L) a x.1) i = baryMapIter L (a + b) x.1 i
              generalize x.1 = y
              rw [Nat.add_comm a b, baryMapIter_add_apply]
            have hstep3 : ((e.toFun.comp (simpMapCont (sd^[b] L) K ψ hψ)).comp
                ((hC (baryHomeoIter (sd^[b] L) hLb a)).comp (hC eLba))).Homotopic
                ((e.toFun.comp e.invFun).comp (hC (baryHomeoIter L hL (a + b)))) := by
              rw [← hbary_comp]
              exact ((ContinuousMap.Homotopic.refl e.toFun).comp hψ_hom).comp
                (ContinuousMap.Homotopic.refl _)
            exact hstep1.trans (hstep2.trans hstep3)
          have h2 : ((e.toFun.comp e.invFun).comp (hC (baryHomeoIter L hL (a + b)))).Homotopic
              (hC (baryHomeoIter L hL (a + b))) := by
            exact e.right_inv.comp (ContinuousMap.Homotopic.refl _)
          have h3 : (simpMapCont (sd^[a + b] L) L fg hfg).Homotopic
              (simpMapCont (sd^[a + b] L) L (minVertex^[a + b])
                (simpMap_minVertex_iter hL (a + b))) :=
            h1.trans (h2.trans (minVertex_iter_homotopic hL (a + b)).symm)
          exact h3.comp (ContinuousMap.Homotopic.refl _)
        obtain ⟨c, N₁, fs₁, hfs₁_simp, hfs₁_cont, hfs₁_0, hfs₁_N⟩ :=
          simplicial_approx_homotopy hK hK hKne (a + b) hgf (simpMap_minVertex_iter hK (a + b)) hgf_hom
        obtain ⟨d, N₂, fs₂, hfs₂_simp, hfs₂_cont, hfs₂_0, hfs₂_N⟩ :=
          simplicial_approx_homotopy hL hL hLne (a + b) hfg (simpMap_minVertex_iter hL (a + b)) hfg_hom
        -- Assemble the 22 witness codes for `SimplicialHECode`!
        right
        refine ⟨hk_ne, hl_ne, ?_⟩
        let ka := complexCode (sd^[a] K)
        let lb := complexCode (sd^[b] L)
        let kab := complexCode (sd^[a + b] K)
        let lba := complexCode (sd^[a + b] L)
        let kabc := complexCode (sd^[a + b + c] K)
        let lbad := complexCode (sd^[a + b + d] L)
        let φc := mapCode (sd^[a] K) φ
        let ψc := mapCode (sd^[b] L) ψ
        let φbc := mapCode (sd^[a + b] K) (sdMap^[b] φ)
        let ψac := mapCode (sd^[a + b] L) (sdMap^[a] ψ)
        let gfc := mapCode (sd^[a + b] K) gf
        let fgc := mapCode (sd^[a + b] L) fg
        let ι_kc := mapCode (sd^[a + b + c] K) (minVertex^[c])
        let ι_ld := mapCode (sd^[a + b + d] L) (minVertex^[d])
        let ι_kabc := mapCode (sd^[a + b + c] K) (minVertex^[a + b + c])
        let ι_lbad := mapCode (sd^[a + b + d] L) (minVertex^[a + b + d])
        let gf_cc := mapCode (sd^[a + b + c] K) (gf ∘ minVertex^[c])
        let fg_dc := mapCode (sd^[a + b + d] L) (fg ∘ minVertex^[d])
        refine ⟨![a, b, c, d, ka, lb, kab, lba, kabc, lbad,
          φc, ψc, φbc, ψac, gfc, fgc, ι_kc, ι_ld, ι_kabc, ι_lbad, gf_cc, fg_dc], ?_⟩
        have hKabc_eq : sd^[c] (sd^[a + b] K) = sd^[a + b + c] K := by
          rw [← Function.iterate_add_apply, Nat.add_comm]
        have hLbad_eq : sd^[d] (sd^[a + b] L) = sd^[a + b + d] L := by
          rw [← Function.iterate_add_apply, Nat.add_comm]
        have hι_kc_simp : SimpMap (sd^[a + b + c] K) (sd^[a + b] K) (minVertex^[c]) := by
          rw [← hKabc_eq]; exact simpMap_minVertex_iter (isSimplicialComplex_sd_iter hK (a + b)) c
        have hι_ld_simp : SimpMap (sd^[a + b + d] L) (sd^[a + b] L) (minVertex^[d]) := by
          rw [← hLbad_eq]; exact simpMap_minVertex_iter (isSimplicialComplex_sd_iter hL (a + b)) d
        have hgf_c_simp : SimpMap (sd^[a + b + c] K) K (gf ∘ minVertex^[c]) := fun σ hσ => by
          rw [Finset.image_comp]; exact hgf _ (hι_kc_simp σ hσ)
        have hfg_d_simp : SimpMap (sd^[a + b + d] L) L (fg ∘ minVertex^[d]) := fun σ hσ => by
          rw [Finset.image_comp]; exact hfg _ (hι_ld_simp σ hσ)
        refine ⟨(isSdIterCode_iff a K _).mpr rfl, (isSdIterCode_iff b L _).mpr rfl,
          ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
        · have h := isSdMapIterCode_of_simpMap hφ b
          rwa [hKab_eq] at h
        · have h := isSdMapIterCode_of_simpMap hψ a
          rwa [hLba_eq'] at h
        · refine ⟨isSimpMapCode_of_simpMap hφb, isSimpMapCode_of_simpMap hψ,
            isSimpMapCode_of_simpMap hgf, fun u v w hu h1 h2 => ?_⟩
          have huV : u ∈ verts (sd^[a + b] K) := (isVertexCode_iff _ u).mp hu
          have hv : sdMap^[b] φ u = v := ((testBit_mapCode _ _ u v).mp h1).2
          have hw : ψ v = w := ((testBit_mapCode _ _ v w).mp h2).2
          exact (testBit_mapCode _ _ u w).mpr ⟨huV, by simp [gf, hv, hw]⟩
        · refine ⟨isSimpMapCode_of_simpMap hψa, isSimpMapCode_of_simpMap hφ,
            isSimpMapCode_of_simpMap hfg, fun u v w hu h1 h2 => ?_⟩
          have huV : u ∈ verts (sd^[a + b] L) := (isVertexCode_iff _ u).mp hu
          have hv : sdMap^[a] ψ u = v := ((testBit_mapCode _ _ u v).mp h1).2
          have hw : φ v = w := ((testBit_mapCode _ _ v w).mp h2).2
          exact (testBit_mapCode _ _ u w).mpr ⟨huV, by simp [fg, hv, hw]⟩
        · exact (isSdIterCode_iff c (sd^[a + b] K) _).mpr (by rw [hKabc_eq]; rfl)
        · exact (isSdIterCode_iff d (sd^[a + b] L) _).mpr (by rw [hLbad_eq]; rfl)
        · refine ⟨isSimpMapCode_of_simpMap hι_kc_simp, fun u v _ hbit => ?_⟩
          rw [isMinVertIter_iff]
          exact ((testBit_mapCode _ _ u v).mp hbit).2.symm
        · refine ⟨isSimpMapCode_of_simpMap hι_ld_simp, fun u v _ hbit => ?_⟩
          rw [isMinVertIter_iff]
          exact ((testBit_mapCode _ _ u v).mp hbit).2.symm
        · refine ⟨isSimpMapCode_of_simpMap (simpMap_minVertex_iter hK (a + b + c)), fun u v _ hbit => ?_⟩
          rw [isMinVertIter_iff]
          exact ((testBit_mapCode _ _ u v).mp hbit).2.symm
        · refine ⟨isSimpMapCode_of_simpMap (simpMap_minVertex_iter hL (a + b + d)), fun u v _ hbit => ?_⟩
          rw [isMinVertIter_iff]
          exact ((testBit_mapCode _ _ u v).mp hbit).2.symm
        · refine ⟨isSimpMapCode_of_simpMap hι_kc_simp, isSimpMapCode_of_simpMap hgf,
            isSimpMapCode_of_simpMap hgf_c_simp, fun u v w hu h1 h2 => ?_⟩
          have huV : u ∈ verts (sd^[a + b + c] K) := (isVertexCode_iff _ u).mp hu
          have hv : minVertex^[c] u = v := ((testBit_mapCode _ _ u v).mp h1).2
          have hw : gf v = w := ((testBit_mapCode _ _ v w).mp h2).2
          exact (testBit_mapCode _ _ u w).mpr ⟨huV, by simp [hv, hw]⟩
        · refine ⟨isSimpMapCode_of_simpMap hι_ld_simp, isSimpMapCode_of_simpMap hfg,
            isSimpMapCode_of_simpMap hfg_d_simp, fun u v w hu h1 h2 => ?_⟩
          have huV : u ∈ verts (sd^[a + b + d] L) := (isVertexCode_iff _ u).mp hu
          have hv : minVertex^[d] u = v := ((testBit_mapCode _ _ u v).mp h1).2
          have hw : fg v = w := ((testBit_mapCode _ _ v w).mp h2).2
          exact (testBit_mapCode _ _ u w).mpr ⟨huV, by simp [hv, hw]⟩
        · -- Contiguity chain from `gf ∘ minVertex^[c]` to `minVertex^[a + b + c]`
          let chainFn (i : ℕ) : ℕ :=
            if i = 0 then gf_cc
            else if i ≤ N₁ + 1 then mapCode (sd^[a + b + c] K) (fs₁ (i - 1))
            else ι_kabc
          obtain ⟨s, hs⟩ := exists_beta_of_fun (N₁ + 3) chainFn
          refine ⟨s, N₁ + 2, by rw [hs 0 (by omega)]; simp [chainFn],
            by rw [hs (N₁ + 2) (by omega)]; simp [chainFn], fun i hi => ?_, fun i hi => ?_⟩
          · rw [hs i (by omega)]
            dsimp only [chainFn]
            split_ifs with h0 hle
            · exact isSimpMapCode_of_simpMap hgf_c_simp
            · exact isSimpMapCode_of_simpMap (hfs₁_simp (i - 1) (by omega))
            · exact isSimpMapCode_of_simpMap (simpMap_minVertex_iter hK (a + b + c))
          · rw [hs i (by omega), hs (i + 1) (by omega)]
            dsimp only [chainFn]
            by_cases h0 : i = 0
            · subst h0
              simp only [↓reduceIte, show 1 ≠ 0 by omega, show 1 ≤ N₁ + 1 by omega, Nat.sub_self]
              exact isContiguousCode_of_contiguous hfs₁_0
            · by_cases hmid : i < N₁ + 1
              · simp only [h0, ↓reduceIte, show i ≤ N₁ + 1 by omega, show i + 1 ≠ 0 by omega,
                  show i + 1 ≤ N₁ + 1 by omega, Nat.add_sub_cancel]
                exact isContiguousCode_of_contiguous (by
                  have := hfs₁_cont (i - 1) (by omega)
                  rwa [show i - 1 + 1 = i by omega] at this)
              · have hi_eq : i = N₁ + 1 := by omega
                subst hi_eq
                simp only [show N₁ + 1 ≠ 0 by omega, le_rfl, ↓reduceIte,
                  show N₁ + 1 + 1 ≠ 0 by omega, show ¬ N₁ + 1 + 1 ≤ N₁ + 1 by omega,
                  Nat.add_sub_cancel]
                have hmv_eq : minVertex^[a + b] ∘ minVertex^[c] = minVertex^[a + b + c] := by
                  funext u; rw [Function.comp_apply, ← Function.iterate_add_apply]
                rw [hmv_eq] at hfs₁_N
                exact isContiguousCode_of_contiguous hfs₁_N
        · -- Contiguity chain from `fg ∘ minVertex^[d]` to `minVertex^[a + b + d]`
          let chainFn (i : ℕ) : ℕ :=
            if i = 0 then fg_dc
            else if i ≤ N₂ + 1 then mapCode (sd^[a + b + d] L) (fs₂ (i - 1))
            else ι_lbad
          obtain ⟨s, hs⟩ := exists_beta_of_fun (N₂ + 3) chainFn
          refine ⟨s, N₂ + 2, by rw [hs 0 (by omega)]; simp [chainFn],
            by rw [hs (N₂ + 2) (by omega)]; simp [chainFn], fun i hi => ?_, fun i hi => ?_⟩
          · rw [hs i (by omega)]
            dsimp only [chainFn]
            split_ifs with h0 hle
            · exact isSimpMapCode_of_simpMap hfg_d_simp
            · exact isSimpMapCode_of_simpMap (hfs₂_simp (i - 1) (by omega))
            · exact isSimpMapCode_of_simpMap (simpMap_minVertex_iter hL (a + b + d))
          · rw [hs i (by omega), hs (i + 1) (by omega)]
            dsimp only [chainFn]
            by_cases h0 : i = 0
            · subst h0
              simp only [↓reduceIte, show 1 ≠ 0 by omega, show 1 ≤ N₂ + 1 by omega, Nat.sub_self]
              exact isContiguousCode_of_contiguous hfs₂_0
            · by_cases hmid : i < N₂ + 1
              · simp only [h0, ↓reduceIte, show i ≤ N₂ + 1 by omega, show i + 1 ≠ 0 by omega,
                  show i + 1 ≤ N₂ + 1 by omega, Nat.add_sub_cancel]
                exact isContiguousCode_of_contiguous (by
                  have := hfs₂_cont (i - 1) (by omega)
                  rwa [show i - 1 + 1 = i by omega] at this)
              · have hi_eq : i = N₂ + 1 := by omega
                subst hi_eq
                simp only [show N₂ + 1 ≠ 0 by omega, le_rfl, ↓reduceIte,
                  show N₂ + 1 + 1 ≠ 0 by omega, show ¬ N₂ + 1 + 1 ≤ N₂ + 1 by omega,
                  Nat.add_sub_cancel]
                have hmv_eq : minVertex^[a + b] ∘ minVertex^[d] = minVertex^[a + b + d] := by
                  funext u; rw [Function.comp_apply, ← Function.iterate_add_apply]
                rw [hmv_eq] at hfs₂_N
                exact isContiguousCode_of_contiguous hfs₂_N
      · -- Backward direction: `SimplicialHECode` implies `HomotopyEquiv`
        rintro (⟨hk0, _⟩ | ⟨_, _, u, ha_sd, hb_sd, hφ_sd, hψ_sd, hgf_c, hfg_c,
          hc_sd, hd_sd, hι_kc, hι_ld, hι_kabc, hι_lbad, hgf_cc, hfg_dc, hch1, hch2⟩)
        · exact absurd hk0 hk_ne
        set a := u 0; set b := u 1; set c := u 2; set d := u 3
        have hka : u 4 = complexCode (sd^[a] K) := (isSdIterCode_iff a K _).mp ha_sd
        have hlb : u 5 = complexCode (sd^[b] L) := (isSdIterCode_iff b L _).mp hb_sd
        have hKa := isSimplicialComplex_sd_iter hK a
        have hLb := isSimplicialComplex_sd_iter hL b
        have hKab_eq : sd^[b] (sd^[a] K) = sd^[a + b] K := by
          rw [Nat.add_comm, Function.iterate_add_apply]
        have hLba_eq : sd^[a] (sd^[b] L) = sd^[a + b] L := by
          rw [Nat.add_comm a b, Nat.add_comm b a]
          have : sd^[a] (sd^[b] L) = sd^[a + b] L := by rw [Function.iterate_add_apply]
          exact this
        have hφ_is : IsSimpMapCode (u 10) (complexCode (sd^[a] K)) (complexCode L) :=
          hka ▸ hfg_c.2.1
        have hψ_is : IsSimpMapCode (u 11) (complexCode (sd^[b] L)) (complexCode K) :=
          hlb ▸ hgf_c.2.1
        have hφ_sd' : IsSdMapIterCode b (u 10) (u 12) (complexCode (sd^[a] K)) (complexCode L) (u 6) (u 5) :=
          hka ▸ hφ_sd
        obtain ⟨hkab', _, hφb_is, hφb_fun⟩ := isSdMapIterCode_extract hKa hL hφ_is hφ_sd'
        have hkab : u 6 = complexCode (sd^[a + b] K) := by rw [hkab', hKab_eq]
        have hψ_sd' : IsSdMapIterCode a (u 11) (u 13) (complexCode (sd^[b] L)) (complexCode K) (u 7) (u 4) :=
          hlb ▸ hψ_sd
        obtain ⟨hlba', _, hψa_is, hψa_fun⟩ := isSdMapIterCode_extract hLb hK hψ_is hψ_sd'
        have hlba : u 7 = complexCode (sd^[a + b] L) := by rw [hlba', hLba_eq]
        have hKabc_eq : sd^[c] (sd^[a + b] K) = sd^[a + b + c] K := by
          rw [← Function.iterate_add_apply, Nat.add_comm]
        have hLbad_eq : sd^[d] (sd^[a + b] L) = sd^[a + b + d] L := by
          rw [← Function.iterate_add_apply, Nat.add_comm]
        rw [hkab] at hc_sd
        have hkabc : u 8 = complexCode (sd^[a + b + c] K) := by
          rw [(isSdIterCode_iff c (sd^[a + b] K) _).mp hc_sd, hKabc_eq]
        rw [hlba] at hd_sd
        have hlbad : u 9 = complexCode (sd^[a + b + d] L) := by
          rw [(isSdIterCode_iff d (sd^[a + b] L) _).mp hd_sd, hLbad_eq]
        -- Define continuous maps `F : |K| → |L|` and `G : |L| → |K|`
        let φ := codeToFun (u 10) (complexCode (sd^[a] K))
        let ψ := codeToFun (u 11) (complexCode (sd^[b] L))
        have hφ : SimpMap (sd^[a] K) L φ := simpMap_of_isSimpMapCode hKa hL hφ_is
        have hψ : SimpMap (sd^[b] L) K ψ := simpMap_of_isSimpMapCode hLb hK hψ_is
        let F : C(realization K, realization L) :=
          (simpMapCont (sd^[a] K) L φ hφ).comp (hC (baryHomeoIter K hK a).symm)
        let G : C(realization L, realization K) :=
          (simpMapCont (sd^[b] L) K ψ hψ).comp (hC (baryHomeoIter L hL b).symm)
        -- Helper to convert `IsContigChainCode` into `Homotopic`
        have chain_hom : ∀ {A B : Finset (Finset ℕ)} (hA : IsSimplicialComplex A)
            (hB : IsSimplicialComplex B) {f₀ f₁ : ℕ}
            (hch : IsContigChainCode f₀ f₁ (complexCode A) (complexCode B))
            (hf₀ : IsSimpMapCode f₀ (complexCode A) (complexCode B))
            (hf₁ : IsSimpMapCode f₁ (complexCode A) (complexCode B)),
            (simpMapCont A B (codeToFun f₀ (complexCode A)) (simpMap_of_isSimpMapCode hA hB hf₀)).Homotopic
            (simpMapCont A B (codeToFun f₁ (complexCode A)) (simpMap_of_isSimpMapCode hA hB hf₁)) := by
          intro A B hA hB f₀ f₁ hch hf₀ hf₁
          rcases hch with ⟨s, N, hs0, hsN, hsimp_i, hcont_i⟩
          have hwalk : ∀ k (hk : k ≤ N),
              (simpMapCont A B (codeToFun f₀ (complexCode A)) (simpMap_of_isSimpMapCode hA hB hf₀)).Homotopic
              (simpMapCont A B (codeToFun (Nat.beta s k) (complexCode A))
                (simpMap_of_isSimpMapCode hA hB (hsimp_i k hk))) := by
            intro k hk
            induction k with
            | zero =>
              have heq0 : simpMapCont A B (codeToFun f₀ (complexCode A)) (simpMap_of_isSimpMapCode hA hB hf₀) =
                  simpMapCont A B (codeToFun (Nat.beta s 0) (complexCode A))
                    (simpMap_of_isSimpMapCode hA hB (hsimp_i 0 hk)) := by
                simp only [hs0]
              rw [heq0]
            | succ k ih =>
              exact (ih (by omega)).trans (homotopic_of_contiguous _ _
                (contiguous_of_isContiguousCode (hsimp_i k (by omega))
                  (hsimp_i (k + 1) hk) (hcont_i k (by omega))))
          have hfin := hwalk N le_rfl
          have heqN : simpMapCont A B (codeToFun (Nat.beta s N) (complexCode A))
              (simpMap_of_isSimpMapCode hA hB (hsimp_i N le_rfl)) =
              simpMapCont A B (codeToFun f₁ (complexCode A))
                (simpMap_of_isSimpMapCode hA hB hf₁) := by
            simp only [hsN]
          rwa [heqN] at hfin
        -- Left homotopy: `G.comp F ≃ id_{|K|}`
        have hleft : (G.comp F).Homotopic (ContinuousMap.id (realization K)) := by
          rw [hkabc] at hch1 hgf_cc hι_kabc hι_kc
          rw [hkab] at hgf_cc hgf_c hι_kc
          rw [hlb] at hgf_c
          have hKabc := isSimplicialComplex_sd_iter hK (a + b + c)
          have hKab := isSimplicialComplex_sd_iter hK (a + b)
          have hchain := chain_hom hKabc hK hch1 hgf_cc.2.2.1 hι_kabc.1
          -- Identify `codeToFun (u 20)` with `ψ ∘ (sdMap^[b] φ) ∘ minVertex^[c]` on `verts (sd^[a+b+c] K)`
          have hφb_simp : SimpMap (sd^[a + b] K) (sd^[b] L) (sdMap^[b] φ) := by
            rw [← hKab_eq]; exact simpMap_sdMap_iter hφ b
          have hι_kc_simp : SimpMap (sd^[a + b + c] K) (sd^[a + b] K) (minVertex^[c]) := by
            rw [← hKabc_eq]; exact simpMap_minVertex_iter hKab c
          have hgf_simp : SimpMap (sd^[a + b] K) K (ψ ∘ sdMap^[b] φ) := fun σ hσ => by
            rw [Finset.image_comp]; exact hψ _ (hφb_simp σ hσ)
          have hgfc_simp : SimpMap (sd^[a + b + c] K) K ((ψ ∘ sdMap^[b] φ) ∘ minVertex^[c]) :=
            fun σ hσ => by rw [Finset.image_comp]; exact hgf_simp _ (hι_kc_simp σ hσ)
          have heq_lhs : simpMapCont (sd^[a + b + c] K) K
              (codeToFun (u 20) (complexCode (sd^[a + b + c] K)))
              (simpMap_of_isSimpMapCode hKabc hK hgf_cc.2.2.1) =
              simpMapCont (sd^[a + b + c] K) K ((ψ ∘ sdMap^[b] φ) ∘ minVertex^[c]) hgfc_simp := by
            refine simpMapCont_congr _ _ fun x hx => ?_
            have hbit1 := codeToFun_bit hι_kc.1 hx
            have hv1 : codeToFun (u 16) (complexCode (sd^[a + b + c] K)) x = minVertex^[c] x :=
              (isMinVertIter_iff c x _).mp (hι_kc.2 x _ ((isVertexCode_iff _ x).mpr hx) hbit1)
            have hv1V : minVertex^[c] x ∈ verts (sd^[a + b] K) := by
              obtain ⟨τ, hτ, hxτ⟩ := mem_verts.mp hx
              exact mem_verts.mpr ⟨τ.image (minVertex^[c]), hι_kc_simp τ hτ,
                Finset.mem_image_of_mem _ hxτ⟩
            have hbit2 := codeToFun_bit hgf_c.1 hv1V
            have hv2 : codeToFun (u 12) (complexCode (sd^[a + b] K)) (minVertex^[c] x) =
                sdMap^[b] φ (minVertex^[c] x) := by
              have := hφb_fun (minVertex^[c] x) (hKab_eq.symm ▸ hv1V)
              rwa [hKab_eq] at this
            have hv2V : sdMap^[b] φ (minVertex^[c] x) ∈ verts (sd^[b] L) := by
              obtain ⟨σ, hσ, hvσ⟩ := mem_verts.mp hv1V
              exact mem_verts.mpr ⟨σ.image (sdMap^[b] φ), hφb_simp σ hσ,
                Finset.mem_image_of_mem _ hvσ⟩
            have hbit3 := codeToFun_bit hψ_is hv2V
            have hbit_gf := hgf_c.2.2.2 (minVertex^[c] x) (sdMap^[b] φ (minVertex^[c] x))
              (ψ (sdMap^[b] φ (minVertex^[c] x))) ((isVertexCode_iff _ _).mpr hv1V)
              (hv2 ▸ hbit2) hbit3
            have hbit_gfc := hgf_cc.2.2.2 x (minVertex^[c] x) (ψ (sdMap^[b] φ (minVertex^[c] x)))
              ((isVertexCode_iff _ x).mpr hx) (hv1 ▸ hbit1) hbit_gf
            exact codeToFun_spec hgf_cc.2.2.1 hx hbit_gfc
          have heq_rhs : simpMapCont (sd^[a + b + c] K) K
              (codeToFun (u 18) (complexCode (sd^[a + b + c] K)))
              (simpMap_of_isSimpMapCode hKabc hK hι_kabc.1) =
              simpMapCont (sd^[a + b + c] K) K (minVertex^[a + b + c])
                (simpMap_minVertex_iter hK (a + b + c)) := by
            refine simpMapCont_congr _ _ fun x hx => ?_
            exact (isMinVertIter_iff (a + b + c) x _).mp
              (hι_kabc.2 x _ ((isVertexCode_iff _ x).mpr hx) (codeToFun_bit hι_kabc.1 hx))
          rw [heq_lhs, heq_rhs] at hchain
          -- Now `|(ψ ∘ sdMap^[b] φ) ∘ minVertex^[c]| ≃ |minVertex^[a+b+c]| ≃ bary_{K,a+b+c}`
          -- And `|(ψ ∘ sdMap^[b] φ) ∘ minVertex^[c]| ≃ (G ∘ F) ∘ bary_{K,a+b+c}`!
          have hgf_to_GF : (simpMapCont (sd^[a + b + c] K) K ((ψ ∘ sdMap^[b] φ) ∘ minVertex^[c]) hgfc_simp).Homotopic
              ((G.comp F).comp (hC (baryHomeoIter K hK (a + b + c)))) := by
            rw [simpMapCont_comp hι_kc_simp hgf_simp, simpMapCont_comp hφb_simp hψ]
            let eKabc := Homeomorph.setCongr (congrArg realization hKabc_eq.symm)
            have hι_hom : (simpMapCont (sd^[a + b + c] K) (sd^[a + b] K) (minVertex^[c]) hι_kc_simp).Homotopic
                ((hC (baryHomeoIter (sd^[a + b] K) hKab c)).comp (hC eKabc)) := by
              have hbase := minVertex_iter_homotopic hKab c
              have heq_m : simpMapCont (sd^[a + b + c] K) (sd^[a + b] K) (minVertex^[c]) hι_kc_simp =
                  (simpMapCont (sd^[c] (sd^[a + b] K)) (sd^[a + b] K) (minVertex^[c])
                    (simpMap_minVertex_iter hKab c)).comp (hC eKabc) := by
                ext x i
                change simpMapReal (sd^[a + b + c] K) (minVertex^[c]) x.1 i =
                  simpMapReal (sd^[c] (sd^[a + b] K)) (minVertex^[c]) x.1 i
                rw [hKabc_eq]
              rw [heq_m]
              exact hbase.comp (ContinuousMap.Homotopic.refl (hC eKabc))
            have h1 := (ContinuousMap.Homotopic.refl ((simpMapCont (sd^[b] L) K ψ hψ).comp
              (simpMapCont (sd^[a + b] K) (sd^[b] L) (sdMap^[b] φ) hφb_simp))).comp hι_hom
            -- Show `|ψ| ∘ |sdMap^[b] φ| ≃ G ∘ F ∘ bary_{K, a+b}`
            let eKab := Homeomorph.setCongr (congrArg realization hKab_eq.symm)
            have h2_inner : ((simpMapCont (sd^[b] L) K ψ hψ).comp
                (simpMapCont (sd^[a + b] K) (sd^[b] L) (sdMap^[b] φ) hφb_simp)).Homotopic
                ((G.comp F).comp (hC (baryHomeoIter K hK (a + b)))) := by
              have hG_cancel : simpMapCont (sd^[b] L) K ψ hψ =
                  G.comp (hC (baryHomeoIter L hL b)) := by
                ext x i; simp [G]
              rw [hG_cancel]
              have hsd_hom : ((hC (baryHomeoIter L hL b)).comp
                  (simpMapCont (sd^[a + b] K) (sd^[b] L) (sdMap^[b] φ) hφb_simp)).Homotopic
                  ((simpMapCont (sd^[a] K) L φ hφ).comp
                    ((hC (baryHomeoIter (sd^[a] K) hKa b)).comp (hC eKab))) := by
                have hbase := sdMap_iter_homotopic hKa hL hφ b
                have heq_l : (hC (baryHomeoIter L hL b)).comp
                    (simpMapCont (sd^[a + b] K) (sd^[b] L) (sdMap^[b] φ) hφb_simp) =
                    ((hC (baryHomeoIter L hL b)).comp
                      (simpMapCont (sd^[b] (sd^[a] K)) (sd^[b] L) (sdMap^[b] φ)
                        (simpMap_sdMap_iter hφ b))).comp (hC eKab) := by
                  ext x i
                  refine congrFun (congrArg (fun z : realization (sd^[b] L) => (baryHomeoIter L hL b z).1)
                    (Subtype.ext ?_)) i
                  funext j
                  change simpMapReal (sd^[a + b] K) (sdMap^[b] φ) x.1 j =
                    simpMapReal (sd^[b] (sd^[a] K)) (sdMap^[b] φ) x.1 j
                  generalize x.1 = y
                  rw [hKab_eq]
                rw [heq_l]
                exact hbase.comp (ContinuousMap.Homotopic.refl (hC eKab))
              have hF_eq : (simpMapCont (sd^[a] K) L φ hφ).comp
                  ((hC (baryHomeoIter (sd^[a] K) hKa b)).comp (hC eKab)) =
                  F.comp (hC (baryHomeoIter K hK (a + b))) := by
                ext x i
                have hbary : (baryHomeoIter K hK a).symm (baryHomeoIter K hK (a + b) x) =
                    baryHomeoIter (sd^[a] K) hKa b (eKab x) := by
                  apply (baryHomeoIter K hK a).injective
                  rw [(baryHomeoIter K hK a).apply_symm_apply]
                  ext j
                  rw [baryHomeoIter_val, baryHomeoIter_val, baryHomeoIter_val]
                  exact congrFun (baryMapIter_add_apply K a b x.1) j
                change (simpMapCont (sd^[a] K) L φ hφ (baryHomeoIter (sd^[a] K) hKa b (eKab x))).1 i =
                  (simpMapCont (sd^[a] K) L φ hφ ((baryHomeoIter K hK a).symm (baryHomeoIter K hK (a + b) x))).1 i
                rw [hbary]
              have hstep := (ContinuousMap.Homotopic.refl G).comp hsd_hom
              have hL_eq : (G.comp (hC (baryHomeoIter L hL b))).comp
                  (simpMapCont (sd^[a + b] K) (sd^[b] L) (sdMap^[b] φ) hφb_simp) =
                  G.comp ((hC (baryHomeoIter L hL b)).comp
                    (simpMapCont (sd^[a + b] K) (sd^[b] L) (sdMap^[b] φ) hφb_simp)) := by
                ext x i; rfl
              have hR_eq : G.comp ((simpMapCont (sd^[a] K) L φ hφ).comp
                  ((hC (baryHomeoIter (sd^[a] K) hKa b)).comp (hC eKab))) =
                  (G.comp F).comp (hC (baryHomeoIter K hK (a + b))) := by
                rw [hF_eq]; ext x i; rfl
              rw [hL_eq, ← hR_eq]
              exact hstep
            have hbary_c : (hC (baryHomeoIter K hK (a + b))).comp
                ((hC (baryHomeoIter (sd^[a + b] K) hKab c)).comp (hC eKabc)) =
                (hC (baryHomeoIter K hK (a + b + c))) := by
              ext x i
              change (baryHomeoIter K hK (a + b) (baryHomeoIter (sd^[a + b] K) hKab c (eKabc x))).1 i =
                (baryHomeoIter K hK (a + b + c) x).1 i
              rw [baryHomeoIter_val, baryHomeoIter_val, baryHomeoIter_val]
              exact (congrFun (baryMapIter_add_apply K (a + b) c x.1) i).symm
            have h2 := h2_inner.comp (ContinuousMap.Homotopic.refl
              ((hC (baryHomeoIter (sd^[a + b] K) hKab c)).comp (hC eKabc)))
            have hR2 : ((G.comp F).comp (hC (baryHomeoIter K hK (a + b)))).comp
                ((hC (baryHomeoIter (sd^[a + b] K) hKab c)).comp (hC eKabc)) =
                (G.comp F).comp (hC (baryHomeoIter K hK (a + b + c))) := by
              rw [← hbary_c]; ext x i; rfl
            rw [← hR2]
            exact h1.trans h2
          have htot : ((G.comp F).comp (hC (baryHomeoIter K hK (a + b + c)))).Homotopic
              (hC (baryHomeoIter K hK (a + b + c))) :=
            hgf_to_GF.symm.trans (hchain.trans (minVertex_iter_homotopic hK (a + b + c)))
          have hcancel := htot.comp (ContinuousMap.Homotopic.refl
            (hC (baryHomeoIter K hK (a + b + c)).symm))
          have hL1 : ((G.comp F).comp (hC (baryHomeoIter K hK (a + b + c)))).comp
              (hC (baryHomeoIter K hK (a + b + c)).symm) = G.comp F := by
            ext x i; simp
          have hR1 : (hC (baryHomeoIter K hK (a + b + c))).comp
              (hC (baryHomeoIter K hK (a + b + c)).symm) = ContinuousMap.id _ := by
            ext x i; simp
          rwa [hL1, hR1] at hcancel
        -- Right homotopy: `F.comp G ≃ id_{|L|}`
        have hright : (F.comp G).Homotopic (ContinuousMap.id (realization L)) := by
          rw [hlbad] at hch2 hfg_dc hι_lbad hι_ld
          rw [hlba] at hfg_dc hfg_c hι_ld
          rw [hka] at hfg_c
          have hLbad := isSimplicialComplex_sd_iter hL (a + b + d)
          have hLba := isSimplicialComplex_sd_iter hL (a + b)
          have hchain := chain_hom hLbad hL hch2 hfg_dc.2.2.1 hι_lbad.1
          have hψa_simp : SimpMap (sd^[a + b] L) (sd^[a] K) (sdMap^[a] ψ) := by
            rw [← hLba_eq]; exact simpMap_sdMap_iter hψ a
          have hι_ld_simp : SimpMap (sd^[a + b + d] L) (sd^[a + b] L) (minVertex^[d]) := by
            rw [← hLbad_eq]; exact simpMap_minVertex_iter hLba d
          have hfg_simp : SimpMap (sd^[a + b] L) L (φ ∘ sdMap^[a] ψ) := fun σ hσ => by
            rw [Finset.image_comp]; exact hφ _ (hψa_simp σ hσ)
          have hfgd_simp : SimpMap (sd^[a + b + d] L) L ((φ ∘ sdMap^[a] ψ) ∘ minVertex^[d]) :=
            fun σ hσ => by rw [Finset.image_comp]; exact hfg_simp _ (hι_ld_simp σ hσ)
          have heq_lhs : simpMapCont (sd^[a + b + d] L) L
              (codeToFun (u 21) (complexCode (sd^[a + b + d] L)))
              (simpMap_of_isSimpMapCode hLbad hL hfg_dc.2.2.1) =
              simpMapCont (sd^[a + b + d] L) L ((φ ∘ sdMap^[a] ψ) ∘ minVertex^[d]) hfgd_simp := by
            refine simpMapCont_congr _ _ fun x hx => ?_
            have hbit1 := codeToFun_bit hι_ld.1 hx
            have hv1 : codeToFun (u 17) (complexCode (sd^[a + b + d] L)) x = minVertex^[d] x :=
              (isMinVertIter_iff d x _).mp (hι_ld.2 x _ ((isVertexCode_iff _ x).mpr hx) hbit1)
            have hv1V : minVertex^[d] x ∈ verts (sd^[a + b] L) := by
              obtain ⟨τ, hτ, hxτ⟩ := mem_verts.mp hx
              exact mem_verts.mpr ⟨τ.image (minVertex^[d]), hι_ld_simp τ hτ,
                Finset.mem_image_of_mem _ hxτ⟩
            have hbit2 := codeToFun_bit hfg_c.1 hv1V
            have hv2 : codeToFun (u 13) (complexCode (sd^[a + b] L)) (minVertex^[d] x) =
                sdMap^[a] ψ (minVertex^[d] x) := by
              have := hψa_fun (minVertex^[d] x) (hLba_eq.symm ▸ hv1V)
              rwa [hLba_eq] at this
            have hv2V : sdMap^[a] ψ (minVertex^[d] x) ∈ verts (sd^[a] K) := by
              obtain ⟨σ, hσ, hvσ⟩ := mem_verts.mp hv1V
              exact mem_verts.mpr ⟨σ.image (sdMap^[a] ψ), hψa_simp σ hσ,
                Finset.mem_image_of_mem _ hvσ⟩
            have hbit3 := codeToFun_bit hφ_is hv2V
            have hbit_fg := hfg_c.2.2.2 (minVertex^[d] x) (sdMap^[a] ψ (minVertex^[d] x))
              (φ (sdMap^[a] ψ (minVertex^[d] x))) ((isVertexCode_iff _ _).mpr hv1V)
              (hv2 ▸ hbit2) hbit3
            have hbit_fgd := hfg_dc.2.2.2 x (minVertex^[d] x) (φ (sdMap^[a] ψ (minVertex^[d] x)))
              ((isVertexCode_iff _ x).mpr hx) (hv1 ▸ hbit1) hbit_fg
            exact codeToFun_spec hfg_dc.2.2.1 hx hbit_fgd
          have heq_rhs : simpMapCont (sd^[a + b + d] L) L
              (codeToFun (u 19) (complexCode (sd^[a + b + d] L)))
              (simpMap_of_isSimpMapCode hLbad hL hι_lbad.1) =
              simpMapCont (sd^[a + b + d] L) L (minVertex^[a + b + d])
                (simpMap_minVertex_iter hL (a + b + d)) := by
            refine simpMapCont_congr _ _ fun x hx => ?_
            exact (isMinVertIter_iff (a + b + d) x _).mp
              (hι_lbad.2 x _ ((isVertexCode_iff _ x).mpr hx) (codeToFun_bit hι_lbad.1 hx))
          rw [heq_lhs, heq_rhs] at hchain
          have hfg_to_FG : (simpMapCont (sd^[a + b + d] L) L ((φ ∘ sdMap^[a] ψ) ∘ minVertex^[d]) hfgd_simp).Homotopic
              ((F.comp G).comp (hC (baryHomeoIter L hL (a + b + d)))) := by
            rw [simpMapCont_comp hι_ld_simp hfg_simp, simpMapCont_comp hψa_simp hφ]
            let eLbad := Homeomorph.setCongr (congrArg realization hLbad_eq.symm)
            have hι_hom : (simpMapCont (sd^[a + b + d] L) (sd^[a + b] L) (minVertex^[d]) hι_ld_simp).Homotopic
                ((hC (baryHomeoIter (sd^[a + b] L) hLba d)).comp (hC eLbad)) := by
              have hbase := minVertex_iter_homotopic hLba d
              have heq_m : simpMapCont (sd^[a + b + d] L) (sd^[a + b] L) (minVertex^[d]) hι_ld_simp =
                  (simpMapCont (sd^[d] (sd^[a + b] L)) (sd^[a + b] L) (minVertex^[d])
                    (simpMap_minVertex_iter hLba d)).comp (hC eLbad) := by
                ext x i
                change simpMapReal (sd^[a + b + d] L) (minVertex^[d]) x.1 i =
                  simpMapReal (sd^[d] (sd^[a + b] L)) (minVertex^[d]) x.1 i
                rw [hLbad_eq]
              rw [heq_m]
              exact hbase.comp (ContinuousMap.Homotopic.refl (hC eLbad))
            have h1 := (ContinuousMap.Homotopic.refl ((simpMapCont (sd^[a] K) L φ hφ).comp
              (simpMapCont (sd^[a + b] L) (sd^[a] K) (sdMap^[a] ψ) hψa_simp))).comp hι_hom
            let eLba := Homeomorph.setCongr (congrArg realization hLba_eq.symm)
            have h2_inner : ((simpMapCont (sd^[a] K) L φ hφ).comp
                (simpMapCont (sd^[a + b] L) (sd^[a] K) (sdMap^[a] ψ) hψa_simp)).Homotopic
                ((F.comp G).comp (hC (baryHomeoIter L hL (a + b)))) := by
              have hF_cancel : simpMapCont (sd^[a] K) L φ hφ =
                  F.comp (hC (baryHomeoIter K hK a)) := by
                ext x i; simp [F]
              rw [hF_cancel]
              have hsd_hom : ((hC (baryHomeoIter K hK a)).comp
                  (simpMapCont (sd^[a + b] L) (sd^[a] K) (sdMap^[a] ψ) hψa_simp)).Homotopic
                  ((simpMapCont (sd^[b] L) K ψ hψ).comp
                    ((hC (baryHomeoIter (sd^[b] L) hLb a)).comp (hC eLba))) := by
                have hbase := sdMap_iter_homotopic hLb hK hψ a
                have heq_l : (hC (baryHomeoIter K hK a)).comp
                    (simpMapCont (sd^[a + b] L) (sd^[a] K) (sdMap^[a] ψ) hψa_simp) =
                    ((hC (baryHomeoIter K hK a)).comp
                      (simpMapCont (sd^[a] (sd^[b] L)) (sd^[a] K) (sdMap^[a] ψ)
                        (simpMap_sdMap_iter hψ a))).comp (hC eLba) := by
                  ext x i
                  refine congrFun (congrArg (fun z : realization (sd^[a] K) => (baryHomeoIter K hK a z).1)
                    (Subtype.ext ?_)) i
                  funext j
                  change simpMapReal (sd^[a + b] L) (sdMap^[a] ψ) x.1 j =
                    simpMapReal (sd^[a] (sd^[b] L)) (sdMap^[a] ψ) x.1 j
                  generalize x.1 = y
                  rw [hLba_eq]
                rw [heq_l]
                exact hbase.comp (ContinuousMap.Homotopic.refl (hC eLba))
              have hG_eq : (simpMapCont (sd^[b] L) K ψ hψ).comp
                  ((hC (baryHomeoIter (sd^[b] L) hLb a)).comp (hC eLba)) =
                  G.comp (hC (baryHomeoIter L hL (a + b))) := by
                ext x i
                have hbary : (baryHomeoIter L hL b).symm (baryHomeoIter L hL (a + b) x) =
                    baryHomeoIter (sd^[b] L) hLb a (eLba x) := by
                  apply (baryHomeoIter L hL b).injective
                  rw [(baryHomeoIter L hL b).apply_symm_apply]
                  ext j
                  rw [baryHomeoIter_val, baryHomeoIter_val, baryHomeoIter_val]
                  change baryMapIter L (a + b) x.1 j = baryMapIter L b (baryMapIter (sd^[b] L) a x.1) j
                  generalize x.1 = y
                  rw [Nat.add_comm a b, baryMapIter_add_apply]
                change (simpMapCont (sd^[b] L) K ψ hψ (baryHomeoIter (sd^[b] L) hLb a (eLba x))).1 i =
                  (simpMapCont (sd^[b] L) K ψ hψ ((baryHomeoIter L hL b).symm (baryHomeoIter L hL (a + b) x))).1 i
                rw [hbary]
              have hstep := (ContinuousMap.Homotopic.refl F).comp hsd_hom
              have hL_eq : (F.comp (hC (baryHomeoIter K hK a))).comp
                  (simpMapCont (sd^[a + b] L) (sd^[a] K) (sdMap^[a] ψ) hψa_simp) =
                  F.comp ((hC (baryHomeoIter K hK a)).comp
                    (simpMapCont (sd^[a + b] L) (sd^[a] K) (sdMap^[a] ψ) hψa_simp)) := by
                ext x i; rfl
              have hR_eq : F.comp ((simpMapCont (sd^[b] L) K ψ hψ).comp
                  ((hC (baryHomeoIter (sd^[b] L) hLb a)).comp (hC eLba))) =
                  (F.comp G).comp (hC (baryHomeoIter L hL (a + b))) := by
                rw [hG_eq]; ext x i; rfl
              rw [hL_eq, ← hR_eq]
              exact hstep
            have hbary_d : (hC (baryHomeoIter L hL (a + b))).comp
                ((hC (baryHomeoIter (sd^[a + b] L) hLba d)).comp (hC eLbad)) =
                (hC (baryHomeoIter L hL (a + b + d))) := by
              ext x i
              change (baryHomeoIter L hL (a + b) (baryHomeoIter (sd^[a + b] L) hLba d (eLbad x))).1 i =
                (baryHomeoIter L hL (a + b + d) x).1 i
              rw [baryHomeoIter_val, baryHomeoIter_val, baryHomeoIter_val]
              exact (congrFun (baryMapIter_add_apply L (a + b) d x.1) i).symm
            have h2 := h2_inner.comp (ContinuousMap.Homotopic.refl
              ((hC (baryHomeoIter (sd^[a + b] L) hLba d)).comp (hC eLbad)))
            have hR2 : ((F.comp G).comp (hC (baryHomeoIter L hL (a + b)))).comp
                ((hC (baryHomeoIter (sd^[a + b] L) hLba d)).comp (hC eLbad)) =
                (F.comp G).comp (hC (baryHomeoIter L hL (a + b + d))) := by
              rw [← hbary_d]; ext x i; rfl
            rw [← hR2]
            exact h1.trans h2
          have htot : ((F.comp G).comp (hC (baryHomeoIter L hL (a + b + d)))).Homotopic
              (hC (baryHomeoIter L hL (a + b + d))) :=
            hfg_to_FG.symm.trans (hchain.trans (minVertex_iter_homotopic hL (a + b + d)))
          have hcancel := htot.comp (ContinuousMap.Homotopic.refl
            (hC (baryHomeoIter L hL (a + b + d)).symm))
          have hL1 : ((F.comp G).comp (hC (baryHomeoIter L hL (a + b + d)))).comp
              (hC (baryHomeoIter L hL (a + b + d)).symm) = F.comp G := by
            ext x i; simp
          have hR1 : (hC (baryHomeoIter L hL (a + b + d))).comp
              (hC (baryHomeoIter L hL (a + b + d)).symm) = ContinuousMap.id _ := by
            ext x i; simp
          rwa [hL1, hR1] at hcancel
        exact ⟨⟨F, G, hleft, hright⟩⟩

/-!
## Part 9: Main theorem
-/

private def IsListComplexCode (e k : ℕ) : Prop :=
  ∀ c, k.testBit c = true ↔ ∃ l, inList l e ∧ ∀ v, c.testBit v = true ↔ inList v l

private lemma isListComplexCode_iff (L : List (List ℕ)) (k : ℕ) :
    IsListComplexCode (Encodable.encode L) k ↔
      k = complexCode ((L.map List.toFinset).toFinset) := by
  constructor
  · intro h
    apply Nat.eq_of_testBit_eq
    intro c
    apply Bool.eq_iff_iff.mpr
    rw [h c, testBit_complexCode]
    simp only [List.mem_toFinset, List.mem_map]
    constructor
    · rintro ⟨lcode, hlmem, hiff⟩
      let l : List ℕ := Denumerable.ofNat (List ℕ) lcode
      have henc : Encodable.encode l = lcode := Denumerable.encode_ofNat lcode
      rw [← henc] at hlmem hiff
      refine ⟨l, (inList_iff_mem l L).mp hlmem, ?_⟩
      ext v
      rw [List.mem_toFinset, mem_codeToFinset, hiff v]
      exact (inList_iff_mem v l).symm
    · rintro ⟨l, hlL, hleq⟩
      refine ⟨Encodable.encode l, (inList_iff_mem l L).mpr hlL, fun v => ?_⟩
      rw [← mem_codeToFinset, ← hleq, List.mem_toFinset]
      exact (inList_iff_mem v l).symm
  · rintro rfl c
    rw [testBit_complexCode]
    simp only [List.mem_toFinset, List.mem_map]
    constructor
    · rintro ⟨l, hlL, hleq⟩
      refine ⟨Encodable.encode l, (inList_iff_mem l L).mpr hlL, fun v => ?_⟩
      rw [← mem_codeToFinset, ← hleq, List.mem_toFinset]
      exact (inList_iff_mem v l).symm
    · rintro ⟨lcode, hlmem, hiff⟩
      let l : List ℕ := Denumerable.ofNat (List ℕ) lcode
      have henc : Encodable.encode l = lcode := Denumerable.encode_ofNat lcode
      rw [← henc] at hlmem hiff
      refine ⟨l, (inList_iff_mem l L).mp hlmem, ?_⟩
      ext v
      rw [List.mem_toFinset, mem_codeToFinset, hiff v]
      exact (inList_iff_mem v l).symm

private lemma arithDef_isListComplexCode_base :
    ArithDef (fun v : Fin 2 → ℕ => IsListComplexCode (v 0) (v 1)) := by
  unfold IsListComplexCode
  exact arithDef_forall (arithDef_iff
    (arithDef_testBit (arithFun_proj (some 1)) (arithFun_proj none))
    (arithDef_exists (arithDef_and
      (arithDef_inList (arithFun_proj none) (arithFun_proj (some (some 0))))
      (arithDef_forall (arithDef_iff
        (arithDef_testBit (arithFun_proj (some (some none))) (arithFun_proj none))
        (arithDef_inList (arithFun_proj none) (arithFun_proj (some none))))))))

private lemma main_proof : OMA.R_mo_446032_R1.H1 := by
  intro f ⟨g, hg, hgf⟩
  have hpart : Nat.Partrec (fun n : ℕ => Part.some (Encodable.encode (g n))) := by
    have h1 : Nat.Partrec (fun n : ℕ => Part.bind (Encodable.decode (α := ℕ) n) fun a =>
        ((g a : Part (List (List ℕ))).map Encodable.encode)) := hg
    refine h1.of_eq fun n => ?_
    simp [Part.bind_some, Part.map_some]
  have hgraph : ArithDef (fun v : Fin 2 → ℕ => Encodable.encode (g (v 0)) = v 1) := by
    refine arithDef_congr (arithDef_partrec hpart) (fun v => ?_)
    rw [Part.mem_some_iff, eq_comm]
  have hcode : ArithDef (fun v : Fin 2 → ℕ => complexCode (f (v 0)).1 = v 1) := by
    refine arithDef_congr
      (arithDef_exists (P := fun v e => Encodable.encode (g (v 0)) = e ∧ IsListComplexCode e (v 1))
        (arithDef_and
          (arithDef_comp2 (R := fun n e => Encodable.encode (g n) = e) hgraph
            (arithFun_proj (some 0)) (arithFun_proj none))
          (arithDef_comp2 arithDef_isListComplexCode_base
            (arithFun_proj none) (arithFun_proj (some 1)))))
      (fun v => ?_)
    constructor
    · rintro ⟨e, rfl, hlc⟩
      rw [← hgf (v 0)]
      exact ((isListComplexCode_iff (g (v 0)) (v 1)).mp hlc).symm
    · intro h
      refine ⟨Encodable.encode (g (v 0)), rfl, ?_⟩
      rw [isListComplexCode_iff, hgf (v 0), h]
  refine arithDef_congr
    (arithDef_exists (P := fun v k₁ => ∃ k₂,
      complexCode (f (v 0)).1 = k₁ ∧ complexCode (f (v 1)).1 = k₂ ∧ SimplicialHECode k₁ k₂)
      (arithDef_exists (P := fun w k₂ =>
        complexCode (f (w (some 0))).1 = w none ∧
        complexCode (f (w (some 1))).1 = k₂ ∧ SimplicialHECode (w none) k₂)
        (arithDef_and
          (arithDef_comp2 (R := fun n k => complexCode (f n).1 = k) hcode
            (arithFun_proj (some (some 0))) (arithFun_proj (some none)))
          (arithDef_and
            (arithDef_comp2 (R := fun n k => complexCode (f n).1 = k) hcode
              (arithFun_proj (some (some 1))) (arithFun_proj none))
            (arithDef_comp2 arithDef_simplicialHECode
              (arithFun_proj (some none)) (arithFun_proj none))))))
    (fun v => ?_)
  change (∃ k₁ k₂, complexCode (f (v 0)).1 = k₁ ∧ complexCode (f (v 1)).1 = k₂ ∧
      SimplicialHECode k₁ k₂) ↔ v ∈ homotopyEquivRel f
  rw [homotopyEquivRel, Set.mem_ofPred_eq,
    simplicialHECode_iff (f (v 0)).2 (f (v 1)).2]
  constructor
  · rintro ⟨k₁, k₂, rfl, rfl, h⟩; exact h
  · intro h; exact ⟨_, _, rfl, rfl, h⟩

end OMA.P_mo_446032_R1_H1

theorem OMA.solution : OMA.R_mo_446032_R1.H1 := OMA.P_mo_446032_R1_H1.main_proof
