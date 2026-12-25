import OMAStatements.S_mo_431372
import Mathlib.SetTheory.ZFC.Basic

open OMA.S_mo_431372

namespace OMA.P_mo_431372

universe u

section BisimHelpers

lemma bisim_refl (M : SetStruct.{u}) (x : M.Dom) : Bisim M x x :=
  ⟨Eq, fun _ _ h => h ▸ ⟨fun u hu => ⟨u, hu, rfl⟩, fun v hv => ⟨v, hv, rfl⟩⟩, rfl⟩

lemma bisim_symm {M : SetStruct.{u}} {x y : M.Dom} : Bisim M x y → Bisim M y x :=
  fun ⟨R, hR, hxy⟩ =>
    ⟨fun a b => R b a, fun a b hab => ⟨(hR b a hab).2, (hR b a hab).1⟩, hxy⟩

lemma bisim_trans {M : SetStruct.{u}} {x y z : M.Dom} :
    Bisim M x y → Bisim M y z → Bisim M x z :=
  fun ⟨R₁, hR₁, hxy⟩ ⟨R₂, hR₂, hyz⟩ => by
    refine ⟨fun a c => ∃ b, R₁ a b ∧ R₂ b c, fun a c ⟨b, hab, hbc⟩ => ?_, _, hxy, hyz⟩
    refine ⟨fun u hu => ?_, fun w hw => ?_⟩
    · rcases (hR₁ a b hab).1 u hu with ⟨v, hv, huv⟩
      rcases (hR₂ b c hbc).1 v hv with ⟨w, hw, hvw⟩
      exact ⟨w, hw, v, huv, hvw⟩
    · rcases (hR₂ b c hbc).2 w hw with ⟨v, hv, hvw⟩
      rcases (hR₁ a b hab).2 v hv with ⟨u, hu, huv⟩
      exact ⟨u, hu, v, huv, hvw⟩

lemma leastClass_iff (M : SetStruct.{u}) (x : M.Dom) :
    LeastClass M x ↔ IsSet M x ∧ ∀ y, M.mem y x → LeastClass M y := by
  constructor
  · intro h
    cases h with
    | intro _ hset hsub => exact ⟨hset, hsub⟩
  · rintro ⟨hset, hsub⟩
    exact .intro x hset hsub

lemma leastClass_ind (M : SetStruct.{u}) (C : M.Dom → Prop)
    (hstep : ∀ x, IsSet M x → (∀ y, M.mem y x → C y) → C x) :
    ∀ x, LeastClass M x → C x := by
  intro x hx
  induction hx with
  | intro x hset _ ih => exact hstep x hset ih

lemma leastClass_acc {M : SetStruct.{u}} {x : M.Dom} (hx : LeastClass M x) :
    Acc M.mem x := by
  induction hx with
  | intro x _ _ ih => exact Acc.intro x (fun y hy => ih y hy)

lemma scottQuot_mk_eq_iff {M : SetStruct.{u}} (x y : SubI M) :
    (Quotient.mk (bisimSetoid M) x : (ScottQuot M).Dom) = Quotient.mk (bisimSetoid M) y ↔
      Bisim M x.1 y.1 :=
  Quotient.eq (r := bisimSetoid M)

lemma scottQuot_mem_mk {M : SetStruct.{u}} (x y : SubI M) :
    (ScottQuot M).mem (Quotient.mk (bisimSetoid M) x) (Quotient.mk (bisimSetoid M) y) ↔
      ∃ u : M.Dom, M.mem u y.1 ∧ Bisim M u x.1 :=
  Iff.rfl

lemma scottQuot_ext (M : SetStruct.{u}) (a b : (ScottQuot M).Dom)
    (h : Coext (ScottQuot M) a b) : a = b := by
  induction a using Quotient.inductionOn with
  | _ x =>
    induction b using Quotient.inductionOn with
    | _ y =>
      apply Quotient.sound
      refine ⟨fun p q => (p = x.1 ∧ q = y.1) ∨ Bisim M p q, ?_, Or.inl ⟨rfl, rfl⟩⟩
      intro p q hpq
      rcases hpq with ⟨rfl, rfl⟩ | hbis
      · constructor
        · intro u hu
          have hlu : LeastClass M u := ((leastClass_iff M x.1).1 x.2).2 u hu
          have hz : (ScottQuot M).mem (Quotient.mk (bisimSetoid M) ⟨u, hlu⟩)
              (Quotient.mk (bisimSetoid M) x) :=
            ⟨u, hu, bisim_refl M u⟩
          rcases (h (Quotient.mk (bisimSetoid M) ⟨u, hlu⟩)).1 hz with ⟨v, hvy, hvu⟩
          exact ⟨v, hvy, Or.inr (bisim_symm hvu)⟩
        · intro v hv
          have hlv : LeastClass M v := ((leastClass_iff M y.1).1 y.2).2 v hv
          have hz : (ScottQuot M).mem (Quotient.mk (bisimSetoid M) ⟨v, hlv⟩)
              (Quotient.mk (bisimSetoid M) y) :=
            ⟨v, hv, bisim_refl M v⟩
          rcases (h (Quotient.mk (bisimSetoid M) ⟨v, hlv⟩)).2 hz with ⟨u, hux, huv⟩
          exact ⟨u, hux, Or.inr huv⟩
      · rcases hbis with ⟨R, hR, hRpq⟩
        constructor
        · intro u hu
          rcases (hR p q hRpq).1 u hu with ⟨v, hv, huv⟩
          exact ⟨v, hv, Or.inr ⟨R, hR, huv⟩⟩
        · intro v hv
          rcases (hR p q hRpq).2 v hv with ⟨u, hu, huv⟩
          exact ⟨u, hu, Or.inr ⟨R, hR, huv⟩⟩

lemma scottQuot_wf (M : SetStruct.{u}) : WellFounded (ScottQuot M).mem := by
  have hacc : ∀ (x : M.Dom) (hx : LeastClass M x),
      Acc (ScottQuot M).mem (Quotient.mk (bisimSetoid M) ⟨x, hx⟩) := by
    intro x hx
    induction hx with
    | intro x hset hsub ih =>
      refine Acc.intro _ ?_
      intro b hb
      induction b using Quotient.inductionOn with
      | _ z =>
        rcases hb with ⟨u, hux, huz⟩
        have heq : (Quotient.mk (bisimSetoid M) ⟨u, hsub u hux⟩ : (ScottQuot M).Dom) =
            Quotient.mk (bisimSetoid M) z :=
          Quotient.sound huz
        rw [← heq]
        exact ih u hux
  refine ⟨fun a => ?_⟩
  induction a using Quotient.inductionOn with
  | _ x => exact hacc x.1 x.2

lemma holds_regularity_of_wf (M : SetStruct.{u}) (hwf : WellFounded M.mem) :
    ∀ ρ, Holds M axiomRegularity ρ := by
  intro ρ a hne
  change ¬ ∀ x, ¬ M.mem x a at hne
  have hex : ∃ x, M.mem x a := Classical.byContradiction fun h => hne (fun x hx => h ⟨x, hx⟩)
  rcases hwf.has_min {x | M.mem x a} hex with ⟨y, hya, hmin⟩
  intro hall
  exact hall y (fun h => h hya (fun z hzy hza => hmin z hza hzy))

end BisimHelpers

section STConsequences

lemma st_empty_mem (M : SetStruct.{u}) (hST : SatisfiesST M) :
    ∃ e : M.Dom, IsSet M e ∧ ∀ x, ¬ M.mem x e := by
  rcases hST.strongInfinity with ⟨I, hIset, _⟩
  have hext : ExtentFunctional M .bot (fun _ => I) := fun _ _ _ h _ => False.elim h
  rcases hST.extentReplacement .bot (fun _ => I) I hIset hext with ⟨e, heset, he⟩
  refine ⟨e, heset, fun x hx => ?_⟩
  rcases (he x).1 hx with ⟨_, _, hf⟩
  exact hf

lemma st_singleton (M : SetStruct.{u}) (hST : SatisfiesST M) (a : M.Dom) :
    ∃ s : M.Dom, IsSet M s ∧ ∀ x, M.mem x s ↔ x = a := by
  rcases st_empty_mem M hST with ⟨e, heset, he⟩
  rcases hST.powerSet e heset with ⟨pe, hpeset, hpe⟩
  have he_in_pe : M.mem e pe := (hpe e).2 ⟨heset, fun z hz => False.elim (he z hz)⟩
  have hext : ExtentFunctional M (.eq 0 2) (fun _ => a) := by
    intro _ y z hy hz
    have hy' : y = a := hy
    have hz' : z = a := hz
    subst hy' hz'
    exact fun _ => Iff.rfl
  rcases hST.extentReplacement (.eq 0 2) (fun _ => a) pe hpeset hext with ⟨s, hsset, hs⟩
  refine ⟨s, hsset, fun x => ?_⟩
  rw [hs x]
  constructor
  · rintro ⟨_, _, hxa⟩; exact hxa
  · intro hxa; exact ⟨e, he_in_pe, hxa⟩

lemma scottQuot_st_empty (M : SetStruct.{u}) (hST : SatisfiesST M) :
    ∃ e : (ScottQuot M).Dom, ∀ x, ¬ (ScottQuot M).mem x e := by
  rcases st_empty_mem M hST with ⟨e, heset, he⟩
  have hle : LeastClass M e := .intro e heset (fun y hy => False.elim (he y hy))
  refine ⟨Quotient.mk (bisimSetoid M) ⟨e, hle⟩, fun x hx => ?_⟩
  induction x using Quotient.inductionOn with
  | _ x' =>
    rcases hx with ⟨u, hue, _⟩
    exact he u hue

lemma scottQuot_st_pairing (M : SetStruct.{u}) (hST : SatisfiesST M)
    (a b : (ScottQuot M).Dom) :
    ∃ p : (ScottQuot M).Dom, ∀ x, (ScottQuot M).mem x p ↔ x = a ∨ x = b := by
  induction a using Quotient.inductionOn with
  | _ a' =>
    induction b using Quotient.inductionOn with
    | _ b' =>
      rcases st_singleton M hST a'.1 with ⟨sa, hsaset, hsa⟩
      rcases st_singleton M hST b'.1 with ⟨sb, hsbset, hsb⟩
      rcases hST.finiteUnion sa sb hsaset hsbset with ⟨p, hpset, hp⟩
      have hlp : LeastClass M p := .intro p hpset fun y hy => by
        rcases (hp y).1 hy with hy' | hy'
        · rw [(hsa y).1 hy']; exact a'.2
        · rw [(hsb y).1 hy']; exact b'.2
      refine ⟨Quotient.mk (bisimSetoid M) ⟨p, hlp⟩, fun x => ?_⟩
      induction x using Quotient.inductionOn with
      | _ x' =>
        constructor
        · rintro ⟨u, hup, hux⟩
          rcases (hp u).1 hup with hu | hu
          · left; apply Quotient.sound; exact bisim_symm ((hsa u).1 hu ▸ hux)
          · right; apply Quotient.sound; exact bisim_symm ((hsb u).1 hu ▸ hux)
        · rintro (hx | hx)
          · have hax : Bisim M a'.1 x'.1 := bisim_symm (Quotient.exact hx)
            exact ⟨a'.1, (hp a'.1).2 (Or.inl ((hsa a'.1).2 rfl)), hax⟩
          · have hbx : Bisim M b'.1 x'.1 := bisim_symm (Quotient.exact hx)
            exact ⟨b'.1, (hp b'.1).2 (Or.inr ((hsb b'.1).2 rfl)), hbx⟩

lemma scottQuot_st_union (M : SetStruct.{u}) (hST : SatisfiesST M)
    (a : (ScottQuot M).Dom) :
    ∃ u : (ScottQuot M).Dom, ∀ x, (ScottQuot M).mem x u ↔
      ∃ y, (ScottQuot M).mem x y ∧ (ScottQuot M).mem y a := by
  induction a using Quotient.inductionOn with
  | _ a' =>
    have ha_sub : ∀ y, M.mem y a'.1 → LeastClass M y := ((leastClass_iff M a'.1).1 a'.2).2
    have ha_set : IsSet M a'.1 := ((leastClass_iff M a'.1).1 a'.2).1
    rcases hST.infiniteUnion a'.1 ha_set with ⟨u, huset, hu⟩
    have hlu : LeastClass M u := .intro u huset fun x hx => by
      rcases (hu x).1 hx with ⟨y, hxy, hya⟩
      exact ((leastClass_iff M y).1 (ha_sub y hya)).2 x hxy
    refine ⟨Quotient.mk (bisimSetoid M) ⟨u, hlu⟩, fun x => ?_⟩
    induction x using Quotient.inductionOn with
    | _ x' =>
      constructor
      · rintro ⟨w, hwu, hwx⟩
        rcases (hu w).1 hwu with ⟨y, hwy, hya⟩
        refine ⟨Quotient.mk (bisimSetoid M) ⟨y, ha_sub y hya⟩, ?_, ?_⟩
        · exact ⟨w, hwy, hwx⟩
        · exact ⟨y, hya, bisim_refl M y⟩
      · rintro ⟨y, hxy, hya⟩
        induction y using Quotient.inductionOn with
        | _ y' =>
          rcases hxy with ⟨w, hwy, hwx⟩
          rcases hya with ⟨v, hva, hvy⟩
          rcases hvy with ⟨R, hR, hvry⟩
          rcases (hR v y'.1 hvry).2 w hwy with ⟨w', hw'v, hRw'w⟩
          exact ⟨w', (hu w').2 ⟨v, hw'v, hva⟩, bisim_trans ⟨R, hR, hRw'w⟩ hwx⟩

end STConsequences

section FormulaSemantics

@[simp] lemma holds_neg (M : SetStruct.{u}) (φ : Formula) (ρ) :
    Holds M φ.neg ρ ↔ ¬ Holds M φ ρ := Iff.rfl

@[simp] lemma holds_or (M : SetStruct.{u}) (φ ψ : Formula) (ρ) :
    Holds M (φ.or ψ) ρ ↔ Holds M φ ρ ∨ Holds M ψ ρ := by
  change (¬ Holds M φ ρ → Holds M ψ ρ) ↔ _
  constructor
  · intro h
    by_cases hφ : Holds M φ ρ
    · exact Or.inl hφ
    · exact Or.inr (h hφ)
  · rintro (hφ | hψ) h
    · exact False.elim (h hφ)
    · exact hψ

@[simp] lemma holds_and (M : SetStruct.{u}) (φ ψ : Formula) (ρ) :
    Holds M (φ.and ψ) ρ ↔ Holds M φ ρ ∧ Holds M ψ ρ := by
  change ¬ (Holds M φ ρ → ¬ Holds M ψ ρ) ↔ _
  constructor
  · intro h
    constructor
    · exact Classical.byContradiction fun hφ => h (fun h' => False.elim (hφ h'))
    · exact Classical.byContradiction fun hψ => h (fun _ => hψ)
  · rintro ⟨hφ, hψ⟩ h
    exact h hφ hψ

@[simp] lemma holds_iff (M : SetStruct.{u}) (φ ψ : Formula) (ρ) :
    Holds M (φ.iff ψ) ρ ↔ (Holds M φ ρ ↔ Holds M ψ ρ) := by
  rw [Formula.iff, holds_and]
  exact ⟨fun ⟨h1, h2⟩ => ⟨h1, h2⟩, fun h => ⟨h.1, h.2⟩⟩

@[simp] lemma holds_ex (M : SetStruct.{u}) (φ : Formula) (ρ) :
    Holds M φ.ex ρ ↔ ∃ x, Holds M φ (consEnv x ρ) := by
  change ¬ (∀ x, ¬ Holds M φ (consEnv x ρ)) ↔ _
  constructor
  · intro h
    exact Classical.byContradiction fun he => h (fun x hx => he ⟨x, hx⟩)
  · rintro ⟨x, hx⟩ hall
    exact hall x hx

def IsEmpty (M : SetStruct.{u}) (e : M.Dom) : Prop :=
  ∀ z, ¬ M.mem z e

def IsSucc (M : SetStruct.{u}) (s x : M.Dom) : Prop :=
  ∀ z, M.mem z s ↔ M.mem z x ∨ z = x

def IsInductive (M : SetStruct.{u}) (w : M.Dom) : Prop :=
  (∃ e, M.mem e w ∧ IsEmpty M e) ∧
  (∀ x, M.mem x w → ∃ s, M.mem s w ∧ IsSucc M s x)

def IsPowerSet (M : SetStruct.{u}) (p a : M.Dom) : Prop :=
  ∀ z, M.mem z p ↔ Subset M z a

def IsUPair (M : SetStruct.{u}) (u a b : M.Dom) : Prop :=
  ∀ z, M.mem z u ↔ z = a ∨ z = b

def IsKPair (M : SetStruct.{u}) (p a b : M.Dom) : Prop :=
  ∃ s1 s2, IsUPair M s1 a a ∧ IsUPair M s2 a b ∧ IsUPair M p s1 s2

def KRelMem (M : SetStruct.{u}) (f x y : M.Dom) : Prop :=
  ∃ p, M.mem p f ∧ IsKPair M p x y

def IsNat (M : SetStruct.{u}) (x : M.Dom) : Prop :=
  ∀ v, IsInductive M v → M.mem x v

def IsVSeq (M : SetStruct.{u}) (f x : M.Dom) : Prop :=
  (∀ k, M.mem k x ∨ k = x → ∃ v, KRelMem M f k v) ∧
  (∀ k v₁ v₂, KRelMem M f k v₁ → KRelMem M f k v₂ → v₁ = v₂) ∧
  (∀ k v, KRelMem M f k v → IsEmpty M k → IsEmpty M v) ∧
  (∀ k s v₁ v₂, KRelMem M f k v₁ → KRelMem M f s v₂ → IsSucc M s k → IsPowerSet M v₂ v₁)

@[simp] lemma consEnv_zero {α : Type u} (x : α) (ρ : Nat → α) :
    consEnv x ρ 0 = x := rfl

@[simp] lemma consEnv_succ {α : Type u} (x : α) (ρ : Nat → α) (n : Nat) :
    consEnv x ρ (n + 1) = ρ n := rfl

@[simp] lemma holds_fmEmpty (M : SetStruct.{u}) (e : Nat) (ρ) :
    Holds M (fmEmpty e) ρ ↔ IsEmpty M (ρ e) := Iff.rfl

@[simp] lemma holds_fmSucc (M : SetStruct.{u}) (s x : Nat) (ρ) :
    Holds M (fmSucc s x) ρ ↔ IsSucc M (ρ s) (ρ x) := by
  simp [fmSucc, IsSucc, Holds]

@[simp] lemma holds_fmInductive (M : SetStruct.{u}) (w : Nat) (ρ) :
    Holds M (fmInductive w) ρ ↔ IsInductive M (ρ w) := by
  simp [fmInductive, IsInductive, Holds]

@[simp] lemma holds_fmPowerSet (M : SetStruct.{u}) (p a : Nat) (ρ) :
    Holds M (fmPowerSet p a) ρ ↔ IsPowerSet M (ρ p) (ρ a) := by
  simp [fmPowerSet, fmSubset, IsPowerSet, Holds]
  rfl

@[simp] lemma holds_fmUnorderedPair (M : SetStruct.{u}) (u a b : Nat) (ρ) :
    Holds M (fmUnorderedPair u a b) ρ ↔ IsUPair M (ρ u) (ρ a) (ρ b) := by
  simp [fmUnorderedPair, IsUPair, Holds]

@[simp] lemma holds_fmOrderedPair (M : SetStruct.{u}) (p a b : Nat) (ρ) :
    Holds M (fmOrderedPair p a b) ρ ↔ IsKPair M (ρ p) (ρ a) (ρ b) := by
  simp [fmOrderedPair, IsKPair, Holds]

@[simp] lemma holds_fmRelMem (M : SetStruct.{u}) (f x y : Nat) (ρ) :
    Holds M (fmRelMem f x y) ρ ↔ KRelMem M (ρ f) (ρ x) (ρ y) := by
  simp [fmRelMem, KRelMem, Holds]

def fmIsNat (x : Nat) : Formula :=
  .all (.imp (fmInductive 0) (.mem (x + 1) 0))

@[simp] lemma holds_fmIsNat (M : SetStruct.{u}) (x : Nat) (ρ) :
    Holds M (fmIsNat x) ρ ↔ IsNat M (ρ x) := by
  simp [fmIsNat, IsNat, Holds]

def fmEmptyOrSuccId : Formula :=
  .and (.eq 0 1) (.or (fmEmpty 1) (.ex (.and (fmIsNat 0) (fmSucc 2 0))))

@[simp] lemma holds_fmEmptyOrSuccId (M : SetStruct.{u}) (y x : M.Dom) (ρ) :
    Holds M fmEmptyOrSuccId (consEnv y (consEnv x ρ)) ↔
      y = x ∧ (IsEmpty M x ∨ ∃ k, IsNat M k ∧ IsSucc M x k) := by
  simp [fmEmptyOrSuccId, Holds]

def fmNatId : Formula :=
  .and (.eq 0 1) (fmIsNat 1)

@[simp] lemma holds_fmNatId (M : SetStruct.{u}) (y x : M.Dom) (ρ) :
    Holds M fmNatId (consEnv y (consEnv x ρ)) ↔ y = x ∧ IsNat M x := by
  simp [fmNatId, Holds]

def fmIsVSeq (f x : Nat) : Formula :=
  .and
    (.all (.imp (.or (.mem 0 (x + 1)) (.eq 0 (x + 1)))
      (.ex (fmRelMem (f + 2) 1 0))))
    (.and
      (.all (.all (.all (.imp (fmRelMem (f + 3) 2 1)
        (.imp (fmRelMem (f + 3) 2 0) (.eq 1 0))))))
      (.and
        (.all (.all (.imp (fmRelMem (f + 2) 1 0)
          (.imp (fmEmpty 1) (fmEmpty 0)))))
        (.all (.all (.all (.all (.imp (fmRelMem (f + 4) 3 1)
          (.imp (fmRelMem (f + 4) 2 0)
            (.imp (fmSucc 2 3) (fmPowerSet 0 1))))))))))

@[simp] lemma holds_fmIsVSeq (M : SetStruct.{u}) (f x : Nat) (ρ) :
    Holds M (fmIsVSeq f x) ρ ↔ IsVSeq M (ρ f) (ρ x) := by
  simp [fmIsVSeq, IsVSeq, Holds]

def fmVGraph : Formula :=
  .and (fmIsNat 1) (.ex (.and (fmIsVSeq 0 2) (fmRelMem 0 2 1)))

@[simp] lemma holds_fmVGraph (M : SetStruct.{u}) (y x : M.Dom) (ρ) :
    Holds M fmVGraph (consEnv y (consEnv x ρ)) ↔
      IsNat M x ∧ ∃ f, IsVSeq M f x ∧ KRelMem M f x y := by
  simp [fmVGraph, Holds]

lemma holds_iso {M N : SetStruct.{u}} (e : SetStructIso M N) :
    ∀ (φ : Formula) (ρ : Nat → M.Dom),
      Holds M φ ρ ↔ Holds N φ (fun n => e.toFun (ρ n))
  | .eq i j, ρ => by
    change ρ i = ρ j ↔ e.toFun (ρ i) = e.toFun (ρ j)
    constructor
    · intro h; rw [h]
    · intro h; have := congrArg e.invFun h; rwa [e.left_inv, e.left_inv] at this
  | .mem i j, ρ => e.map_mem (ρ i) (ρ j)
  | .bot, _ => Iff.rfl
  | .imp φ ψ, ρ => by
    have ih1 := holds_iso e φ ρ
    have ih2 := holds_iso e ψ ρ
    exact ⟨fun h hφ => ih2.1 (h (ih1.2 hφ)), fun h hφ => ih2.2 (h (ih1.1 hφ))⟩
  | .all φ, ρ => by
    constructor
    · intro h y
      have hsub : (consEnv y (fun n => e.toFun (ρ n))) =
          (fun n => e.toFun (consEnv (e.invFun y) ρ n)) := by
        funext n
        cases n with
        | zero => simp [e.right_inv]
        | succ n => simp
      rw [hsub]
      exact (holds_iso e φ (consEnv (e.invFun y) ρ)).1 (h (e.invFun y))
    · intro h x
      have hsub : (consEnv (e.toFun x) (fun n => e.toFun (ρ n))) =
          (fun n => e.toFun (consEnv x ρ n)) := by
        funext n
        cases n <;> simp
      refine (holds_iso e φ (consEnv x ρ)).2 ?_
      rw [← hsub]
      exact h (e.toFun x)

end FormulaSemantics

section ZFHypotheses

lemma zf_isSet {M : SetStruct.{u}} (hZF : SatisfiesZF M) (x : M.Dom) : IsSet M x := by
  rcases hZF.pairing x x with ⟨p, hp⟩
  exact ⟨p, (hp x).2 (Or.inl rfl)⟩

lemma zf_kpair_exists {M : SetStruct.{u}} (hZF : SatisfiesZF M) (a b : M.Dom) :
    ∃ p, IsKPair M p a b := by
  rcases hZF.pairing a a with ⟨s1, hs1⟩
  rcases hZF.pairing a b with ⟨s2, hs2⟩
  rcases hZF.pairing s1 s2 with ⟨p, hp⟩
  exact ⟨p, s1, s2, hs1, hs2, hp⟩

lemma zf_kpair_inj {M : SetStruct.{u}} (hZF : SatisfiesZF M) {p a b c d : M.Dom}
    (h1 : IsKPair M p a b) (h2 : IsKPair M p c d) : a = c ∧ b = d := by
  rcases h1 with ⟨s1, s2, hs1, hs2, hp1⟩
  rcases h2 with ⟨t1, t2, ht1, ht2, hp2⟩
  have hmem_s1 : s1 = t1 ∨ s1 = t2 := (hp2 s1).1 ((hp1 s1).2 (Or.inl rfl))
  have hmem_s2 : s2 = t1 ∨ s2 = t2 := (hp2 s2).1 ((hp1 s2).2 (Or.inr rfl))
  have hmem_t2 : t2 = s1 ∨ t2 = s2 := (hp1 t2).1 ((hp2 t2).2 (Or.inr rfl))
  have hac : a = c := by
    rcases hmem_s1 with rfl | rfl
    · rcases (ht1 a).1 ((hs1 a).2 (Or.inl rfl)) with h | h <;> exact h
    · rcases (hs1 c).1 ((ht2 c).2 (Or.inl rfl)) with h | h <;> exact h.symm
  subst hac
  have hs1t1 : s1 = t1 := hZF.extensionality s1 t1 fun z => (hs1 z).trans (ht1 z).symm
  refine ⟨rfl, ?_⟩
  rcases hmem_s2 with hs2e | hs2e
  · rw [hs2e] at hs2
    have hba : b = a := by
      rcases (ht1 b).1 ((hs2 b).2 (Or.inr rfl)) with h | h <;> exact h
    rcases hmem_t2 with ht2e | ht2e
    · rw [ht2e] at ht2
      have hda : d = a := by
        rcases (hs1 d).1 ((ht2 d).2 (Or.inr rfl)) with h | h <;> exact h
      rw [hba, hda]
    · rw [ht2e, hs2e] at ht2
      have hda : d = a := by
        rcases (ht1 d).1 ((ht2 d).2 (Or.inr rfl)) with h | h <;> exact h
      rw [hba, hda]
  · rw [hs2e] at hs2
    rcases (ht2 b).1 ((hs2 b).2 (Or.inr rfl)) with hba | hbd
    · subst hba
      have hda : d = b := by
        rcases (hs2 d).1 ((ht2 d).2 (Or.inr rfl)) with h | h <;> exact h
      exact hda.symm
    · exact hbd

lemma zf_irrefl {M : SetStruct.{u}} (hwf : WellFounded M.mem) (x : M.Dom) : ¬ M.mem x x := by
  have h : ∀ a, Acc M.mem a → ¬ M.mem a a := by
    intro a hacc
    induction hacc with
    | intro a _ ih => exact fun haa => ih a haa haa
  exact h x (hwf.apply x)

lemma zf_asymm {M : SetStruct.{u}} (hwf : WellFounded M.mem) {x y : M.Dom}
    (hxy : M.mem x y) : ¬ M.mem y x := by
  have h : ∀ a, Acc M.mem a → ∀ b, M.mem a b → ¬ M.mem b a := by
    intro a hacc
    induction hacc with
    | intro a _ ih => exact fun b hab hba => ih b hba a hba hab
  exact h x (hwf.apply x) y hxy

lemma zf_bisim_eq {M : SetStruct.{u}} (hZF : SatisfiesZF M) (hwf : WellFounded M.mem)
    {x y : M.Dom} (h : Bisim M x y) : x = y := by
  have hall : ∀ a, Acc M.mem a → ∀ b, Bisim M a b → a = b := by
    intro a hacc
    induction hacc with
    | intro a _ ih =>
      intro b ⟨R, hR, hRab⟩
      apply hZF.extensionality
      intro z
      constructor
      · intro hza
        rcases (hR a b hRab).1 z hza with ⟨w, hwb, hRzw⟩
        have hzw : z = w := ih z hza w ⟨R, hR, hRzw⟩
        exact hzw ▸ hwb
      · intro hzb
        rcases (hR a b hRab).2 z hzb with ⟨w, hwa, hRwz⟩
        have hwz : w = z := ih w hwa z ⟨R, hR, hRwz⟩
        exact hwz ▸ hwa
  exact hall x (hwf.apply x) y h

lemma zf_leastClass {M : SetStruct.{u}} (hZF : SatisfiesZF M) (hwf : WellFounded M.mem)
    (x : M.Dom) : LeastClass M x :=
  hwf.induction x fun a ih => .intro a (zf_isSet hZF a) (fun y hy => ih y hy)

lemma zf_finiteUnion {M : SetStruct.{u}} (hZF : SatisfiesZF M) (a b : M.Dom) :
    ∃ u : M.Dom, ∀ x, M.mem x u ↔ M.mem x a ∨ M.mem x b := by
  rcases hZF.pairing a b with ⟨p, hp⟩
  rcases hZF.union p with ⟨u, hu⟩
  refine ⟨u, fun x => ?_⟩
  rw [hu x]
  constructor
  · rintro ⟨y, hxy, hyp⟩
    rcases (hp y).1 hyp with rfl | rfl
    · exact Or.inl hxy
    · exact Or.inr hxy
  · rintro (hxa | hxb)
    · exact ⟨a, hxa, (hp a).2 (Or.inl rfl)⟩
    · exact ⟨b, hxb, (hp b).2 (Or.inr rfl)⟩

lemma zf_succ_exists {M : SetStruct.{u}} (hZF : SatisfiesZF M) (x : M.Dom) :
    ∃ s : M.Dom, IsSucc M s x := by
  rcases hZF.pairing x x with ⟨sx, hsx⟩
  rcases zf_finiteUnion hZF x sx with ⟨s, hs⟩
  refine ⟨s, fun z => ?_⟩
  rw [hs z, hsx z]
  simp only [or_self]

lemma zf_nat_empty {M : SetStruct.{u}} (hZF : SatisfiesZF M) {e : M.Dom} (he : IsEmpty M e) :
    IsNat M e := by
  intro v ⟨⟨e', he'v, he'⟩, _⟩
  have : e = e' := hZF.extensionality e e' fun z => ⟨fun h => False.elim (he z h), fun h => False.elim (he' z h)⟩
  rw [this]; exact he'v

lemma zf_nat_succ {M : SetStruct.{u}} (hZF : SatisfiesZF M) {x s : M.Dom}
    (hx : IsNat M x) (hs : IsSucc M s x) : IsNat M s := by
  intro v hv
  rcases hv.2 x (hx v hv) with ⟨s', hs'v, hs'⟩
  have : s = s' := hZF.extensionality s s' fun z => (hs z).trans (hs' z).symm
  rw [this]; exact hs'v

lemma zf_strongInfinity {M : SetStruct.{u}} (hZF : SatisfiesZF M) (hwf : WellFounded M.mem) :
    ∃ I : M.Dom, IsSet M I ∧
      ∀ x : M.Dom, M.mem x I ↔
        ∀ v : M.Dom, IsSet M v →
          (∀ w : M.Dom, IsSet M w → (∀ u : M.Dom, ¬ M.mem u w) → M.mem w v) →
          (∀ w u : M.Dom, IsSet M w → IsSet M u → M.mem w v →
            (∀ y : M.Dom, M.mem y u ↔ IsSet M y ∧ Subset M y w) → M.mem u v) →
          M.mem x v := by
  let e : M.Dom := Classical.choose hZF.emptySet
  have he : IsEmpty M e := Classical.choose_spec hZF.emptySet
  let stepN : M.Dom → M.Dom := fun x => Classical.choose (zf_succ_exists hZF x)
  have hstepN : ∀ x, IsSucc M (stepN x) x := fun x => Classical.choose_spec (zf_succ_exists hZF x)
  let N : Nat → M.Dom := Nat.rec e (fun _ x => stepN x)
  let stepV : M.Dom → M.Dom := fun x => Classical.choose (hZF.powerSet x)
  have hstepV : ∀ x, IsPowerSet M (stepV x) x := fun x => Classical.choose_spec (hZF.powerSet x)
  let V : Nat → M.Dom := Nat.rec e (fun _ x => stepV x)
  have hN_nat : ∀ n, IsNat M (N n) := by
    intro n
    induction n with
    | zero => exact zf_nat_empty hZF he
    | succ n ih => exact zf_nat_succ hZF ih (hstepN (N n))
  have hN_trans : ∀ n x y, M.mem y x → M.mem x (N n) → M.mem y (N n) := by
    intro n
    induction n with
    | zero => intro _ _ _ hx; exact False.elim (he _ hx)
    | succ n ih =>
      intro x y hyx hx
      rcases (hstepN (N n) x).1 hx with hxn | rfl
      · exact (hstepN (N n) y).2 (Or.inl (ih x y hyx hxn))
      · exact (hstepN (N n) y).2 (Or.inl hyx)
  have hN_mono : ∀ {m n}, m ≤ n → M.mem (N m) (N n) ∨ N m = N n := by
    intro m n hmn
    induction hmn with
    | refl => exact Or.inr rfl
    | @step k _ ih =>
      left
      rcases ih with h | h
      · exact (hstepN (N k) (N m)).2 (Or.inl h)
      · exact (hstepN (N k) (N m)).2 (Or.inr h)
  have hN_mem_succ : ∀ n, M.mem (N n) (N (n + 1)) := fun n =>
    (hstepN (N n) (N n)).2 (Or.inr rfl)
  have hN_succ_inj : ∀ {x k}, IsSucc M (N (k + 1)) x → x = N k := by
    intro x k hs
    have hkx : M.mem x (N (k + 1)) := (hs x).2 (Or.inr rfl)
    rcases (hstepN (N k) x).1 hkx with hx_in | hx_eq
    · exfalso
      have hnk_in : M.mem (N k) (N (k + 1)) := hN_mem_succ k
      rcases (hs (N k)).1 hnk_in with hnk_x | hnk_eq
      · exact zf_asymm hwf hx_in hnk_x
      · subst hnk_eq; exact zf_irrefl hwf (N k) hx_in
    · exact hx_eq
  have hN_eq_imp : ∀ {m n}, N m = N n → m = n := by
    intro m
    induction m with
    | zero =>
      intro n h
      cases n with
      | zero => rfl
      | succ n =>
        exfalso
        have hm : M.mem (N n) (N 0) := h ▸ hN_mem_succ n
        exact he (N n) hm
    | succ m ih =>
      intro n h
      cases n with
      | zero =>
        exfalso
        have hm : M.mem (N m) (N 0) := h.symm ▸ hN_mem_succ m
        exact he (N m) hm
      | succ n =>
        have hs : IsSucc M (N (n + 1)) (N m) := h ▸ hstepN (N m)
        exact congrArg Nat.succ (ih (hN_succ_inj hs))
  have hV_exists : ∀ n, ∃ f, IsVSeq M f (N n) ∧
      KRelMem M f (N n) (V n) ∧
      (∀ k v, KRelMem M f k v → M.mem k (N n) ∨ k = N n) := by
    intro n
    induction n with
    | zero =>
      rcases zf_kpair_exists hZF e e with ⟨p, hp⟩
      rcases hZF.pairing p p with ⟨f, hf⟩
      have hrel : ∀ k v, KRelMem M f k v ↔ k = e ∧ v = e := by
        intro k v
        constructor
        · rintro ⟨q, hqf, hq⟩
          have hqp : q = p := by
            rcases (hf q).1 hqf with h | h <;> exact h
          rw [hqp] at hq
          exact zf_kpair_inj hZF hq hp
        · rintro ⟨rfl, rfl⟩
          exact ⟨p, (hf p).2 (Or.inl rfl), hp⟩
      refine ⟨f, ⟨?_, ?_, ?_, ?_⟩, (hrel e e).2 ⟨rfl, rfl⟩, ?_⟩
      · intro k hk
        rcases hk with hke | rfl
        · exact False.elim (he k hke)
        · exact ⟨e, (hrel e e).2 ⟨rfl, rfl⟩⟩
      · intro k v₁ v₂ h1 h2
        rw [((hrel k v₁).1 h1).2, ((hrel k v₂).1 h2).2]
      · intro k v h1 _
        rw [((hrel k v).1 h1).2]; exact he
      · intro k s v₁ v₂ _ h2 hs
        have hse : s = e := ((hrel s v₂).1 h2).1
        rw [hse] at hs
        exact False.elim (he k ((hs k).2 (Or.inr rfl)))
      · intro k v h1
        exact Or.inr ((hrel k v).1 h1).1
    | succ n ih =>
      rcases ih with ⟨f, ⟨hf1, hf2, hf3, hf4⟩, hf_last, hf_dom⟩
      rcases zf_kpair_exists hZF (N (n + 1)) (V (n + 1)) with ⟨p, hp⟩
      rcases hZF.pairing p p with ⟨sp, hsp⟩
      rcases zf_finiteUnion hZF f sp with ⟨f', hf'⟩
      have hrel : ∀ k v, KRelMem M f' k v ↔ KRelMem M f k v ∨ (k = N (n + 1) ∧ v = V (n + 1)) := by
        intro k v
        constructor
        · rintro ⟨q, hqf', hq⟩
          rcases (hf' q).1 hqf' with hqf | hqsp
          · exact Or.inl ⟨q, hqf, hq⟩
          · have hqp : q = p := by
              rcases (hsp q).1 hqsp with h | h <;> exact h
            rw [hqp] at hq
            exact Or.inr (zf_kpair_inj hZF hq hp)
        · rintro (⟨q, hqf, hq⟩ | ⟨rfl, rfl⟩)
          · exact ⟨q, (hf' q).2 (Or.inl hqf), hq⟩
          · exact ⟨p, (hf' p).2 (Or.inr ((hsp p).2 (Or.inl rfl))), hp⟩
      have hfresh : ∀ v, ¬ KRelMem M f (N (n + 1)) v := by
        intro v hv
        rcases hf_dom (N (n + 1)) v hv with hm | heq
        · exact zf_asymm hwf (hN_mem_succ n) hm
        · exact zf_irrefl hwf (N n) (heq ▸ hN_mem_succ n)
      refine ⟨f', ⟨?_, ?_, ?_, ?_⟩, (hrel _ _).2 (Or.inr ⟨rfl, rfl⟩), ?_⟩
      · intro k hk
        rcases hk with hkm | rfl
        · rcases (hstepN (N n) k).1 hkm with hkn | rfl
          · rcases hf1 k (Or.inl hkn) with ⟨v, hv⟩
            exact ⟨v, (hrel k v).2 (Or.inl hv)⟩
          · exact ⟨V n, (hrel (N n) (V n)).2 (Or.inl hf_last)⟩
        · exact ⟨V (n + 1), (hrel _ _).2 (Or.inr ⟨rfl, rfl⟩)⟩
      · intro k v₁ v₂ h1 h2
        rcases (hrel k v₁).1 h1 with h1' | ⟨rfl, rfl⟩
        · rcases (hrel k v₂).1 h2 with h2' | ⟨rfl, _⟩
          · exact hf2 k v₁ v₂ h1' h2'
          · exact False.elim (hfresh v₁ h1')
        · rcases (hrel (N (n + 1)) v₂).1 h2 with h2' | ⟨_, rfl⟩
          · exact False.elim (hfresh v₂ h2')
          · rfl
      · intro k v h1 hk
        rcases (hrel k v).1 h1 with h1' | ⟨rfl, _⟩
        · exact hf3 k v h1' hk
        · exact False.elim (hk (N n) (hN_mem_succ n))
      · intro k s v₁ v₂ h1 h2 hs
        rcases (hrel s v₂).1 h2 with h2' | ⟨rfl, rfl⟩
        · have hs_dom := hf_dom s v₂ h2'
          have hk_in : M.mem k (N n) := by
            rcases hs_dom with hsm | rfl
            · exact hN_trans n s k ((hs k).2 (Or.inr rfl)) hsm
            · exact (hs k).2 (Or.inr rfl)
          rcases (hrel k v₁).1 h1 with h1' | ⟨rfl, _⟩
          · exact hf4 k s v₁ v₂ h1' h2' hs
          · exfalso
            exact zf_asymm hwf (hN_mem_succ n) hk_in
        · have hkn : k = N n := hN_succ_inj hs
          subst hkn
          rcases (hrel (N n) v₁).1 h1 with h1' | ⟨heq, _⟩
          · have hv1 : v₁ = V n := hf2 (N n) v₁ (V n) h1' hf_last
            subst hv1
            exact hstepV (V n)
          · exfalso
            exact zf_irrefl hwf (N n) (heq ▸ hN_mem_succ n)
      · intro k v h1
        rcases (hrel k v).1 h1 with h1' | ⟨rfl, _⟩
        · rcases hf_dom k v h1' with hm | rfl
          · exact Or.inl ((hstepN (N n) k).2 (Or.inl hm))
          · exact Or.inl (hN_mem_succ n)
        · exact Or.inr rfl
  have hV_unique : ∀ n f₁ f₂, IsVSeq M f₁ (N n) → IsVSeq M f₂ (N n) →
      ∀ k, k ≤ n → ∀ v₁ v₂, KRelMem M f₁ (N k) v₁ → KRelMem M f₂ (N k) v₂ → v₁ = v₂ := by
    intro n f₁ f₂ h1 h2 k
    induction k with
    | zero =>
      intro _ v₁ v₂ hv₁ hv₂
      have he1 : IsEmpty M v₁ := h1.2.2.1 (N 0) v₁ hv₁ he
      have he2 : IsEmpty M v₂ := h2.2.2.1 (N 0) v₂ hv₂ he
      exact hZF.extensionality v₁ v₂ fun z => ⟨fun h => False.elim (he1 z h), fun h => False.elim (he2 z h)⟩
    | succ k ih =>
      intro hk v₁ v₂ hv₁ hv₂
      have hkm : M.mem (N k) (N n) ∨ N k = N n := hN_mono (Nat.le_of_succ_le hk)
      rcases h1.1 (N k) hkm with ⟨w₁, hw₁⟩
      rcases h2.1 (N k) hkm with ⟨w₂, hw₂⟩
      have hw : w₁ = w₂ := ih (Nat.le_of_succ_le hk) w₁ w₂ hw₁ hw₂
      subst hw
      have hp1 : IsPowerSet M v₁ w₁ := h1.2.2.2 (N k) (N (k + 1)) w₁ v₁ hw₁ hv₁ (hstepN (N k))
      have hp2 : IsPowerSet M v₂ w₁ := h2.2.2.2 (N k) (N (k + 1)) w₁ v₂ hw₂ hv₂ (hstepN (N k))
      exact hZF.extensionality v₁ v₂ fun z => (hp1 z).trans (hp2 z).symm
  rcases hZF.infinity with ⟨ω, ⟨eω, heω, heω_empty⟩, hω_succ⟩
  have hω_ind : IsInductive M ω := ⟨⟨eω, heω, heω_empty⟩, hω_succ⟩
  let ρ0 : Nat → M.Dom := fun _ => e
  have hNatId_func : ∀ x y z : M.Dom,
      Holds M fmNatId (consEnv y (consEnv x ρ0)) →
      Holds M fmNatId (consEnv z (consEnv x ρ0)) → y = z := by
    intro x y z hy hz
    rw [holds_fmNatId] at hy hz
    rw [hy.1, hz.1]
  rcases hZF.replacement fmNatId ρ0 ω hNatId_func with ⟨ω₀, hω₀⟩
  have hω₀_iff : ∀ x, M.mem x ω₀ ↔ IsNat M x := by
    intro x
    rw [hω₀ x]
    constructor
    · rintro ⟨w, _, hw⟩
      rw [holds_fmNatId] at hw
      rw [hw.1]; exact hw.2
    · intro hx
      exact ⟨x, hx ω hω_ind, (holds_fmNatId M x x ρ0).2 ⟨rfl, hx⟩⟩
  have hEoS_func : ∀ x y z : M.Dom,
      Holds M fmEmptyOrSuccId (consEnv y (consEnv x ρ0)) →
      Holds M fmEmptyOrSuccId (consEnv z (consEnv x ρ0)) → y = z := by
    intro x y z hy hz
    rw [holds_fmEmptyOrSuccId] at hy hz
    rw [hy.1, hz.1]
  rcases hZF.replacement fmEmptyOrSuccId ρ0 ω₀ hEoS_func with ⟨w, hw⟩
  have hw_ind : IsInductive M w := by
    constructor
    · refine ⟨e, ?_, he⟩
      rw [hw e]
      exact ⟨e, (hω₀_iff e).2 (zf_nat_empty hZF he),
        (holds_fmEmptyOrSuccId M e e ρ0).2 ⟨rfl, Or.inl he⟩⟩
    · intro x hxw
      have hxnat : IsNat M x := by
        rw [hw x] at hxw
        rcases hxw with ⟨y, hy, hxy⟩
        rw [holds_fmEmptyOrSuccId] at hxy
        rw [hxy.1]; exact (hω₀_iff y).1 hy
      refine ⟨stepN x, ?_, hstepN x⟩
      rw [hw (stepN x)]
      exact ⟨stepN x, (hω₀_iff (stepN x)).2 (zf_nat_succ hZF hxnat (hstepN x)),
        (holds_fmEmptyOrSuccId M (stepN x) (stepN x) ρ0).2 ⟨rfl, Or.inr ⟨x, hxnat, hstepN x⟩⟩⟩
  have hnat_is_N : ∀ x, IsNat M x → ∃ n : Nat, x = N n := by
    intro x
    refine hwf.induction (C := fun x => IsNat M x → ∃ n : Nat, x = N n) x ?_
    intro a ih hanat
    have haw : M.mem a w := hanat w hw_ind
    rw [hw a] at haw
    rcases haw with ⟨y, _, hya⟩
    rw [holds_fmEmptyOrSuccId] at hya
    rcases hya with ⟨rfl, hemp | ⟨k, hknat, hsucc⟩⟩
    · refine ⟨0, ?_⟩
      exact hZF.extensionality a e fun z => ⟨fun h => False.elim (hemp z h), fun h => False.elim (he z h)⟩
    · have hky : M.mem k a := (hsucc k).2 (Or.inr rfl)
      rcases ih k hky hknat with ⟨n, rfl⟩
      refine ⟨n + 1, ?_⟩
      exact hZF.extensionality a (N (n + 1)) fun z => (hsucc z).trans (hstepN (N n) z).symm
  have hVG_func : ∀ x y z : M.Dom,
      Holds M fmVGraph (consEnv y (consEnv x ρ0)) →
      Holds M fmVGraph (consEnv z (consEnv x ρ0)) → y = z := by
    intro x y z hy hz
    rw [holds_fmVGraph] at hy hz
    rcases hnat_is_N x hy.1 with ⟨n, rfl⟩
    rcases hy.2 with ⟨f₁, hf₁, hrel₁⟩
    rcases hz.2 with ⟨f₂, hf₂, hrel₂⟩
    exact hV_unique n f₁ f₂ hf₁ hf₂ n (Nat.le_refl n) y z hrel₁ hrel₂
  rcases hZF.replacement fmVGraph ρ0 ω₀ hVG_func with ⟨I, hI⟩
  have hI_iff : ∀ y, M.mem y I ↔ ∃ n : Nat, y = V n := by
    intro y
    rw [hI y]
    constructor
    · rintro ⟨x, hxω, hxy⟩
      rw [holds_fmVGraph] at hxy
      rcases hnat_is_N x ((hω₀_iff x).1 hxω) with ⟨n, rfl⟩
      rcases hxy.2 with ⟨f₁, hf₁, hrel₁⟩
      rcases hV_exists n with ⟨f₂, hf₂, hrel₂, _⟩
      exact ⟨n, hV_unique n f₁ f₂ hf₁ hf₂ n (Nat.le_refl n) y (V n) hrel₁ hrel₂⟩
    · rintro ⟨n, rfl⟩
      rcases hV_exists n with ⟨f, hf, hrel, _⟩
      exact ⟨N n, (hω₀_iff (N n)).2 (hN_nat n), (holds_fmVGraph M (V n) (N n) ρ0).2 ⟨hN_nat n, f, hf, hrel⟩⟩
  refine ⟨I, zf_isSet hZF I, fun x => ?_⟩
  constructor
  · intro hxI v _ hv0 hvS
    rcases (hI_iff x).1 hxI with ⟨n, rfl⟩
    have hV_in_v : ∀ m, M.mem (V m) v := by
      intro m
      induction m with
      | zero => exact hv0 e (zf_isSet hZF e) he
      | succ m ih =>
        exact hvS (V m) (V (m + 1)) (zf_isSet hZF (V m)) (zf_isSet hZF (V (m + 1))) ih
          (fun y => ⟨fun h => ⟨zf_isSet hZF y, (hstepV (V m) y).1 h⟩, fun ⟨_, h⟩ => (hstepV (V m) y).2 h⟩)
    exact hV_in_v n
  · intro hall
    refine hall I (zf_isSet hZF I) ?_ ?_
    · intro w _ hw
      have hwe : w = e := hZF.extensionality w e fun z => ⟨fun h => False.elim (hw z h), fun h => False.elim (he z h)⟩
      exact (hI_iff w).2 ⟨0, hwe⟩
    · intro w u _ _ hwI hu
      rcases (hI_iff w).1 hwI with ⟨n, rfl⟩
      have huv : u = V (n + 1) := hZF.extensionality u (V (n + 1)) fun y =>
        ⟨fun h => (hstepV (V n) y).2 ((hu y).1 h).2, fun h => (hu y).2 ⟨zf_isSet hZF y, (hstepV (V n) y).1 h⟩⟩
      exact (hI_iff u).2 ⟨n + 1, huv⟩

lemma zf_implies_st {M : SetStruct.{u}} (hZF : SatisfiesZF M) (hwf : WellFounded M.mem) :
    SatisfiesST M where
  strongInfinity := zf_strongInfinity hZF hwf
  finiteUnion a b _ _ := by
    rcases zf_finiteUnion hZF a b with ⟨u, hu⟩
    exact ⟨u, zf_isSet hZF u, hu⟩
  infiniteUnion a _ := by
    rcases hZF.union a with ⟨u, hu⟩
    exact ⟨u, zf_isSet hZF u, hu⟩
  powerSet a _ := by
    rcases hZF.powerSet a with ⟨p, hp⟩
    exact ⟨p, zf_isSet hZF p, fun x => ⟨fun h => ⟨zf_isSet hZF x, (hp x).1 h⟩, fun ⟨_, h⟩ => (hp x).2 h⟩⟩
  extentReplacement φ ρ a _ hext := by
    have hfunc : ∀ x y z : M.Dom,
        Holds M φ (consEnv y (consEnv x ρ)) → Holds M φ (consEnv z (consEnv x ρ)) → y = z :=
      fun x y z hy hz => hZF.extensionality y z (hext x y z hy hz)
    rcases hZF.replacement φ ρ a hfunc with ⟨r, hr⟩
    exact ⟨r, zf_isSet hZF r, hr⟩

def zf_scottIso {M : SetStruct.{u}} (hZF : SatisfiesZF M) (hwf : WellFounded M.mem) :
    SetStructIso (ScottQuot M) M where
  toFun := Quotient.lift (fun x : SubI M => x.1) (fun _ _ h => zf_bisim_eq hZF hwf h)
  invFun x := Quotient.mk (bisimSetoid M) ⟨x, zf_leastClass hZF hwf x⟩
  left_inv a := by
    induction a using Quotient.inductionOn with
    | _ x => apply Quotient.sound; exact bisim_refl M x.1
  right_inv _ := rfl
  map_mem a b := by
    induction a using Quotient.inductionOn with
    | _ x =>
      induction b using Quotient.inductionOn with
      | _ y =>
        constructor
        · rintro ⟨u, huy, hux⟩
          have : u = x.1 := zf_bisim_eq hZF hwf hux
          change M.mem x.1 y.1
          exact this ▸ huy
        · intro hxy
          exact ⟨x.1, hxy, bisim_refl M x.1⟩

end ZFHypotheses

section ZFModel

abbrev zfModel : SetStruct.{1} where
  Dom := ZFSet.{0}
  mem := (· ∈ ·)

lemma zfModel_wf : WellFounded zfModel.mem := ZFSet.mem_wf

lemma zfModel_satisfiesZF : SatisfiesZF zfModel where
  extensionality a b h := ZFSet.ext (x := a) (y := b) h
  regularity := fun (a : ZFSet.{0}) ⟨(x : ZFSet.{0}), hxa⟩ => by
    have hne : a ≠ (∅ : ZFSet.{0}) := fun h => ZFSet.notMem_empty x (h ▸ hxa)
    rcases ZFSet.regularity a hne with ⟨y, hya, hdisj⟩
    refine ⟨y, hya, fun (z : ZFSet.{0}) hzy hza => ?_⟩
    have hz : z ∈ a ∩ y := ZFSet.mem_inter.2 ⟨hza, hzy⟩
    rw [hdisj] at hz
    exact ZFSet.notMem_empty z hz
  emptySet := ⟨(∅ : ZFSet.{0}), ZFSet.notMem_empty⟩
  pairing := fun (a b : ZFSet.{0}) => ⟨({a, b} : ZFSet.{0}), fun _ => ZFSet.mem_pair⟩
  union := fun (a : ZFSet.{0}) => ⟨ZFSet.sUnion a, fun (x : ZFSet.{0}) => by
    change x ∈ ZFSet.sUnion a ↔ ∃ y : ZFSet.{0}, x ∈ y ∧ y ∈ a
    rw [ZFSet.mem_sUnion]
    exact ⟨fun ⟨y, hya, hxy⟩ => ⟨y, hxy, hya⟩, fun ⟨y, hxy, hya⟩ => ⟨y, hya, hxy⟩⟩⟩
  powerSet := fun (a : ZFSet.{0}) => ⟨ZFSet.powerset a, fun _ => ZFSet.mem_powerset⟩
  infinity := by
    refine ⟨ZFSet.omega, ⟨(∅ : ZFSet.{0}), ZFSet.omega_zero, ZFSet.notMem_empty⟩, ?_⟩
    intro (x : ZFSet.{0}) hx
    refine ⟨(insert x x : ZFSet.{0}), ZFSet.omega_succ hx, fun (z : ZFSet.{0}) => ?_⟩
    change z ∈ insert x x ↔ z ∈ x ∨ z = x
    rw [ZFSet.mem_insert_iff]
    exact or_comm
  replacement := fun φ ρ (a : ZFSet.{0}) hfunc => by
    classical
    let f : a → ZFSet.{0} := fun x =>
      if h : ∃ y : ZFSet.{0}, Holds zfModel φ (consEnv y (consEnv x.1 ρ)) then Classical.choose h else (∅ : ZFSet.{0})
    refine ⟨(ZFSet.range f).sep (fun y => ∃ x : ZFSet.{0}, x ∈ a ∧ Holds zfModel φ (consEnv y (consEnv x ρ))),
      fun (y : ZFSet.{0}) => ?_⟩
    change y ∈ (ZFSet.range f).sep _ ↔ ∃ x : ZFSet.{0}, x ∈ a ∧ Holds zfModel φ (consEnv y (consEnv x ρ))
    rw [ZFSet.mem_sep]
    constructor
    · exact And.right
    · rintro ⟨x, hxa, hxy⟩
      refine ⟨?_, x, hxa, hxy⟩
      rw [ZFSet.mem_range]
      refine ⟨⟨x, hxa⟩, ?_⟩
      have hex : ∃ z : ZFSet.{0}, Holds zfModel φ (consEnv z (consEnv x ρ)) := ⟨y, hxy⟩
      dsimp only [f]
      rw [dif_pos hex]
      exact hfunc x _ y (Classical.choose_spec hex) hxy

end ZFModel

section SeparationExample

inductive SepDom : Type
  | e1
  | e2
  | q

def sepStruct : SetStruct.{0} where
  Dom := SepDom
  mem _ y := match y with | .q => True | .e1 => False | .e2 => False

lemma sep_example :
    ∃ M : SetStruct.{0},
      (∃ a b : M.Dom, a ≠ b ∧ Coext M a b) ∧
      (∃ q : M.Dom, M.mem q q ∧ ¬ LeastClass M q) ∧
      (∃ x : M.Dom, LeastClass M x) ∧
      (∀ a b : (ScottQuot M).Dom, Coext (ScottQuot M) a b → a = b) ∧
      WellFounded (ScottQuot M).mem := by
  refine ⟨sepStruct, ?_, ?_, ?_, scottQuot_ext sepStruct, scottQuot_wf sepStruct⟩
  · exact ⟨SepDom.e1, SepDom.e2, fun h => SepDom.noConfusion h, fun _ => Iff.rfl⟩
  · refine ⟨SepDom.q, trivial, fun hq => ?_⟩
    have hacc : ∀ a, Acc sepStruct.mem a → ¬ sepStruct.mem a a := by
      intro a ha
      induction ha with
      | intro a _ ih => exact fun haa => ih a haa haa
    exact hacc SepDom.q (leastClass_acc hq) trivial
  · exact ⟨SepDom.e1, LeastClass.intro (M := sepStruct) SepDom.e1 ⟨SepDom.q, trivial⟩ (fun _ h => False.elim h)⟩

end SeparationExample

end OMA.P_mo_431372

theorem OMA.solution : type_of% @OMA.S_mo_431372.main := by
  open OMA.P_mo_431372 in
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro M
    exact ⟨leastClass_iff M, leastClass_ind M, scottQuot_ext M, scottQuot_wf M,
      holds_regularity_of_wf (ScottQuot M) (scottQuot_wf M)⟩
  · intro M hST
    exact ⟨scottQuot_st_empty M hST, scottQuot_st_pairing M hST, scottQuot_st_union M hST⟩
  · intro M hZF hwf
    have hST := zf_implies_st hZF hwf
    have hL := zf_leastClass hZF hwf
    let e := zf_scottIso hZF hwf
    have hpres : ∀ (φ : Formula) (ρ : Nat → (ScottQuot M).Dom),
        Holds (ScottQuot M) φ ρ ↔ Holds M φ (fun n => e.toFun (ρ n)) :=
      holds_iso e
    refine ⟨hST, hL, ⟨e, hpres⟩, ?_, ?_⟩
    · intro h ρ
      exact (hpres (.neg axiomAC) ρ).2 (h (fun n => e.toFun (ρ n)))
    · intro h ρ
      exact (hpres (.neg axiomCH) ρ).2 (h (fun n => e.toFun (ρ n)))
  · exact ⟨zfModel, zfModel_satisfiesZF, zfModel_wf,
      zf_implies_st zfModel_satisfiesZF zfModel_wf,
      zf_leastClass zfModel_satisfiesZF zfModel_wf,
      scottQuot_ext zfModel,
      scottQuot_wf zfModel⟩
  · exact sep_example
