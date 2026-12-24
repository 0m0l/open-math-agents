import OMAStatements.S_mo_471017
import Mathlib.Tactic.Group
import Mathlib.Data.Quot

open OMA.S_mo_471017

namespace OMA.P_mo_471017

lemma compC {M N : Type*} [Monoid M] [Monoid N] {f g h : M →* N}
    {b c : N} (hb : relCenter f g b) (hc : relCenter g h c) :
    relCenter f h (c * b) := by
  intro a
  calc
    (c * b) * f a = c * (b * f a) := mul_assoc ..
    _ = c * (g a * b) := by rw [hb a]
    _ = (c * g a) * b := (mul_assoc ..).symm
    _ = h a * (c * b) := by rw [hc a, mul_assoc]

variable {G H : Type*} [Group G] [Group H] {f g k : G →* H}

lemma invC {b : H} (hb : relCenter f g b) : relCenter g f b⁻¹ := by
  intro a
  calc
    b⁻¹ * g a = b⁻¹ * (g a * b) * b⁻¹ := by group
    _ = b⁻¹ * (b * f a) * b⁻¹ := by rw [hb a]
    _ = f a * b⁻¹ := by group

lemma reflR (x : H) : relConj f g x x := ⟨1, by simp⟩

lemma symmR {x y : H} : relConj f g x y → relConj f g y x := by
  rintro ⟨a, rfl⟩
  refine ⟨a⁻¹, ?_⟩
  simp only [map_inv, inv_inv]
  group

lemma transR {x y z : H} : relConj f g x y → relConj f g y z → relConj f g x z := by
  rintro ⟨a, rfl⟩ ⟨b, rfl⟩
  refine ⟨a * b, ?_⟩
  simp only [map_mul, mul_inv_rev]
  group

lemma stepR (a : G) (b : H) : relConj f g (f a * b) (b * g a) :=
  ⟨a, by group⟩

lemma rightR {b x y : H} (hb : relCenter k g b) :
    relConj f g x y → relConj f k (x * b) (y * b) := by
  rintro ⟨a, rfl⟩
  refine ⟨a, ?_⟩
  calc
    _ = (f a)⁻¹ * x * (g a * b) := by group
    _ = (f a)⁻¹ * x * (b * k a) := by rw [hb a]
    _ = _ := by group

lemma leftR {b x y : H} (hb : relCenter f k b) :
    relConj f g x y → relConj k g (b * x) (b * y) := by
  rintro ⟨a, rfl⟩
  refine ⟨a, ?_⟩
  have e := hb a⁻¹
  simp only [map_inv] at e
  calc
    _ = (b * (f a)⁻¹) * x * g a := by group
    _ = ((k a)⁻¹ * b) * x * g a := by rw [e]
    _ = _ := by group

end OMA.P_mo_471017

open OMA.P_mo_471017

theorem OMA.solution : type_of% @OMA.S_mo_471017.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ⟨?_, ?_⟩⟩
  · intro G _ b b₁ b₂
    refine ⟨?_, Iff.rfl, fun _ => Iff.rfl⟩
    exact ⟨fun h a => (h a).symm, fun h a => (h a).symm⟩
  · intro G H _ _ f g h
    refine ⟨fun _ _ => compC, ?_, ?_, ?_⟩
    · intro b
      exact ⟨invC, fun hb => by simpa using invC hb⟩
    · intro b c hb hc
      exact ⟨compC hc (invC hb), compC (invC hc) hb⟩
    · constructor
      · intro hfg
        ext a
        simpa using hfg a
      · rintro rfl a
        simp
  · intro G H _ _ f g
    refine ⟨⟨reflR, symmR, transR⟩, ?_, ?_⟩
    · intro b
      refine ⟨by simp, ?_, ?_⟩
      · intro a d ha hd
        simp only [map_mul, mul_inv_rev]
        calc
          _ = (f d)⁻¹ * ((f a)⁻¹ * b * g a) * g d := by group
          _ = b := by rw [ha, hd]
      · intro a ha
        simp only [map_inv, inv_inv]
        calc
          _ = f a * ((f a)⁻¹ * b * g a) * (g a)⁻¹ := by rw [ha]
          _ = b := by group
    · intro b
      constructor
      · intro hb y
        rintro ⟨a, rfl⟩
        calc
          _ = (f a)⁻¹ * (b * g a) := by group
          _ = b := by rw [hb a]; group
      · intro hb a
        have e := hb _ ⟨a, rfl⟩
        calc
          _ = f a * ((f a)⁻¹ * b * g a) := by group
          _ = f a * b := by rw [e]
  · intro G H _ _ f g b hb
    let R : RelCl f g → RelCl f f := Quot.map (· * b) (fun {_ _} e => rightR hb e)
    let R' : RelCl f f → RelCl f g := Quot.map (· * b⁻¹) (fun {_ _} e => rightR (invC hb) e)
    let L : RelCl f g → RelCl g g := Quot.map (b * ·) (fun {_ _} e => leftR hb e)
    let L' : RelCl g g → RelCl f g := Quot.map (b⁻¹ * ·) (fun {_ _} e => leftR (invC hb) e)
    refine ⟨⟨R, R', fun _ => rfl, ?_, ?_⟩, ⟨L, L', fun _ => rfl, ?_, ?_⟩⟩
    · intro q
      refine Quot.inductionOn q fun x => ?_
      change Quot.mk _ ((x * b) * b⁻¹) = Quot.mk _ x
      congr 1 <;> group
    · intro q
      refine Quot.inductionOn q fun x => ?_
      change Quot.mk _ ((x * b⁻¹) * b) = Quot.mk _ x
      congr 1 <;> group
    · intro q
      refine Quot.inductionOn q fun x => ?_
      change Quot.mk _ (b⁻¹ * (b * x)) = Quot.mk _ x
      congr 1 <;> group
    · intro q
      refine Quot.inductionOn q fun x => ?_
      change Quot.mk _ (b * (b⁻¹ * x)) = Quot.mk _ x
      congr 1 <;> group
  · intro G H K G' X _ _ _ _ f g ψ α
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · intro χ
      constructor
      · rintro ⟨χ', h⟩ a b
        exact (h _).symm.trans ((congrArg χ' (Quot.sound (stepR a b))).symm.trans (h _))
      · intro h
        refine ⟨Quot.lift χ ?_, fun _ => rfl⟩
        rintro x y ⟨a, rfl⟩
        have e := h a ((f a)⁻¹ * x)
        rw [show f a * ((f a)⁻¹ * x) = x by group] at e
        exact e.symm
    · intro b hb a
      simpa using congrArg ψ (hb a)
    · refine ⟨Quot.map ψ ?_, fun _ => rfl⟩
      rintro x y ⟨a, rfl⟩
      exact ⟨a, by simp⟩
    · exact fun b hb a => hb (α a)
    · let p : RelCl (f.comp α) (g.comp α) → RelCl f g :=
        Quot.map id (fun {_ _} ⟨a, e⟩ => ⟨α a, e⟩)
      refine ⟨p, fun _ => rfl, ?_⟩
      intro q
      refine Quot.inductionOn q fun b => ?_
      exact ⟨Quot.mk _ b, rfl⟩
  · intro M N X _ _ f g h
    refine ⟨fun _ _ => compC, ?_⟩
    intro χ
    constructor
    · rintro ⟨χ', hχ⟩ a b
      exact (hχ _).symm.trans ((congrArg χ' (Quot.sound (monoidRelConj.step ⟨a,b,rfl,rfl⟩))).trans (hχ _))
    · intro hχ
      refine ⟨Quot.lift χ ?_, fun _ => rfl⟩
      intro x y e
      induction e with
      | step h => obtain ⟨a,b,rfl,rfl⟩ := h; exact hχ a b
      | refl => rfl
      | symm _ ih => exact ih.symm
      | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂
  · intro G H _ _ f g x y
    constructor
    · intro e
      induction e with
      | step h => obtain ⟨a,b,rfl,rfl⟩ := h; exact stepR a b
      | refl => exact reflR _
      | symm _ ih => exact symmR ih
      | trans _ _ ih₁ ih₂ => exact transR ih₁ ih₂
    · rintro ⟨a,rfl⟩
      exact monoidRelConj.step ⟨a, (f a)⁻¹ * x, by group, rfl⟩
