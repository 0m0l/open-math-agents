import OMAStatements.S_mo_351366
import Mathlib.Tactic.Order

open OMA.S_mo_351366

namespace OMA.P_mo_351366

theorem suffixDK {R : RelCat} (h : HasTwoOutOfThree R) (q : Nat)
    {X₁ X₂ Y : R.cat.Obj} {a : R.cat.Hom X₁ X₂}
    {z₁ : ZigZag R (List.replicate q .bwd) X₁ Y}
    {z₂ : ZigZag R (List.replicate q .bwd) X₂ Y}
    (m : HammockMorFrom R a z₁ z₂) : R.W a ∧ IsDKHammock m := by
  induction q generalizing X₁ X₂ with
  | zero =>
    cases m
    exact ⟨R.w_id _, trivial⟩
  | succ q ih =>
    cases m with
    | consBwd _ sq rest =>
      have hr := ih rest
      exact ⟨(h _ _).1 ‹_› (sq ▸ R.w_comp hr.1 ‹_›), hr⟩

theorem outerDK {R : RelCat} (h : HasTwoOutOfThree R) (p q : Nat)
    {X₁ X₂ Y : R.cat.Obj} {a : R.cat.Hom X₁ X₂}
    {z₁ : ZigZag R (outerBwdShape p q) X₁ Y}
    {z₂ : ZigZag R (outerBwdShape p q) X₂ Y}
    (m : HammockMorFrom R a z₁ z₂) (ha : R.W a) : IsDKHammock m := by
  induction p generalizing X₁ X₂ with
  | zero =>
    cases m with
    | consFwd _ _ rest => exact suffixDK h q rest
  | succ p ih =>
    cases m with
    | consBwd _ sq rest =>
      have hb := (h _ _).2 ‹_› (sq ▸ R.w_comp ‹_› ha)
      exact ⟨hb, ih rest hb⟩

theorem evalMor {R : RelCat} {D : SmallCat} (F : LocalizingFunctor R D)
    {s : List Dir} {X₁ X₂ Y : R.cat.Obj} {a : R.cat.Hom X₁ X₂}
    {z₁ : ZigZag R s X₁ Y} {z₂ : ZigZag R s X₂ Y}
    (m : HammockMorFrom R a z₁ z₂) :
    D.comp (evalZigZag F z₂) (F.map a) = evalZigZag F z₁ := by
  induction m with
  | nil Y => rw [F.map_id, D.comp_id]
  | consFwd _ sq _ ih => simp only [evalZigZag, D.comp_assoc, ← F.map_comp, ← sq, ← ih]
  | @consBwd _ _ _ _ _ _ a b w₁ hw₁ w₂ hw₂ r₁ r₂ sq rest ih =>
    have hs := congrArg (fun f => D.comp (F.invW hw₂).inv (D.comp (F.map f) (F.invW hw₁).inv)) sq
    simp only [F.map_comp, D.comp_assoc, (F.invW hw₁).right_inv, D.comp_id] at hs
    rw [← D.comp_assoc (F.invW hw₂).inv, (F.invW hw₂).left_inv, D.id_comp] at hs
    simp only [evalZigZag, ← ih, D.comp_assoc, hs]

abbrev forkCat : SmallCat where
  Obj := Nat
  Hom x y := PLift (x ≤ y ∧ (x < 2 ∨ x = y))
  id x := ⟨by omega⟩
  comp g f := ⟨by have := f.down; have := g.down; omega⟩
  id_comp _ := rfl
  comp_id _ := rfl
  comp_assoc _ _ _ := rfl

abbrev forkRel (e : Prop) : RelCat where
  cat := forkCat
  W {x y} _ := x = y ∨ e ∧ y = 2
  w_id _ := .inl rfl
  w_comp {x y z _ g} hf hg := by
    rcases hf with rfl | ⟨he, hy⟩
    · exact hg
    · have h : y < 2 ∨ y = z := g.down.2
      exact .inr ⟨he, (h.resolve_left (hy ▸ Nat.lt_irrefl 2)).symm.trans hy⟩

def firstMid {R : RelCat} {d : Dir} {s : List Dir} {X Y : R.cat.Obj} :
    ZigZag R (d :: s) X Y → R.cat.Obj
  | @ZigZag.consFwd _ _ _ M _ _ _ => M
  | @ZigZag.consBwd _ _ _ M _ _ _ _ => M

theorem firstOfNarrow : ∀ z : ZigZag (forkRel True) [.bwd, .fwd, .bwd] 2 3, firstMid z ≠ 2
  | .consBwd _ _ (.consFwd f (.consBwd w _ (.nil _))) => by
    have := f.down
    have := w.down
    simp only [firstMid]
    omega

theorem wideSame {z₁ z₂ : ZigZag (forkRel False) [.fwd, .bwd, .fwd] 0 3}
    (h : DKConnected z₁ z₂) : firstMid z₁ = firstMid z₂ := by
  induction h with
  | step m =>
    rcases m with ⟨⟨⟩, hm⟩
    simpa [firstMid] using hm.1
  | _ => simp_all

theorem narrowSame {z₁ z₂ : ZigZag (forkRel True) [.bwd, .fwd, .bwd] 2 3}
    (h : DKConnected z₁ z₂) : firstMid z₁ = firstMid z₂ := by
  induction h with
  | @step _ z₂ m =>
    have := firstOfNarrow z₂
    rcases m with ⟨⟨⟩, hm⟩
    exact hm.1.resolve_right fun h => this h.2
  | _ => simp_all

end OMA.P_mo_351366

open OMA.P_mo_351366

theorem OMA.solution : type_of% @OMA.S_mo_351366.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro R h p q X Y z₁ z₂
    have k := fun m => outerDK h p q (z₁ := z₁) (z₂ := z₂) m (R.w_id X)
    refine ⟨k, ⟨fun _ _ => Subtype.ext, fun m => ⟨⟨m, k m⟩, rfl⟩⟩, fun c => ?_, fun c => ?_⟩
    · clear k
      induction c with
      | refl => exact .refl _
      | step m => exact .step ⟨m, outerDK h p q m (R.w_id _)⟩
      | symm _ ih => exact ih.symm
      | trans _ _ a b => exact a.trans b
    · clear k
      induction c with
      | refl => exact .refl _
      | step m => exact .step m.val
      | symm _ ih => exact ih.symm
      | trans _ _ a b => exact a.trans b
  · intro R s X Y z₁ z₂ hc D F
    induction hc with
    | step m => simpa only [F.map_id, D.comp_id] using (evalMor F m).symm
    | _ => simp_all
  · let a : forkCat.Hom 0 1 := ⟨by omega⟩
    let z (i : Nat) (a : forkCat.Hom 0 i) (b : forkCat.Hom i 3) :
        ZigZag (forkRel False) [.fwd, .bwd, .fwd] 0 3 :=
      .consFwd a (.consBwd (forkCat.id i) (.inl rfl) (.consFwd b (.nil _)))
    refine ⟨forkRel False, fun {x y z} f g => ?_, 0, 3, z 0 ⟨by omega⟩ ⟨by omega⟩, z 1 a ⟨by omega⟩,
      .consFwd a rfl (.consBwd a rfl (.consFwd (forkCat.id 3) rfl (.nil _))),
      fun h => by simpa using h.1, fun h => by cases wideSame h⟩
    change Nat at x y z
    change (x = y ∨ _ → x = z ∨ _ → y = z ∨ _) ∧ (y = z ∨ _ → x = z ∨ _ → x = y ∨ _)
    simp only [false_and, or_false]
    omega
  · let z (i : Nat) (a : forkCat.Hom i 2) (b : forkCat.Hom i 3) :
        ZigZag (forkRel True) [.bwd, .fwd, .bwd] 2 3 :=
      .consBwd a (.inr ⟨⟨⟩, rfl⟩) (.consFwd b (.consBwd (forkCat.id 3) (.inl rfl) (.nil _)))
    exact ⟨forkRel True, 2, 3, z 0 ⟨by omega⟩ ⟨by omega⟩, z 1 ⟨by omega⟩ ⟨by omega⟩,
      .consBwd (⟨by omega⟩ : forkCat.Hom 0 1) rfl (.consFwd (forkCat.id 3) rfl (.consBwd (forkCat.id 3) rfl (.nil _))),
      fun h => by simpa using h.1, fun h => by cases narrowSame h⟩
