import OMAStatements.S_mo_201842
import Mathlib.Algebra.Group.Basic
import Mathlib.Data.Int.Basic

open OMA.S_mo_201842

namespace BlowupAux

variable {A B C : Type} [AddCommGroup A] [AddCommGroup B] [AddCommGroup C]

private lemma atZero {f : A → B} (hf : IsAddHom f) : f 0 = 0 := by
  apply add_left_cancel (a := f 0)
  rw [← hf, add_zero, add_zero]

private lemma inj {f : A → B} {g : B → C} (hf : IsAddHom f) (hg : IsAddHom g)
    (ex : IsExactAt f g) (ha : IsSubsingletonGroup A) :
    ∀ x y, g x = g y → x = y := by
  intro x y h
  have hz : g (x + -y) = 0 := by
    rw [hg, h, ← hg, add_neg_cancel, atZero hg]
  obtain ⟨a, e⟩ := (ex _).mp hz
  rw [ha a, atZero hf] at e
  apply add_right_cancel (b := -y)
  rw [← e, add_neg_cancel]

end BlowupAux

open BlowupAux

theorem OMA.solution : type_of% @OMA.S_mo_201842.main := by
  intro c H E _ _ α β δ hc les fiber base onto
  obtain ⟨ha, hb, hd, mono, ab, bd, da⟩ := les
  obtain ⟨low, mid, top⟩ := fiber
  have ev (m : Int) (i : Nat) (hi : 1 ≤ i) (h : m < c ∨ i ≠ c - 1) :
      IsSubsingletonGroup (E m i) := by
    by_cases e : i = c - 1
    · subst i
      exact top m (by omega)
    exact mid m i hi e
  have vanish (k : Int) : ∀ i : Nat, 1 ≤ i → (k < c ∨ i ≠ c - 1) →
      IsSubsingletonGroup (H k i) := by
    induction k using Int.inductionOn' with
    | b => exact 0
    | zero => exact fun i hi _ => base i hi
    | succ k _ ih =>
      intro i hi h x
      obtain ⟨y, rfl⟩ := (ab (k + 1) i x).mp (ev _ i hi h _)
      have prev : IsSubsingletonGroup (H (k + 1 - 1) i) := by
        rw [show k + 1 - 1 = k by omega]
        exact ih i hi (by omega)
      rw [prev y, atZero (ha _ _)]
    | pred k hk ih =>
      intro i hi _ x
      cases i with
      | zero => omega
      | succ j =>
        obtain ⟨e, rfl⟩ := (da k j x).mp (ih _ hi (by omega) _)
        apply (bd k j e).mpr
        cases j with
        | zero => exact onto k e hk
        | succ j =>
          exact ⟨0, (atZero (hb _ _)).trans (ev k _ (by omega) (by omega) e).symm⟩
  have iso (m : Int) (hm : 1 ≤ m) : IsGroupIso (α m 0) :=
    ⟨ha m 0, mono m, fun x => (ab m 0 x).mp (low m hm _)⟩
  have negStep (m : Int) (hm : m ≤ 0) : IsShortExact (α m 0) (β m 0) :=
    ⟨ha m 0, hb m 0, mono m, ab m 0, fun e => onto m e hm⟩
  have step (m : Int) (hm : (c : Int) ≤ m) :
      IsShortExact (α m (c - 1)) (β m (c - 1)) := by
    refine ⟨ha _ _, hb _ _, ?_, ab _ _, fun e => (bd _ _ e).mp
      (vanish (m - 1) (c - 1 + 1) (by omega) (by omega) _)⟩
    rw [show c - 1 = c - 2 + 1 by omega]
    apply inj (hd m (c - 2)) (ha _ _) (da m (c - 2))
    by_cases h : c - 2 = 0
    · rw [h]
      exact low m (by omega)
    exact mid m _ (by omega) (by omega)
  refine ⟨?_, fun k i hk hi => vanish k i hi (by omega),
    fun k i hi h => vanish k i hi (.inr h),
    ⟨iso 1 (by omega), fun i hi => vanish 1 i hi (by omega), negStep 0 (by omega),
      fun i hi => vanish (-1) i hi (by omega), negStep⟩,
    step, hb _ _, inj (ha _ _) (hb _ _) (ab _ _)
      (vanish ((c : Int) - 1) (c - 1) (by omega) (by omega)),
    (step c (by omega)).2.2.2.2⟩
  intro n
  induction n with
  | zero => exact ⟨id, fun _ _ => rfl, fun _ _ h => h, fun x => ⟨x, rfl⟩⟩
  | succ n ih =>
    have prev : ∃ g : H 0 0 → H ((↑(n + 1 : Nat) : Int) - 1) 0, IsGroupIso g := by
      rw [show (↑(n + 1 : Nat) : Int) - 1 = n by omega]
      exact ih
    obtain ⟨g, hg, gi, gs⟩ := prev
    obtain ⟨hu, ui, us⟩ := iso (↑(n + 1 : Nat)) (by omega)
    refine ⟨fun x => α (↑(n + 1 : Nat)) 0 (g x), fun x y => ?_,
      fun x y h => gi x y (ui _ _ h), fun z => ?_⟩
    · exact (congrArg (α (↑(n + 1 : Nat)) 0) (hg x y)).trans (hu _ _)
    · obtain ⟨y, rfl⟩ := us z
      obtain ⟨x, rfl⟩ := gs y
      exact ⟨x, rfl⟩
