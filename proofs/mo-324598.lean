import OMAStatements.S_mo_324598
import Mathlib

namespace OMA.MO324598

open OMA.S_mo_324598

open OMA.S_mo_324598

open OMA.S_mo_324598
theorem main' : 
    ∀ {X Y : Type} (R : Rules X Y)
    (A B : Nat → X → Prop) (T : Nat → Y → Prop) (f : X → Y),
    (∀ i, Sub (A i) (B i)) →
    (∀ i, Sub (A i) (A (i+1))) →
    (∀ i, Sub (B i) (B (i+1))) →
    (∀ i, Sub (T i) (T (i+1))) →
    (∀ i x, A (i+1) x → B i x → A i x) →
    (∀ i, R.trivial (A i) (B i)) → (∀ i, R.kan (T i)) →
    (∀ i, R.good (A i) (T i) f) →
    ∃ g : Nat → X → Y, ∀ i, R.good (B i) (T i) (g i) ∧
      Agree (A i) (g i) f ∧ Agree (B i) (g (i+1)) (g i)
    := by
  intro X Y R A B T f hAB hAA hBB hTT hcap htriv hkan hgood
  have step : ∀ (i : Nat) (g : X → Y), R.good (B i) (T i) g ∧ (∀ x, A i x → g x = f x) →
      ∃ g' : X → Y, (R.good (B (i + 1)) (T (i + 1)) g' ∧ (∀ x, A (i + 1) x → g' x = f x)) ∧ ∀ x, B i x → g' x = g x := by
    intro i g hg
    obtain ⟨h, hh, hhA, hhB⟩ := R.glue (A (i + 1)) (B i) (T (i + 1)) f g (hgood (i + 1)) (R.widen _ _ _ _ hg.1 (hTT i)) (fun x hx1 hx2 => (hg.2 x (hcap i x hx1 hx2)).symm)
    have ht1 := R.cobase (A i) (A (i + 1)) (B i) (htriv i) (hAA i) (hcap i)
    have ht2 := R.cancel _ _ (B (i + 1)) ht1 (htriv (i + 1)) (fun x hx => Or.elim hx (hAB (i + 1) x) (hBB i x))
    obtain ⟨g', hg', hg'h⟩ := R.fill _ _ _ h ht2 (hkan (i + 1)) hh
    refine ⟨g', ⟨hg', fun x hx => ?_⟩, fun x hx => ?_⟩
    · rw [hg'h x (Or.inl hx), hhA x hx]
    · rw [hg'h x (Or.inr hx), hhB x hx]
  obtain ⟨g0, hg0, hg0A⟩ := R.fill _ _ _ f (htriv 0) (hkan 0) (hgood 0)
  let s : (i : Nat) → {g : X → Y // R.good (B i) (T i) g ∧ (∀ x, A i x → g x = f x)} :=
    fun i => Nat.rec (motive := fun i => {g : X → Y // R.good (B i) (T i) g ∧ (∀ x, A i x → g x = f x)}) ⟨g0, hg0, hg0A⟩ (fun i p => ⟨Classical.choose (step i p.1 p.2), (Classical.choose_spec (step i p.1 p.2)).1⟩) i
  refine ⟨fun i => (s i).1, ?_⟩
  intro i
  exact ⟨(s i).2.1, (s i).2.2, (Classical.choose_spec (step i (s i).1 (s i).2)).2⟩

end OMA.MO324598

theorem OMA.solution : type_of% @OMA.S_mo_324598.main := by
  exact OMA.MO324598.main'
