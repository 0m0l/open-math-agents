import OMAStatements.S_mo_228113
import Mathlib

namespace OMA.P228113
open OMA.S_mo_228113

lemma key {S : Type} [Semigroup S] (t e : S) {X : Type} (ι : X → S) (hι : Function.Injective ι)
    (hrange : ∀ s, s * t = e ↔ ∃ x, ι x = s) (r : X → X → Prop)
    (hr : ∀ x y, r x y ↔ ι x * ι y = e) :
    ∀ {n : Nat} (p : F MemAt n) (v : Fin n → X),
      Holds (si t e) (tr p) (ι ∘ v) ↔ Holds (mi r) p v := by
  intro n p
  induction p with
  | a q =>
    intro v
    cases q with
    | eq i j => exact hι.eq_iff
    | mem i j => exact (hr _ _).symm
  | bot => intro v; exact Iff.rfl
  | imp p q ihp ihq =>
    intro v
    exact imp_congr (ihp v) (ihq v)
  | all p ih =>
    intro v
    show (∀ s : S, s * t = e → Holds (si t e) (tr p) (Fin.cons s (ι ∘ v))) ↔
      ∀ x : X, Holds (mi r) p (Fin.cons x v)
    have hc : ∀ x : X, (Fin.cons (ι x) (ι ∘ v) : Fin _ → S) = ι ∘ Fin.cons x v := by
      intro x
      funext i
      refine Fin.cases ?_ (fun j => ?_) i
      · simp
      · simp
    constructor
    · intro h x
      have := h (ι x) ((hrange _).2 ⟨x, rfl⟩)
      rw [hc x, ih] at this
      exact this
    · intro h s hs
      obtain ⟨x, rfl⟩ := (hrange s).1 hs
      rw [hc x, ih]
      exact h x

end OMA.P228113

open OMA.S_mo_228113 OMA.P228113 in
theorem OMA.solution : type_of% @OMA.S_mo_228113.main := by
  intro T
  have h0 : ∀ {Y : Type} (w : Fin 0 → Y), w = Fin.elim0 := fun w => funext fun i => i.elim0
  constructor
  · rintro ⟨X, ⟨x0⟩, r, hT⟩
    classical
    let mulX : X ⊕ Fin 3 → X ⊕ Fin 3 → X ⊕ Fin 3 := fun a b =>
      match a, b with
      | Sum.inl x, Sum.inl y => if r x y then Sum.inr 1 else Sum.inr 2
      | Sum.inl _, Sum.inr k => if k = 0 then Sum.inr 1 else Sum.inr 2
      | Sum.inr _, _ => Sum.inr 2
    have hval : ∀ a b, mulX a b = Sum.inr 1 ∨ mulX a b = Sum.inr 2 := by
      intro a b
      rcases a with x | k <;> rcases b with y | l
      · simp only [mulX]; split_ifs <;> simp
      · simp only [mulX]; split_ifs <;> simp
      · simp [mulX]
      · simp [mulX]
    have hleft : ∀ c, mulX (Sum.inr 1) c = Sum.inr 2 ∧ mulX (Sum.inr 2) c = Sum.inr 2 := by
      intro c; exact ⟨rfl, rfl⟩
    have hright : ∀ a, mulX a (Sum.inr 1) = Sum.inr 2 ∧ mulX a (Sum.inr 2) = Sum.inr 2 := by
      intro a
      rcases a with x | k
      · simp [mulX]
      · exact ⟨rfl, rfl⟩
    letI inst : Semigroup (X ⊕ Fin 3) :=
      { mul := mulX
        mul_assoc := by
          intro a b c
          show mulX (mulX a b) c = mulX a (mulX b c)
          rcases hval a b with h1 | h1 <;> rcases hval b c with h2 | h2 <;>
            simp only [h1, h2, (hleft c).1, (hleft c).2, (hright a).1, (hright a).2] }
    have hrange : ∀ s : X ⊕ Fin 3, s * Sum.inr 0 = Sum.inr 1 ↔ ∃ x, Sum.inl x = s := by
      intro s
      rcases s with x | k
      · show mulX (Sum.inl x) (Sum.inr 0) = Sum.inr 1 ↔ _
        simp [mulX]
      · show mulX (Sum.inr k) (Sum.inr 0) = Sum.inr 1 ↔ _
        simp [mulX]
    have hr : ∀ x y, r x y ↔ (Sum.inl x : X ⊕ Fin 3) * Sum.inl y = Sum.inr 1 := by
      intro x y
      show r x y ↔ mulX (Sum.inl x) (Sum.inl y) = Sum.inr 1
      simp only [mulX]
      split_ifs with h <;> simp [h]
    refine ⟨X ⊕ Fin 3, inst, Sum.inr 0, Sum.inr 1, ⟨Sum.inl x0, (hrange _).2 ⟨x0, rfl⟩⟩, ?_⟩
    intro p hp
    have := (key (Sum.inr 0) (Sum.inr 1) Sum.inl Sum.inl_injective hrange r hr p Fin.elim0).2
      (hT p hp)
    rwa [h0 (Sum.inl ∘ Fin.elim0)] at this
  · rintro ⟨S, inst, t, e, ⟨x0, hx0⟩, hT⟩
    let D := {s : S // s * t = e}
    refine ⟨D, ⟨⟨x0, hx0⟩⟩, fun x y => x.1 * y.1 = e, ?_⟩
    intro p hp
    have := (key t e (fun x : D => x.1) Subtype.val_injective
      (fun s => ⟨fun hs => ⟨⟨s, hs⟩, rfl⟩, fun ⟨x, hx⟩ => hx ▸ x.2⟩)
      (fun x y : D => x.1 * y.1 = e) (fun x y => Iff.rfl) p Fin.elim0).1
    apply this
    rw [h0 ((fun x : D => x.1) ∘ Fin.elim0)]
    exact hT p hp
