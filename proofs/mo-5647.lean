import OMAStatements.S_mo_5647
import Mathlib

open OMA.S_mo_5647

namespace OMA.P_mo_5647

lemma option_criterion {A B : Type} (f : A → B) :
    IsSimpWeakEquivConst (constSimpMap (optionMap f)) ↔ IsBijective f := by
  constructor
  · intro h
    have h0 : IsBijective (optionMap f) := h 0
    constructor
    · intro x y e
      have hh : optionMap f (some x) = optionMap f (some y) := congrArg some e
      exact Option.some.inj (h0.1 _ _ hh)
    · intro y
      obtain ⟨x, hx⟩ := h0.2 (some y)
      cases x with
      | none => cases hx
      | some x => exact ⟨x, Option.some.inj hx⟩
  · intro h n
    change IsBijective (optionMap f)
    constructor
    · intro x y e
      cases x <;> cases y
      · rfl
      · cases e
      · cases e
      · exact congrArg some (h.1 _ _ (Option.some.inj e))
    · intro y
      cases y with
      | none => exact ⟨none, rfl⟩
      | some y =>
        obtain ⟨x, hx⟩ := h.2 y
        exact ⟨some x, congrArg some hx⟩

lemma map_iso {C D : Cat.{1}} (F : Functor C D) {X Y : C.Obj}
    {f : C.Hom X Y} (h : IsIso C f) : IsIso D (F.map f) := by
  obtain ⟨g, hg, hg'⟩ := h
  refine ⟨F.map g, ?_, ?_⟩
  · rw [← F.map_comp, hg, F.map_id]
  · rw [← F.map_comp, hg', F.map_id]

lemma site_criterion (S : SubcanonicalPointedSite) (X Y : S.Sm.Obj)
    (f : S.Sm.Hom X Y) :
    (∀ p : S.Pt, IsSimpWeakEquivConst
        (constSimpMap (optionMap ((S.stalk p).map (S.yoneda.map f))))) ↔
    IsIso S.Sm f := by
  constructor
  · intro h
    have hi := S.conservative (S.yoneda.map f) (fun p => (option_criterion _).mp (h p))
    obtain ⟨g, hg, hg'⟩ := hi
    obtain ⟨g', he⟩ := S.yoneda_full g
    refine ⟨g', ?_, ?_⟩
    · apply S.yoneda_faithful
      rw [S.yoneda.map_comp, he, hg, S.yoneda.map_id]
    · apply S.yoneda_faithful
      rw [S.yoneda.map_comp, he, hg', S.yoneda.map_id]
  · intro h p
    apply (option_criterion _).mpr
    obtain ⟨g, hg, hg'⟩ := map_iso (S.stalk p) (map_iso S.yoneda h)
    constructor
    · intro x y e
      have hl : ∀ z, g ((S.stalk p).map (S.yoneda.map f) z) = z := congrFun hg'
      rw [← hl x, ← hl y, e]
    · intro y
      exact ⟨g y, congrFun hg y⟩

lemma xor_false (n : Nat) (h : Nat → Bool) (hh : ∀ k, h k = false) :
    xorSum n h = false := by
  induction n with
  | zero => exact hh 0
  | succ n ih => simp [xorSum, ih, hh]

lemma one_unit : fpsMul fpsOne fpsOne = fpsOne := by
  funext n
  cases n with
  | zero => rfl
  | succ n =>
    change xorSum (n + 1) (fun k => fpsOne k && fpsOne (n + 1 - k)) = false
    apply xor_false
    intro k
    cases k <;> simp [fpsOne]

end OMA.P_mo_5647

open OMA.P_mo_5647

theorem OMA.solution : type_of% @OMA.S_mo_5647.main := by
  refine ⟨⟨fun _ _ f => option_criterion f, site_criterion⟩, ?_, ?_⟩
  · constructor
    · refine ⟨fpsZero, fpsT, ?_, rfl⟩
      intro h
      have hh := congrFun h 1
      contradiction
    · rintro ⟨b⟩
      let g : Nat → Bool := fun n => !(b.invFun (n == 0) n)
      have h := b.left_inv g
      cases e : b.toFun g with
      | false =>
        have hh := congrFun (e ▸ h) 1
        change b.invFun false 1 = !b.invFun false 1 at hh
        cases he : b.invFun false 1 <;> simp [he] at hh
      | true =>
        have hh := congrFun (e ▸ h) 0
        change b.invFun true 0 = !b.invFun true 0 at hh
        cases he : b.invFun true 0 <;> simp [he] at hh
  · have ht : ∀ u : FpsUnit, gmToA1Fps u ≠ fpsT := by
      rintro ⟨f, g, hg⟩ h
      change f = fpsT at h
      subst f
      have hh := congrFun hg 0
      change false = true at hh
      contradiction
    refine ⟨⟨⟨fpsOne, fpsOne, one_unit⟩⟩, ?_, ht, ?_⟩
    · intro u v e
      exact Subtype.ext e
    · intro h
      obtain ⟨u, hu⟩ := ((option_criterion _).mp h).2 fpsT
      exact ht u hu
