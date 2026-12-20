import OMAStatements.S_mo_207508
import Mathlib

theorem noLift207508 (p : Fin 3 → Bool × Bool)
    (hp : p 0 = p 1 ∨ p 1 = p 2 ∨ p 0 = p 2)
    (ha : (fun i => (p i).1) = ![false, false, true])
    (hb : (fun i => (p i).2) = ![false, true, true]) : False := by
  have e0 : p 0 = (false, false) := Prod.ext (congrFun ha 0) (congrFun hb 0)
  have e1 : p 1 = (false, true) := Prod.ext (congrFun ha 1) (congrFun hb 1)
  have e2 : p 2 = (true, true) := Prod.ext (congrFun ha 2) (congrFun hb 2)
  rw [e0, e1, e2] at hp
  simp at hp

theorem OMA.solution : type_of% @OMA.S_mo_207508.main := by
  let F : OMA.S_mo_207508.Endofunctor :=
    { obj := fun X => {v : Fin 3 → X // v 0 = v 1 ∨ v 1 = v 2 ∨ v 0 = v 2}
      map := fun f v => ⟨f ∘ v.1, by
        rcases v.2 with h | h | h
        · left; simp [h]
        · right; left; simp [h]
        · right; right; simp [h]⟩
      map_id := fun x => rfl
      map_comp := fun f g x => rfl }
  have hsurj : ∀ {X Y : Type} (f : X → Y), Function.Surjective f → Function.Surjective (F.map f) := by
    intro X Y f hf w
    refine ⟨⟨fun i => Function.surjInv hf (w.1 i), ?_⟩, ?_⟩
    · rcases w.2 with h | h | h
      · left; simp [h]
      · right; left; simp [h]
      · right; right; simp [h]
    · apply Subtype.ext
      funext i
      exact Function.surjInv_eq hf (w.1 i)
  refine ⟨F, fun f hf => ⟨?_, hsurj f hf.2⟩, fun f hf => hsurj f hf, Bool × Bool, Bool, Bool, Unit,
    Prod.fst, Prod.snd, fun _ => (), fun _ => (), ?_, ?_, ?_, ?_⟩
  · intro v w hvw
    apply Subtype.ext
    funext i
    exact hf.1 (congrFun (congrArg Subtype.val hvw) i)
  · refine ⟨fun _ => rfl, fun x y _ => ⟨(x, y), ⟨rfl, rfl⟩, ?_⟩⟩
    rintro ⟨p1, p2⟩ ⟨h1, h2⟩
    simp only at h1 h2
    rw [h1, h2]
  · rintro ⟨-, h⟩
    obtain ⟨p, ⟨hpa, hpb⟩, -⟩ := h ⟨![false, false, true], Or.inl rfl⟩ ⟨![false, true, true], Or.inr (Or.inl rfl)⟩ rfl
    exact noLift207508 p.1 p.2 (congrArg Subtype.val hpa) (congrArg Subtype.val hpb)
  · refine ⟨fun _ => rfl, fun _ => ⟨false, rfl⟩, fun x y _ => ⟨(x, y), rfl, rfl⟩⟩
  · rintro ⟨-, -, h⟩
    obtain ⟨p, hpa, hpb⟩ := h ⟨![false, false, true], Or.inl rfl⟩ ⟨![false, true, true], Or.inr (Or.inl rfl)⟩ rfl
    exact noLift207508 p.1 p.2 (congrArg Subtype.val hpa) (congrArg Subtype.val hpb)
