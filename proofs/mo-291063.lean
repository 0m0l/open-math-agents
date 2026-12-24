import OMAStatements.S_mo_291063

open OMA.S_mo_291063

theorem OMA.solution : type_of% @OMA.S_mo_291063.main := by
  intro F I N P Z M V _ _ _ _ _ _ _ _ _ _ _ a z m b d q j hq _ _ hex hs
  obtain ⟨s, hs⟩ := hs
  have descend (f : Cycles a b d) (x : P) : f.val (s (q x)) = f.val x := by
    obtain ⟨y, hy⟩ := (hex (s (q x) - x)).mp (by rw [map_sub, hs, sub_self])
    exact sub_eq_zero.mp (by rw [← map_sub, ← hy, f.property.2])
  let e : Maps z b ≃ Cycles a b d :=
    { toFun := fun f => ⟨f.val.comp q, by
        constructor
        · intro i x
          simp only [LinearMap.comp_apply, hq i x, f.property i]
        · intro y
          rw [LinearMap.comp_apply, (hex (d y)).mpr ⟨y, rfl⟩, map_zero]⟩
      invFun := fun f => ⟨f.val.comp s, by
        intro i x
        have h := descend f (a i (s x))
        rw [hq, hs, f.property.1] at h
        exact h⟩
      left_inv := by
        intro f
        apply Subtype.ext
        apply LinearMap.ext
        intro x
        change f.val (q (s x)) = f.val x
        rw [hs]
      right_inv := by
        intro f
        apply Subtype.ext
        exact LinearMap.ext (descend f) }
  have compat (f g : Maps z b) : Homotopic m b j f.val g.val ↔
      Homotopic m b (j.comp q) (e f).val (e g).val := by
    constructor
    · rintro ⟨h, hh⟩
      exact ⟨h, fun x => hh (q x)⟩
    · rintro ⟨h, hh⟩
      refine ⟨h, fun x => ?_⟩
      have hx : f.val (q (s x)) = g.val (q (s x)) + h.val (j (q (s x))) := hh (s x)
      rwa [hs] at hx
  exact ⟨e, fun _ _ => rfl, compat, ⟨Quot.congr e compat⟩⟩
