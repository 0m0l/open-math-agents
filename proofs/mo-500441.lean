import OMAStatements.S_mo_500441
import Mathlib
theorem OMA.solution : type_of% @OMA.S_mo_500441.main := by
  intro R G _ σ τ _ _ _ p Hom A _ _ D X Xp versch t F V hvf hfv hp hd
  have hi : Function.Injective (D versch) := fun a b h => by
    obtain ⟨x, rfl⟩ := t.surjective a
    obtain ⟨y, rfl⟩ := t.surjective b
    rw [hd, hd] at h
    exact congrArg t (hp ((hvf x).symm.trans ((congrArg V h).trans (hvf y))))
  refine ⟨fun x ⟨y, hy⟩ => hy ▸ ⟨⟨F y, rfl⟩, V y, (hfv y).trans (hvf y).symm⟩, (LinearEquiv.ofInjective _ hi).trans (.ofEq _ _ (Submodule.ext fun y => ⟨fun ⟨u, hu⟩ => let ⟨x, hx⟩ := t.surjective u; ⟨x, (hd x).symm.trans (hx ▸ hu)⟩, fun ⟨x, hx⟩ => ⟨t x, (hd x).trans hx⟩⟩)), fun _ => rfl⟩
