import OMAStatements.S_mo_299652
import Mathlib

open OMA.S_mo_299652 in
theorem OMA.solution : type_of% @OMA.S_mo_299652.main := by
  intro g i j hij I G τ hsurj f hf
  have key : ∀ x, Generated τ f x → mixed (τ.toFun x) ∧ coord i j (τ.toFun x) = 0 := by
    intro x hx
    induction hx with
    | ker x h => rw [h]; exact ⟨fun _ _ _ => ⟨rfl, rfl⟩, rfl⟩
    | bp =>
      rw [hf]
      refine ⟨fun a b c => ⟨?_, ?_⟩, ?_⟩ <;>
        simp [wedge3, eX, eY, coord, hij, Ne.symm hij]
    | prod x y _ _ hx hy =>
      rw [τ.map_mul]
      refine ⟨fun a b c => ⟨?_, ?_⟩, ?_⟩
      · show _ + _ = 0
        rw [(hx.1 a b c).1, (hy.1 a b c).1]; rfl
      · show _ + _ = 0
        rw [(hx.1 a b c).2, (hy.1 a b c).2]; rfl
      · show _ + _ = 0
        have h1 := hx.2; have h2 := hy.2
        unfold coord at h1 h2
        rw [h1, h2]; rfl
    | inv x _ hx =>
      rw [τ.map_inv]
      refine ⟨fun a b c => ⟨?_, ?_⟩, ?_⟩
      · show - _ = 0
        rw [(hx.1 a b c).1]; rfl
      · show - _ = 0
        rw [(hx.1 a b c).2]; rfl
      · show - _ = 0
        have h1 := hx.2
        unfold coord at h1
        rw [h1]; rfl
  refine ⟨key, ?_, ?_⟩
  · intro m
    obtain ⟨x, hx⟩ := hsurj (ext3Scale m (wedge3 (eX i) (eX j) (eY i)))
    refine ⟨x, ?_, ?_⟩ <;> rw [hx]
    · intro a b c
      constructor <;> simp [ext3Scale, wedge3, eX, eY]
    · simp [ext3Scale, wedge3, eX, eY, coord, hij, Ne.symm hij]
  · intro x y hne hg
    have h := (key _ hg).2
    unfold coord at h hne
    rw [τ.map_mul, τ.map_inv] at h
    change -_ + _ = 0 at h
    apply hne
    omega
