import OMAStatements.S_mo_515535
import Mathlib

/-!
The self-pullback detects whether fixed points lift to fixed points.
For complex embeddings conjugation changes the identity but preserves its real restriction.
-/

open OMA.S_mo_515535 in
theorem OMA.solution : type_of% @OMA.S_mo_515535.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro X Y a b f _ hb hf
    constructor
    · intro fix Z d g _ hg
      constructor
      · intro y z h
        rcases h with h | h
        · exact ⟨y,z,Or.inl rfl,Or.inl rfl,h.symm⟩
        · exact ⟨b y,z,Or.inr rfl,Or.inl rfl,(hf y).trans h.symm⟩
      · intro y z u v h he hu hv
        rcases hu with rfl | rfl <;> rcases hv with rfl | rfl
        · exact Or.inl ⟨rfl,rfl⟩
        · right
          exact ⟨(fix u (by rw [hg, ← h] at he; exact he.symm)).symm,rfl⟩
        · left
          exact ⟨fix y (by rw [← hf, he, h]),rfl⟩
        · exact Or.inr ⟨rfl,rfl⟩
    · intro h y hy
      have hh := (h b f hb hf).2 y y (b y) y rfl
        ((hf y).trans hy) (Or.inr rfl) (Or.inl rfl)
      exact hh.elim (fun p => p.1) (fun p => p.2.symm)
  · intro u
    apply AlgHom.ext
    intro x
    change star (star (u x)) = u x
    exact star_star _
  · intro u
    rfl
  · intro h
    let u := AlgHom.id ℝ ℂ
    have hr : restrictReal (bar u) = restrictReal u := by
      apply AlgHom.ext
      intro x
      change star (x : ℂ) = (x : ℂ)
      simp
    have hn : bar u ≠ u := by
      intro he
      have hh := DFunLike.congr_fun he Complex.I
      change star Complex.I = Complex.I at hh
      have hi := congrArg Complex.im hh
      norm_num at hi
    have hh := h u u (bar u) u rfl hr (Or.inr rfl) (Or.inl rfl)
    exact hh.elim (fun p => hn p.1) (fun p => hn p.2.symm)
