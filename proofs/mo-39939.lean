import OMAStatements.S_mo_39939
import Mathlib

open AlgebraicGeometry CategoryTheory Opposite in
theorem OMA.solution : type_of% @OMA.S_mo_39939.main := by
  intro X _ I U res
  have hle : ∀ f : I, X.basicOpen (f : Γ(X, ⊤)) ≤ U := fun f =>
    le_iSup (fun f : I => X.basicOpen (f : Γ(X, ⊤))) f
  have hmapdef : Ideal.map res.hom I = Ideal.span (res.hom '' (I : Set Γ(X, ⊤))) := rfl
  have hb : ∀ f : I, X.basicOpen (res.hom (f : Γ(X, ⊤))) = X.basicOpen (f : Γ(X, ⊤)) := by
    intro f
    rw [X.basicOpen_res]
    exact inf_eq_right.mpr (hle f)
  constructor
  · intro hU
    rw [hmapdef, ← hU.self_le_iSup_basicOpen_iff]
    apply iSup_le
    intro f
    rw [← hb f]
    exact le_iSup (fun g : (res.hom '' (I : Set Γ(X, ⊤))) => X.basicOpen g.1)
      ⟨res.hom f, f, f.2, rfl⟩
  · intro h
    refine isAffineOpen_of_isAffineOpen_basicOpen U (res.hom '' (I : Set Γ(X, ⊤))) ?_ ?_
    · rw [← hmapdef]; exact h
    · rintro _ ⟨f, hf, rfl⟩
      rw [hb ⟨f, hf⟩]
      exact (isAffineOpen_top X).basicOpen f
