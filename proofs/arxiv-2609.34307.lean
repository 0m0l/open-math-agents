import OMAStatements.S_arxiv_2609_34307
import Mathlib

-- Credit: @Oceanswave
-- If the period vanishes on one term of a composition series, its
-- restriction to the next term descends to the intervening quotient.
-- Vanishing on every constituent would force vanishing on the entire module.
open OMA.S_arxiv_2609_34307

theorem OMA.solution : type_of% @OMA.S_arxiv_2609_34307.main := by
  intro G V _ _ _ _ _ H χ length period
  obtain ⟨s,hbot,htop⟩ := isFiniteLength_iff_exists_compositionSeries.mp length
  obtain ⟨f,nonzero,equiv⟩ := period
  refine ⟨s,hbot,htop,?_⟩
  by_contra! absent
  have van (j : Fin (s.length+1)) : ∀ x ∈ s j, f x = 0 := by
    induction j using Fin.induction with
    | zero =>
      intro x hx
      change x ∈ s.head at hx
      rw [hbot] at hx
      have e : x = 0 := by simpa using hx
      simp [e]
    | succ i ih =>
      let P := s i.succ
      let N := (s i.castSucc).comap P.subtype
      let fP : P →ₗ[ℂ] ℂ := f.comp ((P.restrictScalars ℂ).subtype)
      have ker : N.restrictScalars ℂ ≤ LinearMap.ker fP := fun x hx => ih x.val hx
      let g : (P ⧸ N) →ₗ[ℂ] ℂ := (N.restrictScalars ℂ).liftQ fP ker
      have descent (x : P) : g (Submodule.Quotient.mk x) = f x.val := rfl
      have geq (u : H) (z : P ⧸ N) :
          g (MonoidAlgebra.single (u : G) (1:ℂ) • z) = (χ u : ℂ) * g z := by
        obtain ⟨v,rfl⟩ := Submodule.Quotient.mk_surjective N z
        exact equiv u v.val
      have gz : g = 0 := by
        by_contra gn
        exact absent i ⟨g,gn,geq⟩
      intro x hx
      have e := descent ⟨x,hx⟩
      simpa [gz] using e.symm
  apply nonzero
  ext x
  exact van (Fin.last _) x (by change x ∈ s.last; simp [htop])
