import OMAStatements.S_mo_326980
import Mathlib.AlgebraicTopology.FundamentalGroupoid.Basic

/-!
Proof of the Robbin-Salamon pair-to-loop Maslov index identity and its reversal/antisymmetry
corollaries:
1. Since `λ₁.trans λ₁.symm` is homotopic rel endpoints to `Path.refl p`,
   `muLoop (λ₀.trans λ₁.symm) = M.mu (λ₀.trans λ₁.symm) (Path.refl p) =
    M.mu (λ₀.trans λ₁.symm) (λ₁.trans λ₁.symm) = M.mu λ₀ λ₁ + M.mu λ₁.symm λ₁.symm = M.mu λ₀ λ₁`.
2. `M.mu λ₀ λ₁ + M.mu λ₀.symm λ₁.symm = M.mu (λ₀.trans λ₀.symm) (λ₁.trans λ₁.symm) =
    M.mu (Path.refl p) (Path.refl p) = 0`.
3. `M.mu λ₀ λ₁ + M.mu λ₁ λ₀ = M.mu ((λ₀.trans λ₁.symm).trans (λ₁.trans λ₀.symm)) (Path.refl p) =
    M.mu (Path.refl p) (Path.refl p) = 0`.
-/

open OMA.S_mo_326980

theorem OMA.solution : type_of% @OMA.S_mo_326980.main := by
  intro X _ M muLoop hloop p q γ₀ γ₁
  have h1 : M.mu γ₀ γ₁ = muLoop (γ₀.trans γ₁.symm) := by
    rw [hloop]
    calc M.mu γ₀ γ₁
        = M.mu γ₀ γ₁ + M.mu γ₁.symm γ₁.symm := by rw [M.diag, add_zero]
      _ = M.mu (γ₀.trans γ₁.symm) (γ₁.trans γ₁.symm) := (M.trans γ₀ γ₁ γ₁.symm γ₁.symm).symm
      _ = M.mu (γ₀.trans γ₁.symm) (Path.refl p) :=
          M.homotopic (Path.Homotopic.refl _) (Path.Homotopic.trans_symm γ₁)
  have h2 : M.mu γ₀.symm γ₁.symm = -M.mu γ₀ γ₁ := by
    have hsum : M.mu γ₀ γ₁ + M.mu γ₀.symm γ₁.symm = 0 := by
      calc M.mu γ₀ γ₁ + M.mu γ₀.symm γ₁.symm
          = M.mu (γ₀.trans γ₀.symm) (γ₁.trans γ₁.symm) := (M.trans γ₀ γ₁ γ₀.symm γ₁.symm).symm
        _ = M.mu (Path.refl p) (Path.refl p) :=
            M.homotopic (Path.Homotopic.trans_symm γ₀) (Path.Homotopic.trans_symm γ₁)
        _ = 0 := M.diag (Path.refl p)
    omega
  have h3 : M.mu γ₁ γ₀ = -M.mu γ₀ γ₁ := by
    have h1' : M.mu γ₁ γ₀ = M.mu (γ₁.trans γ₀.symm) (Path.refl p) := by
      calc M.mu γ₁ γ₀
          = M.mu γ₁ γ₀ + M.mu γ₀.symm γ₀.symm := by rw [M.diag, add_zero]
        _ = M.mu (γ₁.trans γ₀.symm) (γ₀.trans γ₀.symm) := (M.trans γ₁ γ₀ γ₀.symm γ₀.symm).symm
        _ = M.mu (γ₁.trans γ₀.symm) (Path.refl p) :=
            M.homotopic (Path.Homotopic.refl _) (Path.Homotopic.trans_symm γ₀)
    have hloop_hom : ((γ₀.trans γ₁.symm).trans (γ₁.trans γ₀.symm)).Homotopic (Path.refl p) := by
      have ha : ((γ₀.trans γ₁.symm).trans (γ₁.trans γ₀.symm)).Homotopic
          (γ₀.trans ((γ₁.symm.trans γ₁).trans γ₀.symm)) :=
        (Path.Homotopic.trans_assoc γ₀ γ₁.symm (γ₁.trans γ₀.symm)).trans
          (Path.Homotopic.hcomp (Path.Homotopic.refl γ₀)
            (Path.Homotopic.trans_assoc γ₁.symm γ₁ γ₀.symm).symm)
      have hb : (γ₀.trans ((γ₁.symm.trans γ₁).trans γ₀.symm)).Homotopic
          (γ₀.trans ((Path.refl q).trans γ₀.symm)) :=
        Path.Homotopic.hcomp (Path.Homotopic.refl γ₀)
          (Path.Homotopic.hcomp (Path.Homotopic.symm_trans γ₁) (Path.Homotopic.refl γ₀.symm))
      have hc : (γ₀.trans ((Path.refl q).trans γ₀.symm)).Homotopic (γ₀.trans γ₀.symm) :=
        Path.Homotopic.hcomp (Path.Homotopic.refl γ₀) (Path.Homotopic.refl_trans γ₀.symm)
      exact (ha.trans hb).trans (hc.trans (Path.Homotopic.trans_symm γ₀))
    have hsum : M.mu γ₀ γ₁ + M.mu γ₁ γ₀ = 0 := by
      calc M.mu γ₀ γ₁ + M.mu γ₁ γ₀
          = M.mu (γ₀.trans γ₁.symm) (Path.refl p) + M.mu (γ₁.trans γ₀.symm) (Path.refl p) := by
            rw [h1, hloop, h1']
        _ = M.mu ((γ₀.trans γ₁.symm).trans (γ₁.trans γ₀.symm)) ((Path.refl p).trans (Path.refl p)) :=
            (M.trans _ _ _ _).symm
        _ = M.mu (Path.refl p) (Path.refl p) :=
            M.homotopic hloop_hom (Path.Homotopic.refl_trans (Path.refl p))
        _ = 0 := M.diag (Path.refl p)
    omega
  exact ⟨h1, h2, h3⟩
