import OMAStatements.S_arxiv_2208_11952
import Mathlib

theorem OMA.solution : type_of% @OMA.S_arxiv_2208_11952.main := by
  intro σ l C g hC y₁ y₂
  have h1 : ∀ b : ℝ, (fun a => deriv (fun a' => g (a' - b)) a) = fun a => deriv g (a - b) := by
    intro b; funext a; exact deriv_comp_sub_const (f := g) (a := b) (x := a)
  have h2 : ∀ a : ℝ, (fun b => deriv (fun b' => g (a - b')) b) = fun b => -deriv g (a - b) := by
    intro a; funext b; exact deriv_comp_const_sub (f := g) (a := a) (x := b)
  have h3 : (fun a => deriv (fun b => g (a - b)) y₂) = fun a => -deriv g (a - y₂) := by
    funext a; exact deriv_comp_const_sub (f := g) (a := a) (x := y₂)
  have h4 : (fun b => deriv (fun a => g (a - b)) y₁) = fun b => deriv g (y₁ - b) := by
    funext b; exact deriv_comp_sub_const (f := g) (a := b) (x := y₁)
  rw [h1, h2, h3, h4, deriv_comp_sub_const, deriv_comp_const_sub, deriv_comp_sub_const,
    deriv_comp_const_sub]
  have h5 : deriv (fun a => -deriv g (a - y₂)) y₁ = -deriv (deriv g) (y₁ - y₂) := by
    rw [deriv.fun_neg, deriv_comp_sub_const]
  have h6 : deriv (fun b => -deriv g (y₁ - b)) y₂ = deriv (deriv g) (y₁ - y₂) := by
    rw [deriv.fun_neg, deriv_comp_const_sub, neg_neg]
  rw [h5, h6]
  have h8 : C (y₂ - y₁) = C (y₁ - y₂) := by rw [← hC, neg_sub]
  rw [h8]
  ring
