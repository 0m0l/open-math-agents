import OMAStatements.S_mo_269639

open OMA.S_mo_269639

private theorem reflect_deriv (f : ℂ → ℂ) (x : ℂ) :
    deriv (fun s => f (2 - s)) x = -deriv f (2 - x) := by
  exact deriv_comp_const_sub f 2 x

private theorem symmetry (f : ℂ → ℂ) (e : ℂ) (n : ℕ)
    (h : ∀ x : ℂ, f (2 - x) = e * f x) :
    ∀ x : ℂ, iteratedDeriv n f (2 - x) = (-1 : ℂ) ^ n * e * iteratedDeriv n f x := by
  induction n with
  | zero => simpa using h
  | succ n ih =>
    intro x
    have hh : (fun s : ℂ => iteratedDeriv n f (2 - s)) =
        (fun s : ℂ => ((-1 : ℂ) ^ n * e) * iteratedDeriv n f s) := funext ih
    have hd := congrArg (fun g : ℂ → ℂ => deriv g x) hh
    change deriv (fun s : ℂ => iteratedDeriv n f (2 - s)) x =
      deriv (fun s : ℂ => ((-1 : ℂ) ^ n * e) * iteratedDeriv n f s) x at hd
    rw [reflect_deriv, deriv_const_mul_field] at hd
    rw [iteratedDeriv_succ, pow_succ]
    linear_combination -hd

private theorem center (f : ℂ → ℂ) (e : ℂ) (n : ℕ)
    (h : ∀ x : ℂ, f (2 - x) = e * f x) :
    iteratedDeriv n f 1 = (-1 : ℂ) ^ n * e * iteratedDeriv n f 1 := by
  have hh := symmetry f e n h 1
  norm_num at hh ⊢
  exact hh

theorem OMA.solution : type_of% @OMA.S_mo_269639.main := by
  refine ⟨center, ?_, ?_, ?_⟩
  · intro f k h
    have hh := center f 1 (2 * k + 1) (fun x => by simpa using h x)
    rw [pow_succ, pow_mul] at hh
    norm_num at hh
    linear_combination hh / 2
  · intro f k h
    have hh := center f (-1) (2 * k) (fun x => by simpa using h x)
    rw [pow_mul] at hh
    norm_num at hh
    linear_combination hh / 2
  · intro f g l h hg hl hg0 hf
    rw [show f = g * l from funext h, deriv_mul hg hl] at hf
    have he : deriv l 1 = -l 1 * (deriv g 1 / g 1) := by
      field_simp
      linear_combination hf
    refine ⟨he, ?_⟩
    intro hl0 hd0
    rw [he]
    exact mul_ne_zero (neg_ne_zero.mpr hl0) (div_ne_zero hd0 hg0)
