import OMAStatements.S_mo_320840
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_320840.main := by
  intro n A hA O hO i j
  have hmem : ∀ x, x ∈ O i ↔ x ∈ OMA.S_mo_320840.orbit A i := by
    intro x
    rw [← hO i]
    simp
  set s := OMA.S_mo_320840.simpleReflection A i with hs
  have hss : ∀ x, s (s x) = x := by
    intro x
    funext k
    simp only [hs, OMA.S_mo_320840.simpleReflection, hA i]
    ring
  have hsO : ∀ x ∈ O i, s x ∈ O i := by
    intro x hx
    rw [hmem] at hx ⊢
    exact Relation.ReflTransGen.tail hx ⟨i, rfl⟩
  have hreindex : ∀ f : (Fin n → ℚ) → ℚ, ∑ x ∈ O i, f x = ∑ x ∈ O i, f (s x) := by
    intro f
    symm
    apply Finset.sum_nbij' s s
    · intro x hx; exact hsO x (by simpa using hx)
    · intro x hx; exact hsO x (by simpa using hx)
    · intro x _; exact hss x
    · intro x _; exact hss x
    · intro x _; rfl
  have hS : ∑ x ∈ O i, x i * x j = ∑ x ∈ O i, (s x) i * (s x) j := hreindex (fun x => x i * x j)
  have hcoord : ∀ x, (s x) i * (s x) j = - (x i * x j) + A i j * (x i)^2 := by
    intro x
    simp only [hs, OMA.S_mo_320840.simpleReflection, hA i]
    ring
  simp only [hcoord] at hS
  rw [Finset.sum_add_distrib, Finset.sum_neg_distrib, ← Finset.mul_sum] at hS
  have h1 : (Pi.single i 1 : Fin n → ℚ) ∈ O i := by
    rw [hmem]
    exact Relation.ReflTransGen.refl
  have hT : 0 < ∑ x ∈ O i, (x i)^2 := by
    have := Finset.single_le_sum (f := fun x : Fin n → ℚ => (x i)^2)
      (fun x _ => sq_nonneg (x i)) h1
    simp at this
    linarith
  rw [eq_div_iff hT.ne']
  linarith
