import OMAStatements.S_mo_275093
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_275093.main := by
  intro V G hc u w
  obtain ⟨c⟩ := hc
  have gen : ∀ (a b : V) (p : G.Walk a b),
      OMA.S_mo_275093.walkSign (fun _ _ => (-1 : ℤ)) p = if c a = c b then 1 else -1 := by
    intro a b p
    induction p with
    | nil => simp [OMA.S_mo_275093.walkSign]
    | @cons a' b' d' hadj p ih =>
      simp only [OMA.S_mo_275093.walkSign, ih]
      have hne : c a' ≠ c b' := c.valid hadj
      have key : ∀ x y z : Fin 2, x ≠ y → (if y = z then (1 : ℤ) else -1) =
          -(if x = z then 1 else -1) := by decide
      rw [key _ _ _ hne]
      split_ifs <;> simp
  rw [gen]
  simp

