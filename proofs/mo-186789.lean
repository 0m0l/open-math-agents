import OMAStatements.S_mo_186789

theorem c : ∀ x ≤ 100, ∀ y ≤ 100, 1 ≤ x → 1 ≤ y →
    let t := x^4+y^4+1
    Nat.sqrt t ^ 2 ≠ t := by decide +kernel

theorem OMA.solution : type_of% @OMA.S_mo_186789.main := by
  intro x y z a b e f h
  exact c x b y f a e (by rw [h, Nat.sqrt_eq'])
