import OMAStatements.S_mo_485701
open OMA.S_mo_485701
-- Each Y factor is r*f(k-1)/f(k+1) with f k = 1-a*z*r^k; one combined case split, then field_simp closes every case.
theorem L {q r a z : ℂ} (s : r ≠ 0)
    (h : ∀ k : ℤ, 1-a*z*r^k ≠ 0) {c : ℤ} {p : Prop} [Decidable p]
    (u : if p then c = 2 else c ∈ ({0,-1,-2,-3} : Finset ℤ))
    (v : c ≤ -2 → q=r) : hj p c r q a z = r^c*(1-a*z/r^c)/(1-a*z*r^c) := by
  let f (k : ℤ) := 1-a*z*r^k
  have t : ∀ k, f k ≠ 0 := h
  have y (k : ℤ) : Y r (a*r^k) z = r*f (k-1)/f (k+1) := by
    simp [Y,f,zpow_sub₀ s,zpow_add₀ s]; ring
  have A := y 0
  have B := y 1
  have D := y (-1)
  have E := y 2
  have G := y (-2)
  norm_num [zpow_neg, ← div_eq_mul_inv] at A B D E G
  change hj p c r q a z = r^c*(1-a*z/r^c)/f c
  rw [show 1-a*z/r^c = f (-c) by simp [f,zpow_neg,div_eq_mul_inv]]
  by_cases w : p <;> simp [w] at u <;> rcases u with rfl|rfl|rfl|rfl <;> norm_num [hj,w,v,A,B,D,E,G,zpow_neg] <;> field_simp [t]

theorem OMA.solution : type_of% @OMA.S_mo_485701.main := by
  intro _ _ _ _ _ d _ h1 h2 h3 h4 q a z hq _ _ h i j
  simp only [h4 i j, zpow_mul, zpow_natCast]
  apply L (pow_ne_zero _ hq) (fun k => by simpa [zpow_mul] using h (d j*k)) ?_ fun e => by simp [h3 i j e]
  split_ifs with e
  exacts [e ▸ h1 i, h2 i j (e ·.symm)]
