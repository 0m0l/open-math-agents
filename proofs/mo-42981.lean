import OMAStatements.S_mo_42981
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_42981.main := by
  intro G _ hfin r hrefl hanti htrans hinv a b hab
  set g := a⁻¹ * b with hg
  have h1 : r 1 g := by simpa [hg] using hinv a⁻¹ a b hab
  have hpow : ∀ k : ℕ, r 1 (g ^ k) := by
    intro k
    induction k with
    | zero => simpa using hrefl 1
    | succ k ih => exact htrans _ _ _ ih (by simpa [pow_succ] using hinv (g ^ k) 1 g h1)
  obtain ⟨n, hn, hgn⟩ := (hfin g).exists_pow_eq_one
  have h2 : r g 1 := by
    have := hinv g 1 (g ^ (n - 1)) (hpow (n - 1))
    rwa [mul_one, ← pow_succ', Nat.sub_add_cancel hn, hgn] at this
  have : g = 1 := hanti _ _ h2 h1
  rw [hg, inv_mul_eq_one] at this
  exact this
