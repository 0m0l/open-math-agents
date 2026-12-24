import OMAStatements.S_mo_303943
import Mathlib

open OMA.S_mo_303943

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_303943.main) := by
  intro h
  let f := Function.minimalPeriod (σ 9)
  have h9 := h 9 (by decide)
  have mp {x p : ℕ} (hp : p.Prime) (h1 : (σ 9)^[p] x = x) (h2 : σ 9 x ≠ x) :
      f x = p :=
    ((Nat.dvd_prime hp).1 (Function.IsPeriodicPt.minimalPeriod_dvd h1)).resolve_left fun e =>
      h2 (Function.minimalPeriod_eq_one_iff_isFixedPt.1 e)
  have m1 : f 1 = 7 := mp (by decide) (by decide) (by decide)
  have m2 : f 2 = 2 := mp (by decide) (by decide) (by decide)
  have hc : ∀ x ∈ Finset.Icc 1 9, (σ 9)^[7] x = x ∨ (σ 9)^[2] x = x := by decide
  have hsup : (Finset.Icc 1 9).sup f = 7 := le_antisymm
    (Finset.sup_le fun x hx => (hc x hx).elim (Function.IsPeriodicPt.minimalPeriod_le (by decide))
      fun h2 => (Function.IsPeriodicPt.minimalPeriod_le (by decide) h2).trans (by decide))
    (m1 ▸ Finset.le_sup (f := f) (by decide))
  have hd : 14 ∣ (Finset.Icc 1 9).lcm f :=
    Nat.Coprime.mul_dvd_of_dvd_of_dvd (by decide : Nat.Coprime 2 7)
      (m2 ▸ Finset.dvd_lcm (by decide : 2 ∈ Finset.Icc 1 9))
      (m1 ▸ Finset.dvd_lcm (by decide : 1 ∈ Finset.Icc 1 9))
  rw [h9, hsup] at hd
  exact absurd hd (by decide)

