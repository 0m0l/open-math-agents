import OMAReductions.R_oeis_a375580_R1_H2_R1_H2_R1
import Mathlib

/-!
Over the field of five elements the difference of the two squares
is itself a nonzero square, forcing one coordinate to vanish.
The size bound makes the inverse change of variables positive.
-/

theorem OMA.solution : OMA.R_oeis_a375580_R1_H2_R1_H2_R1.H2 := by
  intro p hp hlarge h5 x y hy hb he
  by_cases hv : 5 ∣ y
  · right
    obtain ⟨v,rfl⟩ := hv
    have hpar (z : ℕ) : z^2%4 = z%2 := by
      rw [Nat.pow_mod]
      have h : ∀ i : Fin 4, i.val^2%4 = i.val%2 := by decide
      have hh := h ⟨z%4, Nat.mod_lt _ (by decide)⟩
      change (z%4)^2%4 = z%4%2 at hh
      omega
    have he' : x^2 = 4*p+725*v^2 := by nlinarith
    have hi : x%2 = v%2 := by
      have := hpar x
      have := hpar v
      omega
    have hgt : 27*v < x := by
      by_contra! h
      nlinarith [Nat.mul_le_mul h h]
    let u := (x-27*v)/2
    have hu : x = 2*u + 27*v := by dsimp [u]; omega
    refine ⟨u,v,by omega,by omega,?_⟩
    rw [hu] at he'
    nlinarith
  · left
    refine ⟨?_,hv⟩
    have nz : (p : ZMod 5) ≠ 0 := by
      rw [Ne, ZMod.natCast_eq_zero_iff]
      intro h
      rcases (Nat.dvd_prime hp).mp h with h|h <;> omega
    obtain ⟨z, hz⟩ := h5
    have hc := congrArg (Nat.cast : ℕ → ZMod 5) he
    push_cast at hc
    rw [hz] at hc nz
    have hv' : (y : ZMod 5) ≠ 0 := mt (ZMod.natCast_eq_zero_iff _ _).mp hv
    have hfin : ∀ a b t : ZMod 5, a^2 = 4*(t*t) + 29*b^2 →
        t*t ≠ 0 → b ≠ 0 → a = 0 := by decide
    exact (ZMod.natCast_eq_zero_iff _ _).mp (hfin _ _ _ hc nz hv')
