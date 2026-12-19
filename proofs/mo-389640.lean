import OMAStatements.S_mo_389640
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Proof of mo-389640

For integers `p` and `p'`, there exists `M` in `SL_2(Z)` mapping `![p, p']` to
`![(Int.gcd p p' : ℤ), 0]`. When `Int.gcd p p' = 0`, both entries are zero and the
identity matrix works. Otherwise, dividing by `g = Int.gcd p p'` gives coprime
quotients `u, v` and Bezout coefficients `a, b` with `a * u + b * v = 1`, so
`!![a, b; -v, u]` lies in `SL_2(Z)` and sends `![p, p']` to `![g, 0]`.
-/

theorem OMA.solution : type_of% @OMA.S_mo_389640.main := by
  intro p p'
  by_cases h : Int.gcd p p' = 0
  · obtain ⟨hp, hp'⟩ := Int.gcd_eq_zero_iff.mp h
    refine ⟨1, ?_⟩
    simp [hp, hp']
  · set g : ℤ := (Int.gcd p p' : ℤ)
    have hg : g ≠ 0 := Int.ofNat_ne_zero.mpr h
    obtain ⟨u, hu⟩ : g ∣ p := Int.gcd_dvd_left p p'
    obtain ⟨v, hv⟩ : g ∣ p' := Int.gcd_dvd_right p p'
    set a : ℤ := Int.gcdA p p'
    set b : ℤ := Int.gcdB p p'
    have hbez : g = p * a + p' * b := Int.gcd_eq_gcd_ab p p'
    have hmul : g * (a * u + b * v) = g * 1 := by
      calc
        g * (a * u + b * v) = (g * u) * a + (g * v) * b := by ring
        _ = p * a + p' * b := by rw [← hu, ← hv]
        _ = g * 1 := by rw [← hbez, mul_one]
    have hdet : a * u + b * v = 1 := mul_left_cancel₀ hg hmul
    refine ⟨⟨!![a, b; -v, u], ?_⟩, ?_⟩
    · rw [Matrix.det_fin_two_of]
      calc
        a * u - b * -v = a * u + b * v := by ring
        _ = 1 := hdet
    · ext i
      fin_cases i
      · simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
        calc
          a * p + b * p' = p * a + p' * b := by ring
          _ = g := hbez.symm
      · simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
        rw [hu, hv]
        ring
