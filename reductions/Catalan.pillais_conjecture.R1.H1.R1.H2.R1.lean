import OMAReductions.R_Catalan_pillais_conjecture_R1_H1_R1
import Mathlib

/- Reduce the fixed exponent part of weighted Pillai to integral points of
   monic curves. Odd exponents permit a simultaneous scaling. At exponent
   four the same scaling is unavailable. Instead use the map to a cubic
   with a rational point of order two. When AB is square an elementary
   difference of squares already bounds the solutions. -/
namespace OMA.R_Catalan_pillais_conjecture_R1_H1_R1_H2_R1

private theorem square_bound {A B s u v : ℕ} {C : ℤ}
    (ha : 0 < A) (hb : 0 < B) (hc : C ≠ 0) (hs : A*B = s^2)
    (eqn : (A:ℤ)*u^2+C = B*(v:ℤ)^4) : v^2 ≤ ((A:ℤ)*C).natAbs := by
  have spos : 0 < s := by
    have h := mul_pos ha hb
    rw [hs] at h
    by_contra! he
    simp [show s = 0 by omega] at h
  have hs' : (A:ℤ)*B = (s:ℤ)^2 := by exact_mod_cast hs
  have div : ((s*v^2 + A*u:ℕ):ℤ) ∣ (A:ℤ)*C := by
    refine ⟨(s:ℤ)*v^2-A*(u:ℤ),?_⟩
    push_cast
    linear_combination (A:ℤ)*eqn + (v:ℤ)^4*hs'
  have bnd := Nat.le_of_dvd (Int.natAbs_pos.mpr (mul_ne_zero
    (show (A:ℤ) ≠ 0 by positivity) hc)) (Int.natAbs_dvd_natAbs.mpr div)
  simp only [Int.natAbs_natCast] at bnd
  exact (Nat.le_mul_of_pos_left _ spos).trans ((Nat.le_add_right _ _).trans bnd)

/-- Integral abscissas of monic odd-degree binomial curves. -/
def H1 : Prop :=
  ∀ (p : ℕ) (D : ℤ), p.Prime → 3 ≤ p → D ≠ 0 →
    {x : ℕ | ∃ y : ℤ, y^2 + D = (x:ℤ)^p}.Finite

/-- Integral abscissas on the elliptic curves with equation y² = x³ - D x. -/
def H2 : Prop :=
  ∀ D : ℤ, D ≠ 0 → {x : ℕ | ∃ y : ℤ, y^2 = (x:ℤ)^3 - D*x}.Finite

theorem main : H1 → H2 → OMA.R_Catalan_pillais_conjecture_R1_H1_R1.H2 := by
  intro oddCurve cubic A B C e ha hb _ hc he
  let E := A*B
  let D := (A:ℤ)*C
  have ep : 0 < E := mul_pos ha hb
  have d0 : D ≠ 0 := mul_ne_zero (by positivity) hc
  have scaled (u v : ℕ) (eqn : (A:ℤ)*u^2+C = B*(v:ℤ)^e) :
      ((A:ℤ)*u)^2 + D = E*(v:ℤ)^e := by
    dsimp [D,E]
    push_cast
    linear_combination (A:ℤ)*eqn
  rcases he with ⟨prime,lo⟩ | rfl
  · obtain ⟨k,hk⟩ := prime.odd_of_ne_two (by omega)
    have d' : D*(E:ℤ)^(2*k) ≠ 0 := mul_ne_zero d0 (by positivity)
    obtain ⟨L,hL⟩ := (oddCurve e _ prime lo d').exists_le
    refine ⟨L^e,?_⟩
    intro u v _ _ _ eqn
    have b : E*v ≤ L := by
      apply hL
      refine ⟨(A:ℤ)*u*E^k,?_⟩
      push_cast
      rw [mul_pow, mul_pow (E:ℤ) (v:ℤ), ← pow_mul, Nat.mul_comm k 2,
        ← add_mul, scaled u v eqn, hk, pow_succ (E:ℤ)]
      ring
    exact Nat.pow_le_pow_left ((Nat.le_mul_of_pos_left _ ep).trans b) _
  · by_cases sq : ∃ s : ℕ, E = s^2
    · obtain ⟨s,hs⟩ := sq
      refine ⟨D.natAbs^2,?_⟩
      intro u v _ _ _ eqn
      have b := square_bound ha hb hc hs eqn
      simpa only [← pow_mul] using Nat.pow_le_pow_left b 2
    have d' : D*(E:ℤ) ≠ 0 := mul_ne_zero d0 (by positivity)
    obtain ⟨L,hL⟩ := (cubic _ d').exists_le
    refine ⟨L^2,?_⟩
    intro u v _ _ _ eqn
    have b : E*v^2 ≤ L := by
      apply hL
      refine ⟨(E:ℤ)*v*((A:ℤ)*u),?_⟩
      push_cast
      linear_combination (E:ℤ)^2*(v:ℤ)^2*(scaled u v eqn)
    have bound := (Nat.le_mul_of_pos_left _ ep).trans b
    simpa only [← pow_mul] using Nat.pow_le_pow_left bound 2

end OMA.R_Catalan_pillais_conjecture_R1_H1_R1_H2_R1
