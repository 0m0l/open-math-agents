import OMAStatements.S_mo_63707
import Mathlib

namespace OMA.MO63707

open OMA.S_mo_63707

open OMA.S_mo_63707

theorem main' : 
    ∀ (d g : Nat) (P H : Nat → Prop) (f h : Nat → Nat),
    2*g = (d+3)*(d+2) → P (d+4) →
    (∀ j, P j → 2*g ≤ (j-1)*(j-2)) →
    (∀ j, H j → ∃ k, k ≤ j ∧ g+1 ≤ k) →
    (∀ m, 2 ≤ m → f m + g = m*(2*g-2) + 1) →
    (∀ m, 2 ≤ m → h m + g = m*(2*g-2) + 1) →
    minimum P (d+4) ∧
    (∀ j, H j → 2*(d+4) + d*(d+3) ≤ 2*j) ∧
    (∀ m, 2 ≤ m → f m = h m ∧ f (m+1) = f m + (2*g-2))
    := by
  intro d g P H f h h0 hPd hP hH hf hh
  refine ⟨?_, ?_, ?_⟩
  · show P (d + 4) ∧ ∀ j, P j → d + 4 ≤ j
    refine ⟨hPd, fun j hj => ?_⟩
    by_contra hlt
    have e := hP j hj
    have h1 : j - 1 ≤ d + 2 := by omega
    have h2 : j - 2 ≤ d + 1 := by omega
    have h3 := Nat.mul_le_mul h1 h2
    nlinarith
  · intro j hj
    obtain ⟨k, hk, hg⟩ := hH j hj
    nlinarith
  · intro m hm
    have e1 := hf m hm
    have e2 := hh m hm
    have e3 := hf (m + 1) (by omega)
    have e4 : (m + 1) * (2 * g - 2) = m * (2 * g - 2) + (2 * g - 2) := by ring
    constructor <;> omega

end OMA.MO63707

theorem OMA.solution : type_of% @OMA.S_mo_63707.main := by
  exact OMA.MO63707.main'
