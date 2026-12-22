import OMAReductions.R_oeis_a273826_R1_H2_R1

/-!
A modular square root of -5 gives a short nonzero lattice vector.
For m congruent to 3 modulo 4 the only possible norm multipliers
below six are 2 and 3. Multiplication by 1 ± √-5 converts 3 to 2
after division by three. The resulting odd coordinates produce a
zero cross term at m and every square multiple.
-/
namespace OMA.R_oeis_a273826_R1_H2_R1_H1_R1
open OMA.S_oeis_a273826

def H1 : Prop := ∀ m : ℕ, m % 4 = 3 → IsSquare (-5 : ZMod m) →
    ∃ a b : ℤ, a^2+5*b^2 = 2*(m:ℤ)

def H2 : Prop := ∀ n : ℕ, 10000 < n →
    (∀ m g : ℕ, m % 4 = 3 → IsSquare (-5 : ZMod m) → n ≠ g^2*m) →
    (∀ x y : ℕ, ∀ z w : ℤ, 0 < x →
      (x : ℤ)^2 + (y : ℤ)^2 + z^2 + w^2 = n →
      (x : ℤ)*y + (y : ℤ)*z + z*w ≠ 0) →
    (0 < a n ∧ (a n = 1 → ∃ k m : ℕ,
      m ∈ ({1, 14, 56, 91, 184, 329, 355, 1016} : Finset ℕ) ∧ n = 16^k*m))

theorem zero_cross (m g : ℕ) (hm : m%4 = 3) (hg : 0 < g)
    (a b : ℤ) (eq : a^2+5*b^2 = 2*(m:ℤ)) :
    ∃ x y : ℕ, ∃ z w : ℤ, 0 < x ∧
      (x:ℤ)^2+(y:ℤ)^2+z^2+w^2 = ((g^2*m:ℕ):ℤ) ∧
      (x:ℤ)*y+(y:ℤ)*z+z*w = 0 := by
  let u := a.natAbs
  let v := b.natAbs
  have norm : u^2+5*v^2 = 2*m := by
    have e : (u:ℤ)^2+5*(v:ℤ)^2=2*(m:ℤ) := by
      unfold u v; rw [Int.natAbs_sq,Int.natAbs_sq,eq]
    exact_mod_cast e
  have par (x : ℕ) : x^2%2=x%2 := by
    rw [Nat.pow_mod]
    have := Nat.mod_lt x (by decide : 0 < 2)
    interval_cases x%2 <;> simp
  have := par u
  have := par v
  let t := (u+v)/2
  have ht : 2*t=u+v := by unfold t; omega
  have pos : 0 < t := by
    by_contra! h
    rw [show u=0 by omega,show v=0 by omega] at norm
    simp at norm; omega
  have ht' : 2*(t:ℤ)=u+v := by exact_mod_cast ht
  have hn : (u:ℤ)^2+5*(v:ℤ)^2=2*(m:ℤ) := by exact_mod_cast norm
  refine ⟨g*t,g*v,-((g:ℤ)*v),(g:ℤ)*((t:ℤ)-v),by positivity,?_,?_⟩
  · push_cast
    rw [show (u:ℤ)=2*t-v by omega] at hn
    apply mul_left_cancel₀ (by decide : (2:ℤ) ≠ 0)
    linear_combination (g:ℤ)^2 * hn
  · push_cast; ring

theorem main : H1 → H2 → OMA.R_oeis_a273826_R1_H2_R1.H1 := by
  intro lattice rest n hn absent
  apply rest n hn _ absent
  rintro m g hm root rfl
  have hg : 0 < g := by
    by_contra! h
    rw [show g=0 by omega] at hn
    simp at hn
  obtain ⟨a,b,eq⟩ := lattice m hm root
  obtain ⟨x,y,z,w,hx,h,c⟩ := zero_cross m g hm hg a b eq
  exact absent x y z w hx h c

end OMA.R_oeis_a273826_R1_H2_R1_H1_R1
