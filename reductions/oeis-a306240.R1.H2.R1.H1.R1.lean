import OMAReductions.R_oeis_a306240_R1_H2_R1
import Mathlib.NumberTheory.SumTwoSquares
import Mathlib.Tactic

/-!
# Separation of exceptional cubic remainders
Credit: @Zihanbubu
Source: https://oeis.org/A306240

Use a one-variable sieve: test 2(r-j^3)+1 for primes 3 mod 4
to odd multiplicity. The two conjectural spacing conditions
ask whether the missed arguments can be 512 or 511 apart.
The former has a possible exceptional pair (340, 852), handled
directly below without needing a nonrepresentation certificate.
-/

namespace OMA.R_oeis_a306240_R1_H2_R1_H1_R1

def H1 : Prop :=
  let pass := fun r : ℕ => ∃ j : ℕ, j^3 ≤ r ∧
      ∀ p ∈ (2*(r-j^3)+1).primeFactors, p % 4 = 3 → Even (padicValNat p (2*(r-j^3)+1))
  ∀ t : ℕ, t ≠ 340 → pass t ∨ pass (t+512)

def H2 : Prop :=
  let pass := fun r : ℕ => ∃ j : ℕ, j^3 ≤ r ∧
      ∀ p ∈ (2*(r-j^3)+1).primeFactors, p % 4 = 3 → Even (padicValNat p (2*(r-j^3)+1))
  ∀ t : ℕ, pass t ∨ pass (t+511)

lemma unfoldSquares (r : ℕ) (h : ∃ u v : ℕ, 2*r+1 = u^2+v^2) :
    ∃ z w : ℕ, z ≤ w ∧ z*(z+1)+w*(w+1) = r := by
  obtain ⟨a,b,hab⟩ := h
  have hex : ∃ u v : ℕ, u ≤ v ∧ 2*r+1 = u^2+v^2 := by
    rcases le_total a b with h|h
    · exact ⟨a,b,h,hab⟩
    · exact ⟨b,a,h,hab.trans (add_comm _ _)⟩
  obtain ⟨u,v,hu,he⟩ := hex
  have hm (a : ℕ) : a^2 % 2 = a % 2 := by
    rw [Nat.pow_mod]
    rcases Nat.mod_two_eq_zero_or_one a with h|h <;> simp [h]
  let z := (v-u)/2
  have hv : v = u + z + z + 1 := by
    have hmu := hm u
    have hmv := hm v
    dsimp [z]
    omega
  rw [hv] at he
  exact ⟨z,z+u,by omega,by nlinarith⟩

lemma recover (r : ℕ) (h : ∃ j : ℕ, j^3 ≤ r ∧
      ∀ p ∈ (2*(r-j^3)+1).primeFactors, p % 4 = 3 → Even (padicValNat p (2*(r-j^3)+1))) :
    ∃ j z w : ℕ, z ≤ w ∧ j^3 + z*(z+1) + w*(w+1) = r := by
  obtain ⟨j,hj,hp⟩ := h
  obtain ⟨z,w,hz,he⟩ := unfoldSquares (r-j^3) (Nat.eq_sq_add_sq_iff.mpr hp)
  exact ⟨j,z,w,hz,by omega⟩

theorem main : H1 → H2 → OMA.R_oeis_a306240_R1_H2_R1.H1 := by
  intro h₁ h₂ n x y z w hn hx _ _ _
  have useTwo (hp : ∃ j : ℕ, j^3 ≤ n-512 ∧
      ∀ p ∈ (2*(n-512-j^3)+1).primeFactors, p % 4 = 3 → Even (padicValNat p (2*(n-512-j^3)+1))) :
      ∃ i j k l : ℕ, i ≤ 2 ∧ k ≤ l ∧ i^9+j^3+k*(k+1)+l*(l+1) = n ∧
        (x,y,w) ≠ (i,j,l) := by
    obtain ⟨j,k,l,hk,he⟩ := recover (n-512) hp
    refine ⟨2,j,k,l,by decide,hk,by norm_num; omega,?_⟩
    intro h
    have := congrArg Prod.fst h
    simp at this
    omega
  rcases (show x = 0 ∨ x = 1 by omega) with rfl|rfl
  · rcases h₂ (n-512) with h|h
    · exact useTwo h
    obtain ⟨j,k,l,hk,he⟩ := recover _ h
    exact ⟨1,j,k,l,by decide,hk,by norm_num; omega,by simp⟩
  · by_cases h : n-512 = 340
    · have : n = 852 := by omega
      rw [this]
      by_cases hy : y = 3
      · exact ⟨1,5,17,20,by decide,by decide,by decide,by simp [hy]⟩
      · exact ⟨1,3,16,23,by decide,by decide,by decide,by simp [hy]⟩
    rcases h₁ (n-512) h with hp|hp
    · exact useTwo hp
    obtain ⟨j,k,l,hk,he⟩ := recover _ hp
    exact ⟨0,j,k,l,by decide,hk,by norm_num; omega,by simp⟩

end OMA.R_oeis_a306240_R1_H2_R1_H1_R1
