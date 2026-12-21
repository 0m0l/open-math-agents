import OMAReductions.R_oeis_a256587_R1_H3_R1
import Mathlib

namespace OMA.R_oeis_a256587_R1_H3_R1_H2_R1

def H1 : Prop :=
  ∀ r : ℕ, ∃ x y z : ℤ,
    (4*x+2)^2 + (4*y)^2 + (2*z+1)^2 = 8*(r : ℤ)+5

def H2 : Prop :=
  ∀ k : ℕ, 65536 < 2*k → k % 3 = 2 →
    ∃ a b c : ℕ,
      a*(a+1)/2 + 6*(b*(b+1)/2) + 8*(c*(c+1)/2) = 2*k ∨
      a*(a+1)/2 + 6*(b*(b+1)/2) + 8*(c*(c+1)/2) = 2*k+1

lemma tri_sq (a : ℕ) :
    8*(a*(a+1)/2)+1 = (2*a+1)^2 := by
  have hm : a*(a+1) % 2 = 0 := by
    by_cases ha : a % 2 = 0
    · rw [Nat.mul_mod, ha] <;> simp
    · have hb : (a+1) % 2 = 0 := by omega
      rw [Nat.mul_mod, hb] <;> simp
  have hd : 2*(a*(a+1)/2) = a*(a+1) := by omega
  calc
    8*(a*(a+1)/2)+1 = 4*(a*(a+1))+1 := by omega
    _ = (2*a+1)^2 := by ring

lemma signed_index (t : ℤ) :
    ∃ a : ℕ, (2*(a : ℤ)+1)^2 = (2*t+1)^2 := by
  by_cases ht : 0 ≤ t
  · refine ⟨t.toNat, ?_⟩
    rw [Int.toNat_of_nonneg ht]
  · have hn : 0 ≤ -t-1 := by omega
    refine ⟨(-t-1).toNat, ?_⟩
    rw [Int.toNat_of_nonneg hn]
    ring

lemma from_odd_form (n : ℕ) (u v w : ℤ)
    (h : (2*u+1)^2 + 6*(2*v+1)^2 + 8*(2*w+1)^2 =
      8*(n : ℤ)+15) :
    ∃ a b c : ℕ,
      a*(a+1)/2 + 6*(b*(b+1)/2) + 8*(c*(c+1)/2) = n := by
  obtain ⟨a, ha⟩ := signed_index u
  obtain ⟨b, hb⟩ := signed_index v
  obtain ⟨c, hc⟩ := signed_index w
  have hz : (2*(a : ℤ)+1)^2 + 6*(2*(b : ℤ)+1)^2 +
      8*(2*(c : ℤ)+1)^2 = 8*(n : ℤ)+15 := by
    rw [ha, hb, hc]
    exact h
  have hn : (2*a+1)^2 + 6*(2*b+1)^2 + 8*(2*c+1)^2 = 8*n+15 := by
    exact_mod_cast hz
  rw [← tri_sq a, ← tri_sq b, ← tri_sq c] at hn
  exact ⟨a, b, c, by omega⟩

lemma three_to_tri_odd (r : ℕ) (x y z : ℤ)
    (h : (4*x+2)^2 + (4*y)^2 + (2*z+1)^2 = 8*(r : ℤ)+5)
    (hw : (x+y-z) % 2 = 1) :
    ∃ a b c : ℕ,
      a*(a+1)/2 + 6*(b*(b+1)/2) + 8*(c*(c+1)/2) = 3*r := by
  have he : 2*((x+y-z)/2)+1 = x+y-z := by omega
  apply from_odd_form (3*r) (2*x+2*y+z+1) (x-y) ((x+y-z)/2)
  rw [he]
  push_cast
  linear_combination 3*h

lemma three_to_tri (r : ℕ) (x y z : ℤ)
    (h : (4*x+2)^2 + (4*y)^2 + (2*z+1)^2 = 8*(r : ℤ)+5) :
    ∃ a b c : ℕ,
      a*(a+1)/2 + 6*(b*(b+1)/2) + 8*(c*(c+1)/2) = 3*r := by
  by_cases hw : (x+y-z) % 2 = 1
  · exact three_to_tri_odd r x y z h hw
  · have h' : (4*(-x-1)+2)^2 + (4*y)^2 + (2*z+1)^2 =
        8*(r : ℤ)+5 := by
      linear_combination h
    have hw' : (-x-1+y-z) % 2 = 1 := by omega
    exact three_to_tri_odd r (-x-1) y z h' hw'

theorem main : H1 → H2 → OMA.R_oeis_a256587_R1_H3_R1.H2 := by
  intro h1 h2
  change ∀ k : ℕ, 65536 < 2*k →
    ∃ a b c : ℕ,
      a*(a+1)/2 + 6*(b*(b+1)/2) + 8*(c*(c+1)/2) = 2*k ∨
      a*(a+1)/2 + 6*(b*(b+1)/2) + 8*(c*(c+1)/2) = 2*k+1
  intro k hk
  by_cases hrem : k % 3 = 2
  · exact h2 k hk hrem
  · by_cases hzero : k % 3 = 0
    · have hdiv : 2*k = 3*((2*k)/3) := by omega
      obtain ⟨x, y, z, hxyz⟩ := h1 ((2*k)/3)
      obtain ⟨a, b, c, habc⟩ := three_to_tri ((2*k)/3) x y z hxyz
      exact ⟨a, b, c, Or.inl (habc.trans hdiv.symm)⟩
    · have hdiv : 2*k+1 = 3*((2*k+1)/3) := by omega
      obtain ⟨x, y, z, hxyz⟩ := h1 ((2*k+1)/3)
      obtain ⟨a, b, c, habc⟩ := three_to_tri ((2*k+1)/3) x y z hxyz
      exact ⟨a, b, c, Or.inr (habc.trans hdiv.symm)⟩

end OMA.R_oeis_a256587_R1_H3_R1_H2_R1
