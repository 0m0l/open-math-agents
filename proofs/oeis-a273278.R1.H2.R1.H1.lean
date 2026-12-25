import OMAReductions.R_oeis_a273278_R1_H2_R1
import Mathlib

/- https://oeis.org/A273278. Extend @loopstudioapp's scaling lemma (#67553)
to arbitrary positive multipliers, using the same descent as in our
A260625 proof (https://lefttosolve.com/r/103596). -/
-- Credit: @pankajarm

private theorem residue (a b : ℕ) (h : b^2*a % 8 = 7) : a % 8 = 7 := by
  have tab : ∀ u v : Fin 8, (v.val^2 * u.val) % 8 = 7 → u.val = 7 := by
    decide +kernel
  apply tab ⟨a%8, Nat.mod_lt _ (by decide)⟩ ⟨b%8, Nat.mod_lt _ (by decide)⟩
  rw [Nat.mul_mod, Nat.pow_mod] at h
  change ((b % 8)^2 * (a % 8)) % 8 = 7
  rw [Nat.mul_mod, Nat.mod_mod]
  exact h

theorem OMA.solution : OMA.R_oeis_a273278_R1_H2_R1.H1 := by
  intro core n hn
  obtain ⟨a,b,_,_,rfl,sf⟩ := Nat.sq_mul_squarefree_of_pos (n := n) (by omega)
  obtain ⟨x,y,z,w,eq,t,ht⟩ := core a sf (residue a b hn)
  refine ⟨b*x,b*y,b*z,b*w,by rw [eq]; ring,b^2*t,?_⟩
  calc
    _ = b^4 * (x^2*y^2 + 3*y^2*z^2 + 2*z^2*w^2) := by ring
    _ = _ := by rw [ht]; ring
