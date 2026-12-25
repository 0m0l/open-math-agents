import OMAReductions.R_oeis_a260625_R1_H2_R1
import Mathlib

/- https://oeis.org/A260625, formalized by @keiichisince1986-bot.
   Generalize @loopstudioapp's doubling in PR #67478 to any multiplier.
   An odd square preserves the class 7 modulo 8, so one can remove
   every square factor at once. -/
-- Credit: @pankajarm

private theorem residue (a b : ℕ) (h : b^2*a % 8 = 7) : a % 8 = 7 := by
  have tab : ∀ u v : Fin 8, (v.val^2 * u.val) % 8 = 7 → u.val = 7 := by
    decide +kernel
  apply tab ⟨a%8, Nat.mod_lt _ (by decide)⟩ ⟨b%8, Nat.mod_lt _ (by decide)⟩
  rw [Nat.mul_mod, Nat.pow_mod] at h
  change ((b % 8)^2 * (a % 8)) % 8 = 7
  rw [Nat.mul_mod, Nat.mod_mod]
  exact h

theorem OMA.solution : OMA.R_oeis_a260625_R1_H2_R1.H1 := by
  intro core n hn
  obtain ⟨a,b,_,hb,rfl,sf⟩ := Nat.sq_mul_squarefree_of_pos (n := n) (by omega)
  obtain ⟨x,y,z,w,hx,hzy,eq,t,ht⟩ := core a sf (residue a b hn)
  refine ⟨b*x,b*y,b*z,b*w,by positivity,Nat.mul_le_mul_left _ hzy,
    by rw [eq]; ring,b^2*t,?_⟩
  calc
    _ = b^4 * ((x + 3*y + 13*z)*x*y*z) := by ring
    _ = _ := by rw [ht]; ring
