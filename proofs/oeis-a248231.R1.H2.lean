import OMAReductions.R_oeis_a248231_R1
import Mathlib.Tactic

-- Golfed (shorter names) version of the original zeta-tail proof, keeping only what H2 needs:
-- the telescoping lower bound 1/(2k(k+1)+2)^2 <= tail k.
section

open OMA.S_oeis_a248231

noncomputable def zbd (i : ℕ) : ℝ := 1/(2*(i : ℝ)*(i+1)+2)^2

lemma zte (k : ℕ) : HasSum (fun j => zbd (k+j) - zbd (k+j+1)) (zbd k) := by
  have hf : Summable (fun j => zbd (k+j)) := by
    refine .of_nonneg_of_le (fun j => by unfold zbd; positivity) (fun j => ?_)
      ((summable_nat_add_iff 1).2 (Real.summable_one_div_nat_pow.2 one_lt_two))
    unfold zbd
    push_cast
    gcongr <;> nlinarith
  simpa [add_assoc] using hf.hasSum.sub ((hasSum_nat_add_iff' 1).2 hf.hasSum)

theorem OMA.solution : OMA.R_oeis_a248231_R1.H2 := by
  intro n hn m ⟨_, h⟩
  have : n^2 ≤ 2*m*(m+1)+1 := by
    by_contra! hh
    have hi : 1/(n:ℝ)^4 ≤ zbd m := by
      rw [zbd, show (n:ℝ)^4 = ((n:ℝ)^2)^2 by ring]
      gcongr
      exact_mod_cast (show 2*m*(m+1)+2 ≤ n^2 by omega)
    have ht : Summable fun j => term (m+j) := by
      simpa [term, add_comm, add_left_comm, add_assoc] using
        (summable_nat_add_iff (m+1)).2 (Real.summable_one_div_nat_pow.2 (by norm_num : 1 < 5))
    unfold tail at h
    linarith [hasSum_le (fun j => sub_nonneg.1 (by unfold term zbd; push_cast; field_simp; ring_nf; positivity)) (zte m) ht.hasSum]
  have := Nat.sqrt_lt.2 (show 2*n^2-4 < (2*m+1)*(2*m+1) by ring_nf at this ⊢; omega)
  unfold proposal
  omega

end
