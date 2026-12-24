import OMAReductions.R_mo_379999_R1

-- Credit: @vavo
open Nat

theorem OMA.solution : OMA.R_mo_379999_R1.H1 := by
  intro a q ha hq
  let F : ℕ+ × ℕ+ → ℂ := fun p =>
    if Odd p.1.val then a p.2.val * q ^ (p.1.val * p.2.val) else 0
  have hs : Summable F := by
    apply Summable.of_norm_bounded (summable_prod_mul_pow 0 hq).norm
    intro p
    simp only [F, pow_zero, one_mul]
    split
    · rw [norm_mul]
      exact mul_le_of_le_one_left (norm_nonneg _) (ha _)
    · rw [norm_zero]
      exact norm_nonneg _
  calc
    _ = ∑' n : ℕ+, ∑' d : ℕ+, F (d,n) := by
      refine tsum_congr fun n => ?_
      let oddIndex : ℕ → ℕ+ := fun j => ⟨2*j+1, by omega⟩
      have hi : Function.Injective oddIndex := by
        intro i j h
        have he : 2*i+1 = 2*j+1 := congrArg Subtype.val h
        omega
      have hsup : Function.support (fun d => F (d,n)) ⊆ Set.range oddIndex := by
        intro d hd
        by_cases ho : Odd d.val
        · obtain ⟨j,hj⟩ := ho
          exact ⟨j,Subtype.ext hj.symm⟩
        · exact False.elim (hd (by simp [F,ho]))
      have hl : ‖q ^ (2*n.val)‖ < 1 := by
        rw [norm_pow]
        exact pow_lt_one₀ (norm_nonneg _) hq (by have := n.pos; omega)
      rw [← hi.tsum_eq hsup, div_eq_mul_inv, ← tsum_geometric_of_norm_lt_one hl,
        ← tsum_mul_left, ← tsum_mul_left]
      refine tsum_congr fun j => ?_
      change _ = if Odd (2*j+1) then a n.val * q ^ ((2*j+1)*n.val) else 0
      rw [if_pos (show Odd (2*j+1) from ⟨j,rfl⟩), ← pow_mul, ← pow_add]
      congr 2
      ring
    _ = ∑' p, F p := by
      rw [← (Equiv.prodComm ℕ+ ℕ+).tsum_eq F]
      exact hs.prod_symm.tsum_prod.symm
    _ = _ := by
      have hr := sigmaAntidiagonalEquivProd.summable_iff.mpr hs
      rw [← sigmaAntidiagonalEquivProd.tsum_eq F]
      refine hr.tsum_sigma.trans ?_
      refine tsum_congr fun m => ?_
      let f : ℕ × ℕ → ℂ := fun p => if Odd p.1 then a p.2 * q ^ (p.1*p.2) else 0
      rw [tsum_fintype]
      change (∑ p ∈ m.val.divisorsAntidiagonal.attach, f p.val) = _
      rw [Finset.sum_attach, show (∑ p ∈ m.val.divisorsAntidiagonal, f p) =
        ∑ d ∈ m.val.divisors, f (d,m.val/d) from
          Nat.sum_divisorsAntidiagonal (fun i j => f (i,j)), Finset.sum_mul, Finset.sum_filter]
      refine Finset.sum_congr rfl fun d hd => ?_
      simp only [f, Nat.mul_div_cancel' (Nat.dvd_of_mem_divisors hd)]
