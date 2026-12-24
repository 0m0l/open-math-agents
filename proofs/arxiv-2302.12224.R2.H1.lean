import OMAReductions.R_arxiv_2302_12224_R2
import Mathlib
open MeasureTheory Filter Topology

theorem OMA.solution : OMA.R_arxiv_2302_12224_R2.H1 := by
  intro V p b hn hs hm hf hu ht
  let f (t : ℕ × ℕ) := if t.2 ≤ t.1 then b t.1 else 0
  have fn : 0 ≤ f := by
    intro t
    change 0 ≤ if t.2 ≤ t.1 then b t.1 else 0
    split
    · exact hf _
    · exact le_rfl
  have fs : Summable f := by
    have supp (i j : ℕ) (h : j ∉ Finset.range (i+1)) : f (i,j) = 0 := by
      simp only [Finset.mem_range] at h
      exact if_neg (by change ¬ j ≤ i; omega)
    rw [summable_prod_of_nonneg fn]
    refine ⟨fun i => summable_of_ne_finset_zero (supp i), ht.congr ?_⟩
    intro i
    rw [tsum_eq_sum (supp i)]
    rw [Finset.sum_congr (rfl : Finset.range (i+1) = _) (g := fun _ => b i)
      (fun j hj => if_pos (Nat.le_of_lt_succ (Finset.mem_range.mp hj)))]
    simp
  have upper (i j : ℕ) : (∑' z, p i z * p j z) ≤ b i := by
    have le (z) := mul_le_mul_of_nonneg_right (hu i z) (hn j z)
    have s := (hs j).mul_left (b i)
    have t := Summable.of_nonneg_of_le (fun z => mul_nonneg (hn i z) (hn j z)) le s
    apply (t.tsum_le_tsum le s).trans
    rw [tsum_mul_left]
    exact mul_le_of_le_one_right (hf i) (hm j)
  refine Summable.of_nonneg_of_le (fun t => tsum_nonneg fun z =>
    mul_nonneg (hn t.1 z) (hn t.2 z)) ?_ (fs.add fs.prod_symm)
  rintro ⟨i,j⟩
  rcases le_total j i with h|h
  · exact (upper i j).trans (le_add_of_le_of_nonneg (by simp [f,h]) (fn (j,i)))
  · rw [tsum_congr (fun z => mul_comm (p (i,j).1 z) (p (i,j).2 z))]
    exact (upper j i).trans (le_add_of_nonneg_of_le (fn (i,j)) (by simp [f,h]))
