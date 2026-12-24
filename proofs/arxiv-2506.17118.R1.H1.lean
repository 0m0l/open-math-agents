import OMAReductions.R_arxiv_2506_17118_R1
import Mathlib

open OMA.S_arxiv_2506_17118 Filter MeasureTheory ProbabilityTheory Finset
open scoped ENNReal Topology Classical

theorem OMA.solution : OMA.R_arxiv_2506_17118_R1.H1 := by
  intro n k hn hk T hT A
  have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
  let S := (Finset.univ : Finset (Fin n)).powersetCard k
  have hs : S.Nonempty := powersetCard_nonempty.mpr (by simpa using hk)
  let D := S ×ˢ S
  let val (x : Finset (Fin n) × Finset (Fin n)) :=
    (∑ i ∈ x.1, ∑ j ∈ x.2, A (i,j)) / (k : ℝ)^2
  obtain ⟨x,hx,maximal⟩ := D.exists_max_image val (hs.product hs)
  have sup : largestAverage k A = val x := by
    apply IsGreatest.csSup_eq
    constructor
    · obtain ⟨hi,hj⟩ := mem_product.mp hx
      exact ⟨x.1,x.2,(mem_powersetCard.mp hi).2,(mem_powersetCard.mp hj).2,rfl⟩
    · rintro b ⟨I,J,hi,hj,rfl⟩
      exact maximal (I,J) (mem_product.mpr ⟨mem_powersetCard.mpr ⟨subset_univ _,hi⟩,
        mem_powersetCard.mpr ⟨subset_univ _,hj⟩⟩)
  let w (y : Finset (Fin n) × Finset (Fin n)) :=
    Real.exp ((n : ℝ) / T * (Real.sqrt n * val y))
  have wp (y) : 0 < w y := Real.exp_pos _
  have small : w x ≤ ∑ y ∈ D, w y := single_le_sum (fun y _ => (wp y).le) hx
  have hc : S.card ≤ 2 ^ n := by
    have hsub : S ⊆ (Finset.univ : Finset (Fin n)).powerset :=
      fun _ h => mem_powerset.mpr (mem_powersetCard.mp h).1
    simpa using card_le_card hsub
  have large : (∑ y ∈ D, w y) ≤ ((2 : ℝ)^n)^2 * w x := by
    calc
      _ ≤ D.card • w x := by
        apply sum_le_card_nsmul
        intro y hy
        exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left (maximal y hy) (Real.sqrt_nonneg _)) (by positivity))
      _ ≤ _ := by
        rw [nsmul_eq_mul]
        apply mul_le_mul_of_nonneg_right _ (wp x).le
        change ((S ×ˢ S).card : ℝ) ≤ _
        rw [card_product,pow_two]
        exact_mod_cast Nat.mul_le_mul hc hc
  have eq : T / (n : ℝ) * Real.log (w x) = Real.sqrt n * val x := by
    unfold w
    rw [Real.log_exp]
    field_simp
  have lo := mul_le_mul_of_nonneg_left (Real.log_le_log (wp x) small)
    (show 0 ≤ T / (n : ℝ) by positivity)
  have hi := mul_le_mul_of_nonneg_left (Real.log_le_log ((wp x).trans_le small) large)
    (show 0 ≤ T / (n : ℝ) by positivity)
  rw [Real.log_mul (by positivity) (wp x).ne',Real.log_pow,Real.log_pow,mul_add,eq] at hi
  rw [eq] at lo
  have bound : T / (n : ℝ) * ((↑(2 : ℕ) : ℝ) * (n * Real.log 2)) ≤ 2 * T := by
    have ht : Real.log 2 ≤ 1 := by linarith [Real.log_le_sub_one_of_pos (show (0:ℝ) < 2 by norm_num)]
    push_cast
    calc
      _ = 2*T * Real.log 2 := by field_simp
      _ ≤ _ := mul_le_of_le_one_right (by positivity) ht
  rw [sup,← Finset.sum_product']
  change |Real.sqrt n * val x - T / (n : ℝ) * Real.log (∑ y ∈ D, w y)| ≤ _
  rw [abs_of_nonpos (sub_nonpos.mpr lo)]
  linarith only [hi,bound]
