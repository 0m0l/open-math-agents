import OMAReductions.R_arxiv_2107_05744_R4
import Mathlib
open Finset OMA.S_arxiv_2107_05744

private theorem swapSums {p : ℕ} (S : Finset (GroupPoints p)) (I J : Finset ℕ)
    (F : GroupPoints p → GroupPoints p → ℕ → ℕ → ZMod p) :
    (∑ x ∈ S, ∑ y ∈ S, ∑ a ∈ I, ∑ b ∈ J, F x y a b) =
      ∑ a ∈ I, ∑ b ∈ J, ∑ x ∈ S, ∑ y ∈ S, F x y a b := by
  simp_rw [← sum_product' I J, ← sum_product' S S]
  rw [sum_comm]

private theorem expand {p : ℕ} [Fact p.Prime] (x y : GroupPoints p) (i j : ℕ) :
    (x.1-y.1)^i * (x.2-y.2)^j =
    ∑ a ∈ range (i+1), ∑ b ∈ range (j+1),
      (x.1^a*x.2^b) * (y.1^(i-a)*y.2^(j-b)) *
        ((-1 : ZMod p)^(i-a) * (-1)^(j-b) * i.choose a * j.choose b) := by
  rw [sub_eq_add_neg, sub_eq_add_neg, add_pow, add_pow, sum_mul]
  apply sum_congr rfl
  intro a _
  rw [mul_sum]
  apply sum_congr rfl
  intro b _
  rw [neg_pow, neg_pow]
  ring

theorem OMA.solution : OMA.R_arxiv_2107_05744_R4.H2 := by
  intro p hp S D k eq vanish i j hk hp'
  have all : (∑ z : GroupPoints p, z.1^i * z.2^j) = 0 := by
    rw [Fintype.sum_prod_type]
    apply sum_eq_zero
    intro x _
    change (∑ y : ZMod p, x^i*y^j) = 0
    rw [← mul_sum, FiniteField.sum_pow_lt_card_sub_one (ZMod p) j
      (by rw [ZMod.card]; omega), mul_zero]
  have e := eq (fun z => z.1^i * z.2^j)
  rw [all] at e
  suffices z : (∑ x ∈ S, ∑ y ∈ S, (x.1-y.1)^i * (x.2-y.2)^j) = 0 by
    simp only [Prod.fst_sub, Prod.snd_sub, z, add_zero] at e
    exact e
  simp only [expand]
  rw [swapSums]
  apply sum_eq_zero
  intro a ha
  apply sum_eq_zero
  intro b hb
  have ai := mem_range.mp ha
  have bj := mem_range.mp hb
  simp_rw [← sum_mul, ← mul_sum, ← sum_mul]
  by_cases small : a+b < k
  · rw [vanish a b small, zero_mul, zero_mul]
  · have s : i-a+(j-b) < k := by omega
    rw [vanish (i-a) (j-b) s, mul_zero, zero_mul]
