import OMAReductions.R_oeis_a023393_R1_H2_R2_H2_R1
import Mathlib

/-!
Credit: @Zihanbubu
Source: OEIS A023393
A correlation criterion for reflection. In H1 all pairs have equal
status, with no assigned partners. H2 is a scalar estimate, proved below.
-/
namespace OMA.R_oeis_a023393_R1_H2_R2_H2_R1_H2_R1
open Finset

def H1 : Prop :=
  let P := fun x : ℝ => 1/(1+12*x)^5
  ∀ c : Fin 28 → EuclideanSpace ℝ (Fin 2),
    (∀ i, 1/6 ≤ ‖c i‖ ∧ ‖c i‖ ≤ 5) →
    (∀ i j, i ≠ j → 2 ≤ dist (c i) (c j)) →
    (∑ i, ∑ j, P (‖c i - c j‖^2)) - (∑ i, ∑ j, P (‖c i + c j‖^2)) ≤ 12/25

def H2 : Prop :=
  ∀ x : ℝ, 0 ≤ x → x ≤ 100 →
    1/(1+12*x)^5 * (1+12*x) ≤ 1 ∧
    (1 ≤ x → 1/(1+12*x)^5 ≤ 1/100000)

lemma peak : H2 := by
  intro x hx h
  have v : 1 ≤ 1+12*x := by linarith
  constructor
  · rw [div_mul_eq_mul_div, one_mul, div_le_iff₀ (by positivity), one_mul]
    simpa using (pow_le_pow_right₀ v (show 1 ≤ 5 by decide))
  intro l
  apply one_div_le_one_div_of_le (by norm_num)
  have m := pow_le_pow_left₀ (show (0:ℝ) ≤ 13 by norm_num)
    (show (13:ℝ) ≤ 1+12*x by linarith) 5
  exact le_trans (by norm_num) m

theorem main : H1 → H2 → OMA.R_oeis_a023393_R1_H2_R2_H2_R1.H2 := by
  intro corr decay c ann sep
  let x := fun i j => ‖c i + c j‖^2
  let P := fun s : ℝ => 1/(1+12*s)^5
  have bounds (i j) : 0 ≤ x i j ∧ x i j ≤ 100 := by
    have b := (norm_add_le (c i) (c j)).trans (add_le_add (ann i).2 (ann j).2)
    exact ⟨sq_nonneg _,by unfold x; nlinarith [norm_nonneg (c i+c j)]⟩
  have pos (i j) : 0 ≤ P (x i j) :=
    by have := (bounds i j).1; unfold P; positivity
  have diag (i) : 1 ≤ ∑ j, P (‖c i - c j‖^2) := by
    have nonneg (j) : 0 ≤ P (‖c i - c j‖^2) := by
      have h := (norm_sub_le (c i) (c j)).trans (add_le_add (ann i).2 (ann j).2)
      unfold P; positivity
    have u := single_le_sum (f := fun j => P (‖c i - c j‖^2))
      (fun j _ => nonneg j) (mem_univ i)
    simpa [P] using u
  have di : 28 ≤ ∑ i, ∑ j, P (‖c i - c j‖^2) := by
    simpa [nsmul_eq_mul] using (sum_le_sum (s := univ) (fun i _ => diag i))
  have ex (i) : ∃ k, ∀ j, ‖c i + c k‖ ≤ ‖c i + c j‖ := by
    obtain ⟨k,_,h⟩ := exists_min_image univ (fun j => ‖c i + c j‖) univ_nonempty
    exact ⟨k,fun j => h j (mem_univ _)⟩
  choose f hf using ex
  let w := fun i => P (x i (f i))
  have row (i) : (∑ j, P (x i j)) ≤ w i + 28/100000 := by
    have step (j) : P (x i j) ≤ (if j = f i then w i else 0) + 1/100000 := by
      by_cases e : j = f i
      · rw [if_pos e,e]
        unfold w
        linarith
      rw [if_neg e,zero_add]
      apply (decay _ (bounds i j).1 (bounds i j).2).2
      have b := sep j (f i) e
      rw [dist_eq_norm,show c j-c (f i) = (c i+c j)-(c i+c (f i)) by abel] at b
      have one : 1 ≤ ‖c i + c j‖ :=
        by linarith [hf i j,norm_sub_le (c i+c j) (c i+c (f i))]
      unfold x
      nlinarith
    have t := sum_le_sum (s := univ) fun j _ => step j
    rw [sum_add_distrib] at t
    norm_num at t ⊢
    exact t
  have total : ∑ i, (1-w i) ≤ 49/100 := by
    have s := sum_le_sum (s := univ) fun i _ => row i
    rw [sum_add_distrib, sum_const] at s
    rw [sum_sub_distrib,sum_const]
    have q : (∑ i, ∑ j, P (‖c i - c j‖^2)) - (∑ i, ∑ j, P (x i j)) ≤ 12/25 :=
      corr c ann sep
    simp only [card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_ofNat] at s ⊢
    linarith only [s,di,q]
  have bound (i) : w i * (1+12*x i (f i)) ≤ 1 :=
    (decay _ (bounds i (f i)).1 (bounds i (f i)).2).1
  have nn (i) : 0 ≤ 1-w i := by
    have a : 0 ≤ w i := pos i (f i)
    nlinarith [bound i,(bounds i (f i)).1]
  have pay (i) : 6*x i (f i) ≤ 1-w i := by
    have r := (single_le_sum (f := fun j => 1-w j) (fun j _ => nn j) (mem_univ i)).trans total
    nlinarith [bound i,(bounds i (f i)).1]
  refine ⟨f,?_⟩
  have s := sum_le_sum (s := univ) fun i _ => pay i
  rw [← mul_sum] at s
  change (∑ i, x i (f i)) ≤ _
  linarith only [s,total]

end OMA.R_oeis_a023393_R1_H2_R2_H2_R1_H2_R1
