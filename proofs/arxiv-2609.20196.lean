import OMAStatements.S_arxiv_2609_20196
import Mathlib

open OMA.S_arxiv_2609_20196

namespace Aux20196

lemma coord_apply (i j : ℕ) : ((coord i : c00) : BoundedContinuousFunction ℕ ℂ) j = if j = i then 1 else 0 := rfl

lemma coord_norm (i : ℕ) : ‖coord i‖ ≤ 1 := by
  change ‖((coord i : c00) : BoundedContinuousFunction ℕ ℂ)‖ ≤ 1
  refine (BoundedContinuousFunction.norm_le zero_le_one).2 ?_
  intro j
  rw [coord_apply]
  split_ifs <;> simp

lemma sum_norm (S : Finset ℕ) : ‖∑ k ∈ S, coord k‖ ≤ 1 := by
  change ‖((∑ k ∈ S, coord k : c00) : BoundedContinuousFunction ℕ ℂ)‖ ≤ 1
  refine (BoundedContinuousFunction.norm_le zero_le_one).2 ?_
  intro j
  rw [Submodule.coe_sum, BoundedContinuousFunction.coe_sum, Finset.sum_apply]
  simp only [coord_apply]
  rw [Finset.sum_ite_eq]
  split_ifs <;> simp

end Aux20196

open Aux20196 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2609_20196.main := by
  intro X f D hbox hperm hhol x hx c ⟨N, hN⟩ i hi
  obtain ⟨r, hr, hball⟩ := hbox x hx
  have hF := (hhol x hx).2
  have line : ∀ k, HasDerivAt (fun t : ℂ => f (perturb x (t • coord k))) (D x (coord k)) 0 := by
    intro k
    have h1 : HasDerivAt (fun t : ℂ => t • coord k) ((1:ℂ) • coord k) 0 :=
      (hasDerivAt_id (0:ℂ)).smul_const (coord k)
    rw [one_smul] at h1
    have hF' : HasFDerivAt (fun h : c00 => f (perturb x h)) (D x) ((0:ℂ) • coord k) := by
      rw [zero_smul]; exact hF
    exact hF'.comp_hasDerivAt (0:ℂ) h1
  have heq : ∀ j, x j = c → D x (coord j) = D x (coord i) := by
    intro j hj
    by_cases hji : j = i
    · rw [hji]
    have hev : (fun t : ℂ => f (perturb x (t • coord j))) =ᶠ[nhds 0]
        (fun t : ℂ => f (perturb x (t • coord i))) := by
      filter_upwards [Metric.ball_mem_nhds (0:ℂ) hr] with t ht
      have hn : ‖t • coord i‖ < r := by
        calc ‖t • coord i‖ = ‖t‖ * ‖coord i‖ := norm_smul t (coord i)
          _ ≤ ‖t‖ * 1 := by gcongr; exact coord_norm i
          _ < r := by simpa using ht
      have hmem := hball _ hn
      have hfin : Set.Finite {k | (Equiv.swap i j) k ≠ k} := by
        refine (Set.toFinite ({i, j} : Set ℕ)).subset ?_
        intro k hk
        by_contra hc
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at hc
        exact hk (Equiv.swap_apply_of_ne_of_ne hc.1 hc.2)
      have := (hperm _ hmem (Equiv.swap i j) hfin).2
      rw [← this]
      congr 1
      funext k
      simp only [Function.comp, perturb]
      change x k + t * (if k = j then 1 else 0) = x (Equiv.swap i j k) + t * (if Equiv.swap i j k = i then 1 else 0)
      by_cases hki : k = i
      · subst hki; simp [Equiv.swap_apply_left, hji, Ne.symm hji, hi, hj]
      by_cases hkj : k = j
      · subst hkj; simp [Equiv.swap_apply_right, hi, hj]
      · rw [Equiv.swap_apply_of_ne_of_ne hki hkj]; simp [hki, hkj]
    exact ((line j).congr_of_eventuallyEq hev.symm).unique (line i) |>.symm ▸ rfl
  by_contra hne
  have hpos : 0 < ‖D x (coord i)‖ := norm_pos_iff.2 hne
  obtain ⟨m, hm⟩ := exists_nat_gt (‖D x‖ / ‖D x (coord i)‖)
  set M := N + i + 1
  have hsum : D x (∑ k ∈ Finset.Ico M (M + m), coord k) = (m : ℂ) * D x (coord i) := by
    rw [map_sum]
    rw [Finset.sum_congr rfl (fun k hk => heq k (hN k (by simp [Finset.mem_Ico] at hk; omega)))]
    simp
  have hb : ‖D x (∑ k ∈ Finset.Ico M (M + m), coord k)‖ ≤ ‖D x‖ := by
    calc _ ≤ ‖D x‖ * ‖∑ k ∈ Finset.Ico M (M + m), coord k‖ := (D x).le_opNorm _
      _ ≤ ‖D x‖ * 1 := by gcongr; exact sum_norm _
      _ = ‖D x‖ := mul_one _
  rw [hsum, norm_mul] at hb
  simp only [Complex.norm_natCast] at hb
  rw [div_lt_iff₀ hpos] at hm
  linarith
