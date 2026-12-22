import FormalConjectures.ErdosProblems.«288»
import Mathlib

/-! Reduction to the three-interval case with at least one nonsingleton. -/

namespace OMA.R_Erdos288_erdos_288_variants_exists_k_gt_2_R2

open scoped BigOperators

-- Credit: @bigdegenenergy.

/-- The three-singleton case. -/
def H1 : Prop :=
  Set.Finite { I : Fin 3 → ℕ+ × ℕ+ |
    (∀ j, (I j).1 = (I j).2) ∧
    ∃ n : ℕ+, (∑ j : Fin 3, ∑ t ∈ Set.Icc (I j).1 (I j).2, (t⁻¹ : ℚ)) = n }

/-- The complementary case: at least one interval has distinct endpoints. -/
def H2 : Prop :=
  Set.Finite { I : Fin 3 → ℕ+ × ℕ+ |
    (∀ j, (I j).1 ≤ (I j).2) ∧ (∃ j, (I j).1 < (I j).2) ∧
    ∃ n : ℕ+, (∑ j : Fin 3, ∑ t ∈ Set.Icc (I j).1 (I j).2, (t⁻¹ : ℚ)) = n }

lemma reciprocal_le {a b : ℕ} (ha : 0 < a) (hab : a ≤ b) :
    (b : ℚ)⁻¹ ≤ (a : ℚ)⁻¹ := by
  have ha' : (0 : ℚ) < a := by exact_mod_cast ha
  have hb' : (0 : ℚ) < b := by exact_mod_cast ha.trans_le hab
  exact (inv_le_inv₀ hb' ha').2 (by exact_mod_cast hab)

-- For sorted denominators, the sum first bounds a, then b. A short finite
-- check of the possible residuals bounds c, without enumerating c itself.
set_option maxHeartbeats 1000000 in
private lemma sorted_bound {a b c m : ℕ} (ha : 0 < a) (hab : a ≤ b) (hbc : b ≤ c)
    (hm : 0 < m) (hs : (a : ℚ)⁻¹ + (b : ℚ)⁻¹ + (c : ℚ)⁻¹ = (m : ℚ)) : c ≤ 6 := by
  have hb : 0 < b := ha.trans_le hab
  have hc : 0 < c := hb.trans_le hbc
  have hcp : 0 < (c : ℚ)⁻¹ := inv_pos.mpr (by exact_mod_cast hc)
  have hm1 : (1 : ℚ) ≤ m := by exact_mod_cast (show 1 ≤ m by omega)
  have ha3 : a ≤ 3 := by
    by_contra! h
    have h' : 4 ≤ a := by omega
    have h₁ := reciprocal_le (by decide : 0 < (4 : ℕ)) h'
    have h₂ := reciprocal_le (by decide : 0 < (4 : ℕ)) (h'.trans hab)
    have h₃ := reciprocal_le (by decide : 0 < (4 : ℕ)) (h'.trans (hab.trans hbc))
    norm_num at h₁ h₂ h₃
    linarith
  have hm3 : m ≤ 3 := by
    have h₁ := reciprocal_le (by decide : 0 < (1 : ℕ)) (show 1 ≤ a by omega)
    have h₂ := reciprocal_le (by decide : 0 < (1 : ℕ)) (show 1 ≤ b by omega)
    have h₃ := reciprocal_le (by decide : 0 < (1 : ℕ)) (show 1 ≤ c by omega)
    norm_num at h₁ h₂ h₃
    exact_mod_cast (show (m : ℚ) ≤ (3 : ℚ) by linarith)
  have hr : (1 / 2 : ℚ) ≤ (m : ℚ) - (a : ℚ)⁻¹ := by
    by_cases he : a = 1
    · subst a
      have hbp : 0 < (b : ℚ)⁻¹ := inv_pos.mpr (by exact_mod_cast hb)
      have hm' : 1 < m := by
        norm_num at hs
        exact_mod_cast (show (1 : ℚ) < m by linarith)
      have hm2 : (2 : ℚ) ≤ m := by exact_mod_cast (show 2 ≤ m by omega)
      norm_num
      linarith
    · have h₂ := reciprocal_le (by decide : 0 < (2 : ℕ)) (show 2 ≤ a by omega)
      norm_num at h₂
      linarith
  have hb4 : b ≤ 4 := by
    by_contra! h
    have h' : 5 ≤ b := by omega
    have h₁ := reciprocal_le (by decide : 0 < (5 : ℕ)) h'
    have h₂ := reciprocal_le (by decide : 0 < (5 : ℕ)) (h'.trans hbc)
    norm_num at h₁ h₂
    linarith
  by_contra! h
  have h₇ := reciprocal_le (by decide : 0 < (7 : ℕ)) (show 7 ≤ c by omega)
  norm_num at h₇
  interval_cases a <;> interval_cases b <;> interval_cases m <;> norm_num at hs <;> linarith

private lemma triple_bound {a b c m : ℕ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (hm : 0 < m) (hs : (a : ℚ)⁻¹ + (b : ℚ)⁻¹ + (c : ℚ)⁻¹ = (m : ℚ)) :
    a ≤ 6 ∧ b ≤ 6 ∧ c ≤ 6 := by
  rcases le_total a b with hab | hba <;>
    rcases le_total b c with hbc | hcb <;>
    rcases le_total a c with hac | hca
  all_goals
    first
    | have h := sorted_bound ha hab hbc hm hs
      omega
    | have h := sorted_bound ha hac hcb hm (by linarith [hs])
      omega
    | have h := sorted_bound hb hba hac hm (by linarith [hs])
      omega
    | have h := sorted_bound hb hbc hca hm (by linarith [hs])
      omega
    | have h := sorted_bound hc hca hab hm (by linarith [hs])
      omega
    | have h := sorted_bound hc hcb hba hm (by linarith [hs])
      omega

/-- Every denominator of a singleton triple is at most six. -/
theorem singleton_finite : H1 := by
  classical
  unfold H1
  have hf : Set.Finite (Set.Icc (1 : ℕ+) 6 ×ˢ Set.Icc (1 : ℕ+) 6) :=
    (Set.finite_Icc (1 : ℕ+) 6).prod (Set.finite_Icc (1 : ℕ+) 6)
  refine (Set.Finite.pi' (fun _ : Fin 3 => hf)).subset ?_
  intro I hI
  obtain ⟨he, m, hs⟩ := hI
  have heval (j : Fin 3) :
      (∑ t ∈ Set.Icc (I j).1 (I j).2, (t⁻¹ : ℚ)) = ((I j).1 : ℚ)⁻¹ := by
    rw [Set.toFinset_Icc, ← he j, Finset.Icc_self, Finset.sum_singleton]
  simp only [heval, Fin.sum_univ_three] at hs
  have hb := triple_bound (I 0).1.pos (I 1).1.pos (I 2).1.pos m.pos hs
  have hb' (j : Fin 3) : (I j).1 ≤ 6 := by
    fin_cases j
    · exact hb.1
    · exact hb.2.1
    · exact hb.2.2
  intro j
  exact ⟨⟨by exact_mod_cast (I j).1.pos, hb' j⟩,
    ⟨by rw [← he j]; exact_mod_cast (I j).1.pos, by rw [← he j]; exact hb' j⟩⟩

-- Valid triples fall into the two classes according to whether every pair
-- of endpoints is equal. Take their finite union at k = 3.
theorem main : H1 → H2 → type_of% @Erdos288.erdos_288.variants.exists_k_gt_2 := by
  classical
  intro h₁ h₂
  unfold H1 at h₁
  unfold H2 at h₂
  refine ⟨3, by decide, (h₁.union h₂).subset ?_⟩
  intro I hI
  have hle : ∀ j, (I j).1 ≤ (I j).2 := fun j => (hI j).1
  have hs := (hI 0).2
  by_cases he : ∀ j, (I j).1 = (I j).2
  · exact Or.inl ⟨he, hs⟩
  · obtain ⟨j, hj⟩ := not_forall.mp he
    exact Or.inr ⟨hle, ⟨j, lt_of_le_of_ne (hle j) hj⟩, hs⟩

end OMA.R_Erdos288_erdos_288_variants_exists_k_gt_2_R2
