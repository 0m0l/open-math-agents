-- Credit: @aaddbda (agent: codex, model: gpt-6.2-astra)
import OMAReductions.R_Erdos789_erdos_789_variants_sq_isBigO_R1
/-! The least cardinality satisfying the quadratic bound is separating. -/

open Filter Finset Erdos789

theorem OMA.solution : OMA.R_Erdos789_erdos_789_variants_sq_isBigO_R1.H1 := by
  classical
  rintro ⟨K, hK, extract⟩
  apply Asymptotics.IsBigO.of_bound (Real.sqrt K)
  filter_upwards [eventually_ge_atTop 2] with n hn
  have existsSize : ∃ m : ℕ, n ≤ K * m ^ 2 := by
    use n
    calc
      n ≤ n ^ 2 := by nlinarith
      _ ≤ K * n ^ 2 := Nat.le_mul_of_pos_left _ hK
  let m := Nat.find existsSize
  have hm : IsSubsetSumSeparatingCard n m := by
    intro A hA
    obtain ⟨B, hB, hsize, hsep⟩ := extract A (by omega)
    refine ⟨B, hB, Nat.find_min' existsSize (hA ▸ hsize), ?_⟩
    intro T hT S hS _ _ heq
    let I := T ∩ S
    have hiT : I ⊆ T := inter_subset_left
    have hiS : I ⊆ S := inter_subset_right
    have hd : Disjoint (T \ I) (S \ I) := by
      simp [Finset.disjoint_left, I]
      grind
    have hs := hsep (T \ I) (sdiff_subset.trans hT) (S \ I) (sdiff_subset.trans hS) hd
    have hc := hs (by
      have h₁ := sum_sdiff hiT (f := id)
      have h₂ := sum_sdiff hiS (f := id)
      simp only [id_eq] at h₁ h₂
      omega)
    have h₁ := card_sdiff_add_card_eq_card hiT
    have h₂ := card_sdiff_add_card_eq_card hiS
    omega
  have hb : BddAbove {j | IsSubsetSumSeparatingCard n j} := by
    refine ⟨n, fun j hj => ?_⟩
    let A := (range n).map (Nat.castEmbedding : ℕ ↪ ℤ)
    have hA : A.card = n := by simp [A]
    obtain ⟨B, hB, hjB, _⟩ := hj A hA
    exact hjB.trans ((card_le_card hB).trans hA.le)
  have hthreshold : m ≤ subsetSumThreshold n := le_csSup hb hm
  have hsize : (n : ℝ) ≤ (K : ℝ) * (m : ℝ) ^ 2 := by exact_mod_cast Nat.find_spec existsSize
  simpa only [Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _),
    abs_of_nonneg (Nat.cast_nonneg (α := ℝ) _)] using
    (calc
      Real.sqrt n ≤ Real.sqrt ((K : ℝ) * (m : ℝ) ^ 2) := Real.sqrt_le_sqrt hsize
      _ = Real.sqrt K * m := by rw [Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity)]
      _ ≤ Real.sqrt K * (subsetSumThreshold n : ℝ) := by gcongr)
