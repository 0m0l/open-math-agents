import OMAReductions.R_Erdos579_erdos_579_R1

open Filter SimpleGraph Erdos579
open scoped Classical

private lemma card_adj_pairs_eq_twice_edges {n : ℕ} (G : SimpleGraph (Fin n)) :
    (Finset.univ.filter fun p : Fin n × Fin n => G.Adj p.1 p.2).card =
      2 * G.edgeFinset.card := by
  classical
  have h1 : (Finset.univ.filter fun p : Fin n × Fin n => G.Adj p.1 p.2).card =
      ∑ v : Fin n, (Finset.univ.filter fun w : Fin n => G.Adj v w).card := by
    rw [← Finset.univ_product_univ, Finset.card_filter, Finset.sum_product]
    apply Finset.sum_congr rfl
    intro v _
    rw [Finset.card_filter]
  rw [h1]
  have h2 : ∀ v : Fin n, (Finset.univ.filter fun w : Fin n => G.Adj v w).card = G.degree v := by
    intro v
    rw [← SimpleGraph.card_neighborFinset_eq_degree]
    congr 1
    ext w
    simp [SimpleGraph.mem_neighborFinset]
  simp_rw [h2]
  exact G.sum_degrees_eq_twice_card_edges

theorem OMA.solution : OMA.R_Erdos579_erdos_579_R1.H1 := by
  intro h2 δ hδ
  let d : ℕ := max (Nat.ceil (1 / δ)) 1
  have hd1 : 1 ≤ d := le_max_right _ _
  have hd_ge : 1 / δ ≤ (d : ℝ) := by
    have h1 : 1 / δ ≤ (Nat.ceil (1 / δ) : ℝ) := Nat.le_ceil _
    have h2' : (Nat.ceil (1 / δ) : ℝ) ≤ (d : ℝ) := by exact_mod_cast le_max_left _ 1
    linarith
  obtain ⟨k, N, hk1, hbound⟩ := h2 d hd1
  refine ⟨1 / (k : ℝ), by positivity, Filter.eventually_atTop.mpr ⟨N, fun n hn G hfree hedge => ?_⟩⟩
  have hno_oct :
      ∀ a₁ a₂ b₁ b₂ c₁ c₂ : Fin n, a₁ ≠ a₂ → b₁ ≠ b₂ → c₁ ≠ c₂ →
        ¬ (G.Adj a₁ b₁ ∧ G.Adj a₁ b₂ ∧ G.Adj a₂ b₁ ∧ G.Adj a₂ b₂ ∧
           G.Adj a₁ c₁ ∧ G.Adj a₁ c₂ ∧ G.Adj a₂ c₁ ∧ G.Adj a₂ c₂ ∧
           G.Adj b₁ c₁ ∧ G.Adj b₁ c₂ ∧ G.Adj b₂ c₁ ∧ G.Adj b₂ c₂) := by
    intro a₁ a₂ b₁ b₂ c₁ c₂ ha hb hc h12
    rcases h12 with ⟨hab11, hab12, hab21, hab22, hac11, hac12, hac21, hac22, hbc11, hbc12, hbc21, hbc22⟩
    let f : (Σ _ : Fin 3, Fin 2) → Fin n := fun x =>
      match x.1, x.2 with
      | ⟨0, _⟩, ⟨0, _⟩ => a₁
      | ⟨0, _⟩, ⟨1, _⟩ => a₂
      | ⟨1, _⟩, ⟨0, _⟩ => b₁
      | ⟨1, _⟩, ⟨1, _⟩ => b₂
      | ⟨2, _⟩, ⟨0, _⟩ => c₁
      | ⟨2, _⟩, ⟨1, _⟩ => c₂
    have hf_adj : ∀ x y : (Σ _ : Fin 3, Fin 2), octahedron.Adj x y → G.Adj (f x) (f y) := by
      rintro ⟨i, u⟩ ⟨j, v⟩ hij
      fin_cases i <;> fin_cases j <;> fin_cases u <;> fin_cases v <;>
        simp [octahedron, completeMultipartiteGraph] at hij
      all_goals
        first
        | exact hab11 | exact hab12 | exact hab21 | exact hab22
        | exact hac11 | exact hac12 | exact hac21 | exact hac22
        | exact hbc11 | exact hbc12 | exact hbc21 | exact hbc22
        | exact hab11.symm | exact hab12.symm | exact hab21.symm | exact hab22.symm
        | exact hac11.symm | exact hac12.symm | exact hac21.symm | exact hac22.symm
        | exact hbc11.symm | exact hbc12.symm | exact hbc21.symm | exact hbc22.symm
    have hf_inj : Function.Injective f := by
      rintro ⟨i, u⟩ ⟨j, v⟩ hxy
      fin_cases i <;> fin_cases j <;> fin_cases u <;> fin_cases v
      all_goals try rfl
      all_goals
        first
        | exact (ha hxy).elim | exact (ha hxy.symm).elim
        | exact (hb hxy).elim | exact (hb hxy.symm).elim
        | exact (hc hxy).elim | exact (hc hxy.symm).elim
        | exact (hab11.ne hxy).elim | exact (hab11.ne hxy.symm).elim
        | exact (hab12.ne hxy).elim | exact (hab12.ne hxy.symm).elim
        | exact (hab21.ne hxy).elim | exact (hab21.ne hxy.symm).elim
        | exact (hab22.ne hxy).elim | exact (hab22.ne hxy.symm).elim
        | exact (hac11.ne hxy).elim | exact (hac11.ne hxy.symm).elim
        | exact (hac12.ne hxy).elim | exact (hac12.ne hxy.symm).elim
        | exact (hac21.ne hxy).elim | exact (hac21.ne hxy.symm).elim
        | exact (hac22.ne hxy).elim | exact (hac22.ne hxy.symm).elim
        | exact (hbc11.ne hxy).elim | exact (hbc11.ne hxy.symm).elim
        | exact (hbc12.ne hxy).elim | exact (hbc12.ne hxy.symm).elim
        | exact (hbc21.ne hxy).elim | exact (hbc21.ne hxy.symm).elim
        | exact (hbc22.ne hxy).elim | exact (hbc22.ne hxy.symm).elim
    exact hfree ⟨⟨⟨f, fun {x y} h => hf_adj x y h⟩, hf_inj⟩⟩
  have hcard_pairs : 2 * n ^ 2 ≤ d * (Finset.univ.filter fun p : Fin n × Fin n => G.Adj p.1 p.2).card := by
    rw [card_adj_pairs_eq_twice_edges G]
    have h1 : 1 ≤ (d : ℝ) * δ := by
      have h := mul_le_mul_of_nonneg_right hd_ge hδ.le
      rwa [one_div_mul_cancel hδ.ne'] at h
    have h2' : (n : ℝ) ^ 2 ≤ (d : ℝ) * (G.edgeFinset.card : ℝ) := by
      have hnn : (0 : ℝ) ≤ (n : ℝ) ^ 2 := sq_nonneg _
      calc (n : ℝ) ^ 2 = 1 * (n : ℝ) ^ 2 := (one_mul _).symm
        _ ≤ ((d : ℝ) * δ) * (n : ℝ) ^ 2 := mul_le_mul_of_nonneg_right h1 hnn
        _ = (d : ℝ) * (δ * (n : ℝ) ^ 2) := by ring
        _ ≤ (d : ℝ) * (G.edgeFinset.card : ℝ) := mul_le_mul_of_nonneg_left hedge (by positivity)
    have h3 : (2 : ℝ) * (n : ℝ) ^ 2 ≤ (d : ℝ) * (2 * (G.edgeFinset.card : ℝ)) := by linarith
    exact_mod_cast h3
  obtain ⟨S, hScard, hSindep⟩ := hbound n hn G hno_oct hcard_pairs
  have his : G.IsIndepSet (S : Set (Fin n)) := by
    intro u hu v hv _
    exact hSindep u hu v hv
  have hle_indep : S.card ≤ G.indepNum := by
    simpa using his.card_le_indepNum
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (show 0 < k by omega)
  have h1 : (n : ℝ) ≤ (k : ℝ) * (S.card : ℝ) := by exact_mod_cast hScard
  have h2' : (S.card : ℝ) ≤ (G.indepNum : ℝ) := by exact_mod_cast hle_indep
  rw [one_div_mul_eq_div, div_le_iff₀ hk_pos]
  nlinarith
