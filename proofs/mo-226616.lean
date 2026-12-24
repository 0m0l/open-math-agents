import OMAStatements.S_mo_226616

open OMA.S_mo_226616
open Finset
open scoped RealInnerProductSpace

namespace OMA.P_mo_226616

lemma reverse_along {a b : Point} (hb : b ≠ 0) (h : along a b) : along b a := by
  obtain ⟨t, ht⟩ := h
  have ht0 : t ≠ 0 := by
    intro e
    apply hb
    simp [ht, e]
  exact ⟨t⁻¹, by rw [ht, smul_smul, inv_mul_cancel₀ ht0, one_smul]⟩

lemma along_trans {a b c : Point} (h : along a b) (k : along b c) : along a c := by
  obtain ⟨s, hs⟩ := h
  obtain ⟨t, ht⟩ := k
  exact ⟨t*s, by rw [ht, hs, smul_smul]⟩

lemma checks_iff {P : Finset (Finset Point)} {a : Point} (ha : a ≠ 0) :
    checks P a ↔ fits P a := by
  constructor
  · intro h B hB
    exact ⟨⟨_, (h B hB).1⟩, (h B hB).2⟩
  · intro h B hB
    obtain ⟨⟨t, ht⟩, ho⟩ := h B hB
    refine ⟨?_, ho⟩
    have hn : ⟪a,a⟫ ≠ 0 := inner_self_ne_zero.mpr ha
    conv_lhs => rw [ht]
    rw [ht, real_inner_smul_right, mul_div_cancel_right₀ _ hn]

lemma subset_block {X : Finset Point} {P : Finset (Finset Point)}
    (h : cover X P) {B : Finset Point} (hB : B ∈ P) : B ⊆ X := by
  classical
  intro x hx
  rw [← h.1]
  exact mem_biUnion.mpr ⟨B, hB, hx⟩

lemma test_iff (X : Finset Point) : (∃ a, axis X a) ↔ finiteTest X := by
  classical
  constructor
  · rintro ⟨a, ha, P, hc, hf⟩
    refine ⟨P, mem_powerset.mpr (fun B hB => mem_powerset.mpr (subset_block hc hB)), hc, ?_⟩
    by_cases h : ∃ B ∈ P, center B ≠ 0
    · obtain ⟨B, hB, hb⟩ := h
      refine Or.inl ⟨B, hB, hb, (checks_iff hb).2 ?_⟩
      obtain ⟨t, ht⟩ := (hf B hB).1
      intro C hC
      refine ⟨along_trans (reverse_along hb (hf B hB).1) (hf C hC).1, ?_⟩
      intro x hx
      rw [ht, real_inner_smul_left, (hf C hC).2 x hx, mul_zero]
    · push Not at h
      refine Or.inr ⟨h, ?_⟩
      have hs : Submodule.span ℝ (X : Set Point) ≤ LinearMap.ker (innerₗ Point a) := by
        apply Submodule.span_le.mpr
        intro x hx
        have hx' : x ∈ P.biUnion id := hc.1.symm ▸ hx
        obtain ⟨B, hB, hxB⟩ := mem_biUnion.mp hx'
        simpa [h B hB] using (hf B hB).2 x hxB
      intro he
      have hm : a ∈ LinearMap.ker (innerₗ Point a) := hs (by rw [he]; trivial)
      exact ha (by simpa using hm)
  · rintro ⟨P, _, hc, h | ⟨hz, hs⟩⟩
    · obtain ⟨B, hB, hb, hk⟩ := h
      exact ⟨center B, hb, P, hc, (checks_iff hb).1 hk⟩
    · have hn : (Submodule.span ℝ (X : Set Point))ᗮ ≠ ⊥ :=
        fun h => hs (Submodule.orthogonal_eq_bot_iff.mp h)
      obtain ⟨a, hm, ha⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hn
      refine ⟨a, ha, P, hc, fun B hB => ⟨⟨0, by simp [hz B hB]⟩, ?_⟩⟩
      intro x hx
      simpa [hz B hB] using (Submodule.mem_orthogonal' _ _).1 hm x
        (Submodule.subset_span (subset_block hc hB hx))

lemma sum_along (X : Finset Point) (a : Point) (h : axis X a) :
    along a (∑ x ∈ X, x) := by
  classical
  obtain ⟨_, P, hc, hf⟩ := h
  have hm : (∑ x ∈ X, x) ∈ Submodule.span ℝ {a} := by
    rw [← hc.1, sum_biUnion hc.2.1]
    apply Submodule.sum_mem
    intro B hB
    obtain ⟨t, ht⟩ := (hf B hB).1
    have hn : (B.card : ℝ) ≠ 0 := by
      rcases hc.2.2 B hB with h2 | ⟨h3, _⟩ | ⟨h4, _⟩ <;> simp [*]
    have he : (B.card : ℝ) • center B = ∑ x ∈ B, x := by
      simp [center, smul_smul, mul_inv_cancel₀ hn]
    change (∑ x ∈ B, x) ∈ Submodule.span ℝ {a}
    rw [← he, ht, smul_smul]
    exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self a)
  obtain ⟨t, ht⟩ := Submodule.mem_span_singleton.mp hm
  exact ⟨t, ht.symm⟩

lemma mean_bound (n : ℕ) (hn : n ≠ 0) (p q : Fin n → Point) (ε : ℝ)
    (h : ∀ i, ‖p i - q i‖ ≤ ε) : ‖mean p - mean q‖ ≤ ε ∧
      ∀ u : Point, ‖u‖ = 1 → ⟪u, mean p⟫ = 0 → |⟪u, mean q⟫| ≤ ε := by
  have hn' : 0 < (n : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hn
  have hb : ‖mean p - mean q‖ ≤ ε := calc
    _ = (n : ℝ)⁻¹ * ‖∑ i, (p i - q i)‖ := by
      rw [mean, mean, ← smul_sub, ← sum_sub_distrib, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hn')]
    _ ≤ (n : ℝ)⁻¹ * ∑ i, ‖p i - q i‖ :=
      mul_le_mul_of_nonneg_left (norm_sum_le _ _) (by positivity)
    _ ≤ (n : ℝ)⁻¹ * ((n : ℝ) * ε) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      simpa using sum_le_sum (s := univ) (fun i _ => h i)
    _ = ε := by rw [← mul_assoc, inv_mul_cancel₀ hn'.ne', one_mul]
  refine ⟨hb, ?_⟩
  intro u hu hp
  have hh := abs_real_inner_le_norm u (mean p - mean q)
  rw [hu, one_mul, inner_sub_right, hp, zero_sub, abs_neg] at hh
  exact hh.trans hb

lemma proj_dot (n u v : Point) (hn : rdot n n = 1) :
    rdot (proj n u) (proj n v) = rdot u v - rdot u n * rdot v n := by
  unfold rdot at *
  unfold proj
  simp only [rdot, inner_sub_left, inner_sub_right, real_inner_smul_left, real_inner_smul_right,
    real_inner_comm v n, hn]
  ring

lemma proj_diff (n p q : Point) :
    proj n p - proj n q = proj n (p - q) := by
  simp only [proj, rdot, inner_sub_left, sub_smul]
  abel

lemma proj_dist (n p q : Point) (hn : rdot n n = 1) :
    sqdist (proj n p) (proj n q) = sqdist p q - (rdot p n - rdot q n)^2 := by
  unfold sqdist
  rw [proj_diff, proj_dot n _ _ hn]
  simp only [rdot, inner_sub_left]
  ring

end OMA.P_mo_226616

open OMA.P_mo_226616

theorem OMA.solution : type_of% @OMA.S_mo_226616.main := by
  refine ⟨test_iff, sum_along, ?_, mean_bound, ?_, ?_⟩
  · intro X a b ha hb hs
    exact along_trans (sum_along X a ha) (reverse_along hs (sum_along X b hb))
  · intro n p q r hn he
    unfold equilateral at *
    simp only [proj_dist _ _ _ hn]
    obtain ⟨h1, h2⟩ := he
    rw [h1, h2]
    constructor
    · rintro ⟨g1, g2⟩
      have e1 : (rdot p n - rdot q n)^2 = (rdot q n - rdot r n)^2 := by linarith
      have e2 : (rdot q n - rdot r n)^2 = (rdot r n - rdot p n)^2 := by linarith
      rcases sq_eq_sq_iff_eq_or_eq_neg.mp e1 with h | h <;>
        rcases sq_eq_sq_iff_eq_or_eq_neg.mp e2 with k | k <;>
        constructor <;> linarith
    · rintro ⟨h, k⟩
      simp [h, k]
  · intro n u v hn h1 h2
    simp only [proj_dot _ _ _ hn, h1, h2]
    constructor
    · rintro ⟨g1, g2⟩
      have hh : rdot u n * rdot v n = 0 := by linarith
      rcases mul_eq_zero.mp hh with h | h
      · exact ⟨h, by rw [h] at g1; nlinarith⟩
      · exact ⟨by rw [h] at g1; nlinarith, h⟩
    · rintro ⟨h, k⟩
      simp [h, k]
