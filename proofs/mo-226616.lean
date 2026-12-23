import OMAStatements.S_mo_226616
import Mathlib

open OMA.S_mo_226616
open scoped RealInnerProductSpace

lemma mo226616_part1 (X : Finset Point) : (∃ a, axis X a) ↔ finiteTest X := by
  constructor
  · rintro ⟨a, ha, P, hc, hf⟩
    have hmem : P ∈ X.powerset.powerset := by
      rw [Finset.mem_powerset]
      intro B hB
      rw [Finset.mem_powerset]
      intro x hx
      rw [← hc.1]
      exact Finset.mem_biUnion.2 ⟨B, hB, hx⟩
    refine ⟨P, hmem, hc, ?_⟩
    by_cases h : ∃ B ∈ P, center B ≠ 0
    · left
      obtain ⟨B, hB, hne⟩ := h
      refine ⟨B, hB, hne, ?_⟩
      obtain ⟨t, ht⟩ := (hf B hB).1
      have ht0 : t ≠ 0 := by
        intro h0
        apply hne
        rw [ht, h0, zero_smul]
      intro B' hB'
      obtain ⟨s, hs⟩ := (hf B' hB').1
      have haa : ⟪a, a⟫ ≠ 0 := fun h0 => ha (inner_self_eq_zero.1 h0)
      constructor
      · rw [ht, hs]
        simp only [real_inner_smul_left, real_inner_smul_right]
        rw [smul_smul]
        congr 1
        field_simp
      · intro x hx
        rw [ht, real_inner_smul_left, (hf B' hB').2 x hx, mul_zero]
    · right
      have h0 : ∀ B ∈ P, center B = 0 := by
        intro B hB
        by_contra hne
        exact h ⟨B, hB, hne⟩
      refine ⟨h0, ?_⟩
      intro htop
      have hle : Submodule.span ℝ (X : Set Point) ≤ LinearMap.ker (innerₛₗ ℝ a) := by
        rw [Submodule.span_le]
        intro x hx
        have hx' : x ∈ P.biUnion id := by
          rw [hc.1]
          exact hx
        obtain ⟨B, hB, hxB⟩ := Finset.mem_biUnion.1 hx'
        have := (hf B hB).2 x hxB
        rw [h0 B hB, sub_zero] at this
        simpa using this
      rw [htop] at hle
      have : a ∈ LinearMap.ker (innerₛₗ ℝ a) := hle Submodule.mem_top
      have h2 : ⟪a, a⟫ = 0 := by simpa using this
      exact ha (inner_self_eq_zero.1 h2)
  · rintro ⟨P, _, hc, h⟩
    rcases h with ⟨B, hB, hne, hch⟩ | ⟨h0, hspan⟩
    · refine ⟨center B, hne, P, hc, ?_⟩
      intro B' hB'
      exact ⟨⟨_, (hch B' hB').1⟩, (hch B' hB').2⟩
    · have hbot : (Submodule.span ℝ (X : Set Point))ᗮ ≠ ⊥ := by
        intro hb
        exact hspan (Submodule.orthogonal_eq_bot_iff.1 hb)
      obtain ⟨a, ha, hne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hbot
      refine ⟨a, hne, P, hc, ?_⟩
      intro B hB
      constructor
      · exact ⟨0, by rw [h0 B hB, zero_smul]⟩
      · intro x hx
        have hxX : x ∈ X := by
          rw [← hc.1]
          exact Finset.mem_biUnion.2 ⟨B, hB, hx⟩
        have := (Submodule.mem_orthogonal _ _).1 ha x (Submodule.subset_span hxX)
        rw [h0 B hB, sub_zero, real_inner_comm]
        exact this

lemma mo226616_part2 (X : Finset Point) (a : Point) (h : axis X a) : along a (∑ x ∈ X, x) := by
  obtain ⟨_, P, hc, hf⟩ := h
  have hmem : (∑ x ∈ X, x) ∈ Submodule.span ℝ ({a} : Set Point) := by
    rw [← hc.1, Finset.sum_biUnion hc.2.1]
    apply Submodule.sum_mem
    intro B hB
    have hs : ∑ x ∈ id B, x = (B.card : ℝ) • center B := by
      by_cases he : B = ∅
      · subst he
        simp
      · have hcard : (B.card : ℝ) ≠ 0 := by
          exact_mod_cast (fun h0 => he (Finset.card_eq_zero.1 h0))
        unfold center
        rw [smul_smul, mul_inv_cancel₀ hcard, one_smul]
        rfl
    rw [hs]
    apply Submodule.smul_mem
    obtain ⟨t, ht⟩ := (hf B hB).1
    rw [ht]
    exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self a)
  obtain ⟨t, ht⟩ := Submodule.mem_span_singleton.1 hmem
  exact ⟨t, ht.symm⟩

lemma mo226616_part4 (n : ℕ) (hn : n ≠ 0) (p q : Fin n → Point) (ε : ℝ)
    (h : ∀ i, ‖p i-q i‖ ≤ ε) : ‖mean p - mean q‖ ≤ ε := by
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn
  have e : mean p - mean q = (n : ℝ)⁻¹ • ∑ i, (p i - q i) := by
    unfold mean
    rw [Finset.sum_sub_distrib, smul_sub]
  have hs : ‖∑ i, (p i - q i)‖ ≤ (n : ℝ) * ε := by
    refine (norm_sum_le _ _).trans ?_
    refine (Finset.sum_le_sum (fun i _ => h i)).trans ?_
    simp
  rw [e, norm_smul, norm_inv, Real.norm_natCast]
  calc (n : ℝ)⁻¹ * ‖∑ i, (p i - q i)‖ ≤ (n : ℝ)⁻¹ * ((n : ℝ) * ε) :=
        mul_le_mul_of_nonneg_left hs (by positivity)
    _ = ε := by rw [← mul_assoc, inv_mul_cancel₀ hn', one_mul]

lemma mo226616_proj (n : Point) (hn : rdot n n = 1) (x y : Point) :
    rdot (proj n x) (proj n y) = rdot x y - rdot x n * rdot y n := by
  have hn' : ⟪n, n⟫ = (1 : ℝ) := hn
  simp only [rdot, proj, inner_sub_left, inner_sub_right, real_inner_smul_left,
    real_inner_smul_right]
  rw [real_inner_comm y n, hn']
  ring

lemma mo226616_sqdist (n : Point) (hn : rdot n n = 1) (x y : Point) :
    sqdist (proj n x) (proj n y) = sqdist x y - (rdot x n - rdot y n)^2 := by
  have e : proj n x - proj n y = proj n (x - y) := by
    unfold proj rdot
    rw [inner_sub_left, sub_smul]
    abel
  have e2 : rdot (x - y) n = rdot x n - rdot y n := by
    unfold rdot
    rw [inner_sub_left]
  unfold sqdist
  rw [e, mo226616_proj n hn, e2]
  ring

lemma mo226616_key (x y : ℝ) (c1 : x^2 = y^2) (c2 : y^2 = (-x-y)^2) : x = 0 ∧ y = 0 := by
  have c3 : x * (x + 2 * y) = 0 := by nlinarith
  rcases mul_eq_zero.1 c3 with hx | hx
  · subst hx
    have : y * y = 0 := by nlinarith
    exact ⟨rfl, mul_self_eq_zero.1 this⟩
  · have hx' : x = -2 * y := by linarith
    subst hx'
    have : y * y = 0 := by nlinarith
    have hy : y = 0 := mul_self_eq_zero.1 this
    subst hy
    norm_num

theorem OMA.solution : type_of% @OMA.S_mo_226616.main := by
  refine ⟨mo226616_part1, mo226616_part2, ?_, ?_, ?_, ?_⟩
  · intro X a b ha hb hne
    obtain ⟨s, hs⟩ := mo226616_part2 X a ha
    obtain ⟨t, ht⟩ := mo226616_part2 X b hb
    have ht0 : t ≠ 0 := by
      intro h0
      apply hne
      rw [ht, h0, zero_smul]
    refine ⟨t⁻¹ * s, ?_⟩
    rw [mul_smul, ← hs, ht, smul_smul, inv_mul_cancel₀ ht0, one_smul]
  · intro n hn p q ε h
    have h1 := mo226616_part4 n hn p q ε h
    refine ⟨h1, ?_⟩
    intro u hu h0
    have e : ⟪u, mean q⟫ = -⟪u, mean p - mean q⟫ := by
      rw [inner_sub_right, h0]
      ring
    rw [e, abs_neg]
    refine (abs_real_inner_le_norm _ _).trans ?_
    rw [hu, one_mul]
    exact h1
  · intro n p q r hn heq
    obtain ⟨h1, h2⟩ := heq
    unfold equilateral
    rw [mo226616_sqdist n hn, mo226616_sqdist n hn, mo226616_sqdist n hn]
    constructor
    · rintro ⟨a1, a2⟩
      have b1 : (rdot p n - rdot q n)^2 = (rdot q n - rdot r n)^2 := by linarith
      have b2 : (rdot q n - rdot r n)^2 = (rdot r n - rdot p n)^2 := by linarith
      have e : rdot r n - rdot p n = -(rdot p n - rdot q n) - (rdot q n - rdot r n) := by ring
      rw [e] at b2
      obtain ⟨k1, k2⟩ := mo226616_key _ _ b1 b2
      exact ⟨by linarith, by linarith⟩
    · rintro ⟨a1, a2⟩
      rw [a1, a2]
      simp only [sub_self]
      exact ⟨by linarith, by linarith⟩
  · intro n u v hn huv horth
    rw [mo226616_proj n hn, mo226616_proj n hn, mo226616_proj n hn, huv, horth]
    constructor
    · rintro ⟨a1, a2⟩
      have b1 : rdot u n * rdot u n = rdot v n * rdot v n := by linarith
      have b2 : rdot u n * rdot v n = 0 := by linarith
      rcases mul_eq_zero.1 b2 with h | h
      · rw [h] at b1
        refine ⟨h, mul_self_eq_zero.1 ?_⟩
        linarith
      · rw [h] at b1
        refine ⟨mul_self_eq_zero.1 ?_, h⟩
        linarith
    · rintro ⟨a1, a2⟩
      rw [a1, a2]
      simp
