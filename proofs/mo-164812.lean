import OMAStatements.S_mo_164812

open Set Metric

namespace OMAH

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

lemma line_dist (p e : E) (he : ‖e‖ = 1) (s u : ℝ) :
    dist (p + s • e) (p + u • e) = |s - u| := by
  rw [dist_eq_norm, add_sub_add_left_eq_sub, ← sub_smul, norm_smul, he, mul_one,
    Real.norm_eq_abs]

lemma left_pt (p e a : E) (s u : ℝ) (hsu : s < u)
    (h : p + s • e ∈ openSegment ℝ a (p + u • e)) : ∃ σ, a = p + σ • e ∧ σ < s := by
  obtain ⟨α, β, hα, hβ, hab, hx⟩ := h
  refine ⟨(s - β * u) / α, ?_, ?_⟩
  · apply smul_right_injective E hα.ne'
    simp only
    have : α • (p + ((s - β * u) / α) • e) = α • p + (s - β * u) • e := by
      rw [smul_add, smul_smul, mul_div_cancel₀ _ hα.ne']
    rw [this]
    have hα' : α = 1 - β := by linarith
    subst hα'
    linear_combination (norm := module) hx
  · rw [div_lt_iff₀ hα]; have h3 : s * α = s - s * β := by linear_combination s * hab
    nlinarith [mul_lt_mul_of_pos_left hsu hβ]

lemma right_pt (p e b : E) (s u : ℝ) (hsu : s < u)
    (h : p + u • e ∈ openSegment ℝ (p + s • e) b) : ∃ τ, b = p + τ • e ∧ u < τ := by
  obtain ⟨α, β, hα, hβ, hab, hx⟩ := h
  refine ⟨(u - α * s) / β, ?_, ?_⟩
  · apply smul_right_injective E hβ.ne'
    simp only
    have : β • (p + ((u - α * s) / β) • e) = β • p + (u - α * s) • e := by
      rw [smul_add, smul_smul, mul_div_cancel₀ _ hβ.ne']
    rw [this]
    have hα' : α = 1 - β := by linarith
    subst hα'
    linear_combination (norm := module) hx
  · rw [lt_div_iff₀ hβ]; have h3 : u * β = u - u * α := by linear_combination u * hab
    nlinarith [mul_lt_mul_of_pos_left hsu hα]

lemma inter_pt (K : Set E) (hc : Convex ℝ K) (p e : E) (hp : p ∈ interior K)
    (σ1 σ2 : ℝ) (h1 : σ1 ≠ 0) (hpos : 0 < σ2 / σ1) (hlt : σ2 / σ1 < 1)
    (hcl : p + σ1 • e ∈ closure K) : p + σ2 • e ∈ interior K := by
  apply hc.openSegment_interior_closure_subset_interior hp hcl
  refine ⟨1 - σ2 / σ1, σ2 / σ1, by linarith, hpos, by ring, ?_⟩
  rw [smul_add, smul_smul, div_mul_cancel₀ _ h1]
  module

lemma no_hilbert (K : Set E) (hc : Convex ℝ K) (p e : E) (he : ‖e‖ = 1) (ρ : ℝ) (hρ : 0 < ρ)
    (hball : ball p ρ ⊆ interior K)
    (H : ∀ s u : ℝ, -ρ < s → s < u → u < ρ → ∃ a ∈ frontier K, ∃ b ∈ frontier K,
      p + s • e ∈ openSegment ℝ a (p + u • e) ∧ p + u • e ∈ openSegment ℝ (p + s • e) b ∧
      |s - u| = (1 / 2 : ℝ) * Real.log
        ((dist (p + s • e) b / dist (p + u • e) b) * (dist (p + u • e) a / dist (p + s • e) a))) :
    False := by
  have hp : p ∈ interior K := hball (mem_ball_self hρ)
  have inball : ∀ σ : ℝ, -ρ < σ → σ < ρ → p + σ • e ∈ interior K := by
    intro σ h1 h2
    apply hball
    rw [mem_ball]
    have := line_dist p e he σ 0
    rw [zero_smul, add_zero, sub_zero] at this
    rw [this, abs_lt]; constructor <;> linarith
  have nfr : ∀ σ : ℝ, -ρ < σ → σ < ρ → p + σ • e ∉ frontier K := fun σ h1 h2 hf =>
    Set.disjoint_left.1 disjoint_interior_frontier (inball σ h1 h2) hf
  have pair : ∀ s u : ℝ, -ρ < s → s < u → u < ρ → ∃ σ τ : ℝ, σ ≤ -ρ ∧ ρ ≤ τ ∧
      p + σ • e ∈ frontier K ∧ p + τ • e ∈ frontier K ∧
      Real.exp (2 * (u - s)) = (τ - s) / (τ - u) * ((u - σ) / (s - σ)) := by
    intro s u h1 h2 h3
    obtain ⟨a, ha, b, hb, hs1, hs2, hd⟩ := H s u h1 h2 h3
    obtain ⟨σ, rfl, hσ⟩ := left_pt p e a s u h2 hs1
    obtain ⟨τ, rfl, hτ⟩ := right_pt p e b s u h2 hs2
    have hσρ : σ ≤ -ρ := by
      by_contra hc'; exact nfr σ (by linarith) (by linarith) ha
    have hτρ : ρ ≤ τ := by
      by_contra hc'; exact nfr τ (by linarith) (by linarith) hb
    refine ⟨σ, τ, hσρ, hτρ, ha, hb, ?_⟩
    simp only [line_dist p e he] at hd
    rw [abs_of_neg (by linarith : s - τ < 0), abs_of_neg (by linarith : u - τ < 0),
      abs_of_pos (by linarith : 0 < u - σ), abs_of_pos (by linarith : 0 < s - σ),
      abs_of_neg (by linarith : s - u < 0)] at hd
    have hX : 0 < (-(s - τ)) / (-(u - τ)) * ((u - σ) / (s - σ)) := by
      apply mul_pos <;> apply div_pos <;> linarith
    have : 2 * (u - s) = Real.log ((-(s - τ)) / (-(u - τ)) * ((u - σ) / (s - σ))) := by
      linarith
    rw [this, Real.exp_log hX]
    congr 1 <;> congr 1 <;> ring
  have uniqL : ∀ σ1 σ2 : ℝ, σ1 ≤ -ρ → σ2 ≤ -ρ → p + σ1 • e ∈ frontier K →
      p + σ2 • e ∈ frontier K → σ1 = σ2 := by
    have key : ∀ σ1 σ2 : ℝ, σ1 < σ2 → σ2 ≤ -ρ → p + σ1 • e ∈ frontier K →
        p + σ2 • e ∈ frontier K → False := by
      intro σ1 σ2 hlt h2 hf1 hf2
      have hi := inter_pt K hc p e hp σ1 σ2 (by linarith) (div_pos_of_neg_of_neg (by linarith)
        (by linarith)) ((div_lt_one_of_neg (by linarith)).2 hlt) (frontier_subset_closure hf1)
      exact Set.disjoint_left.1 disjoint_interior_frontier hi hf2
    intro σ1 σ2 h1 h2 hf1 hf2
    rcases lt_trichotomy σ1 σ2 with h | h | h
    · exact (key σ1 σ2 h h2 hf1 hf2).elim
    · exact h
    · exact (key σ2 σ1 h h1 hf2 hf1).elim
  have uniqR : ∀ σ1 σ2 : ℝ, ρ ≤ σ1 → ρ ≤ σ2 → p + σ1 • e ∈ frontier K →
      p + σ2 • e ∈ frontier K → σ1 = σ2 := by
    have key : ∀ σ1 σ2 : ℝ, σ2 < σ1 → ρ ≤ σ2 → p + σ1 • e ∈ frontier K →
        p + σ2 • e ∈ frontier K → False := by
      intro σ1 σ2 hlt h2 hf1 hf2
      have hi := inter_pt K hc p e hp σ1 σ2 (by linarith) (div_pos (by linarith)
        (by linarith)) ((div_lt_one (by linarith)).2 hlt) (frontier_subset_closure hf1)
      exact Set.disjoint_left.1 disjoint_interior_frontier hi hf2
    intro σ1 σ2 h1 h2 hf1 hf2
    rcases lt_trichotomy σ1 σ2 with h | h | h
    · exact (key σ2 σ1 h h1 hf2 hf1).elim
    · exact h
    · exact (key σ1 σ2 h h2 hf1 hf2).elim
  set h := ρ / 4 with hh
  have hpos : 0 < h := by positivity
  obtain ⟨A, B, hA, hB, hfA, hfB, e1⟩ := pair 0 h (by linarith) (by linarith) (by linarith)
  obtain ⟨A2, B2, hA2, hB2, hfA2, hfB2, e2⟩ := pair h (2*h) (by linarith) (by linarith) (by linarith)
  obtain ⟨A3, B3, hA3, hB3, hfA3, hfB3, e3⟩ := pair (2*h) (3*h) (by linarith) (by linarith) (by linarith)
  obtain rfl := uniqL A A2 hA hA2 hfA hfA2
  obtain rfl := uniqL A A3 hA hA3 hfA hfA3
  obtain rfl := uniqR B B2 hB hB2 hfB hfB2
  obtain rfl := uniqR B B3 hB hB3 hfB hfB3
  have q1 : 2 * (h - 0) = 2 * (2 * h - h) := by ring
  have q2 : 2 * (2 * h - h) = 2 * (3 * h - 2 * h) := by ring
  have f1 := e1.symm.trans ((congrArg Real.exp q1).trans e2)
  have f2 := e2.symm.trans ((congrArg Real.exp q2).trans e3)
  have h1 : B - h ≠ 0 := by intro; linarith
  have h2 : B - 2*h ≠ 0 := by intro; linarith
  have h3 : B - 3*h ≠ 0 := by intro; linarith
  have h4 : 0 - A ≠ 0 := by intro; linarith
  have h5 : h - A ≠ 0 := by intro; linarith
  have h6 : 2*h - A ≠ 0 := by intro; linarith
  rw [div_mul_div_comm, div_mul_div_comm, div_eq_div_iff (mul_ne_zero h1 h4)
    (mul_ne_zero h2 h5)] at f1
  rw [div_mul_div_comm, div_mul_div_comm, div_eq_div_iff (mul_ne_zero h2 h5)
    (mul_ne_zero h3 h6)] at f2
  have g1 : h^2 * ((A - B) * (2*h - A - B)) = 0 := by linear_combination f1
  have g2 : h^2 * ((A - B) * (4*h - A - B)) = 0 := by linear_combination f2
  have hh2 : h^2 ≠ 0 := by positivity
  have hAB : A - B ≠ 0 := by intro; linarith
  have k1 := (mul_eq_zero.1 ((mul_eq_zero.1 g1).resolve_left hh2)).resolve_left hAB
  have k2 := (mul_eq_zero.1 ((mul_eq_zero.1 g2).resolve_left hh2)).resolve_left hAB
  linarith

end OMAH

theorem OMA.solution : type_of% @OMA.S_mo_164812.main := by
  intro n K hK hconv hne H hH
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · intro c₁ c₂ r₁ r₂ ν hν hν' B₁ B₂ μ h1 h2
    have hsub : ∀ x y : ↥(interior K), x = y := by
      intro x y; apply Subtype.ext; ext i; exact i.elim0
    have hne1 : B₁.Nonempty := by
      by_contra hc
      rw [Set.not_nonempty_iff_eq_empty] at hc
      rw [hc, MeasureTheory.measure_empty] at h1
      exact hν.ne h1
    obtain ⟨z0, hz0⟩ := hne1
    have : B₁ = Set.univ := by
      ext z; simp only [Set.mem_univ, iff_true]; rw [hsub z z0]; exact hz0
    rw [← h1, this]
    exact MeasureTheory.measure_mono (Set.subset_univ _)
  · exfalso
    obtain ⟨p, hp⟩ := hne
    obtain ⟨ρ, hρ, hball⟩ := Metric.isOpen_iff.1 isOpen_interior p hp
    set e : OMA.S_mo_164812.Point n := EuclideanSpace.single (⟨0, hn⟩ : Fin n) (1:ℝ)
    have he : ‖e‖ = 1 := by simp [e]
    apply OMAH.no_hilbert K hconv p e he ρ hρ hball
    intro s u h1 h2 h3
    have hin : ∀ σ : ℝ, -ρ < σ → σ < ρ → p + σ • e ∈ interior K := by
      intro σ h1 h2
      apply hball
      rw [mem_ball]
      have := OMAH.line_dist p e he σ 0
      rw [zero_smul, add_zero, sub_zero] at this
      rw [this, abs_lt]; constructor <;> linarith
    have hne : (⟨p + s • e, hin s h1 (by linarith)⟩ : ↥(interior K)) ≠
        ⟨p + u • e, hin u (by linarith) h3⟩ := by
      intro heq
      have := congrArg (fun z : ↥(interior K) => dist (z : OMA.S_mo_164812.Point n) (p + s • e)) heq
      simp only [dist_self, OMAH.line_dist p e he] at this
      have : |u - s| ≠ 0 := by rw [abs_ne_zero]; linarith
      simp_all
    obtain ⟨a, ha, b, hb, hs1, hs2, hd⟩ := hH _ _ hne
    refine ⟨a, ha, b, hb, hs1, hs2, ?_⟩
    rw [← OMAH.line_dist p e he]
    exact hd
