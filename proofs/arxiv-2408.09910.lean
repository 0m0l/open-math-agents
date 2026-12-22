import OMAStatements.S_arxiv_2408_09910
import Mathlib

namespace OMA.P_arxiv_2408_09910

lemma fact_pos : Fact (0 < 2 * Real.pi) := ⟨by positivity⟩

/-- Uniform density of nonnegative multiples. -/
lemma unif_dense (a : ℝ) (ha : Irrational (a / (2 * Real.pi))) (δ : ℝ) (hδ : 0 < δ) :
    ∃ M : ℕ, ∀ z : S_arxiv_2408_09910.Circle, ∃ n : ℕ, n < M ∧ dist (n • (a : S_arxiv_2408_09910.Circle)) z < δ := by
  have := fact_pos
  have hd : DenseRange (· • (a : S_arxiv_2408_09910.Circle) : ℤ → S_arxiv_2408_09910.Circle) :=
    AddCircle.denseRange_zsmul_coe_iff.mpr ha
  rw [Metric.denseRange_iff] at hd
  let U : ℤ → Set S_arxiv_2408_09910.Circle := fun k => Metric.ball (k • (a : S_arxiv_2408_09910.Circle)) δ
  have hU : ∀ k, IsOpen (U k) := fun k => Metric.isOpen_ball
  have hcov : (Set.univ : Set S_arxiv_2408_09910.Circle) ⊆ ⋃ k, U k := by
    intro z _
    obtain ⟨k, hk⟩ := hd z δ hδ
    exact Set.mem_iUnion.mpr ⟨k, by simpa [U, Metric.mem_ball, dist_comm] using hk⟩
  obtain ⟨t, ht⟩ := isCompact_univ.elim_finite_subcover U hU hcov
  let K : ℕ := t.sup Int.natAbs
  refine ⟨2 * K + 1, fun z => ?_⟩
  have hz := ht (Set.mem_univ (z - (K : ℤ) • (a : S_arxiv_2408_09910.Circle)))
  simp only [Set.mem_iUnion] at hz
  obtain ⟨k, hkt, hk⟩ := hz
  have hkK : k.natAbs ≤ K := Finset.le_sup (f := Int.natAbs) hkt
  have h1 : -(K : ℤ) ≤ k := by omega
  have h2 : k ≤ (K : ℤ) := by omega
  refine ⟨(k + K).toNat, by omega, ?_⟩
  have hcast : (((k + K).toNat : ℕ) : ℤ) = k + K := Int.toNat_of_nonneg (by omega)
  have hsm : (k + K).toNat • (a : S_arxiv_2408_09910.Circle) = (k + (K : ℤ)) • (a : S_arxiv_2408_09910.Circle) := by
    rw [← natCast_zsmul, hcast]
  rw [hsm, add_zsmul, dist_eq_norm]
  simp only [U, Metric.mem_ball, dist_eq_norm] at hk
  have : k • (a : S_arxiv_2408_09910.Circle) + (K : ℤ) • (a : S_arxiv_2408_09910.Circle) - z
      = -(z - (K : ℤ) • (a : S_arxiv_2408_09910.Circle) - k • (a : S_arxiv_2408_09910.Circle)) := by abel
  rw [this, norm_neg]
  exact hk

lemma unif_dense' (a : ℝ) (ha : Irrational (a / (2 * Real.pi))) (δ : ℝ) (hδ : 0 < δ) :
    ∃ M : ℕ, ∀ x y : S_arxiv_2408_09910.Circle, ∃ n : ℕ, n < M ∧ dist (x + n • (a : S_arxiv_2408_09910.Circle)) y < δ := by
  obtain ⟨M, hM⟩ := unif_dense a ha δ hδ
  refine ⟨M, fun x y => ?_⟩
  obtain ⟨n, hn, h⟩ := hM (y - x)
  refine ⟨n, hn, ?_⟩
  rw [dist_eq_norm] at h ⊢
  have : x + n • (a : S_arxiv_2408_09910.Circle) - y = n • (a : S_arxiv_2408_09910.Circle) - (y - x) := by abel
  rw [this]
  exact h

theorem solution_main : type_of% @OMA.S_arxiv_2408_09910.main := by
  intro a ha e τ hτ
  have := fact_pos
  have huc : UniformContinuous e := CompactSpace.uniformContinuous_of_continuous e.continuous
  rw [Metric.uniformContinuous_iff] at huc
  obtain ⟨δ, hδ, hδe⟩ := huc τ hτ
  obtain ⟨M, hM⟩ := unif_dense' a ha δ hδ
  refine ⟨M + 1, fun r s => ?_⟩
  have step : ∀ m : ℕ, ∃ n : ℕ, m < n ∧ n ≤ m + M ∧
      dist (r + n • (a : S_arxiv_2408_09910.Circle)) (e.symm s) < δ := by
    intro m
    obtain ⟨k, hk, h⟩ := hM (r + (m + 1) • (a : S_arxiv_2408_09910.Circle)) (e.symm s)
    refine ⟨m + 1 + k, by omega, by omega, ?_⟩
    rw [add_nsmul, ← add_assoc]
    exact h
  choose f hf1 hf2 hf3 using step
  let g : ℕ → ℕ := fun j => Nat.rec (f 0) (fun _ v => f v) j
  have g0 : g 0 = f 0 := rfl
  have gs : ∀ j, g (j + 1) = f (g j) := fun j => rfl
  have gf : ∀ j, ∃ m, g j = f m := by
    intro j
    cases j with
    | zero => exact ⟨0, g0⟩
    | succ j => exact ⟨g j, gs j⟩
  refine ⟨g, ?_, ?_, ?_, ?_, ?_⟩
  · rw [g0]; have := hf1 0; omega
  · rw [g0]; have := hf2 0; omega
  · apply strictMono_nat_of_lt_succ
    intro j
    rw [gs]
    exact hf1 _
  · intro j
    rw [gs]
    have := hf2 (g j)
    omega
  · intro j
    obtain ⟨m, hm⟩ := gf j
    rw [hm]
    have := hδe (hf3 m)
    rwa [e.apply_symm_apply] at this

end OMA.P_arxiv_2408_09910

theorem OMA.solution : type_of% @OMA.S_arxiv_2408_09910.main :=
  OMA.P_arxiv_2408_09910.solution_main
