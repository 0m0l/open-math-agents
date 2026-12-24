import OMAStatements.S_arxiv_2603_22610
import Mathlib

namespace OMA_Helpers
open OMA.S_arxiv_2603_22610

theorem not_open (p : ℕ) [Fact p.Prime] : ¬ IsOpen ({0} : Set ℤ_[p]) := by
  intro h
  rw [Metric.isOpen_singleton_iff] at h
  obtain ⟨ε, hε, h⟩ := h
  obtain ⟨k, hk⟩ := PadicInt.exists_pow_neg_lt p hε
  have h1 := h ((p : ℤ_[p]) ^ k) (by rw [dist_zero_right, PadicInt.norm_p_pow]; exact hk)
  exact pow_ne_zero k (by exact_mod_cast (Fact.out : p.Prime).ne_zero) h1

theorem ker_rank (p : ℕ) [Fact p.Prime] (x : ℤ_[p]) :
    (x = 0 → kerRank p x = 1) ∧ (x ≠ 0 → kerRank p x = 0) := by
  unfold kerRank
  constructor
  · rintro rfl
    have h : LinearMap.ker (mulEnd p 0) = ⊤ := by
      ext s; simp [mulEnd]
    rw [h, finrank_top, Module.finrank_self]
  · intro hx
    have h : LinearMap.ker (mulEnd p x) = ⊥ := by
      ext s; simp [mulEnd, hx]
    rw [h, finrank_bot]

theorem coker_rank (p : ℕ) [Fact p.Prime] (x : ℤ_[p]) :
    (x = 0 → cokerRank p x = 1) ∧ (x ≠ 0 → cokerRank p x = 0) := by
  have h := Submodule.finrank_quotient_add_finrank (LinearMap.range (mulEnd p x))
  have h2 := LinearMap.finrank_range_add_finrank_ker (mulEnd p x)
  have h3 := ker_rank p x
  rw [Module.finrank_self] at h h2
  unfold kerRank at h3
  unfold cokerRank
  exact ⟨fun hx => by have := h3.1 hx; omega, fun hx => by have := h3.2 hx; omega⟩

theorem not_lc (p : ℕ) [Fact p.Prime] (r : ℤ_[p] → ℕ)
    (hr : ∀ x, (x = 0 → r x = 1) ∧ (x ≠ 0 → r x = 0)) : ¬ IsLocallyConstant r := by
  intro h
  apply not_open p
  convert h.isOpen_fiber 1 using 1
  ext x
  by_cases hx : x = 0
  · simp [hx, (hr 0).1 rfl]
  · simp [hx, (hr x).2 hx]

end OMA_Helpers

open OMA_Helpers in
theorem OMA.solution : type_of% @OMA.S_arxiv_2603_22610.main := by
  refine ⟨fun p _ => ⟨not_open p, fun x => ?_, fun x => ?_, not_lc p _ (ker_rank p),
    not_lc p _ (coker_rank p), ?_⟩, fun S _ _ r => IsLocallyConstant.of_discrete r⟩
  · split_ifs with hx
    · exact (ker_rank p x).1 hx
    · exact (ker_rank p x).2 hx
  · split_ifs with hx
    · exact (coker_rank p x).1 hx
    · exact (coker_rank p x).2 hx
  · refine ⟨fun s => ⟨fun x => (x : ℚ_[p]) * s x,
      continuous_subtype_val.mul s.continuous⟩, fun s x => rfl, ?_, ?_⟩
    · intro s t hst
      have : (nhdsWithin (0 : ℤ_[p]) {0}ᶜ).NeBot :=
        ⟨fun h => not_open p (isOpen_singleton_iff_punctured_nhds 0 |>.2 h)⟩
      apply DFunLike.coe_injective
      refine Continuous.ext_on (dense_compl_singleton (0 : ℤ_[p])) s.continuous t.continuous ?_
      intro x hx
      have h : (x : ℚ_[p]) * s x = (x : ℚ_[p]) * t x := DFunLike.congr_fun hst x
      refine mul_left_cancel₀ ?_ h
      simpa using hx
    · intro h
      obtain ⟨s, hs⟩ := h (ContinuousMap.const _ 1)
      have h0 : ((0 : ℤ_[p]) : ℚ_[p]) * s 0 = 1 := DFunLike.congr_fun hs 0
      simp at h0
