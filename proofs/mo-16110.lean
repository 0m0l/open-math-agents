import OMAStatements.S_mo_16110
import Mathlib
open MeasureTheory Set Filter

theorem OMA.solution : type_of% @OMA.S_mo_16110.main := by
  intro α _ μ _ T k C cell P hT hC hcell hP hmap time regular
  refine ⟨?_, ?_⟩
  · have hcons := hT.conservative
    have hall : ∀ᵐ x ∂μ, ∀ i : Fin k, x ∈ C i → ∃ᶠ n in atTop, T^[n] x ∈ C i := by
      rw [ae_all_iff]
      intro i
      exact hcons.ae_mem_imp_frequently_image_mem (hC i).nullMeasurableSet
    filter_upwards [hall] with x hx
    constructor
    · intro h
      by_contra hne
      have hempty : {n : ℕ | ∃ m : ℕ, 0 < m ∧ m < n ∧ T^[m] x ∉ C (cell x) ∧
          T^[n] x ∈ C (cell x)} = ∅ := by
        ext n
        simp only [mem_setOf_eq, mem_empty_iff_false, iff_false]
        rintro ⟨m, hm0, -, hm, -⟩
        exact hne ⟨m, hm0, hm⟩
      have : time x = ⊤ := by
        show sInf _ = ⊤
        rw [hempty, Set.image_empty, sInf_empty]
      exact absurd this h.ne
    · rintro ⟨m, hm0, hm⟩
      have hf := hx (cell x) (hcell x)
      rw [frequently_atTop] at hf
      obtain ⟨n, hn, hnC⟩ := hf (m + 1)
      have : time x ≤ (n : ℕ∞) :=
        sInf_le ⟨n, ⟨m, hm0, by omega, hm, hnC⟩, rfl⟩
      exact lt_of_le_of_lt this (ENat.coe_lt_top n)
  · intro x y hx hy hyx
    have orb : ∀ n, T^[n] y ∈ P (T^[n] x) := by
      intro n
      induction n with
      | zero => simpa using hyx
      | succ n ih =>
        rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
        apply hmap (T^[n] x) (fun i hi => hx n i hi) (fun j hj => ?_) ih
        have := hx (n + 1) j (by rw [Function.iterate_succ_apply']; exact hj)
        rw [Function.iterate_succ_apply'] at this
        exact this
    have hcells : ∀ n, cell (T^[n] y) = cell (T^[n] x) := by
      intro n
      exact (hy n _ (hP _ (orb n))).symm
    have h0 : cell y = cell x := by simpa using hcells 0
    have hiff : ∀ m, T^[m] y ∈ C (cell y) ↔ T^[m] x ∈ C (cell x) := by
      intro m
      rw [h0]
      constructor
      · intro h
        have := hy m _ h
        rw [this, hcells m]
        exact hcell _
      · intro h
        have := hx m _ h
        rw [this, ← hcells m]
        exact hcell _
    show sInf _ = sInf _
    congr 2
    ext n
    simp only [mem_setOf_eq, hiff]
