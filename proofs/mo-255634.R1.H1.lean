import OMAReductions.R_mo_255634_R1

namespace OMA.P_mo_255634_R1_H1

open OMA.S_mo_255634

theorem closed_fixed {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (p : ℝ) {C : ℝ} (hC : 0 < C) :
    IsClosed {T : X →L[ℝ] X | memAC p C T} := by
  apply isClosed_of_closure_subset
  intro T hT x hx ε hε
  obtain ⟨S, hS, hTS⟩ := Metric.mem_closure_iff.mp hT (ε / (2*C)) (by positivity)
  change memAC p C S at hS
  obtain ⟨a, ha, hv⟩ := hS x hx (ε/2) (by positivity)
  refine ⟨a, ?_, hv⟩
  let v : X := a.sum fun n c => c • x n
  have map_v (U : X →L[ℝ] X) : U v = a.sum fun n c => c • U (x n) := by
    simp [v, Finsupp.sum, map_sum]
  rw [← map_v S] at ha
  rw [← map_v T]
  change ‖v‖ ≤ C * ellPNorm p a at hv
  have hpos : 0 < ellPNorm p a := by
    by_contra! h
    exact (not_lt_of_ge (norm_nonneg (S v))) (ha.trans_le (mul_nonpos_of_nonneg_of_nonpos (by positivity) h))
  rw [dist_eq_norm, lt_div_iff₀ (by positivity : 0 < 2*C)] at hTS
  have hεC : ‖T-S‖ * C ≤ ε/2 := by linarith
  have hdiff : ‖(T-S) v‖ ≤ (ε/2) * ellPNorm p a := calc
    ‖(T-S) v‖ ≤ ‖T-S‖ * ‖v‖ := (T-S).le_opNorm v
    _ ≤ ‖T-S‖ * (C * ellPNorm p a) := mul_le_mul_of_nonneg_left hv (norm_nonneg _)
    _ = (‖T-S‖ * C) * ellPNorm p a := (mul_assoc _ _ _).symm
    _ ≤ _ := mul_le_mul_of_nonneg_right hεC hpos.le
  have htriangle : ‖T v‖ ≤ ‖(T-S) v‖ + ‖S v‖ := by
    simpa using norm_add_le ((T-S) v) (S v)
  linarith

end OMA.P_mo_255634_R1_H1

theorem OMA.solution : OMA.R_mo_255634_R1.H1 := by
  intro p _ X _ _ C hC
  exact OMA.P_mo_255634_R1_H1.closed_fixed p hC
