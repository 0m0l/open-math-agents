import OMAReductions.R_wpc_smale_6_central_configurations_R1_H2_R1

/-!
Gauge-fixed finiteness implies finiteness up to similarity. Central configurations stay
central when all masses are multiplied by a positive constant and when the configuration is
moved by a complex affine map `z ↦ a z + b` with `a ≠ 0`. So for masses `m` we normalise to
`m / ∑ m`, send a configuration `q` to `(q - q 0) / (q 1 - q 0)`, which pins body `0` at `0`
and body `1` at `1`, and recover `q` from it with `a = q 1 - q 0`, `b = q 0`.
-/

open OMA.S_wpc_smale_6_central_configurations

namespace OMASmaleGauge

theorem cc_map {n : ℕ} (m : Fin n → ℝ) (hm : ∀ i, 0 < m i) (t : ℝ) (ht : 0 < t)
    (a b : ℂ) (ha : a ≠ 0) (q : Fin n → ℂ) (hq : IsCentralConfiguration m q) :
    IsCentralConfiguration (fun i => t * m i) (fun i => a * q i + b) := by
  obtain ⟨hinj, l, hl⟩ := hq
  refine ⟨fun i j h => hinj (mul_left_cancel₀ ha (add_right_cancel h)), t * l / ‖a‖ ^ 3,
    fun i => ?_⟩
  have hS : 0 < ∑ k, m k := Finset.sum_pos (fun k _ => hm k) ⟨i, Finset.mem_univ _⟩
  have hna : ‖a‖ ≠ 0 := norm_ne_zero_iff.2 ha
  have hc : centreOfMass (fun i => t * m i) (fun i => a * q i + b)
      = a * centreOfMass m q + b := by
    simp only [centreOfMass, Complex.real_smul]
    rw [← Finset.mul_sum]
    simp only [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul]
    push_cast
    have h1 : ((∑ k, m k : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hS.ne'
    have h2 : (t : ℂ) ≠ 0 := by exact_mod_cast ht.ne'
    have e1 : ∑ k, (t : ℂ) * (m k : ℂ) * (a * q k) = t * a * ∑ k, (m k : ℂ) * q k := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl (fun k _ => by ring)
    rw [e1, ← Finset.mul_sum]
    push_cast at h1
    field_simp
  have key : ∀ j ∈ Finset.univ.erase i,
      (t * m j / ‖(a * q j + b) - (a * q i + b)‖ ^ 3) • ((a * q j + b) - (a * q i + b))
        = (((t / ‖a‖ ^ 3 : ℝ) : ℂ) * a) * ((m j / ‖q j - q i‖ ^ 3) • (q j - q i)) := by
    intro j hj
    have hji : j ≠ i := Finset.ne_of_mem_erase hj
    have hd : ‖q j - q i‖ ≠ 0 := norm_ne_zero_iff.2 (sub_ne_zero.2 (fun h => hji (hinj h)))
    rw [show (a * q j + b) - (a * q i + b) = a * (q j - q i) by ring, norm_mul]
    simp only [Complex.real_smul]
    push_cast
    have hna' : ((‖a‖ : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hna
    have hd' : ((‖q j - q i‖ : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hd
    field_simp
  simp only
  rw [Finset.sum_congr rfl key, ← Finset.mul_sum, hl i, hc]
  simp only [Complex.real_smul]
  push_cast
  have hna' : ((‖a‖ : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hna
  field_simp
  ring

end OMASmaleGauge

theorem OMA.solution : OMA.R_wpc_smale_6_central_configurations_R1_H2_R1.H1 := by
  intro hgf n m hm hn
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 3 := ⟨n - 3, by omega⟩
  have hS : 0 < ∑ i, m i := Finset.sum_pos (fun i _ => hm i) Finset.univ_nonempty
  obtain ⟨T, hT⟩ := hgf k (fun i => (∑ i, m i)⁻¹ * m i)
    (fun i => mul_pos (inv_pos.2 hS) (hm i))
    (by rw [← Finset.mul_sum]; exact inv_mul_cancel₀ hS.ne')
  refine ⟨T, fun q hq => ?_⟩
  have h01 : q 1 - q 0 ≠ 0 := sub_ne_zero.2 (fun h => by
    have h10 := hq.1 h
    rw [Fin.ext_iff] at h10
    simp at h10)
  refine ⟨fun i => (q 1 - q 0)⁻¹ * q i + (-((q 1 - q 0)⁻¹ * q 0)),
    hT _ (OMASmaleGauge.cc_map m hm _ (inv_pos.2 hS) _ _ (inv_ne_zero h01) q hq)
      (by simp) (by field_simp; ring), q 1 - q 0, q 0, h01, fun i => by field_simp; ring⟩
