import OMAStatements.S_mo_361945
import Mathlib

namespace OMA.Aux361945

open OMA.S_mo_361945 Filter

theorem key (n m : ℕ) (hm : n + 1 = 2 * m)
    (h : (n.factorial : ℝ) + 1 < Real.tan (n.factorial : ℝ)) :
    Real.tan (((n + 1).factorial : ℕ) : ℝ) ≤ 0 := by
  obtain ⟨θ, hθ⟩ : ∃ θ : ℝ, θ = (n.factorial : ℝ) := ⟨_, rfl⟩
  rw [← hθ] at h
  obtain ⟨y, hy⟩ : ∃ y : ℝ, y = Real.tan θ := ⟨_, rfl⟩
  rw [← hy] at h
  have hnθ : (n : ℝ) ≤ θ := by
    rw [hθ]
    exact_mod_cast Nat.self_le_factorial n
  have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have hypos : 0 < y := by linarith
  have hy0 : y ≠ 0 := hypos.ne'
  have hcos : Real.cos θ ≠ 0 := by
    intro h0
    have hz : y = 0 := by rw [hy, Real.tan_eq_sin_div_cos, h0, div_zero]
    exact hy0 hz
  obtain ⟨α, hα⟩ : ∃ α : ℝ, α = Real.arctan (1 / y) := ⟨_, rfl⟩
  have hα0 : 0 ≤ α := by
    rw [hα, ← Real.arctan_zero]
    exact Real.arctan_strictMono.monotone (by positivity)
  have hαlt : α < Real.pi / 2 := by rw [hα]; exact Real.arctan_lt_pi_div_two _
  have htanα : Real.tan α = 1 / y := by rw [hα]; exact Real.tan_arctan _
  have hcosα : Real.cos α ≠ 0 := by rw [hα]; exact (Real.cos_arctan_pos _).ne'
  have hs1 : Real.sin θ = y * Real.cos θ := by rw [hy]; exact (Real.tan_mul_cos hcos).symm
  have hs2 : Real.sin α = (1 / y) * Real.cos α := by
    rw [← htanα]
    exact (Real.tan_mul_cos hcosα).symm
  have hc : Real.cos (θ + α) = 0 := by
    rw [Real.cos_add, hs1, hs2]
    have e1 : y * Real.cos θ * (1 / y * Real.cos α) = Real.cos θ * Real.cos α := by
      rw [one_div]
      calc y * Real.cos θ * (y⁻¹ * Real.cos α) = (y * y⁻¹) * (Real.cos θ * Real.cos α) := by ring
        _ = Real.cos θ * Real.cos α := by rw [mul_inv_cancel₀ hy0, one_mul]
    rw [e1, sub_self]
  obtain ⟨k, hk⟩ := Real.cos_eq_zero_iff.mp hc
  have hαle : α ≤ 1 / y := by
    rw [← htanα]
    exact Real.le_tan hα0 hαlt
  have h2m : (2 * (m : ℝ)) = (n : ℝ) + 1 := by exact_mod_cast hm.symm
  have hθ' : θ = (2 * k + 1) * Real.pi / 2 - α := by linarith
  have e : (((n + 1).factorial : ℕ) : ℝ) =
      ((m * (2 * k + 1) : ℤ) : ℝ) * Real.pi - 2 * m * α := by
    have h1 : (((n + 1).factorial : ℕ) : ℝ) = ((n : ℝ) + 1) * θ := by
      rw [hθ, Nat.factorial_succ]
      push_cast
      ring
    rw [h1, ← h2m]
    push_cast
    rw [hθ']
    ring
  rw [e, Real.tan_int_mul_pi_sub]
  have hb : 2 * (m : ℝ) * α ≤ 1 := by
    rw [h2m]
    calc ((n : ℝ) + 1) * α ≤ ((n : ℝ) + 1) * (1 / y) :=
          mul_le_mul_of_nonneg_left hαle (by positivity)
      _ = ((n : ℝ) + 1) / y := by ring
      _ ≤ 1 := (div_le_one hypos).mpr (by linarith)
  have hnn : 0 ≤ Real.tan (2 * (m : ℝ) * α) :=
    Real.tan_nonneg_of_nonneg_of_le_pi_div_two (by positivity)
      (by linarith [Real.pi_gt_three])
  linarith

theorem part1 (x : ℝ) (hx0 : 0 < x) (hx1 : x ≤ 1) : ¬ conv x := by
  intro hs
  have ht := hs.tendsto_atTop_zero
  rcases eq_or_lt_of_le hx1 with rfl | hlt
  · simp only [Real.one_rpow] at ht
    exact one_ne_zero (tendsto_nhds_unique tendsto_const_nhds ht)
  · have hev := ht.eventually (gt_mem_nhds hx0)
    obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp hev
    have hexp : ∀ n ≥ N, 1 < exponent n := by
      intro n hn
      have h1 := hN n hn
      have h2 : x ^ exponent n < x ^ (1 : ℝ) := by rwa [Real.rpow_one]
      exact (Real.rpow_lt_rpow_left_iff_of_base_lt_one hx0 hlt).mp h2
    have hA := hexp (2 * (N + 1) + 1) (by omega)
    have hB := hexp (2 * (N + 1) + 1 + 1) (by omega)
    unfold exponent at hA hB
    have hk := key (2 * (N + 1) + 1) (N + 2) (by omega) (by linarith)
    have hpos : (0 : ℝ) ≤ ((2 * (N + 1) + 1 + 1).factorial : ℝ) := by positivity
    linarith

theorem part2 (x y : ℝ) (hx : 1 < x) (hxy : x ≤ y) (hs : conv x) : conv y := by
  have ht := hs.tendsto_atTop_zero
  have hev := ht.eventually (gt_mem_nhds (zero_lt_one' ℝ))
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp hev
  have hneg : ∀ n ≥ N, exponent n < 0 := by
    intro n hn
    by_contra hpos
    push_neg at hpos
    have h1 := Real.one_le_rpow hx.le hpos
    linarith [hN n hn]
  unfold conv
  rw [← summable_nat_add_iff N]
  exact Summable.of_nonneg_of_le (fun n => Real.rpow_nonneg (by linarith) _)
    (fun n => (Real.rpow_le_rpow_iff_of_neg (by linarith) (by linarith)
      (hneg (n + N) (by omega))).mpr hxy)
    ((summable_nat_add_iff N).mpr hs)

theorem part3 (h : ∀ᶠ n : ℕ in atTop, exponent n ≤ -(n : ℝ)) (x : ℝ) (hx : 1 < x) :
    conv x := by
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp h
  unfold conv
  rw [← summable_nat_add_iff N]
  have hgeo : Summable (fun n : ℕ => (x⁻¹) ^ (n + N)) :=
    (summable_nat_add_iff N).mpr
      (summable_geometric_of_lt_one (by positivity) (inv_lt_one_of_one_lt₀ hx))
  refine Summable.of_nonneg_of_le (fun n => Real.rpow_nonneg (by linarith) _) (fun n => ?_) hgeo
  calc x ^ exponent (n + N) ≤ x ^ (-((n + N : ℕ) : ℝ)) :=
        Real.rpow_le_rpow_of_exponent_le hx.le (hN (n + N) (by omega))
    _ = (x⁻¹) ^ (n + N) := by
        rw [Real.rpow_neg (by linarith), Real.rpow_natCast, inv_pow]

end OMA.Aux361945

open OMA.S_mo_361945 OMA.Aux361945 in
theorem OMA.solution : type_of% @OMA.S_mo_361945.main :=
  ⟨part1, part2, part3⟩
