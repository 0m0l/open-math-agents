import OMAStatements.S_mo_70637
import Mathlib

open OMA.S_mo_70637 in
theorem OMA.solution : type_of% @OMA.S_mo_70637.main := by
  intro n a b ha hb x hx
  have hadd : ∀ c (u v : G n → ℝ), hadamard n c (u + v) = hadamard n c u + hadamard n c v := by
    intro c u v
    cases c with
    | inl i => simp [hadamard]
    | inr k =>
      simp only [hadamard, Pi.add_apply, mul_add, Finset.sum_add_distrib]
  have hsmul : ∀ c (t : ℝ) (u : G n → ℝ), hadamard n c (t • u) = t * hadamard n c u := by
    intro c t u
    cases c with
    | inl i => simp [hadamard]
    | inr k =>
      simp only [hadamard, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl (fun i _ => by ring)
  have hsub : ∀ c (u v : G n → ℝ), hadamard n c (u - v) = hadamard n c u - hadamard n c v := by
    intro c u v
    have : u - v = u + (-1 : ℝ) • v := by ext i; simp; ring
    rw [this, hadd, hsmul]; ring
  obtain ⟨hx0, hxs, hxc⟩ := hx
  constructor
  · intro hext d hd0 hds hdk
    let S := Finset.univ.filter (fun c : Row n => 0 < hadamard n c x)
    let M : ℝ := ∑ c, |hadamard n c d| + 1
    let K : ℝ := ∑ c ∈ S, (hadamard n c x)⁻¹ + 1
    have hM : 0 < M := by positivity
    have hK0 : 0 ≤ ∑ c ∈ S, (hadamard n c x)⁻¹ :=
      Finset.sum_nonneg (fun c hc => inv_nonneg.mpr (Finset.mem_filter.mp hc).2.le)
    have hK : 0 < K := by linarith
    set ε : ℝ := (M * K)⁻¹ with hε
    have hεpos : 0 < ε := by positivity
    have hbound : ∀ c, ε * |hadamard n c d| ≤ hadamard n c x := by
      intro c
      rcases (hxc c).lt_or_eq with hpos | hzero
      · have hcS : c ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hpos⟩
        have h1 : |hadamard n c d| ≤ M := by
          have := Finset.single_le_sum (f := fun c => |hadamard n c d|)
            (fun c _ => abs_nonneg _) (Finset.mem_univ c)
          linarith
        have h2 : (hadamard n c x)⁻¹ ≤ K := by
          have := Finset.single_le_sum (f := fun c => (hadamard n c x)⁻¹)
            (fun c hc => inv_nonneg.mpr (Finset.mem_filter.mp hc).2.le) hcS
          linarith
        calc ε * |hadamard n c d| ≤ ε * M := mul_le_mul_of_nonneg_left h1 hεpos.le
          _ = K⁻¹ := by rw [hε]; field_simp
          _ ≤ hadamard n c x := by
            rw [inv_le_comm₀ hK hpos]; exact h2
      · rw [hdk c hzero.symm, abs_zero, mul_zero, ← hzero]
    have hmem : ∀ s : ℝ, |s| ≤ ε → x + s • d ∈ slice n a b := by
      intro s hs
      refine ⟨?_, ?_, ?_⟩
      · simp [hx0, hd0]
      · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
          ← Finset.mul_sum, hxs, hds, mul_zero, add_zero]
      · intro c
        rw [hadd, hsmul]
        have h1 := hbound c
        have h2 : |s * hadamard n c d| ≤ ε * |hadamard n c d| := by
          rw [abs_mul]; exact mul_le_mul_of_nonneg_right hs (abs_nonneg _)
        have := neg_abs_le (s * hadamard n c d)
        linarith
    have h := hext (x + ε • d) (hmem ε (by rw [abs_of_pos hεpos])) (x + (-ε) • d)
      (hmem (-ε) (by rw [abs_neg, abs_of_pos hεpos])) (by ext i; simp; ring)
    ext i
    have := congrFun h i
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at this
    have : ε * d i = 0 := by linarith
    simpa [hεpos.ne'] using this
  · intro hker y hy z hz hyz
    obtain ⟨hy0, hys, hyc⟩ := hy
    obtain ⟨hz0, hzs, hzc⟩ := hz
    have hzx : z = x + x - y := by rw [← hyz]; abel
    have hdx : y - x = 0 := by
      apply hker
      · simp [hy0, hx0]
      · simp only [Pi.sub_apply, Finset.sum_sub_distrib, hys, hxs, sub_self]
      · intro c hc
        have h1 := hyc c
        have h2 := hzc c
        rw [hzx, hsub, hadd, hc] at h2
        rw [hsub, hc]
        linarith
    have hyx : y = x := sub_eq_zero.mp hdx
    rw [hzx, hyx]; abel
