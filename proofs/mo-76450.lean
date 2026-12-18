import OMAStatements.S_mo_76450

open OMA.S_mo_76450

theorem OMA.solution : type_of% @OMA.S_mo_76450.main := by
  intro p k s t r hp _ _ ht hr hrP hdvd
  intro u C
  obtain ⟨v, hv⟩ := hdvd
  have hP : (0 : ℤ) < (p : ℤ) ^ k := by
    have : (0 : ℤ) < (p : ℤ) := by exact_mod_cast hp.pos
    positivity
  have hu : u = v := by
    show (s - t * r) / (p : ℤ) ^ k = v
    rw [hv]
    exact Int.mul_ediv_cancel_left v hP.ne'
  have hPR : (0 : ℝ) < (p : ℝ) ^ k := by exact_mod_cast hP
  have htR : (0 : ℝ) < (t : ℝ) := by exact_mod_cast ht
  have hvR : (s : ℝ) - (t : ℝ) * (r : ℝ) = (p : ℝ) ^ k * (v : ℝ) := by
    have := congrArg (fun z : ℤ => (z : ℝ)) hv
    push_cast at this
    exact this
  have hC : C = ⌈(v : ℝ) / (t : ℝ)⌉ := by
    show ⌈(((s : ℝ) / (t : ℝ) - (r : ℝ)) / ((p : ℝ) ^ k))⌉ = _
    congr 1
    rw [div_sub' htR.ne', div_div, hvR]
    field_simp
  rw [hC, hu]
  constructor
  · have hm0 : 0 ≤ (-v) % t := Int.emod_nonneg _ ht.ne'
    have hmt : (-v) % t < t := Int.emod_lt_of_pos _ ht
    have hdec : t * ((-v) / t) + (-v) % t = -v := Int.mul_ediv_add_emod (-v) t
    have hc : (v + (-v) % t) / t = -((-v) / t) := by
      have : v + (-v) % t = t * (-((-v) / t)) := by linarith
      rw [this, Int.mul_ediv_cancel_left _ ht.ne']
    rw [hc, Int.ceil_eq_iff]
    set q := (-v) / t with hq
    have h1 : (t : ℝ) * (q : ℝ) + (((-v) % t : ℤ) : ℝ) = -(v : ℝ) := by
      exact_mod_cast hdec
    have h2 : (0 : ℝ) ≤ (((-v) % t : ℤ) : ℝ) := by exact_mod_cast hm0
    have h3 : (((-v) % t : ℤ) : ℝ) < (t : ℝ) := by exact_mod_cast hmt
    push_cast
    constructor
    · rw [lt_div_iff₀ htR]; nlinarith
    · rw [div_le_iff₀ htR]; nlinarith
  · intro hs htd
    have habs := abs_lt.mp hs
    have hv1 : v ≤ 0 := by
      by_contra h
      push_neg at h
      have : (p : ℤ) ^ k * 1 ≤ (p : ℤ) ^ k * v := mul_le_mul_of_nonneg_left (by omega) hP.le
      nlinarith
    have hv2 : -t ≤ v := by
      by_contra h
      push_neg at h
      have h' : v ≤ -t - 1 := by omega
      have : (p : ℤ) ^ k * v ≤ (p : ℤ) ^ k * (-t - 1) := mul_le_mul_of_nonneg_left h' hP.le
      have : t * r ≤ t * (p : ℤ) ^ k := mul_le_mul_of_nonneg_left hrP ht.le
      nlinarith
    have hv3 : v ≠ -t := by
      intro h
      apply htd
      refine ⟨r - (p : ℤ) ^ k, ?_⟩
      rw [h] at hv
      linarith
    have hvt : -t < v := lt_of_le_of_ne hv2 (Ne.symm hv3)
    rw [Int.ceil_eq_iff]
    have hvR1 : (v : ℝ) ≤ 0 := by exact_mod_cast hv1
    have hvR2 : -(t : ℝ) < (v : ℝ) := by exact_mod_cast hvt
    push_cast
    constructor
    · rw [lt_div_iff₀ htR]; linarith
    · rw [div_le_iff₀ htR]; linarith
