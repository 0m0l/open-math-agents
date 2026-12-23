import OMAStatements.S_arxiv_2109_14504

open OMA.S_arxiv_2109_14504 in
open scoped NNReal ENNReal in
theorem OMA.solution : type_of% @OMA.S_arxiv_2109_14504.main := by
  intro m n K N q CK CX hCK hCX hneg hsum hzero hscale htri
  have qneg : ∀ x, q (-x) = q x := by
    intro x
    rw [← neg_one_smul ℝ x, hscale]
    simp
  have hCKr : ‖(CK : ℝ)‖₊ = CK := by
    ext; simp
  constructor
  · rw [ENNReal.inv_mul_le_iff (by exact_mod_cast hCX.ne') ENNReal.coe_ne_top]
    unfold sectionRadius recoveryError
    refine iSup₂_le (fun x hx => ?_)
    rw [ENNReal.mul_iInf_of_ne (by exact_mod_cast hCX.ne') ENNReal.coe_ne_top]
    refine le_iInf (fun φ => ?_)
    set Sφ := ⨆ (y : V m) (_ : y ∈ K), (q (y - φ (N y)) : ℝ≥0∞)
    have hNx : N x = 0 := hx.2
    have ha : (q (x - φ 0) : ℝ≥0∞) ≤ Sφ := by
      have := le_iSup₂ (f := fun (y : V m) (_ : y ∈ K) => (q (y - φ (N y)) : ℝ≥0∞)) x hx.1
      simpa [hNx] using this
    have hb : (q (-x - φ 0) : ℝ≥0∞) ≤ Sφ := by
      have := le_iSup₂ (f := fun (y : V m) (_ : y ∈ K) => (q (y - φ (N y)) : ℝ≥0∞)) (-x)
        (hneg x hx.1)
      simpa [hNx, map_neg] using this
    have h2 : q ((2 : ℝ) • x) ≤ CX * (q (x - φ 0) + q (-x - φ 0)) := by
      have e : (2 : ℝ) • x = (x - φ 0) + -(-x - φ 0) := by
        rw [two_smul]; abel
      rw [e]
      calc _ ≤ CX * (q (x - φ 0) + q (-(-x - φ 0))) := htri _ _
        _ = _ := by rw [qneg]
    rw [hscale] at h2
    have h2' : ((‖(2 : ℝ)‖₊ * q x : ℝ≥0) : ℝ≥0∞) ≤ ((CX * (q (x - φ 0) + q (-x - φ 0)) : ℝ≥0) : ℝ≥0∞) := by
      exact_mod_cast h2
    have htwo : ‖(2 : ℝ)‖₊ = 2 := by ext; simp
    rw [htwo] at h2'
    push_cast at h2'
    have : 2 * (q x : ℝ≥0∞) ≤ 2 * ((CX : ℝ≥0∞) * Sφ) := by
      calc 2 * (q x : ℝ≥0∞) ≤ CX * ((q (x - φ 0) : ℝ≥0∞) + q (-x - φ 0)) := h2'
        _ ≤ CX * (Sφ + Sφ) := by gcongr
        _ = 2 * (CX * Sφ) := by rw [← two_mul]; ring
    exact (ENNReal.mul_le_mul_iff_right (by norm_num) (by norm_num)).1 this
  · classical
    let φ : V n → V m := fun y => if h : ∃ x' ∈ K, N x' = y then h.choose else 0
    unfold recoveryError sectionRadius
    refine (iInf_le _ φ).trans (iSup₂_le (fun x hx => ?_))
    have hex : ∃ x' ∈ K, N x' = N x := ⟨x, hx, rfl⟩
    have hφ : φ (N x) = hex.choose := dif_pos hex
    obtain ⟨hx'K, hx'N⟩ := hex.choose_spec
    rw [hφ]
    set x' := hex.choose
    obtain ⟨z, hzK, hz⟩ := hsum x hx (-x') (hneg x' hx'K)
    have hNz : N z = 0 := by
      have h1 : N (x + -x') = 0 := by rw [map_add, map_neg, hx'N, add_neg_cancel]
      rw [hz, map_smul] at h1
      exact (smul_eq_zero.1 h1).resolve_left (by
        have : (0 : ℝ) < CK := by exact_mod_cast (lt_of_lt_of_le (by norm_num) hCK)
        exact this.ne')
    have hq : q (x - x') = CK * q z := by
      rw [sub_eq_add_neg, hz, hscale, hCKr]
    have hzR : (q z : ℝ≥0∞) ≤ ⨆ (y : V m) (_ : y ∈ K ∩ (N.ker : Set (V m))), (q y : ℝ≥0∞) :=
      le_iSup₂ (f := fun (y : V m) (_ : y ∈ K ∩ (N.ker : Set (V m))) => (q y : ℝ≥0∞)) z
        ⟨hzK, hNz⟩
    rw [hq, ENNReal.coe_mul]
    gcongr
