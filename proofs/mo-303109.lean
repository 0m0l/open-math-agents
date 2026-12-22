import OMAStatements.S_mo_303109

private lemma sum_sq_pos {n : ℕ} {v : Fin n → ℝ} (hv : v ≠ 0) :
    0 < ∑ i : Fin n, v i * v i := by
  have hnonneg : ∀ i : Fin n, 0 ≤ v i * v i := fun i => mul_self_nonneg (v i)
  rcases Function.ne_iff.mp hv with ⟨i₀, hi₀⟩
  refine Finset.sum_pos' (fun i _ => hnonneg i) ⟨i₀, Finset.mem_univ i₀, ?_⟩
  exact mul_self_pos.mpr hi₀

private lemma conj1
    (n : ℕ) (U : Set (Fin n → ℝ))
    (A : (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ)
    (_hU : IsOpen U)
    (hA : ContinuousOn A U)
    (hpos : ∀ x ∈ U, ∀ v : Fin n → ℝ, v ≠ 0 →
      0 < ∑ i : Fin n, v i * ((A x).mulVec v) i)
    (K : Set (Fin n → ℝ)) (hKU : K ⊆ U) (hK : IsCompact K) :
    ∃ c C : ℝ,
      0 < c ∧ c ≤ C ∧
        ∀ x ∈ K, ∀ v : Fin n → ℝ,
          c * (∑ i : Fin n, v i * v i) ≤
            ∑ i : Fin n, v i * ((A x).mulVec v) i ∧
          (∑ i : Fin n, v i * ((A x).mulVec v) i) ≤
            C * (∑ i : Fin n, v i * v i) := by
  by_cases hn : n = 0
  · subst hn
    refine ⟨1, 1, one_pos, le_rfl, fun _ _ v => by simp⟩
  by_cases hKne : K.Nonempty
  · have hn0 : 0 < n := Nat.pos_of_ne_zero hn
    let S : Set (Fin n → ℝ) := {v | ∑ i : Fin n, v i * v i = 1}
    have hS_closed : IsClosed S := by
      refine isClosed_eq ?_ continuous_const
      exact continuous_finset_sum _ fun i _ => (continuous_apply i).mul (continuous_apply i)
    have hS_bdd : Bornology.IsBounded S := by
      rw [Metric.isBounded_iff_subset_closedBall (0 : Fin n → ℝ)]
      refine ⟨1, fun v hv => ?_⟩
      rw [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg zero_le_one]
      intro i
      have hi : v i * v i ≤ ∑ j : Fin n, v j * v j :=
        Finset.single_le_sum (fun j _ => mul_self_nonneg (v j)) (Finset.mem_univ i)
      rw [hv] at hi
      rw [Real.norm_eq_abs, ← sq_le_one_iff_abs_le_one]
      simpa [sq] using hi
    have hS_compact : IsCompact S :=
      Metric.isCompact_of_isClosed_isBounded hS_closed hS_bdd
    have hS_ne : S.Nonempty := by
      let e : Fin n → ℝ := Pi.single ⟨0, hn0⟩ 1
      refine ⟨e, ?_⟩
      simp only [S, Set.mem_setOf_eq, e]
      rw [Finset.sum_eq_single ⟨0, hn0⟩]
      · simp
      · intro i _ hi
        simp [Pi.single_eq_of_ne hi]
      · intro h
        exact absurd (Finset.mem_univ _) h
    let q : (Fin n → ℝ) × (Fin n → ℝ) → ℝ :=
      fun p => ∑ i : Fin n, p.2 i * ((A p.1).mulVec p.2) i
    have hq_cont : ContinuousOn q (K ×ˢ S) := by
      refine continuousOn_finset_sum _ fun i _ => ?_
      refine (continuous_apply i |>.comp continuous_snd).continuousOn.mul ?_
      simp only [Matrix.mulVec, dotProduct]
      refine continuousOn_finset_sum _ fun j _ => ?_
      have hAij : ContinuousOn (fun p : (Fin n → ℝ) × (Fin n → ℝ) => A p.1 i j) (K ×ˢ S) := by
        have hcomp : Continuous (fun M : Matrix (Fin n) (Fin n) ℝ => M i j) :=
          (continuous_apply j : Continuous fun r : Fin n → ℝ => r j).comp
            (continuous_apply i : Continuous fun M : Matrix (Fin n) (Fin n) ℝ => M i)
        have h1 : ContinuousOn (fun x => A x i j) K :=
          hcomp.comp_continuousOn (hA.mono hKU)
        exact h1.comp continuous_fst.continuousOn (fun _ hp => hp.1)
      exact hAij.mul (continuous_apply j |>.comp continuous_snd).continuousOn
    have hKS_compact : IsCompact (K ×ˢ S) := hK.prod hS_compact
    have hKS_ne : (K ×ˢ S).Nonempty := hKne.prod hS_ne
    obtain ⟨pmin, hpmin_mem, hpmin_min⟩ := hKS_compact.exists_isMinOn hKS_ne hq_cont
    obtain ⟨pmax, hpmax_mem, hpmax_max⟩ := hKS_compact.exists_isMaxOn hKS_ne hq_cont
    have hpmin_v_ne : pmin.2 ≠ 0 := by
      intro h0
      have := hpmin_mem.2
      simp [S, h0] at this
    have hc_pos : 0 < q pmin := hpos pmin.1 (hKU hpmin_mem.1) pmin.2 hpmin_v_ne
    have hcC : q pmin ≤ q pmax := hpmin_min hpmax_mem
    refine ⟨q pmin, q pmax, hc_pos, hcC, fun x hx v => ?_⟩
    by_cases hv0 : v = 0
    · subst hv0
      simp
    · set r : ℝ := Real.sqrt (∑ i : Fin n, v i * v i)
      have hr_pos : 0 < r := Real.sqrt_pos.mpr (sum_sq_pos hv0)
      have hr_sq : r * r = ∑ i : Fin n, v i * v i :=
        Real.mul_self_sqrt (sum_sq_pos hv0).le
      let w : Fin n → ℝ := r⁻¹ • v
      have hwS : w ∈ S := by
        simp only [S, Set.mem_setOf_eq, w, Pi.smul_apply, smul_eq_mul]
        calc ∑ i : Fin n, (r⁻¹ * v i) * (r⁻¹ * v i)
            = r⁻¹ * r⁻¹ * ∑ i : Fin n, v i * v i := by
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun i _ => by ring
          _ = r⁻¹ * r⁻¹ * (r * r) := by rw [hr_sq]
          _ = 1 := by field_simp [hr_pos.ne']
      have hw_q : q (x, v) = (r * r) * q (x, w) := by
        simp only [q, w, Pi.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct]
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        simp only [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        have hr0 : r ≠ 0 := hr_pos.ne'
        field_simp [hr0]
      have hmin_w : q pmin ≤ q (x, w) := hpmin_min ⟨hx, hwS⟩
      have hmax_w : q (x, w) ≤ q pmax := hpmax_max ⟨hx, hwS⟩
      have hrr_nonneg : 0 ≤ r * r := mul_self_nonneg r
      constructor
      · change q pmin * (∑ i : Fin n, v i * v i) ≤ q (x, v)
        rw [← hr_sq, hw_q, mul_comm (q pmin) (r * r)]
        exact mul_le_mul_of_nonneg_left hmin_w hrr_nonneg
      · change q (x, v) ≤ q pmax * (∑ i : Fin n, v i * v i)
        rw [← hr_sq, hw_q, mul_comm (q pmax) (r * r)]
        exact mul_le_mul_of_nonneg_left hmax_w hrr_nonneg
  · rw [Set.not_nonempty_iff_eq_empty] at hKne
    subst hKne
    exact ⟨1, 1, one_pos, le_rfl, fun _ hx => False.elim hx⟩

theorem OMA.solution : type_of% @OMA.S_mo_303109.main := by
  refine ⟨conj1, ?_, ?_, ?_⟩
  · intro n U A _hU _hA hK x hx v hv
    obtain ⟨c, _, hc, _, hbound⟩ := hK {x} (Set.singleton_subset_iff.mpr hx) isCompact_singleton
    have h1 := (hbound x rfl v).1
    have hsq : 0 < ∑ i : Fin n, v i * v i := sum_sq_pos hv
    exact lt_of_lt_of_le (mul_pos hc hsq) h1
  · intro n U A lam hU hA _hlam hlam_pos hlam_le K hKU hK
    refine conj1 n U A hU hA ?_ K hKU hK
    intro x hx v hv
    have hsq : 0 < ∑ i : Fin n, v i * v i := sum_sq_pos hv
    exact lt_of_lt_of_le (mul_pos (hlam_pos x hx) hsq) (hlam_le x hx v)
  · refine ⟨?_, ?_, ?_⟩
    · refine continuousOn_pi.mpr fun i => continuousOn_pi.mpr fun j => ?_
      by_cases hij : i = j
      · have hid : ContinuousOn (fun y : ℝ => y) (Set.Ioo (0 : ℝ) 1) := continuousOn_id
        simpa [Matrix.diagonal, hij] using hid
      · simpa [Matrix.diagonal, hij] using continuousOn_const
    · intro x hx v hv
      have hv0 : v 0 ≠ 0 := fun h => hv (funext fun i => by fin_cases i; exact h)
      simp only [Fin.sum_univ_one, Matrix.mulVec, dotProduct, Matrix.diagonal_apply_eq]
      exact mul_pos hx.1 (mul_self_pos.mpr hv0) |>.trans_le (le_of_eq (by ring))
    · rintro ⟨c, hc, hbound⟩
      let x : ℝ := min (c / 2) (1 / 2)
      have hx : x ∈ Set.Ioo (0 : ℝ) 1 := by
        refine ⟨lt_min (half_pos hc) (by norm_num), lt_of_le_of_lt (min_le_right _ _) (by norm_num)⟩
      have hxle : x ≤ c / 2 := min_le_left _ _
      have h1 := hbound x hx (fun _ => 1)
      simp only [Fin.sum_univ_one, Matrix.mulVec, dotProduct, Matrix.diagonal_apply_eq,
        mul_one, one_mul] at h1
      linarith
