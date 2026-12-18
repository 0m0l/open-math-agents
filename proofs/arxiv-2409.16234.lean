import OMAStatements.S_arxiv_2409_16234

open Set Filter Topology Polynomial OMA.S_arxiv_2409_16234

namespace OMA.P_arxiv_2409_16234

lemma form_admissible {r : Kinetics} (hr : r.Positive) : r.form.Admissible := by
  rcases r with ⟨K1, K2, K3, K4, k3, k6, k9, k12⟩
  rcases hr with ⟨hK1, hK2, hK3, hK4, hk3, hk6, hk9, hk12⟩
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    dsimp [Kinetics.form] <;> positivity

lemma paper_eq_full (r : Kinetics) {u v w : ℝ} (hv : v ≠ 0) :
    r.paper u v w = r.form.full u v w := by
  rcases r with ⟨K1, K2, K3, K4, k3, k6, k9, k12⟩
  simp only [Kinetics.paper, Kinetics.form, Form.full, Form.face, Form.rest,
    Form.A, Form.B, Form.C0, eval_add, eval_mul, eval_pow, eval_C, eval_X]
  field_simp [hv]
  ring

lemma A_eval_eq (s : Form) (x : ℝ) :
    s.A.eval x = s.a * (s.a4 * x ^ 4 + s.a3 * x ^ 3 + s.a2 * x ^ 2) := by
  simp [Form.A]

lemma B_eval_eq (s : Form) (x : ℝ) :
    s.B.eval x = s.b4 * x ^ 4 + s.b3 * x ^ 3 + s.b2 * x ^ 2 + s.b1 * x + s.b0 := by
  simp [Form.B]

lemma C0_eval_eq (s : Form) (x : ℝ) :
    s.C0.eval x = s.c2 * x ^ 2 + s.c1 * x + s.c0 := by
  simp [Form.C0]

lemma D_eval_eq (s : Form) (x : ℝ) :
    s.D.eval x = (s.B.eval x) ^ 2 - 4 * s.A.eval x * s.C0.eval x := by
  simp [Form.D]

lemma D_natDegree_le (s : Form) : s.D.natDegree ≤ 8 := by
  unfold Form.D Form.B Form.A Form.C0
  compute_degree!

lemma D_coeff_eight {s : Form} (hb4 : 0 < s.b4) : s.D.coeff 8 = s.b4 ^ 2 := by
  have hB4 : s.B.coeff 4 = s.b4 := by
    simp [Form.B, coeff_X_pow]
  have hBdeg_le : s.B.natDegree ≤ 4 := by
    unfold Form.B; compute_degree!
  have hBdeg : s.B.natDegree = 4 :=
    le_antisymm hBdeg_le (le_natDegree_of_ne_zero (by rw [hB4]; exact ne_of_gt hb4))
  have hACdeg : (4 * s.A * s.C0).natDegree ≤ 6 := by
    unfold Form.A Form.C0; compute_degree!
  have hAC8 : (4 * s.A * s.C0).coeff 8 = 0 :=
    coeff_eq_zero_of_natDegree_lt (by omega)
  have hB2deg : (s.B ^ 2).natDegree = 8 := by
    rw [natDegree_pow, hBdeg]
  have hB2 : (s.B ^ 2).coeff 8 = s.b4 ^ 2 := by
    rw [← hB2deg, coeff_natDegree, leadingCoeff_pow, leadingCoeff, hBdeg, hB4]
  rw [Form.D, coeff_sub, hAC8, sub_zero, hB2]

lemma D_deriv_ne_zero {s : Form} (hs : s.Admissible) : s.D.derivative ≠ 0 := by
  intro h
  have h7 : s.D.derivative.coeff 7 = 0 := by rw [h, coeff_zero]
  have hb4 : 0 < s.b4 := hs.2.2.2.2.1
  rw [coeff_derivative, show (7 : ℕ) + 1 = 8 by rfl, D_coeff_eight hb4] at h7
  have : (0 : ℝ) < s.b4 ^ 2 * ((7 : ℕ) + 1 : ℝ) := by positivity
  linarith

lemma D_deriv_roots_card_le {s : Form} : s.D.derivative.roots.card ≤ 7 := by
  have h1 : s.D.derivative.roots.card ≤ s.D.derivative.natDegree := card_roots' _
  have h2 : s.D.derivative.natDegree ≤ s.D.natDegree - 1 := natDegree_derivative_le _
  have h3 : s.D.natDegree ≤ 8 := D_natDegree_le s
  omega

lemma exists_neg_of_a_neg {s : Form} (hs : s.Admissible) (ha : s.a < 0) :
    ∃ u v w : ℝ, 0 < u ∧ 0 < v ∧ 0 < w ∧ s.full u v w < 0 := by
  rcases hs with ⟨ha2, ha3, ha4, _, _, _, _, _, _, _, _, _⟩
  set A1 : ℝ := s.A.eval 1
  set B1 : ℝ := s.B.eval 1 + s.a * (s.e3 + s.e2)
  set C1 : ℝ := s.C0.eval 1 + s.f2 + s.f1
  have hA1 : A1 < 0 := by
    have : A1 = s.a * (s.a4 + s.a3 + s.a2) := by
      dsimp [A1]; rw [A_eval_eq]; ring
    nlinarith
  set w : ℝ := max 1 ((|B1| + |C1| + 1) / (-A1))
  have hw1 : 1 ≤ w := le_max_left _ _
  have hw0 : 0 < w := by linarith
  have hw2 : (|B1| + |C1| + 1) / (-A1) ≤ w := le_max_right _ _
  have hAw : |B1| + |C1| + 1 ≤ (-A1) * w := by
    have hpos : 0 < -A1 := by linarith
    rwa [div_le_iff₀ hpos, mul_comm] at hw2
  refine ⟨1, 1, w, zero_lt_one, zero_lt_one, hw0, ?_⟩
  have hfull : s.full 1 1 w = A1 * w ^ 2 + B1 * w + C1 := by
    simp only [Form.full, Form.face, Form.rest, div_one, one_pow, one_mul]
    dsimp [A1, B1, C1]
    ring
  rw [hfull]
  have hB1 : B1 ≤ |B1| := le_abs_self B1
  have hC1 : C1 ≤ |C1| := le_abs_self C1
  have hC1w : |C1| ≤ |C1| * w := by nlinarith [abs_nonneg C1]
  nlinarith

lemma exists_neg_of_face_neg {s : Form} {x z : ℝ} (hx : 0 < x) (hz : 0 < z)
    (hface : s.face x z < 0) :
    ∃ u v w : ℝ, 0 < u ∧ 0 < v ∧ 0 < w ∧ s.full u v w < 0 := by
  set R : ℝ := |s.rest x z| + 1
  have hR : 0 < R := by positivity
  have hfn : 0 < -s.face x z := by linarith
  set h : ℝ := (-s.face x z) / (2 * R)
  have hh : 0 < h := by positivity
  refine ⟨h * x, h, z, mul_pos hh hx, hh, hz, ?_⟩
  rw [Form.full, mul_div_cancel_left₀ _ (ne_of_gt hh)]
  have hrest : s.rest x z ≤ R := by
    have := le_abs_self (s.rest x z)
    linarith
  have hsum : s.face x z + h * s.rest x z < 0 := by
    have hmul : h * s.rest x z ≤ h * R := mul_le_mul_of_nonneg_left hrest (le_of_lt hh)
    have hval : h * R = (-s.face x z) / 2 := by
      dsimp [h]
      field_simp [ne_of_gt hR]
    linarith
  exact mul_neg_of_pos_of_neg (pow_pos hh 4) hsum

lemma exists_face_neg_of_B_neg_D_pos {s : Form} (hs : s.Admissible) (ha : 0 ≤ s.a)
    {x : ℝ} (hx : 0 < x) (hB : s.B.eval x < 0) (hD : 0 < s.D.eval x) :
    ∃ z : ℝ, 0 < z ∧ s.face x z < 0 := by
  rcases hs with ⟨ha2, ha3, ha4, _, _, _, _, _, _, _, _, _⟩
  by_cases ha0 : s.a = 0
  · have hA0 : s.A.eval x = 0 := by rw [A_eval_eq, ha0, zero_mul]
    have hBn : 0 < -s.B.eval x := by linarith
    set z : ℝ := (|s.C0.eval x| + 1) / (-s.B.eval x)
    have hz : 0 < z := by positivity
    refine ⟨z, hz, ?_⟩
    rw [Form.face, hA0, zero_mul, zero_add]
    have hBz : s.B.eval x * z = -(|s.C0.eval x| + 1) := by
      dsimp [z]
      have hne : s.B.eval x ≠ 0 := ne_of_lt hB
      field_simp [hne]
    have := le_abs_self (s.C0.eval x)
    linarith
  · have hapos : 0 < s.a := lt_of_le_of_ne ha (Ne.symm ha0)
    have hApos : 0 < s.A.eval x := by
      rw [A_eval_eq]
      positivity
    have hBn : 0 < -s.B.eval x := by linarith
    set z : ℝ := (-s.B.eval x) / (2 * s.A.eval x)
    have hz : 0 < z := by positivity
    refine ⟨z, hz, ?_⟩
    rw [Form.face]
    have hD' : (s.B.eval x) ^ 2 - 4 * s.A.eval x * s.C0.eval x > 0 := by
      rwa [← D_eval_eq]
    have hval : s.A.eval x * z ^ 2 + s.B.eval x * z + s.C0.eval x =
        -((s.B.eval x) ^ 2 - 4 * s.A.eval x * s.C0.eval x) / (4 * s.A.eval x) := by
      dsimp [z]
      have hne : s.A.eval x ≠ 0 := ne_of_gt hApos
      field_simp [hne]
      ring
    rw [hval]
    exact div_neg_of_neg_of_pos (by linarith) (by positivity)

lemma exists_crit_of_full_neg {s : Form} (hs : s.Admissible) (ha : 0 ≤ s.a)
    {u v w : ℝ} (hu : 0 < u) (hv : 0 < v) (hw : 0 < w) (hfull : s.full u v w < 0) :
    ∃ x ∈ s.D.derivative.roots, 0 < x ∧ s.B.eval x < 0 ∧ 0 < s.D.eval x := by
  have hAd := hs
  rcases hs with ⟨ha2, ha3, ha4, hb0, hb4, hc0, hc1, hc2, he2, he3, hf1, hf2⟩
  set x0 : ℝ := u / v
  have hx0 : 0 < x0 := div_pos hu hv
  have hrest_nonneg : 0 ≤ s.rest x0 w := by
    rw [Form.rest]
    positivity
  have hface_neg : s.face x0 w < 0 := by
    rw [Form.full] at hfull
    have hv4 : 0 < v ^ 4 := pow_pos hv 4
    have hsum : s.face x0 w + v * s.rest x0 w < 0 := by
      by_contra h
      push_neg at h
      have : 0 ≤ v ^ 4 * (s.face x0 w + v * s.rest x0 w) := mul_nonneg (le_of_lt hv4) h
      linarith
    nlinarith
  have hA0_nonneg : 0 ≤ s.A.eval x0 := by
    rw [A_eval_eq]; positivity
  have hC0_pos : 0 < s.C0.eval x0 := by
    rw [C0_eval_eq]; positivity
  have hB0_neg : s.B.eval x0 < 0 := by
    rw [Form.face] at hface_neg
    have : s.B.eval x0 * w < 0 := by nlinarith
    nlinarith
  have hD0_pos : 0 < s.D.eval x0 := by
    rw [D_eval_eq]
    rw [Form.face] at hface_neg
    by_cases hA0 : s.A.eval x0 = 0
    · rw [hA0]; nlinarith
    · have hA0p : 0 < s.A.eval x0 := lt_of_le_of_ne hA0_nonneg (Ne.symm hA0)
      have hsq : 0 ≤ (2 * s.A.eval x0 * w + s.B.eval x0) ^ 2 := sq_nonneg _
      nlinarith
  have hexM : ∃ M : ℝ, x0 ≤ M ∧ 0 < s.B.eval M := by
    let M0 : ℝ := max (max x0 1) ((|s.b3| + |s.b2| + |s.b1| + |s.b0| + 1) / s.b4)
    refine ⟨M0, le_trans (le_max_left _ _) (le_max_left _ _), ?_⟩
    have hM1 : 1 ≤ M0 := le_trans (le_max_right _ _) (le_max_left _ _)
    have hM0 : 0 < M0 := by linarith
    have hM2 : (|s.b3| + |s.b2| + |s.b1| + |s.b0| + 1) / s.b4 ≤ M0 := le_max_right _ _
    have hb4M : |s.b3| + |s.b2| + |s.b1| + |s.b0| + 1 ≤ s.b4 * M0 := by
      rwa [div_le_iff₀ hb4, mul_comm] at hM2
    rw [B_eval_eq]
    have hM3pos : 0 < M0 ^ 3 := pow_pos hM0 3
    have hM2_le : M0 ^ 2 ≤ M0 ^ 3 := by
      calc M0 ^ 2 = M0 ^ 2 * 1 := by ring
        _ ≤ M0 ^ 2 * M0 := mul_le_mul_of_nonneg_left hM1 (sq_nonneg M0)
        _ = M0 ^ 3 := by ring
    have hM1_le : M0 ≤ M0 ^ 3 := by
      calc M0 = M0 * 1 := by ring
        _ ≤ M0 * M0 := mul_le_mul_of_nonneg_left hM1 (le_of_lt hM0)
        _ = M0 ^ 2 := by ring
        _ ≤ M0 ^ 3 := hM2_le
    have h1_le : (1 : ℝ) ≤ M0 ^ 3 := le_trans hM1 hM1_le
    have h3 : -|s.b3| * M0 ^ 3 ≤ s.b3 * M0 ^ 3 :=
      mul_le_mul_of_nonneg_right (neg_abs_le s.b3) (le_of_lt hM3pos)
    have h2 : -|s.b2| * M0 ^ 3 ≤ s.b2 * M0 ^ 2 := by
      calc -|s.b2| * M0 ^ 3 ≤ -|s.b2| * M0 ^ 2 := by
             have := mul_le_mul_of_nonneg_left hM2_le (abs_nonneg s.b2); linarith
        _ ≤ s.b2 * M0 ^ 2 := mul_le_mul_of_nonneg_right (neg_abs_le s.b2) (sq_nonneg M0)
    have h1 : -|s.b1| * M0 ^ 3 ≤ s.b1 * M0 := by
      calc -|s.b1| * M0 ^ 3 ≤ -|s.b1| * M0 := by
             have := mul_le_mul_of_nonneg_left hM1_le (abs_nonneg s.b1); linarith
        _ ≤ s.b1 * M0 := mul_le_mul_of_nonneg_right (neg_abs_le s.b1) (le_of_lt hM0)
    have h0 : -|s.b0| * M0 ^ 3 ≤ s.b0 := by
      calc -|s.b0| * M0 ^ 3 ≤ -|s.b0| * 1 := by
             have := mul_le_mul_of_nonneg_left h1_le (abs_nonneg s.b0); linarith
        _ ≤ s.b0 := by linarith [neg_abs_le s.b0]
    have hlead : (|s.b3| + |s.b2| + |s.b1| + |s.b0| + 1) * M0 ^ 3 ≤ s.b4 * M0 ^ 4 := by
      have : s.b4 * M0 ^ 4 = (s.b4 * M0) * M0 ^ 3 := by ring
      rw [this]
      exact mul_le_mul_of_nonneg_right hb4M (le_of_lt hM3pos)
    linarith
  obtain ⟨M, hMx0, hBM⟩ := hexM
  set S : Set ℝ := Set.Icc 0 M ∩ {x : ℝ | s.B.eval x ≤ 0}
  have hS_compact : IsCompact S :=
    isCompact_Icc.inter_right (isClosed_le s.B.continuous continuous_const)
  have hx0_mem : x0 ∈ S := ⟨⟨le_of_lt hx0, hMx0⟩, le_of_lt hB0_neg⟩
  obtain ⟨x, hxS, hxMax⟩ := hS_compact.exists_isMaxOn ⟨x0, hx0_mem⟩ s.D.continuous.continuousOn
  have hDx_pos : 0 < s.D.eval x := lt_of_lt_of_le hD0_pos (hxMax hx0_mem)
  have hx_ge : 0 ≤ x := hxS.1.1
  have hx_le : x ≤ M := hxS.1.2
  have hBx_le : s.B.eval x ≤ 0 := hxS.2
  have hBx_ne : s.B.eval x ≠ 0 := by
    intro hBx0
    have hx_ne0 : x ≠ 0 := by
      intro h0
      rw [h0, B_eval_eq] at hBx0
      norm_num at hBx0
      linarith
    have hx_pos : 0 < x := lt_of_le_of_ne hx_ge (Ne.symm hx_ne0)
    have hAx : 0 ≤ s.A.eval x := by rw [A_eval_eq]; positivity
    have hCx : 0 < s.C0.eval x := by rw [C0_eval_eq]; positivity
    rw [D_eval_eq, hBx0] at hDx_pos
    nlinarith
  have hBx_neg : s.B.eval x < 0 := lt_of_le_of_ne hBx_le hBx_ne
  have hx_pos : 0 < x := by
    by_contra h
    have h0 : x = 0 := le_antisymm (not_lt.mp h) hx_ge
    rw [h0, B_eval_eq] at hBx_neg
    norm_num at hBx_neg
    linarith
  have hx_lt_M : x < M := by
    by_contra h
    have hEq : x = M := le_antisymm hx_le (not_lt.mp h)
    rw [hEq] at hBx_neg
    linarith
  set U : Set ℝ := Set.Ioo 0 M ∩ {y : ℝ | s.B.eval y < 0}
  have hU_open : IsOpen U := isOpen_Ioo.inter (isOpen_lt s.B.continuous continuous_const)
  have hxU : x ∈ U := ⟨⟨hx_pos, hx_lt_M⟩, hBx_neg⟩
  have hUS : U ⊆ S := fun y hy => ⟨⟨le_of_lt hy.1.1, le_of_lt hy.1.2⟩, show s.B.eval y ≤ 0 from le_of_lt hy.2⟩
  have hS_nhds : S ∈ 𝓝 x := Filter.mem_of_superset (hU_open.mem_nhds hxU) hUS
  have hloc : IsLocalMax (fun y => s.D.eval y) x := hxMax.isLocalMax hS_nhds
  have hderiv0 : deriv (fun y => s.D.eval y) x = 0 := hloc.deriv_eq_zero
  have heval0 : s.D.derivative.eval x = 0 := by
    rw [← (s.D.hasDerivAt x).deriv]
    exact hderiv0
  have hx_root : x ∈ s.D.derivative.roots :=
    (mem_roots (D_deriv_ne_zero hAd)).mpr heval0
  exact ⟨x, hx_root, hx_pos, hBx_neg, hDx_pos⟩

end OMA.P_arxiv_2409_16234

theorem OMA.solution : type_of% @OMA.S_arxiv_2409_16234.main := by
  intro r hr
  have hs : r.form.Admissible := OMA.P_arxiv_2409_16234.form_admissible hr
  refine ⟨?_, OMA.P_arxiv_2409_16234.D_deriv_roots_card_le⟩
  constructor
  · rintro ⟨u, v, w, hu, hv, hw, hpaper⟩
    rw [OMA.P_arxiv_2409_16234.paper_eq_full r (ne_of_gt hv)] at hpaper
    by_cases ha : r.form.a < 0
    · exact Or.inl ha
    · exact Or.inr (OMA.P_arxiv_2409_16234.exists_crit_of_full_neg hs (not_lt.mp ha) hu hv hw hpaper)
  · rintro (ha | ⟨x, _, hx, hB, hD⟩)
    · obtain ⟨u, v, w, hu, hv, hw, hfull⟩ :=
        OMA.P_arxiv_2409_16234.exists_neg_of_a_neg hs ha
      exact ⟨u, v, w, hu, hv, hw, by rwa [OMA.P_arxiv_2409_16234.paper_eq_full r (ne_of_gt hv)]⟩
    · by_cases ha : r.form.a < 0
      · obtain ⟨u, v, w, hu, hv, hw, hfull⟩ :=
          OMA.P_arxiv_2409_16234.exists_neg_of_a_neg hs ha
        exact ⟨u, v, w, hu, hv, hw, by rwa [OMA.P_arxiv_2409_16234.paper_eq_full r (ne_of_gt hv)]⟩
      · obtain ⟨z, hz, hface⟩ :=
          OMA.P_arxiv_2409_16234.exists_face_neg_of_B_neg_D_pos hs (not_lt.mp ha) hx hB hD
        obtain ⟨u, v, w, hu, hv, hw, hfull⟩ :=
          OMA.P_arxiv_2409_16234.exists_neg_of_face_neg hx hz hface
        exact ⟨u, v, w, hu, hv, hw, by rwa [OMA.P_arxiv_2409_16234.paper_eq_full r (ne_of_gt hv)]⟩
