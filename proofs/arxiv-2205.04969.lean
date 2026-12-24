import OMAStatements.S_arxiv_2205_04969

open OMA.S_arxiv_2205_04969 Set

theorem OMA.solution : type_of% @OMA.S_arxiv_2205_04969.main := by
  intro a b q ha hb hq
  have hq0 : 0 < q := by linarith
  have hq2 : 0 < q - 2 := by linarith
  have hd : 0 < q * b := mul_pos hq0 hb
  let c : ℝ := (2 * a / (q * b)) ^ (1 / (q - 2))
  let f : ℝ → ℝ := fun s => a * s ^ 2 - b * s ^ q
  have hx : 0 < 2 * a / (q * b) := by positivity
  have hc : 0 < c := Real.rpow_pos_of_pos hx _
  have hcp : c ^ (q - 2) = 2 * a / (q * b) := by
    dsimp [c]
    rw [← Real.rpow_mul hx.le]
    rw [show 1 / (q - 2) * (q - 2) = 1 by field_simp]
    exact Real.rpow_one _
  have hcp' : q * b * c ^ (q - 2) = 2 * a := by
    rw [hcp]
    field_simp
  have hder (t : ℝ) : HasDerivAt f (a * (2 * t ^ (2 - 1 : ℕ)) -
      b * (q * t ^ (q - 1))) t := by
    exact ((hasDerivAt_pow 2 t).const_mul a).sub
      ((Real.hasDerivAt_rpow_const (x := t) (p := q) (Or.inr (by linarith))).const_mul b)
  have hcont : Continuous f := continuous_iff_continuousAt.mpr fun t =>
    (hder t).continuousAt
  have hdf (t : ℝ) (ht : 0 < t) :
      deriv f t = t * (2 * a - q * b * t ^ (q - 2)) := by
    rw [(hder t).deriv]
    have he : t ^ (q - 1) = t ^ (q - 2) * t := by
      rw [show q - 1 = q - 2 + 1 by ring, Real.rpow_add ht, Real.rpow_one]
    rw [he]
    norm_num
    ring
  have hp (t : ℝ) (ht : 0 < t) (hlt : t < c) : 0 < deriv f t := by
    rw [hdf t ht]
    apply mul_pos ht
    have h := mul_lt_mul_of_pos_left (Real.rpow_lt_rpow ht.le hlt hq2) hd
    rw [hcp'] at h
    linarith
  have hn (t : ℝ) (hlt : c < t) : deriv f t < 0 := by
    have ht := hc.trans hlt
    rw [hdf t ht]
    apply mul_neg_of_pos_of_neg ht
    have h := mul_lt_mul_of_pos_left (Real.rpow_lt_rpow hc.le hlt hq2) hd
    rw [hcp'] at h
    linarith
  have hm : StrictMonoOn f (Ioc 0 c) :=
    strictMonoOn_of_deriv_pos (convex_Ioc _ _) hcont.continuousOn (by
      intro t ht
      rw [interior_Ioc] at ht
      exact hp t ht.1 ht.2)
  have hanti : StrictAntiOn f (Ici c) :=
    strictAntiOn_of_deriv_neg (convex_Ici _) hcont.continuousOn (by
      intro t ht
      rw [interior_Ici] at ht
      exact hn t ht)
  change (∀ t, 0 < t → t < c → 0 < deriv f t) ∧
    (∀ t, c < t → deriv f t < 0) ∧
    (∀ t, 0 < t → t ≠ c → f t < f c) ∧ _
  refine ⟨hp, hn, ?_, ?_⟩
  · intro t ht hne
    rcases lt_or_gt_of_ne hne with hl | hl
    · exact hm ⟨ht, hl.le⟩ ⟨hc, le_rfl⟩ hl
    · exact hanti (show c ∈ Ici c from Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr hl.le) hl
  · let e : ℝ := 2 / (q - 2)
    let u : ℝ := q / (q - 2)
    have heu : u = 1 + e := by
      dsimp [u, e]
      field_simp
      ring
    have hbase : 2 * a / (q * b) = (2 / q) * a / b := by
      field_simp
    have hpow (r : ℝ) : (2 * a / (q * b)) ^ r =
        (2 / q) ^ r * a ^ r / b ^ r := by
      rw [hbase, Real.div_rpow (by positivity) hb.le, Real.mul_rpow (by positivity) ha.le]
    have hc2 : c ^ 2 = (2 / q) ^ e * a ^ e / b ^ e := by
      dsimp [c, e]
      rw [← Real.rpow_two, ← Real.rpow_mul hx.le]
      rw [show 1 / (q - 2) * 2 = 2 / (q - 2) by ring]
      exact hpow _
    have hcq : c ^ q = (2 / q) ^ u * a ^ u / b ^ u := by
      dsimp [c, u]
      rw [← Real.rpow_mul hx.le]
      rw [show 1 / (q - 2) * q = q / (q - 2) by ring]
      exact hpow _
    have hau : a ^ u = a * a ^ e := by
      rw [heu, Real.rpow_add ha, Real.rpow_one]
    have hbu : b ^ u = b * b ^ e := by
      rw [heu, Real.rpow_add hb, Real.rpow_one]
    have hbe : (-2 : ℝ) / (q - 2) = -e := by dsimp [e]; ring
    change a * c ^ 2 - b * c ^ q =
      ((2 / q) ^ e - (2 / q) ^ u) * a ^ u * b ^ (-2 / (q - 2))
    rw [hc2, hcq, hbu, hau, hbe, Real.rpow_neg hb.le]
    have hbe0 : b ^ e ≠ 0 := (Real.rpow_pos_of_pos hb _).ne'
    field_simp
