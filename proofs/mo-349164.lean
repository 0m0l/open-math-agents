import OMAStatements.S_mo_349164

open OMA.S_mo_349164

namespace OMA.P_mo_349164

lemma comparison {X : Type*} [MetricSpace X] (cat : IsCATZero X)
    (a b m : X) (t : ℝ) (ht : 0 ≤ t) (ht' : t ≤ 1)
    (ha : dist a m = t * dist a b)
    (hb : dist m b = (1-t) * dist a b) (v : X) :
    dist v m ^ 2 ≤ (1-t) * dist v a ^ 2 + t * dist v b ^ 2 -
      t * (1-t) * dist a b ^ 2 := by
  obtain ⟨m', _, _, H⟩ := cat a b t ht ht'
  have h := H m
  rw [dist_comm m a, ha, hb] at h
  have hz : dist m m' ^ 2 ≤ 0 := by
    calc
      dist m m' ^ 2 ≤ _ := h
      _ = 0 := by ring
  have he : m = m' := dist_eq_zero.mp (by nlinarith [dist_nonneg (x := m) (y := m')])
  rw [he]
  exact H v

lemma projection {X : Type*} [MetricSpace X] (cat : IsCATZero X)
    (e : EuclideanSpace ℝ (Fin 2) → X) (he : Isometry e)
    (v : X) (p : EuclideanSpace ℝ (Fin 2))
    (hp : ∀ q, dist v (e p) ≤ dist v (e q)) (q : EuclideanSpace ℝ (Fin 2)) :
    dist v (e p) ^ 2 + dist (e p) (e q) ^ 2 ≤ dist v (e q) ^ 2 := by
  let c := dist (e p) (e q) ^ 2
  have hc : 0 ≤ c := sq_nonneg _
  change dist v (e p) ^ 2 + c ≤ _
  apply le_of_forall_pos_lt_add
  intro ε hε
  let t := ε / (ε+c+1)
  have hd : 0 < ε+c+1 := by linarith
  have ht : 0 < t := div_pos hε hd
  have ht' : t ≤ 1 := (div_le_iff₀ hd).2 (by linarith)
  have htc : t * c < ε := by
    dsimp [t]
    rw [div_mul_eq_mul_div, div_lt_iff₀ hd]
    nlinarith
  let m := (1-t) • p + t • q
  have ha : dist (e p) (e m) = t * dist (e p) (e q) := by
    simp only [he.dist_eq, dist_eq_norm]
    have h : p - m = t • (p-q) := by
      dsimp [m]
      module
    rw [h, norm_smul, Real.norm_eq_abs, abs_of_pos ht]
  have hb : dist (e m) (e q) = (1-t) * dist (e p) (e q) := by
    simp only [he.dist_eq, dist_eq_norm]
    have h : m - q = (1-t) • (p-q) := by
      dsimp [m]
      module
    rw [h, norm_smul, Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr ht')]
  have hh := comparison cat (e p) (e q) (e m) t ht.le ht' ha hb v
  have hh' := (pow_le_pow_left₀ dist_nonneg (hp m) 2).trans hh
  change dist v (e p) ^ 2 ≤ (1-t) * dist v (e p) ^ 2 +
    t * dist v (e q) ^ 2 - t * (1-t) * c at hh'
  have H : 0 ≤ t * (dist v (e q) ^ 2 - dist v (e p) ^ 2 - (1-t)*c) := by
    linarith only [hh']
  have H' := nonneg_of_mul_nonneg_right H ht
  linarith [htc]

end OMA.P_mo_349164

open OMA.P_mo_349164

theorem OMA.solution : type_of% @OMA.S_mo_349164.main := by
  intro D X _ _ o C cat e he ho v p hp h
  have hproj := projection cat e he v p hp
  have hzero := hproj 0
  rw [ho] at hzero
  let r := dist (e p) o
  have hr : 0 ≤ r := dist_nonneg
  obtain ⟨a, ha⟩ := C.covers v
  obtain ⟨b, hb⟩ := C.covers (e ((2 : ℝ) • p))
  have hrnorm : r = ‖p‖ := by
    dsimp [r]
    rw [← ho, he.dist_eq, dist_zero_right]
  have h2 : dist (e ((2 : ℝ) • p)) o = 2 * r := by
    rw [← ho, he.dist_eq, dist_zero_right, hrnorm, norm_smul]
    norm_num
  rw [h2] at hb
  have hbp : C.point b r = e p := by
    have hrad := C.radius b r hr
    have hbb := C.cosineLaw b b r (2*r) hr (by positivity)
    simp [min_eq_right Real.pi_pos.le] at hbb
    have hdist : dist (C.point b r) (e ((2 : ℝ) • p)) = r := by
      rw [← hb]
      have hn : 0 ≤ dist (C.point b r) (C.point b (2*r)) := dist_nonneg
      nlinarith [sq_nonneg (dist (C.point b r) (C.point b (2*r)) - r)]
    have h1 : dist o (e p) = (1/2 : ℝ) * dist o (e ((2 : ℝ) • p)) := by
      rw [dist_comm o (e p), dist_comm o (e ((2 : ℝ) • p)), h2]
      change r = _
      ring
    have h2' : dist (e p) (e ((2 : ℝ) • p)) = (1-(1/2 : ℝ))*dist o (e ((2 : ℝ) • p)) := by
      rw [he.dist_eq, dist_eq_norm, dist_comm o (e ((2 : ℝ) • p)), h2, hrnorm]
      have H : p - (2 : ℝ) • p = (-1 : ℝ) • p := by module
      rw [H, norm_smul]
      norm_num <;> ring
    have hh := comparison cat o (e ((2 : ℝ) • p)) (e p) (1/2) (by norm_num)
      (by norm_num) h1 h2' (C.point b r)
    rw [hrad, hdist, dist_comm o (e ((2 : ℝ) • p)), h2] at hh
    exact dist_eq_zero.mp (by nlinarith [dist_nonneg (x := C.point b r) (y := e p)])
  have hcos1 := C.cosineLaw a b (dist v o) r dist_nonneg hr
  rw [ha, hbp] at hcos1
  have hcos2 := C.cosineLaw a b (dist v o) (2*r) dist_nonneg (by positivity)
  rw [ha, hb] at hcos2
  have hdouble := hproj ((2 : ℝ) • p)
  have hdist : dist (e p) (e ((2 : ℝ) • p)) = r := by
    rw [he.dist_eq, dist_eq_norm, hrnorm]
    have H : p - (2 : ℝ) • p = (-1 : ℝ) • p := by module
    rw [H, norm_smul]
    norm_num
  rw [hdist] at hdouble
  change dist v (e p) ^ 2 + r^2 ≤ dist v o ^ 2 at hzero
  have heq : dist v o ^ 2 = dist v (e p) ^ 2 + r^2 := by
    linarith only [hzero, hdouble, hcos1, hcos2]
  have hh := hproj h
  unfold coneInner
  rw [dist_comm (e h) v, dist_comm (e h) (e p)]
  change (dist (e h) o ^ 2 + dist v o ^ 2 - dist v (e h) ^ 2)/2 ≤
    (dist (e h) o ^ 2 + r^2 - dist (e p) (e h) ^ 2)/2
  linarith only [heq, hh]
