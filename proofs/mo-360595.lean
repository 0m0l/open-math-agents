import OMAStatements.S_mo_360595

open OMA.S_mo_360595

namespace OMA.P_mo_360595

lemma scal (r : ℝ) (hr : 1 < r) (x y : ℝ) :
    |x + y| ^ r ≤ 2 ^ (r - 1) * (|x| ^ r + |y| ^ r) ∧
      (x ≠ y → |x + y| ^ r < 2 ^ (r - 1) * (|x| ^ r + |y| ^ r)) := by
  have h2 : (2:ℝ) ^ r = 2 * 2 ^ (r - 1) := by
    rw [Real.rpow_sub_one (by norm_num)]; field_simp
  have key : (|x| + |y|) ^ r = 2 ^ r * ((|x| + |y|) / 2) ^ r := by
    rw [← Real.mul_rpow (by norm_num) (by positivity)]; congr 1; ring
  have mono : |x + y| ^ r ≤ (|x| + |y|) ^ r :=
    Real.rpow_le_rpow (abs_nonneg _) (abs_add_le x y) (by linarith)
  have hx := Set.mem_Ici.2 (abs_nonneg x)
  have hy := Set.mem_Ici.2 (abs_nonneg y)
  have e1 : ((|x| + |y|) / 2) = (1/2 : ℝ) • |x| + (1/2 : ℝ) • |y| := by
    simp only [smul_eq_mul]; ring
  have conv : ((|x| + |y|) / 2) ^ r ≤ (|x| ^ r + |y| ^ r) / 2 := by
    have := (strictConvexOn_rpow hr).convexOn.2 hx hy (by norm_num : (0:ℝ) ≤ 1/2)
      (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)
    simp only [smul_eq_mul] at this
    rw [e1]; simp only [smul_eq_mul]; linarith
  have hpos : (0:ℝ) < 2 ^ r := by positivity
  refine ⟨?_, ?_⟩
  · calc |x + y| ^ r ≤ (|x| + |y|) ^ r := mono
      _ = 2 ^ r * ((|x| + |y|) / 2) ^ r := key
      _ ≤ 2 ^ r * ((|x| ^ r + |y| ^ r) / 2) := by gcongr
      _ = 2 ^ (r - 1) * (|x| ^ r + |y| ^ r) := by rw [h2]; ring
  · intro hne
    by_cases hxy : |x| = |y|
    · have hyx : x = -y := by
        rcases abs_eq_abs.1 hxy with h | h
        · exact absurd h hne
        · exact h
      have hy0 : y ≠ 0 := by
        intro h0; apply hne; rw [hyx, h0]; simp
      have : x + y = 0 := by rw [hyx]; ring
      rw [this, abs_zero, Real.zero_rpow (by linarith)]
      have : 0 < |y| ^ r := Real.rpow_pos_of_pos (abs_pos.2 hy0) r
      have : 0 ≤ |x| ^ r := Real.rpow_nonneg (abs_nonneg _) r
      have : (0:ℝ) < 2 ^ (r - 1) := by positivity
      positivity
    · have conv' : ((|x| + |y|) / 2) ^ r < (|x| ^ r + |y| ^ r) / 2 := by
        have := (strictConvexOn_rpow hr).2 hx hy hxy (by norm_num : (0:ℝ) < 1/2)
          (by norm_num : (0:ℝ) < 1/2) (by norm_num)
        simp only [smul_eq_mul] at this
        rw [e1]; simp only [smul_eq_mul]; linarith
      calc |x + y| ^ r ≤ (|x| + |y|) ^ r := mono
        _ = 2 ^ r * ((|x| + |y|) / 2) ^ r := key
        _ < 2 ^ r * ((|x| ^ r + |y| ^ r) / 2) := by gcongr
        _ = 2 ^ (r - 1) * (|x| ^ r + |y| ^ r) := by rw [h2]; ring

lemma lpkey {α : Type} {p : ENNReal} [Fact (1 ≤ p)] (hp1 : 1 < p) (hpt : p < ⊤)
    (u v : lp (fun _ : α => ℝ) p) (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) (huv : ‖u + v‖ = 2) :
    u = v := by
  have hr : 1 < p.toReal := by
    have := (ENNReal.toReal_lt_toReal ENNReal.one_ne_top hpt.ne).2 hp1
    simpa using this
  have hr0 : 0 < p.toReal := by linarith
  have eu := lp.norm_rpow_eq_tsum hr0 u
  have ev := lp.norm_rpow_eq_tsum hr0 v
  have euv := lp.norm_rpow_eq_tsum hr0 (u + v)
  rw [hu, Real.one_rpow] at eu
  rw [hv, Real.one_rpow] at ev
  rw [huv] at euv
  have su := (lp.memℓp u).summable hr0
  have sv := (lp.memℓp v).summable hr0
  have suv := (lp.memℓp (u + v)).summable hr0
  simp only [lp.coeFn_add, Pi.add_apply, Real.norm_eq_abs] at eu ev euv su sv suv
  have h2 : (2:ℝ) ^ p.toReal = 2 * 2 ^ (p.toReal - 1) := by
    rw [Real.rpow_sub_one (by norm_num)]; field_simp
  set r := p.toReal
  let g : α → ℝ := fun i => 2 ^ (r - 1) * (|u i| ^ r + |v i| ^ r) - |u i + v i| ^ r
  have gs : Summable g := ((su.add sv).mul_left _).sub suv
  have gnn : ∀ i, 0 ≤ g i := fun i => sub_nonneg.2 (scal r hr _ _).1
  have gsum : HasSum g 0 := by
    have := gs.hasSum
    convert this using 1
    rw [Summable.tsum_sub ((su.add sv).mul_left _) suv, tsum_mul_left,
      Summable.tsum_add su sv, ← eu, ← ev, ← euv, h2]
    ring
  have g0 := (hasSum_zero_iff_of_nonneg gnn).1 gsum
  apply lp.ext
  funext i
  by_contra hne
  have h1 := (scal r hr (u i) (v i)).2 hne
  have h3 := congrFun g0 i
  simp only [g, Pi.zero_apply] at h3
  linarith

structure T : Type where
  a : ℝ
  b : ℝ
  hb : 0 ≤ b
  hab : a * b = 0

lemma T.ext' {x y : T} (h1 : x.a = y.a) (h2 : x.b = y.b) : x = y := by
  cases x; cases y; cases h1; cases h2; rfl

noncomputable instance : MetricSpace T where
  dist x y := |x.a - y.a| + |x.b - y.b|
  dist_self x := by simp
  dist_comm x y := by
    show |x.a - y.a| + |x.b - y.b| = |y.a - x.a| + |y.b - x.b|
    rw [abs_sub_comm x.a, abs_sub_comm x.b]
  dist_triangle x y z := by
    show |x.a - z.a| + |x.b - z.b| ≤ (|x.a - y.a| + |x.b - y.b|) + (|y.a - z.a| + |y.b - z.b|)
    have := abs_sub_le x.a y.a z.a
    have := abs_sub_le x.b y.b z.b
    linarith
  eq_of_dist_eq_zero := by
    intro x y h
    change |x.a - y.a| + |x.b - y.b| = 0 at h
    have h1 := abs_nonneg (x.a - y.a)
    have h2 := abs_nonneg (x.b - y.b)
    apply T.ext'
    · have : |x.a - y.a| = 0 := by linarith
      linarith [abs_eq_zero.1 this]
    · have : |x.b - y.b| = 0 := by linarith
      linarith [abs_eq_zero.1 this]

lemma dist_def (x y : T) : dist x y = |x.a - y.a| + |x.b - y.b| := rfl

noncomputable def c1 (d1 s : ℝ) : ℝ := max 0 (min s d1)
noncomputable def c2 (d1 d2 s : ℝ) : ℝ := max 0 (min (s - d1) d2)

lemma c1_nn (d1 s : ℝ) : 0 ≤ c1 d1 s := le_max_left _ _
lemma c2_nn (d1 d2 s : ℝ) : 0 ≤ c2 d1 d2 s := le_max_left _ _
lemma c1_le (d1 s : ℝ) (h : 0 ≤ d1) : c1 d1 s ≤ d1 := max_le h (min_le_right _ _)
lemma c2_le (d1 d2 s : ℝ) (h : 0 ≤ d2) : c2 d1 d2 s ≤ d2 := max_le h (min_le_right _ _)
lemma c1_mono (d1 : ℝ) {s t : ℝ} (h : s ≤ t) : c1 d1 s ≤ c1 d1 t :=
  max_le_max le_rfl (min_le_min h le_rfl)
lemma c2_mono (d1 d2 : ℝ) {s t : ℝ} (h : s ≤ t) : c2 d1 d2 s ≤ c2 d1 d2 t :=
  max_le_max le_rfl (min_le_min (by linarith) le_rfl)
lemma c_sum (d1 d2 s : ℝ) (h1 : 0 ≤ d1) (h2 : 0 ≤ d2) (hs0 : 0 ≤ s) (hs : s ≤ d1 + d2) :
    c1 d1 s + c2 d1 d2 s = s := by
  unfold c1 c2
  rcases le_total s d1 with h | h
  · rw [min_eq_left h, max_eq_right hs0, min_eq_left (by linarith : s - d1 ≤ d2),
      max_eq_left (by linarith : s - d1 ≤ 0)]; ring
  · rw [min_eq_right h, max_eq_right h1, min_eq_left (by linarith : s - d1 ≤ d2),
      max_eq_right (by linarith : 0 ≤ s - d1)]; ring
lemma c2_pos (d1 d2 s : ℝ) (h1 : 0 ≤ d1) (h : 0 < c2 d1 d2 s) : c1 d1 s = d1 := by
  unfold c1 c2 at *
  have : d1 < s := by
    by_contra hc
    push Not at hc
    have : min (s - d1) d2 ≤ 0 := le_trans (min_le_left _ _) (by linarith)
    rw [max_eq_left this] at h
    exact lt_irrefl _ h
  rw [min_eq_right this.le, max_eq_right h1]
lemma c1_of_le {d1 s : ℝ} (h0 : 0 ≤ s) (h : s ≤ d1) : c1 d1 s = s := by
  unfold c1; rw [min_eq_left h, max_eq_right h0]
lemma c1_of_ge {d1 s : ℝ} (h0 : 0 ≤ d1) (h : d1 ≤ s) : c1 d1 s = d1 := by
  unfold c1; rw [min_eq_right h, max_eq_right h0]
lemma c2_of_le {d1 d2 s : ℝ} (h : s ≤ d1) (h2 : 0 ≤ d2) : c2 d1 d2 s = 0 := by
  unfold c2; rw [max_eq_left (le_trans (min_le_left _ _) (by linarith))]
lemma c2_of_mid {d1 d2 s : ℝ} (h : d1 ≤ s) (h2 : s - d1 ≤ d2) : c2 d1 d2 s = s - d1 := by
  unfold c2; rw [min_eq_left h2, max_eq_right (by linarith)]

noncomputable def sg (x y : T) : ℝ := if x.a ≤ y.a then 1 else -1

lemma sg_abs (x y : T) : |sg x y| = 1 := by
  unfold sg; split_ifs <;> simp

noncomputable def gam (x y : T) (h : y.b ≤ x.b) (s : ℝ) : T where
  a := x.a + sg x y * c2 (x.b - y.b) |x.a - y.a| s
  b := x.b - c1 (x.b - y.b) s
  hb := by have := c1_le (x.b - y.b) s (by linarith); linarith [y.hb]
  hab := by
    rcases (c2_nn (x.b - y.b) |x.a - y.a| s).eq_or_lt with h0 | hpos
    · rw [← h0, mul_zero, add_zero]
      rcases mul_eq_zero.1 x.hab with ha | hb
      · rw [ha, zero_mul]
      · have hd : x.b - y.b = 0 := by linarith [y.hb]
        rw [hd]
        have := c1_le 0 s le_rfl
        have := c1_nn 0 s
        have : c1 0 s = 0 := by linarith
        rw [this, hb]; ring
    · rw [c2_pos _ _ _ (by linarith) hpos]
      have : x.b - (x.b - y.b) = y.b := by ring
      rw [this]
      rcases y.hb.eq_or_lt with hyb | hyb
      · rw [← hyb]; ring
      · exfalso
        have ya : y.a = 0 := (mul_eq_zero.1 y.hab).resolve_right hyb.ne'
        have xa : x.a = 0 := (mul_eq_zero.1 x.hab).resolve_right (by linarith)
        have := c2_le (x.b - y.b) |x.a - y.a| s (abs_nonneg _)
        rw [xa, ya, sub_zero, abs_zero] at this hpos
        linarith

lemma dist_xy (x y : T) (h : y.b ≤ x.b) : dist x y = (x.b - y.b) + |x.a - y.a| := by
  rw [dist_def, abs_of_nonneg (by linarith : 0 ≤ x.b - y.b)]; ring

lemma gam_dist (x y : T) (h : y.b ≤ x.b) (s : ℝ) (hs : s ∈ Set.Icc (0:ℝ) (dist x y))
    (t : ℝ) (ht : t ∈ Set.Icc (0:ℝ) (dist x y)) : dist (gam x y h s) (gam x y h t) = |s - t| := by
  rw [dist_xy x y h] at hs ht
  rw [dist_def]
  simp only [gam]
  have e1 : x.a + sg x y * c2 (x.b - y.b) |x.a - y.a| s -
      (x.a + sg x y * c2 (x.b - y.b) |x.a - y.a| t) =
      sg x y * (c2 (x.b - y.b) |x.a - y.a| s - c2 (x.b - y.b) |x.a - y.a| t) := by ring
  rw [e1, abs_mul, sg_abs, one_mul]
  have hs' := c_sum (x.b - y.b) |x.a - y.a| s (by linarith) (abs_nonneg _) hs.1 hs.2
  have ht' := c_sum (x.b - y.b) |x.a - y.a| t (by linarith) (abs_nonneg _) ht.1 ht.2
  rcases le_total s t with hst | hst
  · have m1 := c1_mono (x.b - y.b) hst
    have m2 := c2_mono (x.b - y.b) |x.a - y.a| hst
    have q1 : |c2 (x.b - y.b) |x.a - y.a| s - c2 (x.b - y.b) |x.a - y.a| t| =
        c2 (x.b - y.b) |x.a - y.a| t - c2 (x.b - y.b) |x.a - y.a| s := by
      rw [abs_of_nonpos (by linarith)]; ring
    have q2 : |x.b - c1 (x.b - y.b) s - (x.b - c1 (x.b - y.b) t)| =
        c1 (x.b - y.b) t - c1 (x.b - y.b) s := by
      rw [abs_of_nonneg (by linarith)]; ring
    have q3 : |s - t| = t - s := by rw [abs_of_nonpos (by linarith)]; ring
    rw [q1, q2, q3]
    linarith
  · have m1 := c1_mono (x.b - y.b) hst
    have m2 := c2_mono (x.b - y.b) |x.a - y.a| hst
    have q1 : |c2 (x.b - y.b) |x.a - y.a| s - c2 (x.b - y.b) |x.a - y.a| t| =
        c2 (x.b - y.b) |x.a - y.a| s - c2 (x.b - y.b) |x.a - y.a| t := by
      rw [abs_of_nonneg (by linarith)]
    have q2 : |x.b - c1 (x.b - y.b) s - (x.b - c1 (x.b - y.b) t)| =
        c1 (x.b - y.b) s - c1 (x.b - y.b) t := by
      rw [abs_of_nonpos (by linarith)]; ring
    have q3 : |s - t| = s - t := by rw [abs_of_nonneg (by linarith)]
    rw [q1, q2, q3]
    linarith

lemma gam_geo (x y : T) (h : y.b ≤ x.b) : IsGeodesic x y (gam x y h) := by
  have hd1 : 0 ≤ x.b - y.b := by linarith
  have hd2 := abs_nonneg (x.a - y.a)
  refine ⟨?_, ?_, gam_dist x y h⟩
  · have := c_sum (x.b - y.b) |x.a - y.a| 0 hd1 hd2 le_rfl (by linarith)
    have := c1_nn (x.b - y.b) 0
    have := c2_nn (x.b - y.b) |x.a - y.a| 0
    have e1 : c1 (x.b - y.b) 0 = 0 := by linarith
    have e2 : c2 (x.b - y.b) |x.a - y.a| 0 = 0 := by linarith
    apply T.ext'
    · show x.a + sg x y * c2 (x.b - y.b) |x.a - y.a| 0 = x.a
      rw [e2]; ring
    · show x.b - c1 (x.b - y.b) 0 = x.b
      rw [e1]; ring
  · rw [dist_xy x y h]
    have := c_sum (x.b - y.b) |x.a - y.a| _ hd1 hd2 (by linarith) le_rfl
    have := c1_le (x.b - y.b) (x.b - y.b + |x.a - y.a|) hd1
    have := c2_le (x.b - y.b) |x.a - y.a| (x.b - y.b + |x.a - y.a|) hd2
    have e1 : c1 (x.b - y.b) (x.b - y.b + |x.a - y.a|) = x.b - y.b := by linarith
    have e2 : c2 (x.b - y.b) |x.a - y.a| (x.b - y.b + |x.a - y.a|) = |x.a - y.a| := by linarith
    apply T.ext'
    · show x.a + sg x y * c2 (x.b - y.b) |x.a - y.a| (x.b - y.b + |x.a - y.a|) = y.a
      rw [e2]; unfold sg
      split_ifs with hle
      · rw [abs_of_nonpos (by linarith)]; ring
      · rw [abs_of_nonneg (by linarith)]; ring
    · show x.b - c1 (x.b - y.b) (x.b - y.b + |x.a - y.a|) = y.b
      rw [e1]; ring

lemma betw (x y z : T) (h : y.b ≤ x.b) (hz : dist x z + dist z y = dist x y) :
    z = gam x y h (dist x z) := by
  rw [dist_def, dist_def, dist_def] at hz
  rw [dist_def]
  have t1 := abs_sub_le x.a z.a y.a
  have t2 := abs_sub_le x.b z.b y.b
  have h1 : |x.a - z.a| + |z.a - y.a| = |x.a - y.a| := by linarith
  have h2 : |x.b - z.b| + |z.b - y.b| = |x.b - y.b| := by linarith
  have hv : y.b ≤ z.b ∧ z.b ≤ x.b := by
    rcases abs_cases (x.b - z.b) with ⟨a1, _⟩ | ⟨a1, _⟩ <;>
    rcases abs_cases (z.b - y.b) with ⟨a2, _⟩ | ⟨a2, _⟩ <;>
    rcases abs_cases (x.b - y.b) with ⟨a3, _⟩ | ⟨a3, _⟩ <;>
    constructor <;> linarith
  rw [abs_of_nonneg (by linarith : 0 ≤ x.b - z.b)]
  have hd1 : 0 ≤ x.b - y.b := by linarith
  by_cases hu : z.a = x.a
  · have e1 : c2 (x.b - y.b) |x.a - y.a| (|x.a - z.a| + (x.b - z.b)) = 0 := by
      apply c2_of_le _ (abs_nonneg _)
      rw [hu, sub_self, abs_zero]; linarith
    have e2 : c1 (x.b - y.b) (|x.a - z.a| + (x.b - z.b)) = x.b - z.b := by
      rw [hu, sub_self, abs_zero, zero_add]; exact c1_of_le (by linarith) (by linarith)
    apply T.ext'
    · show z.a = x.a + sg x y * c2 (x.b - y.b) |x.a - y.a| (|x.a - z.a| + (x.b - z.b))
      rw [e1, hu]; ring
    · show z.b = x.b - c1 (x.b - y.b) (|x.a - z.a| + (x.b - z.b))
      rw [e2]; ring
  · have hvb : z.b = y.b := by
      by_contra hne
      have : y.b < z.b := lt_of_le_of_ne hv.1 (Ne.symm hne)
      have zb : 0 < z.b := by linarith [y.hb]
      have za : z.a = 0 := (mul_eq_zero.1 z.hab).resolve_right zb.ne'
      have xa : x.a = 0 := (mul_eq_zero.1 x.hab).resolve_right (by linarith)
      exact hu (za.trans xa.symm)
    have hle : |x.a - z.a| ≤ |x.a - y.a| := by linarith [abs_nonneg (z.a - y.a)]
    have e1 : c2 (x.b - y.b) |x.a - y.a| (|x.a - z.a| + (x.b - z.b)) = |x.a - z.a| := by
      rw [c2_of_mid] <;> rw [hvb] <;> linarith [abs_nonneg (x.a - z.a)]
    have e2 : c1 (x.b - y.b) (|x.a - z.a| + (x.b - z.b)) = x.b - y.b := by
      apply c1_of_ge hd1; rw [hvb]; linarith [abs_nonneg (x.a - z.a)]
    apply T.ext'
    · show z.a = x.a + sg x y * c2 (x.b - y.b) |x.a - y.a| (|x.a - z.a| + (x.b - z.b))
      rw [e1]; unfold sg
      split_ifs with hl
      · rcases abs_cases (x.a - z.a) with ⟨a1, _⟩ | ⟨a1, _⟩ <;>
        rcases abs_cases (z.a - y.a) with ⟨a2, _⟩ | ⟨a2, _⟩ <;>
        rcases abs_cases (x.a - y.a) with ⟨a3, _⟩ | ⟨a3, _⟩ <;>
        linarith
      · rcases abs_cases (x.a - z.a) with ⟨a1, _⟩ | ⟨a1, _⟩ <;>
        rcases abs_cases (z.a - y.a) with ⟨a2, _⟩ | ⟨a2, _⟩ <;>
        rcases abs_cases (x.a - y.a) with ⟨a3, _⟩ | ⟨a3, _⟩ <;>
        linarith
    · show z.b = x.b - c1 (x.b - y.b) (|x.a - z.a| + (x.b - z.b))
      rw [e2, hvb]; ring

lemma ug_aux (x y : T) (h : y.b ≤ x.b) : ∃ γ : ℝ → T, IsGeodesic x y γ ∧
    ∀ γ' : ℝ → T, IsGeodesic x y γ' → Set.EqOn γ' γ (Set.Icc (0:ℝ) (dist x y)) := by
  refine ⟨gam x y h, gam_geo x y h, ?_⟩
  intro γ' hγ' s hs
  obtain ⟨h0, hd, hiso⟩ := hγ'
  have e1 : dist x (γ' s) = s := by
    have := hiso 0 ⟨le_rfl, dist_nonneg⟩ s hs
    rw [h0] at this
    rw [this, zero_sub, abs_neg, abs_of_nonneg hs.1]
  have e2 : dist (γ' s) y = dist x y - s := by
    have := hiso s hs (dist x y) ⟨dist_nonneg, le_rfl⟩
    rw [hd] at this
    rw [this, abs_sub_comm, abs_of_nonneg (by linarith [hs.2])]
  have := betw x y (γ' s) h (by rw [e1, e2]; ring)
  rw [this, e1]

lemma rev_geo (x y : T) (γ : ℝ → T) (hγ : IsGeodesic x y γ) :
    IsGeodesic y x (fun s => γ (dist x y - s)) := by
  obtain ⟨h0, hd, hiso⟩ := hγ
  refine ⟨?_, ?_, ?_⟩
  · simp only [sub_zero]; exact hd
  · simp only [dist_comm y x, sub_self]; exact h0
  · intro s hs t ht
    rw [dist_comm y x] at hs ht
    rw [hiso _ ⟨by linarith [hs.2], by linarith [hs.1]⟩ _ ⟨by linarith [ht.2], by linarith [ht.1]⟩]
    rw [abs_sub_comm]; congr 1; ring

lemma ug : UniquelyGeodesic T := by
  intro x y
  rcases le_total y.b x.b with h | h
  · exact ug_aux x y h
  · obtain ⟨γ, hγ, huniq⟩ := ug_aux y x h
    refine ⟨fun s => γ (dist y x - s), ?_, ?_⟩
    · have := rev_geo y x γ hγ
      exact this
    · intro γ' hγ' s hs
      have hs' : dist x y - s ∈ Set.Icc (0:ℝ) (dist y x) := by
        rw [dist_comm y x]; exact ⟨by linarith [hs.2], by linarith [hs.1]⟩
      have := huniq _ (rev_geo x y γ' hγ') hs'
      simp only [sub_sub_cancel] at this
      rw [this, dist_comm y x]

def tA : T := ⟨-1, 0, le_rfl, by ring⟩
def tB : T := ⟨1, 0, le_rfl, by ring⟩
def tC : T := ⟨0, 1, zero_le_one, by ring⟩
def tO : T := ⟨0, 0, le_rfl, by ring⟩

end OMA.P_mo_360595

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_360595.main) := by
  intro H
  obtain ⟨p, hp, α, f, hp1, hpt, hf⟩ := H OMA.P_mo_360595.T OMA.P_mo_360595.ug
  have dd : ∀ x y : OMA.P_mo_360595.T, ‖f x - f y‖ = |x.a - y.a| + |x.b - y.b| := by
    intro x y; rw [← dist_eq_norm, hf.dist_eq]; rfl
  have hAO : ‖f OMA.P_mo_360595.tA - f OMA.P_mo_360595.tO‖ = 1 := by
    rw [dd]; norm_num [OMA.P_mo_360595.tA, OMA.P_mo_360595.tO]
  have hOB : ‖f OMA.P_mo_360595.tO - f OMA.P_mo_360595.tB‖ = 1 := by
    rw [dd]; norm_num [OMA.P_mo_360595.tB, OMA.P_mo_360595.tO]
  have hOC : ‖f OMA.P_mo_360595.tO - f OMA.P_mo_360595.tC‖ = 1 := by
    rw [dd]; norm_num [OMA.P_mo_360595.tC, OMA.P_mo_360595.tO]
  have hAB : ‖f OMA.P_mo_360595.tA - f OMA.P_mo_360595.tB‖ = 2 := by
    rw [dd]; norm_num [OMA.P_mo_360595.tA, OMA.P_mo_360595.tB]
  have hAC : ‖f OMA.P_mo_360595.tA - f OMA.P_mo_360595.tC‖ = 2 := by
    rw [dd]; norm_num [OMA.P_mo_360595.tA, OMA.P_mo_360595.tC]
  have hBC : ‖f OMA.P_mo_360595.tB - f OMA.P_mo_360595.tC‖ = 2 := by
    rw [dd]; norm_num [OMA.P_mo_360595.tB, OMA.P_mo_360595.tC]
  have k1 := OMA.P_mo_360595.lpkey hp1 hpt _ _ hAO hOB (by rw [sub_add_sub_cancel]; exact hAB)
  have k2 := OMA.P_mo_360595.lpkey hp1 hpt _ _ hAO hOC (by rw [sub_add_sub_cancel]; exact hAC)
  have : f OMA.P_mo_360595.tB = f OMA.P_mo_360595.tC := by
    have := k1.symm.trans k2
    exact sub_right_injective this
  rw [this, sub_self, norm_zero] at hBC
  norm_num at hBC
