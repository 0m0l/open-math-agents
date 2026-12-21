import OMAStatements.S_arxiv_1805_05490
-- Upstream: lefttosolve statements/arxiv-1805.05490.lean (declaration OMA.S_arxiv_1805_05490.main)
-- Credit: @TataSatyaPratheek
-- Conjecture source: A. Champanerkar, I. Kofman, M. Lalin, Mahler measure and the Vol-Det conjecture,
-- arXiv:1805.05490, Conjecture 1 (bipyramid volume at most 2 pi times the Mahler measure of the dimer polynomial).
-- Idea of the disproof: Valid excludes loops and bridges of the periodic lift but not degree-2 vertices.
-- Take the one-vertex triangular torus (loops of periods (1,0), (0,1), (1,1)) and subdivide the diagonal loop
-- s = 32765 times. Both triangles become (s+3)-gons, the old vertex keeps degree 6 and the new vertices have
-- degree 2, with bipyramid 2 = 0. Adding chain columns one at a time collapses the dimer matrix to a 3x3 matrix
-- with one column scaled by s+1, so its determinant has norm at most 8s+12 and the dimer measure is at most
-- log(8s+12). On the other side bipyramid k is at least 2 pi (1 - log(4 pi / k)) for k at least 3
-- (sin t at most t, and log(2 sin t) integrates to 0 on [0, pi/2]), so the total volume is at least
-- 2 pi (3 + 18 log 2), which exceeds 2 pi log(8s+12).

namespace OMA.W1805
open OMA.S_arxiv_1805_05490 Real MeasureTheory Set

lemma lob_eq (t : ℝ) : lobachevsky t = -Real.log (2 * Real.sin t) := by
  unfold lobachevsky; rw [Real.log_abs]

lemma lob_ii (a b : ℝ) : IntervalIntegrable lobachevsky volume a b := by
  have h : AnalyticOnNhd ℝ (fun t : ℝ => 2 * Real.sin t) univ :=
    analyticOnNhd_const.mul analyticOnNhd_sin
  have h2 := (h.mono (subset_univ (Set.uIcc a b))).meromorphicOn.intervalIntegrable_log
  have h3 : lobachevsky = fun t => -((Real.log ∘ fun t : ℝ => 2 * Real.sin t) t) := by
    funext t; simp [lob_eq]
  rw [h3]; exact h2.neg

lemma lob_half : ∫ t in (0:ℝ)..π/2, lobachevsky t = 0 := by
  have h : ∫ t in (0:ℝ)..π/2, lobachevsky t =
      ∫ t in (0:ℝ)..π/2, -(Real.log 2 + Real.log (Real.sin t)) := by
    apply intervalIntegral.integral_congr_ae
    refine Filter.Eventually.of_forall (fun t ht => ?_)
    rw [Set.uIoc_of_le (by positivity)] at ht
    have hs : 0 < Real.sin t := Real.sin_pos_of_pos_of_lt_pi ht.1 (by linarith [ht.2, pi_pos])
    rw [lob_eq, Real.log_mul (by norm_num) hs.ne']
  rw [h, intervalIntegral.integral_neg, intervalIntegral.integral_add intervalIntegrable_const
    (by exact intervalIntegrable_log_sin), integral_log_sin_zero_pi_div_two]
  simp; ring

lemma lob_pi : ∫ t in (0:ℝ)..π, lobachevsky t = 0 := by
  rw [← intervalIntegral.integral_add_adjacent_intervals (b := π/2) (lob_ii _ _) (lob_ii _ _)]
  have h : ∫ t in (π/2)..π, lobachevsky t = ∫ t in (π/2)..π, lobachevsky (π - t) := by
    congr 1; funext t; simp [lob_eq, Real.sin_pi_sub]
  rw [h, intervalIntegral.integral_comp_sub_left (fun t => lobachevsky t) π]
  have : π - π = (0:ℝ) := sub_self π
  have h2 : π - π / 2 = π / 2 := by ring
  rw [this, h2, lob_half]; simp

lemma bip_two : bipyramid 2 = 0 := by
  unfold bipyramid
  have h1 : 2 * π / ((2:ℕ):ℝ) = π := by push_cast; ring
  have h2 : π * (((2:ℕ):ℝ) - 2) / (2 * ((2:ℕ):ℝ)) = 0 := by push_cast; ring
  rw [h1, h2, lob_pi]; simp

lemma I2_nonneg (b : ℝ) (hb1 : π/6 ≤ b) (hb2 : b ≤ π/2) : 0 ≤ ∫ t in (0:ℝ)..b, lobachevsky t := by
  have hsplit := intervalIntegral.integral_add_adjacent_intervals (a := 0) (b := b) (c := π/2)
    (lob_ii 0 b) (lob_ii b (π/2))
  rw [lob_half] at hsplit
  have hneg : ∫ t in b..π/2, lobachevsky t ≤ 0 := by
    have : 0 ≤ ∫ t in b..π/2, -lobachevsky t := by
      apply intervalIntegral.integral_nonneg hb2
      intro t ht
      have hpi := pi_pos
      have hs : 1/2 ≤ Real.sin t := by
        rw [← Real.sin_pi_div_six]
        exact Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith) ht.2 (by linarith [ht.1])
      rw [lob_eq, neg_neg]
      exact Real.log_nonneg (by linarith)
    rw [intervalIntegral.integral_neg] at this; linarith
  linarith

lemma I1_lower (a : ℝ) (ha0 : 0 < a) (ha : a < π) :
    a - a * Real.log (2 * a) ≤ ∫ t in (0:ℝ)..a, lobachevsky t := by
  have hcalc : ∫ t in (0:ℝ)..a, -Real.log (2 * t) = a - a * Real.log (2 * a) := by
    rw [intervalIntegral.integral_neg, intervalIntegral.integral_comp_mul_left (fun t => Real.log t)
      (by norm_num : (2:ℝ) ≠ 0), integral_log]
    simp; ring
  rw [← hcalc]
  apply intervalIntegral.integral_mono_on ha0.le
  · have h : AnalyticOnNhd ℝ (fun t : ℝ => 2 * t) univ := analyticOnNhd_const.mul analyticOnNhd_id
    exact ((h.mono (subset_univ (Set.uIcc 0 a))).meromorphicOn.intervalIntegrable_log).neg
  · exact lob_ii _ _
  · intro t ht
    rw [lob_eq, neg_le_neg_iff]
    rcases ht.1.eq_or_lt with h0 | hpos
    · subst h0; simp
    · have hs : 0 < Real.sin t := Real.sin_pos_of_pos_of_lt_pi hpos (by linarith [ht.2])
      exact Real.log_le_log (by linarith) (by linarith [Real.sin_le hpos.le])

lemma bip_lower (k : ℕ) (hk : 3 ≤ k) :
    2 * π * (1 - Real.log (4 * π / k)) ≤ bipyramid k := by
  have hpi := pi_pos
  have hk' : (3:ℝ) ≤ k := by exact_mod_cast hk
  have hkpos : (0:ℝ) < k := by linarith
  unfold bipyramid
  have hb : π * ((k:ℝ) - 2) / (2 * k) = π / 2 - π / k := by field_simp
  have ha0 : 0 < 2 * π / k := by positivity
  have ha : 2 * π / k < π := by
    rw [div_lt_iff₀ hkpos]; nlinarith
  have h1 := I1_lower (2 * π / k) ha0 ha
  have h2 := I2_nonneg (π * ((k:ℝ) - 2) / (2 * k)) (by
      rw [hb]; have : π / k ≤ π / 3 := div_le_div_of_nonneg_left hpi.le (by norm_num) hk'
      linarith) (by rw [hb]; have : 0 ≤ π / k := by positivity
                    linarith)
  have e1 : (k:ℝ) * (2 * π / k - 2 * π / k * Real.log (2 * (2 * π / k))) =
      2 * π * (1 - Real.log (4 * π / k)) := by
    have : 2 * (2 * π / k) = 4 * π / k := by ring
    rw [this]; field_simp
  rw [← e1]
  apply mul_le_mul_of_nonneg_left _ hkpos.le
  linarith

end OMA.W1805

namespace OMA.W1805
open OMA.S_arxiv_1805_05490

/-- entries of the reduced dimer matrix: rows `i < s` chain vertices, `s` the main vertex,
`s+1`, `s+2` the faces; columns `j ≤ s` chain edges, `s+1`, `s+2` the two loops. -/
def qe (s : ℕ) (w ζ u1 u2 z1 z2 : ℂ) (i j : ℕ) : ℂ :=
  if i < s then (if j = i then 1 else 0) - (if j = i + 1 then 1 else 0)
  else if i = s then
    (if j ≤ s then (if j = s then 1 else 0) - (if j = 0 then ζ else 0)
     else if j = s + 1 then 1 - u1 else 1 - u2)
  else if i = s + 1 then
    (if j ≤ s then -(if j = 0 then w else 1) else if j = s + 1 then z2 else 1)
  else
    (if j ≤ s then (if j = 0 then w else 1) else if j = s + 1 then -1 else -z1)

def Q (s : ℕ) (w ζ u1 u2 z1 z2 : ℂ) : Matrix (Fin (s + 3)) (Fin (s + 3)) ℂ :=
  Matrix.of fun i j => qe s w ζ u1 u2 z1 z2 i.val j.val

lemma det_merge {n : ℕ} (M : Matrix (Fin (n + 2)) (Fin (n + 2)) ℂ) (h00 : M 0 0 = 1)
    (h01 : M 0 1 = -1) (hr : ∀ j : Fin n, M 0 j.succ.succ = 0) :
    M.det = (Matrix.of fun i j : Fin (n + 1) =>
      M i.succ j.succ + if j = 0 then M i.succ 0 else 0).det := by
  have h01' : (1 : Fin (n + 2)) ≠ 0 := by simp
  rw [← Matrix.det_updateCol_add_self M h01', Matrix.det_succ_row_zero, Fin.sum_univ_succ]
  have hz : ∀ j : Fin (n + 1), Matrix.updateCol M 1 (fun k => M k 1 + M k 0) 0 j.succ = 0 := by
    intro j
    refine Fin.cases ?_ (fun j => ?_) j
    · simp [Matrix.updateCol_apply, h00, h01]
    · have : (j.succ.succ : Fin (n + 2)) ≠ 1 := by
        intro h; have := congrArg Fin.val h; simp at this
      simp [Matrix.updateCol_apply, this, hr j]
  simp only [hz, mul_zero, zero_mul, Finset.sum_const_zero, add_zero]
  have hm00 : Matrix.updateCol M 1 (fun k => M k 1 + M k 0) 0 0 = 1 := by
    simp [Matrix.updateCol_apply, h00]
  rw [hm00]
  simp only [Fin.val_zero, pow_zero, one_mul, Fin.succAbove_zero]
  congr 1
  ext i j
  refine Fin.cases ?_ (fun j => ?_) j
  · simp [Matrix.updateCol_apply]
  · have : (j.succ.succ : Fin (n + 2)) ≠ 1 := by
      intro h; have := congrArg Fin.val h; simp at this
    simp [Matrix.updateCol_apply, this]

lemma qe_step (s : ℕ) (w ζ u1 u2 z1 z2 : ℂ) (i j : ℕ) (hi : i < s + 3) (hj : j < s + 3) :
    qe (s + 1) w ζ u1 u2 z1 z2 (i + 1) (j + 1) +
      (if j = 0 then qe (s + 1) w ζ u1 u2 z1 z2 (i + 1) 0 else 0) =
    qe s (w + 1) ζ u1 u2 z1 z2 i j := by
  obtain h | h | h | h : i < s ∨ i = s ∨ i = s + 1 ∨ i = s + 2 := by omega
  · have h1 : i + 1 < s + 1 := by omega
    have h2 : i + 1 ≠ 0 := by omega
    have h3 : (0:ℕ) ≠ i + 1 + 1 := by omega
    simp only [qe, h1, h, if_true, h2, h3, if_false]
    split_ifs <;> first | (exfalso; assumption) | omega | ring1 | (simp_all <;> ring1)
  · subst h
    simp only [qe, lt_self_iff_false, if_false, if_true]
    split_ifs <;> first | (exfalso; assumption) | omega | ring1 | (simp_all <;> ring1)
  · subst h
    have h1 : ¬ (s + 1 + 1 < s + 1) := by omega
    have h2 : ¬ (s + 1 < s) := by omega
    have h3 : s + 1 + 1 ≠ s + 1 := by omega
    simp only [qe, h1, h2, h3, if_false, if_true]
    split_ifs <;> first | (exfalso; assumption) | omega | ring1 | (simp_all <;> ring1)
  · subst h
    have h1 : ¬ (s + 2 + 1 < s + 1) := by omega
    have h2 : ¬ (s + 2 < s) := by omega
    have h3 : s + 2 + 1 ≠ s + 1 := by omega
    have h4 : s + 2 + 1 ≠ s + 1 + 1 := by omega
    have h5 : s + 2 ≠ s := by omega
    have h6 : s + 2 ≠ s + 1 := by omega
    simp only [qe, h1, h2, h3, h4, h5, h6, if_false]
    split_ifs <;> first | (exfalso; assumption) | omega | ring1 | (simp_all <;> ring1)

lemma Q_step (s : ℕ) (w ζ u1 u2 z1 z2 : ℂ) :
    (Q (s + 1) w ζ u1 u2 z1 z2).det = (Q s (w + 1) ζ u1 u2 z1 z2).det := by
  rw [det_merge (n := s + 2) (Q (s + 1) w ζ u1 u2 z1 z2)]
  · congr 1
    ext i j
    have := qe_step s w ζ u1 u2 z1 z2 i.val j.val i.isLt j.isLt
    simp only [Q, Matrix.of_apply, Fin.val_succ, Fin.val_zero]
    rw [← this]
    congr 1
    by_cases h : j = 0
    · subst h; simp
    · have : j.val ≠ 0 := fun h' => h (Fin.ext h')
      simp [h, this]
  · simp [Q, qe]
  · simp [Q, qe]
  · intro j
    simp only [Q, Matrix.of_apply, Fin.val_succ, Fin.val_zero]
    have h1 : 0 < s + 1 := by omega
    have h2 : (j.val + 1 + 1) ≠ 0 := by omega
    have h3 : (j.val + 1 + 1) ≠ 0 + 1 := by omega
    simp [qe, h1, h2, h3]

lemma Q_det (s : ℕ) (w ζ u1 u2 z1 z2 : ℂ) :
    (Q s w ζ u1 u2 z1 z2).det = (Q 0 (w + s) ζ u1 u2 z1 z2).det := by
  induction s generalizing w with
  | zero => simp
  | succ s ih => rw [Q_step, ih]; congr 2; push_cast; ring

lemma norm_six (a b c d e f : ℂ) :
    ‖a + b + c + d + e + f‖ ≤ ‖a‖ + ‖b‖ + ‖c‖ + ‖d‖ + ‖e‖ + ‖f‖ := by
  have h1 := norm_add_le (a + b + c + d + e) f
  have h2 := norm_add_le (a + b + c + d) e
  have h3 := norm_add_le (a + b + c) d
  have h4 := norm_add_le (a + b) c
  have h5 := norm_add_le a b
  linarith

lemma Q0_bound (w ζ u1 u2 z1 z2 : ℂ) (hζ : ‖ζ‖ = 1) (hu1 : ‖u1‖ = 1) (hu2 : ‖u2‖ = 1)
    (hz1 : ‖z1‖ = 1) (hz2 : ‖z2‖ = 1) :
    ‖(Q 0 w ζ u1 u2 z1 z2).det‖ ≤ 4 + 8 * ‖w‖ := by
  have hdet : (Q 0 w ζ u1 u2 z1 z2).det =
      -((1 - ζ) * z2 * z1) + (1 - ζ) + -((1 - u1) * w * z1) + (1 - u1) * w + (1 - u2) * w +
        -((1 - u2) * z2 * w) := by
    rw [Matrix.det_fin_three]
    simp [Q, qe]
    ring
  have a1 : ‖1 - ζ‖ ≤ 2 := by
    calc ‖1 - ζ‖ ≤ ‖(1:ℂ)‖ + ‖ζ‖ := norm_sub_le _ _
      _ = 2 := by rw [hζ]; norm_num
  have a2 : ‖1 - u1‖ ≤ 2 := by
    calc ‖1 - u1‖ ≤ ‖(1:ℂ)‖ + ‖u1‖ := norm_sub_le _ _
      _ = 2 := by rw [hu1]; norm_num
  have a3 : ‖1 - u2‖ ≤ 2 := by
    calc ‖1 - u2‖ ≤ ‖(1:ℂ)‖ + ‖u2‖ := norm_sub_le _ _
      _ = 2 := by rw [hu2]; norm_num
  have hw := norm_nonneg w
  rw [hdet]
  refine (norm_six _ _ _ _ _ _).trans ?_
  simp only [norm_neg, norm_mul, hz1, hz2, mul_one]
  nlinarith

end OMA.W1805

namespace OMA.W1805
open OMA.S_arxiv_1805_05490

def vtx (s j : ℕ) (b : Bool) : ℕ :=
  if b then (if 1 ≤ j ∧ j ≤ s then j - 1 else s) else (if j ≤ s then j else s)

def fc (s j : ℕ) (b : Bool) : ℕ :=
  if b then (if j ≤ s then 0 else 1) else (if j ≤ s then 1 else 0)

def nxt (s j : ℕ) (b : Bool) : ℕ × Bool :=
  if b then
    (if j < s then (j + 1, true) else if j = s then (s + 2, false)
     else if j = s + 1 then (s, false) else (s + 1, true))
  else
    (if j = 0 then (s + 2, true) else if j ≤ s then (j - 1, false)
     else if j = s + 1 then (0, true) else (s + 1, false))

def prv (s j : ℕ) (b : Bool) : ℕ × Bool :=
  if b then
    (if j = 0 then (s + 1, false) else if j ≤ s then (j - 1, true)
     else if j = s + 1 then (s + 2, true) else (0, false))
  else
    (if j < s then (j + 1, false) else if j = s then (s + 1, true)
     else if j = s + 1 then (s + 2, false) else (s, true))

def dsp (s j : ℕ) : ℤ × ℤ :=
  if j = 0 then (1, 1) else if j = s + 1 then (1, 0) else if j = s + 2 then (0, 1) else (0, 0)

def fps (s j : ℕ) (b : Bool) : ℤ × ℤ :=
  if b then (if j = 0 then (1, 1) else if j = s + 1 then (1, 0) else if j = s + 2 then (1, 1)
    else (0, 0))
  else (if j = s + 1 then (0, 1) else (0, 0))

lemma vtx_lt (s j : ℕ) (b : Bool) : vtx s j b < s + 1 := by
  unfold vtx; split_ifs <;> omega

lemma fc_lt (s j : ℕ) (b : Bool) : fc s j b < 2 := by
  unfold fc; split_ifs <;> omega

lemma nxt_lt (s j : ℕ) (b : Bool) (hj : j < s + 1 + 2) : (nxt s j b).1 < s + 1 + 2 := by
  unfold nxt; split_ifs <;> simp <;> omega

lemma prv_lt (s j : ℕ) (b : Bool) (hj : j < s + 1 + 2) : (prv s j b).1 < s + 1 + 2 := by
  unfold prv; split_ifs <;> simp <;> omega

def G (s : ℕ) : PeriodicMap (Fin (s + 1)) (Fin (s + 1 + 2)) (Fin 2) where
  vertex d := ⟨vtx s d.1.val d.2, vtx_lt s _ _⟩
  face d := ⟨fc s d.1.val d.2, fc_lt s _ _⟩
  next d := (⟨(nxt s d.1.val d.2).1, nxt_lt s _ _ d.1.isLt⟩, (nxt s d.1.val d.2).2)
  displacement e := dsp s e.val
  facePosition d := fps s d.1.val d.2

def prevD (s : ℕ) (d : Dart (Fin (s + 1 + 2))) : Dart (Fin (s + 1 + 2)) :=
  (⟨(prv s d.1.val d.2).1, prv_lt s _ _ d.1.isLt⟩, (prv s d.1.val d.2).2)

lemma dart_ext {s : ℕ} {d e : Dart (Fin (s + 1 + 2))} (h1 : d.1.val = e.1.val) (h2 : d.2 = e.2) :
    d = e := Prod.ext (Fin.ext h1) h2

lemma prv_nxt (s j : ℕ) (b : Bool) (hj : j < s + 1 + 2) :
    prv s (nxt s j b).1 (nxt s j b).2 = (j, b) := by
  cases b <;> simp only [nxt, Bool.false_eq_true, ↓reduceIte, Bool.not_true, Bool.not_false] <;> split_ifs <;> simp only [prv, Bool.false_eq_true, ↓reduceIte, Bool.not_true, Bool.not_false] <;> (try split_ifs) <;>
    first | omega | (exfalso; assumption) | (simp only [Prod.mk.injEq, and_true]; omega) | decide

lemma nxt_prv (s j : ℕ) (b : Bool) (hj : j < s + 1 + 2) :
    nxt s (prv s j b).1 (prv s j b).2 = (j, b) := by
  cases b <;> simp only [prv, Bool.false_eq_true, ↓reduceIte, Bool.not_true, Bool.not_false] <;> split_ifs <;> simp only [nxt, Bool.false_eq_true, ↓reduceIte, Bool.not_true, Bool.not_false] <;> (try split_ifs) <;>
    first | omega | (exfalso; assumption) | (simp only [Prod.mk.injEq, and_true]; omega) | decide

lemma vtx_nxt (s j : ℕ) (b : Bool) (hj : j < s + 1 + 2) :
    vtx s (nxt s j b).1 (nxt s j b).2 = vtx s j (!b) := by
  cases b <;> simp only [nxt, Bool.false_eq_true, ↓reduceIte, Bool.not_true, Bool.not_false] <;> split_ifs <;> simp only [vtx, Bool.false_eq_true, ↓reduceIte, Bool.not_true, Bool.not_false] <;>
    (try split_ifs) <;> first | omega | (exfalso; assumption) | (simp only [Prod.mk.injEq, and_true]; omega) | decide

lemma fc_nxt (s j : ℕ) (b : Bool) (hj : j < s + 1 + 2) :
    fc s (nxt s j b).1 (nxt s j b).2 = fc s j b := by
  cases b <;> simp only [nxt, Bool.false_eq_true, ↓reduceIte, Bool.not_true, Bool.not_false] <;> split_ifs <;> simp only [fc, Bool.false_eq_true, ↓reduceIte, Bool.not_true, Bool.not_false] <;> (try split_ifs) <;> first | omega | (exfalso; assumption) | (simp only [Prod.mk.injEq, and_true]; omega) | decide

lemma fps_nxt (s j : ℕ) (b : Bool) (hj : j < s + 1 + 2) :
    fps s (nxt s j b).1 (nxt s j b).2 = fps s j b + (if b then -dsp s j else dsp s j) := by
  cases b <;> simp only [nxt, Bool.false_eq_true, ↓reduceIte, Bool.not_true, Bool.not_false] <;> split_ifs <;> simp only [fps, dsp, Bool.false_eq_true, ↓reduceIte, Bool.not_true, Bool.not_false] <;>
    (try split_ifs) <;> first | omega | (exfalso; assumption) | (simp only [Prod.mk.injEq, and_true]; omega) | decide

lemma prev_next (s : ℕ) (d : Dart (Fin (s + 1 + 2))) : prevD s ((G s).next d) = d := by
  obtain ⟨⟨j, hj⟩, b⟩ := d
  have h := prv_nxt s j b hj
  apply dart_ext
  · simp only [prevD, G]; rw [h]
  · simp only [prevD, G]; rw [h]

lemma next_prev (s : ℕ) (d : Dart (Fin (s + 1 + 2))) : (G s).next (prevD s d) = d := by
  obtain ⟨⟨j, hj⟩, b⟩ := d
  have h := nxt_prv s j b hj
  apply dart_ext
  · simp only [prevD, G]; rw [h]
  · simp only [prevD, G]; rw [h]

lemma clause4 (s : ℕ) (d : Dart (Fin (s + 1 + 2))) :
    (G s).vertex ((G s).next d) = (G s).vertex (OMA.S_arxiv_1805_05490.flip d) ∧
    (G s).face ((G s).next d) = (G s).face d ∧
    (G s).facePosition ((G s).next d) = (G s).facePosition d + (G s).step d := by
  obtain ⟨⟨j, hj⟩, b⟩ := d
  refine ⟨Fin.ext ?_, Fin.ext ?_, ?_⟩
  · simp only [G, OMA.S_arxiv_1805_05490.flip]; exact vtx_nxt s j b hj
  · simp only [G]; exact fc_nxt s j b hj
  · simp only [G, PeriodicMap.step]; exact fps_nxt s j b hj

lemma clause9 (s : ℕ) (e : Fin (s + 1 + 2)) :
    ((G s).vertex (e, false), (0 : Period)) ≠ ((G s).vertex (e, true), (G s).displacement e) ∧
    ((G s).face (e, false), -(G s).facePosition (e, false)) ≠
      ((G s).face (e, true), (G s).displacement e - (G s).facePosition (e, true)) := by
  obtain ⟨j, hj⟩ := e
  constructor
  · intro h
    simp only [Prod.mk.injEq, G, Fin.mk.injEq, vtx, dsp, Bool.false_eq_true, ↓reduceIte] at h
    obtain ⟨h1, h2⟩ := h
    split_ifs at h1 h2 <;> first | omega | (exfalso; assumption) | (simp [Prod.ext_iff] at h2)
  · intro h
    simp only [Prod.mk.injEq, G, Fin.mk.injEq, fc, Bool.false_eq_true, ↓reduceIte] at h
    obtain ⟨h1, -⟩ := h
    split_ifs at h1 <;> omega

end OMA.W1805

namespace OMA.W1805
open OMA.S_arxiv_1805_05490

lemma next_of {s j j' : ℕ} {b b' : Bool} (hj : j < s + 1 + 2) (hj' : j' < s + 1 + 2)
    (h : nxt s j b = (j', b')) : (G s).next (⟨j, hj⟩, b) = (⟨j', hj'⟩, b') := by
  apply dart_ext
  · simp only [G]; rw [h]
  · simp only [G]; rw [h]

lemma cyc_reach {α : Type} (f : α → α) (x : α) (L : ℕ) (hL : f^[L] x = x) (d e : α)
    (hd : ∃ a ≤ L, f^[a] x = d) (he : ∃ b, f^[b] x = e) : ∃ k, f^[k] d = e := by
  obtain ⟨a, ha, rfl⟩ := hd
  obtain ⟨b, rfl⟩ := he
  refine ⟨b + (L - a), ?_⟩
  rw [Function.iterate_add_apply, ← Function.iterate_add_apply f (L - a) a, Nat.sub_add_cancel ha,
    hL]

lemma iterT (s k : ℕ) (hk : k ≤ s) :
    (G s).next^[k] (⟨0, by omega⟩, true) = (⟨k, by omega⟩, true) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply', ih (by omega)]
    exact next_of _ _ (by simp [nxt, show k < s by omega])

lemma iterF (s k : ℕ) (hk : k ≤ s) :
    (G s).next^[k] (⟨s, by omega⟩, false) = (⟨s - k, by omega⟩, false) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply', ih (by omega)]
    apply next_of
    simp only [nxt, Bool.false_eq_true, ↓reduceIte]
    rw [if_neg (by omega), if_pos (by omega)]
    simp only [Prod.mk.injEq, and_true]; omega

lemma face_cases (s : ℕ) (d : Dart (Fin (s + 1 + 2))) :
    ((G s).face d = 0 ∧ ((d.2 = true ∧ d.1.val ≤ s) ∨ (d.2 = false ∧ s < d.1.val))) ∨
    ((G s).face d = 1 ∧ ((d.2 = false ∧ d.1.val ≤ s) ∨ (d.2 = true ∧ s < d.1.val))) := by
  obtain ⟨⟨j, hj⟩, b⟩ := d
  simp only [G, Fin.ext_iff, fc]
  cases b <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> split_ifs <;> simp <;> omega

lemma reach0 (s : ℕ) (d : Dart (Fin (s + 1 + 2))) (hd : (G s).face d = 0) :
    ∃ a ≤ s + 3, (G s).next^[a] (⟨s + 1, by omega⟩, false) = d := by
  have h0 : (G s).next (⟨s + 1, by omega⟩, false) = (⟨0, by omega⟩, true) :=
    next_of _ _ (by simp [nxt])
  obtain ⟨⟨j, hj⟩, b⟩ := d
  rcases face_cases s (⟨j, hj⟩, b) with ⟨-, h | h⟩ | ⟨h1, -⟩
  · simp only at h
    obtain ⟨rfl, hjs⟩ := h
    refine ⟨j + 1, by omega, ?_⟩
    rw [Function.iterate_succ_apply, h0, iterT s j hjs]
  · simp only at h
    obtain ⟨rfl, hjs⟩ := h
    rcases (show j = s + 1 ∨ j = s + 2 by omega) with rfl | rfl
    · exact ⟨0, by omega, rfl⟩
    · refine ⟨s + 2, by omega, ?_⟩
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply, h0, iterT s s le_rfl]
      exact next_of _ _ (by simp [nxt])
  · rw [hd] at h1; exact absurd h1 (by decide)

lemma cyc0 (s : ℕ) :
    (G s).next^[s + 3] (⟨s + 1, by omega⟩, false) = (⟨s + 1, by omega⟩, false) := by
  have h0 : (G s).next (⟨s + 1, by omega⟩, false) = (⟨0, by omega⟩, true) :=
    next_of _ _ (by simp [nxt])
  have h1 : (G s).next (⟨s, by omega⟩, true) = (⟨s + 2, by omega⟩, false) :=
    next_of _ _ (by simp [nxt])
  rw [Function.iterate_succ_apply', Function.iterate_succ_apply', Function.iterate_succ_apply, h0,
    iterT s s le_rfl, h1]
  exact next_of _ _ (by simp [nxt])

lemma reach1 (s : ℕ) (d : Dart (Fin (s + 1 + 2))) (hd : (G s).face d = 1) :
    ∃ a ≤ s + 3, (G s).next^[a] (⟨s + 1, by omega⟩, true) = d := by
  have h0 : (G s).next (⟨s + 1, by omega⟩, true) = (⟨s, by omega⟩, false) :=
    next_of _ _ (by simp [nxt])
  obtain ⟨⟨j, hj⟩, b⟩ := d
  rcases face_cases s (⟨j, hj⟩, b) with ⟨h1, -⟩ | ⟨-, h | h⟩
  · rw [hd] at h1; exact absurd h1 (by decide)
  · simp only at h
    obtain ⟨rfl, hjs⟩ := h
    refine ⟨s - j + 1, by omega, ?_⟩
    rw [Function.iterate_succ_apply, h0, iterF s (s - j) (by omega)]
    apply dart_ext <;> simp; omega
  · simp only at h
    obtain ⟨rfl, hjs⟩ := h
    rcases (show j = s + 1 ∨ j = s + 2 by omega) with rfl | rfl
    · exact ⟨0, by omega, rfl⟩
    · refine ⟨s + 2, by omega, ?_⟩
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply, h0, iterF s s le_rfl]
      exact next_of _ _ (by simp [nxt])

lemma cyc1 (s : ℕ) :
    (G s).next^[s + 3] (⟨s + 1, by omega⟩, true) = (⟨s + 1, by omega⟩, true) := by
  have h0 : (G s).next (⟨s + 1, by omega⟩, true) = (⟨s, by omega⟩, false) :=
    next_of _ _ (by simp [nxt])
  have h1 : (G s).next (⟨s - s, by omega⟩, false) = (⟨s + 2, by omega⟩, true) :=
    next_of _ _ (by simp [nxt])
  rw [Function.iterate_succ_apply', Function.iterate_succ_apply', Function.iterate_succ_apply, h0,
    iterF s s le_rfl, h1]
  exact next_of _ _ (by simp [nxt])

lemma clause5 (s : ℕ) (d e : Dart (Fin (s + 1 + 2))) (h : (G s).face d = (G s).face e) :
    ∃ k : ℕ, (G s).next^[k] d = e := by
  rcases face_cases s d with ⟨h1, -⟩ | ⟨h1, -⟩
  · obtain ⟨b, -, hb⟩ := reach0 s e (h ▸ h1)
    exact cyc_reach _ _ _ (cyc0 s) d e (reach0 s d h1) ⟨b, hb⟩
  · obtain ⟨b, -, hb⟩ := reach1 s e (h ▸ h1)
    exact cyc_reach _ _ _ (cyc1 s) d e (reach1 s d h1) ⟨b, hb⟩

end OMA.W1805

namespace OMA.W1805
open OMA.S_arxiv_1805_05490

lemma vert_cases (s : ℕ) (d : Dart (Fin (s + 1 + 2))) :
    (((G s).vertex d).val < s ∧ ((d.2 = false ∧ d.1.val = ((G s).vertex d).val) ∨
      (d.2 = true ∧ d.1.val = ((G s).vertex d).val + 1))) ∨
    (((G s).vertex d).val = s ∧ ((d.2 = false ∧ s ≤ d.1.val) ∨
      (d.2 = true ∧ (d.1.val = 0 ∨ s + 1 ≤ d.1.val)))) := by
  obtain ⟨⟨j, hj⟩, b⟩ := d
  simp only [G, vtx]
  cases b <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> split_ifs <;> simp <;> omega

lemma flip_mk {E : Type} (x : E) (b : Bool) :
    OMA.S_arxiv_1805_05490.flip (x, b) = (x, !b) := rfl

lemma reachV (s i : ℕ) (hi : i < s) (d : Dart (Fin (s + 1 + 2)))
    (hd : ((G s).vertex d).val = i) :
    ∃ a ≤ 2, ((G s).next ∘ OMA.S_arxiv_1805_05490.flip)^[a] (⟨i, by omega⟩, false) = d := by
  obtain ⟨⟨j, hj⟩, b⟩ := d
  rcases vert_cases s (⟨j, hj⟩, b) with ⟨-, h | h⟩ | ⟨h, -⟩
  · simp only at h
    obtain ⟨rfl, hj'⟩ := h
    refine ⟨0, by omega, ?_⟩
    apply dart_ext <;> simp; omega
  · simp only at h
    obtain ⟨rfl, hj'⟩ := h
    refine ⟨1, by omega, ?_⟩
    show (G s).next (OMA.S_arxiv_1805_05490.flip (⟨i, _⟩, false)) = _
    rw [flip_mk]
    apply next_of
    simp only [nxt, Bool.not_false, ↓reduceIte, hi, Prod.mk.injEq, and_true]; omega
  · omega

lemma cycV (s i : ℕ) (hi : i < s) :
    ((G s).next ∘ OMA.S_arxiv_1805_05490.flip)^[2] (⟨i, by omega⟩, false) =
      (⟨i, by omega⟩, false) := by
  have g1 : ((G s).next ∘ OMA.S_arxiv_1805_05490.flip) (⟨i, by omega⟩, false) =
      (⟨i + 1, by omega⟩, true) := next_of _ _ (by simp [nxt, hi])
  have g2 : ((G s).next ∘ OMA.S_arxiv_1805_05490.flip) (⟨i + 1, by omega⟩, true) =
      (⟨i, by omega⟩, false) := by
    apply next_of
    simp only [nxt, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    rw [if_neg (by omega), if_pos (by omega)]
    simp
  rw [Function.iterate_succ_apply', Function.iterate_one, g1, g2]

lemma reachO (s : ℕ) (d : Dart (Fin (s + 1 + 2))) (hd : ((G s).vertex d).val = s) :
    ∃ a ≤ 6, ((G s).next ∘ OMA.S_arxiv_1805_05490.flip)^[a] (⟨s, by omega⟩, false) = d ∧
      ((G s).next ∘ OMA.S_arxiv_1805_05490.flip)^[6] (⟨s, by omega⟩, false) =
        (⟨s, by omega⟩, false) := by
  have g1 : ((G s).next ∘ OMA.S_arxiv_1805_05490.flip) (⟨s, by omega⟩, false) =
      (⟨s + 2, by omega⟩, false) := next_of _ _ (by simp [nxt])
  have g2 : ((G s).next ∘ OMA.S_arxiv_1805_05490.flip) (⟨s + 2, by omega⟩, false) =
      (⟨s + 1, by omega⟩, true) := next_of _ _ (by simp [nxt])
  have g3 : ((G s).next ∘ OMA.S_arxiv_1805_05490.flip) (⟨s + 1, by omega⟩, true) =
      (⟨0, by omega⟩, true) := next_of _ _ (by simp [nxt])
  have g4 : ((G s).next ∘ OMA.S_arxiv_1805_05490.flip) (⟨0, by omega⟩, true) =
      (⟨s + 2, by omega⟩, true) := next_of _ _ (by simp [nxt])
  have g5 : ((G s).next ∘ OMA.S_arxiv_1805_05490.flip) (⟨s + 2, by omega⟩, true) =
      (⟨s + 1, by omega⟩, false) := next_of _ _ (by simp [nxt])
  have g6 : ((G s).next ∘ OMA.S_arxiv_1805_05490.flip) (⟨s + 1, by omega⟩, false) =
      (⟨s, by omega⟩, false) := next_of _ _ (by simp [nxt])
  have i1 : ((G s).next ∘ OMA.S_arxiv_1805_05490.flip)^[1] (⟨s, by omega⟩, false) =
      (⟨s + 2, by omega⟩, false) := g1
  have i2 : ((G s).next ∘ OMA.S_arxiv_1805_05490.flip)^[2] (⟨s, by omega⟩, false) =
      (⟨s + 1, by omega⟩, true) := by rw [Function.iterate_succ_apply', i1, g2]
  have i3 : ((G s).next ∘ OMA.S_arxiv_1805_05490.flip)^[3] (⟨s, by omega⟩, false) =
      (⟨0, by omega⟩, true) := by rw [Function.iterate_succ_apply', i2, g3]
  have i4 : ((G s).next ∘ OMA.S_arxiv_1805_05490.flip)^[4] (⟨s, by omega⟩, false) =
      (⟨s + 2, by omega⟩, true) := by rw [Function.iterate_succ_apply', i3, g4]
  have i5 : ((G s).next ∘ OMA.S_arxiv_1805_05490.flip)^[5] (⟨s, by omega⟩, false) =
      (⟨s + 1, by omega⟩, false) := by rw [Function.iterate_succ_apply', i4, g5]
  have i6 : ((G s).next ∘ OMA.S_arxiv_1805_05490.flip)^[6] (⟨s, by omega⟩, false) =
      (⟨s, by omega⟩, false) := by rw [Function.iterate_succ_apply', i5, g6]
  obtain ⟨⟨j, hj⟩, b⟩ := d
  rcases vert_cases s (⟨j, hj⟩, b) with ⟨h, -⟩ | ⟨-, h | h⟩
  · omega
  · simp only at h
    obtain ⟨rfl, hj'⟩ := h
    rcases (show j = s ∨ j = s + 1 ∨ j = s + 2 by omega) with rfl | rfl | rfl
    · exact ⟨0, by omega, rfl, i6⟩
    · exact ⟨5, by omega, i5, i6⟩
    · exact ⟨1, by omega, i1, i6⟩
  · simp only at h
    obtain ⟨rfl, hj'⟩ := h
    rcases (show j = 0 ∨ j = s + 1 ∨ j = s + 2 by omega) with rfl | rfl | rfl
    · exact ⟨3, by omega, i3, i6⟩
    · exact ⟨2, by omega, i2, i6⟩
    · exact ⟨4, by omega, i4, i6⟩

lemma clause6 (s : ℕ) (d e : Dart (Fin (s + 1 + 2))) (h : (G s).vertex d = (G s).vertex e) :
    ∃ k : ℕ, ((G s).next ∘ OMA.S_arxiv_1805_05490.flip)^[k] d = e := by
  rcases vert_cases s d with ⟨h1, -⟩ | ⟨h1, -⟩
  · have he : ((G s).vertex e).val = ((G s).vertex d).val := by rw [h]
    obtain ⟨b, -, hb⟩ := reachV s _ h1 e he
    exact cyc_reach _ _ _ (cycV s _ h1) d e (reachV s _ h1 d rfl) ⟨b, hb⟩
  · have he : ((G s).vertex e).val = s := by rw [← h]; exact h1
    obtain ⟨a, ha, had, hcyc⟩ := reachO s d h1
    obtain ⟨b, -, hb, -⟩ := reachO s e he
    exact cyc_reach _ _ _ hcyc d e ⟨a, ha, had⟩ ⟨b, hb⟩

/-! connectivity of the periodic lift -/

lemma step_flip {V E F : Type} (H : PeriodicMap V E F) (d : Dart E) :
    H.step (OMA.S_arxiv_1805_05490.flip d) = -H.step d := by
  obtain ⟨e, b⟩ := d
  cases b <;> simp [PeriodicMap.step, OMA.S_arxiv_1805_05490.flip]

lemma flip_flip {E : Type} (d : Dart E) :
    OMA.S_arxiv_1805_05490.flip (OMA.S_arxiv_1805_05490.flip d) = d := by
  obtain ⟨e, b⟩ := d
  simp [OMA.S_arxiv_1805_05490.flip]

lemma lift_symm {V E F : Type} (H : PeriodicMap V E F) : Symmetric H.liftEdge := by
  rintro a b ⟨d, p, rfl, rfl⟩
  exact ⟨OMA.S_arxiv_1805_05490.flip d, p + H.step d, rfl, by
    rw [flip_flip, step_flip]; simp⟩

lemma lift_shift {V E F : Type} (H : PeriodicMap V E F) (t : Period) {a b : V × Period}
    (h : H.liftEdge a b) : H.liftEdge (a.1, a.2 + t) (b.1, b.2 + t) := by
  obtain ⟨d, p, rfl, rfl⟩ := h
  exact ⟨d, p + t, rfl, by simp only [Prod.mk.injEq, true_and]; abel⟩

lemma rtg_shift {V E F : Type} (H : PeriodicMap V E F) (t : Period) {a b : V × Period}
    (h : Relation.ReflTransGen H.liftEdge a b) :
    Relation.ReflTransGen H.liftEdge (a.1, a.2 + t) (b.1, b.2 + t) := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hbc ih => exact ih.tail (lift_shift H t hbc)

lemma rtg_move {V E F : Type} (H : PeriodicMap V E F) (v : V) (u : Period)
    (h : H.liftEdge (v, 0) (v, u)) (p : Period) (n : ℤ) :
    Relation.ReflTransGen H.liftEdge (v, p) (v, p + n • u) := by
  have fwd : ∀ q : Period, H.liftEdge (v, q) (v, q + u) := by
    intro q; have := lift_shift H q h; simpa [add_comm] using this
  induction n using Int.induction_on with
  | zero => rw [zero_smul, add_zero]
  | succ k ih =>
    have e : p + (k : ℤ) • u + u = p + ((k : ℤ) + 1) • u := by rw [add_smul, one_smul]; abel
    have := fwd (p + (k : ℤ) • u)
    rw [e] at this
    exact ih.tail this
  | pred k ih =>
    have e : p + (-(k : ℤ) - 1) • u + u = p + (-(k : ℤ)) • u := by rw [sub_smul, one_smul]; abel
    have := lift_symm H (fwd (p + (-(k : ℤ) - 1) • u))
    rw [e] at this
    exact ih.tail this

end OMA.W1805

namespace OMA.W1805
open OMA.S_arxiv_1805_05490

lemma lift_a (s : ℕ) :
    (G s).liftEdge (⟨s, by omega⟩, 0) (⟨s, by omega⟩, ((1 : ℤ), (0 : ℤ))) :=
  ⟨(⟨s + 1, by omega⟩, false), 0, Prod.ext (Fin.ext (by simp [G, vtx])) rfl,
    Prod.ext (Fin.ext (by simp [G, vtx, OMA.S_arxiv_1805_05490.flip]))
      (by simp [PeriodicMap.step, G, dsp])⟩

lemma lift_b (s : ℕ) :
    (G s).liftEdge (⟨s, by omega⟩, 0) (⟨s, by omega⟩, ((0 : ℤ), (1 : ℤ))) :=
  ⟨(⟨s + 2, by omega⟩, false), 0, Prod.ext (Fin.ext (by simp [G, vtx])) rfl,
    Prod.ext (Fin.ext (by simp [G, vtx, OMA.S_arxiv_1805_05490.flip]))
      (by simp [PeriodicMap.step, G, dsp])⟩

lemma lift_c (s : ℕ) (q : Period) :
    (G s).liftEdge (⟨s, by omega⟩, q + ((1 : ℤ), (1 : ℤ))) (⟨0, by omega⟩, q) :=
  ⟨(⟨0, by omega⟩, true), q + ((1 : ℤ), (1 : ℤ)), Prod.ext (Fin.ext (by simp [G, vtx])) rfl,
    Prod.ext (Fin.ext (by simp [G, vtx, OMA.S_arxiv_1805_05490.flip]))
      (by simp only [PeriodicMap.step, G, dsp, ↓reduceIte]; ext <;> simp)⟩

lemma lift_chain (s i : ℕ) (hi : i + 1 ≤ s) (q : Period) :
    (G s).liftEdge (⟨i, by omega⟩, q) (⟨i + 1, by omega⟩, q) := by
  refine ⟨(⟨i + 1, by omega⟩, true), q, Prod.ext (Fin.ext ?_) rfl,
    Prod.ext (Fin.ext ?_) ?_⟩
  · simp only [G, vtx, ↓reduceIte]; rw [if_pos (by omega)]; simp
  · simp only [G, vtx, OMA.S_arxiv_1805_05490.flip, Bool.not_true, Bool.false_eq_true,
      ↓reduceIte]; rw [if_pos (by omega)]
  · simp only [PeriodicMap.step, G, dsp, ↓reduceIte]
    rw [if_neg (by omega), if_neg (by omega), if_neg (by omega)]
    simp

lemma reachAll (s : ℕ) (v : Fin (s + 1)) (q : Period) :
    Relation.ReflTransGen (G s).liftEdge (⟨s, by omega⟩, 0) (v, q) := by
  have hO : ∀ q : Period, Relation.ReflTransGen (G s).liftEdge (⟨s, by omega⟩, 0)
      (⟨s, by omega⟩, q) := by
    intro q
    have h1 := rtg_move (G s) ⟨s, by omega⟩ _ (lift_a s) 0 q.1
    have h2 := rtg_move (G s) ⟨s, by omega⟩ _ (lift_b s) (0 + q.1 • ((1 : ℤ), (0 : ℤ))) q.2
    have e : (0 : Period) + q.1 • ((1 : ℤ), (0 : ℤ)) + q.2 • ((0 : ℤ), (1 : ℤ)) = q := by
      ext <;> simp
    rw [e] at h2
    exact h1.trans h2
  have h0 : ∀ q : Period, Relation.ReflTransGen (G s).liftEdge (⟨s, by omega⟩, 0)
      (⟨0, by omega⟩, q) := fun q => (hO _).tail (lift_c s q)
  have hi : ∀ i (hi : i ≤ s) (q : Period), Relation.ReflTransGen (G s).liftEdge
      (⟨s, by omega⟩, 0) (⟨i, by omega⟩, q) := by
    intro i
    induction i with
    | zero => intro _ q; exact h0 q
    | succ i ih => intro hi q; exact (ih (by omega) q).tail (lift_chain s i hi q)
  obtain ⟨i, hi'⟩ := v
  exact hi i (by omega) q

lemma rtg_symm {V E F : Type} (H : PeriodicMap V E F) {a b : V × Period}
    (h : Relation.ReflTransGen H.liftEdge a b) : Relation.ReflTransGen H.liftEdge b a := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hbc ih => exact Relation.ReflTransGen.head (lift_symm H hbc) ih

lemma clause8 (s : ℕ) (a b : Fin (s + 1) × Period) :
    Relation.ReflTransGen (G s).liftEdge a b :=
  (rtg_symm (G s) (reachAll s a.1 a.2)).trans (reachAll s b.1 b.2)

lemma G_valid (s : ℕ) : (G s).Valid := by
  refine ⟨?_, ?_, ?_, clause4 s, clause5 s, clause6 s, ?_, clause8 s, clause9 s⟩
  · intro v
    refine ⟨(⟨v.val, by omega⟩, false), Fin.ext ?_⟩
    simp only [G, vtx, Bool.false_eq_true, ↓reduceIte]
    rw [if_pos (by omega)]
  · intro f
    fin_cases f
    · exact ⟨(⟨0, by omega⟩, true), Fin.ext (by simp [G, fc])⟩
    · exact ⟨(⟨0, by omega⟩, false), Fin.ext (by simp [G, fc])⟩
  · exact ⟨fun a b h => by rw [← prev_next s a, h, prev_next], fun d => ⟨prevD s d, next_prev s d⟩⟩
  · simp

end OMA.W1805

namespace OMA.W1805
open OMA.S_arxiv_1805_05490

lemma phase_zero (x : ℝ × ℝ) : phase x (0, 0) = 1 := by simp [phase]

lemma phase_zero' (x : ℝ × ℝ) : phase x 0 = 1 := by simp [phase]

lemma norm_phase (x : ℝ × ℝ) (a : Period) : ‖phase x a‖ = 1 := by
  unfold phase; exact Complex.norm_exp_ofReal_mul_I _

lemma ov_vert (s : ℕ) (x : ℝ × ℝ) (v : Fin (s + 1)) (j : Fin (s + 1 + 2)) :
    (G s).overlay x (Sum.inl v) j = qe s 1 (phase x (-1, -1)) (phase x (-1, 0)) (phase x (0, -1))
      (phase x (1, 0)) (phase x (0, 1)) v.val j.val := by
  obtain ⟨i, hi⟩ := v
  obtain ⟨j, hj⟩ := j
  simp only [PeriodicMap.overlay, G, Fin.mk.injEq, vtx, dsp, qe, Bool.false_eq_true, ↓reduceIte]
  split_ifs <;> first | omega | (exfalso; assumption) | (simp [phase_zero, phase_zero']; done) | skip

lemma ov_face (s : ℕ) (x : ℝ × ℝ) (f : Fin 2) (j : Fin (s + 1 + 2)) :
    (G s).overlay x (Sum.inr f) j = qe s 1 (phase x (-1, -1)) (phase x (-1, 0)) (phase x (0, -1))
      (phase x (1, 0)) (phase x (0, 1)) (s + 1 + f.val) j.val := by
  obtain ⟨j, hj⟩ := j
  fin_cases f <;>
  simp only [PeriodicMap.overlay, G, Fin.mk.injEq, fc, fps, dsp, qe, Bool.false_eq_true, ↓reduceIte] <;>
  split_ifs <;> first | omega | (exfalso; assumption) | (simp [phase_zero, phase_zero']; done)

end OMA.W1805

namespace OMA.W1805
open OMA.S_arxiv_1805_05490 MeasureTheory Set

lemma det_eq (s : ℕ) (x : ℝ × ℝ) :
    (Matrix.of fun i j : Fin (s + 1 + 2) => (G s).overlay x (finSumFinEquiv.symm i) j) =
      Q s 1 (phase x (-1, -1)) (phase x (-1, 0)) (phase x (0, -1)) (phase x (1, 0))
        (phase x (0, 1)) := by
  ext i j
  refine Fin.addCases (fun v => ?_) (fun f => ?_) i
  · rw [Matrix.of_apply, finSumFinEquiv_symm_apply_castAdd, ov_vert]; simp [Q]
  · rw [Matrix.of_apply, finSumFinEquiv_symm_apply_natAdd, ov_face]; simp [Q]

lemma setInt_le (f : ℝ × ℝ → ℝ) (C : ℝ) (hC : 0 ≤ C) (hf : ∀ x, f x ≤ C) :
    ∫ x in Icc (0:ℝ) 1 ×ˢ Icc (0:ℝ) 1, f x ≤ C := by
  have hvol : volume (Icc (0:ℝ) 1 ×ˢ Icc (0:ℝ) 1) = 1 := by
    rw [Measure.volume_eq_prod, Measure.prod_prod]; simp
  by_cases hi : IntegrableOn f (Icc (0:ℝ) 1 ×ˢ Icc (0:ℝ) 1)
  · calc ∫ x in Icc (0:ℝ) 1 ×ˢ Icc (0:ℝ) 1, f x
          ≤ ∫ x in Icc (0:ℝ) 1 ×ˢ Icc (0:ℝ) 1, C :=
            setIntegral_mono hi (integrableOn_const (by rw [hvol]; simp)) hf
      _ = C := by rw [setIntegral_const]; simp only [Measure.real, hvol, ENNReal.toReal_one, one_smul]
  · rw [integral_undef hi]; exact hC

lemma dimer_le (s : ℕ) :
    (G s).dimerMeasure finSumFinEquiv.symm ≤ Real.log (8 * s + 12) := by
  unfold PeriodicMap.dimerMeasure
  apply setInt_le _ _ (Real.log_nonneg (by have := s.cast_nonneg (α := ℝ); linarith))
  intro x
  rw [det_eq, Q_det]
  have hb := Q0_bound (1 + (s : ℂ)) (phase x (-1, -1)) (phase x (-1, 0)) (phase x (0, -1))
    (phase x (1, 0)) (phase x (0, 1)) (norm_phase x _) (norm_phase x _) (norm_phase x _)
    (norm_phase x _) (norm_phase x _)
  have hw : ‖(1 : ℂ) + (s : ℂ)‖ = 1 + s := by
    have : (1 : ℂ) + (s : ℂ) = ((1 + s : ℕ) : ℂ) := by push_cast; ring
    rw [this, Complex.norm_natCast]; push_cast; ring
  rw [hw] at hb
  rcases eq_or_lt_of_le (norm_nonneg (Q 0 (1 + (s : ℂ)) (phase x (-1, -1)) (phase x (-1, 0))
      (phase x (0, -1)) (phase x (1, 0)) (phase x (0, 1))).det) with h0 | hpos
  · rw [← h0, Real.log_zero]; exact Real.log_nonneg (by have := s.cast_nonneg (α := ℝ); linarith)
  · exact Real.log_le_log hpos (by linarith)

end OMA.W1805

namespace OMA.W1805
open OMA.S_arxiv_1805_05490

lemma deg_v (s : ℕ) (v : Fin (s + 1)) :
    (Finset.univ.filter fun d => (G s).vertex d = v).card = if v.val < s then 2 else 6 := by
  obtain ⟨i, hi⟩ := v
  split_ifs with hs
  · have : (Finset.univ.filter fun d => (G s).vertex d = ⟨i, hi⟩) =
        {(⟨i, by omega⟩, false), (⟨i + 1, by omega⟩, true)} := by
      ext d
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Finset.mem_singleton]
      constructor
      · intro h
        have hv : ((G s).vertex d).val = i := by rw [h]
        obtain ⟨⟨j, hj⟩, b⟩ := d
        rcases vert_cases s (⟨j, hj⟩, b) with ⟨-, h1 | h1⟩ | ⟨h1, -⟩
        · left; simp only at h1; obtain ⟨rfl, h2⟩ := h1; exact dart_ext (by simp; omega) rfl
        · right; simp only at h1; obtain ⟨rfl, h2⟩ := h1; exact dart_ext (by simp; omega) rfl
        · omega
      · rintro (rfl | rfl)
        · apply Fin.ext; simp only [G, vtx, Bool.false_eq_true, ↓reduceIte]; split_ifs <;> omega
        · apply Fin.ext; simp only [G, vtx, ↓reduceIte]; split_ifs <;> omega
    rw [this, Finset.card_pair]
    intro h; have := congrArg Prod.snd h; simp at this
  · have his : i = s := by have hs2 : ¬ i < s := hs; omega
    subst his
    have : (Finset.univ.filter fun d => (G i).vertex d = ⟨i, hi⟩) =
        {(⟨i, by omega⟩, false), (⟨i + 1, by omega⟩, false), (⟨i + 2, by omega⟩, false),
          (⟨0, by omega⟩, true), (⟨i + 1, by omega⟩, true), (⟨i + 2, by omega⟩, true)} := by
      ext d
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Finset.mem_singleton]
      constructor
      · intro h
        have hv : ((G i).vertex d).val = i := by rw [h]
        obtain ⟨⟨j, hj⟩, b⟩ := d
        simp only [Prod.mk.injEq, Fin.mk.injEq]
        rcases vert_cases i (⟨j, hj⟩, b) with ⟨h1, -⟩ | ⟨-, h1 | h1⟩
        · omega
        · simp only at h1; obtain ⟨rfl, h2⟩ := h1; simp; omega
        · simp only at h1; obtain ⟨rfl, h2⟩ := h1; simp; omega
      · rintro (rfl | rfl | rfl | rfl | rfl | rfl) <;> apply Fin.ext <;> simp [G, vtx]
    rw [this]
    simp [Finset.card_insert_of_notMem]

lemma face_flip (s : ℕ) (d : Dart (Fin (s + 1 + 2))) :
    ((G s).face (OMA.S_arxiv_1805_05490.flip d)).val = 1 - ((G s).face d).val := by
  obtain ⟨⟨j, hj⟩, b⟩ := d
  cases b <;> simp only [G, fc, OMA.S_arxiv_1805_05490.flip, Bool.not_true, Bool.not_false,
    Bool.false_eq_true, ↓reduceIte] <;> split_ifs <;> omega

lemma deg_f (s : ℕ) (f : Fin 2) :
    (Finset.univ.filter fun d => (G s).face d = f).card = s + 3 := by
  have h01 : (Finset.univ.filter fun d => (G s).face d = 0).card =
      (Finset.univ.filter fun d => (G s).face d = 1).card := by
    apply Finset.card_bij' (fun d _ => OMA.S_arxiv_1805_05490.flip d)
      (fun d _ => OMA.S_arxiv_1805_05490.flip d)
    · intro d hd
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hd ⊢
      apply Fin.ext; rw [face_flip, hd]; rfl
    · intro d hd
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hd ⊢
      apply Fin.ext; rw [face_flip, hd]; rfl
    · intro d _; exact flip_flip d
    · intro d _; exact flip_flip d
  have hsum := Finset.card_filter_add_card_filter_not (s := Finset.univ)
    (fun d : Dart (Fin (s + 1 + 2)) => (G s).face d = 0)
  have hne : (Finset.univ.filter fun d => ¬ (G s).face d = 0) =
      (Finset.univ.filter fun d => (G s).face d = 1) := by
    apply Finset.filter_congr
    intro d _
    constructor
    · intro h; apply Fin.ext; have := ((G s).face d).isLt
      have : ((G s).face d).val ≠ 0 := fun h' => h (Fin.ext h')
      simp; omega
    · intro h; rw [h]; decide
  rw [hne] at hsum
  simp only [Finset.card_univ, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool] at hsum
  fin_cases f
  · simp only [Fin.zero_eta]; omega
  · simp only [Fin.mk_one]; omega

lemma tv_eq (s : ℕ) : (G s).totalVolume = bipyramid 6 + 2 * bipyramid (s + 3) := by
  unfold PeriodicMap.totalVolume
  have hv : ∀ v : Fin (s + 1), ∀ {inst : DecidablePred fun d => (G s).vertex d = v},
      (@Finset.filter _ (fun d => (G s).vertex d = v) inst Finset.univ).card =
        if v.val < s then 2 else 6 := by
    intro v inst; convert deg_v s v
  have hf : ∀ f : Fin 2, ∀ {inst : DecidablePred fun d => (G s).face d = f},
      (@Finset.filter _ (fun d => (G s).face d = f) inst Finset.univ).card = s + 3 := by
    intro f inst; convert deg_f s f
  simp only [hv, hf]
  rw [Fintype.sum_eq_single ⟨s, by omega⟩]
  · simp
  · intro v hv'
    have : v.val < s := by
      have h1 := v.isLt
      have h2 : v.val ≠ s := fun h => hv' (Fin.ext h)
      omega
    simp [this, bip_two]

end OMA.W1805

open OMA.S_arxiv_1805_05490 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_arxiv_1805_05490.main) := by
  intro h
  have hmain := h (Fin (32765 + 1)) (Fin (32765 + 1 + 2)) (Fin 2) (OMA.W1805.G 32765)
    finSumFinEquiv.symm (OMA.W1805.G_valid 32765)
  rw [OMA.W1805.tv_eq] at hmain
  have hd := OMA.W1805.dimer_le 32765
  have hb6 := OMA.W1805.bip_lower 6 (by norm_num)
  have hbK := OMA.W1805.bip_lower (32765 + 3) (by norm_num)
  have hpi := Real.pi_pos
  have hpi4 := Real.pi_lt_four
  have l1 : Real.log (8 * ((32765 : ℕ) : ℝ) + 12) ≤ 18 * Real.log 2 := by
    have e : (18 : ℝ) * Real.log 2 = Real.log (2 ^ 18) := by rw [Real.log_pow]; norm_num
    rw [e]; apply Real.log_le_log (by positivity); norm_num
  have l2 : Real.log (4 * Real.pi / ((32765 + 3 : ℕ) : ℝ)) ≤ -(11 * Real.log 2) := by
    have e : -((11 : ℝ) * Real.log 2) = Real.log ((2 ^ 11)⁻¹) := by
      rw [Real.log_inv, Real.log_pow]; norm_num
    rw [e]; apply Real.log_le_log (by positivity)
    push_cast; rw [div_le_iff₀ (by norm_num)]; norm_num; linarith
  have l3 : Real.log (4 * Real.pi / ((6 : ℕ) : ℝ)) ≤ 4 * Real.log 2 := by
    have e : (4 : ℝ) * Real.log 2 = Real.log (2 ^ 4) := by rw [Real.log_pow]; norm_num
    rw [e]; apply Real.log_le_log (by positivity)
    push_cast; rw [div_le_iff₀ (by norm_num)]; norm_num; linarith
  have m1 := mul_le_mul_of_nonneg_left hd (by positivity : (0 : ℝ) ≤ 2 * Real.pi)
  have m2 := mul_le_mul_of_nonneg_left l1 hpi.le
  have m3 := mul_le_mul_of_nonneg_left l2 hpi.le
  have m4 := mul_le_mul_of_nonneg_left l3 hpi.le
  linarith
