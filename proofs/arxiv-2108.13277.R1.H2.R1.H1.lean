import OMAReductions.R_arxiv_2108_13277_R1_H2_R1

-- Credit: @longvvy

open Metric Set

namespace OMA.P_arxiv_2108_13277_R1_H2_R1_H1

private abbrev E2 := EuclideanSpace ℝ (Fin 2)

private def mkE2 (a b : ℝ) : E2 := WithLp.toLp 2 ![a, b]

private lemma mkE2_zero (a b : ℝ) : mkE2 a b 0 = a := rfl
private lemma mkE2_one (a b : ℝ) : mkE2 a b 1 = b := rfl

private lemma norm_mkE2_lt {x : E2} {r : ℝ} (hr : 0 < r) (h : x 0 ^ 2 + x 1 ^ 2 < r ^ 2) :
    ‖x‖ < r := by
  rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]
  simp only [Real.norm_eq_abs, sq_abs]
  exact (Real.sqrt_lt' hr).mpr h

private lemma norm_mkE2_one_zero : ‖mkE2 1 0‖ = 1 := by
  rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]
  simp [mkE2]

private lemma continuous_coord0 : Continuous (fun x : E2 => x 0) :=
  (EuclideanSpace.proj (0 : Fin 2)).continuous

private lemma continuous_coord1 : Continuous (fun x : E2 => x 1) :=
  (EuclideanSpace.proj (1 : Fin 2)).continuous

private def L (s : ℝ) (x : E2) : ℝ := x 0 + s * x 1

private lemma continuous_L (s : ℝ) : Continuous (L s) :=
  continuous_coord0.add (continuous_const.mul continuous_coord1)

private lemma L_add (s : ℝ) (x y : E2) : L s (x + y) = L s x + L s y := by
  simp only [L, PiLp.add_apply]; ring

private lemma L_smul (s c : ℝ) (x : E2) : L s (c • x) = c * L s x := by
  simp only [L, PiLp.smul_apply, smul_eq_mul]; ring

private lemma L_zero (s : ℝ) : L s 0 = 0 := by
  simp [L]

private def det2 (x y : E2) : ℝ := x 0 * y 1 - x 1 * y 0

private lemma continuous_det2_left (b : E2) : Continuous (fun z : E2 => det2 z b) :=
  (continuous_coord0.mul continuous_const).sub (continuous_coord1.mul continuous_const)

private lemma continuous_det2_right (a : E2) : Continuous (fun z : E2 => det2 a z) :=
  (continuous_const.mul continuous_coord1).sub (continuous_const.mul continuous_coord0)

private lemma cramer2 {a b z : E2} (hd : det2 a b ≠ 0) :
    z = (det2 z b / det2 a b) • a + (det2 a z / det2 a b) • b := by
  ext i
  fin_cases i
  · change z 0 = ((det2 z b / det2 a b) • a + (det2 a z / det2 a b) • b) 0
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    apply mul_right_cancel₀ hd
    calc
      z 0 * det2 a b = det2 z b * a 0 + det2 a z * b 0 := by simp only [det2]; ring
      _ = (det2 z b / det2 a b * a 0 + det2 a z / det2 a b * b 0) * det2 a b := by
        rw [add_mul, mul_right_comm, div_mul_cancel₀ _ hd, mul_right_comm, div_mul_cancel₀ _ hd]
  · change z 1 = ((det2 z b / det2 a b) • a + (det2 a z / det2 a b) • b) 1
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    apply mul_right_cancel₀ hd
    calc
      z 1 * det2 a b = det2 z b * a 1 + det2 a z * b 1 := by simp only [det2]; ring
      _ = (det2 z b / det2 a b * a 1 + det2 a z / det2 a b * b 1) * det2 a b := by
        rw [add_mul, mul_right_comm, div_mul_cancel₀ _ hd, mul_right_comm, div_mul_cancel₀ _ hd]

private lemma mem_interior_combo {K : Set E2} (hconv : Convex ℝ K)
    {y z : E2} {t : ℝ} (hy : y ∈ interior K) (hz : z ∈ K) (ht0 : 0 ≤ t) (ht1 : t < 1) :
    (1 - t) • y + t • z ∈ interior K := by
  obtain ⟨r, hr, hbr⟩ := Metric.isOpen_iff.mp isOpen_interior y hy
  have h1t : 0 < 1 - t := sub_pos.mpr ht1
  have hball_sub : ball ((1 - t) • y + t • z) ((1 - t) * r) ⊆ K := by
    intro w hw
    set u : E2 := y + (1 - t)⁻¹ • (w - ((1 - t) • y + t • z))
    have hu : u ∈ ball y r := by
      rw [Metric.mem_ball, dist_eq_norm] at hw ⊢
      have hsub : u - y = (1 - t)⁻¹ • (w - ((1 - t) • y + t • z)) := by simp [u]
      rw [hsub, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr h1t.le)]
      exact (inv_mul_lt_iff₀ h1t).mpr (by simpa [mul_comm] using hw)
    have huK : u ∈ K := interior_subset (hbr hu)
    have hw_eq : w = (1 - t) • u + t • z := by
      simp only [u, smul_add, smul_smul, mul_inv_cancel₀ h1t.ne', one_smul]
      abel
    rw [hw_eq]
    exact hconv huK hz h1t.le ht0 (by ring)
  exact (isOpen_ball.subset_interior_iff.mpr hball_sub) (Metric.mem_ball_self (mul_pos h1t hr))

private lemma not_mem_interior_of_signed_max {K : Set E2} {σ s : ℝ} (hσ : σ ≠ 0)
    {w : E2} (hmax : ∀ x ∈ K, σ * L s x ≤ σ * L s w) :
    w ∉ interior K := by
  intro hw
  obtain ⟨r, hr, hbr⟩ := Metric.isOpen_iff.mp isOpen_interior w hw
  set v : E2 := w + (r / (2 * |σ|) * σ) • mkE2 1 0
  have hv_ball : v ∈ ball w r := by
    rw [Metric.mem_ball, dist_eq_norm]
    have hsub : v - w = (r / (2 * |σ|) * σ) • mkE2 1 0 := by simp [v]
    rw [hsub, norm_smul, norm_mkE2_one_zero, mul_one, Real.norm_eq_abs, abs_mul, abs_div,
      abs_of_pos hr, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2), abs_abs]
    have hpos : 0 < |σ| := abs_pos.mpr hσ
    have : r / (2 * |σ|) * |σ| = r / 2 := by field_simp [hpos.ne']
    linarith
  have hvK : v ∈ K := interior_subset (hbr hv_ball)
  have hle := hmax v hvK
  have hLv : L s v = L s w + r / (2 * |σ|) * σ := by
    change L s (w + (r / (2 * |σ|) * σ) • mkE2 1 0) = _
    rw [L_add, L_smul]
    simp only [L, mkE2_zero, mkE2_one]
    ring
  rw [hLv] at hle
  have hpos : 0 < r / (2 * |σ|) * (σ * σ) :=
    mul_pos (div_pos hr (mul_pos (by norm_num) (abs_pos.mpr hσ))) (mul_self_pos.mpr hσ)
  linarith

private lemma bad_countable {K : Set E2} (hconv : Convex ℝ K)
    (h0 : (0 : E2) ∈ interior K) {σ : ℝ} (hσ : σ ≠ 0) :
    ({s : ℝ | ∃ a ∈ K, ∃ b ∈ K, a ≠ b ∧
      (∀ x ∈ K, σ * L s x ≤ σ * L s a) ∧ L s a = L s b}).Countable := by
  set B : Set ℝ := {s : ℝ | ∃ a ∈ K, ∃ b ∈ K, a ≠ b ∧
    (∀ x ∈ K, σ * L s x ≤ σ * L s a) ∧ L s a = L s b}
  have hex_rat : ∀ s ∈ B, ∃ q : ℚ × ℚ, ∃ a ∈ K, ∃ b ∈ K, a ≠ b ∧
      (∀ x ∈ K, σ * L s x ≤ σ * L s a) ∧ L s a = L s b ∧
      ∃ α β : ℝ, 0 < α ∧ 0 < β ∧ mkE2 (q.1 : ℝ) (q.2 : ℝ) = α • a + β • b := by
    intro s hs
    rcases hs with ⟨a, haK, b, hbK, hab, hmax, hLab⟩
    have hLpos : 0 < σ * L s a := by
      have h0le : σ * L s 0 ≤ σ * L s a := hmax 0 (interior_subset h0)
      rw [L_zero, mul_zero] at h0le
      rcases lt_or_eq_of_le h0le with hlt | heq
      · exact hlt
      · exfalso
        apply not_mem_interior_of_signed_max (s := s) hσ (w := (0 : E2)) _ h0
        intro x hx
        rw [L_zero, mul_zero, heq]
        exact hmax x hx
    have hLa_ne : L s a ≠ 0 := fun h => by rw [h, mul_zero] at hLpos; exact lt_irrefl 0 hLpos
    have hd : det2 a b ≠ 0 := by
      intro hd0
      have h1 : L s a * (b 1 - a 1) = det2 a b := by
        simp only [L, det2] at hLab ⊢
        linear_combination -a 1 * hLab
      rw [hd0] at h1
      have h1' : b 1 = a 1 := by
        rcases mul_eq_zero.mp h1 with h | h
        · exact (hLa_ne h).elim
        · linarith
      have h0' : b 0 = a 0 := by
        simp only [L] at hLab
        rw [h1'] at hLab
        linarith
      apply hab
      ext i
      fin_cases i
      · exact h0'.symm
      · exact h1'.symm
    set U : Set E2 := {z : E2 | 0 < det2 z b / det2 a b ∧ 0 < det2 a z / det2 a b}
    have hUopen : IsOpen U :=
      (isOpen_lt continuous_const ((continuous_det2_left b).div_const _)).inter
      (isOpen_lt continuous_const ((continuous_det2_right a).div_const _))
    have hab_mem : a + b ∈ U := by
      have h1 : det2 (a + b) b = det2 a b := by
        simp only [det2, PiLp.add_apply]; ring
      have h2 : det2 a (a + b) = det2 a b := by
        simp only [det2, PiLp.add_apply]; ring
      show 0 < det2 (a + b) b / det2 a b ∧ 0 < det2 a (a + b) / det2 a b
      rw [h1, h2, div_self hd]
      exact ⟨zero_lt_one, zero_lt_one⟩
    obtain ⟨r, hr, hbr⟩ := Metric.isOpen_iff.mp hUopen (a + b) hab_mem
    obtain ⟨q0, hq0l, hq0u⟩ := exists_rat_btwn (show (a + b) 0 - r / 2 < (a + b) 0 + r / 2 by linarith)
    obtain ⟨q1, hq1l, hq1u⟩ := exists_rat_btwn (show (a + b) 1 - r / 2 < (a + b) 1 + r / 2 by linarith)
    have hq_mem : mkE2 (q0 : ℝ) (q1 : ℝ) ∈ U := by
      apply hbr
      rw [Metric.mem_ball, dist_eq_norm]
      apply norm_mkE2_lt hr
      have d0 : |(q0 : ℝ) - (a + b) 0| < r / 2 := abs_lt.mpr ⟨by linarith, by linarith⟩
      have d1 : |(q1 : ℝ) - (a + b) 1| < r / 2 := abs_lt.mpr ⟨by linarith, by linarith⟩
      have s0 : ((q0 : ℝ) - (a + b) 0) ^ 2 < (r / 2) ^ 2 := by
        rw [← sq_abs]; nlinarith [abs_nonneg ((q0 : ℝ) - (a + b) 0)]
      have s1 : ((q1 : ℝ) - (a + b) 1) ^ 2 < (r / 2) ^ 2 := by
        rw [← sq_abs]; nlinarith [abs_nonneg ((q1 : ℝ) - (a + b) 1)]
      simp only [PiLp.sub_apply, mkE2_zero, mkE2_one]
      nlinarith
    refine ⟨(q0, q1), a, haK, b, hbK, hab, hmax, hLab,
      det2 (mkE2 (q0 : ℝ) (q1 : ℝ)) b / det2 a b,
      det2 a (mkE2 (q0 : ℝ) (q1 : ℝ)) / det2 a b,
      hq_mem.1, hq_mem.2, cramer2 hd⟩
  choose f hf using hex_rat
  have hinj : Function.Injective (fun x : B => f x.1 x.2) := by
    rintro ⟨s1, hs1⟩ ⟨s2, hs2⟩ hfeq
    dsimp only at hfeq
    apply Subtype.ext
    rcases hf s1 hs1 with ⟨a1, ha1K, b1, hb1K, hab1, hmax1, hLab1, α1, β1, hα1, hβ1, hz1⟩
    rcases hf s2 hs2 with ⟨a2, ha2K, b2, hb2K, hab2, hmax2, hLab2, α2, β2, hα2, hβ2, hz2⟩
    have hzeq : α1 • a1 + β1 • b1 = α2 • a2 + β2 • b2 := by
      rw [← hz1, ← hz2, hfeq]
    set lam1 := α1 + β1
    set lam2 := α2 + β2
    have hlam1 : 0 < lam1 := add_pos hα1 hβ1
    have hlam2 : 0 < lam2 := add_pos hα2 hβ2
    set w1 : E2 := (α1 / lam1) • a1 + (β1 / lam1) • b1
    set w2 : E2 := (α2 / lam2) • a2 + (β2 / lam2) • b2
    have htsum1 : α1 / lam1 + β1 / lam1 = 1 := by
      rw [← add_div]; exact div_self hlam1.ne'
    have htsum2 : α2 / lam2 + β2 / lam2 = 1 := by
      rw [← add_div]; exact div_self hlam2.ne'
    have hw1K : w1 ∈ K :=
      hconv ha1K hb1K (div_pos hα1 hlam1).le (div_pos hβ1 hlam1).le htsum1
    have hw2K : w2 ∈ K :=
      hconv ha2K hb2K (div_pos hα2 hlam2).le (div_pos hβ2 hlam2).le htsum2
    have hw1_max : ∀ x ∈ K, σ * L s1 x ≤ σ * L s1 w1 := by
      have hLw1 : L s1 w1 = L s1 a1 := by
        simp only [w1, L_add, L_smul, ← hLab1]
        linear_combination htsum1 * L s1 a1
      intro x hx; rw [hLw1]; exact hmax1 x hx
    have hw2_max : ∀ x ∈ K, σ * L s2 x ≤ σ * L s2 w2 := by
      have hLw2 : L s2 w2 = L s2 a2 := by
        simp only [w2, L_add, L_smul, ← hLab2]
        linear_combination htsum2 * L s2 a2
      intro x hx; rw [hLw2]; exact hmax2 x hx
    have hscale : lam1 • w1 = lam2 • w2 := by
      have h1 : lam1 • w1 = α1 • a1 + β1 • b1 := by
        simp only [w1, smul_add, smul_smul, mul_div_cancel₀ _ hlam1.ne']
      have h2 : lam2 • w2 = α2 • a2 + β2 • b2 := by
        simp only [w2, smul_add, smul_smul, mul_div_cancel₀ _ hlam2.ne']
      rw [h1, h2, hzeq]
    have hlam_eq : lam1 = lam2 := by
      rcases lt_trichotomy lam1 lam2 with hlt | heq | hgt
      · exfalso
        have hw2_eq : w2 = (1 - lam1 / lam2) • (0 : E2) + (lam1 / lam2) • w1 := by
          simp only [smul_zero, zero_add]
          apply smul_right_injective E2 hlam2.ne'
          dsimp only
          rw [smul_smul, mul_div_cancel₀ _ hlam2.ne', hscale]
        have hw2_int : w2 ∈ interior K := by
          rw [hw2_eq]
          exact mem_interior_combo hconv h0 hw1K (div_pos hlam1 hlam2).le
            ((div_lt_one hlam2).mpr hlt)
        exact not_mem_interior_of_signed_max hσ hw2_max hw2_int
      · exact heq
      · exfalso
        have hw1_eq : w1 = (1 - lam2 / lam1) • (0 : E2) + (lam2 / lam1) • w2 := by
          simp only [smul_zero, zero_add]
          apply smul_right_injective E2 hlam1.ne'
          dsimp only
          rw [smul_smul, mul_div_cancel₀ _ hlam1.ne', ← hscale]
        have hw1_int : w1 ∈ interior K := by
          rw [hw1_eq]
          exact mem_interior_combo hconv h0 hw2K (div_pos hlam2 hlam1).le
            ((div_lt_one hlam1).mpr hgt)
        exact not_mem_interior_of_signed_max hσ hw1_max hw1_int
    have hw_eq : w1 = w2 := by
      apply smul_right_injective E2 hlam1.ne'
      dsimp only
      rw [hscale, hlam_eq]
    have hLw1_s2 : σ * L s2 w1 = (α1 / lam1) * (σ * L s2 a1) + (β1 / lam1) * (σ * L s2 b1) := by
      simp only [w1, L_add, L_smul]
      ring
    have ha1_le : σ * L s2 a1 ≤ σ * L s2 w1 := by rw [hw_eq]; exact hw2_max a1 ha1K
    have hb1_le : σ * L s2 b1 ≤ σ * L s2 w1 := by rw [hw_eq]; exact hw2_max b1 hb1K
    have ht1 : 0 < α1 / lam1 := div_pos hα1 hlam1
    have ht2 : 0 < β1 / lam1 := div_pos hβ1 hlam1
    have hdiff0 : (α1 / lam1) * (σ * L s2 w1 - σ * L s2 a1) +
        (β1 / lam1) * (σ * L s2 w1 - σ * L s2 b1) = 0 := by
      linear_combination htsum1 * (σ * L s2 w1) + hLw1_s2
    have ha1_eq : σ * L s2 a1 = σ * L s2 w1 := by nlinarith
    have hb1_eq : σ * L s2 b1 = σ * L s2 w1 := by nlinarith
    have hLs2_ab : L s2 a1 = L s2 b1 := mul_left_cancel₀ hσ (ha1_eq.trans hb1_eq.symm)
    by_contra hsne
    have h1_eq : a1 1 = b1 1 := by
      simp only [L] at hLab1 hLs2_ab
      have hmul : (s1 - s2) * (a1 1 - b1 1) = 0 := by linarith
      rcases mul_eq_zero.mp hmul with h | h
      · exact (hsne (sub_eq_zero.mp h)).elim
      · linarith
    have h0_eq : a1 0 = b1 0 := by
      simp only [L] at hLab1
      rw [h1_eq] at hLab1
      linarith
    apply hab1
    ext i
    fin_cases i
    · exact h0_eq
    · exact h1_eq
  have hcb : Countable B := hinj.countable
  exact Set.countable_coe_iff.mp hcb

end OMA.P_arxiv_2108_13277_R1_H2_R1_H1

theorem OMA.solution : OMA.R_arxiv_2108_13277_R1_H2_R1.H1 := by
  classical
  open OMA.P_arxiv_2108_13277_R1_H2_R1_H1 in
  intro K hconv hcomp hball _hnotpoly
  have h0 : (0 : E2) ∈ interior K :=
    (isOpen_ball.subset_interior_iff.mpr (ball_subset_closedBall.trans hball))
      (Metric.mem_ball_self zero_lt_one)
  have hKne : K.Nonempty := ⟨0, interior_subset h0⟩
  have hBp := bad_countable hconv h0 (σ := (1 : ℝ)) one_ne_zero
  have hBm := bad_countable hconv h0 (σ := (-1 : ℝ)) (by norm_num)
  have hex_s : ∃ s : ℝ, s ∉
      ({s : ℝ | ∃ a ∈ K, ∃ b ∈ K, a ≠ b ∧
        (∀ x ∈ K, (1 : ℝ) * L s x ≤ (1 : ℝ) * L s a) ∧ L s a = L s b} ∪
       {s : ℝ | ∃ a ∈ K, ∃ b ∈ K, a ≠ b ∧
        (∀ x ∈ K, (-1 : ℝ) * L s x ≤ (-1 : ℝ) * L s a) ∧ L s a = L s b}) := by
    by_contra hall
    push Not at hall
    have huniv : (Set.univ : Set ℝ) ⊆ _ := fun s _ => hall s
    have hcu : (Set.univ : Set ℝ).Countable := (hBp.union hBm).mono huniv
    have hcr : Countable ℝ := Set.countable_univ_iff.mp hcu
    exact not_countable hcr
  obtain ⟨s, hs⟩ := hex_s
  rw [mem_union, not_or] at hs
  obtain ⟨p_max, hp_maxK, hmax⟩ := hcomp.exists_isMaxOn hKne (continuous_L s).continuousOn
  obtain ⟨p_min, hp_minK, hmin⟩ := hcomp.exists_isMinOn hKne (continuous_L s).continuousOn
  have hmax_le : ∀ x ∈ K, L s x ≤ L s p_max := fun x hx => hmax hx
  have hmin_le : ∀ x ∈ K, L s p_min ≤ L s x := fun x hx => hmin hx
  have hmax_pos : 0 < L s p_max := by
    have h0le : L s 0 ≤ L s p_max := hmax_le 0 (interior_subset h0)
    rw [L_zero] at h0le
    rcases lt_or_eq_of_le h0le with hlt | heq
    · exact hlt
    · exfalso
      apply not_mem_interior_of_signed_max (σ := (1 : ℝ)) one_ne_zero (s := s) (w := (0 : E2)) _ h0
      intro x hx
      simpa [L_zero, heq] using hmax_le x hx
  have hmin_neg : L s p_min < 0 := by
    have hle0 : L s p_min ≤ L s 0 := hmin_le 0 (interior_subset h0)
    rw [L_zero] at hle0
    rcases lt_or_eq_of_le hle0 with hlt | heq
    · exact hlt
    · exfalso
      apply not_mem_interior_of_signed_max (σ := (-1 : ℝ)) (by norm_num) (s := s) (w := (0 : E2)) _ h0
      intro x hx
      have := hmin_le x hx
      rw [L_zero]
      linarith
  have huniq_max : ∀ x ∈ K, L s x = L s p_max → x = p_max := by
    intro x hx hLx
    by_contra hne
    exact hs.1 ⟨p_max, hp_maxK, x, hx, Ne.symm hne,
      fun y hy => by simpa using hmax_le y hy, hLx.symm⟩
  have huniq_min : ∀ x ∈ K, L s x = L s p_min → x = p_min := by
    intro x hx hLx
    by_contra hne
    exact hs.2 ⟨p_min, hp_minK, x, hx, Ne.symm hne,
      fun y hy => by have := hmin_le y hy; linarith, hLx.symm⟩
  set u : E2 := mkE2 (-s) 1
  set D : Finset E2 := {u, -u, -p_max, -p_min}
  refine ⟨D, ?_, ?_⟩
  · calc
      D.card ≤ ({-u, -p_max, -p_min} : Finset E2).card + 1 := Finset.card_insert_le _ _
      _ ≤ ({-p_max, -p_min} : Finset E2).card + 1 + 1 := by
          gcongr; exact Finset.card_insert_le _ _
      _ ≤ ({-p_min} : Finset E2).card + 1 + 1 + 1 := by
          gcongr; exact Finset.card_insert_le _ _
      _ = 4 := by simp
  · intro x hxK
    by_cases hxmax : L s x = L s p_max
    · have hx_eq : x = p_max := huniq_max x hxK hxmax
      refine ⟨-p_max, by simp [D], 1, zero_lt_one, ?_⟩
      simpa [hx_eq] using h0
    · by_cases hxmin : L s x = L s p_min
      · have hx_eq : x = p_min := huniq_min x hxK hxmin
        refine ⟨-p_min, by simp [D], 1, zero_lt_one, ?_⟩
        simpa [hx_eq] using h0
      · have hlt_max : L s x < L s p_max := lt_of_le_of_ne (hmax_le x hxK) hxmax
        have hgt_min : L s p_min < L s x := lt_of_le_of_ne (hmin_le x hxK) (Ne.symm hxmin)
        have hex_w : ∃ w ∈ interior K, L s w = L s x := by
          rcases lt_trichotomy (L s x) 0 with hneg | hzero | hpos
          · set t := L s x / L s p_min
            have ht0 : 0 < t := div_pos_of_neg_of_neg hneg hmin_neg
            have ht1 : t < 1 := (div_lt_one_of_neg hmin_neg).mpr hgt_min
            refine ⟨(1 - t) • (0 : E2) + t • p_min,
              mem_interior_combo hconv h0 hp_minK ht0.le ht1, ?_⟩
            simp only [L_add, L_smul, L_zero, mul_zero, zero_add, t]
            exact div_mul_cancel₀ _ hmin_neg.ne
          · exact ⟨0, h0, by rw [L_zero, hzero]⟩
          · set t := L s x / L s p_max
            have ht0 : 0 < t := div_pos hpos hmax_pos
            have ht1 : t < 1 := (div_lt_one hmax_pos).mpr hlt_max
            refine ⟨(1 - t) • (0 : E2) + t • p_max,
              mem_interior_combo hconv h0 hp_maxK ht0.le ht1, ?_⟩
            simp only [L_add, L_smul, L_zero, mul_zero, zero_add, t]
            exact div_mul_cancel₀ _ hmax_pos.ne'
        obtain ⟨w, hw_int, hLw⟩ := hex_w
        have hdiff : w - x = (w 1 - x 1) • u := by
          ext i
          fin_cases i
          · change (w - x) 0 = ((w 1 - x 1) • u) 0
            simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, u, mkE2_zero]
            simp only [L] at hLw
            linarith
          · change (w - x) 1 = ((w 1 - x 1) • u) 1
            simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, u, mkE2_one]
            ring
        rcases lt_trichotomy (w 1 - x 1) 0 with hneg | hzero | hpos
        · refine ⟨-u, by simp [D], x 1 - w 1, by linarith, ?_⟩
          have : x + (x 1 - w 1) • (-u) = w := by
            have h1 : (x 1 - w 1) • (-u) = (w 1 - x 1) • u := by
              rw [smul_neg, ← neg_smul, neg_sub]
            rw [h1, ← hdiff]
            abel
          rw [this]
          exact hw_int
        · have hxw : x = w := by
            have : w - x = 0 := by rw [hdiff, hzero, zero_smul]
            exact (sub_eq_zero.mp this).symm
          obtain ⟨r, hr, hbr⟩ := Metric.isOpen_iff.mp isOpen_interior x (hxw ▸ hw_int)
          set t := r / (2 * (‖u‖ + 1))
          have ht : 0 < t := div_pos hr (mul_pos (by norm_num) (by linarith [norm_nonneg u]))
          refine ⟨u, by simp [D], t, ht, ?_⟩
          apply hbr
          rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul,
            Real.norm_of_nonneg ht.le]
          have hden : 0 < 2 * (‖u‖ + 1) := mul_pos (by norm_num) (by linarith [norm_nonneg u])
          calc
            t * ‖u‖ = r * ‖u‖ / (2 * (‖u‖ + 1)) := by simp only [t]; ring
            _ < r * (‖u‖ + 1) / (2 * (‖u‖ + 1)) := by
                apply div_lt_div_of_pos_right _ hden
                nlinarith
            _ = r / 2 := by
                have hne : ‖u‖ + 1 ≠ 0 := by linarith [norm_nonneg u]
                field_simp [hne]
            _ < r := by linarith
        · refine ⟨u, by simp [D], w 1 - x 1, hpos, ?_⟩
          have : x + (w 1 - x 1) • u = w := by
            rw [← hdiff]
            abel
          rw [this]
          exact hw_int
