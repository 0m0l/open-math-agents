import OMAReductions.R_mo_190458_R1

open OMA.S_mo_190458 Filter
open scoped Topology BigOperators

namespace OMAH4
noncomputable section

-- A first-order log estimate suffices when applied to adjacent masses.
private theorem log_error {x : ℝ} (hx : |x| ≤ 1 / 2) :
    |Real.log (1 + x) - x| ≤ 2 * x ^ 2 := by
  have hx' := abs_le.mp hx
  have hpos : 0 < 1 + x := by linarith
  have hupper := Real.log_le_sub_one_of_pos hpos
  have hlower := Real.one_sub_inv_le_log_of_pos hpos
  have heq : x - (1 - (1 + x)⁻¹) = x ^ 2 / (1 + x) := by
    field_simp [hpos.ne']; ring
  have hbound : x ^ 2 / (1 + x) ≤ 2 * x ^ 2 := by
    apply (div_le_iff₀ hpos).2
    nlinarith [mul_nonneg (sq_nonneg x) (show 0 ≤ 1 + 2 * x by linarith)]
  exact abs_le.mpr ⟨by linarith, by nlinarith [sq_nonneg x]⟩

private theorem bin_pos {n k : ℕ} {p : ℝ} (hp : 0 < p) (hq : p < 1)
    (hk : k ≤ n) : 0 < binMass n p k := by
  unfold binMass
  exact mul_pos (mul_pos (pow_pos hp _) (pow_pos (sub_pos.mpr hq) _))
    (by exact_mod_cast Nat.choose_pos hk)

private theorem bin_succ {n i : ℕ} {p : ℝ} (hp : 0 < p) (hq : p < 1)
    (hi : i < n) :
    binMass n p (i + 1) / binMass n p i =
      (p * ((n : ℝ) - i)) / ((1 - p) * ((i : ℝ) + 1)) := by
  have hch : (n.choose (i + 1) : ℝ) * ((i : ℝ) + 1) =
      (n.choose i : ℝ) * ((n : ℝ) - i) := by
    have h := congrArg (fun a : ℕ => (a : ℝ)) (Nat.choose_succ_right_eq n i)
    simpa only [Nat.cast_mul, Nat.cast_add, Nat.cast_one, Nat.cast_sub hi.le] using h
  have hs : n - i = n - (i + 1) + 1 := by omega
  apply (div_eq_div_iff (bin_pos hp hq hi.le).ne'
    (mul_pos (sub_pos.mpr hq) (by positivity)).ne').2
  unfold binMass
  conv_rhs => rw [hs, pow_succ (1 - p)]
  rw [pow_succ p]
  calc
    _ = (p ^ i * (1 - p) ^ (n - (i + 1)) * p * (1 - p)) *
        ((n.choose (i + 1) : ℝ) * ((i : ℝ) + 1)) := by ring
    _ = _ := by rw [hch]; ring

private def adjusted (n : ℕ) (p : ℝ) (i : ℕ) : ℝ :=
  Real.log (binMass n p i) + ((i : ℝ) - n * p) ^ 2 / (2 * ((n : ℝ) * p * (1 - p)))

private def stepConstant (B : ℝ) : ℝ := 4 * (B + 1) ^ 2 + 1

private theorem scaled_error {B μ t d : ℝ} (hB : 1 ≤ B) (hμ : 0 < μ)
    (hs : 2 * (B + 1) ≤ Real.sqrt μ) (hd : μ ≤ d)
    (ht : |t| ≤ (B + 1) * Real.sqrt μ) :
    |t / d| ≤ 1 / 2 ∧ (t / d) ^ 2 ≤ (B + 1) ^ 2 / μ := by
  have hspos := Real.sqrt_pos.2 hμ
  have hdpos := hμ.trans_le hd
  have hsq := Real.sq_sqrt hμ.le
  have hB' : 0 ≤ B + 1 := by linarith
  have hz : |t / d| ≤ (B + 1) / Real.sqrt μ := by
    rw [abs_div, abs_of_pos hdpos, div_le_iff₀ hdpos]
    calc
      |t| ≤ (B + 1) * Real.sqrt μ := ht
      _ = (B + 1) / Real.sqrt μ * (Real.sqrt μ) ^ 2 := by
        field_simp [hspos.ne']
      _ = (B + 1) / Real.sqrt μ * μ := by rw [hsq]
      _ ≤ (B + 1) / Real.sqrt μ * d :=
        mul_le_mul_of_nonneg_left hd (div_nonneg hB' hspos.le)
  refine ⟨hz.trans ((div_le_iff₀ hspos).2 (by linarith)), ?_⟩
  have hh := pow_le_pow_left₀ (abs_nonneg (t / d)) hz 2
  simpa only [sq_abs, div_pow, hsq] using hh

private theorem adjusted_step {n i : ℕ} {p B : ℝ} (hp : 0 < p)
    (hp2 : p ≤ 1 / 2) (hi : i < n) (hB : 1 ≤ B)
    (hs : 2 * (B + 1) ≤ Real.sqrt ((n : ℝ) * p))
    (hw : |(i : ℝ) - (n : ℝ) * p| ≤ B * Real.sqrt ((n : ℝ) * p)) :
    |adjusted n p (i + 1) - adjusted n p i| ≤ stepConstant B / ((n : ℝ) * p) := by
  let μ : ℝ := n * p
  let ν : ℝ := n * (1 - p)
  have hn : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hq : 0 < 1 - p := by linarith
  have hμ : 0 < μ := mul_pos hn hp
  have hν : 0 < ν := mul_pos hn hq
  have hμν : μ ≤ ν := mul_le_mul_of_nonneg_left (by linarith) hn.le
  let u : ℝ := (μ - i) / ν
  let w : ℝ := ((i : ℝ) + 1 - μ) / μ
  have huw := scaled_error hB hμ hs hμν (t := μ - (i : ℝ)) (by
    rw [abs_sub_comm]
    exact hw.trans (by nlinarith [Real.sqrt_nonneg μ]))
  have hww := scaled_error hB hμ hs le_rfl (t := (i : ℝ) + 1 - μ) (by
    rw [show (i : ℝ) + 1 - μ = ((i : ℝ) - μ) + 1 by ring]
    calc
      _ ≤ |(i : ℝ) - μ| + |(1 : ℝ)| := abs_add_le _ _
      _ ≤ (B + 1) * Real.sqrt μ := by
        rw [abs_one]
        change |(i : ℝ) - μ| ≤ B * Real.sqrt μ at hw
        change 2 * (B + 1) ≤ Real.sqrt μ at hs
        nlinarith)
  change |u| ≤ 1 / 2 ∧ u ^ 2 ≤ _ at huw
  change |w| ≤ 1 / 2 ∧ w ^ 2 ≤ _ at hww
  have hu0 : 0 < 1 + u := by linarith [(abs_le.mp huw.1).1]
  have hw0 : 0 < 1 + w := by linarith [(abs_le.mp hww.1).1]
  have hratio : binMass n p (i + 1) / binMass n p i = (1 + u) / (1 + w) := by
    rw [bin_succ hp (by linarith) hi]
    dsimp [u, w, μ, ν] at *
    field_simp [hn.ne', hp.ne', hq.ne'] <;> ring
  have hlog : Real.log (binMass n p (i + 1)) - Real.log (binMass n p i) =
      Real.log (1 + u) - Real.log (1 + w) := by
    rw [← Real.log_div (bin_pos hp (by linarith) (by omega : i + 1 ≤ n)).ne'
      (bin_pos hp (by linarith) hi.le).ne', hratio, Real.log_div hu0.ne' hw0.ne']
  let δ : ℝ := (((i : ℝ) + 1 - μ) ^ 2 - ((i : ℝ) - μ) ^ 2) / (2 * (μ * (1 - p)))
  have hδ : u - w + δ = 1 / (2 * ν) - 1 / (2 * μ) := by
    dsimp [u, w, δ, μ, ν]
    field_simp [hn.ne', hp.ne', hq.ne'] <;> ring
  have hcorr : |u - w + δ| ≤ 1 / μ := by
    rw [hδ, abs_of_nonpos (sub_nonpos.mpr (one_div_le_one_div_of_le (by positivity)
      (mul_le_mul_of_nonneg_left hμν (by norm_num))))]
    have hhalf : 1 / (2 * μ) ≤ 1 / μ :=
      one_div_le_one_div_of_le hμ (by linarith)
    linarith [show 0 ≤ 1 / (2 * ν) by positivity]
  have heq : adjusted n p (i + 1) - adjusted n p i =
      (Real.log (1 + u) - u) - (Real.log (1 + w) - w) + (u - w + δ) := by
    calc
      _ = (Real.log (binMass n p (i + 1)) - Real.log (binMass n p i)) + δ := by
        simp only [adjusted, Nat.cast_add, Nat.cast_one, δ, μ, sub_div]
        ring
      _ = _ := by rw [hlog]; ring
  rw [heq]
  calc
    _ ≤ |Real.log (1 + u) - u| + |Real.log (1 + w) - w| + |u - w + δ| := by
      refine (abs_add_le _ _).trans (add_le_add ?_ le_rfl)
      simpa only [sub_eq_add_neg, abs_neg] using
        (abs_add_le (Real.log (1 + u) - u) (-(Real.log (1 + w) - w)))
    _ ≤ 2 * u ^ 2 + 2 * w ^ 2 + 1 / μ :=
      add_le_add (add_le_add (log_error huw.1) (log_error hww.1)) hcorr
    _ ≤ 2 * ((B + 1) ^ 2 / μ) + 2 * ((B + 1) ^ 2 / μ) + 1 / μ :=
      add_le_add (add_le_add (mul_le_mul_of_nonneg_left huw.2 (by norm_num : 0 ≤ (2 : ℝ)))
        (mul_le_mul_of_nonneg_left hww.2 (by norm_num : 0 ≤ (2 : ℝ)))) le_rfl
    _ = _ := by unfold stepConstant; ring

private def coordConstant (B : ℝ) : ℝ := 2 * B * stepConstant B

-- Telescoping the adjacent estimate across a central window.
private theorem adjusted_interval {n a b : ℕ} {p B : ℝ} (hp : 0 < p)
    (hp2 : p ≤ 1 / 2) (hn : 0 < n) (hB : 1 ≤ B)
    (hs : 2 * (B + 1) ≤ Real.sqrt ((n : ℝ) * p))
    (ha : |(a : ℝ) - n * p| ≤ B * Real.sqrt ((n : ℝ) * p))
    (hb : |(b : ℝ) - n * p| ≤ B * Real.sqrt ((n : ℝ) * p)) (hab : a ≤ b) :
    |adjusted n p b - adjusted n p a| ≤ coordConstant B / Real.sqrt ((n : ℝ) * p) := by
  let μ : ℝ := n * p
  let s := Real.sqrt μ
  have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
  have hμ : 0 < μ := mul_pos hn' hp
  have hμn : μ ≤ (n : ℝ) / 2 := by
    simpa only [μ, div_eq_mul_inv, one_mul] using mul_le_mul_of_nonneg_left hp2 hn'.le
  have hs0 : 0 < s := Real.sqrt_pos.2 hμ
  have hs2 : s ^ 2 = μ := Real.sq_sqrt hμ.le
  change 2 * (B + 1) ≤ s at hs
  change |(a : ℝ) - μ| ≤ B * s at ha
  change |(b : ℝ) - μ| ≤ B * s at hb
  have hwidth : B * s ≤ μ / 2 := by
    nlinarith [mul_nonneg hs0.le (show 0 ≤ s / 2 - B by linarith)]
  have hbn : b ≤ n := by
    have hb' := (abs_le.mp hb).2
    have : (b : ℝ) ≤ n := by linarith
    exact_mod_cast this
  have hD : 0 ≤ stepConstant B := by unfold stepConstant; positivity
  have htot : ∑ i ∈ Finset.Ico a b, (adjusted n p (i + 1) - adjusted n p i) =
      adjusted n p b - adjusted n p a := by
    rw [Finset.sum_Ico_eq_sub _ hab, Finset.sum_range_sub, Finset.sum_range_sub]
    ring
  rw [← htot]
  calc
    _ ≤ ∑ i ∈ Finset.Ico a b, |adjusted n p (i + 1) - adjusted n p i| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _i ∈ Finset.Ico a b, stepConstant B / μ := by
      apply Finset.sum_le_sum
      intro i hi
      obtain ⟨hai, hib⟩ := Finset.mem_Ico.mp hi
      have hai' : (a : ℝ) ≤ i := by exact_mod_cast hai
      have hib' : (i : ℝ) ≤ b := by exact_mod_cast hib.le
      have hw : |(i : ℝ) - μ| ≤ B * s :=
        abs_le.mpr ⟨by linarith [(abs_le.mp ha).1], by linarith [(abs_le.mp hb).2]⟩
      exact adjusted_step hp hp2 (hib.trans_le hbn) hB hs hw
    _ = ((b : ℝ) - a) * (stepConstant B / μ) := by
      rw [Finset.sum_const, nsmul_eq_mul, Nat.card_Ico, Nat.cast_sub hab]
    _ ≤ (2 * B * s) * (stepConstant B / μ) := by
      apply mul_le_mul_of_nonneg_right _ (div_nonneg hD hμ.le)
      linarith [(abs_le.mp hb).2, (abs_le.mp ha).1]
    _ = coordConstant B / s := by
      unfold coordConstant
      rw [← hs2]
      field_simp [hs0.ne']

private theorem adjusted_bound {n a b : ℕ} {p B : ℝ} (hp : 0 < p)
    (hp2 : p ≤ 1 / 2) (hn : 0 < n) (hB : 1 ≤ B)
    (hs : 2 * (B + 1) ≤ Real.sqrt ((n : ℝ) * p))
    (ha : |(a : ℝ) - n * p| ≤ B * Real.sqrt ((n : ℝ) * p))
    (hb : |(b : ℝ) - n * p| ≤ B * Real.sqrt ((n : ℝ) * p)) :
    |adjusted n p a - adjusted n p b| ≤ coordConstant B / Real.sqrt ((n : ℝ) * p) := by
  rcases le_total a b with h | h
  · rw [abs_sub_comm]
    exact adjusted_interval hp hp2 hn hB hs ha hb h
  · exact adjusted_interval hp hp2 hn hB hs hb ha h

private theorem prob_eq (j : ℕ) : prob j = 1 / (2 : ℝ) ^ (j + 1) := by
  rw [prob, div_pow, one_pow]

private theorem prob_pos (j : ℕ) : 0 < prob j := by
  rw [prob_eq]
  positivity

private theorem prob_half (j : ℕ) : prob j ≤ 1 / 2 := by
  rw [prob_eq]
  exact one_div_le_one_div_of_le (by norm_num) (by
    simpa using (pow_le_pow_right₀ (show (1 : ℝ) ≤ 2 by norm_num) (show 1 ≤ j + 1 by omega)))

private theorem mode_dist (n j : ℕ) : |(mode n j : ℝ) - n * prob j| ≤ 1 := by
  let d : ℕ := 2 ^ (j + 1)
  let m := mode n j
  have hd : 0 < d := by dsimp [d]; positivity
  have hd' : 0 < (d : ℝ) := by exact_mod_cast hd
  have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hu : m * d ≤ n + 1 := Nat.div_mul_le_self _ _
  have hl : n + 1 < (m + 1) * d := by
    have hre := Nat.mod_add_div (n + 1) d
    have hrem := Nat.mod_lt (n + 1) hd
    change (n + 1) % d + d * m = n + 1 at hre
    rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm m d]
    omega
  have hu' : (m : ℝ) * d ≤ (n : ℝ) + 1 := by exact_mod_cast hu
  have hl' : (n : ℝ) + 1 < ((m : ℝ) + 1) * d := by exact_mod_cast hl
  have he : prob j = 1 / (d : ℝ) := by rw [prob_eq]; norm_cast
  rw [he, mul_one_div]
  change |(m : ℝ) - (n : ℝ) / d| ≤ 1
  apply abs_le.mpr
  constructor
  · have hh : (n : ℝ) / d ≤ (m : ℝ) + 1 := (div_le_iff₀ hd').2 (by linarith)
    linarith
  · have hh : (m : ℝ) ≤ ((n : ℝ) / d) + 1 := by
      have hh : (m : ℝ) ≤ ((n : ℝ) + d) / d := (le_div_iff₀ hd').2 (by linarith)
      rwa [add_div, div_self hd'.ne'] at hh
    linarith

private theorem dim_pow {n : ℕ} (hn : 0 < n) : (2 : ℝ) ^ (dim n) ≤ Real.sqrt n := by
  have h : 2 * dim n ≤ Nat.log 2 n := by unfold dim; omega
  have hd : (2 : ℕ) ^ (2 * dim n) ≤ n :=
    (Nat.pow_le_pow_right (by decide : 0 < (2 : ℕ)) h).trans
      (Nat.pow_log_le_self 2 hn.ne')
  apply (sq_le_sq₀ (by positivity) (Real.sqrt_nonneg _)).1
  rw [Real.sq_sqrt (Nat.cast_nonneg n), ← pow_mul, Nat.mul_comm (dim n) 2]
  exact_mod_cast hd

private theorem mean_ge {n j : ℕ} (hn : 0 < n) (hj : j < dim n) :
    Real.sqrt n ≤ (n : ℝ) * prob j := by
  rw [prob_eq, mul_one_div]
  apply (le_div_iff₀ (by positivity : 0 < (2 : ℝ) ^ (j + 1))).2
  calc
    _ ≤ Real.sqrt n * Real.sqrt n := mul_le_mul_of_nonneg_left
      ((pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (by omega : j + 1 ≤ dim n)).trans
        (dim_pow hn)) (Real.sqrt_nonneg _)
    _ = _ := Real.mul_self_sqrt (Nat.cast_nonneg n)

private theorem geom_bound (d : ℕ) :
    ∑ j ∈ Finset.range d, Real.sqrt 2 ^ (j + 1) ≤ 4 * Real.sqrt 2 ^ d := by
  have hr0 : 0 ≤ Real.sqrt 2 := Real.sqrt_nonneg _
  have hr2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hr : 4 / 3 ≤ Real.sqrt 2 := by
    apply (sq_le_sq₀ (by norm_num) hr0).1
    rw [hr2]
    norm_num
  induction d with
  | zero => simp
  | succ d ih =>
      rw [Finset.sum_range_succ]
      have hm := mul_le_mul_of_nonneg_right hr (pow_nonneg hr0 d)
      rw [pow_succ (Real.sqrt 2) d]
      linarith

private theorem sum_recip_sqrt {n : ℕ} (hn : 0 < n) :
    ∑ j ∈ Finset.range (dim n), 1 / Real.sqrt ((n : ℝ) * prob j) ≤
      4 / Real.sqrt (Real.sqrt n) := by
  have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
  have hs := Real.sqrt_pos.2 hn'
  have ht := Real.sqrt_pos.2 hs
  have hr (j : ℕ) : Real.sqrt ((n : ℝ) * prob j) = Real.sqrt n / Real.sqrt 2 ^ (j + 1) := by
    have he : (Real.sqrt 2 ^ (j + 1)) ^ 2 = (2 : ℝ) ^ (j + 1) := by
      rw [← pow_mul, Nat.mul_comm (j + 1) 2, pow_mul, Real.sq_sqrt (by norm_num : 0 ≤ (2 : ℝ))]
    rw [prob_eq, mul_one_div, Real.sqrt_div (Nat.cast_nonneg n), ← he, Real.sqrt_sq (by positivity)]
  simp_rw [hr, one_div_div]
  rw [← show (∑ j ∈ Finset.range (dim n), Real.sqrt 2 ^ (j + 1)) / Real.sqrt n =
      (∑ j ∈ Finset.range (dim n), Real.sqrt 2 ^ (j + 1) / Real.sqrt n) by
    simp only [div_eq_mul_inv, Finset.sum_mul]]
  have hh : Real.sqrt 2 ^ dim n ≤ Real.sqrt (Real.sqrt n) := by
    apply (sq_le_sq₀ (by positivity) ht.le).1
    rw [Real.sq_sqrt hs.le, ← pow_mul, Nat.mul_comm (dim n) 2, pow_mul,
      Real.sq_sqrt (by norm_num : 0 ≤ (2 : ℝ))]
    exact dim_pow hn
  calc
    _ ≤ (4 * Real.sqrt 2 ^ dim n) / Real.sqrt n :=
      div_le_div_of_nonneg_right (geom_bound _) hs.le
    _ ≤ (4 * Real.sqrt (Real.sqrt n)) / Real.sqrt n :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hh (by norm_num)) hs.le
    _ = _ := by
      apply (div_eq_div_iff hs.ne' ht.ne').2
      rw [mul_assoc, Real.mul_self_sqrt hs.le]

private theorem window_le {n k : ℕ} {p B : ℝ} (hp : 0 < p) (hp2 : p ≤ 1 / 2)
    (hn : 0 < n) (hs : 2 * (B + 1) ≤ Real.sqrt ((n : ℝ) * p))
    (hw : |(k : ℝ) - n * p| ≤ B * Real.sqrt ((n : ℝ) * p)) : k ≤ n := by
  let μ : ℝ := n * p
  let s := Real.sqrt μ
  have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
  have hμ : 0 < μ := mul_pos hn' hp
  have hμn : μ ≤ (n : ℝ) / 2 := by
    simpa only [μ, div_eq_mul_inv, one_mul] using mul_le_mul_of_nonneg_left hp2 hn'.le
  have hs2 : s ^ 2 = μ := Real.sq_sqrt hμ.le
  have hs0 : 0 ≤ s := Real.sqrt_nonneg μ
  change 2 * (B + 1) ≤ s at hs
  change |(k : ℝ) - μ| ≤ B * s at hw
  have hwidth : B * s ≤ μ / 2 := by
    nlinarith [mul_nonneg hs0 (show 0 ≤ s / 2 - B by linarith)]
  have hh : (k : ℝ) ≤ (n : ℝ) := by linarith [(abs_le.mp hw).2]
  exact_mod_cast hh

private theorem log_comparison {n : ℕ} (k : ℕ → ℕ)
    (hk : ∀ j < dim n, k j ≤ n) (hm : ∀ j < dim n, mode n j ≤ n) :
    (cylinder n prob k (dim n) / cylinder n prob (mode n) (dim n)) / gaussRatio n k =
      Real.exp (∑ j ∈ Finset.range (dim n),
        (adjusted n (prob j) (k j) - adjusted n (prob j) (mode n j))) := by
  have hk' : ∀ j ∈ Finset.range (dim n), 0 < binMass n (prob j) (k j) := by
    intro j hj
    exact bin_pos (prob_pos j) ((prob_half j).trans_lt (by norm_num)) (hk j (Finset.mem_range.mp hj))
  have hm' : ∀ j ∈ Finset.range (dim n), 0 < binMass n (prob j) (mode n j) := by
    intro j hj
    exact bin_pos (prob_pos j) ((prob_half j).trans_lt (by norm_num)) (hm j (Finset.mem_range.mp hj))
  have hK : 0 < cylinder n prob k (dim n) := Finset.prod_pos hk'
  have hM : 0 < cylinder n prob (mode n) (dim n) := Finset.prod_pos hm'
  have hG : 0 < gaussRatio n k := Real.exp_pos _
  rw [← Real.exp_log (div_pos (div_pos hK hM) hG)]
  congr 1
  rw [Real.log_div (div_pos hK hM).ne' hG.ne', Real.log_div hK.ne' hM.ne', gaussRatio, Real.log_exp]
  unfold cylinder
  rw [Real.log_prod (fun j hj => (hk' j hj).ne'), Real.log_prod (fun j hj => (hm' j hj).ne'),
    Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro j _
  unfold adjusted variance
  simp only [div_eq_mul_inv, mul_inv_rev]
  ring

end
end OMAH4

open OMAH4 in
theorem OMA.solution : OMA.R_mo_190458_R1.H4 := by
  intro A hA
  let B := A + 1
  let K := coordConstant B
  let L := 4 * K
  have hB : 1 ≤ B := by dsimp [B]; linarith
  have hK : 0 < K := by dsimp [K, coordConstant, stepConstant]; positivity
  have hL : 0 < L := by dsimp [L]; positivity
  refine ⟨2 * L, by positivity, ?_⟩
  have hT : Tendsto (fun n : ℕ => Real.sqrt (Real.sqrt (n : ℝ))) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)
  have hLarge : ∀ᶠ n : ℕ in atTop, max (2 * (B + 1)) L ≤ Real.sqrt (Real.sqrt (n : ℝ)) :=
    hT.eventually (eventually_ge_atTop _)
  filter_upwards [eventually_ge_atTop (1 : ℕ), hLarge] with n hn hlarge
  intro k hk
  have hn' : 0 < n := hn
  have hnR : 0 < (n : ℝ) := by exact_mod_cast hn'
  have ht : 0 < Real.sqrt (Real.sqrt (n : ℝ)) := Real.sqrt_pos.2 (Real.sqrt_pos.2 hnR)
  have hwindows (j : ℕ) (hj : j < dim n) :
      (2 * (B + 1) ≤ Real.sqrt ((n : ℝ) * prob j)) ∧
      (|(k j : ℝ) - (n : ℝ) * prob j| ≤ B * Real.sqrt ((n : ℝ) * prob j)) ∧
      (|(mode n j : ℝ) - (n : ℝ) * prob j| ≤ B * Real.sqrt ((n : ℝ) * prob j)) := by
    let μ : ℝ := n * prob j
    have hμ : 0 < μ := mul_pos hnR (prob_pos j)
    have hs : 2 * (B + 1) ≤ Real.sqrt μ :=
      ((le_max_left _ _).trans hlarge).trans (Real.sqrt_le_sqrt (mean_ge hn' hj))
    have hv : variance n j ≤ μ := by
      show μ * (1 - prob j) ≤ μ
      nlinarith [mul_nonneg hμ.le (prob_pos j).le]
    refine ⟨hs, ?_, ?_⟩
    · calc
        _ ≤ A * Real.sqrt (variance n j) := hk j hj
        _ ≤ A * Real.sqrt μ := mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hv) hA.le
        _ ≤ B * Real.sqrt μ := mul_le_mul_of_nonneg_right (by dsimp [B]; linarith) (Real.sqrt_nonneg _)
    · refine (mode_dist n j).trans ?_
      have h1 : 1 ≤ Real.sqrt μ := by linarith
      simpa only [one_mul] using mul_le_mul hB h1 (by norm_num) (by linarith : 0 ≤ B)
  rw [log_comparison k
    (fun j hj => window_le (prob_pos j) (prob_half j) hn' (hwindows j hj).1 (hwindows j hj).2.1)
    (fun j hj => window_le (prob_pos j) (prob_half j) hn' (hwindows j hj).1 (hwindows j hj).2.2)]
  let S := ∑ j ∈ Finset.range (dim n), (adjusted n (prob j) (k j) - adjusted n (prob j) (mode n j))
  change |Real.exp S - 1| ≤ _
  have herr : |S| ≤ L / Real.sqrt (Real.sqrt (n : ℝ)) := by
    dsimp only [S]
    calc
      _ ≤ ∑ j ∈ Finset.range (dim n), |adjusted n (prob j) (k j) - adjusted n (prob j) (mode n j)| :=
        Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ j ∈ Finset.range (dim n), K * (1 / Real.sqrt ((n : ℝ) * prob j)) := by
        apply Finset.sum_le_sum
        intro j hj
        obtain ⟨hs, hc, hm⟩ := hwindows j (Finset.mem_range.mp hj)
        rw [mul_one_div]
        exact adjusted_bound (prob_pos j) (prob_half j) hn' hB hs hc hm
      _ = K * (∑ j ∈ Finset.range (dim n), 1 / Real.sqrt ((n : ℝ) * prob j)) := by
        rw [Finset.mul_sum]
      _ ≤ _ := by
        calc
          _ ≤ K * (4 / Real.sqrt (Real.sqrt (n : ℝ))) :=
            mul_le_mul_of_nonneg_left (sum_recip_sqrt hn') hK.le
          _ = _ := by dsimp [L]; ring
  have hsmall : |S| ≤ 1 := herr.trans ((div_le_iff₀ ht).2 (by
    simpa only [one_mul] using (le_max_right (2 * (B + 1)) L).trans hlarge))
  calc
    _ ≤ 2 * |S| := Real.abs_exp_sub_one_le hsmall
    _ ≤ _ := by simpa only [mul_div_assoc] using mul_le_mul_of_nonneg_left herr (by norm_num : 0 ≤ (2 : ℝ))
