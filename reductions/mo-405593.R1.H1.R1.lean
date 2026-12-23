import OMAReductions.R_mo_405593_R1

/-!
For the multiplication-table polynomial, each finite geometric row is the difference
of an infinite row and its tail. In the closed disk of radius n/(n+1), the positive
real parts of the infinite rows and the constant row dominate all the tails.
Consequently only the boundary annulus needs testing. Real positivity and conjugation
reduce the remaining root exclusions to the upper half of that annulus. Its right
and left quarters contain the respective resonances near 1 and -1.
-/
-- Credit: @i-qedaudit

namespace OMA.R_mo_405593_R1_H1_R1
open Polynomial Finset OMA.S_mo_405593

/-- Exclude zeros in the right quarter of the upper boundary annulus. -/
def H1 : Prop := ∀ (n : ℕ) (z : ℂ), 0 < n → (n : ℝ) / (n + 1) < ‖z‖ → ‖z‖ < 1 →
    0 < z.im → 0 ≤ z.re → (erdosPoly n).aeval z ≠ 0

/-- Exclude zeros in the left quarter, where the odd geometric rows alternate near -1. -/
def H2 : Prop := ∀ (n : ℕ) (z : ℂ), 0 < n → (n : ℝ) / (n + 1) < ‖z‖ → ‖z‖ < 1 →
    0 < z.im → z.re < 0 → (erdosPoly n).aeval z ≠ 0

private theorem small_geometric_sum (q : ℝ) (hq0 : 0 ≤ q) (hq : 2*q ≤ 1) (n : ℕ) :
    ∑ j ∈ range n, q ^ (j + 1) ≤ 1 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ']
    have eq : ∑ j ∈ range n, q ^ (j + 1 + 1) = q * ∑ j ∈ range n, q ^ (j + 1) := by
      rw [mul_sum]
      exact sum_congr rfl fun j _ => pow_succ' q (j + 1)
    rw [eq]
    simp only [Nat.zero_add, pow_one]
    nlinarith [mul_nonneg hq0 (sub_nonneg.mpr ih)]

/-- Throughout the closed disk of radius n/(n+1), the real part is strictly positive. -/
theorem disk_positive {n : ℕ} (hn : 0 < n) (z : ℂ)
    (disk : ‖z‖ ≤ (n : ℝ) / (n + 1)) : 0 < ((erdosPoly n).aeval z).re := by
  let r := ‖z‖
  have r0 : 0 ≤ r := norm_nonneg _
  have δ : 1 ≤ ((n : ℝ) + 1) * (1 - r) := by
    have d := (le_div_iff₀ (show (0 : ℝ) < n + 1 by positivity)).mp disk
    change r * ((n : ℝ) + 1) ≤ n at d
    linarith
  have r1 : r < 1 := by
    apply lt_of_le_of_lt disk
    apply (div_lt_one (by positivity)).mpr
    linarith
  let q := r ^ (n + 1)
  have q0 : 0 ≤ q := pow_nonneg r0 _
  have qhalf : 2 * q ≤ 1 := by
    have h : ((n : ℝ) + 1) * q ≤ ∑ j ∈ range (n+1), r ^ j := calc
      _ = ∑ _j ∈ range (n+1), q := by simp
      _ ≤ _ := sum_le_sum fun j hj => pow_le_pow_of_le_one r0 r1.le (mem_range.mp hj).le
    have h' := (mul_le_mul_of_nonneg_right h (sub_nonneg.mpr r1.le)).trans_eq (geom_sum_mul_neg r _)
    change _ ≤ 1 - q at h'
    nlinarith [mul_nonneg q0 (sub_nonneg.mpr δ)]
  have sep (i : ℕ) : 1 - r ≤ ‖(1 : ℂ) - z ^ (i + 1)‖ := by
    have hi : r ^ (i + 1) ≤ r := by
      simpa using pow_le_pow_of_le_one r0 r1.le (show 1 ≤ i + 1 by omega)
    have h := norm_sub_norm_le (1 : ℂ) (z ^ (i + 1))
    rw [norm_one, norm_pow] at h
    exact (sub_le_sub_left hi _).trans h
  have den (i : ℕ) : (1 : ℂ) - z ^ (i + 1) ≠ 0 :=
    norm_pos_iff.mp (lt_of_lt_of_le (by linarith : 0 < 1-r) (sep i))
  have positive (i : ℕ) : 0 < ((1 - z ^ (i+1))⁻¹).re := by
    rw [Complex.inv_re, Complex.sub_re, Complex.one_re]
    apply div_pos _ (Complex.normSq_pos.mpr (den i))
    have h := Complex.re_le_norm (z ^ (i+1))
    rw [norm_pow] at h
    exact sub_pos.mpr (h.trans_lt (pow_lt_one₀ r0 r1 (by omega)))
  let A := ∑ i ∈ range n, (1 - z ^ (i + 1))⁻¹
  let B := ∑ i ∈ range n, (z ^ (i + 1)) ^ (n + 1) / (1 - z ^ (i + 1))
  have eval : (erdosPoly n).aeval z = ((n : ℂ) + 1) + A - B := by
    have orig : (erdosPoly n).aeval z =
        ∑ i ∈ range (n + 1), ∑ j ∈ range (n + 1), (z ^ i) ^ j := by
      simp [erdosPoly, pow_mul]
    rw [orig, sum_range_succ']
    simp only [pow_zero, one_pow, sum_const, card_range, nsmul_eq_mul, mul_one, Nat.cast_add,
      Nat.cast_one]
    have geom (i : ℕ) : (∑ j ∈ range (n + 1), (z ^ (i + 1)) ^ j) =
        (1 - z ^ (i + 1))⁻¹ - (z ^ (i + 1)) ^ (n + 1) / (1 - z ^ (i + 1)) := by
      rw [← one_div, ← sub_div]
      exact (eq_div_iff (den i)).mpr (geom_sum_mul_neg _ _)
    simp_rw [geom]
    rw [sum_sub_distrib]
    dsimp only [A,B]
    ring
  have apos : 0 < A.re := by
    dsimp only [A]
    rw [Complex.re_sum]
    exact sum_pos (fun i _ => positive i) (nonempty_range_iff.mpr (by omega))
  have bound : ‖B‖ ≤ n + 1 := calc
    _ ≤ ∑ i ∈ range n, ‖(z ^ (i + 1)) ^ (n + 1) / (1 - z ^ (i + 1))‖ := norm_sum_le _ _
    _ ≤ ∑ i ∈ range n, q ^ (i+1) / (1-r) := by
      apply sum_le_sum
      intro i _
      rw [norm_div, norm_pow, norm_pow]
      have same : (‖z‖ ^ (i+1)) ^ (n+1) = q ^ (i+1) := by
        simp only [q, r, ← pow_mul, Nat.mul_comm (i+1) (n+1)]
      rw [same]
      exact div_le_div_of_nonneg_left (pow_nonneg q0 _) (sub_pos.mpr r1) (sep i)
    _ = (∑ i ∈ range n, q ^ (i+1)) / (1-r) := (sum_div _ _ _).symm
    _ ≤ 1 / (1-r) := by gcongr; exact small_geometric_sum q q0 qhalf n
    _ ≤ n + 1 := (div_le_iff₀ (sub_pos.mpr r1)).mpr δ
  rw [eval, Complex.sub_re, Complex.add_re, Complex.add_re, Complex.natCast_re, Complex.one_re]
  linarith [(Complex.re_le_norm B).trans bound]



private theorem eval_zero (n : ℕ) : (erdosPoly n).aeval (0 : ℂ) = 2 * (n : ℂ) + 1 := by
  simp only [erdosPoly, sum_range_succ', Nat.mul_zero, Nat.zero_mul, pow_zero,
    sum_add_distrib]
  simp
  ring

private theorem measure_of_exterior (p : ℂ[X]) (outside : ∀ z ∈ p.roots, 1 ≤ ‖z‖) :
    p.mahlerMeasure = ‖p.eval 0‖ := by
  have hmap : p.roots.map (fun z => max 1 ‖z‖) = p.roots.map norm :=
    Multiset.map_congr rfl fun z hz => max_eq_right (outside z hz)
  have hprod (s : Multiset ℂ) :
      ‖(s.map (fun z => (0 : ℂ) - z)).prod‖ = (s.map norm).prod := by
    induction s using Multiset.induction_on with
    | empty => simp
    | cons a s ih => simpa only [Multiset.map_cons, Multiset.prod_cons, norm_mul,
        zero_sub, norm_neg] using congrArg (‖a‖ * ·) ih
  rw [p.mahlerMeasure_eq_leadingCoeff_mul_prod_roots, hmap,
    (IsAlgClosed.splits p).eval_eq_prod_roots, norm_mul, hprod]

theorem main : H1 → H2 → OMA.R_mo_405593_R1.H1 := by
  intro right left n hn
  let p := (erdosPoly n).map (algebraMap ℚ ℂ)
  have upper {z : ℂ} (ha : (n : ℝ) / (n + 1) < ‖z‖) (hi : ‖z‖ < 1) (hy : 0 < z.im) :
      (erdosPoly n).aeval z ≠ 0 := by
    rcases le_or_gt 0 z.re with hx | hx
    · exact right n z hn ha hi hy hx
    · exact left n z hn ha hi hy hx
  have hout (z : ℂ) (hz : z ∈ p.roots) : 1 ≤ ‖z‖ := by
    by_contra! hi
    have he : (erdosPoly n).aeval z = 0 := by
      simpa only [p, IsRoot, eval_map_algebraMap] using isRoot_of_mem_roots hz
    rcases le_or_gt ‖z‖ ((n : ℝ) / (n + 1)) with hd | ha
    · have h := disk_positive hn z hd
      simp [he] at h
    rcases lt_trichotomy 0 z.im with hy | hy | hy
    · exact upper ha hi hy he
    · have hreal : algebraMap ℝ ℂ z.re = z := by
        apply Complex.ext <;> simp [hy.symm]
      have hlow := (abs_le.mp (Complex.abs_re_le_norm z)).1
      have pos := Erdos405593.positive_of_neg_one_le (n := n) (x := z.re) (by linarith)
      have e' : (erdosPoly n).aeval (algebraMap ℝ ℂ z.re) = 0 := by rw [hreal, he]
      exact pos.ne' (by simpa only [aeval_algebraMap_eq_zero_iff] using e')
    · let w := (starRingEnd ℂ) z
      have hnw : ‖w‖ = ‖z‖ := Complex.norm_conj z
      have hiw : 0 < w.im := by simpa [w] using neg_pos.mpr hy
      have ew : (erdosPoly n).aeval w = 0 := by
        have h := congrArg (starRingEnd ℂ) he
        simpa [w, erdosPoly, map_sum, map_pow] using h
      exact upper (hnw ▸ ha) (hnw ▸ hi) hiw ew
  change p.mahlerMeasure ≤ _
  rw [measure_of_exterior p hout]
  change ‖((erdosPoly n).map (algebraMap ℚ ℂ)).eval 0‖ ≤ _
  rw [eval_map_algebraMap, eval_zero]
  rw [show 2 * (n : ℂ) + 1 = ((2 * n + 1 : ℕ) : ℂ) by push_cast; rfl, Complex.norm_natCast]
  push_cast
  rfl

end OMA.R_mo_405593_R1_H1_R1
