import OMAStatements.S_mo_396914
import Mathlib

namespace OMA.P_mo_396914

open OMA.S_mo_396914.HankelMinors OMA.S_mo_396914.HankelOneSided

theorem sm1 {α : Type*} [Preorder α] (x : α) : StrictMono ![x] :=
  Fin.strictMono_iff_lt_succ.2 (fun i => i.elim0)

theorem sm2 {α : Type*} [Preorder α] {x y : α} (h : x < y) : StrictMono ![x, y] := by
  refine Fin.strictMono_iff_lt_succ.2 (fun i => ?_)
  fin_cases i
  simpa using h

theorem entry_nonneg {ι κ : Type*} [LinearOrder ι] [LinearOrder κ] {M : ι → κ → ℝ}
    (h : TN M) (i : ι) (j : κ) : 0 ≤ M i j := by
  have := h 1 ![i] ![j] (sm1 i) (sm1 j)
  change 0 ≤ (Matrix.of fun (x y : Fin 1) => M (![i] x) (![j] y)).det at this
  rw [Matrix.det_unique] at this
  simpa using this

theorem minor2 {ι κ : Type*} [LinearOrder ι] [LinearOrder κ] {M : ι → κ → ℝ}
    (h : TN M) {i k : ι} {j l : κ} (hik : i < k) (hjl : j < l) :
    0 ≤ M i j * M k l - M i l * M k j := by
  have := h 2 ![i, k] ![j, l] (sm2 hik) (sm2 hjl)
  change 0 ≤ (Matrix.of fun (x y : Fin 2) => M (![i, k] x) (![j, l] y)).det at this
  rw [Matrix.det_fin_two] at this
  simpa using this

theorem det_lowrank {k m : ℕ} (hk : m < k) (U : Matrix (Fin k) (Fin m) ℝ)
    (V : Matrix (Fin m) (Fin k) ℝ) : (U * V).det = 0 := by
  by_contra h
  have h1 : (U * V).rank = k := by
    have := Matrix.rank_of_isUnit (U * V) ((Matrix.isUnit_iff_isUnit_det _).mpr (Ne.isUnit h))
    simpa using this
  have h2 : (U * V).rank ≤ m := (Matrix.rank_mul_le_left U V).trans (Matrix.rank_le_width U)
  omega

theorem tn_rank1 {ι κ : Type*} [LinearOrder ι] [LinearOrder κ] {M : ι → κ → ℝ}
    (u : ι → ℝ) (v : κ → ℝ) (hu : ∀ i, 0 ≤ u i) (hv : ∀ j, 0 ≤ v j)
    (hM : ∀ i j, M i j = u i * v j) : TN M := by
  intro k rows cols _ _
  change 0 ≤ (Matrix.of fun i j => M (rows i) (cols j)).det
  rcases k with _ | _ | k
  · simp [Matrix.det_isEmpty]
  · show 0 ≤ (Matrix.of fun (i j : Fin 1) => M (rows i) (cols j)).det
    rw [Matrix.det_unique]
    simp only [Matrix.of_apply, hM]
    exact mul_nonneg (hu _) (hv _)
  · have : (Matrix.of fun i j => M (rows i) (cols j) : Matrix (Fin (k + 2)) (Fin (k + 2)) ℝ) =
        (Matrix.of fun i (_ : Fin 1) => u (rows i)) * (Matrix.of fun (_ : Fin 1) j => v (cols j)) := by
      ext i j
      simp [Matrix.mul_apply, hM]
    rw [this, det_lowrank (by omega)]

theorem tn_rank2 {ι κ : Type*} [LinearOrder ι] [LinearOrder κ] {M : ι → κ → ℝ}
    (c : ℝ) (w : ι → ℝ) (z : κ → ℝ) (hc : 0 ≤ c) (hw : Monotone w) (hz : Monotone z)
    (hw0 : ∀ i, 0 ≤ w i) (hz0 : ∀ j, 0 ≤ z j)
    (hM : ∀ i j, M i j = c + w i * z j) : TN M := by
  intro k rows cols hr hc'
  change 0 ≤ (Matrix.of fun i j => M (rows i) (cols j)).det
  rcases k with _ | _ | _ | k
  · simp [Matrix.det_isEmpty]
  · show 0 ≤ (Matrix.of fun (i j : Fin 1) => M (rows i) (cols j)).det
    rw [Matrix.det_unique]
    simp only [Matrix.of_apply, hM]
    exact add_nonneg hc (mul_nonneg (hw0 _) (hz0 _))
  · rw [Matrix.det_fin_two]
    simp only [Matrix.of_apply, hM]
    have h1 : w (rows 0) ≤ w (rows 1) := hw (hr.monotone (by decide))
    have h2 : z (cols 0) ≤ z (cols 1) := hz (hc'.monotone (by decide))
    have : (c + w (rows 0) * z (cols 0)) * (c + w (rows 1) * z (cols 1)) -
        (c + w (rows 0) * z (cols 1)) * (c + w (rows 1) * z (cols 0)) =
        c * ((w (rows 1) - w (rows 0)) * (z (cols 1) - z (cols 0))) := by ring
    rw [this]
    exact mul_nonneg hc (mul_nonneg (by linarith) (by linarith))
  · have : (Matrix.of fun i j => M (rows i) (cols j) : Matrix (Fin (k + 3)) (Fin (k + 3)) ℝ) =
        (Matrix.of fun i (t : Fin 2) => if t = 0 then 1 else w (rows i)) *
          (Matrix.of fun (t : Fin 2) j => if t = 0 then c else z (cols j)) := by
      ext i j
      simp [Matrix.mul_apply, Fin.sum_univ_two, hM]
    rw [this, det_lowrank (by omega)]

/-! Part 2: the minus kernel. -/

theorem minus_neg (a : ℤ → ℝ) (i j : ℤ) : minus a i (-j) = -(minus a i j) := by
  simp only [minus]
  rw [show i + -j = i - j by ring, show i - -j = i + j by ring]
  ring

theorem per_of_tn_minus (a : ℤ → ℝ) (h : TN (minus a)) (i j : ℤ) : a (i + j) = a (i - j) := by
  have h1 := entry_nonneg h i j
  have h2 := entry_nonneg h i (-j)
  rw [minus_neg] at h2
  simp only [minus] at h1 h2
  linarith

theorem per2 (a : ℤ → ℝ) (hp : ∀ i, a (i + 2) = a i) (m t : ℤ) : a (m + 2 * t) = a m := by
  induction t using Int.induction_on with
  | zero => simp
  | succ n ih => rw [show m + 2 * (n + 1) = (m + 2 * n) + 2 by ring, hp, ih]
  | pred n ih =>
    rw [← ih, show m + 2 * (-(n : ℤ)) = (m + 2 * (-(n : ℤ) - 1)) + 2 by ring, hp]

theorem minus_hasSum (a : ℤ → ℝ) (hp : ∀ i, a (i + 2) = a i) (z : ℝ) (hz : |z| < 1) :
    HasSum (fun n : ℕ => a (n : ℤ) * z ^ n) ((a 0 + a 1 * z) / (1 - z ^ 2)) := by
  have key : ∀ n : ℕ, a (n : ℤ) = (a 0 + a 1) / 2 + (a 0 - a 1) / 2 * (-1) ^ n ∧
      a ((n + 1 : ℕ) : ℤ) = (a 0 + a 1) / 2 + (a 0 - a 1) / 2 * (-1) ^ (n + 1) := by
    intro n
    induction n with
    | zero => constructor <;> norm_num <;> ring
    | succ n ih =>
      refine ⟨ih.2, ?_⟩
      have : a ((n + 1 + 1 : ℕ) : ℤ) = a (n : ℤ) := by
        rw [show ((n + 1 + 1 : ℕ) : ℤ) = (n : ℤ) + 2 by push_cast; ring, hp]
      rw [this, ih.1]
      ring
  have hz1 : |(-z)| < 1 := by rwa [abs_neg]
  have g1 := (hasSum_geometric_of_abs_lt_one hz).mul_left ((a 0 + a 1) / 2)
  have g2 := (hasSum_geometric_of_abs_lt_one hz1).mul_left ((a 0 - a 1) / 2)
  have hs := g1.add g2
  have hne1 : (1 - z) ≠ 0 := by
    have := (abs_lt.mp hz).2; intro h; linarith
  have hne2 : (1 - -z) ≠ 0 := by
    have := (abs_lt.mp hz).1; intro h; linarith
  have hne3 : (1 - z ^ 2) ≠ 0 := by
    have : 1 - z ^ 2 = (1 - z) * (1 - -z) := by ring
    rw [this]; exact mul_ne_zero hne1 hne2
  have hfun : (fun n : ℕ => a (n : ℤ) * z ^ n) =
      fun n => (a 0 + a 1) / 2 * z ^ n + (a 0 - a 1) / 2 * (-z) ^ n := by
    funext n
    rw [(key n).1, neg_pow]
    ring
  have hval : (a 0 + a 1 * z) / (1 - z ^ 2) =
      (a 0 + a 1) / 2 * (1 - z)⁻¹ + (a 0 - a 1) / 2 * (1 - -z)⁻¹ := by
    field_simp
    ring
  rw [hfun, hval]
  exact hs

theorem part2 (a : ℤ → ℝ) : TN (minus a) ↔ (∀ i : ℤ, a (i + 2) = a i) ∧
    ∀ z : ℝ, |z| < 1 → HasSum (fun n : ℕ => a (n : ℤ) * z ^ n) ((a 0 + a 1 * z) / (1 - z ^ 2)) := by
  constructor
  · intro h
    have hp : ∀ i : ℤ, a (i + 2) = a i := by
      intro i
      have := per_of_tn_minus a h (i + 1) 1
      rw [show i + 1 + 1 = i + 2 by ring, show i + 1 - 1 = i by ring] at this
      exact this
    exact ⟨hp, minus_hasSum a hp⟩
  · rintro ⟨hp, -⟩
    refine tn_rank1 (fun _ => (0 : ℝ)) (fun _ => (0 : ℝ)) (fun _ => le_rfl) (fun _ => le_rfl) ?_
    intro i j
    simp only [minus, mul_zero]
    have := per2 a hp (i - j) j
    rw [show i - j + 2 * j = i + j by ring] at this
    rw [this]; ring


/-! Part 4 and part 5. -/

theorem mono_aux (A B : ℝ) (hAB : B ≤ A) (hB : 0 ≤ B) {x y : ℝ} (hx : 1 ≤ x) (hxy : x ≤ y) :
    A * x + B / x ≤ A * y + B / y := by
  have hx0 : 0 < x := by linarith
  have hy0 : 0 < y := by linarith
  have e : A * y + B / y - (A * x + B / x) = (y - x) * (A - B / (x * y)) := by
    field_simp
    ring
  have h1 : B / (x * y) ≤ B := div_le_self hB (by nlinarith)
  have : 0 ≤ (y - x) * (A - B / (x * y)) := mul_nonneg (by linarith) (by linarith)
  linarith

theorem zpow_nat_neg (r : ℝ) (n : ℕ) : r ^ (-(n : ℤ)) = (r ^ n)⁻¹ := by
  rw [zpow_neg, zpow_natCast]

theorem part4 (c A B r : ℝ) (a : ℤ → ℝ) (hc : 0 ≤ c) (hB : 0 ≤ B) (hr : 1 < r)
    (ha : ∀ i : ℤ, a i = c + A * r ^ i + B * r ^ (-i)) :
    (TN (posKernel a) ∧ TN (negKernel a)) ↔ B ≤ A := by
  have hr0 : 0 < r := by linarith
  have hrinv : r⁻¹ < 1 := inv_lt_one_of_one_lt₀ hr
  constructor
  · rintro ⟨-, hneg⟩
    have h := entry_nonneg hneg 0 1
    simp only [negKernel, minus] at h
    rw [ha, ha] at h
    norm_num [zpow_neg] at h
    by_contra hlt
    push Not at hlt
    have : (A - B) * (r - r⁻¹) < 0 := mul_neg_of_neg_of_pos (by linarith) (by linarith)
    nlinarith
  · intro hAB
    constructor
    · refine tn_rank2 (2 * c) (fun i : ℕ => A * r ^ i + B / r ^ i)
        (fun j : ℕ => 1 * r ^ j + 1 / r ^ j) (by linarith) ?_ ?_ ?_ ?_ ?_
      · intro i i' hii'
        exact mono_aux A B hAB hB (one_le_pow₀ hr.le) (pow_le_pow_right₀ hr.le hii')
      · intro j j' hjj'
        exact mono_aux 1 1 le_rfl zero_le_one (one_le_pow₀ hr.le) (pow_le_pow_right₀ hr.le hjj')
      · intro i
        have : 0 < r ^ i := pow_pos hr0 i
        have h2 : B ≤ A * r ^ i := le_trans hAB (le_mul_of_one_le_right (le_trans hB hAB) (one_le_pow₀ hr.le))
        have h3 : 0 ≤ B / r ^ i := by positivity
        show 0 ≤ A * r ^ i + B / r ^ i
        linarith
      · intro j
        positivity
      · intro i j
        simp only [posKernel, plus]
        rw [ha, ha]
        have hX : 0 < r ^ i := pow_pos hr0 i
        have hY : 0 < r ^ j := pow_pos hr0 j
        rw [show ((i : ℤ) + (j : ℤ)) = ((i + j : ℕ) : ℤ) by push_cast; ring, zpow_natCast,
          zpow_nat_neg, show -((i : ℤ) - (j : ℤ)) = (j : ℤ) - (i : ℤ) by ring,
          zpow_sub₀ hr0.ne', zpow_sub₀ hr0.ne', zpow_natCast, zpow_natCast, pow_add]
        field_simp
        ring
    · refine tn_rank1 (fun i : ℕ => A * r ^ i - B / r ^ i) (fun j : ℕ => r ^ j - 1 / r ^ j)
        ?_ ?_ ?_
      · intro i
        have hX : 1 ≤ r ^ i := one_le_pow₀ hr.le
        have h1 : B / r ^ i ≤ B := div_le_self hB hX
        have h2 : B ≤ A * r ^ i := le_trans hAB (le_mul_of_one_le_right (le_trans hB hAB) hX)
        show 0 ≤ A * r ^ i - B / r ^ i
        linarith
      · intro j
        have hX : 1 ≤ r ^ j := one_le_pow₀ hr.le
        have : 1 / r ^ j ≤ 1 := by rw [div_le_one (by linarith)]; exact hX
        show 0 ≤ r ^ j - 1 / r ^ j
        linarith
      · intro i j
        simp only [negKernel, minus]
        rw [ha, ha]
        have hX : 0 < r ^ i := pow_pos hr0 i
        have hY : 0 < r ^ j := pow_pos hr0 j
        rw [show ((i : ℤ) + (j : ℤ)) = ((i + j : ℕ) : ℤ) by push_cast; ring, zpow_natCast,
          zpow_nat_neg, show -((i : ℤ) - (j : ℤ)) = (j : ℤ) - (i : ℤ) by ring,
          zpow_sub₀ hr0.ne', zpow_sub₀ hr0.ne', zpow_natCast, zpow_natCast, pow_add]
        field_simp
        ring

theorem part5 : TN (posKernel exampleSeq) ∧ TN (negKernel exampleSeq) ∧
    ¬ TN (plus exampleSeq) ∧ ¬ TN (minus exampleSeq) := by
  have h4 := (part4 1 1 0 2 exampleSeq zero_le_one le_rfl one_lt_two
    (fun i => by simp [exampleSeq])).2 zero_le_one
  refine ⟨h4.1, h4.2, ?_, ?_⟩
  · intro h
    have := minor2 h (show (0 : ℤ) < 1 by norm_num) (show (-1 : ℤ) < 0 by norm_num)
    norm_num [plus, exampleSeq] at this
  · intro h
    have := entry_nonneg h 0 (-1)
    norm_num [minus, exampleSeq] at this


/-! Part 1: the plus kernel. -/

theorem plus_neg (a : ℤ → ℝ) (i j : ℤ) : plus a i (-j) = plus a i j := by
  simp only [plus]
  rw [show i + -j = i - j by ring, show i - -j = i + j by ring]
  ring

theorem rank1_rel (a : ℤ → ℝ) (h : TN (plus a)) (i k j l : ℤ) :
    plus a i j * plus a k l = plus a i l * plus a k j := by
  have key : ∀ i k j l : ℤ, i < k → j < l →
      plus a i j * plus a k l = plus a i l * plus a k j := by
    intro i k j l hik hjl
    have h1 := minor2 h hik hjl
    have h2 := minor2 h hik (neg_lt_neg hjl)
    rw [plus_neg, plus_neg, plus_neg, plus_neg] at h2
    linarith
  rcases lt_trichotomy i k with hik | rfl | hik
  · rcases lt_trichotomy j l with hjl | rfl | hjl
    · exact key i k j l hik hjl
    · ring
    · exact (key i k l j hik hjl).symm
  · ring
  · rcases lt_trichotomy j l with hjl | rfl | hjl
    · have := key k i j l hik hjl
      linear_combination (-1 : ℝ) * this
    · ring
    · have := key k i l j hik hjl
      linear_combination this

theorem plus_hasSum (a : ℤ → ℝ) (r A B : ℝ) (hr : 0 < r)
    (ha : ∀ i : ℤ, a i = A * r ^ i + B * r ^ (-i)) (z : ℝ) (h1 : |r * z| < 1)
    (h2 : |r⁻¹ * z| < 1) :
    HasSum (fun n : ℕ => a (n : ℤ) * z ^ n) (A / (1 - r * z) + B / (1 - r⁻¹ * z)) := by
  have g1 := (hasSum_geometric_of_abs_lt_one h1).mul_left A
  have g2 := (hasSum_geometric_of_abs_lt_one h2).mul_left B
  have hfun : (fun n : ℕ => a (n : ℤ) * z ^ n) =
      fun n => A * (r * z) ^ n + B * (r⁻¹ * z) ^ n := by
    funext n
    rw [ha, zpow_natCast, zpow_nat_neg, mul_pow, mul_pow, inv_pow]
    ring
  rw [hfun, div_eq_mul_inv, div_eq_mul_inv]
  exact g1.add g2

theorem tn_plus_of_form (a : ℤ → ℝ) (r A B : ℝ) (hr : 1 ≤ r) (hA : 0 ≤ A) (hB : 0 ≤ B)
    (ha : ∀ i : ℤ, a i = A * r ^ i + B * r ^ (-i)) : TN (plus a) := by
  have hr0 : 0 < r := by linarith
  refine tn_rank1 (fun i : ℤ => A * r ^ i + B * r ^ (-i)) (fun j : ℤ => r ^ j + r ^ (-j))
    (fun i => by positivity) (fun j => by positivity) ?_
  intro i j
  simp only [plus]
  rw [ha, ha]
  have hX : 0 < r ^ i := zpow_pos hr0 i
  have hY : 0 < r ^ j := zpow_pos hr0 j
  have e1 : r ^ (i + j) = r ^ i * r ^ j := zpow_add₀ hr0.ne' i j
  have e2 : r ^ (-(i + j)) = (r ^ i * r ^ j)⁻¹ := by rw [zpow_neg, e1]
  have e3 : r ^ (i - j) = r ^ i / r ^ j := zpow_sub₀ hr0.ne' i j
  have e4 : r ^ (-(i - j)) = (r ^ i / r ^ j)⁻¹ := by rw [zpow_neg, e3]
  have e5 : r ^ (-i) = (r ^ i)⁻¹ := zpow_neg r i
  have e6 : r ^ (-j) = (r ^ j)⁻¹ := zpow_neg r j
  rw [e1, e2, e3, e4, e5, e6]
  field_simp
  ring

theorem const_of_rec (a : ℤ → ℝ) (hnn : ∀ i, 0 ≤ a i) (lam : ℝ) (hl : lam ≤ 2)
    (hrec : ∀ i : ℤ, a (i + 1) + a (i - 1) = lam * a i) : ∀ i, a i = a 0 := by
  set d : ℤ → ℝ := fun i => a (i + 1) - a i with hd_def
  have hd : ∀ i, d (i + 1) ≤ d i := by
    intro i
    have h := hrec (i + 1)
    rw [show i + 1 - 1 = i by ring] at h
    have : lam * a (i + 1) ≤ 2 * a (i + 1) := mul_le_mul_of_nonneg_right hl (hnn _)
    simp only [hd_def]
    rw [show i + 1 + 1 = i + 1 + 1 by ring]
    linarith
  have hanti : ∀ i (n : ℕ), d (i + n) ≤ d i := by
    intro i n
    induction n with
    | zero => simp
    | succ n ih =>
      have := hd (i + n)
      rw [show i + ((n + 1 : ℕ) : ℤ) = i + n + 1 by push_cast; ring]
      linarith
  have hd0 : ∀ i, d i = 0 := by
    intro i
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hb : ∀ n : ℕ, a (i + n) ≤ a i + n * d i := by
        intro n
        induction n with
        | zero => simp
        | succ n ih =>
          have e : a (i + ((n + 1 : ℕ) : ℤ)) = a (i + n) + d (i + n) := by
            simp only [hd_def]
            rw [show i + ((n + 1 : ℕ) : ℤ) = i + n + 1 by push_cast; ring]
            ring
          have := hanti i n
          rw [e]
          push_cast
          linarith
      obtain ⟨n, hn⟩ := exists_nat_gt (a i / (-d i))
      have h1 := hb n
      have h2 : a i < n * (-d i) := by rwa [div_lt_iff₀ (by linarith)] at hn
      linarith [hnn (i + n)]
    · have hb : ∀ n : ℕ, a (i - n) ≤ a i - n * d i := by
        intro n
        induction n with
        | zero => simp
        | succ n ih =>
          have e : a (i - n) = a (i - ((n + 1 : ℕ) : ℤ)) + d (i - ((n + 1 : ℕ) : ℤ)) := by
            simp only [hd_def]
            rw [show i - ((n + 1 : ℕ) : ℤ) + 1 = i - n by push_cast; ring]
            ring
          have := hanti (i - ((n + 1 : ℕ) : ℤ)) (n + 1)
          rw [show i - ((n + 1 : ℕ) : ℤ) + ((n + 1 : ℕ) : ℤ) = i by ring] at this
          push_cast at *
          linarith
      obtain ⟨n, hn⟩ := exists_nat_gt (a i / d i)
      have h1 := hb n
      have h2 : a i < n * d i := by rwa [div_lt_iff₀ hgt] at hn
      linarith [hnn (i - n)]
  intro i
  induction i using Int.induction_on with
  | zero => rfl
  | succ n ih =>
    have := hd0 n
    simp only [hd_def] at this
    linarith
  | pred n ih =>
    have := hd0 (-(n : ℤ) - 1)
    simp only [hd_def] at this
    rw [show -(n : ℤ) - 1 + 1 = -(n : ℤ) by ring] at this
    linarith

theorem part1_fwd (a : ℤ → ℝ) (h : TN (plus a)) : ∃ r A B : ℝ, 1 ≤ r ∧ 0 ≤ A ∧ 0 ≤ B ∧
    ∀ i : ℤ, a i = A * r ^ i + B * r ^ (-i) := by
  have hnn : ∀ i, 0 ≤ a i := by
    intro i
    have := entry_nonneg h i 0
    simp only [plus, add_zero, sub_zero] at this
    linarith
  have hrel := rank1_rel a h
  rcases (hnn 0).eq_or_lt with h0 | h0
  · have hz : ∀ i, a i = 0 := by
      intro i
      have := hrel i 0 0 i
      simp only [plus, add_zero, sub_zero, zero_add, zero_sub] at this
      rw [← h0] at this
      nlinarith [hnn i, hnn (-i)]
    exact ⟨1, 0, 0, le_rfl, le_rfl, le_rfl, fun i => by simp [hz i]⟩
  · set lam := (a 1 + a (-1)) / a 0 with hlam
    have hrec : ∀ i : ℤ, a (i + 1) + a (i - 1) = lam * a i := by
      intro i
      have := hrel i 0 1 0
      simp only [plus, add_zero, sub_zero, zero_add, zero_sub] at this
      rw [hlam]
      field_simp
      linarith
    by_cases hl : lam ≤ 2
    · have hc := const_of_rec a hnn lam hl hrec
      exact ⟨1, a 0, 0, le_rfl, hnn 0, le_rfl, fun i => by simp [hc i]⟩
    · push Not at hl
      have hpos : 0 < lam ^ 2 - 4 := by nlinarith
      set s := Real.sqrt (lam ^ 2 - 4) with hs
      have hs2 : s ^ 2 = lam ^ 2 - 4 := Real.sq_sqrt hpos.le
      have hs0 : 0 < s := Real.sqrt_pos.mpr hpos
      set r := (lam + s) / 2 with hr
      have hr1 : 1 < r := by rw [hr]; linarith
      have hr0 : 0 < r := by linarith
      have hrinv : r⁻¹ = (lam - s) / 2 := by
        apply inv_eq_of_mul_eq_one_right
        rw [hr]
        nlinarith
      have hdiff : r - r⁻¹ = s := by rw [hrinv, hr]; ring
      set A := (a 1 - a 0 * r⁻¹) / (r - r⁻¹) with hA
      set B := (a 0 * r - a 1) / (r - r⁻¹) with hB
      set g : ℤ → ℝ := fun i => A * r ^ i + B * r ^ (-i) with hg
      have hrs : r ^ 2 - 1 = r * s := by
        rw [← hdiff]
        field_simp
      have hg0 : g 0 = a 0 := by
        simp only [hg, zpow_zero, neg_zero, mul_one, hA, hB]
        rw [hdiff]
        field_simp
        linear_combination a 0 * hrs
      have hg1 : g 1 = a 1 := by
        simp only [hg, zpow_one, zpow_neg, hA, hB]
        rw [hdiff]
        field_simp
        linear_combination a 1 * hrs
      have hgrec : ∀ i : ℤ, g (i + 1) + g (i - 1) = lam * g i := by
        intro i
        simp only [hg]
        rw [zpow_add₀ hr0.ne', zpow_sub₀ hr0.ne', show -(i + 1) = -i - 1 by ring,
          show -(i - 1) = -i + 1 by ring, zpow_add₀ hr0.ne', zpow_sub₀ hr0.ne', zpow_one]
        have hlam' : lam = r + r⁻¹ := by rw [hrinv, hr]; ring
        rw [hlam']
        field_simp
        ring
      have hpos_n : ∀ n : ℕ, a n = g n ∧ a ((n : ℤ) + 1) = g ((n : ℤ) + 1) := by
        intro n
        induction n with
        | zero => exact ⟨by simpa using hg0.symm, by simpa using hg1.symm⟩
        | succ n ih =>
          refine ⟨by exact_mod_cast ih.2, ?_⟩
          have e1 := hrec ((n : ℤ) + 1)
          have e2 := hgrec ((n : ℤ) + 1)
          rw [show (n : ℤ) + 1 - 1 = n by ring] at e1 e2
          push_cast
          rw [ih.1, ih.2] at e1
          linarith
      have hneg_n : ∀ n : ℕ, a (-(n : ℤ)) = g (-(n : ℤ)) ∧
          a (-(n : ℤ) + 1) = g (-(n : ℤ) + 1) := by
        intro n
        induction n with
        | zero => exact ⟨by simpa using hg0.symm, by simpa using hg1.symm⟩
        | succ n ih =>
          refine ⟨?_, ?_⟩
          · have e1 := hrec (-(n : ℤ))
            have e2 := hgrec (-(n : ℤ))
            rw [ih.1, ih.2] at e1
            push_cast
            rw [show -((n : ℤ) + 1) = -(n : ℤ) - 1 by ring]
            linarith
          · push_cast
            rw [show -((n : ℤ) + 1) + 1 = -(n : ℤ) by ring]
            exact ih.1
      have hall : ∀ i, a i = g i := by
        intro i
        obtain ⟨n, rfl | rfl⟩ := Int.eq_nat_or_neg i
        · exact (hpos_n n).1
        · exact (hneg_n n).1
      have hA0 : 0 ≤ A := by
        by_contra hA'
        push Not at hA'
        obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt (B / (-A)) (show 1 < r ^ 2 by nlinarith)
        have h1 := hnn n
        rw [hall] at h1
        simp only [hg] at h1
        rw [zpow_natCast, zpow_nat_neg] at h1
        have hP : 0 < r ^ n := pow_pos hr0 n
        have h2 : 0 ≤ A * (r ^ n) ^ 2 + B := by
          have := mul_nonneg h1 hP.le
          field_simp at this
          nlinarith
        have h3 : B < -A * (r ^ 2) ^ n := by
          rwa [div_lt_iff₀ (by linarith), mul_comm] at hn
        rw [← pow_mul, mul_comm 2 n, pow_mul] at h3
        nlinarith
      have hB0 : 0 ≤ B := by
        by_contra hB'
        push Not at hB'
        obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt (A / (-B)) (show 1 < r ^ 2 by nlinarith)
        have h1 := hnn (-(n : ℤ))
        rw [hall] at h1
        simp only [hg] at h1
        rw [neg_neg, zpow_natCast, zpow_nat_neg] at h1
        have hP : 0 < r ^ n := pow_pos hr0 n
        have h2 : 0 ≤ A + B * (r ^ n) ^ 2 := by
          have := mul_nonneg h1 hP.le
          field_simp at this
          nlinarith
        have h3 : A < -B * (r ^ 2) ^ n := by
          rwa [div_lt_iff₀ (by linarith), mul_comm] at hn
        rw [← pow_mul, mul_comm 2 n, pow_mul] at h3
        nlinarith
      exact ⟨r, A, B, hr1.le, hA0, hB0, hall⟩

theorem part1 (a : ℤ → ℝ) : TN (plus a) ↔ ∃ r A B : ℝ, 1 ≤ r ∧ 0 ≤ A ∧ 0 ≤ B ∧
    (∀ i : ℤ, a i = A * r ^ i + B * r ^ (-i)) ∧
    ∀ z : ℝ, |r * z| < 1 → |r⁻¹ * z| < 1 →
      HasSum (fun n : ℕ => a (n : ℤ) * z ^ n) (A / (1 - r * z) + B / (1 - r⁻¹ * z)) := by
  constructor
  · intro h
    obtain ⟨r, A, B, hr, hA, hB, ha⟩ := part1_fwd a h
    exact ⟨r, A, B, hr, hA, hB, ha, plus_hasSum a r A B (by linarith) ha⟩
  · rintro ⟨r, A, B, hr, hA, hB, ha, -⟩
    exact tn_plus_of_form a r A B hr hA hB ha


/-! Part 3. -/

theorem not_summable_of (f : ℤ → ℝ) (i0 : ℤ) (c : ℝ) (hc : 0 < c)
    (h : ∀ m : ℕ, c ≤ f (i0 + 2 * m) * f (i0 - 2 * m)) : ¬ Summable f := by
  intro hs
  have ht := hs.tendsto_cofinite_zero
  have inj1 : Function.Injective (fun m : ℕ => i0 + 2 * (m : ℤ)) := by
    intro x y hxy
    simp only at hxy
    omega
  have inj2 : Function.Injective (fun m : ℕ => i0 - 2 * (m : ℤ)) := by
    intro x y hxy
    simp only at hxy
    omega
  have t1 : Filter.Tendsto (fun m : ℕ => f (i0 + 2 * m)) Filter.atTop (nhds 0) := by
    rw [← Nat.cofinite_eq_atTop]
    exact ht.comp inj1.tendsto_cofinite
  have t2 : Filter.Tendsto (fun m : ℕ => f (i0 - 2 * m)) Filter.atTop (nhds 0) := by
    rw [← Nat.cofinite_eq_atTop]
    exact ht.comp inj2.tendsto_cofinite
  have t3 := t1.mul t2
  rw [mul_zero] at t3
  have := ge_of_tendsto' t3 h
  linarith

theorem part3 (a : ℤ → ℝ) (hne : ∃ i, a i ≠ 0)
    (h : TN (OMA.S_mo_396914.HankelPlain.hankel a) ∨ TN (plus a) ∨ TN (minus a)) :
    ∀ z : ℝ, 0 < z → ¬ Summable (fun i : ℤ => |a i| * z ^ i) := by
  intro z hz
  obtain ⟨i0, hi0⟩ := hne
  have key : ∀ m : ℕ, a i0 ^ 2 ≤ a (i0 + 2 * m) * a (i0 - 2 * m) := by
    intro m
    rcases h with hh | hp | hm
    · rcases Nat.eq_zero_or_pos m with rfl | hm0
      · simp [sq]
      · have := minor2 hh (show -(2 * (m : ℤ)) < 0 by omega)
          (show i0 < i0 + 2 * (m : ℤ) by omega)
        simp only [OMA.S_mo_396914.HankelPlain.hankel] at this
        rw [show -(2 * (m : ℤ)) + i0 = i0 - 2 * m by ring, show (0 : ℤ) + (i0 + 2 * m) = i0 + 2 * m by ring,
          show -(2 * (m : ℤ)) + (i0 + 2 * m) = i0 by ring, show (0 : ℤ) + i0 = i0 by ring] at this
        nlinarith
    · obtain ⟨r, A, B, hr, hA, hB, ha⟩ := part1_fwd a hp
      have hr0 : 0 < r := by linarith
      rw [ha, ha, ha]
      have hX : 0 < r ^ i0 := zpow_pos hr0 i0
      have hY : 0 < r ^ (2 * (m : ℤ)) := zpow_pos hr0 _
      have e1 : r ^ (i0 + 2 * (m : ℤ)) = r ^ i0 * r ^ (2 * (m : ℤ)) := zpow_add₀ hr0.ne' _ _
      have e2 : r ^ (-(i0 + 2 * (m : ℤ))) = (r ^ i0 * r ^ (2 * (m : ℤ)))⁻¹ := by
        rw [zpow_neg, e1]
      have e3 : r ^ (i0 - 2 * (m : ℤ)) = r ^ i0 / r ^ (2 * (m : ℤ)) := zpow_sub₀ hr0.ne' _ _
      have e4 : r ^ (-(i0 - 2 * (m : ℤ))) = (r ^ i0 / r ^ (2 * (m : ℤ)))⁻¹ := by
        rw [zpow_neg, e3]
      have e5 : r ^ (-i0) = (r ^ i0)⁻¹ := zpow_neg r i0
      rw [e1, e2, e3, e4, e5]
      set X := r ^ i0
      set Y := r ^ (2 * (m : ℤ))
      have e : (A * (X * Y) + B * (X * Y)⁻¹) * (A * (X / Y) + B * (X / Y)⁻¹) -
          (A * X + B * X⁻¹) ^ 2 = A * B * (Y - Y⁻¹) ^ 2 := by
        field_simp
        ring
      have : 0 ≤ A * B * (Y - Y⁻¹) ^ 2 := by positivity
      linarith
    · have e1 := per_of_tn_minus a hm (i0 + m) m
      have e2 := per_of_tn_minus a hm (i0 - m) (-(m : ℤ))
      rw [show i0 + (m : ℤ) + m = i0 + 2 * m by ring, show i0 + (m : ℤ) - m = i0 by ring] at e1
      rw [show i0 - (m : ℤ) + -(m : ℤ) = i0 - 2 * m by ring,
        show i0 - (m : ℤ) - -(m : ℤ) = i0 by ring] at e2
      rw [e1, e2]
      nlinarith
  have hc : 0 < a i0 ^ 2 * z ^ (2 * i0) := by
    have : 0 < a i0 ^ 2 := by positivity
    have : 0 < z ^ (2 * i0) := zpow_pos hz _
    positivity
  refine not_summable_of _ i0 _ hc (fun m => ?_)
  have hz2 : z ^ (i0 + 2 * (m : ℤ)) * z ^ (i0 - 2 * (m : ℤ)) = z ^ (2 * i0) := by
    rw [← zpow_add₀ hz.ne']
    ring_nf
  have hk := key m
  have habs : a (i0 + 2 * m) * a (i0 - 2 * m) ≤ |a (i0 + 2 * m)| * |a (i0 - 2 * m)| := by
    rw [← abs_mul]; exact le_abs_self _
  have hzp : 0 < z ^ (2 * i0) := zpow_pos hz _
  calc a i0 ^ 2 * z ^ (2 * i0) ≤ (|a (i0 + 2 * m)| * |a (i0 - 2 * m)|) * z ^ (2 * i0) :=
        mul_le_mul_of_nonneg_right (le_trans hk habs) hzp.le
    _ = |a (i0 + 2 * m)| * z ^ (i0 + 2 * (m : ℤ)) * (|a (i0 - 2 * m)| * z ^ (i0 - 2 * (m : ℤ))) := by
        rw [← hz2]; ring

end OMA.P_mo_396914

theorem OMA.solution : type_of% @OMA.S_mo_396914.main := by
  refine ⟨OMA.P_mo_396914.part1, OMA.P_mo_396914.part2, ?_, ?_, OMA.P_mo_396914.part5⟩
  · intro a hne h z hz
    exact OMA.P_mo_396914.part3 a hne h z hz
  · intro c A B r a hc hB hr ha
    exact OMA.P_mo_396914.part4 c A B r a hc hB hr ha
