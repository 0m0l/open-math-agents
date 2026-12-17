import OMAStatements.S_mo_394655
import Mathlib

namespace OMA.MO394655

open OMA.S_mo_394655

/-! ### Generic recurrences -/

/-- Shifted numerators: `PP a 0 = 1`, `PP a (n + 1) = num a n`. -/
def PP (a : ℕ → ℤ) : ℕ → ℤ
  | 0 => 1
  | 1 => a 0
  | n + 2 => a (n + 1) * PP a (n + 1) + PP a n

/-- Shifted denominators: `QQ a 0 = 0`, `QQ a (n + 1) = den a n`. -/
def QQ (a : ℕ → ℤ) : ℕ → ℤ
  | 0 => 0
  | 1 => 1
  | n + 2 => a (n + 1) * QQ a (n + 1) + QQ a n

lemma PP_rec (a : ℕ → ℤ) (n : ℕ) : PP a (n + 2) = a (n + 1) * PP a (n + 1) + PP a n := rfl

lemma QQ_rec (a : ℕ → ℤ) (n : ℕ) : QQ a (n + 2) = a (n + 1) * QQ a (n + 1) + QQ a n := rfl

lemma PP_num (a : ℕ → ℤ) : ∀ n, PP a (n + 1) = num a n ∧ PP a (n + 2) = num a (n + 1)
  | 0 => ⟨rfl, rfl⟩
  | n + 1 => by
    obtain ⟨h1, h2⟩ := PP_num a n
    refine ⟨h2, ?_⟩
    rw [PP_rec, h2, h1]
    rfl

lemma QQ_den (a : ℕ → ℤ) : ∀ n, QQ a (n + 1) = den a n ∧ QQ a (n + 2) = den a (n + 1)
  | 0 => ⟨rfl, by simp [QQ, den]⟩
  | n + 1 => by
    obtain ⟨h1, h2⟩ := QQ_den a n
    refine ⟨h2, ?_⟩
    rw [QQ_rec, h2, h1]
    rfl

lemma det (a : ℕ → ℤ) : ∀ n, QQ a (n + 1) * PP a n - QQ a n * PP a (n + 1) = (-1) ^ n
  | 0 => by simp [PP, QQ]
  | n + 1 => by
    have h := det a n
    rw [PP_rec, QQ_rec, pow_succ]
    linear_combination (-1 : ℤ) * h

lemma comb (a : ℕ → ℤ) (n : ℕ) (x y : ℤ) : ∃ c c' : ℤ, ∀ α : ℝ,
    (x : ℝ) + y * α = c * (PP a (n + 1) - QQ a (n + 1) * α) + c' * (PP a n - QQ a n * α) := by
  refine ⟨-((-1) ^ n * (x * QQ a n + y * PP a n)),
    (-1) ^ n * (x * QQ a (n + 1) + y * PP a (n + 1)), fun α => ?_⟩
  have h1 : ((QQ a (n + 1) : ℝ) * PP a n - QQ a n * PP a (n + 1)) = (-1) ^ n := by
    exact_mod_cast det a n
  have h2 : ((-1 : ℝ) ^ n) * (-1) ^ n = 1 := by rw [← mul_pow]; simp
  push_cast
  linear_combination (-((-1 : ℝ) ^ n * (x + y * α))) * h1 + (-(x + y * α)) * h2

lemma Trec (a : ℕ → ℤ) (x : ℕ → ℝ) (hx : ∀ n, x n - a n = (x (n + 1))⁻¹)
    (hne : ∀ n, x (n + 1) ≠ 0) : ∀ n, (PP a n : ℝ) - QQ a n * x 0 =
      -x (n + 1) * (PP a (n + 1) - QQ a (n + 1) * x 0)
  | 0 => by
    have h2 : x 1 * (x 0 - a 0) = 1 := by rw [hx 0]; exact mul_inv_cancel₀ (hne 0)
    simp only [PP, QQ]
    push_cast
    linear_combination (-1 : ℝ) * h2
  | n + 1 => by
    have ih := Trec a x hx hne n
    have h2 : x (n + 2) * (x (n + 1) - a (n + 1)) = 1 := by
      rw [hx (n + 1)]; exact mul_inv_cancel₀ (hne (n + 1))
    rw [PP_rec, QQ_rec]
    push_cast
    linear_combination (x (n + 2)) * ih - (PP a (n + 1) - QQ a (n + 1) * x 0) * h2

lemma gen_bound (a : ℕ → ℤ) (x : ℕ → ℝ) (hx : ∀ n, x n - a n = (x (n + 1))⁻¹)
    (hgt : ∀ n, 1 < x (n + 1)) : ∀ n, |(PP a n : ℝ) - QQ a n * x 0| ≤ 1
  | 0 => by simp [PP, QQ]
  | n + 1 => by
    have ih := gen_bound a x hx hgt n
    have h := Trec a x hx (fun n => (lt_trans zero_lt_one (hgt n)).ne') n
    rw [h, abs_mul, abs_neg, abs_of_pos (lt_trans zero_lt_one (hgt n))] at ih
    have h0 := abs_nonneg ((PP a (n + 1) : ℝ) - QQ a (n + 1) * x 0)
    nlinarith [hgt n]

lemma QQ_nonneg (a : ℕ → ℤ) (ha : ∀ n, 1 ≤ a n) : ∀ n, 0 ≤ QQ a n ∧ 1 ≤ QQ a (n + 1)
  | 0 => by simp [QQ]
  | n + 1 => by
    obtain ⟨h1, h2⟩ := QQ_nonneg a ha n
    refine ⟨by linarith, ?_⟩
    rw [QQ_rec]
    nlinarith [ha (n + 1)]

lemma QQ_ge (a : ℕ → ℤ) (ha : ∀ n, 1 ≤ a n) : ∀ n : ℕ, (n : ℤ) ≤ QQ a (n + 2)
  | 0 => by
    have := (QQ_nonneg a ha 2).1
    simpa using this
  | n + 1 => by
    have ih := QQ_ge a ha n
    have h1 := (QQ_nonneg a ha n).2
    have h0 := (QQ_nonneg a ha (n + 2)).1
    have h3 := mul_le_mul_of_nonneg_right (ha (n + 2)) h0
    rw [QQ_rec]
    push_cast
    linarith

/-! ### The complete quotients -/

lemma sqrt_irr (d : ℕ) (hd : ¬IsSquare d) : Irrational (Real.sqrt d) :=
  irrational_sqrt_natCast_iff.2 hd

lemma cq_zero (d : ℕ) : cq d 0 = ⌊Real.sqrt d⌋ + Real.sqrt d := rfl

lemma cq_succ (d n : ℕ) : cq d (n + 1) = (Int.fract (cq d n))⁻¹ := rfl

lemma cq_irr_gt (d : ℕ) (hd : ¬IsSquare d) (hd1 : 1 < d) :
    ∀ n, Irrational (cq d n) ∧ 1 < cq d n
  | 0 => by
    have hω : (1 : ℝ) < Real.sqrt d := by
      rw [show (1 : ℝ) = Real.sqrt 1 by simp]
      exact Real.sqrt_lt_sqrt (by norm_num) (by exact_mod_cast hd1)
    have hfl : (1 : ℤ) ≤ ⌊Real.sqrt d⌋ := Int.le_floor.2 (by exact_mod_cast hω.le)
    have hfl' : (1 : ℝ) ≤ (⌊Real.sqrt d⌋ : ℝ) := by exact_mod_cast hfl
    refine ⟨?_, ?_⟩
    · rw [cq_zero]
      exact (sqrt_irr d hd).intCast_add _
    · rw [cq_zero]
      linarith
  | n + 1 => by
    obtain ⟨hi, hg⟩ := cq_irr_gt d hd hd1 n
    have hfr : Irrational (Int.fract (cq d n)) := by
      rw [← Int.self_sub_floor]
      exact hi.sub_intCast _
    have h0 : 0 < Int.fract (cq d n) :=
      lt_of_le_of_ne (Int.fract_nonneg _) (Ne.symm hfr.ne_zero)
    have h1 : Int.fract (cq d n) < 1 := Int.fract_lt_one _
    refine ⟨?_, ?_⟩
    · rw [cq_succ]
      exact hfr.inv
    · rw [cq_succ]
      exact (one_lt_inv₀ h0).2 h1

lemma cq_step (d n : ℕ) : cq d n - pq d n = (cq d (n + 1))⁻¹ := by
  rw [cq_succ, inv_inv]
  exact Int.self_sub_floor _

lemma pq_pos (d : ℕ) (hd : ¬IsSquare d) (hd1 : 1 < d) (n : ℕ) : 1 ≤ pq d n :=
  Int.le_floor.2 (by exact_mod_cast (cq_irr_gt d hd hd1 n).2.le)

/-- The conjugates of the complete quotients. -/
noncomputable def cj (d : ℕ) : ℕ → ℝ
  | 0 => ⌊Real.sqrt d⌋ - Real.sqrt d
  | n + 1 => (cj d n - pq d n)⁻¹

lemma cj_zero (d : ℕ) : cj d 0 = ⌊Real.sqrt d⌋ - Real.sqrt d := rfl

lemma cj_succ (d n : ℕ) : cj d (n + 1) = (cj d n - pq d n)⁻¹ := rfl

lemma cj_bd (d : ℕ) (hd : ¬IsSquare d) (hd1 : 1 < d) : ∀ n, -1 < cj d n ∧ cj d n < 0
  | 0 => by
    have h1 := Int.floor_le (Real.sqrt d)
    have h2 := Int.lt_floor_add_one (Real.sqrt d)
    have h3 := (sqrt_irr d hd).ne_int ⌊Real.sqrt d⌋
    rw [cj_zero]
    refine ⟨by linarith, ?_⟩
    have : (⌊Real.sqrt d⌋ : ℝ) < Real.sqrt d := lt_of_le_of_ne h1 (Ne.symm h3)
    linarith
  | n + 1 => by
    obtain ⟨h1, h2⟩ := cj_bd d hd hd1 n
    have hp : (1 : ℝ) ≤ (pq d n : ℝ) := by exact_mod_cast pq_pos d hd hd1 n
    have hy : cj d n - pq d n < -1 := by linarith
    have hy0 : cj d n - pq d n < 0 := by linarith
    have hm : (cj d n - pq d n) * (cj d n - pq d n)⁻¹ = 1 := mul_inv_cancel₀ hy0.ne
    have hi : (cj d n - pq d n)⁻¹ < 0 := inv_lt_zero.2 hy0
    rw [cj_succ]
    refine ⟨?_, hi⟩
    by_contra hcon
    rw [not_lt] at hcon
    nlinarith

lemma cj_step (d n : ℕ) : cj d n - pq d n = (cj d (n + 1))⁻¹ := by
  rw [cj_succ, inv_inv]

/-- `T d n = p_{n-1} - q_{n-1} α`. -/
noncomputable def T (d n : ℕ) : ℝ := PP (pq d) n - QQ (pq d) n * cq d 0

/-- The conjugate of `T d n`. -/
noncomputable def T' (d n : ℕ) : ℝ := PP (pq d) n - QQ (pq d) n * cj d 0

lemma cq_pos (d : ℕ) (hd : ¬IsSquare d) (hd1 : 1 < d) (n : ℕ) : 0 < cq d n :=
  lt_trans zero_lt_one (cq_irr_gt d hd hd1 n).2

lemma T_rec (d : ℕ) (hd : ¬IsSquare d) (hd1 : 1 < d) (n : ℕ) :
    T d n = -cq d (n + 1) * T d (n + 1) :=
  Trec (pq d) (cq d) (cq_step d) (fun n => (cq_pos d hd hd1 (n + 1)).ne') n

lemma T'_rec (d : ℕ) (hd : ¬IsSquare d) (hd1 : 1 < d) (n : ℕ) :
    T' d n = -cj d (n + 1) * T' d (n + 1) :=
  Trec (pq d) (cj d) (cj_step d) (fun n => (cj_bd d hd hd1 (n + 1)).2.ne) n

lemma T_zero (d : ℕ) : T d 0 = 1 := by simp [T, PP, QQ]

lemma T'_zero (d : ℕ) : T' d 0 = 1 := by simp [T', PP, QQ]

lemma T_ne (d : ℕ) (hd : ¬IsSquare d) (hd1 : 1 < d) : ∀ n, T d n ≠ 0
  | 0 => by rw [T_zero]; exact one_ne_zero
  | n + 1 => fun h => T_ne d hd hd1 n (by rw [T_rec d hd hd1 n, h, mul_zero])

lemma T'_ne (d : ℕ) (hd : ¬IsSquare d) (hd1 : 1 < d) : ∀ n, T' d n ≠ 0
  | 0 => by rw [T'_zero]; exact one_ne_zero
  | n + 1 => fun h => T'_ne d hd hd1 n (by rw [T'_rec d hd hd1 n, h, mul_zero])

lemma T_abs (d : ℕ) (hd : ¬IsSquare d) (hd1 : 1 < d) (n : ℕ) :
    |T d n| = cq d (n + 1) * |T d (n + 1)| := by
  rw [T_rec d hd hd1 n, abs_mul, abs_neg, abs_of_pos (cq_pos d hd hd1 (n + 1))]

lemma T_small (d : ℕ) (hd : ¬IsSquare d) (hd1 : 1 < d) (ε : ℝ) (hε : 0 < ε) :
    ∃ n, |T d n| < ε := by
  have step2 : ∀ n, |T d (n + 2)| ≤ |T d n| / 2 := by
    intro n
    have e1 := T_abs d hd hd1 n
    have e2 := T_abs d hd hd1 (n + 1)
    have hs := cq_step d (n + 1)
    have hc2 := (cq_irr_gt d hd hd1 (n + 2)).2
    have hp : (1 : ℝ) ≤ (pq d (n + 1) : ℝ) := by exact_mod_cast pq_pos d hd hd1 (n + 1)
    have hprod : cq d (n + 1) * cq d (n + 2) = pq d (n + 1) * cq d (n + 2) + 1 := by
      have : (cq d (n + 1) - pq d (n + 1)) * cq d (n + 2) = 1 := by
        rw [hs]; exact inv_mul_cancel₀ (cq_pos d hd hd1 (n + 2)).ne'
      linarith
    have h0 := abs_nonneg (T d (n + 2))
    have : |T d n| = cq d (n + 1) * cq d (n + 2) * |T d (n + 2)| := by
      rw [e1, e2]; ring
    rw [this, hprod]
    have hge : (2 : ℝ) ≤ pq d (n + 1) * cq d (n + 2) + 1 := by nlinarith
    have h4 := mul_le_mul_of_nonneg_right hge h0
    linarith
  have hpow : ∀ k, |T d (2 * k)| ≤ (1 / 2 : ℝ) ^ k := by
    intro k
    induction k with
    | zero => simp [T_zero]
    | succ k ih =>
      have := step2 (2 * k)
      rw [show 2 * (k + 1) = 2 * k + 2 by ring, pow_succ]
      linarith
  obtain ⟨k, hk⟩ := exists_pow_lt_of_lt_one hε (by norm_num : (1 / 2 : ℝ) < 1)
  exact ⟨2 * k, lt_of_le_of_lt (hpow k) hk⟩


/-! ### The two real embeddings of `ℤ√d` -/

noncomputable def e1 (d : ℕ) (z : ℤ√(d : ℤ)) : ℝ := z.re + z.im * Real.sqrt d

noncomputable def e2 (d : ℕ) (z : ℤ√(d : ℤ)) : ℝ := z.re - z.im * Real.sqrt d

lemma sq_sqrt' (d : ℕ) : Real.sqrt d * Real.sqrt d = d := Real.mul_self_sqrt (Nat.cast_nonneg d)

lemma e1_mul (d : ℕ) (z w : ℤ√(d : ℤ)) : e1 d (z * w) = e1 d z * e1 d w := by
  simp only [e1, Zsqrtd.re_mul, Zsqrtd.im_mul]
  push_cast
  linear_combination (-((z.im : ℝ) * w.im)) * sq_sqrt' d

lemma e2_mul (d : ℕ) (z w : ℤ√(d : ℤ)) : e2 d (z * w) = e2 d z * e2 d w := by
  simp only [e2, Zsqrtd.re_mul, Zsqrtd.im_mul]
  push_cast
  linear_combination (-((z.im : ℝ) * w.im)) * sq_sqrt' d

lemma e1_one (d : ℕ) : e1 d 1 = 1 := by simp [e1]

lemma e2_one (d : ℕ) : e2 d 1 = 1 := by simp [e2]

lemma e1_neg (d : ℕ) (z : ℤ√(d : ℤ)) : e1 d (-z) = -e1 d z := by
  simp only [e1, Zsqrtd.re_neg, Zsqrtd.im_neg]
  push_cast
  ring

lemma e2_neg (d : ℕ) (z : ℤ√(d : ℤ)) : e2 d (-z) = -e2 d z := by
  simp only [e2, Zsqrtd.re_neg, Zsqrtd.im_neg]
  push_cast
  ring

lemma e1_pow (d : ℕ) (z : ℤ√(d : ℤ)) (k : ℕ) : e1 d (z ^ k) = e1 d z ^ k := by
  induction k with
  | zero => simp [e1_one]
  | succ k ih => rw [pow_succ, pow_succ, e1_mul, ih]

lemma lin_irr (d : ℕ) (hd : ¬IsSquare d) (p q : ℤ) (h : (p : ℝ) + q * Real.sqrt d = 0) :
    p = 0 ∧ q = 0 := by
  have hq : q = 0 := by
    by_contra hq
    exact (((sqrt_irr d hd).intCast_mul hq).intCast_add p).ne_zero h
  subst hq
  simp only [Int.cast_zero, zero_mul, add_zero] at h
  exact ⟨by exact_mod_cast h, rfl⟩

lemma e1_inj (d : ℕ) (hd : ¬IsSquare d) {z w : ℤ√(d : ℤ)} (h : e1 d z = e1 d w) : z = w := by
  simp only [e1] at h
  obtain ⟨h1, h2⟩ := lin_irr d hd (z.re - w.re) (z.im - w.im) (by push_cast; linarith)
  exact Zsqrtd.ext (by linarith) (by linarith)

lemma e1e2 (d : ℕ) (z : ℤ√(d : ℤ)) :
    e1 d z * e2 d z = ((z.re * z.re - (d : ℤ) * z.im * z.im : ℤ) : ℝ) := by
  simp only [e1, e2]
  push_cast
  linear_combination (-((z.im : ℝ) * z.im)) * sq_sqrt' d

lemma unit_norm (d : ℕ) (z : (ℤ√(d : ℤ))ˣ) : |e1 d z * e2 d z| = 1 := by
  rw [e1e2]
  have h := Zsqrtd.norm_eq_one_iff.2 z.isUnit
  rw [Zsqrtd.norm_def] at h
  have h' : |((z : ℤ√(d : ℤ)).re * (z : ℤ√(d : ℤ)).re
      - (d : ℤ) * (z : ℤ√(d : ℤ)).im * (z : ℤ√(d : ℤ)).im)| = 1 := by
    rw [Int.abs_eq_natAbs, h]
    rfl
  exact_mod_cast h'

/-- The element `p_{n-1} - q_{n-1} α` of `ℤ√d`. -/
noncomputable def tau (d n : ℕ) : ℤ√(d : ℤ) :=
  ⟨PP (pq d) n - QQ (pq d) n * ⌊Real.sqrt d⌋, -QQ (pq d) n⟩

lemma e1_tau (d n : ℕ) : e1 d (tau d n) = T d n := by
  simp only [e1, tau, T, cq_zero]
  push_cast
  ring

lemma e2_tau (d n : ℕ) : e2 d (tau d n) = T' d n := by
  simp only [e2, tau, T', cj_zero]
  push_cast
  ring

lemma TT_ge (d : ℕ) (hd : ¬IsSquare d) (hd1 : 1 < d) (n : ℕ) : 1 ≤ |T d n * T' d n| := by
  have h := e1e2 d (tau d n)
  rw [e1_tau, e2_tau] at h
  rw [h]
  have hne : ((tau d n).re * (tau d n).re - (d : ℤ) * (tau d n).im * (tau d n).im) ≠ 0 := by
    intro h0
    rw [h0] at h
    simp only [Int.cast_zero, mul_eq_zero] at h
    rcases h with h | h
    · exact T_ne d hd hd1 n h
    · exact T'_ne d hd hd1 n h
  exact_mod_cast Int.one_le_abs hne

/-! ### The adjacency lemma for reduced numbers -/

lemma adj (α β : ℝ) (hα : 1 < α) (hβ1 : -1 < β) (hβ0 : β < 0) (c c' : ℤ)
    (h1 : |(c : ℝ) - c' * β| < 1) (h2 : |(c : ℝ) - c' * α| < α) : c = 0 ∧ c' = 0 := by
  rw [abs_lt] at h1 h2
  rcases lt_trichotomy c' 0 with hc | hc | hc
  · exfalso
    have hc1 : (c' : ℝ) ≤ -1 := by
      have : c' ≤ -1 := by omega
      exact_mod_cast this
    have hpos : 0 < (c' : ℝ) * β := mul_pos_of_neg_of_neg (by linarith) hβ0
    have hcge : (-1 : ℝ) < c := by linarith [h1.1]
    have hc0 : (0 : ℤ) ≤ c := by
      have : (-1 : ℤ) < c := by exact_mod_cast hcge
      omega
    have hc0' : (0 : ℝ) ≤ c := by exact_mod_cast hc0
    have h3 : 0 ≤ (-(c' : ℝ) - 1) * α := mul_nonneg (by linarith) (by linarith)
    linarith [h2.2]
  · subst hc
    have a1 : (-1 : ℝ) < c := by simpa using h1.1
    have a2 : (c : ℝ) < 1 := by simpa using h1.2
    have b1 : -1 < c := by exact_mod_cast a1
    have b2 : c < 1 := by exact_mod_cast a2
    exact ⟨by omega, rfl⟩
  · exfalso
    have hc1 : (1 : ℝ) ≤ c' := by
      have : 1 ≤ c' := by omega
      exact_mod_cast this
    have hneg : (c' : ℝ) * β < 0 := mul_neg_of_pos_of_neg (by linarith) hβ0
    have hclt : (c : ℝ) < 1 := by linarith [h1.2]
    have hc0 : c ≤ 0 := by
      have : c < 1 := by exact_mod_cast hclt
      omega
    have hc0' : (c : ℝ) ≤ 0 := by exact_mod_cast hc0
    have h3 : 0 ≤ ((c' : ℝ) - 1) * α := mul_nonneg (by linarith) (by linarith)
    linarith [h2.1]

/-- Every element of norm `±1` in `(0, 1)` is some `|T_n|`. -/
lemma unit_is_T (d : ℕ) (hd : ¬IsSquare d) (hd1 : 1 < d) (x y : ℤ) (ε ε' : ℝ)
    (hε : ε = x + y * cq d 0) (hε' : ε' = x + y * cj d 0) (hN : |ε * ε'| = 1)
    (h0 : 0 < ε) (h1 : ε < 1) : ∃ n, ε = |T d n| := by
  classical
  have hex := T_small d hd hd1 ε h0
  have hfind := Nat.find_spec hex
  have hne0 : Nat.find hex ≠ 0 := by
    intro h
    rw [h, T_zero] at hfind
    simp only [abs_one] at hfind
    linarith
  obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero hne0
  have hge : ε ≤ |T d n| := not_lt.1 (Nat.find_min hex (by omega))
  rw [hn] at hfind
  obtain ⟨c, c', hc⟩ := comb (pq d) n x y
  have hr := T_rec d hd hd1 n
  have hr' := T'_rec d hd hd1 n
  have e1' : ε = T d (n + 1) * (c - c' * cq d (n + 1)) := by
    rw [hε, hc (cq d 0)]
    simp only [T] at hr ⊢
    linear_combination (c' : ℝ) * hr
  have e2' : ε' = T' d (n + 1) * (c - c' * cj d (n + 1)) := by
    rw [hε', hc (cj d 0)]
    simp only [T'] at hr' ⊢
    linear_combination (c' : ℝ) * hr'
  have hT1 : 0 < |T d (n + 1)| := abs_pos.2 (T_ne d hd hd1 (n + 1))
  have hεm : ε = |T d (n + 1)| * |(c : ℝ) - c' * cq d (n + 1)| := by
    rw [← abs_mul, ← e1', abs_of_pos h0]
  have hm1 : 1 < |(c : ℝ) - c' * cq d (n + 1)| := by
    by_contra hcon
    rw [not_lt] at hcon
    nlinarith
  have hmle : |(c : ℝ) - c' * cq d (n + 1)| ≤ cq d (n + 1) := by
    have h3 := T_abs d hd hd1 n
    rw [h3, hεm] at hge
    by_contra hcon
    rw [not_le] at hcon
    nlinarith
  have hprod : |T d (n + 1) * T' d (n + 1)| *
      (|(c : ℝ) - c' * cq d (n + 1)| * |(c : ℝ) - c' * cj d (n + 1)|) = 1 := by
    have h3 : ε * ε' = (T d (n + 1) * T' d (n + 1)) *
        (((c : ℝ) - c' * cq d (n + 1)) * ((c : ℝ) - c' * cj d (n + 1))) := by
      rw [e1', e2']; ring
    rw [← abs_mul ((c : ℝ) - c' * cq d (n + 1)), ← abs_mul, ← h3]
    exact hN
  have hTT := TT_ge d hd hd1 (n + 1)
  have hmm : |(c : ℝ) - c' * cq d (n + 1)| * |(c : ℝ) - c' * cj d (n + 1)| ≤ 1 := by
    by_contra hcon
    rw [not_le] at hcon
    nlinarith
  have hm'1 : |(c : ℝ) - c' * cj d (n + 1)| < 1 := by
    by_contra hcon
    rw [not_lt] at hcon
    nlinarith [abs_nonneg ((c : ℝ) - c' * cq d (n + 1))]
  have hcq := (cq_irr_gt d hd hd1 (n + 1)).2
  have hcj := cj_bd d hd hd1 (n + 1)
  have hmeq : |(c : ℝ) - c' * cq d (n + 1)| = cq d (n + 1) := by
    by_contra hne
    have hlt := lt_of_le_of_ne hmle hne
    obtain ⟨hc0, hc0'⟩ := adj (cq d (n + 1)) (cj d (n + 1)) hcq hcj.1 hcj.2 c c' hm'1 hlt
    rw [hc0, hc0'] at hm1
    simp at hm1
    linarith
  exact ⟨n, by rw [hεm, hmeq, T_abs d hd hd1 n]; ring⟩

/-! ### Periodicity -/

lemma cq_per (d : ℕ) (hd : ¬IsSquare d) (hd1 : 1 < d) (t : ℕ)
    (ht : ∀ n, pq d (n + t) = pq d n) : cq d t = cq d 0 := by
  have hx : ∀ n, cq d (n + t) - pq d n = (cq d (n + 1 + t))⁻¹ := by
    intro n
    rw [← ht n, Nat.add_right_comm]
    exact cq_step d (n + t)
  have b1 := gen_bound (pq d) (cq d) (cq_step d) (fun n => (cq_irr_gt d hd hd1 (n + 1)).2)
  have b2 := gen_bound (pq d) (fun j => cq d (j + t)) hx
    (fun n => (cq_irr_gt d hd hd1 (n + 1 + t)).2)
  have b2' : ∀ n, |(PP (pq d) n : ℝ) - QQ (pq d) n * cq d t| ≤ 1 := by
    intro n
    have := b2 n
    simpa using this
  by_contra hne
  have hpos : 0 < |cq d t - cq d 0| := abs_pos.2 (sub_ne_zero.2 hne)
  obtain ⟨N, hN⟩ := exists_nat_gt (2 / |cq d t - cq d 0|)
  have hQ := QQ_ge (pq d) (pq_pos d hd hd1) N
  have hQ' : (N : ℝ) ≤ QQ (pq d) (N + 2) := by exact_mod_cast hQ
  have h1 := b1 (N + 2)
  have h2 := b2' (N + 2)
  have h3 : |(QQ (pq d) (N + 2) : ℝ) * (cq d t - cq d 0)| ≤ 2 := by
    have h4 : (QQ (pq d) (N + 2) : ℝ) * (cq d t - cq d 0) =
        (PP (pq d) (N + 2) - QQ (pq d) (N + 2) * cq d 0) -
        (PP (pq d) (N + 2) - QQ (pq d) (N + 2) * cq d t) := by ring
    rw [h4]
    exact (abs_sub _ _).trans (by linarith)
  rw [abs_mul] at h3
  have hQabs : (N : ℝ) ≤ |(QQ (pq d) (N + 2) : ℝ)| := hQ'.trans (le_abs_self _)
  rw [div_lt_iff₀ hpos] at hN
  nlinarith

lemma cq_shift (d s : ℕ) (h : cq d s = cq d 0) : ∀ j, cq d (j + s) = cq d j
  | 0 => by rw [zero_add]; exact h
  | j + 1 => by rw [Nat.add_right_comm, cq_succ, cq_succ, cq_shift d s h j]

lemma T_per (d : ℕ) (hd : ¬IsSquare d) (hd1 : 1 < d) (t : ℕ)
    (h : ∀ j, cq d (j + t) = cq d j) : ∀ n, |T d (n + t)| = |T d n| * |T d t|
  | 0 => by rw [zero_add, T_zero]; simp
  | n + 1 => by
    have ih := T_per d hd hd1 t h n
    have a1 := T_abs d hd hd1 (n + t)
    have a2 := T_abs d hd hd1 n
    have hc : cq d (n + t + 1) = cq d (n + 1) := by
      rw [Nat.add_right_comm]; exact h (n + 1)
    have hpos := cq_pos d hd hd1 (n + 1)
    rw [a1, a2, hc] at ih
    rw [Nat.add_right_comm n 1 t]
    have h3 : cq d (n + 1) * |T d (n + t + 1)| = cq d (n + 1) * (|T d (n + 1)| * |T d t|) := by
      rw [ih]; ring
    exact mul_left_cancel₀ hpos.ne' h3

lemma T_per_pow (d : ℕ) (hd : ¬IsSquare d) (hd1 : 1 < d) (t : ℕ)
    (h : ∀ j, cq d (j + t) = cq d j) (k r : ℕ) :
    |T d (t * k + r)| = |T d t| ^ k * |T d r| := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [show t * (k + 1) + r = (t * k + r) + t by ring, T_per d hd hd1 t h, ih]
    ring

/-! ### The unit and its minimality -/

/-- The inverse (up to sign) of `tau d (n + 1)` when `n + 1` is a period. -/
noncomputable def sig (d n : ℕ) : ℤ√(d : ℤ) :=
  ⟨(-1) ^ n * (-QQ (pq d) n - QQ (pq d) (n + 1) * ⌊Real.sqrt d⌋),
    (-1) ^ n * (-QQ (pq d) (n + 1))⟩

lemma w_unit (d : ℕ) (hd : ¬IsSquare d) (hd1 : 1 < d) (n : ℕ) (hc : cq d (n + 1) = cq d 0) :
    tau d (n + 1) * sig d n = 1 := by
  apply e1_inj d hd
  rw [e1_mul, e1_tau, e1_one]
  have hdet : ((QQ (pq d) (n + 1) : ℝ) * PP (pq d) n - QQ (pq d) n * PP (pq d) (n + 1))
      = (-1) ^ n := by exact_mod_cast det (pq d) n
  have h2 : ((-1 : ℝ) ^ n) * (-1) ^ n = 1 := by rw [← mul_pow]; simp
  have hrec := T_rec d hd hd1 n
  rw [hc] at hrec
  simp only [e1, sig, T, cq_zero] at hrec ⊢
  push_cast
  linear_combination ((-1 : ℝ) ^ n) * hdet + h2 - ((-1 : ℝ) ^ n * QQ (pq d) (n + 1)) * hrec

lemma no_small_unit (d : ℕ) (hd : ¬IsSquare d) (hd1 : 1 < d) (n : ℕ)
    (hu : IsUnit (tau d (n + 1))) : cq d (n + 1) = cq d 0 := by
  obtain ⟨σ, hσ⟩ := hu.exists_right_inv
  have s1 : T d (n + 1) * e1 d σ = 1 := by rw [← e1_tau, ← e1_mul, hσ, e1_one]
  have s2 : T' d (n + 1) * e2 d σ = 1 := by rw [← e2_tau, ← e2_mul, hσ, e2_one]
  obtain ⟨ρ, hρ⟩ : ∃ ρ : ℤ√(d : ℤ), ρ = -(tau d n * σ) := ⟨_, rfl⟩
  have r1 : e1 d ρ = cq d (n + 1) := by
    rw [hρ, e1_neg, e1_mul, e1_tau, T_rec d hd hd1 n]
    linear_combination (cq d (n + 1)) * s1
  have r2 : e2 d ρ = cj d (n + 1) := by
    rw [hρ, e2_neg, e2_mul, e2_tau, T'_rec d hd hd1 n]
    linear_combination (cj d (n + 1)) * s2
  have hcq := (cq_irr_gt d hd hd1 (n + 1)).2
  have hcj := cj_bd d hd hd1 (n + 1)
  have hcj0 := cj_bd d hd hd1 0
  have hω : 0 < Real.sqrt d := Real.sqrt_pos.2 (by exact_mod_cast (by omega : 0 < d))
  simp only [e1] at r1
  simp only [e2] at r2
  have hV : 0 < ρ.im := by
    have h3 : (0 : ℝ) < ρ.im := by
      by_contra hcon
      rw [not_lt] at hcon
      have h4 : (ρ.im : ℝ) * Real.sqrt d ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hcon hω.le
      linarith [hcj.2]
    exact_mod_cast h3
  obtain ⟨lam, hlam⟩ : ∃ lam : ℤ√(d : ℤ), lam = tau d (n + 1) * ⟨⌊Real.sqrt d⌋, 1⟩ := ⟨_, rfl⟩
  obtain ⟨c, c', hc⟩ := comb (pq d) n (lam.re - lam.im * ⌊Real.sqrt d⌋) lam.im
  have hl1 : e1 d lam = T d (n + 1) * cq d 0 := by
    rw [hlam, e1_mul, e1_tau]
    simp [e1, cq_zero]
  have hl2 : e1 d lam = T d (n + 1) * (c - c' * cq d (n + 1)) := by
    have h := hc (cq d 0)
    have hr := T_rec d hd hd1 n
    simp only [T] at hr ⊢
    simp only [e1, cq_zero] at h hr ⊢
    push_cast at h
    linear_combination h + (c' : ℝ) * hr
  have hT := T_ne d hd hd1 (n + 1)
  have hlin : cq d 0 = c - c' * cq d (n + 1) := mul_left_cancel₀ hT (hl1.symm.trans hl2)
  rw [← r1, cq_zero] at hlin
  have hz := lin_irr d hd (⌊Real.sqrt d⌋ - c + c' * ρ.re) (1 + c' * ρ.im)
    (by push_cast; linear_combination hlin)
  have hV1 : ρ.im = 1 := by
    have h1 : ρ.im ∣ 1 := Dvd.intro_left (-c') (by linear_combination -hz.2)
    exact Int.eq_one_of_dvd_one hV.le h1
  have hU : ρ.re = ⌊Real.sqrt d⌋ := by
    rw [hV1] at r2
    rw [cj_zero] at hcj0
    push_cast at r2
    have h1 : ((ρ.re - ⌊Real.sqrt d⌋ : ℤ) : ℝ) < 1 := by
      push_cast; linarith [hcj.1, hcj.2, hcj0.1, hcj0.2]
    have h2 : (-1 : ℝ) < ((ρ.re - ⌊Real.sqrt d⌋ : ℤ) : ℝ) := by
      push_cast; linarith [hcj.1, hcj.2, hcj0.1, hcj0.2]
    have h1' : ρ.re - ⌊Real.sqrt d⌋ < 1 := by exact_mod_cast h1
    have h2' : -1 < ρ.re - ⌊Real.sqrt d⌋ := by exact_mod_cast h2
    omega
  rw [← r1, hV1, hU, cq_zero]
  push_cast
  ring

/-! ### Bookkeeping in the unit group -/

lemma fin1 {R : Type} [CommRing R] (v w : Rˣ) (k : ℕ)
    (h : (v : R) = (w : R) ^ k ∨ (v : R) = -(w : R) ^ k) : ∃ j : ℤ, v = w ^ j ∨ v = -w ^ j := by
  refine ⟨k, ?_⟩
  rcases h with h | h
  · left
    ext
    rw [zpow_natCast, Units.val_pow_eq_pow_val]
    exact h
  · right
    ext
    rw [Units.val_neg, zpow_natCast, Units.val_pow_eq_pow_val]
    exact h

lemma fin_neg {R : Type} [CommRing R] (v w : Rˣ) (h : ∃ j : ℤ, -v = w ^ j ∨ -v = -w ^ j) :
    ∃ j : ℤ, v = w ^ j ∨ v = -w ^ j := by
  obtain ⟨j, h | h⟩ := h
  · exact ⟨j, Or.inr (by rw [← h, neg_neg])⟩
  · exact ⟨j, Or.inl (neg_injective h)⟩

lemma fin_inv {R : Type} [CommRing R] (v w : Rˣ) (h : ∃ j : ℤ, v⁻¹ = w ^ j ∨ v⁻¹ = -w ^ j) :
    ∃ j : ℤ, v = w ^ j ∨ v = -w ^ j := by
  obtain ⟨j, h | h⟩ := h
  · exact ⟨-j, Or.inl (by rw [zpow_neg, ← h, inv_inv])⟩
  · have h2 : (-w ^ j)⁻¹ = -(w ^ j)⁻¹ :=
      inv_eq_of_mul_eq_one_right (by rw [neg_mul_neg, mul_inv_cancel])
    exact ⟨-j, Or.inr (by rw [zpow_neg, ← h2, ← h, inv_inv])⟩

lemma e1_inv_unit (d : ℕ) (u : (ℤ√(d : ℤ))ˣ) :
    e1 d ((u⁻¹ : (ℤ√(d : ℤ))ˣ) : ℤ√(d : ℤ)) = (e1 d u)⁻¹ := by
  have h : e1 d u * e1 d ((u⁻¹ : (ℤ√(d : ℤ))ˣ) : ℤ√(d : ℤ)) = 1 := by
    rw [← e1_mul, ← Units.val_mul, mul_inv_cancel, Units.val_one, e1_one]
  exact eq_inv_of_mul_eq_one_right h

end OMA.MO394655

open OMA.S_mo_394655 OMA.MO394655 in
theorem OMA.solution : type_of% @OMA.S_mo_394655.main := by
  intro d t hd1 hsf _ hleast
  have hd : ¬IsSquare d := by
    rintro ⟨r, hr⟩
    have h1 : IsUnit r := hsf r ⟨1, by rw [hr, mul_one]⟩
    rw [Nat.isUnit_iff] at h1
    subst h1
    omega
  obtain ⟨⟨ht0, htper⟩, htmin⟩ := hleast
  have hcqt : cq d t = cq d 0 := cq_per d hd hd1 t htper
  have hshift := cq_shift d t hcqt
  obtain ⟨n, rfl⟩ : ∃ n, t = n + 1 := Nat.exists_eq_succ_of_ne_zero ht0.ne'
  have hw := w_unit d hd hd1 n hcqt
  obtain ⟨w, hwval⟩ : ∃ w : (ℤ√(d : ℤ))ˣ, (w : ℤ√(d : ℤ)) = tau d (n + 1) :=
    ⟨⟨tau d (n + 1), sig d n, hw, by rw [mul_comm]; exact hw⟩, rfl⟩
  refine ⟨w, ?_, ?_⟩
  · rw [hwval]
    simp only [Nat.add_sub_cancel, tau, (PP_num (pq d) n).1, (QQ_den (pq d) n).1]
  · have core : ∀ e : (ℤ√(d : ℤ))ˣ, 0 < e1 d e → e1 d e ≤ 1 →
        ∃ k : ℕ, (e : ℤ√(d : ℤ)) = (w : ℤ√(d : ℤ)) ^ k ∨
          (e : ℤ√(d : ℤ)) = -(w : ℤ√(d : ℤ)) ^ k := by
      intro e h0 h1
      rcases h1.eq_or_lt with h1 | h1
      · exact ⟨0, Or.inl (e1_inj d hd (by rw [h1, pow_zero, e1_one]))⟩
      · obtain ⟨m, hm⟩ := unit_is_T d hd hd1
          ((e : ℤ√(d : ℤ)).re - (e : ℤ√(d : ℤ)).im * ⌊Real.sqrt d⌋) (e : ℤ√(d : ℤ)).im
          (e1 d e) (e2 d e)
          (by simp only [e1, cq_zero]; push_cast; ring)
          (by simp only [e2, cj_zero]; push_cast; ring)
          (unit_norm d e) h0 h1
        have hmr : (n + 1) * (m / (n + 1)) + m % (n + 1) = m := Nat.div_add_mod m (n + 1)
        have hr : m % (n + 1) < n + 1 := Nat.mod_lt _ (Nat.succ_pos n)
        obtain ⟨k, hk⟩ : ∃ k, k = m / (n + 1) := ⟨_, rfl⟩
        obtain ⟨r, hrdef⟩ : ∃ r, r = m % (n + 1) := ⟨_, rfl⟩
        rw [← hk, ← hrdef] at hmr
        rw [← hrdef] at hr
        have hT : |T d m| = |T d (n + 1)| ^ k * |T d r| := by
          rw [← hmr]
          exact T_per_pow d hd hd1 (n + 1) hshift k r
        have habs : e1 d e = |e1 d ((w : ℤ√(d : ℤ)) ^ k * tau d r)| := by
          rw [e1_mul, e1_pow, hwval, e1_tau, e1_tau, abs_mul, abs_pow, ← hT, hm]
        have hcases : (e : ℤ√(d : ℤ)) = (w : ℤ√(d : ℤ)) ^ k * tau d r ∨
            (e : ℤ√(d : ℤ)) = -((w : ℤ√(d : ℤ)) ^ k * tau d r) := by
          rcases abs_choice (e1 d ((w : ℤ√(d : ℤ)) ^ k * tau d r)) with h | h
          · left
            exact e1_inj d hd (by rw [habs, h])
          · right
            exact e1_inj d hd (by rw [habs, h, e1_neg])
        have hunit : IsUnit (tau d r) := by
          have h2 : IsUnit ((w : ℤ√(d : ℤ)) ^ k * tau d r) := by
            rcases hcases with h | h
            · rw [← h]
              exact e.isUnit
            · have h3 : (w : ℤ√(d : ℤ)) ^ k * tau d r = -(e : ℤ√(d : ℤ)) := by
                rw [h, neg_neg]
              rw [h3]
              exact e.isUnit.neg
          exact isUnit_of_mul_isUnit_right h2
        have hr0 : r = 0 := by
          by_contra hne
          obtain ⟨r', hr'⟩ := Nat.exists_eq_succ_of_ne_zero hne
          rw [hr'] at hunit hr
          have hc := no_small_unit d hd hd1 r' hunit
          have hsh := cq_shift d (r' + 1) hc
          have hmem : (r' + 1) ∈ {s : ℕ | 0 < s ∧ ∀ n, pq d (n + s) = pq d n} :=
            ⟨Nat.succ_pos _, fun j => by
              show ⌊cq d (j + (r' + 1))⌋ = ⌊cq d j⌋
              rw [hsh j]⟩
          have h4 := htmin hmem
          omega
        have ht0' : tau d 0 = 1 := by
          apply Zsqrtd.ext <;> simp [tau, PP, QQ]
        rw [hr0, ht0', mul_one] at hcases
        exact ⟨k, hcases⟩
    intro v
    have hx : e1 d v * e1 d ((v⁻¹ : (ℤ√(d : ℤ))ˣ) : ℤ√(d : ℤ)) = 1 := by
      rw [← e1_mul, ← Units.val_mul, mul_inv_cancel, Units.val_one, e1_one]
    have hxne : e1 d v ≠ 0 := left_ne_zero_of_mul_eq_one hx
    rcases lt_or_gt_of_ne hxne with hneg | hpos
    · apply fin_neg
      by_cases hle : -e1 d v ≤ 1
      · obtain ⟨k, hk⟩ := core (-v) (by rw [Units.val_neg, e1_neg]; linarith)
          (by rw [Units.val_neg, e1_neg]; exact hle)
        exact fin1 (-v) w k hk
      · rw [not_le] at hle
        apply fin_inv
        have h5 : e1 d (((-v)⁻¹ : (ℤ√(d : ℤ))ˣ) : ℤ√(d : ℤ)) = (-e1 d v)⁻¹ := by
          rw [e1_inv_unit, Units.val_neg, e1_neg]
        obtain ⟨k, hk⟩ := core ((-v)⁻¹) (by rw [h5]; exact inv_pos.2 (by linarith))
          (by rw [h5]; exact (inv_lt_one_of_one_lt₀ hle).le)
        exact fin1 ((-v)⁻¹) w k hk
    · by_cases hle : e1 d v ≤ 1
      · obtain ⟨k, hk⟩ := core v hpos hle
        exact fin1 v w k hk
      · rw [not_le] at hle
        apply fin_inv
        have h5 : e1 d ((v⁻¹ : (ℤ√(d : ℤ))ˣ) : ℤ√(d : ℤ)) = (e1 d v)⁻¹ := e1_inv_unit d v
        obtain ⟨k, hk⟩ := core (v⁻¹) (by rw [h5]; exact inv_pos.2 hpos)
          (by rw [h5]; exact (inv_lt_one_of_one_lt₀ hle).le)
        exact fin1 (v⁻¹) w k hk
