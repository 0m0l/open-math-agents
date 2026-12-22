import OMAStatements.S_mo_424667

open OMA.S_mo_424667

namespace OMA.P_mo_424667
open Real Filter Topology Set MeasureTheory

noncomputable def ph (z s : ℝ) : ℝ := -(z ^ 2 / (4 * s)) - 3 / 2 * Real.log s
noncomputable def G0 (z s : ℝ) : ℝ := z * Real.exp (ph z s)
noncomputable def G1 (z s : ℝ) : ℝ := (1 - z ^ 2 / (2 * s)) * Real.exp (ph z s)
noncomputable def G2 (z s : ℝ) : ℝ := (z ^ 3 / (4 * s ^ 2) - 3 * z / (2 * s)) * Real.exp (ph z s)

lemma ph_z (s z : ℝ) (hs : 0 < s) : HasDerivAt (fun z => ph z s) (-(z / (2 * s))) z := by
  have h := (((hasDerivAt_pow 2 z).div_const (4 * s)).neg).sub_const (3 / 2 * Real.log s)
  refine h.congr_deriv ?_
  field_simp
  ring

lemma ph_s (z s : ℝ) (hs : 0 < s) :
    HasDerivAt (fun s => ph z s) (z ^ 2 / (4 * s ^ 2) - 3 / (2 * s)) s := by
  have a := (hasDerivAt_id' s).const_mul (4 : ℝ)
  have b := (hasDerivAt_const s (z ^ 2)).div a (mul_pos four_pos hs).ne'
  have c := (Real.hasDerivAt_log hs.ne').const_mul (3 / 2 : ℝ)
  have d := b.neg.sub c
  refine d.congr_deriv ?_
  field_simp
  ring

lemma dG0z (s z : ℝ) (hs : 0 < s) : HasDerivAt (fun z => G0 z s) (G1 z s) z := by
  have h := (hasDerivAt_id' z).mul (ph_z s z hs).exp
  refine h.congr_deriv ?_
  unfold G1
  field_simp
  ring

lemma dG1z (s z : ℝ) (hs : 0 < s) : HasDerivAt (fun z => G1 z s) (G2 z s) z := by
  have h := (((hasDerivAt_pow 2 z).div_const (2 * s)).const_sub 1).mul (ph_z s z hs).exp
  refine h.congr_deriv ?_
  unfold G2
  field_simp
  ring

lemma dG0s (z s : ℝ) (hs : 0 < s) : HasDerivAt (fun s => G0 z s) (G2 z s) s := by
  have h := ((ph_s z s hs).exp).const_mul z
  refine h.congr_deriv ?_
  unfold G2
  field_simp

lemma G0_odd (z s : ℝ) : G0 (-z) s = -G0 z s := by
  unfold G0 ph; ring_nf

lemma eph_le (a b s z : ℝ) (ha : 0 < a) (has : a ≤ s) (hsb : s ≤ b) :
    Real.exp (ph z s) ≤ Real.exp (-(3 / 2) * Real.log a) * Real.exp (-(z ^ 2 / (4 * b))) := by
  rw [← Real.exp_add]; apply Real.exp_le_exp.mpr; unfold ph
  have hs : 0 < s := lt_of_lt_of_le ha has
  have h1 : z ^ 2 / (4 * b) ≤ z ^ 2 / (4 * s) :=
    div_le_div_of_nonneg_left (sq_nonneg z) (by positivity) (by linarith)
  have h2 : Real.log a ≤ Real.log s := Real.log_le_log ha has
  linarith

lemma tail (b z : ℝ) (hb : 0 < b) :
    (1 + |z|) ^ 3 * Real.exp (-(z ^ 2 / (4 * b))) ≤
      6 * Real.exp 1 * Real.exp (4 * b) * Real.exp (-|z|) := by
  have hw0 : 0 ≤ |z| := abs_nonneg z
  have hz2 : z ^ 2 = |z| ^ 2 := (sq_abs z).symm
  rw [hz2]
  have e1 : Real.exp (-(|z| ^ 2 / (4 * b))) ≤
      Real.exp (4 * b) * Real.exp (-|z|) * Real.exp (-|z|) := by
    rw [← Real.exp_add, ← Real.exp_add]; apply Real.exp_le_exp.mpr
    have : 2 * |z| - 4 * b ≤ |z| ^ 2 / (4 * b) := by
      rw [le_div_iff₀ (by positivity)]; nlinarith [sq_nonneg (|z| - 4 * b)]
    linarith
  have e2 : (1 + |z|) ^ 3 ≤ 6 * Real.exp 1 * Real.exp |z| := by
    have := Real.pow_div_factorial_le_exp (1 + |z|) (by linarith) 3
    rw [Real.exp_add] at this
    norm_num [Nat.factorial] at this
    linarith
  have e3 : Real.exp |z| * Real.exp (-|z|) = 1 := by rw [← Real.exp_add]; simp
  calc (1 + |z|) ^ 3 * Real.exp (-(|z| ^ 2 / (4 * b)))
      ≤ (6 * Real.exp 1 * Real.exp |z|) * (Real.exp (4 * b) * Real.exp (-|z|) * Real.exp (-|z|)) :=
        mul_le_mul e2 e1 (by positivity) (by positivity)
    _ = 6 * Real.exp 1 * Real.exp (4 * b) * Real.exp (-|z|) * (Real.exp |z| * Real.exp (-|z|)) := by
        ring
    _ = _ := by rw [e3, mul_one]

lemma idx (y : ℝ) (n : ℤ) :
    Real.exp (-|y - 1 - 4 * n|) ≤ Real.exp (|y| + 1) * Real.exp (-|(n : ℝ)|) := by
  rw [← Real.exp_add]; apply Real.exp_le_exp.mpr
  rcases abs_cases (n : ℝ) with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
    rcases abs_cases (y - 1 - 4 * n) with ⟨h3, h4⟩ | ⟨h3, h4⟩ <;>
    rcases abs_cases y with ⟨h5, h6⟩ | ⟨h5, h6⟩ <;> linarith

lemma sumE : Summable (fun n : ℤ => Real.exp (-|(n : ℝ)|)) := by
  rw [summable_int_iff_summable_nat_and_neg]
  constructor
  · simpa using Real.summable_exp_neg_nat
  · simpa using Real.summable_exp_neg_nat

noncomputable def Cc (a : ℝ) : ℝ := (1 + 1 / a) ^ 2

lemma P0b (a z : ℝ) (ha : 0 < a) : |z| ≤ Cc a * (1 + |z|) ^ 3 := by
  have hA : 0 < 1 / a := by positivity
  have hw := abs_nonneg z
  have h1 : 1 ≤ Cc a := by unfold Cc; nlinarith
  have h2 : |z| ≤ (1 + |z|) ^ 3 := by nlinarith [sq_nonneg |z|, pow_nonneg hw 3]
  calc |z| ≤ (1 + |z|) ^ 3 := h2
    _ ≤ Cc a * (1 + |z|) ^ 3 := le_mul_of_one_le_left (by positivity) h1

lemma P1b (a s z : ℝ) (ha : 0 < a) (has : a ≤ s) :
    |1 - z ^ 2 / (2 * s)| ≤ Cc a * (1 + |z|) ^ 3 := by
  have hs : 0 < s := lt_of_lt_of_le ha has
  have hq : z ^ 2 / (2 * s) ≤ z ^ 2 / (2 * a) :=
    div_le_div_of_nonneg_left (sq_nonneg _) (by positivity) (by linarith)
  have hq0 : 0 ≤ z ^ 2 / (2 * s) := by positivity
  have e : |1 - z ^ 2 / (2 * s)| ≤ 1 + z ^ 2 / (2 * a) := by
    rw [abs_le]; constructor <;> linarith
  have hA : 0 < 1 / a := by positivity
  have hw := abs_nonneg z
  have hz : z ^ 2 / (2 * a) = |z| ^ 2 * (1 / a) / 2 := by rw [sq_abs]; field_simp
  have key : 1 + z ^ 2 / (2 * a) ≤ Cc a * (1 + |z|) ^ 3 := by
    rw [hz]; unfold Cc
    nlinarith [mul_nonneg hA.le hw, mul_nonneg hA.le (sq_nonneg |z|), pow_nonneg hw 3,
      sq_nonneg |z|, mul_nonneg (mul_nonneg hA.le hA.le) (pow_nonneg hw 3),
      mul_nonneg (mul_nonneg hA.le hA.le) (sq_nonneg |z|), mul_nonneg (mul_nonneg hA.le hA.le) hw,
      mul_nonneg hA.le (pow_nonneg hw 3), mul_nonneg hA.le hA.le]
  linarith

lemma P2b (a s z : ℝ) (ha : 0 < a) (has : a ≤ s) :
    |z ^ 3 / (4 * s ^ 2) - 3 * z / (2 * s)| ≤ Cc a * (1 + |z|) ^ 3 := by
  have hs : 0 < s := lt_of_lt_of_le ha has
  have hA : 0 < 1 / a := by positivity
  have hw := abs_nonneg z
  have e1 : |z ^ 3 / (4 * s ^ 2)| ≤ |z| ^ 3 * (1 / a) ^ 2 / 4 := by
    rw [abs_div, abs_pow, abs_of_pos (by positivity : (0 : ℝ) < 4 * s ^ 2)]
    calc |z| ^ 3 / (4 * s ^ 2) ≤ |z| ^ 3 / (4 * a ^ 2) :=
          div_le_div_of_nonneg_left (by positivity) (by positivity) (by nlinarith)
      _ = |z| ^ 3 * (1 / a) ^ 2 / 4 := by field_simp
  have e2 : |3 * z / (2 * s)| ≤ 3 * |z| * (1 / a) / 2 := by
    rw [abs_div, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 * s),
      abs_of_pos (by norm_num : (0 : ℝ) < 3)]
    calc 3 * |z| / (2 * s) ≤ 3 * |z| / (2 * a) :=
          div_le_div_of_nonneg_left (by positivity) (by positivity) (by linarith)
      _ = 3 * |z| * (1 / a) / 2 := by field_simp
  have e3 := abs_sub (z ^ 3 / (4 * s ^ 2)) (3 * z / (2 * s))
  have key : |z| ^ 3 * (1 / a) ^ 2 / 4 + 3 * |z| * (1 / a) / 2 ≤ Cc a * (1 + |z|) ^ 3 := by
    unfold Cc
    nlinarith [mul_nonneg hA.le hw, mul_nonneg hA.le (sq_nonneg |z|), pow_nonneg hw 3,
      sq_nonneg |z|, mul_nonneg (mul_nonneg hA.le hA.le) (pow_nonneg hw 3),
      mul_nonneg (mul_nonneg hA.le hA.le) (sq_nonneg |z|), mul_nonneg (mul_nonneg hA.le hA.le) hw,
      mul_nonneg hA.le (pow_nonneg hw 3), mul_nonneg hA.le hA.le]
  linarith

noncomputable def K (a b R : ℝ) : ℝ :=
  Cc a * Real.exp (-(3 / 2) * Real.log a) * (6 * Real.exp 1 * Real.exp (4 * b)) * Real.exp (R + 1)

lemma gb (a b s R y : ℝ) (n : ℤ) (P : ℝ) (ha : 0 < a) (has : a ≤ s) (hsb : s ≤ b)
    (hy : |y| ≤ R) (hP : |P| ≤ Cc a * (1 + |y - 1 - 4 * n|) ^ 3) :
    |P * Real.exp (ph (y - 1 - 4 * n) s)| ≤ K a b R * Real.exp (-|(n : ℝ)|) := by
  set z := y - 1 - 4 * (n : ℝ) with hz
  have hb : 0 < b := by linarith
  have hC : 0 ≤ Cc a := by unfold Cc; positivity
  rw [abs_mul, abs_of_pos (Real.exp_pos _)]
  have h1 := eph_le a b s z ha has hsb
  have h2 := tail b z hb
  have h3 := idx y n
  have h4 : Real.exp (|y| + 1) ≤ Real.exp (R + 1) := Real.exp_le_exp.mpr (by linarith)
  calc |P| * Real.exp (ph z s)
      ≤ (Cc a * (1 + |z|) ^ 3) * (Real.exp (-(3 / 2) * Real.log a) * Real.exp (-(z ^ 2 / (4 * b)))) :=
        mul_le_mul hP h1 (by positivity) (by positivity)
    _ = Cc a * Real.exp (-(3 / 2) * Real.log a) * ((1 + |z|) ^ 3 * Real.exp (-(z ^ 2 / (4 * b)))) := by
        ring
    _ ≤ Cc a * Real.exp (-(3 / 2) * Real.log a) * (6 * Real.exp 1 * Real.exp (4 * b) * Real.exp (-|z|)) :=
        mul_le_mul_of_nonneg_left h2 (by positivity)
    _ ≤ Cc a * Real.exp (-(3 / 2) * Real.log a) * (6 * Real.exp 1 * Real.exp (4 * b) *
          (Real.exp (R + 1) * Real.exp (-|(n : ℝ)|))) := by
        gcongr
        exact h3.trans (mul_le_mul_of_nonneg_right h4 (by positivity))
    _ = K a b R * Real.exp (-|(n : ℝ)|) := by unfold K; ring

def Bd (P : ℝ → ℝ → ℝ) : Prop := ∀ (a b s R y : ℝ) (n : ℤ), 0 < a → a ≤ s → s ≤ b → |y| ≤ R →
  |P (y - 1 - 4 * n) s| ≤ K a b R * Real.exp (-|(n : ℝ)|)

lemma bd0 : Bd G0 := fun a b s R y n ha has hsb hy =>
  gb a b s R y n _ ha has hsb hy (P0b a _ ha)
lemma bd1 : Bd G1 := fun a b s R y n ha has hsb hy =>
  gb a b s R y n _ ha has hsb hy (P1b a s _ ha has)
lemma bd2 : Bd G2 := fun a b s R y n ha has hsb hy =>
  gb a b s R y n _ ha has hsb hy (P2b a s _ ha has)


noncomputable def F (P : ℝ → ℝ → ℝ) (y s : ℝ) : ℝ := ∑' n : ℤ, P (y - 1 - 4 * n) s

noncomputable def SE : ℝ := ∑' n : ℤ, Real.exp (-|(n : ℝ)|)

lemma F_summable (P : ℝ → ℝ → ℝ) (hP : Bd P) (y s : ℝ) (hs : 0 < s) :
    Summable (fun n : ℤ => P (y - 1 - 4 * n) s) :=
  Summable.of_norm_bounded (sumE.mul_left (K s s |y|))
    (fun n => by rw [Real.norm_eq_abs]; exact hP s s s |y| y n hs le_rfl le_rfl le_rfl)

lemma F_bound (P : ℝ → ℝ → ℝ) (hP : Bd P) (a b s R y : ℝ) (ha : 0 < a) (has : a ≤ s)
    (hsb : s ≤ b) (hy : |y| ≤ R) : |F P y s| ≤ K a b R * SE := by
  have := tsum_of_norm_bounded (f := fun n : ℤ => P (y - 1 - 4 * n) s)
    (sumE.hasSum.mul_left (K a b R))
    (fun n => by rw [Real.norm_eq_abs]; exact hP a b s R y n ha has hsb hy)
  rw [Real.norm_eq_abs] at this
  exact this

lemma ser_y (P Q : ℝ → ℝ → ℝ) (hPQ : ∀ s z, 0 < s → HasDerivAt (fun z => P z s) (Q z s) z)
    (hP : Bd P) (hQ : Bd Q) (s : ℝ) (hs : 0 < s) (y : ℝ) :
    HasDerivAt (fun y => F P y s) (F Q y s) y := by
  show HasDerivAt (fun y => ∑' n : ℤ, P (y - 1 - 4 * n) s) (∑' n : ℤ, Q (y - 1 - 4 * n) s) y
  refine hasDerivAt_tsum_of_isPreconnected (g := fun (n : ℤ) y => P (y - 1 - 4 * n) s)
    (g' := fun (n : ℤ) y => Q (y - 1 - 4 * n) s) (t := Ioo (y - 1) (y + 1)) (y₀ := y)
    (sumE.mul_left (K s s (|y| + 1))) isOpen_Ioo isPreconnected_Ioo ?_ ?_ ?_ ?_ ?_
  · intro n x _
    have h2 := (hPQ s (x - 1 - 4 * n) hs).comp x (((hasDerivAt_id' x).sub_const 1).sub_const (4 * (n : ℝ)))
    simp only [mul_one] at h2
    exact h2
  · intro n x hx
    rw [Real.norm_eq_abs]
    have hx' : |x| ≤ |y| + 1 := by
      rcases hx with ⟨h1, h2⟩
      rcases abs_cases x with ⟨h3, _⟩ | ⟨h3, _⟩ <;> rcases abs_cases y with ⟨h5, _⟩ | ⟨h5, _⟩ <;>
        linarith
    exact hQ s s s (|y| + 1) x n hs le_rfl le_rfl hx'
  · exact ⟨by linarith, by linarith⟩
  · exact F_summable P hP y s hs
  · exact ⟨by linarith, by linarith⟩

lemma ser_s (y s : ℝ) (hs : 0 < s) : HasDerivAt (fun s => F G0 y s) (F G2 y s) s := by
  show HasDerivAt (fun s => ∑' n : ℤ, G0 (y - 1 - 4 * n) s) (∑' n : ℤ, G2 (y - 1 - 4 * n) s) s
  refine hasDerivAt_tsum_of_isPreconnected (g := fun (n : ℤ) s => G0 (y - 1 - 4 * n) s)
    (g' := fun (n : ℤ) s => G2 (y - 1 - 4 * n) s) (t := Ioo (s / 2) (2 * s)) (y₀ := s)
    (sumE.mul_left (K (s / 2) (2 * s) |y|)) isOpen_Ioo isPreconnected_Ioo ?_ ?_ ?_ ?_ ?_
  · intro n x hx
    exact dG0s _ x (by linarith [hx.1])
  · intro n x hx
    rw [Real.norm_eq_abs]
    exact bd2 (s / 2) (2 * s) x |y| y n (by linarith) hx.1.le hx.2.le le_rfl
  · exact ⟨by linarith, by linarith⟩
  · exact F_summable G0 bd0 y s hs
  · exact ⟨by linarith, by linarith⟩

lemma F_one (s : ℝ) : F G0 1 s = 0 := by
  unfold F
  have e := Equiv.tsum_eq (Equiv.neg ℤ) (fun n : ℤ => G0 (1 - 1 - 4 * n) s)
  have h : ∀ c : ℤ, G0 (1 - 1 - 4 * (((Equiv.neg ℤ) c : ℤ) : ℝ)) s = -G0 (1 - 1 - 4 * c) s := by
    intro c
    rw [← G0_odd]; congr 1; simp <;> ring
  simp only [h, tsum_neg] at e
  linarith

lemma F_mone (s : ℝ) : F G0 (-1) s = 0 := by
  unfold F
  have e := Equiv.tsum_eq (Equiv.subLeft (-1 : ℤ)) (fun n : ℤ => G0 (-1 - 1 - 4 * n) s)
  have h : ∀ c : ℤ, G0 (-1 - 1 - 4 * (((Equiv.subLeft (-1 : ℤ)) c : ℤ) : ℝ)) s =
      -G0 (-1 - 1 - 4 * c) s := by
    intro c
    rw [← G0_odd]; congr 1; simp [Equiv.subLeft] <;> ring
  simp only [h, tsum_neg] at e
  linarith

noncomputable def Hc (P : ℝ → ℝ → ℝ) (y σ : ℝ) : ℝ := if 0 < σ then F P y σ else 0

lemma Hy (P Q : ℝ → ℝ → ℝ) (hPQ : ∀ s z, 0 < s → HasDerivAt (fun z => P z s) (Q z s) z)
    (hP : Bd P) (hQ : Bd Q) (σ y : ℝ) : HasDerivAt (fun y => Hc P y σ) (Hc Q y σ) y := by
  by_cases h : 0 < σ
  · simp only [Hc, if_pos h]; exact ser_y P Q hPQ hP hQ σ h y
  · simp only [Hc, if_neg h]; exact hasDerivAt_const _ _


lemma exp_neg_le (x : ℝ) (hx : 0 < x) : Real.exp (-x) ≤ 24 / x ^ 4 := by
  have h := Real.pow_div_factorial_le_exp x hx.le 4
  norm_num [Nat.factorial] at h
  rw [Real.exp_neg, inv_eq_one_div, div_le_div_iff₀ (Real.exp_pos x) (by positivity)]
  linarith

lemma tflat (d σ z : ℝ) (hd : 0 < d) (hσ : 0 < σ) (hσ1 : σ ≤ 1) (hz : d ≤ |z|) :
    |G0 z σ| ≤ (24 * 8 ^ 4 / d ^ 8) * σ ^ 2 * (6 * Real.exp 1 * Real.exp (4 * 2) * Real.exp (-|z|)) := by
  unfold G0
  rw [abs_mul, abs_of_pos (Real.exp_pos _)]
  have hl : Real.log σ ≤ 0 := Real.log_nonpos hσ.le hσ1
  have e2 : Real.exp (-2 * Real.log σ) = 1 / σ ^ 2 := by
    have : -2 * Real.log σ = -(Real.log (σ ^ 2)) := by rw [Real.log_pow]; push_cast; ring
    rw [this, Real.exp_neg, Real.exp_log (by positivity), inv_eq_one_div]
  have hz2 : d ^ 2 ≤ z ^ 2 := by rw [← sq_abs z]; exact pow_le_pow_left₀ hd.le hz 2
  have hA : z ^ 2 / 8 ≤ z ^ 2 / (8 * σ) :=
    div_le_div_of_nonneg_left (sq_nonneg z) (by positivity) (by linarith)
  have hB : d ^ 2 / (8 * σ) ≤ z ^ 2 / (8 * σ) := div_le_div_of_nonneg_right hz2 (by positivity)
  have hsplit : z ^ 2 / (4 * σ) = z ^ 2 / (8 * σ) + z ^ 2 / (8 * σ) := by field_simp; ring
  have e1 : Real.exp (ph z σ) ≤
      Real.exp (-2 * Real.log σ) * Real.exp (-(d ^ 2 / (8 * σ))) * Real.exp (-(z ^ 2 / (4 * 2))) := by
    rw [← Real.exp_add, ← Real.exp_add]; apply Real.exp_le_exp.mpr; unfold ph
    have : z ^ 2 / (4 * 2) = z ^ 2 / 8 := by norm_num
    rw [this]
    linarith
  have e3 := exp_neg_le (d ^ 2 / (8 * σ)) (by positivity)
  have e4 : 24 / (d ^ 2 / (8 * σ)) ^ 4 = 24 * 8 ^ 4 / d ^ 8 * σ ^ 4 := by field_simp <;> ring
  rw [e4] at e3
  have h5 := tail 2 z (by norm_num)
  have hw : |z| ≤ (1 + |z|) ^ 3 := by
    have := abs_nonneg z; nlinarith [sq_nonneg |z|, pow_nonneg this 3]
  have h6 : |z| * Real.exp (-(z ^ 2 / (4 * 2))) ≤ 6 * Real.exp 1 * Real.exp (4 * 2) * Real.exp (-|z|) :=
    le_trans (mul_le_mul_of_nonneg_right hw (by positivity)) h5
  calc |z| * Real.exp (ph z σ)
      ≤ |z| * (Real.exp (-2 * Real.log σ) * Real.exp (-(d ^ 2 / (8 * σ))) *
          Real.exp (-(z ^ 2 / (4 * 2)))) := mul_le_mul_of_nonneg_left e1 (abs_nonneg z)
    _ = (Real.exp (-2 * Real.log σ) * Real.exp (-(d ^ 2 / (8 * σ)))) *
          (|z| * Real.exp (-(z ^ 2 / (4 * 2)))) := by ring
    _ ≤ (1 / σ ^ 2 * (24 * 8 ^ 4 / d ^ 8 * σ ^ 4)) *
          (6 * Real.exp 1 * Real.exp (4 * 2) * Real.exp (-|z|)) := by
        rw [e2]
        apply mul_le_mul (mul_le_mul_of_nonneg_left e3 (by positivity)) h6 (by positivity)
          (by positivity)
    _ = _ := by field_simp

lemma dist_wall (y : ℝ) (hy : y ∈ Ioo (-1 : ℝ) 1) (n : ℤ) : 1 - y ≤ |y - 1 - 4 * n| := by
  rcases hy with ⟨h1, h2⟩
  rcases le_or_gt 0 n with hn | hn
  · have : (0 : ℝ) ≤ n := by exact_mod_cast hn
    rw [abs_of_nonpos (by linarith)]; linarith
  · have : (n : ℝ) ≤ -1 := by exact_mod_cast (show n ≤ -1 by omega)
    rw [abs_of_nonneg (by linarith)]; linarith

lemma Hc_flat (y : ℝ) (hy : y ∈ Ioo (-1 : ℝ) 1) : HasDerivAt (fun σ => Hc G0 y σ) 0 0 := by
  set d := 1 - y with hd
  have hd0 : 0 < d := by rw [hd]; linarith [hy.2]
  set C := (24 * 8 ^ 4 / d ^ 8) * (6 * Real.exp 1 * Real.exp (4 * 2)) * Real.exp (|y| + 1) * SE
  have hSE : 0 ≤ SE := tsum_nonneg (fun n => (Real.exp_pos _).le)
  have hC : 0 ≤ C := by positivity
  have hb : ∀ σ : ℝ, |σ| ≤ 1 → |Hc G0 y σ| ≤ C * |σ ^ 2| := by
    intro σ hσ
    by_cases h : 0 < σ
    · simp only [Hc, if_pos h]
      have hσ1 : σ ≤ 1 := by rw [abs_of_pos h] at hσ; exact hσ
      have := tsum_of_norm_bounded (f := fun n : ℤ => G0 (y - 1 - 4 * n) σ)
        (sumE.hasSum.mul_left ((24 * 8 ^ 4 / d ^ 8) * σ ^ 2 * (6 * Real.exp 1 * Real.exp (4 * 2)) *
          Real.exp (|y| + 1)))
        (fun n => by
          rw [Real.norm_eq_abs]
          refine (tflat d σ _ hd0 h hσ1 (dist_wall y hy n)).trans ?_
          have := idx y n
          have : Real.exp (-|y - 1 - 4 * n|) ≤ Real.exp (|y| + 1) * Real.exp (-|(n : ℝ)|) := this
          calc (24 * 8 ^ 4 / d ^ 8) * σ ^ 2 * (6 * Real.exp 1 * Real.exp (4 * 2) *
                Real.exp (-|y - 1 - 4 * n|))
              ≤ (24 * 8 ^ 4 / d ^ 8) * σ ^ 2 * (6 * Real.exp 1 * Real.exp (4 * 2) *
                (Real.exp (|y| + 1) * Real.exp (-|(n : ℝ)|))) := by gcongr
            _ = _ := by ring)
      rw [Real.norm_eq_abs] at this
      unfold F
      refine this.trans (le_of_eq ?_)
      rw [abs_of_nonneg (sq_nonneg σ)]
      simp only [C, SE]; ring
    · simp only [Hc, if_neg h, abs_zero]; positivity
  rw [hasDerivAt_iff_isLittleO]
  have h0 : Hc G0 y 0 = 0 := by simp [Hc]
  simp only [h0, sub_zero, smul_zero]
  have hO : (fun σ => Hc G0 y σ) =O[𝓝 0] (fun σ : ℝ => σ ^ 2) := by
    apply Asymptotics.IsBigO.of_bound C
    filter_upwards [Metric.closedBall_mem_nhds (0 : ℝ) one_pos] with σ hσ
    rw [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs] at hσ
    rw [Real.norm_eq_abs, Real.norm_eq_abs]
    exact hb σ hσ
  exact hO.trans_isLittleO (Asymptotics.isLittleO_pow_id (by norm_num))

lemma Ht (y : ℝ) (hy : y ∈ Ioo (-1 : ℝ) 1) (σ : ℝ) :
    HasDerivAt (fun σ => Hc G0 y σ) (Hc G2 y σ) σ := by
  rcases lt_trichotomy σ 0 with h | h | h
  · have hev : (fun σ => Hc G0 y σ) =ᶠ[𝓝 σ] fun _ => (0 : ℝ) := by
      filter_upwards [Iio_mem_nhds h] with x hx
      simp [Hc, not_lt.mpr (le_of_lt (show x < 0 from hx))]
    rw [show Hc G2 y σ = 0 by simp [Hc, not_lt.mpr h.le]]
    exact (hasDerivAt_const σ (0 : ℝ)).congr_of_eventuallyEq hev
  · subst h
    rw [show Hc G2 y 0 = 0 by simp [Hc]]
    exact Hc_flat y hy
  · have hev : (fun σ => Hc G0 y σ) =ᶠ[𝓝 σ] fun σ => F G0 y σ := by
      filter_upwards [Ioi_mem_nhds h] with x hx
      simp [Hc, show (0 : ℝ) < x from hx]
    rw [show Hc G2 y σ = F G2 y σ by simp [Hc, h]]
    exact (ser_s y σ h).congr_of_eventuallyEq hev

lemma Hc_wall (σ : ℝ) : Hc G0 1 σ = 0 ∧ Hc G0 (-1) σ = 0 := by
  by_cases h : 0 < σ
  · simp [Hc, h, F_one, F_mone]
  · simp [Hc, h]

noncomputable def W (P : ℝ → ℝ → ℝ) (y t : ℝ) : ℝ := ∑' k : ℕ, Hc P y (t - k)

lemma Wfin (P : ℝ → ℝ → ℝ) (y t : ℝ) (N : ℕ) (ht : t < N) :
    W P y t = ∑ k ∈ Finset.range N, Hc P y (t - k) := by
  unfold W
  apply tsum_eq_sum
  intro k hk
  have : (N : ℝ) ≤ k := by
    rw [Finset.mem_range, not_lt] at hk; exact_mod_cast hk
  simp only [Hc]
  rw [if_neg (by linarith)]

lemma Wy (P Q : ℝ → ℝ → ℝ) (hPQ : ∀ s z, 0 < s → HasDerivAt (fun z => P z s) (Q z s) z)
    (hP : Bd P) (hQ : Bd Q) (t y : ℝ) : HasDerivAt (fun y => W P y t) (W Q y t) y := by
  obtain ⟨N, hN⟩ := exists_nat_gt t
  have e1 : (fun y => W P y t) = fun y => ∑ k ∈ Finset.range N, Hc P y (t - k) :=
    funext (fun y => Wfin P y t N hN)
  rw [e1, Wfin Q y t N hN]
  exact HasDerivAt.fun_sum (fun k _ => Hy P Q hPQ hP hQ (t - k) y)

lemma Wt (y : ℝ) (hy : y ∈ Ioo (-1 : ℝ) 1) (t : ℝ) :
    HasDerivAt (fun t => W G0 y t) (W G2 y t) t := by
  obtain ⟨N, hN⟩ := exists_nat_gt t
  have hev : (fun t => W G0 y t) =ᶠ[𝓝 t] fun t => ∑ k ∈ Finset.range N, Hc G0 y (t - k) := by
    filter_upwards [Iio_mem_nhds hN] with x hx
    exact Wfin G0 y x N hx
  rw [Wfin G2 y t N hN]
  refine HasDerivAt.congr_of_eventuallyEq ?_ hev
  refine HasDerivAt.fun_sum (fun k _ => ?_)
  have h2 := (Ht y hy (t - k)).comp t ((hasDerivAt_id' t).sub_const (k : ℝ))
  simp only [mul_one] at h2
  exact h2


lemma G0_lower (r y : ℝ) (hr : 0 < r) (hy1 : 1 - r ≤ y) (hy2 : y ≤ 1 - r / 2) :
    Real.exp (-1 / 4) / 2 / r ^ 2 ≤ |G0 (y - 1) (r ^ 2)| := by
  unfold G0
  rw [abs_mul, abs_of_pos (Real.exp_pos _), abs_of_nonpos (by linarith)]
  have hz : (y - 1) ^ 2 / (4 * r ^ 2) ≤ 1 / 4 := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith
  have hl : Real.log (r ^ 2) = 2 * Real.log r := by rw [Real.log_pow]; push_cast; ring
  have e3 : Real.exp (-(3 * Real.log r)) = 1 / r ^ 3 := by
    rw [show 3 * Real.log r = Real.log (r ^ 3) by rw [Real.log_pow]; push_cast; ring,
      Real.exp_neg, Real.exp_log (by positivity), inv_eq_one_div]
  have e1 : Real.exp (-1 / 4) * Real.exp (-(3 * Real.log r)) ≤ Real.exp (ph (y - 1) (r ^ 2)) := by
    rw [← Real.exp_add]; apply Real.exp_le_exp.mpr; unfold ph; rw [hl]; linarith
  rw [e3] at e1
  calc Real.exp (-1 / 4) / 2 / r ^ 2 = (r / 2) * (Real.exp (-1 / 4) * (1 / r ^ 3)) := by
        field_simp
    _ ≤ -(y - 1) * Real.exp (ph (y - 1) (r ^ 2)) :=
        mul_le_mul (by linarith) e1 (by positivity) (by linarith)

lemma Fsplit (y σ : ℝ) (hσ : 0 < σ) :
    F G0 y σ = G0 (y - 1) σ + ∑' n : ℤ, if n = 0 then 0 else G0 (y - 1 - 4 * n) σ := by
  unfold F
  rw [(F_summable G0 bd0 y σ hσ).tsum_eq_add_tsum_ite 0]
  simp

noncomputable def B1 : ℝ :=
  (24 * 8 ^ 4 / 3 ^ 8) * (6 * Real.exp 1 * Real.exp (4 * 2)) * Real.exp (1 + 1) * SE

lemma rest_bound (y σ : ℝ) (hy0 : 0 ≤ y) (hy1 : y ≤ 1) (hσ : 0 < σ) (hσ1 : σ ≤ 1) :
    |∑' n : ℤ, if n = 0 then 0 else G0 (y - 1 - 4 * n) σ| ≤ B1 := by
  have := tsum_of_norm_bounded (f := fun n : ℤ => if n = 0 then 0 else G0 (y - 1 - 4 * n) σ)
    (sumE.hasSum.mul_left ((24 * 8 ^ 4 / 3 ^ 8) * (6 * Real.exp 1 * Real.exp (4 * 2)) *
      Real.exp (1 + 1)))
    (fun n => by
      rw [Real.norm_eq_abs]
      by_cases hn : n = 0
      · simp only [hn, if_true, abs_zero]; positivity
      · simp only [hn, if_false]
        have h3 : (3 : ℝ) ≤ |y - 1 - 4 * n| := by
          rcases le_or_gt 1 n with h | h
          · have : (1 : ℝ) ≤ n := by exact_mod_cast h
            rw [abs_of_nonpos (by linarith)]; linarith
          · have : (n : ℝ) ≤ -1 := by exact_mod_cast (show n ≤ -1 by omega)
            rw [abs_of_nonneg (by linarith)]; linarith
        refine (tflat 3 σ _ (by norm_num) hσ hσ1 h3).trans ?_
        have hi := idx y n
        have hy' : Real.exp (|y| + 1) ≤ Real.exp (1 + 1) :=
          Real.exp_le_exp.mpr (by rw [abs_of_nonneg hy0]; linarith)
        have hs2 : σ ^ 2 ≤ 1 := by nlinarith
        calc (24 * 8 ^ 4 / 3 ^ 8) * σ ^ 2 * (6 * Real.exp 1 * Real.exp (4 * 2) *
              Real.exp (-|y - 1 - 4 * n|))
            ≤ (24 * 8 ^ 4 / 3 ^ 8) * 1 * (6 * Real.exp 1 * Real.exp (4 * 2) *
              (Real.exp (1 + 1) * Real.exp (-|(n : ℝ)|))) := by
              gcongr
              exact hi.trans (mul_le_mul_of_nonneg_right hy' (by positivity))
          _ = _ := by ring)
  rw [Real.norm_eq_abs] at this
  refine this.trans (le_of_eq ?_)
  unfold B1 SE; ring

noncomputable def uu (_x y t : ℝ) : ℝ := y + W G0 y t
noncomputable def zz (_x _y _t : ℝ) : ℝ := 0

lemma dW1 (t y : ℝ) : HasDerivAt (fun y => W G0 y t) (W G1 y t) y :=
  Wy G0 G1 (fun s z hs => dG0z s z hs) bd0 bd1 t y
lemma dW2 (t y : ℝ) : HasDerivAt (fun y => W G1 y t) (W G2 y t) y :=
  Wy G1 G2 (fun s z hs => dG1z s z hs) bd1 bd2 t y
lemma contW (t : ℝ) : Continuous (fun y => W G0 y t) :=
  continuous_iff_continuousAt.2 (fun y => (dW1 t y).continuousAt)

lemma W_wall (t : ℝ) : W G0 1 t = 0 ∧ W G0 (-1) t = 0 := by
  unfold W
  simp [Hc_wall]

lemma i4lem (r A : ℝ) (hr0 : 0 < r) (hr1 : r ≤ 1 / 2) (hr3 : r ≤ A ^ 2 / 8) (hA : 0 < A) :
    1 ≤ (r / 2) * (A / (2 * r ^ 2)) ^ 2 := by
  have e : (r / 2) * (A / (2 * r ^ 2)) ^ 2 = A ^ 2 / (8 * r ^ 3) := by field_simp; ring
  rw [e, le_div_iff₀ (by positivity)]
  have h2 : r ^ 2 ≤ 1 := by nlinarith
  have : r ^ 3 ≤ r := by nlinarith
  linarith

end OMA.P_mo_424667

open OMA.P_mo_424667 Set MeasureTheory

set_option maxHeartbeats 1000000 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_424667.main) := by
  intro h
  have hderiv : ∀ x t : ℝ, deriv (fun b => uu x b t) = fun b => 1 + W G1 b t := by
    intro x t; funext b
    exact ((hasDerivAt_id' b).add (dW1 t b)).deriv
  have heq : equations 1 uu zz zz := by
    intro x y hy t _
    refine ⟨W G2 y t, 0, 1 + W G1 y t, 0, W G2 y t, 0, 0, 0, 0, 0, 0, 0, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · refine ⟨?_, ?_, ?_, ?_, ?_⟩
      · exact ((Wt y hy t).const_add y).hasDerivWithinAt
      · exact hasDerivAt_const x (y + W G0 y t)
      · exact (hasDerivAt_id' y).add (dW1 t y)
      · have : (fun a => uu a y t) = fun _ => y + W G0 y t := rfl
        rw [this, deriv_const']; exact hasDerivAt_const _ _
      · rw [hderiv]; exact (dW2 t y).const_add 1
    · refine ⟨?_, ?_, ?_, ?_, ?_⟩
      · exact hasDerivWithinAt_const t _ (0 : ℝ)
      · exact hasDerivAt_const x (0 : ℝ)
      · exact hasDerivAt_const y (0 : ℝ)
      · have : (fun a => zz a y t) = fun _ => (0 : ℝ) := rfl
        rw [this, deriv_const']; exact hasDerivAt_const _ _
      · have : (fun b => zz x b t) = fun _ => (0 : ℝ) := rfl
        rw [this, deriv_const']; exact hasDerivAt_const _ _
    · exact hasDerivAt_const x (0 : ℝ)
    · exact hasDerivAt_const y (0 : ℝ)
    · simp only [zz]; ring
    · simp only [zz]; ring
    · ring
  have hbd : boundary 1 uu zz zz := by
    intro t _ x
    refine ⟨?_, continuousOn_const, ?_, ?_⟩
    · exact (continuous_id.add (contW t)).continuousOn
    · intro y _; exact ⟨rfl, rfl, rfl⟩
    · intro b hb
      rcases hb with rfl | rfl
      · refine ⟨?_, rfl, hasDerivWithinAt_const _ _ _⟩
        simp [uu, (W_wall t).2]
      · refine ⟨?_, rfl, hasDerivWithinAt_const _ _ _⟩
        simp [uu, (W_wall t).1]
  have hcont : ∀ t : ℝ, 0 < t →
      ContinuousOn (fun z : ℝ × ℝ => uu z.1 z.2 t) (cell 1) ∧
      ContinuousOn (fun z : ℝ × ℝ => zz z.1 z.2 t) (cell 1) ∧
      ContinuousOn (fun z : ℝ × ℝ => zz z.1 z.2 t) (cell 1) := by
    intro t _
    exact ⟨(continuous_snd.add ((contW t).comp continuous_snd)).continuousOn,
      continuousOn_const, continuousOn_const⟩
  have hT := h 1 1 one_pos one_pos uu zz zz heq hbd hcont
  have hmp : ∀ t, meanPressure 1 zz t = 0 := by intro t; simp [meanPressure, zz]
  have hfun : (fun t => ∫ z in cell 1, (uu z.1 z.2 t - z.2) ^ 2 + (zz z.1 z.2 t) ^ 2 +
      (zz z.1 z.2 t - meanPressure 1 zz t) ^ 2) = fun t => ∫ z in cell 1, (W G0 z.2 t) ^ 2 := by
    funext t; congr 1; funext z; simp [uu, zz, hmp]
  rw [hfun] at hT
  obtain ⟨T, hT'⟩ := Filter.eventually_atTop.mp (hT.eventually (gt_mem_nhds one_pos))
  set N : ℕ := ⌈T⌉₊ with hN
  have hTN : T ≤ N := Nat.le_ceil T
  have hSE : 0 ≤ SE := tsum_nonneg (fun n => (Real.exp_pos _).le)
  have hB1 : 0 ≤ B1 := by unfold B1; positivity
  have hK : 0 ≤ K 1 (N + 1) 1 := by unfold K Cc; positivity
  set Bp : ℝ := N * (K 1 (N + 1) 1 * SE) with hBp
  have hBp0 : 0 ≤ Bp := by positivity
  set B : ℝ := B1 + Bp with hB
  set A : ℝ := Real.exp (-1 / 4) / 2 with hA
  have hA0 : 0 < A := by positivity
  set r : ℝ := min (1 / 2) (min (A / (2 * B + 1)) (A ^ 2 / 8)) with hr
  have hr0 : 0 < r := by
    rw [hr]; apply lt_min (by norm_num); apply lt_min (by positivity) (by positivity)
  have hr1 : r ≤ 1 / 2 := min_le_left _ _
  have hr2 : r ≤ A / (2 * B + 1) := (min_le_right _ _).trans (min_le_left _ _)
  have hr3 : r ≤ A ^ 2 / 8 := (min_le_right _ _).trans (min_le_right _ _)
  set t : ℝ := N + r ^ 2 with ht
  have htT : T ≤ t := by rw [ht]; nlinarith
  have hlt := hT' t htT
  -- pointwise lower bound
  have hBle : B ≤ A / (2 * r ^ 2) := by
    rw [le_div_iff₀ (by positivity)]
    have h1 : r * (2 * B + 1) ≤ A := by
      rw [le_div_iff₀ (by positivity)] at hr2; linarith
    nlinarith
  have hpt : ∀ y ∈ Icc (1 - r) (1 - r / 2), A / (2 * r ^ 2) ≤ |W G0 y t| := by
    intro y hy
    rcases hy with ⟨hy1, hy2⟩
    have hy0 : 0 ≤ y := by linarith
    have hy1' : y ≤ 1 := by linarith
    have hyabs : |y| ≤ 1 := by rw [abs_of_nonneg hy0]; exact hy1'
    have hr2pos : 0 < r ^ 2 := by positivity
    have hr2le : r ^ 2 ≤ 1 := by nlinarith
    rw [Wfin G0 y t (N + 1) (by push_cast; rw [ht]; nlinarith), Finset.sum_range_succ]
    have hlast : t - (N : ℕ) = r ^ 2 := by rw [ht]; ring
    rw [hlast]
    simp only [Hc, if_pos hr2pos]
    rw [Fsplit y (r ^ 2) hr2pos]
    have hlow := G0_lower r y hr0 hy1 hy2
    have hrest := rest_bound y (r ^ 2) hy0 hy1' hr2pos hr2le
    have hpast : |∑ k ∈ Finset.range N, (if 0 < t - k then F G0 y (t - k) else 0)| ≤ Bp := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      calc ∑ k ∈ Finset.range N, |(if 0 < t - k then F G0 y (t - k) else 0)|
          ≤ ∑ k ∈ Finset.range N, K 1 (N + 1) 1 * SE := by
            apply Finset.sum_le_sum
            intro k hk
            have hk' : (k : ℝ) + 1 ≤ N := by
              rw [Finset.mem_range] at hk; exact_mod_cast hk
            have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
            have hpos : 0 < t - k := by rw [ht]; nlinarith
            rw [if_pos hpos]
            exact F_bound G0 bd0 1 (N + 1) (t - k) 1 y one_pos (by rw [ht]; nlinarith)
              (by rw [ht]; nlinarith) hyabs
        _ = Bp := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    have hA2 : A / r ^ 2 = Real.exp (-1 / 4) / 2 / r ^ 2 := by rw [hA]
    have hsplitA : A / r ^ 2 = A / (2 * r ^ 2) + A / (2 * r ^ 2) := by field_simp; ring
    set P := ∑ k ∈ Finset.range N, (if 0 < t - k then F G0 y (t - k) else 0)
    set Rr := ∑' n : ℤ, if n = 0 then 0 else G0 (y - 1 - 4 * n) (r ^ 2)
    have tri : |G0 (y - 1) (r ^ 2)| ≤ |P + (G0 (y - 1) (r ^ 2) + Rr)| + |P| + |Rr| := by
      have e1 := abs_sub (P + (G0 (y - 1) (r ^ 2) + Rr) - P) Rr
      have e2 := abs_sub (P + (G0 (y - 1) (r ^ 2) + Rr)) P
      have e3 : P + (G0 (y - 1) (r ^ 2) + Rr) - P - Rr = G0 (y - 1) (r ^ 2) := by ring
      rw [e3] at e1
      linarith
    linarith
  -- integral lower bound
  have hcell : cell 1 = Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1 := rfl
  set Rt : Set (ℝ × ℝ) := Icc (0 : ℝ) 1 ×ˢ Icc (1 - r) (1 - r / 2) with hRt
  have hsub : Rt ⊆ cell 1 := by
    rw [hcell]; exact prod_mono subset_rfl (Icc_subset_Icc (by linarith) (by linarith))
  have hcf : Continuous (fun z : ℝ × ℝ => (W G0 z.2 t) ^ 2) :=
    ((contW t).comp continuous_snd).pow 2
  have hint : IntegrableOn (fun z : ℝ × ℝ => (W G0 z.2 t) ^ 2) (cell 1) :=
    hcf.continuousOn.integrableOn_compact (by rw [hcell]; exact isCompact_Icc.prod isCompact_Icc)
  have i1 : ∫ z in Rt, (W G0 z.2 t) ^ 2 ≤ ∫ z in cell 1, (W G0 z.2 t) ^ 2 :=
    setIntegral_mono_set hint (ae_of_all _ (fun z => sq_nonneg _)) hsub.eventuallyLE
  have i2 : ∫ z in Rt, (A / (2 * r ^ 2)) ^ 2 ≤ ∫ z in Rt, (W G0 z.2 t) ^ 2 := by
    apply setIntegral_mono_on
    · exact continuous_const.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)
    · exact hint.mono_set hsub
    · exact measurableSet_Icc.prod measurableSet_Icc
    · intro z hz
      have := hpt z.2 hz.2
      have h0 : 0 ≤ A / (2 * r ^ 2) := by positivity
      calc (A / (2 * r ^ 2)) ^ 2 ≤ |W G0 z.2 t| ^ 2 := pow_le_pow_left₀ h0 this 2
        _ = (W G0 z.2 t) ^ 2 := sq_abs _
  have i3 : ∫ z in Rt, (A / (2 * r ^ 2)) ^ 2 = (r / 2) * (A / (2 * r ^ 2)) ^ 2 := by
    rw [setIntegral_const, smul_eq_mul]
    congr 1
    simp only [Measure.real, Rt, Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Icc]
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by linarith), ENNReal.toReal_ofReal (by linarith)]
    ring
  have i4 : 1 ≤ (r / 2) * (A / (2 * r ^ 2)) ^ 2 := i4lem r A hr0 hr1 hr3 hA0
  linarith
