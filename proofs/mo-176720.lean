import OMAStatements.S_mo_176720

open OMA.S_mo_176720
open MeasureTheory intervalIntegral

namespace OMA.P_mo_176720

lemma absInt (u : ℝ → ℝ) (hu : ∀ a b : ℝ, IntervalIntegrable u volume a b)
    (a b z : ℝ) : IntervalIntegrable (fun x => |u x - z|) volume a b := by
  simpa only [Real.norm_eq_abs] using ((hu a b).sub intervalIntegrable_const).norm

lemma avgBound (u : ℝ → ℝ) (hu : ∀ a b : ℝ, IntervalIntegrable u volume a b)
    {a b : ℝ} (hab : a < b) (z : ℝ) :
    (b-a) * |avg u a b - z| ≤ ∫ x in a..b, |u x - z| := by
  have hl : 0 < b-a := sub_pos.mpr hab
  have he : (b-a) * (avg u a b - z) = ∫ x in a..b, u x - z := by
    rw [integral_sub (hu a b) intervalIntegrable_const, intervalIntegral.integral_const]
    simp only [smul_eq_mul, avg]
    field_simp
  rw [← abs_of_pos hl, ← abs_mul, he]
  exact abs_integral_le_integral_abs hab.le

lemma shiftBound (u : ℝ → ℝ) (hu : ∀ a b : ℝ, IntervalIntegrable u volume a b)
    {a b : ℝ} (hab : a ≤ b) (z w : ℝ) :
    (∫ x in a..b, |u x - z|) ≤ (∫ x in a..b, |u x - w|) + (b-a) * |w-z| := by
  have H := integral_mono hab (absInt u hu a b z)
    ((absInt u hu a b w).add (intervalIntegrable_const (c := |w-z|)))
    (fun x => abs_sub_le (u x) w z)
  rwa [integral_add (absInt u hu a b w) intervalIntegrable_const, intervalIntegral.integral_const,
    smul_eq_mul] at H

lemma shortBound (u : ℝ → ℝ) {r M : ℝ}
    (hs : ∀ c d : ℝ, c < d → d-c ≤ r → osc u c d ≤ M)
    {a b : ℝ} (hab : a < b) (hr : b-a ≤ r) :
    (∫ x in a..b, |u x - avg u a b|) ≤ (b-a)*M := by
  have H := hs a b hab hr
  unfold osc at H
  rw [inv_mul_eq_div] at H
  exact (div_le_iff₀ (sub_pos.mpr hab)).mp H |>.trans_eq (mul_comm M _)

lemma adjacent (u : ℝ → ℝ) (hu : ∀ a b : ℝ, IntervalIntegrable u volume a b)
    {r M : ℝ} (hs : ∀ c d : ℝ, c < d → d-c ≤ r → osc u c d ≤ M)
    (a h : ℝ) (hh : 0 < h) (hr : 2*h ≤ r) :
    |avg u (a+h) (a+h+h) - avg u a (a+h)| ≤ 4*M := by
  let z := avg u a (a+h+h)
  have H := shortBound u hs (a := a) (b := a+h+h) (by linarith) (by linarith)
  change (∫ x in a..a+h+h, |u x - z|) ≤ _ at H
  have H1 := avgBound u hu (a := a) (b := a+h) (by linarith) z
  have H2 := avgBound u hu (a := a+h) (b := a+h+h) (by linarith) z
  have L : ∀ x : ℝ, 0 ≤ |u x-z| := fun x => abs_nonneg _
  have J1 := integral_mono_interval (le_refl a) (show a ≤ a+h by linarith)
    (show a+h ≤ a+h+h by linarith) (ae_of_all _ L) (absInt u hu a (a+h+h) z)
  have J2 := integral_mono_interval (show a ≤ a+h by linarith)
    (show a+h ≤ a+h+h by linarith) (le_refl (a+h+h)) (ae_of_all _ L)
    (absInt u hu a (a+h+h) z)
  have E1 : h * |avg u a (a+h) - z| ≤ h * (2*M) := by
    calc
      _ = (a+h-a) * |avg u a (a+h) - z| := by ring
      _ ≤ _ := H1.trans (J1.trans H)
      _ = h * (2*M) := by ring
  have E2 : h * |avg u (a+h) (a+h+h) - z| ≤ h * (2*M) := by
    calc
      _ = (a+h+h-(a+h)) * |avg u (a+h) (a+h+h) - z| := by ring
      _ ≤ _ := H2.trans (J2.trans H)
      _ = h * (2*M) := by ring
  have F1 := le_of_mul_le_mul_left E1 hh
  have F2 := le_of_mul_le_mul_left E2 hh
  have T := abs_sub_le (avg u (a+h) (a+h+h)) z (avg u a (a+h))
  rw [abs_sub_comm z] at T
  linarith

lemma partitionBound (u : ℝ → ℝ) (hu : ∀ a b : ℝ, IntervalIntegrable u volume a b)
    {r M : ℝ} (hM : 0 ≤ M)
    (hs : ∀ c d : ℝ, c < d → d-c ≤ r → osc u c d ≤ M)
    (h : ℝ) (hh : 0 < h) (hr : 2*h ≤ r) (n : ℕ) (a : ℝ) :
    (∫ x in a..a+(n:ℝ)*h, |u x - avg u a (a+h)|) ≤ (n:ℝ)*h*(1+4*n)*M := by
  induction n generalizing a with
  | zero => simp
  | succ n ih =>
    let c := avg u a (a+h)
    let d := avg u (a+h) (a+h+h)
    have hn : 0 ≤ (n:ℝ) := Nat.cast_nonneg n
    have J := shortBound u hs (a := a) (b := a+h) (by linarith) (by linarith)
    change (∫ x in a..a+h, |u x-c|) ≤ _ at J
    have K := ih (a+h)
    change (∫ x in a+h..a+h+(n:ℝ)*h, |u x-d|) ≤ _ at K
    have S := shiftBound u hu (a := a+h) (b := a+h+(n:ℝ)*h)
      (by linarith [mul_nonneg hn hh.le]) c d
    have A : |d-c| ≤ 4*M := adjacent u hu hs a h hh hr
    have B := mul_le_mul_of_nonneg_left A (mul_nonneg hn hh.le)
    have E : a + (↑(n+1):ℝ)*h = a+h+(n:ℝ)*h := by push_cast; ring
    rw [E, ← integral_add_adjacent_intervals (absInt u hu a (a+h) c)
      (absInt u hu (a+h) (a+h+(n:ℝ)*h) c)]
    push_cast
    nlinarith [mul_nonneg (mul_nonneg hn hh.le) hM, mul_nonneg hh.le hM]

end OMA.P_mo_176720

open OMA.P_mo_176720

theorem OMA.solution : type_of% @OMA.S_mo_176720.main := by
  intro u hu r M hr hM hs a b hab hb
  let n := ⌈2*(b-a)/r⌉₊
  have hx : 0 < 2*(b-a)/r := div_pos (by linarith) hr
  have hn : 0 < n := Nat.ceil_pos.mpr hx
  have hnR : 0 < (n:ℝ) := by exact_mod_cast hn
  let h := (b-a)/(n:ℝ)
  have hh : 0 < h := div_pos (sub_pos.mpr hab) hnR
  have hnlo : 2*(b-a)/r ≤ (n:ℝ) := Nat.le_ceil _
  have hnhi : (n:ℝ) < 2*(b-a)/r+1 := Nat.ceil_lt_add_one hx.le
  have hlen : (n:ℝ)*h = b-a := by dsimp [h]; field_simp
  have hsmall : 2*h ≤ r := by
    apply (le_of_mul_le_mul_right ?_ hnR)
    have H := (div_le_iff₀ hr).mp hnlo
    nlinarith
  have E : a+(n:ℝ)*h = b := by linarith
  let c := avg u a (a+h)
  have P := partitionBound u hu hM hs h hh hsmall n a
  rw [E, hlen] at P
  change (∫ x in a..b, |u x-c|) ≤ _ at P
  have A := avgBound u hu hab c
  rw [abs_sub_comm] at A
  have S := shiftBound u hu hab.le (avg u a b) c
  have H : (∫ x in a..b, |u x - avg u a b|) ≤ (b-a)*(2+8*n)*M := by
    linarith
  have L : 2*(b-a)/r ≤ 2/r := by
    apply (div_le_div_iff_of_pos_right hr).mpr
    linarith
  have Q : 16/r = 8*(2/r) := by ring
  have N : 2+8*(n:ℝ) ≤ 10+16/r := by linarith only [hnhi,L,Q]
  unfold osc
  rw [inv_mul_eq_div]
  apply (div_le_iff₀ (sub_pos.mpr hab)).mpr
  calc
    _ ≤ (b-a)*(2+8*n)*M := H
    _ ≤ (10+16/r)*M*(b-a) := by
      nlinarith [mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left N (sub_nonneg.mpr hab.le)) hM]
