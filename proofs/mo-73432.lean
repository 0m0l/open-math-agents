import OMAStatements.S_mo_73432
import Mathlib
-- Credit: @pankajarm

namespace OMA.X241w1e
open OMA.S_mo_73432

theorem pt_apply (m : ℕ) (x y : ℝ) (k : Fin (m + 2)) :
    pt m x y k = if k.val = 0 then x else if k.val = 1 then y else 0 := by
  simp [pt]

theorem pt_sub (m : ℕ) (x y x' y' : ℝ) : pt m x y - pt m x' y' = pt m (x - x') (y - y') := by
  ext k; simp only [PiLp.sub_apply, pt_apply]; split_ifs <;> ring

theorem pt_add (m : ℕ) (x y x' y' : ℝ) : pt m x y + pt m x' y' = pt m (x + x') (y + y') := by
  ext k; simp only [PiLp.add_apply, pt_apply]; split_ifs <;> ring

theorem pt_smul (m : ℕ) (c x y : ℝ) : c • pt m x y = pt m (c * x) (c * y) := by
  ext k; simp only [PiLp.smul_apply, pt_apply, smul_eq_mul]; split_ifs <;> ring

theorem pt_x (m : ℕ) (x y : ℝ) : pt m x y 0 = x := by simp [pt_apply]
theorem pt_y (m : ℕ) (x y : ℝ) : pt m x y 1 = y := by simp [pt_apply]

theorem dist_pt (m : ℕ) (x y x' y' : ℝ) :
    dist (pt m x y) (pt m x' y') = √((x - x') ^ 2 + (y - y') ^ 2) := by
  rw [EuclideanSpace.dist_eq]
  congr 1
  rw [Fin.sum_univ_succ, Fin.sum_univ_succ]
  simp [pt_apply, Fin.succ, Real.dist_eq, sq_abs]


theorem pt_sum (m : ℕ) (f g : Fin 4 → ℝ) :
    ∑ j, pt m (f j) (g j) = pt m (∑ j, f j) (∑ j, g j) := by
  simp only [Fin.sum_univ_four, pt_add]

theorem upd_pt {m : ℕ} (X : Cloud 1) (u v : Fin 4 → ℝ) (i : Fin 4) :
    update X (fun i => pt m (u i) (v i)) i =
      pt m ((1/4) * ∑ j, (dist (X i) (X j) / dist (pt m (u i) (v i)) (pt m (u j) (v j))) *
        (u i - u j))
        ((1/4) * ∑ j, (dist (X i) (X j) / dist (pt m (u i) (v i)) (pt m (u j) (v j))) *
        (v i - v j)) := by
  unfold update
  simp only [pt_sub, pt_smul, pt_sum]

theorem pt_inj {m : ℕ} {x y x' y' : ℝ} (h : pt m x y = pt m x' y') : x = x' ∧ y = y' := by
  constructor
  · have := congrArg (fun z : E m => z 0) h
    simpa [pt_x] using this
  · have := congrArg (fun z : E m => z 1) h
    simpa [pt_y] using this

theorem upd_scale {m : ℕ} (X : Cloud 1) (Y : Cloud m) (c : ℝ) (hc : 0 < c) :
    update X (fun i => c • Y i) = update X Y := by
  funext i
  unfold update
  congr 1
  refine Finset.sum_congr rfl (fun j _ => ?_)
  rw [dist_smul₀, Real.norm_eq_abs, abs_of_pos hc, ← smul_sub, smul_smul]
  congr 1
  rw [mul_comm c, ← div_div, div_mul_cancel₀ _ hc.ne']


theorem sq_root (x y : ℝ) (hy : 0 ≤ y) (h : x = y ^ 2) : √x = y := by
  rw [h, Real.sqrt_sq hy]

def T (α β γ : ℝ) : Fin 4 → Fin 4 → ℝ :=
  ![![0, α, β, γ], ![α, 0, γ, β], ![β, γ, 0, α], ![γ, β, α, 0]]

theorem rect_eq (h : ℝ) (i : Fin 4) :
    rectangle h i = pt 1 (![1, -1, -1, 1] i) (![h, h, -h, -h] i) := by
  fin_cases i <;> rfl

theorem distX (h q : ℝ) (hh : 0 < h) (hq0 : 0 < q) (hq : q ^ 2 = 1 + h ^ 2) (i j : Fin 4) :
    dist (rectangle h i) (rectangle h j) = T 2 (2 * q) (2 * h) i j := by
  rw [rect_eq, rect_eq, dist_pt]
  refine sq_root _ _ ?_ ?_
  · fin_cases i <;> fin_cases j <;> simp [T] <;> positivity
  · fin_cases i <;> fin_cases j <;> simp [T] <;> first | ring1 | linear_combination 4 * hq | linear_combination (-4) * hq


def uu (a : ℝ) : Fin 4 → ℝ := ![a, -a, -a, a]
def vv (b : ℝ) : Fin 4 → ℝ := ![b, -b, b, -b]

theorem distY (m : ℕ) (h q s L : ℝ) (hh : 0 < h) (hq0 : 0 < q) (hs0 : 0 < s) (hL0 : 0 < L)
    (hq : q ^ 2 = 1 + h ^ 2) (hs : s ^ 2 = 1 + 2 * h ^ 2) (i j : Fin 4) :
    dist (pt m (uu (L * q) i) (vv (L * h) i)) (pt m (uu (L * q) j) (vv (L * h) j)) =
      T (2 * L * s) (2 * L * q) (2 * L * h) i j := by
  rw [dist_pt]
  refine sq_root _ _ ?_ ?_
  · fin_cases i <;> fin_cases j <;> simp [T] <;> positivity
  · fin_cases i <;> fin_cases j <;> simp [T, uu, vv] <;>
      first | ring1 | linear_combination 4 * L ^ 2 * (hq - hs)

theorem fixedY (m : ℕ) (h q s L : ℝ) (hh : 0 < h) (hq0 : 0 < q) (hs0 : 0 < s) (hL0 : 0 < L)
    (hq : q ^ 2 = 1 + h ^ 2) (hs : s ^ 2 = 1 + 2 * h ^ 2) (hL : 2 * L * s = 1 + s) :
    update (rectangle h) (fun i => pt m (uu (L * q) i) (vv (L * h) i)) =
      (fun i => pt m (uu (L * q) i) (vv (L * h) i)) := by
  have hL' : L = (1 + s) / (2 * s) := by field_simp; linarith
  funext i
  rw [upd_pt]
  simp only [distX h q hh hq0 hq, distY m h q s L hh hq0 hs0 hL0 hq hs]
  congr 1
  · fin_cases i <;> simp [Fin.sum_univ_four, T, uu] <;> (rw [hL']; field_simp; ring)
  · fin_cases i <;> simp [Fin.sum_univ_four, T, vv] <;> (rw [hL']; field_simp; ring)

end OMA.X241w1e

open OMA.S_mo_73432 OMA.X241w1e in
theorem OMA.solution : type_of% @OMA.S_mo_73432.main := by
  intro ε hε
  set h := √ε with hhdef
  have hh : 0 < h := Real.sqrt_pos.mpr hε
  have hh2 : h ^ 2 = ε := Real.sq_sqrt hε.le
  set q := √(1 + h ^ 2) with hqdef
  set s := √(1 + 2 * h ^ 2) with hsdef
  have hq0 : 0 < q := Real.sqrt_pos.mpr (by positivity)
  have hs0 : 0 < s := Real.sqrt_pos.mpr (by positivity)
  have hq : q ^ 2 = 1 + h ^ 2 := Real.sq_sqrt (by positivity)
  have hs : s ^ 2 = 1 + 2 * h ^ 2 := Real.sq_sqrt (by positivity)
  have hs1 : 1 ≤ s := by nlinarith
  have hsle : s ≤ 1 + ε := by nlinarith
  set L := (1 + s) / (2 * s) with hLdef
  have hL : 2 * L * s = 1 + s := by rw [hLdef]; field_simp
  have hL0 : 0 < L := by positivity
  have hLle : L ≤ 1 := by rw [hLdef, div_le_one (by positivity)]; linarith
  have h1L : 1 - L ≤ ε := by nlinarith
  have hLs : L * s - 1 ≤ ε := by nlinarith
  have hLs' : 0 ≤ L * s - 1 := by nlinarith
  have ha : 0 < L * q := by positivity
  have hb : 0 < L * h := by positivity
  refine ⟨h, hh, ?_, fun m => ?_⟩
  · rintro ⟨p, ⟨a1, b1, ha1, hb1, hab1, e1⟩, ⟨a2, b2, ha2, hb2, hab2, e2⟩⟩
    rw [← e2] at e1
    simp only [rectangle, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      pt_smul, pt_add] at e1
    have e := (pt_inj e1).2
    have : a1 * h + b1 * h = h := by rw [← add_mul, hab1, one_mul]
    have : a2 * -h + b2 * -h = -h := by rw [← add_mul, hab2, one_mul]
    linarith
  have hY : Function.Injective (fun i => pt m (uu (L * q) i) (vv (L * h) i)) := by
    intro i j hij
    obtain ⟨h1, h2⟩ := pt_inj hij
    fin_cases i <;> fin_cases j <;> simp [uu, vv] at h1 h2 ⊢ <;> linarith
  refine ⟨fun i => (2 : ℝ) • pt m (uu (L * q) i) (vv (L * h) i),
    fun i => pt m (uu (L * q) i) (vv (L * h) i), ?_, hY, ?_, ?_,
    fixedY m h q s L hh hq0 hs0 hL0 hq hs hL, ?_, ?_⟩
  · intro i j hij
    exact hY (smul_right_injective _ two_ne_zero hij)
  · intro hZY
    have := congrFun hZY 0
    simp only [pt_smul] at this
    have := (pt_inj this).1
    simp [uu] at this
    linarith
  · rw [upd_scale _ _ 2 two_pos]
    exact fixedY m h q s L hh hq0 hs0 hL0 hq hs hL
  · refine ⟨pt m 0 0, ⟨1/2, 1/2, by norm_num, by norm_num, by norm_num, ?_⟩,
      ⟨1/2, 1/2, by norm_num, by norm_num, by norm_num, ?_⟩⟩
    · simp only [uu, vv, pt_smul, pt_add]
      congr 1 <;> simp
    · simp only [uu, vv, pt_smul, pt_add]
      congr 1 <;> simp
  · have e1 : |2 * L * s - 2| ≤ ε * 2 := by rw [abs_le]; constructor <;> linarith
    have e2 : |2 * L * q - 2 * q| ≤ ε * (2 * q) := by
      have := mul_le_mul_of_nonneg_left h1L hq0.le
      have := mul_nonneg hq0.le (sub_nonneg.mpr hLle)
      rw [abs_le]; constructor <;> nlinarith
    have e3 : |2 * L * h - 2 * h| ≤ ε * (2 * h) := by
      have := mul_le_mul_of_nonneg_left h1L hh.le
      have := mul_nonneg hh.le (sub_nonneg.mpr hLle)
      rw [abs_le]; constructor <;> nlinarith
    intro i j
    simp only []
    rw [distX h q hh hq0 hq, distY m h q s L hh hq0 hs0 hL0 hq hs]
    fin_cases i <;> fin_cases j <;> simp [T] <;> first | exact e1 | exact e2 | exact e3
