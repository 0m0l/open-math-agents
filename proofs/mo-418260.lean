import OMAStatements.S_mo_418260
import Mathlib.Topology.MetricSpace.Sequences
import Mathlib.Tactic

open scoped Padic Topology
open Filter Metric WeierstrassCurve.Affine Point

namespace OMA.S_mo_418260

private noncomputable def xCoord {a : ℚ} (P : (model a).Point) : ℚ := P.xRep 0

private def yCoord {a : ℚ} (P : (model a).Point) : ℚ :=
  match P with
  | .zero => 0
  | .some _ y _ => y

private lemma simpleEquation {a x y : ℚ} :
    (model a).Equation x y ↔ y ^ 2 = x * (x ^ 2 + a * x + 1) := by
  simp only [equation_iff, model, zero_mul, add_zero, one_mul]
  rw [show x ^ 3 + a * x ^ 2 + x = x * (x ^ 2 + a * x + 1) by ring]

private lemma pointEquation {a : ℚ} {P : (model a).Point} (hP : P ≠ 0) :
    yCoord P ^ 2 = xCoord P * (xCoord P ^ 2 + a * xCoord P + 1) := by
  cases P with
  | zero => exact False.elim (hP rfl)
  | some x y h => simpa [xCoord, yCoord, xRep_some] using simpleEquation.mp h.1

private lemma pointFromEquation {a x y : ℚ} (ha : 2 < a)
    (h : y ^ 2 = x * (x ^ 2 + a * x + 1)) :
    (model a).Nonsingular x y := by
  have hd : (model a).Δ = 16 * (a ^ 2 - 4) := by
    unfold WeierstrassCurve.Δ WeierstrassCurve.b₂ WeierstrassCurve.b₄
      WeierstrassCurve.b₆ WeierstrassCurve.b₈
    simp [model]
    ring
  have hΔ : (model a).Δ ≠ 0 := by
    rw [hd]
    have := mul_pos (sub_pos.mpr ha) (show 0 < a + 2 by linarith)
    nlinarith
  exact (equation_iff_nonsingular_of_Δ_ne_zero hΔ).mp (simpleEquation.mpr h)

private lemma doubleX {a : ℚ} (P : (model a).Point) (hy : yCoord P ≠ 0) :
    xCoord (P + P) = ((xCoord P ^ 2 - 1) / (2 * yCoord P)) ^ 2 := by
  cases P with
  | zero => exact False.elim (hy rfl)
  | some x y h =>
    change y ≠ 0 at hy
    have hy' : y ≠ (model a).negY x y := by
      simp [negY, model]
      intro hyy
      exact hy (by linarith)
    simp only [add_self_of_Y_ne hy', xCoord, yCoord, xRep_some, Matrix.cons_val_zero]
    rw [slope_of_Y_ne rfl hy']
    simp only [addX, negY, model, zero_mul, sub_zero, add_zero, sub_neg_eq_add]
    rw [show y + y = 2 * y by ring]
    have he := simpleEquation.mp h.1
    field_simp
    linear_combination -4 * (a + 2*x) * he

private lemma doubleZero {a : ℚ} (P : (model a).Point) (hy : yCoord P = 0) :
    P + P = 0 := by
  cases P with
  | zero => exact add_zero _
  | some x y h =>
    change y = 0 at hy
    apply add_self_of_Y_eq
    simp [negY, model, hy]

private lemma differenceX {a : ℚ} {P Q : (model a).Point} (hP : P ≠ 0) (hQ : Q ≠ 0)
    (hx : xCoord P ≠ xCoord Q) :
    xCoord (P - Q) = ((yCoord P + yCoord Q) / (xCoord P - xCoord Q)) ^ 2 -
      a - xCoord P - xCoord Q := by
  cases P with
  | zero => exact False.elim (hP rfl)
  | some x y hp =>
    cases Q with
    | zero => exact False.elim (hQ rfl)
    | some u v hq =>
      change x ≠ u at hx
      rw [sub_eq_add_neg, neg_some, add_of_X_ne hx]
      simp [xCoord, yCoord, xRep_some, slope_of_X_ne hx, addX, negY, model]
      rfl

private lemma twoNorm : ‖(2 : ℚ_[2])‖ = 1 / 2 := by
  simpa only [Nat.cast_ofNat, one_div] using (Padic.norm_p (p := 2))

private lemma normDominant {x y : ℚ_[2]} (h : ‖y‖ < ‖x‖) : ‖x + y‖ = ‖x‖ := by
  rw [Padic.add_eq_max_of_ne (ne_of_gt h), max_eq_left h.le]

private lemma largeDouble {a : ℚ} (P : (model a).Point)
    (h : max 1 (normTwo a) < normTwo (xCoord P)) :
    yCoord P ≠ 0 ∧ normTwo (xCoord (P + P)) = 4 * normTwo (xCoord P) := by
  let x : ℚ_[2] := (xCoord P : ℚ_[2])
  let y : ℚ_[2] := (yCoord P : ℚ_[2])
  let A : ℚ_[2] := (a : ℚ_[2])
  change max 1 ‖A‖ < ‖x‖ at h
  have hx : 1 < ‖x‖ := lt_of_le_of_lt (le_max_left _ _) h
  have hA : ‖A‖ < ‖x‖ := lt_of_le_of_lt (le_max_right _ _) h
  have hP : P ≠ 0 := by
    rintro rfl
    simp [x, xCoord] at hx
  have he : y ^ 2 = x * (x ^ 2 + (A * x + 1)) := by
    dsimp [x, y, A]
    exact_mod_cast ((pointEquation hP).trans (by ring))
  have hsmall : ‖A * x + 1‖ < ‖x ^ 2‖ := by
    apply (Padic.nonarchimedean _ _).trans_lt
    rw [norm_pow, norm_mul, norm_one, max_lt_iff]
    constructor
    · nlinarith [mul_pos (sub_pos.mpr hA) (show 0 < ‖x‖ by linarith)]
    · nlinarith
  have hyNorm : ‖y‖ ^ 2 = ‖x‖ ^ 3 := by
    simpa only [norm_pow, norm_mul, normDominant hsmall, pow_succ _ 2, mul_comm] using
      congrArg norm he
  have hy : yCoord P ≠ 0 := by
    intro hy
    simp [y, hy] at hyNorm
    exact (ne_of_gt (by positivity : 0 < ‖x‖ ^ 3)) hyNorm.symm
  refine ⟨hy, ?_⟩
  have hnum : ‖x ^ 2 - 1‖ = ‖x‖ ^ 2 := by
    rw [sub_eq_add_neg, normDominant, norm_pow]
    rw [norm_neg, norm_one, norm_pow]
    nlinarith
  rw [doubleX P hy]
  have harg : (( ((xCoord P ^ 2 - 1) / (2 * yCoord P)) ^ 2 : ℚ) : ℚ_[2]) =
      ((x ^ 2 - 1) / (2 * y)) ^ 2 := by push_cast; rfl
  change ‖_‖ = 4 * ‖x‖
  rw [harg, norm_pow, norm_div, hnum, norm_mul, twoNorm, div_pow, mul_pow, hyNorm]
  have hx0 : ‖x‖ ≠ 0 := by linarith
  field_simp
  ring

private lemma largeInfinite {a : ℚ} (P : (model a).Point)
    (h : max 1 (normTwo a) < normTwo (xCoord P)) :
    ∀ n : ℕ, n ≠ 0 → n • P ≠ 0 := by
  intro n hn hz
  let Q : ℕ → (model a).Point := fun k => (2 ^ k : ℕ) • P
  have hstep (k : ℕ) : Q (k + 1) = Q k + Q k := by
    simp only [Q, pow_succ, Nat.mul_two, add_nsmul]
  have hg (k : ℕ) : normTwo (xCoord (Q k)) = 4 ^ k * normTwo (xCoord P) := by
    induction k with
    | zero => simp [Q]
    | succ k ih =>
      have hp : 1 ≤ (4 : ℝ) ^ k := one_le_pow₀ (by norm_num)
      have hnon : 0 ≤ normTwo (xCoord P) := norm_nonneg _
      have hQ : max 1 (normTwo a) < normTwo (xCoord (Q k)) := by
        rw [ih]
        nlinarith [mul_nonneg (sub_nonneg.mpr hp) hnon]
      rw [hstep, (largeDouble (Q k) hQ).2, ih, pow_succ]
      ring
  have hfin : (Set.range Q).Finite := by
    refine (Set.finite_Iio n |>.image fun k : ℕ => k • P).subset ?_
    rintro _ ⟨k, rfl⟩
    refine ⟨2 ^ k % n, Nat.mod_lt _ (Nat.pos_of_ne_zero hn), ?_⟩
    have hf : ((2 ^ k % n + 2 ^ k / n * n : ℕ)) = 2 ^ k := by
      simpa [Nat.mul_comm] using Nat.mod_add_div (2 ^ k) n
    change (2 ^ k % n) • P = (2 ^ k : ℕ) • P
    conv_rhs =>
      rw [← hf, add_nsmul, Nat.mul_comm (2 ^ k / n) n, mul_nsmul, hz]
      simp only [nsmul_zero, add_zero]
  have hinj : Function.Injective Q := by
    intro k j heq
    apply (pow_right_strictMono₀ (by norm_num : 1 < (4 : ℝ))).injective
    have hh := congrArg (fun R => normTwo (xCoord R)) heq
    rw [hg, hg] at hh
    have hp : 0 < normTwo (xCoord P) := lt_of_lt_of_le zero_lt_one
      ((le_max_left 1 _).trans h.le)
    exact mul_right_cancel₀ hp.ne' hh
  exact (Set.infinite_range_of_injective hinj) hfin

/-- An infinite cyclic subgroup cannot have bounded affine coordinates over the 2-adics. -/
private lemma unboundedX {a : ℚ} (ha : 2 < a) (P : (model a).Point)
    (hP : ∀ n : ℕ, n ≠ 0 → n • P ≠ 0) (B : ℝ) (hB : 1 ≤ B) :
    ∃ R : (model a).Point, B < normTwo (xCoord R) := by
  by_contra! hb
  let S : ℕ → (model a).Point := fun n => (n + 1) • P
  have hS (n : ℕ) : S n ≠ 0 := hP _ (by omega)
  have hcoord : Function.Injective (fun n => xCoord (S n)) := by
    intro i j he
    have hr : (S i).xRep = (S j).xRep := by
      ext k
      fin_cases k
      · exact he
      · have aux (R : (model a).Point) (hR : R ≠ 0) : R.xRep 1 = 1 := by
            cases R with
          | zero => exact False.elim (hR rfl)
          | some x y h => rfl
        exact (aux _ (hS i)).trans (aux _ (hS j)).symm
    rcases xRep_eq_xRep_iff.mp hr with hh | hh
    · have ordered (i j : ℕ) (hij : i ≤ j) (hh' : S i = S j) : i = j := by
        obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le hij
        have hadd : S j = S i + k • P := by
          change (j + 1) • P = (i + 1) • P + k • P
          rw [show j + 1 = (i + 1) + k by omega, add_nsmul]
        have hkz : k • P = 0 := by
          apply add_left_cancel (a := S i)
          rw [add_zero, ← hadd, hh']
        by_contra hij'
        exact hP k (by omega) hkz
      rcases le_total i j with hij | hji
      · exact ordered i j hij hh
      · exact (ordered j i hji hh.symm).symm
    · have hz : ((i + 1) + (j + 1)) • P = 0 := by
        rw [add_nsmul]
        change S i + S j = 0
        rw [hh, neg_add_cancel]
      exact False.elim (hP _ (by omega) hz)
  let A : ℚ_[2] := a
  let X : ℕ → ℚ_[2] := fun n => xCoord (S n)
  let Y : ℕ → ℚ_[2] := fun n => yCoord (S n)
  have he (n : ℕ) : Y n ^ 2 = X n * (X n ^ 2 + A * X n + 1) := by
    dsimp [X, Y, A]
    exact_mod_cast pointEquation (hS n)
  have hx (n : ℕ) : ‖X n‖ ≤ B := hb _
  have hy (n : ℕ) : ‖Y n‖ ≤ 1 + B * (B ^ 2 + ‖A‖ * B + 1) := by
    have hn := congrArg norm (he n)
    rw [norm_pow, norm_mul] at hn
    have hi : ‖X n ^ 2 + A * X n + 1‖ ≤ B ^ 2 + ‖A‖ * B + 1 := by
      calc
        _ ≤ ‖X n ^ 2 + A * X n‖ + 1 := by simpa using norm_add_le (X n ^ 2 + A * X n) 1
        _ ≤ (‖X n ^ 2‖ + ‖A * X n‖) + 1 := by gcongr; exact norm_add_le _ _
        _ ≤ _ := by rw [norm_pow, norm_mul]; gcongr <;> exact hx n
    have hbnd := mul_le_mul (hx n) hi (norm_nonneg _) (show 0 ≤ B by linarith)
    rw [← hn] at hbnd
    nlinarith [sq_nonneg (‖Y n‖ - 1)]
  let C := max B (1 + B * (B ^ 2 + ‖A‖ * B + 1))
  have hmem (n : ℕ) : (X n, Y n) ∈ closedBall (0 : ℚ_[2] × ℚ_[2]) C := by
    rw [mem_closedBall, dist_zero_right, Prod.norm_def]
    exact max_le (le_trans (hx n) (le_max_left _ _)) (le_trans (hy n) (le_max_right _ _))
  obtain ⟨z, _, φ, hφ, hz⟩ :=
    tendsto_subseq_of_bounded (isBounded_closedBall (x := (0 : ℚ_[2] × ℚ_[2])) (r := C)) hmem
  let U : ℕ → ℚ_[2] := X ∘ φ
  let V : ℕ → ℚ_[2] := Y ∘ φ
  have hU : Tendsto U atTop (𝓝 z.1) := (continuous_fst.tendsto z).comp hz
  have hV : Tendsto V atTop (𝓝 z.2) := (continuous_snd.tendsto z).comp hz
  have hez : z.2 ^ 2 = z.1 * (z.1 ^ 2 + A * z.1 + 1) := by
    apply tendsto_nhds_unique (hV.pow 2)
    have hA : Tendsto (fun _ : ℕ => A) atTop (𝓝 A) := tendsto_const_nhds
    have hOne : Tendsto (fun _ : ℕ => (1 : ℚ_[2])) atTop (𝓝 1) := tendsto_const_nhds
    have hs := hU.mul (((hU.pow 2).add (hA.mul hU)).add hOne)
    exact hs.congr (fun n => (he (φ n)).symm)
  by_cases hz0 : z.2 = 0
  · have hbnd (n : ℕ) : ‖U n ^ 2 - 1‖ ^ 2 ≤ B * ‖2 * V n‖ ^ 2 := by
      let R := S (φ n)
      have hyR : yCoord R ≠ 0 := by
        intro hy
        have hzero : R + R = 0 := doubleZero R hy
        have : (2 * (φ n + 1)) • P = 0 := by
          rw [Nat.two_mul, add_nsmul]
          exact hzero
        exact hP _ (by omega) this
      have heq : ((xCoord (R + R) : ℚ) : ℚ_[2]) * (2 * V n) ^ 2 =
          (U n ^ 2 - 1) ^ 2 := by
        change ((xCoord (R + R) : ℚ) : ℚ_[2]) * (2 * ((yCoord R : ℚ) : ℚ_[2])) ^ 2 =
          ((((xCoord R : ℚ) : ℚ_[2])) ^ 2 - 1) ^ 2
        exact_mod_cast (show xCoord (R + R) * (2 * yCoord R) ^ 2 =
          (xCoord R ^ 2 - 1) ^ 2 by rw [doubleX R hyR]; field_simp)
      have hnorm := congrArg norm heq
      rw [norm_mul, norm_pow, norm_pow] at hnorm
      rw [← hnorm]
      exact mul_le_mul_of_nonneg_right (hb _) (sq_nonneg _)
    have hle := le_of_tendsto_of_tendsto'
      (((hU.pow 2).sub tendsto_const_nhds).norm.pow 2)
      (tendsto_const_nhds.mul ((tendsto_const_nhds.mul hV).norm.pow 2)) hbnd
    have hxz : z.1 ^ 2 = 1 := by
      have hzsq : ‖z.1 ^ 2 - 1‖ ^ 2 ≤ 0 := by simpa [hz0] using hle
      have hnorm : ‖z.1 ^ 2 - 1‖ = 0 := by nlinarith
      exact sub_eq_zero.mp (norm_eq_zero.mp hnorm)
    have hA : A ≠ 2 ∧ A ≠ -2 := by
      have ha₂ : a ≠ 2 := ne_of_gt ha
      have haNeg : a ≠ -2 := by intro he; linarith
      constructor
      · dsimp [A]
        exact_mod_cast ha₂
      · dsimp [A]
        exact_mod_cast haNeg
    have hcases : z.1 = 1 ∨ z.1 = -1 := by
      have : (z.1 - 1) * (z.1 + 1) = 0 := by linear_combination hxz
      rcases mul_eq_zero.mp this with h | h
      · exact Or.inl (sub_eq_zero.mp h)
      · exact Or.inr (eq_neg_of_add_eq_zero_left h)
    rcases hcases with h | h
    · exact hA.2 (by rw [hz0, h] at hez; linear_combination -hez)
    · exact hA.1 (by rw [hz0, h] at hez; linear_combination -hez)
  · have hshift : Tendsto (fun n : ℕ => n + 1) atTop atTop :=
      tendsto_atTop_mono (fun n => Nat.le_succ n) tendsto_id
    have hU' : Tendsto (fun n => U (n + 1)) atTop (𝓝 z.1) := hU.comp hshift
    have hV' : Tendsto (fun n => V (n + 1)) atTop (𝓝 z.2) := hV.comp hshift
    have hbnd (n : ℕ) : ‖V n + V (n + 1)‖ ^ 2 ≤
        (B + ‖A‖ + B + B) * ‖U n - U (n + 1)‖ ^ 2 := by
      let R := S (φ n)
      let T := S (φ (n + 1))
      have hxRT : xCoord R ≠ xCoord T := fun h =>
        (hφ (Nat.lt_succ_self n)).ne (hcoord h)
      have heq : (((xCoord (R - T) : ℚ) : ℚ_[2]) + A + U n + U (n + 1)) *
          (U n - U (n + 1)) ^ 2 = (V n + V (n + 1)) ^ 2 := by
        change (((xCoord (R - T) : ℚ) : ℚ_[2]) + (a : ℚ_[2]) +
          (xCoord R : ℚ_[2]) + (xCoord T : ℚ_[2])) *
          ((xCoord R : ℚ_[2]) - (xCoord T : ℚ_[2])) ^ 2 =
          ((yCoord R : ℚ_[2]) + (yCoord T : ℚ_[2])) ^ 2
        exact_mod_cast (show (xCoord (R - T) + a + xCoord R + xCoord T) *
          (xCoord R - xCoord T) ^ 2 = (yCoord R + yCoord T) ^ 2 by
          rw [differenceX (P := R) (Q := T) (hS _) (hS _) hxRT]
          rw [show ((yCoord R + yCoord T) / (xCoord R - xCoord T)) ^ 2 -
            a - xCoord R - xCoord T + a + xCoord R + xCoord T =
            ((yCoord R + yCoord T) / (xCoord R - xCoord T)) ^ 2 by ring]
          rw [← mul_pow, div_mul_cancel₀ _ (sub_ne_zero.mpr hxRT)])
      have hnorm := congrArg norm heq
      rw [norm_mul, norm_pow, norm_pow] at hnorm
      rw [← hnorm]
      refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
      calc
        _ ≤ ‖(((xCoord (R - T) : ℚ) : ℚ_[2]) + A + U n)‖ + ‖U (n + 1)‖ := norm_add_le _ _
        _ ≤ _ := by
          have h1 := norm_add_le ((((xCoord (R - T) : ℚ) : ℚ_[2]) + A)) (U n)
          have h2 := norm_add_le (((xCoord (R - T) : ℚ) : ℚ_[2])) A
          have hR : ‖(((xCoord (R - T) : ℚ) : ℚ_[2]))‖ ≤ B := hb (R - T)
          have hUn : ‖U n‖ ≤ B := hx (φ n)
          have hUn' : ‖U (n + 1)‖ ≤ B := hx (φ (n + 1))
          linarith only [h1, h2, hR, hUn, hUn']
    have hle := le_of_tendsto_of_tendsto' ((hV.add hV').norm.pow 2)
      (tendsto_const_nhds.mul ((hU.sub hU').norm.pow 2)) hbnd
    have hzero : ‖z.2 + z.2‖ ^ 2 ≤ 0 := by simpa using hle
    have hnorm : ‖z.2 + z.2‖ = 0 := by nlinarith
    exact hz0 (by simpa [← two_mul] using norm_eq_zero.mp hnorm)

private lemma parameters {r t y : ℚ} (hr : r ≠ 0) (ht : t ≠ 0)
    (he : y ^ 2 = t ^ 2 * ((t ^ 2) ^ 2 + (2 + 1 / r ^ 2) * t ^ 2 + 1)) :
    ∃ q : ℚ, q ^ 2 ≠ 1 ∧ r = 2 * t * q / ((1 + t ^ 2) * (q ^ 2 - 1)) := by
  let u := 1 + t ^ 2
  have hu : u ≠ 0 := by dsimp [u]; positivity
  let q := (y / t + t / r) / u
  have hz : (y / t + t / r) * (y / t - t / r) = u ^ 2 := by
    dsimp [u]
    field_simp at he ⊢
    linear_combination he
  have hq : q ≠ 0 := by
    dsimp [q]
    intro h
    have hh := (div_eq_zero_iff.mp h).resolve_right hu
    rw [hh, zero_mul] at hz
    exact (pow_ne_zero 2 hu) hz.symm
  have hrel : (q ^ 2 - 1) * u * r = 2 * t * q := by
    have hmul : q * u = y / t + t / r := div_mul_cancel₀ _ hu
    have hmul' : q * (y / t - t / r) = u := by
      apply mul_left_cancel₀ hu
      linear_combination hz + (y / t - t / r) * hmul
    have hrel' : (q ^ 2 - 1) * u = 2 * (t / r) * q := by
      linear_combination q * hmul + hmul'
    rw [hrel']
    field_simp
  have hne : q ^ 2 ≠ 1 := by
    intro hn
    rw [hn, sub_self, zero_mul, zero_mul] at hrel
    exact (mul_ne_zero (mul_ne_zero (by norm_num) ht) hq) hrel.symm
  refine ⟨q, hne, ?_⟩
  apply (eq_div_iff (mul_ne_zero hu (sub_ne_zero.mpr hne))).mpr
  linear_combination hrel

private lemma pointOfParameters {r t q : ℚ} (hr : r ≠ 0) (hq : q ^ 2 ≠ 1)
    (h : r = 2 * t * q / ((1 + t ^ 2) * (q ^ 2 - 1))) :
    ∃ y : ℚ, y ^ 2 = t ^ 2 * ((t ^ 2) ^ 2 + (2 + 1 / r ^ 2) * t ^ 2 + 1) := by
  let u := 1 + t ^ 2
  have hu : u ≠ 0 := by dsimp [u]; positivity
  have hrel := (eq_div_iff (mul_ne_zero hu (sub_ne_zero.mpr hq))).mp h
  have hs : 2 * (t / r) * q = u * (q ^ 2 - 1) := by
    field_simp
    linear_combination -hrel
  refine ⟨t * (u * q - t / r), ?_⟩
  have hprod : (u * q - t / r) ^ 2 = u ^ 2 + (t / r) ^ 2 := by
    linear_combination -u * hs
  dsimp [u] at hprod ⊢
  rw [mul_pow, hprod]
  ring

end OMA.S_mo_418260

open OMA.S_mo_418260 in
theorem OMA.solution : type_of% @OMA.S_mo_418260.main := by
  intro r hr
  let a := 2 + 1 / r ^ 2
  have ha : 2 < a := by
    dsimp [a]
    have : 0 < 1 / r ^ 2 := by positivity
    linarith
  constructor
  · rintro ⟨P, hP⟩
    obtain ⟨R, hR⟩ := unboundedX ha P hP (max 1 (normTwo a)) (le_max_left _ _)
    obtain ⟨hy, hg⟩ := largeDouble R hR
    let t := (xCoord R ^ 2 - 1) / (2 * yCoord R)
    have hd : xCoord (R + R) = t ^ 2 := doubleX R hy
    have ht : max 1 (normTwo a) < normTwo t ^ 2 := by
      have hn : normTwo (t ^ 2) = normTwo t ^ 2 := by simp [normTwo, norm_pow]
      rw [← hn, ← hd, hg]
      linarith [le_max_left 1 (normTwo a)]
    have ht0 : t ≠ 0 := by
      intro h
      simp [h, normTwo] at ht
      linarith [le_max_left 1 (normTwo a)]
    have hRR : R + R ≠ 0 := by
      intro hz
      have hn : normTwo (xCoord (R + R)) = 1 := by simp [hz, xCoord, normTwo]
      linarith [le_max_left 1 (normTwo a)]
    have he := pointEquation hRR
    rw [hd] at he
    obtain ⟨q, hq, hrel⟩ := parameters hr ht0 he
    exact ⟨t, q, hq, hrel, ht⟩
  · rintro ⟨t, q, hq, hrel, ht⟩
    obtain ⟨y, hy⟩ := pointOfParameters hr hq hrel
    let P : (model a).Point := .some (t ^ 2) y (pointFromEquation ha hy)
    have ht' : max 1 (normTwo a) < normTwo (xCoord P) := by
      change max 1 (normTwo a) < normTwo (t ^ 2)
      have htA : max 1 (normTwo a) < normTwo t ^ 2 := ht
      simpa only [normTwo, Rat.cast_pow, norm_pow] using htA
    exact ⟨P, largeInfinite P ht'⟩
