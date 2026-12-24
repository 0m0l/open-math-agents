import OMAReductions.R_Bugeaud32_adamczewski_faverjon_R1_H2_R1_H1_R1_H1_R1_H1_R1
import Mathlib

-- Credit: @bigdegenenergy

/-!
# Normalization of scalar Mahler equations

The equation is turned into an identity of formal power series over the rationals. When the
coefficient `P 0` vanishes, every remaining series is a series in `X ^ q`. Splitting the
coefficient polynomials by residues of exponents modulo `q` gives a shorter equation, and
one of the residue classes keeps a nonzero coefficient. Induct on the order.
-/

namespace OMA.P_Bugeaud32_adamczewski_faverjon_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2

open Polynomial Filter
open scoped BigOperators Topology

/-- The polynomial whose `n`-th coefficient is the coefficient of index `n * q + r`. -/
noncomputable def sect (q r : ℕ) (P : Polynomial ℚ) : Polynomial ℚ :=
  Polynomial.contract q (Polynomial.divX^[r] P)

lemma coeff_iter_divX (r : ℕ) (P : Polynomial ℚ) (n : ℕ) :
    (Polynomial.divX^[r] P).coeff n = P.coeff (n + r) := by
  induction r generalizing P with
  | zero => simp
  | succ r ih =>
    rw [Function.iterate_succ_apply, ih, Polynomial.coeff_divX]
    congr 1

lemma coeff_sect {q : ℕ} (hq : q ≠ 0) (r : ℕ) (P : Polynomial ℚ) (n : ℕ) :
    (sect q r P).coeff n = P.coeff (n * q + r) := by
  rw [sect, Polynomial.coeff_contract hq, coeff_iter_divX]

/-- The formal power series of `F (z ^ (q ^ j))`. -/
noncomputable def ser (q : ℕ) (a : ℕ → ℕ) (j : ℕ) : PowerSeries ℚ :=
  PowerSeries.mk fun n => if q ^ j ∣ n then (a (n / q ^ j) : ℚ) else 0

lemma ser_mul {q : ℕ} (hq : 0 < q) (a : ℕ → ℕ) (j n : ℕ) :
    PowerSeries.coeff (n * q) (ser q a (j + 1)) = PowerSeries.coeff n (ser q a j) := by
  simp only [ser, PowerSeries.coeff_mk, pow_succ]
  simp only [Nat.mul_dvd_mul_iff_right hq, Nat.mul_div_mul_right _ _ hq]

lemma ser_not_dvd {q : ℕ} (a : ℕ → ℕ) (j n : ℕ) (h : ¬ q ∣ n) :
    PowerSeries.coeff n (ser q a (j + 1)) = 0 := by
  simp only [ser, PowerSeries.coeff_mk]
  exact if_neg fun h' => h ((Dvd.intro_left (q ^ j) (pow_succ q j).symm).trans h')

/-- Sections commute with multiplication by a series in `X ^ q`. -/
lemma coeff_section_mul {q r : ℕ} (hr : r < q) (h H : PowerSeries ℚ)
    (h1 : ∀ n, PowerSeries.coeff (n * q) H = PowerSeries.coeff n h)
    (h2 : ∀ n, ¬ q ∣ n → PowerSeries.coeff n H = 0) (P : Polynomial ℚ) (n : ℕ) :
    PowerSeries.coeff (n * q + r) ((P : PowerSeries ℚ) * H) =
      PowerSeries.coeff n ((sect q r P : PowerSeries ℚ) * h) := by
  have hq : 0 < q := by omega
  induction P using Polynomial.induction_on' with
  | add P Q hP hQ =>
    have : sect q r (P + Q) = sect q r P + sect q r Q := by
      ext k; simp [coeff_sect hq.ne']
    rw [this, Polynomial.coe_add, Polynomial.coe_add, add_mul, add_mul, map_add, map_add, hP, hQ]
  | monomial k c =>
    have e (k : ℕ) (c : ℚ) : ((Polynomial.monomial k c : Polynomial ℚ) : PowerSeries ℚ)
        = PowerSeries.C c * PowerSeries.X ^ k := by
      rw [← Polynomial.C_mul_X_pow_eq_monomial]; simp
    by_cases hk : k % q = r
    · obtain ⟨t, rfl⟩ : ∃ t, k = t * q + r := ⟨k / q, by
        rw [← hk, mul_comm]; exact (Nat.div_add_mod k q).symm⟩
      have hs : sect q r (Polynomial.monomial (t * q + r) c) = Polynomial.monomial t c := by
        ext l
        rw [coeff_sect hq.ne', Polynomial.coeff_monomial, Polynomial.coeff_monomial]
        have : (t * q + r = l * q + r) ↔ t = l := by
          rw [Nat.add_right_cancel_iff, Nat.mul_left_inj hq.ne']
        simp only [this]
      rw [hs, e, e, mul_assoc, mul_assoc, PowerSeries.coeff_C_mul, PowerSeries.coeff_C_mul,
        PowerSeries.coeff_X_pow_mul', PowerSeries.coeff_X_pow_mul']
      have hle : (t * q + r ≤ n * q + r) ↔ t ≤ n := by
        rw [Nat.add_le_add_iff_right, Nat.mul_le_mul_right_iff hq]
      simp only [hle]
      split_ifs with ht
      · rw [Nat.add_sub_add_right, ← Nat.sub_mul, h1]
      · rfl
    · have hs : sect q r (Polynomial.monomial k c) = 0 := by
        ext l
        rw [coeff_sect hq.ne', Polynomial.coeff_monomial, Polynomial.coeff_zero, if_neg]
        rintro rfl
        exact hk (by rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hr])
      rw [hs, e, mul_assoc, PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow_mul']
      simp only [Polynomial.coe_zero, zero_mul, map_zero]
      split_ifs with ht
      · rw [h2, mul_zero]
        rintro ⟨s, hs'⟩
        apply hk
        have h3 : n * q + r = k + q * s := by omega
        have h4 := congrArg (· % q) h3
        simp only [Nat.add_mul_mod_self_left] at h4
        rw [← h4, Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hr]
      · rw [mul_zero]

/-- The formal version of the normalization. -/
lemma formal {q : ℕ} (hq : 2 ≤ q) (a : ℕ → ℕ) (m : ℕ) :
    ∀ P : Fin (m + 1) → Polynomial ℚ, (∃ j, P j ≠ 0) →
      ∑ j, (P j : PowerSeries ℚ) * ser q a j.val = 0 →
      ∃ (m : ℕ) (P : Fin (m + 1) → Polynomial ℚ), P 0 ≠ 0 ∧
        ∑ j, (P j : PowerSeries ℚ) * ser q a j.val = 0 := by
  induction m with
  | zero =>
    rintro P ⟨j, hj⟩ hP
    have hj0 : j = 0 := Fin.ext (by omega)
    exact ⟨0, P, hj0 ▸ hj, hP⟩
  | succ m ih =>
    rintro P ⟨j, hj⟩ hP
    by_cases h0 : P 0 = 0
    · obtain ⟨i, rfl⟩ : ∃ i : Fin (m + 1), j = i.succ :=
        ⟨j.pred (by rintro rfl; exact hj h0), by simp⟩
      obtain ⟨k, hk⟩ : ∃ k, (P i.succ).coeff k ≠ 0 := by
        by_contra! h
        exact hj (Polynomial.ext (by simpa using h))
      have hr : k % q < q := Nat.mod_lt _ (by omega)
      refine ih (fun i => sect q (k % q) (P i.succ)) ⟨i, fun h => hk ?_⟩ ?_
      · have := congrArg (fun p => Polynomial.coeff p (k / q)) h
        simp only [coeff_sect (show q ≠ 0 by omega), Polynomial.coeff_zero] at this
        rwa [Nat.div_add_mod'] at this
      · ext n
        have := congrArg (PowerSeries.coeff (n * q + k % q)) hP
        rw [Fin.sum_univ_succ, h0, Polynomial.coe_zero, zero_mul, zero_add, map_sum,
          map_zero] at this
        rw [map_sum, map_zero, ← this]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Fin.val_succ]
        exact (coeff_section_mul hr _ _ (ser_mul (by omega) a _) (ser_not_dvd a _) _ n).symm
    · exact ⟨m + 1, P, h0, hP⟩

/-- `p` is the expansion of `G` on the open unit interval. -/
def Rep (p : PowerSeries ℚ) (G : ℝ → ℝ) : Prop :=
  ∀ z : ℝ, |z| < 1 → HasSum (fun n => ((PowerSeries.coeff n p : ℚ) : ℝ) * z ^ n) (G z)

lemma rep_ser {q : ℕ} (hq : 2 ≤ q) (a : ℕ → ℕ) (hB : ∃ B : ℕ, ∀ n, a n ≤ B) (j : ℕ) :
    Rep (ser q a j) (fun z => ∑' n : ℕ, (a n : ℝ) * (z ^ (q ^ j)) ^ n) := by
  intro z hz
  obtain ⟨B, hB⟩ := hB
  have hd : 0 < q ^ j := pow_pos (by omega) j
  have hw : |z ^ (q ^ j)| < 1 := by
    rw [abs_pow]; exact pow_lt_one₀ (abs_nonneg z) hz hd.ne'
  have hs : Summable (fun n : ℕ => (a n : ℝ) * (z ^ (q ^ j)) ^ n) := by
    refine Summable.of_norm_bounded
      ((summable_geometric_of_lt_one (abs_nonneg _) hw).mul_left (B : ℝ)) fun n => ?_
    rw [norm_mul, norm_pow, Real.norm_eq_abs, Real.norm_eq_abs, Nat.abs_cast]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hB n) (pow_nonneg (abs_nonneg _) _)
  have hinj : Function.Injective (fun n : ℕ => q ^ j * n) :=
    fun x y h => Nat.eq_of_mul_eq_mul_left hd h
  refine (hinj.hasSum_iff ?_).1 ?_
  · intro n hn
    have : ¬ q ^ j ∣ n := fun ⟨t, ht⟩ => hn ⟨t, ht.symm⟩
    simp [ser, this]
  · convert hs.hasSum using 1
    funext n
    simp [ser, Nat.mul_div_cancel_left _ hd, pow_mul]

lemma rep_add {p p' : PowerSeries ℚ} {G G' : ℝ → ℝ} (h : Rep p G) (h' : Rep p' G') :
    Rep (p + p') (fun z => G z + G' z) := by
  intro z hz
  simpa [add_mul] using (h z hz).add (h' z hz)

lemma rep_mul_X {p : PowerSeries ℚ} {G : ℝ → ℝ} (h : Rep p G) :
    Rep (PowerSeries.X * p) (fun z => z * G z) := by
  intro z hz
  have h1 := (h z hz).mul_left z
  have e : (fun n => z * (((PowerSeries.coeff n p : ℚ) : ℝ) * z ^ n)) =
      fun n => ((PowerSeries.coeff (n + 1) (PowerSeries.X * p) : ℚ) : ℝ) * z ^ (n + 1) := by
    funext n
    rw [PowerSeries.coeff_succ_X_mul]
    ring
  rw [e] at h1
  have h2 := (hasSum_nat_add_iff
    (f := fun n => ((PowerSeries.coeff n (PowerSeries.X * p) : ℚ) : ℝ) * z ^ n) 1).1 h1
  simpa using h2

lemma rep_C {p : PowerSeries ℚ} {G : ℝ → ℝ} (h : Rep p G) (c : ℚ) :
    Rep (PowerSeries.C c * p) (fun z => (c : ℝ) * G z) := by
  intro z hz
  simpa [mul_assoc] using (h z hz).mul_left (c : ℝ)

lemma rep_poly {p : PowerSeries ℚ} {G : ℝ → ℝ} (h : Rep p G) (P : Polynomial ℚ) :
    Rep ((P : PowerSeries ℚ) * p) (fun z => aeval z P * G z) := by
  induction P using Polynomial.induction_on with
  | C c => simpa using rep_C h c
  | add P Q hP hQ =>
    simpa [add_mul] using rep_add hP hQ
  | monomial n c ih =>
    have := rep_mul_X ih
    convert this using 1
    · simp only [Polynomial.coe_mul, Polynomial.coe_C, Polynomial.coe_pow, Polynomial.coe_X]
      ring
    · funext z
      simp only [map_mul, map_pow, aeval_X, aeval_C]
      ring

lemma rep_sum {q : ℕ} (hq : 2 ≤ q) (a : ℕ → ℕ) (hB : ∃ B : ℕ, ∀ n, a n ≤ B) {m : ℕ}
    (P : Fin (m + 1) → Polynomial ℚ) :
    Rep (∑ j, (P j : PowerSeries ℚ) * ser q a j.val)
      (fun z => ∑ j, aeval z (P j) * ∑' n : ℕ, (a n : ℝ) * (z ^ (q ^ j.val)) ^ n) := by
  intro z hz
  have := hasSum_sum (s := Finset.univ)
    fun j _ => rep_poly (rep_ser hq a hB j.val) (P j) z hz
  convert this using 1
  funext n
  rw [map_sum, Rat.cast_sum, Finset.sum_mul]

lemma rep_unique {p : PowerSeries ℚ} (h : Rep p (fun _ => 0)) : p = 0 := by
  let s : FormalMultilinearSeries ℝ ℝ ℝ :=
    FormalMultilinearSeries.ofScalars ℝ (fun n => ((PowerSeries.coeff n p : ℚ) : ℝ))
  have hs : HasFPowerSeriesAt (fun _ : ℝ => (0 : ℝ)) s 0 := by
    rw [hasFPowerSeriesAt_iff]
    filter_upwards [Metric.ball_mem_nhds (0 : ℝ) one_pos] with z hz
    have := h z (by simpa using hz)
    simpa [s, FormalMultilinearSeries.coeff_ofScalars, mul_comm] using this
  have h0 : s = 0 := hs.eq_zero
  ext n
  have : s.coeff n = 0 := by rw [h0]; simp [FormalMultilinearSeries.coeff]
  simpa [s, FormalMultilinearSeries.coeff_ofScalars] using this

end OMA.P_Bugeaud32_adamczewski_faverjon_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2

open OMA.P_Bugeaud32_adamczewski_faverjon_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2 in
theorem OMA.solution : OMA.R_Bugeaud32_adamczewski_faverjon_R1_H2_R1_H1_R1_H1_R1_H1_R1.H2 := by
  intro q a F hq hB ⟨m, P, hP, heq⟩
  have hformal : ∑ j, (P j : PowerSeries ℚ) * ser q a j.val = 0 := by
    apply rep_unique
    intro z hz
    have h := rep_sum hq a hB P z hz
    have h0 : ∑ j, Polynomial.aeval z (P j) * ∑' n : ℕ, (a n : ℝ) * (z ^ (q ^ j.val)) ^ n = 0 :=
      heq z hz
    simp only [h0] at h
    exact h
  obtain ⟨m', P', hP', h'⟩ := formal hq a m P hP hformal
  refine ⟨m', P', hP', fun z hz => ?_⟩
  have h := rep_sum hq a hB P' z hz
  rw [h'] at h
  simp only [map_zero, Rat.cast_zero, zero_mul] at h
  exact h.unique hasSum_zero
