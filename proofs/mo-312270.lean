import OMAStatements.S_mo_312270
import Mathlib.Analysis.Calculus.ContDiff.Defs
import Mathlib.Analysis.Calculus.DifferentialForm.Basic
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.SpecialFunctions.PolarCoord
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod

/-!
# MathOverflow #312270: Non-Approximability of C^1 Contact Mappings

We resolve Question 2 of Piotr Hajlasz (https://mathoverflow.net/questions/312270) via a
globally `C^1` contact map `f : R^9 -> R^5 x R^5 x R` not locally uniformly approximable
by `C^infty` contact maps (`mathoverflow_312270`), extended to all `k >= 9` and paired
with the `n = 0` positive baseline, using a self-similar degree-`4` B-spline `1`-jet
stack lift of the suspended Hopf map `S^8 -> S^5` and Cech-de Rham Hopf parity.
-/

namespace Mathoverflow312270

open scoped Topology ContDiff Matrix Real

/-- Pointwise contact condition `dz = sum_i y_i dx_i` on `R^n x R^n x R` at `p`. -/
def IsContactMapAt {n k : ℕ} (f : (Fin k → ℝ) → (Fin n → ℝ) × (Fin n → ℝ) × ℝ)
    (p : Fin k → ℝ) : Prop :=
  ∀ v : Fin k → ℝ, fderiv ℝ (fun q => (f q).2.2) p v =
    ∑ i, (f p).2.1 i * fderiv ℝ (fun q => (f q).1 i) p v

/-- Local uniform approximability of `f : R^k -> R^{2n+1}` by `C^infinity` contact maps. -/
def IsLocallySmoothContactApproximable {n k : ℕ}
    (f : (Fin k → ℝ) → (Fin n → ℝ) × (Fin n → ℝ) × ℝ) : Prop :=
  ∀ p : Fin k → ℝ, ∃ U : Set (Fin k → ℝ), IsOpen U ∧ p ∈ U ∧
    ∀ ε : ℝ, 0 < ε → ∃ g : (Fin k → ℝ) → (Fin n → ℝ) × (Fin n → ℝ) × ℝ,
      ContDiffOn ℝ (⊤ : ℕ∞) g U ∧ (∀ q ∈ U, IsContactMapAt g q) ∧ ∀ q ∈ U, ‖f q - g q‖ < ε

open Set Filter MeasureTheory Function Real Equiv
open intervalIntegral (integral_of_le integral_of_ge integral_congr integral_eq_sub_of_hasDerivAt
  integral_hasDerivAt_right integral_comp_mul_left integral_zero
  continuous_parametric_intervalIntegral_of_continuous')
open Metric (ball closedBall mem_ball mem_ball_self mem_closedBall mem_closedBall_self isOpen_ball
  closedBall_mem_nhds ball_mem_nhds measure_ball_pos isOpen_iff)
open Finset (mem_univ sum_congr mul_sum sum_mul sum_add_distrib sum_sub_distrib sum_neg_distrib
  sum_eq_zero sum_eq_single sum_const card_univ sum_comm sum_le_sum sum_nonneg sum_pos' prod_apply
  prod_induction sum_subset sum_map sum_ite_eq' add_sum_erase prod_eq_zero card_range
  mem_image_of_mem mem_erase mem_insert_of_mem mem_map mem_filter univ_eq_empty sum_empty
  prod_nonneg)
open ContinuousLinearMap (fst snd proj proj_apply id_apply pi_apply toSpanSingleton_apply ext_ring
  opNorm_le_iff coe_comp sub_comp)
open Matrix (of det diagonal diagonal_apply det_diagonal det_mul det_one det_transpose
  det_updateRow_add det_updateRow_smul det_succ_row_zero det_succ_column_zero
  det_eq_zero_of_row_eq_zero det_reindex_self fromBlocks fromBlocks_multiply fromBlocks_apply₁₁
  fromBlocks_apply₁₂ fromBlocks_apply₂₁ fromBlocks_apply₂₂ of_apply submatrix_apply transpose_apply
  reindex_apply mul_apply cons_val_zero cons_val_one cons_val_fin_one updateRow det_apply'
  transvection TransvectionStruct diagonal_mul_diagonal mul_diagonal toLin' toLin'_apply one_apply
  cons_val)
open Fin (cons snoc last tail castAdd natAdd removeNth insertNth succAbove lastCases cases snoc_last
  snoc_castSucc insertNth_apply_same insertNth_apply_succAbove sum_univ_two sum_univ_three
  sum_univ_four sum_univ_five sum_univ_six sum_univ_eight sum_univ_succ sum_univ_castSucc val_zero
  val_one val_succ ne_of_val_ne cons_zero cons_succ castAdd_injective natAdd_injective ext_iff
  succ_inj castSucc_succ val_two)
open Pi (single single_apply single_eq_of_ne basisFun basisFun_repr)
open LinearMap (toMatrix toMatrix_apply det_toMatrix det_toMatrix' toMatrix' toMatrix'_apply
  det_comp injective_iff_surjective isUnit_iff_isUnit_det coe_toContinuousLinearMap')
open Fintype (card_perm card_prod sum_prod_type sum_equiv sum_unique card_fin)
open Equiv.Perm (sign sign_permCongr sign_sumCongr sign_swap sign_trans sign_symm decomposeFin
  extendDomain_apply_image extendDomain_apply_not_subtype decomposeFin_symm_apply_zero
  decomposeFin_symm_apply_succ)
open Or (inl inr)
open Filter.Eventually (of_forall)
open AlternatingMap (ofSubsingleton)
open MultilinearMap (alternatization)
open ENNReal (ofReal ofReal_pos)
open ContinuousLinearEquiv (symm_apply_apply)
open ContinuousAlternatingMap (toContinuousMultilinearMapCLM)
open WithTop (coe_le_coe)
open Module (End)
open List (replicate length_replicate length_append length_singleton)
open Nat (choose factorial cast_nonneg cast_pos add_mod factorial_ne_zero)
open Units (val_mul val_neg)
open Int (units_eq_one_or)
private abbrev E (n : ℕ) := Fin n → ℝ
private lemma w1t : (∞ : WithTop ℕ∞) ≠ 0 := by simp
private lemma w1l {n : ℕ∞} : (n : WithTop ℕ∞) ≤ ∞ := coe_le_coe.2 le_top
private lemma w12 : (2 : WithTop ℕ∞) ≠ 0 := by norm_num
private lemma w13 : (3 : WithTop ℕ∞) ≠ 0 := by norm_num
private lemma w1o {n : ℕ} [h : n.AtLeastTwo] : (0 : ℝ) < ofNat(n) :=
 cast_pos.2 (Nat.pos_of_ne_zero fun e => by cases e ▸ h.1)
private lemma w1u {n : ℕ} [n.AtLeastTwo] : (0 : ℝ) ≤ ofNat(n) := cast_nonneg n
private lemma w1q (b : ℕ) [b.AtLeastTwo] : (0 : ℝ) < 1 / ofNat(b) := div_pos one_pos w1o
private lemma w1r (b : ℕ) [b.AtLeastTwo] : (0 : ℝ) ≤ 1 / ofNat(b) := div_nonneg zero_le_one w1u
private lemma w1p (a b : ℕ) [a.AtLeastTwo] [b.AtLeastTwo] : (0 : ℝ) < ofNat(a) / ofNat(b) :=
 div_pos w1o w1o
private lemma w1s (a b : ℕ) [a.AtLeastTwo] [b.AtLeastTwo] : (0 : ℝ) ≤ ofNat(a) / ofNat(b) :=
 div_nonneg w1u w1u
private lemma w1h : (1 / 4 : ℝ) < 1 := by norm_num
private lemma w1i : (1 / 2 : ℝ) < 1 := by norm_num
private lemma w1j : (1 / 2 : ℝ) < 5 / 8 := by norm_num
private lemma w1k : (3 / 4 : ℝ) < 7 / 8 := by norm_num
private lemma w1m : (3 / 4 : ℝ) < 1 := by norm_num
private lemma w1v : (7 / 8 : ℝ) < 3 / 2 := by norm_num
private lemma w1w : (1 / 10 : ℝ) < 1 / 5 := by norm_num
private lemma w1z : √((9 : ℕ) : ℝ) = 3 := by
 rw [show ((9 : ℕ) : ℝ) = 3 ^ 2 by norm_num, sqrt_sq (by norm_num : (0 : ℝ) ≤ 3)]
private alias s1a := mul_le_mul_of_nonneg_left
private alias s1b := contDiffAt_const
private alias s1c := continuous_const
private alias s1d := contDiff_const
private alias s1e := abs_of_pos
private alias s1f := eventually_of_mem
private alias s1g := continuous_apply
private alias s1h := snoc_last
private alias s1i := Pi.smul_apply
private alias s1j := add_sub_cancel_left
private alias s1k := snoc_castSucc
private alias s1l := mul_le_mul_of_nonneg_right
private alias s1m := Pi.sub_apply
private alias s1n := norm_nonneg
private alias s1o := norm_eq_abs
private alias s1p := mul_nonneg
private alias s1q := pi_norm_le_iff_of_nonneg
private alias s1r := abs_of_nonneg
private alias s1s := contDiff_iff_contDiffAt
private alias s1t := contDiff_apply
private alias s1u := contDiff_id
private alias s1v := Finset.mem_univ
private alias s1w := abs_nonneg
private alias s1x := div_le_iff₀
private alias s1y := Ioi_mem_nhds
private alias s1z := Iio_mem_nhds
private alias s1A := sum_univ_castSucc
private alias s1B := Pi.add_apply
private alias s1C := mul_le_of_le_one_left
private alias s1D := ContinuousLinearMap.comp_apply
private alias s1E := tendsto_pow_atTop_nhds_zero_of_lt_one
private alias s1F := continuous_id
private alias s1G := min_le_right
private alias s1H := le_max_right
private alias s1I := norm_le_pi_norm
private alias s1J := dist_zero_right
private alias s1K := mul_lt_mul_of_pos_left
private alias s1L := dist_eq_norm
private alias s1M := min_le_left
private alias s1N := cast_nonneg
private alias s1O := sqrt_sq_eq_abs
private alias s1P := isCompact_closedBall
private alias s1Q := sqrt_le_sqrt
private alias s1R := le_div_iff₀
private alias s1S := sq_nonneg
private alias s1T := EventuallyEq.fderiv_eq
private alias s1U := norm_smul
private alias s1V := le_max_left
private alias s1W := sub_nonneg
private alias s1X := contDiffAt_id
private alias s1Y := measure_mono_null
private alias s1Z := inv_mul_cancel₀
private alias s10 := Fin.castSucc_ne_last
private alias s11 := add_sub_cancel
private alias s12 := inv_smul_smul₀
private alias s13 := contDiff_snd
private alias s14 := pow_le_pow_left₀
private alias s15 := hasFDerivAt_apply
private alias s16 := sub_add_cancel
private alias s17 := lt_of_le_of_ne
private alias s18 := continuous_abs
private alias s19 := List.eq_nil_of_length_eq_zero
private alias q1a := Finset.single_le_sum
private alias q1b := isOpen_Iio
private alias q1c := sum_add_distrib
private alias q1d := continuous_norm
private alias q1e := div_le_div_of_nonneg_right
private alias q1f := abs_sub_comm
private alias q1g := sub_add_sub_cancel
private alias q1h := eventually_ne_nhds
private alias q1i := div_nonneg
private alias q1j := div_mul_cancel₀
private alias q1k := one_div_le_one_div_of_le
private alias q1l := pow_ne_zero
private alias q1m := contDiff_pi
private alias q1n := length_append
private alias q1o := Pi.zero_apply
private alias q1p := norm_iteratedFDeriv_one
private alias q1q := Fin.exists_succAbove_eq
private def ju {n k : ℕ} (f : E k → E n × E n × ℝ) (p : E k) : Prop := ∃ U, IsOpen U ∧ p ∈ U ∧ ∀ ε >
 0, ∃ g, ContDiffOn ℝ ∞ g U ∧ (∀ q ∈ U, IsContactMapAt g q) ∧ ∀ q ∈ U, ‖f q - g q‖ < ε
private noncomputable def as (a b t : ℝ) : ℝ := smoothTransition ((t - a) / (b - a))
private lemma ad (a b : ℝ) : ContDiff ℝ ∞ (as a b) := smoothTransition.contDiff.comp
 ((contDiff_id.sub contDiff_const).div_const _)
private lemma aa {a b t : ℝ} (c : a < b) (d : t ≤ a) : as a b t = 0 :=
 smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith))
private lemma ag {a b t : ℝ} (c : a < b) (d : b ≤ t) : as a b t = 1 :=
 smoothTransition.one_of_one_le ((one_le_div (by linarith)).2 (by linarith))
private lemma am (a b t : ℝ) : 0 ≤ as a b t := smoothTransition.nonneg _
private lemma aj (a b t : ℝ) : as a b t ≤ 1 := smoothTransition.le_one _
private lemma ma {a b : ℝ} (c : a < b) : Monotone (as a b) := fun _ _ h => smoothTransition.monotone
 (q1e (by linarith) (by linarith))
private def J {m : ℕ} (x : E m) : ℝ := ∑ i, x i ^ 2
private noncomputable def o {m : ℕ} (x : E m) : ℝ := √(J x)
private lemma bv {m : ℕ} (x : E m) : 0 ≤ J x := sum_nonneg fun _ _ => sq_nonneg _
private lemma bh {X a : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup a]
 [NormedSpace ℝ a] {n : WithTop ℕ∞} {f g : X → a} {s : Set X} {x : X} (b : ContDiffAt ℝ n g x) (c :
 s ∈ 𝓝 x) (d : ∀ y ∈ s, f y = g y) : ContDiffAt ℝ n f x := b.congr_of_eventuallyEq
 (eventually_of_mem c d)
private lemma ar {X a : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup a]
 [NormedSpace ℝ a] {f : X → a} {s : Set X} {x : X} (b : ContDiffOn ℝ ∞ f s) (c : s ∈ 𝓝 x) :
 DifferentiableAt ℝ f x := (b.contDiffAt c).differentiableAt w1t
private lemma a6 {m : ℕ} (x : E m) : 0 ≤ o x := sqrt_nonneg _
private lemma a7 {m : ℕ} (x : E m) : o x ^ 2 = J x := sq_sqrt (bv x)
private lemma ja {m : ℕ} {x : E m} : J x = 0 ↔ x = 0 := ⟨fun h => funext fun i => sq_eq_zero_iff.1
 ((Finset.sum_eq_zero_iff_of_nonneg fun _ _ => s1S _).1
  h i (s1v i)), fun h => by simp [h, J]⟩
private lemma av {m : ℕ} {x : E m} (a : x ≠ 0) : 0 < J x := (bv x).lt_of_ne' (mt ja.1 a)
private lemma a8 {m : ℕ} {x : E m} (a : x ≠ 0) : 0 < o x := sqrt_pos.2 (av a)
private lemma kt {m : ℕ} {x : E m} : o x = 0 ↔ x = 0 := (Real.sqrt_eq_zero (bv x)).trans ja
private lemma bq {m : ℕ} (x : E m) (i : Fin m) : |x i| ≤ o x := s1O (x i) ▸ s1Q
 (q1a (fun _ _ => s1S _) (s1v i))
private lemma ak {m : ℕ} (x : E m) : ‖x‖ ≤ o x :=
 (pi_norm_le_iff_of_nonneg (a6 x)).2 fun i => by simpa using bq x i
private lemma bo {m : ℕ} (x : E m) : o x ≤ √(m : ℝ) * ‖x‖ := by
 rw [← sqrt_sq (s1n x), ← sqrt_mul (s1N m)]
 exact s1Q ((sum_le_sum fun i _ => (sq_abs (x i)).symm.trans_le (s14
  (s1w _) (s1I x i) 2)).trans_eq (by simp))
private lemma bi {m : ℕ} (c : ℝ) (x : E m) : J (c • x) = c ^ 2 * J x := by
 simp [J, mul_pow, mul_sum]
private lemma a5 {m : ℕ} (c : ℝ) (x : E m) : o (c • x) = |c| * o x := by
 rw [o, bi, sqrt_mul (s1S c), s1O]; rfl
private lemma cr {m : ℕ} (x : E m) : o (-x) = o x := by simpa using a5 (-1) x
private lemma g2 {m : ℕ} (x y : E m) : |∑ i, x i * y i| ≤ o x * o y := by
 rw [← s1O, ← sqrt_sq (s1p (a6 x) (a6 y))]
 exact s1Q (by
  simpa [mul_pow, a7, J] using
  Finset.sum_mul_sq_le_sq_mul_sq Finset.univ x y)
private lemma jy {m : ℕ} (x y : E m) : ∑ i, x i * y i ≤ o x * o y := (le_abs_self _).trans (g2 x y)
private lemma ai {m : ℕ} (x y : E m) : o (x + y) ≤ o x + o y := by
 rw [← sqrt_sq (add_nonneg (a6 x) (a6 y))]; refine s1Q ?_
 have : J (x + y) = J x + 2 * (∑ i, x i * y i) + J y := by
  simp [J, add_sq, q1c, mul_sum, mul_assoc]
 linarith [a7 x, a7 y, jy x y]
private lemma c3 {m : ℕ} (x y : E m) : o (x - y) = o (y - x) := by rw [← cr (x - y), neg_sub]
private lemma bz {m : ℕ} (x y z : E m) : o (x - z) ≤ o (x - y) + o (y - z) := by
 simpa using ai (x - y) (y - z)
private lemma bd {m : ℕ} : ContDiff ℝ ∞ (J (m := m)) := ContDiff.sum fun i _ => (contDiff_apply ℝ ℝ
 i).pow 2
private lemma a9 {m : ℕ} {x : E m} (a : x ≠ 0) : ContDiffAt ℝ ∞ o x := (contDiffAt_sqrt (av
 a).ne').comp x bd.contDiffAt
private lemma a4 {m : ℕ} : o (0 : E m) = 0 := kt.2 rfl
private lemma a0 {m : ℕ} : Continuous (o (m := m)) := continuous_sqrt.comp bd.continuous
private noncomputable def fm (s : ℝ) : ℝ := as (-1 / 64) (-1 / 128) s * (1 - as (1 / 128) (1 / 64)
 s)
private lemma iy : ContDiff ℝ ∞ fm := (ad _ _).mul (contDiff_const.sub (ad _ _))
private lemma kq {s : ℝ} (a : |s| ≤ 1 / 128) : fm s = 1 := by
 obtain ⟨l, u⟩ := abs_le.1 a
 rw [fm, ag (by norm_num) (show (-1 / 128 : ℝ) ≤ s by linarith), aa (by norm_num) u]; norm_num
private lemma il {s : ℝ} (a : 1 / 64 ≤ |s|) : fm s = 0 := (le_abs.1 a).elim (fun h => by
 rw [fm, ag (by norm_num : (1 / 128 : ℝ) < 1 / 64) h]; ring)
  fun h => by rw [fm, aa (by norm_num) (show s ≤ -1 / 64 by linarith), zero_mul]
private lemma li (s : ℝ) : 0 ≤ fm s := mul_nonneg (am _ _ _) (sub_nonneg.2 (aj _ _ _))

private noncomputable def lo (ε r : ℝ) : ℝ := ((r + √(r ^ 2 + ε ^ 2)) / 2) ^ 4
private noncomputable def pos4 (r : ℝ) : ℝ := lo 0 r
private lemma m8 (r : ℝ) : pos4 r = if 0 < r then r ^ 4 else 0 := by
 simp only [pos4, lo, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero,
  s1O]; split_ifs with h
 · rw [s1e h]; ring
 · rw [abs_of_nonpos (not_lt.1 h)]; ring
private lemma cm {r : ℝ} (h : 0 ≤ r) : pos4 r = r ^ 4 := by
 rcases eq_or_lt_of_le h with rfl | p <;> simp [m8, *]
private lemma dm {r : ℝ} (h : r ≤ 0) : pos4 r = 0 := by rw [m8, if_neg h.not_gt]
private lemma iz (m : ℕ) (g : 1 ≤ m) (r : ℝ) : HasDerivAt (fun t : ℝ => if 0 < t then t ^ (m + 1)
 else 0) (((m + 1 : ℕ) : ℝ) * if 0 < r then r ^ m else 0) r := by
 rcases lt_trichotomy r 0 with b | rfl | b
 · simpa [b.not_gt] using (hasDerivAt_const r (0 : ℝ)).congr_of_eventuallyEq (s1f
    (s1z b) fun _ h => if_neg (not_lt.2 (le_of_lt h)))
 · simp only [lt_irrefl, ↓reduceIte, mul_zero, hasDerivAt_iff_isLittleO_nhds_zero,
    Asymptotics.isLittleO_iff]; intro c e; have a : (0 : ℝ) < m := cast_pos.2 (by omega)
   filter_upwards [ball_mem_nhds (0 : ℝ) (Real.rpow_pos_of_pos e (m : ℝ)⁻¹)] with h f
   simp only [zero_add, sub_zero]; split_ifs with d
   · simp only [mem_ball, s1J, s1o, s1e d, smul_zero, sub_zero] at f ⊢
     rw [s1e (pow_pos d _), pow_succ, ← rpow_natCast h m]
     exact s1l ((Real.rpow_le_rpow d.le f.le a.le).trans_eq (by
      rw [← Real.rpow_mul e.le, s1Z a.ne', Real.rpow_one])) d.le
   · simpa [d] using s1p e.le (s1n h)
 · simpa [b] using (hasDerivAt_pow (m + 1) r).congr_of_eventuallyEq (s1f (s1y
    b) fun _ (h : 0 < _) => if_pos h)
private lemma m3 : ContDiff ℝ 3 pos4 := by
 have a : ∀ (k m : ℕ), 1 ≤ m → ContDiff ℝ k (fun t : ℝ => if 0 < t then t ^ m else 0) → ContDiff ℝ
  ((k : WithTop ℕ∞) + 1) (fun t : ℝ => if 0 < t then t ^ (m + 1) else 0) := fun k m c f =>
  contDiff_succ_iff_deriv.2 ⟨fun r => (iz m c r).differentiableAt, by
   simp,
   by simpa only [funext fun r => (iz m c r).deriv] using s1d.mul f⟩
 have d : ContDiff ℝ (0 : ℕ) (fun t : ℝ => if 0 < t then t ^ 1 else 0) := contDiff_zero.2
  ((s1F.max (s1c (y := (0 : ℝ)))).congr fun t => by
   dsimp; split_ifs with h
   · simp [max_eq_left h.le]
   · simp [max_eq_right (not_lt.1 h)])
 have b := a 2 3 (by omega) (a 1 2 (by omega) (a 0 1 le_rfl d))
 have e : ContDiff ℝ 3 (fun t : ℝ => if 0 < t then t ^ 4 else 0) := by norm_num at b; exact b
 simpa only [← funext m8] using e
private noncomputable def iw (ε t : ℝ) : ℝ := (1 / 24 : ℝ) * ∑ j : Fin 6, (-1 : ℝ) ^ j.1 * (choose 5
 j.1 : ℝ) * lo ε (t + 5 / 2 - j.1)
private noncomputable def bSpline4 (t : ℝ) : ℝ := iw 0 t
private lemma l6 : ContDiff ℝ 3 bSpline4 := s1d.mul (ContDiff.sum fun _ _ =>
 s1d.mul (m3.comp ((s1u.add s1d).sub s1d)))
private lemma ka {ε : ℝ} (a : 0 < ε) : ContDiff ℝ ∞ (iw ε) := s1d.mul (ContDiff.sum fun _
 _ => s1d.mul (((((s1u.add (((s1u.pow 2).add s1d).sqrt fun _
 => by positivity)).div_const 2).pow 4)).comp ((s1u.add s1d).sub
 s1d)))
private lemma fa (t : ℝ) : bSpline4 t = (1 / 24 : ℝ) * (pos4 (t + 5 / 2) - 5 * pos4 (t + 3 / 2) + 10
 * pos4 (t + 1 / 2) - 10 * pos4 (t - 1 / 2) + 5 * pos4 (t - 3 / 2) - pos4 (t - 5 / 2)) := by
 have e : ∀ r, lo 0 r = pos4 r := fun _ => rfl
 simp only [bSpline4, iw, sum_univ_six, e]; norm_num [choose]
 simp_rw [sub_eq_add_neg, add_assoc]; norm_num
private lemma ik {t : ℝ} (a : 5 / 2 ≤ |t|) : bSpline4 t = 0 := by
 rw [fa]; rcases le_abs.1 a with h | h
 · repeat rw [cm (by linarith)]
   ring
 · repeat rw [dm (by linarith)]
   ring
private lemma m9 (t : ℝ) : bSpline4 (-t) = bSpline4 t := by
 have p : ∀ s, pos4 (-s) = s ^ 4 - pos4 s := fun s => by
  rcases le_total 0 s with h | h
  · simp [cm h, dm (neg_nonpos.2 h)]
  · rw [dm h, cm (neg_nonneg.2 h)]; ring
 have b : ∀ a, pos4 (-t + a) = (t - a) ^ 4 - pos4 (t - a) := fun a => by
  rw [show -t + a = -(t - a) by ring, p]
 have c : ∀ a, pos4 (-t - a) = (t + a) ^ 4 - pos4 (t + a) := fun a => by
  rw [show -t - a = -(t + a) by ring, p]
 simp only [fa (-t), fa t, b, c]; ring
private lemma i4 (t : ℝ) : 0 ≤ bSpline4 t ∧ (|t| ≤ 1 → 19 / 96 ≤ bSpline4 t) := by
 suffices h : ∀ s ≤ (0 : ℝ), 0 ≤ bSpline4 s ∧ (-1 ≤ s → 19 / 96 ≤ bSpline4 s) from
  (le_total t 0).elim (fun l => ⟨(h t l).1, fun a => (h t l).2 (abs_le.1 a).1⟩) fun g => by
   rw [← m9]; exact ⟨(h (-t) (by linarith)).1, fun a => (h (-t) (by linarith)).2 (by
    linarith [(abs_le.1 a).2])⟩
 intro s e; rcases le_or_gt s (-5 / 2) with b | b
 · exact ⟨(ik (by rw [abs_of_nonpos (by linarith)]; linarith)).symm.le, fun _ => by linarith⟩
 rcases le_or_gt s (-3 / 2) with c | c
 · rw [fa, cm (by linarith)]; repeat rw [dm (by linarith)]
   exact ⟨by nlinarith only [b, c, s1S ((s + 5 / 2) ^ 2)], fun h => by linarith only [h, c]⟩
 rcases le_or_gt s (-1 / 2) with d | d
 · rw [fa, cm (by linarith), cm (by linarith)]
   repeat rw [dm (by linarith)]
   refine ⟨by
    have h3 := s1p (pow_nonneg (by linarith only [c] : 0 ≤ s + 3 / 2) 3)
     (by linarith only [d] : 0 ≤ -1 / 2 - s)
    nlinarith only [c, d, h3, s1S (s + 3 / 2)], fun h => by
    have h1 : (s + 1) ^ 2 ≤ 1 / 4 := by nlinarith only [h, d]
    have h2 := s1p (by linarith only [h] : 0 ≤ s + 1) (by linarith only [h1] : 0 ≤ 11 - 4 *
      (s + 1) ^ 2)
    have h4 := s1p (s1S (s + 1)) (by linarith only [h1] : 0 ≤ 6 - 4 * (s + 1) ^ 2)
    nlinarith only [h, d, h1, h2, h4]⟩
 · rw [fa, cm (by linarith), cm (by linarith), cm (by linarith)]
   repeat rw [dm (by linarith)]
   have : 19 / 96 ≤ (115 / 192 - 5 / 8 * s ^ 2 + 1 / 4 * s ^ 4 : ℝ) := by
    nlinarith only [d, e, s1S (s ^ 2)]
   exact ⟨by linarith, fun _ => by linarith⟩
private lemma ln (t : ℝ) :
 bSpline4 t = (1 / 16 : ℝ) * ∑ j : Fin 6, (choose 5 j.1 : ℝ) * bSpline4 (2 * t + 5 / 2 - j.1) := by
 have c : ∀ b : ℝ, pos4 (2 * b) = 16 * pos4 b := fun b => by
  rcases le_total 0 b with h | h
  · rw [cm (by linarith), cm h]; ring
  · rw [dm (by linarith), dm h, mul_zero]
 have d : ∀ a, pos4 (2 * t + a) = 16 * pos4 (t + a / 2) := fun a => by
  rw [show 2 * t + a = 2 * (t + a / 2) by ring, c]
 simp only [sum_univ_six, fa, sub_eq_add_neg, add_assoc, d]
 norm_num [choose, ← sub_eq_add_neg]; ring
private noncomputable def c8 : ℕ → ℕ → ℝ
 | 0, k => if k = 0 then 1 else 0
 | s + 1, k => (1 / 16 : ℝ) * ∑ j : Fin 6,
    if j.1 ≤ k ∧ (k - j.1) % 2 = 0 then (choose 5 j.1 : ℝ) * c8 s ((k - j.1) / 2) else 0
private lemma jc {s k : ℕ} (a : 5 * (2 ^ s - 1) < k) : c8 s k = 0 := by
 induction s generalizing k with
 | zero => simp [c8, show k ≠ 0 by omega]
 | succ s ih =>
    have := Nat.one_le_pow s 2 (by omega); simp only [c8]; rw [sum_eq_zero fun j _ => ?_, mul_zero]
    split_ifs <;> [rw [ih (by rw [pow_succ] at a; omega), mul_zero]; rfl]
private lemma m7 {s k : ℕ} (a : k ≤ 5 * (2 ^ s - 1)) : 0 < c8 s k := by
 induction s generalizing k with
 | zero => simp [c8, show k = 0 by simpa using a]
 | succ s ih =>
    have b := Nat.one_le_pow s 2 (by omega); rw [pow_succ] at a
    let m := if k ≤ 5 then k else 4 + k % 2
    refine mul_pos (by norm_num) (sum_pos' (fun j _ => by
     split_ifs
     · exact s1p (s1N _) (if h : (k - j.1) / 2 ≤ 5 * (2 ^ s - 1) then (ih h).le else
        (jc (not_le.1 h)).ge)
     · exact le_rfl) ⟨⟨m, by dsimp [m]; split_ifs <;> omega⟩, s1v _, by
     rw [if_pos ⟨by dsimp [m]; split_ifs <;> omega, by dsimp [m]; split_ifs <;> omega⟩]
     exact mul_pos (cast_pos.2 (Nat.choose_pos (by dsimp [m]; split_ifs <;> omega))) (ih (by
      dsimp [m]; split_ifs <;> (generalize 2 ^ s = P at a b ⊢; omega)))⟩)
private lemma mb (s k : ℕ) : c8 s k ≤ 1 := by
 induction s generalizing k with
 | zero => dsimp [c8]; split_ifs <;> norm_num
 | succ s ih =>
    have a : (∑ j : Fin 6, if j.1 ≤ k ∧ (k - j.1) % 2 = 0 then (choose 5 j.1 : ℝ) * c8 s ((k - j.1)
     / 2) else 0) ≤ ∑ j : Fin 6, if (k + j.1) % 2 = 0 then (choose 5 j.1 : ℝ) else 0 :=
     sum_le_sum fun j _ => by
      split_ifs <;>
       [simpa using s1a (ih _) (s1N _); omega; positivity; rfl]
    have b : (∑ j : Fin 6, if (k + j.1) % 2 = 0 then (choose 5 j.1 : ℝ) else 0) = 16 := by
     rcases Nat.mod_two_eq_zero_or_one k with h | h <;>
      (simp only [sum_univ_six, val_zero, val_one, val_two, show (3 : Fin 6).1 = 3 from rfl, show (4
        : Fin 6).1 = 4 from rfl, show (5 : Fin 6).1 = 5 from rfl, add_mod k, h]; norm_num [choose])
    dsimp only [c8]; linarith
private lemma kd (s : ℕ) (t : ℝ) : bSpline4 t = ∑ k ∈ Finset.range (5 * (2 ^ s - 1) + 1),
  c8 s k * bSpline4 ((2 : ℝ) ^ s * t + (5 / 2 : ℝ) * ((2 : ℝ) ^ s - 1) - k) := by
 induction s with
 | zero => simp [c8]
 | succ s ih =>
    have d := Nat.one_le_pow s 2 (by omega)
    let M := 5 * (2 ^ s - 1); let M' := 5 * (2 ^ (s + 1) - 1)
    have p' : M' = 2 * M + 5 := by dsimp [M, M']; rw [pow_succ]; generalize 2 ^ s = P at d ⊢; omega
    let B (k : ℕ) := bSpline4 ((2 : ℝ) ^ (s + 1) * t + (5 / 2 : ℝ) * ((2 : ℝ) ^ (s + 1) - 1) - k)
    rw [ih]; simp_rw [fun m => ln ((2 : ℝ) ^ s * t + 5 / 2 * ((2 : ℝ) ^ s - 1) - m), ← mul_assoc,
     mul_sum, show ∀ (m : ℕ) (j : Fin 6), bSpline4 (2 * ((2 : ℝ) ^ s * t + 5 / 2 * ((2 : ℝ) ^ s - 1)
     - m) + 5 / 2 - j.1) = B (2 * m + j.1) from fun m j => congrArg bSpline4 (by
     push_cast; rw [pow_succ]; ring), c8, mul_sum, sum_mul]
    rw [sum_comm]; refine (sum_congr rfl fun j _ => ?_).trans (sum_comm)
    let c (k : ℕ) : ℝ := (1 / 16 : ℝ) * ((if j.1 ≤ k ∧ (k - j.1) % 2 = 0 then (choose 5 j.1 : ℝ) *
     c8 s ((k - j.1) / 2) else 0) * B k)
    have e : (∑ m ∈ Finset.range (M + 1), c (2 * m + j.1)) = ∑ k ∈ Finset.range (M' + 1), c k :=
     (Finset.sum_image (f := c) (g := fun m => 2 * m + j.1) fun a _ b _ (h : 2 * a + j.1 = 2 * b +
     j.1) => by omega).symm.trans
      (sum_subset (fun k i => by
       obtain ⟨m, n, rfl⟩ := Finset.mem_image.1 i; rw [Finset.mem_range] at n ⊢; omega)
       fun k _ hn => by
        dsimp only [c]; split_ifs with h
        · rw [jc (not_le.1 fun l => hn (Finset.mem_image.2 ⟨(k - j.1) / 2, Finset.mem_range.2 (by
           omega), by omega⟩)), mul_zero, zero_mul, mul_zero]
        · simp)
    refine ((sum_congr rfl fun m _ => ?_).trans e).trans (sum_congr rfl fun k _ => by
     dsimp only [c]; split_ifs <;> ring)
    dsimp only [c]; rw [if_pos ⟨by omega, by omega⟩, show (2 * m + j.1 - j.1) / 2 = m by omega];
     ring
private noncomputable def en (ε : ℝ) (x : E 5) : ℝ := ∏ i : Fin 5, iw ε (x i)
private noncomputable def spline5 (x : E 5) : ℝ := en 0 x
private lemma lx {n : WithTop ℕ∞} {f : ℝ → ℝ} (a : ContDiff ℝ n f) :
 ContDiff ℝ n (fun x : E 5 => ∏ i : Fin 5, f (x i)) := by
 have c : ∀ i : Fin 5, ContDiff ℝ n (fun x : E 5 => f (x i)) := fun i => a.comp (s1t ℝ ℝ
  i)
 rw [show (fun x : E 5 => ∏ i : Fin 5, f (x i)) = fun x => f (x 0) * f (x 1) * f (x 2) * f (x 3) * f
  (x 4)
  from funext fun x => by rw [Fin.prod_univ_five]]
 exact ((((c 0).mul (c 1)).mul (c 2)).mul (c 3)).mul (c 4)
private lemma e6 : ContDiff ℝ 3 spline5 := lx l6
private lemma kj {ε : ℝ} (a : 0 < ε) : ContDiff ℝ ∞ (en ε) := lx (ka a)
private lemma jw : Continuous (fun p : ℝ × E 5 => en p.1 p.2) :=
 continuous_finsetProd _ fun i _ => s1c.mul (continuous_finsetSum _ fun j _ => by
  have r : Continuous fun p : ℝ × E 5 => p.2 i + 5 / 2 - j.1 := (((s1g i).comp
   continuous_snd).add s1c).sub s1c
  exact s1c.mul (((r.add (continuous_sqrt.comp ((r.pow 2).add (continuous_fst.pow
   2)))).div_const 2).pow 4))
private lemma be {x : E 5} (a : 5 / 2 ≤ ‖x‖) : spline5 x = 0 := by
 obtain ⟨i, b⟩ : ∃ i, 5 / 2 ≤ |x i| := by_contra fun h => a.not_gt ((pi_norm_lt_iff (by norm_num)).2
  fun i => by simpa using not_le.1 (not_exists.1 h i))
 change (∏ i : Fin 5, bSpline4 (x i)) = 0; exact prod_eq_zero (s1v i) (ik b)
private noncomputable def f5 (f : E 5 → ℝ) (x : E 5) : E 5 := fun i => fderiv ℝ f x (single i 1)
private lemma kc {f : E 5 → ℝ} (a : ContDiff ℝ 3 f) : ContDiff ℝ 2 (f5 f) := q1m.2 fun i =>
 (ContinuousLinearMap.apply ℝ ℝ (single i (1 : ℝ) : E 5)).contDiff.comp (a.fderiv_right (m := (2 :
 WithTop ℕ∞)) (by norm_cast))
private lemma i5 {f : E 5 → ℝ} {x : E 5} (v : E 5) :
 fderiv ℝ f x v = ∑ i : Fin 5, f5 f x i * v i := by
 conv_lhs => rw [show v = ∑ i : Fin 5, v i • single i (1 : ℝ) from funext fun j => by
  simp [single_apply]]
 simp [map_sum, map_smul, f5, mul_comm]
private lemma ef {x : E 5} (b : 5 / 2 < ‖x‖) : f5 spline5 x = 0 := funext fun i => by
  have a : spline5 =ᶠ[𝓝 x] 0 := s1f (q1d.continuousAt.eventually
   (s1y b)) fun _ (h : 5 / 2 < _) => be h.le; simp [f5, a.fderiv_eq]
private noncomputable def kh (f : E 5 → ℝ) (x : E 5) : E 5 × E 5 × ℝ := (x, f5 f x, f x)
private lemma j6 {f : E 5 → ℝ} (a : ContDiff ℝ 3 f) : ContDiff ℝ 2 (kh f) := s1u.prodMk ((kc
 a).prodMk (a.of_le (by norm_cast)))
private lemma k6 {f : E 5 → ℝ} {x : E 5} : IsContactMapAt (kh f) x := fun v => by
 simpa [kh, show ∀ i : Fin 5, fderiv ℝ (fun y : E 5 => y i) x v = v i from
  fun i => by rw [(s15 i x).fderiv]; rfl] using i5 v
private lemma dl {n k l : ℕ} {f : E l → E n × E n × ℝ} {g : E k → E l} {p : E k} (e :
 DifferentiableAt ℝ f (g p))
 (h : DifferentiableAt ℝ g p) (j : IsContactMapAt f (g p)) : IsContactMapAt (f ∘ g) p := fun v => by
 have c : ∀ {φ : (E n × E n × ℝ) → ℝ}, Differentiable ℝ φ → fderiv ℝ (fun q => φ (f (g q))) p v =
  fderiv ℝ (fun u => φ (f u)) (g p) (fderiv ℝ g p v) := fun b => congrArg (· v)
  (((b.differentiableAt.comp (g p) e).hasFDerivAt.comp p h.hasFDerivAt).fderiv)
 change fderiv ℝ (fun q => (f (g q)).2.2) p v = ∑ i, (f (g p)).2.1 i * fderiv ℝ (fun q => (f (g
  q)).1 i) p v; rw [c (φ := fun x => x.2.2) (differentiable_snd.comp differentiable_snd), j _]
 refine sum_congr rfl fun i _ => ?_
 have a : Differentiable ℝ (fun x : E n × E n × ℝ => x.1 i) := ((contDiff_apply ℝ ℝ i : ContDiff ℝ ∞
  fun u : E n => u i).differentiable w1t).comp differentiable_fst
 have d : fderiv ℝ (fun q => (f (g q)).1 i) p v = fderiv ℝ (fun u => (f u).1 i) (g p) (fderiv ℝ g p
  v) := @c (fun x => x.1 i) a; rw [d]
private lemma bj {d : ℕ} {m : WithTop ℕ∞} {f g : E d → E 5 × E 5 × ℝ} {v : E d} (a : f =ᶠ[𝓝 v] g) (b
 : ContDiffAt ℝ m g v) (c : IsContactMapAt g v) : ContDiffAt ℝ m f v ∧ IsContactMapAt f v :=
 ⟨b.congr_of_eventuallyEq a, fun w => by
  rw [s1T (a.mono fun _ h => congrArg (fun p => p.2.2) h), a.self_of_nhds, c w]
  exact sum_congr rfl fun i _ => by
   rw [← s1T (a.mono fun _ h => congrArg (fun p => p.1 i) h)]⟩
private noncomputable def jetGauge (a : E 5) (b c : ℝ) (g : E 5 → ℝ) (p : E 5 × E 5 × ℝ) : E 5 × E 5
 × ℝ := (a + b • p.1, (c / b) • p.2.1 + f5 g (a + b • p.1), c * p.2.2 + g (a + b • p.1))
private lemma gp (a : E 5) (b e : ℝ) {g : E 5 → ℝ}
 (d : ContDiff ℝ 3 g) : ContDiff ℝ 2 (jetGauge a b e g) := by
 have c : ContDiff ℝ 2 (fun p : E 5 × E 5 × ℝ => a + b • p.1) := s1d.add
  (contDiff_fst.const_smul b)
 exact c.prodMk ((((contDiff_fst.comp s13).const_smul _).add ((kc d).comp c)).prodMk
  ((s1d.mul (s13.comp s13)).add ((d.of_le (by norm_cast)).comp c)))
private lemma iv (a : E 5) (b c : ℝ) {g h : E 5 → ℝ} {x : E 5} (e : DifferentiableAt ℝ g x) (f :
 DifferentiableAt ℝ h (b⁻¹ • (x - a))) (i : Fin 5) : f5 (fun y => g y + c * h (b⁻¹ • (y - a))) x i =
  f5 g x i + c * b⁻¹ * f5 h (b⁻¹ • (x - a)) i := by
 have d : HasFDerivAt (fun y => g y + c * h (b⁻¹ • (y - a))) _ x := e.hasFDerivAt.add
  ((f.hasFDerivAt.comp x (((hasFDerivAt_id x).sub_const a).const_smul b⁻¹)).const_mul c)
 simpa [f5, div_eq_mul_inv, mul_assoc, mul_left_comm] using congrArg (· (single i 1)) d.fderiv
private lemma gg {k : ℕ} (a : E 5) {b : ℝ} (e : b ≠ 0) (h : ℝ) {g : E 5 → ℝ} (t : Differentiable ℝ
 g) {f : E k → E 5 × E 5 × ℝ} {q : E k} (l : DifferentiableAt ℝ f q) (u : IsContactMapAt f q) :
 IsContactMapAt (fun r => jetGauge a b h g (f r)) q := fun v => by
 have c := differentiable_fst.differentiableAt.comp q l
 have d : ∀ i, fderiv ℝ (fun r => (f r).1) q v i = fderiv ℝ (fun r => (f r).1 i) q v := fun i =>
  (congrArg (· v) (((s15 i (f q).1).comp q c.hasFDerivAt).fderiv)).symm
 have m : HasFDerivAt (fun r => h * (f r).2.2 + g (a + b • (f r).1)) _ q :=
  (((differentiable_snd.comp differentiable_snd).differentiableAt.comp q l).hasFDerivAt.const_mul
  h).add ((t _).hasFDerivAt.comp q ((c.hasFDerivAt.const_smul b).const_add a))
 have j : ∀ i, fderiv ℝ (fun r => a i + b * (f r).1 i) q v = b * fderiv ℝ (fun r => (f r).1 i) q v
  :=
  fun i => by
   have n : HasFDerivAt (fun r => a i + b * (f r).1 i) _ q := (((s15 i (f q).1).comp q
    c.hasFDerivAt).const_mul b).const_add (a i)
   exact (congrArg (· v) n.fderiv).trans (by
    simp only [smul_apply, s1D, smul_eq_mul]; exact congrArg (b * ·) (d
     i))
 change fderiv ℝ (fun r => h * (f r).2.2 + g (a + b • (f r).1)) q v = ∑ i, (h / b * (f q).2.1 i + f5
  g (a + b • (f q).1) i) * fderiv ℝ (fun r => a i + b * (f r).1 i) q v
 have p : fderiv ℝ ((Prod.snd ∘ Prod.snd) ∘ f) q v = ∑ i, (f q).2.1 i * fderiv ℝ (fun r => (f r).1
  i) q v := u v
 rw [m.fderiv]; simp only [add_apply, smul_apply, s1D, smul_eq_mul, i5,
  p, mul_sum, ← q1c]; refine sum_congr rfl fun i _ => ?_
 have s : (b • (fderiv ℝ (Prod.fst ∘ f) q) v) i = b * fderiv ℝ (fun r => (f r).1 i) q v := by
  rw [s1i, smul_eq_mul]; exact congrArg (b * ·) (d i)
 rw [j i, s]; field_simp [e]
private def frontProj (p : E 5 × E 5 × ℝ) : E 6 := snoc p.1 p.2.2
private lemma fb : ContDiff ℝ ∞ frontProj := q1m.2 (lastCases (by
  rw [show (fun p => frontProj p (last 5)) = fun p => p.2.2 from funext fun _ => s1h _ _]
  exact s13.comp s13)
 fun j => by
  rw [show (fun p => frontProj p j.castSucc) = fun p => p.1 j from funext fun _ => s1k _ _
   _]
  exact (s1t ℝ ℝ j).comp contDiff_fst)
private def Q (v : E 6) : E 5 := fun i => v i.castSucc
private lemma bb : ContDiff ℝ ∞ Q := contDiff_pi.2 fun i => contDiff_apply ℝ ℝ i.castSucc
private lemma db (v : E 6) : J v = J (Q v) + v 5 ^ 2 := s1A _
private noncomputable def j8 (s : ℝ) (x : E 5) : E 5 × E 5 × ℝ := (x, s • f5 spline5 x, s * spline5
 x)
private lemma f9 (s : ℝ) : ContDiff ℝ 2 (j8 s) ∧ ∀ x, IsContactMapAt (j8 s) x :=
 have a : j8 s = kh (fun y => s * spline5 y) := funext fun y => Prod.ext rfl (Prod.ext (funext fun i
  => by
  have b := ((e6.differentiable (by norm_cast) y).hasFDerivAt.const_mul s).fderiv
  exact (show f5 (fun z => s * spline5 z) y i = s * f5 spline5 y i by
   simpa [f5] using congrArg (· (single i 1)) b).symm) rfl)
 ⟨a ▸ j6 (s1d.mul e6), fun _ => a ▸ k6⟩
private noncomputable def pillowLift (v : E 6) : E 5 × E 5 × ℝ := j8 (if 0 ≤ v 5 then 1 else -1) ((8
 / o v) • Q v)
private lemma jt {c : ℝ} (a : 0 < c) (v : E 6) : pillowLift (c • v) = pillowLift v := by
 simp only [pillowLift, a5, s1e a, show (8 / (c * o v)) • Q (c • v) =
  (8 / o v) • Q v from funext fun _ => by simp [Q]; field_simp [a.ne'],
  s1i, smul_eq_mul, mul_nonneg_iff_of_pos_left a]
private lemma g3 {v : E 6} (f : v ≠ 0) (h : |v 5| < o v / 2) : 3 < ‖(8 / o v) • Q v‖ := by
 have c := a8 f; by_contra a; have d : ∑ i : Fin 5, (8 / o v * Q v i) ^ 2 ≤ 45 :=
  (sum_le_sum (g := fun _ => (9 : ℝ)) fun i _ => by
   have hi : |8 / o v * Q v i| ≤ 3 := (s1I ((8 / o v) • Q v) i).trans (not_lt.1 a)
   nlinarith only [hi, sq_abs (8 / o v * Q v i), s1w (8 / o v * Q v i)]).trans (by norm_num)
 have e : (3 / 4 : ℝ) * o v ^ 2 < J (Q v) := by
  nlinarith only [h, a7 v, db v, sq_abs (v 5), s1w (v 5)]
 rw [show (∑ i : Fin 5, (8 / o v * Q v i) ^ 2) = 64 / o v ^ 2 * J (Q v) by
  rw [J, mul_sum]; exact sum_congr rfl fun _ _ => by ring] at d
 have := s1K e (div_pos (w1o : (0 : ℝ) < 64) (pow_pos c 2))
 have b := q1l 2 c.ne'
 rw [show 64 / o v ^ 2 * (3 / 4 * o v ^ 2) = 48 by field_simp [b]; ring] at this; linarith
private lemma g9 {v : E 6} (b : v ≠ 0) :
 ContDiffAt ℝ 2 pillowLift v ∧ IsContactMapAt pillowLift v := by
 let a (q : E 6) := (8 / o q) • Q q
 have i : ContDiffAt ℝ 2 a v := ((s1b.div (a9 b) (a8 b).ne').smul bb.contDiffAt).of_le w1l
 have d : ∀ s, pillowLift =ᶠ[𝓝 v] j8 s ∘ a → _ := fun s e => bj e ((f9 s).1.contDiffAt.comp v i) (dl
  ((f9 s).1.differentiable w12 _) (i.differentiableAt (by simp)) ((f9 s).2 _))
 rcases lt_trichotomy (v 5) 0 with c | j | k
 · exact d (-1) (s1f ((s1g 5).continuousAt.eventually (s1z c))
    fun q (h : q 5 < 0) => by dsimp [pillowLift, a]; rw [if_neg (not_le.2 h)])
 · refine d 0 ?_
   have f : ContinuousAt (fun q : E 6 => o q / 2 - |q 5|) v := ((a9 b).continuousAt.div_const 2).sub
    (s18.continuousAt.comp (s1g 5).continuousAt)
   filter_upwards [f.eventually (s1y (show (0 : ℝ) < o v / 2 - |v 5| by
    simp [j, a8 b])), q1h b] with q l g
   have c : 5 / 2 < ‖a q‖ := (by norm_num : (5 / 2 : ℝ) < 3).trans (g3 g (sub_pos.1 l))
   simp [pillowLift, j8, a, be c.le, ef c]
 · exact d 1 (s1f ((s1g 5).continuousAt.eventually (s1y k))
    fun q (h : 0 < q 5) => by dsimp [pillowLift, a]; rw [if_pos h.le])
private lemma i2 {v : E 6} (q : o v = 1) :
 1 / 4000 ≤ ∑ i : Fin 6, frontProj (pillowLift v) i * v i := by
 have f : (∑ i : Fin 6, frontProj (pillowLift v) i * v i) =
  8 * J (Q v) + |v 5| * spline5 ((8 : ℝ) • Q v) := by
  rw [s1A, show (last 5 : Fin 6) = 5 from rfl]
  rw [sum_congr rfl fun i _ => show frontProj (pillowLift v) i.castSucc * v i.castSucc = 8 * Q v i ^
   2 by
   simp [frontProj, pillowLift, j8, q, Q]; ring, ← mul_sum]; congr 1
  change (if 0 ≤ v 5 then 1 else -1) * spline5 ((8 / o v) • Q v) * v 5 = _
  rw [q, div_one]; split_ifs with h
  · rw [s1r h]; ring
  · rw [abs_of_neg (lt_of_not_ge h)]; ring
 rw [f]; have r : 0 ≤ spline5 ((8 : ℝ) • Q v) := by
  change 0 ≤ ∏ i : Fin 5, bSpline4 (((8 : ℝ) • Q v) i); exact prod_nonneg fun _ _ => (i4 _).1
 rcases le_or_gt (1 / 100 : ℝ) (J (Q v)) with s | f'
 · nlinarith only [s, r, s1w (v 5)]
 · have e : ∀ i : Fin 5, (19 / 96 : ℝ) ≤ bSpline4 (8 * Q v i) := fun i => (i4 _).2 (by
    have hi := (q1a (fun j _ => s1S (Q v j)) (s1v i)).trans f'.le
    exact abs_le.2 ⟨by nlinarith only [hi], by nlinarith only [hi]⟩)
   have t : (19 / 96 : ℝ) ^ 5 ≤ spline5 ((8 : ℝ) • Q v) := by
    change _ ≤ ∏ i : Fin 5, bSpline4 (8 * Q v i)
    simpa [div_pow] using Finset.prod_le_prod (s := Finset.univ) (fun _ _ => by norm_num) fun i _ =>
      e i
   have n : 9 / 10 ≤ |v 5| := not_lt.1 fun h => by
    nlinarith only [h, f', a7 v, q, db v, sq_abs (v 5), s1w (v 5)]
   have hm := mul_le_mul n t (by norm_num) (s1w (v 5))
   nlinarith only [bv (Q v), hm]
private noncomputable def fs (u : E 5) : ℝ := (1 / 5 : ℝ) * ∏ i : Fin 5, (1 - as (5 / 2) (29 / 10)
 |u i|)
private lemma jz : ContDiff ℝ ∞ fs := s1d.mul (lx (f := fun r => 1 - as (5 / 2) (29 / 10)
 |r|) (s1s.2 fun t => (lt_trichotomy t 0).elim (fun h => (bh ((s1b
 (c := (1 : ℝ))).sub ((ad (5 / 2) (29 / 10)).contDiffAt.comp t
   contDiff_neg.contDiffAt)) (s1z h) fun r (a : r < 0) => by simp [abs_of_neg a])) fun h =>
    h.elim
  (fun e => e ▸ (bh (s1b (c := (1 : ℝ))) (ball_mem_nhds 0 two_pos) fun r a => by
   rw [aa (by norm_num : (5 / 2 : ℝ) < 29 / 10) (by linarith [show |r| < 2 by simpa using a]),
    sub_zero]))
  fun h => (bh ((s1b (c := (1 : ℝ))).sub (ad (5 / 2) (29 / 10)).contDiffAt)
   (s1y h) fun r (a : 0 < r) => by rw [s1e a])))
private lemma el (u : E 5) : 0 ≤ fs u ∧ fs u ≤ 1 / 5 ∧
 (‖u‖ < 29 / 10 → 0 < fs u) ∧ (‖u‖ ≤ 5 / 2 → fs u = 1 / 5) := by
 have a : ∀ i, 0 ≤ 1 - as (5 / 2) (29 / 10) |u i| := fun _ => s1W.2 (aj _ _ _)
 have b : ∀ i, 1 - as (5 / 2) (29 / 10) |u i| ≤ 1 := fun _ => sub_le_self _ (am _ _ _)
 refine ⟨s1p (by norm_num) (prod_nonneg fun i _ => a i), ?_, fun h => mul_pos (by norm_num)
  (Finset.prod_pos fun i _ => sub_pos.2 ?_), fun h => by
   have c : ∀ i, as (5 / 2) (29 / 10) |u i| = 0 := fun i => aa (by norm_num) ((s1I u
    i).trans h)
   simp [fs, c]⟩
 · have : ∏ i : Fin 5, (1 - as (5 / 2) (29 / 10) |u i|) ≤ 1 := by
    rw [Fin.prod_univ_five]; exact mul_le_one₀ (mul_le_one₀ (mul_le_one₀ (mul_le_one₀ (b 0) (a 1) (b
     1)) (a 2) (b 2)) (a 3) (b 3)) (a 4) (b 4)
   dsimp [fs]; linarith
 · have : |u i| < 29 / 10 := (s1I u i).trans_lt h
   simpa [as] using smoothTransition.lt_one_of_lt_one (by rw [div_lt_one (by norm_num)]; linarith)
private noncomputable def lf (u : E 5) : ℝ := √(√(√(√(√(∑ i : Fin 5, u i ^ 32)))))
private lemma ij (u : E 5) :
 ‖u‖ ≤ lf u ∧ lf u ≤ (270 / 255 : ℝ) * ‖u‖ ∧ (u ≠ 0 → ContDiffAt ℝ ∞ lf u) := by
 have e : lf u ^ 32 = ∑ i : Fin 5, u i ^ 32 := by
  have s : ∀ {x : ℝ}, 0 ≤ x → √x ^ 2 = x := fun h => sq_sqrt h; have n := sqrt_nonneg
  calc lf u ^ 32 = ((((lf u ^ 2) ^ 2) ^ 2) ^ 2) ^ 2 := by ring
   _ = ∑ i, u i ^ 32 := by dsimp [lf]; rw [s (n _), s (n _), s (n _), s (n _),
    s (sum_nonneg fun _ _ => Even.pow_nonneg ⟨16, rfl⟩ _)]
 have k : ∀ {a b : ℝ}, 0 ≤ b → a ^ 32 ≤ b ^ 32 → a ≤ b := fun q h => not_lt.1 fun l => h.not_gt
  (pow_lt_pow_left₀ l q (by norm_num))
 have m : ∀ r : ℝ, |r| ^ 32 = r ^ 32 := fun r => by
  rw [show 32 = 2 * 16 from rfl, pow_mul, pow_mul, sq_abs]
 have d : 0 ≤ lf u := sqrt_nonneg _
 refine ⟨(s1q d).2 fun i => k d (by
  rw [s1o, m, e]; exact q1a (fun _ _ => Even.pow_nonneg ⟨16, rfl⟩ _)
   (s1v i)),
  k (s1p (w1s 270 255) (s1n u)) (by
   rw [e, mul_pow]; exact (sum_le_sum (g := fun _ => ‖u‖ ^ 32) fun i _ => (m (u i)).symm.trans_le
    (s14 (s1w _) (s1I u i) 32)).trans
    (by
     simp only [sum_const, card_univ, card_fin, nsmul_eq_mul, Nat.cast_ofNat]
     exact s1l (by norm_num) (pow_nonneg (s1n u) 32))), fun t => ?_⟩
 obtain ⟨i, v⟩ := ne_iff.1 t
 have f : 0 < ∑ j : Fin 5, u j ^ 32 := sum_pos' (fun _ _ => Even.pow_nonneg ⟨16, rfl⟩ _) ⟨i,
  s1v i, Even.pow_pos ⟨16, rfl⟩ v⟩
 have p : ContDiffAt ℝ ∞ (fun z : E 5 => ∑ j : Fin 5, z j ^ 32) u := (ContDiff.sum fun j (_ : j ∈
  Finset.univ) => (s1t ℝ ℝ j).pow 32).contDiffAt; have c := @sqrt_pos
 exact ((((p.sqrt f.ne').sqrt (c.2 f).ne').sqrt (c.2 (c.2 f)).ne').sqrt (c.2 (c.2 (c.2
  f))).ne').sqrt (c.2 (c.2 (c.2 (c.2 f)))).ne'
private noncomputable def dz (v : E 6) : ℝ :=
 let a := as (18 / 100) (24 / 100) (o v); let b := as (27 / 10) (28 / 10) (lf (Q v))
 (1 - a) * (8 / o v) + a * ((1 - b) * (27 / 10 / lf (Q v)) + b)
private lemma ll {v : E 6} (a : 28 / 10 ≤ ‖Q v‖) : dz v = 1 := by
 have : 28 / 10 ≤ ‖v‖ := a.trans ((s1q (s1n v)).2 fun i =>
  s1I v i.castSucc)
 have b : as (18 / 100) (24 / 100) (o v) = 1 := ag (by norm_num) (by linarith [ak v])
 have c : as (27 / 10) (28 / 10) (lf (Q v)) = 1 := ag (by norm_num) (a.trans (ij _).1)
 simp [dz, b, c]
private lemma k5 {v : E 6} (g : v ≠ 0) (l : |v 5| < 17 / 100) : ContDiffAt ℝ ∞ dz v := by
 have a := a9 g; have b := a8 g; rcases lt_or_ge (o v) (18 / 100) with k | m
 · exact (bh (s1b.div a b.ne') (a.continuousAt.eventually (s1z k)) fun w (h :
    o w < 18 / 100) => by
    change dz w = 8 / o w; rw [dz, aa (by norm_num) h.le]; ring)
 · have f : Q v ≠ 0 := fun j => by
    have i := (a7 v).trans (db v); rw [j, show J (0 : E 5) = 0 by simp [J]] at i
    nlinarith only [l, m, i, sq_abs (v 5), s1w (v 5)]
   have c := ((ij _).2.2 f).comp v bb.contDiffAt
   have d := (ad (18 / 100) (24 / 100)).contDiffAt.comp v a
   have e := (ad (27 / 10) (28 / 10)).contDiffAt.comp v c; exact ((s1b.sub d).mul
    (s1b.div a b.ne')).add (d.mul (((s1b.sub e).mul (s1b.div
    c ((norm_pos_iff.2 f).trans_le (ij _).1).ne')).add e))
private lemma jp {v : E 6} (t : Q v ≠ 0)
 (A : |v 5| < o (Q v) / 2) : 5 / 2 < ‖dz v • Q v‖ := by
 have j := norm_pos_iff.2 t; have k : 5 / 2 < 8 / o v * ‖Q v‖ := by
  have l := mul_self_le_mul_self (a6 _) (bo (Q v))
  rw [mul_mul_mul_comm, Real.mul_self_sqrt (by norm_num)] at l
  have m : 0 < o v := a8 fun h => t (funext fun i => by simp [Q, h])
  have hv2 : o v ^ 2 < (5 / 2 * ‖Q v‖) ^ 2 := by
   have x := (a7 v).trans (db v); have y : v 5 ^ 2 < J (Q v) / 4 := by
    rw [← sq_abs, ← a7]; nlinarith only [A, s1w (v 5), a6 (Q v)]
   have l' : J (Q v) ≤ 5 * ‖Q v‖ ^ 2 := by rw [← a7]; norm_num at l; linarith only [l]
   nlinarith only [x, y, l', j]
  rw [div_mul_eq_mul_div, lt_div_iff₀ m]; nlinarith only [hv2, j, m]
 set c := lf (Q v); set g := as (27 / 10) (28 / 10) c; have d : 0 < c := j.trans_le (ij _).1
 have e : 5 / 2 < 27 / 10 / c * ‖Q v‖ := by
  rw [div_mul_eq_mul_div, lt_div_iff₀ d]; linarith [(ij (Q v)).2.1]
 have n : 5 / 2 < ((1 - g) * (27 / 10 / c) + g) * ‖Q v‖ := (le_or_gt c (27 / 10)).elim (fun h => by
   simpa [g, aa (by norm_num : (27 / 10 : ℝ) < 28 / 10) h] using e) fun h =>
   e.trans_le (s1l (by
    have f : 0 ≤ g := am _ _ _; have z := (div_le_one d).2 h.le; nlinarith only [f, z]) j.le)
 have p : ∀ {s a b : ℝ}, 0 ≤ s → s ≤ 1 → 5 / 2 < a → 5 / 2 < b → 5 / 2 < (1 - s) * a + s * b :=
  fun f r u w => by
   rcases f.eq_or_lt with rfl | h; exacts [by
    simpa using u, by
     linarith [mul_pos h (sub_pos.2 w), s1p (s1W.2 r) (s1W.2 u.le)]]
 have q : 5 / 2 < dz v * ‖Q v‖ := by
  simpa [dz, add_mul, mul_assoc] using p (am _ _ _) (aj _ _ _) k n
 rw [s1U, s1o, s1e (pos_of_mul_pos_left (by linarith) j.le)]; exact q
private noncomputable def stdHole (v : E 6) : E 5 × E 5 × ℝ := if fs (Q v) = 0 then (Q v, 0, 0) else
 j8 (if 0 ≤ v 5 then 1 else -1) ((1 + (1 - as (1 / 4) (9 / 16) (v 5 ^ 2 / fs (Q v) ^ 2)) * (dz v -
 1)) • Q v)
private lemma ld {v : E 6} {s : ℝ} (c : s = 1 ∨ s = -1)
 (g : (3 / 4 : ℝ) * fs (Q v) < s * v 5) : stdHole v = j8 s (Q v) := by
 have e : 0 < s * v 5 := (s1p (by norm_num) (el _).1).trans_lt g
 have a : (if 0 ≤ v 5 then (1 : ℝ) else -1) = s := by
  rcases c with rfl | rfl <;> [rw [if_pos (by linarith)]; rw [if_neg (by linarith)]]
 dsimp only [stdHole]; rw [a]; split_ifs with d
 · have b : 5 / 2 < ‖Q v‖ := not_le.1 fun l => ((el _).2.2.1 (by linarith)).ne' d
   simp [j8, be b.le, ef b]
 · have f := s17 (el _).1 (Ne.symm d)
   have h : s ^ 2 = 1 := by rcases c with rfl | rfl <;> norm_num
   rw [ag (by norm_num) ((s1R (sq_pos_of_pos f)).2 (by nlinarith only [g, f, h]))]; simp
private lemma km {v : E 6} (b : 28 / 10 ≤ ‖Q v‖) : stdHole v = (Q v, 0, 0) := by
 have a : (5 / 2 : ℝ) < ‖Q v‖ := by linarith
 dsimp only [stdHole]; split_ifs <;> simp [j8, ll b, be a.le, ef a]
private lemma gr {v : E 6} (y : v ≠ 0) : ContDiffAt ℝ 2 stdHole v ∧ IsContactMapAt stdHole v := by
 have n : ContDiffAt ℝ 2 Q v := bb.contDiffAt.of_le w1l
 rcases lt_or_ge (28 / 10 : ℝ) ‖Q v‖ with D | H
 · exact bj (s1f ((q1d.comp bb.continuous).continuousAt.eventually
    (s1y D))
    fun _ (h : _ < _) => km h.le) (n.prodMk s1b) fun _ => by simp
 have j : ∀ s : ℝ, s = 1 ∨ s = -1 → (3 / 4 : ℝ) * fs (Q v) < s * v 5 → _ := fun s A h => bj
  (s1f (((s1c.mul (s1g 5)).sub (s1c.mul
  (jz.continuous.comp bb.continuous))).continuousAt.eventually (s1y (sub_pos.2 h))) fun _
  hq => ld A (sub_pos.1 hq)) ((f9 s).1.contDiffAt.comp v n) (dl ((f9 s).1.differentiable w12
  _) (bb.differentiable w1t v) ((f9 s).2 _)); by_cases F : (3 / 4 : ℝ) * fs (Q v) < v 5
 · exact j 1 (inl rfl) (by simpa)
 by_cases G : (3 / 4 : ℝ) * fs (Q v) < -v 5
 · exact j (-1) (inr rfl) (by simpa)
 have k : 0 < fs (Q v) := (el _).2.2.1 (by linarith); have l := jz.contDiffAt.comp v bb.contDiffAt
 let b (q : E 6) := (1 + (1 - as (1 / 4) (9 / 16) (q 5 ^ 2 / fs (Q q) ^ 2)) * (dz q - 1)) • Q q
 have m : ContDiffAt ℝ 2 b v := ((s1b.add ((s1b.sub ((ad _
  _).contDiffAt.comp v (((s1t ℝ ℝ 5).pow 2).contDiffAt.div (l.pow 2) (sq_pos_of_pos
  k).ne'))).mul
  ((k5 y (abs_lt.2 ⟨by
   linarith [(el (Q v)).2.1],
   by linarith [(el (Q v)).2.1]⟩)).sub s1b))).smul bb.contDiffAt).of_le w1l
 have a := l.continuousAt.eventually (q1h k.ne')
 have p : ∀ s, stdHole =ᶠ[𝓝 v] j8 s ∘ b → _ := fun s e => bj e ((f9 s).1.contDiffAt.comp v m) (dl
  ((f9 s).1.differentiable w12 _) (m.differentiableAt (by simp)) ((f9 s).2 _))
 rcases lt_trichotomy (v 5) 0 with u | w | i
 · refine p (-1) ?_
   filter_upwards [a, (s1g 5).continuousAt.eventually (s1z u)] with q d f
   have d' : fs (Q q) ≠ 0 := d; have f' : q 5 < 0 := f
   dsimp [stdHole, b]; rw [if_neg d', if_neg (not_le.2 f')]
 · have r : Q v ≠ 0 := fun B => y (funext (lastCases w (congrFun B)))
   refine bj ?_ (m.prodMk (s1b (c := ((0 : E 5), (0 : ℝ))))) fun _ => by simp
   have c1 : ContinuousAt (fun q : E 6 => fs (Q q) / 2 - |q 5|) v := (l.continuousAt.div_const
    2).sub (s18.continuousAt.comp (s1g 5).continuousAt)
   have c2 : ContinuousAt (fun q : E 6 => o (Q q) / 2 - |q 5|) v := (((a9 r).continuousAt.comp
    bb.continuous.continuousAt).div_const 2).sub (s18.continuousAt.comp (s1g
    5).continuousAt)
   filter_upwards [a, c1.eventually (s1y (show (0 : ℝ) < fs (Q v) / 2 - |v 5| by
    simp [w, k])), c2.eventually (s1y (show (0 : ℝ) < o (Q v) / 2 - |v 5| by
     simp [w, a8 r])), bb.continuous.continuousAt.eventually (q1h r)] with q g d f x
   have g' : fs (Q q) ≠ 0 := g
   have t : as (1 / 4) (9 / 16) (q 5 ^ 2 / fs (Q q) ^ 2) = 0 := aa (by norm_num) ((s1x
    (sq_pos_of_pos (s17 (el _).1 g'.symm))).2 (by
    have hd : 0 < fs (Q q) / 2 - |q 5| := d; nlinarith only [hd, sq_abs (q 5), s1w (q 5)]))
   have i : 5 / 2 < ‖b q‖ := by
    have z : b q = dz q • Q q := by dsimp only [b]; rw [t]; simp
    rw [z]; exact jp x (sub_pos.1 (show (0 : ℝ) < o (Q q) / 2 - |q 5| from f))
   dsimp only [stdHole]; rw [if_neg g']; change j8 _ (b q) = (b q, 0, 0); simp [j8, be i.le, ef i]
 · refine p 1 ?_
   filter_upwards [a, (s1g 5).continuousAt.eventually (s1y i)] with q d f
   have d' : fs (Q q) ≠ 0 := d; have f' : 0 < q 5 := f
   dsimp [stdHole, b]; rw [if_neg d', if_pos f'.le]
private noncomputable def ci {N : ℕ} (b : ℝ) (a : Fin N → E 5) (c : Fin N → ℝ) (m : ℕ) (x : E 5) : ℝ
 := -spline5 x + 2 * ∑ l : Fin N, if l.1 < m then c l * spline5 (b⁻¹ • (x - a l)) else 0
private noncomputable def gz {N : ℕ} (ε lam : ℝ) (a : Fin N → E 5) (b : Fin N → ℝ) (l : Fin N) (x :
 E 5) : ℝ := -en ε x + (2 * ∑ j : Fin N, if j.1 < l.1 then b j * en ε (lam⁻¹ • (x - a j)) else 0) +
 b l * en ε (lam⁻¹ • (x - a l))
private noncomputable def ba {N : ℕ} (b : ℝ) (a : Fin N → E 5) (c : Fin N → ℝ) (l : Fin N) (x : E 5)
 : ℝ := gz 0 b a c l x
private lemma i7 {N : ℕ} (b : ℝ) (a : Fin N → E 5) (c : Fin N → ℝ) (m : ℕ) : ContDiff ℝ 3 (ci b a c
 m) :=
 e6.neg.add (s1d.mul (ContDiff.sum fun _ _ => by
  split_ifs <;>
   [exact s1d.mul (e6.comp ((s1u.sub s1d).const_smul _));
    exact s1d]))
private lemma mg {N : ℕ} {n : WithTop ℕ∞} {e : E 5 → ℝ} (h : ContDiff ℝ n e) (d : ℝ) (a : Fin N → E
 5) (f : Fin N → ℝ) (l : Fin N) : ContDiff ℝ n (fun x => -e x + (2 * ∑ j : Fin N, if j.1 < l.1 then
 f j * e (d⁻¹ • (x - a j)) else 0) + f l * e (d⁻¹ • (x - a l))) :=
 have t : ∀ (c : ℝ) (b : E 5), ContDiff ℝ n (fun x => c * e (d⁻¹ • (x - b))) := fun _ _ =>
  s1d.mul (h.comp ((s1u.sub s1d).const_smul d⁻¹))
 (h.neg.add (s1d.mul (ContDiff.sum fun j _ => by
  by_cases g : j.1 < l.1
  · rw [show (fun x => if j.1 < l.1 then f j * e (d⁻¹ • (x - a j)) else 0) = fun x => f j * e (d⁻¹ •
     (x - a j)) from funext fun _ => if_pos g]; exact t (f j) (a j)
  · rw [show (fun x => if j.1 < l.1 then f j * e (d⁻¹ • (x - a j)) else 0) = fun _ => (0 : ℝ) from
     funext fun _ => if_neg g]; exact s1d))).add (t (f l) (a l))
private lemma cd {N : ℕ} (b : ℝ) (a : Fin N → E 5) (c : Fin N → ℝ) (l : Fin N) : ContDiff ℝ 3 (ba b
 a c l) := mg e6 b a c l
private lemma jo {N : ℕ} (c : ℝ) (a : Fin N → E 5) (f : Fin N → ℝ) (l : Fin N) :
 Continuous (fun p : ℝ × E 5 => gz p.1 c a f l p.2) := by
 have e : ∀ (d : ℝ → E 5 → ℝ), Continuous (fun p : ℝ × E 5 => d p.1 p.2) → Continuous (fun p : ℝ × E
  5 => -d p.1 p.2 + (2 * ∑ j : Fin N, if j.1 < l.1 then f j * d p.1 (c⁻¹ • (p.2 - a j)) else 0) + f
  l * d p.1 (c⁻¹ • (p.2 - a l))) := fun d i =>
  let g (b : E 5) : Continuous (fun p : ℝ × E 5 => d p.1 (c⁻¹ • (p.2 - b))) := i.comp
   (continuous_fst.prodMk ((continuous_snd.sub s1c).const_smul c⁻¹))
  (i.neg.add (s1c.mul (continuous_finsetSum _ fun j _ => by
   by_cases h : j.1 < l.1 <;> simp only [h, ↓reduceIte]
   exacts [s1c.mul (g _), s1c]))).add (s1c.mul (g _))
 exact e en jw
private lemma k7 {N : ℕ} (b : ℝ) (a : Fin N → E 5) (c : Fin N → ℝ) (l : Fin N) (x : E 5) : ba b a c
 l x - c l * spline5 (b⁻¹ • (x - a l)) = ci b a c l.1 x ∧
 ba b a c l x + c l * spline5 (b⁻¹ • (x - a l)) = ci b a c (l.1 + 1) x := by
 refine ⟨by unfold ba gz ci spline5; ring, ?_⟩; unfold ba gz ci spline5
 have : ∀ j : Fin N, (if j.1 < l.1 + 1 then c j * en 0 (b⁻¹ • (x - a j)) else 0) = (if j.1 < l.1
  then c j * en 0 (b⁻¹ • (x - a j)) else 0) +
  if j = l then c j * en 0 (b⁻¹ • (x - a j)) else 0 := fun j => by
  by_cases h : j = l
  · subst h; simp
  · have := mt Fin.ext h; split_ifs <;> simp_all <;> omega
 simp_rw [this, q1c, sum_ite_eq', if_pos (s1v l)]; ring
private noncomputable def aq {N : ℕ} (a : Fin N → E 5) (l : Fin N) : E 6 := snoc (a l) ((l : ℝ) + 1
 / 2)
private noncomputable def stackLift {N : ℕ} (b : ℝ) (a : Fin N → E 5) (c : Fin N → ℝ) (v : E 6) : E
 5 × E 5 × ℝ := if h0 : v 5 ≤ 0 then kh (ci b a c 0) (Q v) else if hN : (N : ℝ) ≤ v 5 then kh (ci b
 a c N) (Q v) else let l : Fin N := ⟨⌊v 5⌋.toNat, by
   have := Int.floor_nonneg.2 (not_le.1 h0).le; have := Int.floor_lt.2 (not_le.1 hN); omega⟩
  jetGauge (a l) b (c l) (ba b a c l) (stdHole (b⁻¹ • (v - aq a l)))
private lemma ib {N : ℕ} (b : ℝ) (a : Fin N → E 5) (c : Fin N → ℝ) (l : Fin N) {v : E 6} (h : 0 < v
 5) (f : (l : ℝ) ≤ v 5) (d : v 5 < (l : ℝ) + 1) :
 stackLift b a c v = jetGauge (a l) b (c l) (ba b a c l) (stdHole (b⁻¹ • (v - aq a l))) := by
 have g : ¬(N : ℝ) ≤ v 5 := not_le.2 (d.trans_le (by exact_mod_cast l.2))
 have e : ⌊v 5⌋.toNat = l.1 := by
  rw [Int.floor_eq_iff.2 ⟨by exact_mod_cast f, by exact_mod_cast d⟩, Int.toNat_natCast]
 dsimp only [stackLift]; rw [dif_neg h.not_ge, dif_neg g]
 exact congrArg (fun j : Fin N => jetGauge (a j) b (c j) (ba b a c j) (stdHole (b⁻¹ • (v - aq a
  j)))) (Fin.ext e)
private lemma m0 (a : E 5) {b : ℝ} (c : b ≠ 0) (e : ℝ) {g : E 5 → ℝ} (f : Differentiable ℝ g) (s :
 ℝ) (u : E 5) :
 jetGauge a b e g (j8 s u) = kh (fun x => g x + s * e * spline5 (b⁻¹ • (x - a))) (a + b • u) := by
 have d : b⁻¹ • (a + b • u - a) = u := by rw [s1j, s12 c]
 have d' : b⁻¹ • (b • u) = u := s12 c u
 refine Prod.ext rfl (Prod.ext (funext fun i => ?_) (by simp [jetGauge, j8, kh, d']; ring))
 simp only [jetGauge, j8, kh, s1B, s1i, smul_eq_mul]
 rw [iv a b (s * e) (f (a + b • u)) (e6.differentiable w13 _) i, d]; field_simp [c]; ring
private lemma ku {N : ℕ} {b : ℝ} (f : 0 < b) (k : b ≤ 1 / 2) (a : Fin N → E 5) (c : Fin N → ℝ) (m :
 ℕ) (F : m ≤ N) {v : E 6}
 (u : |v 5 - m| < 1 / 4) : stackLift b a c v = kh (ci b a c m) (Q v) := by
 have n : ∀ l, a l + b • Q (b⁻¹ • (v - aq a l)) = Q v := fun l =>
  funext fun i => by simp [Q, aq, mul_inv_cancel_left₀ f.ne']
 have r : ∀ l, (b⁻¹ • (v - aq a l)) 5 = b⁻¹ * (v 5 - (l + 1 / 2)) := fun l => by
  simp only [s1i, s1m, smul_eq_mul, aq, show (5 : Fin 6) = last 5 from rfl,
   s1h]
 have j : ∀ (l : Fin N) (s : ℝ), s = 1 ∨ s = -1 → 1 / 4 ≤ s * (v 5 - (l + 1 / 2)) → 0 < v 5 → (l :
  ℝ) ≤ v 5 → v 5 < l + 1 → (∀ x, ba b a c l x + s * c l * spline5 (b⁻¹ • (x - a l)) = ci b a c m x)
  → stackLift b a c v = kh (ci b a c m) (Q v) :=
  fun l s w G y q z A => by
   have : 1 / 2 ≤ b⁻¹ * (s * (v 5 - (l + 1 / 2))) := by
    rw [← one_div, one_div_mul_eq_div]; exact (div_le_div_iff₀ two_pos f).2 (by linarith)
   rw [ib b a c l y q z, ld w (by rw [r]; linarith [(el (Q (b⁻¹ • (v - aq a l)))).2.1]), m0 (a l)
    f.ne' (c l) ((cd b a c l).differentiable w13), n, funext A]
 obtain ⟨q, H⟩ := abs_lt.1 u; rcases lt_or_ge (v 5) m with p | g
 · rcases eq_or_ne m 0 with rfl | d
   · simp [stackLift, show v 5 ≤ 0 by simpa using p.le]
   · have D : ((m - 1 : ℕ) : ℝ) = (m : ℝ) - 1 := by
      rw [Nat.cast_sub (show 1 ≤ m by omega), Nat.cast_one]
     have t : (1 : ℝ) ≤ m := mod_cast (show 1 ≤ m by omega)
     exact j ⟨m - 1, by omega⟩ 1 (inl rfl) (by dsimp; linarith) (by linarith) (by dsimp; linarith)
      (by dsimp; linarith) fun x => by
       simpa [show m - 1 + 1 = m by omega] using (k7 b a c ⟨m - 1, by omega⟩ x).2
 · by_cases d : m = 0 ∧ v 5 = 0
   · simp [stackLift, d.1, d.2]
   · rcases eq_or_ne m N with rfl | B
     · simp [stackLift, show ¬v 5 ≤ 0 by
        intro h; exact d ⟨Nat.eq_zero_of_le_zero (by
         exact_mod_cast (show (m : ℝ) ≤ (0 : ℕ) by push_cast; linarith)), by linarith⟩, g]
     · exact j ⟨m, by omega⟩ (-1) (inr rfl) (by dsimp; linarith) (s17 (le_trans
        (s1N m) g) fun e => d ⟨Nat.eq_zero_of_le_zero (by
        exact_mod_cast (show (m : ℝ) ≤ (0 : ℕ) by push_cast; linarith)), e.symm⟩)
        g (by dsimp; linarith) fun x => by simpa [sub_eq_add_neg] using (k7 b a c ⟨m, by omega⟩ x).1
private lemma gh {N : ℕ} {c : ℝ} (d : 0 < c) (f : c ≤ 1 / 2) (a : Fin N → E 5) (g : Fin N → ℝ) {v :
 E 6} (z : ∀ l, v ≠ aq a l) :
 ContDiffAt ℝ 2 (stackLift c a g) v ∧ IsContactMapAt (stackLift c a g) v := by
 have i : ∀ m, stackLift c a g =ᶠ[𝓝 v] kh (ci c a g m) ∘ Q → _ := fun m e => bj e ((j6 (i7 c a g
  m)).contDiffAt.comp v (bb.contDiffAt.of_le w1l)) (dl ((j6 (i7 c a g
  m)).differentiable w12 _) (bb.differentiable w1t v) k6)
 rcases lt_or_ge (v 5) 0 with A | p
 · exact i 0 (s1f ((s1g 5).continuousAt.eventually (s1z A))
    fun w (h : w 5 < 0) => by dsimp [stackLift]; rw [dif_pos h.le])
 rcases lt_or_ge (N : ℝ) (v 5) with B | u
 · exact i N (s1f ((s1g 5).continuousAt.eventually (s1y B))
    fun _ (h : (N : ℝ) < _) => by simp [stackLift, ((s1N N).trans_lt h).not_ge, h.le])
 by_cases r : ∃ m ≤ N, v 5 = m
 · obtain ⟨m, D, F⟩ := r
   exact i m (s1f ((s18.comp ((s1g 5).sub
    s1c)).continuousAt.eventually (s1z (by simp [F] : |v 5 - m| < 1 / 4))) fun
    _ => ku d f a g m D)
 · have s : v 5 < N := s17 u fun e => r ⟨N, le_rfl, e⟩
   let l : Fin N := ⟨⌊v 5⌋.toNat, by have := Int.floor_nonneg.2 p; have := Int.floor_lt.2 s; omega⟩
   have y : (l : ℝ) = ⌊v 5⌋ := mod_cast Int.toNat_of_nonneg (Int.floor_nonneg.2 p)
   have t : (l : ℝ) < v 5 := s17 (y ▸ Int.floor_le _) fun e => r ⟨l.1, l.2.le, e.symm⟩
   let n (q : E 6) := c⁻¹ • (q - aq a l)
   have j : ContDiff ℝ 2 n := (s1u.sub s1d).const_smul _; obtain ⟨k, x⟩ := gr (v
    := n v) fun h => z l (sub_eq_zero.1 ((smul_eq_zero.1 h).resolve_left (inv_ne_zero d.ne')))
   exact bj (by
    filter_upwards [(s1g 5).continuousAt.eventually (s1y t), (s1g
     5).continuousAt.eventually (s1z (y ▸ Int.lt_floor_add_one (v 5)))] with _ a b
    exact ib c _ _ l ((s1N l.1).trans_lt a) a.le b)
    ((gp _ _ _ (cd c a g l)).contDiffAt.comp v (k.comp v j.contDiffAt))
    (gg _ d.ne' _ ((cd c a g l).differentiable w13) ((k.comp v j.contDiffAt).differentiableAt
     (by simp)) (dl (k.differentiableAt (by simp)) (j.differentiable (by simp) v) x))
private lemma lj {N : ℕ} {b : ℝ} (c : 0 < b) (e : b ≤ 1 / 2) (a : Fin N → E 5) (f : Fin N → ℝ) (l :
 Fin N) {v : E 6} (_hne : v ≠ aq a l) (s : o (v - aq a l) ≤ b / 10) :
 stackLift b a f v = jetGauge (a l) b (f l) (ba b a f l) (pillowLift (v - aq a l)) := by
 have p : -(1 / 20 : ℝ) ≤ v 5 - ((l : ℝ) + 1 / 2) ∧ v 5 - ((l : ℝ) + 1 / 2) ≤ 1 / 20 := abs_le.1 (by
  have h : |(v - aq a l) (last 5)| ≤ 1 / 20 := (bq (v - aq a l) (last 5)).trans (s.trans (by
   linarith))
  rwa [s1m, aq, s1h] at h)
 have q : (0 : ℝ) ≤ l := s1N l.1; set w := b⁻¹ • (v - aq a l); have g : o w ≤ 1 / 10 := by
  rw [a5, s1e (inv_pos.2 c), inv_mul_eq_div, s1x c]; linarith
 have j : fs (Q w) = 1 / 5 := (el _).2.2.2 ((s1q (by norm_num)).2 fun i =>
  (s1o _).trans_le ((bq w i.castSucc).trans (by linarith)))
 have r : |w 5| ≤ 1 / 10 := (bq w 5).trans g
 have k : as (18 / 100) (24 / 100) (o w) = 0 := aa (by norm_num) (by linarith)
 have m : as (1 / 4) (9 / 16) (w 5 ^ 2 / (1 / 5 : ℝ) ^ 2) = 0 := aa (by norm_num) ((s1x (by
  norm_num)).2 (by nlinarith only [r, sq_abs (w 5), s1w (w 5)]))
 have d : dz w = 8 / o w := by simp [dz, k]
 rw [ib b a f l (by linarith) (by linarith) (by linarith), ← jt (inv_pos.2 c) (v - aq a l)]
 congr 1; change stdHole w = pillowLift w
 dsimp only [stdHole, pillowLift]; rw [j, if_neg (by norm_num : (1 / 5 : ℝ) ≠ 0), m, d]
 have n : (1 + (1 - (0 : ℝ)) * (8 / o w - 1)) • Q w = (8 / o w) • Q w := by congr 1; ring
 rw [n]
private noncomputable def c5 (N : ℕ) (v : E 6) : E 6 := snoc ((8 / o v) • Q v) ((N : ℝ) / 2 + 2 * N
 * (v 5 / o v))
private lemma k2 {N : ℕ} (D : 1 ≤ N) {b : ℝ} (j : 0 < b) (r : b ≤ 1 / 2) (a : Fin N → E 5) (q : Fin
 N → ℝ) (L : ∀ l, ‖a l‖ ≤ (5 / 2 : ℝ) * (1 - b)) (s : ∀ x, spline5 x = ∑ l, q l * spline5 (b⁻¹ • (x
 - a l))) {v : E 6} (F : v ≠ 0) :
 stackLift b a q (c5 N v) = pillowLift v := by
 have w := a8 F; have G : (0 : ℝ) < N := cast_pos.2 D; set x := (8 / o v) • Q v
 have d : Q (c5 N v) = x := funext fun i => by simp [Q, c5, x]
 have z : c5 N v 5 = (N : ℝ) / 2 + 2 * N * (v 5 / o v) := s1h _ _
 rcases le_or_gt (o v / 2) (v 5) with S | M
 · have H : (1 / 2 : ℝ) ≤ v 5 / o v := (s1R w).2 (by linarith)
   have : (N : ℝ) ≤ c5 N v 5 := by rw [z]; nlinarith only [G, H]
   simp [stackLift, show ¬c5 N v 5 ≤ 0 by
    linarith, this, d, x, pillowLift, j8, kh,
    show ci b a q N = spline5 from funext fun y => by simp [ci, ← s y]; ring,
    show 0 ≤ v 5 by linarith]
 rcases le_or_gt (v 5) (-(o v / 2)) with T | P
 · have H : v 5 / o v ≤ -1 / 2 := (s1x w).2 (by linarith)
   have : c5 N v 5 ≤ 0 := by rw [z]; nlinarith only [G, H]
   have u : ci b a q 0 = -spline5 := funext fun _ => by simp [ci]
   simp [stackLift, this, d, x, pillowLift, j8, kh, u, show ¬0 ≤ v 5 by
    linarith,
    show f5 (-spline5) x = -f5 spline5 x from funext fun _ => by simp [f5, fderiv_neg]]
 have e : 3 < ‖x‖ := g3 F (abs_lt.2 ⟨by linarith, by linarith⟩)
 have p : ∀ l y, 3 ≤ ‖y‖ → 28 / 10 < ‖b⁻¹ • (y - a l)‖ := fun l y t => by
  rw [s1U, s1o, s1e (inv_pos.2 j), inv_mul_eq_div, lt_div_iff₀ j]
  linarith [L l, norm_sub_norm_le y (a l)]
 have c : ∀ m y, 3 ≤ ‖y‖ → ci b a q m y = 0 := fun m y t => by
  have A : ∀ l, spline5 (b⁻¹ • (y - a l)) = 0 := fun l => be (by linarith [p l y t])
  simp [ci, be (show (5 / 2 : ℝ) ≤ ‖y‖ by linarith), A]
 have k : ∀ l y, 3 ≤ ‖y‖ → ba b a q l y = 0 := fun l y t => by
  have := (k7 b a q l y).1
  rw [be (show (5 / 2 : ℝ) ≤ _ by linarith [p l y t]), mul_zero, sub_zero, c _ _ t] at this
  exact this
 have g : ∀ {f : E 5 → ℝ}, (∀ y, 3 ≤ ‖y‖ → f y = 0) → f5 f x = 0 := fun {f} R => funext fun _ => by
  have I : f =ᶠ[𝓝 x] 0 := s1f (q1d.continuousAt.eventually (s1y
   e)) fun _ (h : 3 < _) => R _ h.le; simp [f5, I.fderiv_eq]
 have n : (5 / 2 : ℝ) < ‖x‖ := by linarith
 rw [show pillowLift v = (x, 0, 0) by simp [pillowLift, j8, x, be n.le, ef n]]
 dsimp only [stackLift]; split_ifs with A D
 · simp [kh, d, c _ _ e.le, g (c 0)]
 · simp [kh, d, c _ _ e.le, g (c N)]
 · set l : Fin N := ⟨⌊c5 N v 5⌋.toNat, _⟩; have B : Q (b⁻¹ • (c5 N v - aq a l)) = b⁻¹ • (x - a l) :=
    funext fun i => by simp [Q, aq, show c5 N v i.castSucc = x i from congrFun d i]
   rw [km (B ▸ (p l x e.le).le), B]; simp [jetGauge, smul_inv_smul₀ j.ne', k l x e.le, g (k l)]
private lemma ee {k m : ℕ} (G : E k → E m) (S : Set (E k)) (h : ∀ x ∈ S, ∃ a ∈ 𝓝 x, volume (G '' (S
 ∩ a)) = 0) :
 volume (G '' S) = 0 := by
 choose a i j using fun x : S => h x.1 x.2
 choose c l n p using fun x : S => mem_nhds_iff.1 (i x)
 obtain ⟨T, d, b⟩ := TopologicalSpace.isOpen_iUnion_countable c n
 refine s1Y (t := ⋃ x ∈ T, G '' (S ∩ a x)) (fun _ ⟨z, hz, e⟩ => ?_)
  ((measure_biUnion_null_iff d).2 fun x _ => j x)
 have q : z ∈ ⋃ x : S, c x := mem_iUnion.2 ⟨⟨z, hz⟩, p ⟨z, hz⟩⟩
 rw [← b] at q; obtain ⟨x, f, g⟩ := mem_iUnion₂.1 q; exact mem_iUnion₂.2 ⟨x, f, z, ⟨hz, l x g⟩, e⟩
private lemma dr {k : ℕ} {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] {U s : Set (E k)} (e :
 IsOpen U) (c : s ⊆ U) (f : Convex ℝ s) {C : ℝ} (q : 0 ≤ C) : ∀ (r : ℕ) (g : E k → F), ContDiffOn ℝ
 ∞ g U → (∀ y ∈ s, ‖iteratedFDeriv ℝ (r + 1) g y‖ ≤ C) → ∀ {x y}, x ∈ s → y ∈ s → (∀ j, 1 ≤ j → j ≤
 r → iteratedFDeriv ℝ j g x = 0) → ‖g y - g x‖ ≤ C * ‖y - x‖ ^ (r + 1)
 | 0, g, hg, d, _, _, hx, hy, _ => by
    simpa using f.norm_image_sub_le_of_norm_fderiv_le (fun _ h => (ar hg (e.mem_nhds (c h)))) (fun z
     h => by simpa [q1p] using d z h) hx hy
 | r + 1, g, hg, d, x, y, hx, hy, hz0 => by
    have l : fderiv ℝ g x = 0 := by
     rw [← norm_eq_zero, ← q1p, hz0 1 le_rfl (by omega), norm_zero]
    refine ((convex_segment x y).norm_image_sub_le_of_norm_fderiv_le (fun _ h => (ar hg (e.mem_nhds
     (c (f.segment_subset hx hy h)))))
     (fun z t => by
      have m := dr e c f q r (fderiv ℝ g) (hg.fderiv_of_isOpen e w1l) (fun w h =>
       (norm_iteratedFDeriv_fderiv).trans_le (d w h))
       hx (f.segment_subset hx hy t) fun j m u => by
        rw [← norm_eq_zero, norm_iteratedFDeriv_fderiv, hz0 (j + 1) (by omega) (by omega),
         norm_zero]
      rcases t with ⟨a, b, v, d', p, rfl⟩; rw [l, sub_zero] at m
      have n : ‖a • x + b • y - x‖ ≤ ‖y - x‖ := by
       rw [show a • x + b • y - x = b • (y - x) from funext fun i => by
        simp only [s1m, s1B, s1i, smul_eq_mul]
        rw [show a = 1 - b by linarith [p]]; ring,
        s1U, s1o, s1r d']
       exact s1C (s1n _) (by linarith)
      exact m.trans (s1a (s14 (s1n _) n _) q))
     (left_mem_segment ℝ x y) (right_mem_segment ℝ x y)).trans_eq (by simp [pow_succ]; ring)
private lemma fe (m : ℕ) (c : E m) {r : ℝ} (a : 0 ≤ r) :
 volume (closedBall c r) = ofReal ((2 * r) ^ m) := by
 rw [show closedBall c r = Set.pi univ fun i => Icc (c i - r) (c i + r) from Set.ext fun z => by
   simp only [mem_closedBall, dist_pi_le_iff a, dist_eq, abs_le, Set.mem_pi, mem_univ, mem_Icc,
    forall_true_left]
   exact forall_congr' fun i => ⟨fun h => ⟨by linarith [h.2], by linarith [h.1]⟩, fun h => ⟨by
    linarith [h.2], by linarith [h.1]⟩⟩,
  volume_pi, Measure.pi_pi]
 simp [volume_Icc, add_sub_sub_cancel, ← two_mul, ENNReal.ofReal_pow (s1p zero_le_two a)]
private lemma k4 {k m : ℕ} (hm : 1 ≤ m) {U : Set (E k)} (v : IsOpen U) {G : E k → E m} (L :
 ContDiffOn ℝ ∞ G U) :
 volume (G '' {x ∈ U | ∀ j, 1 ≤ j → j ≤ k → iteratedFDeriv ℝ j G x = 0}) = 0 := by
 set S := {x ∈ U | ∀ j, 1 ≤ j → j ≤ k → iteratedFDeriv ℝ j G x = 0}; refine ee G S fun x0 w => ?_
 obtain ⟨R, P, B⟩ := isOpen_iff.1 v x0 w.1
 set r := R / 2; have s : 0 < r := half_pos P; set a := closedBall x0 r
 have l : a ⊆ U := fun _ h => B (mem_ball.2 ((mem_closedBall.1 h).trans_lt (half_lt_self P)))
 obtain ⟨M, hM⟩ := (s1P x0 r).exists_bound_of_continuousOn fun y hy =>
  (((L.contDiffAt (v.mem_nhds (l hy))).iteratedFDeriv_right (m := (0 : ℕ∞)) (i := k + 1) (by
  norm_cast; exact le_top)).continuousAt.norm).continuousWithinAt
 set C := max M 0; have I : 0 ≤ C := s1H _ _
 refine ⟨a, closedBall_mem_nhds x0 s, le_antisymm (ENNReal.le_of_forall_pos_le_add fun ε hep _ =>
  ?_) bot_le⟩; set b : ℝ := (2 * C * (2 * r) ^ (k + 1)) ^ m
 obtain ⟨N, hN⟩ := exists_nat_gt (b / (ε : ℝ))
 set n := N + 1; have d : (0 : ℝ) < n := cast_pos.2 N.succ_pos; have T : 0 < r / n := div_pos s d
 let f (α : Fin k → Fin n) (i : Fin k) : ℝ := x0 i - r + (2 * (α i : ℝ) + 1) * (r / n)
 let c (α : Fin k → Fin n) := closedBall (f α) (r / n)
 have p : S ∩ a ⊆ ⋃ α : Fin k → Fin n, S ∩ (a ∩ c α) := fun y ⟨hyS, e⟩ => by
  refine mem_iUnion.2 ⟨fun i => ⟨min ⌊(y i - (x0 i - r)) / (2 * (r / n))⌋₊ N, Nat.lt_succ_of_le
   (Nat.min_le_right _ _)⟩, hyS, e, mem_closedBall.2 ((dist_pi_le_iff T.le).2 fun i => ?_)⟩
  have hi := abs_le.1 ((dist_pi_le_iff s.le).1 (mem_closedBall.1 e) i)
  set t := (y i - (x0 i - r)) / (2 * (r / n))
  have q : 0 ≤ t := q1i (by linarith) (by positivity); have X : t ≤ (N : ℝ) + 1 := by
   rw [show (N : ℝ) + 1 = (n : ℝ) by push_cast [n]; ring, s1x (by positivity)]
   have : n * (r / n) = r := mul_div_cancel₀ r d.ne'; linarith
  have h0 : y i - (x0 i - r) = t * (2 * (r / n)) := (q1j _ (by
   positivity : (0 : ℝ) < 2 * (r / n)).ne').symm; rw [dist_eq, abs_le]; dsimp only [f]
  by_cases g : ⌊t⌋₊ ≤ N
  · rw [min_eq_left g]
    have h1 := Nat.floor_le q; have h2 := (Nat.lt_floor_add_one t).le; exact ⟨by nlinarith only [h0,
      T, h1], by nlinarith only [h0, T, h2]⟩
  · have htN : (N : ℝ) + 1 ≤ t := (show (N : ℝ) + 1 ≤ ⌊t⌋₊ by
     exact_mod_cast (by omega : N + 1 ≤ ⌊t⌋₊)).trans (Nat.floor_le q)
    rw [min_eq_right (by omega : N ≤ ⌊t⌋₊)]
    exact ⟨by nlinarith only [h0, T, X, htN], by nlinarith only [h0, T, X, htN]⟩
 have u : ∀ α, volume (G '' (S ∩ (a ∩ c α))) ≤ ofReal (b / (n : ℝ) ^ (m * (k + 1))) :=
  fun α => (S ∩ (a ∩ c α)).eq_empty_or_nonempty.elim (fun h => by simp [h]) fun ⟨x, D, F, H⟩ => by
   refine (measure_mono (t := closedBall (G x) (C * (2 * r / n) ^ (k + 1))) fun _ hmem => by
     rcases hmem with ⟨y, ⟨_, e, A⟩, rfl⟩
     exact mem_closedBall.2 ((s1L _ _).trans_le
     ((dr v l (convex_closedBall x0 r) I k G L (fun z hz => (Real.le_norm_self _).trans ((hM z
      hz).trans (s1V _ _))) F e D.2).trans
      (s1a (s14 (s1n _) (by
       have := (dist_triangle y (f α) x).trans (add_le_add (mem_closedBall.1 A) ((dist_comm _
        _).trans_le (mem_closedBall.1 H)))
       rw [s1L] at this; linarith [show r / n + r / n = 2 * r / n by ring]) _) I)))).trans
        ?_
   rw [fe m _ (by positivity)]
   exact le_of_eq (congrArg ofReal (by
    dsimp [b]; rw [div_pow, mul_div_assoc', mul_div_assoc', div_pow, ← pow_mul]; ring))
 have g : volume (G '' (S ∩ a)) ≤ ofReal (b / n) := ((measure_mono (image_iUnion ▸ image_mono
  p)).trans ((measure_iUnion_fintype_le _ _).trans (sum_le_sum fun α _ => u α))).trans
   (by
    rw [sum_const, card_univ, Fintype.card_fun, card_fin, nsmul_eq_mul, ← ENNReal.ofReal_natCast, ←
     ENNReal.ofReal_mul (s1N _), Nat.cast_pow]
    refine ENNReal.ofReal_le_ofReal (by
     rw [mul_div_left_comm, div_eq_mul_inv b]
     refine s1a ((s1x (by positivity)).2 ?_) (by positivity)
     rw [inv_mul_eq_div, s1R d, ← pow_succ]
     exact pow_le_pow_right₀ (show (1 : ℝ) ≤ n by dsimp [n]; push_cast; linarith) (by
      simp only [card_fin]; rw [mul_comm]; exact Nat.le_mul_of_pos_right (k + 1) hm)))
 refine (g.trans (ENNReal.ofReal_le_of_le_toReal ?_)).trans le_add_self
 have h1 := (div_lt_iff₀ (NNReal.coe_pos.2 hep)).1 (hN.trans_le (show (N : ℝ) ≤ n by
  push_cast [n]; linarith)); simpa using (s1x d).2 (by linarith)
private lemma h6 {k : ℕ} {U : Set (E k)} (q : IsOpen U) {w : E k → ℝ} (B : ContDiffOn ℝ ∞ w U) {x0 :
 E k} (b : x0 ∈ U) (s : Fin k) (l : fderiv ℝ w x0 (single s 1) ≠ 0) : ∃ e : OpenPartialHomeomorph (E
 k) (E k), x0 ∈ e.source ∧ e.source ⊆ U ∧
  (∀ x ∈ e.source, e x s = w x) ∧ ContDiffOn ℝ ∞ e.symm e.target := by
 let c (x : E k) (j : Fin k) : ℝ := if j = s then w x else x j
 have d : ∀ x ∈ U, ContDiffAt ℝ ∞ c x := fun x D => contDiffAt_pi.2 fun j => by
  by_cases h : j = s; · (subst h; simpa [c] using B.contDiffAt (q.mem_nhds D))
  · simpa [c, h] using (s1t ℝ ℝ j).contDiffAt
 let a (x : E k) : E k →L[ℝ] E k := ContinuousLinearMap.pi fun j => if j = s then fderiv ℝ w x else
  proj j; have g : ∀ x ∈ U, HasFDerivAt c (a x) x := fun x D => hasFDerivAt_pi.2 fun j => by
  by_cases h : j = s; · (subst h; simpa [c, a] using (ar B (q.mem_nhds D)).hasFDerivAt)
  · simpa [c, a, h] using (s15 j x)
 have i : ∀ {x}, fderiv ℝ w x (single s 1) ≠ 0 →
  ∃ L : E k ≃L[ℝ] E k, (L : E k →L[ℝ] E k) = a x := fun {x} G => by
  have H : Injective (a x) := fun u v n => by
   have I : u - v = (u s - v s) • single s 1 := funext fun j => by
    by_cases t : j = s; · (subst t; simp)
    · simp [t, sub_eq_zero.2 (show u j = v j by simpa [a, t] using congrFun n j)]
   have f : fderiv ℝ w x (u - v) = 0 := by simpa [a, n] using congrFun ((a x).map_sub u v) s
   rw [I, map_smul, smul_eq_mul] at f
   exact sub_eq_zero.1 (by rw [I, (mul_eq_zero.1 f).resolve_right G, zero_smul])
  exact ⟨(LinearEquiv.ofBijective (a x).toLinearMap ⟨H, injective_iff_surjective.1
   H⟩).toContinuousLinearEquiv, rfl⟩
 obtain ⟨M, F⟩ := i l; have f : HasFDerivAt c (M : E k →L[ℝ] E k) x0 := F ▸ g x0 b
 have z : IsOpen {x ∈ U | fderiv ℝ w x (single s 1) ≠ 0} := ((B.fderiv_of_isOpen q (m := (0 : ℕ∞))
  (by simp)).continuousOn.clm_apply continuousOn_const).isOpen_inter_preimage q
  isOpen_compl_singleton
 let e := (ContDiffAt.toOpenPartialHomeomorph c (d x0 b) f w1t).restr {x ∈ U | fderiv ℝ w x
  (single s 1) ≠ 0}
 have p : ∀ x ∈ e.source, x ∈ U ∧ fderiv ℝ w x (single s 1) ≠ 0 := fun _ h => interior_subset (s :=
  {x ∈ U | fderiv ℝ w x (single s 1) ≠ 0}) h.2
 have A : (e : E k → E k) = c := (d x0 b).toOpenPartialHomeomorph_coe f w1t
 refine ⟨e, ⟨(d x0 b).mem_toOpenPartialHomeomorph_source f w1t, z.interior_eq.symm ▸ ⟨b, l⟩⟩,
  fun x h => (p x h).1, fun x _ => by simp [A, c], fun y r => ?_⟩
 obtain ⟨L, N⟩ := i (p _ (e.map_target r)).2
 exact (e.contDiffAt_symm r (A.symm ▸ N.symm ▸ g _ (p _ (e.map_target r)).1) (A.symm ▸ d _ (p _
  (e.map_target r)).1)).contDiffWithinAt
private theorem sard_smooth : ∀ (k : ℕ) {m : ℕ}, 1 ≤ m → ∀ {U : Set (E k)}, IsOpen U → ∀ {G : E k →
 E m}, ContDiffOn ℝ ∞ G U → volume (G '' {x ∈ U | ¬Surjective (fderiv ℝ G x)}) = 0
 | 0, m, hm, _, _, G, _ => measure_mono_null (t := closedBall (G 0) 0)
    (fun _ ⟨x, _, e⟩ => by simp [← e, Subsingleton.elim x 0])
    (by rw [fe m (G 0) le_rfl]; simp [zero_pow (show m ≠ 0 by omega)])
 | k + 1, m, hm, U, hU, G, hG => by
    let Cr := {x ∈ U | ¬Surjective (fderiv ℝ G x)}
    let D (i : ℕ) := {x ∈ U | ∀ j, 1 ≤ j → j ≤ i → iteratedFDeriv ℝ j G x = 0}
    have he : ∀ {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] {L : E (k + 1) →L[ℝ] F}, L ≠ 0 →
     ∃ s, L (single s 1) ≠ 0 := fun {F _ _ L} h => by_contra fun ha => h (ContinuousLinearMap.ext
     fun v => by
      rw [pi_eq_sum_univ' v, map_sum]; simp [map_smul, fun s => not_not.1 fun n => ha ⟨s, n⟩])
    have H : ∀ (s : Fin (k + 1)) (t : ℝ), ContDiff ℝ ∞ (fun z : E k => insertNth (α := fun _ : Fin
     (k + 1) => ℝ) s t z) :=
     fun s t => contDiff_pi.2 fun j => by
      by_cases I : j = s
      · subst I
        simpa only [insertNth_apply_same (α := fun _ : Fin (k + 1) => ℝ)] using (contDiff_const :
         ContDiff ℝ ∞ fun _ : E k => t)
      · obtain ⟨r, rfl⟩ := Fin.exists_succAbove_eq I
        simpa only [insertNth_apply_succAbove (α := fun _ : Fin (k + 1) => ℝ)] using contDiff_apply
         ℝ ℝ r
    have b1 : ∀ i, 1 ≤ i → i ≤ k → volume (G '' (Cr ∩ (D i \ D (i + 1)))) = 0 := fun i hi1 _ =>
     ee G _ fun x0 ⟨_, hxC, hxn⟩ => by
      have b2 : fderiv ℝ (iteratedFDeriv ℝ i G) x0 ≠ 0 := fun h0 => hxn ⟨hxC.1, fun j c S =>
       (Nat.lt_or_eq_of_le S).elim (fun h => hxC.2 j c (Nat.le_of_lt_succ h)) fun e => by
        rw [e, ← norm_eq_zero, ← norm_fderiv_iteratedFDeriv, h0]
        exact @norm_zero _ ContinuousLinearMap.toSeminormedAddCommGroup.toSeminormedAddGroup⟩
      obtain ⟨s, hs⟩ := he b2; obtain ⟨vs, r, hr⟩ : ∃ vs r, (fderiv ℝ (iteratedFDeriv ℝ i G) x0
       (single s 1)) vs r ≠ 0 := by_contra fun ha => hs (ContinuousMultilinearMap.ext fun vs =>
       funext fun r => not_not.1 fun h => ha ⟨vs, r, h⟩); let ev := (proj (R := ℝ) (φ := fun _ : Fin
        m => ℝ) r).comp (ContinuousMultilinearMap.apply ℝ (fun _ : Fin i => E (k + 1)) (E m) vs)
      have hf : ∀ x ∈ U, ContDiffAt ℝ ∞ (iteratedFDeriv ℝ i G) x := fun x hx => contDiffAt_infty.2
       fun n => (hG.contDiffAt (hU.mem_nhds hx)).iteratedFDeriv_right w1l
      obtain ⟨e, h9, N, hb, P⟩ := h6 hU (ev.contDiff.comp_contDiffOn fun x hx => (hf x
       hx).contDiffWithinAt) hxC.1 s
       (by
        change fderiv ℝ (ev ∘ iteratedFDeriv ℝ i G) x0 _ ≠ 0
        rwa [(ev.hasFDerivAt.comp x0 ((hf x0 hxC.1).differentiableAt (by
         simp)).hasFDerivAt).fderiv])
      let i0 (z : E k) : E (k + 1) := insertNth (α := fun _ => ℝ) s 0 z
      refine ⟨e.source, e.open_source.mem_nhds h9, s1Y (fun _ ⟨x, ⟨⟨hxCr, hxCi, _⟩,
       hxs⟩, eq⟩ => ?_) (sard_smooth k hm (e.open_target.preimage (H s 0).continuous) (hG.comp
       (P.comp (H s 0).contDiffOn fun _ h => h) fun _ h => N (e.map_target h)))⟩
      have hh : (e x) s = 0 := (hb x hxs).trans (by simp [ev, hxCi.2 i hi1 le_rfl])
      have A : i0 (s.removeNth (e x)) = e x := by
       dsimp only [i0]; rw [← hh]; exact s.insertNth_self_removeNth (e x)
      have M : i0 (s.removeNth (e x)) ∈ e.target := A.symm ▸ e.map_source hxs
      have h5 : (e.symm ∘ i0) (s.removeNth (e x)) = x := by
       simp only [comp_apply, A, e.left_inv hxs]
      refine ⟨s.removeNth (e x), ⟨M, fun B => hxCr.2 fun v => ?_⟩, (congrArg G h5).trans eq⟩
      obtain ⟨u, hu⟩ := B v; have b4 := fderiv_comp (s.removeNth (e x)) (f := e.symm ∘ i0) (g := G)
       (h5.symm ▸ (ar hG (hU.mem_nhds (N hxs)))) ((ar P (e.open_target.mem_nhds M)).comp _ ((H s
       0).differentiable w1t _)); rw [show (G ∘ ⇑e.symm ∘ i0) = G ∘ (⇑e.symm ∘ i0) from rfl,
        b4, s1D, h5] at hu; exact ⟨_, hu⟩
    have hR : volume (G '' (Cr \ D 1)) = 0 := ee G _ fun x0 ⟨hxCr, hxn⟩ => by
      obtain ⟨s, hs⟩ := he (show fderiv ℝ G x0 ≠ 0 from fun h0 => hxn ⟨hxCr.1, fun j c S => by
       obtain rfl : j = 1 := by omega
       exact norm_le_zero_iff.1 (by rw [q1p, h0, norm_zero])⟩)
      obtain ⟨r, c9⟩ : ∃ r, fderiv ℝ G x0 (single s 1) r ≠ 0 := by_contra fun ha => hs (funext fun r
       => not_not.1 fun h => ha ⟨r, h⟩); rcases eq_or_lt_of_le hm with rfl | cc
      · exact (hxCr.2 fun v => ⟨(v r / fderiv ℝ G x0 (single s 1) r) • single s 1,
         funext fun j => by
          rw [Subsingleton.elim j r, map_smul, s1i, smul_eq_mul, q1j _
           c9]⟩).elim
      · obtain ⟨m', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0)
        have hl := (ar hG (hU.mem_nhds hxCr.1))
        obtain ⟨e, h9, N, hb, P⟩ := h6 hU ((s1t ℝ ℝ r).comp_contDiffOn hG) hxCr.1 s
         (by
          change fderiv ℝ (proj (R := ℝ) r ∘ G) x0 _ ≠ 0
          rwa [((proj (R := ℝ) r).hasFDerivAt.comp x0 hl.hasFDerivAt).fderiv])
        let F := G ∘ e.symm; let T := {y ∈ e.target | ¬Surjective (fderiv ℝ F y)}
        have hF : ContDiffOn ℝ ∞ F e.target := hG.comp P fun _ h => N (e.map_target h)
        have ho : ∀ y ∈ e.target, F y r = y s := fun y hy => by
         simpa [F, e.right_inv hy] using (hb _ (e.map_target hy)).symm
        have b8 : IsClosed {L : E (k + 1) →L[ℝ] Fin (m' + 1) → ℝ | ¬Surjective L} :=
         (isOpen_iff_mem_nhds.2 fun L hL => by
          choose g hg using hL; let R : (Fin (m' + 1) → ℝ) →L[ℝ] E (k + 1) := ∑ j, (proj (R := ℝ)
           j).smulRight (g (single j 1))
          have bf : L.comp R = .id ℝ _ := ContinuousLinearMap.ext fun v =>
           (by simp [R, map_sum, hg] : L (R v) = ∑ j, v j • single j 1).trans
            (pi_eq_sum_univ' v).symm
          have h7 : 0 < max (1 : ℝ) ‖R‖ := lt_of_lt_of_le zero_lt_one (s1V _ _)
          refine s1f (ball_mem_nhds L (inv_pos.2 h7)) fun L' hL' v => ?_
          have bl : ‖L'.comp R - .id ℝ _‖ < 1 := by
           rw [← bf, ← sub_comp]
           exact ((L' - L).opNorm_comp_le R).trans_lt ((s1a (s1H _ _)
            (s1n _)).trans_lt ((mul_lt_mul_of_pos_right (by simpa [s1L] using hL')
            h7).trans_eq (s1Z h7.ne')))
          have hi : Injective (L'.comp R).toLinearMap := fun a b c6 => by_contra fun hn => by
           have c := (L'.comp R - .id ℝ _).le_opNorm (a - b)
           have h0 : L' (R (a - b)) = 0 := by rw [map_sub, map_sub, sub_eq_zero]; exact c6
           simp only [sub_apply, s1D, id_apply, h0, zero_sub, norm_neg]
            at c; exact not_lt_of_ge c ((mul_lt_mul_of_pos_right bl (norm_pos_iff.2 (sub_ne_zero.2
             hn))).trans_eq (one_mul _))
          exact let ⟨w, hw⟩ := injective_iff_surjective.1 hi v; ⟨R w, hw⟩).isClosed_compl
        have hq : MeasurableSet (F '' T) := by
         choose d hd cb using fun p : e.target => isOpen_iff.1 e.open_target p.1 p.2
         obtain ⟨S', a3, ab⟩ := TopologicalSpace.isOpen_iUnion_countable (fun p : e.target => ball
          p.1 (d p / 2)) fun _ => isOpen_ball
         have ht : ∀ p : e.target, closedBall p.1 (d p / 2) ⊆ e.target := fun p _ h => cb p
          (mem_ball.2 ((mem_closedBall.1 h).trans_lt (half_lt_self (hd p))))
         rw [show F '' T = ⋃ p ∈ S', F '' (closedBall p.1 (d p / 2) ∩ T) from Subset.antisymm
          (fun _ ⟨y, hy, eq⟩ => let ⟨p, hp, ca⟩ := mem_iUnion₂.1 (ab.symm ▸ mem_iUnion.2
           ⟨⟨y, hy.1⟩, mem_ball_self (half_pos (hd ⟨y, hy.1⟩))⟩)
           mem_iUnion₂.2 ⟨p, hp, y, ⟨Metric.ball_subset_closedBall ca, hy⟩, eq⟩)
          fun _ h => let ⟨_, _, y, ⟨_, hy⟩, eq⟩ := mem_iUnion₂.1 h; ⟨y, hy, eq⟩]
         refine MeasurableSet.biUnion a3 fun p _ => (IsCompact.image_of_continuousOn ?_
          (hF.continuousOn.mono fun _ h => h.2.1)).isClosed.measurableSet
         obtain ⟨C', ac, h4⟩ := continuousOn_iff_isClosed.1 ((hF.fderiv_of_isOpen e.open_target (m
          := (0 : ℕ∞)) (by simp)).continuousOn.mono (ht p)) _ b8
         exact (s1P p.1 (d p / 2)).of_isClosed_subset ((show closedBall p.1 (d p /
          2) ∩ T = C' ∩ closedBall p.1 (d p / 2) from Set.ext fun y => ⟨fun ⟨c, _, S⟩ =>
          (Set.ext_iff.1 h4 y).1 ⟨S, c⟩,
            fun h => let ⟨S, c⟩ := (Set.ext_iff.1 h4 y).2 h; ⟨c, ht p c, S⟩⟩) ▸
           ac.inter Metric.isClosed_closedBall) fun _ h => h.1
        refine ⟨e.source, e.open_source.mem_nhds h9, s1Y (t := F '' T) (fun _ ⟨x,
         ⟨⟨hxC, _⟩, hxs⟩, eq⟩ => ⟨e x, ⟨e.map_source hxs, fun B => hxC.2 ?_⟩,
          by simp [F, e.left_inv hxs, eq]⟩) ?_⟩
        · rw [fderiv_comp _ (by simpa [e.left_inv hxs] using (ar hG (hU.mem_nhds (N hxs)))) (ar P
           (e.open_target.mem_nhds (e.map_source hxs))), e.left_inv hxs] at B
          rw [coe_comp] at B; exact B.of_comp
        · let hv := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m' + 1) => ℝ) r
          have hm' : MeasurableSet (hv.symm ⁻¹' (F '' T)) := hq.preimage hv.symm.measurable
          rw [← (volume_preserving_piFinSuccAbove (fun _ : Fin (m' + 1) => ℝ)
           r).symm.measure_preimage hq.nullMeasurableSet]; change (volume.prod volume) _ = 0
          rw [Measure.prod_apply hm']; refine (lintegral_eq_zero_iff (measurable_measure_prodMk_left
           hm')).2 (of_forall fun t => ?_)
          let l (z : E k) : E (k + 1) := insertNth (α := fun _ => ℝ) s t z
          let Ft (z : E k) : Fin m' → ℝ := r.removeNth (F (l z))
          have hz : ContDiffOn ℝ ∞ Ft {z | l z ∈ e.target} := (q1m.2 fun j => s1t
           ℝ ℝ (r.succAbove j)).comp_contDiffOn (hF.comp (H s t).contDiffOn fun _ h => h)
          refine s1Y (fun w hw => ?_) (sard_smooth k (by omega)
           (e.open_target.preimage (H s t).continuous) hz)
          obtain ⟨y, ⟨X, af⟩, aw⟩ : insertNth (α := fun _ => ℝ) r t w ∈ F '' T := hw
          have bw : y s = t := (ho y X).symm.trans (by
           simpa only [insertNth_apply_same (α := fun _ => ℝ)] using congrFun aw r)
          have A : l (s.removeNth y) = y := by
           dsimp only [l]; rw [← bw]; exact s.insertNth_self_removeNth y
          have M : l (s.removeNth y) ∈ e.target := A.symm ▸ X
          refine ⟨s.removeNth y, ⟨M, fun B => af fun v => ?_⟩, funext fun j => by
           simpa only [Ft, A, removeNth, insertNth_apply_succAbove (α := fun _ => ℝ)] using congrFun
            aw (r.succAbove j)⟩
          have a1 := (ar hF (e.open_target.mem_nhds X))
          let h3 : E k →L[ℝ] E (k + 1) := ContinuousLinearMap.pi fun j => if I : j = s then 0 else
           proj (q1q I).choose
          have h8 : HasFDerivAt l h3 (s.removeNth y) := hasFDerivAt_pi.2 fun j => by
           by_cases I : j = s
           · subst I; rw [dif_pos rfl]
             simpa only [l, insertNth_apply_same (α := fun _ => ℝ)] using hasFDerivAt_const t
              (j.removeNth y)
           · rw [dif_neg I]; set q := (q1q I).choose
             rw [← (show s.succAbove q = j from (q1q I).choose_spec)]
             exact ((proj (R := ℝ) (φ := fun _ : Fin k => ℝ) q).hasFDerivAt (x := s.removeNth
              y)).congr_of_eventuallyEq (of_forall fun z => insertNth_apply_succAbove (α := fun _ =>
              ℝ) s t z q)
          obtain ⟨u, hu⟩ := B (r.removeNth (v - v r • fderiv ℝ F y (single s 1)))
          have a2 : ∀ a, fderiv ℝ F y a r = a s := fun a => by
           have c := ((proj (R := ℝ) r).hasFDerivAt.comp y a1.hasFDerivAt).fderiv
           change fderiv ℝ (fun x => F x r) y = _ at c; rw [s1T
            (s1f (e.open_target.mem_nhds X) ho), show fderiv ℝ (fun x : E (k + 1) => x
            s) y = _ from (proj (R := ℝ) (φ := fun _ : Fin (k + 1) => ℝ) s).hasFDerivAt.fderiv] at c
           exact (congrArg (· a) c).symm
          refine ⟨fderiv ℝ l (s.removeNth y) u + v r • single s 1, funext (r.succAboveCases ?_ fun j
           => ?_)⟩
          · simp [a2, h8.fderiv, h3]
          · have c := congrArg (· u) (((proj (R := ℝ) (r.succAbove j)).hasFDerivAt.comp _
             ((A.symm ▸ a1.hasFDerivAt).comp _ h8)).fderiv.symm.trans
             ((proj (R := ℝ) j).hasFDerivAt.comp _ (ar hz ((e.open_target.preimage (H s
              t).continuous).mem_nhds M)).hasFDerivAt).fderiv)
            have I := congrFun hu j
            simp only [s1D, proj_apply, h8.fderiv, removeNth,
             s1m, s1i, smul_eq_mul, map_add, map_smul, s1B] at c I ⊢
            rw [A] at c; linarith
    refine s1Y (image_mono (show Cr ⊆ (D (k + 1) ∪ Cr \ D 1) ∪ ⋃ i ∈ Finset.Icc 1 k,
     Cr ∩ (D i \ D (i + 1)) from fun x hx => ?_)) ?_
    · by_cases c : x ∈ D 1
      · by_cases hk : x ∈ D (k + 1); · exact inl (inl hk)
        · suffices ∀ d n, n + d = k → x ∈ D (n + 1) → ∃ i ∈ Finset.Icc 1 k, x ∈ D i ∧ x ∉ D (i + 1)
           by
           obtain ⟨i, hi, a, b⟩ := this k 0 (zero_add k) c; exact inr (mem_iUnion₂.2 ⟨i, hi, hx, a,
            b⟩)
          intro d; induction d with
          | zero => intro n hn hc; exact (hk (hn ▸ hc)).elim
          | succ d ih =>
             intro n hn hc; by_cases S : x ∈ D (n + 2)
             · exact ih (n + 1) (by omega) S
             · exact ⟨n + 1, Finset.mem_Icc.2 ⟨by omega, by omega⟩, hc, S⟩
      · exact inl (inr ⟨hx, c⟩)
    · simp only [image_union, image_iUnion]
      exact measure_union_null (measure_union_null (k4 hm hU hG) hR) ((measure_biUnion_null_iff
       (Finset.countable_toSet _)).2 fun i hi => b1 i (Finset.mem_Icc.1 hi).1 (Finset.mem_Icc.1
       hi).2)
private lemma exists_omitted_frontProj {k : ℕ} {U : Set (E k)} (n : IsOpen U) {g : E k → E 5 × E 5 ×
 ℝ} (r : ContDiffOn ℝ ∞ g U) (y : ∀ q ∈ U, IsContactMapAt g q) {ε : ℝ} (f : 0 < ε) :
 ∃ b : E 6, ‖b‖ < ε ∧ b ∉ (frontProj ∘ g) '' U := by
 have c : ∀ q ∈ U, ¬Surjective (fderiv ℝ (frontProj ∘ g) q) := fun q s z => by
  obtain ⟨v, A⟩ := z (single (last 5) 1)
  have d := (fb.differentiable w1t).differentiableAt.comp q (ar r (n.mem_nhds s)); have a : ∀
   j, fderiv ℝ (fun p => frontProj (g p) j) q v = (single (last 5) (1 : ℝ) : E 6) j := fun j =>
   (congrArg (· v) ((proj (R := ℝ) j).hasFDerivAt.comp q d.hasFDerivAt).fderiv).trans (congrFun A j)
  have e := y q s v; have t : fderiv ℝ (fun p => (g p).2.2) q v = 1 := by
   have := a (last 5); rwa [show (fun p => frontProj (g p) (last 5)) = fun p => (g p).2.2 from
    funext fun _ => s1h _ _, Pi.single_eq_same] at this
  have u : ∀ i : Fin 5, fderiv ℝ (fun p => (g p).1 i) q v = 0 := fun i => by
   have := a i.castSucc; rwa [show (fun p => frontProj (g p) i.castSucc) = fun p => (g p).1 i from
    funext fun _ => s1k _ _ i, single_eq_of_ne (s10 i)] at this
  simp [t, u] at e
 have w : volume ((frontProj ∘ g) '' U) = 0 := by
  simpa [show {q ∈ U | ¬Surjective (fderiv ℝ (frontProj ∘ g) q)} = U from Set.ext fun _ =>
   and_iff_left_of_imp (c _)] using sard_smooth k (by omega) n (fb.comp_contDiffOn r)
 have x : 0 < volume (closedBall (0 : E 6) (ε / 2)) := by
  rw [fe 6 0 (half_pos f).le]; exact ofReal_pos.2 (by positivity)
 obtain ⟨b, l, m⟩ := not_subset.1 fun h => x.ne' (s1Y h w)
 exact ⟨b, by rw [mem_closedBall, s1J] at l; linarith, m⟩

private def an (a b : E 4) : E 4 := ![a 0 * b 0 - a 1 * b 1 - a 2 * b 2 - a 3 * b 3, a 0 * b 1 + a 1
 * b 0 + a 2 * b 3 - a 3 * b 2, a 0 * b 2 - a 1 * b 3 + a 2 * b 0 + a 3 * b 1, a 0 * b 3 + a 1 * b 2
 - a 2 * b 1 + a 3 * b 0]
private def au (a : E 4) : E 4 := ![a 0, -a 1, -a 2, -a 3]
private lemma fw (a b : E 4) : J (an a b) = J a * J b := by
 simp only [J, sum_univ_four, an, Fin.isValue, cons_val_zero, cons_val_one, cons_val]; ring
private lemma gn (a : E 4) : J (au a) = J a := by simp [J, sum_univ_four, au]
private def O (q : E 8) : E 4 := fun i => q (castAdd 4 i)
private def K (q : E 8) : E 4 := fun i => q (natAdd 4 i)
private def ap (q : E 8) : E 5 := snoc ((2 : ℝ) • an (O q) (au (K q))) (J (O q) - J (K q))
private lemma eh : ContDiff ℝ ∞ ap := by
 have a : ∀ k : Fin 8, ContDiff ℝ ∞ (fun q : E 8 => q k) := s1t ℝ ℝ
 refine q1m.2 (lastCases ?_ fun i => ?_)
 · simp only [ap, s1h, J, sum_univ_four, Fin.isValue]
   exact (((((a 0).pow 2).add ((a 1).pow 2)).add ((a 2).pow 2)).add ((a 3).pow 2)).sub (((((a 4).pow
    2).add ((a 5).pow 2)).add ((a 6).pow 2)).add ((a 7).pow 2))
 · fin_cases i <;> simp only [ap, s1k, s1i, smul_eq_mul, an, au, O, K,
    Fin.isValue, cons_val_zero, cons_val_one, cons_val, mul_neg, sub_neg_eq_add]
   exacts [s1d.mul (((((a 0).mul (a 4)).add ((a 1).mul (a 5))).add ((a 2).mul (a 6))).add
    ((a 3).mul (a 7))), s1d.mul (((((a 0).mul (a 5)).neg.add ((a 1).mul (a 4))).sub ((a
    2).mul (a 7))).add ((a 3).mul (a 6))), s1d.mul (((((a 0).mul (a 6)).neg.add ((a
    1).mul (a 7))).add ((a 2).mul (a 4))).sub ((a 3).mul (a 5))), s1d.mul (((((a 0).mul
    (a 7)).neg.sub ((a 1).mul (a 6))).add ((a 2).mul (a 5))).add ((a 3).mul (a 4)))]
private lemma ko (q : E 8) : J (ap q) = J q ^ 2 := by
 have a := (fw (O q) (au (K q))).trans (by rw [gn])
 have b : J (O q) + J (K q) = J q := by simp [J, sum_univ_four, sum_univ_eight, O, K]; ring
 rw [J, s1A, ← b]; simp only [ap, s1k, s1h, s1i, smul_eq_mul, mul_pow, ← mul_sum]
 have c : (∑ i : Fin 4, an (O q) (au (K q)) i ^ 2) = J (O q) * J (K q) := a
 rw [show (2 : ℝ) ^ 2 = 4 by norm_num, c]; ring
private lemma k3 (q : E 8) : o (ap q) = J q := by rw [o, ko, sqrt_sq (bv q)]
private lemma lu (c : ℝ) (q : E 8) : ap (c • q) = (c ^ 2) • ap q := by
 refine funext (lastCases ?_ fun i => ?_)
 · simp only [ap, O, K, J, s1h, s1i, smul_eq_mul, sum_univ_four]; ring
 · fin_cases i <;> (simp [ap, an, au, O, K]; ring)
private noncomputable def qHopf (q : E 8) : E 5 := (J q)⁻¹ • ap q
private lemma es {q : E 8} (a : q ≠ 0) : ContDiffAt ℝ ∞ qHopf q := (bd.contDiffAt.inv (av
 a).ne').smul eh.contDiffAt
private lemma cy {q : E 8} (a : q ≠ 0) : o (qHopf q) = 1 := by
 rw [qHopf, a5, s1e (inv_pos.2 (av a)), k3, s1Z (av a).ne']
private lemma lv {c : ℝ} (a : c ≠ 0) (q : E 8) : qHopf (c • q) = qHopf q := by
 rw [qHopf, lu, bi, smul_smul, mul_inv_rev, inv_mul_cancel_right₀ (q1l 2 a)]; rfl
private noncomputable def eg (s : ℝ) : ℝ := as (1 / 10) (1 / 5) s * s
private def de (q : E 9) : E 8 := fun i => q i.castSucc
private lemma dp : ContDiff ℝ ∞ de := q1m.2 fun i => s1t ℝ ℝ i.castSucc
private lemma c0 (q : E 9) : J q = J (de q) + q 8 ^ 2 := s1A _
private noncomputable def suspHopf (q : E 9) : E 6 :=
 let a := eg (o (de q) / o q)
 snoc (a • qHopf (de q)) ((if 0 ≤ q 8 then 1 else -1) * √(1 - a ^ 2))
private lemma fd {c : ℝ} (a : 0 < c) (q : E 9) : suspHopf (c • q) = suspHopf q := by
 simp [suspHopf, show de (c • q) = c • de q from rfl, a5, s1e a, mul_div_mul_left _ _ a.ne',
  lv a.ne', mul_nonneg_iff_of_pos_left a]
private lemma g8 {q : E 9} (c : q ≠ 0) (d : 1 / 5 ≤ o (de q) / o q) :
 suspHopf q = snoc ((o q)⁻¹ • (o (de q))⁻¹ • ap (de q)) (q 8 / o q) := by
 have a := a8 c; have e : 0 < o (de q) := by linarith [(s1R a).1 d]
 have f : eg (o (de q) / o q) = o (de q) / o q := by
  rw [eg, ag w1w d, one_mul]
 have g : 1 - (o (de q) / o q) ^ 2 = (q 8 / o q) ^ 2 := by
  have b := (av c).ne'; rw [div_pow, div_pow, a7, a7]; field_simp [b]; linarith [c0 q]
 simp only [suspHopf, f, g, s1O, qHopf]; congr 1
 · ext; simp only [s1i, smul_eq_mul, ← a7]; field_simp [e.ne', a.ne']
 · split_ifs with h <;>
    [simp [s1r (q1i h a.le)];
     simp [abs_of_neg (div_neg_of_neg_of_pos (not_le.1 h) a)]]
private lemma gs {q : E 9} (b : o (de q) / o q ≤ 1 / 10) :
 suspHopf q = snoc 0 (if 0 ≤ q 8 then 1 else -1) := by
 have a : eg (o (de q) / o q) = 0 := by rw [eg, aa w1w b, zero_mul]
 simp [suspHopf, a]
private lemma ek {m : ℕ} {f : E m → E 5} {g : E m → ℝ} {q : E m} (a : ContDiffAt ℝ ∞ f q) (b :
 ContDiffAt ℝ ∞ g q) : ContDiffAt ℝ ∞ (fun z => (snoc (f z) (g z) : E 6)) q := contDiffAt_pi.2
 (lastCases (b.congr_of_eventuallyEq (of_forall fun z => by
 change (snoc (f z) (g z) : E 6) (last 5) = g z; exact s1h _ _)) fun i => (contDiffAt_pi.1 a
  i).congr_of_eventuallyEq (of_forall fun z => by
  change (snoc (f z) (g z) : E 6) i.castSucc = f z i; exact s1k _ _ i))
private lemma eo {q : E 9} (k : q ≠ 0) : ContDiffAt ℝ ∞ suspHopf q := by
 have s := a8 k; let d (z : E 9) := o (de z) / o z
 have i : ContinuousAt d q := ((continuous_sqrt.comp (bd.comp dp).continuous).continuousAt).div (a9
  k).continuousAt s.ne'
 have f : d q < 1 → q 8 ≠ 0 := fun x w => x.ne (by
  simp [d, o, c0 q, w, div_self (Real.sqrt_ne_zero'.2 (by simpa [c0, w] using av k))])
 by_cases j : d q < 1 / 10
 · rcases lt_or_gt_of_ne (f (by linarith)) with h | h
   · refine (s1b (c := snoc (0 : E 5) (-1 : ℝ))).congr_of_eventuallyEq ?_
     filter_upwards [i.eventually (s1z j), (s1g 8).continuousAt.eventually
      (s1z h)] with z a b; rw [gs a.le, if_neg (not_le.2 (show z 8 < 0 from b))]
   · refine (s1b (c := snoc (0 : E 5) (1 : ℝ))).congr_of_eventuallyEq ?_
     filter_upwards [i.eventually (s1z j), (s1g 8).continuousAt.eventually
      (s1y h)] with z a b; rw [gs a.le, if_pos (show (0 : ℝ) ≤ z 8 from le_of_lt b)]
 by_cases l : 1 / 5 < d q
 · have m : de q ≠ 0 := fun e => by simp [d, e, a4] at l; linarith
   have n := a9 k; have t := (a9 m).comp q dp.contDiffAt
   exact (ek ((n.inv s.ne').smul ((t.inv (a8 m).ne').smul (eh.contDiffAt.comp q dp.contDiffAt)))
    ((s1t ℝ ℝ 8).contDiffAt.div n s.ne')).congr_of_eventuallyEq (by
     filter_upwards [i.eventually (s1y l), q1h k] with _ a b
     exact g8 b a.le)
 have m : de q ≠ 0 := fun e => j (by simp [d, e, a4])
 have u : 0 ≤ eg (d q) := s1p (am _ _ _) (by linarith)
 have v : eg (d q) ≤ 1 / 5 := (s1C (by linarith) (aj _ _ _)).trans (by linarith)
 have g : ContDiffAt ℝ ∞ (eg ∘ d) q := ((ad _ _).mul s1u).contDiffAt.comp q (((a9 m).comp q
  dp.contDiffAt).div (a9 k) s.ne')
 have p := (contDiffAt_sqrt (show 1 - eg (d q) ^ 2 ≠ 0 by nlinarith only [u, v])).comp q
   (s1b.sub
  (g.pow 2)); have r := g.smul ((es m).comp q dp.contDiffAt)
 rcases lt_or_gt_of_ne (f (by linarith)) with h | h
 · exact (bh (ek r (s1b.mul p)) ((s1g 8).continuousAt.eventually
    (s1z h)) fun z (b : z 8 < 0) => by
    dsimp [suspHopf]; rw [if_neg (not_le.2 b)])
 · exact (bh (ek r (s1b.mul p)) ((s1g 8).continuousAt.eventually
    (s1y h)) fun z (b : 0 < z 8) => by
    dsimp [suspHopf]; rw [if_pos b.le])
private lemma b6 {q : E 9} (j : q ≠ 0) : o (suspHopf q) = 1 := by
 set a := o (de q) / o q; set b := eg a; have c : 0 ≤ a := q1i (a6 _) (a6 _)
 have e : 0 ≤ b := s1p (am _ _ _) c
 have f : b ≤ 1 := (s1C c (aj _ _ _)).trans ((div_le_one (a8 j)).2 (s1Q
  (by rw [c0]; linarith [s1S (q 8)]))); have g : J (b • qHopf (de q)) = b ^ 2 :=
  if hu : de q = 0 then by
   have d : eg a = 0 := by simp [a, hu, a4, eg]
   simp [b, d, hu, J]
  else by rw [bi, ← a7, cy hu]; ring
 have h : (suspHopf q (last 5)) ^ 2 = 1 - b ^ 2 := by
  have d : 0 ≤ 1 - b ^ 2 := by nlinarith only [e, f]
  rw [suspHopf, s1h]; split_ifs <;> simp [b, a, sq_sqrt d]
 rw [o, J, s1A, h]; change √(J (fun i => suspHopf q i.castSucc) + (1 - b ^ 2)) = 1
 rw [show (fun i : Fin 5 => suspHopf q i.castSucc) = b • qHopf (de q) from funext fun _ => by
  simp [suspHopf, b, a], g]; simp
private noncomputable def em {N : ℕ} (t : Fin N → ℝ) (d : ℝ) (q : E 9) : E 6 :=
 let u := de q; let a : E 6 := snoc ((as (d / 20) (d / 10) (o u) / o u) • ap u) (q 8)
 let c : ℝ := as (3 / 4) (7 / 8) (o q); let b : E 6 := o q • suspHopf q
 a + c • (b - a) + ∑ l : Fin N,
   let e : E 9 := snoc 0 (t l); let g : E 6 := snoc 0 (t l); let f : ℝ := o (q - e)
   (1 - as (5 * d / 4) (3 * d / 2) f) • ((g + f • suspHopf (q - e)) - a)
private lemma kk {N : ℕ} (t : Fin N → ℝ) {b : ℝ} (d1 : 0 < b) (f : ∀ l : Fin N, |t l| + 2 * b ≤ 5 /
 8) (L : ∀ U X : Fin N, U ≠ X → 4 * b ≤ |t U - t X|) :
 let d : Fin N → E 9 := fun l => snoc 0 (t l); let r : Fin N → E 6 := fun l => snoc 0 (t l)
 let Ω : Set (E 9) := {q | o q < 3 / 2 ∧ ∀ l, 3 * b / 4 < o (q - d l)}
 ContDiffOn ℝ ∞ (em t b) Ω ∧
 (∀ q, 7 / 8 ≤ o q → o q < 3 / 2 → em t b q = o q • suspHopf q) ∧
 (∀ l q, 3 * b / 4 < o (q - d l) → o (q - d l) ≤ 5 * b / 4 → em t b q = r l + o (q - d l) • suspHopf
  (q - d l)) ∧
 (∀ q, o q ≤ 1 → (∀ l, b ≤ o (q - d l)) →
  o (em t b q) ≤ 1 ∧ ∀ l, 9 * b / 10 ≤ o (em t b q - r l)) := by
 intro d r Ω; have H : ∀ (v : E 5) (z : ℝ), J (snoc v z : E 6) = J v + z ^ 2 :=
  fun v z => by simp [J, s1A]; rfl
 have hk : ∀ {m} l, o (snoc (0 : E m) (t l)) = |t l| := fun l => by
  simp [o, J, s1A, s1O]
 let a (q : E 9) : E 6 := snoc ((as (b / 20) (b / 10) (o (de q)) / o (de q)) • ap (de q)) (q 8)
 have hb : ContDiff ℝ ∞ a := s1s.2 fun q => by
  by_cases hl : o (de q) < b / 20
  · exact (bh (ek s1b (s1t ℝ ℝ (8 : Fin 9)).contDiffAt)
     ((q1b.preimage (continuous_sqrt.comp (bd.continuous.comp dp.continuous))).mem_nhds hl)
     fun q' (h : o (de q') < b / 20) => by
      dsimp [a]; rw [aa (by linarith only [d1]) h.le, zero_div, zero_smul])
  · have M : de q ≠ 0 := fun h => hl (by rw [h, a4]; exact div_pos d1 w1o)
    have hm := (a9 M).comp q dp.contDiffAt; have hf := (((ad (b / 20) (b / 10)).contDiffAt.comp q
     hm).div hm (a8 M).ne').smul (eh.contDiffAt.comp q dp.contDiffAt)
    exact ek hf (s1t ℝ ℝ (8 : Fin 9)).contDiffAt
 have h3 : ∀ l q, 3 * b / 2 ≤ o (q - d l) →
  1 - as (5 * b / 4) (3 * b / 2) (o (q - d l)) = 0 := fun _ _ h => by
  rw [ag (by linarith only [d1]) h, sub_self]
 have h4 : ∀ q : E 9, o q ≤ 3 / 4 → as (3 / 4) (7 / 8) (o q) = 0 := fun _ => aa w1k
 have hc : ∀ l q, o (q - d l) < 2 * b → o q < 3 / 4 := fun l q h => by
  have := bz q (d l) 0; simp only [sub_zero, d, hk] at this; linarith only [this, h, f l]
 have hv : ∀ U X q, U ≠ X → o (q - d U) < 2 * b → 2 * b < o (q - d X) := fun U X q d2 h1 => by
   have ht := bz (d U) q (d X)
   have hs : 4 * b ≤ o (d U - d X) := (L U X d2).trans (by
    simpa only [s1m, d, s1h] using bq (d U - d X) (last 8))
   rw [c3 (d U) q] at ht; linarith only [ht, hs, h1]
 refine ⟨fun q hq => ContDiffAt.contDiffWithinAt ((hb.contDiffAt.add ?_).add (ContDiffAt.sum fun l _
  => ?_)), fun q h1 _ => ?_, fun l q _ h2 => ?_, fun q hi h5 => ?_⟩
 · by_cases h0 : o q < 3 / 4
   · exact bh (s1b (c := (0 : E 6))) ((q1b.preimage a0).mem_nhds h0)
      fun z (h : o z < 3 / 4) => by rw [h4 z h.le, zero_smul]
   · have M : q ≠ 0 := fun h => h0 (by simp [h, a4]); have hr := a9 M
     exact ((ad _ _).contDiffAt.comp q hr).smul ((hr.smul (eo M)).sub hb.contDiffAt)
 · have M : q - d l ≠ 0 := fun h => by have := hq.2 l; rw [h, a4] at this; linarith only [this, d1]
   have hs : ContDiffAt ℝ ∞ (· - d l) q := s1X.sub s1b
   have hr := (a9 M).comp q hs; exact (s1b.sub ((ad _ _).contDiffAt.comp q hr)).smul
    ((s1b.add (hr.smul ((eo M).comp q hs))).sub hb.contDiffAt)
 · change a q + as (3 / 4) (7 / 8) (o q) • _ + ∑ l, _ • _ = _
   rw [sum_eq_zero fun l _ => by
    rw [h3 l q (not_lt.1 fun h => by
     linarith only [h1, hc l q (by linarith only [h, d1])]), zero_smul],
    add_zero, ag w1k h1, one_smul, s11]
 · change a q + as (3 / 4) (7 / 8) (o q) • _ + ∑ l', _ • _ = _
   rw [h4 q (hc l q (by linarith only [h2, d1])).le, zero_smul, add_zero,
    sum_eq_single l (fun l' _ M => by
     rw [h3 l' q (by linarith only [d1, hv l l' q M.symm (by linarith only [h2, d1])]),
      zero_smul]) (fun h => (h (s1v l)).elim), aa (by linarith only [d1]) h2, sub_zero, one_smul,
       s11]
 · set u := de q; set α := as (b / 20) (b / 10) (o u)
   have R : 0 ≤ α ∧ α ≤ 1 := ⟨am _ _ _, aj _ _ _⟩
   have hz : ap 0 = 0 := funext fun k => by fin_cases k <;> simp [ap, an, au, O, K, J]
   have S : a q = snoc ((α * o u) • qHopf u) (q 8) := by
    by_cases hu : u = 0; · simp [a, u, hu, hz, qHopf]
    · have hp := (a8 hu).ne'; refine congrArg (fun v : E 5 => (snoc v (q 8) : E 6)) ?_
      change (α / o u) • ap u = (α * o u) • ((J u)⁻¹ • ap u)
      rw [smul_smul, ← a7, sq, mul_inv, ← mul_assoc, mul_inv_cancel_right₀ hp, div_eq_mul_inv]
   have h9 : ∀ (v : E 5) (z s : ℝ), (snoc v z : E 6) - snoc 0 s = snoc v (z - s) := fun _ _ _ =>
    funext (lastCases (by simp only [s1m, s1h]) fun _ => by
    simp only [s1m, s1k, q1o, sub_zero])
   have T : J (qHopf u) ≤ 1 := by
    by_cases hu : u = 0; · simp [qHopf, hu, hz, J]
    · rw [← a7, cy hu, one_pow]
   have hd : ∀ {x y : E 6} {w B : ℝ}, 0 ≤ w → w ≤ 1 → o x ≤ B → o y ≤ B → o ((1 - w) • x + w • y) ≤
    B := fun da e8 hx hy => (ai _ _).trans (by
    rw [a5, a5, s1r (by linarith only [e8]), s1r da]; linarith only [s1a hx (s1W.2 e8), s1a hy da])
   have a1 : o (a q) ≤ o q := s1Q (by
    rw [S, H, bi, c0, mul_pow, ← a7 u]
    have hm := mul_le_one₀ (pow_le_one₀ (n := 2) R.1 R.2) (bv (qHopf u)) T; nlinarith
      only [s1S (o u), hm])
   have I : ∀ l, o (q - d l) ^ 2 = J u + (q 8 - t l) ^ 2 := fun l => by
    rw [a7, c0, show de (q - d l) = u from funext fun _ => by
     simp [de, d, u],
     show (q - d l) 8 = q 8 - t l from by
      simp only [s1m, d, show (8 : Fin 9) = last 8 from rfl, s1h]]
   have he : ∀ l, 9 * b / 10 ≤ o (a q - r l) := fun l => by
    let bf : E 6 := snoc (o u • qHopf u) (q 8); have cf : o (bf - r l) = o (q - d l) := by
     rw [← sqrt_sq (a6 (q - d l)), I l, o, h9, H, bi]; by_cases hu : u = 0; · simp [hu, a4, J]
     · rw [← a7 (qHopf u), cy hu, one_pow, mul_one, a7]
    have du : (1 - α) * o u ≤ b / 10 := by
     by_cases h : o u < b / 10; · have r1 := R.1; have r2 := R.2; nlinarith only [h, r1, r2, a6 u]
     · rw [show α = 1 from ag (by linarith only [d1]) (not_lt.1 h)]; linarith only [d1]
    have dy : o (bf - a q) ≤ b / 10 := by
     rw [show bf - a q = snoc (((1 - α) * o u) • qHopf u) 0 by
      rw [S]; exact funext (lastCases (by simp only [s1m, bf, s1h, sub_self])
       fun _ => by simp only [s1m, bf, s1k, s1i, smul_eq_mul]; ring),
      o, H, bi, ← sqrt_sq (div_pos d1 w1o).le]
     refine s1Q (by
      have h1 := mul_le_of_le_one_right (s1S ((1 - α) * o u)) T
      have hm := s1p (s1W.2 R.2) (a6 u); nlinarith only [h1, du, hm])
    have := ai (bf - a q) (a q - r l); rw [q1g, cf] at this; linarith only [this, dy, h5 l]
   have a2 : ∀ {p : E 9}, de p = u → b / 10 ≤ o u → 1 / 5 ≤ o u / o p → 0 < o p → o p • suspHopf p =
    snoc ((α * o u) • qHopf u) (p 8) :=
    fun {p} hj dg G e => by
     have a3 : α = 1 := ag (by linarith only [d1]) dg; have ha : eg (o u / o p) = o u / o p := by
      rw [eg, ag w1w G, one_mul]
     have cg : 1 - (o u / o p) ^ 2 = (p 8 / o p) ^ 2 := by
      rw [div_pow, div_pow, sub_eq_iff_eq_add, ← add_div, eq_div_iff (pow_ne_zero 2 e.ne'),
       one_mul, a7, a7, ← hj, add_comm]; exact c0 p
     refine funext (lastCases ?_ fun j => by
      simp only [s1i, smul_eq_mul, suspHopf, s1k, hj, ha, a3, one_mul, ←
       mul_assoc, mul_div_cancel₀ _ e.ne'])
     have ab : √(1 - eg (o (de p) / o p) ^ 2) = |p 8| / o p := by
      rw [hj, ha, cg, s1O, abs_div, s1e e]
     simp only [s1i, smul_eq_mul, suspHopf, s1h, ab]; split_ifs with h8
     · rw [s1r h8, one_mul, mul_div_cancel₀ _ e.ne']
     · rw [abs_of_neg (not_le.1 h8), neg_mul, one_mul, neg_div, neg_neg,
        mul_div_cancel₀ _ e.ne']
   by_cases ac : ∃ g, o (q - d g) < 3 * b / 2
   · obtain ⟨g, ea⟩ := ac; set D := o (q - d g); have e : 0 < D := lt_of_lt_of_le d1 (h5 g)
     set w := 1 - as (5 * b / 4) (3 * b / 2) D
     have hw : 0 ≤ w ∧ w ≤ 1 := ⟨s1W.2 (aj _ _ _), sub_le_self _ (am _ _ _)⟩
     have af : o (suspHopf (q - d g)) = 1 := b6 fun h => e.ne' (by simp [D, h, a4])
     have hg : em t b q = (1 - w) • a q + w • (r g + D • suspHopf (q - d g)) := by
      simp only [em, h4 q (hc g q (by linarith only [ea, d1])).le, zero_smul, add_zero]
      rw [sum_eq_single g (fun l _ M => by
       rw [h3 l q (by linarith only [d1, hv g l q M.symm (by linarith only [ea, d1])]), zero_smul])
       fun h => (h (s1v g)).elim]
      ext i; change a q i + (1 - as (5 * b / 4) (3 * b / 2) D) * ((r g + D • suspHopf (q - d g)) i -
       a q i) = _; simp only [s1B, s1i, smul_eq_mul, w]; ring
     rw [hg]; refine ⟨hd hw.1 hw.2 (a1.trans hi) ((ai _ _).trans (by
      rw [show o (r g) = |t g| from hk g, a5, s1e e, af, mul_one]; linarith only [ea, f g, d1])),
       fun l =>
       ?_⟩; have hh : de (q - d g) = u := funext fun _ => by simp [de, d, u]
     have aw : (q - d g) 8 = q 8 - t g := by
      simp only [s1m, d, show (8 : Fin 9) = last 8 from rfl, s1h]
     by_cases b1 : l = g
     · subst b1; rcases le_or_gt (1 / 5) (o u / D) with G | h7
       · have ch : D • suspHopf (q - d l) = snoc ((α * o u) • qHopf u) (q 8 - t l) :=
          aw ▸ a2 hh (by rw [s1R e] at G; linarith only [G, h5 l, d1]) G e
         have cj : r l + snoc ((α * o u) • qHopf u) (q 8 - t l) = a q := by
          rw [S]; exact funext (lastCases (by
           simp only [s1B, r, s1h, s11])
           fun _ => by simp only [s1B, r, s1k, q1o, zero_add])
         rw [ch, cj, sub_smul, one_smul, s16]; exact he l
       · set z0 := q 8 - t l; set F := eg (o u / D)
         have cn : o u < D / 5 := by rw [div_lt_iff₀ e] at h7; linarith only [h7]
         have b2 : 9 * b / 10 ≤ |z0| := not_lt.1 fun h => by
          have hu2 : J u ≤ (D / 5) ^ 2 := a7 u ▸ s14 (a6 u) cn.le 2
          have hz2 : z0 ^ 2 < (9 * D / 10) ^ 2 := sq_abs z0 ▸
           pow_lt_pow_left₀ (h.trans_le (by linarith only [h5 l, d1])) (s1w z0) two_ne_zero
          linarith only [I l, hu2, hz2, sq_pos_of_pos e]
         have b4 : 0 ≤ F := s1p (am _ _ _) (q1i (a6 u) e.le)
         have e0 : D * F ≤ o u := by
          dsimp only [F, eg]; rw [← mul_assoc, mul_comm D, mul_assoc, mul_div_cancel₀ _ e.ne']
          exact s1C (a6 u) (aj _ _ _)
         have b8 : |z0| ≤ D * √(1 - F ^ 2) := by
          rw [← s1O, ← sqrt_sq e.le, ← sqrt_mul (s1S D)]
          exact s1Q (by
           have hI := I l; rw [← a7] at hI; have hm := s1p e.le b4
           nlinarith only [hI, e0, hm])
         refine le_trans ?_ (bq _ (last 5))
         have bl : suspHopf (q - d l) (last 5) = if 0 ≤ z0 then √(1 - F ^ 2) else -√(1 - F ^ 2) :=
          by
          dsimp only [suspHopf]; rw [s1h, hh, aw]; split_ifs <;> simp [F, D]
         simp only [s1m, s1B, s1i, smul_eq_mul, a, r, s1h, bl, z0]; have w1 := hw.1; have w2 := hw.2
         split_ifs with hz0
         · rw [s1r hz0] at b2 b8
           have hz1 : z0 ≤ (1 - w) * z0 + w * (D * √(1 - F ^ 2)) := by linarith only [s1a b8 w1]
           rw [s1r (by linarith only [d1, b2, hz1])]; linarith only [b2, hz1]
         · rw [abs_of_neg (not_le.1 hz0)] at b2 b8
           have hz1 : (1 - w) * z0 + w * (D * -√(1 - F ^ 2)) ≤ z0 := by linarith only [s1a b8 w1]
           rw [abs_of_nonpos (by linarith only [d1, b2, hz1])]; linarith only [b2, hz1]
     · set P := (1 - w) • a q + w • (r g + D • suspHopf (q - d g)); have e1 : o (P - r g) ≤ D := by
        rw [show P - r g = (1 - w) • (a q - r g) + w • (D • suspHopf (q - d g)) by
         ext; simp [P]; ring]
        refine hd hw.1 hw.2 (s1Q ?_) (by rw [a5, s1e e, af, mul_one])
        rw [S, h9, H, bi, ← a7 (q - d g), I g, ← a7 u, mul_pow]
        have hm := mul_le_one₀ (pow_le_one₀ (n := 2) R.1 R.2) (bv (qHopf u)) T; nlinarith
          only [s1S (o u), hm]
       have e2 : 4 * b ≤ o (r g - r l) := (L g l (Ne.symm b1)).trans (by
        simpa only [s1m, r, s1h] using bq (r g - r l) (last 5))
       have ht := ai (r g - P) (P - r l); rw [q1g, c3 (r g) P] at ht;
        linarith only [ht, e1, e2, ea, d1]
   · set w := as (3 / 4) (7 / 8) (o q); have hw : 0 ≤ w ∧ w ≤ 1 := ⟨am _ _ _, aj _ _ _⟩
     have hg : em t b q = (1 - w) • a q + w • (o q • suspHopf q) := by
      change a q + w • _ + ∑ l, _ • _ = _
      rw [sum_eq_zero fun l _ => by rw [h3 l q (not_lt.1 fun h => ac ⟨l, h⟩), zero_smul], add_zero]
      ext; simp [w]; ring
     rw [hg]; refine ⟨hd hw.1 hw.2 (a1.trans hi) (by
      by_cases h0 : q = 0
      · have := (a6 q).trans hi; rwa [h0, a4, zero_smul, a4]
      · rwa [a5, s1r (a6 q), b6 h0, mul_one]), fun l => ?_⟩
     rcases le_or_gt (o q) (3 / 4) with dc | e9
     · rw [show w = 0 from h4 q dc]; simpa using he l
     · have e : 0 < o q := (w1p 3 4).trans e9
       rcases le_or_gt (1 / 5) (o u / o q) with G | h7
       · have d0 : o q • suspHopf q = a q :=
          (a2 rfl (by rw [s1R e] at G; linarith only [G, e9, f l, s1w (t l)]) G e).trans S.symm
         rw [d0, sub_smul, one_smul, s16]; exact he l
       · have cn : o u < o q / 5 := by rw [div_lt_iff₀ e] at h7; linarith only [h7]
         have h8 : (18 / 25 : ℝ) ≤ |q 8| := not_lt.1 fun h => by
          have hu2 : J u ≤ (o q / 5) ^ 2 := a7 u ▸ s14 (a6 u) cn.le 2
          have hq2 : q 8 ^ 2 < (24 * o q / 25) ^ 2 := sq_abs (q 8) ▸
           pow_lt_pow_left₀ (h.trans_le (by linarith only [e9])) (s1w (q 8)) two_ne_zero
          linarith only [c0 q, a7 q, hu2, hq2, sq_pos_of_pos e]
         set F := eg (o u / o q); have bw : 0 ≤ o u / o q := q1i (a6 u) e.le
         have e4 : 0 ≤ F ∧ F ≤ 1 / 5 := ⟨s1p (am _ _ _) bw, (s1C bw (aj _ _
          _)).trans h7.le⟩; have ho : (18 / 25 : ℝ) ≤ o q * √(1 - F ^ 2) := by
          have e41 := e4.1; have e42 := e4.2
          have hsq : (24 / 25 : ℝ) ≤ √(1 - F ^ 2) := not_lt.1 fun h => by
           have hf2 := sq_sqrt (by nlinarith only [e41, e42] : 0 ≤ 1 - F ^ 2)
           have hsn := sqrt_nonneg (1 - F ^ 2); nlinarith only [h, e41, e42, hf2, hsn]
          nlinarith only [e9, hsq]
         have e5 := abs_le.1 (show |t l| ≤ 5 / 8 - 2 * b by linarith only [f l])
         refine (by linarith only [d1] : 9 * b / 10 ≤ b).trans (le_trans ?_ (bq _ (last 5)));
          simp only
          [s1m, s1B, s1i, smul_eq_mul, a, r, s1h, suspHopf]
         set s := as (3 / 4) (7 / 8) (o q); set A := o q * √(1 - F ^ 2)
         have ca : 0 ≤ s := am _ _ _; have cb : 0 ≤ 1 - s := s1W.2 (aj _ _ _)
         have hA : (18 / 25 : ℝ) ≤ A := ho; split_ifs with cc
         · rw [s1r cc] at h8
           have hp : b ≤ (1 - s) * q 8 + s * A - t l := by
            linarith only [s1a h8 cb, s1a hA ca, e5.2, d1]
           simp only [one_mul]; rwa [s1r (d1.le.trans hp)]
         · rw [abs_of_neg (not_le.1 cc)] at h8
           have hp : b ≤ (1 - s) * (-q 8) + s * A + t l := by
            linarith only [s1a h8 cb, s1a hA ca, e5.1, d1]
           simp only [neg_mul, one_mul]; rw [show (1 - s) * q 8 + s * (o q * -√(1 - F ^ 2)) - t l =
            -((1 - s) * (-q 8) + s * A + t l) by ring, abs_neg, s1r (d1.le.trans hp)]; exact hp
private lemma jd {d : ℕ} {v : E d → E d}
 (c : ∀ x y, ‖v x - v y‖ ≤ 2⁻¹ * ‖x - y‖) : Bijective fun x => x + v x := by
 refine ⟨fun x y h => sub_eq_zero.1 (norm_le_zero_iff.1 (by
  have f : x - y = v y - v x := funext fun i => by have := congrFun h i; simp at this ⊢; linarith
  have := (congrArg norm f).le.trans (c y x)
  rw [norm_sub_rev y] at this; linarith [s1n (x - y)])), fun z => ?_⟩
 let g (x : E d) := z - v x
 have a : ∀ n, dist (g^[n] 0) (g^[n + 1] 0) ≤ ‖g 0‖ * (2⁻¹ : ℝ) ^ n := fun n => by
  induction n with
  | zero => simp [s1L]
  | succ n ih =>
     rw [iterate_succ_apply' g n, iterate_succ_apply' g (n + 1), s1L]
     simp only [g, sub_sub_sub_cancel_left]
     exact (c _ _).trans (by rw [← norm_sub_rev, ← s1L, pow_succ']; linarith)
 obtain ⟨x, e⟩ := cauchySeq_tendsto_of_complete (cauchySeq_of_le_geometric 2⁻¹ ‖g 0‖ (by norm_num)
  a)
 have j : ContinuousAt g x := Metric.continuousAt_iff.2 fun ε hep => ⟨ε, hep, fun {b} m => by
  rw [s1L, show g b - g x = -(v b - v x) by simp [g], norm_neg]
  have k : ‖b - x‖ < ε := by simpa only [s1L] using m
  exact (c b x).trans_lt (by linarith [s1n (b - x)])⟩
 have l := tendsto_nhds_unique ((j.tendsto.comp e).congr fun n => (iterate_succ_apply' g n
  0).symm) (e.comp (tendsto_add_atTop_nat 1))
 exact ⟨x, by ext i; have := congrFun l i; simp [g] at this ⊢; linarith⟩
private lemma kf {d : ℕ} (c : E d) {e f : ℝ} (t : 0 < e) (n : 0 < f) (B : f < 1) : ∃ S : E d → E d,
 ContDiff ℝ ∞ S ∧ Bijective S ∧ (∀ x, o (x - c) ≤ 3 * e / 2 → S x = c + f • (x - c)) ∧
  (∀ x, 7 * e / 4 ≤ o (x - c) → S x = x) := by
 have i : 3 * e / 2 < 7 * e / 4 := by linarith
 let φ (r : ℝ) := f + (1 - f) * as (3 * e / 2) (7 * e / 4) r
 have g : ∀ r, 0 < φ r := fun r => add_pos_of_pos_of_nonneg n (s1p (by linarith) (am _ _ r))
 let S (x : E d) := c + φ (o (x - c)) • (x - c)
 have l : ∀ x, o (x - c) ≤ 3 * e / 2 → S x = c + f • (x - c) := fun _ h => by simp [S, φ, aa i h]
 have j : ∀ x, 7 * e / 4 ≤ o (x - c) → S x = x := fun _ h => by simp [S, φ, ag i h]
 have m : StrictMonoOn (fun r => φ r * r) (Ici 0) := fun a (D : 0 ≤ a) b _ h =>
  (s1K h (g a)).trans_le (s1l (add_le_add_right
  (s1a (ma i h.le) (by linarith)) _) (D.trans h.le))
 refine ⟨S, s1s.2 fun x => ?_, ⟨fun x y h => ?_, fun z => ?_⟩, l, j⟩
 · by_cases h : o (x - c) < 3 * e / 2
   · exact (bh (s1b.add ((s1X.sub s1b).const_smul f))
      ((q1b.preimage ((a0).comp (s1F.sub s1c))).mem_nhds h) fun _ (F :
      _ < _) => l _ F.le)
   · have u := (a9 fun G => h (by rw [show x - c = 0 from G, a4]; linarith)).comp x
      (s1X.sub s1b)
     exact s1b.add ((s1b.add (s1b.mul ((ad _
      _).contDiffAt.comp x u))).smul (s1X.sub s1b))
 · have v := m.injOn (a6 _) (a6 _) (by
    simpa [S, a5, s1e (g _)] using congrArg (fun w => o (w - c)) h)
   exact sub_left_injective (smul_right_injective _ (g _).ne' (by simpa [S, v] using h))
 · by_cases s : z = c; · exact ⟨c, by simp [S, s]⟩
   set R := max (2 * e) (o (z - c))
   obtain ⟨r, ⟨p, _⟩, q⟩ := intermediate_value_Icc (by positivity : (0 : ℝ) ≤ R)
    ((s1c.add (s1c.mul (ad _ _).continuous)).mul
    s1F).continuousOn
    ⟨by
     simpa using a6 (z - c), by
     have j : 7 * e / 4 ≤ R := (by linarith : 7 * e / 4 ≤ 2 * e).trans (s1V _ _)
     change o (z - c) ≤ φ R * R; dsimp only [φ]
     rw [ag i j]; exact (s1H (2 * e) (o (z - c))).trans_eq (by ring)⟩
   have k := a8 (sub_ne_zero.2 s); refine ⟨c + (r / o (z - c)) • (z - c), ?_⟩
   have A : φ r * r = o (z - c) := q; simp [S, a5, s1r (q1i p k.le),
    q1j _ k.ne', smul_smul, ← mul_div_assoc, A, div_self k.ne']
private lemma js {d : ℕ} (p q : E d) {δ : ℝ} (S : 0 < δ) : ∃ T : E d → E d, ContDiff ℝ ∞ T ∧
 Bijective T ∧ (∀ x, o (x - p) ≤ δ / 2 → T x = x + (q - p)) ∧
  (∀ x, (∀ t ∈ Icc (0 : ℝ) 1, δ ≤ o (x - ((1 - t) • p + t • q))) → T x = x) := by
 have e : 9 * δ / 16 < 11 * δ / 16 := by linarith
 let φ (y : E d) := 1 - as (9 * δ / 16) (11 * δ / 16) (o y)
 have a : ContDiff ℝ ∞ φ := s1s.2 fun y =>
  if h : o y < 9 * δ / 16 then (bh (s1b (c := (1 : ℝ))) ((q1b.preimage
   a0).mem_nhds h) fun z (M : o z < 9 * δ / 16) => by
   dsimp [φ]; rw [aa e M.le, sub_zero])
  else s1b.sub ((ad _ _).contDiffAt.comp y (a9 fun U => h (by simp [U, a4]; linarith)))
 obtain ⟨B, X⟩ := (s1P (0 : E d) δ).exists_bound_of_continuousOn
  (a.continuous_fderiv w1t).continuousOn
 set L := max B 1; have s : 0 < L := lt_of_lt_of_le zero_lt_one (s1H _ _)
 have g : ∀ y, ‖fderiv ℝ φ y‖ ≤ L := fun y => if h : o y ≤ 3 * δ / 4 then (X y (by
  rw [mem_closedBall, s1J]; exact (ak y).trans (by linarith))).trans (s1V _ _)
  else by
   have R : φ =ᶠ[𝓝 y] fun _ => 0 := s1f ((isOpen_Ioi.preimage a0).mem_nhds (not_le.1
    h))
    fun z (M : 3 * δ / 4 < o z) => by dsimp [φ]; rw [ag e (by linarith), sub_self]
   rw [R.fderiv_eq]; simp [s.le]
 obtain ⟨N, hN⟩ := exists_nat_gt (2 * L * ‖q - p‖)
 set m := N + 1; have b : (0 : ℝ) < m := cast_pos.2 N.succ_pos; let n := (m : ℝ)⁻¹ • (q - p)
 have u : L * ‖n‖ ≤ 2⁻¹ := by
  rw [s1U, s1o, s1e (inv_pos.2 b), ← mul_left_comm, inv_mul_le_iff₀ b]
  linarith [show (N : ℝ) + 1 = m by push_cast [m]; ring]
 let r (j : ℕ) (x : E d) := x + φ (x - (p + ((j : ℝ) / m) • (q - p))) • n
 suffices ∀ k ≤ m, ∃ T : E d → E d, ContDiff ℝ ∞ T ∧ Bijective T ∧ (∀ x, o (x - p) ≤ δ / 2 → T x = x
  + ((k : ℝ) / m) • (q - p)) ∧
  (∀ x, (∀ t ∈ Icc (0 : ℝ) 1, δ ≤ o (x - ((1 - t) • p + t • q))) → T x = x) by
  obtain ⟨T, hc, hb, hp', hf⟩ := this m le_rfl
  exact ⟨T, hc, hb, fun x f => by simpa [div_self b.ne'] using hp' x f, hf⟩
 intro k; induction k with
 | zero => exact fun _ => ⟨id, s1u, bijective_id, fun _ _ => by simp, fun _ _ => rfl⟩
 | succ k ih =>
    intro P; obtain ⟨T, D, F, G, H⟩ := ih (Nat.le_of_succ_le P)
    set l := p + ((k : ℝ) / m) • (q - p); have v : Bijective (r k) := jd fun x y => by
     have I := convex_univ.norm_image_sub_le_of_norm_fderiv_le (fun z _ => a.differentiable (by
      simp) z) (fun z _ => g z) (mem_univ (x - l)) (mem_univ (y - l))
     rw [← sub_smul, s1U, s1o, q1f, ← s1o, norm_sub_rev x y]
     rw [sub_sub_sub_cancel_right] at I; exact ((s1l I (s1n
      n)).trans_eq (mul_right_comm _ _ _)).trans (s1l u (s1n _))
    refine ⟨r k ∘ T, (s1u.add ((a.comp (s1u.sub s1d)).smul
     s1d)).comp D, v.comp F, fun x f => ?_, fun x f => ?_⟩
    · simp only [comp_apply, G x f, r, add_sub_add_right_eq_sub, φ, aa e (show o (x - p) ≤ 9 * δ /
       16 by linarith), sub_zero, one_smul]; ext i; simp [n, smul_eq_mul]; field_simp [b.ne']; ring
    · have w : 11 * δ / 16 ≤ o (x - l) := (by linarith : 11 * δ / 16 ≤ δ).trans (by
       have A : (1 - (k : ℝ) / m) • p + ((k : ℝ) / m) • q = l := funext fun i => by
        simp [l, smul_eq_mul]; ring
       simpa [A] using f ((k : ℝ) / m) ⟨by
        positivity, (div_le_one b).2 (Nat.cast_le.2 (Nat.le_of_succ_le P))⟩)
      rw [comp_apply, H x f]; dsimp only [r, φ]; rw [ag e w, sub_self, zero_smul, add_zero]
private lemma kb {d : ℕ} (hd : 2 ≤ d) {c : ℝ} (i : 0 < c) {p q : E d} (hp : o p < c) (hq : o q < c)
 (S : List (E d)) (I : p ∉ S) (M : q ∉ S) : ∃ (w : E d) (δ : ℝ), 0 < δ ∧ (∀ t ∈ Icc (0 : ℝ) 1, o ((1
 - t) • p + t • w) + δ ≤ c) ∧ (∀ t ∈ Icc (0 : ℝ) 1, o ((1 - t) • w + t • q) + δ ≤ c) ∧ (∀ s ∈ S, ∀ t
 ∈ Icc (0 : ℝ) 1, δ ≤ o (s - ((1 - t) • p + t • w))) ∧
  (∀ s ∈ S, ∀ t ∈ Icc (0 : ℝ) 1, δ ≤ o (s - ((1 - t) • w + t • q))) := by
 let n : Fin d := ⟨0, by omega⟩; let g : Fin d := ⟨1, by omega⟩
 have v : n ≠ g := ne_of_val_ne (by norm_num)
 obtain ⟨m, T⟩ : ∃ m : ℝ, |m| ≤ c / 2 ∧ m ≠ p g ∧ m ≠ q g := if z : (0 : ℝ) ≠ p g ∧ (0 : ℝ) ≠ q g
  then ⟨0, by rw [abs_zero]; exact (half_pos i).le, z⟩
  else if h1 : c / 4 ≠ p g ∧ c / 4 ≠ q g then
   ⟨c / 4, by rw [s1e (div_pos i (w1o : (0 : ℝ) < 4))]; linarith only [i], h1⟩
  else ⟨-(c / 4), by rw [abs_neg, s1e (div_pos i (w1o : (0 : ℝ) < 4))]; linarith only [i], by
   rcases not_and_or.1 z with a | a <;> rcases not_and_or.1 h1 with b | b <;>
    (rw [not_ne_iff] at a b; exact ⟨by linarith only [a, b, i], by linarith only [a, b, i]⟩)⟩
 let r (e s : E d) := e n + (s n - e n) * (m - e g) / (s g - e g)
 let B : Finset ℝ := (S.map (r p) ++ S.map (r q)).toFinset
 have A : ((B.card + 1 : ℕ) : ℝ) ≠ 0 := mod_cast Nat.succ_ne_zero B.card
 obtain ⟨u, U, x⟩ := Finset.exists_mem_notMem_of_card_lt_card (s := B) (t := (Finset.range (B.card +
  1)).image
  fun k : ℕ => (k : ℝ) / (B.card + 1 : ℕ) * (c / 2)) (by
  rw [Finset.card_image_of_injective _ fun a b h => Nat.cast_injective (R := ℝ) (by
   exact mul_right_cancel₀ (inv_ne_zero A) (by
    simpa only [div_eq_mul_inv] using mul_right_cancel₀ (half_pos i).ne' h)), card_range]; exact
     Nat.lt_succ_self _)
 have he : |u| ≤ c / 2 := by
  have hB : (0 : ℝ) < (B.card + 1 : ℕ) := cast_pos.2 (Nat.succ_pos _)
  obtain ⟨k, hk, rfl⟩ := Finset.mem_image.1 U
  rw [s1r (s1p (q1i (s1N k) hB.le) (half_pos i).le)]
  exact s1C (half_pos i).le ((div_le_one hB).2 (Nat.cast_le.2
   (Finset.mem_range.1 hk).le))
 let w : E d := update (update 0 n u) g m; have D : o w < c := by
  rw [o, show J w = u ^ 2 + m ^ 2 by
   unfold J; rw [← add_sum_erase _ _ (s1v n), ← add_sum_erase _ _ (mem_erase.2 ⟨v.symm,
    s1v g⟩),
    sum_eq_zero fun j hj => by
     simp [w, (mem_erase.1 hj).1, (mem_erase.1 (mem_erase.1 hj).2).1]]; simp [w, v],
   ← sqrt_sq i.le]
  exact sqrt_lt_sqrt (add_nonneg (s1S u) (s1S m)) (by
   linarith only [sq_abs u ▸ s14 (s1w u) he 2, sq_abs m ▸ s14 (s1w m) T.1 2, sq_pos_of_pos i])
 have F : ∀ e : E d, e ∉ S → m ≠ e g → (∀ s ∈ S, r e s ≠ u) → ∃ δ > 0, ∀ s ∈ S, ∀ t ∈ Icc (0 : ℝ) 1,
  δ ≤ o (s - ((1 - t) • e + t • w)) :=
  fun e N h4 P => by
   have hp' : ∀ s ∈ S, ∀ t ∈ Icc (0 : ℝ) 1, 0 < o (s - ((1 - t) • e + t • w)) :=
    fun s l t _ => a8 (sub_ne_zero.2 fun h => by
     have G : t ≠ 0 := fun z => N (by
      rw [z, sub_zero, one_smul, zero_smul, add_zero] at h; exact h ▸ l)
     have h1 : s g - e g = t * (m - e g) := by have := congrFun h g; simp [w] at this; linarith
     have z : s n - e n = t * (u - e n) := by have := congrFun h n; simp [w, v] at this; linarith
     exact P s l (by dsimp only [r]; rw [h1, z, mul_assoc, mul_div_mul_left _ _ G,
       mul_div_cancel_right₀ _ (sub_ne_zero.2 h4), s11]))
   clear I M N P A U x B; induction S with
   | nil => exact ⟨1, one_pos, fun _ h => (List.not_mem_nil h).elim⟩
   | cons s L ih =>
      obtain ⟨t0, G, h5⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.2 (zero_le_one' ℝ)) (a0.comp
       ((s1c (y := s)).sub (((s1c.sub s1F).smul
       (s1c (y := e))).add (s1F.smul (s1c (y :=
       w)))))).continuousOn
      obtain ⟨h7, X, h8⟩ := ih fun s' h _ f => hp' s' (List.mem_cons_of_mem s h) _ f; exact ⟨min (o
       (s - ((1 - t0) • e + t0 • w))) h7, lt_min (hp' s List.mem_cons_self t0 G) X, fun s' l' t f =>
       (List.mem_cons.1 l').elim (fun eq => by rw [eq]; exact (s1M _ _).trans (h5 f)) fun h
       => (s1G _ _).trans (h8 s' h t f)⟩
 obtain ⟨h9, h2, ha⟩ := F p I T.2.1 fun s l h => x (List.mem_toFinset.2 (List.mem_append_left _
  (List.mem_map.2 ⟨s, l, h⟩)))
 obtain ⟨hb, h3, hc⟩ := F q M T.2.2 fun s l h => x (List.mem_toFinset.2 (List.mem_append_right _
  (List.mem_map.2 ⟨s, l, h⟩)))
 have H : ∀ {a b : E d} {t : ℝ}, t ∈ Icc (0 : ℝ) 1 → o ((1 - t) • a + t • b) ≤ max (o a) (o b) :=
  fun {a b t} f =>
  (ai _ _).trans (by
   rw [a5, a5, s1r (by linarith [f.2]), s1r f.1]
   have f1 := f.1; have f2 := f.2;
    linarith only [s1a (s1V (o a) (o b)) (s1W.2 f2), s1a (s1H (o a) (o b)) f1])
 set δ := min (min (c - max (o p) (o w)) (c - max (o w) (o q))) (min h9 hb)
 exact ⟨w, δ, lt_min (lt_min (sub_pos.2 (max_lt hp D)) (sub_pos.2 (max_lt D hq))) (lt_min h2 h3),
  fun t f => by
   linarith only [H (a := p) (b := w) f, (s1M _ _).trans (s1M _ _) (a := δ)],
  fun t f => by
   linarith only [H (a := w) (b := q) f, (s1M _ _).trans (s1G _ _) (a := δ)],
  fun s l t f => ((s1G _ _).trans (s1M _ _)).trans (ha s l t f),
  fun s l t f => ((s1G _ _).trans (s1G _ _)).trans ((show (1 - (1 - t)) • q + (1 - t) • w =
   (1 - t) • w + t • q by ext; simp only [s1B, s1i, smul_eq_mul]; ring) ▸
   hc s l (1 - t) ⟨s1W.2 f.2, sub_le_self 1 f.1⟩)⟩
private lemma fg {d : ℕ} (hd : 2 ≤ d) {g : ℝ} (k : 0 < g) : ∀ (N : ℕ) (p c : Fin N → E d) (f : List
 (E d)), Injective p → Injective c → (∀ i j, p i ≠ c j) → (∀ l, p l ∉ f) → (∀ l, c l ∉ f) → (∀ l, o
 (p l) < g) → (∀ l, o (c l) < g) → ∃ r0 > 0, ∀ r, 0 < r → r ≤ r0 → ∃ T : E d → E d, ContDiff ℝ ∞ T ∧
 Bijective T ∧ (∀ x, g ≤ o x → T x = x) ∧ (∀ s ∈ f, ∀ x, o (x - s) ≤ r → T x = x) ∧ (∀ l x, o (x - p
 l) ≤ r → T x = x + (c l - p l))
 | 0, _, _, _, _, _, _, _, _, _, _ => ⟨1, one_pos, fun _ _ _ =>
    ⟨id, s1u, bijective_id, fun _ _ => rfl, fun _ _ _ _ => rfl, fun i => Fin.elim0 i⟩⟩
 | n + 1, p, c, f, hpi, hci, hpc, hpO, hcO, hpin, hcin => by
    let p' (i : Fin n) := p i.castSucc; let c' (i : Fin n) := c i.castSucc
    let m := p (last n); let v := c (last n)
    let S := f ++ (List.finRange n).map p' ++ (List.finRange n).map c'
    have q : ∀ {z}, z ∈ S ↔ z ∈ f ∨ (∃ i, p' i = z) ∨ ∃ i, c' i = z := by simp [S]
    obtain ⟨w, δ, hdl, hpwR, hwqR, hpwS, hwqS⟩ := kb hd k (hpin _) (hcin _) S (fun h => (q.1 h).elim
     (hpO _) fun h => h.elim (fun ⟨i, e⟩ => s10 i (hpi e)) fun ⟨_, e⟩ => hpc _ _
     e.symm) (fun h => (q.1 h).elim (hcO _) fun h => h.elim (fun ⟨_, e⟩ => hpc _ _ e) fun ⟨i, e⟩ =>
     s10 i (hci e)); obtain ⟨T1, M, P, R, F⟩ := js m w (half_pos hdl)
    obtain ⟨T2, U, X, h0, G⟩ := js w v (half_pos hdl)
    have y : ∀ s ∈ S, ∀ x, o (x - s) ≤ δ / 2 → T2 (T1 x) = x := fun s A x u => by
     have hf : ∀ {a b}, (∀ t ∈ Icc (0 : ℝ) 1, δ ≤ o (s - ((1 - t) • a + t • b))) →
      ∀ t ∈ Icc (0 : ℝ) 1, δ / 2 ≤ o (x - ((1 - t) • a + t • b)) := fun {a b} h t D => by
      have h2 := ai (s - x) (x - ((1 - t) • a + t • b))
      have h8 : δ ≤ o (s - ((1 - t) • a + t • b)) := h t D; rw [q1g, c3 s x] at h2; linarith
     rw [F x (hf (hpwS s A)), G x (hf (hwqS s A))]
    obtain ⟨r1, h1, H⟩ := fg hd k n p' c' (m :: v :: f) (fun _ _ h => Fin.castSucc_injective n (hpi
     h)) (fun _ _ h => Fin.castSucc_injective n (hci h)) (fun _ _ => hpc _ _) (fun i h => by
     rcases by
      simpa using h with h | h | h; exacts [s10 i (hpi h), hpc _ _ h, hpO _ h])
       (fun i h => by
       rcases by
        simpa using h with h | h | h; exacts [hpc _ _ h.symm, s10 i (hci h), hcO _
         h]) (fun _ => hpin _) (fun _ => hcin _)
    refine ⟨min r1 (δ / 4), lt_min h1 (by linarith), fun r hr B => ?_⟩
    have h9 : r ≤ δ / 4 := B.trans (s1G _ _)
    obtain ⟨T', h3, h4, h5, I, h7⟩ := H r hr (B.trans (s1M _ _))
    refine ⟨T2 ∘ T1 ∘ T', U.comp (M.comp h3), X.comp (P.comp h4), fun x u => ?_,
     fun s A x u => by simpa [I s (by simp [A]) x u] using y s (q.2 (inl A)) x (by linarith),
     lastCases (fun x u => ?_) fun i x u => ?_⟩
    · simp only [comp_apply, h5 x u]
      rw [F x fun t D => by
       have := ai (x - ((1 - t) • m + t • w)) ((1 - t) • m + t • w); rw [s16] at this;
        linarith [hpwR t D],
       G x fun t D => by
        have := ai (x - ((1 - t) • w + t • v)) ((1 - t) • w + t • v); rw [s16] at this;
         linarith [hwqR t D]]
    · have L : o (x - m) ≤ δ / 2 / 2 := by linarith
      rw [comp_apply, comp_apply, I m (by simp) x u, R x L, h0 _ (by
       rwa [show x + (w - m) - w = x - m from funext fun j => by simp [m]; ring])]
      exact funext fun j => by simp [m, v]; ring
    · simp only [comp_apply, h7 i x u]
      exact y (c' i) (q.2 (inr (inr ⟨i, rfl⟩))) _ (by
       rw [show x + (c' i - p' i) - c' i = x - p' i from funext fun j => by simp [p', c']; ring];
        linarith)
private lemma ix {d N : ℕ} (hd : 2 ≤ d) {q a : ℝ} (y : 0 < q) (g : 0 < a) (p c : Fin N → E d) (r : ∀
 l, o (p l) + 2 * a ≤ q) (e : ∀ l1 l2, l1 ≠ l2 → 4 * a ≤ o (p l1 - p l2)) (z : ∀ l, o (c l) < q) (v
 : Injective c) (L : ∀ i j, p i ≠ c j) : ∃ r0 > 0, ∀ b, 0 < b → b ≤ r0 → ∃ G : E d → E d, ContDiff ℝ
 ∞ G ∧ Bijective G ∧ (∀ x, q ≤ o x → G x = x) ∧
  (∀ l x, o (x - p l) ≤ 3 * a / 2 → G x = c l + (b / a) • (x - p l)) := by
 obtain ⟨r1, hb, P⟩ := fg hd y N p c [] (fun i j h => by_contra fun n => by
  have := e i j n; simp [h, a4] at this; linarith) v L (by simp) (by simp) (fun l => by
   linarith [r l]) z
 refine ⟨min (a / 2) (2 * r1 / 3), lt_min (half_pos g)
  (div_pos (mul_pos two_pos hb) (w1o : (0 : ℝ) < 3)),
  fun b M A => ?_⟩
 set f := b / a; have u : 0 < f := div_pos M g
 have F : f < 1 := (div_lt_one g).2 (by linarith [A.trans (s1M _ _)])
 obtain ⟨T1, R, T, U, _, X⟩ := P (3 * b / 2) (by linarith) (by
  linarith [A.trans (s1G _ _)])
 have H : ∀ k (s : k ≤ N), ∃ S : E d → E d, ContDiff ℝ ∞ S ∧ Bijective S ∧ (∀ x, (∀ l : Fin k, 2 * a
  ≤ o (x - p ⟨l.1, l.2.trans_le s⟩)) → S x = x) ∧ ∀ (l : Fin k) x, o (x - p ⟨l.1, l.2.trans_le s⟩) ≤
  3 * a / 2 → S x = p ⟨l.1, l.2.trans_le s⟩ + f • (x - p ⟨l.1, l.2.trans_le s⟩) := fun k => by
  induction k with
  | zero => exact fun _ => ⟨id, s1u, bijective_id, fun _ _ => rfl, fun l => Fin.elim0 l⟩
  | succ k ih =>
     intro s; obtain ⟨S0, h0, h1, B, h2⟩ := ih (Nat.le_of_succ_le s); let t : Fin N := ⟨k, s⟩
     obtain ⟨Sk, h3, h4, h5, D⟩ := kf (p t) g u F
     refine ⟨Sk ∘ S0, h3.comp h0, h4.comp h1, fun x m => by
      rw [comp_apply, B x fun l => m l.castSucc, D x (by
       linarith [show 2 * a ≤ o (x - p t) from m (last k)])],
      lastCases (fun x m => by
       rw [comp_apply, B x fun l => by
        have I := bz (p t) x (p ⟨l.1, l.2.trans s⟩); rw [c3 (p t) x] at I
        have hs := e t ⟨l.1, l.2.trans s⟩ (ne_of_val_ne l.2.ne')
        have m' : o (x - p t) ≤ 3 * a / 2 := m; linarith, h5 x m]; rfl)
      fun l x m => by
       let w := p ⟨l.1, l.2.trans s⟩; rw [comp_apply, h2 l x m]; refine D _ ?_
       have I := ai (w + f • (x - w) - p t) (-(f • (x - w)))
       rw [show w + f • (x - w) - p t + -(f • (x - w)) = w - p t from funext fun j => by
        simp; ring,
        cr, a5, s1e u] at I
       have he := e ⟨l.1, l.2.trans s⟩ t (ne_of_val_ne l.2.ne); have h0 := a6 (x - w)
       change o (x - w) ≤ _ at m; nlinarith only [I, he, m, u, F, g, h0]⟩
 obtain ⟨S, h7, h8, h9, ha⟩ := H N le_rfl
 refine ⟨T1 ∘ S, R.comp h7, T.comp h8, fun x m => by
  simp [h9 x fun l => by
   have := ai (x - p l) (p l); rw [s16] at this; linarith [r l], U x m],
  fun l x m => by
   rw [comp_apply, ha l x m, X l _ (by
    rw [s1j, a5, s1e u]
    exact (s1a m u.le).trans_eq (by dsimp [f]; field_simp [g.ne']))]
   ext; simp; ring⟩
private noncomputable def fq (N : ℕ) (y : E 6) : E 6 := (1 - as (2 * N) (3 * N) (o y)) • y + as (2 *
 N) (3 * N) (o y) • c5 N y
private lemma l3 {N : ℕ} (g : 1 ≤ N) : ContDiff ℝ ∞ (fq N) := s1s.2 fun y => by
  have f : (0 : ℝ) < N := cast_pos.2 g; rcases lt_or_ge (o y) (2 * N) with h | h
  · exact s1X.congr_of_eventuallyEq (s1f ((a0).continuousAt.eventually
     (s1z h))
     fun z (l : o z < 2 * (N : ℝ)) => by simp [fq, aa (show (2 : ℝ) * N < 3 * N by linarith) l.le])
  · have c : y ≠ 0 := fun e => by rw [e, a4] at h; linarith
    have b := a9 c; have a := (a8 c).ne'; have d := (ad (2 * N) (3 * N)).contDiffAt.comp y b
    exact ((s1b.sub d).smul s1X).add (d.smul (ek ((s1b.div b
     a).smul bb.contDiffAt) (s1b.add (s1b.mul ((s1t ℝ ℝ
     5).contDiffAt.div b a)))))
private lemma k1 {N : ℕ} (a : 1 ≤ N) {y : E 6} (b : o y ≤ 2 * N) : fq N y = y := by
 have h : (2 : ℝ) * N < 3 * N := by linarith [show (0 : ℝ) < N from cast_pos.2 a]
 simp [fq, aa h b]
private lemma ls {N : ℕ} (a : 1 ≤ N) {y : E 6} (b : 3 * N ≤ o y) : fq N y = c5 N y := by
 have h : (2 : ℝ) * N < 3 * N := by linarith [show (0 : ℝ) < N from cast_pos.2 a]
 simp [fq, ag h b]
private lemma jf {N : ℕ} (A : 8 ≤ N) (a : Fin N → E 5) (B : ∀ l, ‖a l‖ ≤ 5 / 2)
 {y : E 6} (D : ∀ l, y ≠ aq a l) (l : Fin N) : fq N y ≠ aq a l := by
 have p : (8 : ℝ) ≤ N := mod_cast A; rcases le_or_gt (o y) (2 * N) with h | h
 · rw [k1 (by omega) h]; exact D l
 intro n; set s := as (2 * N) (3 * N) (o y); have c : 0 ≤ s := am _ _ _; have b : s ≤ 1 := aj _ _ _
 have e : 0 < o y := by linarith
 have d := congrFun n 5
 simp only [fq, c5, aq, s1B, s1i, smul_eq_mul, show (5 : Fin 6) = last 5 from
  rfl, s1h] at d; have q : (l : ℝ) + 1 ≤ N := mod_cast l.2
 rcases le_or_gt (o y / 2) (y 5) with H | F
 · have r : (1 / 2 : ℝ) ≤ y 5 / o y := (s1R e).2 (by linarith)
   have t : (1 - s) * N ≤ (1 - s) * y 5 := s1a (by linarith) (s1W.2 b)
   have u : s * N ≤ s * ((N : ℝ) / 2 + 2 * N * (y 5 / o y)) := s1a (by
    nlinarith only [p, r]) c; have v : (1 - s) * (N : ℝ) + s * N = N := by ring
   have d' : (1 - s) * y 5 + s * ((N : ℝ) / 2 + 2 * N * (y 5 / o y)) = (l : ℝ) + 1 / 2 := d
   linarith
 rcases le_or_gt (y 5) (-(o y / 2)) with I | G
 · have r : y 5 / o y ≤ -1 / 2 := (s1x e).2 (by linarith)
   have w : (0 : ℝ) ≤ l := s1N l.1; have t : (1 - s) * y 5 ≤ (1 - s) * (-(N : ℝ)) :=
    s1a (by linarith) (s1W.2 b); have u : s * ((N : ℝ) / 2 + 2 * N * (y
     5 / o y)) ≤ s * (-(N : ℝ) / 2) := s1a (by nlinarith only [p, r]) c
   have v : (1 - s) * (-(N : ℝ)) + s * (-(N : ℝ) / 2) ≤ 0 := by nlinarith only [p, c, b]
   have d' : (1 - s) * y 5 + s * ((N : ℝ) / 2 + 2 * N * (y 5 / o y)) = (l : ℝ) + 1 / 2 := d
   linarith
 have f : a l = (1 - s + s * (8 / o y)) • Q y :=
  funext fun i => by simpa [fq, c5, aq, Q, add_mul, mul_assoc] using (congrFun n i.castSucc).symm
 have x : 8 ≤ (1 - s + s * (8 / o y)) * o y := by
  rw [show (1 - s + s * (8 / o y)) * o y = (1 - s) * o y + 8 * s by field_simp [e.ne']]
  linarith [s1p (s1W.2 b) (show (0 : ℝ) ≤ o y - 8 by linarith)]
 have j : J (a l) ≤ 125 / 4 := (sum_le_sum (g := fun _ => (25 / 4 : ℝ)) fun i _ => by
  have hi : |a l i| ≤ 5 / 2 := (s1I (a l) i).trans (B l)
  nlinarith only [hi, sq_abs (a l i), s1w (a l i)]).trans (by norm_num)
 rw [f, bi] at j; have k : 3 / 4 * J y < J (Q y) := by nlinarith only [F, G, e, a7 y, db y]
 have z : (64 : ℝ) ≤ (1 - s + s * (8 / o y)) ^ 2 * J y := by
  rw [← a7, ← mul_pow]; linarith [mul_self_le_mul_self (by norm_num : (0 : ℝ) ≤ 8) x]
 have m : 0 < (1 - s + s * (8 / o y)) ^ 2 := by nlinarith only [z, bv y]
 linarith [s1K k m]
private lemma ke (s S : ℕ) (d : 0 < S) (x : E 5) : (∑ q : Fin S × (Fin 5 → Fin (5 * (2 ^ s - 1) +
 1)), ((1 / (S : ℝ)) * ∏ i, c8 s (q.2 i).1) * spline5 ((1 / (2 : ℝ) ^ s)⁻¹ • (x - fun i => (1 / (2 :
 ℝ) ^ s) * ((q.2 i).1 - 5 / 2 * ((2 : ℝ) ^ s - 1))))) =
 spline5 x := by
 have b : (S : ℝ) ≠ 0 := Nat.cast_ne_zero.2 d.ne'
 rw [Fintype.sum_prod_type_right]; simp only [sum_const, card_univ, card_fin, nsmul_eq_mul, ←
  mul_assoc, mul_one_div_cancel b, one_mul]
 have a : (∑ k : Fin 5 → Fin (5 * (2 ^ s - 1) + 1), (∏ i : Fin 5, c8 s (k i).1) * spline5 ((1 / (2 :
  ℝ) ^ s)⁻¹ • (x - fun i => (1 / (2 : ℝ) ^ s) * ((k i).1 - 5 / 2 * ((2 : ℝ) ^ s - 1))))) = ∑ k : Fin
  5 → Fin (5 * (2 ^ s - 1) + 1), ∏ i : Fin 5, c8 s (k i).1 * bSpline4 ((2 : ℝ) ^ s * x i + 5 / 2 *
  ((2 : ℝ) ^ s - 1) - (k i).1) :=
  sum_congr rfl fun k _ => by
   change (∏ i : Fin 5, c8 s (k i).1) * (∏ i : Fin 5, bSpline4 _) = _
   rw [← Finset.prod_mul_distrib]
   refine Finset.prod_congr rfl fun i _ => congrArg (fun t => c8 s (k i).1 * bSpline4 t) ?_
   change ((1 : ℝ) / (2 : ℝ) ^ s)⁻¹ * (x i - (1 : ℝ) / (2 : ℝ) ^ s * ((k i).1 - 5 / 2 * ((2 : ℝ) ^ s
    - 1))) = _; have c : ((2 : ℝ) ^ s) ≠ 0 := pow_ne_zero s two_ne_zero
   field_simp [c]; ring
 rw [a, ← Fintype.prod_sum fun (i : Fin 5) (m : Fin (5 * (2 ^ s - 1) + 1)) => c8 s m.1 * bSpline4
  ((2 : ℝ) ^ s * x i + 5 / 2 * ((2 : ℝ) ^ s - 1) - m.1)]
 refine (Finset.prod_congr rfl fun i _ => (Fin.sum_univ_eq_sum_range (fun m => c8 s m * bSpline4 ((2
  : ℝ) ^ s * x i + 5 / 2 * ((2 : ℝ) ^ s - 1) - m)) _).trans (kd s (x i)).symm).trans ?_
 rfl
private lemma i6 {m : ℕ} {q c : E m} {R : ℝ} (h : o (q - c) < R) : {z | o (z - c) < R} ∈ 𝓝 q :=
 (isOpen_lt ((a0).comp (s1F.sub s1c)) s1c).mem_nhds h
private lemma exists_blockMap : ∃ (N : ℕ) (d e : ℝ) (a : Fin N → E 5) (G : Fin N → ℝ) (p : Fin N → E
 9) (B : E 9 → E 5 × E 5 × ℝ), 0 < N ∧ 0 < d ∧ d ≤ 1 / 2 ∧ 0 < e ∧ e ≤ 1 / 16 ∧ d / e = 1 / 4 ∧ (∀
 l, ‖a l‖ ≤ 5 / 2) ∧ (∀ l, 0 < G l ∧ G l ≤ (1 / 2 : ℝ) * d ^ 2) ∧ (∀ l, o (p l) + 2 * e ≤ 1 / 2) ∧
 (∀ w A, w ≠ A → 4 * e ≤ o (p w - p A)) ∧ (∀ q, (∀ l, 4 * e / 5 < o (q - p l)) → ContDiffAt ℝ 2 B q
 ∧ IsContactMapAt B q) ∧ (∀ q, 7 / 8 ≤ o q → B q = pillowLift (suspHopf q)) ∧ (∀ l q, 4 * e / 5 < o
 (q - p l) → o (q - p l) ≤ 5 * e / 4 →
   B q = jetGauge (a l) d (G l) (ba d a G l) (pillowLift (suspHopf (q - p l)))) := by
 obtain ⟨s, L, S, N, k, d, e, hf, du, hu, gc, dy, ab, hb, hw, ac, I, hlam_eq, hh, n, a3, e0⟩ : ∃ (s
  L S N k : ℕ) (d e : ℝ), 0 < S ∧ (1 : ℝ) / S = 1 / 2 * d ^ 2 ∧ 0 < k ∧ k % 2 = 0 ∧ S % 2 = 0 ∧ 4 *
  e = 1 / (4 * (k : ℝ)) ∧ L = 5 * (2 ^ s - 1) + 1 ∧ N = S * L ^ 5 ∧ 8 ≤ N ∧ N ≤ k ^ 9 ∧ d = 1 / (2 :
  ℝ) ^ s ∧ d ≤ 1 / 2 ∧ 0 < e ∧ e ≤ 1 / 16 ∧ d / e = 1 / 4 :=
  have h2p (a b : ℕ) (h : a ≤ b) : 2 ^ a ≤ 2 ^ b := Nat.pow_le_pow_right (by omega) h
  have hL4 : 5 * (2 ^ 41 - 1) + 1 ≤ 2 ^ 44 := by
   have := Nat.two_pow_pos 41
   rw [show 44 = 3 + 41 from rfl, pow_add, show 2 ^ 3 = 8 from rfl]; omega
  ⟨41, 5 * (2 ^ 41 - 1) + 1, 2 ^ 83, 2 ^ 83 * (5 * (2 ^ 41 - 1) + 1) ^ 5, 2 ^ 35,
   1 / (2 : ℝ) ^ 41, 1 / (16 * ((2 ^ 35 : ℕ) : ℝ)), Nat.two_pow_pos 83,
   by norm_num,
   Nat.two_pow_pos 35, Nat.dvd_iff_mod_eq_zero.1 (dvd_pow_self 2 (by omega)),
   Nat.dvd_iff_mod_eq_zero.1 (dvd_pow_self 2 (by omega)), by push_cast; ring, rfl, rfl,
   ((show 8 = 2 ^ 3 from rfl) ▸ h2p 3 83 (by omega)).trans
    (Nat.le_mul_of_pos_right _ (Nat.one_le_pow 5 _ (by omega))),
   (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hL4 5)).trans
    (by rw [← pow_mul, ← pow_add, ← pow_mul 2 35 9]; exact h2p (83 + 44 * 5) (35 * 9) (by omega)),
   rfl, q1k two_pos (le_self_pow₀ one_le_two (by omega)),
   one_div_pos.2 (mul_pos (w1o : (0 : ℝ) < 16) (mod_cast Nat.two_pow_pos 35)),
   q1k (w1o : (0 : ℝ) < 16) (le_mul_of_one_le_right (w1u : (0 : ℝ) ≤ 16) (mod_cast
    Nat.one_le_two_pow)),
   by norm_num⟩
 have U : 0 < N := by omega
 have aw : (0 : ℝ) < (2 : ℝ) ^ s := pow_pos two_pos s
 have M : 0 < d := hlam_eq ▸ one_div_pos.2 aw; have hd : (0 : ℝ) < k := cast_pos.2 hu
 have gi : (8 : ℝ) ≤ N := mod_cast ac; have hj : (0 : ℝ) < N := cast_pos.2 U
 have b1 : ∀ {a b : ℕ}, a ≠ b → (1 : ℝ) ≤ |(a : ℝ) - b| := fun {a b} h => by
  rcases lt_or_gt_of_ne h with h | h
  · exact (by linarith only [show (a : ℝ) + 1 ≤ b from mod_cast h] : (1 : ℝ) ≤ b - a).trans
     ((le_abs_self _).trans_eq (q1f (b : ℝ) a))
  · exact (by linarith only [show (b : ℝ) + 1 ≤ a from mod_cast h] : (1 : ℝ) ≤ a - b).trans
     (le_abs_self _)
 let eN : Fin N ≃ Fin S × (Fin 5 → Fin L) := (Fintype.equivFinOfCardEq (by simp [hw])).symm
 let a (l : Fin N) (i : Fin 5) : ℝ := d * (((eN l).2 i : ℝ) - 5 / 2 * ((2 : ℝ) ^ s - 1))
 let G (l : Fin N) : ℝ := (1 / (S : ℝ)) * ∏ i : Fin 5, c8 s ((eN l).2 i).1
 have b2 : ∀ l, ‖a l‖ ≤ 5 / 2 - 5 / 2 * d := fun l => (s1q (by linarith only [hh])).2 fun
  i => by
  have b4 : (((eN l).2 i : ℕ) : ℝ) ≤ 5 * ((2 : ℝ) ^ s - 1) := by
   have : ((eN l).2 i : ℕ) ≤ 5 * (2 ^ s - 1) := Nat.le_of_lt_succ (hb ▸ ((eN l).2 i).2)
   rw [← show ((5 * (2 ^ s - 1) : ℕ) : ℝ) = 5 * ((2 : ℝ) ^ s - 1) by
    rw [Nat.cast_mul, Nat.cast_sub Nat.one_le_two_pow]; norm_num]; exact_mod_cast this
  rw [s1o, show 5 / 2 - 5 / 2 * d = d * (5 / 2 * ((2 : ℝ) ^ s - 1)) by
   rw [hlam_eq, one_div]; linear_combination -(5 / 2 : ℝ) * s1Z aw.ne', abs_mul, s1e M]
  have h0 : (0 : ℝ) ≤ (((eN l).2 i : ℕ) : ℝ) := s1N _
  have gm : (1 : ℝ) ≤ (2 : ℝ) ^ s := one_le_pow₀ one_le_two
  exact s1a (abs_le.2 ⟨by linarith only [h0, gm], by linarith only [b4]⟩) M.le
 have a1 : ∀ l, ‖a l‖ ≤ 5 / 2 := fun l => (b2 l).trans (by linarith only [M])
 have ew : ∀ l, 0 < G l ∧ G l ≤ 1 / 2 * d ^ 2 := fun l => by
  have hf' : (0 : ℝ) < S := cast_pos.2 hf; have a2 : ∀ i : Fin 5, 0 < c8 s ((eN l).2 i).1 ∧ c8 s
   ((eN l).2 i).1 ≤ 1 := fun i => ⟨m7 (Nat.le_of_lt_succ (hb ▸ ((eN l).2 i).2)), mb s _⟩
  refine ⟨mul_pos (one_div_pos.2 hf') (Finset.prod_pos fun i _ => (a2 i).1), ?_⟩
  dsimp only [G]; rw [du];
   exact mul_le_of_le_one_right (s1p (w1r 2) (s1S d)) (prod_induction _ (fun x =>
   0 ≤ x ∧ x ≤ 1) (fun _ _ P h2 => ⟨s1p P.1 h2.1, mul_le_one₀ P.2 h2.1 h2.2⟩) ⟨zero_le_one,
   le_rfl⟩ fun i _ => ⟨(a2 i).1.le, (a2 i).2⟩).2
 have b8 : ∀ x, spline5 x = ∑ l, G l * spline5 (d⁻¹ • (x - a l)) := fun x => by
  let eL : Fin L ≃ Fin (5 * (2 ^ s - 1) + 1) := finCongr hb
  let eM : Fin N ≃ Fin S × (Fin 5 → Fin (5 * (2 ^ s - 1) + 1)) := eN.trans (Equiv.prodCongr
   (Equiv.refl _) (Equiv.piCongrRight fun _ => eL)); symm; rw [← eM.symm.sum_comp]
  exact (sum_congr rfl fun q _ => by simp [eM, eL, G, a, hlam_eq]).trans (ke s S hf x)
 let X : Fin (k ^ 9) ≃ (Fin 9 → Fin k) := (Fintype.equivFinOfCardEq (by simp)).symm
 let p (l : Fin N) (i : Fin 9) : ℝ := -1 / 8 + ((X ⟨l.1, l.2.trans_le I⟩ i : ℝ) + 1 / 2) / (4 * k)
 have h3 : ∀ l, o (p l) + 2 * e ≤ 1 / 2 := fun l => by
  have hn : ‖p l‖ ≤ 1 / 8 := (s1q (w1r 8)).2 fun i => by
   have hm : ((X ⟨l.1, l.2.trans_le I⟩ i : ℕ) : ℝ) + 1 ≤ k := mod_cast (X _ i).2
   have h0 : (0 : ℝ) ≤ (X ⟨l.1, l.2.trans_le I⟩ i : ℕ) := s1N _
   have bf : (0 : ℝ) < 4 * k := mul_pos w1o hd
   have hq1 := q1i (add_nonneg h0 (w1r 2)) bf.le
   have hq2 : (((X ⟨l.1, l.2.trans_le I⟩ i : ℕ) : ℝ) + 1 / 2) / (4 * k) ≤ 1 / 4 :=
    (s1x bf).2 (by linarith only [hm])
   dsimp only [p]; rw [s1o, abs_le]
   exact ⟨by linarith only [hq1], by linarith only [hq2]⟩
  have hb9 := w1z ▸ bo (p l); linarith only [hn, hb9, a3]
 have hk : ∀ w A, w ≠ A → 4 * e ≤ o (p w - p A) := fun w A fy => by
  obtain ⟨i, hi⟩ := ne_iff.1 fun h => fy (Fin.ext (Fin.mk.inj (X.injective h)))
  refine (le_trans ?_ (bq (p w - p A) i))
  have hd : (0 : ℝ) < 4 * k := mul_pos w1o hd
  have f0 : p w i - p A i = (((X ⟨w.1, w.2.trans_le I⟩ i).1 : ℝ) - (X ⟨A.1, A.2.trans_le I⟩ i).1) /
   (4 * k) := by dsimp [p]; ring
  rw [s1m, f0, abs_div, s1e hd, ab]; exact q1e (b1 (Fin.val_ne_of_ne hi)) hd.le
 let t (l : Fin N) : ℝ := ((l : ℝ) + 1) / (2 * ((N : ℝ) + 1))
 let T (l : Fin N) : E 9 := snoc 0 (t l); let c6 (l : Fin N) : E 6 := snoc 0 (t l)
 have r : (0 : ℝ) < 2 * ((N : ℝ) + 1) := mul_pos two_pos (add_pos hj one_pos)
 have h4 : ∀ l, 0 < t l ∧ t l ≤ 1 / 2 := fun l => ⟨div_pos (Nat.cast_add_one_pos l.1) r,
  (s1x r).2 (by
   linarith only [show (l : ℝ) + 1 ≤ N from mod_cast l.2])⟩
 have bl : ∀ w A, w ≠ A → 1 / (2 * ((N : ℝ) + 1)) ≤ |t w - t A| := fun w A h => by
  rw [show t w - t A = ((w : ℝ) - A) / (2 * ((N : ℝ) + 1)) by
   dsimp [t]; ring, abs_div, s1e r]
  exact q1e (b1 (Fin.val_ne_of_ne h)) r.le
 have bw : ∀ {m} l, o (snoc (0 : E m) (t l)) = t l := fun l => by
  simp [o, J, s1A, sqrt_sq (h4 l).1.le]
 obtain ⟨r0, af,
  e1⟩ := ix (by omega) (w1p 7 8) n p T (fun l => by linarith only [h3 l, n]) hk
  (fun l => by linarith only [bw (m := 8) l, (h4 l).2])
  (fun a b h => Fin.ext (Nat.cast_injective (R := ℝ) (by
   have P : t a = t b := (s1h _ _).symm.trans ((congrFun h (last 8)).trans (s1h _ _))
   dsimp only [t] at P;
    linarith only [mul_right_cancel₀ r.ne' ((div_eq_div_iff r.ne' r.ne').1 P)])))
  fun i j h => by
   have h0 : p i 0 = 0 := (congrFun h 0).trans (s1k (α := fun _ : Fin 9 => ℝ) _ _ 0)
   have he : 2 * (X ⟨i.1, i.2.trans_le I⟩ 0).1 + 1 = k := by
    exact_mod_cast (show (2 * ((X ⟨i.1, i.2.trans_le I⟩ 0).1 : ℝ) + 1) = k by
     dsimp only [p] at h0
     have h1 := congrArg (· * (4 * (k : ℝ))) (show ((X ⟨i.1, i.2.trans_le I⟩ 0 : ℝ) +
      1 / 2) / (4 * k) = 1 / 8 by linarith only [h0])
     rw [div_mul_cancel₀ _ (mul_pos (w1o : (0 : ℝ) < 4) hd).ne'] at h1
     linarith only [h1])
   omega
 let u := min r0 (1 / (16 * ((N : ℝ) + 1)))
 have D : 0 < u := lt_min af (one_div_pos.2 (mul_pos w1o (add_pos hj one_pos)))
 have hp : u ≤ 1 / (16 * ((N : ℝ) + 1)) := s1G _ _
 have f1 : u ≤ 1 / 16 := hp.trans (q1k w1o (by linarith only [hj]))
 have ca : ∀ w A, w ≠ A → 4 * u ≤ |t w - t A| := fun w A h =>
  ((s1a hp w1u).trans (by
   rw [mul_one_div, div_le_div_iff₀ (mul_pos w1o (add_pos hj one_pos)) r]
   linarith only [hj])).trans (bl w A h)
 obtain ⟨G1, e2, hx, hy, hz⟩ := e1 u D (s1M _ _)
 obtain ⟨e4, e5, e8, ea⟩ := kk t D (fun l => by rw [s1e (h4 l).1]; linarith only [(h4 l).2, f1]) ca
 have hr : ∀ l, o (aq a l) ≤ N + 6 := fun l => by
  rw [← sqrt_sq (add_nonneg hj.le w1u)]; refine s1Q ?_
  have i0 : J (a l) ≤ 125 / 4 := (sum_le_sum (g := fun _ : Fin 5 => (5 / 2 : ℝ) ^ 2) fun i _ => by
   rw [sq_le_sq, s1e (w1p 5 2)]; exact (s1I (a l) i).trans
    (a1 l)).trans (by norm_num)
  have hl : (l : ℝ) + 1 ≤ N := mod_cast l.2
  rw [db, show Q (aq a l) = a l from funext fun _ => by
   simp [Q, aq],
   show aq a l 5 = (l : ℝ) + 1 / 2 from s1h _ _]; have h0 := s1N (α := ℝ) l.1;
     nlinarith only [i0, hl, h0]
 obtain ⟨r0', af', ec⟩ := ix (by omega) (w1p 7 8) D c6 (fun l => (4 * (N :
  ℝ))⁻¹ • aq a l) (fun l => by linarith only [bw (m := 5) l, (h4 l).2, f1])
  (fun w A h => (ca w A h).trans (by
   have P := bq (c6 w - c6 A) (last 5)
   simpa only [c6, s1m, s1h] using P))
  (fun l => by
   have cb : (0 : ℝ) < 4 * N := mul_pos w1o hj
   rw [a5, s1e (inv_pos.2 cb), inv_mul_eq_div, div_lt_iff₀ cb]; linarith only [hr l, gi])
  (fun w A h => Fin.ext (Nat.cast_injective (R := ℝ) (by
   have P := mul_left_cancel₀ (inv_ne_zero (mul_pos (w1o : (0 : ℝ) < 4) hj).ne')
    (congrFun h (last 5))
   rw [aq, aq, s1h, s1h] at P; linarith only [P])))
  fun i j h => by
   have h5 : t i = (4 * (N : ℝ))⁻¹ * ((j : ℝ) + 1 / 2) := by
    simpa only [c6, aq, s1i, smul_eq_mul, s1h] using congrFun h (last 5)
   have he : 4 * N * (i.1 + 1) = (2 * j.1 + 1) * (N + 1) := by
    exact_mod_cast (show (4 * (N : ℝ) * (i.1 + 1)) = (2 * (j.1 : ℝ) + 1) * (N + 1) by
     dsimp only [t] at h5
     have h1 := congrArg (fun x => x * (2 * ((N : ℝ) + 1)) * (4 * (N : ℝ))) h5
     rw [div_mul_cancel₀ _ r.ne', mul_right_comm _ (2 * ((N : ℝ) + 1)), mul_comm (4 * (N : ℝ))⁻¹,
      inv_mul_cancel_right₀ (mul_pos (w1o : (0 : ℝ) < 4) hj).ne'] at h1
     linear_combination h1)
   have f2 : N % 2 = 0 := by rw [hw, Nat.mul_mod, dy, Nat.zero_mul, Nat.zero_mod]
   have f6 := congrArg (· % 2) he; simp [Nat.mul_mod, add_mod, f2] at f6
 let r2 := min r0' (d / (80 * N)); have fk : 0 < r2 := lt_min af' (div_pos M (mul_pos w1o hj))
 obtain ⟨G20, ej, et, eu, ev⟩ := ec r2 fk (s1M _ _)
 let G2 (v : E 6) := (4 * (N : ℝ)) • G20 v; have h7 : ∀ l v, o (v - c6 l) ≤ 3 * u / 2 →
  G2 v = aq a l + (4 * N * r2 / u) • (v - c6 l) := fun l v hv => by
  simp only [G2, ev l v hv, smul_add, smul_smul, mul_inv_cancel₀ (mul_pos w1o hj).ne',
   one_smul, mul_div_assoc]
 let F (q : E 9) := fq N (G2 (em t u (G1 q)))
 let B (q : E 9) := if o q < 5 / 4 then stackLift d a G (F q) else pillowLift (suspHopf q)
 have h8 : ∀ {q : E 9}, q ≠ 0 → suspHopf q ≠ 0 := fun hq h => by simpa [h, a4] using b6 hq
 have cc : ∀ q, 7 / 8 ≤ o q → B q = pillowLift (suspHopf q) := fun q hq => by
  have H : q ≠ 0 := fun h => by rw [h, a4] at hq; linarith only [hq]
  dsimp only [B]; split_ifs with hlt; swap; · rfl
  have fl : 7 / 8 ≤ o (o q • suspHopf q) := by rwa [a5, s1e (a8 H), b6 H, mul_one]
  have c : 0 < 4 * (N : ℝ) * o q := mul_pos (mul_pos w1o hj) (a8 H)
  dsimp only [F, G2]; rw [hy q hq, e5 q hq (by linarith only [hlt]), eu _ fl, smul_smul, ls U (by
   rw [a5, s1e c, b6 H, mul_one]; nlinarith only [hq, hj]), show c5 N ((4 * N * o q) •
     suspHopf q) = c5 N
    (suspHopf q) from funext (lastCases (by
    simp only [c5, s1h, s1i, smul_eq_mul, a5, s1e c, mul_div_mul_left _ _
     c.ne'])
     fun j => by
      simp only [c5, Q, s1k, s1i, smul_eq_mul, a5, s1e c]
      rw [div_mul_eq_mul_div, ← mul_assoc, mul_comm 8, mul_assoc,
       mul_div_mul_left _ _ c.ne', ← div_mul_eq_mul_div])]
  exact k2 U M hh a G (fun l => (b2 l).trans_eq (by ring)) b8 (h8 H)
 have cf : ∀ l q, 4 * e / 5 < o (q - p l) → o (q - p l) ≤ 5 * e / 4 →
  B q = jetGauge (a l) d (G l) (ba d a G l) (pillowLift (suspHopf (q - p l))) := fun l q dc b4 => by
  have H : q - p l ≠ 0 := fun h => by rw [h, a4] at dc; linarith only [dc, n]
  have hue : 0 < u / e := div_pos D n
  have h9 : G1 q - T l = (u / e) • (q - p l) := by rw [hz l q (by linarith only [b4, n]), s1j]
  have cg : o (G1 q - T l) = u / e * o (q - p l) := by rw [h9, a5, s1e hue]
  have hg : 3 * u / 4 < o (G1 q - T l) ∧ o (G1 q - T l) ≤ 5 * u / 4 := ⟨by
    rw [cg]; exact (show 3 * u / 4 < u / e * (4 * e / 5) by
     rw [div_mul_eq_mul_div, show u * (4 * e / 5) = 4 * u / 5 * e by ring,
      mul_div_cancel_right₀ _ n.ne']; linarith only [D]).trans (s1K dc hue),
    by rw [cg]; exact (s1a b4 hue.le).trans_eq (by
        rw [div_mul_eq_mul_div, show u * (5 * e / 4) = 5 * u / 4 * e by ring,
         mul_div_cancel_right₀ _ n.ne'])⟩
  have ch : em t u (G1 q) - c6 l = o (G1 q - T l) • suspHopf (q - p l) := by
   rw [e8 l _ hg.1 hg.2, h9, fd hue, s1j]
  have hnr : 0 < 4 * (N : ℝ) * r2 / u := div_pos (mul_pos (mul_pos w1o hj) fk) D
  set ha := 4 * N * r2 / u * o (G1 q - T l)
  have n' : 0 < ha := mul_pos hnr (by linarith only [hg.1, D])
  have a3' : ha ≤ d / 10 := ((s1a hg.2 hnr.le).trans_eq (by
   rw [div_mul_eq_mul_div, show 4 * (N : ℝ) * r2 * (5 * u / 4) = 5 * N * r2 * u by ring,
    mul_div_cancel_right₀ _ D.ne'])).trans ((s1a (s1G r0' _) (s1p (w1u : (0 : ℝ) ≤ 5) hj.le)).trans
   (by rw [mul_div_assoc', show 5 * (N : ℝ) * d = d * (5 * N) by ring, show (80 : ℝ) * N =
       16 * (5 * N) by ring, mul_div_mul_right _ _ (mul_pos (w1o : (0 : ℝ) < 5) hj).ne']
       linarith only [M])); have cj : F q = aq a l + ha • suspHopf (q - p l) := by
   have ft : G2 (em t u (G1 q)) = aq a l + ha • suspHopf (q - p l) := by
    rw [h7 l _ (by rw [ch, a5, s1e (by linarith only [hg.1, D]), b6 H]
                   linarith only [hg.2, D]), ch, smul_smul]
   exact (congrArg (fq N) ft).trans (k1 U ((ai _ _).trans (by
    rw [a5, s1e n', b6 H]; linarith only [hr l, a3', hh, gi])))
  have cn : o (F q - aq a l) = ha := by
   rw [cj, s1j, a5, s1e n', b6 H, mul_one]
  rw [show B q = _ from if_pos (by
   have := ai (p l) (q - p l); rw [s11] at this;
    linarith only [this, h3 l, b4, a3, n]), lj M hh a G l (fun h
    => n'.ne' (by simpa [h, a4] using cn.symm)) (cn.trans_le a3'), cj, s1j, jt n']
 refine ⟨N, d, e, a, G, p, B, U, M, hh, n, a3, e0, a1, ew, h3, hk, fun q hq => ?_, cc, cf⟩
 have d0 : ∀ c : E 9, q - c ≠ 0 → ContDiffAt ℝ 2 (fun z => pillowLift (suspHopf (z - c))) q ∧
  IsContactMapAt (fun z => pillowLift (suspHopf (z - c))) q := fun c dg => by
  obtain ⟨hc, ht⟩ := g9 (h8 dg); have hs : ContDiffAt ℝ 2 (fun z => suspHopf (z - c)) q := ((eo
   dg).of_le w1l).comp q (s1X.sub s1b)
  exact ⟨hc.comp (f := fun z => suspHopf (z - c)) q hs, dl (p := q) (hc.differentiableAt (by
   norm_num)) (hs.differentiableAt w12) ht⟩
 rcases lt_or_ge (7 / 8) (o q) with ho | g0
 · obtain ⟨hc, ht⟩ := d0 0 (fun h => by rw [sub_zero] at h; rw [h, a4] at ho; linarith only [ho])
   exact bj (s1f ((isOpen_Ioi.preimage a0).mem_nhds ho) fun z (h : 7 / 8 < _) => (cc z
    h.le).trans (congrArg (fun x => pillowLift (suspHopf x)) (sub_zero z).symm)) hc ht
 by_cases hi : ∃ l, o (q - p l) < 5 * e / 4
 · obtain ⟨l, hl⟩ := hi
   obtain ⟨hc, ht⟩ := d0 (p l) fun h => by have := hq l; rw [h, a4] at this; linarith only [this, n]
   exact bj (g := fun z => jetGauge (a l) d (G l) (ba d a G l) (pillowLift (suspHopf (z - p l))))
    (s1f (((isOpen_Ioo.preimage (a0.comp (s1F.sub (s1c (y := p
    l)))))).mem_nhds ⟨hq l, hl⟩) fun z ⟨P, h2⟩ => cf l z P (le_of_lt h2)) ((gp _ _ _ (cd d a G
    l)).contDiffAt.comp q hc) (gg (f := fun z => pillowLift (suspHopf (z - p l))) _ M.ne' _ ((cd d a
    G l).differentiable w13) (hc.differentiableAt w12) ht)
 · have fu : o (G1 q) ≤ 7 / 8 := not_lt.1 fun h => g0.not_gt (hx.1 (hy (G1 q) h.le) ▸ h)
   have h9 : ∀ l, u ≤ o (G1 q - T l) := fun l => not_lt.1 fun h => hi ⟨l, by
    let q' := p l + (e / u) • (G1 q - T l); have hq' : o (q' - p l) < e := by
     simpa [q', a5, s1e (div_pos n D), q1j _ D.ne'] using s1K
      h (div_pos n D)
    have he : G1 q' = G1 q := (hz l q' (by linarith only [hq', n])).trans (by
     simp only [q', s1j, smul_smul, div_mul_div_cancel₀ n.ne', div_self D.ne',
      one_smul, s11])
    exact (hx.1 he ▸ hq').trans (by linarith only [n])⟩
   have d1 : IsOpen {z | o z < 3 / 2 ∧ ∀ l, 3 * u / 4 < o (z - T l)} := (show {z | o z < 3 / 2 ∧ ∀
    l, 3 * u / 4 < o (z - T l)} = {z | o z < 3 / 2} ∩ ⋂ l, {z | 3 * u / 4 < o (z - T l)} by
    ext; simp).symm ▸ (isOpen_lt a0 s1c).inter (isOpen_iInter_of_finite fun _ =>
     isOpen_lt s1c (a0.comp (s1F.sub s1c)))
   have d2 : ContDiffAt ℝ ∞ (em t u) (G1 q) := ContDiffOn.contDiffAt e4 (IsOpen.mem_nhds d1
    ⟨lt_of_le_of_lt fu w1v, fun l => lt_of_lt_of_le (by linarith only [D]) (h9 l)⟩)
   have P : ContDiffAt ℝ ∞ (fun z => em t u (G1 z)) q := d2.comp q e2.contDiffAt
   have fx : ContDiff ℝ ∞ G2 := (s1d (c := 4 * (N : ℝ))).smul ej
   have h2 : ContDiffAt ℝ ∞ (fun z => G2 (em t u (G1 z))) q := fx.contDiffAt.comp q P
   have da : ContDiffAt ℝ 2 F q := ((l3 U).contDiffAt.comp q h2).of_le w1l
   obtain ⟨hc, ht⟩ := gh M hh a G (v := F q) (jf ac a a1 (y := G2 (em t u (G1 q))) fun l' he => by
    have h0 : G2 (c6 l') = aq a l' := by
     simpa using h7 l' (c6 l') (by rw [sub_self, a4]; linarith only [D])
    have h1 := (ea (G1 q) (by linarith only [fu]) h9).2 l'
    have hq0 : em t u (G1 q) = c6 l' :=
     et.1 (smul_right_injective (E 6) (mul_pos w1o hj).ne' (he.trans h0.symm))
    change 9 * u / 10 ≤ o (em t u (G1 q) - c6 l') at h1; rw [hq0, sub_self, a4] at h1
    linarith only [h1, D])
   exact bj (s1f ((q1b.preimage a0).mem_nhds (by linarith only [g0] : o q < 5 / 4))
    fun _ (h : o _ < 5 / 4) => if_pos h) (hc.comp (f := F) q da)
    (dl (f := stackLift d a G) (g := F) (hc.differentiableAt w12)
     (da.differentiableAt w12) ht)
private noncomputable def b0 {N d : ℕ} (r : ℝ) (p : Fin N → E d) : List (Fin N) → E d
 | [] => 0
 | l :: w => p l + r • b0 r p w
private noncomputable def dn {N : ℕ} (a : Fin N → ℝ) : List (Fin N) → ℝ
 | [] => 1
 | l :: w => a l * dn a w
private noncomputable def ey {N : ℕ} (ε lam : ℝ) (a : Fin N → E 5) (b : Fin N → ℝ) : List (Fin N) →
 E 5 → ℝ
 | [], _ => 0
 | l :: w, x => gz ε lam a b l x + b l * ey ε lam a b w (lam⁻¹ • (x - a l))
private noncomputable def bs {N : ℕ} (b : ℝ) (a : Fin N → E 5) (c : Fin N → ℝ) := ey 0 b a c
private lemma kr {N : ℕ} (b : ℝ) (a : Fin N → E 5) (c : Fin N → ℝ) (l : Fin N) (w : List (Fin N)) (x
 : E 5) : bs b a c (l :: w) x = ba b a c l x + c l * bs b a c w (b⁻¹ • (x - a l)) := rfl
private lemma go {N d : ℕ} (r : ℝ) (p : Fin N → E d) (w : List (Fin N)) (l : Fin N) :
 b0 r p (w ++ [l]) = b0 r p w + r ^ w.length • p l := by
 induction w with
 | nil => simp [b0]
 | cons _ _ ih => simp [b0, ih, pow_succ', smul_add, smul_smul, add_assoc]
private lemma d6 {N : ℕ} (b : ℝ) (a : Fin N → E 5) (c : Fin N → ℝ) (w : List (Fin N)) :
 ContDiff ℝ 3 (bs b a c w) := by
 induction w with
 | nil => exact s1d
 | cons l _ ih => exact (cd b a c l).add (s1d.mul (ih.comp ((s1u.sub
    s1d).const_smul _)))
private lemma ky {N : ℕ} (b : ℝ) (a : Fin N → E 5) (d : Fin N → ℝ) (w : List (Fin N)) : (∀ {ε}, 0 <
 ε → ContDiff ℝ ∞ (ey ε b a d w)) ∧
 Continuous (fun p : ℝ × E 5 => ey p.1 b a d w p.2) := by
 induction w with
 | nil => exact ⟨fun _ => s1d, s1c⟩
 | cons l _ ih => exact ⟨fun c => (mg (kj c) b a d l).add
    (s1d.mul ((ih.1 c).comp ((s1u.sub s1d).const_smul _))),
    (jo b a d l).add (s1c.mul (ih.2.comp (continuous_fst.prodMk ((continuous_snd.sub
     s1c).const_smul b⁻¹))))⟩
private lemma fv {N : ℕ} {b : ℝ} (d : b ≠ 0) (a : Fin N → E 5) (c : Fin N → ℝ) (w : List (Fin N)) (l
 : Fin N) (z : E 5 × E 5 × ℝ) : jetGauge (b0 b a w) (b ^ w.length) (dn c w) (bs b a c w) (jetGauge
 (a l) b (c l) (ba b a c l) z) =
 jetGauge (b0 b a (w ++ [l])) (b ^ (w ++ [l]).length) (dn c (w ++ [l])) (bs b a c (w ++ [l])) z :=
  by
 have h : dn c (w ++ [l]) = dn c w * c l := by
  induction w with | nil => simp [dn] | cons _ _ ih => simp [dn, ih, mul_assoc]
 have k : ∀ x, bs b a c (w ++ [l]) x = bs b a c w x +
  dn c w * ba b a c l ((b ^ w.length)⁻¹ • (x - b0 b a w)) := fun x => by
  clear h; induction w generalizing x with
  | nil => simp [bs, ey, dn, b0, ba]
  | cons j w ih =>
     rw [List.cons_append, kr, ih, kr, dn, b0, List.length_cons, pow_succ, show (b ^ w.length)⁻¹ •
      (b⁻¹ • (x - a j) - b0 b a w) =
       (b ^ w.length * b)⁻¹ • (x - (a j + b • b0 b a w)) from funext fun _ => by
       simp; field_simp [d, q1l w.length d]; ring]; ring
 set e := b ^ w.length; have f := q1l w.length d
 have g : b0 b a w + e • (a l + b • z.1) = b0 b a (w ++ [l]) + b ^ (w ++ [l]).length • z.1 := by
  simp [go, pow_succ, e, smul_add, mul_smul, add_assoc]
 have m : e⁻¹ • (b0 b a (w ++ [l]) + b ^ (w ++ [l]).length • z.1 - b0 b a w) = a l + b • z.1 := by
  rw [← g, s1j, s12 f]
 refine Prod.ext g (Prod.ext (funext fun i => ?_) (by dsimp [jetGauge]; rw [k, g, m, h]; ring))
 simp only [jetGauge, s1B, s1i, smul_eq_mul, show bs b a c (w ++ [l]) = _ from
  funext k, iv _ e _ ((d6 b a c w).differentiable w13 _) ((cd b a c l).differentiable (by
  simp) _) i, g, h]
 rw [m]; simp only [q1n, length_singleton, pow_succ, show b ^ w.length = e from rfl];
  field_simp [d, f]; ring
private lemma jx {X a : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup a]
 [NormedSpace ℝ a] {f : X → a} (C : ℝ) (P : ℕ → X → Prop) (b : ∀ m q, P m q → ∃ U ∈ 𝓝 q, ∀ q' ∈ U,
 ¬(∀ k, P k q') → ‖fderiv ℝ f q'‖ ≤ C * (1 / 4 : ℝ) ^ m) (c : ∀ q, (∀ k, P k q) → HasFDerivAt f (0 :
 X →L[ℝ] a) q) (d : ∀ q, ¬(∀ k, P k q) → DifferentiableAt ℝ f q ∧ ContinuousAt (fderiv ℝ f) q) :
 ContDiff ℝ 1 f :=
 contDiff_one_iff_fderiv.2 ⟨fun q => by
  by_cases h : ∀ k, P k q; exacts [(c q h).differentiableAt, (d q h).1],
  continuous_iff_continuousAt.2 fun q => by
   by_cases h : ∀ k, P k q
   · refine Metric.continuousAt_iff.2 fun ε hep => ?_
     obtain ⟨m, g⟩ : ∃ m : ℕ, C * (1 / 4 : ℝ) ^ m < ε := (((s1E
      (w1r 4) (by norm_num)).const_mul C).eventually (by
      rw [mul_zero]; exact s1z hep)).exists
     obtain ⟨U, i, e⟩ := b m q (h m); obtain ⟨δ, hdl, hs⟩ := Metric.mem_nhds_iff.1 i
     refine ⟨δ, hdl, fun q' hq' => ?_⟩; rw [(c q h).fderiv, s1J]
     by_cases h' : ∀ k, P k q'
     · simpa [(c q' h').fderiv] using hep
     · exact (e q' (hs hq') h').trans_lt g
   · exact (d q h).2⟩
private lemma kz (d : E 9 → E 6) (f : ContDiffOn ℝ ∞ d {q | o q < 9 / 8}) (a : ∀ q, o q ≤ 17 / 16 →
 d q ≠ 0) (j : ∀ q, o q = 1 → 0 < ∑ i, d q i * suspHopf q i) : ∃ F : E 9 → E 6, ContDiff ℝ ∞ F ∧
  (∀ q, o (F q) = 1) ∧ (∀ q, o q = 1 → F q = suspHopf q) := by
 let n (r : ℝ) := (1 - as (1 / 2) (5 / 8) r) * (4 / 3 : ℝ) + as (1 / 2) (5 / 8) r * r⁻¹
 let φ (q : E 9) := n (o q) • q
 have u : ContDiff ℝ ∞ φ := s1s.2 fun q => if h : o q < 1 / 2 then bh
  (s1u.const_smul (4 / 3 : ℝ)).contDiffAt
   ((q1b.preimage a0).mem_nhds h) fun z (l : o z < 1 / 2) => by
    dsimp [φ, n]; rw [aa w1j l.le]; congr 1; ring
  else by
   have b : q ≠ 0 := fun e => h (by rw [e, a4]; norm_num)
   have s := (ad (1 / 2) (5 / 8)).contDiffAt.comp q (a9 b); exact (((s1b.sub s).mul
    s1b).add (s.mul ((a9 b).inv (a8 b).ne'))).smul s1X
 have v : ∀ {q}, 5 / 8 ≤ o q → φ q = (o q)⁻¹ • q := fun b => by
  dsimp only [φ, n]; rw [ag w1j b]; congr 1; ring
 have c : ∀ q, o (φ q) ≤ 17 / 16 := fun q => by
  set r := o q; set s := as (1 / 2) (5 / 8) r; have w : 0 ≤ s ∧ s ≤ 1 := ⟨am _ _ _, aj _ _ _⟩
  rcases le_or_gt r (1 / 2) with h | h
  · rw [a5, show n r = 4 / 3 by
   dsimp [n]; rw [aa w1j h]; ring,
     s1e (by norm_num)]; linarith [a6 q]
  · rw [a5, s1r (by
   dsimp [n]; exact add_nonneg (s1p (s1W.2 w.2)
     (by norm_num)) (s1p w.1 (inv_nonneg.2 (by linarith)))),
     show n r * r = (1 - s) * (4 / 3 * r) + s by dsimp [n, s]; field_simp [h.ne']]
    rcases le_or_gt (5 / 8) r with g | g
    · rw [show s = 1 from ag w1j g]; norm_num
    · have w1 := w.1; have w2 := w.2; nlinarith only [h, g, w1, w2]
 let g (q : E 9) := d (φ q)
 have x : ContDiff ℝ ∞ g := s1s.2 fun q => (f.contDiffAt ((q1b.preimage
  a0).mem_nhds ((c q).trans_lt (by norm_num)))).comp q u.contDiffAt
 let k (q : E 9) := (1 - as (3 / 4) 1 (o q)) • g q + as (3 / 4) 1 (o q) • suspHopf q
 have p : ∀ {q}, o q ≤ 3 / 4 → k q = g q := fun h => by
  dsimp [k]; rw [aa w1m h, sub_zero, one_smul, zero_smul, add_zero]
 have m : ∀ q, k q ≠ 0 := fun q t => by
  have L := av (a _ (c q)); by_cases h : o q ≤ 3 / 4; · exact a _ (c q) ((p h).symm.trans t)
  have b : q ≠ 0 := fun e => h (by rw [e, a4]; norm_num)
  set s := as (3 / 4) 1 (o q); have B := a8 b; have D : 0 < ∑ i, g q i * suspHopf q i := by
   dsimp [g]; rw [v (by linarith), ← fd (inv_pos.2 B) (q := q)]
   exact j _ (by rw [a5, s1e (inv_pos.2 B), s1Z B.ne'])
  have I : 0 = (1 - s) ^ 2 * J (g q) + s ^ 2 * J (suspHopf q) +
   2 * (1 - s) * s * ∑ i, g q i * suspHopf q i := by
   rw [show (0 : ℝ) = ∑ i, k q i ^ 2 by
    simp [t],
    sum_congr rfl fun i _ => show k q i ^ 2 = (1 - s) ^ 2 * g q i ^ 2 +
     s ^ 2 * suspHopf q i ^ 2 + 2 * (1 - s) * s * (g q i * suspHopf q i) by
     change ((1 - s) * g q i + s * suspHopf q i) ^ 2 = _; ring]
   simp only [q1c, ← mul_sum, J]
  rw [← a7 (suspHopf q), b6 b] at I; have y : 0 ≤ s := am _ _ _; have G : s ≤ 1 := aj _ _ _
  have M := s1p (s1p (s1W.2 G) y) D.le; rcases eq_or_lt_of_le y with t | t
  · rw [← t] at I; linarith [av (a q (by linarith))]
  · have h1 := sq_pos_of_pos t; have h2 := s1p (s1S (1 - s)) (bv (g q)); nlinarith
    only [I, M, h1, h2]
 have A : ContDiff ℝ ∞ k := s1s.2 fun q => if h : o q < 3 / 4 then bh
  x.contDiffAt ((q1b.preimage a0).mem_nhds h) fun _ (l : _ < 3 / 4) => p l.le
  else by
   have b : q ≠ 0 := fun e => h (by rw [e, a4]; norm_num)
   have w := (ad (3 / 4) 1).contDiffAt.comp q (a9 b)
   exact ((s1b.sub w).smul x.contDiffAt).add (w.smul (eo b))
 refine ⟨fun q => (o (k q))⁻¹ • k q, s1s.2 fun q => (((a9 (m q)).comp q
  A.contDiffAt).inv (a8 (m q)).ne').smul A.contDiffAt,
  fun q => by rw [a5, s1e (inv_pos.2 (a8 (m q))),
   s1Z (a8 (m q)).ne'],
  fun q b => by
   have H : k q = suspHopf q := by dsimp [k]; rw [ag w1m b.ge]; simp
   dsimp only; rw [H, b6 fun e => by rw [e, a4] at b; norm_num at b, inv_one, one_smul]⟩
private noncomputable def f8 {N : ℕ} (b : ℝ) (a : Fin N → E 5) (c : Fin N → ℝ) (w : List (Fin N)) (ε
 : ℝ) (v : E 6) : E 6 := snoc ((b ^ w.length)⁻¹ • (Q v - b0 b a w)) ((dn c w)⁻¹ * (v 5 - ey ε b a c
 w (Q v)))
private lemma cantor_approx_reduction {N : ℕ} {c k Cg : ℝ} (a : Fin N → E 5) (l : Fin N → ℝ) (p :
 Fin N → E 9) (l0 : Fin N) (f : E 9 → E 5 × E 5 × ℝ) (p0 : E 9) (ab : 0 < c) (T : 0 < k) (ac : k ≤ 1
 / 16) (da : 1 ≤ Cg) (af : ∀ w, 0 < dn l w) (hl : ∀ w x y, |bs c a l w x - bs c a l w y| ≤ 2 * Cg *
 ‖x - y‖) (b1 : ∀ (m : ℕ) (q : E 9), o q = 1 → f (b0 k p (replicate (m + 1) l0) + k ^ (m + 1) • q) =
 jetGauge (b0 c a (replicate (m + 1) l0)) (c ^ (replicate (m + 1) l0).length) (dn l (replicate (m +
 1) l0)) (bs c a l (replicate (m + 1) l0)) (pillowLift (suspHopf q))) (b2 : ∀ m : ℕ, p0 - b0 k p
 (replicate m l0) = k ^ m • p0) (hi : o p0 < 1) (b4 : ju f p0) : ∃ F : E 9 → E 6, ContDiff ℝ ∞ F ∧
  (∀ q, o (F q) = 1) ∧ (∀ q, o q = 1 → F q = suspHopf q) := by
 obtain ⟨U, hU, b8, h8⟩ := b4; obtain ⟨rU, cj, cn⟩ := isOpen_iff.1 hU p0 b8
 obtain ⟨m, hm⟩ : ∃ m : ℕ, 3 * k ^ m < rU := (((s1E T.le (by linarith only [ac])).const_mul
  3).eventually (by rw [mul_zero]; exact s1z cj)).exists
 let w := replicate (m + 1) l0; set D := b0 c a w; set S := c ^ w.length; set G := dn l w
 have h3 : 0 < S := pow_pos ab _; have P : 0 < G := af w
 have h4 : ∀ {q : E 9}, o q < 9 / 8 → b0 k p w + k ^ (m + 1) • q ∈ U := fun {q} R =>
  cn (mem_ball.2 ((s1L _ _).trans_lt ((ak _).trans_lt (by
   rw [show b0 k p w + k ^ (m + 1) • q - p0 = k ^ (m + 1) • q + -(k ^ (m + 1) • p0) by
    ext i; have := congrFun (b2 (m + 1)) i; simp [w] at this ⊢; linarith]
   have ht := ai (k ^ (m + 1) • q) (-(k ^ (m + 1) • p0))
   simp only [cr, a5, s1e (pow_pos T _)] at ht
   have hp : 0 < k ^ (m + 1) := pow_pos T (m + 1)
   have h1 : k ^ (m + 1) ≤ k ^ m * (1 / 2) := by have hm0 := pow_pos T m; rw [pow_succ]; nlinarith
     only [ac, hm0]
   have hi : o p0 ≤ 1 := hi.le
   linarith only [ht, hm, h1, s1K R hp, s1a hi hp.le, hp]))))
 let t : ℝ := (1 / 12000 : ℝ) / √6; have H : 0 < t := div_pos (w1q 12000) (sqrt_pos.2 w1o)
 have dc : 0 < 1 + 2 * Cg := by linarith only [da]
 obtain ⟨g, X, bf, bl⟩ := h8 (min (S * t / 2) (G * t / (2 * (1 + 2 * Cg))))
  (lt_min (half_pos (mul_pos h3 H)) (div_pos (mul_pos P H) (mul_pos two_pos dc)))
 let n := f8 c a l w; have I : ∀ x, ey 0 c a l w x = bs c a l w x := fun _ => rfl
 have h7 : Continuous (n 0) := continuous_pi (lastCases (((s1c (y := G⁻¹)).mul
  ((s1g 5).sub ((d6 c a l w).continuous.comp bb.continuous))).congr
   fun _ => by simp [n, f8, bs, G, snoc])
  fun j => (((s1c (y := S⁻¹)).mul ((s1g (ι := Fin 6) j.castSucc).sub
   (s1c (y := D j)))).congr
   fun _ => by simp [n, f8, Q, S, D]))
 let yC : E 6 := snoc D (bs c a l w D)
 have ha : Q yC = D := funext fun j => by simp only [Q, yC, s1k]
 have hs : n 0 yC = 0 := funext (lastCases (by
  simp only [n, f8, s1h, ha, yC, show (5 : Fin 6) = last 5 from rfl, I, sub_self, mul_zero,
   q1o])
  fun j => by simp only [n, f8, s1k, ha, D, sub_self, smul_zero, q1o])
 obtain ⟨d0, bw, c6⟩ := isOpen_iff.1 ((isOpen_ball (x := (0 : E 6)) (ε := t)).preimage h7) yC (by
  simp [hs, H])
 let gS (q : E 9) : E 5 × E 5 × ℝ := ((g q).1 - D, (g q).2.1, (g q).2.2 - bs c a l w D)
 obtain ⟨dy, du, hn⟩ := exists_omitted_frontProj (g := gS) hU (((contDiff_fst.comp_contDiffOn X).sub
  contDiffOn_const).prodMk (((contDiff_fst.comp s13).comp_contDiffOn X).prodMk
  (((s13.comp s13).comp_contDiffOn X).sub contDiffOn_const))) (fun q R v => by
  simpa [gS, fderiv_sub_const] using bf q R v) bw; let M := n 0 (yC + dy); have cb : ‖M‖ < t := by
  have cc : yC + dy ∈ ball yC d0 := by rwa [mem_ball, s1L, s1j]
  simpa only [M, mem_preimage, mem_ball, s1J] using c6 cc
 let z (q : E 9) := g (b0 k p w + k ^ (m + 1) • q)
 have hc : ContDiffOn ℝ ∞ z {q | o q < 9 / 8} := X.comp (s1d.add (s1u.const_smul
  _)).contDiffOn fun _ => h4; let Kb : Set (E 9) := {q | o q ≤ 17 / 16}
 have hu : IsCompact Kb := (s1P (0 : E 9) (17 / 16)).of_isClosed_subset
  (isClosed_le (a0) s1c)
  fun q (h : o q ≤ 17 / 16) => by rw [mem_closedBall, s1J]; exact (ak q).trans h
 have cf : (0 : E 9) ∈ Kb := by change o _ ≤ _; rw [a4]; exact w1s 17 16
 have hd := hc.continuousOn.mono fun q (h : o q ≤ 17 / 16) => show o q < 9 / 8 by linarith only [h]
 obtain ⟨qm, c9, d1⟩ := hu.exists_isMinOn ⟨0, cf⟩ ((a0).comp_continuousOn (((h7.comp
  fb.continuous).comp_continuousOn hd).sub (continuousOn_const (c := M))))
 set hv := o (n 0 (frontProj (z qm)) - M)
 have hw : 0 < hv := a8 (sub_ne_zero.2 fun he => hn ⟨_, h4 (c9.trans_lt (by linarith only [c9])), by
  have hh : Q (frontProj (z qm)) = Q (yC + dy) := funext fun j => sub_left_injective
   (mul_left_cancel₀ (inv_ne_zero h3.ne') (by
    have ej := congrFun he j.castSucc
    simpa only [n, f8, s1k, s1i, s1m, smul_eq_mul, M, S, D] using ej))
  have h5 : frontProj (z qm) 5 = (yC + dy) 5 := sub_left_injective (mul_left_cancel₀ (inv_ne_zero
   P.ne') (by
   have e5 := congrFun he (last 5)
   simpa only [n, f8, s1h, hh, M, G] using e5))
  have h5' : (z qm).2.2 - bs c a l w D = dy (last 5) := by
   have : (z qm).2.2 = bs c a l w D + dy (last 5) := by
    simpa only [frontProj, yC, s1B, show (5 : Fin 6) = last 5 from rfl, s1h] using h5
   linarith only [this]
  exact funext (lastCases (by simpa only [comp_apply, gS, frontProj, s1h] using h5') fun j =>
   by
   have hj : (z qm).1 j = D j + dy j.castSucc := by
    simpa only [Q, frontProj, yC, s1B, s1k] using congrFun hh j
   dsimp only [comp_apply, gS, frontProj]; rw [s1k, s1m, show (g (b0 k p w + k ^
    (m + 1) • qm)).1 j = (z qm).1 j from rfl, hj, s1j])⟩)
 set h9 := min (hv / 2) t; have d2 : 0 < h9 := lt_min (half_pos hw) H
 obtain ⟨L, ca, ho⟩ : ∃ ε > 0, ∀ q ∈ Kb, |ey ε c a l w (z q).1 - bs c a l w (z q).1| < G * h9 / 2 :=
  by
  let df (s : ℝ × E 9) := |ey s.1 c a l w (z s.2).1 - bs c a l w (z s.2).1|
  have hx : ContinuousOn (fun s : ℝ × E 9 => (z s.2).1) (univ ×ˢ Kb) :=
   (continuous_fst.comp_continuousOn hd).comp continuousOn_snd fun _ h => h.2
  have cg : ContinuousOn df (univ ×ˢ Kb) := s18.comp_continuousOn ((((ky c a l
   w).2).comp_continuousOn (continuousOn_fst.prodMk hx)).sub ((d6 c a l
   w).continuous.comp_continuousOn hx))
  obtain ⟨r, hr, hb⟩ := Metric.uniformContinuousOn_iff.1 (((isCompact_Icc (a := (0 : ℝ)) (b :=
   1)).prod hu).uniformContinuousOn_of_continuous (cg.mono (prod_mono_left (subset_univ _)))) (G *
   h9 / 2) (half_pos (mul_pos P d2))
  exact ⟨min (r / 2) 1, lt_min (half_pos hr) one_pos, fun q R => by
   simpa [df, I] using hb (min (r / 2) 1, q) ⟨⟨le_min (half_pos hr).le zero_le_one, s1G _ _⟩,
    R⟩ (0, q)
    ⟨⟨le_rfl, zero_le_one⟩, R⟩ (by
     simp [Prod.dist_eq, s1e (lt_min (half_pos hr) one_pos),
     (s1M _ _).trans_lt (half_lt_self hr), hr])⟩
 have hy' (r : E 5 × E 5 × ℝ) : Q (frontProj r) = r.1 := funext fun j =>
  s1k (α := fun _ : Fin 6 => ℝ) r.2.2 r.1 j
 have B ε (r : E 5 × E 5 × ℝ) : n ε (frontProj r) =
   snoc (α := fun _ : Fin 6 => ℝ) (S⁻¹ • (r.1 - D)) (G⁻¹ * (r.2.2 - ey ε c a l w r.1)) :=
  funext (lastCases
   (by dsimp only [n, f8]; rw [s1h, s1h, hy',
        show frontProj r 5 = r.2.2 from s1h (α := fun _ : Fin 6 => ℝ) r.2.2 r.1])
   fun j => by dsimp only [n, f8]; rw [s1k, s1k, hy'])
 have hk : ContDiff ℝ ∞ (n L) := q1m.2 (lastCases
  (by change ContDiff ℝ ∞ fun v : E 6 => (dn l w)⁻¹ * (v 5 - ey L c a l w (Q v))
      exact s1d.mul ((s1t ℝ ℝ 5).sub (((ky c a l w).1 ca).comp bb)))
  fun j => by
   rw [show (fun v => n L v j.castSucc) = fun v => (c ^ w.length)⁻¹ * (v j.castSucc - b0 c a w j)
    from funext fun v => s1k (α := fun _ : Fin 6 => ℝ) _ _ j]
   exact s1d.mul ((s1t ℝ ℝ j.castSucc).sub s1d))
 have hf {q} (R : q ∈ Kb) : o ((n L (frontProj (z q)) - M) - (n 0 (frontProj (z q)) - M)) < h9 := by
  set d := G⁻¹ * (bs c a l w (z q).1 - ey L c a l w (z q).1)
  rw [show (n L (frontProj (z q)) - M) - (n 0 (frontProj (z q)) - M) =
    snoc (α := fun _ : Fin 6 => ℝ) 0 d from funext
    (lastCases (by simp only [s1m, B, I, s1h, d]; ring)
     fun _ => by simp only [s1m, B, s1k, q1o, sub_self]),
   show o (snoc (α := fun _ : Fin 6 => ℝ) 0 d) = |d| by
    rw [o, J, s1A, s1h]; simp [s1O]]
  dsimp only [d]; rw [abs_mul, s1e (inv_pos.2 P), q1f, inv_mul_lt_iff₀ P]
  exact (ho q R).trans (half_lt_self (mul_pos P d2))
 refine kz (fun q => n L (frontProj (z q)) - M) (((hk.comp fb).comp_contDiffOn hc).sub
  contDiffOn_const)
  (fun q R h0 => by
   have h := (hf R).trans_le (s1M _ _); rw [h0, zero_sub, cr] at h
   have hm : hv ≤ o (n 0 (frontProj (z q)) - M) := d1 R; linarith only [h, hw, hm])
  fun q R => ?_
 have a1 : q ≠ 0 := fun e => by simp [e, a4] at R
 set u := z q; set A := jetGauge D S G (bs c a l w) (pillowLift (suspHopf q))
 have a2 : ‖A - u‖ < min (S * t / 2) (G * t / (2 * (1 + 2 * Cg))) := by
  simpa only [u, A, z, D, S, G, w, b1 m q R, length_replicate] using
   bl (b0 k p w + k ^ (m + 1) • q) (h4 (by linarith only [R]))
 have ch : ‖n 0 (frontProj u) - frontProj (pillowLift (suspHopf q))‖ ≤ t := by
  rw [show frontProj (pillowLift (suspHopf q)) = n 0 (frontProj A) from funext (lastCases
   (by rw [B]; simp only [I, A, jetGauge, frontProj, s1h, add_sub_cancel_right,
        inv_mul_cancel_left₀ P.ne'])
   fun j => by rw [B]; simp only [A, jetGauge, frontProj, s1k, s1j,
     s12 h3.ne'])]
  refine (s1q H.le).2 (lastCases ?_ fun j => ?_)
  · simp only [s1m, s1o, B, s1h, I]
    rw [show G⁻¹ * (u.2.2 - _) - G⁻¹ * (A.2.2 - _) = ((u.2.2 - A.2.2) + (bs c a l w A.1 - bs c a l w
     u.1)) / G by
      ring,
     abs_div, s1e P, s1x P]
    have hz : |u.2.2 - A.2.2| ≤ ‖A - u‖ := by
     rw [q1f, ← s1o]; exact (norm_snd_le (A - u).2).trans (norm_snd_le (A - u))
    have hg := (hl w A.1 u.1).trans (s1a (norm_fst_le (A - u)) (s1p w1u (zero_le_one.trans
     da)))
    linarith only [(abs_add_le (u.2.2 - A.2.2) (bs c a l w A.1 - bs c a l w u.1)).trans
     (add_le_add hz hg), (s1R (mul_pos two_pos dc)).1 (a2.le.trans (s1G _ _)), mul_pos P H]
  · simp only [s1m, s1o, B, s1k, s1i, smul_eq_mul]
    rw [show S⁻¹ * (u.1 j - D j) - S⁻¹ * (A.1 j - D j) = (u.1 j - A.1 j) / S by
     ring,
     abs_div, s1e h3, s1x h3, q1f]
    have h1 := ((s1o _).symm.trans_le ((s1I (A - u).1 j).trans (norm_fst_le (A -
     u)))).trans (a2.le.trans (s1M _ _)); have h1' : |A.1 j - u.1 j| ≤ _ := h1
    linarith only [h1', mul_pos h3 H]
 set fp := frontProj (pillowLift (suspHopf q)); set y := n L (frontProj u) - M
 have h2 : o ((n 0 (frontProj u) - M) - fp) ≤ 2 * √6 * t := (bo _).trans (by
  rw [show √((6 : ℕ) : ℝ) = √(6 : ℝ) by norm_num, sub_right_comm]
  exact (s1a ((norm_sub_le _ M).trans
   (by linarith only [ch, cb] : _ ≤ 2 * t)) (sqrt_nonneg 6)).trans_eq (by ring))
 have he : o (y - fp) < 1 / 4000 := by
  have hs6 : 1 < √(6 : ℝ) := by rw [← sqrt_one]; exact sqrt_lt_sqrt zero_le_one (by norm_num)
  have ht6 : 3 * √6 * t = 1 / 4000 := by
   dsimp only [t]; rw [mul_assoc, mul_div_cancel₀ _
    (sqrt_pos.2 (w1o : (0 : ℝ) < 6)).ne']; norm_num
  have htr := (q1g y (n 0 (frontProj u) - M) fp) ▸
   ai (y - (n 0 (frontProj u) - M)) ((n 0 (frontProj u) - M) - fp)
  have hfq := ((hf (by linarith only [R] : o q ≤ 17 / 16)).trans_le (s1G _ _)).trans
   (lt_mul_of_one_lt_left H hs6)
  linarith only [htr, hfq, h2, ht6]
 have a3 := g2 (y - fp) (suspHopf q); rw [b6 a1, mul_one] at a3
 have dg : (∑ i, y i * suspHopf q i) = (∑ i, fp i * suspHopf q i) + ∑ i, (y - fp) i * suspHopf q i
  := by
  rw [← q1c]; exact sum_congr rfl fun _ _ => by simp; ring
 linarith only [dg, he, i2 (b6 a1), (abs_le.1 a3).1]
private lemma lb {N : ℕ} {b : ℝ} {a : Fin N → E 5} {c : Fin N → ℝ} (f : 0 < b) (U : b ≤ 1 / 2) (G :
 ∀ l, ‖a l‖ ≤ 5 / 2) (d : ∀ l, 0 < c l ∧ c l ≤ (1 / 2 : ℝ) * b ^ 2) : ∃ Cg : ℝ, 1 ≤ Cg ∧ (∀ l x, |ba
 b a c l x| ≤ Cg ∧ ‖fderiv ℝ (ba b a c l) x‖ ≤ Cg ∧ ‖fderiv ℝ (fderiv ℝ (ba b a c l)) x‖ ≤ Cg) ∧ (∀
 w, 0 < dn c w) ∧ (∀ w, dn c w ≤ (1 / 2 : ℝ) ^ w.length * (b ^ 2) ^ w.length) ∧ (∀ w x, |bs b a c w
 x| ≤ 2 * Cg ∧ ‖fderiv ℝ (bs b a c w) x‖ ≤ 2 * Cg ∧ ‖fderiv ℝ (fderiv ℝ (bs b a c w)) x‖ ≤ 2 * Cg) ∧
 (∀ w x y, |bs b a c w x - bs b a c w y| ≤ 2 * Cg * ‖x - y‖) ∧
  (∀ w x y, ‖f5 (bs b a c w) x - f5 (bs b a c w) y‖ ≤ 2 * Cg * ‖x - y‖) := by
 have I : ∀ l x, 6 ≤ ‖x‖ → ba b a c l x = 0 := fun l x hx => by
  have M : ∀ j, spline5 (b⁻¹ • (x - a j)) = 0 := fun j => be (by
   have := norm_add_le (x - a j) (a j); rw [s16] at this
   rw [s1U, s1o, s1e (inv_pos.2 f)]
   have P : (2 : ℝ) ≤ b⁻¹ := (le_inv_comm₀ two_pos f).2 (by linarith only [U])
   have hxa : (7 / 2 : ℝ) ≤ ‖x - a j‖ := by linarith only [this, hx, G j]
   nlinarith only [P, hxa])
  change -spline5 x + (2 * ∑ j : Fin N, if j.1 < l.1 then c j * spline5 (b⁻¹ • (x - a j)) else 0) +
   c l * spline5 (b⁻¹ • (x - a l)) = 0;
    simp only [be (show (5 / 2 : ℝ) ≤ ‖x‖ by linarith only [hx]), M, neg_zero, mul_zero,
    ite_self, Finset.sum_const_zero, add_zero]
 have s : ∀ l, ∃ C ≥ 0, ∀ x, |ba b a c l x| ≤ C ∧ ‖fderiv ℝ (ba b a c l) x‖ ≤ C ∧
  ‖fderiv ℝ (fderiv ℝ (ba b a c l)) x‖ ≤ C := fun l => by
  let g := ba b a c l; have B := cd b a c l
  let q (x : E 5) := |g x| + ‖fderiv ℝ g x‖ + ‖fderiv ℝ (fderiv ℝ g) x‖
  obtain ⟨x0, _, H⟩ := (s1P (0 : E 5) 7).exists_isMaxOn ⟨0,
   mem_closedBall_self w1u⟩ (((s18.comp B.continuous).add (B.continuous_fderiv
    w13).norm).add
    ((B.fderiv_right (m := (2 : WithTop ℕ∞)) le_rfl).continuous_fderiv w12).norm).continuousOn
  refine ⟨max (q x0) 0, s1H _ _, fun x => ?_⟩; rcases le_or_gt ‖x‖ 7 with h0 | h1
  · have : q x ≤ max (q x0) 0 := (H (by rwa [mem_closedBall, s1J])).trans (s1V _
     _); dsimp only [q] at this
    have a1 := s1w (g x); have a2 := s1n (fderiv ℝ g x); have a3 := s1n
     (fderiv ℝ (fderiv ℝ g) x);
      exact ⟨by linarith only [this, a2, a3], by linarith only [this, a1, a3],
     by linarith only [this, a1, a2]⟩
  · have h : fderiv ℝ g =ᶠ[𝓝 x] 0 := s1f ((isOpen_Ioi.preimage
     q1d).mem_nhds (by linarith only [h1] : (6 : ℝ) < ‖x‖))
     fun y (X : 6 < ‖y‖) => (eventuallyEq_of_mem ((isOpen_Ioi.preimage q1d).mem_nhds X)
      fun z (hz : 6 < ‖z‖) => I l z hz.le).fderiv_eq.trans (fderiv_const_apply 0)
    have h0 := s1H (q x0) 0
    exact ⟨by rw [I l x (by linarith only [h1]), abs_zero]; exact h0,
     by rw [show fderiv ℝ g x = 0 from h.self_of_nhds, norm_zero]; exact h0,
     by rw [h.fderiv_eq, show (0 : E 5 → E 5 →L[ℝ] ℝ) = fun _ => 0 from rfl, fderiv_const_apply,
         @norm_zero _ ContinuousLinearMap.toSeminormedAddCommGroup.toSeminormedAddGroup]
        exact h0⟩
 choose Cl e r using s; set Cg := 1 + ∑ l, Cl l
 have n : ∀ l x, |ba b a c l x| ≤ Cg ∧ ‖fderiv ℝ (ba b a c l) x‖ ≤ Cg ∧
  ‖fderiv ℝ (fderiv ℝ (ba b a c l)) x‖ ≤ Cg := fun l x => by
  have := q1a (fun j _ => e j) (s1v l)
  have hC : Cl l ≤ Cg := by linarith only [this]
  exact ⟨(r l x).1.trans hC, (r l x).2.1.trans hC, (r l x).2.2.trans hC⟩
 have t : ∀ w, 0 < dn c w := fun w => by
  induction w with | nil => simp [dn] | cons l w ih => exact mul_pos (d l).1 ih
 have D : ∀ w, dn c w ≤ (1 / 2 : ℝ) ^ w.length * (b ^ 2) ^ w.length := fun w => by induction w with
  | nil => simp [dn]
  | cons l w ih => simpa [dn, pow_succ',
   mul_mul_mul_comm] using mul_le_mul (d l).2 ih (t w).le (s1p (w1r 2) (s1S b))
 have p : ∀ w x, |bs b a c w x| ≤ 2 * Cg ∧ ‖fderiv ℝ (bs b a c w) x‖ ≤ 2 * Cg ∧
  ‖fderiv ℝ (fderiv ℝ (bs b a c w)) x‖ ≤ 2 * Cg := fun w => by
  induction w with
  | nil =>
     intro x; have h0 : (0 : ℝ) ≤ 2 * Cg :=
      s1p w1u (add_nonneg zero_le_one (sum_nonneg fun l _ => e l))
     change |(0 : ℝ)| ≤ _ ∧ ‖fderiv ℝ (fun _ : E 5 => (0 : ℝ)) x‖ ≤ _ ∧
      ‖fderiv ℝ (fderiv ℝ (fun _ : E 5 => (0 : ℝ))) x‖ ≤ _
     rw [abs_zero, fderiv_const_apply, norm_zero,
      show fderiv ℝ (fun _ : E 5 => (0 : ℝ)) = fun _ => 0 from funext fun _ =>
       fderiv_const_apply 0, fderiv_const_apply,
      @norm_zero _ ContinuousLinearMap.toSeminormedAddCommGroup.toSeminormedAddGroup]
     exact ⟨h0, h0, h0⟩
  | cons l w ih =>
     intro x; let k (y : E 5) := b⁻¹ • (y - a l); have u : ∀ y, HasFDerivAt k (b⁻¹ • .id ℝ _) y :=
      fun y => ((hasFDerivAt_id y).sub_const (a l)).const_smul b⁻¹
     have v := d6 b a c w; have A := cd b a c l; have R : c l * (b⁻¹) ^ 2 ≤ 1 / 2 :=
      (s1l (d l).2 (s1S b⁻¹)).trans_eq (by rw [mul_assoc, ← mul_pow, mul_inv_cancel₀ f.ne']; ring)
     have S : c l * b⁻¹ ≤ 1 / 2 := (s1l (d l).2 (inv_nonneg.2 f.le)).trans (by
      rw [sq, mul_assoc, mul_inv_cancel_right₀ f.ne']; linarith only [U])
     have T : c l ≤ 1 / 2 := (d l).2.trans (by nlinarith only [f,
        U])
     have h : ∀ y, fderiv ℝ (bs b a c (l :: w)) y = fderiv ℝ (ba b a c l) y + (c l * b⁻¹) • fderiv ℝ
      (bs b a c w) (k y) := fun y => ((A.differentiable w13 y).hasFDerivAt.add
      (((v.differentiable w13 _).hasFDerivAt.comp y (u y)).const_mul (c l))).fderiv.trans (by
      ext; simp [smul_eq_mul, mul_assoc])
     refine ⟨by
      rw [kr]; exact (abs_add_le _ _).trans (by
      have n1 := (n l x).1; have i1 := (ih (k x)).1; have a0 := s1w (bs b a c w (k x))
      rw [abs_mul, s1e (d l).1]; nlinarith only [T, n1, i1, a0]),
      by rw [h x]; exact (norm_add_le _ _).trans (by
       rw [s1U, s1o, s1e (mul_pos (d l).1 (inv_pos.2 f))]
       have n2 := (n l x).2.1; have i2 := (ih (k x)).2.1; have a0 := s1n (fderiv ℝ (bs b a c
         w) (k x))
       nlinarith only [S, n2, i2, a0]), ?_⟩
     have F : HasFDerivAt (fun y => fderiv ℝ (ba b a c l) y + (c l * b⁻¹) • fderiv ℝ (bs b a c w) (k
      y)) _ x := ((A.fderiv_right (m := (2 : WithTop ℕ∞)) le_rfl).differentiable w12
      x).hasFDerivAt.add ((((v.fderiv_right (m := (2 : WithTop ℕ∞)) le_rfl).differentiable (by
      norm_num) _).hasFDerivAt.comp x (u x)).const_smul (c l * b⁻¹))
     rw [funext h, F.fderiv, show (c l * b⁻¹) • (fderiv ℝ (fderiv ℝ (bs b a c w)) (k x)).comp (b⁻¹ •
      .id ℝ _) = (c l * (b⁻¹) ^ 2) • fderiv ℝ (fderiv ℝ (bs b a c w)) (k x) by
        ext; simp [sq, smul_smul, mul_assoc]]
     set r0 := c l * (b⁻¹) ^ 2; set D2 := fderiv ℝ (fderiv ℝ (bs b a c w)) (k x)
     have hr0 : 0 ≤ r0 := s1p (d l).1.le (s1S b⁻¹)
     have hns : ‖r0 • D2‖ ≤ r0 * ‖D2‖ := ContinuousLinearMap.opNorm_le_bound _
      (s1p hr0 (s1n D2)) fun y => by
       change ‖r0 • D2 y‖ ≤ _; rw [s1U, s1o, s1r hr0, mul_assoc r0 ‖D2‖]
       exact s1a (D2.le_opNorm y) hr0
     refine (norm_add_le (E := E 5 →L[ℝ] E 5 →L[ℝ] ℝ) _ _).trans
      ((add_le_add le_rfl hns).trans ?_)
     have n3 := (n l x).2.2; have i3 : ‖D2‖ ≤ 2 * Cg := (ih (k x)).2.2
     linarith only [n3, i3, s1l R (s1n D2)]
 refine ⟨Cg, le_add_of_nonneg_right (sum_nonneg fun l (_ : l ∈ Finset.univ) => e l), n, t, D, p,
  fun w x y => by
   simpa only [s1o, q1f] using convex_univ.norm_image_sub_le_of_norm_fderiv_le (fun
    z _ => (d6 b a c w).differentiable (by norm_cast) z) (fun z _ => (p w z).2.1) (mem_univ y)
    (mem_univ x),
  fun w x y => (s1q (s1p (s1p w1u (add_nonneg zero_le_one (sum_nonneg fun l _ =>
   e l))) (s1n _))).2 fun i =>
   (by
    have L := (fderiv ℝ (bs b a c w) x - fderiv ℝ (bs b a c w) y).le_opNorm (single i 1)
    rw [Pi.norm_single, norm_one, mul_one] at L; exact L.trans
     (convex_univ.norm_image_sub_le_of_norm_fderiv_le
    (fun z _ => ((d6 b a c w).fderiv_right (m := (2 : WithTop ℕ∞)) le_rfl).differentiable (by
     norm_num) z)
    (fun z _ => (p w z).2.2) trivial trivial))⟩
private lemma j9 {l m Cg : ℝ} (e : 0 < l) (N : 0 < m) (z : m ≤ l) (j : m / l ≤ l) (A : 0 ≤ Cg) (c :
 E 5) {G : E 5 → ℝ} (k : ContDiff ℝ 3 G) (D : ∀ x, ‖fderiv ℝ G x‖ ≤ 2 * Cg) (H : ∀ x, ‖fderiv ℝ
 (fderiv ℝ G) x‖ ≤ 2 * Cg) {g : E 9 → E 5 × E 5 × ℝ} {a : E 9} (I : DifferentiableAt ℝ g a) :
 ‖fderiv ℝ (fun q => jetGauge c l m G (g q)) a‖ ≤ (1 + 2 * Cg) * l * ‖fderiv ℝ g a‖ := by
 let n := fst ℝ (E 5) (E 5 × ℝ); let p := (fst ℝ (E 5) ℝ).comp (snd ℝ (E 5) _)
 let r := (snd ℝ (E 5) ℝ).comp (snd ℝ (E 5) _); have s := n.hasFDerivAt.comp a I.hasFDerivAt
 have t := p.hasFDerivAt.comp a I.hasFDerivAt; have u := r.hasFDerivAt.comp a I.hasFDerivAt
 have b := (s.const_smul l).const_add c
 have k' : ContDiff ℝ 2 (fderiv ℝ G) := k.fderiv_right (m := 2) (by norm_num)
 have y : ∀ x, HasFDerivAt (f5 G) (ContinuousLinearMap.pi fun i => (ContinuousLinearMap.apply ℝ ℝ
  (single i (1 : ℝ) : E 5)).comp (fderiv ℝ (fderiv ℝ G) x)) x := fun x => hasFDerivAt_pi.2 fun i =>
  (ContinuousLinearMap.apply ℝ ℝ (single i (1 : ℝ) : E 5)).hasFDerivAt.comp x (k'.differentiable
   w12 x).hasFDerivAt
 have f : HasFDerivAt (jetGauge c l m G ∘ g) _ a := b.prodMk (((t.const_smul (m / l)).add ((y
  _).comp a b)).prodMk ((u.const_smul m).add ((k.differentiable w13 _).hasFDerivAt.comp a
  b)))
 change ‖fderiv ℝ (jetGauge c l m G ∘ g) a‖ ≤ _; rw [f.fderiv, opNorm_le_iff (by positivity)]; intro
  v; have d := (fderiv ℝ g a).le_opNorm v
 set B := ‖fderiv ℝ g a‖ * ‖v‖; have P : 0 ≤ B := s1p (s1n _) (s1n v)
 have R : ‖n (fderiv ℝ g a v)‖ ≤ B := (s1V _ _).trans d
 have S : ‖p (fderiv ℝ g a v)‖ ≤ B := ((s1V _ _).trans (s1H _ _)).trans d
 have U : |r (fderiv ℝ g a v)| ≤ B := ((s1H _ _).trans (s1H _ _)).trans d
 set w := l • n (fderiv ℝ g a v)
 have M : ‖w‖ ≤ l * B := by
  rw [s1U, s1o, s1e e]; exact s1a R e.le
 have h' : ∀ {F : Type} [SeminormedAddCommGroup F] [NormedSpace ℝ F] (T : E 5 →L[ℝ] F), ‖T‖ ≤ 2 * Cg
  → ‖T w‖ ≤ 2 * Cg * (l * B) := fun T X => (T.le_opNorm w).trans ((s1l X
  (s1n w)).trans (s1a M (by positivity)))
 refine max_le (M.trans (by linarith [s1p A (s1p e.le P)])) (max_le ((norm_add_le _
  _).trans ?_) ((abs_add_le _ _).trans ?_))
 · change ‖(m / l) • p (fderiv ℝ g a v)‖ + _ ≤ _
   rw [s1U, s1o, s1e (div_pos N e)]
   exact (add_le_add (mul_le_mul j S (s1n _) e.le) ((s1q (by
    positivity)).2 fun i =>
    (by
     simpa [Pi.norm_single] using (fderiv ℝ (fderiv ℝ G) (c + l • (g a).1) w).le_opNorm (single i 1)
      :
     |fderiv ℝ (fderiv ℝ G) (c + l • (g a).1) w (single i 1)| ≤ _).trans
     (h' (fderiv ℝ (fderiv ℝ G) _) (H _)))).trans_eq (by ring)
 · change |m * r (fderiv ℝ g a v)| + ‖fderiv ℝ G _ w‖ ≤ _; rw [abs_mul, s1e N]
   exact (add_le_add (mul_le_mul z U (s1w _) e.le) (h' (fderiv ℝ G _) (D _))).trans_eq (by
    ring)
private lemma exists_cantor_contact_and_reduction : ∃ (f : E 9 → E 5 × E 5 × ℝ) (p0 : E 9), ContDiff
 ℝ 1 f ∧ (∀ q, IsContactMapAt f q) ∧ (ju f p0 → ∃ F : E 9 → E 6,
   ContDiff ℝ ∞ F ∧ (∀ q, o (F q) = 1) ∧ ∀ q, o q = 1 → F q = suspHopf q) := by
 obtain ⟨N, g, c, a, t, p, B, i0, n, cb, k, hw, ac, e5, i1, X, e8, e9, cc, ea⟩ := exists_blockMap
 let l0 : Fin N := ⟨0, i0⟩; obtain ⟨Cg, h4, ec, hy, jk, ej, et, eu⟩ := lb n cb e5 i1
 let h9 : Set (E 9) := {q | o q ≤ 1 ∧ ∀ l, c ≤ o (q - p l)}
 have cj : IsCompact h9 := (s1P (0 : E 9) 1).of_isClosed_subset
  (by
   rw [show h9 = {q | o q ≤ 1} ∩ ⋂ l, {q | c ≤ o (q - p l)} by ext; simp [h9]]
   exact (isClosed_le a0 s1c).inter (isClosed_iInter fun l => isClosed_le
    s1c (a0.comp (s1F.sub s1c))))
  fun q h => by rw [mem_closedBall, s1J]; exact (ak q).trans h.1
 have h5 : ∀ {q}, 7 / 8 ≤ o q → ∀ l, c ≤ o (q - p l) := fun {q} D l => by
  have P := ai (p l) (q - p l); rw [s11] at P
  linarith only [P, D, X l, hw, k]
 have f0 : (fun _ : Fin 9 => (7 / 24 : ℝ)) ∈ h9 := by
  have hn : o (fun _ : Fin 9 => (7 / 24 : ℝ)) = 7 / 8 := by
   rw [o, show J _ = (7 / 8) ^ 2 by simp [J]; norm_num, sqrt_sq (w1s 7 8 : (0 : ℝ) ≤ 7 / 8)]
  exact ⟨by linarith only [hn], h5 hn.ge⟩
 obtain ⟨q0, _, hu⟩ := cj.exists_isMaxOn ⟨_, f0⟩ fun q D => by
  have hc := (e9 q fun l => by linarith only [D.2 l, k]).1;
   exact (hc.continuousAt.norm.add (hc.fderiv_right
   (m := (1 : WithTop ℕ∞)) le_rfl).continuousAt.norm).continuousWithinAt
 set CB := 3 + (‖B q0‖ + ‖fderiv ℝ B q0‖)
 have aw : ∀ q ∈ h9, ‖B q‖ ≤ CB ∧ ‖fderiv ℝ B q‖ ≤ CB := fun q D => ⟨by
   have hB : ‖B q‖ + ‖fderiv ℝ B q‖ ≤ CB := (hu D).trans (le_add_of_nonneg_left w1u)
   linarith only [hB, s1n (fderiv ℝ B q)],
   by have hB : ‖B q‖ + ‖fderiv ℝ B q‖ ≤ CB := (hu D).trans (le_add_of_nonneg_left w1u)
      linarith only [hB, s1n (B q)]⟩
 have f1 : ∀ q, (∀ l, c ≤ o (q - p l)) → ‖B q‖ ≤ CB := fun q D =>
  if h : o q ≤ 1 then (aw q ⟨h, D⟩).1 else by
   have hq1 : 1 < o q := not_le.1 h; have hqp : 0 < o q := one_pos.trans hq1
   have hn : o ((o q)⁻¹ • q) = 1 := by rw [a5, s1e (inv_pos.2 hqp), s1Z hqp.ne']
   rw [cc q (by linarith only [hq1]), ← fd (inv_pos.2 hqp), ← cc _ (by linarith only [hn])]
   exact (aw _ ⟨hn.le, h5 (by linarith only [hn])⟩).1
 let wG (w : List (Fin N)) := jetGauge (b0 g a w) (g ^ w.length) (dn t w) (bs g a t w)
 let H (w : List (Fin N)) := wG w 0; have b4 : ∀ w, dn t w / g ^ w.length ≤ g ^ w.length := fun w =>
  (s1x (pow_pos n _)).2 ((jk w).trans (by
   rw [← pow_mul, mul_comm 2 w.length, pow_mul, sq];
    exact s1C (s1p (pow_nonneg n.le _) (pow_nonneg n.le _))
    (pow_le_one₀ (w1r 2) w1i.le)))
 have cn : ∀ w, dn t w ≤ g ^ w.length := fun w => ((s1x (pow_pos n _)).1 (b4 w)).trans
  (mul_le_of_le_one_right (pow_nonneg n.le _) (pow_le_one₀ n.le (cb.trans w1i.le)))
 have d0 : ∀ w z, ‖wG w z - H w‖ ≤ (1 + 2 * Cg) * g ^ w.length * ‖z‖ := fun w z => by
  have h7 := pow_pos n w.length; have P : ‖z.1‖ ≤ ‖z‖ := s1V _ _
  have h2 : ‖z.2.1‖ ≤ ‖z‖ := (s1V _ _).trans (s1H _ _)
  have h3 : |z.2.2| ≤ ‖z‖ := (s1H _ _).trans (s1H _ _)
  have f2 : ‖b0 g a w + g ^ w.length • z.1 - b0 g a w‖ ≤ g ^ w.length * ‖z‖ := by
   rw [s1j, s1U, s1o, s1e h7]; exact s1a
    P h7.le
  refine max_le (by
   have h0 : 0 ≤ g ^ w.length * ‖z‖ := s1p h7.le (s1n z)
   change ‖b0 g a w + g ^ w.length • z.1 - (b0 g a w + g ^ w.length • (0 : E 5))‖ ≤ _
   rw [smul_zero, add_zero]
   exact f2.trans ((le_mul_of_one_le_left h0
    (by linarith only [h4])).trans_eq (mul_assoc _ _ _).symm)) (max_le ?_ ?_)
  · have he : (wG w z - H w).2.1 = (dn t w / g ^ w.length) • z.2.1 +
     (f5 (bs g a t w) (b0 g a w + g ^ w.length • z.1) - f5 (bs g a t w) (b0 g a w)) := by
     ext i; simp [wG, H, jetGauge, add_sub_assoc]
    rw [he]
    refine (norm_add_le _ _).trans ?_; rw [s1U, s1o, s1e (div_pos (hy w) h7)]
    have m1 := mul_le_mul (b4 w) h2 (s1n z.2.1) h7.le
    have m2 := (eu w (b0 g a w + g ^ w.length • z.1) (b0 g a w)).trans
     (s1a f2 (s1p w1u (zero_le_one.trans h4)))
    linarith only [m1, m2]
  · rw [s1o, show (wG w z - H w).2.2 = dn t w * z.2.2 + (bs g a t w (b0 g a w + g ^ w.length
     • z.1) - bs g a t w (b0 g a w))
     by simp [wG, H, jetGauge]; ring]
    have m1 := mul_le_mul (cn w) h3 (s1w z.2.2) h7.le
    have m2 := et w (b0 g a w + g ^ w.length • z.1) (b0 g a w)
    have m3 := m2.trans (s1a f2 (s1p w1u (zero_le_one.trans h4)))
    refine (abs_add_le _ _).trans ?_; rw [abs_mul, s1e (hy w)]; linarith only [m1, m3]
 have f6 : ∀ w l, ‖H (w ++ [l]) - H w‖ ≤ (1 + 2 * Cg) * (3 + Cg) * g ^ w.length := fun w l => by
  rw [show H (w ++ [l]) = wG w (jetGauge (a l) g (t l) (ba g a t l) 0) from (fv n.ne' a t w l
   0).symm]
  have fk : ‖jetGauge (a l) g (t l) (ba g a t l) 0‖ ≤ 3 + Cg := max_le (by
   dsimp only [jetGauge]; rw [Prod.fst_zero, smul_zero, add_zero]
   exact (e5 l).trans (by linarith only [h4]))
    (max_le ((s1q (by linarith only [h4])).2 fun i => by
     change |((t l / g) • (0 : E 5) + f5 (ba g a t l)
      (a l + g • (0 : E 5))) i| ≤ _
     rw [smul_zero, zero_add, smul_zero, add_zero]
     exact ((fderiv ℝ (ba g a t l) (a l)).le_opNorm (single i 1)).trans
      (by rw [Pi.norm_single, norm_one, mul_one]; linarith only [(ec l (a l)).2.1]))
     (by dsimp only [jetGauge]; rw [Prod.fst_zero, Prod.snd_zero, Prod.snd_zero, smul_zero,
          add_zero, mul_zero, zero_add, s1o]
         exact (ec l (a l)).1.trans (by linarith only [h4])))
  exact (d0 w _).trans ((s1a fk (s1p (by linarith only [h4]) (pow_nonneg n.le _))).trans_eq
   (by ring))
 let A : ℕ → List (Fin N) → E 9 → E 5 × E 5 × ℝ := Nat.rec (fun w _ => H w) fun _ ih w q => if h : ∃
  l, o (q - p l) < c then ih (w ++ [Classical.choose h]) (c⁻¹ • (q - p (Classical.choose h))) else
  wG w (B q); have b8 : ∀ q l1 l2, o (q - p l1) < 5 * c / 4 → o (q - p l2) < 5 * c / 4 → l1 = l2 :=
  fun q l1 l2 P h2 => by_contra fun hn => by
   have := bz (p l1) q (p l2); rw [c3 (p l1) q] at this; linarith only [this, P, h2, e8 l1 l2 hn, k]
 have hCB : 0 < CB := by dsimp only [CB]; linarith only [s1n (B q0), s1n (fderiv ℝ B q0)]
 have hC2 : 0 < 1 + 2 * Cg := by linarith only [h4]
 let R := 2 * (1 + 2 * Cg) * (CB + 3 + Cg)
 have fl : 0 < R := mul_pos (mul_pos two_pos hC2) (by linarith only [hCB, h4])
 have a3 : ∀ m w q, ‖A m w q - H w‖ ≤ R * g ^ w.length := fun m => by
  induction m with
  | zero =>
     intro w _; change ‖H w - H w‖ ≤ _; rw [sub_self, norm_zero]
     exact s1p fl.le (pow_nonneg n.le _)
  | succ m ih =>
     intro w q; dsimp only [A]; split_ifs with h
     · refine (norm_sub_le_norm_sub_add_norm_sub _ (H (w ++ [Classical.choose h])) _).trans ?_
       have P : ‖A m (w ++ [Classical.choose h]) (c⁻¹ • (q - p (Classical.choose h))) -
        H (w ++ [Classical.choose h])‖ ≤ R * (g ^ w.length * g) := by
        simpa only [q1n, length_singleton, pow_succ] using ih (w ++ [Classical.choose h])
         (c⁻¹ • (q - p (Classical.choose h)))
       have h2 := f6 w (Classical.choose h); have h3 : (1 + 2 * Cg) * (3 + Cg) + R * g ≤ R := by
        have hRg : R * g ≤ (1 + 2 * Cg) * (CB + 3 + Cg) :=
         (s1a cb fl.le).trans_eq (by dsimp only [R]; ring)
        have hR2 : R = 2 * ((1 + 2 * Cg) * (3 + Cg)) + 2 * ((1 + 2 * Cg) * CB) :=
         by dsimp only [R]; ring
        linarith only [hRg, s1p hC2.le hCB.le, hR2]
       have h3g := s1l h3 (pow_nonneg n.le w.length)
       rw [add_mul, mul_assoc R g, mul_comm g (g ^ w.length)] at h3g
       linarith only [P, h2, h3g]
     · refine (d0 w (B q)).trans ?_; have hb := f1 q fun l => not_lt.1 fun hl => h ⟨l, hl⟩
       have hBR : (1 + 2 * Cg) * ‖B q‖ ≤ R := (s1a (hb.trans (by linarith only [hCB, h4] :
        CB ≤ 2 * (CB + 3 + Cg))) hC2.le).trans_eq (by dsimp only [R]; ring)
       rw [mul_right_comm]; exact s1l hBR (pow_nonneg n.le w.length)
 have d1 : ∀ m w q, ‖A (m + 1) w q - A m w q‖ ≤ R * g ^ (w.length + m) := fun m => by
  induction m with
  | zero => intro w q; simpa [A] using a3 1 w q
  | succ m ih =>
     intro w q; change ‖(if h : _ then _ else _) - (if h : _ then _ else _)‖ ≤ _; split_ifs with h
     · simpa only [q1n, length_singleton, show w.length + 1 + m = w.length + (m + 1) by
        omega] using ih (w ++ [Classical.choose h]) (c⁻¹ • (q - p (Classical.choose h)))
     · simp only [sub_self, norm_zero]; exact s1p fl.le (pow_nonneg n.le _)
 let U (w : List (Fin N)) (q : E 9) := limUnder atTop fun m => A m w q; let f := U []
 have hi : ∀ w q, Tendsto (fun m => A m w q) atTop (𝓝 (U w q)) := fun w q =>
  (cauchySeq_of_le_geometric (1 / 2) (R * g ^ w.length) w1i fun m => by
   rw [dist_comm, s1L]; exact (by
    simpa [pow_add, mul_assoc] using d1 m w q : _ ≤ _ * g ^ m).trans (s1a
     (s14 n.le cb m) (s1p fl.le (pow_nonneg n.le _)))).tendsto_limUnder
 have d2 : ∀ w q, ‖U w q - H w‖ ≤ R * g ^ w.length := fun w q => le_of_tendsto ((hi w q).sub_const
  _).norm (of_forall fun m => a3 m w q)
 have bf : ∀ w q, (∀ l, c ≤ o (q - p l)) → U w q = wG w (B q) := fun w q h => tendsto_nhds_unique
  ((tendsto_add_atTop_iff_nat 1).2 (hi w q))
   (tendsto_const_nhds.congr fun m => by
    have hn : ¬∃ l, o (q - p l) < c := fun ⟨l, hl⟩ => (not_lt.2 (h l)) hl
    dsimp only [A]; rw [dif_neg hn])
 have da : ∀ w l q, o (q - p l) < c → U w q = U (w ++ [l]) (c⁻¹ • (q - p l)) := fun w l q hl =>
  tendsto_nhds_unique ((tendsto_add_atTop_iff_nat 1).2 (hi w q)) ((hi _ _).congr fun m => by
   have hx : ∃ l', o (q - p l') < c := ⟨l, hl⟩
   dsimp [A]; rw [dif_pos hx,
    b8 q _ l ((Classical.choose_spec hx).trans (by linarith only [k])) (hl.trans (by linarith only
     [k]))])
 have dc : ∀ w l q, 7 * c / 8 ≤ o (q - p l) → o (q - p l) ≤ 9 * c / 8 →
  U w q = wG (w ++ [l]) (pillowLift (suspHopf (q - p l))) := fun w l q P h2 => by
  rcases lt_or_ge (o (q - p l)) c with ca | gm
  · have hz : 7 / 8 ≤ o (c⁻¹ • (q - p l)) := by
     rw [a5, s1e (inv_pos.2 k), inv_mul_eq_div, s1R k]; linarith only [P]
    rw [da w l q ca, bf _ _ (h5 hz), cc _ hz, fd (inv_pos.2 k)]
  · rw [bf w q fun l' => by
     by_cases e : l' = l;
      exacts [e ▸ gm, not_lt.1 fun h => e (b8 q l' l (by linarith only [h,
       k]) (by linarith only [h2, k]))],
     ea l q (by linarith only [gm, k]) (by linarith only [h2, k])]
    exact (fv n.ne' a t w l _)
 have fp : ∀ w q, (∀ l, c ≤ o (q - p l)) → ContDiffAt ℝ 2 (U w) q ∧ IsContactMapAt (U w) q ∧
  (o q ≤ 1 → ‖fderiv ℝ (U w) q‖ ≤ (1 + 2 * Cg) * CB * g ^ w.length) := fun w q D => by
  have dg : U w =ᶠ[𝓝 q] fun z => wG w (B z) := by
   by_cases hs : ∀ l, c < o (q - p l)
   · exact (eventually_all.2 fun l => (isOpen_Ioi.preimage (a0.comp (s1F.sub
      s1c))).mem_nhds (hs l)).mono fun _ h => bf w _ fun l => (h l).le
   · obtain ⟨l, hl⟩ : ∃ l, o (q - p l) = c := by_contra fun ha => hs fun l => s17 (D l)
      fun e => ha ⟨l, e.symm⟩
     exact s1f (((isOpen_Ioo (a := 7 * c / 8) (b := 9 * c / 8)).preimage (a0.comp
      (s1F.sub (s1c (y := p l))))).mem_nhds
       ⟨show 7 * c / 8 < o (q - p l) by linarith only [hl, k],
        show o (q - p l) < 9 * c / 8 by linarith only [hl, k]⟩)
       fun z ⟨(P : 7 * c / 8 < o (z - p l)), (h2
       : o (z - p l) < 9 * c / 8)⟩ => (dc w l z P.le h2.le).trans (by
       dsimp only [wG];
        rw [← fv n.ne' a t w l, ← ea l z (by linarith only [P, k]) (by linarith only [h2, k])])
  obtain ⟨cf, k0⟩ : ContDiffAt ℝ 2 B q ∧ IsContactMapAt B q :=
   e9 q fun l => by linarith only [D l, k]
  obtain ⟨kp, cg⟩ := bj (m := 2) dg ((gp _ _ _ (d6 g a t w)).contDiffAt.comp q cf) (gg (f := B) _
   (q1l _ n.ne') _ ((d6 g a t w).differentiable w13) (cf.differentiableAt w12)
   k0)
  exact ⟨kp, cg, fun P => s1T (𝕜 := ℝ) dg ▸ (j9 (pow_pos n _) (hy w) (cn w) (b4
   w) (zero_le_one.trans h4) _ (d6 g a t w) (fun x => (ej w x).2.1) (fun x => (ej w x).2.2)
   (cf.differentiableAt w12)).trans
    ((s1a (aw q ⟨P, D⟩).2 (s1p hC2.le (pow_nonneg n.le _))).trans_eq (by ring))⟩
 have ab : ∀ w l (q : E 9), (c ^ w.length)⁻¹ • (q - b0 c p w) - p l =
  (c ^ w.length)⁻¹ • (q - b0 c p (w ++ [l])) := fun w l q => by
  rw [go c p, sub_add_eq_sub_sub, smul_sub _ (q - _), s12 (q1l _ k.ne')]
 have hf : ∀ u j (q : E 9), o (q - b0 c p (u ++ [j])) < c ^ (u.length + 1) ↔
  o ((c ^ u.length)⁻¹ • (q - b0 c p u) - p j) < c := fun u j q => by
  have hr := pow_pos k u.length
  rw [ab, a5, s1e (inv_pos.2 hr), inv_mul_eq_div, div_lt_iff₀ hr, pow_succ, mul_comm]
 have I : ∀ S T (q : E 9), o (q - b0 c p (S ++ T)) < c ^ (S ++ T).length → o (q - b0 c p S) < c ^
  S.length := fun S T q =>
  List.reverseRecOn T (by simp) fun T j ih h => ih (by
   have h0 : o (q - (b0 c p (S ++ T) + c ^ (S ++ T).length • p j)) < c ^ (S ++ T).length * c := by
    rw [← List.append_assoc, go] at h; simpa [q1n, ← add_assoc, pow_succ] using h
   have ht := ai (c ^ (S ++ T).length • p j) (q - (b0 c p (S ++ T) + c ^ (S ++ T).length • p j))
   rw [sub_add_eq_sub_sub, s11, a5, s1e (pow_pos k _)] at ht; rw
    [sub_add_eq_sub_sub] at h0
   have hpc := s1a (show o (p j) + c ≤ 1 by linarith only [X j, hw, k])
    (pow_pos k (S ++ T).length).le
   rw [mul_add, mul_one] at hpc; linarith only [ht, h0, hpc])
 have hj : ∀ w q, o (q - b0 c p w) < c ^ w.length → f q = U w ((c ^ w.length)⁻¹ • (q - b0 c p w)) :=
  fun w =>
  List.reverseRecOn w (fun _ _ => by simp [f, b0]) fun w l ih q D => by
   rw [ih q (I w [l] q D), da w l _ ((hf w l q).1 (by simpa using D)), ab, smul_smul]; simp
    [pow_succ, mul_comm]
 let hk (q : E 9) := ∀ m, ∃ w, w.length = m ∧ o (q - b0 c p w) < c ^ m
 have du : ∀ q, ¬hk q → ∃ w, (w = [] ∨ o (q - b0 c p w) < c ^ w.length) ∧
  ∀ l, c ≤ o ((c ^ w.length)⁻¹ • (q - b0 c p w) - p l) := fun q h8 => by
  obtain ⟨m, hm⟩ := not_forall.1 h8; induction m with
  | zero => exact ⟨[], inl rfl, fun l => by
     simpa [b0] using h5 (by linarith only [not_lt.1 fun h => hm ⟨[], rfl, by simpa only [b0,
      sub_zero, pow_zero] using h⟩]) l⟩
  | succ m ih =>
     by_cases hx : ∃ w, w.length = m ∧ o (q - b0 c p w) < c ^ m
     · exact let ⟨w, hl, D⟩ := hx; ⟨w, inr (hl ▸ D), fun l => not_lt.1 fun ht => hm ⟨w ++ [l], by
        simp [hl], hl ▸ (hf w l q).2 ht⟩⟩
     · exact ih hx
 let C1 := (1 + 2 * Cg) * CB
 have h8 : ∀ q, ¬hk q → DifferentiableAt ℝ f q ∧ ContinuousAt (fderiv ℝ f) q ∧ IsContactMapAt f q ∧
  ∀ w', o (q - b0 c p w') < c ^ w'.length → ‖fderiv ℝ f q‖ ≤ C1 * (1 / 4 : ℝ) ^ w'.length :=
  fun q hn => by
   obtain ⟨w, G, h5'⟩ := du q hn; have ho := pow_pos k w.length
   let af (z : E 9) := (c ^ w.length)⁻¹ • (z - b0 c p w)
   have dy : ContDiff ℝ 2 af := (s1u.sub s1d).const_smul _
   have e0 : f =ᶠ[𝓝 q] U w ∘ af := G.elim (fun e => by
    subst e; exact of_forall fun _ => by simp [f, af, b0]) fun h => s1f (i6 h) (hj w)
   obtain ⟨ch, m1, m2⟩ := fp w (af q) h5'; obtain ⟨hv, cg⟩ := bj (m := 2) e0 (ch.comp q
    dy.contDiffAt) (dl (p := q) (ch.differentiableAt w12) (dy.differentiable w12 q) m1)
   refine ⟨hv.differentiableAt (by simp), (hv.fderiv_right (m := (1 : WithTop ℕ∞))
    le_rfl).continuousAt, cg, fun w' G' => ?_⟩
   have ft : ∀ m (S T : List (Fin N)), S.length = m → T.length = m →
    o (q - b0 c p S) < c ^ m → o (q - b0 c p T) < c ^ m → S = T := fun m => by
    induction m with
    | zero => intro S T P h2 _ _; simp [s19 P,
       s19 h2]
    | succ m ih =>
       intro S T P h2 a1 a2
       obtain ⟨v1, j1, rfl⟩ := (List.eq_nil_or_concat S).resolve_left (by rintro rfl; simp at P)
       obtain ⟨v2, j2, rfl⟩ := (List.eq_nil_or_concat T).resolve_left (by rintro rfl; simp at h2)
       simp only [List.concat_eq_append, q1n, length_singleton] at P h2 a1 a2 ⊢
       have l1 : v1.length = m := Nat.succ.inj P; have l2 : v2.length = m := Nat.succ.inj h2
       obtain rfl := ih v1 v2 l1 l2 (l1 ▸ I v1 [j1] q (by simpa [l1] using a1)) (l2 ▸ I v2 [j2] q
        (by simpa [l2] using a2))
       have b1 := (hf v1 j1 q).1 (l1.symm ▸ a1); have b2 := (hf v1 j2 q).1 (l1.symm ▸ a2)
       rw [b8 ((c ^ v1.length)⁻¹ • (q - b0 c p v1)) j1 j2 (by linarith only [b1,
        k]) (by linarith only [b2, k])]
   have e1 : w'.length ≤ w.length := not_lt.1 fun c9 => by
    let l' : Fin N := w'[w.length]; let u := w'.take w.length
    have hp : u.length = w.length := List.length_take_of_le c9.le
    have bl : o (q - b0 c p (u ++ [l'])) < c ^ (w.length + 1) := by
     have he : u ++ [l'] = w'.take (w.length + 1) := by
      dsimp only [u, l']; rw [List.take_add_one, List.getElem?_eq_getElem c9]; rfl
     rw [he]; simpa [List.length_take_of_le c9] using I (w'.take (w.length + 1)) (w'.drop (w.length
      + 1)) q (by simpa using G')
    have fu : u = w := ft w.length u w hp rfl (hp ▸ I u [l'] q (by simpa [hp] using bl)) (G.elim
     (fun e => by subst e; simpa [b0] using I [] (u ++ [l']) q (by simpa [hp] using bl)) id)
    exact (h5' l').not_gt ((hf w l' q).1 (fu ▸ bl))
   have e2 : o (af q) ≤ 1 := G.elim (fun e => by
    subst e; have ew : w' = [] := s19 (Nat.eq_zero_of_le_zero e1)
    rw [ew] at G'; simpa only [af, b0, List.length_nil, pow_zero, inv_one, sub_zero, one_smul] using
     G'.le)
    fun h => by
     dsimp [af]; rw [a5, s1e (inv_pos.2 ho), inv_mul_eq_div, s1x ho]; linarith only [h]
   rw [s1T e0, ((ch.differentiableAt w12).hasFDerivAt.comp q
    (((hasFDerivAt_id q).sub_const _).const_smul (c ^ w.length)⁻¹)).fderiv, show (fderiv ℝ (U w) (af
    q)).comp ((c ^ w.length)⁻¹ • .id ℝ _) =
     (c ^ w.length)⁻¹ • fderiv ℝ (U w) (af q) from ContinuousLinearMap.ext fun _ => by simp,
    s1U, s1o, s1e (inv_pos.2 ho)]
   have hC1p : 0 ≤ C1 := s1p hC2.le hCB.le
   exact ((s1a (m2 e2) (inv_nonneg.2 ho.le)).trans_eq (by
    rw [inv_mul_eq_div, mul_div_assoc, ← div_pow, ac])).trans
    (s1a (pow_le_pow_of_le_one (w1r 4) w1h.le e1) hC1p)
 have bw : ∀ q, hk q → HasFDerivAt f (0 : E 9 →L[ℝ] E 5 × E 5 × ℝ) q := fun q hv =>
  hasFDerivAt_iff_isLittleO_nhds_zero.2 (Asymptotics.isLittleO_iff.2 fun ε hep => by
   obtain ⟨M, hM⟩ := (((s1E (w1r 4) w1h).const_mul (24 * R / c ^ 2)).eventually (by
     rw [mul_zero]; exact Iic_mem_nhds hep)).exists
   refine s1f (ball_mem_nhds 0
    (div_pos (pow_pos k (M + 1)) (w1o : (0 : ℝ) < 12))) fun h hh => ?_
   simp only [mem_ball, s1J, zero_apply, sub_zero] at hh ⊢
   by_cases e4 : h = 0; · simp [e4]
   have mh : o h ≤ 3 * ‖h‖ := by
    have fx := w1z
    exact fx ▸ bo h
   obtain ⟨d, hd⟩ : ∃ d, c ^ (M + d + 2) / 4 ≤ o h := (((((s1E
    k.le (by linarith only [hw])).comp (tendsto_add_atTop_nat 2)).comp (tendsto_add_atTop_nat
     M)).div_const
    4).eventually
    (by rw [zero_div]; exact Iic_mem_nhds (a8 e4))).exists.imp fun _ h => by
     simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using h
   obtain ⟨m, mj, ml, ca⟩ : ∃ m, M ≤ m ∧ c ^ (m + 2) / 4 ≤ o h ∧ o h < c ^ (m + 1) / 4 := by
    induction d with
    | zero => exact ⟨M, le_rfl, hd, by linarith only [hh, mh]⟩
    | succ d ih => exact if hc : c ^ (M + d + 2) / 4 ≤ o h then ih hc
       else ⟨M + d + 1, by omega, by simpa only [Nat.add_assoc] using hd, not_le.1 hc⟩
   obtain ⟨w, ev, G⟩ := hv (m + 1)
   rcases List.eq_nil_or_concat w with rfl | ⟨s, j, rfl⟩; · simp at ev
   have hg : s.length = m := by simp at ev; omega
   rw [List.concat_eq_append, go c p, pow_succ] at G
   have hu : o (q - b0 c p s) < 3 / 4 * c ^ m := by
    have ht := ai (c ^ m • p j) (q - (b0 c p s + c ^ m • p j))
    rw [show c ^ m • p j + (q - (b0 c p s + c ^ m • p j)) = q - b0 c p s by
     ext; simp; ring,
     a5, s1e (pow_pos k m)] at ht; have hG : o (q - (b0 c p s + c ^ m • p j)) < c ^ m * c :=
       hg ▸ G
    have hpc := s1a (show o (p j) + c ≤ 3 / 4 by linarith only [X j, hw, k]) (pow_pos k m).le
    rw [mul_add, mul_comm (c ^ m) (3 / 4)] at hpc; linarith only [ht, hG, hpc]
   have fy : o (q + h - b0 c p s) < c ^ m := by
    have ht := ai (q - b0 c p s) h
    rw [show q - b0 c p s + h = q + h - b0 c p s from sub_add_eq_add_sub q _ h] at ht
    rw [pow_succ] at ca
    have hc1 := s1a (show c ≤ 1 by linarith only [hw]) (pow_pos k m).le
    rw [mul_one] at hc1; linarith only [ht, hu, ca, hc1]
   have g0 : ‖f (q + h) - f q‖ ≤ 2 * R * g ^ m := by
    rw [hj s _ (hg ▸ fy), hj s _ (hg ▸ hu.trans (by linarith only [pow_pos k m]))]
    refine (norm_sub_le_norm_sub_add_norm_sub _ (H s) _).trans ?_
    have b1 : ‖U s ((c ^ s.length)⁻¹ • (q + h - b0 c p s)) - H s‖ ≤ R * g ^ m := hg ▸ d2 s _
    have b2 : ‖U s ((c ^ s.length)⁻¹ • (q - b0 c p s)) - H s‖ ≤ R * g ^ m := hg ▸ d2 s _
    rw [norm_sub_rev (H s)]; linarith only [b1, b2]
   have hRc : 0 ≤ 24 * R / c ^ 2 := q1i (s1p (w1u : (0 : ℝ) ≤ 24) fl.le) (s1S c)
   have heq : 2 * R * g ^ m = 24 * R / c ^ 2 * (1 / 4 : ℝ) ^ m * (c ^ (m + 2) / 12) := by
    rw [← ac, div_pow, pow_add, show 24 * R / c ^ 2 * (g ^ m / c ^ m) * (c ^ m * c ^ 2 / 12) =
     2 * R * g ^ m * (c ^ m / c ^ m) * (c ^ 2 / c ^ 2) by ring, div_self (pow_ne_zero m k.ne'),
     div_self (pow_ne_zero 2 k.ne'), mul_one, mul_one]
   refine (heq ▸ g0).trans ((s1a (show c ^ (m + 2) / 12 ≤ ‖h‖ by linarith only [ml, mh])
    (s1p hRc (pow_nonneg (w1r 4) m))).trans
    (s1l ((s1a (pow_le_pow_of_le_one (w1r 4) w1h.le mj) hRc).trans hM) (s1n h))))
 let p0 : E 9 := (1 - c)⁻¹ • p l0; have c6 : 0 < 1 - c := by linarith only [hw]
 have hC1 : ContDiff ℝ 1 f := jx C1 (fun m q => ∃ w, w.length = m ∧ o (q - b0 c p w) < c ^ m)
  (fun m q ⟨w, hl, D⟩ => ⟨_, i6 (hl.symm ▸ D), fun z hz hc => hl ▸ (h8 z hc).2.2.2 w hz⟩) bw
  fun q h => ⟨(h8 q h).1, (h8 q h).2.1⟩
 have hCt q : IsContactMapAt f q := by
  by_cases hc : hk q
  · intro v
    have P : fderiv ℝ (fun r => (f r).2.2) q v = 0 :=
     congrArg (· v) (hasFDerivAt_snd.comp q (hasFDerivAt_snd.comp q (bw q hc))).fderiv
    have h2 (i : Fin 5) : fderiv ℝ (fun r => (f r).1 i) q v = 0 :=
     congrArg (· v) ((s15 i _).comp q (hasFDerivAt_fst.comp q (bw q hc))).fderiv
    simp [P, h2]
  · exact (h8 q hc).2.2.1
 exact ⟨f, p0, hC1, hCt,
  cantor_approx_reduction a t p l0 f p0 n k hw h4 hy et
   (fun m q D => by
    let s := replicate m l0; set z := p l0 + c • q
    have he : b0 c p (replicate (m + 1) l0) + c ^ (m + 1) • q = b0 c p s + c ^ m • z := by
     rw [List.replicate_succ', go c p, length_replicate, pow_succ, smul_add, smul_smul, add_assoc]
    have mi : o (z - p l0) = c := by simp [z, a5, s1e k, D]
    rw [he, hj s _ (by
     rw [s1j, a5, s1e (pow_pos k m), length_replicate]; have gc : o z < 1 :=
      (ai (p l0) (c • q)).trans_lt (by rw [a5, s1e k, D]; linarith only [X l0, hw, k])
     exact mul_lt_of_lt_one_right (pow_pos k m) gc),
     s1j, length_replicate, s12 (pow_pos k m).ne',
     dc s l0 z (by linarith only [mi, k]) (by linarith only [mi, k]), ← List.replicate_succ',
     s1j (p l0) (c • q), fd k])
   (fun m => by
    induction m with
    | zero => simp [b0]
    | succ m ih =>
       ext i; have h : p0 i - b0 c p (replicate m l0) i = c ^ m * p0 i := congrFun ih i; simp only
        [List.replicate_succ, b0, pow_succ, s1m, s1B, s1i, smul_eq_mul]
       have gi : (1 - c) * p0 i = p l0 i := by dsimp [p0]; exact mul_inv_cancel_left₀ c6.ne' _
       linear_combination c * h + gi)
   (by rw [a5, s1e (inv_pos.2 c6), inv_mul_eq_div, div_lt_one c6]; linarith only [X l0, hw, k])⟩
private alias s5_ab := congrArg
private alias s5_ac := continuous_const
private alias s5_ae := eventually_of_mem
private alias s5_af := mul_assoc
private alias s5_ag := contDiffOn_const
private alias s5_ah := isOpen_ne
private alias s5_ai := mul_sum
private alias s5_aj := congrFun
private alias s5_ak := sum_congr
private alias s5_al := of_forall
private alias s5_am := contDiffAt_const
private alias s5_an := continuous_id
private alias s5_ao := mul_comm
private alias s5_ap := single_eq_of_ne
private alias s5_aq := contDiff_const
private alias s5_as := contDiff_apply
private alias s5_at := sum_univ_four
private alias s5_au := pow_ne_zero
private alias s5_av := mul_eq_zero_of_left
private alias s5_aw := Matrix.ext
private alias s5_ax := continuousAt_const
private alias s5_ay := Finset.mem_univ
private alias s5_az := div_eq_mul_inv
private alias s5_aA := mul_left_comm
private alias s5_aB := isOpen_Iio
private alias s5_aC := mul_lt_mul_of_pos_right
private alias s5_aD := Nat.le_of_sub_eq_zero
private alias s5_aE := ContinuousLinearMap.comp_apply
private alias s5_aF := continuousOn_const
private alias s5_aG := mul_inv_cancel₀
private alias s5_aH := sub_le_sub_right
private alias s5_aI := integral_of_le
private alias s5_aJ := integral_congr
private alias s5_aK := ContDiffOn.sum
private alias s5_aL := Nat.add_comm
private alias s5_aM := integral_eq_sub_of_hasDerivAt
private alias s5_aN := continuous_iff_continuousAt
private alias s5_aO := Equiv.symm_apply_apply
private alias s5_aP := hasFDerivAt_const
private alias s5_aQ := smul_inv_smul₀
private alias s5_aR := sum_univ_three
private alias s5_aS := det_transpose
private alias s5_aT := intervalIntegral.integral_const_mul
private alias s5_aU := Finset.sum_eq_single_of_mem
private alias s5_aV := mul_le_mul_of_nonneg_right
private alias s5_aW := finSumFinEquiv_apply_right
private alias s5_aX := contDiff_iff_contDiffAt
private alias s5_aY := ContinuousLinearMap.ext
private alias s5_aZ := LinearMap.comp_apply
private alias s5_a0 := Ioc_subset_Icc_self
private alias s5_a1 := continuous_apply
private alias s5_a2 := sub_eq_add_neg
private alias s5_a3 := Matrix.det_fromBlocks_zero₂₁
private alias s5_a4 := Matrix.det_fromBlocks_zero₁₂
private alias s5_a5 := Finite.surjective_of_injective
private alias s5_a6 := ContinuousAlternatingMap.ext
private alias s5_a7 := Nat.eq_zero_of_add_eq_zero
private alias s5_a8 := integral_hasDerivAt_right
private alias s5_a9 := finSumFinEquiv_apply_left
private alias s5_bb := mul_lt_mul_of_pos_left
private alias s5_bc := le_add_of_nonneg_right
private alias s5_bd := integral_const_mul
private alias s5_be := Nat.add_right_comm
private alias s5_bf := sum_univ_castSucc
private alias s5_bg := integral_congr_ae
private alias s5_bh := eq_of_sub_eq_zero
private alias s5_bi := setIntegral_eq_integral_of_forall_compl_eq_zero
private alias s5_bj := mul_le_mul_of_nonneg_left
private alias s5_bk := isOpen_iInter_of_finite
private alias s5_bl := intervalIntegral.integral_add_adjacent_intervals
private abbrev s5_bm {α β : Type} [NormedAddCommGroup α] [NormedSpace ℝ α] [NormedAddCommGroup β]
 [NormedSpace ℝ β] (f : α -> β) (s : Set α) := ContDiffOn ℝ ∞ f s
private abbrev s5_bn {α β : Type} [NormedAddCommGroup α] [NormedSpace ℝ α] [NormedAddCommGroup β]
 [NormedSpace ℝ β] (f : α -> β) (x : α) := DifferentiableAt ℝ f x
private abbrev s5_bo := Matrix (Fin 4) (Fin 4) ℝ
private abbrev s5_bp := E 4 →ₗ[ℝ] E 4
private noncomputable def s5_T : ℕ -> ℝ
 | 0 => 0 | 1 => 1 | n + 2 => @OfNat.ofNat ℝ (n + 2) instOfNatAtLeastTwo
private lemma s5_re : ∀ n, s5_T n = (n : ℝ)
 | 0 => Nat.cast_zero.symm | 1 => Nat.cast_one.symm | _ + 2 => Nat.cast_ofNat.symm
private lemma s5_u (a b c d : ℕ) (h : a * d - c * b + (1 - b) + (1 - d) = 0) :
 s5_T a / s5_T b ≤ s5_T c / s5_T d := by
 obtain ⟨⟨m, p⟩, q⟩ := (s5_a7 h).imp_left s5_a7
 simp_rw [s5_re]; exact (div_le_div_iff₀ (cast_pos.2 (s5_aD p)) (cast_pos.2 (s5_aD q))).2
  (mod_cast s5_aD m : (a : ℝ) * d ≤ c * b)
private lemma s5_D (a b c d : ℕ) (h : a * d + 1 - c * b + (1 - b) + (1 - d) = 0) :
 s5_T a / s5_T b < s5_T c / s5_T d := by
 obtain ⟨⟨m, p⟩, q⟩ := (s5_a7 h).imp_left s5_a7
 simp_rw [s5_re]; exact (div_lt_div_iff₀ (cast_pos.2 (s5_aD p)) (cast_pos.2 (s5_aD q))).2
  (mod_cast s5_aD m : (a : ℝ) * d < c * b)
private lemma s5_V (a b : ℕ) (h : 1 - a + (1 - b) = 0) : 0 < s5_T a / s5_T b :=
 (zero_div (1 : ℝ)).symm.trans_lt (s5_D 0 1 a b (by simpa only [zero_mul, zero_add, mul_one,
  Nat.sub_self, add_zero] using h))
private lemma s5_Y (a b : ℕ) (h : 1 - a + (1 - b) = 0) : 0 ≤ s5_T a / s5_T b := (s5_V a b h).le
private lemma s5_W (a b c : ℕ) (h : a - c * b + (1 - b) = 0) : s5_T a / s5_T b ≤ s5_T c :=
 (s5_u a b c 1 (by simpa only [mul_one, Nat.sub_self, add_zero] using h)).trans_eq (div_one _)
private lemma s5_Z (a b c : ℕ) (h : a + 1 - c * b + (1 - b) = 0) : s5_T a / s5_T b < s5_T c :=
 (s5_D a b c 1 (by simpa only [mul_one, Nat.sub_self, add_zero] using h)).trans_eq (div_one _)
private lemma s5_k : (3 / 4 : ℝ) < 5 / 4 ∧ (7 / 8 : ℝ) < 9 / 8 ∧ (-1 / 2 : ℝ) < 1 / 2 ∧
 (31 / 32 : ℝ) < 63 / 64 ∧ (65 / 64 : ℝ) < 33 / 32 ∧ (1 / 16 : ℝ) < 3 / 16 ∧
 (17 / 16 : ℝ) < 5 / 4 :=
 ⟨s5_D 3 4 5 4 rfl, s5_D 7 8 9 8 rfl, (neg_div (2 : ℝ) 1).trans_lt (neg_lt_self (s5_V 1 2 rfl)),
  s5_D 31 32 63 64 rfl, s5_D 65 64 33 32 rfl, s5_D 1 16 3 16 rfl, s5_D 17 16 5 4 rfl⟩
private lemma s5_2 (i : Fin 2) : i = 0 ∨ i = 1 :=
 match i with | ⟨0, _⟩ => inl rfl | ⟨1, _⟩ => inr rfl
private lemma s5_3 (i : Fin 3) : i = 0 ∨ i = 1 ∨ i = 2 :=
 match i with | ⟨0, _⟩ => inl rfl | ⟨1, _⟩ => inr (inl rfl) | ⟨2, _⟩ => inr (inr rfl)
private lemma s5_n (i : Fin 4) : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 :=
 match i with | ⟨0, _⟩ => inl rfl | ⟨1, _⟩ => inr (inl rfl) | ⟨2, _⟩ => inr (inr (inl rfl))
              | ⟨3, _⟩ => inr (inr (inr rfl))
private lemma s5_5 (i : Fin 5) : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 :=
 match i with | ⟨0, _⟩ => inl rfl | ⟨1, _⟩ => inr (inl rfl) | ⟨2, _⟩ => inr (inr (inl rfl))
              | ⟨3, _⟩ => inr (inr (inr (inl rfl))) | ⟨4, _⟩ => inr (inr (inr (inr rfl)))
private lemma s5_0 : (∞ : WithTop ℕ∞) ≠ 0 := by simp only [ne_eq, WithTop.coe_eq_zero,
 ENat.top_ne_zero, not_false_eq_true]
private lemma s5_1 : (1 : WithTop ℕ∞) ≤ ∞ := by simp only [WithTop.one_le_coe, le_top]
private abbrev ip (m p : ℕ) := (E m) [⋀^Fin p]→L[ℝ] ℝ
private lemma s5_S {m p : ℕ} (c : ℝ) (f : ip m p) (v : Fin p -> E m) : (c • f) v = c • f v := rfl
private lemma s5_X {m p : ℕ} (f g : ip m p) (v : Fin p -> E m) : (f + g) v = f v + g v := rfl
private lemma s5_7 {m p : ℕ} (f g : ip m p) (v : Fin p -> E m) : (f - g) v = f v - g v := rfl
private lemma s5_i {κ ι α : Type} [SMul κ α] (c : κ) (f : ι -> α) (i : ι) : (c • f) i = c • f i :=
 rfl
private lemma s5_U {ι α : Type} [Add α] (f g : ι -> α) (i : ι) : (f + g) i = f i + g i := rfl
private abbrev Y (m p : ℕ) := E m → ip m p
private lemma iq {m p : ℕ} (a : E m [⋀^Fin p]→ₗ[ℝ] ℝ) (v : Fin p -> E m) :
 a v = ∑ k : Fin p -> Fin m, (∏ r, v r (k r)) * a (fun r => single (k r) 1) := by
 conv_lhs => rw [show v = fun r => ∑ j : Fin m, v r j • (single j 1 : E m) from funext fun r =>
  pi_eq_sum_univ' (v r)]
 change a.toMultilinearMap _ = _; rw [MultilinearMap.map_sum]
 exact s5_ak rfl fun _ _ => by rw [MultilinearMap.map_smul_univ]; rfl
private def j4 {m p : ℕ} (α : E m [⋀^Fin p]→ₗ[ℝ] ℝ) : ip m p := ⟨⟨α.toMultilinearMap,
 (continuous_finsetSum Finset.univ fun k _ => (continuous_finsetProd Finset.univ fun r _ =>
 (continuous_apply (k r)).comp (continuous_apply r)).mul continuous_const).congr fun v => (iq α
 v).symm⟩, α.map_eq_zero_of_eq'⟩
private lemma bg {m p : ℕ} (α : E m [⋀^Fin p]→ₗ[ℝ] ℝ) (v : Fin p -> E m) : j4 α v = α v := rfl
private noncomputable def j3 {m p q : ℕ} (e : Fin p ≃ Fin q) (a : ip m p) : ip m q := j4
 (a.toAlternatingMap.domDomCongr e)
private lemma dq {m p q : ℕ} (e : Fin p ≃ Fin q) (a : ip m p) (v : Fin q -> E m) : j3 e a v = a (v ∘
 e) := bg _ v
private noncomputable def c7 {m p : ℕ} (v : Fin p → E m) : ip m p →L[ℝ] ℝ :=
 (ContinuousMultilinearMap.apply ℝ (fun _ : Fin p => E m) ℝ v).comp (toContinuousMultilinearMapCLM
 ℝ)
private lemma s5_w {m q : ℕ} (a : ip m q) (w : Fin q -> E m) (e : Perm (Fin q)) :
 ((sign e : ℤ) : ℝ) * a (w ∘ e) = a w := by
 rw [show a (w ∘ e) = sign e • a w from a.toAlternatingMap.map_perm w e]
 rcases units_eq_one_or (sign e) with h | h <;> simp only [h, Units.val_one, Int.cast_one, one_smul,
  one_mul, val_neg, Int.reduceNeg, Int.cast_neg, Units.neg_smul, mul_neg, neg_mul,
  neg_neg]
private lemma je {m p : ℕ} (b : ip m p) : b = ((p.factorial : ℕ) : ℝ)⁻¹ • ∑ k : Fin p -> Fin m, b
 (fun r => single (k r) 1) • j4 ((Matrix.detRowAlternating : E p [⋀^Fin p]→ₗ[ℝ] ℝ).compLinearMap
   (LinearMap.pi fun s => LinearMap.proj (k s))) := by
 ext v; simp only [s5_S, ContinuousAlternatingMap.sum_apply, bg, AlternatingMap.compLinearMap_apply,
  smul_eq_mul]
 change _ = _ * ∑ k : Fin p -> Fin m, _ * det (of fun r s => v r (k s))
 simp_rw [det_apply', s5_ai]; rw [sum_comm]
 have d (a : Perm (Fin p)) : (∑ k : Fin p -> Fin m, b (fun r => single (k r) 1) *
  (((sign a : ℤ) : ℝ) * ∏ r, v (a r) (k r))) = b v := by
  rw [← sum_comp (arrowCongr a.symm (Equiv.refl (Fin m))), show b v = b.toAlternatingMap v from rfl,
   iq b.toAlternatingMap v]
  refine s5_ak rfl fun k _ => ?_
  change b ((fun r => single (k r) 1) ∘ a) * (_ * ∏ r, v (a r) (k (a r))) = _
  rw [Equiv.prod_comp a fun r => v r (k r), s5_aA, ← s5_af, s5_w b (fun r => single (k r) 1) a,
   s5_ao]; rfl
 simp only [of_apply, ← s5_ai, d, sum_const, card_univ, card_perm, card_fin, nsmul_eq_mul]
 exact (inv_mul_cancel_left₀ ((Nat.cast_ne_zero (R := ℝ)).2 p.factorial_ne_zero) _).symm
private lemma ah {m p : ℕ} {α : Y m p} {U : Set (E m)} {n : WithTop ℕ∞} : ContDiffOn ℝ n α U ↔ ∀ v,
 ContDiffOn ℝ n (fun x => α x v) U :=
 ⟨fun h v => (c7 v).contDiff.comp_contDiffOn h, fun h => by
  rw [funext fun x => je (α x)]
  exact (s5_ag (c := ((p.factorial : ℕ) : ℝ)⁻¹)).smul (s5_aK fun (k : Fin p →
   Fin m) _ => (h _).smul s5_ag)⟩
private lemma cl {m p : ℕ} {α : Y m p} {x : E m} : s5_bn α x ↔ ∀ v, s5_bn
 (fun y => α y v) x :=
 ⟨fun h v => (c7 v).differentiableAt.comp x h, fun h => by
  rw [funext fun y => je (α y)]
  exact (DifferentiableAt.fun_sum fun (k : Fin p -> Fin m) _ => (h _).smul_const _).const_smul
   ((p.factorial : ℕ) : ℝ)⁻¹⟩
private lemma s5_cr {N : ℕ} (j : Fin (N + 1)) :
 ((sign j.cycleRange.symm : ℤ) : ℝ) = (-1 : ℝ) ^ j.1 ∧ j.cycleRange.symm 0 = j ∧
  ∀ r : Fin N, j.cycleRange.symm r.succ = j.succAbove r :=
 ⟨by rw [sign_symm, Fin.sign_cycleRange, Units.val_pow_eq_pow_val, val_neg, Units.val_one,
   Int.cast_pow, Int.cast_neg, Int.cast_one], j.cycleRange_symm_zero, j.cycleRange_symm_succ⟩
private lemma ic {m n : ℕ} (d : Fin (n + 1)) (F : E m -> (Fin n -> E m) -> ℝ)
 (v : Fin (n + 1) -> E m) :
 (∑ j, (-1 : ℝ) ^ j.1 * ∑ e : Perm (Fin n), ((sign e : ℤ) : ℝ) * F (v j) (j.removeNth v ∘ e)) =
  (-1 : ℝ) ^ d.1 * ∑ c : Perm (Fin (n + 1)),
   ((sign c : ℤ) : ℝ) * F (v (c d)) (fun r => v (c (d.succAbove r))) := by
 let D := decomposeFin (n := n)
 let φ : Fin (n + 1) × Perm (Fin n) ≃ Perm (Fin (n + 1)) :=
  ⟨fun p => d.cycleRange.trans ((D.symm (0, p.2)).trans p.1.cycleRange.symm),
   fun c => (c d, (D (d.cycleRange.symm.trans (c.trans (c d).cycleRange))).2),
   fun ⟨j, e⟩ => by
    have h0 : (d.cycleRange.trans ((D.symm (0, e)).trans j.cycleRange.symm)) d = j := by
     dsimp only [trans_apply]
     rw [d.cycleRange_self, decomposeFin_symm_apply_zero, j.cycleRange_symm_zero]
    refine Prod.ext h0 ?_; dsimp only; rw [h0]
    exact s5_ab Prod.snd ((show D _ = (0, e) from D.eq_symm_apply.1 (Equiv.ext fun x => by simp only
     [trans_apply, Equiv.apply_symm_apply]))),
   fun c => by
    set u := d.cycleRange.symm.trans (c.trans (c d).cycleRange)
    have hp : (D u).1 = 0 := by
     rw [← decomposeFin_symm_apply_zero (p := (D u).1) (D u).2, Prod.mk.eta, D.symm_apply_apply]
     simp only [u, trans_apply, d.cycleRange_symm_zero, Fin.cycleRange_self]
    have hu : D.symm (0, (D u).2) = u := by rw [← hp, Prod.mk.eta, D.symm_apply_apply]
    ext x; dsimp only [trans_apply]; rw [hu]; simp only [u, trans_apply, s5_aO]⟩
 simp_rw [s5_ai, ← Fintype.sum_prod_type']; refine sum_equiv φ _ _ fun ⟨j, e⟩ => ?_
 dsimp only
 have hs : ((sign (φ (j, e)) : ℤ) : ℝ) = (-1) ^ d.1 * ((-1) ^ j.1 * ((sign e : ℤ) : ℝ)) := by
  simp only [φ, D, coe_fn_mk, sign_trans, decomposeFin.symm_sign, ↓reduceIte, one_mul, val_mul,
   Int.cast_mul, (s5_cr j).1, Fin.sign_cycleRange, Units.val_pow_eq_pow_val,
   val_neg, Units.val_one, Int.cast_pow, Int.cast_neg, Int.cast_one]; ring
 rw [← s5_af ((-1 : ℝ) ^ d.1), hs, ← s5_af ((-1 : ℝ) ^ d.1), ← pow_add, ← two_mul,
  (even_two_mul _).neg_one_pow, one_mul, show φ (j, e) d = j by
   simp only [φ, D, coe_fn_mk, trans_apply, d.cycleRange_self, decomposeFin_symm_apply_zero,
    j.cycleRange_symm_zero], s5_af]
 exact s5_ab (_ * ·) (s5_ab (_ * F (v j) ·) (funext fun r => s5_ab v (by
  simp only [φ, D, coe_fn_mk, trans_apply, d.cycleRange_succAbove, decomposeFin_symm_apply_succ,
   swap_self, refl_apply, j.cycleRange_symm_succ])))
private noncomputable abbrev W {m p : ℕ} (α : Y m p) : Y m (p + 1) := extDeriv α
private lemma gw {m p : ℕ} (α : Y m p) (x : E m) (v : Fin (p + 1) -> E m) :
 W α x v = ∑ j : Fin (p + 1), (-1 : ℝ) ^ j.1 * (fderiv ℝ α x (v j)) (j.removeNth v) := by
 simp only [extDeriv, ContinuousAlternatingMap.alternatizeUncurryFin_apply, Int.reduceNeg,
  zsmul_eq_mul, Int.cast_pow, Int.cast_neg, Int.cast_one]
private lemma bp {m p : ℕ} {α : Y m p} {x : E m} (a : DifferentiableAt ℝ α x) (v : Fin (p + 1) → E
 m) : W α x v = ∑ j : Fin (p + 1), (-1 : ℝ) ^ j.1 *
  fderiv ℝ (fun y => α y (j.removeNth v)) x (v j) := by
 simpa only [Int.reduceNeg, zsmul_eq_mul, Int.cast_pow, Int.cast_neg,
  Int.cast_one] using extDeriv_apply a v
private lemma bt {m p : ℕ} {α β : Y m p} {x : E m} (h : α =ᶠ[𝓝 x] β) : W α x = W β x :=
 h.extDeriv_eq
private lemma i3 {m p : ℕ} (c : ip m p) (x : E m) : W (fun _ => c) x = 0 := by ext; simp only [gw,
 fderiv_fun_const, Pi.zero_apply, zero_apply, ContinuousAlternatingMap.coe_zero, mul_zero,
 Finset.sum_const_zero]
private lemma dx {m p : ℕ} {α β : Y m p} {x : E m} (a : DifferentiableAt ℝ α x) (b :
 DifferentiableAt ℝ β x) : W (fun y => α y + β y) x = W α x + W β x := extDeriv_fun_add a b
private lemma cv {m p : ℕ} (c : ℝ) (α : Y m p) (x : E m) : W (fun y => c • α y) x = c • W α x :=
 extDeriv_fun_smul c α
private lemma g7 {m p : ℕ} {α β : Y m p} {x : E m} (a : s5_bn α x) (b : s5_bn β x) :
 W (fun y => α y - β y) x = W α x - W β x := by
 have e1 (z : E m [⋀^Fin p]→L[ℝ] ℝ) : (-1 : ℝ) • z = -z :=
  (neg_smul 1 z).trans (congrArg _ (one_smul ℝ z))
 have e2 (z : E m [⋀^Fin (p + 1)]→L[ℝ] ℝ) : -z = (-1 : ℝ) • z :=
  ((neg_smul 1 z).trans (congrArg _ (one_smul ℝ z))).symm
 rw [show (fun y => α y - β y) = fun y => α y + (-1 : ℝ) • β y from
  funext fun y => (s5_a2 _ _).trans (congrArg _ (e1 (β y)).symm), s5_a2, e2, ← cv]
 exact extDeriv_fun_add a (b.const_smul (-1 : ℝ))
private lemma cx {m p : ℕ} {α : Y m p} {U : Set (E m)} (b : IsOpen U) (a : s5_bm α U) :
 s5_bm (W α) U :=
 ah.2 fun v => (s5_aK fun j _ => s5_ag.mul (((ah.1 a (j.removeNth v)).fderiv_of_isOpen b (by
    simp only [ENat.coe_top_add_one, le_rfl])).clm_apply
   s5_ag)).congr fun _ h => bp (ar a (b.mem_nhds h)) v
private lemma s5_o {m p} {α : Y m p} {U x} (h : s5_bm α U) (u : U ∈ 𝓝 x) : s5_bn α x := ar h u
private lemma s5_R {m p} {α : Y m p} {U x} (h : s5_bm α U) (u : U ∈ 𝓝 x) :
 ContDiffAt ℝ ∞ α x := h.contDiffAt u
private lemma s5_P {m p} {α : Y m p} {U S} (h : s5_bm α U) (s : S ⊆ U) : s5_bm α S := h.mono s
private lemma s5_c7 {m p} (v : Fin p -> E m) (a : ip m p) : c7 v a = a v := rfl
private lemma s5_ad {m p} {α β : Y m p} {U} (a : s5_bm α U) (b : s5_bm β U) :
 s5_bm (fun x => α x + β x) U := a.add b
private lemma s5_sb {m p} {α β : Y m p} {U} (a : s5_bm α U) (b : s5_bm β U) :
 s5_bm (fun x => α x - β x) U := a.sub b
private lemma s5_6 {m p} {α β : Y m p} {U x} (h : ContDiffAt ℝ ∞ α x) (e : β =ᶠ[𝓝 x] α) :
 ContDiffWithinAt ℝ ∞ β U x := (h.congr_of_eventuallyEq e).contDiffWithinAt
private lemma er {m p : ℕ} {α : Y m p} {x : E m} (a : ContDiffAt ℝ ∞ α x) : W (W α) x = 0 :=
 extDeriv_extDeriv_apply a (by rw [minSmoothness_of_isRCLikeNormedField]; exact coe_le_coe.2 le_top)
private noncomputable def V {m n p : ℕ} (g : E m → E n) (α : Y n p) : Y m p := fun x => (α (g
 x)).compContinuousLinearMap (fderiv ℝ g x)
private lemma al {m n p : ℕ} (g : E m → E n) (α : Y n p) (x : E m) (v : Fin p → E m) : V g α x v = α
 (g x) (fun i => fderiv ℝ g x (v i)) := rfl
private lemma cs {m n p : ℕ} {g : E m → E n} {α β : Y n p}
 {x : E m} (h : α (g x) = β (g x)) : V g α x = V g β x := by
 simp only [V, h]
private lemma bk {m n k p : ℕ} {f : E m → E n} {g : E n → E k} {x : E m} (a : DifferentiableAt ℝ f
 x) (b : DifferentiableAt ℝ g (f x)) (α : Y k p) :
 V (g ∘ f) α x = V f (V g α) x := by
 ext v; simp only [al, comp_apply, fderiv_comp x b a, s5_aE]
private lemma bm {m n p : ℕ} {g : E m → E n} {α : Y n p} {U : Set (E m)} {a : Set (E n)} (h : IsOpen
 U) (e : ContDiffOn ℝ ∞ g U) (b : ContDiffOn ℝ ∞ α a) (d : MapsTo g U a) : ContDiffOn ℝ ∞ (V g α) U
 := ah.2 fun v => (s5_aK fun (k : Fin p -> Fin n) _ => ((prod_induction (s := (Finset.univ :
 Finset (Fin p))) (fun r : Fin p => fun x => fderiv ℝ g x (v r) (k r)) (fun f => s5_bm f U)
 (fun _ _ => ContDiffOn.mul) (s5_ag (c := (1 : ℝ))) fun r _ => (s5_as ℝ ℝ (k
 r)).comp_contDiffOn ((e.fderiv_of_isOpen h (by
   simp only [ENat.coe_top_add_one, Std.le_refl])).clm_apply s5_ag)).congr fun x _ =>
 (prod_apply x Finset.univ fun r y => fderiv ℝ g y (v r) (k r)).symm).mul ((ah.1 b _).comp e
 d)).congr fun x _ => iq (α (g x)).toAlternatingMap fun r => fderiv ℝ g x (v r)
private lemma b7 {m n p : ℕ} {g : E m → E n} {α : Y n p} {x : E m} (b : ContDiffAt ℝ ∞ g x) (a :
 ContDiffAt ℝ ∞ α (g x)) : W (V g α) x = V g (W α) x := extDeriv_pullback (a.differentiableAt (by
 exact s5_0)) b (by rw [minSmoothness_of_isRCLikeNormedField]; exact coe_le_coe.2 le_top)
private noncomputable def Z {m p q : ℕ} (α : Y m p) (β : Y m q) : Y m (p + q) := fun x =>
 ((p.factorial * q.factorial : ℕ) : ℝ)⁻¹ • j4 (alternatization ⟨fun v => α x (v ∘ castAdd q) * β x
 (v ∘ natAdd p), fun v k _ _ => by
    obtain ⟨i | r, rfl⟩ := finSumFinEquiv.surjective k
    · simp [update_comp_eq_of_injective v (castAdd_injective p q), show ∀ z, update v (castAdd q i)
       z ∘ natAdd p = v ∘ natAdd p from fun _ => funext fun r => update_of_ne (ne_of_val_ne (by
       dsimp; omega)) _ _, add_mul]
    · simp [update_comp_eq_of_injective v (natAdd_injective q p), show ∀ z, update v (natAdd p r) z
       ∘ castAdd q = v ∘ castAdd q from fun _ => funext fun i => update_of_ne (ne_of_val_ne (by
       dsimp; omega)) _ _, mul_add],
   fun v k _ _ => by
    obtain ⟨i | r, rfl⟩ := finSumFinEquiv.surjective k
    · simp [update_comp_eq_of_injective v (castAdd_injective p q), show ∀ z, update v (castAdd q i)
       z ∘ natAdd p = v ∘ natAdd p from fun _ => funext fun r => update_of_ne (ne_of_val_ne (by
       dsimp; omega)) _ _, mul_assoc]
    · simp [update_comp_eq_of_injective v (natAdd_injective q p), show ∀ z, update v (natAdd p r) z
       ∘ castAdd q = v ∘ castAdd q from fun _ => funext fun i => update_of_ne (ne_of_val_ne (by
       dsimp; omega)) _ _, mul_left_comm] ⟩)
private lemma ax {m p q : ℕ} (α : Y m p) (β : Y m q) (x : E m) (v : Fin (p + q) → E m) : Z α β x v =
 ((p.factorial * q.factorial : ℕ) : ℝ)⁻¹ * ∑ a : Perm (Fin (p + q)), ((sign a : ℤ) : ℝ) *
   (α x (fun i => v (a (castAdd q i))) * β x (fun r => v (a (natAdd p r)))) := by
 rw [Z, ContinuousAlternatingMap.smul_apply, bg]; change _ * (alternatization _ v) = _
 simp only [MultilinearMap.alternatization_apply, mul_sum, Units.smul_def, zsmul_eq_mul]; rfl
private lemma b3 {m p q : ℕ} {α : Y m p} {β : Y m q} {U : Set (E m)} (a : ContDiffOn ℝ ∞ α U) (b :
 ContDiffOn ℝ ∞ β U) : ContDiffOn ℝ ∞ (Z α β) U := ah.2 fun _ => (s5_ag.mul
 (s5_aK fun _ _ => s5_ag.mul ((ah.1 a _).mul (ah.1 b _)))).congr fun _ _ => ax _
 _ _ _
private lemma f4 {m n p q : ℕ} (g : E m -> E n) (α : Y n p) (β : Y n q) (x : E m) :
 V g (Z α β) x = Z (V g α) (V g β) x := by
 ext v; simp only [al, ax, Nat.cast_mul, mul_inv_rev]
private lemma fh {m p q : ℕ} (α : Y m p) (x : E m) : Z α (0 : Y m q) x = 0 := by ext v; simp only
 [ax, Nat.cast_mul, mul_inv_rev, Pi.zero_apply, ContinuousAlternatingMap.coe_zero, mul_zero,
 Finset.sum_const_zero]
private lemma d8 {m p q : ℕ} {α₁ α₂ : Y m p} {a b : Y m q} {x : E m}
 (c : α₁ x = α₂ x) (d : a x = b x) : Z α₁ a x = Z α₂ b x := by
 ext v; rw [ax, ax, c, d]
private lemma m6 {m p q : ℕ} (α : Y m p) (β : Y m q) (x : E m) (v : Fin (p + q + 1) -> E m) :
 Z (W α) β x (v ∘ finCongr (s5_be p 1 q)) = ((p.factorial * q.factorial : ℕ) : ℝ)⁻¹ *
  ∑ a : Perm (Fin (p + q + 1)), ((sign a : ℤ) : ℝ) *
   (fderiv ℝ α x (v (a 0)) (fun i => v (a (castAdd q i).succ)) *
    β x (fun r => v (a (natAdd p r).succ))) := by
 let e := finCongr (s5_be p 1 q); simp only [ax, gw, comp_apply, sum_mul, s5_ai]
 rw [sum_comm]; simp_rw [← s5_ai]
 have h (j : Fin (p + 1)) : (∑ b : Perm (Fin (p + 1 + q)), ((sign b : ℤ) : ℝ) * ((-1) ^ j.1 *
  fderiv ℝ α x (v (e (b (castAdd q j)))) (j.removeNth fun i => v (e (b (castAdd q i)))) *
  β x (fun r => v (e (b (natAdd (p + 1) r)))))) = ∑ a : Perm (Fin (p + q + 1)), ((sign a : ℤ) : ℝ) *
  (fderiv ℝ α x (v (a 0)) (fun i => v (a (castAdd q i).succ)) * β x (fun r => v (a (natAdd p
   r).succ))) := by
  let j' : Fin (p + q + 1) := ⟨j.1, by omega⟩; obtain ⟨n, f, g⟩ := s5_cr j'
  let c := j'.cycleRange.symm; refine sum_equiv ((permCongr e).trans (.mulRight c)) _ _ fun b => ?_
  let a : Perm (Fin (p + q + 1)) := permCongr e b * c
  have d : ((sign a : ℤ) : ℝ) = ((sign b : ℤ) : ℝ) * (-1) ^ j.1 := by
   rw [show a = permCongr e b * c from rfl, Perm.sign_mul, sign_permCongr, val_mul, Int.cast_mul,
    show ((sign c : ℤ) : ℝ) = (-1) ^ j.1 from n]
  change _ = ((sign a : ℤ) : ℝ) * (fderiv ℝ α x (v (a 0)) (fun i => v (a (castAdd q i).succ)) *
   β x (fun r => v (a (natAdd p r).succ)))
  rw [show e (b (castAdd q j)) = a 0 by change _ = e (b (e.symm (c 0))); rw [f]; rfl,
   show (j.removeNth fun i => v (e (b (castAdd q i)))) = fun i => v (a (castAdd q i).succ) from
    funext fun i => s5_ab (v ∘ e ∘ b) (Fin.ext (by
     change (j.succAbove i).1 = (c (castAdd q i).succ).1; rw [g]
     simp only [succAbove, Fin.lt_def, Fin.val_castSucc, Fin.val_castAdd, j']; split_ifs <;> rfl)),
   show (fun r => v (e (b (natAdd (p + 1) r)))) = fun r => v (a (natAdd p r).succ) from
    funext fun r => s5_ab (v ∘ e ∘ b) (Fin.ext (by
     change p + 1 + r.1 = (c (natAdd p r).succ).1; rw [g, Fin.succAbove_of_le_castSucc _ _
      (Fin.le_def.2 (by dsimp [j']; omega))]; dsimp; omega)), d]; ring
 rw [s5_ak rfl fun j _ => h j, sum_const, card_univ, card_fin, nsmul_eq_mul, ← s5_af,
  Nat.factorial_succ p]
 congr 1; simp only [Nat.cast_mul, mul_inv]
 rw [s5_af ((p + 1 : ℕ) : ℝ)⁻¹, s5_ao _ ((p + 1 : ℕ) : ℝ),
  mul_inv_cancel_left₀ (Nat.cast_ne_zero.2 p.succ_ne_zero)]
private lemma dk {m p q : ℕ} {α : Y m p} {β : Y m q} {x : E m} (l : DifferentiableAt ℝ α x) (n :
 DifferentiableAt ℝ β x) : W (Z α β) x = j3 (finCongr (Nat.add_right_comm p 1 q)) (Z (W α) β x) +
   ((-1 : ℝ) ^ p) • Z α (W β) x := by
 have s : s5_bn (Z α β) x := cl.2 fun w => by
  simp_rw [ax]; exact (DifferentiableAt.fun_sum fun _ _ => (((c7 _).differentiableAt.comp x l).mul
   ((c7 _).differentiableAt.comp x n)).const_mul _).const_mul _
 ext v; rw [bp s]; let K : ℝ := ((p.factorial * q.factorial : ℕ) : ℝ)⁻¹
 let d : Fin (p + q + 1) := ⟨p, by omega⟩
 have F (j : Fin (p + q + 1)) : fderiv ℝ (fun y => Z α β y (j.removeNth v)) x (v j) = K *
  ∑ c : Perm (Fin (p + q)), ((sign c : ℤ) : ℝ) * ((fderiv ℝ α x (v j))
   (j.removeNth v ∘ c ∘ castAdd q) * β x (j.removeNth v ∘ c ∘ natAdd p) +
   α x (j.removeNth v ∘ c ∘ castAdd q) * (fderiv ℝ β x (v j)) (j.removeNth v ∘ c ∘ natAdd p)) := by
  rw [(((HasFDerivAt.sum fun (c : Perm (Fin (p + q))) (_ : c ∈ Finset.univ) =>
   (((c7 (j.removeNth v ∘ ⇑c ∘ castAdd q)).hasFDerivAt.comp x l.hasFDerivAt).mul
    ((c7 (j.removeNth v ∘ ⇑c ∘ natAdd p)).hasFDerivAt.comp x n.hasFDerivAt)).const_mul
    ((sign c : ℤ) : ℝ)).const_mul K).congr_of_eventuallyEq (s5_al fun y =>
    (ax α β y (j.removeNth v)).trans (by
      simp only [Nat.cast_mul, mul_inv_rev, comp_def, s5_c7, Pi.mul_apply, Finset.sum_apply,
       K]))).fderiv]
  simp only [smul_apply, sum_apply, add_apply, smul_eq_mul, s5_aE]
  exact s5_ab (K * ·) (s5_ak rfl fun _ _ => by simp only [s5_c7, comp_def]; ring)
 simp_rw [F, s5_aA _ K, ← s5_ai, mul_add, sum_add_distrib, mul_add, sum_add_distrib]
 refine (s5_ab (K * ·) (congrArg₂ (· + ·) (ic 0 (fun a b => fderiv ℝ α x a (fun i =>
  b (castAdd q i)) * β x (fun r => b (natAdd p r))) v) (ic d (fun a b => α x (fun i =>
  b (castAdd q i)) * fderiv ℝ β x a (fun r => b (natAdd p r))) v))).trans ?_
 rw [s5_X, s5_S, smul_eq_mul, dq, m6]
 simp only [K, val_zero, pow_zero, one_mul, Fin.succAbove_zero]
 have H : Z α (W β) x v = K * ∑ f : Perm (Fin (p + q + 1)), ((sign f : ℤ) : ℝ) *
  (α x (fun i => v (f (d.succAbove (castAdd q i)))) * fderiv ℝ β x (v (f d))
   (fun r => v (f (d.succAbove (natAdd p r))))) := by
  simp only [ax, gw, s5_ai]; rw [sum_comm]
  have I (j : Fin (q + 1)) : (∑ c : Perm (Fin (p + (q + 1))), ((sign c : ℤ) : ℝ) *
   (α x (fun i => v (c (castAdd (q + 1) i))) * ((-1) ^ j.1 * fderiv ℝ β x (v (c (natAdd p j)))
    (j.removeNth fun r => v (c (natAdd p r)))))) = ∑ f : Perm (Fin (p + q + 1)), ((sign f : ℤ) : ℝ)
   * (α x (fun i => v (f (d.succAbove (castAdd q i)))) * fderiv ℝ β x (v (f d))
    (fun r => v (f (d.succAbove (natAdd p r))))) := by
   obtain ⟨L, B, M⟩ := s5_cr j; let e := finCongr (Nat.add_assoc p q 1)
   let g : Perm (Fin (p + (q + 1))) := permCongr finSumFinEquiv
    (Perm.sumCongr (1 : Perm (Fin p)) j.cycleRange.symm)
   refine sum_equiv ((Equiv.mulRight g).trans (permCongr e.symm)) _ _ fun c => ?_
   let f : Perm (Fin (p + q + 1)) := permCongr e.symm (c * g)
   have A : ((sign f : ℤ) : ℝ) = ((sign c : ℤ) : ℝ) * (-1) ^ j.1 := by
    rw [sign_permCongr e.symm (c * g), Perm.sign_mul]; simp only [sign_permCongr, sign_sumCongr,
     Perm.sign_one, one_mul, val_mul, Int.cast_mul, L, g]
   have k (i) : g (castAdd (q + 1) i) = castAdd (q + 1) i := by
    simp only [g, permCongr_apply, finSumFinEquiv_symm_apply_castAdd, sumCongr_apply, Perm.coe_one,
     Sum.map_inl, id_eq, s5_a9]
   have h (t) : g (natAdd p t) = natAdd p (j.cycleRange.symm t) := by
    simp only [g, permCongr_apply, finSumFinEquiv_symm_apply_natAdd, sumCongr_apply, Sum.map_inr,
     s5_aW]
   have R : c (natAdd p j) = f d := by
    change _ = e.symm (c (g (e d)))
    rw [show e d = natAdd p 0 from Fin.ext (Nat.add_zero p).symm, h, B]; rfl
   have P : (fun i => v (c (castAdd (q + 1) i))) = fun i => v (f (d.succAbove (castAdd q i))) :=
    funext fun i => s5_ab v (by
     change _ = e.symm (c (g (e _)))
     rw [show e (d.succAbove (castAdd q i)) = castAdd (q + 1) i from Fin.ext
      (by dsimp only [e, d, succAbove]; rw [if_pos (Fin.lt_def.2 i.2)]; rfl), k]; rfl)
   have C : (j.removeNth fun r => v (c (natAdd p r))) = fun r => v (f (d.succAbove (natAdd p r))) :=
    funext fun r => s5_ab v (by
     change _ = e.symm (c (g (e _)))
     rw [show e (d.succAbove (natAdd p r)) = natAdd p r.succ from Fin.ext
      (by dsimp only [e, d, succAbove]; rw [if_neg (mt Fin.lt_def.1 (by dsimp; omega))]; exact
       Nat.add_assoc p r.1 1), h, M]; rfl)
   change _ = ((sign f : ℤ) : ℝ) * (α x (fun i => v (f (d.succAbove (castAdd q i)))) *
    fderiv ℝ β x (v (f d)) (fun r => v (f (d.succAbove (natAdd p r))))); rw [R, P, C, A]; ring
  simp_rw [← s5_ai]; rw [s5_ak rfl fun j _ => I j, sum_const, card_univ, card_fin, nsmul_eq_mul,
   Nat.factorial_succ q]; simp only [K, Nat.cast_mul, mul_inv, ← s5_af]
  rw [mul_right_comm _ _ ((q + 1 : ℕ) : ℝ),
   inv_mul_cancel_right₀ (Nat.cast_ne_zero.2 q.succ_ne_zero)]
 rw [H]; dsimp only [K]; ring
private lemma hasDerivAt_pi' {m : ℕ} {f : ℝ → E m} {f' : E m} {t : ℝ} (h : ∀ k, HasDerivAt (fun s =>
 f s k) (f' k) t) : HasDerivAt f f' t := hasDerivAt_iff_hasFDerivAt.2 ((hasFDerivAt_pi.2 fun k => (h
 k).hasFDerivAt).congr_fderiv (ext_ring (funext fun _ => rfl)))
private noncomputable def cp (m : ℕ) : Y (m + 1) m := fun y => (o y ^ (-((m + 1 : ℕ) : ℤ))) • j4
 (AlternatingMap.mk
  (let d [DecidableEq (Fin m)] (w : Fin m → E (m + 1)) (i : Fin m) (c : E (m + 1)) :
   of (cons y (update w i c)) = updateRow (of (cons y w)) i.succ c :=
   Matrix.ext (cases (fun _ => by simp [Matrix.updateRow_apply, (Fin.succ_ne_zero i).symm])
    fun k _ => by by_cases h : k = i <;> simp [h, Matrix.updateRow_apply, succ_inj])
  ⟨fun w => (of (cons y w)).det, fun w i a b => (congrArg det (d w i (a + b))).trans
   ((det_updateRow_add _ i.succ a b).trans (by rw [← d w i a, ← d w i b])), fun w i c a => (congrArg
   det (d w i (c • a))).trans ((det_updateRow_smul _ i.succ c a).trans (by rw [← d w i a]; rfl))⟩)
  fun _ _ _ h n => Matrix.det_zero_of_row_eq (fun e => n (Fin.succ_injective _ e)) (funext fun _ =>
   congrFun h _))
private lemma gj (m : ℕ) : s5_bm (cp m) {y | y ≠ 0} := ah.2 fun w => (((ContDiffOn.pow (fun
 _ h => (a9 h).contDiffWithinAt) (m + 1)).inv fun _ h => s5_au _ (a8 h).ne').mul
 (s5_aK fun (a : Perm (Fin (m + 1))) _ => s5_ag.mul ((prod_induction (fun i (y :
 E (m + 1)) => (cons y w : Fin (m + 1) -> _) (a i) i) (fun f => s5_bm f {y | y ≠ 0}) (fun _
 _ => ContDiffOn.mul) s5_ag fun i _ => cases (motive := fun k => s5_bm (fun y :
 E (m + 1) => (cons y w : Fin (m + 1) -> _) k i) {y | y ≠ 0}) (s5_as ℝ ℝ i).contDiffOn (fun
 _ => s5_ag) (a i)).congr fun y _ => (prod_apply y Finset.univ fun i z => (cons z w : Fin
 (m + 1) -> _) (a i) i).symm))).congr fun _ _ => by simp only [cp, s5_S, bg, AlternatingMap.coe_mk,
   MultilinearMap.coe_mk, det_apply', smul_eq_mul]; rfl
private lemma cq {m : ℕ} (x c : E m) : HasFDerivAt (fun y => J (y - c)) (∑ k : Fin m, (2 * (x - c)
 k) • proj (R := ℝ) (φ := fun _ : Fin m => ℝ) k) x := ((HasFDerivAt.fun_sum fun k (_ : k ∈
 Finset.univ) => (((proj (R := ℝ) (φ := fun _ : Fin m => ℝ) k).hasFDerivAt (x := x)).sub
 (s5_aP (c k) x)).pow 2).congr_fderiv (s5_aY fun _ => by
 simp only [Pi.sub_apply, proj_apply, Nat.add_one_sub_one, pow_one, nsmul_eq_mul, Nat.cast_ofNat,
  sub_zero, sum_apply, smul_apply, smul_eq_mul]))
private lemma jm (m : ℕ) {y : E (m + 1)} (A : y ≠ 0) : W (cp m) y = 0 := by
 have f : 0 < o y := a8 A; have fn := f.ne'; set r := o y
 have q : HasFDerivAt o (∑ k, (y k / r) • proj k) y :=
  ((by simpa only [sub_zero] using cq y 0 : HasFDerivAt J _ y).sqrt (av A).ne').congr_fderiv
   (s5_aY fun _ => by
    simp only [sum_apply, smul_apply, proj_apply, smul_eq_mul, s5_ai]
    exact s5_ak rfl fun _ _ => by simp only [r, o, s5_az, mul_inv]; ring)
 have l : HasFDerivAt (fun z => (o z ^ (m + 1))⁻¹)
  (-(((m + 1 : ℕ) : ℝ) * (r ^ (m + 3))⁻¹) • ∑ k, y k • proj k) y :=
  ((hasFDerivAt_inv (s5_au _ fn)).comp y (q.pow (m + 1))).congr_fderiv (by
   have e1 : r ^ m * r⁻¹ * ((r ^ (m + 1)) ^ 2)⁻¹ = (r ^ (m + 3))⁻¹ := by
    simp only [show m + 3 = m + 1 + 1 + 1 from rfl, pow_succ, mul_inv]
    linear_combination (r⁻¹) ^ 3 * (r ^ m)⁻¹ * s5_aG (s5_au m fn)
   ext w; simp only [s5_aE, smul_apply, sum_apply, proj_apply, toSpanSingleton_apply, smul_eq_mul,
    s5_ai, sum_mul, Nat.add_sub_cancel, nsmul_eq_mul,
    s5_az, show o y = r from rfl]
   exact s5_ak rfl fun k _ => by rw [← e1]; ring)
 have e (w : Fin m -> E (m + 1)) (c) : of (cons c w) = updateRow (of (cons 0 w)) 0 c :=
  s5_aw (cases (fun _ => (s5_aj (Matrix.updateRow_self) _).symm)
   fun i _ => (s5_aj (Matrix.updateRow_ne i.succ_ne_zero) _).symm)
 let d (w : Fin m -> E (m + 1)) : E (m + 1) →L[ℝ] ℝ := LinearMap.toContinuousLinearMap
  ⟨⟨fun u => (of (cons u w)).det, fun a b => by rw [e w (a + b), e w a, e w b,
   ← det_updateRow_add]⟩,
   fun c a => by dsimp only; rw [e w (c • a), e w a,
    det_updateRow_smul]; exact (smul_eq_mul _ _).symm⟩
 ext v; rw [bp (s5_o (gj m) (s5_ah.mem_nhds A))]
 have D (j : Fin (m + 1)) : fderiv ℝ (fun z => cp m z (j.removeNth v)) y (v j) =
  (r ^ (m + 1))⁻¹ * (of (cons (v j) (j.removeNth v))).det -
   ((m + 1 : ℕ) : ℝ) * (r ^ (m + 3))⁻¹ * (∑ k,
    y k * v j k) * (of (cons y (j.removeNth v))).det := by
  have hd : HasFDerivAt (fun z => cp m z (j.removeNth v)) _ y :=
   (l.mul (d (j.removeNth v)).hasFDerivAt).congr_of_eventuallyEq (s5_al fun z => by
    simp only [cp, s5_S, bg, smul_eq_mul, zpow_neg, zpow_natCast]; rfl)
  rw [hd.fderiv]; simp only [add_apply, smul_apply, sum_apply, proj_apply, smul_eq_mul,
   show d (j.removeNth v) y = (of (cons y (j.removeNth v))).det from rfl,
   show d (j.removeNth v) (v j) = (of (cons (v j) (j.removeNth v))).det from rfl]; ring
 have t (j : Fin (m + 1)) : (-1 : ℝ) ^ j.1 * (of (cons (v j) (j.removeNth v))).det = (of v).det :=
  by
  obtain ⟨H, p, h⟩ := s5_cr j
  rw [show of (cons (v j) (j.removeNth v)) = (of v).submatrix j.cycleRange.symm id from
   s5_aw (cases (fun _ => by rw [of_apply, cons_zero, submatrix_apply, p]; rfl)
    fun i _ => by rw [of_apply, cons_succ, removeNth, submatrix_apply, h]; rfl),
   Matrix.det_permute, H, ← s5_af, ← pow_add, ← two_mul, (even_two_mul _).neg_one_pow, one_mul]
 have n (k) : (∑ j : Fin (m + 1), (-1 : ℝ) ^ j.1 * v j k * (of (cons y (j.removeNth v))).det) =
  y k * (of v).det := by
  let B := of (cons (cons (y k) y) fun j => cons (v j k) (v j))
  have p : B.det = 0 := Matrix.det_zero_of_column_eq k.succ_ne_zero.symm (cases rfl fun _ => rfl)
  rw [det_succ_column_zero, sum_univ_succ, val_zero, pow_zero, one_mul,
   show (∑ x : Fin (m + 1), _) = -(∑ j : Fin (m + 1), (-1 : ℝ) ^ j.1 * v j k *
    (of (cons y (j.removeNth v))).det) by
    rw [← sum_neg_distrib]; refine s5_ak rfl fun j _ => ?_
    rw [val_succ, pow_succ, show B.submatrix j.succ.succAbove Fin.succ = of (cons y (j.removeNth v))
     from s5_aw (cases (fun _ => rfl) fun i _ => s5_ab (B · _) (j.succ_succAbove_succ i))]
    rw [show B j.succ 0 = v j k from rfl]; ring] at p
  exact (s5_bh p).symm
 simp_rw [D, mul_sub, sum_sub_distrib, s5_aA ((-1 : ℝ) ^ _) ((r ^ (m + 1))⁻¹), t, sum_const,
  card_univ, card_fin, nsmul_eq_mul]
 rw [show (∑ j : Fin (m + 1), (-1 : ℝ) ^ j.1 * (((m + 1 : ℕ) : ℝ) * (r ^ (m + 3))⁻¹ *
   (∑ k, y k * v j k) * (of (cons y (j.removeNth v))).det)) =
   ((m + 1 : ℕ) : ℝ) * (r ^ (m + 3))⁻¹ * (r ^ 2 * (of v).det) by
  set C0 := ((m + 1 : ℕ) : ℝ) * (r ^ (m + 3))⁻¹
  have lk (k) : (∑ j : Fin (m + 1), (-1 : ℝ) ^ j.1 * (C0 * (y k * v j k) *
   (of (cons y (j.removeNth v))).det)) = C0 * (y k ^ 2 * (of v).det) := by
   rw [show (∑ j : Fin (m + 1), _) = C0 * y k * ∑ j : Fin (m + 1), (-1 : ℝ) ^ j.1 * v j k *
    (of (cons y (j.removeNth v))).det by rw [s5_ai]; exact s5_ak rfl fun _ _ => by ring, n k]; ring
  rw [show r ^ 2 = ∑ k, y k ^ 2 from a7 y, sum_mul, s5_ai, ← s5_ak rfl fun k _ => lk k,
   ← sum_comm]; exact s5_ak rfl fun _ _ => by simp_rw [s5_ai, sum_mul, s5_ai],
  show r ^ (m + 3) = r ^ (m + 1) * r ^ 2 from pow_add r (m + 1) 2, mul_inv]
 change _ = (0 : ℝ); simp only [← s5_af]; rw [inv_mul_cancel_right₀ (s5_au 2 fn), sub_self]
private noncomputable def omega4 : Y 5 4 := fun y => (3 / (8 * π ^ 2) : ℝ) • cp 4 y
private lemma it : s5_bm omega4 {y | y ≠ 0} := ah.2 fun v => s5_ag.mul (ah.1 (gj 4) v)
private lemma la {y : E 5} (a : y ≠ 0) : W omega4 y = 0 := by
 unfold omega4; rw [cv, jm 4 a, smul_zero]
private noncomputable def dj (t : ℝ) : ℝ := (∫ s : ℝ, fm s)⁻¹ * fm t
private lemma dh : ContDiff ℝ ∞ dj := s5_aq.mul iy
private lemma az {t : ℝ} (a : 1 / 64 ≤ |t|) : dj t = 0 := by simp only [dj, il a, mul_zero]
private lemma jv : ∫ t : ℝ, dj t = 1 := by
 have p : (0 : ℝ) < 1 / 128 := s5_V 1 128 rfl; have h1 := s5_W 1 64 1 rfl
 have d : Integrable fm := iy.continuous.integrable_of_hasCompactSupport
  (.of_support_subset_isCompact (isCompact_Icc (a := -1) (b := 1)) fun _ f =>
   by_contra fun h => f (il (le_abs.2 ((not_and_or.1 h).symm.imp
    (fun g => h1.trans (not_le.1 g).le) fun g => h1.trans (le_neg.2 (not_le.1 g).le)))))
 have e : 0 < ∫ s : ℝ, fm s := (integral_pos_iff_support_of_nonneg li d).2
  (lt_of_lt_of_le (by rw [volume_Ioo]; exact ofReal_pos.2 (sub_pos.2 ((neg_div _ _).trans_lt
   (neg_lt_self p))))
   (measure_mono (s := Ioo (-1 / 128 : ℝ) (1 / 128)) fun _ c =>
    (kq (abs_le.2 ⟨(neg_div _ _).symm.trans_le c.1.le, c.2.le⟩) ▸ zero_lt_one).ne'))
 simp only [dj, s5_bd, inv_mul_cancel₀ e.ne']
private noncomputable def is (t : ℝ) : ℝ := ∫ s in (-1 : ℝ)..t, dj s
private lemma eb (t : ℝ) : HasDerivAt is (dj t) t := s5_a8
 (dh.continuous.intervalIntegrable _ _) (dh.continuous.stronglyMeasurableAtFilter volume (𝓝 t))
 dh.continuous.continuousAt
private lemma ji : ContDiff ℝ ∞ is := contDiff_infty.2 fun
 | 0 => contDiff_zero.2 (s5_aN.2 fun t => (eb t).continuousAt)
 | m + 1 => by
    rw [show ((m + 1 : ℕ) : WithTop ℕ∞) = (m : ℕ∞) + 1 from rfl, contDiff_succ_iff_deriv]
    refine ⟨fun t => (eb t).differentiableAt, by simp only [WithTop.coe_natCast,
     WithTop.natCast_ne_top, analyticOn_univ, IsEmpty.forall_iff], ?_⟩
    rw [show deriv is = dj from funext fun t => (eb t).deriv]; exact dh.of_le (coe_le_coe.2 le_top)
private lemma gx {t : ℝ} (e : t ≤ -1 / 16) : is t = 0 := by
 have c (a b : ℝ) (hb : b ≤ -1 / 16) : ∫ s in Ioc a b, dj s = 0 :=
  setIntegral_eq_zero_of_forall_eq_zero fun _ d => az (le_abs.2 (inr ((s5_u 1 64 1 16 rfl).trans
   (le_neg.2 ((d.2.trans hb).trans_eq (neg_div _ _))))))
 unfold is; rcases le_or_gt (-1) t with h | h
 · rw [s5_aI h]; exact c _ _ e
 · rw [integral_of_ge h.le, neg_eq_zero]
   exact c _ _ ((neg_le_neg (s5_W 1 16 1 rfl)).trans_eq (neg_div _ _).symm)
private lemma gy {t : ℝ} (b : 1 / 16 ≤ t) : is t = 1 := by
 rw [← jv, ← s5_bi (s := Ioc (-1) t) fun _ a =>
  az (le_abs.2 ((not_and_or.1 a).symm.imp (fun g => (s5_u 1 64 1 16 rfl).trans (b.trans (not_le.1
   g).le))
   fun g => (s5_W 1 64 1 rfl).trans (le_neg.2 (not_lt.1 g)))),
  ← s5_aI (((neg_nonpos.2 zero_le_one).trans (s5_Y 1 16 rfl)).trans b)]; rfl
private noncomputable def ck (a : Y 8 7) (x : E 8) (i : Fin 8) : ℝ := (-1 : ℝ) ^ i.1 * a x
 (i.removeNth fun j : Fin 8 => (single j 1 : E 8))
private noncomputable def sphereInt (c : E 8) (a : ℝ) (b : Y 8 7) : ℝ := ∫ x : E 8, a⁻¹ * dj ((o (x
 - c) - a) / a) * ∑ i : Fin 8, ck b x i * ((x - c) i / o (x - c))
private lemma mc {b : Y 8 7} {x : E 8} (a : s5_bn b x) : (∑ i : Fin 8, fderiv ℝ (fun y
 => ck b y i) x (single i 1)) = W b x (fun j => single j 1) := by
 rw [bp a]; exact s5_ak rfl fun i _ => by unfold ck; rw [fderiv_const_mul ((cl.1 a) _)]; simp
  only [smul_apply, smul_eq_mul, Nat.reduceAdd]
private lemma gk {m : ℕ} (X : Fin (m + 1) → E (m + 1) → ℝ) {R : ℝ} (z : 0 < R) (f : ∀ i, ContDiff ℝ
 1 (X i)) (c : ∀ i x, R ≤ ‖x‖ → X i x = 0) :
 (∫ x : E (m + 1), ∑ i, fderiv ℝ (X i) x (single i 1)) = 0 := by
 have l (i) : Integrable (fun x => fderiv ℝ (X i) x (single i 1)) :=
  (((f i).continuous_fderiv one_ne_zero).clm_apply s5_ac).integrable_of_hasCompactSupport
   (.of_support_subset_isCompact (isCompact_closedBall 0 (R + 1)) fun x v =>
    mem_closedBall_zero_iff.2 (not_lt.1 fun h => v (by
     dsimp only; rw [(eventuallyEq_of_mem ((isOpen_lt s5_ac continuous_norm).mem_nhds
      ((lt_add_one R).trans h)) fun _ w => c i _ w.le).fderiv_eq]
     simp only [fderiv_fun_const, Pi.zero_apply, zero_apply])))
 rw [integral_finsetSum _ fun i _ => l i]; refine sum_eq_zero fun i _ => ?_
 let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) => ℝ) i
 have j := volume_preserving_piFinSuccAbove (fun _ : Fin (m + 1) => ℝ) i
 let g (p : ℝ × E m) := fderiv ℝ (X i) (e.symm p) (single i 1)
 rw [← j.symm.integral_comp e.symm.measurableEmbedding, show volume = volume.prod volume from rfl,
  integral_prod_symm g ((j.symm.integrable_comp_emb e.symm.measurableEmbedding).2 (l i))]
 refine integral_eq_zero_of_ae (s5_al fun y => ?_)
 let ψ (s : ℝ) : E (m + 1) := i.insertNth 0 y + s • single i 1
 have hψ (s) : i.insertNth s y = ψ s := funext (i.succAboveCases
  (by simp only [ψ, s5_U, s5_i, insertNth_apply_same, Pi.single_eq_same,
   smul_eq_mul, mul_one, zero_add]) fun r => by
  simp only [ψ, s5_U, s5_i, insertNth_apply_succAbove, s5_ap (i.succAbove_ne r), smul_eq_mul,
   mul_zero, add_zero])
 have b {t} (n : R ≤ |t|) : X i (ψ t) = 0 := c i _ (n.trans (by
  simpa only [← hψ, insertNth_apply_same, norm_eq_abs] using
   norm_le_pi_norm (i.insertNth t y : E (m + 1)) i))
 have d (t) : HasDerivAt (fun s => X i (ψ s)) (g (t, y)) t := by
  change HasDerivAt _ (fderiv ℝ (X i) (i.insertNth t y) (single i 1)) t; rw [hψ t]
  exact ((f i).differentiable one_ne_zero (ψ t)).hasFDerivAt.comp_hasDerivAt t
   ((((hasDerivAt_id' t).smul_const (single i 1)).const_add _).congr_deriv (one_smul ℝ _))
 have q : Continuous (fun s => (i.insertNth s y : E (m + 1))) := by
  simp_rw [hψ]; exact s5_ac.add (s5_an.smul s5_ac)
 have hR : R < R + 1 := lt_add_one R; have h1 : R ≤ |R + 1| := hR.le.trans (le_abs_self _)
 refine (s5_bi (s := Ioc (-(R + 1)) (R + 1)) fun t n =>
  (d t).unique ((hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq (s5_ae
   ((isOpen_lt s5_ac continuous_abs).mem_nhds (lt_abs.2 ((not_and_or.1 n).elim
    (fun a => inr (hR.trans_le (le_neg.1 (not_lt.1 a)))) fun a => inl (hR.trans (not_le.1 a)))))
   fun _ (u : R < _) => b u.le))).symm.trans ?_
 rw [← s5_aI ((neg_nonpos.2 (add_pos z zero_lt_one).le).trans (add_pos z zero_lt_one).le),
  s5_aM (fun t _ => d t)
   (((((f i).continuous_fderiv one_ne_zero).clm_apply s5_ac).comp q).intervalIntegrable
    _ _), b h1, b ((abs_neg (R + 1)).symm ▸ h1), sub_self]; rfl
private lemma e7 {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
 [MeasureSpace X] [BorelSpace X] [IsLocallyFiniteMeasure (volume : Measure X)] {f : X → ℝ} {R : ℝ}
 (b : Continuous f) (a : ∀ x, R ≤ ‖x‖ → f x = 0) : Integrable f := b.integrable_of_hasCompactSupport
 (.of_support_subset_isCompact (isCompact_closedBall 0 (max R 0)) fun x c => mem_closedBall.2
 ((dist_zero_right x).trans_le (le_of_not_gt fun h => c (a x ((le_max_left R 0).trans h.le)))))
private lemma s5_vc (c : E 8) {a : ℝ} (hr : 0 < a) :
 let v (x : E 8) := is ((o (x - c) - a) / a); let n (x : E 8) := a⁻¹ * dj ((o (x - c) - a) / a)
 (∀ {x}, o (x - c) ≤ 15 / 16 * a -> v x = 0) ∧ (∀ {x}, 17 / 16 * a ≤ o (x - c) -> v x = 1) ∧
 (∀ {x}, o (x - c) ≤ 63 / 64 * a ∨ 65 / 64 * a ≤ o (x - c) -> n x = 0) ∧ ContDiff ℝ ∞ v ∧
 ∀ x i, fderiv ℝ v x (single i 1) = n x * ((x - c) i / o (x - c)) := by
 intro v n; have co : Continuous fun y => o (y - c) := a0.comp (s5_an.sub s5_ac)
 have v0 {x} (h : o (x - c) ≤ 15 / 16 * a) : v x = 0 := gx ((div_le_iff₀ hr).2
  ((s5_aH h a).trans_eq (by ring)))
 have v1 {x} (h : 17 / 16 * a ≤ o (x - c)) : v x = 1 := gy ((le_div_iff₀ hr).2
  ((by ring : 1 / 16 * a = 17 / 16 * a - a).trans_le (s5_aH h a)))
 have n0 {x} (h : o (x - c) ≤ 63 / 64 * a ∨ 65 / 64 * a ≤ o (x - c)) : n x = 0 :=
  mul_eq_zero_of_right _ (az (by
   rw [abs_div, abs_of_pos hr, le_div_iff₀ hr]
   exact le_abs.2 (h.symm.imp (fun q => (by ring : _ = 65 / 64 * a - a).trans_le (s5_aH q a))
    fun q => (by ring : _ = -(63 / 64 * a - a)).trans_le (neg_le_neg (s5_aH q a)))))
 have m2 {r k : ℝ} (h : r < a / 2) (hk : 1 / 2 ≤ k) : r ≤ k * a :=
  h.le.trans ((by ring : a / 2 = 1 / 2 * a).trans_le (s5_aV hk hr.le))
 have S {x} (h : o (x - c) < a / 2) : v =ᶠ[𝓝 x] fun _ => 0 :=
  s5_ae ((isOpen_lt co s5_ac).mem_nhds h) fun _ hy => v0 (m2 hy (s5_u 1 2 15 16 rfl))
 have nz {x} (h : ¬o (x - c) < a / 2) : x - c ≠ 0 := fun e => h (by rw [e, a4]; exact half_pos hr)
 refine ⟨v0, v1, n0, s5_aX.2 fun x => if h : o (x - c) < a / 2 then
  s5_am.congr_of_eventuallyEq (S h) else ji.contDiffAt.comp x
   ((((a9 (nz h)).comp x (contDiffAt_id.sub s5_am)).sub s5_am).div_const a),
  fun x i => if h : o (x - c) < a / 2 then by
   rw [(S h).fderiv_eq, fderiv_const_apply 0, _root_.zero_apply,
    n0 (inl (m2 h (s5_u 1 2 63 64 rfl))), zero_mul]
  else by
   have hd : HasFDerivAt v _ x := ((eb _).comp_hasFDerivAt x
    ((((cq x c).sqrt (av (nz h)).ne').sub_const a).const_smul a⁻¹)).congr_of_eventuallyEq
    (s5_al fun _ => s5_ab is (div_eq_inv_mul _ a))
   rw [hd.fderiv]
   simp only [n, o, one_div, s5_i, smul_apply, sum_apply, proj_apply, Pi.sub_apply, smul_eq_mul,
    single_apply, mul_ite, mul_one, mul_zero, sum_ite_eq', if_pos (s5_ay i)]
   rw [div_eq_inv_mul, s5_az]; ring⟩
private lemma fj {r : ℕ} (u : Fin r -> E 8) {δ : ℝ} (d : 0 < δ) (_ : δ ≤ 1 / 4)
 (b : ∀ j, o (u j) + 2 * δ ≤ 3 / 4) (D : ∀ j k, j ≠ k -> 4 * δ ≤ o (u j - u k)) {s : Y 8 7}
 (l : s5_bm s {x | o x < 5 / 4 ∧ ∀ j, 3 * δ / 4 < o (x - u j)})
 (F : ∀ x, o x < 5 / 4 -> (∀ j, 3 * δ / 4 < o (x - u j)) -> W s x = 0) :
 sphereInt 0 1 s = ∑ j, sphereInt (u j) δ s := by
 have q0 := s5_vc 0 zero_lt_one; have qj (j) := s5_vc (u j) d
 let v (c : E 8) (a : ℝ) (x : E 8) := is ((o (x - c) - a) / a)
 let n (c : E 8) (a : ℝ) (x : E 8) := a⁻¹ * dj ((o (x - c) - a) / a)
 let B (x : E 8) := 1 - v 0 1 x - ∑ j, (1 - v (u j) δ x)
 have co (c : E 8) : Continuous fun y => o (y - c) := a0.comp (s5_an.sub s5_ac)
 have f (x j) : o x - o (u j) ≤ o (x - u j) :=
  sub_le_iff_le_add.2 (by simpa only [sub_add_cancel] using ai (x - u j) (u j))
 have fu {x} {c : ℝ} (j) (hx : o (x - u j) ≤ c * δ) (hc : c ≤ 2) : o x ≤ 3 / 4 :=
  (sub_le_iff_le_add.1 (f x j)).trans ((add_le_add hx (le_sub_iff_add_le.2 (b j))).trans
   ((by ring : _ = 3 / 4 - (2 - c) * δ).trans_le (sub_le_self _ (mul_nonneg (sub_nonneg.2 hc)
    d.le))))
 have p {x} {j k} (h : j ≠ k) {c1 c2 : ℝ} (hc : c1 ≤ 4 - c2) (hx : o (x - u j) ≤ c2 * δ) :
  c1 * δ ≤ o (x - u k) := ((s5_aV hc d.le).trans
   ((sub_mul 4 c2 δ).trans_le (sub_le_sub_left hx _))).trans
   (sub_le_iff_le_add'.2 ((D j k h).trans (by simpa only [c3 (u j) x] using bz (u j) x (u k))))
 have bd {c1 c2 : ℝ} (hc : c1 ≤ c2) : c1 * δ ≤ c2 * δ := s5_aV hc d.le
 have bt' {c1 c2 : ℝ} (hc : c1 < c2) : c1 * δ < c2 * δ := s5_aC hc d
 have lo {x} (j) (h : 9 / 8 ≤ o x) : 2 * δ ≤ o (x - u j) := ((le_sub_iff_add_le'.2 (b j)).trans
  (s5_aH ((s5_u 3 4 9 8 rfl).trans h) _)).trans (f x j)
 have r7 {y : ℝ} (h : y ≤ 7 * δ / 8) : y ≤ 7 / 8 * δ := h.trans_eq (by ring)
 have s0 {x : E 8} {c : ℝ} (h : o x ≤ c) : o (x - 0) ≤ c * 1 := by rwa [sub_zero, mul_one]
 have s1 {x : E 8} {c : ℝ} (h : c ≤ o x) : c * 1 ≤ o (x - 0) := by rwa [sub_zero, mul_one]
 have h25 : (17 / 16 : ℝ) ≤ 4 - 7 / 8 := (s5_u 17 16 25 8 rfl).trans_eq (by ring : (25 / 8 : ℝ) = _)
 have h65 : (65 / 64 : ℝ) ≤ 4 - 7 / 8 := (s5_u 65 64 25 8 rfl).trans_eq (by ring : (25 / 8 : ℝ) = _)
 have G (x) (hx : 9 / 8 ≤ o x ∨ ∃ j, o (x - u j) ≤ 7 * δ / 8) : B x = 0 := hx.elim (fun h => by
   have e0 : v 0 1 x = 1 := q0.2.1 (s1 ((s5_u 17 16 9 8 rfl).trans h))
   have ek (k) : v (u k) δ x = 1 := (qj k).2.1 ((bd (s5_W 17 16 2 rfl)).trans (lo k h))
   simp only [B, e0, ek, sub_self, Finset.sum_const_zero])
  fun ⟨j, h⟩ => by
   dsimp only [B]; rw [s5_aU j (s5_ay j) fun k _ hk => by
     rw [show v (u k) δ x = 1 from (qj k).2.1 (p hk.symm h25 (r7 h)), sub_self],
    show v 0 1 x = 0 from q0.1 (s0 ((fu j (r7 h) (s5_W 7 8 2 rfl)).trans (s5_u 3 4 15 16 rfl))),
    show v (u j) δ x = 0 from (qj j).1 ((r7 h).trans (bd (s5_u 7 8 15 16 rfl)))]; ring
 let Ω := {x : E 8 | o x < 5 / 4 ∧ ∀ j, 3 * δ / 4 < o (x - u j)}
 have w : IsOpen Ω := by
  simpa only [Ω, Set.ofPred_and, Set.ofPred_forall] using (isOpen_lt a0 s5_ac).inter
   (s5_bk fun j => isOpen_lt s5_ac (co (u j)))
 have H : ContDiff ℝ ∞ B := (s5_aq.sub q0.2.2.2.1).sub (.sum fun j _ => s5_aq.sub (qj j).2.2.2.1)
 let X (i : Fin 8) (x : E 8) := B x * ck s x i; have r3 : 3 * δ / 4 = 3 / 4 * δ := by ring
 have N {x} (m : x ∉ Ω) : 9 / 8 < o x ∨ ∃ j, o (x - u j) < 7 * δ / 8 := (not_and_or.1 m).elim
  (fun h => inl ((s5_D 9 8 5 4 rfl).trans_le (not_lt.1 h))) fun h => let ⟨j, hj⟩ := not_forall.1 h
   inr ⟨j,
    (not_lt.1 hj).trans_lt (r3.trans_lt ((bt' (s5_D 3 4 7 8 rfl)).trans_eq (by ring : (7 / 8 : ℝ) *
    δ = _)))⟩
 have h7 : IsOpen {y | 9 / 8 < o y ∨ ∃ j, o (y - u j) < 7 * δ / 8} := by
  simpa only [Set.ofPred_or, Set.ofPred_exists] using (isOpen_lt s5_ac a0).union
   (isOpen_iUnion fun j => isOpen_lt (co (u j)) s5_ac)
 have I {x} (i) (m : x ∉ Ω) : X i =ᶠ[𝓝 x] 0 := s5_ae (h7.mem_nhds (N m)) fun y hy =>
  s5_av (G y (hy.imp le_of_lt fun ⟨j, h⟩ => ⟨j, h.le⟩)) _
 have T (x) : (∑ i, fderiv ℝ (X i) x (single i 1)) =
  (∑ j, n (u j) δ x * ∑ i, ck s x i * ((x - u j) i / o (x - u j))) -
   n 0 1 x * ∑ i, ck s x i * ((x - 0) i / o (x - 0)) := by
  by_cases m : x ∈ Ω
  · have L := s5_o l (w.mem_nhds m)
    have dB : HasFDerivAt B _ x := ((s5_aP (1 : ℝ) x).sub
     (q0.2.2.2.1.differentiable s5_0 x).hasFDerivAt).sub (.fun_sum (u := Finset.univ) fun j _ =>
     (s5_aP (1 : ℝ) x).sub ((qj j).2.2.2.1.differentiable s5_0 x).hasFDerivAt)
    have U (i) : fderiv ℝ B x (single i 1) = (∑ j, n (u j) δ x * ((x - u j) i / o (x - u j))) -
     n 0 1 x * ((x - 0) i / o (x - 0)) := by
     rw [dB.fderiv]; simp only [zero_sub, sum_neg_distrib, sub_neg_eq_add, add_apply,
      _root_.neg_apply, sum_apply, q0.2.2.2.2 x i, fun j => (qj j).2.2.2.2 x i]; ring
    have h8 (i) : fderiv ℝ (X i) x (single i 1) = fderiv ℝ B x (single i 1) * ck s x i +
     B x * fderiv ℝ (fun y => ck s y i) x (single i 1) := by
     have dX : HasFDerivAt (X i) _ x := (H.differentiable s5_0 x).hasFDerivAt.mul
      (((cl.1 L) _).const_mul _).hasFDerivAt
     rw [dX.fderiv]; simp only [add_apply, smul_apply, smul_eq_mul, ck]; ring
    simp_rw [h8, sum_add_distrib, ← s5_ai, mc L, F x m.1 m.2, show (0 : ip 8 8) _ = 0 from rfl,
     mul_zero, add_zero, U, sub_mul, sum_sub_distrib, sum_mul]
    rw [sum_comm]; simp_rw [s5_ai, s5_ao (ck s x _), s5_af]
  · have h9 : n 0 1 x = 0 := q0.2.2.1 ((N m).elim
     (fun h => inr (s1 ((s5_u 65 64 9 8 rfl).trans h.le)))
     fun ⟨j, h⟩ => inl (s0 ((fu j (r7 h.le) (s5_W 7 8 2 rfl)).trans (s5_u 3 4 63 64 rfl))))
    have hc (j) : n (u j) δ x = 0 := (qj j).2.2.1 ((N m).elim
     (fun h => inr ((bd (s5_W 65 64 2 rfl)).trans (lo j h.le))) fun ⟨k, h⟩ =>
      if e : j = k then inl (e ▸ (r7 h.le).trans (bd (s5_u 7 8 63 64 rfl)))
      else inr (p (Ne.symm e) h65 (r7 h.le)))
    simp only [(I _ m).fderiv_eq, fderiv_zero, Pi.zero_apply, _root_.zero_apply, h9, hc, zero_mul,
     Finset.sum_const_zero, sub_zero]
 have M (c) {a : ℝ} (hr : 0 < a) (hs : ∀ x, 15 / 16 * a < o (x - c) -> o (x - c) < 17 / 16 * a →
  x ∈ Ω) : Integrable (fun x => n c a x * ∑ i, ck s x i * ((x - c) i / o (x - c))) :=
  e7 (R := ‖c‖ + 2 * a) (s5_aN.2 fun x =>
   if ha : |(o (x - c) - a) / a| ≤ 1 / 32 then by
    obtain ⟨h1, h2⟩ := abs_le.1 ha
    have o1 : 15 / 16 * a < o (x - c) := ((s5_aC (s5_D 15 16 31 32 rfl) hr).trans_eq
     (by ring : 31 / 32 * a = -1 / 32 * a + a)).trans_le (le_sub_iff_add_le.1 ((le_div_iff₀ hr).1
      ((neg_div _ _).trans_le h1)))
    have o2 : o (x - c) < 17 / 16 * a := (sub_le_iff_le_add.1 ((div_le_iff₀ hr).1 h2)).trans_lt
     ((by ring : 1 / 32 * a + a = 33 / 32 * a).trans_lt (s5_aC (s5_D 33 32 17 16 rfl) hr))
    exact (s5_ax.mul (dh.continuous.continuousAt.comp (((co c).continuousAt.sub
     s5_ax).div_const a))).mul (tendsto_finsetSum _ fun i _ =>
     (s5_ax.mul ((ah.1 l _).continuousOn.continuousAt (w.mem_nhds (hs x o1 o2)))).mul
     (((s5_a1 i).comp (s5_an.sub s5_ac)).continuousAt.div
      (co c).continuousAt ((mul_pos (s5_V 15 16 rfl) hr).trans o1).ne'))
   else (s5_ax (y := 0)).congr (s5_ae ((isOpen_Ioi.preimage
    (continuous_abs.comp (((co c).sub s5_ac).div_const a))).mem_nhds (not_le.1 ha))
    fun _ (hy : _ < _) => (s5_av (mul_eq_zero_of_right _
     (az ((s5_u 1 64 1 32 rfl).trans hy.le))) _).symm))
   fun x hx => s5_av ((s5_vc c hr).2.2.1 (inr (((s5_aV
    (s5_W 65 64 2 rfl) hr.le).trans (le_sub_iff_add_le'.2 hx)).trans
    ((norm_sub_norm_le x c).trans (ak _))))) _
 have hd := M 0 zero_lt_one fun x h1 h2 =>
  ⟨by rw [sub_zero, mul_one] at h2; exact h2.trans s5_k.2.2.2.2.2.2, fun j => by
   rw [sub_zero, mul_one] at h1
   exact (r3.trans_lt (bt' (s5_Z 3 4 2 rfl))).trans (((le_sub_iff_add_le'.2 (b j)).trans_lt
    (sub_lt_sub_right ((s5_D 3 4 15 16 rfl).trans h1) _)).trans_le (f x j))⟩
 have h3 (j) := M (u j) d fun x h1 h2 =>
  ⟨(fu j h2.le (s5_W 17 16 2 rfl)).trans_lt s5_k.1, fun k =>
   if e : k = j then e ▸ (r3.trans_lt (bt' (s5_D 3 4 15 16 rfl))).trans h1
   else (r3.trans_lt (bt' (s5_D 3 4 47 16 rfl))).trans_le
    (p (Ne.symm e) (le_of_eq (by ring : (47 / 16 : ℝ) = _)) h2.le)⟩
 have C := gk X (R := 2) two_pos (fun i => (s5_aX.2 fun x => if m : x ∈ Ω then
  H.contDiffAt.mul (s5_am.mul ((ah.1 l _).contDiffAt (w.mem_nhds m))) else
  s5_am.congr_of_eventuallyEq (I i m)).of_le s5_1)
  fun _ x m => s5_av (G x (inl ((s5_W 9 8 2 rfl).trans (m.trans (ak x))))) _
 simp_rw [T] at C; rw [integral_sub (integrable_finsetSum _ fun j _ => h3 j) hd,
  integral_finsetSum _ fun j _ => h3 j] at C; exact (s5_bh C).symm
private lemma l4 (c : E 8) {a : ℝ} (b : 0 < a) (f : Y 8 7) :
 sphereInt c a f = sphereInt 0 1 (V (fun y => c + a • y) f) := by
 let d (y : E 8) := c + a • y
 have l : ∀ y i, ck (V d f) y i = a ^ 7 * ck f (d y) i := fun y i => by
  let g := i.removeNth fun k : Fin 8 => (single k 1 : E 8); dsimp only [ck, al]
  rw [show fderiv ℝ d y = _ from (((hasFDerivAt_id y).const_smul a).const_add c).fderiv,
   show (f (d y)) (fun j => (a • ContinuousLinearMap.id ℝ (E 8)) (g j)) = a ^ 7 * f (d y) g by
    simpa only [smul_apply, id_apply, Finset.prod_const, card_univ, card_fin,
     smul_eq_mul] using (f (d y)).map_smul_univ (fun _ => a) g]; ring
 have e := integral_image_eq_integral_abs_det_fderiv_smul volume MeasurableSet.univ (fun y _ =>
  (((hasFDerivAt_id y).const_smul a).const_add c).hasFDerivWithinAt) (fun _ _ _ _ h =>
  smul_right_injective _ b.ne' (add_left_cancel h)) (fun x => a⁻¹ * dj ((o (x - c) - a) / a) * ∑ i,
  ck f x i * ((x - c) i / o (x - c)))
 have m : |(a • ContinuousLinearMap.id ℝ (E 8)).det| = a ^ 8 := by
  change |LinearMap.det (a • LinearMap.id : E 8 →ₗ[ℝ] _)| = _
  rw [LinearMap.det_smul, LinearMap.det_id, Module.finrank_fin_fun, mul_one, abs_pow, abs_of_pos b]
 change ∫ x in d '' univ, _ = _ at e; rw [show d '' univ = univ from eq_univ_of_forall fun z => ⟨a⁻¹
  • (z - c), trivial, by simp only [smul_smul, s5_aG b.ne', one_smul, add_sub_cancel,
   d]⟩, Measure.restrict_univ] at e;
  simp only [m, smul_eq_mul] at e; refine e.trans (s5_bg (s5_al fun y => ?_))
 simp only [d, id_eq, add_sub_cancel_left, sub_zero, inv_one, one_mul, div_one, a5, abs_of_pos b,
  s5_i, smul_eq_mul, mul_div_mul_left _ _ b.ne', l]
 rw [show (a * o y - a) / a = o y - 1 by rw [sub_div, mul_div_cancel_left₀ _ b.ne', div_self b.ne']]
 simp_rw [s5_af (a ^ 7), ← s5_ai]
 rw [show a ^ 8 = a * a ^ 7 from pow_succ' a 7]; simp only [← s5_af]
 rw [mul_right_comm a (a ^ 7) a⁻¹, s5_aG b.ne', one_mul]; ring
private lemma jr {m : Y 8 6} (n : s5_bm m {x | 15 / 16 < o x ∧ o x < 17 / 16}) :
 sphereInt 0 1 (W m) = 0 := by
 let e (x : E 8) := as (31 / 32) (63 / 64) (o x) * (1 - as (65 / 64) (33 / 32) (o x))
 have a {x} (h : o x ∉ Ioo (31 / 32) (33 / 32)) : e x = 0 := (not_and_or.1 h).elim
  (fun g => by simp only [e, aa s5_k.2.2.2.1 (not_lt.1 g), zero_mul])
  fun g => by simp only [e, ag s5_k.2.2.2.2.1 (not_lt.1 g), sub_self, mul_zero]
 have i : ContDiff ℝ ∞ e := s5_aX.2 fun x => if f : x = 0 then
  s5_am.congr_of_eventuallyEq (s5_ae ((isOpen_lt a0
   s5_ac).mem_nhds (by change o x < _; rw [f, a4]; exact s5_V 31 32 rfl))
   fun _ (g : _ < _) => a fun h => g.not_ge h.1.le)
  else ((ad _ _).contDiffAt.comp x (a9 f)).mul (s5_am.sub ((ad _ _).contDiffAt.comp x (a9 f)))
 let b : Y 8 6 := fun x => e x • m x
 have d : ContDiff ℝ ∞ b := s5_aX.2 fun x =>
  if f : o x ∈ Ioo (15 / 16) (17 / 16) then
   s5_R (ah.2 fun v => i.contDiffOn.mul (ah.1 n v)) ((isOpen_Ioo.preimage a0).mem_nhds f)
  else s5_am.congr_of_eventuallyEq (s5_ae ((isClosed_Icc.isOpen_compl.preimage
   a0).mem_nhds fun h : o x ∈ Icc _ _ => f ⟨(s5_D 15 16 31 32 rfl).trans_le h.1,
    h.2.trans_lt (s5_D 33 32 17 16 rfl)⟩) fun _ l => by
     change e _ • _ = 0; rw [a fun h => l ⟨h.1.le, h.2.le⟩, zero_smul])
 have k := fj Fin.elim0 (δ := 1 / 4) (s5_V 1 4 rfl) le_rfl (fun j => j.elim0) (fun j => j.elim0)
  (s5_P (cx isOpen_univ d.contDiffOn) (subset_univ _)) fun _ _ _ => er d.contDiffAt
 rw [Fintype.sum_empty] at k; rw [← k]; refine s5_bg (s5_al fun x => ?_)
 by_cases p : dj (o x - 1) = 0
 · simp only [inv_one, sub_zero, div_one, p, mul_zero, zero_mul]
 obtain ⟨h1, h2⟩ := abs_lt.1 (lt_of_not_ge fun g => p (az g))
 have o0 : o x ∈ Ioo (63 / 64) (65 / 64) := ⟨(by ring : (63 / 64 : ℝ) = -1 / 64 + 1).trans_lt
  (lt_sub_iff_add_lt.1 ((neg_div _ _).trans_lt h1)), (sub_lt_iff_lt_add.1 h2).trans_eq (by ring)⟩
 simp only [ck, bt (s5_ae ((isOpen_Ioo.preimage a0).mem_nhds o0) fun _ (g : _ ∧ _) => by
  simp only [b, e, ag s5_k.2.2.2.1 g.1.le, aa s5_k.2.2.2.2.1 g.2.le, sub_zero, mul_one, one_smul] :
  m =ᶠ[𝓝 x] b)]
private lemma ep {m : ℕ} {U : Set (E m)} (G : IsOpen U) {g : ℝ × E m -> ℝ} (u : s5_bm g (Icc
 0 1 ×ˢ U)) {k : E m} (n : k ∈ U) : HasFDerivAt (fun x => ∫ t in (0 : ℝ)..1, g (t, x)) (∑ j : Fin
 m, (∫ t in (0 : ℝ)..1, fderivWithin ℝ g (Icc 0 1 ×ˢ U) (t, k) (0, single j 1)) •
    proj (R := ℝ) (φ := fun _ : Fin m => ℝ) j) k := by
 set S := Icc (0 : ℝ) 1 ×ˢ U; obtain ⟨r, h, p⟩ := isOpen_iff.1 G k n
 have i {y} (H : y ∈ closedBall k (r / 2)) : y ∈ U :=
  p (mem_ball.2 ((mem_closedBall.1 H).trans_lt (half_lt_self h)))
 have m0 : k ∈ closedBall k (r / 2) := mem_closedBall_self (half_pos h).le
 let D (t : ℝ) (x : E m) := (fderivWithin ℝ g S (t, x)).comp (.inr ℝ ℝ (E m))
 have c : ContinuousOn (fun q : ℝ × E m => D q.1 q.2) (Icc 0 1 ×ˢ closedBall k (r / 2)) :=
  ((u.continuousOn_fderivWithin ((uniqueDiffOn_Icc zero_lt_one).prod G.uniqueDiffOn) (by exact
   s5_1)).mono
   (prod_mono_right fun _ => i)).clm_comp s5_aF
 obtain ⟨B, M⟩ := (isCompact_Icc.prod (isCompact_closedBall k (r /
  2))).exists_bound_of_continuousOn c
 set d := volume.restrict (Ioc (0 : ℝ) 1); have e {X : Type} [NormedAddCommGroup X] {K : Set (E m)}
  {f : ℝ × E m -> X} (hf : ContinuousOn f (Icc 0 1 ×ˢ K)) {x} (hx : x ∈ K) : Integrable (fun t =>
   f (t, x)) d := (hf.comp (continuousOn_id.prodMk s5_aF) fun _ a =>
   ⟨a, hx⟩).integrableOn_Icc.mono_set s5_a0
 have bn := closedBall_mem_nhds k (half_pos h); simp_rw [s5_aI zero_le_one]
 refine (hasFDerivAt_integral_of_dominated_of_fderiv_le (F := fun x t => g (t, x))
  (F' := fun x t => D t x) (bound := fun _ => B) bn
  (s5_ae bn fun _ hx => (e u.continuousOn (i hx)).aestronglyMeasurable)
  (e u.continuousOn n) (e (K := closedBall k (r / 2)) (f := fun q => D q.1 q.2) c
   m0).aestronglyMeasurable ((ae_restrict_mem
   measurableSet_Ioc).mono
   fun t a x b => M (t, x) ⟨s5_a0 a, b⟩) (integrable_const B) ((ae_restrict_mem
   measurableSet_Ioc).mono fun t a x b => (((u.differentiableOn s5_0 (t, x)
   ⟨s5_a0 a, i b⟩).hasFDerivWithinAt).comp x ((s5_aP t x).prodMk
   (hasFDerivAt_id x)).hasFDerivWithinAt fun _ H => ⟨s5_a0 a, H⟩).hasFDerivAt
   (G.mem_nhds (i b)))).congr_fderiv (s5_aY fun w => ?_)
 have I (j) : (∫ t, D t k ∂d) (single j 1) = ∫ t, fderivWithin ℝ g S (t, k) (0, single j 1) ∂d :=
  by simpa only [D, ContinuousLinearMap.apply_apply, s5_aE,
   ContinuousLinearMap.inr_apply] using ((ContinuousLinearMap.apply ℝ ℝ (single j 1 : E
   m)).integral_comp_comm (e (K := closedBall k (r / 2)) (f := fun q => D q.1 q.2) c m0)).symm
 conv_lhs => rw [pi_eq_sum_univ' w]
 simp only [map_sum, map_smul, I, sum_apply, smul_apply, proj_apply, smul_eq_mul, s5_ao]; rfl
private lemma ii {m : ℕ} {U : Set (E m)} (a : IsOpen U) {g : ℝ × E m -> ℝ} (b : s5_bm g (Icc
 0 1 ×ˢ U)) :
 s5_bm (fun x => ∫ t in (0 : ℝ)..1, g (t, x)) U := by
 refine contDiffOn_infty.2 fun n => ?_; induction n generalizing g with
 | zero => exact contDiffOn_zero.2 fun _ hx => (ep a b hx).continuousAt.continuousWithinAt
 | succ n ih =>
  exact (contDiffOn_succ_iff_fderiv_of_isOpen a).2
   ⟨fun _ hx => (ep a b hx).differentiableAt.differentiableWithinAt,
    by simp only [WithTop.natCast_ne_top, IsEmpty.forall_iff],
    (s5_aK fun j _ => (ih ((b.fderivWithin ((uniqueDiffOn_Icc zero_lt_one).prod
     a.uniqueDiffOn) (m := ∞) (by
       simp only [ENat.coe_top_add_one, Std.le_refl])).clm_apply s5_ag)).smul s5_ag).congr
     fun _ hx => (ep a b hx).fderiv⟩
private noncomputable def f3 {m p : ℕ} (α : ℝ → Y m p) : Y m p := fun x => @dite (ip m p) (∀ v,
 ContinuousOn (fun t => α t x v) (Icc 0 1)) (Classical.propDecidable _) (fun b =>
   have a := fun v => (b v).intervalIntegrable_of_Icc zero_le_one
   j4 (AlternatingMap.mk ⟨fun v => ∫ t in (0 : ℝ)..1, α t x v, fun _ _ _ _ => by
      simp_rw [(α _ x).map_update_add]; exact intervalIntegral.integral_add (a _) (a _),
     fun _ _ _ _ => by
      simp_rw [(α _ x).map_update_smul, smul_eq_mul, intervalIntegral.integral_const_mul]⟩
    fun v _ _ hv hij => by simp [(α _ x).map_eq_zero_of_eq v hv hij]))
  fun _ => 0
private lemma ex {m p : ℕ} {α : ℝ → Y m p} {x : E m} {v : Fin p → E m} (a : ∀ w, ContinuousOn (fun t
 => α t x w) (Icc 0 1)) :
 f3 α x v = ∫ t in (0 : ℝ)..1, α t x v := by
 unfold f3; rw [@dif_pos _ (Classical.propDecidable _) a, bg]; rfl
private lemma dw {m p : ℕ} {U : Set (E m)} (b : IsOpen U) {α : ℝ -> Y m p} (a : ∀ v, s5_bm
 (fun q : ℝ × E m => α q.1 q.2 v) (Icc 0 1 ×ˢ U)) : s5_bm (f3 α) U := ah.2 fun v => (ii b
 (a v)).congr fun _ hx => ex fun w => (a w).continuousOn.comp (continuousOn_id.prodMk
 s5_aF) fun _ ht => ⟨ht, hx⟩
private lemma gd {m p : ℕ} {U : Set (E m)} (c : IsOpen U) {α : ℝ -> Y m p} (b : ∀ v, s5_bm
 (fun q : ℝ × E m => α q.1 q.2 v) (Icc 0 1 ×ˢ U)) {x : E m} (d : x ∈ U) (v : Fin (p + 1) -> E m) :
 W (f3 α) x v = ∫ t in (0 : ℝ)..1, W (α t) x v := by
 have f := (uniqueDiffOn_Icc zero_lt_one).prod c.uniqueDiffOn
 have g {t} (a : t ∈ Icc (0 : ℝ) 1) (w) : HasFDerivAt (fun y => α t y w)
  ((fderivWithin ℝ (fun q : ℝ × E m => α q.1 q.2 w) (Icc 0 1 ×ˢ U) (t, x)).comp (.inr ℝ ℝ _)) x :=
  ((((b w).differentiableOn s5_0 _ ⟨a, d⟩).hasFDerivWithinAt).comp x ((s5_aP t
  x).prodMk (hasFDerivAt_id x)).hasFDerivWithinAt fun _ hy => ⟨a, hy⟩).hasFDerivAt (c.mem_nhds d)
 have e w (u : E m) : IntervalIntegrable (fun t => fderivWithin ℝ (fun q : ℝ × E m => α q.1 q.2
  w) (Icc 0 1 ×ˢ U) (t, x) (0, u)) volume 0 1 := ((((b w).continuousOn_fderivWithin f
  s5_1).clm_apply
   s5_aF).comp (continuousOn_id.prodMk s5_aF) fun _ a =>
   ⟨a, d⟩).intervalIntegrable_of_Icc zero_le_one; rw [bp (s5_o (dw c b) (c.mem_nhds d))]
 simp_rw [show ∀ j : Fin (p + 1), fderiv ℝ (fun y => f3 α y (j.removeNth v)) x (v j) =
  ∫ t in (0 : ℝ)..1, fderiv ℝ (fun y => α t y (j.removeNth v)) x (v j) from fun j => by
  rw [((ep c (b (j.removeNth v)) d).congr_of_eventuallyEq (s5_ae (c.mem_nhds d) fun _ hy
   => ex fun w => (b w).continuousOn.comp (continuousOn_id.prodMk s5_aF) fun _ a => ⟨a,
   hy⟩)).fderiv]
  simp only [sum_apply, smul_apply, proj_apply, smul_eq_mul, ← intervalIntegral.integral_mul_const]
  rw [← intervalIntegral.integral_finsetSum fun _ _ => (e _ _).mul_const _]
  refine s5_aJ fun t a => ?_; rw [(g (by rwa [uIcc_of_le zero_le_one] at a) _).fderiv]
  conv_rhs => rw [pi_eq_sum_univ' (v j)]
  simp only [s5_ao, map_sum, map_smul, s5_aE, ContinuousLinearMap.inr_apply, smul_eq_mul], ← s5_aT]
 rw [← intervalIntegral.integral_finsetSum fun j _ => ((e (j.removeNth v) (v j)).const_mul _).congr
  fun t a => by
   rw [(g (s5_a0 (by rwa [uIoc_of_le zero_le_one] at a)) _).fderiv]; rfl]
 exact s5_aJ fun t a => (bp (cl.2 fun w => (g (by rwa [uIcc_of_le zero_le_one] at a)
  w).differentiableAt) v).symm
private noncomputable def l9 (m : ℕ) : E m →L[ℝ] E (m + 1) := ContinuousLinearMap.pi (cases 0 fun j
 => proj j)
private noncomputable def dt (m : ℕ) : E (m + 1) →L[ℝ] E m := ContinuousLinearMap.pi fun j => proj
 j.succ
private lemma b9 {m : ℕ} (t : ℝ) (x : E m) : HasFDerivAt (fun y : E m => (cons t y : E (m + 1))) (l9
 m) x := hasFDerivAt_pi.2 (cases (motive := fun k => HasFDerivAt (fun y : E m => (cons t y : E (m +
 1)) k) _ x) (s5_aP t x) fun j => (proj (R := ℝ) (φ := fun _ : Fin m => ℝ)
 j).hasFDerivAt)
private noncomputable def dv {m q : ℕ} (t : ℝ) (Ω : Y (m + 1) q) : Y m q := V (fun x => cons t x) Ω
private lemma kx {m q : ℕ} (t : ℝ) (Ω : Y (m + 1) q) (x : E m) (v : Fin q -> E m) :
 dv t Ω x v = Ω (cons t x) (fun i => cons 0 (v i)) := by
 simp only [dv, al, (b9 t x).fderiv, show ∀ w,
  l9 m w = cons 0 w from fun _ => funext (cases rfl fun _ => rfl)]
private noncomputable def g6 {m p : ℕ} (t : ℝ) (Ω : Y (m + 1) (p + 1)) : Y m p := fun x => ((Ω (cons
 t x)).curryLeft (cons 1 0)).compContinuousLinearMap (l9 m)
private lemma fz {m p : ℕ} (t : ℝ) (Ω : Y (m + 1) (p + 1)) (x : E m) (v : Fin p → E m) : g6 t Ω x v
 = Ω (cons t x) (cons (cons 1 0) fun i => cons 0 (v i)) := s5_ab (Ω _) (funext (cases rfl fun _
 => funext (cases rfl fun _ => rfl)))
private lemma bn {m : ℕ} : ContDiff ℝ ∞ (fun q : ℝ × E m => (cons q.1 q.2 : E (m + 1))) :=
 contDiff_pi.2 (cases contDiff_fst fun j => (s5_as ℝ ℝ j).comp contDiff_snd)
private lemma gb {m p : ℕ} {U : Set (E m)} (D : IsOpen U) {Ω : Y (m + 1) (p + 1)} (c : ContDiffOn ℝ
 ∞ Ω {z | tail z ∈ U}) (F : ∀ z : E (m + 1), tail z ∈ U → W Ω z = 0) : ContDiffOn ℝ ∞ (f3 fun t =>
 g6 t Ω) U ∧ ∀ s : ℝ, ∀ x ∈ U, W (f3 fun u => s • g6 (s * u) Ω) x = dv s Ω x - dv 0 Ω x := by
 have d : IsOpen {z : E (m + 1) | tail z ∈ U} := D.preimage (dt m).continuous
 have e (s v) : s5_bm (fun q : ℝ × E m => (s • g6 (s * q.1) Ω q.2) v) (Icc 0 1 ×ˢ U) := by
  simp_rw [s5_S, smul_eq_mul, fz]
  exact s5_ag.mul ((ah.1 c _).comp (bn.comp
   ((s5_aq.mul contDiff_fst).prodMk contDiff_snd)).contDiffOn fun _ h => h.2)
 refine ⟨(dw D (α := fun u y => (1 : ℝ) • g6 (1 * u) Ω y) (e 1)).congr fun _ _ => by
  ext; simp only [one_mul, one_smul], fun s x k => ?_⟩
 ext v; rw [gd D (e s) k v]; let e0 : E (m + 1) := cons 1 0; let w (i) : E (m + 1) := cons 0 (v i)
 have a (t) : s5_bn Ω (cons t x) := s5_o c (d.mem_nhds k)
 have l (u) : W (s • g6 (s * u) Ω) x v = s * fderiv ℝ Ω (cons (s * u) x) e0 w := by
  set t := s * u; have n := s5_ab (· (cons e0 w)) (F (cons t x) k)
  rw [gw, sum_univ_succ] at n; change _ = (0 : ℝ) at n; change W (fun y => s • g6 t Ω y) x v = _
  rw [cv, s5_S, smul_eq_mul, bp (cl.2 fun u =>
   ((c7 (cons e0 fun i => cons 0 (u i))).differentiableAt.comp x
    ((a t).comp x (b9 t x).differentiableAt)).congr_of_eventuallyEq (s5_al fun _ => fz t Ω _ u))]
  refine s5_ab (s * ·) (s5_bh (Eq.trans ?_ (neg_eq_zero.2 n)))
  simp only [val_zero, pow_zero, one_mul, Fin.removeNth_zero, Fin.tail_cons, cons_zero, cons_succ,
   val_succ, pow_succ, mul_neg, mul_one, neg_mul, neg_add_rev, ← sum_neg_distrib, neg_neg,
   s5_a2, show ∀ j : Fin (p + 1), removeNth j.succ (cons e0 w : Fin (p + 2) -> E (m + 1)) =
    cons e0 fun r => cons 0 (j.removeNth v r) from fun j =>
    funext (cases rfl fun r => s5_ab (cons e0 w) (j.succ_succAbove_succ r))]
  refine s5_ab (· + _) (s5_ak rfl fun (j : Fin (p + 1)) _ => s5_ab ((-1 : ℝ) ^ j.1 * ·) ?_)
  rw [(((c7 _).hasFDerivAt.comp x ((a t).hasFDerivAt.comp x (b9 t x))).congr_of_eventuallyEq
   (s5_al fun _ => fz t Ω _ (j.removeNth v))).fderiv]
  exact s5_ab (fderiv ℝ Ω (cons t x) · _) (funext (cases rfl fun _ => rfl))
 have g (u) : HasDerivAt (fun r => dv (s * r) Ω x v) (s * fderiv ℝ Ω (cons (s * u) x) e0 w) u :=
  (((c7 w).hasFDerivAt.comp_hasDerivAt u ((a (s * u)).hasFDerivAt.comp_hasDerivAt u
   (hasDerivAt_pi' (cases (by simpa only [e0, cons_zero, s5_i, smul_eq_mul, mul_one, id_eq]
    using (hasDerivAt_id u).const_mul s) fun j => by
     simpa only [e0, cons_succ, s5_i, Pi.zero_apply, smul_eq_mul,
      mul_zero] using hasDerivAt_const u (x j)) :
    HasDerivAt _ (s • e0) u))).congr_deriv (by
     simp only [map_smul, s5_c7, smul_eq_mul])).congr_of_eventuallyEq
   (s5_al fun r => kx (s * r) Ω x v)
 simp_rw [l]; rw [s5_aM (fun u _ => g u)
  ((s5_ac.mul ((c7 w).continuous.comp (((c.continuousOn_fderiv_of_isOpen d
   s5_1).comp_continuous (bn.continuous.comp ((s5_ac.mul s5_an).prodMk
   s5_ac)) fun _ => k).clm_apply s5_ac))).intervalIntegrable 0 1)]
 simp only [mul_one, mul_zero, s5_7]
private def f7 (m p : ℕ) (U : Set (E m)) : Prop := ∀ α : Y m (p + 1), ContDiffOn ℝ ∞ α U → (∀ x ∈ U,
 W α x = 0) → ∃ β : Y m p, ContDiffOn ℝ ∞ β U ∧ ∀ x ∈ U, W β x = α x
private lemma g1 {m p : ℕ} {U : Set (E m)} (g : IsOpen U) (x0 : E m) (c : ∀ x ∈ U, ∀ t ∈ Icc (0 : ℝ)
 1, x0 + t • (x - x0) ∈ U) :
 f7 m p U := fun α Q S => by
 let G (z : E (m + 1)) : E m := x0 + as 0 1 (z 0) • (dt m z - x0)
 have a : ContDiff ℝ ∞ G := s5_aq.add (((ad 0 1).comp (s5_as ℝ ℝ 0)).smul ((dt
  m).contDiff.sub s5_aq))
 have b : ∀ z : E (m + 1), tail z ∈ U -> G z ∈ U := fun _ d => c _ d _ ⟨am _ _ _, aj _ _ _⟩
 obtain ⟨h, i⟩ := gb g (Ω := V G α)
  (bm (g.preimage (dt m).continuous) a.contDiffOn Q b) fun z d => by
   rw [b7 a.contDiffAt (s5_R Q (g.mem_nhds (b z d))), cs (β := 0) (S _ (b z d))]; rfl
 refine ⟨f3 fun t => g6 t (V G α), h, fun x j => ?_⟩; have e : dv 1 (V G α) x = α x := by
  rw [dv, ← bk (b9 1 x).differentiableAt (a.differentiable s5_0 _),
   show (G ∘ fun y => cons 1 y) = id from funext fun _ => by
     simp only [dt, ContinuousLinearMap.coe_pi', proj_apply, comp_apply, cons_zero,
      ag zero_lt_one le_rfl, cons_succ, one_smul, add_sub_cancel, id_eq, G]]
  ext; simp only [al, id_eq, fderiv_id, id_apply]
 have f : dv 0 (V G α) x = 0 := by
  rw [dv, ← bk (b9 0 x).differentiableAt (a.differentiable s5_0 _),
   show (G ∘ fun y => cons 0 y) = fun _ => x0 from funext fun _ => by
    simp only [comp_apply, cons_zero, aa zero_lt_one le_rfl, zero_smul, add_zero, G]]
  ext; rw [al, fderiv_const_apply]; exact (α x0).toAlternatingMap.map_coord_zero 0 rfl
 simpa only [one_mul, one_smul, e, f, sub_zero] using i 1 x j
private def d7 (k : ℕ) : Set (E 8) := {x | ∃ j : Fin 8, j.1 < k ∧ x j ≠ 0}
private lemma ks {k : ℕ} (hk : k < 8) :
 let c : Fin 8 := ⟨k, hk⟩; let l := {x : E 8 | 0 < x c} ∪ d7 k; let f := {x : E 8 | x c < 0} ∪ d7 k
 ∃ n : E 8 -> ℝ, IsOpen (d7 k) ∧ IsOpen (d7 (k + 1)) ∧ IsOpen l ∧ IsOpen f ∧ l ⊆ d7 (k + 1) ∧
  f ⊆ d7 (k + 1) ∧ l ∩ f = d7 k ∧ s5_bm n (d7 (k + 1)) ∧
  (∀ x ∈ d7 (k + 1), n x < 3 / 4 -> x ∈ l) ∧ (∀ x ∈ d7 (k + 1), -3 / 4 < n x -> x ∈ f) ∧
  (∀ p, f7 8 p l ∧ f7 8 p f) ∧ (1 ≤ k -> IsPreconnected (d7 (k + 1))) := by
 intro c l f; let n (x : E 8) := -x c / √(∑ j : Fin (k + 1), x ⟨j.1, by omega⟩ ^ 2)
 have A (r) : IsOpen (d7 r) := (show d7 r = ⋃ (j : Fin 8) (_ : j.1 < r), {x | x j ≠ 0} from
  Set.ext fun _ => by simp only [d7, mem_iUnion, mem_ofPred_eq, exists_prop]) ▸
  isOpen_iUnion fun j => isOpen_iUnion fun _ => s5_ah.preimage (s5_a1 j)
 have I : IsOpen l := (isOpen_Ioi.preimage (s5_a1 c)).union (A k)
 have L : IsOpen f := (s5_aB.preimage (s5_a1 c)).union (A k)
 have M : l ⊆ d7 (k + 1) := fun _ h => h.elim (fun h => ⟨c, k.lt_succ_self, h.ne'⟩)
  fun ⟨j, w, F⟩ => ⟨j, Nat.lt_succ_of_lt w, F⟩
 have N : f ⊆ d7 (k + 1) := fun _ h => h.elim (fun h => ⟨c, k.lt_succ_self, h.ne⟩)
  fun ⟨j, w, F⟩ => ⟨j, Nat.lt_succ_of_lt w, F⟩
 have B : l ∩ f = d7 k := Set.ext fun x => ⟨fun ⟨a, b⟩ => a.elim
  (fun p : 0 < x c => b.elim (fun q : x c < 0 => (lt_asymm p q).elim) id) id, fun h => ⟨inr h,
   inr h⟩⟩
 have P x (m : x ∈ d7 (k + 1)) : 0 < ∑ j : Fin (k + 1), x ⟨j.1, by omega⟩ ^ 2 :=
  let ⟨j, w, F⟩ := m; sum_pos' (fun _ _ => sq_nonneg _) ⟨⟨j.1, w⟩, s5_ay _, sq_pos_of_ne_zero F⟩
 have R : s5_bm n (d7 (k + 1)) := fun x m => ((s5_as ℝ ℝ c).neg.contDiffAt.div
  ((contDiffAt_sqrt (P x m).ne').comp x (.sum fun _ _ => ((s5_as ℝ ℝ _).pow 2).contDiffAt))
  (sqrt_pos.2 (P x m)).ne').contDiffWithinAt
 let W' (s : ℝ) : Set (E 8) := {y | 0 < s * y c} ∪ d7 k
 have e1 : l = W' 1 := by simp only [l, W', one_mul]
 have e2 : f = W' (-1) := by simp only [f, W', neg_one_mul, neg_pos]
 have g (s : ℝ) (v : s = 1 ∨ s = -1) {x} (m : x ∈ d7 (k + 1)) (ht : s * n x < 3 / 4) : x ∈ W' s :=
  by
  by_cases S : x ∈ d7 k; · exact inr S
  exact inl (show 0 < s * x c from lt_of_not_ge fun h4 => by
   obtain ⟨j, w, F⟩ := m
   have h0 : x c ≠ 0 := by
    rcases Nat.lt_succ_iff_lt_or_eq.1 w with h | h; exacts [(S ⟨j, h, F⟩).elim,
     (show c = j from Fin.ext h.symm) ▸ F]
   have h3 : √(∑ i : Fin (k + 1), x ⟨i.1, by omega⟩ ^ 2) = |x c| := by
    rw [s5_bf, sum_eq_zero fun i _ => sq_eq_zero_iff.2
     (by_contra fun h => S ⟨_, i.2, h⟩), zero_add]; exact sqrt_sq_eq_abs (x c)
   have he : s * n x = 1 := by
    dsimp only [n]; rw [h3, ← mul_div_assoc]; rcases v with rfl | rfl
    · rw [one_mul] at h4 ⊢; rw [abs_of_neg (lt_of_le_of_ne h4 h0), div_self (neg_ne_zero.2 h0)]
    · rw [neg_one_mul] at h4 ⊢
      have hp : 0 < x c := lt_of_le_of_ne (neg_nonpos.1 h4) h0.symm
      rw [neg_neg, abs_of_pos hp, div_self h0]
   rw [he] at ht; exact (s5_Z 3 4 1 rfl).not_ge ht.le)
 have T (s : ℝ) (v : s = 1 ∨ s = -1) : ∀ x ∈ W' s, ∀ t ∈ Icc (0 : ℝ) 1,
  single c s + t • (x - single c s) ∈ W' s := fun x m t u => by
  have ss : 0 < s * s := by
   rcases v with rfl | rfl <;> [exact mul_pos zero_lt_one zero_lt_one;
    exact mul_pos_of_neg_of_neg (neg_neg_of_pos zero_lt_one) (neg_neg_of_pos zero_lt_one)]
  rcases u.1.eq_or_lt with rfl | h
  · left; change 0 < s * _; simp only [zero_smul, add_zero, Pi.single_eq_same]; exact ss
  · refine m.imp (fun hx : 0 < s * x c => ?_) fun ⟨j, w, F⟩ => ⟨j, w, ?_⟩
    · change 0 < s * ((single c s : E 8) c + t * (x c - (single c s : E 8) c))
      rw [Pi.single_eq_same,
       show s * (s + t * (x c - s)) = (1 - t) * (s * s) + t * (s * x c) by ring]
      exact add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.2 u.2) ss.le) (mul_pos h hx)
    · simp only [s5_U, s5_ap (ne_of_val_ne w.ne : j ≠ c), s5_i, Pi.sub_apply, sub_zero, smul_eq_mul,
       zero_add]; exact mul_ne_zero h.ne' F
 have G := e1 ▸ T 1 (inl rfl); have H := e2 ▸ T (-1) (inr rfl)
 have U {D : Set (E 8)} (q) (v : ∀ x ∈ D, ∀ t ∈ Icc (0 : ℝ) 1, q + t • (x - q) ∈ D) :
  IsPreconnected D := by
  let S := (fun x => (fun t : ℝ => q + t • (x - q)) '' Icc 0 1) '' D
  have eS : ⋃₀ S = D := Subset.antisymm (sUnion_subset fun _ ⟨x, hx,
   h⟩ => h ▸ image_subset_iff.2 (v x hx))
   fun x hx => ⟨_, ⟨x, hx, rfl⟩, 1, ⟨zero_le_one, le_rfl⟩, by dsimp only; rw [one_smul,
    add_sub_cancel]⟩
  exact eS ▸ isPreconnected_sUnion q S
   (fun _ ⟨_, _, h⟩ => h ▸ ⟨0, ⟨le_rfl, zero_le_one⟩, by dsimp only; rw [zero_smul, add_zero]⟩)
   fun _ ⟨_, _, h⟩ => h ▸ isPreconnected_Icc.image _ (s5_ac.add (s5_an.smul s5_ac)).continuousOn
 have z {x} (m : x ∈ d7 (k + 1)) (h : n x < 3 / 4) : x ∈ l := e1 ▸ g 1 (inl rfl) m ((one_mul
  _).trans_lt h)
 have d {x} (m : x ∈ d7 (k + 1)) (h : -3 / 4 < n x) : x ∈ f :=
  e2 ▸ g (-1) (inr rfl) m ((neg_one_mul _).trans_lt (neg_lt.2 ((neg_div _ _).symm.trans_lt h)))
 have p3 : (0 : ℝ) < 3 / 4 := s5_V 3 4 rfl
 exact ⟨n, A k, A (k + 1), I, L, M, N, B, R, fun _ => z, fun _ => d,
  fun _ => ⟨g1 I _ G, g1 L _ H⟩, fun h5 => Subset.antisymm (fun x m => if h : n x < 0 then
   inl (z m (h.trans p3)) else inr (d m (((neg_div _ _).trans_lt (neg_neg_of_pos p3)).trans_le
    (not_lt.1 h))))
   (union_subset M N) ▸ (U _ G).union' ⟨single 0 1, B ▸ ⟨0, h5, by
    rw [Pi.single_eq_same]; exact one_ne_zero⟩⟩ (U _ H)⟩
private lemma iu {p : ℕ} : ∀ {k : ℕ}, p + 3 ≤ k -> k ≤ 8 -> f7 8 p (d7 k) := by
 have p3 : (0 : ℝ) < 3 / 4 := s5_V 3 4 rfl
 have n3 : (-3 / 4 : ℝ) < 0 := (neg_div (4 : ℝ) 3).trans_lt (neg_neg_of_pos p3)
 have h53 : (5 / 8 : ℝ) < 3 / 4 := s5_D 5 8 3 4 rfl
 have h15 : (1 / 2 : ℝ) < 5 / 8 := s5_D 1 2 5 8 rfl; have h13 := h15.trans h53
 have n15 : (-5 / 8 : ℝ) < -1 / 2 := by rw [neg_div, neg_div]; exact neg_lt_neg h15
 have n53 : (-3 / 4 : ℝ) < -5 / 8 := by rw [neg_div, neg_div]; exact neg_lt_neg h53
 have n13 := n53.trans n15; have h11 := s5_k.2.2.1
 induction p with
 | zero =>
  rintro (_ | _ | k) p m; · omega
  · omega
  refine fun α Q S => ?_
  obtain ⟨r, F, P, t, u, A, G, N, H, e, f, I, _⟩ := ks (k := k + 1) (by omega)
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, h7⟩ := ks (k := k) (by omega)
  obtain ⟨l, i, B⟩ := (I 0).1 α (s5_P Q A) fun x d => S x (A d)
  obtain ⟨n, j, L⟩ := (I 0).2 α (s5_P Q G) fun x d => S x (G d)
  have R {x} (d : x ∈ d7 (k + 1)) : s5_bn (fun y => n y - l y) x :=
   (s5_o j (u.mem_nhds (N.symm ▸ d).2)).sub (s5_o i (t.mem_nhds (N.symm ▸ d).1))
  let c : ip 8 0 := n (single 0 1) - l (single 0 1)
  have hc x (d : x ∈ d7 (k + 1)) : n x - c = l x := by
   ext v; rw [Subsingleton.elim v Fin.elim0]
   have h1 := F.is_const_of_fderiv_eq_zero (f := fun x => (n x - l x) Fin.elim0) (h7 (by omega))
    (fun y s => ((c7 Fin.elim0).differentiableAt.comp y (R s)).differentiableWithinAt)
    (fun y s => by
     obtain ⟨D, M⟩ := N.symm ▸ s; ext w
     have hw : W (fun z => n z - l z) y (fun _ => w) = 0 := by
      rw [g7 (s5_o j (u.mem_nhds M)) (s5_o i (t.mem_nhds D)), L y M, B y D, sub_self]; rfl
     rw [bp (R s), Fin.sum_univ_one] at hw; change _ = (0 : ℝ)
     simpa only [val_zero, pow_zero, one_mul,
      Subsingleton.elim (removeNth 0 fun _ : Fin 1 => w) Fin.elim0] using hw)
    d (show single 0 1 ∈ d7 (k + 1) from ⟨0, by omega,
     by rw [Pi.single_eq_same]; exact one_ne_zero⟩)
   exact sub_eq_of_eq_add' (eq_add_of_sub_eq h1)
  let β : Y 8 0 := fun x => if r x < 0 then l x else n x - c
  have C {S : Set ℝ} : IsOpen S -> IsOpen _ := H.continuousOn.isOpen_inter_preimage P
  have h2 {x} (d : x ∈ d7 (k + 2)) (h : r x < 0) : β =ᶠ[𝓝 x] l := s5_ae
   ((C s5_aB).mem_nhds ⟨d, h.trans p3⟩) fun y ⟨s, (hy : r y < _)⟩ => by
    dsimp only [β]; split_ifs with g; exacts [rfl, hc y (N ▸ ⟨e y s hy,
     f y s (n3.trans_le (not_lt.1 g))⟩)]
  have h3 {x} (d : x ∈ d7 (k + 2)) (h : ¬r x < 0) : β =ᶠ[𝓝 x] fun y => n y - c :=
   s5_ae ((C isOpen_Ioi).mem_nhds ⟨d, n3.trans_le (not_lt.1 h)⟩) fun y ⟨s, (hy : _ < r y)⟩ => by
     dsimp only [β]; split_ifs with g; exacts [(hc y (N ▸ ⟨e y s (g.trans p3), f y s hy⟩)).symm,
      rfl]
  exact ⟨β,
   fun x d => if h : r x < 0 then s5_6 (s5_R i (t.mem_nhds (e x d (h.trans p3)))) (h2 d h)
   else s5_6 (s5_R (s5_sb j s5_ag) (u.mem_nhds (f x d (n3.trans_le (not_lt.1 h))))) (h3 d h),
   fun x d => if h : r x < 0 then (bt (h2 d h)).trans (B x (e x d (h.trans p3)))
   else let M := f x d (n3.trans_le (not_lt.1 h))
    by rw [bt (h3 d h), g7 (s5_o j (u.mem_nhds M)) (differentiableAt_const c), L x M, i3, sub_zero]⟩
 | succ q ih =>
  rintro (_ | k) p m; · omega
  refine fun α Q S => ?_
  obtain ⟨r, F, P, t, u, A, G, N, H, e, f, I, _⟩ := ks (k := k) (by omega)
  obtain ⟨l, i, B⟩ := (I (q + 1)).1 α (s5_P Q A) fun x d => S x (A d)
  obtain ⟨n, j, L⟩ := (I (q + 1)).2 α (s5_P Q G) fun x d => S x (G d)
  obtain ⟨Z, J, K⟩ := ih (by omega) (by omega) (fun x => n x - l x)
   (N ▸ s5_sb (s5_P j inter_subset_right) (s5_P i inter_subset_left)) fun x d => by
    obtain ⟨D, M⟩ := N.symm ▸ d
    rw [g7 (s5_o j (u.mem_nhds M)) (s5_o i (t.mem_nhds D)), L x M, B x D, sub_self]
  let X : Y 8 q := fun y => as (-1 / 2) (1 / 2) (r y) • Z y
  have z : s5_bm X (d7 k) :=
   (((ad _ _).comp_contDiffOn H).mono (N ▸ inter_subset_left.trans A)).smul J
  let β : Y 8 (q + 1) := fun x => if r x ≤ -5 / 8 then l x else if 5 / 8 ≤ r x then n x else l x + W
   X x
  have C {S : Set ℝ} : IsOpen S -> IsOpen _ := H.continuousOn.isOpen_inter_preimage P
  have T {x} (d : x ∈ d7 (k + 1)) : ContDiffWithinAt ℝ ∞ β (d7 (k + 1)) x ∧ W β x = α x := by
   have U {g} (m : β =ᶠ[𝓝 x] g) (p : ContDiffAt ℝ ∞ g x) (w : W g x = α x) :
    ContDiffWithinAt ℝ ∞ β (d7 (k + 1)) x ∧ W β x = α x := ⟨s5_6 p m, (bt m).trans w⟩
   by_cases o : r x < -1 / 2
   · have M := e x d (o.trans (h11.trans h13))
     exact U (s5_ae ((C s5_aB).mem_nhds ⟨d, o⟩) fun y ⟨s, (hy : r y < _)⟩ => by
      dsimp only [β]; split_ifs with g1 g2
      exacts [rfl, absurd (hy.trans h11) (not_lt.2 (h15.le.trans g2)), by
       rw [bt (s5_ae ((C s5_aB).mem_nhds ⟨s, hy⟩) fun _ ⟨_, (hz : r _ < _)⟩ =>
        show X _ = 0 by dsimp only [X]; rw [aa h11 hz.le, zero_smul]), i3, add_zero]])
      (s5_R i (t.mem_nhds M)) (B x M)
   by_cases v : 1 / 2 < r x
   · have M := f x d ((n13.trans h11).trans v)
     exact U (s5_ae ((C isOpen_Ioi).mem_nhds ⟨d, v⟩) fun y ⟨s, (hy : _ < r y)⟩ => by
      dsimp only [β]; split_ifs with g1 g2
      exacts [absurd (h11.trans hy) (not_lt.2 (g1.trans n15.le)), rfl, by
       rw [bt (s5_ae ((C isOpen_Ioi).mem_nhds ⟨s, hy⟩) fun _ ⟨_, (hz : _ < r _)⟩ =>
        show X _ = Z _ by dsimp only [X]; rw [ag h11 hz.le, one_smul]),
        K y (N ▸ ⟨e y s ((not_le.1 g2).trans h53), f y s ((n13.trans h11).trans hy)⟩),
        add_sub_cancel]]) (s5_R j (u.mem_nhds M)) (L x M)
   have D := e x d ((not_lt.1 v).trans_lt h13)
   have y : x ∈ d7 k := N ▸ ⟨D, f x d (n13.trans_le (not_lt.1 o))⟩
   have a := s5_R i (t.mem_nhds D); have b := s5_R (cx F z) (F.mem_nhds y)
   exact U (s5_ae ((C isOpen_Ioo).mem_nhds
    ⟨d, n15.trans_le (not_lt.1 o), (not_lt.1 v).trans_lt h15⟩)
    fun _ ⟨_, (g1 : _ < _), (g2 : _ < _)⟩ => by dsimp only [β]; rw [if_neg g1.not_ge,
     if_neg g2.not_ge])
    (a.add b) (by rw [dx (a.differentiableAt s5_0) (b.differentiableAt s5_0), B x D,
     er (s5_R z (F.mem_nhds y)), add_zero])
  exact ⟨β, fun _ h => (T h).1, fun _ h => (T h).2⟩
private def ed (a b : ℝ) : Set (E 8) := {x | a < o x ∧ o x < b}
private abbrev s5_bq : Set (E 8) := ed (7 / 8) (9 / 8)
private lemma s5_9 {a b c d : ℝ} (p : a ≤ c) (q : d ≤ b) : ed c d ⊆ ed a b :=
 fun _ h => ⟨p.trans_lt h.1, h.2.trans_le q⟩
private lemma ce (b c : ℝ) : IsOpen (ed b c) :=
 let a := a0
 (isOpen_Ioi.preimage a).inter (s5_aB.preimage a)
private lemma cu {p : ℕ} (hp : p ≤ 3) {q u : ℝ} (h4 : 0 ≤ q) (F : q < u) :
 f7 8 p (ed q u) := fun α Q S => by
 set A := ed q u; have d := ce q u; let b := (q + u) / 2
 have hb : q < b ∧ b < u := ⟨by rw [lt_div_iff₀ two_pos, mul_two]; exact add_lt_add_right F q,
  by rw [div_lt_iff₀ two_pos, mul_two]; exact add_lt_add_left F u⟩
 have v : 0 < b := h4.trans_lt hb.1
 have c {x : E 8} (a : x ∈ A) : x ≠ 0 := fun h => (h4.trans_lt a.1).ne' (h ▸ a4)
 let P (x : E 8) : E 8 := (b / o x) • x
 have w : s5_bm P {x | x ≠ 0} := fun _ a =>
  ((s5_am.div (a9 a) (a8 a).ne').smul contDiffAt_id).contDiffWithinAt
 have g {x} (a : x ≠ 0) : P x ∈ A := by
  simpa only [A, ed, mem_ofPred_eq, P, a5, abs_of_pos (div_pos v (a8 a)),
   div_mul_cancel₀ _ (a8 a).ne'] using hb
 have U : d7 8 = {x | x ≠ 0} := Set.ext fun x =>
  ⟨fun ⟨_, _, M⟩ h => M (h ▸ rfl), fun a => let ⟨i, M⟩ := ne_iff.1 a; ⟨i, i.2, M⟩⟩
 obtain ⟨N, f, r⟩ := (U ▸ iu (p := p) (k := 8) (by omega) le_rfl : f7 8 p {x | x ≠ 0}) (V P α)
  (bm s5_ah w Q fun _ => g) fun x (a : x ≠ 0) => by
   rw [b7 (w.contDiffAt (s5_ah.mem_nhds a)) (s5_R Q (d.mem_nhds (g a))),
    cs (β := 0) (S _ (g a))]; rfl
 let G (z : E 9) : E 8 := ((1 - as 0 1 (z 0)) * (b / o (dt 8 z)) + as 0 1 (z 0)) • dt 8 z
 have l : IsOpen {z : E 9 | tail z ∈ A} := d.preimage (dt 8).continuous
 have m : s5_bm G {z | tail z ∈ A} := fun z e => by
  have S := (ad 0 1).contDiffAt.comp z (s5_as ℝ ℝ 0).contDiffAt
  exact ((((s5_am.sub S).mul (s5_am.div
   ((a9 (c e)).comp z (dt 8).contDiff.contDiffAt) (a8 (c e)).ne')).add S).smul
   (dt 8).contDiff.contDiffAt).contDiffWithinAt
 have n (z : E 9) (e : tail z ∈ A) : G z ∈ A := by
  set s := as 0 1 (z 0); have F' := a8 (c e); have T := am 0 1 (z 0); have H := sub_nonneg.2 (aj 0 1
   (z 0))
  have j : o (G z) = (1 - s) * b + s * o (tail z) := by
   change o (((1 - s) * (b / o (tail z)) + s) • tail z) = _
   rw [a5, abs_of_nonneg (add_nonneg (mul_nonneg H (div_pos v F').le) T), add_mul, s5_af,
    div_mul_cancel₀ _ F'.ne']
  rcases T.eq_or_lt with h0 | hs
  · change q < o (G z) ∧ o (G z) < u; rwa [j, show s = 0 from h0.symm, sub_zero, one_mul, zero_mul,
   add_zero]
  · refine ⟨?_, ?_⟩
    · rw [j, show q = (1 - s) * q + s * q by ring]
      exact add_lt_add_of_le_of_lt (s5_bj hb.1.le H) (s5_bb e.1 hs)
    · rw [j, show u = (1 - s) * u + s * u by ring]
      exact add_lt_add_of_le_of_lt (s5_bj hb.2.le H) (s5_bb e.2 hs)
 obtain ⟨D, R⟩ := gb d (Ω := V G α) (bm l m Q n) fun z e => by
  rw [b7 (m.contDiffAt (l.mem_nhds e)) (s5_R Q (d.mem_nhds (n z e))),
   cs (β := 0) (S _ (n z e))]; rfl
 refine ⟨fun x => N x + f3 (fun t => g6 t (V G α)) x, s5_ad (s5_P f fun _ => c) D, fun x a => ?_⟩
 have B (t) : s5_bn G (cons t x) := ar m (l.mem_nhds a)
 have H : dv 1 (V G α) x = α x := by
  rw [dv, ← bk (b9 1 x).differentiableAt (B 1),
   show (G ∘ fun y => cons 1 y) = id from funext fun y => by
   change ((1 - as 0 1 1) * _ + as 0 1 1) • y = y; rw [ag zero_lt_one le_rfl, sub_self, zero_mul,
    zero_add, one_smul]]
  ext; simp only [al, id_eq, fderiv_id, id_apply]
 have T : dv 0 (V G α) x = V P α x := by
  rw [dv, ← bk (b9 0 x).differentiableAt (B 0),
   show (G ∘ fun y => cons 0 y) = P from funext fun y => by
   change ((1 - as 0 1 0) * (b / o y) + as 0 1 0) • y = _; rw [aa zero_lt_one le_rfl, sub_zero,
    one_mul, add_zero]]
 rw [dx (s5_o f (s5_ah.mem_nhds (c a))) (s5_o D (d.mem_nhds a)), r x (c a),
  show W (f3 fun t => g6 t (V G α)) x = _ by simpa only [one_mul, one_smul] using R 1 x a,
  H, T, add_sub_cancel]
private lemma i8 : ∀ (r : ℕ) {Ω : Set (E 8)}, IsOpen Ω -> Convex ℝ Ω -> ∀ {p : ℕ}, p ≤ 3 →
 ∀ a : Fin r -> E 8, f7 8 p {x ∈ Ω | ∀ j, x ≠ a j}
 | 0, Ω, l, u, _, _, a => by
  rw [show {x ∈ Ω | ∀ j : Fin 0, x ≠ a j} = Ω from Set.ext fun _ => and_iff_left fun j => j.elim0]
  by_cases h : Ω.Nonempty
  · obtain ⟨q, hq⟩ := h; exact g1 l q fun x hx t ht => by
     have m := u hq hx (sub_nonneg.2 ht.2) ht.1 (sub_add_cancel 1 t)
     rwa [sub_smul, one_smul, sub_add_eq_add_sub, add_sub_assoc, ← smul_sub] at m
  · exact fun _ _ _ => ⟨fun _ => 0, s5_ag, fun _ hx => (h ⟨_, hx⟩).elim⟩
 | r + 1, Ω, l, u, p, hp, a => fun α Q hcl => by
  let k := {x ∈ Ω | ∀ j : Fin r, x ≠ a j.succ}; set U := {x ∈ Ω | ∀ j, x ≠ a j}
  have op {t} (b : Fin t -> E 8) : IsOpen {x ∈ Ω | ∀ j, x ≠ b j} := (show {x ∈ Ω | ∀ j, x ≠ b j} =
   Ω ∩ ⋂ j, {x | x ≠ b j} from Set.ext fun _ => by simp only [mem_ofPred_eq, mem_inter_iff,
    mem_iInter]) ▸
   l.inter (s5_bk fun _ => s5_ah)
  have N := op fun j : Fin r => a j.succ; have d := op a
  by_cases v : a 0 ∈ k
  · obtain ⟨r0, hr, h9⟩ := isOpen_iff.1 N (a 0) v
    set ε := r0 / 4; have h4 : 0 < ε := by positivity
    have e12 : ε < 2 * ε := lt_two_mul_self h4
    have e23 : 2 * ε < 3 * ε := s5_aC ((show (2 : ℝ) + 1 = 3 by ring) ▸ lt_add_one (2 : ℝ)) h4
    have D : Continuous fun x => o (x - a 0) := a0.comp (s5_an.sub s5_ac)
    have F {y} (L : y ∈ ed 0 (3 * ε)) : a 0 + y ∈ U := by
     have hW : a 0 + y ∈ k := h9 (mem_ball.2 ((by simp only [dist_eq_norm, add_sub_cancel_left] :
      dist _ _ = ‖y‖).trans_lt ((ak y).trans_lt (L.2.trans ((by ring : 3 * ε = 3 / 4 * r0).trans_lt
       ((s5_aC (s5_Z 3 4 1 rfl) hr).trans_eq (one_mul r0)))))))
     exact ⟨hW.1, cases (fun h => L.1.ne' (by rw [add_eq_left.1 h, a4])) hW.2⟩
    have G : ContDiff ℝ ∞ (a 0 + ·) := s5_aq.add contDiff_id
    have m : ContDiff ℝ ∞ (· - a 0) := contDiff_id.sub s5_aq
    obtain ⟨ha, A, M⟩ := cu hp le_rfl (by positivity) (V (a 0 + ·) α)
     (bm (ce _ _) G.contDiffOn Q fun _ => F) fun y L => by
      rw [b7 G.contDiffAt (s5_R Q (d.mem_nhds (F L))), cs (β := 0) (hcl _ (F L))]; rfl
    let gm := V (· - a 0) ha; let B : Set (E 8) := {x | 0 < o (x - a 0) ∧ o (x - a 0) < 3 * ε}
    have H : IsOpen B := (ce 0 (3 * ε)).preimage m.continuous
    have P : s5_bm gm B := bm H m.contDiffOn A fun _ h => h
    have R z (w : z ∈ B) : W gm z = α z := by
     rw [b7 m.contDiffAt (s5_R A ((ce _ _).mem_nhds w)), cs (g := (· - a 0)) (M _ w),
      ← bk (f := (· - a 0)) (g := (a 0 + ·)) (m.differentiable s5_0 z) (G.differentiable s5_0 _) α,
      show ((a 0 + ·) ∘ (· - a 0)) = id from funext (add_sub_cancel _)]
     ext; simp only [al, id_eq, fderiv_id, id_apply]
    let S : Y 8 p := fun x => if x ∈ B then (1 - as ε (2 * ε) (o (x - a 0))) • gm x else 0
    have e : s5_bm S U := fun x i => if h2 : o (x - a 0) < 5 / 2 * ε then by
     have T : x ∈ B := ⟨a8 (sub_ne_zero.2 (i.2 0)), h2.trans (s5_aC (s5_Z 5 2 3 rfl) h4)⟩
     have c0 : ContDiffAt ℝ ∞ (fun z => 1 - as ε (2 * ε) (o (z - a 0))) x :=
      (s5_am (c := (1 : ℝ))).sub ((ad ε (2 * ε)).contDiffAt.comp x
       (ContDiffAt.comp (g := o) x (a9 (sub_ne_zero.2 (i.2 0))) m.contDiffAt))
     exact s5_6 (c0.smul (s5_R P (H.mem_nhds T))) (s5_ae (H.mem_nhds T) fun _ h =>
      if_pos h)
    else s5_6 (s5_am (c := (0 : ip 8 _))) (s5_ae ((isOpen_Ioi.preimage D).mem_nhds
     ((s5_aC ((div_one (2 : ℝ)).symm.trans_lt (s5_D 2 1 5 2 rfl)) h4).trans_le (not_lt.1 h2)))
     fun _ (w : 2 * ε < _) => by
      dsimp only [S]; split_ifs; exacts [by rw [ag e12 w.le, sub_self, zero_smul], rfl])
    let C : Y 8 (p + 1) := fun x => if x = a 0 then 0 else α x - W S x
    have q {z} (w : o (z - a 0) < ε) : C z = 0 := by
     dsimp only [C]; split_ifs with he; · rfl
     rw [bt (s5_ae (((s5_aB.preimage D).inter s5_ah).mem_nhds ⟨w, he⟩)
      fun y ⟨(L : _ < ε), hn⟩ => show S y = gm y by
       dsimp only [S]; rw [if_pos ⟨a8 (sub_ne_zero.2 hn), L.trans (e12.trans e23)⟩, aa e12 L.le,
        sub_zero, one_smul]),
      R z ⟨a8 (sub_ne_zero.2 he), w.trans (e12.trans e23)⟩, sub_self]
    have X {x} (h : x = a 0) : {z | o (z - a 0) < ε} ∈ 𝓝 x :=
     (s5_aB.preimage D).mem_nhds (by change o (x - a 0) < ε; rw [h, sub_self, a4]; exact h4)
    obtain ⟨β, J, K⟩ := i8 r l u hp (fun j => a j.succ) C
     (fun x i => if I : x = a 0 then s5_6 (s5_am (c := (0 : ip 8 _))) (s5_ae
      (X I) fun _ => q)
      else s5_6 (s5_R (s5_sb Q (cx d e)) (d.mem_nhds ⟨i.1, cases I i.2⟩))
       (s5_ae (s5_ah.mem_nhds I) fun _ h => if_neg h))
     fun x i => if I : x = a 0 then (bt (s5_ae (X I) fun _ => q)).trans (i3 0 x)
      else let s : x ∈ U := ⟨i.1, cases I i.2⟩; by
       rw [bt (s5_ae (s5_ah.mem_nhds I) fun y (h : y ≠ a 0) => show C y = α y - W S
        y from if_neg h),
        g7 (s5_o Q (d.mem_nhds s)) (s5_o (cx d e) (d.mem_nhds s)), hcl x s,
        er (s5_R e (d.mem_nhds s)), sub_self]
    refine ⟨fun x => β x + S x, s5_ad (s5_P J fun _ h => ⟨h.1, fun j => h.2 j.succ⟩) e,
     fun x i => ?_⟩
    rw [dx (s5_o J (N.mem_nhds ⟨i.1, fun j => i.2 j.succ⟩)) (s5_o e (d.mem_nhds i)),
     K x ⟨i.1, fun j => i.2 j.succ⟩]; dsimp only [C]; rw [if_neg (i.2 0), sub_add_cancel]
  · have h3 : U = k := Set.ext fun _ => ⟨fun h => ⟨h.1, fun j => h.2 j.succ⟩,
     fun h => ⟨h.1, cases (fun he => v (he ▸ h)) h.2⟩⟩
    change ∃ β, s5_bm β U ∧ ∀ x ∈ U,
     W β x = α x; rw [h3] at Q ⊢; exact i8 r l u hp (fun j => a j.succ) α Q fun x i => hcl x
     (h3.symm ▸ i)
private lemma c4 {m : ℕ} {U : Set (E m)} (c : IsOpen U) {f : E m → E 5} (d : ContDiffOn ℝ ∞ f U) (a
 : ∀ x ∈ U, f x ≠ 0) : ContDiffOn ℝ ∞ (V f omega4) U ∧ ∀ x ∈ U, W (V f omega4) x = 0 :=
 ⟨bm c d it a, fun x b => by
  rw [b7 (d.contDiffAt (c.mem_nhds b)) (s5_R it (s5_ah.mem_nhds (a x b))), cs (β := 0) (la
   (a x b))]; rfl⟩
private lemma ly {a b : ℝ} (h1 : a ≤ 15 / 16) (h2 : 17 / 16 ≤ b) {x : E 8}
 (h : dj ((o (x - 0) - 1) / 1) ≠ 0) : x ∈ ed a b := by
 simp only [sub_zero, div_one] at h; obtain ⟨p, q⟩ := abs_lt.1 (lt_of_not_ge fun g => h (az g))
 exact ⟨(h1.trans_lt ((s5_D 15 16 63 64 rfl).trans_eq (by ring : (63 / 64 : ℝ) = -1 / 64 +
  1))).trans
  (lt_sub_iff_add_lt.1 ((neg_div _ _).trans_lt p)),
  (sub_lt_iff_lt_add.1 q).trans (((by ring : _ = (65 / 64 : ℝ)).trans_lt (s5_D 65 64 17 16
   rfl)).trans_le h2)⟩
private lemma kl (α β : Y 8 7) (g : s5_bm α (s5_bq)) (b : s5_bm β (s5_bq)) :
 sphereInt 0 1 α - sphereInt 0 1 β = sphereInt 0 1 (fun x => α x - β x) := by
 have f {x : E 8} (h : o x ∉ Icc (15 / 16) (17 / 16)) : dj (o x - 1) = 0 := by_contra fun n => by
  have q := ly le_rfl le_rfl (x := x) (by rwa [sub_zero, div_one]); exact h ⟨q.1.le, q.2.le⟩
 have e {c} (d : s5_bm c (s5_bq)) :
  Integrable (fun x : E 8 => dj (o x - 1) * ∑ i, ck c x i * (x i / o x)) :=
  e7 (R := 2) (s5_aN.2 fun x =>
   if a : 7 / 8 < o x ∧ o x < 9 / 8 then (dh.continuous.comp (a0.sub s5_ac)).continuousAt.mul
    (tendsto_finsetSum _ fun i _ => (s5_ax.mul ((ah.1 d _).continuousOn.continuousAt
     ((ce _ _).mem_nhds a))).mul ((s5_a1 i).continuousAt.div a0.continuousAt
     ((s5_V 7 8 rfl).trans a.1).ne'))
   else (s5_ax (y := 0)).congr (s5_ae ((isClosed_Icc.isOpen_compl.preimage
    a0).mem_nhds fun h : o x ∈ Icc _ _ => a ⟨(s5_D 7 8 15 16 rfl).trans_le h.1,
     h.2.trans_lt (s5_D 17 16 9 8 rfl)⟩) fun _ hy => (s5_av (f hy) _).symm))
   fun x hx => s5_av (f fun h => ((s5_Z 17 16 2 rfl).trans_le (hx.trans (ak x))).not_ge h.2) _
 simp only [sphereInt, inv_one, one_mul, sub_zero, div_one]; rw [← integral_sub (e g) (e b)]
 exact s5_bg (s5_al fun _ => by
  simp only [ck, s5_7, mul_sub, sub_mul, sum_sub_distrib])
private lemma fc {et1 η₂ : Y 8 7} (h : ∀ x ∈ ed (7 / 8) (9 / 8), et1 x = η₂ x) : sphereInt 0 1 et1 =
 sphereInt 0 1 η₂ := s5_bg (s5_al fun x =>
  if hr : dj ((o (x - 0) - 1) / 1) = 0 then by dsimp only; rw [hr]; ring
  else by simp only [ck, h x (ly (s5_u 7 8 15 16 rfl) (s5_u 17 16 9 8 rfl) hr)])
private noncomputable def hopfInv (f : E 8 → E 5) : ℝ := @dite ℝ (ContDiffOn ℝ ∞ f (ed (3 / 4) (5 /
 4)) ∧ ∀ x ∈ ed (3 / 4) (5 / 4), f x ≠ 0) (Classical.propDecidable _) (fun h =>
   let a := c4 (ce _ _) h.1 h.2
   sphereInt 0 1 (Z (Classical.choose (cu le_rfl (by norm_num) (by norm_num) _ a.1 a.2)) (V f
    omega4))) fun _ => 0
private lemma s5_ie {m p q : ℕ} {i β : Y m (p + 1)} {γ : Y m p} {η : Y m q}
 {u1 u2 : Y m (p + 1 + q)} {ζ : Y m (p + q + 1)} {x : E m}
 (hu1 : u1 = Z i η) (hu2 : u2 = Z β η) (hζ : ζ = W (Z γ η))
 (dγ : s5_bn γ x) (dη : s5_bn η x)
 (h1 : W γ x = i x - β x) (h2 : W η x = 0) :
 u1 x - u2 x = j3 (finCongr (s5_be p 1 q).symm) (ζ x) := by
 rw [hu1, hu2, hζ, show Z i η x - Z β η x = Z (fun y => i y - β y) η x from s5_a6 fun _ => by
    simp only [s5_7, ax, sub_mul, sum_sub_distrib, mul_sub],
  dk dγ dη, d8 (α₁ := W γ) (α₂ := fun y => i y - β y) h1 (rfl : η x = η x),
  (d8 rfl h2).trans (fh γ x), smul_zero, add_zero]
 exact s5_a6 fun _ => by
  rw [dq, dq]; exact s5_ab _ (funext fun _ => rfl)
private lemma ie {f : E 8 → E 5} (r : ContDiffOn ℝ ∞ f (ed (3 / 4) (5 / 4))) (n : ∀ x ∈ ed (3 / 4)
 (5 / 4), f x ≠ 0) {β : Y 8 3} (b : ContDiffOn ℝ ∞ β (ed (7 / 8) (9 / 8))) (j : ∀ x ∈ ed (7 / 8) (9
 / 8), W β x = V f omega4 x) :
 hopfInv f = sphereInt 0 1 (Z β (V f omega4)) := by
 have g := And.intro r n; have c := s5_9 (s5_u 3 4 7 8 rfl) (s5_u 9 8 5 4 rfl)
 have q := ce (7 / 8) (9 / 8); have a := c4 (ce _ _) g.1 g.2
 have d := Classical.choose_spec (cu le_rfl (s5_Y 3 4 rfl) s5_k.1 _ a.1 a.2)
 set i := Classical.choose (cu le_rfl (s5_Y 3 4 rfl) s5_k.1 _ a.1 a.2)
 unfold hopfInv; rw [@dif_pos _ (Classical.propDecidable _) g]
 refine (s5_ab (fun γ => sphereInt 0 1 (Z γ (V f omega4))) (rfl : _ = i)).trans ?_
 obtain ⟨u1, hu1⟩ : ∃ u1 : Y 8 (2 + 1 + 4), u1 = Z (p := 2 + 1) i (V f omega4) := ⟨_, rfl⟩
 obtain ⟨u2, hu2⟩ : ∃ u2 : Y 8 (2 + 1 + 4), u2 = Z (p := 2 + 1) β (V f omega4) := ⟨_, rfl⟩
 rw [← hu1, ← hu2, ← sub_eq_zero, kl _ _ (hu1 ▸ b3 (s5_P d.1 c) (s5_P a.1 c)) (hu2 ▸ b3 b (s5_P a.1
  c))]
 obtain ⟨p, k, l⟩ := cu (by omega) (s5_Y 7 8 rfl) s5_k.2.1 _ (s5_sb (s5_P d.1 c) b) fun x e => by
  rw [g7 (s5_o d.1 ((ce _ _).mem_nhds (c e))) (s5_o b (q.mem_nhds e)), d.2 x (c e), j x e, sub_self]
 obtain ⟨ζ, hζ⟩ : ∃ ζ : Y 8 (2 + 4 + 1), ζ = W (Z p (V f omega4)) := ⟨_, rfl⟩
 refine (fc (η₂ := ζ) fun x e => ?_).trans
  (hζ ▸ jr (s5_P (b3 k (s5_P a.1 c)) (s5_9 (s5_u 7 8 15 16 rfl) (s5_u 17 16 9 8 rfl))))
 exact (s5_ie (p := 2) (q := 4) hu1 hu2 hζ (s5_o k (q.mem_nhds e))
  (s5_o a.1 ((ce _ _).mem_nhds (c e))) (l x e) (a.2 x (c e))).trans
  (s5_a6 fun _ =>
   (dq _ (ζ x) _).trans (s5_ab (ζ x) (funext fun _ => rfl)))
private lemma jl {r : ℕ} (c : 5 < r) (a : E 5 [⋀^Fin r]→ₗ[ℝ] ℝ)
 (u : Fin r -> E 5) : a u = 0 := by
 rw [iq a u]; refine sum_eq_zero fun k _ => mul_eq_zero_of_right _ ?_
 obtain ⟨i, j, b, d⟩ := Fintype.exists_ne_map_eq_of_card_lt k (by simpa only [card_fin] using c)
 exact a.map_eq_zero_of_eq _ (s5_ab (single · 1) d) b
private lemma s5_p {g g' : ℝ -> ℝ} (d : Continuous g')
 (e : ∀ r, g r = g 0 + r * ∫ u in (0 : ℝ)..1, g' (r * u)) (t : ℝ) : HasDerivAt g (g' t) t := by
 have c (r) : g r = g 0 + ∫ a in (0 : ℝ)..r, g' a := (e r).trans (s5_ab (g 0 + ·)
  (if hr : r = 0 then by simp only [hr, zero_mul, intervalIntegral.integral_const, sub_zero,
   smul_eq_mul, one_mul, intervalIntegral.integral_same] else by
   simpa only [mul_zero, mul_one, smul_eq_mul,
    mul_inv_cancel_left₀ hr] using s5_ab (r * ·) (integral_comp_mul_left (a := 0) (b := 1) (fun u
    => g' u) hr)))
 simpa only [← c] using (s5_a8 (d.intervalIntegrable 0 t)
  (d.stronglyMeasurableAtFilter _ _) d.continuousAt).const_add (g 0)
private lemma s5_cZ {m p q : ℕ} {U : Set (ℝ × E m)} {α : ℝ -> Y m p} {β : ℝ -> Y m q}
 (ha : ∀ u, s5_bm (fun z : ℝ × E m => α z.1 z.2 u) U)
 (hb : ∀ u, s5_bm (fun z : ℝ × E m => β z.1 z.2 u) U) (w : Fin (p + q) -> E m) :
 s5_bm (fun z : ℝ × E m => (-Z (α z.1) (β z.1)) z.2 w) U := by
 change s5_bm (fun z : ℝ × E m => -(Z (α z.1) (β z.1) z.2 w)) U; simp_rw [ax]
 exact (s5_ag.mul (.sum fun _ _ => s5_ag.mul ((ha _).mul (hb _)))).neg
private lemma s5_iW {m q : ℕ} {A : Set (E m)} (d : IsOpen A) {x : E m} (hx : x ∈ A)
 {ξ : ℝ -> Y m q} (hG : ∀ u, s5_bm (fun p : ℝ × E m => ξ p.1 p.2 u) (univ ×ˢ A))
 (hd : ∀ t, s5_bn (ξ t) x) (v : Fin (q + 1) -> E m) :
 IntervalIntegrable (fun t => W (ξ t) x v) volume 0 1 :=
 ((continuous_finsetSum Finset.univ fun j _ => s5_ac.mul ((((hG
  (j.removeNth v)).continuousOn_fderiv_of_isOpen (isOpen_univ.prod d) s5_1).comp_continuous
  (s5_an.prodMk s5_ac) fun _ => ⟨trivial, hx⟩).clm_apply
  (s5_ac (y := (0, v j))))).congr fun t => (s5_ak rfl fun j _ =>
   s5_ab ((-1 : ℝ) ^ j.1 * ·) (s5_ab (· (v j)) ((((hG (j.removeNth v)).contDiffAt
    ((isOpen_univ.prod d).mem_nhds ⟨trivial, hx⟩)).differentiableAt s5_0).hasFDerivAt.comp x
    (hasFDerivAt_prodMk_right t x)).fderiv).symm).trans (bp (hd t) v).symm).intervalIntegrable 0 1
private lemma s5_h7 {p : ℕ} (hp : 5 < p + (p + 1)) (F : E 9 -> E 5) (η : Y 5 (p + 1)) (t : ℝ)
 (x : E 8) : Z (g6 t (V F η)) (dv t (V F η)) x = 0 ∧ Z (dv t (V F η)) (g6 t (V F η)) x = 0 := by
 let b := η (F (cons t x)); let L := fderiv ℝ F (cons t x)
 let g : Y 5 p := fun _ => j4 (b.toAlternatingMap.curryLeft (L (cons 1 0)))
 have hg (w : Fin p -> E 8) : g6 t (V F η) x w = g 0 (fun i => L (cons 0 (w i))) :=
  (fz t _ x w).trans (s5_ab b (funext (cases rfl fun _ => rfl)))
 have hd (w : Fin (p + 1) -> E 8) : dv t (V F η) x w = b (fun i => L (cons 0 (w i))) := kx t _ x w
 refine ⟨?_, ?_⟩ <;> ext v <;> change Z _ _ x v = (0 : ℝ) <;> rw [ax] <;> simp only [hg, hd]
 · exact (ax g (fun _ => b) 0 fun i => L (cons 0 (v i))).symm.trans (jl hp (Z g (fun _ => b)
  0).toAlternatingMap _)
 · exact (ax (fun _ => b) g 0 fun i => L (cons 0 (v i))).symm.trans (jl (s5_aL p (p + 1) ▸
  hp) (Z (fun _ => b) g 0).toAlternatingMap _)
private lemma s5_hj {m p : ℕ} (hp : (-1 : ℝ) ^ p = -1) {A : Set (E m)} (d : IsOpen A)
 {β c : ℝ -> Y m p} {η : ℝ -> Y m (p + 1)} {ξ : ℝ -> Y m (p + p)} {ζ : ℝ -> Y m (p + (p + 1))}
 {x : E m} (hx : x ∈ A) (hξ : ∀ t, ξ t = -Z (β t) (c t)) (hζ : ∀ t, ζ t = Z (β t) (η t))
 (hG : ∀ u, s5_bm (fun q : ℝ × E m => ξ q.1 q.2 u) (univ ×ˢ A))
 (hB : ∀ t u, HasDerivAt (fun s => β s x u) (c t x u) t)
 (hD : ∀ t u, HasDerivAt (fun s => η s x u) (W (c t) x u) t)
 (db : ∀ t, s5_bn (β t) x) (dc : ∀ t, s5_bn (c t) x)
 (dZ : ∀ t, s5_bn (Z (β t) (c t)) x)
 (hβ : ∀ t, W (β t) x = η t x) (h1 : ∀ t, Z (c t) (η t) x = 0)
 (h2 : ∀ t, Z (η t) (c t) x = 0) (w : Fin (p + p + 1) -> E m) :
 (∫ t in (0 : ℝ)..1, W (ξ t) x w) = ζ 1 x w - ζ 0 x w := by
 rw [hζ 1, hζ 0]; exact s5_aM (fun t _ => by
  have hd : HasDerivAt (fun s => Z (β s) (η s) x w)
   (Z (c t) (η t) x w + Z (β t) (W (c t)) x w) t := by
   simp only [ax]; rw [← mul_add, ← sum_add_distrib]
   exact (HasDerivAt.fun_sum fun k _ => (((hB t _).fun_mul (hD t _)).const_mul
    ((sign k : ℤ) : ℝ)).congr_deriv (by ring)).const_mul _
  refine hd.congr_deriv (Eq.symm ?_)
  rw [hξ t, show -Z (β t) (c t) = fun y => (-1 : ℝ) • Z (β t) (c t) y from
   (neg_one_smul ℝ _).symm, cv, dk (db t) (dc t),
   d8 (hβ t) (rfl : c t x = c t x), h1 t, h2 t]
  simp only [s5_S, s5_X, dq, hp,
   show ∀ k (v : Fin k -> E m), (0 : ip m k) v = 0 from fun _ _ => rfl, zero_add, smul_eq_mul,
   neg_one_mul, neg_neg]) (s5_iW d hx hG (fun t => by rw [hξ t]; exact (dZ t).neg) w)
private lemma hopfInv_homotopy {H : ℝ × E 8 → E 5} (hH : ContDiffOn ℝ ∞ H (Icc 0 1 ×ˢ ed (3 / 4) (5
 / 4))) (hk : ∀ t ∈ Icc (0 : ℝ) 1, ∀ x ∈ ed (3 / 4) (5 / 4), H (t, x) ≠ 0) :
 hopfInv (fun x => H (0, x)) = hopfInv (fun x => H (1, x)) := by
 set A := ed (3 / 4) (5 / 4); have d := ce (3 / 4) (5 / 4)
 have k : s5_bq ⊆ A := s5_9 (s5_u 3 4 7 8 rfl) (s5_u 9 8 5 4 rfl)
 have s : IsOpen {z : E 9 | tail z ∈ A} := d.preimage (dt 8).continuous
 let F (z : E 9) : E 5 := H (as 0 1 (z 0), dt 8 z)
 have S : s5_bm F {z | tail z ∈ A} := hH.comp (((ad 0 1).comp (s5_as ℝ ℝ
  0)).prodMk (dt 8).contDiff).contDiffOn fun _ hz => ⟨⟨am _ _ _, aj _ _ _⟩, hz⟩
 have T (z : E 9) (hz : tail z ∈ A) : F z ≠ 0 := hk _ ⟨am _ _ _, aj _ _ _⟩ _ hz
 have h7 := s5_h7 (s5_aD rfl) F omega4; obtain ⟨e, hb⟩ := c4 s S T
 generalize hΩ : (V F omega4 : Y 9 4) = Ω at e hb h7
 have h4 := gb d e hb; let f (t : ℝ) (x : E 8) : E 5 := F (cons t x)
 have U (t : ℝ) : ContDiff ℝ ∞ (fun x : E 8 => (cons t x : E 9)) :=
  bn.comp (s5_aq.prodMk contDiff_id)
 have h5 (t) : s5_bm (f t) A := S.comp (U t).contDiffOn fun _ h => h
 have X (t) {x} (l : x ∈ A) : dv t Ω x = V (f t) omega4 x :=
  hΩ ▸ (bk (b9 t x).differentiableAt (ar S (s.mem_nhds l)) omega4).symm
 have M := c4 d (h5 0) fun _ l => T _ l; clear hΩ
 obtain ⟨hf, I, h3⟩ := cu le_rfl (s5_Y 3 4 rfl) s5_k.1 _ M.1 M.2
 let c (t : ℝ) : Y 8 3 := g6 t Ω; let L (t : ℝ) : Y 8 3 := f3 fun u => t • c (t * u)
 let β (t : ℝ) : Y 8 3 := fun x => hf x + L t x
 have e1 (u : Fin 3 -> E 8) := ah.1 e (cons (cons 1 0) fun i => cons 0 (u i))
 have P (t) : s5_bm (c t) A := ah.2 fun u =>
  ((e1 u).comp (U t).contDiffOn fun _ h => h).congr fun _ _ => fz t Ω _ u
 have C (t v) : s5_bm (fun q : ℝ × E 8 => (t • c (t * q.1) q.2) v) (Icc 0 1 ×ˢ A) :=
  (s5_ag.mul ((e1 v).comp (bn.comp ((s5_aq.mul contDiff_fst).prodMk
   contDiff_snd)).contDiffOn fun _ h => h.2)).congr fun _ _ => by
    rw [s5_S, smul_eq_mul, fz]; rfl
 have n (t) : s5_bm (β t) A := s5_ad I (dw d (C t))
 have N t x (l : x ∈ A) : W (β t) x = dv t Ω x := by
  rw [dx (s5_o I (d.mem_nhds l)) (s5_o (dw d (C t)) (d.mem_nhds l)), h3 x l, h4.2 t x l, X 0 l,
   add_sub_cancel]
 have B (t) {x} (l : x ∈ A) (u) : HasDerivAt (fun r => β r x u) (c t x u) t := by
  have hc (w) : Continuous fun ta => c ta x w :=
   ((e1 w).continuousOn.comp_continuous (bn.continuous.comp (s5_an.prodMk
    (s5_ac (y := x)))) fun _ => l).congr fun ta => (fz ta Ω x w).symm
  have hL (r) : L r x u = r * ∫ a in (0 : ℝ)..1, c (r * a) x u :=
   (ex (α := fun a => r • c (r * a)) fun w => ((s5_ac (y := r)).mul
    ((hc w).comp ((s5_ac (y := r)).mul s5_an))).continuousOn).trans
    (s5_aT r _)
  exact s5_p (hc u) (fun r => by dsimp only [β]; rw [s5_X, s5_X, hL, hL, zero_mul, add_zero]) t
 have D (t) {x} (l : x ∈ A) (v) : HasDerivAt (fun r => dv r Ω x v) (W (c t) x v) t := s5_p
  ((continuous_finsetSum _ fun j _ => s5_ac.mul ((c7 (cons (cons 1 0) fun i =>
   cons 0 (j.removeNth v i))).continuous.comp (((e.continuousOn_fderiv_of_isOpen s
    s5_1).comp_continuous (bn.continuous.comp (s5_an.prodMk s5_ac))
    fun _ => l).clm_apply s5_ac))).congr fun ta =>
   (s5_ak rfl fun j _ => s5_ab (_ * ·) (s5_ab (· (v j))
    (((c7 _).hasFDerivAt.comp x ((s5_o e (s.mem_nhds l)).hasFDerivAt.comp x (b9 ta
     x))).congr_of_eventuallyEq
     (s5_al fun y => fz ta Ω y (j.removeNth v))).fderiv).symm).trans
    (bp (s5_o (P ta) (d.mem_nhds l)) v).symm)
  (fun r => eq_add_of_sub_eq' (by
   rw [← s5_7, ← h4.2 r x l, gd d (C r) l v, ← s5_aT]
   exact s5_aJ fun u _ => by change W (fun y => r • c (r * u) y) x v = _; rw [cv]; rfl)) t
 obtain ⟨ξ, hξ⟩ : ∃ ξ : ℝ -> Y 8 (3 + 3), ∀ t, ξ t = -Z (β t) (c t) := ⟨_, fun _ => rfl⟩
 have G0 (w) := s5_cZ (U := univ ×ˢ A) (α := β) (β := c)
  (fun u => ((ah.1 I u).comp contDiffOn_snd fun _ h => h.2).add (((ii s (((s5_as ℝ ℝ
   0).comp contDiff_snd).contDiffOn.mul ((e1 u).comp (bn.comp ((((s5_as ℝ ℝ 0).comp
   contDiff_snd).mul contDiff_fst).prodMk ((dt 8).contDiff.comp contDiff_snd))).contDiffOn
   fun _ h => h.2))).comp bn.contDiffOn fun _ h => h.2).congr fun p hp => by
    change L p.1 p.2 u = _; rw [ex (α := fun t => p.1 • c (p.1 * t)) fun w => ((s5_aF
     (c := p.1)).mul ((e1 w).continuousOn.comp (bn.continuous.comp (((s5_ac (y :=
     p.1)).mul s5_an).prodMk (s5_ac (y := p.2)))).continuousOn fun _ _ =>
     hp.2)).congr fun _ _ => (by
       dsimp only [s5_i, Pi.mul_apply, comp_apply, id_eq]; rw [s5_S, smul_eq_mul, fz])]
    exact s5_aJ fun _ _ => s5_ab (p.1 * ·) ((fz _ Ω p.2 u).trans
     (s5_ab (Ω · _) (s5_ab (cons _) (funext fun _ => rfl))))))
  (fun u => ((e1 u).comp bn.contDiffOn fun _ h => h.2).congr fun _ _ => fz _ Ω _ u) w
 have G (w) : s5_bm (fun z : ℝ × E 8 => ξ z.1 z.2 w) (univ ×ˢ A) := by
  simp_rw [hξ]; exact G0 w
 have h9 (w) := (G w).mono (prod_mono_left (subset_univ (Icc 0 1)))
 have ha t g0 (q : f t = g0) : hopfInv g0 = sphereInt 0 1 (Z (β t) (dv t Ω)) := q ▸ (ie (h5 t)
  (fun x => T (cons t x)) (s5_P (n t) k) fun x l => (N t x (k l)).trans (X t (k l))).trans
  (fc fun _ l => d8 rfl (X t (k l)).symm)
 have R (t) : s5_bm (dv t Ω) (s5_bq) := ah.2 fun u =>
  ((ah.1 e fun i => cons 0 (u i)).comp (U t).contDiffOn fun _ h => k h).congr fun _ _ => kx t Ω _ u
 have ef (t r : ℝ) (hr : as 0 1 t = r) : f t = fun x => H (r, x) :=
  funext fun x => s5_ab H (Prod.ext hr (funext fun _ => rfl))
 obtain ⟨ζ, hζ⟩ : ∃ ζ : ℝ -> Y 8 (3 + (3 + 1)), ∀ t, ζ t = Z (q := 3 + 1) (β t) (dv t Ω) :=
  ⟨_, fun _ => rfl⟩
 symm; rw [← sub_eq_zero, ha 1 _ (ef 1 1 (ag zero_lt_one le_rfl)),
  ha 0 _ (ef 0 0 (aa zero_lt_one le_rfl)), ← hζ 1, ← hζ 0,
  kl _ _ (hζ 1 ▸ b3 (s5_P (n 1) k) (R 1)) (hζ 0 ▸ b3 (s5_P (n 0) k) (R 0))]
 refine (fc (η₂ := W (f3 ξ)) fun x l => ?_).trans
  (jr (s5_P (dw d h9) (s5_9 (s5_u 3 4 15 16 rfl) (s5_u 17 16 5 4 rfl))))
 have m := k l; ext w; rw [gd d h9 m w, s5_7]
 exact (s5_hj (p := 3) (by ring) d m hξ hζ G (fun t => B t m) (fun t => D t m)
  (fun t => s5_o (n t) (d.mem_nhds m)) (fun t => s5_o (P t) (d.mem_nhds m))
  (fun t => s5_o (b3 (n t) (P t)) (d.mem_nhds m))
  (fun t => N t x m) (fun t => (h7 t x).1) (fun t => (h7 t x).2) w).symm
private lemma s5_Q {p : ℕ} (hp : 5 < (p + 1) + (p + 1))
 {G : E 8 -> E 5} {η : Y 5 (p + 1)} {β : Y 8 p} {x : E 8} (hβ : s5_bn β x)
 (hγ : s5_bn (V G η) x) (h1 : W β x = V G η x) (h2 : W (V G η) x = 0) :
 W (Z β (V G η)) x = 0 := by
 have h3 : Z (V G η) (V G η) x = 0 := (f4 G η η x).symm.trans
  (s5_a6 fun _ => jl hp (Z η η (G x)).toAlternatingMap _)
 rw [dk hβ hγ, d8 h1 rfl, h3, (d8 rfl h2).trans (fh β x), smul_zero, add_zero]; ext; rfl
private lemma hopfInv_punctured_sum {r : ℕ} (u : Fin r → E 8) {δ : ℝ} (t : 0 < δ) (q : δ ≤ 1 / 4) (l
 : ∀ j, o (u j) + 2 * δ ≤ 3 / 4) (s : ∀ j k, j ≠ k → 4 * δ ≤ o (u j - u k)) {G : E 8 → E 5} (H :
 ContDiffOn ℝ ∞ G {x | o x < 5 / 4 ∧ ∀ j, 0 < o (x - u j)}) (m : ∀ x, o x < 5 / 4 → (∀ j, 0 < o (x -
 u j)) → G x ≠ 0) :
 hopfInv G = ∑ j : Fin r, hopfInv (fun y => G (u j + δ • y)) := by
 let A : Set (E 8) := {x | o x < 5 / 4}; have L : IsOpen A := s5_aB.preimage a0
 have S : Convex ℝ A := fun x (f : o x < _) y (g : o y < _) a b ha hb hab =>
  ((ai (a • x) (b • y)).trans_eq (by rw [a5, a5, abs_of_nonneg ha, abs_of_nonneg hb])).trans_lt
   (ha.eq_or_lt.elim (fun h => by rw [← h, zero_add] at hab; rwa [← h, hab, zero_mul, one_mul,
    zero_add])
    fun h => (add_lt_add_of_lt_of_le (s5_bb f h) (s5_bj g.le hb)).trans_eq
     (by rw [← add_mul, hab, one_mul]))
 set U := {x ∈ A | ∀ j, x ≠ u j}
 have w : IsOpen U := (show U = A ∩ ⋂ j, {x | x ≠ u j} from Set.ext fun _ => by
  simp only [U, mem_ofPred_eq, mem_inter_iff, mem_iInter]) ▸ L.inter (s5_bk fun _ => s5_ah)
 have n {x} (f : x ∈ U) (j) : 0 < o (x - u j) := a8 (sub_ne_zero.2 (f.2 j))
 have B : s5_bm G U := H.mono fun _ h => ⟨h.1, n h⟩
 obtain ⟨I, F⟩ := c4 w B fun x f => m x f.1 (n f); obtain ⟨β, J, g0⟩ := i8 r L S le_rfl u _ I F
 have z : ed (3 / 4) (5 / 4) ⊆ U := fun _ f => ⟨f.2, fun j h =>
  f.1.not_ge (h.symm ▸ (s5_bc (mul_nonneg zero_le_two t.le)).trans (l j))⟩
 have c := s5_9 (s5_u 3 4 7 8 rfl) (s5_u 9 8 5 4 rfl)
 have M x (f : x ∈ U) : W (Z β (V G omega4)) x = 0 := s5_Q (s5_aD rfl)
  (s5_o J (w.mem_nhds f)) (s5_o I (w.mem_nhds f)) (g0 x f) (F x f)
 have D : {x | o x < 5 / 4 ∧ ∀ j, 3 * δ / 4 < o (x - u j)} ⊆ U := fun _ h =>
  ⟨h.1, fun j e => ((by positivity : 0 < 3 * δ / 4).trans (h.2 j)).ne' (by rw [e, sub_self, a4])⟩
 rw [ie (B.mono z) (fun _ f => m _ (z f).1 (n (z f))) (s5_P J (c.trans z)) fun _ f => g0 _ (z (c
  f)),
  fj u t q l s (s5_P (b3 J I) D) fun x h1 h2 => M x (D ⟨h1, h2⟩)]
 refine s5_ak rfl fun j _ => ?_; let φ (y : E 8) : E 8 := u j + δ • y
 have p : ContDiff ℝ ∞ φ := s5_aq.add (contDiff_id.const_smul δ)
 have d {y} (g : y ∈ ed (3 / 4) (5 / 4)) : φ y ∈ U :=
  ⟨((ai (u j) (δ • y)).trans_eq (by rw [a5, abs_of_pos t])).trans_lt
   ((add_lt_add_of_le_of_lt (le_sub_iff_add_le.2 (l j)) (s5_bb g.2 t)).trans
    ((by ring : _ = 3 / 4 - 3 / 4 * δ).trans_lt ((sub_lt_self _ (by positivity)).trans s5_k.1))),
   fun k hk => if N : j = k then g.1.not_ge (by
    rw [(smul_eq_zero.1 (add_eq_left.1 (show u j + δ • y = u j by simpa only [φ,
     ← N] using hk))).resolve_left t.ne', a4]; exact s5_Y 3 4 rfl)
   else ((s5_aC (s5_Z 5 4 4 rfl) t).trans_le (s j k N)).not_ge (by
    have es : u j - u k = -(δ • y) := by
     rw [← hk]; ext; simp only [φ, s5_U, Pi.sub_apply, Pi.neg_apply]; ring
    rw [es, cr, a5, abs_of_pos t, s5_ao]; exact s5_aV g.2.le t.le)⟩
 have P {y} (g : y ∈ ed (3 / 4) (5 / 4)) : V φ (V G omega4) y = V (G ∘ φ) omega4 y :=
  (bk (p.differentiable s5_0 _) (ar B (w.mem_nhds (d g))) omega4).symm
 exact (l4 (u j) t _).trans ((fc fun y g => (f4 φ β _ y).trans (d8 rfl (P (c g)))).trans
  (ie (B.comp p.contDiffOn fun _ => d) (fun _ g => m _ (d g).1 (n (d g)))
   (bm (ce _ _) p.contDiffOn J fun _ h => d (c h)) fun y g => by
    rw [b7 p.contDiffAt (s5_R J (w.mem_nhds (d (c g)))), cs (g0 _ (d (c g))), P (c g)]).symm)
private lemma ig {g : ℝ -> ℝ} : (∫ q : ℝ × ℝ, g (q.1 ^ 2 + q.2 ^ 2)) =
  2 * π * ∫ r in Ioi (0 : ℝ), r * g (r ^ 2) := by
 rw [← integral_comp_polarCoord_symm, polarCoord_target, setIntegral_congr_fun
  (measurableSet_Ioi.prod measurableSet_Ioo) (fun p _ =>
   show p.1 • g ((polarCoord.symm p).1 ^ 2 + (polarCoord.symm p).2 ^ 2) = (p.1 * g (p.1 ^ 2)) * (1 :
    ℝ) by
    rw [polarCoord_symm_apply, show (p.1 * cos p.2) ^ 2 + (p.1 * sin p.2) ^ 2 = p.1 ^ 2 by
     linear_combination p.1 ^ 2 * cos_sq_add_sin_sq p.2, smul_eq_mul, mul_one]),
  show (volume : Measure (ℝ × ℝ)) = volume.prod volume from rfl,
  setIntegral_prod_mul (fun r => r * g (r ^ 2)) (fun _ => (1 : ℝ)), setIntegral_const, smul_eq_mul,
   mul_one, Measure.real_def, volume_Ioo,
    ENNReal.toReal_ofReal (sub_nonneg.2 ((neg_nonpos.2 pi_pos.le).trans pi_pos.le)),
  sub_neg_eq_add, ← two_mul, s5_ao]
private lemma s5_x {f : ℝ -> ℝ} {b : ℝ} (a : 0 ≤ b) (c : ∀ x, b ≤ x -> f x = 0) :
 (∫ x in Ioi (0 : ℝ), f x) = ∫ x in (0 : ℝ)..b, f x := by
 rw [s5_aI a, ← integral_Icc_eq_integral_Ioc, integral_Icc_eq_integral_Ioo]
 exact setIntegral_eq_of_subset_of_ae_sdiff_eq_zero measurableSet_Ioi.nullMeasurableSet
  Ioo_subset_Ioi_self (ae_of_all _ fun x ⟨hx, hn⟩ => c x (not_lt.1 fun h => hn ⟨hx, h⟩))
private lemma s5_F {f : ℝ -> ℝ} (c : Continuous f) :
 (∫ u in (0 : ℝ)..4, f u) = 2 * ∫ r in (0 : ℝ)..2, r * f (r ^ 2) := by
 have h := s5_aM (a := 0) (b := 2) (f := fun r => ∫ u in (0 : ℝ)..r ^ 2,
  f u) (f' := fun r => 2 * (r * f (r ^ 2))) (fun r _ => ((s5_a8
   (c.intervalIntegrable 0 _) (c.stronglyMeasurableAtFilter _ _) c.continuousAt).comp r
   (hasDerivAt_pow 2 r)).congr_deriv (by dsimp; ring)) ((s5_ac.mul (s5_an.mul
   (c.comp (continuous_pow 2)))).intervalIntegrable 0 2)
 simpa only [s5_aT, zero_pow two_ne_zero,
  intervalIntegral.integral_same, sub_zero, show (2 : ℝ) ^ 2 = 4 by ring] using h.symm
private lemma g4 : ∀ (k : ℕ) {g : ℝ -> ℝ}, Continuous g -> (∀ t, 4 ≤ t -> g t = 0) ->
 (∫ x : E (2 * (k + 1)), g (J x)) =
  (2 * π ^ (k + 1) / k.factorial) * ∫ r in Ioi (0 : ℝ), r ^ (2 * k + 1) * g (r ^ 2)
 | 0, g, _, _ => by
  simp_rw [show ∀ x : E 2, g (J x) = g ((MeasurableEquiv.finTwoArrow x).1 ^ 2 +
   (MeasurableEquiv.finTwoArrow x).2 ^ 2) from fun _ => by simp only [J, sum_univ_two]; rfl]
  rw [(volume_preserving_finTwoArrow ℝ).integral_comp'
   (g := fun q : ℝ × ℝ => g (q.1 ^ 2 + q.2 ^ 2)), ig]
  simp only [zero_add, pow_one, factorial, Nat.cast_one, div_one, mul_zero]
 | k + 1, g, hg, hs => by
  set m := 2 * (k + 1); have h04 : (0 : ℝ) ≤ 4 := by positivity
  have s2 {t : ℝ} (h : 2 ≤ t) : 4 ≤ t ^ 2 := by
   exact (by ring : (4 : ℝ) = 2 ^ 2).trans_le ((sq_le_sq₀ zero_le_two (zero_le_two.trans h)).2 h)
  have l {f : ℝ -> ℝ} (hf : Continuous f) (h0 : ∀ u, 4 ≤ u -> f u = 0) (p : ℕ) :
   (∫ u in (0 : ℝ)..4, u ^ p * f u) = 2 * ∫ r in Ioi (0 : ℝ), r ^ (2 * p + 1) * f (r ^ 2) := by
   rw [s5_F (f := fun u => u ^ p * f u) ((continuous_pow p).mul hf),
    s5_x zero_le_two fun _ hr => by rw [h0 _ (s2 hr), mul_zero]]
   exact s5_ab (2 * ·) (s5_aJ fun _ _ => by rw [← s5_af, ← pow_mul]; ring)
  let e : E (m + 2) ≃ᵐ E m × (ℝ × ℝ) := ((MeasurableEquiv.piCongrLeft (fun _ => ℝ)
   (finSumFinEquiv (m := m) (n := 2))).symm.trans (.sumPiEquivProdPi _)).trans
   ((MeasurableEquiv.refl _).prodCongr .finTwoArrow)
  have d : MeasurePreserving e := ((volume_measurePreserving_piCongrLeft (fun _ => ℝ)
   (finSumFinEquiv (m := m) (n := 2))).symm.trans (volume_measurePreserving_sumPiEquivProdPi
   _)).trans ((MeasurePreserving.id _).prod (volume_preserving_finTwoArrow ℝ))
  let G (p : E m × (ℝ × ℝ)) := g (J p.1 + (p.2.1 ^ 2 + p.2.2 ^ 2))
  have jp (x : E m) : 0 ≤ J x := sum_nonneg fun _ _ => sq_nonneg _
  have v : Integrable G := e7 (hg.comp ((bd.continuous.comp continuous_fst).add
   (((continuous_fst.comp continuous_snd).pow 2).add ((continuous_snd.comp continuous_snd).pow 2))))
   (R := 2) fun p M => hs _ (by
    simp only [Prod.norm_def, norm_eq_abs] at M; rcases le_max_iff.1 M with h | h
    · have N := s2 (h.trans (ak p.1)); rw [a7] at N
      exact N.trans (s5_bc (add_nonneg (sq_nonneg _) (sq_nonneg _)))
    · exact le_add_of_nonneg_of_le (jp p.1) ((le_max_iff.1 h).elim
       (fun h => (sq_abs p.2.1 ▸ s2 h).trans (s5_bc (sq_nonneg _)))
       fun h => (sq_abs p.2.2 ▸ s2 h).trans (le_add_of_nonneg_left (sq_nonneg _))))
  let j (u : ℝ) := ∫ t in (0 : ℝ)..4, g (max u 0 + t)
  have A : Continuous j := continuous_parametric_intervalIntegral_of_continuous'
   (f := fun u t => g (max u 0 + t))
   (hg.comp ((continuous_fst.max s5_ac).add continuous_snd)) 0 4
  have w (u) (hu : 4 ≤ u) : j u = 0 := (s5_aJ fun _ ht => hs _
   ((hu.trans (le_max_left u 0)).trans (s5_bc (uIcc_of_le h04 ▸ ht).1))).trans integral_zero
  change (∫ x : E (m + 2), g (J x)) = _
  simp_rw [show ∀ x, g (J x) = G (e x) from fun _ => s5_ab g
   (by simp only [J, ← finSumFinEquiv.sum_comp, Fintype.sum_sum_type, sum_univ_two]; rfl)]
  rw [d.integral_comp' (g := G), show (volume : Measure (E m × (ℝ × ℝ))) = volume.prod volume
   from rfl, integral_prod _ v]
  simp_rw [show ∀ a, (∫ b, G (a, b)) = π * j (J a) from fun a => by
   rw [ig (g := fun t => g (J a + t)), s5_x zero_le_two fun _ h2 => by
    rw [hs _ (le_add_of_nonneg_of_le (jp a) (s2 h2)), mul_zero], s5_ao 2 π, s5_af,
    ← s5_F (f := fun t => g (J a + t)) (hg.comp (s5_ac.add s5_an))]; simp only
     [j, max_eq_left (jp a)]]
  rw [s5_bd, g4 k A w]; let F (u : ℝ) := ∫ t in u..4, g t; let c : ℝ := ((k + 1 : ℕ) : ℝ)
  have B : c ≠ 0 := Nat.cast_ne_zero.2 k.succ_ne_zero
  have gi (a b : ℝ) := hg.intervalIntegrable (μ := volume) a b
  have H (u) : HasDerivAt F (-g u) u := ((s5_a8 (gi 0 u)
   (hg.stronglyMeasurableAtFilter _ _) hg.continuousAt).const_sub _).congr_of_eventuallyEq
   (s5_al fun x => eq_sub_of_add_eq' (s5_bl (gi 0 x) (gi x 4)))
  have z : IntervalIntegrable (fun u => c * (u ^ k * F u)) volume 0 4 :=
   (s5_ac.mul ((continuous_pow k).mul (s5_aN.2 fun u => (H u).continuousAt))).intervalIntegrable 0 4
  have i2 : IntervalIntegrable (fun u => u ^ (k + 1) * g u) volume 0 4 :=
   ((continuous_pow (k + 1)).mul hg).intervalIntegrable 0 4
  have i := s5_aM (f := fun u => u ^ (k + 1) * F u)
   (f' := fun u => c * (u ^ k * F u) - u ^ (k + 1) * g u) (fun u _ =>
   ((hasDerivAt_pow (k + 1) u).mul (H u)).congr_deriv
    (by simp only [c, Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one]; ring)) (z.sub i2)
  rw [zero_pow k.succ_ne_zero, zero_mul, sub_zero, show F 4 = 0 from intervalIntegral.integral_same,
   mul_zero, intervalIntegral.integral_sub z i2, s5_aT] at i
  have C : c * (∫ u in (0 : ℝ)..4, u ^ k * j u) = ∫ u in (0 : ℝ)..4, u ^ (k + 1) * g u :=
   (s5_ab (c * ·) (s5_aJ (g := fun u => u ^ k * F u) fun u hu => s5_ab (u ^ k * ·)
    (by have a : 0 ≤ u := (uIcc_of_le h04 ▸ hu).1
        simp only [j, max_eq_left a, intervalIntegral.integral_comp_add_left, add_zero, F]
        rw [← s5_bl (gi u 4) (gi 4 (u + 4)), s5_aI (le_add_of_nonneg_left a),
         setIntegral_eq_zero_of_forall_eq_zero fun t ht => hs t ht.1.le, add_zero]))).trans
    (s5_bh i)
  rw [l A w k, l hg hs (k + 1), ← s5_af, s5_ao c 2, s5_af] at C
  rw [show (∫ r in Ioi (0 : ℝ), r ^ (2 * k + 1) * j (r ^ 2)) = c⁻¹ * _ from
   (eq_inv_mul_iff_mul_eq₀ B).2 ((mul_right_injective₀ two_ne_zero) C), Nat.factorial_succ,
   Nat.cast_mul, show ((k + 1 : ℕ) : ℝ) = c from rfl, div_mul_eq_div_div, s5_az _ c]; ring
private lemma k8 : (∫ x : E 8, dj (o x - 1) * (o x)⁻¹ ^ 7) = π ^ 4 / 3 := by
 let g (t : ℝ) := dj (√t - 1) * (√t)⁻¹ ^ 7; have h1 := s5_W 1 64 1 rfl
 have a1 {r : ℝ} (h : 2 ≤ r) : dj (r - 1) = 0 :=
  az (le_abs.2 (inl ((h1.trans_eq (by ring : (1 : ℝ) = 2 - 1)).trans (s5_aH h 1))))
 have b : Continuous g := s5_aN.2 fun t =>
  if h : t < 1 / 2 then (s5_ax (y := 0)).congr (s5_ae (Iio_mem_nhds h)
   fun s (c : s < _) => (s5_av (az (le_abs.2 (inr (((s5_u 1 64 1 4 rfl).trans_eq
    (by ring : (1 / 4 : ℝ) = -(3 / 4 - 1))).trans (neg_le_neg (s5_aH (sqrt_le_iff.2 ⟨s5_Y 3 4 rfl,
      c.le.trans ((s5_u 1 2 9 16 rfl).trans_eq (by ring : (9 / 16 : ℝ) = (3 / 4) ^ 2))⟩) 1))))))
      _).symm)
  else (dh.continuous.continuousAt.comp (continuous_sqrt.continuousAt.sub s5_ax)).mul
   ((continuous_sqrt.continuousAt.inv₀ (sqrt_pos.2 ((s5_V 1 2 rfl).trans_le (not_lt.1 h))).ne').pow
    7)
 refine (g4 3 b fun t l => s5_av (a1 ((sqrt_sq zero_le_two).symm.trans_le
  (sqrt_le_sqrt ((by ring : (2 : ℝ) ^ 2 = 4).trans_le l)))) _).trans ?_
 rw [setIntegral_congr_fun measurableSet_Ioi fun r (d : 0 < r) => show r ^ 7 * g (r ^ 2) = dj (r -
  1) by
   simp only [g, inv_pow, sqrt_sq d.le]; rw [s5_aA, s5_aG (s5_au 7 d.ne'), mul_one],
  s5_x zero_le_two fun _ => a1, intervalIntegral.integral_comp_sub_right dj 1, zero_sub,
  show (2 : ℝ) - 1 = 1 by ring, s5_aI ((neg_nonpos.2 zero_le_one).trans zero_le_one),
  s5_bi (s := Ioc (-1) 1) fun _ c => az (le_abs.2 ((not_and_or.1 c).symm.imp
   (fun h => h1.trans (not_le.1 h).le) fun h => h1.trans (le_neg.2 (not_lt.1 h)))),
  jv, show factorial 3 = 6 from rfl, Nat.cast_ofNat]; ring
private lemma ei {m : ℕ} (R : E (m + 1) →ₗ[ℝ] E (m + 1)) (b : ∀ y, o (R y) = o y) :
 V R (cp m) = LinearMap.det R • cp m := by
 let c := R.toContinuousLinearMap
 ext y w; rw [al, show fderiv ℝ (⇑R) y = c from c.hasFDerivAt.fderiv]
 simp only [cp, c, coe_toContinuousLinearMap', s5_i, s5_S, b, smul_eq_mul,
  bg]; change _ * (of _).det = _ * (_ * (of _).det)
 have a : ∀ u : E (m + 1), ∀ s, R u s = ∑ r, u r * R (single r 1) s := fun u s => by
  conv_lhs => rw [pi_eq_sum_univ' u]
  simp only [map_sum, map_smul, Finset.sum_apply, s5_i, smul_eq_mul]
 have d : of (cons (R y) fun i => R (w i)) = of (cons y w) * (toMatrix (basisFun ℝ (Fin (m + 1)))
  (basisFun ℝ (Fin (m + 1))) R)ᵀ := s5_aw (cases (fun s => by
    simpa only [of_apply, cons_zero, LinearMap.toMatrix_eq_toMatrix', mul_apply, transpose_apply,
     toMatrix'_apply] using a y s)
   fun i s => by simpa only [of_apply, cons_succ, LinearMap.toMatrix_eq_toMatrix', mul_apply,
    transpose_apply, toMatrix'_apply] using a (w i) s)
 have e : (of (cons (R y) fun i => R (w i))).det = (of (cons y w)).det * LinearMap.det R := by
  rw [d, det_mul, s5_aS, det_toMatrix]
 rw [e]; ring
private lemma jq {n : ℕ} (α : ip n n) (v : Fin n -> E n) :
 α v = (of v).det * α (fun i => single i 1) := by
 let e (i : Fin n) : E n := single i 1
 rw [show α v = α.toAlternatingMap v from rfl, iq α.toAlternatingMap v, ← s5_aS, det_apply',
  sum_mul, ← sum_subset (Finset.subset_univ (Finset.univ.map ⟨fun a : Perm (Fin n) => (⇑a : Fin n →
  Fin n), fun _ _ h => Equiv.ext (s5_aj h)⟩)), sum_map]
 · refine s5_ak rfl fun a _ => ?_; change (∏ j, v j (a j)) * α.toAlternatingMap (e ∘ a) = _
   rw [α.toAlternatingMap.map_perm, Units.smul_def, zsmul_eq_mul]; simp only [transpose_apply,
    of_apply]; change _ * (_ * α e) = _; ring
 · intro f _ hf; by_cases b : Injective f
   · exact (hf (mem_map.2 ⟨ofBijective f ⟨b, s5_a5 b⟩, mem_univ _, rfl⟩)).elim
   · obtain ⟨i, j, c, d⟩ := by simpa only [Injective, not_forall, Classical.not_imp] using b
     rw [show (fun r => single (f r) (1 : ℝ)) = e ∘ f from rfl, α.toAlternatingMap.map_eq_zero_of_eq
      (e ∘ f) (s5_ab e c) d, mul_zero]
private lemma s5_L {m q : ℕ} (α : Y m 1) (β : Y m q) (x : E m) (v : Fin (1 + q) -> E m) :
 Z α β x v = ∑ j : Fin (q + 1), (-1) ^ j.1 * α x (fun _ => v (j.cast (s5_aL q 1))) *
  β x (fun r => v ((j.succAbove r).cast (s5_aL q 1))) := by
 let t : Fin (1 + q) ≃ Fin (q + 1) := finCongr (s5_aL 1 q); let u := v ∘ t.symm
 have l := (ic (n := q) 0 (fun a b => α x (fun _ => a) * β x b) u).symm
 simp only [val_zero, pow_zero, one_mul, Fin.succAbove_zero, show ∀ j : Fin (q + 1),
  (∑ e : Perm (Fin q), ((sign e : ℤ) : ℝ) * (α x (fun _ => u j) * β x (j.removeNth u ∘ e))) =
  q.factorial * (α x (fun _ => u j) * β x (j.removeNth u)) from fun j => by
   simp_rw [s5_aA _ (α x _), s5_w (β x)]
   simp only [sum_const, card_univ, card_perm, card_fin, nsmul_eq_mul]; ring] at l
 simp_rw [s5_aA _ (q.factorial : ℝ), ← s5_ai] at l
 rw [ax, Nat.factorial_one, one_mul]; refine (s5_ab (_ * ·) ((sum_equiv (permCongr t) _ _
  fun e => by rw [sign_permCongr]; exact s5_ab (_ * ·) (congrArg₂ (· * ·)
   (s5_ab (α x) (funext fun i => s5_ab (v ∘ e) (Fin.ext (Fin.val_eq_zero i))))
   (s5_ab (β x) (funext fun r => s5_ab (v ∘ e) (Fin.ext (by dsimp [t, natAdd]; omega)))))).trans
  l)).trans ?_
 rw [inv_mul_cancel_left₀ (Nat.cast_ne_zero.2 q.factorial_ne_zero)]
 exact s5_ak rfl fun _ _ => (s5_af _ _ _).symm
private lemma jn {U : E 8 →ₗ[ℝ] E 8} (f : ∀ x y, (∑ i, U x i * U y i) = ∑ i, x i * y i)
 (s : U.det = 1) (g : Y 8 7) (x : E 8) :
 (∑ i, U x i / o (U x) * ck g (U x) i) = ∑ i, x i / o x * ck (V U g) x i := by
 rw [show o (U x) = o x from s5_ab sqrt (by simpa only [J, sq] using f x x)]
 let c (j : Fin 8) : E 8 := single j 1
 let d (u : E 8) : Y 8 1 := fun _ => j4 (ofSubsingleton ℝ _ ℝ 0 (∑ k, u k • .proj k))
 have h (u) (a : ip 8 7) : Z (d u) (fun _ => a) 0 c = ∑ i, u i * ((-1) ^ i.1 * a (i.removeNth c)) :=
  (s5_L (d u) (fun _ => a) 0 c).trans (s5_ak rfl fun i _ => by
   have m : d u 0 (fun _ => c i) = u i := by
    change (∑ k : Fin 8, u k * c i k) = u i; simp only [single_apply, mul_ite, mul_one, mul_zero,
     sum_ite_eq', s5_ay, ↓reduceIte, c]
   change (-1) ^ i.1 * d u 0 (fun _ => c i) * a (i.removeNth c) = _; rw [m]; ring)
 have L : Z (d ((o x)⁻¹ • U x)) (fun _ => g (U x)) 0 (U ∘ c) =
  Z (d ((o x)⁻¹ • x)) (fun _ => V U g x) 0 c := by
  have l : fderiv ℝ (⇑U) x = U.toContinuousLinearMap := U.toContinuousLinearMap.hasFDerivAt.fderiv
  simp only [ax, comp_apply, al, l]
  exact s5_ab (_ * ·) (s5_ak rfl fun (e : Perm (Fin (1 + 7))) _ =>
   s5_ab (_ * ·) (s5_ab (· * _) (by
    change (∑ k : Fin 8, ((o x)⁻¹ • U x) k * U (c (e 0)) k) =
     ∑ k : Fin 8, ((o x)⁻¹ • x) k * c (e 0) k
    simp only [s5_i, smul_eq_mul, s5_af, ← s5_ai]; exact s5_ab _ (f x _))))
 have hβ (β : ip 8 (1 + 7)) : β c = β (⇑U ∘ c) := by
  have n := (jq (j3 (finCongr rfl : Fin (1 + 7) ≃ Fin 8) β) (⇑U ∘ c)).trans (by
   rw [show of (⇑U ∘ c) = (toMatrix (basisFun ℝ _) (basisFun ℝ _) U)ᵀ from rfl, s5_aS, det_toMatrix,
    s, one_mul])
  rw [dq, dq] at n
  exact (s5_ab β (funext fun _ => rfl)).trans (n.symm.trans (s5_ab β (funext fun _ => rfl)))
 have b := (hβ (Z (d ((o x)⁻¹ • U x)) (fun _ => g (U x)) 0)).trans L
 rw [h, h] at b; simpa only [ck, c, s5_i, smul_eq_mul, div_eq_inv_mul] using b
private lemma lq {u v : E 4} (a : u 0 = v 0) (b : u 1 = v 1) (c : u 2 = v 2) (d : u 3 = v 3) :
 u = v := funext fun i => by rcases s5_n i with rfl | rfl | rfl | rfl; exacts [a, b, c, d]
private def br (a : E 4) : s5_bp := ⟨⟨an a, fun _ _ => by refine lq ?_ ?_ ?_ ?_ <;>
 (dsimp [an]; ring)⟩, fun _ _ => by refine lq ?_ ?_ ?_ ?_ <;> (dsimp [an]; ring)⟩
private def ir (a : E 4) : s5_bp := ⟨⟨(an · a), fun _ _ => by refine lq ?_ ?_ ?_ ?_ <;>
 (dsimp [an]; ring)⟩, fun _ _ => by refine lq ?_ ?_ ?_ ?_ <;>
  (simp only [an, s5_i, smul_eq_mul, RingHom.id_apply, Fin.isValue, cons_val_zero, cons_val_one,
    cons_val]; ring)⟩
private lemma s5_a {α} (p q r s : α) : ![p, q, r, s] 2 = r := rfl
private lemma s5_b {α} (p q r s : α) : ![p, q, r, s] 3 = s := rfl
private lemma s5_c (p q r s t : ℝ) : (![p, q, r, s, t] : E 5) 2 = r := rfl
private lemma s5_d (p q r s t : ℝ) : (![p, q, r, s, t] : E 5) 3 = s := rfl
private lemma s5_e (p q r s t : ℝ) : (![p, q, r, s, t] : E 5) 4 = t := rfl
private lemma s5_z (a : E 4) : an a (single 0 1) = a := by
 rw [show (single 0 1 : E 4) = ![1, 0, 0, 0] from lq rfl rfl rfl rfl]
 refine lq ?_ ?_ ?_ ?_ <;> (dsimp [an, s5_a, s5_b]; ring)
private lemma s5_A (p q r : E 4) : an (an p q) r = an p (an q r) := by
 refine lq ?_ ?_ ?_ ?_ <;> (dsimp [an, s5_a, s5_b]; ring)
private lemma s5_B (p q : E 4) : au (an p q) = an (au q) (au p) := by
 refine lq ?_ ?_ ?_ ?_ <;> (dsimp [an, au, s5_a, s5_b]; ring)
private lemma jb (a : E 4) : (br a).det = J a ^ 2 ∧ (ir a).det = J a ^ 2 := by
 have hL (b : E 4) : (br b).det = J b ^ 2 := by
  let M : s5_bo := !![b 0, -b 1, -b 2, -b 3; b 1, b 0, -b 3, b 2;
   b 2, b 3, b 0, -b 1; b 3, -b 2, b 1, b 0]
  have sa (j : Fin 4) (k : Fin 3) : j.succAbove k =
   ![(![1, 2, 3] : Fin 3 -> Fin 4), ![0, 2, 3], ![0, 1, 3], ![0, 1, 2]] j k := by
   rcases s5_n j with rfl | rfl | rfl | rfl <;> rcases s5_3 k with rfl | rfl | rfl <;> rfl
  rw [← det_toMatrix', show (br b).toMatrix' = M from s5_aw fun i j => by
   change an b (single j 1) i = M i j
   rcases s5_n i with rfl | rfl | rfl | rfl <;> rcases s5_n j with rfl | rfl | rfl | rfl <;>
    (dsimp [M, an, of_apply, s5_a, s5_b]
     simp only [single_apply, Fin.isValue, Fin.reduceEq, ↓reduceIte]; ring),
   det_succ_row_zero, s5_at, J, s5_at]
  simp only [M, Matrix.det_fin_three, submatrix_apply, of_apply, sa, Fin.isValue,
   Fin.succ_zero_eq_one, Fin.succ_one_eq_two, show (2 : Fin 3).succ = 3 from rfl, cons_val_zero,
   cons_val_one, show ∀ p q r : Fin 4, ![p, q, r] 2 = r from fun _ _ _ => rfl, s5_a, s5_b]
  dsimp; ring
 let f : s5_bp := ⟨⟨au, fun _ _ => lq rfl (neg_add _ _) (neg_add _ _) (neg_add _ _)⟩,
  fun r _ => lq rfl (mul_neg r _).symm (mul_neg r _).symm (mul_neg r _).symm⟩
 have cI (x) : au (au x) = x := lq rfl (neg_neg _) (neg_neg _) (neg_neg _); refine ⟨hL a, ?_⟩
 rw [show ir a = f.comp ((br (au a)).comp f) from LinearMap.ext fun x => by
   change an x a = au (an (au a) (au x)); rw [← s5_B, cI],
  LinearMap.det_comp, LinearMap.det_comp, s5_aA, ← LinearMap.det_comp,
  show f.comp f = LinearMap.id from LinearMap.ext cI, LinearMap.det_id, mul_one, hL, gn]
private def md (a b : E 4) : E 8 := fun k => if h : k.1 < 4 then a ⟨k.1, h⟩ else b ⟨k.1 - 4, by
 omega⟩
private lemma jj (a b : E 4) : O (md a b) = a := funext fun i => dif_pos i.2
private lemma jh (a b : E 4) : K (md a b) = b := lq rfl rfl rfl rfl
private lemma bu (q : E 8) : J (O q) + J (K q) = J q := by
 simp only [J, O, s5_at, Fin.isValue, Fin.reduceCastAdd, K, Fin.natAdd_eq_addNat, Fin.reduceAddNat,
  sum_univ_eight]; ring
private def s5_8 (A B C D : s5_bp) : E 8 →ₗ[ℝ] E 8 :=
 ⟨⟨fun w => md (A (O w) + B (K w)) (C (O w) + D (K w)), fun u v => funext fun k => by
  by_cases d : k.1 < 4 <;> simp only [md, d, ↓reduceDIte, show O (u + v) = O u + O v from rfl,
   show K (u + v) = K u + K v from rfl, map_add, s5_U] <;> ring⟩, fun c u => funext fun k =>
  by by_cases d : k.1 < 4 <;> simp only [md, d, ↓reduceDIte, show O (c • u) = c • O u from rfl,
   show K (c • u) = c • K u from rfl, map_smul, s5_U, s5_i, smul_eq_mul, RingHom.id_apply] <;> ring⟩
private lemma lz (A B C D : s5_bp) :
 (s5_8 A B C D).det = (fromBlocks A.toMatrix' B.toMatrix' C.toMatrix' D.toMatrix').det := by
 have e (j) : O (single (castAdd 4 j) 1 : E 8) = single j 1 :=
  funext fun _ => by simp only [O, single_apply, (castAdd_injective 4 4).eq_iff]
 have c (j : Fin 4) : O (single (natAdd 4 j) 1 : E 8) = 0 :=
  funext fun _ => s5_ap (ne_of_val_ne (by dsimp [natAdd]; omega)) _
 have f (j : Fin 4) : K (single (castAdd 4 j) 1 : E 8) = 0 :=
  funext fun _ => s5_ap (ne_of_val_ne (by dsimp [natAdd]; omega)) _
 have d (j) : K (single (natAdd 4 j) 1 : E 8) = single j 1 :=
  funext fun _ => by simp only [K, single_apply, (natAdd_injective 4 4).eq_iff]
 rw [← det_toMatrix', ← det_reindex_self (finSumFinEquiv (m := 4) (n := 4)).symm]
 refine s5_ab det (s5_aw fun a b => ?_); rcases a with i | i <;> rcases b with j | j <;>
  simp only [reindex_apply, symm_symm, submatrix_apply, s5_a9, s5_aW, toMatrix'_apply,
   fromBlocks_apply₁₁, fromBlocks_apply₁₂,
   fromBlocks_apply₂₁, fromBlocks_apply₂₂, s5_8, LinearMap.coe_mk, AddHom.coe_mk, e, c, f, d,
   map_zero, add_zero, zero_add, show ∀ x y, md x y (castAdd 4 i) = x i from fun x y =>
    s5_aj (jj x y) i, show ∀ x y, md x y (natAdd 4 i) = y i from fun x y => s5_aj (jh x y) i]
private def d5 (u v : E 8) : E 4 := an (au (O u)) (O v) + an (au (K u)) (K v)
private lemma gv (u v : E 8) : d5 u v 0 = ∑ i : Fin 8, u i * v i := by
 simp only [d5, an, au, O, K, s5_U, sum_univ_eight]; dsimp [castAdd, natAdd, s5_a, s5_b]; ring
private def s5_f : s5_bp := LinearMap.pi ![.proj 0, -.proj 1, -.proj 2, -.proj 3]
private def s5_O : E 8 →ₗ[ℝ] E 4 := LinearMap.pi fun i => .proj (castAdd 4 i)
private def s5_K : E 8 →ₗ[ℝ] E 4 := LinearMap.pi fun i => .proj (natAdd 4 i)
private noncomputable def lr (k : Fin 3) (w : E 8) : E 8 →L[ℝ] ℝ :=
 ((LinearMap.proj k.succ).comp ((ir (O w)).comp (s5_f.comp s5_O) +
  (ir (K w)).comp (s5_f.comp s5_K))).toContinuousLinearMap
private lemma s5_v (k : Fin 3) (w q : E 8) : lr k w q = d5 q w k.succ := by
 have e (x : E 4) : s5_f x = au x := lq rfl rfl rfl rfl
 simp only [lr, coe_toContinuousLinearMap', s5_aZ, LinearMap.add_apply, LinearMap.proj_apply,
  show s5_O q = O q from rfl, show s5_K q = K q from rfl, e]; rfl
private noncomputable def bc (k : Fin 3) : Y 8 1 := fun q => j4 (ofSubsingleton ℝ _ _ 0
 ((J q)⁻¹ • (LinearMap.proj k.succ).comp ((br (au (O q))).comp s5_O + (br (au (K q))).comp s5_K)))
private lemma s5_g (k : Fin 3) (q : E 8) (v : Fin 1 -> E 8) :
 bc k q v = (J q)⁻¹ * d5 q (v 0) k.succ := rfl
private lemma b5 (k : Fin 3) : s5_bm (bc k) {q | q ≠ 0} := ah.2 fun v =>
 ((bd.contDiffOn.inv fun _ h => (av h).ne').mul
  (lr k (v 0)).contDiff.contDiffOn).congr fun q _ => (s5_ab _ (s5_v k (v 0) q)).symm
private noncomputable def bx : Y 8 3 := fun q => (1 / (4 * π ^ 2) : ℝ) • ((∑ k : Fin 3, Z (bc k) (W
 (bc k)) q) + (4 : ℝ) • Z (bc 0) (Z (bc 1) (bc 2)) q)
private lemma g5 : s5_bm bx {q | q ≠ 0} := ah.2 fun v =>
 ((s5_ag (c := 1 / (4 * π ^ 2))).mul ((s5_aK (s := Finset.univ) fun k _ =>
  ah.1 (b3 (b5 k) (cx s5_ah (b5 k))) v).add ((s5_ag (c := (4 : ℝ))).mul
  (ah.1 (b3 (b5 0) (b3 (b5 1) (b5 2))) v)))).congr fun _ _ => by
  simp only [bx, s5_S, s5_X, ContinuousAlternatingMap.sum_apply, smul_eq_mul]
private def fn (L : s5_bp) : E 5 →ₗ[ℝ] E 5 := ⟨⟨fun y : E 5 => snoc (L fun i => y i.castSucc) (y 4),
  fun a b => funext (lastCases (by simp only [s5_U, snoc_last]) fun i => by
   simp only [s5_U, snoc_castSucc]; exact s5_aj (L.map_add _ _) i)⟩,
  fun c a => funext (lastCases (by
   simp only [s5_i, snoc_last, smul_eq_mul, RingHom.id_apply]) fun i => by
   simp only [s5_i, snoc_castSucc, RingHom.id_apply]; exact s5_aj (L.map_smul c _) i)⟩
private lemma m5 (L : s5_bp) : LinearMap.det (fn L) = LinearMap.det L := by
 rw [← det_toMatrix', Matrix.det_succ_row _ 4, s5_aU (4 : Fin 5) (s5_ay _) fun j _ hj => by
    rcases s5_5 j with rfl | rfl | rfl | rfl | rfl <;>
     [exact s5_av (mul_zero _) _; exact s5_av (mul_zero _) _;
      exact s5_av (mul_zero _) _; exact s5_av (mul_zero _) _;
      exact (hj rfl).elim],
  show (fn L).toMatrix'.submatrix (succAbove 4) (succAbove 4) = L.toMatrix' from s5_aw fun i j => by
    simp only [submatrix_apply, show (4 : Fin 5) = last 4 from rfl, Fin.succAbove_last,
     toMatrix'_apply, fn, LinearMap.coe_mk, AddHom.coe_mk, snoc_castSucc]
    exact s5_aj (s5_ab L (funext fun k => by
     rcases s5_n j with rfl | rfl | rfl | rfl <;> rcases s5_n k with rfl | rfl | rfl | rfl <;> rfl))
     i, det_toMatrix', show (fn L).toMatrix' 4 4 = 1 from rfl,
  show (4 : Fin 5).1 = 4 from rfl]; ring
private lemma l8 {m p q : ℕ} (α : Y m p) (β : Y m q) (x : E m) (v : Fin (p + q) → E m) (L : ∀ w :
 Fin q → Fin (p + q), (∃ j, (w j).1 < p) → β x (v ∘ w) = 0) :
 Z α β x v = α x (fun i => v (castAdd q i)) * β x (fun j => v (natAdd p j)) := by
 let F := finSumFinEquiv (m := p) (n := q)
 let c : Perm (Fin p) × Perm (Fin q) ↪ Perm (Fin (p + q)) :=
  ⟨fun r => F.permCongr (r.1.sumCongr r.2), fun r s h => by
   have H := F.permCongr.injective h
   exact Prod.ext (Equiv.ext fun i => Sum.inl.inj (Equiv.congr_fun H (.inl i)))
    (Equiv.ext fun j => Sum.inr.inj (Equiv.congr_fun H (.inr j)))⟩
 rw [ax, ← sum_subset (Finset.subset_univ (Finset.univ.map c)), sum_map]
 · have G (r : Perm (Fin p) × Perm (Fin q)) : ((sign (c r) : ℤ) : ℝ) *
    (α x (fun i => v (c r (castAdd q i))) * β x (fun j => v (c r (natAdd p j)))) =
    α x (fun i => v (castAdd q i)) * β x (fun j => v (natAdd p j)) := by
    have z : (fun i => v (c r (castAdd q i))) = (v ∘ castAdd q) ∘ r.1 := funext fun i =>
     s5_ab v (by change F ((r.1.sumCongr r.2) (F.symm (F (.inl i)))) = _; rw [s5_aO]; rfl)
    have H : (fun j => v (c r (natAdd p j))) = (v ∘ natAdd p) ∘ r.2 := funext fun j =>
     s5_ab v (by change F ((r.1.sumCongr r.2) (F.symm (F (.inr j)))) = _; rw [s5_aO]; rfl)
    rw [z, H,
     show sign (c r) = r.1.sign * r.2.sign from (sign_permCongr F _).trans (sign_sumCongr r.1 r.2),
     val_mul, Int.cast_mul, mul_mul_mul_comm, s5_w (α x), s5_w (β x)]; rfl
   simp only [G, sum_const, card_univ, card_prod, card_perm, card_fin, nsmul_eq_mul, Nat.cast_mul,
    inv_mul_cancel_left₀ (mul_ne_zero ((Nat.cast_ne_zero (R := ℝ)).2 p.factorial_ne_zero)
     ((Nat.cast_ne_zero (R := ℝ)).2 q.factorial_ne_zero))]
 · intro d _ hs; by_cases f : ∀ j : Fin q, p ≤ (d (natAdd p j)).1
   · refine (hs (mem_map.2 ?_)).elim
     let g (j : Fin q) : Fin q := ⟨(d (natAdd p j)).1 - p, by have := f j; omega⟩
     have e : Injective g := fun a b h => natAdd_injective q p (d.injective (Fin.ext (by
       have : (d (natAdd p a)).1 - p = (d (natAdd p b)).1 - p := s5_ab Fin.val h
       have := f a; have := f b; omega)))
     let y (i : Fin p) : Fin p := ⟨(d (castAdd q i)).1, by_contra fun N => by
      obtain ⟨j, M⟩ := s5_a5 e ⟨(d (castAdd q i)).1 - p, by omega⟩
      have t : d (natAdd p j) = d (castAdd q i) := Fin.ext (by
       have : (d (natAdd p j)).1 - p = (d (castAdd q i)).1 - p := s5_ab Fin.val M; have := f j;
        omega)
      have := s5_ab Fin.val (d.injective t); dsimp only [Fin.val_natAdd,
       Fin.val_castAdd] at this; omega⟩
     have l : Injective y := fun a b h => castAdd_injective p q (d.injective (Fin.ext (s5_ab (fun
      z : Fin p => z.1) h)))
     refine ⟨(ofBijective y ⟨l, s5_a5 l⟩, ofBijective g ⟨e, s5_a5 e⟩), s5_ay _,
       Equiv.ext fun k => ?_⟩
     obtain ⟨i | j, rfl⟩ := F.surjective k
     · exact (s5_ab F (by simp only [trans_apply, s5_aO]; rfl : _ = .inl (y i))).trans (Fin.ext rfl)
     · exact (s5_ab F (by simp only [trans_apply, s5_aO]; rfl : _ = .inr (g j))).trans
        (Fin.ext (by dsimp only [F, g]; rw [s5_aW, Fin.val_natAdd]; exact Nat.add_sub_of_le (f j)))
   · rw [show (fun r => v (d (natAdd p r))) = v ∘ (d ∘ natAdd p) from rfl,
      L (d ∘ natAdd p) (by_contra fun h => f fun j => not_lt.1 fun z => h ⟨j, z⟩), mul_zero,
       mul_zero]
private lemma s5_G {m : ℕ} {q : E m} (h : q ≠ 0) :
 0 < o q ∧ J ((o q)⁻¹ • q) = 1 ∧ (o q)⁻¹ • q ≠ 0 ∧ o ((o q)⁻¹ • q) = 1 := by
 have r := a8 h
 have s : J ((o q)⁻¹ • q) = 1 := by rw [bi, inv_pow, ← a7, inv_mul_cancel₀ (s5_au 2 r.ne')]
 exact ⟨r, s, smul_ne_zero (inv_ne_zero r.ne') h, by rw [o, s, sqrt_one]⟩
private lemma s5_y (R : E 5 →ₗ[ℝ] E 5) (h : ∀ y, o (R y) = o y) (d : R.det = 1) :
 V R.toContinuousLinearMap omega4 = omega4 := by
 have t := ei R h; rw [d, one_smul] at t
 ext y w; exact s5_ab ((3 / (8 * π ^ 2) : ℝ) * ·) (s5_ab (· w) (s5_aj t y))
private lemma s5_j {g s : ℝ} (l : g ^ 2 + s ^ 2 = 1) :
 (fromBlocks (g • (1 : s5_bo)) ((-s) • (1 : s5_bo)) (s • 1) (g • 1)).det = 1 := by
 let I : s5_bo := 1
 have ds (r : ℝ) : (r • I).det = r ^ 4 := by rw [Matrix.det_smul, card_fin, det_one, mul_one]
 by_cases h : g = 0
 · have hs : s ≠ 0 := fun e => zero_ne_one' ℝ (by rw [← l, h, e]; ring)
   have e : fromBlocks I (s⁻¹ • I) 0 I * fromBlocks 0 ((-s) • I) (s • I) 0 *
    fromBlocks I (s • I) 0 I = fromBlocks I 0 (s • I) ((s ^ 2) • I) := by
    simp only [I, fromBlocks_multiply, Matrix.mul_smul, Matrix.mul_zero, Matrix.mul_one, smul_zero,
     add_zero, zero_add, smul_smul]
    rw [s5_aG hs, one_smul, mul_one, ← add_smul, add_neg_cancel, zero_smul, ← sq]
   have p := s5_ab det e
   rw [det_mul, det_mul, s5_a3, s5_a3, s5_a4, ds, show I = 1 from rfl, det_one, one_mul, mul_one,
    one_mul,
    show s ^ 2 = 1 by rw [← l, h]; ring, one_pow, mul_one] at p; rwa [h, zero_smul]
 · have e : fromBlocks (g • I) ((-s) • I) (s • I) (g • I) * fromBlocks I ((g⁻¹ * s) • I) 0 I =
    fromBlocks (g • I) 0 (s • I) ((g + s * (g⁻¹ * s)) • I) := by
    simp only [I, fromBlocks_multiply, Matrix.mul_smul, Matrix.mul_zero, Matrix.mul_one, add_zero,
     smul_smul, ← add_smul]
    rw [show g⁻¹ * s * g + -s = 0 by rw [mul_right_comm, inv_mul_cancel₀ h]; ring, zero_smul,
     show g⁻¹ * s * s + g = g + s * (g⁻¹ * s) by ring]
   have p := s5_ab det e
   rwa [det_mul, s5_a3, show I = 1 from rfl, det_one, one_mul, mul_one,
    s5_a4, ds, ds, ← mul_pow, show g * (g + s * (g⁻¹ * s)) = 1 by
     rw [mul_add, s5_aA g s, ← s5_af g, s5_aG h]; linear_combination l,
    one_pow] at p
private def s5_C (c a : ℝ) : E 5 →ₗ[ℝ] E 5 :=
 .pi ![c • .proj 0 + a • .proj 4, .proj 1, .proj 2, .proj 3, -a • .proj 0 + c • .proj 4]
private def s5_4 : Fin 2 ⊕ Fin 3 ≃ Fin 5 :=
 ⟨Sum.elim ![0, 4] ![1, 2, 3], ![.inl 0, .inr 0, .inr 1, .inr 2, .inl 1],
  fun x => by rcases x with i | i; · rcases s5_2 i with rfl | rfl <;> rfl
              · rcases s5_3 i with rfl | rfl | rfl <;> rfl,
  fun x => by rcases s5_5 x with rfl | rfl | rfl | rfl | rfl <;> rfl⟩
private lemma s5_l {c a : ℝ} (h : c ^ 2 + a ^ 2 = 1) : (s5_C c a).det = 1 := by
 rw [← det_toMatrix', ← det_reindex_self s5_4.symm,
  show (s5_C c a).toMatrix'.reindex s5_4.symm s5_4.symm =
   fromBlocks !![c, a; -a, c] (0 : Matrix (Fin 2) (Fin 3) ℝ) 0 1 from s5_aw fun i j => by
   rcases i with i | i <;> rcases j with j | j
   · rcases s5_2 i with rfl | rfl <;> rcases s5_2 j with rfl | rfl <;>
      (dsimp [s5_C, toMatrix'_apply, s5_4]; simp only [single_apply, Fin.isValue, Fin.reduceEq,
       ↓reduceIte]; ring)
   · rcases s5_2 i with rfl | rfl <;> rcases s5_3 j with rfl | rfl | rfl <;>
      (dsimp [s5_C, toMatrix'_apply, s5_4]; simp only [single_apply, Fin.isValue, Fin.reduceEq,
       ↓reduceIte]; ring)
   · rcases s5_3 i with rfl | rfl | rfl <;> rcases s5_2 j with rfl | rfl <;> rfl
   · rcases s5_3 i with rfl | rfl | rfl <;> rcases s5_3 j with rfl | rfl | rfl <;> rfl,
  s5_a4, Matrix.det_fin_two, det_one]; dsimp; linear_combination h
private lemma s5_qb (g s : ℝ) (l : g ^ 2 + s ^ 2 = 1) :
 (∀ u a b : E 4, J u = 1 -> an (au (an u a)) (an u b) = an (au a) b) ∧
 (∀ a b c d : E 4, an (au (g • a - s • b)) (g • c - s • d) +
  an (au (s • a + g • b)) (s • c + g • d) = an (au a) c + an (au b) d) ∧
 (∀ a b : E 4, (2 : ℝ) • an (g • a - s • b) (au (s • a + g • b)) =
  ((g ^ 2 - s ^ 2) * (2 * an a (au b) 0) + 2 * g * s * (J a - J b)) • single 0 1 +
   ![0, 2 * an a (au b) 1, 2 * an a (au b) 2, 2 * an a (au b) 3]) := by
 have cA (x y) : au (x + y) = au x + au y := lq rfl (neg_add _ _) (neg_add _ _) (neg_add _ _)
 have cS (r : ℝ) (x) : au (r • x) = r • au x :=
  lq rfl (mul_neg r _).symm (mul_neg r _).symm (mul_neg r _).symm
 have cI (x) : au (au x) = x := lq rfl (neg_neg _) (neg_neg _) (neg_neg _)
 have mA (x y z) : an x (y + z) = an x y + an x z := (br x).map_add y z
 have aM (x y z) : an (x + y) z = an x z + an y z := (ir z).map_add x y
 have sM (r : ℝ) (x y) : an (r • x) y = r • an x y := (ir y).map_smul r x
 have mS (r : ℝ) (x y) : an x (r • y) = r • an x y := (br x).map_smul r y
 have n1 (x : E 4) : -x = (-1 : ℝ) • x := (neg_one_smul ℝ x).symm
 have nJ (x : E 4) : an x (au x) = J x • single 0 1 := funext fun i => by
  rcases s5_n i with rfl | rfl | rfl | rfl <;>
   (simp only [J, s5_at, s5_i, single_apply, smul_eq_mul];
    dsimp [an, au, s5_a, s5_b]; ring)
 refine ⟨fun u a b hu => ?_, fun a b c d => ?_, fun a b => ?_⟩
 · have t := nJ (au u); rw [cI, gn, hu, one_smul] at t; rw [s5_B, s5_A, ← s5_A (au u), t]
   refine lq ?_ ?_ ?_ ?_ <;>
    (dsimp [an, s5_a, s5_b]; simp only [single_apply, Fin.isValue, Fin.reduceEq, ↓reduceIte]; ring)
 · simp only [s5_a2, n1, cA, cS, aM, mA, sM, mS]; ext i
   simp only [s5_U, s5_i, smul_eq_mul]; linear_combination (an (au a) c i + an (au b) d i) * l
 · have sy : an b (au a) = au (an a (au b)) := by rw [s5_B, cI]
   simp only [s5_a2, n1, cA, cS, aM, mA, sM, mS, nJ, sy]; set w := an a (au b); ext i
   rcases s5_n i with rfl | rfl | rfl | rfl <;>
    (simp only [s5_U, s5_i, smul_eq_mul, single_apply]; dsimp [au, s5_a, s5_b]) <;>
    [ring; linear_combination 2 * w 1 * l; linear_combination 2 * w 2 * l;
     linear_combination 2 * w 3 * l]
private lemma exists_sp2_trans (q : E 8) (hq : J q = 1) : ∃ (U : E 8 →ₗ[ℝ] E 8) (R : E 5 →ₗ[ℝ] E 5),
 U (single 0 1) = q ∧ (∀ x y, d5 (U x) (U y) = d5 x y) ∧ LinearMap.det U = 1 ∧
  (∀ y, o (R y) = o y) ∧ LinearMap.det R = 1 ∧ ∀ x, qHopf (U x) = R (qHopf x) := by
 let g := o (O q); let s := o (K q); have l : g ^ 2 + s ^ 2 = 1 := by rw [a7, a7, bu, hq]
 obtain ⟨qU, qB, qH⟩ := s5_qb g s l
 have I (z : E 4) : ∃ u, J u = 1 ∧ o z • u = z := if hz : z = 0 then
  ⟨single 0 1, by
   simp only [J, s5_at, single_apply, Fin.isValue, Fin.reduceEq, ↓reduceIte]; ring,
   by rw [hz, a4, zero_smul]⟩ else ⟨_, (s5_G hz).2.1, s5_aQ (a8 hz).ne' z⟩
 obtain ⟨N, B, h3⟩ := I (O q); obtain ⟨P, D, h5⟩ := I (K q); let i4 : s5_bp := LinearMap.id
 let f := s5_8 (g • i4) ((-s) • i4) (s • i4) (g • i4)
 have fO (w) : O (f w) = g • O w - s • K w := (jj _ _).trans (by
  simp only [i4, LinearMap.smul_apply, LinearMap.id_apply, neg_smul]; rfl)
 have fK (w) : K (f w) = s • O w + g • K w := jh _ _; let U := (s5_8 (br N) 0 0 (br P)).comp f
 have S : U (single 0 1) = q := by
  change md (br N (O (f _)) + 0) (0 + br P (K (f _))) = q; rw [add_zero, zero_add]
  rw [fO, fK, show O (single 0 1) = single 0 1 from lq rfl rfl rfl rfl,
   show K (single 0 1) = 0 from lq rfl rfl rfl rfl, smul_zero, smul_zero, sub_zero, add_zero,
   map_smul, map_smul, show br N _ = N from s5_z N, show br P _ = P from s5_z P, h3, h5]
  exact funext fun k => by
   dsimp only [md]; split_ifs with h; exacts [rfl, s5_ab q (Fin.ext (by dsimp [natAdd]; omega))]
 have H (x y) : d5 (U x) (U y) = d5 x y := by
  simp only [U, d5, s5_8, s5_aZ, LinearMap.zero_apply, br, LinearMap.coe_mk, AddHom.coe_mk,
   add_zero, zero_add]
  rw [jj, jj, jh, jh, qU N _ _ B, qU P _ _ D, fO, fO, fK, fK]; exact qB _ _ _ _
 have M : U.det = 1 := by
  rw [LinearMap.det_comp, lz, lz, map_zero, s5_a3, det_toMatrix', det_toMatrix', (jb N).1, (jb P).1,
   B, D, one_pow, mul_one, one_mul]
  simp only [i4, map_smul, LinearMap.toMatrix'_id]; exact s5_j l
 let c := g ^ 2 - s ^ 2; let A := 2 * g * s
 have C : c ^ 2 + A ^ 2 = 1 := by dsimp only [c, A]; linear_combination (g ^ 2 + s ^ 2 + 1) * l
 let L := s5_C c A; let G := (ir (au P)).comp (br N); let R := (fn G).comp L
 refine ⟨U, R, S, H, M, fun y => s5_ab sqrt (by
  simp only [R, s5_aZ, fn, LinearMap.coe_mk, AddHom.coe_mk, J, s5_bf (n := 4), snoc_castSucc,
   snoc_last]
  change J (an (an N (fun i => L y i.castSucc)) (au P)) + L y 4 ^ 2 = _
  rw [fw, fw, gn, B, D, one_mul, mul_one]; simp only [J, s5_at]
  dsimp [L, s5_C, s5_c, s5_d, s5_e]; linear_combination (y 0 ^ 2 + y 4 ^ 2) * C),
  by rw [det_comp, m5, det_comp, (jb _).2, (jb _).1, gn, B, D, s5_l C, one_pow, mul_one, mul_one],
  fun x => ?_⟩
 rw [qHopf, qHopf, show J (U x) = J x by simpa only [gv, J, sq] using s5_aj (H x x) 0, map_smul]
 refine s5_ab (_ • ·) ((funext (lastCases (by
  simp only [ap, fn, LinearMap.coe_mk, AddHom.coe_mk, show (4 : Fin 5) = last 4 from rfl, snoc_last,
   U, s5_8, s5_aZ, LinearMap.zero_apply, add_zero, zero_add, jj, jh, br, fw, B, D,
    one_mul]) fun i => by
  simp only [ap, fn, LinearMap.coe_mk, AddHom.coe_mk, snoc_castSucc, s5_i,
   show O (U x) = an N (O (f x)) from (jj _ _).trans (add_zero _), show K (U x) = an P (K (f x))
    from (jh _ _).trans (zero_add _),
   show an (an N (O (f x))) (au (an P (K (f x)))) = G (an (O (f x)) (au (K (f x)))) by
    simp only [G, s5_aZ, br, ir, LinearMap.coe_mk, AddHom.coe_mk, s5_B, s5_A]]
  exact (s5_aj (G.map_smul (2 : ℝ) _) i).symm) : ap (U x) = fn G (ap (f x))).trans
  (s5_ab (fn G) (funext (lastCases ?_ fun k => ?_))))
 · have jS (a b : E 4) : J (g • a - s • b) - J (s • a + g • b) =
    -A * (2 * an a (au b) 0) + c * (J a - J b) := by
    simp only [J, s5_at, Pi.sub_apply, s5_U, s5_i, smul_eq_mul, c, A,
     show an a (au b) 0 = a 0 * b 0 + a 1 * b 1 + a 2 * b 2 + a 3 * b 3 by
      dsimp [an, au]; ring]; ring
   change J (O (f x)) - J (K (f x)) = -A * ap x 0 + c * ap x (last 4); rw [fO, fK, jS (O x) (K x),
    show ap x 0 = 2 * an (O x) (au (K x)) 0 from (@snoc_castSucc 4 (fun _ => ℝ) _ _ 0).trans (by rw
    [s5_i, smul_eq_mul]), show ap x (last 4) = J (O x) - J (K x) from snoc_last _ _]
 · have hk := s5_aj (qH (O x) (K x)) k
   dsimp only [ap]; rw [@snoc_castSucc 4 (fun _ => ℝ) _ _ k, fO, fK]; refine hk.trans ?_
   rcases s5_n k with rfl | rfl | rfl | rfl <;>
    (simp only [s5_U, s5_i, smul_eq_mul, single_apply, Fin.isValue, Fin.reduceEq,
      ↓reduceIte]; change _ = L (ap x) _)
   · change _ = c * ap x (0 : Fin 4).castSucc + A * ap x (last 4)
     rw [ap, snoc_last, snoc_castSucc, s5_i, smul_eq_mul, cons_val_zero]; dsimp [c, A]; ring
   · change _ = ap x (1 : Fin 4).castSucc
     rw [ap, snoc_castSucc, s5_i, smul_eq_mul, cons_val_one, cons_val_zero]; ring
   · change _ = ap x (2 : Fin 4).castSucc
     rw [ap, snoc_castSucc, s5_i, smul_eq_mul, s5_a]; ring
   · change _ = ap x (3 : Fin 4).castSucc
     rw [ap, snoc_castSucc, s5_i, smul_eq_mul, s5_b]; ring
private lemma s5_I {m : ℕ} (α : Y m 1) (β : Y m 2) (x : E m) (v : Fin 3 -> E m) :
 Z α β x v = α x (fun _ => v 0) * β x ![v 1, v 2] - α x (fun _ => v 1) * β x ![v 0, v 2] +
  α x (fun _ => v 2) * β x ![v 0, v 1] := by
 have r (j : Fin 3) : (fun i : Fin 2 => v (j.succAbove i)) =
  ![![v 1, v 2], ![v 0, v 2], ![v 0, v 1]] j := funext fun i => by
  rcases s5_3 j with rfl | rfl | rfl <;> rcases s5_2 i with rfl | rfl <;> rfl
 rw [s5_L, s5_aR]; simp only [show ∀ j : Fin 3, j.cast (s5_aL 2 1) = j from fun _ => rfl, r]
 dsimp [s5_a]; ring
private lemma s5_N {m : ℕ} (γ δ : Y m 2) (x : E m) (v : Fin 4 -> E m) :
 Z γ δ x v = γ x ![v 0, v 1] * δ x ![v 2, v 3] - γ x ![v 0, v 2] * δ x ![v 1, v 3] +
  γ x ![v 0, v 3] * δ x ![v 1, v 2] + δ x ![v 0, v 1] * γ x ![v 2, v 3] -
  δ x ![v 0, v 2] * γ x ![v 1, v 3] + δ x ![v 0, v 3] * γ x ![v 1, v 2] := by
 have c (p q : Fin 4) : γ x ![v q, v p] = -γ x ![v p, v q] := by
  have h := (γ x).toAlternatingMap.map_perm ![v p, v q] (swap 0 1)
  rw [sign_swap (ne_of_val_ne zero_ne_one), Units.neg_smul, one_smul] at h
  exact (s5_ab (γ x) (funext fun i => by rcases s5_2 i with rfl | rfl <;> rfl)).trans h
 have g (a : E m) (w : Fin 3 -> E m) :
  (∑ e : Perm (Fin 3), ((sign e : ℤ) : ℝ) * (γ x ![a, w (e 0)] * δ x ![w (e 1), w (e 2)])) =
   2 * (γ x ![a, w 0] * δ x ![w 1, w 2] - γ x ![a, w 1] * δ x ![w 0, w 2] +
    γ x ![a, w 2] * δ x ![w 0, w 1]) := by
  let g1 : Y m 1 := fun _ => j4 ((γ x).toAlternatingMap.curryLeft a)
  have h := (ax g1 δ x w).symm.trans (s5_I g1 δ x w)
  rw [show (1 : ℕ).factorial * (2 : ℕ).factorial = 2 from rfl, Nat.cast_ofNat,
   inv_mul_eq_iff_eq_mul₀ two_ne_zero] at h
  have g0 (u) : g1 x (fun _ => u) = γ x ![a, u] :=
   s5_ab (γ x) (funext fun i => by rcases s5_2 i with rfl | rfl <;> rfl)
  simp only [g0] at h
  refine Eq.trans ?_ h; refine sum_equiv (permCongr (finCongr rfl)) _ _ fun e => ?_
  rw [sign_permCongr]; exact s5_ab (_ * ·) (congrArg₂ (· * ·)
   (s5_ab (γ x) (funext fun i => by rcases s5_2 i with rfl | rfl <;> rfl))
   (s5_ab (δ x) (funext fun i => by rcases s5_2 i with rfl | rfl <;> rfl)))
 have l := (ic (n := 3) 0 (fun a b => γ x ![a, b 0] * δ x ![b 1, b 2]) v).symm
 simp only [val_zero, pow_zero, one_mul, Fin.succAbove_zero] at l; simp_rw [comp_apply,
  g] at l; rw [s5_at] at l
 rw [ax, show (∑ e : Perm (Fin (2 + 2)), ((sign e : ℤ) : ℝ) *
  (γ x (fun i => v (e (castAdd 2 i))) * δ x (fun j => v (e (natAdd 2 j))))) = _ from
  (sum_equiv (permCongr (finCongr rfl)) _ _ fun e => by
   rw [sign_permCongr]; exact s5_ab (_ * ·) (congrArg₂ (· * ·)
    (s5_ab (γ x) (funext fun i => by rcases s5_2 i with rfl | rfl <;> rfl))
    (s5_ab (δ x) (funext fun i => by rcases s5_2 i with rfl | rfl <;> rfl)))).trans l,
  show ((factorial 2 * factorial 2 : ℕ) : ℝ) = 4 by
   rw [show Nat.factorial 2 * Nat.factorial 2 = 4 from rfl]; exact Nat.cast_ofNat]
 dsimp [removeNth, succAbove]; simp only [c 0 1, c 0 2, c 0 3, c 1 2, c 1 3, c 2 3,
  Fin.isValue]; ring
private lemma lg {m : ℕ} (α : Y m 2) (x : E m) (v : Fin 4 -> E m) :
 Z α α x v = 2 * (α x ![v 0, v 1] * α x ![v 2, v 3] - α x ![v 0, v 2] * α x ![v 1, v 3] +
  α x ![v 0, v 3] * α x ![v 1, v 2]) := by rw [s5_N]; ring
private lemma gu {m : ℕ} (f : E m -> E 5) (x : E m) (a : o (f x) = 1) (v : Fin 4 -> E m) :
 V f omega4 x v = (3 / (8 * π ^ 2)) * (of (cons (f x) fun i => fderiv ℝ f x (v i))).det := by
 simp only [al, omega4, cp, s5_S, bg, a, one_zpow, one_smul, smul_eq_mul, AlternatingMap.coe_mk,
  MultilinearMap.coe_mk]
private lemma s5_H (α β : Y 8 1) (x : E 8) (v : Fin 2 -> E 8) :
 Z α β x v = α x (fun _ => v 0) * β x (fun _ => v 1) - α x (fun _ => v 1) * β x (fun _ => v 0) := by
 rw [s5_L, sum_univ_two]
 have b : (fun r : Fin 1 => v ((0 : Fin 2).succAbove r)) = fun _ => v 1 :=
  funext (Fin.forall_fin_one.2 rfl)
 have a : (fun r : Fin 1 => v ((1 : Fin 2).succAbove r)) = fun _ => v 0 :=
  funext (Fin.forall_fin_one.2 rfl)
 simp only [show ∀ j : Fin 2, j.cast (s5_aL 1 1) = j from fun _ => rfl, Fin.isValue, val_zero,
  val_one, pow_zero, pow_one, one_mul, neg_one_mul, b, a]; ring
private lemma s5_t : let A : E 8 := single 0 1
 A ≠ 0 ∧ J A = 1 ∧ (∀ k w, bc k A (fun _ => w) = w (castAdd 4 k.succ)) ∧ (∀ k v, W (bc k) A v =
  2 * (d5 (v 0) (v 1) k.succ - (v 0 0 * v 1 (castAdd 4 k.succ) - v 1 0 * v 0 (castAdd 4 k.succ))))
  ∧ ∀ v, V qHopf omega4 A v = -(6 / π ^ 2) * (of fun r s : Fin 4 => v r (natAdd 4 s)).det := by
 intro A; have c : A ≠ 0 := fun h => one_ne_zero (α := ℝ)
  (by simpa only [A, Pi.single_eq_same, Pi.zero_apply] using s5_aj h 0)
 have a : O A = ![1, 0, 0, 0] := lq rfl rfl rfl rfl
 have b : K A = ![0, 0, 0, 0] := lq rfl rfl rfl rfl
 have B : J A = 1 := by
  rw [← bu, a, b]; simp only [J, s5_at, Fin.isValue, cons_val_zero, cons_val_one, cons_val]; ring
 have d (k : Fin 3) (w) : d5 A w k.succ = w (castAdd 4 k.succ) := by
  dsimp only [d5]; rw [a, b]; rcases s5_3 k with rfl | rfl | rfl <;>
   (dsimp [an, au, O, s5_a, s5_b]; ring)
 have x (k w) : bc k A (fun _ => w) = w (castAdd 4 k.succ) := by rw [s5_g, B, inv_one, one_mul, d]
 have l : HasFDerivAt (J (m := 8)) ((2 : ℝ) • proj (R := ℝ) (φ := fun _ : Fin 8 => ℝ) 0) A :=
  (by simpa only [sub_zero] using cq A 0 : HasFDerivAt _ _ A).congr_fderiv (by
   ext w; rw [sum_apply, s5_aU 0 (s5_ay _) fun i _ h => by
    simp only [A, s5_ap h, mul_zero, zero_smul, zero_apply]]
   simp only [A, Pi.single_eq_same, mul_one, smul_apply, proj_apply])
 have hJi := (hasFDerivAt_inv (B.symm ▸ one_ne_zero)).comp A l
 refine ⟨c, B, x, fun k v => ?_, fun v => ?_⟩
 · have D (u w) : fderiv ℝ (fun q => bc k q (fun _ => w)) A u =
    d5 u w k.succ - 2 * u 0 * w (castAdd 4 k.succ) := by
    have h := s5_ab (· u) ((hJi.mul (lr k w).hasFDerivAt).congr_of_eventuallyEq
     (s5_al fun q => (s5_g k q (fun _ => w)).trans (s5_ab _ (s5_v k w q).symm))).fderiv
    simp only [s5_v, B, d, comp_apply, inv_one, one_pow, add_apply, smul_apply, s5_aE,
     toSpanSingleton_apply, proj_apply, smul_eq_mul] at h
    rw [h]; ring
   rw [bp (s5_o (b5 k) (s5_ah.mem_nhds c)), sum_univ_two]
   simp only [val_zero, val_one, pow_zero, pow_one, one_mul, neg_one_mul,
    show (0 : Fin 2).removeNth v = fun _ => v 1 from funext (Fin.forall_fin_one.2 rfl),
    show (1 : Fin 2).removeNth v = fun _ => v 0 from funext (Fin.forall_fin_one.2 rfl), D,
    show d5 (v 1) (v 0) k.succ = -d5 (v 0) (v 1) k.succ by
     rcases s5_3 k with rfl | rfl | rfl <;> (dsimp [d5, an, au, s5_a, s5_b]; ring)]; ring
 · have g : ap A = ![0, 0, 0, 0, 1] := funext (lastCases ((snoc_last _ _).trans (by
    rw [a, b]; simp only [J, s5_at, Fin.isValue, cons_val_zero, cons_val_one, cons_val]
    dsimp [s5_e]; ring)) fun j => (snoc_castSucc _ _ j).trans (by
     rw [a, b]; rcases s5_n j with rfl | rfl | rfl | rfl <;>
      (dsimp [an, au, s5_a, s5_b, s5_c, s5_d]; ring)))
   have C (w : E 8) : fderiv ℝ qHopf A w = ![2 * w 4, -2 * w 5, -2 * w 6, -2 * w 7, 0] := by
    let u : E 5 := ![2 * w 4, -2 * w 5, -2 * w 6, -2 * w 7, 2 * w 0]
    let γ (t : ℝ) : E 8 := A + t • w; have h0A : γ 0 = A := by simp only [γ, zero_smul, add_zero]
    have hγ : HasDerivAt γ w 0 :=
     (((hasDerivAt_id' 0).smul_const w).const_add A).congr_deriv (one_smul ℝ w)
    have z : fderiv ℝ ap A w = u := funext fun r => by
     have h1 := ((proj (R := ℝ) (φ := fun _ : Fin 5 => ℝ) r).hasFDerivAt.comp (γ 0)
      (h0A.symm ▸ (eh.differentiable s5_0 A).hasFDerivAt)).comp_hasDerivAt 0 hγ
     rw [h0A] at h1
     have h2 : HasDerivAt (fun t : ℝ => (ap A r + u r * t) + ap w r * t ^ 2) (u r) 0 :=
      ((((hasDerivAt_id' 0).const_mul (u r)).const_add (ap A r)).add
       ((hasDerivAt_pow 2 (0 : ℝ)).const_mul (ap w r))).congr_deriv (by push_cast; ring)
     refine h1.unique (h2.congr_of_eventuallyEq (s5_al fun t => lastCases
      (by dsimp only [γ, comp_apply, proj_apply]; rw [ap, snoc_last,
       show O (A + t • w) = O A + t • O w from rfl, show K (A + t • w) = K A + t • K w from rfl, ap,
           snoc_last, ap, snoc_last, a, b]
          simp only [J, s5_at]; dsimp [u, last, O, K, natAdd, s5_a, s5_b, s5_e]; ring)
      (fun j => by
       dsimp only [γ, comp_apply, proj_apply]; rw [ap, snoc_castSucc,
        show O (A + t • w) = O A + t • O w from rfl,
        show K (A + t • w) = K A + t • K w from rfl, ap, snoc_castSucc, ap, snoc_castSucc, a, b]
       rcases s5_n j with rfl | rfl | rfl | rfl <;>
        (dsimp [u, an, au, O, K, natAdd, s5_a, s5_b, s5_c, s5_d]; ring)) r))
    have hq : HasFDerivAt qHopf _ A := (((hasFDerivAt_inv (B.symm ▸ one_ne_zero)).comp A l).smul
     (eh.differentiable s5_0 A).hasFDerivAt).congr_of_eventuallyEq (s5_al fun _ => rfl)
    rw [hq.fderiv]; ext r
    simp only [add_apply, smul_apply, s5_U, s5_i, smul_eq_mul, z, g, u, comp_apply, B, inv_one,
     one_pow, one_mul, ContinuousLinearMap.smulRight_apply,
     s5_aE, toSpanSingleton_apply, proj_apply]
    rcases s5_5 r with rfl | rfl | rfl | rfl | rfl <;> (dsimp [s5_c, s5_d, s5_e]; ring)
   have f : qHopf A = ![0, 0, 0, 0, 1] := by rw [qHopf, B, inv_one, one_smul, g]
   let M : Matrix (Fin 5) (Fin 5) ℝ := of (cons (qHopf A) fun i => fderiv ℝ qHopf A (v i))
   rw [gu qHopf A (cy c) v, show (of _).det = M.det from rfl, det_succ_row_zero,
    s5_aU (last 4) (s5_ay _) fun k _ hk => by
     have y : M 0 k = 0 := by
      simp only [M, of_apply, cons_zero, f]
      rcases s5_5 k with rfl | rfl | rfl | rfl | rfl <;> [rfl; rfl; rfl; rfl; exact (hk rfl).elim]
     rw [y, mul_zero, zero_mul],
    show M.submatrix Fin.succ (last 4).succAbove = (of fun r s : Fin 4 => v r (natAdd 4 s)) *
     diagonal ![2, -2, -2, -2] from s5_aw fun r s => by
     rw [submatrix_apply, Fin.succAbove_last]; simp only [M, of_apply, cons_succ, C, mul_diagonal]
     rcases s5_n s with rfl | rfl | rfl | rfl <;> (dsimp [natAdd, s5_a, s5_b, s5_c, s5_d]; ring),
    det_mul, det_diagonal, Fin.prod_univ_four,
    show M 0 (last 4) = 1 by rw [show M 0 (last 4) = qHopf A 4 from rfl, f]; rfl]
   dsimp [last, s5_a, s5_b]; ring
private def s5_m (a b : Fin 4) : ip 4 2 :=
 j4 ((Matrix.detRowAlternating : E 2 [⋀^Fin 2]→ₗ[ℝ] ℝ).compLinearMap
  (LinearMap.pi ![.proj a, .proj b]))
private lemma s5_J (α : Y 8 1) (β : Y 8 3) (x : E 8) (v : Fin 4 -> E 8) :
 Z α β x v = α x (fun _ => v 0) * β x ![v 1, v 2, v 3] - α x (fun _ => v 1) * β x ![v 0, v 2, v 3]
  + α x (fun _ => v 2) * β x ![v 0, v 1, v 3] - α x (fun _ => v 3) * β x ![v 0, v 1, v 2] := by
 have r (j : Fin 4) : (fun i : Fin 3 => v (j.succAbove i)) =
  ![![v 1, v 2, v 3], ![v 0, v 2, v 3], ![v 0, v 1, v 3], ![v 0, v 1, v 2]] j :=
  funext fun i => by
   rcases s5_n j with rfl | rfl | rfl | rfl <;> rcases s5_3 i with rfl | rfl | rfl <;> rfl
 rw [s5_L, s5_at]; simp only [show ∀ j : Fin 4, j.cast (s5_aL 3 1) = j from fun _ => rfl, r]
 dsimp [s5_a, s5_b]; ring
private lemma s5_M (β : Y 8 2) (α : Y 8 1) (x : E 8) (v : Fin 3 -> E 8) :
 Z β α x v = Z α β x v := by
 rw [ax, ax, Nat.mul_comm]; congr 1; let r : Perm (Fin 3) := swap 0 1 * swap 0 2
 refine sum_equiv (.mulRight r) _ _ fun l => ?_
 rw [coe_mulRight, Perm.sign_mul, show sign r = 1 by
  rw [Perm.sign_mul, sign_swap (by omega), sign_swap (by omega)]; rfl, mul_one, s5_ao (β x _)]
 exact s5_ab (_ * ·) (congrArg₂ (· * ·) (s5_ab (α x) (funext fun i => by
  rw [Subsingleton.elim i 0]; rfl)) (s5_ab (β x) (funext (Fin.forall_fin_two.2 ⟨rfl, rfl⟩))))
private lemma s5_r : W bx (single 0 1) = V qHopf omega4 (single 0 1) := by
 obtain ⟨D, _, G, F, I⟩ := s5_t; set e0 : E 8 := single 0 1
 have g {p} {m : Y 8 p} (h : s5_bm m {q | q ≠ 0}) := s5_o h (s5_ah.mem_nhds D)
 have j (k) := g (b5 k); have N (k) := g (b3 (b5 k) (cx s5_ah (b5 k)))
 let H (k : Fin 3) : Y 4 2 := fun _ => (2 : ℝ) • (s5_m 0 k.succ - s5_m (k + 1).succ (k + 2).succ)
 have hm (i j : Fin 4) (a b : E 4) : s5_m i j ![a, b] = a i * b j - a j * b i :=
  Matrix.det_fin_two (of fun r : Fin 2 => ![![a, b] r i, ![a, b] r j])
 generalize hd : (∑ k, Z (H k) (H k) 0 : ip 4 4) = d
 have y (k) : Z (H k) (H k) 0 (fun i => single i 1) = -8 := by
  rw [lg]; simp only [H, s5_S, s5_7, hm, smul_eq_mul, Fin.isValue, single_apply]
  rcases s5_3 k with rfl | rfl | rfl <;> (dsimp; ring)
 have pl (a b : Fin 4 -> ℝ) : (a 0 * b 1 - a 1 * b 0) * (a 2 * b 3 - a 3 * b 2) -
  (a 0 * b 2 - a 2 * b 0) * (a 1 * b 3 - a 3 * b 1) +
  (a 0 * b 3 - a 3 * b 0) * (a 1 * b 2 - a 2 * b 1) = 0 := by ring
 have rq (q0 q1 q2 q3 q4 q5 p0 p1 p2 p3 p4 p5 : ℝ) (hp : p0 * p5 - p1 * p4 + p2 * p3 = 0) :
  2 * ((q0 + 2 * p0) * (q5 + 2 * p5) - (q1 + 2 * p1) * (q4 + 2 * p4) +
   (q2 + 2 * p2) * (q3 + 2 * p3)) = 2 * (q0 * q5 - q1 * q4 + q2 * q3) +
   4 * (q0 * p5 - q1 * p4 + q2 * p3 + p0 * q5 - p1 * q4 + p2 * q3) := by linear_combination 8 * hp
 have rc (q0 q1 q2 q3 q4 q5 : ℝ) (a b : Fin 4 -> ℝ) :
  a 0 * (b 1 * q5 - b 2 * q4 + b 3 * q3) - a 1 * (b 0 * q5 - b 2 * q2 + b 3 * q1) +
   a 2 * (b 0 * q4 - b 1 * q2 + b 3 * q0) - a 3 * (b 0 * q3 - b 1 * q1 + b 2 * q0) =
  q0 * (a 2 * b 3 - a 3 * b 2) - q1 * (a 1 * b 3 - a 3 * b 1) + q2 * (a 1 * b 2 - a 2 * b 1) +
   (a 0 * b 1 - a 1 * b 0) * q5 - (a 0 * b 2 - a 2 * b 0) * q4 + (a 0 * b 3 - a 3 * b 0) * q3 := by
  ring
 have z (k : Fin 3) (a b : E 8) : H k 0 ![K a, K b] = W (bc k) e0 ![a, b] +
  2 * (a (castAdd 4 (k + 1).succ) * b (castAdd 4 (k + 2).succ) -
   b (castAdd 4 (k + 1).succ) * a (castAdd 4 (k + 2).succ)) := by
  rw [F]; simp only [H, s5_S, s5_7, hm, smul_eq_mul, d5, an, au, s5_U, Fin.isValue, cons_val_zero,
   cons_val_one]
  rcases s5_3 k with rfl | rfl | rfl <;> (dsimp [O, K, natAdd, s5_a, s5_b]; ring)
 ext v; let u (k : Fin 3) (i : Fin 4) : ℝ := v i (castAdd 4 k.succ)
 have hk (k : Fin 3) : Z (H k) (H k) 0 (K ∘ v) = Z (W (bc k)) (W (bc k)) e0 v +
  4 * Z (W (bc k)) (Z (bc (k + 1)) (bc (k + 2))) e0 v := by
  rw [lg (H k), lg (W (bc k)), s5_N (W (bc k))]
  simp only [comp_apply, z, s5_H, Fin.isValue, cons_val_zero, cons_val_one, G]
  exact rq _ _ _ _ _ _ _ _ _ _ _ _ (pl (u (k + 1)) (u (k + 2)))
 have e2 : Z (bc 0) (Z (bc 1) (W (bc 2))) e0 v = Z (W (bc 2)) (Z (bc 0) (bc 1)) e0 v := by
  rw [s5_J, s5_N]; simp only [s5_I, s5_H, G, Fin.isValue, cons_val_zero, cons_val_one, cons_val]
  exact rc _ _ _ _ _ _ (u 0) (u 1)
 have e1 : -Z (bc 0) (Z (W (bc 1)) (bc 2)) e0 v = Z (W (bc 1)) (Z (bc 2) (bc 0)) e0 v := by
  rw [s5_J, s5_N]; simp only [s5_M (W (bc 1)), s5_I, s5_H, G, Fin.isValue, cons_val_zero,
   cons_val_one, cons_val]; linear_combination -rc (W (bc 1) e0 ![v 0, v 1]) (W (bc 1) e0 ![v 0,
    v 2]) (W (bc 1) e0 ![v 0, v 3]) (W (bc 1) e0 ![v 1, v 2]) (W (bc 1) e0 ![v 1,
    v 3]) (W (bc 1) e0 ![v 2, v 3]) (u 0) (u 2)
 have l (k) : W (Z (bc k) (W (bc k))) e0 v = Z (W (bc k)) (W (bc k)) e0 v := by
  rw [dk (j k) (g (cx s5_ah (b5 k))), (d8 rfl (er (s5_R (b5 k)
   (s5_ah.mem_nhds D)))).trans (fh _ _), smul_zero, add_zero, dq]
  exact s5_ab _ (funext fun _ => rfl)
 have n (w : Fin 3 -> E 8) : W (Z (bc 1) (bc 2)) e0 w =
  Z (W (bc 1)) (bc 2) e0 w - Z (bc 1) (W (bc 2)) e0 w := by
  rw [dk (j 1) (j 2), s5_X, s5_S, dq, pow_one, neg_one_smul, s5_a2]
  exact s5_ab (· + _) (s5_ab _ (funext fun _ => rfl))
 have f : W (Z (bc 0) (Z (bc 1) (bc 2))) e0 v = Z (W (bc 0)) (Z (bc 1) (bc 2)) e0 v +
  Z (W (bc 1)) (Z (bc 2) (bc 0)) e0 v + Z (W (bc 2)) (Z (bc 0) (bc 1)) e0 v := by
  rw [dk (j 0) (g (b3 (b5 1) (b5 2))), s5_X, s5_S, dq, pow_one, neg_one_smul,
   show v ∘ finCongr (s5_be 1 1 2) = v from funext fun _ => rfl, ← e1, ← e2,
   s5_J (bc 0) (W (Z (bc 1) (bc 2))), s5_J (bc 0) (Z (W (bc 1)) (bc 2)),
   s5_J (bc 0) (Z (bc 1) (W (bc 2))), n, n, n, n]; ring
 have mw {a b : Y 8 3} p q : W (a + b) e0 = W a e0 + W b e0 := dx p q
 have B : W bx e0 v = (1 / (4 * π ^ 2)) * d (K ∘ v) := by
  rw [show bx = fun q => (1 / (4 * π ^ 2) : ℝ) • (((Z (bc 0) (W (bc 0)) + (Z (bc 1) (W (bc 1)) +
    Z (bc 2) (W (bc 2)))) + (4 : ℝ) • Z (bc 0) (Z (bc 1) (bc 2))) q) by
    ext; simp only [bx, s5_aR, s5_U, s5_i, s5_S, s5_X, add_assoc],
   cv, s5_S, smul_eq_mul,
   mw ((N 0).add ((N 1).add (N 2))) ((g (b3 (b5 0) (b3 (b5 1) (b5 2)))).const_smul 4),
   mw (N 0) ((N 1).add (N 2)), mw (N 1) (N 2),
   show W ((4 : ℝ) • Z (bc 0) (Z (bc 1) (bc 2))) e0 = _ from cv 4 _ e0]
  rw [← hd]; simp only [s5_aR, s5_X, s5_S, smul_eq_mul, l, f, hk 0, hk 1, hk 2, Fin.isValue,
   zero_add, show (1 + 1 : Fin 3) = 2 from rfl, show (1 + 2 : Fin 3) = 0 from rfl,
   show (2 + 1 : Fin 3) = 0 from rfl, show (2 + 2 : Fin 3) = 1 from rfl]; ring
 rw [B, jq d (K ∘ v), show d (fun i => single i 1) = -24 by
  simp only [← hd, s5_aR, s5_X, y]; ring, I v,
  show (of fun r s => v r (natAdd 4 s)) = of (K ∘ v) from rfl, one_div, s5_az, mul_inv]
 ring
private lemma s5_s : (∀ (U : E 8 →ₗ[ℝ] E 8), (∀ x y, d5 (U x) (U y) = d5 x y) -> ∀ x ≠ 0,
  V U.toContinuousLinearMap bx x = bx x) ∧
 (∀ {c : ℝ}, c ≠ 0 -> ∀ x ≠ 0, V (c • ContinuousLinearMap.id ℝ (E 8)) bx x = bx x) ∧
 ∀ q ≠ 0, W bx q = V qHopf omega4 q := by
 have G (L : E 8 →L[ℝ] E 8) (kp : ∀ x ≠ 0, L x ≠ 0) (ab : ∀ k, V L (bc k) = bc k) (x) (H : x ≠ 0) :
  V L bx x = bx x := by
  have l (k) : V L (W (bc k)) x = W (bc k) x := by
   rw [← b7 L.contDiff.contDiffAt (s5_R (b5 k) (s5_ah.mem_nhds (kp x H))), ab k]
  ext v; have r (α : Y 8 3) (e : V L α x = α x) : α (L x) (fderiv ℝ L x ∘ v) = α x v :=
   s5_ab (· v) e
  have e1 (k) := r _ ((f4 L _ _ x).trans (d8 (s5_aj (ab k) x) (l k)))
  have e2 := r _ ((f4 L _ _ x).trans (d8 (s5_aj (ab 0) x)
   ((f4 L _ _ x).trans (d8 (s5_aj (ab 1) x) (s5_aj (ab 2) x)))))
  simp only [bx, al, s5_S, s5_X,
   s5_aR, show (fun i => fderiv ℝ L x (v i)) = fderiv ℝ L x ∘ v from rfl, e1, e2]
 have f (U : E 8 →ₗ[ℝ] E 8) (X : ∀ x y, d5 (U x) (U y) = d5 x y) :
  ∀ x ≠ 0, V U.toContinuousLinearMap bx x = bx x := by
  have d (x) : J (U x) = J x := by
   simpa only [J, sq] using (gv (U x) (U x)).symm.trans ((s5_aj (X x x) 0).trans (gv x x))
  exact G U.toContinuousLinearMap (fun x H h => (av H).ne' (by
   change U x = 0 at h; rw [← d x, h, ja.2 rfl])) fun k => by
   ext x v; rw [al, s5_g, s5_g, U.toContinuousLinearMap.hasFDerivAt.fderiv,
    coe_toContinuousLinearMap', d, s5_aj (X x (v 0)) k.succ]
 have g {c : ℝ} (hc : c ≠ 0) : ∀ x ≠ 0, V (c • ContinuousLinearMap.id ℝ (E 8)) bx x = bx x :=
  G _ (fun _ => smul_ne_zero hc) fun k => by
   let a := c • ContinuousLinearMap.id ℝ (E 8); ext x v; rw [al, s5_g, s5_g, a.hasFDerivAt.fderiv]
   have hd : d5 (c • x) (c • v 0) k.succ = c ^ 2 * d5 x (v 0) k.succ := by
    rcases s5_3 k with rfl | rfl | rfl <;> (dsimp [d5, an, au, O, K, s5_a, s5_b]; ring)
   simp only [a, smul_apply, id_apply, bi, hd]
   rw [mul_inv, s5_ao (c ^ 2)⁻¹, s5_af, inv_mul_cancel_left₀ (s5_au 2 hc)]
 have b (L : E 8 →L[ℝ] E 8) {x} (H : x ≠ 0) (hx : L x ≠ 0) (su : Surjective L)
  (hB : ∀ z ≠ 0, V L bx z = bx z) (hQ : V (qHopf ∘ L) omega4 x = V qHopf omega4 x)
  (h0 : W bx x = V qHopf omega4 x) : W bx (L x) = V qHopf omega4 (L x) := by
  have j := (b7 L.contDiff.contDiffAt (s5_R g5 (s5_ah.mem_nhds hx))).symm.trans
   (bt (s5_ae (s5_ah.mem_nhds H) hB))
  have hr := (bk L.differentiableAt ((es hx).differentiableAt s5_0) omega4).symm.trans hQ
  ext w; simpa only [al, L.hasFDerivAt.fderiv, comp_def, fun i => (su (w i)).choose_spec] using
   s5_ab (· fun i => (su (w i)).choose) (j.trans (h0.trans hr.symm))
 refine ⟨f, g, fun q hq => ?_⟩
 obtain ⟨hr, t, n, _⟩ := s5_G hq; have e := s5_t.1
 obtain ⟨U, R, m, X, u, s, r, p⟩ := exists_sp2_trans _ t
 have su : Surjective U.toContinuousLinearMap := injective_iff_surjective.1
  ((End.isUnit_iff U).1 ((isUnit_iff_isUnit_det U).2 (u ▸ isUnit_one))).1
 have h1 := b U.toContinuousLinearMap e (m.symm ▸ n) su (f U X)
  (by rw [show qHopf ∘ ⇑U.toContinuousLinearMap = ⇑R.toContinuousLinearMap ∘ qHopf from funext p,
       bk ((es e).differentiableAt s5_0) R.toContinuousLinearMap.differentiableAt omega4,
       s5_y R s r]) s5_r
 rw [coe_toContinuousLinearMap', m] at h1; let S : E 8 →L[ℝ] E 8 := o q • .id ℝ (E 8)
 have hq' : S ((o q)⁻¹ • q) = q := s5_aQ hr.ne' q
 have h2 := b S n (hq'.symm ▸ hq) (fun w => ⟨(o q)⁻¹ • w, s5_aQ hr.ne' w⟩) (g hr.ne')
  (by rw [show qHopf ∘ ⇑S = qHopf from funext (lv hr.ne')]) h1
 rwa [hq'] at h2
private lemma s5_h (α : Y 8 3) (β : Y 8 4) (x : E 8)
 (h : ∀ w : Fin 4 -> Fin 7, (∃ j, (w j).1 < 3) -> β x (fun i => single (w i).succ 1) = 0) :
 ck (Z α β) x 0 =
  α x (fun i => single (castAdd 4 i).succ 1) * β x (fun i => single (natAdd 3 i).succ 1) := by
 simp only [ck, val_zero, pow_zero, one_mul]
 exact (s5_ab (Z α β x) (funext fun _ => rfl)).trans (l8 α β x _ h)
private lemma s5_E (a : ip 8 7) (r : ℝ) (v : Fin 7 -> E 8) :
 a (fun j => r • v j) = r ^ 7 * a v := by
 simpa only [smul_eq_mul, Finset.prod_const, card_univ, card_fin] using
  a.map_smul_univ (fun _ => r) v
private lemma s5_q : ck (Z bx (V qHopf omega4)) (single 0 1) 0 = 3 / π ^ 4 := by
 let F (j : Fin 8) : E 8 := single j 1; obtain ⟨_, _, x, v, t⟩ := s5_t
 let u (i : Fin 3) := F (castAdd 4 i).succ
 have q (k a) : bc k (F 0) (fun _ => u a) = if a = k then 1 else 0 := (x k (u a)).trans (by
  simp only [u, show (castAdd 4 a).succ = castAdd 4 a.succ from rfl, F, single_apply,
   (castAdd_injective 4 4).eq_iff, succ_inj, eq_comm])
 have p (k a b) : W (bc k) (F 0) ![u a, u b] = 2 * d5 (u a) (u b) k.succ := by
  rw [v]; simp only [cons_val_zero, cons_val_one,
   show ∀ c, u c 0 = 0 from fun _ => s5_ap (Fin.succ_ne_zero _).symm 1,
   zero_mul, sub_self, sub_zero]
 have d : d5 (u 1) (u 2) 1 = -1 ∧ d5 (u 0) (u 2) 2 = 1 ∧ d5 (u 0) (u 1) 3 = -1 := by
  refine ⟨?_, ?_, ?_⟩ <;> (dsimp [d5, an, au, O, K, u, F, s5_a, s5_b]; simp only [single_apply,
   Fin.isValue, Fin.reduceEq, ↓reduceIte]; ring)
 rw [s5_h bx (V qHopf omega4) (F 0) fun w ⟨j, hj⟩ => by
   rw [t, det_eq_zero_of_row_eq_zero j fun s => s5_ap
    (ne_of_val_ne (by rw [Fin.val_natAdd, val_succ]; omega)) 1, mul_zero],
  show bx (F 0) u = -(1 / (2 * π ^ 2)) by
   change (1 / (4 * π ^ 2)) * ((∑ k, Z (bc k) (W (bc k)) _ u) + 4 * Z (bc 0) (Z (bc 1) (bc 2)) _ u)
    = _; simp only [s5_aR, s5_I, s5_H, q, p, Fin.succ_zero_eq_one, Fin.succ_one_eq_two,
    show (2 : Fin 3).succ = 3 from rfl, d.1, d.2.1, d.2.2, Fin.reduceEq, ↓reduceIte,
    cons_val_zero, cons_val_one]; ring,
  t, show (of fun r s : Fin 4 => F (natAdd 3 r).succ (natAdd 4 s)) = 1 from s5_aw fun r s => by
   simp only [of_apply, F, single_apply, one_apply, ext_iff, val_succ, Fin.val_natAdd]
   by_cases h : r.1 = s.1 <;> [rw [if_pos (by omega), if_pos h]; rw [if_neg (by omega), if_neg h]],
  det_one, mul_one]; simp only [s5_az, mul_inv]; ring
private lemma hopfInv_qHopf : hopfInv qHopf = 1 := by
 let F (j : Fin 8) : E 8 := single j 1
 obtain ⟨S, hS⟩ : ∃ S : Y 8 7, S = Z bx (V qHopf omega4) := ⟨_, rfl⟩
 obtain ⟨D, N, M⟩ := s5_s; obtain ⟨A, B, _⟩ := s5_t; have hq : ck S (F 0) 0 = 3 / π ^ 4 := hS ▸ s5_q
 have T (L : E 8 →L[ℝ] E 8) {z} (hz : z ≠ 0) (hx : L z ≠ 0) (hB : ∀ y ≠ 0, V L bx y = bx y) :
  V L S z = S z := hS ▸ (f4 L bx _ z).trans (d8 (hB z hz) (by
  rw [cs (M (L z) hx).symm, ← b7 L.contDiff.contDiffAt (s5_R g5 (s5_ah.mem_nhds hx)),
   bt (s5_ae (s5_ah.mem_nhds hz) hB), M z hz]))
 have g {x} (H : x ∈ ed (3 / 4) (5 / 4)) : x ≠ 0 := fun h => ((s5_V 3 4 rfl).trans H.1).ne' (h ▸ a4)
 have c {x} (H : x ∈ s5_bq) : x ≠ 0 := g (s5_9 (s5_u 3 4 7 8 rfl) (s5_u 9 8 5 4 rfl) H)
 rw [ie (fun _ H => (es (g H)).contDiffWithinAt) (fun _ H h => by
   simpa only [h, a4, zero_ne_one] using cy (g H)) (s5_P g5 fun _ => c) fun _ H => M _ (c H), ← hS]
 have go (x) (H : x ≠ 0) : (∑ i, ck S x i * (x i / o x)) = 3 / π ^ 4 * (o x)⁻¹ ^ 7 := by
  obtain ⟨s, w, v, C⟩ := s5_G H; set r := o x; let u := r⁻¹ • x
  let d := r • ContinuousLinearMap.id ℝ (E 8)
  have l (i) : ck S x i = r⁻¹ ^ 7 * ck S u i := by
   have k := s5_ab (· (i.removeNth F)) (T d v
    (by simp only [d, smul_apply, id_apply, s5_aQ s.ne']; exact H) (N s.ne'))
   simp only [al, d.hasFDerivAt.fderiv, d, s5_aQ s.ne', smul_apply, id_apply] at k
   change (-1) ^ i.1 * S x _ = r⁻¹ ^ 7 * ((-1) ^ i.1 * S u _)
   rw [k.symm.trans (s5_E (S x) r (i.removeNth F)), inv_pow, s5_aA ((r ^ 7)⁻¹),
    inv_mul_cancel_left₀ (s5_au 7 s.ne')]
  obtain ⟨U, _, t, X, I, _⟩ := exists_sp2_trans u w
  have f := jn (fun a b => by simpa only [gv] using s5_aj (X a b) 0) I S (F 0)
  simp_rw [show ∀ i, ck (V (⇑U) S) (F 0) i = ck S (F 0) i from fun i =>
   s5_ab ((-1 : ℝ) ^ i.1 * · (i.removeNth F))
    (T U.toContinuousLinearMap A (t.symm ▸ v) (D U X))] at f
  rw [t, eq_comm, sum_eq_single 0 (fun i _ hi => by
    rw [show F 0 i = 0 from s5_ap hi 1, zero_div, zero_mul])
   (fun h => (h (s5_ay 0)).elim), show F 0 0 = 1 from rfl,
   show o (F 0) = 1 by rw [o, B, sqrt_one], div_one, one_mul, hq] at f
  simp_rw [l, show ∀ i, x i / r = u i / o u from fun i => by
    simp only [u, div_eq_inv_mul, s5_i, smul_eq_mul, C, inv_one, one_mul],
   s5_af, ← s5_ai, s5_ao (ck S u _), ← f, s5_ao]
 change ∫ x, _ = 1
 rw [show (fun x => (1 : ℝ)⁻¹ * dj ((o (x - 0) - 1) / 1) * ∑ i, ck S x i * ((x - 0) i / o (x - 0)))
  = fun x => 3 / π ^ 4 * (dj (o x - 1) * (o x)⁻¹ ^ 7) from funext fun x => by
   simp only [inv_one, one_mul, sub_zero, div_one]; by_cases H : x = 0
   · rw [H, a4, zero_sub, az (by rw [abs_neg, abs_one]; exact s5_W 1 64 1 rfl), zero_mul, zero_mul,
      mul_zero]
   · rw [go x H]; ring, s5_bd, k8,
  div_mul_div_cancel₀ (s5_au 4 pi_ne_zero), div_self three_ne_zero]
private noncomputable def ao (q : E 8) : ℝ := (J (K q) - J (O q)) / J q
private lemma dd : ContDiffOn ℝ ∞ ao {q | q ≠ 0} := ((bd.comp (contDiff_pi.2 fun i => s5_as
 ℝ ℝ (natAdd 4 i))).sub (bd.comp (contDiff_pi.2 fun i => s5_as ℝ ℝ (castAdd 4
 i)))).contDiffOn.div bd.contDiffOn fun _ h => (av h).ne'
private noncomputable def ay (r : ℝ) : ℝ := π * as (1 / 16) (3 / 16) r
private noncomputable def capMap (y : E 4) : E 5 := snoc ((sin (ay (o y)) / o y) • y) (-cos (ay (o
 y)))
private lemma i9 {y : E 4} (a : o y ≤ 1 / 16) : capMap y = snoc 0 (-1) := by
 simp only [capMap, show ay (o y) = 0 by rw [ay, aa s5_k.2.2.2.2.2.1 a, mul_zero], sin_zero,
  zero_div, zero_smul, cos_zero, Nat.reduceAdd]
private lemma co {y : E 4} (a : 3 / 16 ≤ o y) : capMap y = snoc 0 1 := by
 simp only [capMap, show ay (o y) = π by rw [ay, ag s5_k.2.2.2.2.2.1 a, mul_one], sin_pi, zero_div,
  zero_smul, cos_pi, neg_neg, Nat.reduceAdd]
private lemma di : ContDiff ℝ ∞ capMap := s5_aX.2 fun y => by
  by_cases h : o y < 1 / 16
  · exact (bh (s5_am (c := (snoc 0 (-1) : E 5))) ((s5_aB.preimage a0).mem_nhds h)
     fun _ (e : _ < 1 / 16) => i9 e.le)
  · have a : y ≠ 0 := fun f => h (by rw [f, a4]; positivity); have d := a9 a
    have b : ContDiffAt ℝ ∞ (fun z => ay (o z)) y := (s5_aq.mul (ad _ _)).contDiffAt.comp y d
    exact contDiffAt_pi.2 (lastCases ((contDiff_cos.contDiffAt.comp y b).neg.congr_of_eventuallyEq
     (s5_al fun z => (by simp only [capMap, snoc_last]; rfl))) fun i =>
     (((contDiff_sin.contDiffAt.comp y b).div d (a8 a).ne').mul (s5_as ℝ ℝ
     i).contDiffAt).congr_of_eventuallyEq (s5_al fun z => (by
     simp only [capMap, snoc_castSucc, s5_i, smul_eq_mul, Pi.div_apply,
      comp_apply] : capMap z i.castSucc = _)))
private lemma gl (y : E 4) : o (capMap y) = 1 := by
 refine (s5_ab sqrt ?_).trans sqrt_one
 simp only [J, s5_bf, capMap, snoc_castSucc, snoc_last, s5_i, smul_eq_mul, mul_pow, ← s5_ai, neg_sq,
  show (∑ i, y i ^ 2) = o y ^ 2 from (a7 y).symm]
 by_cases a : y = 0
 · rw [a, a4, show ay 0 = 0 by rw [ay, aa s5_k.2.2.2.2.2.1 (by positivity), mul_zero], sin_zero,
    cos_zero, zero_div]; ring
 · rw [div_pow, div_mul_cancel₀ _ (s5_au 2 (a8 a).ne')]; exact sin_sq_add_cos_sq _
private lemma ff {m : ℕ} {f : E m → E 5} {x : E m} {c : E 5}
 (h : f =ᶠ[𝓝 x] fun _ => c) : V f omega4 x = 0 := by
 ext; rw [al, h.fderiv_eq, fderiv_const_apply]
 exact (omega4 (f x)).toAlternatingMap.map_coord_zero 0 rfl
private lemma integral_pullbackM_capMap :
 (∫ y : E 4, V capMap omega4 y (fun i => single i 1)) = -1 := by
 let e (i : Fin 4) : E 4 := single i 1; have q : ContDiff ℝ ∞ ay := s5_aq.mul (ad _ _)
 have h13 := s5_k.2.2.2.2.2.1; have h31 := s5_Z 3 16 1 rfl
 have a0' {t} (h : t ≤ 1 / 16) : ay t = 0 := by rw [ay, aa h13 h, mul_zero]
 have F {t} (h : 3 / 16 ≤ t) : ay t = π := by rw [ay, ag h13 h, mul_one]
 let g (s : ℝ) : ℝ := if s ≤ 0 then 0 else -(3 / (8 * π ^ 2)) * (sin (ay √s) ^ 3 * deriv ay √s / √s
  ^ 3)
 have he : Continuous g := s5_aN.2 fun s =>
  if P : s < (1 / 16) ^ 2 then (s5_ax (y := 0)).congr (s5_ae (Iio_mem_nhds P)
   fun t (ht : t < _) => by
    dsimp only [g]; split_ifs with h0; · rfl
    rw [a0' ((sqrt_lt_sqrt (not_le.1 h0).le ht).trans_eq (sqrt_sq (s5_Y 1 16 rfl))).le, sin_zero]
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_mul, zero_div,
     mul_zero])
  else let hp : 0 < s := lt_of_lt_of_le (by positivity) (not_lt.1 P)
   let B := continuous_sqrt.continuousAt (x := s)
   (s5_ax.mul (((((continuous_sin.comp q.continuous).pow 3).continuousAt.comp B).mul
    ((q.continuous_deriv s5_1).continuousAt.comp B)).div (B.pow 3)
    (s5_au 3 (sqrt_pos.2 hp).ne'))).congr
    (s5_ae (Ioi_mem_nhds hp) fun _ (ht : 0 < _) => (if_neg ht.not_ge).symm)
 have hf (y : E 4) : V capMap omega4 y e = g (J y) := by
  by_cases hy : y = 0
  · subst hy; rw [ff (s5_ae ((s5_aB.preimage a0).mem_nhds
     (show o (0 : E 4) < 1 / 16 by rw [a4]; exact s5_V 1 16 rfl)) fun _ (h : _ < _) => i9 h.le)]
    simp only [g, ja.2 rfl, le_rfl, ↓reduceIte]; rfl
  obtain ⟨B, hu, _⟩ := s5_G hy; set r := o y; let u := r⁻¹ • y; have hr := B.ne'
  have K (a : E 4) (b : ℝ) : (snoc a b : E 5) 4 = b := @snoc_last 4 (fun _ => ℝ) b a
  let p := (br u).toContinuousLinearMap; let R := (fn (br u)).toContinuousLinearMap
  have S (z) : o (p z) = o z := s5_ab sqrt (by change J (an u z) = J z; rw [fw, hu, one_mul])
  have U : (br u).det = 1 := by rw [(jb u).1, hu, one_pow]
  set m := r • e 0
  have N : p m = y := by rw [map_smul, show p (e 0) = u from s5_z u]; exact s5_aQ hr y
  have X : V capMap omega4 y e = V capMap omega4 m e := by
   rw [show V capMap omega4 y e = V p (V capMap omega4) m e by
     simp only [al, p.hasFDerivAt.fderiv, N]
     refine ((jq ((omega4 (capMap y)).compContinuousLinearMap (fderiv ℝ capMap y)) (p ∘ e)).trans
      ?_).symm
     rw [show of (⇑p ∘ e) = (br u).toMatrix'ᵀ from rfl, s5_aS, det_toMatrix', U, one_mul]; rfl,
    ← bk p.differentiableAt (di.differentiable s5_0 _) omega4,
    show capMap ∘ p = R ∘ capMap from funext fun z => funext (lastCases (by
      simp only [comp_apply, capMap, S, R, coe_toContinuousLinearMap', fn, LinearMap.coe_mk,
       AddHom.coe_mk, K]
      exact K _ _) fun i => by
      simp only [comp_apply, capMap, S, R, coe_toContinuousLinearMap', fn, LinearMap.coe_mk,
       AddHom.coe_mk, snoc_castSucc]; exact (s5_aj ((br u).map_smul _ z) i).symm),
    bk (di.differentiable s5_0 _) R.differentiableAt omega4,
    s5_y (fn (br u)) (fun w => s5_ab sqrt (by
     have h1 := s5_ab (· ^ 2) (S fun i => w i.castSucc); rw [a7, a7] at h1
     simp only [J, s5_bf (n := 4), fn, LinearMap.coe_mk, AddHom.coe_mk, snoc_castSucc, snoc_last]
     exact s5_ab (· + _) h1)) ((m5 _).trans U)]
  have he0 : J (e 0) = 1 := by simp only [J, s5_at, e, single_apply]; dsimp; ring
  have l : o m = r := by rw [a5, abs_of_pos B, o, he0, sqrt_one, mul_one]
  set d := ay r; set C := deriv ay r; set sr := sin d / r
  have ho : HasFDerivAt o (proj (R := ℝ) (φ := fun _ : Fin 4 => ℝ) 0) m :=
   ((by simpa only [sub_zero] using cq m 0 : HasFDerivAt J _ m).sqrt
    (by rw [← a7, l]; exact (pow_pos B 2).ne')).congr_fderiv (by
     ext w; rw [smul_apply, sum_apply,
      s5_aU 0 (s5_ay _) fun i _ hi => by
      simp only [m, e, s5_i, s5_ap hi, smul_eq_mul, mul_zero, zero_smul, _root_.zero_apply]]
     simp only [m, e, show √(J (r • e 0)) = r from l, s5_i, Pi.single_eq_same, smul_apply,
      proj_apply, smul_eq_mul, one_div, mul_inv, mul_one, ← s5_af]
     rw [show (2 : ℝ)⁻¹ * r⁻¹ * 2 * r = (2⁻¹ * 2) * (r⁻¹ * r) by ring, inv_mul_cancel₀ two_ne_zero,
      inv_mul_cancel₀ hr, one_mul, one_mul])
  have ha : HasFDerivAt (fun z => ay (o z)) (C • proj (0 : Fin 4)) m :=
   (l ▸ (q.differentiable s5_0 r).hasDerivAt : HasDerivAt ay C (o m)).comp_hasFDerivAt m ho
  have hs := (((hasDerivAt_sin (ay (o m))).comp (o m) (l ▸ (q.differentiable s5_0
   r).hasDerivAt)).div
   (hasDerivAt_id (o m)) (l.symm ▸ hr)).comp_hasFDerivAt m ho
  let dL : E 4 →L[ℝ] ℝ := (sin d * C) • proj 0
  let dC (i : Fin 4) : E 4 →L[ℝ] ℝ :=
   sr • proj i + (m i * ((cos d * C * r - sin d) / r ^ 2)) • proj 0
  have hL : HasFDerivAt (fun z => capMap z (last 4)) dL m :=
   (((Real.hasDerivAt_cos (ay (o m))).neg.comp_hasFDerivAt m ha).congr_fderiv (s5_aY fun _ => by
     simp only [dL, l, show ay r = d from rfl, smul_apply, proj_apply, smul_eq_mul]
     ring)).congr_of_eventuallyEq
    (s5_al fun z => show capMap z (last 4) = ((fun x => -Real.cos x) ∘ fun z => ay (o z)) z from
     snoc_last _ _)
  have hC (i : Fin 4) : HasFDerivAt (fun z => capMap z i.castSucc) (dC i) m :=
   ((hs.mul (proj i).hasFDerivAt).congr_fderiv (s5_aY fun _ => by
    dsimp only [dC, sr, Pi.div_apply, comp_apply, id_eq]
    simp only [l, show ay r = d from rfl, add_apply, smul_apply, proj_apply, smul_eq_mul,
     s5_az]; ring)).congr_of_eventuallyEq
    (s5_al fun z => show capMap z i.castSucc = sin (ay (o z)) / o z * z i from snoc_castSucc _ _ i)
  have hc : HasFDerivAt capMap (.pi (snoc dC dL)) m := hasFDerivAt_pi.2 (lastCases
   (by rw [snoc_last]; exact hL) fun i => by rw [snoc_castSucc]; exact hC i)
  have G (j : Fin 4) : fderiv ℝ capMap m (e j) =
   if j = 0 then snoc ((cos d * C) • e 0) (sin d * C) else snoc (sr • e j) 0 := by
   rw [hc.fderiv]; refine funext (lastCases ?_ fun i => ?_)
   · rw [pi_apply, snoc_last, smul_apply, proj_apply, smul_eq_mul]
     split_ifs with h <;> rw [snoc_last]
     exacts [by rw [h, show e 0 0 = 1 from rfl, mul_one],
      by rw [show e j 0 = 0 from s5_ap (Ne.symm h) 1, mul_zero]]
   · rw [pi_apply, snoc_castSucc, add_apply, smul_apply, smul_apply, proj_apply, proj_apply,
      smul_eq_mul, smul_eq_mul]
     split_ifs with h
     · subst h; rw [snoc_castSucc, s5_i, smul_eq_mul, show m i = r * e 0 i from rfl,
        show e 0 0 = 1 from rfl, show sr = sin d * r⁻¹ from s5_az _ _, s5_az, sq,
        mul_inv]; linear_combination e 0 i * (cos d * C * (r * r⁻¹ + 1) - sin d * r⁻¹) * s5_aG hr
     · rw [snoc_castSucc, s5_i, smul_eq_mul, show e j 0 = 0 from s5_ap (Ne.symm h) 1]; ring
  let A := of (cons (capMap m) fun j => fderiv ℝ capMap m (e j))
  let τ : Perm (Fin 5) := finSumFinEquiv.symm.trans s5_4; have hst := Matrix.det_permute τ Aᵀ
  rw [show Aᵀ.submatrix τ id = (A.submatrix id τ)ᵀ from rfl, s5_aS, s5_aS, show sign τ = -1 by
    rw [show τ = swap 1 4 * (swap 2 4 * swap 3 4) from Equiv.ext fun x => by
     rcases s5_5 x with rfl | rfl | rfl | rfl | rfl <;> rfl, Perm.sign_mul, Perm.sign_mul,
     sign_swap (by omega), sign_swap (by omega), sign_swap (by omega)]; rfl] at hst
  have eL (i : Fin 2) : A (castAdd 3 i) = snoc ((![sin d, cos d * C] i) • e 0) (![-cos d,
   sin d * C] i) := by
   rcases s5_2 i with rfl | rfl
   exacts [by change capMap m = _; rw [capMap, l, smul_smul, div_mul_cancel₀ _ hr]; rfl,
    (G 0).trans (if_pos rfl)]
  have eR (i : Fin 3) : A (natAdd 2 i) = snoc (sr • e i.succ) 0 :=
   (show A _ = fderiv ℝ capMap m (e i.succ) by rcases s5_3 i with rfl | rfl | rfl <;> rfl).trans
    ((G i.succ).trans (if_neg i.succ_ne_zero))
  have cR (j : Fin 3) (a : E 4) (b : ℝ) : (snoc a b : E 5) (s5_4 (.inr j)) = a j.succ := by
   rcases s5_3 j with rfl | rfl | rfl; exacts [@snoc_castSucc 4 (fun _ => ℝ) b a 1, @snoc_castSucc 4
    (fun _ => ℝ) b a 2, @snoc_castSucc 4 (fun _ => ℝ) b a 3]
  let e23 := (finSumFinEquiv (m := 2) (n := 3)).symm
  have hA : A.det = -(A.submatrix id τ).det := by
   rw [val_neg, Units.val_one, Int.cast_neg, Int.cast_one, neg_one_mul] at hst
   exact neg_eq_iff_eq_neg.1 hst.symm
  rw [X, gu capMap m (gl m) e, show (of _).det = A.det from rfl, hA,
   ← det_reindex_self e23 (A.submatrix id τ),
   show (A.submatrix id τ).reindex e23 e23 =
    fromBlocks !![sin d, -cos d; cos d * C, sin d * C] 0 0 (diagonal fun _ : Fin 3 => sr) from
    s5_aw fun a b => by
     rcases a with i | i <;> rcases b with j | j <;>
      simp only [e23, reindex_apply, symm_symm, submatrix_apply, id_eq, τ, trans_apply, s5_aO]
     · rw [s5_a9, eL i, fromBlocks_apply₁₁]
       rcases s5_2 i with rfl | rfl <;> rcases s5_2 j with rfl | rfl <;> [exact mul_one _; rfl;
        exact mul_one _; rfl]
     · rw [s5_a9, eL i, cR j, fromBlocks_apply₁₂, Matrix.zero_apply, s5_i,
        show e 0 j.succ = 0 from s5_ap j.succ_ne_zero 1, smul_eq_mul, mul_zero]
     · rw [s5_aW, eR i, fromBlocks_apply₂₁, Matrix.zero_apply]
       rcases s5_2 j with rfl | rfl
       exacts [by change sr * e i.succ 0 = 0; rw [show e i.succ 0 = 0 from s5_ap i.succ_ne_zero.symm
        1, mul_zero],
        rfl]
     · rw [s5_aW, eR i, cR j, fromBlocks_apply₂₂, s5_i]
       simp only [e, single_apply, diagonal_apply, smul_eq_mul, mul_ite, mul_one, mul_zero,
        succ_inj, eq_comm],
   s5_a4, Matrix.det_fin_two, det_diagonal, Fin.prod_univ_three]
  simp only [of_apply, cons_val_zero, cons_val_one, sr, g, if_neg (av hy).not_ge,
   show √(J y) = r from rfl, d, C, s5_az]
  linear_combination -(3 / (8 * π ^ 2)) * C * (sin d * r⁻¹) ^ 3 * sin_sq_add_cos_sq d
 simp_rw [show ∀ y, V capMap omega4 y (fun i => single i 1) = g (J y) from hf]
 rw [g4 1 he fun t ht => by
   rw [show g t = _ from if_neg ((by positivity : (0 : ℝ) < 4).trans_le ht).not_ge,
    F ((h31.le.trans one_le_two).trans ((sqrt_sq zero_le_two).symm.trans_le
     (sqrt_le_sqrt ((by ring : (2 : ℝ) ^ 2 = 4).trans_le ht)))), sin_pi]; ring,
  setIntegral_congr_fun measurableSet_Ioi fun r (B : 0 < r) =>
   show r ^ 3 * g (r ^ 2) = -(3 / (8 * π ^ 2)) * (sin (ay r) ^ 3 * deriv ay r) by
    simp only [g, if_neg (sq_pos_of_pos B).not_ge, sqrt_sq B.le]
    rw [s5_aA, mul_div_cancel₀ _ (s5_au 3 B.ne')],
  s5_bd, s5_x zero_le_one fun r hr => by
   rw [show deriv ay r = 0 from (EventuallyEq.deriv_eq (s5_ae (Ioi_mem_nhds
    (h31.trans_le hr)) fun _ (P : _ < _) => F P.le)).trans (deriv_const r π), mul_zero],
  s5_aM (f := fun r => -cos (ay r) + cos (ay r) ^ 3 / 3)
   (f' := fun r => sin (ay r) ^ 3 * deriv ay r) (fun r _ => by
    have d := (hasDerivAt_cos (ay r)).comp r (q.differentiable s5_0 _).hasDerivAt
    exact (d.neg.add ((d.pow 3).div_const 3)).congr_deriv (by
     dsimp only [comp_apply]; push_cast; linear_combination -sin (ay r) * deriv ay r *
      sin_sq_add_cos_sq (ay r)))
   ((((continuous_sin.comp q.continuous).pow 3).mul (q.continuous_deriv s5_1)).intervalIntegrable 0
    1),
  show ay 1 = π from F h31.le, show ay 0 = 0 from a0' (s5_Y 1 16 rfl)]
 simp only [cos_pi, cos_zero, show factorial 1 = 1 from rfl, Nat.cast_one, div_one]
 rw [← s5_af, show 2 * π ^ 2 * -(3 / (8 * π ^ 2)) = -(3 / 4) by
  rw [mul_neg, mul_div_assoc', s5_ao (8 : ℝ), ← div_div, mul_right_comm (2 : ℝ) (π ^ 2) 3,
   mul_div_cancel_right₀ _ (s5_au 2 pi_ne_zero)]; ring]; ring
private abbrev s6_A : Set (E 8) := ed (3 / 4) (5 / 4)
private lemma s6_a {m : ℕ} {x : E m} {r : ℝ} (h : 0 ≤ r) : o x < r ↔ J x < r ^ 2 := by
 rw [← a7, sq_lt_sq, abs_of_nonneg (a6 x), abs_of_nonneg h]
private lemma s6_b {q : E 8} (d : q ∈ s6_A) : q ≠ 0 :=
 fun h => (lt_trans (by norm_num) d.1 : 0 < o q).ne' (h ▸ a4)
private lemma s6_c {f g : E 8 → E 5} {H : ℝ × E 8 → E 5} (b : ContDiffOn ℝ ∞ H (Icc 0 1 ×ˢ s6_A))
 (a : ∀ t ∈ Icc (0 : ℝ) 1, ∀ x ∈ s6_A, H (t, x) ≠ 0) (c : (fun x => H (0,
 x)) = f) (d : (fun x => H (1, x)) = g) : hopfInv f = hopfInv g := c ▸ d ▸ hopfInv_homotopy b a
private lemma s6_e {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] {m : ℕ} {f : X → E m} {g : X
 → ℝ} (a : ContDiff ℝ ∞ f) (b : ContDiff ℝ ∞ g) : ContDiff ℝ ∞ fun x => @snoc m (fun _ => ℝ) (f x)
 (g x) := contDiff_pi.2 (lastCases (by simpa only [snoc_last] using b) fun i => (funext fun x =>
  (@snoc_castSucc m (fun _ => ℝ) (g x) (f x) i).symm) ▸ (s1t ℝ ℝ i).comp a)
private lemma s6_g {f g : E 8 → E 5} (d : ContDiffOn ℝ ∞ f s6_A)
 (c : ∀ x ∈ s6_A, f x ≠ 0) (a : ∀ x ∈ s6_A, f x = g x) : hopfInv f = hopfInv g := s6_c (H
 := fun p => (1 - p.1) • f p.2 + p.1 • g p.2) ((d.comp contDiffOn_snd fun _ p => p.2).congr
  fun _ q => by dsimp only [comp_apply]; rw [← a _ q.2, ← add_smul, sub_add_cancel, one_smul])
  (fun _ _ x b => by simp [← a x b, ← add_smul, c x b]) (by ext; simp) (by ext; simp)
private def s6_l (m : ℕ) (d : ℝ) : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ := diagonal fun k => if k =
 0 then d else 1
private lemma s6_m {m : ℕ} (L : E (m + 1) →ₗ[ℝ] E (m + 1)) (d : ℝ) (h : ∀ v, L v = update v 0 (d * v
 0)) : LinearMap.det L = d := by
 rw [← det_toMatrix', show toMatrix' L = s6_l m d from Matrix.ext fun i j => by
  rw [toMatrix'_apply, h, s6_l, diagonal_apply]; by_cases a : i = 0
  · subst a; by_cases b : j = 0 <;> simp [b, eq_comm]
  · rw [update_of_ne a]; rcases eq_or_ne i j with rfl | b
    exacts [by simp [a], by simp [b]],
  s6_l, det_diagonal, Fin.prod_univ_succ]; simp
private lemma s6_o {m : ℕ} (N : E (m + 1) →ₗ[ℝ] E (m + 1)) (C0 : LinearMap.det N ≠ 0) : ∃ (d : ℝ)
 (Q0 : ℝ → E (m + 1) →ₗ[ℝ] E (m + 1)), (d = 1 ∨ d = -1) ∧ ContDiff ℝ ∞ (fun p : ℝ × E (m + 1) =>
 Q0 p.1 p.2) ∧ (∀ t v, v ≠ 0 → Q0 t v ≠ 0) ∧ Q0 0 = N ∧ ∀ v, Q0 1 v = update v 0 (d * v 0) := by
 set M := toMatrix' N; have C : M.det ≠ 0 := by rwa [det_toMatrix']
 let I (A B : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ) := ∃ P : ℝ → Matrix _ _ ℝ,
  (∀ i j, ContDiff ℝ ∞ fun t => P t i j) ∧ P 0 = A ∧ P 1 = B ∧ ∀ t ∈ Icc (0 : ℝ) 1, (P t).det ≠ 0
 have O A (h : A.det ≠ 0) : I A A := ⟨fun _ => A, fun _ _ => s1d, rfl, rfl,
  fun _ _ => h⟩
 have K {f g h q} : I f g → I h q → I (f * h) (g * q) := by
  rintro ⟨P, a, rfl, rfl, b⟩ ⟨c, d, rfl, rfl, e⟩
  exact ⟨fun t => P t * c t, fun i j => by
   simpa only [mul_apply] using ContDiff.sum fun k _ => (a i k).mul (d k j), rfl, rfl,
  fun t x => by rw [det_mul]; exact mul_ne_zero (b t x) (e t x)⟩
 have R : I 1 1 := O 1 (by simp)
 have l {u v : Fin (m + 1)} (r : u ≠ v) (c : ℝ) : I (transvection u v c) 1 :=
  ⟨fun s => transvection u v ((1 - s) * c), fun _ _ => contDiff_const.add (by
   simp only [Matrix.single_apply]; split_ifs
   exacts [(contDiff_const.sub contDiff_id).mul contDiff_const, contDiff_const]), by simp, by simp,
  fun _ _ => by rw [Matrix.det_transvection_of_ne _ _ r]; exact one_ne_zero⟩
 have F (L : List (TransvectionStruct (Fin (m + 1)) ℝ)) : I (L.map
  TransvectionStruct.toMatrix).prod 1 := by
  induction L with
  | nil => exact R
  | cons t _ ih => rcases t with ⟨_, _, r, c⟩; simpa using K (l r c) ih
 have A (u v : Fin (m + 1)) (c : ℝ) (x : E (m + 1)) (a) : toLin' (transvection u v c) x a = x a + if
  a = u then c * x v else 0 := by
  rw [transvection, toLin'_apply, Matrix.add_mulVec, Matrix.one_mulVec]
  simp [Matrix.mulVec, dotProduct, Matrix.single_apply, ite_mul, ite_and, eq_comm]
 have P {j : Fin (m + 1)} (r : 0 ≠ j) : I (diagonal fun k => if k = 0 ∨ k = j then -1 else 1) 1
  := by
  let w := transvection 0 j (-1 : ℝ) * transvection j 0 1 * transvection 0 j (-1)
  have f : I w 1 := by simpa using K (K (l r (-1)) (l r.symm 1)) (l r (-1))
  have G (x : E (m + 1)) (a) : toLin' w x a = if a = 0 then -x j else if a = j then x 0 else x a :=
   by
    simp only [w, Matrix.toLin'_mul, LinearMap.comp_apply, A]
    by_cases n : a = 0; · simp [n, r, r.symm]
    by_cases q : a = j <;> simp [n, q, r.symm]
  simpa only [mul_one, show w * w = diagonal fun i => if i = 0 ∨ i = j then -1 else 1 from
   toLin'.injective (LinearMap.ext fun x => funext fun a => by
    simp only [Matrix.toLin'_mul, LinearMap.comp_apply, G]
    rw [toLin'_apply, Matrix.mulVec_diagonal]
    by_cases n : a = 0; · simp [n, r, r.symm]
    by_cases q : a = j <;> simp [n, q, r.symm])] using K f f
 obtain ⟨L, H, D, p⟩ := Matrix.Pivot.exists_list_transvec_mul_diagonal_mul_list_transvec M
 have y i : D i ≠ 0 := fun h => C (by
  rw [p, det_mul, det_mul, det_diagonal, prod_eq_zero (mem_univ i) h, mul_zero, zero_mul])
 have X : I (diagonal fun i => |D i|) 1 := ⟨fun s => diagonal fun i => (1 - s) * |D i| + s,
  fun _ _ => by
   simp only [diagonal_apply]; split_ifs
   exacts [((contDiff_const.sub s1u).mul s1d).add s1u, s1d],
  by ext; simp [diagonal_apply], by ext; simp [diagonal_apply, one_apply], fun s hs => by
   rw [det_diagonal, Finset.prod_ne_zero_iff]; exact fun i _ => (hs.1.eq_or_lt.elim
    (fun e => by simpa [← e] using abs_pos.2 (y i))
    fun q => add_pos_of_nonneg_of_pos (s1p (sub_nonneg.2 hs.2) (s1w _)) q).ne'⟩
 let z (i : Fin (m + 1)) : ℝ := if 0 < D i then 1 else -1
 have e i : z i = 1 ∨ z i = -1 := by dsimp only [z]; split_ifs; exacts [inl rfl, inr rfl]
 let g (j : Fin m) (k : Fin (m + 1)) : ℝ := if k = 0 ∨ k = j.succ then z j.succ else 1
 have S (s : Finset (Fin m)) : I (diagonal fun k => ∏ j ∈ s, g j k) 1 := Finset.induction_on s
  (by simpa using R) fun j s hj ih => by
   simpa only [Finset.prod_insert hj, ← diagonal_mul_diagonal, mul_one] using K (if h : z
    j.succ = 1 then by simpa [g, h] using R
     else by simpa only [g, (e j.succ).resolve_left h] using P (Fin.succ_ne_zero j).symm) ih
 let d : ℝ := ∏ i, z i; have dd : d = 1 ∨ d = -1 := prod_induction z (· ∈ ({1, -1} : Set ℝ))
  (by rintro _ _ (rfl | rfl) (rfl | rfl) <;> simp) (inl rfl) fun i _ => e i
 have B : I (diagonal z) (s6_l m d) := by
  simpa only [one_mul, show (diagonal fun k => ∏ j, g j k) * s6_l m d = diagonal z by
   rw [s6_l, diagonal_mul_diagonal]; refine congrArg diagonal (funext (cases ?_ fun _ => ?_))
   · simp only [g, true_or, ↓reduceIte, d, Fin.prod_univ_succ, mul_left_comm _ (z 0),
      ← Finset.prod_mul_distrib]
     rw [Finset.prod_eq_one fun j _ => by rcases e j.succ with h | h <;> simp [h], mul_one]
   · simp only [g, Fin.succ_ne_zero, false_or, succ_inj, mul_one, Finset.prod_ite_eq,
      s1v, ↓reduceIte]] using K (S Finset.univ)
   (O (s6_l m d) (by
    rw [s6_l, det_diagonal, Fin.prod_univ_succ]; rcases dd with h | h <;> simp [h]))
 have dz : diagonal D = (diagonal fun i => |D i|) * diagonal z := by
  rw [diagonal_mul_diagonal]; congr 1; ext i
  rcases lt_or_gt_of_ne (y i) with h | h <;> simp [z, h, h.not_gt, abs_of_pos, abs_of_neg]
 obtain ⟨a, b, c, e, f⟩ : I M (s6_l m d) := by
  simpa only [← p, ← dz, one_mul, mul_one] using K (K (F L) (K X B)) (F H)
 exact ⟨d, fun t => toLin' (a (as 0 1 t)), dd, contDiff_pi.2 fun i => by
   simpa only [toLin'_apply, Matrix.mulVec, dotProduct, comp_apply] using ContDiff.sum
    fun j _ => (((b i j).comp (ad 0 1)).comp contDiff_fst).mul
     ((s1t ℝ ℝ j).comp s13),
  fun t v k q => k (((End.isUnit_iff _).1 ((isUnit_iff_isUnit_det _).2
   (by rw [LinearMap.det_toLin']; exact (f _ ⟨am 0 1 t, aj 0 1 t⟩).isUnit))).1
   (q.trans (map_zero _).symm)),
  by simp [aa one_pos le_rfl, c, M], fun v => funext fun i => by
   by_cases h : i = 0 <;> simp [ag one_pos le_rfl, e, s6_l, toLin'_apply,
    Matrix.mulVec_diagonal, h]⟩
private lemma s6_r {G : E 8 → ℝ → E 5} {L : E 5 ≃L[ℝ] E 5} {f : E 4 →L[ℝ] ℝ} {d e : E 8 → E 4} (p :
 ∀ q, ‖d q‖ ≤ ‖q‖) {b j M a c : ℝ} (r : 0 < j) (B : 1 ≤ M) (C : 1 + ‖f‖ ≤ a) (S : c ≤ 1 / 2) (u : c
 ≤ j / (256 * a ^ 2 * M)) (F : ∀ z, j * ‖z‖ ≤ ‖L z‖) (v : ∀ q s, ‖q‖ ≤ 2 → |s - b| ≤ 1 → ‖G q s - L
 (snoc (e q) (s - b + f (d q)))‖ ≤ M * (‖q‖ ^ 2 + (s - b) ^ 2)) {q : E 8} {s : ℝ} (U : ‖q‖ ≤ c) (X
 : |s - b| ≤ c) (D : (q ≠ 0 ∧ 1 / 16 ≤ o (e q) / o q) ∨ (0 < |s - b| ∧ 2 * a * ‖q‖ ≤ |s - b|)) : ∀ t
 ∈ Icc (0 : ℝ) 1, (1 - t) • G q s + t • L (snoc (e q) (s - b + f (d q))) ≠ 0 := by
 set w := s - b; set z : E 5 := snoc (e q) (w + f (d q))
 have m := s1n q; have m0 := one_pos.le.trans B
 have y : 1 ≤ a := by linarith [s1n f]
 have A := one_le_pow₀ (n := 2) y; have g : 256 * (a ^ 2 * (M * c)) ≤ j := by linarith [(s1R
  (mul_pos (mul_pos (by norm_num) (one_pos.trans_le A)) (one_pos.trans_le B))).1 u]
 intro t H h0; refine ((v q s (by linarith) (by linarith)).trans_lt ((?_ :
  _ < j * ‖z‖).trans_le (F z))).not_ge ?_
 · by_cases k : 2 * a * ‖q‖ ≤ |w| ∧ 0 < |w|
   · have T : |f (d q)| ≤ a * ‖q‖ := (f.le_opNorm _).trans
      (mul_le_mul (by linarith) (p q) (s1n _) (by linarith))
     have x := (abs_sub (w + f (d q)) (f (d q))).trans (add_le_add
      (by simpa only [z, snoc_last, norm_eq_abs] using norm_le_pi_norm z (last 4)) T)
     rw [add_sub_cancel_right] at x; have l : ‖q‖ ^ 2 + w ^ 2 ≤ 2 * c * |w| := by
      have R : ‖q‖ ≤ |w| := by linarith [k.1, le_mul_of_one_le_left m (by linarith :
       1 ≤ 2 * a)]
      rw [sq, ← sq_abs w, sq]
      linarith [s1l X k.2.le, mul_le_mul U R m (m.trans U)]
     linarith [s1a l m0, mul_lt_mul_of_pos_right
      (by linarith [le_mul_of_one_le_left (s1p m0 (m.trans U)) A] :
       2 * (M * c) < j / 2) k.2, s1a (by linarith :
       |w| ≤ 2 * ‖z‖) r.le]
   · obtain ⟨n, I⟩ := D.resolve_right fun h => k ⟨h.2, h.1⟩; have N : o (e q) ≤ 2 * ‖z‖ := (bo (e
      q)).trans ((s1l (sqrt_le_iff.2 (by norm_num)) (s1n _)).trans
      (s1a ((s1q (s1n z)).2 fun i => by
       simpa only [z, snoc_castSucc] using norm_le_pi_norm z i.castSucc) two_pos.le))
     have l : ‖q‖ ^ 2 + w ^ 2 ≤ 5 * a ^ 2 * (c * ‖q‖) := (show _ ≤ 5 * a ^ 2 * (‖q‖ * ‖q‖) by
      linarith [le_mul_of_one_le_left (s1S ‖q‖) A, sq_abs w ▸ s14
       (s1w w) (le_of_not_gt fun h => k ⟨h.le, lt_of_le_of_lt
        (s1p (by linarith) m) h⟩) 2]).trans (s1a
      (s1l U m) (s1p (by norm_num) (s1S a)))
     linarith [s1a l m0, mul_lt_mul_of_pos_right (by
       linarith : 5 * (a ^ 2 * (M * c)) < j / 32) (norm_pos_iff.2 n),
      s1a (by linarith [ak q, (s1R (a8 n)).1 I] :
       ‖q‖ ≤ 32 * ‖z‖) r.le]
 · refine (congrArg norm (show L z = (1 - t) • (L z - G q s) by
    rw [smul_sub, sub_smul, one_smul, sub_sub, add_comm, h0, sub_zero])).le.trans ?_
   rw [norm_smul, norm_eq_abs, abs_of_nonneg (sub_nonneg.2 H.2), norm_sub_rev]
   exact s1C (s1n _) (sub_le_self 1 H.1)
private lemma s6_s {L : E 5 →ₗ[ℝ] E 5} {d : ℝ} (hd : d = 1 ∨ d = -1) {P : ℝ → E 5 →ₗ[ℝ] E 5} (G :
 ContDiff ℝ ∞ fun p : ℝ × E 5 => P p.1 p.2) (H : ∀ t v, v ≠ 0 → P t v ≠ 0) (I : P 0 = L) (M : ∀ v, P
 1 v = update v 0 (d * v 0)) : (∫ y : E 4, V (L ∘ capMap) omega4 y (fun i => single i 1)) = -d := by
 let a (i : Fin 4) : E 4 := single i 1; let F (z : E 5) : E 5 := P (z 0) (capMap (dt 4 z))
 have n : ContDiff ℝ ∞ F := G.comp ((s1t ℝ ℝ 0).prodMk (di.comp (dt 4).contDiff))
 have b y : capMap y ≠ 0 := fun h => by simpa [h, a4] using gl y
 obtain ⟨l, N⟩ := c4 isOpen_univ n.contDiffOn fun _ _ => H _ _ (b _)
 obtain ⟨r, s⟩ := gb isOpen_univ (l.mono fun _ _ => trivial) fun z _ => N z trivial
 set c := f3 fun t => g6 t (V F omega4); have S {y : E 4} (e : 3 / 16 < o y) : c y = 0 := by
  ext v; rw [ex (v := v) fun w => (((c7 (cons (cons 1 0) fun i =>
   cons 0 (w i))).continuous.comp ((contDiffOn_univ.1 l).continuous.comp (bn.continuous.comp
    (continuous_id.prodMk (s1c (y := y)))))).continuousOn.congr
   fun _ _ => by simp [fz, c7])]
  refine (integral_congr fun t _ => ?_).trans integral_zero; rw [fz, al]
  have U : (fun x => F (cons t x)) =ᶠ[𝓝 y] fun _ => P t (snoc 0 1) := s1f
   ((isOpen_Ioi.preimage a0).mem_nhds e) fun _ (z : 3 / 16 < _) => congrArg (P t) (co z.le)
  have k := congrArg (· (v 0)) ((ar n.contDiffOn univ_mem).hasFDerivAt.comp y (b9 t y)).fderiv.symm
  rw [coe_comp, comp_apply, show l9 _ (v 0) = cons 0 (v 0) from
   funext (cases rfl fun _ => rfl)] at k
  exact (omega4 _).toAlternatingMap.map_coord_zero 1 (by
   change fderiv ℝ F (cons t y) (cons 0 (v 0)) = 0; rw [k]
   change fderiv ℝ (fun z => F (cons t z)) y (v 0) = 0; rw [U.fderiv_eq, fderiv_const_apply]; rfl)
 have A v : o (P 1 v) = o v := congrArg sqrt (sum_congr rfl fun i _ => by
  rw [M]; by_cases h : i = 0
  exacts [by subst h; rw [update_self, mul_pow]; rcases hd with rfl | rfl <;> norm_num,
   by rw [update_of_ne h]])
 have B (y : E 4) : W c y a = d * V capMap omega4 y a - V (L ∘ capMap) omega4 y a := by
  have m t : dv t (V F omega4) y = V (P t ∘ capMap) omega4 y := (bk (b9 t y).differentiableAt (ar
   n.contDiffOn univ_mem) omega4).symm
  have T : V (P 1 ∘ capMap) omega4 y a = d * V capMap omega4 y a := by
   let g := (P 1).toContinuousLinearMap; change V (⇑g ∘ capMap) omega4 y a = _
   rw [bk (ar di.contDiffOn univ_mem) g.differentiableAt omega4]
   simp only [al, omega4, ContinuousAlternatingMap.smul_apply, smul_eq_mul]
   change _ * (V (P 1) (cp 4) (capMap y) fun i => fderiv ℝ capMap y (a i)) = _
   rw [ei (P 1) A, s6_m (P 1) d M]; simp [mul_left_comm]
  simpa only [one_mul, one_smul, ContinuousAlternatingMap.sub_apply, m, T, I] using congrArg (· a)
   (s 1 y trivial)
 have D (f : E 4 → E 5) (k : ContDiff ℝ ∞ f) (C : ∀ y, f y ≠ 0) (z : E 5) (u : ∀ {y}, 3 / 16 < o y →
  f y = z) : Integrable fun y => V f omega4 y a := e7 (contDiffOn_univ.1 (ah.1 (c4 isOpen_univ
  k.contDiffOn fun _ _ => C _).1 a)).continuous (R := 1) fun y e => by
    rw [ff (s1f ((isOpen_Ioi.preimage a0).mem_nhds (lt_of_lt_of_le (by norm_num)
     (e.trans (ak y)))) fun _ => u)]; rfl
 let X (j : Fin 4) (y : E 4) : ℝ := (-1 : ℝ) ^ j.1 * c y (j.removeNth a)
 have q := gk X (half_pos one_pos)
  (fun j => (contDiff_const.mul (contDiffOn_univ.1 (ah.1 r _))).of_le (by simp))
  fun j y e => by simp [X, S (lt_of_lt_of_le (by norm_num) (e.trans (ak y)))]
 rw [integral_congr_ae (of_forall fun y => ((bp (ar r univ_mem) a ▸ sum_congr rfl fun j _ =>
  fderiv_const_mul (ar (ah.1 r _) univ_mem) ((-1 : ℝ) ^ j.1) ▸ rfl : (∑ j, fderiv ℝ (X j) y (a j)) =
  _)).trans (B y))] at q
 rw [integral_sub ((D _ di b _ fun e => co e.le).const_mul d) (D (L ∘ capMap)
  (L.toContinuousLinearMap.contDiff.comp di)
  (fun _ => I ▸ H 0 _ (b _)) _ fun e => congrArg L (co e.le)), integral_const_mul,
  integral_pullbackM_capMap] at q; linarith only [q]
private lemma hopfInv_genWhitehead (C A : E 5 ≃L[ℝ] E 5) {F : ℝ → E 5} (hp : ContDiff ℝ ∞ F) (b2 : ∀
 s, F s ≠ 0) (b4 : ∀ s ≤ -5 / 8, F s = C (snoc 0 1)) (b8 : ∀ s, 5 / 8 ≤ s → F s = A
 (snoc 0 1)) : ∃ d1 d2 : ℝ, (d1 = 1 ∨ d1 = -1) ∧ (d2 = 1 ∨ d2 = -1) ∧ hopfInv (fun q => if o (K q) <
 1 / 4 then C (capMap (K q)) else if o (O q) < 1 / 4 then A (capMap (O q)) else F (ao q)) = 2 * d1 *
 d2 := by
 set l : E 8 → E 5 := fun q => if o (K q) < 1 / 4 then C (capMap (K q)) else if o (O q) < 1 / 4 then
  A (capMap (O q)) else F (ao q)
 let S : E 8 →L[ℝ] E 4 := ContinuousLinearMap.pi fun i => proj (castAdd 4 i)
 let I : E 8 →L[ℝ] E 4 := ContinuousLinearMap.pi fun i => proj (natAdd 4 i)
 have h8 (L : E 5 ≃L[ℝ] E 5) : ContDiff ℝ ∞ (L ∘ capMap) ∧ (∀ y, (L ∘ capMap) y ≠ 0) ∧ (ContDiffOn ℝ
  ∞ (V (L ∘ capMap) omega4) univ ∧ ∀ x ∈ univ, W (V (L ∘ capMap) omega4) x = 0) ∧ ∀ {y}, 3 / 16 < o
  y → V (L ∘ capMap) omega4 y = 0 := by
  have hc := L.contDiff.comp di; have hn y : (L ∘ capMap) y ≠ 0 := fun h => by
   simpa [L.injective (h.trans L.map_zero.symm), a4] using gl y
  exact ⟨hc, hn, c4 isOpen_univ hc.contDiffOn fun _ _ => hn _, fun y0 => ff (s1f
   ((isOpen_Ioi.preimage a0).mem_nhds y0) fun _ (h : 3 / 16 < _) => congrArg L (co h.le))⟩
 obtain ⟨bf, bl, h4, G⟩ := h8 C; obtain ⟨bw, c6, h5, H⟩ := h8 A
 set g := V (C ∘ capMap) omega4; set n := V (A ∘ capMap) omega4
 have sf {q} (D : q ∈ s6_A) {u v : E 4} (e : J u + J v = J q) (h : o u < 1 / 4) : 5 /
  8 * J q ≤ J v - J u ∧ 1 / 4 < o v := by
  have f0 := a7 q ▸ pow_lt_pow_left₀ (show 3 / 4 < o q from D.1) (by norm_num) two_ne_zero
  have hu := (s6_a (by norm_num)).1 h
  exact ⟨by linarith only [e, f0, hu], lt_of_not_ge fun af => by
   linarith only [e, f0, hu, a7 v ▸ s14 (a6 v) af 2]⟩
 have op {U : Set ℝ} (h : IsOpen U) (p : E 8 →L[ℝ] E 4) := h.preimage (a0.comp p.continuous)
 have h9 {q} (h : o (K q) < 1 / 4) : l =ᶠ[𝓝 q] (C ∘ capMap) ∘ I := s1f
  ((op isOpen_Iio I).mem_nhds h) fun _ (b : o (K _) < 1 / 4) => if_pos b
 have hd {q} (D : q ∈ s6_A) (h : o (O q) < 1 / 4) : l =ᶠ[𝓝 q] (A ∘ capMap) ∘ S :=
  s1f (((op isOpen_Iio S).inter (op isOpen_Ioi I)).mem_nhds ⟨h, (sf D (bu q) h).2⟩)
  fun _ ⟨(a : o (O _) < 1 / 4), (b : 1 / 4 < o (K _))⟩ => by
   dsimp only [l]; rw [if_neg b.not_gt, if_pos a]; rfl
 have hg {q} (D : q ∈ s6_A) (a : 3 / 16 < o (O q)) (b : 3 / 16 < o (K q)) : l =ᶠ[𝓝 q]
  F ∘ ao := s1f (((ce _ _).inter ((op isOpen_Ioi S).inter
  (op isOpen_Ioi I))).mem_nhds ⟨D, a, b⟩) fun z ⟨hz, ha, hb⟩ => by
   dsimp only [l, comp_apply]; split_ifs with c1 c2
   exacts [(congrArg C (co hb.le)).trans (b4 _ ((s1x (av (s6_b hz))).2
     (by linarith only [(sf hz ((add_comm _ _).trans (bu z)) c1).1]))).symm,
    (congrArg A (co ha.le)).trans (b8 _ ((s1R (av (s6_b hz))).2 (sf hz (bu z) c2).1)).symm,
     rfl]
 have m3 {r : ℝ} (h : ¬r < 1 / 4) : 3 / 16 < r := lt_of_lt_of_le (by norm_num) (not_lt.1 h)
 have da : ContDiffOn ℝ ∞ l (s6_A) := fun q D => if t : o (K q) < 1 / 4 then ((bf.comp
  I.contDiff).contDiffAt.congr_of_eventuallyEq (h9 t)).contDiffWithinAt else if M : o (O q) < 1 / 4
  then ((bw.comp S.contDiff).contDiffAt.congr_of_eventuallyEq (hd D M)).contDiffWithinAt else
  ((hp.contDiffAt.comp q (dd.contDiffAt (isOpen_ne.mem_nhds (s6_b D)))).congr_of_eventuallyEq (hg D
  (m3 M) (m3 t))).contDiffWithinAt
 let m : Y 8 4 := fun x => V I g x + V S n x
 have T := bm isOpen_univ I.contDiff.contDiffOn h4.1 fun _ _ => trivial
 have U := bm isOpen_univ S.contDiff.contDiffOn h5.1 fun _ _ => trivial
 have hl (x : E 8) : W m x = 0 := by
  rw [dx (ar T univ_mem) (ar U univ_mem), b7 I.contDiff.contDiffAt (h4.1.contDiffAt univ_mem), b7
   S.contDiff.contDiffAt (h5.1.contDiffAt univ_mem), cs (β := 0) (h4.2 _ trivial), cs (β := 0) (h5.2
   _ trivial)]; ext; simp [al]
 obtain ⟨β, hb, z3⟩ := g1 isOpen_univ (0 : E 8) (fun _ _ _ _ => trivial) m (T.add U) fun x _ => hl
  x
 have z0 {k} (w : Fin k → E 4) : (0 : ip 4 k) w = 0 := rfl
 have ho q (D : q ∈ s6_A) : V l omega4 q = m q := by
  have hw (pr : E 8 →L[ℝ] E 4) {f : E 4 → E 5} (hf : ContDiff ℝ ∞ f) (e : l =ᶠ[𝓝 q] f ∘ pr) :
   V l omega4 q = V pr (V f omega4) q :=
   (ContinuousAlternatingMap.ext fun _ => by simp only [al, e.fderiv_eq, e.self_of_nhds]).trans (bk
    pr.differentiableAt (ar hf.contDiffOn univ_mem) omega4)
  by_cases t : o (K q) < 1 / 4
  · rw [hw I bf (h9 t)]; ext; simp only [m, ContinuousAlternatingMap.add_apply, al, H (lt_trans (by
    norm_num) (sf D ((add_comm _ _).trans (bu q)) t).2 : 3 / 16 < o (S q)), z0, add_zero]; rfl
  by_cases M : o (O q) < 1 / 4
  · rw [hw S bw (hd D M)]; ext; simp only [m, ContinuousAlternatingMap.add_apply, al,
     G (m3 t : 3 / 16 < o (I q)), z0, zero_add]; rfl
  have du w : fderiv ℝ l q w = fderiv ℝ ao q w • deriv F (ao q) := by
   rw [(hg D (m3 M) (m3 t)).fderiv_eq, ((ar hp.contDiffOn univ_mem).hasDerivAt.hasFDerivAt.comp q
    (ar dd (isOpen_ne.mem_nhds (s6_b D))).hasFDerivAt).fderiv]; rfl
  ext v; simp only [m, ContinuousAlternatingMap.add_apply, al, G (m3 t : 3 / 16 < o (I q)),
   H (m3 M : 3 / 16 < o (S q)), z0, add_zero, du]
  let c i := fderiv ℝ ao q (v i); let fv i := c i • deriv F (ao q)
  by_cases c0 : c 0 = 0
  · exact (omega4 _).toAlternatingMap.map_coord_zero (m := fv) 0 (by simp [fv, c0])
  have he := (omega4 (l q)).map_update_smul fv 1 (c 1 / c 0) (fv 0)
  rwa [show (c 1 / c 0) • fv 0 = fv 1 by rw [smul_smul, div_mul_cancel₀ _ c0], update_eq_self,
   show (omega4 (l q)) (update fv 1 (fv 0)) = 0 from (omega4 _).toAlternatingMap.map_eq_zero_of_eq _
    (i := 1) (j := 0) (by rw [update_self, update_of_ne zero_ne_one]) one_ne_zero, smul_zero]
   at he
 set R : Y 8 7 := Z β m; have h3 : ContDiff ℝ ∞ R := contDiffOn_univ.1 (b3 hb (T.add U))
 let B (x : E 8) : ℝ := 1 - is (o x - 1)
 have hu {x : E 8} (h : o x ≤ 7 / 8) : B x = 1 := sub_eq_self.2 (gx (by linarith only [h]))
 have a1 : ContDiff ℝ ∞ B := contDiff_iff_contDiffAt.2 fun x =>
  if P : o x < 3 / 4 then bh s1b ((isOpen_Iio.preimage a0).mem_nhds P) fun _ (h : o _ <
   3 / 4) => hu (h.le.trans (by norm_num))
  else contDiffAt_const.sub (ji.contDiffAt.comp x ((a9 fun h => P (by rw [h, a4]; norm_num)).sub
   s1b))
 let d (i : Fin 8) : E 8 := single i 1; let N (i : Fin 4) : E 4 := single i 1
 have kc {u : Y 8 7} (q : ContDiff ℝ ∞ u) (i : Fin 8) : ContDiff ℝ ∞ fun y => ck u y i :=
  contDiff_const.mul ((c7 (i.removeNth d)).contDiff.comp q)
 let X (i : Fin 8) (x : E 8) : ℝ := B x * ck R x i
 have h7 := gk X two_pos (fun i => (a1.mul (kc h3 i)).of_le (by simp)) fun _ x P =>
  mul_eq_zero_of_left (sub_eq_zero.2 (gy (by linarith only [P.trans (ak x)])).symm) _
 let sw : Perm (Fin 8) := swap 0 4 * (swap 1 5 * (swap 2 6 * swap 3 7))
 have z8 : sign sw = 1 := by simp [sw, Perm.sign_mul]
 have z9 (i : Fin 4) : sw (castAdd 4 i) = natAdd 4 i := by fin_cases i <;> rfl
 have x1 (j : Fin 4) : sw (natAdd 4 j) = castAdd 4 j := by fin_cases j <;> rfl
 have ac {q} (p : E 8 →L[ℝ] E 4) (et : Y 4 q) (x) (f : Fin (q + q) → E 8) (k) (hk : p (f k) = 0) :
  Z (V p et) (V p et) x f = 0 := (congrArg (· f) (f4 p et et x).symm).trans ((Z et et (p
  x)).toAlternatingMap.map_coord_zero k (by rw [p.hasFDerivAt.fderiv]; exact hk))
 have r3 {k} {y : E k} (h : ¬3 / 16 < o y) : J y ≤ 9 / 256 := by
  simpa only [a7] using (pow_le_pow_left₀ (a6 y) (not_lt.1 h) 2).trans_eq (by norm_num)
 have e0 (x : E 8) : (∑ i, fderiv ℝ (X i) x (d i)) = 2 * (n (O x) N * g (K x) N) - dj (o x - 1) * ∑
  i, ck R x i * (x i / o x) := by
  have db (i : Fin 8) : fderiv ℝ B x (d i) = -dj (o x - 1) * (x i / o x) := by
   by_cases P : x = 0
   · subst P; rw [EventuallyEq.fderiv_eq (s1f ((isOpen_Iio.preimage a0).mem_nhds (by
     rw [a4]; norm_num : o (0 : E 8) < 3 / 4)) fun _ (h : o _ < 3 / 4) => hu (h.le.trans (by
     norm_num)))]; simp
   have dr : HasFDerivAt (fun y : E 8 => o y - 1) _ x := ((hasDerivAt_sqrt (av
    P).ne').comp_hasFDerivAt x (by simpa only [sub_zero] using cq x 0)).sub_const 1
   refine (congrArg (· (d i)) ((hasFDerivAt_const (1 : ℝ) x).sub ((eb (o x - 1)).comp_hasFDerivAt
    x dr)).fderiv).trans ?_
   simp [d, single_apply, show √(J x) = o x from rfl, mul_inv_rev, mul_assoc (o x)⁻¹,
    div_eq_inv_mul]
  have hi (u : E 8 → ℝ) (q1 : DifferentiableAt ℝ u x) (i) {r}
   (q2 : fderiv ℝ B x (d i) = -dj (o x - 1) * r) : fderiv ℝ (fun y => B y * u y) x (d i) =
   B x * fderiv ℝ u x (d i) - dj (o x - 1) * (u x * r) :=
   (congrArg (· (d i)) ((ar a1.contDiffOn univ_mem).hasFDerivAt.mul q1.hasFDerivAt).fderiv).trans
    (by simp only [smul_apply, add_apply, smul_eq_mul, q2]; ring)
  have ec : Z (V S n) (V I g) x d = n (O x) N * g (K x) N := by
   rw [l8 (V S n) (V I g) x d fun w ⟨j, hj⟩ => (g (I x)).toAlternatingMap.map_coord_zero j (by
    rw [I.hasFDerivAt.fderiv]; exact funext fun r =>
     single_eq_of_ne (i := w j) (ne_of_val_ne (by rw [Fin.val_natAdd]; omega)) 1), al, al]
   exact congrArg₂ (· * ·) (congrArg (n (O x)) (funext fun _ => by
     rw [S.hasFDerivAt.fderiv]; ext; simp [S, d, N, single_apply, ext_iff]))
    (congrArg (g (K x)) (funext fun _ => by
     rw [I.hasFDerivAt.fderiv]; ext; simp [I, d, N, single_apply, ext_iff]))
  have ej : Z (V I g) (V S n) x d = Z (V S n) (V I g) x d := by
   rw [ax, ax]; exact congrArg (_ * ·) (sum_equiv (Equiv.mulRight sw) _ _ fun _ => by
    simp only [coe_mulRight, Perm.coe_mul, comp_apply, Perm.sign_mul, z8, mul_one, z9, x1,
     mul_comm (V I g x _)])
  have p0 {p q} (o0 : p + 1 = q) (u : Y 8 p) (v w : Y 8 q) : let z y := v y + w y
   DifferentiableAt ℝ u x → DifferentiableAt ℝ z x → W z x = 0 → (o0 ▸ W u x : ip 8 q) = z x →
   ∀ (f : Fin (p + q + 1) → E 8) (r : Fin (q + q) → E 8), (∀ i, f ⟨i.1, by omega⟩ = r i) →
   Z v v x r = 0 → Z w w x r = 0 → Z v w x r = Z w v x r → ∀ {t}, Z w v x r = t →
   W (Z u z) x f = 2 * t := by
   subst o0; intro z a b c e f r k q1 q2 q3 _ q4
   rw [dk a b, d8 (b := (0 : Y 8 (p + 2))) rfl c, fh, smul_zero, add_zero, d8 e rfl, dq,
    show f ∘ finCongr _ = r from funext k]
   simp only [z, ax, ContinuousAlternatingMap.add_apply, add_mul, mul_add, sum_add_distrib]
   simp only [← ax, q1, q2, q3, q4]; ring
  have w0 : W R x d = _ := p0 (p := 3) (q := 4) rfl β (V I g) (V S n) (ar hb univ_mem)
   (ar (T.add U) univ_mem) (hl x) (z3 x trivial) d d (fun _ => rfl)
   (ac I g x d 0 (funext fun _ => single_eq_of_ne (i := 0) (ne_of_val_ne (by simp)) 1))
   (ac S n x d 4 (funext fun r => single_eq_of_ne (i := 4) (ne_of_val_ne r.2.ne) 1)) ej ec
  rw [sum_congr rfl fun i _ => hi (fun y => ck R y i) (ar (kc h3 i).contDiffOn univ_mem) i (db i),
   sum_sub_distrib, ← mul_sum, ← mul_sum]
  refine congrArg (· - _) ((congrArg (B x * ·) ((mc (ar h3.contDiffOn univ_mem)).trans w0)).trans
   ?_)
  by_cases M : 3 / 16 < o (O x); · rw [H M, z0, zero_mul, mul_zero, mul_zero]
  by_cases t : 3 / 16 < o (K x); · rw [G t, z0, mul_zero, mul_zero, mul_zero]
  rw [hu (le_of_not_gt fun q => by
   linarith only [bu x, r3 M, r3 t, a7 x ▸ pow_lt_pow_left₀ q (by norm_num) two_ne_zero]), one_mul]
 have ev : Integrable fun x : E 8 => 2 * (n (O x) N * g (K x) N) := e7 (continuous_const.mul (((ah.1
  h5.1 N).continuousOn.comp_continuous S.continuous mem_univ).mul ((ah.1 h4.1
  N).continuousOn.comp_continuous I.continuous mem_univ))) fun x (P : 1 ≤ ‖x‖) => by
   by_cases M : 3 / 16 < o (O x); · rw [H M]; exact mul_eq_zero_of_right _ (zero_mul _)
   rw [G (by_contra fun k => by
    linarith only [bu x, r3 M, r3 k, a7 x ▸ s14 one_pos.le (P.trans (ak x)) 2])]
   exact mul_eq_zero_of_right _ (mul_zero _)
 have zd {x : E 8} (h : 1 / 4 ≤ |o x - 1|) : dj (o x - 1) * ∑ i, ck R x i * (x i / o x) = 0 := by
  rw [az (le_trans (by norm_num) h), zero_mul]
 have aw : Integrable fun x : E 8 => dj (o x - 1) * ∑ i, ck R x i * (x i / o x) :=
  e7 (continuous_iff_continuousAt.2 fun x => if P : o x < 1 / 2 then continuousAt_const.congr
   (s1f ((isOpen_Iio.preimage a0).mem_nhds P) fun y (z : o y < 1 / 2) =>
    (zd (by linarith only [z, neg_le_abs (o y - 1)])).symm)
   else (dh.continuous.continuousAt.comp (a0.continuousAt.sub continuousAt_const)).mul
    (tendsto_finsetSum _ fun i _ => (kc h3 i).continuous.continuousAt.mul
    ((s1g i).continuousAt.div a0.continuousAt (a8 fun h =>
    P (by norm_num [h, a4])).ne'))) fun x (P : 2 ≤ ‖x‖) =>
   zd (by linarith only [P.trans (ak x), le_abs_self (o x - 1)])
 rw [integral_congr_ae (of_forall e0), integral_sub ev aw, sub_eq_zero] at h7
 have x2 {q} (D : q ∈ ed (7 / 8) (9 / 8)) : q ∈ s6_A := ⟨lt_trans (by norm_num) D.1,
  lt_trans D.2 (by norm_num)⟩
 let b1 : E 8 ≃ᵐ E 4 × E 4 := (MeasurableEquiv.piCongrLeft (fun _ => ℝ)
  (@finSumFinEquiv 4 4)).symm.trans (.sumPiEquivProdPi _)
 have ew : MeasurePreserving b1 := (volume_measurePreserving_piCongrLeft (fun _ => ℝ)
  (@finSumFinEquiv 4 4)).symm.trans (volume_measurePreserving_sumPiEquivProdPi _)
 have so (L : E 5 ≃L[ℝ] E 5) := s6_o L.toLinearMap L.toLinearEquiv.isUnit_det'.ne_zero
 obtain ⟨d1, _, c9, ca, cb, cc, cf⟩ := so C; obtain ⟨d2, _, cg, ch, cj, cn, d0⟩ := so A
 refine ⟨d1, d2, c9, cg, ?_⟩
 rw [ie da (fun _ _ => by dsimp only [l]; split_ifs; exacts [bl _, c6 _, b2 _]) (hb.mono
  fun _ _ => trivial) fun q D => (z3 q trivial).trans (ho q (x2 D)).symm,
  fc fun q D => d8 rfl (ho q (x2 D))]
 simp only [sphereInt, inv_one, one_mul, sub_zero, div_one]
 rw [← h7, integral_const_mul, show (fun a => n (O a) N * g (K a) N) =
  fun a => n (b1 a).1 N * g (b1 a).2 N from rfl, ew.integral_comp b1.measurableEmbedding
  (fun p => n p.1 N * g p.2 N), Measure.volume_eq_prod,
  integral_prod_mul (fun x => n x N) (fun y => g y N)]; dsimp only [n, g, N]
 rw [show (A : E 5 → E 5) = A.toLinearMap from rfl, s6_s cg ch cj cn d0,
  show (C : E 5 → E 5) = C.toLinearMap from rfl, s6_s c9 ca cb cc cf]; ring
private noncomputable def s6_t (a : E 8 → E 4) (q : E 8) : ℝ := 1 - as (1 / 12) (1 / 8) (o (a q) / o
 q)
private lemma s6_v (f : Fin 4 → Fin 8) : ContDiff ℝ ∞ fun q : E 8 => fun i => q (f i) :=
 contDiff_pi.2 fun i => s1t ℝ ℝ (f i)
private lemma s6_u {a : E 8 → E 4} (p : Fin 4 → Fin 8) (ea : a = fun q i => q (p i)) :
 ContDiffOn ℝ ∞ (s6_t a) {q | q ≠ 0} ∧ (∀ q, s6_t a q ∈ Icc 0 1) ∧ (∀ {c : ℝ}, 0 < c → ∀ q,
 s6_t a (c • q) = s6_t a q) ∧ (∀ {q}, q ≠ 0 → 0 < s6_t a q → J (a q) < J q / 64) ∧ ∀ {q}, s6_t a q <
 1 → 1 / 12 ≤ o (a q) / o q := by
 have b : ContDiff ℝ ∞ a := ea ▸ s6_v p; have f (c : ℝ) q : a (c • q) = c • a q := by subst ea; rfl
 have j : (1 / 12 : ℝ) < 1 / 8 := by norm_num
 refine ⟨fun q (d : q ≠ 0) => if g : a q = 0 then
   (bh s1b ((isOpen_lt (a0.comp b.continuous) (a0.div_const 12)).mem_nhds
    (by rw [g, a4]; exact div_pos (a8 d) (by norm_num) : o (a q) < o q / 12))
    fun z (m : o (a z) < o z / 12) => sub_eq_self.2 (aa j ((s1x
     (by linarith [a6 (a z)])).2 (by linarith)))).contDiffWithinAt
  else (contDiffAt_const.sub ((ad _ _).contDiffAt.comp q (((a9 g).comp q b.contDiffAt).div (a9 d)
   (a8 d).ne'))).contDiffWithinAt,
  fun _ => ⟨sub_nonneg.2 (aj _ _ _), sub_le_self _ (am _ _ _)⟩,
  fun i q => by simp only [s6_t, f, a5, abs_of_pos i, mul_div_mul_left _ _ i.ne'],
  fun {q} d h => ?_, fun h => not_lt.1 fun e => h.ne (sub_eq_self.2 (aa j e.le))⟩
 have e := (div_lt_iff₀ (a8 d)).1 (not_le.1 fun l => h.ne' (sub_eq_zero.2 (ag j l).symm))
 have k := (s6_a (div_nonneg (a6 q) (by norm_num))).1 (show o (a q) < o q / 8 by linarith)
 rw [div_pow, a7] at k; norm_num at k; exact k
private lemma s6_x (f : Fin 4 → Fin 8) (q : E 8) : ‖fun i => q (f i)‖ ≤ ‖q‖ :=
 (s1q (s1n q)).2 fun _ => s1I q _
private noncomputable def s6_0 (s : ℝ) : ℝ := as (1 / 2) (9 / 16) s
private noncomputable def s6_1 (s : ℝ) : ℝ := as (5 / 8) (3 / 4) (-s) + as (5 / 8) (3 / 4) s
private lemma s6_2 : ContDiff ℝ ∞ s6_0 ∧ ContDiff ℝ ∞ s6_1 ∧ (∀ s, s6_0 s ∈ Icc 0 1) ∧ (∀ {s},
 s ≤ 1 / 2 → s6_0 s = 0) ∧ (∀ {s}, 9 / 16 ≤ s → s6_0 s = 1) ∧ (∀ s, s6_1 s ∈ Icc 0 1) ∧ (∀
 {s}, |s| ≤ 5 / 8 → s6_1 s = 0) ∧ ∀ {s}, 3 / 4 ≤ |s| → s6_1 s = 1 := by
 have b : (1 / 2 : ℝ) < 9 / 16 := by norm_num
 have a : (5 / 8 : ℝ) < 3 / 4 := by norm_num
 have c s : s6_1 s = as (5 / 8) (3 / 4) |s| := (le_total 0 s).elim
  (fun h => by rw [abs_of_nonneg h, s6_1, aa a (by linarith), zero_add])
  fun h => by rw [abs_of_nonpos h, s6_1, aa a (h.trans (by norm_num)), add_zero]
 exact ⟨ad _ _, ((ad _ _).comp contDiff_neg).add (ad _ _), fun _ => ⟨am _ _ _, aj _ _ _⟩, aa b, ag
  b, fun s => c s ▸ ⟨am _ _ _, aj _ _ _⟩, fun h => (c _).trans (aa a h), fun h => (c _).trans (ag
  a h)⟩
private noncomputable def s6_3 (c b a s : ℝ) : ℝ := (1 - as (-1 / 2) (1 / 2) s) * (c + a) + as (-1 /
 2) (1 / 2) s * (b - a)
private noncomputable def s6_4 (c b a : ℝ) (q : E 8) : ℝ := s6_3 c b a (ao q) - 2 * a * s6_t K q + 2
 * a * s6_t O q
private lemma s6_5 (e b a : ℝ) : ContDiff ℝ ∞ (s6_3 e b a) ∧ ContDiffOn ℝ ∞ (s6_4 e b a) {q | q ≠ 0}
 ∧ (∀ {c : ℝ}, 0 < c → ∀ q, s6_4 e b a (c • q) = s6_4 e b a q) ∧ (∀ {q}, q ≠ 0 → (0 < s6_t K q → ao
 q < -3 / 4) ∧ (0 < s6_t O q → 3 / 4 < ao q)) ∧ ∀ {q}, q ≠ 0 → (ao q ≤ -1 / 2 → s6_4 e b a q = e + a
 * (1 - 2 * s6_t K q)) ∧ (1 / 2 ≤ ao q → s6_4 e b a q = b - a * (1 - 2 * s6_t O q)) ∧ (|ao q| ≤ 3 /
 4 → s6_t K q = 0 ∧ s6_t O q = 0 ∧ s6_4 e b a q = s6_3 e b a (ao q)) := by
 have g := s6_u (a := K) _ rfl; have f := s6_u (a := O) _ rfl
 have r : ContDiff ℝ ∞ (s6_3 e b a) := ((contDiff_const.sub (ad _ _)).mul s1d).add ((ad
  _ _).mul s1d)
 have k {q} (d : q ≠ 0) : (0 < s6_t K q → ao q < -3 / 4) ∧ (0 < s6_t O q → 3 / 4 < ao q) := ⟨fun h
  => (div_lt_iff₀ (av d)).2 (by linarith [g.2.2.2.1 d h, bu q, av d]), fun h => (lt_div_iff₀
  (av d)).2 (by linarith [f.2.2.2.1 d h, bu q, av d])⟩
 have l : (-1 / 2 : ℝ) < 1 / 2 := by norm_num
 refine ⟨r, ((r.comp_contDiffOn dd).sub (contDiffOn_const.mul g.1)).add (contDiffOn_const.mul
  f.1), fun {c} s q => by simp only [s6_4, g.2.2.1 s, f.2.2.1 s, ao,
   show K (c • q) = c • K q from rfl, show O (c • q) = c • O q from rfl, bi, ← mul_sub,
   mul_div_mul_left _ _ (pow_ne_zero 2 s.ne')], k, fun d => ?_⟩
 have j (h : -3 / 4 ≤ ao _) := le_antisymm (not_lt.1 fun p => h.not_gt ((k d).1 p)) (g.2.1 _).1
 have i (h : ao _ ≤ 3 / 4) := le_antisymm (not_lt.1 fun p => h.not_gt ((k d).2 p)) (f.2.1 _).1
 exact ⟨fun h => by dsimp only [s6_4, s6_3]; rw [aa l h, i (h.trans (by norm_num))]; ring,
  fun h => by dsimp only [s6_4, s6_3]; rw [ag l h, j (le_trans (by norm_num) h)]; ring,
  fun h => by
   have m := j (by linarith [(abs_le.1 h).1]); have n := i (abs_le.1 h).2
   exact ⟨m, n, by simp only [s6_4, m, n, mul_zero, sub_zero, add_zero]⟩⟩
private noncomputable def s6_6 (G : E 8 → ℝ → E 5) (e d : E 5 ≃L[ℝ] E 5) (c b a s : ℝ) : E 5 := a⁻¹
 • ((1 - s6_0 (-s) - s6_0 s) • G 0 (s6_3 c b a s) + s6_0 (-s) • e (snoc 0 a) + s6_0 s • d (snoc 0
 a))
private lemma s6_7 {a : ℝ} (h : a ≠ 0) : a⁻¹ • (snoc 0 a : E 5) = snoc 0 1 := funext (lastCases (by
  simp only [Pi.smul_apply, smul_eq_mul, snoc_last, inv_mul_cancel₀ h]) fun _ => by simp)
private noncomputable def s6_f (T f : E 8 → E 4) (k : E 4 →L[ℝ] ℝ) (a δ t : ℝ) (q : E 8) : E 5 :=
 (1 - t) • (a⁻¹ • snoc ((s6_1 (ao q) * δ) • T q)
  (a * (1 - 2 * s6_t T q) + k (f ((s6_1 (ao q) * δ) • q)))) + t • capMap (T q)
private noncomputable def s6_d (n m : E 5 ≃L[ℝ] E 5) (R I : E 4 →L[ℝ] ℝ) (g : ℝ → E 5) (a δ t : ℝ)
 (q : E 8) : E 5 := if ao q < -9 / 16 then n (s6_f K O R a δ t q) else if 9 / 16 < ao q then
 m (s6_f O K (-I) a δ t q) else g (ao q)
private lemma s6_w {b : ℝ × E 8 → ℝ} (c : ContDiffOn ℝ ∞ b (univ ×ˢ s6_A))
 {T f : E 8 → E 4} (k : E 4 →L[ℝ] ℝ) (a : ℝ) (d : ContDiff ℝ ∞ T) (g : ContDiff ℝ ∞ f)
 (j : ContDiffOn ℝ ∞ (s6_t T) {q | q ≠ 0}) : ContDiffOn ℝ ∞ (fun p : ℝ × E 8 =>
 @snoc 4 (fun _ => ℝ) (b p • T p.2) (a * (1 - 2 * s6_t T p.2) + k (f (b p • p.2))))
 (univ ×ˢ s6_A) := (s6_e contDiff_fst s13).comp_contDiffOn
 ((c.smul (d.comp_contDiffOn contDiffOn_snd)).prodMk ((contDiffOn_const.mul (contDiffOn_const.sub
 (contDiffOn_const.mul (j.comp contDiffOn_snd fun _ h => s6_b h.2)))).add
 ((k.contDiff.comp g).comp_contDiffOn (c.smul contDiffOn_snd))))
private lemma s6_q (T f : E 8 → E 4) (k : E 4 →L[ℝ] ℝ) {a δ t : ℝ} {q : E 8} (v : 0 < a) (z : 0 < δ)
 (F : |k (f ((s6_1 (ao q) * δ) • q))| ≤ a / 4) (h : t ∈ Icc 0 1) (d : q ∈ s6_A)
 (w : o (T q) < 3 / 16 → s6_1 (ao q) = 1) : s6_f T f k a δ t q ≠ 0 := fun e => by
 set s := k (f ((s6_1 (ao q) * δ) • q)); have p := abs_le.1 F; have c := a8 (s6_b d)
 have u : (1 / 12 : ℝ) < 1 / 8 := by norm_num
 have n : (1 - t) * (a * (1 - 2 * s6_t T q) + s) + t * a * capMap (T q) (last 4) = 0 := by
  have j := congrArg (a * ·) (congrFun e (last 4))
  simp only [s6_f, Pi.add_apply, Pi.smul_apply, Pi.zero_apply, snoc_last, smul_eq_mul,
   mul_zero] at j
  rw [mul_add, mul_left_comm a (1 - t), ← mul_assoc a a⁻¹, mul_inv_cancel₀ v.ne', one_mul] at j
  rw [← j]; ring
 have D := s1p h.1 v.le; have A := sub_nonneg.2 h.2; by_cases l : o (T q) ≤ 1 / 16
 · rw [i9 l, snoc_last, s6_t, aa u ((s1x c).2
    (by linarith only [l, show 3 / 4 < o q from d.1]))] at n
   have b : a * (1 - 2 * (1 - 0)) + s ≤ -(a / 2) := by linarith only [p.2, v]
   linarith only [n, s1a b A, D, v]
 by_cases m : 3 / 16 ≤ o (T q)
 · rw [co m, snoc_last, s6_t, ag u ((s1R c).2
    (by linarith only [m, show o q < 5 / 4 from d.2]))] at n
   have b : a / 2 ≤ a * (1 - 2 * (1 - 1)) + s := by linarith only [p.1, v]
   linarith only [n, s1a b A, D, v]
 have g := not_le.1 l; set r := o (T q); have y : 0 < r := lt_trans (by norm_num) g
 have x : (0 : ℝ) < 3 / 16 - 1 / 16 := by norm_num
 have B := div_pos (sin_pos_of_pos_of_lt_pi (mul_pos pi_pos (smoothTransition.pos_of_pos (div_pos
  (sub_pos.2 g) x))) (mul_lt_of_lt_one_right pi_pos (smoothTransition.lt_one_of_lt_one
  ((div_lt_one x).2 (by linarith only [m]))))) y
 have C : 0 < (1 - t) * (a⁻¹ * δ) + t * (sin (ay r) / r) := h.1.eq_or_lt.elim
  (fun j => by simpa [← j] using mul_pos (inv_pos.2 v) z) fun j => add_pos_of_nonneg_of_pos
  (s1p A (s1p (inv_nonneg.2 v.le) z.le)) (mul_pos j B)
 suffices T q = 0 by simp [r, this, a4] at y
 exact (smul_eq_zero.1 (show ((1 - t) * (a⁻¹ * δ) + t * (sin (ay r) / r)) • T q = 0 from funext
  fun i => by
   simpa [s6_f, capMap, r, w (not_le.1 m), add_mul, mul_assoc] using
    congrFun e i.castSucc)).resolve_left C.ne'
private lemma s6_y (n m : E 5 ≃L[ℝ] E 5) (R I : E 4 →L[ℝ] ℝ) {g : ℝ → E 5} {a δ : ℝ} (v : 0 < a)
 (z : 0 < δ) (S : ∀ {c : ℝ} {q}, c ∈ Icc 0 1 → q ∈ s6_A →
 |R (O ((c * δ) • q))| ≤ a / 4 ∧ |I (K ((c * δ) • q))| ≤ a / 4) (i0 : ContDiff ℝ ∞ g)
 (i1 : ∀ s, g s ≠ 0) (ea : ∀ s ≤ -9 / 16, g s = n (snoc 0 1)) (ec : ∀ s, 9 / 16 ≤ s →
 g s = m (snoc 0 1)) : let D := s6_d n m R I g a δ; ContDiffOn ℝ ∞ (D 0) s6_A ∧
 (∀ q ∈ s6_A, D 0 q ≠ 0) ∧ hopfInv (D 0) = hopfInv (fun q =>
 if o (K q) < 1 / 4 then n (capMap (K q)) else if o (O q) < 1 / 4 then m (capMap (O q))
 else g (ao q)) := by
 intro D; obtain ⟨_, _, _, _, _, P, _, F⟩ := s6_2
 have u {q} (d : q ∈ s6_A) : 9 / 16 < J q := by
  linarith only [a7 q ▸ pow_lt_pow_left₀ (show 3 / 4 < o q from d.1) (by norm_num) two_ne_zero]
 have w : ContDiffOn ℝ ∞ (fun p : ℝ × E 8 => s6_d n m R I g a δ p.1 p.2) (Icc 0 1 ×ˢ s6_A) :=
  fun ⟨t, q⟩ ⟨_, d⟩ => by
  let S : Set (ℝ × E 8) := univ ×ˢ s6_A
  obtain ⟨_, b, _, _, _, _, F, _⟩ := s6_2; obtain ⟨_, _, _, _, D⟩ := s6_5 0 0 0
  have z := dd.comp (s := S) contDiffOn_snd fun _ h => s6_b
   h.2
  have B : IsOpen S := isOpen_univ.prod (ce _ _); have C : (t, q) ∈ S := ⟨trivial, d⟩
  have A := B.mem_nhds C
  have G {U : Set ℝ} (u : ao q ∈ U) (hU : IsOpen U) :=
   (z.continuousOn.isOpen_inter_preimage B hU).mem_nhds ⟨C, u⟩
  have mh (L : E 5 ≃L[ℝ] E 5) (T f : E 8 → E 4) (k : E 4 →L[ℝ] ℝ) (gc : ContDiff ℝ ∞ T)
   (cj : ContDiff ℝ ∞ f) (n4 : ContDiffOn ℝ ∞ (s6_t T) {x | x ≠ 0}) :
   ContDiffAt ℝ ∞ (fun p : ℝ × E 8 => L (s6_f T f k a δ p.1 p.2)) (t, q) :=
   (L.contDiff.comp_contDiffOn (((contDiffOn_const.sub contDiffOn_fst).smul
    ((s6_w ((b.comp_contDiffOn z).mul contDiffOn_const) k a gc cj n4).const_smul a⁻¹)).add
    (contDiffOn_fst.smul ((di.comp gc).comp_contDiffOn contDiffOn_snd)))).contDiffAt A
  have cb := s6_v (natAdd 4); have ca := s6_v (castAdd 4)
  by_cases N : ao q < -9 / 16
  · exact (bh (mh n K O R cb ca (s6_u (natAdd 4) rfl).1) (G N isOpen_Iio)
     fun _ h => if_pos h.2).contDiffWithinAt
  by_cases M : 9 / 16 < ao q
  · exact (bh (mh m O K (-I) ca cb (s6_u (castAdd 4) rfl).1) (G M isOpen_Ioi)
     fun _ ⟨_, (h : 9 / 16 < ao _)⟩ => by
      dsimp only [s6_d]; rw [if_neg (lt_trans (by norm_num) h).not_gt, if_pos h]).contDiffWithinAt
  refine (bh (i0.contDiffAt.comp (t, q) (z.contDiffAt A)) (G (U := Ioo (-(5 / 8)) (5 / 8))
   ⟨lt_of_lt_of_le (by norm_num) (not_lt.1 N), lt_of_le_of_lt (not_lt.1 M) (by norm_num)⟩
   isOpen_Ioo) fun ⟨r, y⟩ ⟨hy, l, k⟩ => ?_).contDiffWithinAt
  have h : |ao y| ≤ 5 / 8 := abs_le.2 ⟨l.le, k.le⟩; have j := av (s6_b hy.2)
  obtain ⟨w, c, _⟩ := (D (s6_b hy.2)).2.2 (h.trans (by norm_num))
  have H (T f : E 8 → E 4) (k : E 4 →L[ℝ] ℝ) (hz : s6_t T y = 0) (hp : f 0 = 0)
   (hr : (3 / 16) ^ 2 ≤ J (T y)) : s6_f T f k a δ r y = snoc 0 1 := by
   dsimp only [s6_f]; rw [F h, zero_mul, zero_smul, zero_smul, hp, hz,
    co (not_lt.1 fun x => hr.not_gt ((s6_a (by norm_num)).1 x))]
   simp only [map_zero, add_zero, mul_zero, sub_zero, mul_one, s6_7 v.ne', ← add_smul,
    sub_add_cancel, one_smul]
  dsimp only [s6_d]; split_ifs with c1 c2
  exacts [(congrArg n (H K O R w rfl (by linarith only [bu y, u hy.2, (lt_div_iff₀ j).1 l]))).trans
    (ea _ c1.le).symm, (congrArg m (H O K (-I) c rfl (by
     linarith only [bu y, u hy.2, (div_lt_iff₀ j).1 k]))).trans (ec _ c2.le).symm, rfl]
 have C : (0 : ℝ) ∈ Icc 0 1 := ⟨le_rfl, zero_le_one⟩; have X : (1 : ℝ) ∈ Icc 0 1 := ⟨C.2, le_rfl⟩
 have x t (ht : t ∈ Icc 0 1) q (d : q ∈ s6_A) : D t q ≠ 0 := by
  have j := av (s6_b d); dsimp only [D, s6_d]; split_ifs
  exacts [fun h => s6_q K O R v z (S (P (ao q)) d).1 ht d (fun l => F (((neg_le_neg ((s1x
    j).2 (by linarith only [(s6_a (by norm_num)).1 l, u d, bu q]) : ao q ≤ -3 / 4)).trans
    (neg_le_abs _)).trans'
    (by norm_num))) (n.injective (h.trans n.map_zero.symm)),
   fun h => s6_q O K (-I) v z ((abs_neg _).trans_le (S (P (ao q)) d).2) ht d (fun l => F
    (((s1R j).2 (by linarith only [(s6_a (by norm_num)).1 l, u d, bu q])).trans
     (le_abs_self _)))
    (m.injective (h.trans m.map_zero.symm)), i1 _]
 have H q (d : q ∈ s6_A) : D 1 q = if o (K q) < 1 / 4 then n (capMap (K q)) else if o (O q) < 1 / 4
  then m (capMap (O q)) else g (ao q) := by
  have p (T f : E 8 → E 4) k : s6_f T f k a δ 1 q = capMap (T q) := by
   simp only [s6_f, sub_self, zero_smul, one_smul, zero_add]
  have j := av (s6_b d); by_cases b : o (K q) < 1 / 4
  · rw [if_pos b]; dsimp only [D, s6_d]
    rw [if_pos (show ao q < -9 / 16 from (div_lt_iff₀ j).2 (by
     linarith only [(s6_a (by norm_num)).1 b, u d, bu q])),
     p]
  by_cases r : o (O q) < 1 / 4
  · have G : 9 / 16 < ao q := (lt_div_iff₀ j).2 (by
     linarith only [(s6_a (by norm_num)).1 r, u d, bu q])
    rw [if_neg b, if_pos r]; dsimp only [D, s6_d]
    rw [if_neg (lt_trans (by norm_num) G).not_gt, if_pos G, p]
  rw [if_neg b, if_neg r]; dsimp only [D, s6_d]; split_ifs with N M
  exacts [by rw [p, co (le_trans (by norm_num) (not_lt.1 b)), ea _ N.le],
   by rw [p, co (le_trans (by norm_num) (not_lt.1 r)), ec _ M.le], rfl]
 have L (t : ℝ) (h : t ∈ Icc 0 1) : ContDiffOn ℝ ∞ (D t) s6_A :=
  fun q d => (w (t, q) ⟨h, d⟩).comp q (contDiffWithinAt_const.prodMk contDiffWithinAt_id)
   fun _ b => ⟨h, b⟩
 have e := s6_c (f := D 0) (g := D 1) w x rfl rfl
 exact ⟨L 0 C, x 0 C, e.trans (s6_g (L 1 X) (x 1 X) H)⟩
private lemma s6_h {G : E 8 → ℝ → E 5} (f1 : ContDiff ℝ ∞ fun p : E 8 × ℝ => G p.1 p.2) (n m : E 5
 ≃L[ℝ] E 5) (R I : E 4 →L[ℝ] ℝ) {s1 s2 a r0 δ : ℝ} (v : 0 < a) (U : 0 < δ) (hδ : 4 * δ ≤ r0) (d0 :
 ∀ {q}, ‖q‖ ≤ r0 → |R (O q)| ≤ a / 4 ∧ |I (K q)| ≤ a / 4) (k9 : ∀ {q : E 8} {b t : ℝ}, ‖q‖ ≤ r0 → b
 ∈ Icc 0 1 → t ∈ Icc 0 1 → ((b = 0 ∨ q ≠ 0 ∧ (b < 1 → 1 / 12 ≤ o (K q) / o q)) → (1 - t)
 • G q (s1 + a * (1 - 2 * b)) + t • n (snoc (K q) (a * (1 - 2 * b) + R (O q))) ≠ 0) ∧ ((b = 0 ∨ q ≠
 0 ∧ (b < 1 → 1 / 12 ≤ o (O q) / o q)) → (1 - t) • G q (s2 - a * (1 - 2 * b)) + t • m (snoc (O q) (a
 * (1 - 2 * b) - I (K q))) ≠ 0)) (dg : ∀ q, ‖q‖ ≤ r0 → ∀ s, G q (s6_3 s1 s2 a s) ≠ 0) (i0 : ContDiff
 ℝ ∞ (s6_6 G n m s1 s2 a)) (i1 : ∀ s, s6_6 G n m s1 s2 a s ≠ 0) (ea : ∀ s ≤ -9 / 16, s6_6 G n m s1
 s2 a s = n (snoc 0 1)) (ec : ∀ s, 9 / 16 ≤ s → s6_6 G n m s1 s2 a s = m (snoc 0 1)) :
 hopfInv (fun q => G (δ • q) (s6_4 s1 s2 a q)) = hopfInv (fun q => if o (K q) < 1 / 4 then n (capMap
 (K q)) else if o (O q) < 1 / 4 then m (capMap (O q)) else s6_6 G n m s1 s2 a (ao q)) := by
 set A := s6_A; let S : Set (ℝ × E 8) := univ ×ˢ A
 set gm := s6_6 G n m s1 s2 a; have C : (0 : ℝ) ∈ Icc 0 1 := by simp
 have X : (1 : ℝ) ∈ Icc 0 1 := by simp
 have jK := s6_u (a := K) _ rfl; have jO := s6_u (a := O) _ rfl
 obtain ⟨y, cdn, ib, l, ob, P, j2, n1⟩ := s6_2; obtain ⟨_, e8, cg, h8, gk⟩ := s6_5 s1 s2 a
 have B {s} (h : -1 / 2 ≤ s) : s6_0 (-s) = 0 := l (by linarith only [h])
 have o3 {s} (h : s ≤ -9 / 16) : s6_0 (-s) = 1 := ob (by linarith only [h])
 have j1 {c} (hc : c ∈ Icc 0 1) {q} (d : q ∈ A) : ‖(c * δ) • q‖ ≤ r0 := by
  rw [norm_smul, norm_eq_abs, abs_of_nonneg (s1p hc.1 U.le)]
  linarith only [hδ, U, mul_le_mul (s1C U.le hc.2) ((ak q).trans (show o q < 2
   from lt_trans d.2 (by norm_num)).le) (s1n q) U.le]
 let H (L : E 5 ≃L[ℝ] E 5) (T f : E 8 → E 4) (k : E 4 →L[ℝ] ℝ) (u : ℝ) (q : E 8) : E 5 :=
  let qu := ((1 - u + u * s6_1 (ao q)) * δ) • q; L (snoc (T qu) (a * (1 - 2 * s6_t T q) + k (f qu)))
 let w (t u : ℝ) (q : E 8) : E 5 := (1 - t * (s6_0 (-ao q) + s6_0 (ao q))) • G (((1 - u + u * s6_1
  (ao q)) * δ) • q) (s6_4 s1 s2 a q) + (t * s6_0 (-ao q)) • H n K O R u q + (t * s6_0 (ao q)) • H m
  O K (-I) u q
 have da : ContDiffOn ℝ ∞ (fun p : ℝ × E 8 => ao p.2) S := dd.comp contDiffOn_snd fun _ h =>
  s6_b h.2
 obtain ⟨ml, dc, hy⟩ := s6_y n m R I v U (fun hc d => d0 (j1 hc d)) i0 i1 ea ec
 have jk (ft fu : ℝ → ℝ) (pp : ContDiff ℝ ∞ ft) (pq :
 ContDiff ℝ ∞ fu) : ContDiffOn ℝ ∞ (fun p : ℝ × E 8 => w (ft p.1) (fu p.1) p.2) (Icc 0 1 ×ˢ A) := by
  have mw := (pp.comp contDiff_fst).contDiffOn (s := S)
  have fk := (pq.comp contDiff_fst).contDiffOn (s := S)
  have cs : ContDiffOn ℝ ∞ (fun p : ℝ × E 8 => (1 - fu p.1 + fu p.1 * s6_1 (ao p.2)) * δ) S :=
   ((contDiffOn_const.sub fk).add (fk.mul (cdn.comp_contDiffOn da))).mul contDiffOn_const
  have m1 := y.comp_contDiffOn da.neg; have m2 := y.comp_contDiffOn da
  exact ((((contDiffOn_const.sub (mw.mul (m1.add m2))).smul (f1.comp_contDiffOn ((cs.smul
   contDiffOn_snd).prodMk (e8.comp contDiffOn_snd fun _ h => s6_b h.2)))).add ((mw.mul m1).smul
   (n.contDiff.comp_contDiffOn (s6_w cs R a (s6_v _) (s6_v _) jK.1)))).add ((mw.mul m2).smul
   (m.contDiff.comp_contDiffOn (s6_w cs (-I) a (s6_v _) (s6_v _) jO.1)))).mono (prod_mono_left
     (subset_univ _))
 have k0 {t u} (ht : t ∈ Icc 0 1) (hu : u ∈ Icc 0 1) (p4 : u = 0 ∨ t = 1) (q) (d : q ∈
  A) : w t u q ≠ 0 := by
  have g := s6_b d; let s := ao q; let c := 1 - u + u * s6_1 s
  have j := j1 (c := c) ⟨add_nonneg (sub_nonneg.2 hu.2) (s1p hu.1 (P s).1),
   by linarith only [mul_le_of_le_one_right hu.1 (P s).2]⟩ d
  have ng (L : E 5 ≃L[ℝ] E 5) (T f : E 8 → E 4) (k : E 4 →L[ℝ] ℝ)
   (et : ∀ (r : ℝ) z, T (r • z) = r • T z)
   (ev : |k (f ((c * δ) • q))| ≤ a / 4) (ew : 0 < s6_t T q → 3 / 4 ≤ |s|) : H L T f k u q ≠ 0 := fun
   h0 => by
   have hz := L.injective (h0.trans L.map_zero.symm); have pd := abs_le.1 ev
   have h4 : a * (1 - 2 * s6_t T q) + k (f ((c * δ) • q)) = 0 := by
    simpa only [snoc_last, Pi.zero_apply] using congrFun hz (last 4)
   by_cases nh : 0 < s6_t T q
   · have hc : 0 < c * δ := mul_pos (by dsimp only [c]; rw [n1 (ew nh)]; linarith only) U
     have hT : T q = 0 := (smul_eq_zero.1 (funext fun i => by
      simpa only [snoc_castSucc, et, Pi.zero_apply] using congrFun hz i.castSucc)).resolve_left
      hc.ne'
     rw [s6_t, hT, a4, zero_div, aa (by norm_num) (by norm_num), sub_zero] at h4
     linarith only [h4, pd.2, v]
   · rw [le_antisymm (not_lt.1 nh) (sub_nonneg.2 (aj _ _ _))] at h4; linarith only [h4, pd.1, v]
  have dq := smul_ne_zero U.ne' g; dsimp only [w]; by_cases F : ao q ≤ -9 / 16
  · rw [o3 F, l (F.trans (by norm_num)), mul_zero, zero_smul, add_zero, add_zero, mul_one]
    rcases p4 with rfl | rfl
    · rw [(gk g).1 (F.trans (by norm_num))]; simpa [H, jK.2.2.1 U] using
       (k9 (by simpa [c] using j) (jK.2.1 _) ht).1 (inr ⟨dq, jK.2.2.2.2⟩)
    · rw [sub_self, zero_smul, zero_add, one_smul]; exact ng n K O R (fun _ _ => rfl) (d0 j).1
       fun hb => (le_trans (by norm_num) (neg_le_neg ((h8 g).1 hb).le)).trans (neg_le_abs s)
  by_cases D : 9 / 16 ≤ ao q
  · rw [B (le_trans (by norm_num) D), ob D, mul_zero, zero_smul, add_zero, zero_add, mul_one]
    rcases p4 with rfl | rfl
    · rw [(gk g).2.1 (le_trans (by norm_num) D)]; simpa [H, sub_eq_add_neg, jO.2.2.1 U] using
       (k9 (by simpa [c] using j) (jO.2.1 _) ht).2 (inr ⟨dq, jO.2.2.2.2⟩)
    · rw [sub_self, zero_smul, zero_add, one_smul]; exact ng m O K (-I) (fun _ _ => rfl)
       ((abs_neg _).trans_le (d0 j).2) fun hb => ((h8 g).2 hb).le.trans (le_abs_self s)
  obtain ⟨dy, e0, f0⟩ := (gk g).2.2 (abs_le.2 ⟨le_trans (by norm_num) (not_le.1 F).le,
   (not_le.1 D).le.trans (by norm_num)⟩)
  have kp x : t * s6_0 x ∈ Icc 0 1 := ⟨s1p ht.1 (ib x).1, mul_le_one₀ ht.2 (ib x).1 (ib x).2⟩
  by_cases pg : ao q ≤ -1 / 2
  · rw [l (pg.trans (by norm_num)), (gk g).1 pg]; simpa [H, dy] using (k9 j C (kp (-s))).1
     (inl rfl)
  by_cases ph : 1 / 2 ≤ ao q
  · rw [B (le_trans (by norm_num) ph), (gk g).2.1 ph]; simpa [H, c, e0, sub_eq_add_neg]
     using (k9 j C (kp s)).2 (inl rfl)
  rw [B (not_le.1 pg).le, l (not_le.1 ph).le, f0]; simpa using dg _ j s
 have n0 q (d : q ∈ A) : a • s6_d n m R I gm a δ 0 q = w 1 1 q := by
  dsimp only [s6_d, s6_f, w, H]; split_ifs with N M
  · rw [o3 N.le, l (N.le.trans (by norm_num))]; simp only [sub_zero, sub_self, one_mul, one_smul,
     zero_smul, add_zero, zero_add, ← n.map_smul, smul_inv_smul₀ v.ne']; rfl
  · rw [B (le_trans (by norm_num) M.le), ob M.le]; simp only [sub_zero, sub_self, one_mul,
     one_smul, zero_smul, add_zero, zero_add, ← m.map_smul, smul_inv_smul₀ v.ne']; rfl
  · have ab : |ao q| ≤ 9 / 16 := abs_le.2 ⟨le_trans (by norm_num) (not_lt.1 N), not_lt.1 M⟩
    obtain ⟨b1, b2, tm⟩ := (gk (s6_b d)).2.2 (ab.trans (by norm_num))
    dsimp only [gm, s6_6]; rw [smul_inv_smul₀ v.ne', j2 (ab.trans (by norm_num)), b1, b2, tm]
    simp only [one_mul, mul_one, sub_self, mul_zero, zero_mul, zero_smul, add_zero, sub_zero,
     sub_sub, show K 0 = 0 from rfl, show O 0 = 0 from rfl, map_zero]
 exact ((s6_c (jk id (fun _ => 0) s1u s1d) (fun _ ht => k0 ht C (inl rfl))
  (by ext; simp [w]) rfl).trans (s6_c (jk (fun _ => 1) id contDiff_const contDiff_id)
  (fun _ hu => k0 X hu (inr rfl)) rfl rfl)).trans ((s6_g (contDiffOn_const.smul ml)
  (fun q d => smul_ne_zero v.ne' (dc q d)) n0).symm.trans ((s6_c
   (H := fun p => ((1 - p.1) * a + p.1) • s6_d n m R I gm a δ 0 p.2)
   ((((contDiffOn_const.sub contDiffOn_fst).mul contDiffOn_const).add contDiffOn_fst).smul
    (ml.comp contDiffOn_snd fun _ h => h.2)) (fun _ t q h => smul_ne_zero (t.1.eq_or_lt.elim
    (fun e => by simpa [← e] using v.ne') fun p => (add_pos_of_nonneg_of_pos (mul_nonneg
     (sub_nonneg.2 t.2) v.le) p).ne') (dc q h))
   (funext fun _ => by simp only [sub_zero, one_mul, add_zero]; rfl)
   (funext fun _ => by simp only [sub_self, zero_mul, zero_add, one_smul])).trans hy))
private lemma hopfInv_local_crossing {N : E 8 → ℝ → E 5} {f6 : E 9 → ℝ} (aw : ContDiff ℝ ∞ (fun p :
 E 8 × ℝ => N p.1 p.2)) (fp : ContDiff ℝ ∞ f6) (n : E 8) {C A : ℝ} (fx : -2 < C) (py : C < A) (fy :
 A < 2) (_ : N n C = 0) (_ : N n A = 0) (n1 : ∀ s ∈ Icc (-2) 2, N n s = 0 → s = C ∨ s = A) (pm :
 0 < f6 (snoc n C)) (pn : f6 (snoc n A) < 0) (f : E 8 ≃L[ℝ] E 8) (g0 : 0 < LinearMap.det
 f.toLinearMap) (L1 L2 : E 5 ≃L[ℝ] E 5) (hf I : E 4 →L[ℝ] ℝ) {cL M : ℝ} (nv : 0 < cL) (nw : 1 ≤ M)
 (nx : ∀ z, cL * ‖z‖ ≤ ‖L1 z‖) (ny : ∀ z, cL * ‖z‖ ≤ ‖L2 z‖) (n2 : ∀ q s, ‖q‖ ≤ 2 → |s - C| ≤ 1 → ‖N
 (n + f q) s - L1 (snoc (K q) (s - C + hf (O q)))‖ ≤ M * (‖q‖ ^ 2 + (s - C) ^ 2)) (n3 : ∀ q s, ‖q‖ ≤
 2 → |s - A| ≤ 1 → ‖N (n + f q) s - L2 (snoc (O q) (s - A + I (K q)))‖ ≤ M * (‖q‖ ^ 2 + (s - A) ^
 2)) : ∃ (T : E 8 → ℝ) (ho d1 d2 : ℝ), 0 < ho ∧ (d1 = 1 ∨ d1 = -1) ∧ (d2 = 1 ∨ d2 = -1) ∧ ContDiffOn
 ℝ ∞ T {u | u ≠ n} ∧ (∀ u, 0 < o (u - n) → o (u - n) ≤ 3 * ho → T u ∈ Ioo (-2) 2 ∧ N u (T u) ≠ 0
 ∧ (∀ s ∈ Icc (-2) (T u), N u s = 0 → f6 (snoc u s) < 0) ∧ (∀ s ∈ Icc (T u) 2, N u s = 0 → 0 <
 f6 (snoc u s))) ∧ (∀ δ, 0 < δ → δ ≤ ho → hopfInv (fun w => N (n + δ • w) (T (n + δ • w))) = -2 * d1
 * d2) := by
 obtain ⟨R, fa⟩ : ∃ R : E 5 ≃L[ℝ] E 5, ∀ (y : E 4) t, R (snoc y t) = L2 (snoc y (-t)) :=
  ⟨((LinearEquiv.piCongrRight fun i : Fin 5 => if i = 4 then .neg ℝ else .refl ℝ
   ℝ).toContinuousLinearEquiv).trans L2, fun y t => congrArg L2 (funext (lastCases
    (by simp [snoc])
    fun i => by simp [show i.castSucc ≠ 4 from ne_of_val_ne i.2.ne]))⟩
 let G (q : E 8) (s : ℝ) : E 5 := N (n + f q) s
 have f1 : ContDiff ℝ ∞ fun p : E 8 × ℝ => G p.1 p.2 := aw.comp ((contDiff_const.add
  (f.contDiff.comp contDiff_fst)).prodMk s13)
 have n8 {s0 : ℝ} {S : Set ℝ} (hS : IsOpen S) (h0 : f6 (snoc n s0) ∈ S) : ∃ r > 0, ∀ q s, ‖q‖ ≤ r →
  |s - s0| ≤ r → f6 (snoc (n + f q) s) ∈ S := by
  obtain ⟨r, hr, hb⟩ := isOpen_iff.1 (hS.preimage (fp.comp (s6_e (contDiff_const.add
   (f.contDiff.comp contDiff_fst)) contDiff_snd)).continuous) (0, s0) (by simpa using h0)
  exact ⟨r / 2, half_pos hr, fun q s d B => hb (mem_ball.2 ((Prod.dist_eq (x := (q, s)) (y := (0,
   s0))).trans_lt (max_lt (dist_zero_right q ▸ d.trans_lt (half_lt_self hr)) (dist_eq s s0 ▸
   B.trans_lt (half_lt_self hr)))))⟩
 obtain ⟨r1, pt, b1⟩ := n8 isOpen_Ioi pm; obtain ⟨r2, pu, b2⟩ := n8 isOpen_Iio pn
 obtain ⟨cn, hcn, c1, c2⟩ : ∃ x > 0, x ≤ r1 ∧ x ≤ r2 :=
  ⟨min r1 r2, lt_min pt pu, s1M _ _, s1G _ _⟩
 obtain ⟨v, f2, vf, vI⟩ : ∃ x, 1 ≤ x ∧ 1 + ‖hf‖ ≤ x ∧ 1 + ‖I‖ ≤ x := ⟨1 + ‖hf‖ + ‖I‖,
  by linarith only [s1n hf, s1n I], le_add_of_nonneg_right (s1n I),
  by linarith only [s1n hf]⟩
 have v0 : 0 < v := one_pos.trans_le f2
 obtain ⟨ε, bw, a1, e2, e3, b8⟩ : ∃ x > 0, x ≤ cn ∧ x ≤ 1 / 2 ∧ x ≤ cL / (256 * v ^ 2 * M) ∧
  -2 < C - x ∧ C + x / 2 ≤ A - x / 2 ∧ A + x < 2 := by
  let x := min (min (1 / 2) (cL / (256 * v ^ 2 * M)))
   (min cn (min ((C + 2) / 2) (min ((2 - A) / 2) ((A - C) / 4))))
  have m1 : x ≤ _ := s1M _ _; have m2 := (s1G _ _ : x ≤ _).trans (s1G _ _)
  exact ⟨x, lt_min (lt_min (by norm_num) (div_pos nv (mul_pos (mul_pos (by norm_num)
   (sq_pos_of_pos v0)) (one_pos.trans_le nw)))) (lt_min hcn
   (lt_min (by linarith only [fx]) (lt_min (by linarith only [fy]) (by linarith only [py])))),
   (s1G _ _).trans (s1M _ _), m1.trans (s1M _ _),
   m1.trans (s1G _ _), by linarith only [fx, m2.trans (s1M _ _)],
   by linarith only [py, (m2.trans (s1G _ _)).trans (s1G _ _)],
   by linarith only [fy, (m2.trans (s1G _ _)).trans (s1M _ _)]⟩
 obtain ⟨a, l, F⟩ : ∃ x > 0, 2 * x = ε := ⟨ε / 2, half_pos bw, mul_div_cancel₀ ε two_ne_zero⟩
 rw [show ε / 2 = a by linarith only [F], ← F] at b8
 have mp {q s} (d : ‖q‖ ≤ ε) := s6_r (d := O) (s6_x _) nv nw vf e2 e3 nx n2 d (s := s)
 have mq {q s} (d : ‖q‖ ≤ ε) := s6_r (d := K) (s6_x _) nv nw vI e2 e3 ny n3 d (s := s)
 let K0 := {s ∈ Icc (-2) 2 | a ≤ |s - C| ∧ a ≤ |s - A|}
 obtain ⟨c, n5, hr0, dg⟩ : ∃ r > 0, 4 * v * r ≤ a ∧ ∀ q, ‖q‖ ≤ r → ∀ s ∈ K0, G q s ≠ 0 := by
  have p : 0 < 4 * v := mul_pos (by norm_num) v0
  rcases eq_empty_or_nonempty K0 with e | g
  · exact ⟨a / (4 * v), div_pos l p, (mul_div_cancel₀ a p.ne').le, fun _ _ _ h => (e.subset h).elim⟩
  have ic r : IsClosed {s | a ≤ |s - r|} :=
   isClosed_le s1c (continuous_abs.comp (continuous_id.sub s1c))
  have kc : IsCompact K0 :=
   isCompact_Icc.of_isClosed_subset (isClosed_Icc.inter ((ic C).inter (ic A))) fun _ h => h.1
  obtain ⟨m, t, u⟩ := kc.exists_isMinOn g (continuous_norm.comp
   (f1.continuous.comp (Continuous.prodMk_right 0))).continuousOn
  have d : 0 < ‖G 0 m‖ := norm_pos_iff.2 fun e =>
   (n1 m t.1 (by simpa [G] using e)).elim (fun h => l.not_ge (by simpa [h] using t.2.1))
    fun h => l.not_ge (by simpa [h] using t.2.2)
  obtain ⟨δ, hδ, b⟩ := Metric.uniformContinuousOn_iff.1 (((s1P (0 : E 8) 1).prod
   kc).uniformContinuousOn_of_continuous f1.continuous.continuousOn) (‖G 0 m‖ / 2) (half_pos d)
  refine ⟨min (min (δ / 2) 1) (a / (4 * v)), lt_min (lt_min (half_pos hδ) one_pos) (div_pos l p),
   (s1a (s1G _ _) p.le).trans_eq (mul_div_cancel₀ a p.ne'),
   fun q j s i e => ((half_lt_self d).trans_le (u i)).not_gt ?_⟩
  have j0 := j.trans (s1M _ _)
  simpa [e] using b (q, s) ⟨mem_closedBall_zero_iff.2 (j0.trans (min_le_right _ _)), i⟩
   (0, s) ⟨by simp, i⟩ (by
    simpa [Prod.dist_eq, norm_nonneg q] using (j0.trans (min_le_left _ _)).trans_lt (half_lt_self
     hδ))
 have D : c ≤ ε := by linarith only [hr0, F, l, n5, le_mul_of_one_le_left n5.le f2]
 obtain ⟨_, PE, uP, mm, mn, p1, lP⟩ := s6_o f.toLinearMap g0.ne'
 have p2 v : PE 1 v = v := uP.elim (fun h => by simp [lP, h]) fun h => by
  obtain ⟨t, _, w⟩ := intermediate_value_uIcc (f := fun t => (toMatrix' (PE t)).det) (a := 0)
   (b := 1) (Continuous.matrix_det (continuous_pi fun i => continuous_pi fun _ =>
    ((s1g i).comp mm.continuous).comp (continuous_id.prodMk
     s1c))).continuousOn (by
     rw [h] at lP; rw [det_toMatrix', det_toMatrix', s6_m (PE 1) (-1) lP, p1,
      uIcc_of_ge ((neg_lt_zero.2 one_pos).trans g0).le]; exact ⟨by norm_num, g0.le⟩)
  have mi : Injective (PE t) := fun _ _ q => sub_eq_zero.1 (not_not.1 fun e =>
   mn t _ e (by rw [map_sub, q, sub_self]))
  exact (((isUnit_iff_isUnit_det _).1 ((End.isUnit_iff _).2
   ⟨mi, injective_iff_surjective.1 mi⟩)).ne_zero (det_toMatrix' (PE t) ▸ w)).elim
 obtain ⟨Bp, p3⟩ := (isCompact_Icc.prod (s1P (0 : E 8)
  2)).exists_bound_of_continuousOn mm.continuous.continuousOn
 set fs := (f.symm : E 8 →L[ℝ] E 8); obtain ⟨c9, nb, hc9⟩ : ∃ x, 1 ≤ x ∧ ‖fs‖ * max 1 Bp ≤ x :=
  ⟨max 1 _, s1V _ _, s1H _ _⟩
 have x3 : 0 < 4 * c9 := by linarith only [nb]
 obtain ⟨ho, ac, cf⟩ : ∃ x > 0, 4 * (c9 * x) = c :=
  ⟨c / (4 * c9), div_pos n5 x3, (mul_assoc 4 c9 _).symm.trans (mul_div_cancel₀ c x3.ne')⟩
 have jb {x} {m : ℝ} (hx : ‖x‖ ≤ 4 * ho * m) (hc : ‖fs‖ * m ≤ c9) : ‖f.symm x‖ ≤ c :=
  (fs.le_opNorm x).trans ((s1a hx (s1n fs)).trans
   (by linarith only [cf, s1a hc ac.le]))
 have jK := s6_u (a := K) _ rfl; have jO := s6_u (a := O) _ rfl
 obtain ⟨gi, e8, cg, h8, k⟩ := s6_5 C A a; set U := s6_3 C A a; set g := s6_4 C A a
 have ch s : C + a ≤ U s ∧ U s ≤ A - a := ⟨by
  dsimp only [U, s6_3]; linarith only [mul_nonneg (am (-1 / 2) (1 / 2) s) (sub_nonneg.2 b8.2.1)], by
  dsimp only [U, s6_3]
  linarith only [s1p (sub_nonneg.2 (aj (-1 / 2) (1 / 2) s)) (sub_nonneg.2 b8.2.1)]⟩
 have e9 s : U s ∈ Icc (-2) 2 ∧ a ≤ |U s - C| ∧ a ≤ |U s - A| :=
  ⟨⟨by linarith only [fx, l, (ch s).1], by linarith only [fy, l, (ch s).2]⟩,
  by linarith only [(ch s).1, le_abs_self (U s - C)],
  by linarith only [(ch s).2, neg_le_abs (U s - A)]⟩
 have af {q} {b : ℝ} {pr : E 8 → E 4} (j : ‖q‖ ≤ c) (hb : b ∈ Icc 0 1)
  (hc : b = 0 ∨ q ≠ 0 ∧ (b < 1 → 1 / 12 ≤ o (pr q) / o q)) : |a * (1 - 2 * b)| ≤ ε ∧
  ((q ≠ 0 ∧ 1 / 16 ≤ o (pr q) / o q) ∨ (0 < |a * (1 - 2 * b)| ∧ 2 * v * ‖q‖ ≤ |a * (1 - 2 * b)|)) :=
  have bd : 2 * v * ‖q‖ ≤ a := by
   linarith only [hr0, s1a j v0.le, s1p v0.le (s1n q)]
  ⟨by rw [abs_mul, abs_of_pos l]
      have h1 : |1 - 2 * b| ≤ 1 := abs_le.2 ⟨by linarith only [hb.2], by linarith only [hb.1]⟩
      linarith only [l, F, mul_le_of_le_one_right l.le h1],
   hc.elim (fun e => inr (by rw [e, mul_zero, sub_zero, mul_one, abs_of_pos l]; exact ⟨l, bd⟩)) fun
    ⟨d, fl⟩ => if h : b < 1 then inl ⟨d, le_trans (by norm_num) (fl h)⟩ else inr (by
     rw [le_antisymm hb.2 (not_lt.1 h), show a * (1 - 2 * 1) = -a by ring, abs_neg, abs_of_pos l]
     exact ⟨l, bd⟩)⟩
 have k9 {q : E 8} {b t : ℝ} (j : ‖q‖ ≤ c) (hb : b ∈ Icc 0 1) (ht : t ∈ Icc 0 1) :=
  let w := a * (1 - 2 * b)
  (⟨fun h => by
     obtain ⟨x, y⟩ := af j hb h
     simpa using mp (s := C + w) (j.trans D) (by simpa [w] using x) (by simpa [w] using y) t ht,
    fun h => by
     obtain ⟨x, y⟩ := af j hb h; rw [fa, neg_sub]
     simpa [sub_eq_neg_add] using mq (s := A - w) (j.trans D) (by simpa [w] using x)
      (by simpa [w] using y) t ht⟩ :
   ((b = 0 ∨ q ≠ 0 ∧ (b < 1 → 1 / 12 ≤ o (K q) / o q)) →
    (1 - t) • G q (C + w) + t • L1 (snoc (K q) (w + hf (O q))) ≠ 0) ∧
   ((b = 0 ∨ q ≠ 0 ∧ (b < 1 → 1 / 12 ≤ o (O q) / o q)) →
    (1 - t) • G q (A - w) + t • R (snoc (O q) (w - I (K q))) ≠ 0))
 have P : (0 : ℝ) ∈ Icc 0 1 := by simp
 have x4 {q} (d : q ≠ 0) (j : ‖q‖ ≤ c) : G q (g q) ≠ 0 :=
  if c1 : ao q ≤ -1 / 2 then by
   rw [(k d).1 c1]; simpa using (k9 j (jK.2.1 q) P).1 (inr ⟨d, jK.2.2.2.2⟩)
  else if c2 : 1 / 2 ≤ ao q then by
   rw [(k d).2.1 c2]; simpa using (k9 j (jO.2.1 q) P).2 (inr ⟨d, jO.2.2.2.2⟩)
  else by rw [((k d).2.2 (abs_le.2 ⟨by linarith only [c1], by linarith only [c2]⟩)).2.2]
          exact dg q j _ (e9 _)
 obtain ⟨cdb, _, ib, zb, ob, _⟩ := s6_2; set gm := s6_6 G L1 R C A a
 have x5 := cdb.comp contDiff_neg
 have i0 : ContDiff ℝ ∞ gm := (((((contDiff_const.sub x5).sub cdb).smul (f1.comp
  (contDiff_const.prodMk gi))).add (x5.smul s1d)).add (cdb.smul
  s1d)).const_smul a⁻¹
 have ea s (B : s ≤ -9 / 16) : gm s = L1 (snoc 0 1) := by
  dsimp only [gm, s6_6]; rw [ob (by linarith only [B]), zb (by linarith only [B])]
  simp [← L1.map_smul, s6_7 l.ne']
 have ec s (B : 9 / 16 ≤ s) : gm s = R (snoc 0 1) := by
  dsimp only [gm, s6_6]; rw [zb (by linarith only [B]), ob B]; simp [← R.map_smul, s6_7 l.ne']
 have i1 s : gm s ≠ 0 := smul_ne_zero (inv_ne_zero l.ne') (by
  have ms : ‖(0 : E 8)‖ ≤ c := norm_zero (E := E 8) ▸ n5.le
  have h0 : (-1 / 2 : ℝ) < 1 / 2 := by norm_num
  have k0 : K 0 = 0 := rfl; have o0 : O 0 = 0 := rfl; by_cases c1 : s ≤ -1 / 2
  · rw [s6_3, aa h0 c1, zb (c1.trans h0.le)]
    simpa [k0, o0] using (k9 ms P (ib (-s))).1 (inl rfl)
  by_cases c2 : 1 / 2 ≤ s
  · rw [s6_3, ag h0 c2, zb (by linarith only [c2])]
    simpa [k0, o0] using (k9 ms P (ib s)).2 (inl rfl)
  rw [zb (by linarith only [c1]), zb (not_le.1 c2).le]; simpa using dg 0 ms (U s) (e9 s))
 obtain ⟨d1, d2', pw, d9, px⟩ := hopfInv_genWhitehead L1 R i0 i1
  (fun s B => ea s (B.trans (by norm_num))) (fun s B => ec s (le_trans (by norm_num) B))
 let T (u : E 8) := g (f.symm (u - n))
 have ej : ContDiffOn ℝ ∞ T {u | u ≠ n} := e8.comp (f.symm.contDiff.comp (contDiff_id.sub
  s1d)).contDiffOn fun _ (hu : _ ≠ n) h => hu (sub_eq_zero.1 (f.symm.injective (h.trans
  f.symm.map_zero.symm)))
 refine ⟨T, ho, d1, -d2', ac, pw, by rcases d9 with rfl | rfl <;> simp, ej,
  fun u fk po => ?_, fun δ hdl hle => ?_⟩
 · set q := f.symm (u - n); have du : u = n + f q := by simp [q]
   have hj : q ≠ 0 := fun h => fk.ne' (by simp [du, h, a4])
   have j : ‖q‖ ≤ c := jb (m := 1) (by linarith only [(ak (u - n)).trans po, ac])
    (by simpa only [mul_one] using
     (le_mul_of_one_le_right (s1n fs) (s1V 1 Bp)).trans hc9)
   have mu : g q ∈ Ioo (-2) 2 := ⟨by
    dsimp only [g, s6_4]; linarith only [b8.1, l, (ch (ao q)).1,
     mul_le_of_le_one_right l.le (jK.2.1 q).2, s1p l.le (jO.2.1 q).1], by
    dsimp only [g, s6_4]; linarith only [b8.2.2, l, (ch (ao q)).2, mul_nonneg l.le (jK.2.1 q).1,
     mul_le_of_le_one_right l.le (jO.2.1 q).2]⟩
   have nd s (B : s ∈ Icc (-2) 2) (X : G q s = 0) : (g q < s ∧ 0 < f6 (snoc u s)) ∨ (s < g q ∧
    f6 (snoc u s) < 0) := by
    have j1 := j.trans (D.trans a1); by_cases h1 : |s - C| < a
    · have ae : |s - C| ≤ ε := by linarith only [h1, l, F]
      have dy : s6_t K q = 1 := le_antisymm (jK.2.1 q).2 (not_lt.1 fun hl => mp (j.trans D)
       ae (inl ⟨hj, le_trans (by norm_num) (jK.2.2.2.2 hl)⟩) 0 P (by simpa using X))
      exact inl ⟨by
       rw [(k hj).1 (((h8 hj).1 (dy ▸ one_pos)).le.trans (by norm_num)), dy]
       linarith only [(abs_lt.1 h1).1], du ▸ b1 q s (j1.trans c1) (ae.trans (a1.trans c1))⟩
    have h2 : |s - A| < a := lt_of_not_ge fun hg => dg q j s ⟨B, not_lt.1 h1, hg⟩ X
    have ae : |s - A| ≤ ε := by linarith only [h2, l, F]
    have e0 : s6_t O q = 1 := le_antisymm (jO.2.1 q).2 (not_lt.1 fun hl => mq (j.trans D)
     ae (inl ⟨hj, le_trans (by norm_num) (jO.2.2.2.2 hl)⟩) 0 P (by simpa using X))
    exact inr ⟨by
     rw [(k hj).2.1 (le_trans (by norm_num) ((h8 hj).2 (e0 ▸ one_pos)).le), e0]
     linarith only [(abs_lt.1 h2).2], du ▸ b2 q s (j1.trans c2) (ae.trans (a1.trans c2))⟩
   have hG {s} (X : N u s = 0) : G q s = 0 := by rwa [du] at X
   exact ⟨mu, fun X => x4 hj j (hG X), fun s B X => ((nd s ⟨B.1, B.2.trans mu.2.le⟩ (hG
    X)).resolve_left fun h => B.2.not_gt h.1).2, fun s B X => ((nd s ⟨mu.1.le.trans B.1, B.2⟩ (hG
    X)).resolve_right fun h => B.1.not_gt h.1).2⟩
 · have hδ : 4 * δ ≤ c := by
    linarith only [cf, s1l nb hdl.le,
     s1a hle (one_pos.le.trans nb)]
   have hw : ContDiff ℝ ∞ fun p : ℝ × E 8 => n + δ • PE p.1 p.2 := contDiff_const.add (mm.const_smul
    δ)
   rw [(s6_c (H := fun p => N (n + δ • PE p.1 p.2) (T (n + δ • PE p.1 p.2))) (aw.comp_contDiffOn
    (hw.contDiffOn.prodMk (ej.comp hw.contDiffOn fun p (hp : p ∈ Icc 0 1 ×ˢ s6_A)
    (h : n + δ • PE p.1 p.2 = n) => mn p.1 p.2 (s6_b hp.2)
    ((smul_eq_zero.1 (add_left_cancel (h.trans (add_zero n).symm))).resolve_left hdl.ne'))))
    (fun t ht q d => by
     have pc := (p3 (t, q) ⟨ht, mem_closedBall_zero_iff.2
      (by linarith only [ak q, show o q < 5 / 4 from d.2])⟩).trans (s1H 1 Bp)
     have j := jb (x := δ • PE t q) (m := max 1 Bp) (by
      rw [norm_smul, norm_eq_abs, abs_of_pos hdl]; linarith only
       [mul_le_mul hle pc (s1n _) ac.le, mul_pos ac (one_pos.trans_le (s1V 1 Bp))])
      hc9
     simpa [G, T] using x4 (fun h => mn t q (s6_b d) ((smul_eq_zero.1 (f.symm.injective (h.trans
      f.symm.map_zero.symm))).resolve_left hdl.ne')) j)
    (funext fun x => by
     simp only [show PE 0 x = f x by rw [p1]; rfl, T, add_sub_cancel_left, map_smul,
      f.symm_apply_apply, cg hdl]; rw [← f.map_smul]) (funext fun _ => by rw [p2])).symm,
    s6_h f1 L1 R hf I l hdl hδ (fun {q} hq => by
     have bd (lm : E 4 →L[ℝ] ℝ) (pr : E 8 → E 4) (hl : ‖lm‖ ≤ v) (hp : ‖pr q‖ ≤ ‖q‖) :
      |lm (pr q)| ≤ a / 4 := (lm.le_opNorm _).trans
      ((mul_le_mul hl (hp.trans hq) (s1n _) v0.le).trans (by linarith only [hr0]))
     exact ⟨bd hf O (by linarith only [vf]) (s6_x _ q),
      bd I K (by linarith only [vI]) (s6_x _ q)⟩) k9 (fun q j s => dg q j _ (e9 s)) i0 i1
     ea ec, px]; ring
private lemma s6_8 {A B : Type} [NormedAddCommGroup A] [NormedSpace ℝ A] [FiniteDimensional ℝ A]
 [NormedAddCommGroup B] [NormedSpace ℝ B] [FiniteDimensional ℝ B] [MeasurableSpace B] [BorelSpace B]
 (c : Measure B) [c.IsAddHaarMeasure] (g : Module.finrank ℝ A = Module.finrank ℝ B) {U : Set A} (h :
 IsOpen U) {a : A → B} (j : ContDiffOn ℝ ∞ a U) {S : Set A} (f : S ⊆ U) (P : ∀ x ∈ S, ¬Injective
 (fderiv ℝ a x)) : c (a '' S) = 0 := by
 let L := (LinearEquiv.ofFinrankEq A B g).symm.toContinuousLinearEquiv
 rw [show a '' S = (a ∘ L) '' (L.symm '' S) by ext; simp]
 exact addHaar_image_eq_zero_of_det_fderivWithin_eq_zero c
  (fun z ⟨x, k, e⟩ => (((show L z = x by simp [← e]) ▸ (ar j (h.mem_nhds
   (f k))).hasFDerivAt).comp z L.hasFDerivAt).hasFDerivWithinAt)
  fun z ⟨x, k, e⟩ => by_contra fun d => P x k fun _ _ b => L.symm.injective
   (((End.isUnit_iff _).1 ((isUnit_iff_isUnit_det _).2 (Ne.isUnit d))).1
    (by rw [show x = L z by simp [← e]] at b; simpa using b))
private lemma exists_generic_quad_pert {n : E 9 → E 5} (cg : ContDiff ℝ ∞ n) : ∃ a b c : E 5, (∀ s :
 ℝ, |s| ≤ 2 → o (a + s • b + s ^ 2 • c) < 1 / 2) ∧ (∀ u f d, f < d → n (snoc u f) + a + f • b + f ^
 2 • c = 0 → n (snoc u d) + a + d • b + d ^ 2 • c = 0 → Bijective (fderiv ℝ (fun p : E 8 × ℝ × ℝ =>
 (n (snoc p.1 p.2.1) + a + p.2.1 • b + p.2.1 ^ 2 • c, n (snoc p.1 p.2.2) + a + p.2.2 • b + p.2.2 ^ 2
 • c)) (u, f, d))) ∧ (∀ u f d I, f < d → d < I → ¬(n (snoc u f) + a + f • b + f ^ 2 • c = 0 ∧ n
 (snoc u d) + a + d • b + d ^ 2 • c = 0 ∧ n (snoc u I) + a + I • b + I ^ 2 • c = 0)) := by
 have ht : ContDiff ℝ ∞ fun q : E 8 × ℝ => n (snoc q.1 q.2) := cg.comp (s6_e contDiff_fst
  s13)
 let Q := E 8 × ℝ × ℝ × ℝ; let k : Set Q := {p | p.2.1 < p.2.2.1 ∧ p.2.2.1 < p.2.2.2}
 let X (p : Q) := p.2.1; let m (p : Q) := p.2.2.1; let sC (p : Q) := p.2.2.2
 have z : ContDiff ℝ ∞ X := contDiff_fst.comp s13
 have c2 : ContDiff ℝ ∞ fun p : Q => p.2.2 := contDiff_snd.comp s13
 have cb : ContDiff ℝ ∞ m := contDiff_fst.comp c2; have cc : ContDiff ℝ ∞ sC := contDiff_snd.comp c2
 have hu : IsOpen k := (isOpen_lt z.continuous cb.continuous).inter (isOpen_lt cb.continuous
  cc.continuous)
 let dd (a b : Q → ℝ) (p : Q) : E 5 := (b p - a p)⁻¹ • (n (snoc p.1 (a p)) - n (snoc p.1 (b p)))
 let cr (p : Q) : E 5 := (sC p - X p)⁻¹ • (dd m sC p - dd X m p)
 let br (p : Q) : E 5 := dd X m p - (X p + m p) • cr p
 let D0 (p : Q) : E 5 × E 5 × E 5 := (cr p, -n (snoc p.1 (X p)) - X p • br p - X p ^ 2 • cr p, br p)
 have gn (a : Q → ℝ) (B : ContDiff ℝ ∞ a) := (ht.comp (contDiff_fst.prodMk B)).contDiffOn (s := k)
 have iv {a b : Q → ℝ} (B : ContDiff ℝ ∞ a) (U : ContDiff ℝ ∞ b) (hn : ∀ p ∈ k, a p < b p) :=
  (U.sub B).contDiffOn.inv (s := k) fun _ h => sub_ne_zero.2 (hn _ h).ne'
 have cd {a b} B U hn : ContDiffOn ℝ ∞ (dd a b) k := (iv B U hn).smul ((gn a B).sub (gn b U))
 have d1 := cd z cb fun _ h => h.1
 have kc : ContDiffOn ℝ ∞ cr k := (iv z cc fun _ h => h.1.trans h.2).smul
  ((cd cb cc fun _ h => h.2).sub d1)
 have kb : ContDiffOn ℝ ∞ br k := d1.sub ((z.add cb).contDiffOn.smul kc)
 have h7 : ContDiffOn ℝ ∞ D0 k := kc.prodMk ((((gn X z).neg.sub (z.contDiffOn.smul kb)).sub ((z.pow
  2).contDiffOn.smul kc)).prodMk kb)
 let mv := (volume : Measure (E 5)); have := Measure.prod.instIsAddHaarMeasure mv mv
 have := Measure.prod.instIsAddHaarMeasure mv (volume : Measure (E 5 × E 5))
 set P0 : Q × E 4 → _ := D0 ∘ Prod.fst
 have bl : volume (P0 '' (k ×ˢ univ)) = 0 := s6_8 volume (by simp [Q]) (hu.prod isOpen_univ)
  (h7.comp contDiffOn_fst fun _ h => h.1) Subset.rfl fun p hp hi => by
   simpa using congrFun (congrArg Prod.snd (@hi (0, single 0 1) 0 (by
    rw [((ar h7 (hu.mem_nhds hp.1)).hasFDerivAt.comp p hasFDerivAt_fst).fderiv]; rfl))) 0
 obtain ⟨T, d0, bf, da⟩ := exists_measurable_superset_of_null bl
 let H : Set (E 5) := ball 0 (1 / 45); have hm : 0 < volume H := measure_ball_pos _ 0 (by norm_num)
 obtain ⟨c, dc, dg⟩ : ∃ c ∈ H, volume (Prod.mk c ⁻¹' T) = 0 := by_contra fun B => hm.ne'
  (s1Y (fun c hc h0 => B ⟨c, hc, h0⟩) (ae_iff.1 ((lintegral_eq_zero_iff
  (measurable_measure_prodMk_left bf)).1 ((Measure.prod_apply bf).symm.trans da))))
 let G := E 8 × ℝ × ℝ; let A := E 5 × E 5; let N (u : E 8) (s : ℝ) := n (snoc u s) + s ^ 2 • c
 have q2 : volume {l : A | ∃ u f d, f < d ∧ N u f + l.1 + f • l.2 = 0 ∧ N u d + l.1 + d • l.2 = 0 ∧
  ¬Bijective (fderiv ℝ (fun p : G => (N p.1 p.2.1 + l.1 + p.2.1 • l.2, N p.1 p.2.2 + l.1 + p.2.2 •
  l.2)) (u, f, d))} = 0 := by
  have hw : ContDiff ℝ ∞ fun q : E 8 × ℝ => N q.1 q.2 := ht.add ((contDiff_snd.pow 2).smul
   s1d)
  let D : Set G := {p | p.2.1 < p.2.2}
  have h3 : ContDiff ℝ ∞ fun p : G => p.2.1 := contDiff_fst.comp s13
  have hj : ContDiff ℝ ∞ fun p : G => p.2.2 := contDiff_snd.comp s13
  have hk : IsOpen D := isOpen_lt h3.continuous hj.continuous
  let C (p : G) := (p.2.2 - p.2.1)⁻¹ • (N p.1 p.2.1 - N p.1 p.2.2)
  let j (p : G) : A := (-(N p.1 p.2.1 + p.2.1 • C p), C p)
  have h4 := hw.comp (contDiff_fst.prodMk h3); have hl := hw.comp (contDiff_fst.prodMk hj)
  have hz : ContDiffOn ℝ ∞ C D := ((hj.sub h3).contDiffOn.inv fun _ (h : _ < _) => sub_ne_zero.2
   h.ne').smul (h4.sub hl).contDiffOn
  have h8 : ContDiffOn ℝ ∞ j D := (h4.contDiffOn.add (h3.contDiffOn.smul hz)).neg.prodMk hz
  refine s1Y (fun l ⟨u, f, d, P, e1,
   e2, hnb⟩ => ?_) (s6_8 (S := {p ∈ D | ¬Injective (fderiv ℝ j p)}) volume (by simp [G, A]) hk h8
    (fun _ h => h.1) fun _ h => h.2)
  have hd : d - f ≠ 0 := sub_ne_zero.2 P.ne'; have U : C (u, f, d) = l.2 := funext fun i => by
   have g := congrFun e1 i; have a2 := congrFun e2 i
   simp only [C, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, Pi.zero_apply, smul_eq_mul] at g a2 ⊢
   rw [show N u f i - N u d i = (d - f) * l.2 i by linarith, inv_mul_cancel_left₀ hd]
  have M : j (u, f, d) = l := Prod.ext (by
   simp only [j, U]; exact (eq_neg_of_add_eq_zero_left (by
    simpa only [add_assoc, add_left_comm l.1] using e1)).symm) U
  refine ⟨(u, f, d), ⟨P, fun b8 => hnb ?_⟩, M⟩
  suffices hF : Injective (fderiv ℝ (fun p : G => (N p.1 p.2.1 + l.1 + p.2.1 • l.2, N p.1 p.2.2 +
   l.1 + p.2.2 • l.2)) (u, f, d)) from ⟨hF,
   (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (by simp [G])).1 hF⟩
  intro v1 v2 hv; set r : G := (u, f, d); set w := v1 - v2
  have h9 := (ar h8 (hk.mem_nhds (show r ∈ D from P))).hasFDerivAt
  have R : HasFDerivAt (Prod.snd : G → ℝ × ℝ) (snd ℝ (E 8) (ℝ × ℝ)) r := hasFDerivAt_snd
  have d1 := (ar h4.contDiffOn univ_mem (x := r)).hasFDerivAt
  have d2 := (ar hl.contDiffOn univ_mem (x := r)).hasFDerivAt
  have s1 := hasFDerivAt_fst.comp r R; have s2 := hasFDerivAt_snd.comp r R
  have a3 := ((d1.add_const l.1).add (s1.smul_const l.2)).prodMk ((d2.add_const l.1).add
   (s2.smul_const l.2))
  have ac := (congrArg (· w) a3.fderiv.symm).trans
   ((map_sub (fderiv ℝ _ r) v1 v2).trans (sub_eq_zero.2 hv))
  have af (hf : G → E 5) (sf : G → ℝ) {df : G →L[ℝ] E 5} {ds : G →L[ℝ] ℝ} (ch : HasFDerivAt hf df r)
   (cj : HasFDerivAt sf ds r) (cn : ∀ p ∈ D, hf p + (j p).1 + sf p • (j p).2 = 0) (h0 : df w + ds w
   • l.2 = 0) : (fderiv ℝ j r w).1 + sf r • (fderiv ℝ j r w).2 = 0 := by
   have he := congrArg (· w) (((ch.add h9.fst).add (cj.smul h9.snd)).unique ((hasFDerivAt_const (0 :
    E 5) r).congr_of_eventuallyEq (s1f (hk.mem_nhds P) cn)))
   rw [M] at he; ext i; have i1 := congrFun he i; have i2 := congrFun h0 i
   simp only [add_apply, smul_apply, coe_comp, comp_apply, ContinuousLinearMap.smulRight_apply,
    ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', zero_apply, Pi.add_apply,
    Pi.smul_apply, Pi.zero_apply, smul_eq_mul] at i1 i2 ⊢
   linarith only [i1, i2]
  have aw := af _ _ d1 s1 (fun _ _ => by simp [j]) (congrArg Prod.fst ac)
  have c9 := af _ _ d2 s2 (fun p (hp : p.2.1 < p.2.2) => by
   dsimp only [comp_apply, j, C]; generalize N p.1 p.2.1 = x, N p.1 p.2.2 = y
   rw [show y + -(x + p.2.1 • _) + p.2.2 • _ = y - x + (p.2.2 - p.2.1) • _ by rw [sub_smul]; abel,
    smul_inv_smul₀ (sub_ne_zero.2 hp.ne')]; abel) (congrArg Prod.snd ac)
  have b1 : (fderiv ℝ j r w).2 = 0 := funext fun i => by
   have g := congrFun aw i; have a2 := congrFun c9 i
   simp only [r, comp_apply, Pi.add_apply, Pi.smul_apply, Pi.zero_apply, smul_eq_mul] at g a2
   exact (mul_eq_zero.1 (show (d - f) * _ = 0 by rw [sub_mul]; linarith only [g, a2])).resolve_left
    hd
  exact b8 (sub_eq_zero.1 ((map_sub _ v1 v2).symm.trans
   (Prod.ext (by simpa [b1] using aw) b1 : fderiv ℝ j r w = 0)))
 obtain ⟨⟨a, b⟩, M, hg⟩ := not_subset.1 fun P => (by
  rw [Measure.volume_eq_prod, Measure.prod_prod]
  exact ENNReal.mul_pos hm.ne' hm.ne' : 0 < volume (H ×ˢ H)).ne'
  (s1Y P (measure_union_null dg q2))
 have S {v} (hv : v ∈ H) : o v < 1 / 15 := (bo v).trans_lt ((s1K
  (mem_ball_zero_iff.1 hv) (by norm_num)).trans_le
  (by rw [← s1R (by norm_num), sqrt_le_iff]; norm_num))
 have na (u s x y) : N u s + x + s • y = n (snoc u s) + x + s • y + s ^ 2 • c := by
  dsimp only [N]; abel
 refine ⟨a, b, c, fun s P => ?_, fun u f d hq e1 e2 => by_contra fun h => hg (inr ⟨u, f, d, hq, (na
  u f a b).trans e1, (na u d a b).trans e2, by simp only [na]; exact h⟩), fun u f d I hq h23 ⟨e1,
  e2, e3⟩ => hg (inl (d0 ⟨((u, f, d, I), 0), ⟨⟨hq, h23⟩, trivial⟩, ?_⟩))⟩
 · have h1 := (ai (a + s • b) (s ^ 2 • c)).trans (add_le_add (ai a (s • b)) le_rfl); rw [a5, a5,
    abs_of_nonneg (s1S s)] at h1
   linarith [h1, S M.1, S M.2, S dc, mul_le_mul P (S M.2).le
    (a6 b) two_pos.le, mul_le_mul (sq_abs s ▸ (s14 (s1w s) P 2).trans_eq (by
   norm_num) : s ^ 2 ≤ 4) (S dc).le (a6 c) (by norm_num)]
 · let B s := n (snoc u s) + a + s • b + s ^ 2 • c
   have F {s} (e : B s = 0) : n (snoc u s) = -(a + s • b + s ^ 2 • c) :=
    eq_neg_of_add_eq_zero_left (by simpa [B, add_assoc] using e)
   have hd {x y} (h : x < y) (ex : B x = 0) (ey : B y = 0) :
    (y - x)⁻¹ • (n (snoc u x) - n (snoc u y)) = b + (x + y) • c := by
    rw [F ex, F ey, show -(a + x • b + x ^ 2 • c) - -(a + y • b + y ^ 2 • c) = (y - x) • b +
     (y ^ 2 - x ^ 2) • c by simp only [sub_smul]; abel, show y ^ 2 - x ^ 2 = (y - x) * (x + y) by
     ring, mul_smul, ← smul_add, inv_smul_smul₀ (sub_ne_zero.2 h.ne')]
   have t := hd hq e1 e2; have x6 := hd h23 e2 e3
   have ec : cr (u, f, d, I) = c := by
    dsimp only [cr, dd, X, m, sC]
    rw [t, x6, add_sub_add_left_eq_sub, ← sub_smul, show d + I - (f + d) = I - f by ring,
     inv_smul_smul₀ (sub_ne_zero.2 (hq.trans h23).ne')]
   have eb : br (u, f, d, I) = b := by simp [br, dd, X, m, t, ec]
   exact Prod.ext ec (Prod.ext (by dsimp only [P0, comp_apply, D0, X]; rw [F e1, eb, ec]; abel) eb)
private lemma local_crossing_decomp {c : E 8 → ℝ → E 5} (a1 : ContDiff ℝ ∞ (fun p : E 8 × ℝ => c p.1
 p.2)) (n : E 8) {g l : ℝ} (bl : c n g = 0) (bw : c n l = 0) (a2 : Bijective (fderiv ℝ (fun p : E 8
 × ℝ × ℝ => (c p.1 p.2.1, c p.1 p.2.2)) (n, g, l))) : ∃ (e : E 8 ≃L[ℝ] E 8) (h8 h9 : E 5 ≃L[ℝ] E 5)
 (B D : E 4 →L[ℝ] ℝ) (cL M : ℝ), 0 < LinearMap.det e.toLinearMap ∧ 0 < cL ∧ 1 ≤ M ∧ (∀ z, cL * ‖z‖ ≤
 ‖h8 z‖) ∧ (∀ z, cL * ‖z‖ ≤ ‖h9 z‖) ∧ (∀ q s, ‖q‖ ≤ 2 → |s - g| ≤ 1 → ‖c (n + e q) s - h8 (snoc (K
 q) (s - g + B (O q)))‖ ≤ M * (‖q‖ ^ 2 + (s - g) ^ 2)) ∧ (∀ q s, ‖q‖ ≤ 2 → |s - l| ≤ 1 → ‖c (n + e
 q) s - h9 (snoc (O q) (s - l + D (K q)))‖ ≤ M * (‖q‖ ^ 2 + (s - l) ^ 2)) := by
 let A (s : ℝ) := fderiv ℝ (fun u => c u s) n; let v (s : ℝ) := deriv (fun t => c n t) s
 have hD (s : ℝ) : HasFDerivAt (fun p : E 8 × ℝ => c p.1 p.2) ((A s).comp (.fst ℝ _ _) + (snd ℝ _
  _).smulRight (v s)) (n, s) := by
  have hd := (ar a1.contDiffOn univ_mem (x := (n, s))).hasFDerivAt
  refine hd.congr_fderiv (ContinuousLinearMap.ext fun ⟨du, ds⟩ => ?_)
  have h1 := congrArg (· du) (hd.comp n ((hasFDerivAt_id n).prodMk (hasFDerivAt_const (𝕜 := ℝ) s
   n))).fderiv.symm
  have h2 := (hd.comp_hasDerivAt s
   (((hasFDerivAt_const n s).prodMk (hasFDerivAt_id s)).hasDerivAt)).deriv.symm
  rw [show ((du, ds) : E 8 × ℝ) = (du, 0) + ds • (0, 1) by ext <;> simp, map_add, map_smul]
  exact (congrArg₂ (· + ·) h1 (congrArg (ds • ·) h2)).trans (by simp [A, v, comp_def])
 have w : Bijective fun p : E 8 × ℝ × ℝ => (A g p.1 + p.2.1 • v g, A l p.1 + p.2.2 • v l) := by
  let q0 := (n, g, l); have hg : HasFDerivAt Prod.snd (snd ℝ (E 8) (ℝ × ℝ)) q0 := hasFDerivAt_snd
  have hf := (((hD g).comp q0 ((hasFDerivAt_fst (F := ℝ × ℝ)).prodMk (hasFDerivAt_fst.comp q0
   hg))).prodMk ((hD l).comp q0 ((hasFDerivAt_fst (F := ℝ × ℝ)).prodMk (hasFDerivAt_snd.comp q0
   hg)))).fderiv
  exact (funext fun q => (congrArg (· q) hf).symm) ▸ a2
 have hh s (hs : Surjective fun p : E 8 × ℝ => A s p.1 + p.2 • v s) : ∃ (I : E 4 →ₗ[ℝ] E 8) (a3 :
  E 4 →ₗ[ℝ] ℝ), (∀ x, A s (I x) = a3 x • v s) ∧ ∀ x, I x = 0 → a3 x = 0 → x = 0 := by
  let T : E 8 × ℝ →ₗ[ℝ] E 5 := (A s).toLinearMap.comp (.fst ℝ _ _) + (LinearMap.snd ℝ _ _).smulRight
   (v s)
  have hr := LinearMap.finrank_range_add_finrank_ker T
  rw [LinearMap.range_eq_top.2 hs, finrank_top] at hr
  set K0 := LinearMap.ker T; have hd : Module.finrank ℝ K0 = 4 := by
   simp only [Module.finrank_prod, Module.finrank_fin_fun, Module.finrank_self] at hr; omega
  let bE := (Module.finBasisOfFinrankEq ℝ K0 hd).equivFun.symm
  let sb := K0.subtype.comp bE.toLinearMap
  exact ⟨(LinearMap.fst ℝ _ _).comp sb, -((LinearMap.snd ℝ _ _).comp sb),
   fun x => by simpa [sb, neg_smul] using eq_neg_of_add_eq_zero_left (bE x).2,
   fun x H h2 => bE.injective (by rw [map_zero]; exact Subtype.ext (Prod.ext H (neg_eq_zero.1 h2)))⟩
 obtain ⟨I, R, U, h4⟩ := hh g fun y => let ⟨p, e⟩ := w.2 (y, 0); ⟨(p.1, p.2.1), (Prod.mk.inj e).1⟩
 obtain ⟨E2, X, h3, ab⟩ := hh l fun y => let ⟨p, e⟩ := w.2 (0, y); ⟨(p.1, p.2.2), (Prod.mk.inj e).2⟩
 let j {m : ℕ} (d : ℝ) : E (m + 1) →ₗ[ℝ] E (m + 1) := ⟨⟨fun y => update y 0 (d * y 0), fun _ _ =>
  funext fun i => by
   by_cases h : i = 0 <;> simp [h, mul_add]⟩, fun _ _ => funext fun i => by
   by_cases h : i = 0 <;> simp [h, mul_left_comm]⟩
 let pl {m} (f : Fin 4 → Fin m) : E m →ₗ[ℝ] E 4 := .pi fun i => .proj (f i)
 let Er (d : ℝ) : E 8 →ₗ[ℝ] E 8 := I.comp ((j d).comp (pl (castAdd 4))) + E2.comp (pl (natAdd 4))
 have hl : Injective (Er 1) := fun a b h => by
  set q := a - b; have hs : I (O q) + E2 (K q) = 0 := by
   simpa [j] using (show I (j 1 (O q)) + E2 (K q) = 0 from (map_sub (Er 1) a b).trans
    (sub_eq_zero.2 h))
  have N := @w.1 (I (O q), -R (O q), X (K q)) 0 (Prod.ext (by simp [U, neg_smul])
   (by simp [eq_neg_of_add_eq_zero_left hs, h3]))
  have n1 := (Prod.mk.inj N).1; have n2 := Prod.mk.inj (Prod.mk.inj N).2
  have hx := h4 _ n1 (neg_eq_zero.1 n2.1); have hy := ab _ (by rwa [n1, zero_add] at hs) n2.2
  exact sub_eq_zero.1 (funext fun k => if hk : k.1 < 4 then congrFun hx ⟨k.1, hk⟩ else (congrArg q
   (Fin.ext (by dsimp only [natAdd]; omega)) : q k = K q ⟨k.1 - 4, by omega⟩).trans (congrFun hy
   ⟨k.1 - 4, by omega⟩))
 have hn : (Er 1).det ≠ 0 := ((isUnit_iff_isUnit_det _).1 ((End.isUnit_iff _).2 ⟨hl,
  injective_iff_surjective.1 hl⟩)).ne_zero
 let d0 : ℝ := if 0 < (Er 1).det then 1 else -1; have ho : 0 < (Er d0).det := by
  dsimp only [d0]; split_ifs with h; · exact h
  rw [show Er (-1) = (Er 1).comp (j (m := 7) (-1)) from LinearMap.ext fun q => by
   change I (j (-1) (O q)) + E2 (K q) = I (j 1 (O (j (-1) q))) + E2 (K (j (-1) q))
   exact congrArg₂ (· + ·) (congrArg I (funext fun i => by
     by_cases hi : i = 0 <;> simp [j, O, hi, ext_iff]))
    (congrArg E2 (funext fun i => (update_of_ne (a := natAdd 4 i) (a' := 0)
     (ne_of_val_ne (by simp)) _ _).symm)),
   det_comp, s6_m (j (m := 7) (-1)) (-1) fun _ => rfl, mul_neg_one]
  exact neg_pos.2 (s17 (not_lt.1 h) hn)
 let e := (LinearEquiv.ofBijective (Er d0) ((End.isUnit_iff _).1 ((isUnit_iff_isUnit_det _).2
  ho.ne'.isUnit))).toContinuousLinearEquiv
 let E1 := I.comp (j d0); let B := (R.comp (j d0)).toContinuousLinearMap
 let D := X.toContinuousLinearMap
 have h4' x (H : E1 x = 0) (h2 : B x = 0) : x = 0 := funext fun i => by
  have ht := congrFun (h4 (j d0 x) H h2) i; by_cases hi : i = 0
  · subst hi; exact (mul_eq_zero.1 (by simpa [j] using ht)).resolve_left
     (by dsimp only [d0]; split_ifs <;> norm_num)
  · simpa [j, update_of_ne hi] using ht
 let h5 (s : ℝ) (Eb : E 4 →ₗ[ℝ] E 8) : E 5 →ₗ[ℝ] E 5 :=
  (A s).toLinearMap.comp (Eb.comp (pl Fin.castSucc)) + (LinearMap.proj (4 : Fin 5)).smulRight (v s)
 let hu {f : E 5 →ₗ[ℝ] E 5} (hi : ∀ z, f z = 0 → z = 0) : E 5 ≃L[ℝ] E 5 :=
  have h := (LinearMap.ker_eq_bot (f := f)).1 ((Submodule.eq_bot_iff _).2 hi)
  (LinearEquiv.ofBijective f ⟨h, injective_iff_surjective.1 h⟩).toContinuousLinearEquiv
 let z0 (z : E 5) : E 4 := fun i => z i.castSucc; let L1 := hu (f := h5 g E2) fun z hz => by
  obtain ⟨e1, e2, e3⟩ : _ ∧ _ ∧ _ := by
   simpa [Prod.ext_iff] using @w.1 (E2 (z0 z), z 4, -D (z0 z))
    0 (Prod.ext (hz.trans (by simp)) (by simp [D, h3, neg_smul]))
  exact funext (lastCases e2 (congrFun (ab _ e1 e3)))
 let L2 := hu (f := h5 l E1) fun z hz => by
  obtain ⟨e1, e2, e3⟩ : _ ∧ _ ∧ _ := by
   simpa [Prod.ext_iff] using @w.1 (E1 (z0 z), -B (z0 z), z 4)
    0 (Prod.ext (by simp [show A g (E1 _) = B _ • v g from U _, neg_smul]) (hz.trans (by simp)))
  exact funext (lastCases e3 (congrFun (h4' _ e1 e2)))
 have h7 (T : E 5 ≃L[ℝ] E 5) : ∃ c > 0, ∀ z, c * ‖z‖ ≤ ‖T z‖ := by
  let S := T.symm.toContinuousLinearMap; have p : 0 < ‖S‖ := norm_pos_iff.2 fun h => by
   simpa [S] using congrArg (fun L : E 5 →L[ℝ] E 5 => L (T (single 0 1)) 0) h
  exact ⟨‖S‖⁻¹, inv_pos.2 p, fun z => (inv_mul_le_iff₀ p).2 (by simpa [S] using S.le_opNorm (T z))⟩
 have tb {G : ℝ} (c6 : c n G = 0) : ∃ M ≥ (1 : ℝ), ∀ q s, ‖q‖ ≤ 2 → |s - G| ≤ 1 → ‖c (n + e q) s -
  (A G (e q) + (s - G) • v G)‖ ≤ M * (‖q‖ ^ 2 + (s - G) ^ 2) := by
  let P (p : E 8 × ℝ) := c (n + e p.1) (G + p.2)
  have hc : ContDiff ℝ ∞ P := a1.comp ((contDiff_const.add (e.contDiff.comp contDiff_fst)).prodMk
   (contDiff_const.add s13))
  have x7 := hc.fderiv_right (m := (1 : ℕ∞)) (coe_le_coe.2 le_top)
  obtain ⟨C, hC⟩ := (s1P 0 2).exists_bound_of_continuousOn
   (x7.fderiv_right (m := (0 : ℕ∞)) (by norm_num)).continuous.continuousOn
  set M := max (1 : ℝ) C; have bf := one_pos.le.trans (s1V 1 C)
  refine ⟨M, s1V _ _, fun q s hq hs => ?_⟩; set p : E 8 × ℝ := (q, s - G)
  have b1 : fderiv ℝ P 0 p = A G (e q) + (s - G) • v G := (congrArg (· p)
   (((by simp : (n + e 0, G + 0) = (n, G)).symm ▸ hD G : HasFDerivAt _ _
    ((fun r : E 8 × ℝ => (n + e r.1, G + r.2)) 0)).comp (0 : E 8 × ℝ)
    (((e.toContinuousLinearMap.hasFDerivAt.comp 0 hasFDerivAt_fst).const_add n).prodMk
    (hasFDerivAt_snd.const_add G))).fderiv).trans (by simp [p])
  have hd t : HasDerivAt (fun r : ℝ => P (r • p) - r • fderiv ℝ P 0 p) ((fderiv ℝ P (t • p) -
   fderiv ℝ P 0) p) t := (((ar hc.contDiffOn univ_mem).hasFDerivAt.comp_hasDerivAt t
   (by simpa using (hasDerivAt_id' t).smul_const p)).sub
   (by simpa using (hasDerivAt_id' t).smul_const _)).congr_deriv (sub_apply _ _ p).symm
  have b8 := (convex_Icc 0 1).norm_image_sub_le_of_norm_deriv_le (fun t _ => (hd
   t).differentiableAt) (C := M * ‖p‖ ^ 2) (fun t ht => by
    have hw : ‖t • p‖ = t * ‖p‖ := by rw [norm_smul, norm_eq_abs, abs_of_nonneg ht.1]
    have H := (convex_closedBall 0 2).norm_image_sub_le_of_norm_fderiv_le (C := M) (fun
     x _ => x7.differentiable one_ne_zero x) (fun x hx => (hC x hx).trans (s1H 1 C))
     (mem_closedBall_self two_pos.le) (by
      rw [mem_closedBall_zero_iff, hw]
      exact (s1C (s1n p) ht.2).trans (max_le hq ((norm_eq_abs _).trans_le
       (hs.trans one_le_two))))
    rw [(hd t).deriv]; rw [sub_zero, hw] at H
    exact ((fderiv ℝ P (t • p) - fderiv ℝ P 0).le_opNorm p).trans ((s1l H
     (s1n p)).trans (by
      rw [mul_assoc, mul_assoc t, ← sq]
      exact s1a (s1C (s1S _) ht.2) bf)))
   (x := 0) (y := 1) (by simp) (by simp)
  refine (by simpa [P, p, c6, b1] using b8 : _ ≤ M * ‖p‖ ^ 2).trans (mul_le_mul_of_nonneg_left ?_
   bf)
  rcases le_total ‖q‖ |s - G| with h | h <;> simp [p, Prod.norm_def, h, sq_nonneg]
 obtain ⟨M1, c9, ca⟩ := tb bl; obtain ⟨M2, _, cb⟩ := tb bw
 have eL {q} (s : ℝ) (Ea Eb : E 4 →ₗ[ℝ] E 8) (u1 u2 : E 4) (t : ℝ) (he : e q = Ea u1 + Eb u2) (hu1 :
  A s (Ea u1) = t • v s) (r : ℝ) : h5 s Eb (snoc u2 (r + t)) = A s (e q) + r • v s := by
  change A s (Eb fun i => (@snoc 4 (fun _ => ℝ) u2 (r + t)) i.castSucc) +
   (@snoc 4 (fun _ => ℝ) u2 (r + t)) (last 4) • v s = _
  simp only [snoc_castSucc, snoc_last, he, map_add, hu1, add_smul]; abel
 obtain ⟨c1, p1, b1⟩ := h7 L1; obtain ⟨c2, p2, b2⟩ := h7 L2
 exact ⟨e, L1, L2, B, D, min c1 c2, max M1 M2, ho, lt_min p1 p2, c9.trans (s1V _ _),
  fun z => (s1l (s1M _ _) (s1n z)).trans (b1 z),
  fun z => (s1l (s1G _ _) (s1n z)).trans (b2 z), fun
  q s hq hs => (eL g E1 E2 (O q) (K q) (B (O q)) rfl (U _) (s - g)).symm ▸ (ca q s hq hs).trans
  (s1l (s1V _ _) (add_nonneg (s1S _) (s1S _))), fun q s
  hq hs => (eL l E2 E1 (K q) (O q) (D (K q)) (add_comm _ _) (h3 _) (s - l)).symm ▸ (cb q s hq
  hs).trans (s1l (s1H _ _) (add_nonneg (s1S _) (s1S
  _)))⟩
private lemma exists_global_sep_tau {r : ℕ} {d : E 8 → ℝ → E 5} {N : E 9 → ℝ} {m : Fin r → E 8} {A :
 Fin r → E 8 → ℝ} {δ : ℝ} {bw : E r} (c6 : ContDiff ℝ ∞ (fun p : E 8 × ℝ => d p.1 p.2)) (c9 :
 ContDiff ℝ ∞ N) (f0 : 0 < δ) (ca : ∀ j, δ ≤ bw j) (e8 : ∀ j, o (m j) + 3 * δ ≤ 3 / 4) (cb : ∀ j k,
 j ≠ k → 6 * δ ≤ o (m j - m k)) (hi : ∀ j, ContDiffOn ℝ ∞ (A j) {m j}ᶜ) (cc : ∀ u, ∀ s ∈ Icc (-2 :
 ℝ) 2, d u s = 0 → N (snoc u s) ≠ 0) (h9 : ∀ u s, 5 / 8 ≤ o (snoc u s) → s ≠ 0 → (0 < s → 0 < N
 (snoc u s)) ∧ (s < 0 → N (snoc u s) < 0)) (h5 : ∀ {u : E 8} {s c : ℝ}, 0 ≤ c → (c ≤ o u ∨ c ≤ |s|)
 → c ≤ o (snoc u s)) (D : ∀ u, 5 / 8 ≤ o u → d u 0 ≠ 0) (e9 : ∀ u, o u ≤ 3 / 4 → (∀ j, u ≠ m j) → ∀
 x y, x ∈ Icc (-2 : ℝ) 2 → y ∈ Icc (-2 : ℝ) 2 → d u x = 0 → d u y = 0 → N (snoc u x) ≤ 0 → 0 ≤ N
 (snoc u y) → x < y) (cg : ∀ j u, 0 < o (u - m j) → o (u - m j) ≤ 3 * bw j → A j u ∈ Ioo (-2 : ℝ) 2
 ∧ d u (A j u) ≠ 0 ∧ (∀ t ∈ Icc (-2 : ℝ) (A j u), d u t = 0 → N (snoc u t) < 0) ∧ (∀ t ∈ Icc (A j u)
 2, d u t = 0 → 0 < N (snoc u t))) : ∃ l : E 8 → ℝ, ContDiffOn ℝ ∞ l {u | o u < 5 / 4 ∧ ∀ j, 0 < o
 (u - m j)} ∧ (∀ u, 3 / 4 ≤ o u → l u = 0) ∧ (∀ j u, o (u - m j) ≤ 2 * δ → l u = A j u) ∧ (∀ u, o u
 < 3 / 4 → (∀ j, 0 < o (u - m j)) → d u (l u) ≠ 0) := by
 let C (u : E 8) (s : ℝ) := s ∈ Ioo (-2) 2 ∧ d u s ≠ 0 ∧ (∀ t ∈ Icc (-2) s, d u t = 0 → N
  (snoc u t) < 0) ∧ ∀ t ∈ Icc s 2, d u t = 0 → 0 < N (snoc u t)
 have hq {u a b s} (B : C u a) (M : C u b) (hl : a ≤ s) (hh : s ≤ b) : C u s := by
  have S : s ∈ Ioo (-2) 2 := ⟨B.1.1.trans_le hl, hh.trans_lt M.1.2⟩
  have hm t (f : t ∈ Icc (-2) s) := M.2.2.1 t ⟨f.1, f.2.trans hh⟩
  have T t (f : t ∈ Icc s 2) := B.2.2.2 t ⟨hl.trans f.1, f.2⟩
  exact ⟨S, fun n => (hm s ⟨S.1.le, le_rfl⟩ n).not_gt (T s ⟨le_rfl, S.2.le⟩ n), hm, T⟩
 have hw {u a b w} (B : C u a) (M : C u b) (w0 : 0 ≤ w) (w1 : w ≤ 1) : C u ((1 - w) * a + w * b) :=
  let w' := sub_nonneg.2 w1; (le_total a b).elim
   (fun h => hq B M (by linarith [s1p w0 (sub_nonneg.2 h)])
    (by linarith [s1p w' (sub_nonneg.2 h)]))
   fun h => hq M B (by linarith [s1p w' (sub_nonneg.2 h)])
    (by linarith [s1p w0 (sub_nonneg.2 h)])
 have aw : Continuous fun p : E 8 × ℝ => N (snoc p.1 p.2) := (c9.comp (s6_e contDiff_fst
  s13)).continuous
 have z4 : (0 : ℝ) ≤ 5 / 8 := by norm_num
 have d0 u (F : o u ≤ 3 / 4) (h7 : ∀ j, u ≠ m j) : ∃ s, C u s := by
  have cu : Continuous fun s : ℝ => (u, s) := continuous_const.prodMk s1F
  have a1 (sg e : ℝ) : IsCompact (insert e {s ∈ Icc (-2) 2 | d u s = 0 ∧ 0 ≤ sg * N (snoc u s)})
   := (isCompact_Icc.of_isClosed_subset (isClosed_Icc.inter ((isClosed_eq (c6.continuous.comp cu)
   s1c).inter (isClosed_le s1c (continuous_const.mul (aw.comp cu))))) fun
   _ h => h.1).insert e
  obtain ⟨x, G, cj⟩ := (a1 (-1) (-2)).exists_isMaxOn (by simp) continuousOn_id
  obtain ⟨y, hy, cn⟩ := (a1 1 2).exists_isMinOn (by simp) continuousOn_id
  have a2 : -2 ≤ x := G.elim (fun e => e.symm.le) fun h => h.1.1
  have a3 : y ≤ 2 := hy.elim le_of_eq fun h => h.1.2; have af : x < y := by
   rcases G with rfl | G <;> rcases hy with rfl | hy
   · norm_num
   · exact s17 hy.1.1 fun e => by
      subst e; linarith [hy.2.2,
       (h9 u (-2) (h5 z4 (inr (by norm_num))) (by norm_num)).2 (by norm_num)]
   · exact s17 G.1.2 fun e => by
      subst e; linarith [G.2.2,
       (h9 u 2 (h5 z4 (inr (by norm_num))) (by norm_num)).1 (by norm_num)]
   · exact e9 u F h7 x y G.1 hy.1 G.2.1 hy.2.1 (by linarith only [G.2.2])
      (by linarith only [hy.2.2])
  have S : (x + y) / 2 ∈ Ioo (-2) 2 := ⟨by linarith, by linarith⟩
  have mx {t} f n (h : N (snoc u t) ≤ 0) : t ≤ x := cj (inr ⟨f, n, by linarith⟩)
  have my {t} f n (h : 0 ≤ N (snoc u t)) : y ≤ t := cn (inr ⟨f, n, by linarith⟩)
  exact ⟨(x + y) / 2, S, fun n => (lt_or_gt_of_ne (cc u _ ⟨S.1.le, S.2.le⟩ n)).elim
   (fun h => by linarith [mx ⟨S.1.le, S.2.le⟩ n h.le])
   fun h => by linarith [my ⟨S.1.le, S.2.le⟩ n h.le],
   fun t f n => not_le.1 fun h => by linarith only [af, f.2, my ⟨f.1, f.2.trans S.2.le⟩ n h],
   fun t f n => not_le.1 fun h => by linarith only [af, f.1, mx ⟨S.1.le.trans f.1, f.2⟩ n h]⟩
 have dc (u s) (P : C u s) : ∃ ε > 0, ∀ v, o (v - u) < 4 * ε → C v s := by
  have cs : Continuous (Prod.snd : E 8 × ℝ → ℝ) := continuous_snd
  have z0 : Continuous fun _ : E 8 × ℝ => (0 : ℝ) := s1c
  obtain ⟨r, hr, ec⟩ := isOpen_iff.1 ((((s1P u 1).prod isCompact_Icc).inter_right
   ((isClosed_eq c6.continuous s1c).inter ((isClosed_eq cs s1c).union
   (((isClosed_le cs s1c).inter (isClosed_le z0 aw)).union ((isClosed_le
   s1c cs).inter (isClosed_le aw z0)))))).image
   continuous_fst).isClosed.isOpen_compl u (by
    rintro ⟨⟨_, t⟩, ⟨⟨_, f⟩, (n : d _ t = 0), (e : t = s) | ⟨B, M⟩ | ⟨B, M⟩⟩, rfl⟩
    exacts [P.2.1 (e ▸ n), (P.2.2.1 t ⟨f.1, B⟩ n).not_ge M, (P.2.2.2 t ⟨B, f.2⟩ n).not_ge M])
  refine ⟨min r 1 / 4, div_pos (lt_min hr one_pos) (by norm_num), fun v hv => ?_⟩
  have hd : dist v u < min r 1 := by linarith [(dist_eq_norm v u).trans_le (ak _)]
  have hn t f S := ec (hd.trans_le (s1M _ _))
   ⟨(v, t), ⟨⟨(hd.trans_le (s1G _ _)).le, f⟩, S⟩, rfl⟩
  exact ⟨P.1, fun n => hn s ⟨P.1.1.le, P.1.2.le⟩ ⟨n, inl rfl⟩, fun t f n => not_le.1 fun h => hn t
   ⟨f.1, f.2.trans P.1.2.le⟩ ⟨n, inr (inl ⟨f.2, h⟩)⟩, fun t f n => not_le.1 fun h => hn t
   ⟨P.1.1.le.trans f.1, f.2⟩ ⟨n, inr (inr ⟨f.1, h⟩)⟩⟩
 let Kx : Set (E 8) := {u | o u ≤ 3 / 4} ∩ ⋂ j, {u | 2 * δ ≤ o (u - m j)}
 have z6 {u} (B : o u ≤ 3 / 4) (h2 : ∀ j, 2 * δ ≤ o (u - m j)) : u ∈ Kx := ⟨B, mem_iInter.2 h2⟩
 have du : IsCompact Kx := (s1P 0 1).of_isClosed_subset ((isClosed_le a0
  s1c).inter (isClosed_iInter fun _ => isClosed_le s1c (a0.comp
  (continuous_id.sub s1c)))) fun u h => mem_closedBall_zero_iff.2 ((ak u).trans
  (h.1.trans (by norm_num)))
 have dy (p : Kx) : ∃ s, ∃ ε > 0, ∀ v, o (v - p.1) < 4 * ε → C v s :=
  let ⟨s, P⟩ := d0 p.1 p.2.1 fun j e => (mul_pos two_pos f0).not_ge
   (by simpa [e, a4] using mem_iInter.1 p.2.2 j); ⟨s, dc p.1 s P⟩
 choose sk h3 R ew using dy
 obtain ⟨I, hI⟩ := du.elim_nhds_subcover' (fun u F => ball u (h3 ⟨u, F⟩)) fun _ _ => ball_mem_nhds _
  (R _)
 let H (p : Kx) (u : E 8) := 1 - as ((3 * h3 p) ^ 2) ((4 * h3 p) ^ 2) (J (u - p.1))
 have lt (p : Kx) : (3 * h3 p) ^ 2 < (4 * h3 p) ^ 2 := pow_lt_pow_left₀ (by linarith [R p])
  (s1p (by norm_num) (R p).le) two_ne_zero
 have ha p : ContDiff ℝ ∞ (H p) := contDiff_const.sub ((ad _ _).comp (bd.comp (contDiff_id.sub
  s1d)))
 have L u (F : u ∈ Kx) : 0 < ∑ p ∈ I, H p u := by
  obtain ⟨p, ej, et⟩ := mem_iUnion₂.1 (hI F)
  refine sum_pos' (fun _ _ => sub_nonneg.2 (aj _ _ _)) ⟨p, ej, ?_⟩
  have he := (bo (u - p.1)).trans (mul_le_mul (sqrt_le_iff.2 (by norm_num) : √8 ≤ 3)
   (mem_ball_iff_norm.1 et).le (s1n _) (by norm_num))
  simp [H, aa (lt p) (a7 _ ▸ pow_le_pow_left₀ (a6 _) he 2)]
 let U (u : E 8) := (∑ p ∈ I, H p u * sk p) / ∑ p ∈ I, H p u
 let q (u : E 8) := (1 - as (11 / 16) (3 / 4) (o u)) * U u
 let ps (j : Fin r) (u : E 8) := 1 - as (2 * δ) (3 * δ) (o (u - m j))
 let l (u : E 8) := (1 - ∑ j, ps j u) * q u + ∑ j, ps j u * A j u
 have i : 2 * δ < 3 * δ := by linarith
 have z5 : (11 / 16 : ℝ) < 3 / 4 := by norm_num
 have h4 u (F : u ∈ Kx) : C u (q u) := by
  let ac := I.filter fun p => 0 < H p u
  have h7 : ac.Nonempty := Finset.nonempty_iff_ne_empty.2 fun e => (L u F).not_ge (Finset.sum_nonpos
   fun p T => not_lt.1 fun h => Finset.notMem_empty p (e ▸ mem_filter.2 ⟨T, h⟩))
  have b1 p (T : p ∈ ac) : C u (sk p) := ew p u ((s6_a (s1p (by norm_num) (R p).le)).2
   (not_le.1 fun hg => (mem_filter.1 T).2.ne' (sub_eq_zero.2 (ag (lt p) hg).symm)))
  obtain ⟨p1, eu, B⟩ := ac.exists_min_image sk h7; obtain ⟨p2, ev, M⟩ := ac.exists_max_image sk h7
  have b4 {x y : Kx → ℝ} (g : ∀ p ∈ ac, x p ≤ y p) : ∑ p ∈ I, H p u * x p ≤ ∑ p ∈ I, H p u * y p :=
   sum_le_sum fun p T => if h : 0 < H p u then s1a (g p (mem_filter.2 ⟨T, h⟩))
   h.le else by rw [le_antisymm (not_lt.1 h) (sub_nonneg.2 (aj _ _ _)), zero_mul, zero_mul]
  have b8 : C u (U u) := hq (b1 p1 eu) (b1 p2 ev)
   ((s1R (L u F)).2 (by rw [mul_comm (sk p1), sum_mul]; exact b4 B))
   ((s1x (L u F)).2 (by rw [mul_comm (sk p2), sum_mul]; exact b4 M))
  by_cases e2 : o u ≤ 11 / 16; · dsimp only [q]; rw [aa z5 e2, sub_zero, one_mul]; exact b8
  have z : 5 / 8 ≤ o u := le_trans (by norm_num) (not_lt.1 fun g => e2 g.le)
  have nz {s} (n : d u s = 0) : s ≠ 0 := fun e => D u z (e ▸ n)
  simpa [q] using hw (a := 0) (b := U u) ⟨by norm_num, D u z,
   fun s P n => (h9 u s (h5 z4 (inl z)) (nz n)).2 (s17 P.2 (nz n)),
   fun s P n => (h9 u s (h5 z4 (inl z)) (nz n)).1 (s17 P.1 (nz n).symm)⟩ b8
   (sub_nonneg.2 (aj _ _ _)) (sub_le_self _ (am _ _ _))
 have ti {j k u} (hj : o (u - m j) ≤ 3 * δ) (hk : k ≠ j) : 3 * δ ≤ o (u - m k) := by
  have ht := bz (m j) u (m k); rw [c3 (m j) u] at ht; linarith [cb j k hk.symm]
 have p0 {k u} (h : 3 * δ ≤ o (u - m k)) : ps k u = 0 := sub_eq_zero.2 (ag i h).symm
 have lj (j u) (hj : o (u - m j) ≤ 3 * δ) : l u = (1 - ps j u) * q u + ps j u * A j u := by
  dsimp only [l]; rw [sum_eq_single j (fun _ _ h => p0 (ti hj h)) (by simp),
   sum_eq_single j (fun _ _ h => by rw [p0 (ti hj h), zero_mul]) (by simp)]
 have ho (j u) (hj : o (u - m j) ≤ 2 * δ) : l u = A j u := by
  rw [lj j u (hj.trans i.le), show ps j u = 1 from sub_eq_self.2 (aa i hj)]; ring
 refine ⟨l, fun u F => ?_, fun u F => ?_, ho, fun u X ea => ?_⟩
 · have ne k : u ≠ m k := fun e => (F.2 k).ne' (by rw [e, sub_self, a4]); by_cases G : ∃ j, o (u -
    m j) < 2 * δ
   · obtain ⟨j, hj⟩ := G; exact (bh ((hi j).contDiffAt (isOpen_ne.mem_nhds (ne j)))
      ((isOpen_Iio.preimage (a0.comp (continuous_id.sub s1c))).mem_nhds hj)
       fun _ (h : _ < _) => ho j _ h.le).contDiffWithinAt
   have hf k : ContDiffAt ℝ ∞ (ps k) u := contDiffAt_const.sub ((ad _ _).contDiffAt.comp u
    (ContDiffAt.comp (g := o) u (a9 (sub_ne_zero.2 (ne k))) (contDiffAt_id.sub s1b)))
   have bf (h : o u ≤ 3 / 4) : ContDiffAt ℝ ∞ U u := (ContDiffAt.sum fun p _ => (ha
    p).contDiffAt.mul s1b).div (ContDiffAt.sum fun p _ => (ha p).contDiffAt) (L u (z6
    h fun k => not_lt.1 fun g => G ⟨k, g⟩)).ne'
   have e4 : ContDiffAt ℝ ∞ q u :=
    if X : 3 / 4 < o u then bh s1b ((isOpen_Ioi.preimage a0).mem_nhds X) fun _ (h : 3 /
     4 < o _) => by dsimp only [q]; rw [ag z5 h.le, sub_self, zero_mul]
    else if z : 5 / 8 < o u then (contDiffAt_const.sub ((ad _ _).contDiffAt.comp u (a9 fun e =>
     (lt_trans (by norm_num) z).ne' (e ▸ a4)))).mul (bf (not_lt.1 X))
    else bh (bf (not_lt.1 X)) ((isOpen_Iio.preimage a0).mem_nhds (lt_of_le_of_lt (not_lt.1 z)
     (by norm_num) : o u < 11 / 16)) fun _ (h : o _ < 11 / 16) => by
     dsimp only [q]; rw [aa z5 h.le, sub_zero, one_mul]
   exact (((contDiffAt_const.sub (ContDiffAt.sum fun k _ => hf k)).mul e4).add (ContDiffAt.sum fun k
    _ => (hf k).mul ((hi k).contDiffAt (isOpen_ne.mem_nhds (ne k))))).contDiffWithinAt
 · simp [l, q, ag z5 F, fun j => p0 (by
    have ht := ai (u - m j) (m j); rw [sub_add_cancel] at ht; linarith [e8 j])]
 · by_cases G : ∃ j, o (u - m j) < 3 * δ
   · obtain ⟨j, hj⟩ := G; have bl := cg j u (ea j) (hj.le.trans (by linarith [ca j]))
     by_cases M : o (u - m j) ≤ 2 * δ; · exact ho j u M ▸ bl.2.1
     exact lj j u hj.le ▸ (hw (h4 u (z6 X.le fun
      k => if e : k = j then e ▸ (not_le.1 M).le else i.le.trans (ti hj.le e))) bl
       (sub_nonneg.2 (aj _ _ _)) (sub_le_self _ (am _ _ _))).2.1
   · have h3 j : 3 * δ ≤ o (u - m j) := not_lt.1 fun h => G ⟨j, h⟩
     simpa [l, fun j => p0 (h3 j)] using
      (h4 u (z6 X.le fun j => i.le.trans (h3 j))).2.1
private lemma no_smooth_ext_suspHopf (F : E 9 → E 6) (et : ContDiff ℝ ∞ F)
 (eu : ∀ q, o (F q) = 1) (ev : ∀ q, o q = 1 → F q = suspHopf q) : False := by
 obtain ⟨F1, a3, d0, ab⟩ : ∃ b : E 9 → E 6, ContDiff ℝ ∞ b ∧ (∀ q, o (b q) = 1) ∧
  ∀ q, 5 / 8 ≤ o q → b q = suspHopf q := by
  let a r := (1 - as (1 / 2) (5 / 8) r) * r + as (1 / 2) (5 / 8) r
  let b (q : E 9) := if o q ≤ 1 / 2 then F q else F ((a (o q) / o q) • q)
  have c : (1 / 2 : ℝ) < 5 / 8 := by norm_num
  have g : ContDiff ℝ ∞ a := ((contDiff_const.sub (ad _ _)).mul s1u).add (ad _ _)
  refine ⟨b, contDiff_iff_contDiffAt.2 fun q => if h : o q < 1 / 2 then bh et.contDiffAt
   ((isOpen_Iio.preimage a0).mem_nhds h) fun _ (n : o _ < 1 / 2) => if_pos n.le else by
    have f : q ≠ 0 := fun e => h (by rw [e, a4]; norm_num); have m := a9 f
    exact bh (et.contDiffAt.comp q (((g.contDiffAt.comp q m).div m (a8 f).ne').smul s1X))
     ((isOpen_Ioi.preimage a0).mem_nhds (lt_of_lt_of_le (by norm_num) (not_lt.1 h) : 3 / 8 < o q))
     fun z (n : 3 / 8 < o z) => by
      dsimp only [b]; split_ifs with p; swap; · rfl
      change F z = F ((a (o z) / o z) • z); dsimp only [a]
      rw [aa c p, sub_zero, one_mul, add_zero, div_self (lt_trans (by norm_num) n).ne', one_smul],
   fun _ => by dsimp only [b]; split_ifs <;> exact eu _, fun q f => by
    have j : 0 < (o q)⁻¹ := inv_pos.2 (lt_of_lt_of_le (by norm_num) f); dsimp only [b, a]
    rw [if_neg (c.trans_le f).not_ge, ag c f, sub_self, zero_mul, zero_add, one_div,
     ev _ (by rw [a5, abs_of_pos j, inv_mul_cancel₀ (inv_pos.1 j).ne']), fd j]⟩
 let P (q : E 9) := Q (F1 q); let n (q : E 9) := F1 q 5
 have bl := bb.comp a3; have af := (s1t ℝ ℝ 5).comp a3
 obtain ⟨a, b, c, h7, ac, h8⟩ := exists_generic_quad_pert bl
 let gt (u : E 8) (s : ℝ) := P (snoc u s) + a + s • b + s ^ 2 • c
 have l : ContDiff ℝ ∞ fun p : E 8 × ℝ => gt p.1 p.2 := (((bl.comp (s6_e contDiff_fst
  s13)).add s1d).add (contDiff_snd.smul s1d)).add ((contDiff_snd.pow
  2).smul s1d)
 have aw (u : E 8) (s : ℝ) : J (snoc u s) = J u + s ^ 2 := by
  simp only [J, sum_univ_castSucc, snoc_castSucc, snoc_last]
 have R u s (hs : s ∈ Icc (-2) 2) (hz : gt u s = 0) : n (snoc u s) ≠ 0 := fun h0 => by
  have hl : J (P (snoc u s)) < (1 / 2) ^ 2 := (s6_a (by norm_num)).1 (by
   rw [show P _ = _ from eq_neg_of_add_eq_zero_left (by simpa only [gt, add_assoc] using hz), cr]
   simpa only [add_assoc] using h7 s (abs_le.2 hs))
  have N : J (F1 (snoc u s)) = 1 := by rw [← a7, d0, one_pow]
  rw [J, sum_univ_castSucc] at N; change J (P _) + n _ ^ 2 = 1 at N
  rw [h0, zero_pow two_ne_zero] at N; linarith
 have T (u : E 8) (s : ℝ) (hq : 5 / 8 ≤ o (snoc u s)) (ew : s ≠ 0) : (0 < s → 0 < n (snoc u s)) ∧ (s
  < 0 → n (snoc u s) < 0) := by
  have z7 : 0 < o (snoc u s) := lt_of_lt_of_le (by norm_num) hq
  set rt := o u / o (snoc u s); have h0 := div_nonneg (a6 u) z7.le
  have c6 : eg rt < 1 := (s1C h0 (aj _ _ _)).trans_lt ((div_lt_one z7).2 ((s6_a
   z7.le).2 (by rw [a7, aw]; linarith [sq_pos_of_ne_zero ew])))
  have b1 : 0 < √(1 - eg rt ^ 2) := sqrt_pos.2 (sub_pos.2
   (by simpa using pow_lt_pow_left₀ c6 (mul_nonneg (am _ _ _) h0) two_ne_zero))
  have d8 : de (snoc u s) = u := funext fun _ => snoc_castSucc ..
  have he : n (snoc u s) = if 0 ≤ s then √(1 - eg rt ^ 2) else -√(1 - eg rt ^ 2) := by
   simp only [n, ab _ hq, suspHopf, d8, show (5 : Fin 6) = last 5 from rfl,
    show (8 : Fin 9) = last 8 from rfl, snoc_last]; split_ifs <;> simp [rt]
  exact ⟨fun B => by simpa [he, B.le] using b1, fun B => by simpa [he, B.not_ge] using b1⟩
 have v {u : E 8} {s c : ℝ} (hc : 0 ≤ c) (ho : c ≤ o u ∨ c ≤ |s|) : c ≤ o (snoc u s) := not_lt.1 fun
  hl => ((s6_a hc).1 hl).not_ge (aw u s ▸ ho.elim (fun h => (s14 hc h 2).trans (a7 u ▸
  le_add_of_nonneg_right (s1S s))) fun h => (s14 hc h 2).trans (sq_abs s ▸
  le_add_of_nonneg_left (bv u)))
 have U : (0 : ℝ) ≤ 5 / 8 := by norm_num
 have hg u (A : 5 / 8 ≤ o u) : P (snoc u 0) = qHopf u := by
  have ha : o (snoc u 0) = o u := by simp [o, aw]
  have h9 : de (snoc u 0) = u := funext fun _ => snoc_castSucc ..; have e1 : o u ≠ 0 := by linarith
  dsimp only [P, Q]; simp_rw [ab _ (ha.symm ▸ A)]
  rw [g8 (fun e => e1 (by simp [← ha, e, a4])) (by norm_num [h9, ha, e1])]
  ext i; simp [Q, h9, ha, qHopf, ← a7, sq, mul_inv_rev, mul_assoc]
 have qn {u} (A : 5 / 8 ≤ o u) {t : ℝ} (ht : t ∈ Icc 0 1) : qHopf u + t • a ≠ 0 := fun k => by
  have he := congrArg o (eq_neg_of_add_eq_zero_left k)
  rw [cy fun e => by norm_num [e, a4] at A, cr, a5, abs_of_nonneg ht.1] at he
  linarith [he, show o a < 1 / 2 by simpa using h7 0 (by norm_num),
   s1C (a6 a) ht.2]
 have q1 {u} (A : 5 / 8 ≤ o u) : qHopf u + a ≠ 0 := by
  simpa only [one_smul] using qn A (t := 1) (by simp)
 have hh u (A : 5 / 8 ≤ o u) : gt u 0 ≠ 0 := by simpa [gt, hg u A] using q1 A
 let X : Set (E 8 × ℝ × ℝ) := {p | o p.1 ≤ 3 / 4 ∧ p.2.1 ∈ Icc (-2) 2 ∧ p.2.2 ∈ Icc (-2) 2 ∧
  p.2.1 ≤ p.2.2 ∧ gt p.1 p.2.1 = 0 ∧ gt p.1 p.2.2 = 0 ∧ 0 ≤ n (snoc p.1 p.2.1) ∧ n (snoc p.1 p.2.2)
  ≤ 0}
 have z : ∀ p ∈ X, o p.1 < 5 / 8 ∧ -3 / 4 < p.2.1 ∧ p.2.1 < p.2.2 ∧ p.2.2 < 3 / 4 ∧ 0 < n (snoc p.1
  p.2.1) ∧ n (snoc p.1 p.2.2) < 0 := by
  rintro ⟨u, s1, s2⟩ ⟨_, fk, fl, hf, m, C, f1, f2⟩
  have f1' := s17 f1 (R u s1 fk m).symm; have f2' := s17 f2 (R u s2 fl C)
  have e2 := s17 hf fun e => (e ▸ f1').not_gt f2'
  refine ⟨not_le.1 fun A => ?_, not_le.1 fun h => ?_, e2, not_le.1 fun h => ?_, f1', f2'⟩
  · have N : 0 < s1 := not_le.1 fun hl => have hn : s1 ≠ 0 := fun e => hh u A (e ▸ m); f1'.not_gt
     ((T u s1 (v U (inl A)) hn).2 (s17 hl hn))
    exact f2'.not_gt ((T u s2 (v U (inl A)) (N.trans e2).ne').1 (N.trans e2))
  · have hn : s1 < 0 := lt_of_le_of_lt h (by norm_num)
    exact f1'.not_gt ((T u s1 (v U (inr (by linarith [neg_le_abs s1]))) hn.ne).2 hn)
  · have hp : 0 < s2 := lt_of_lt_of_le (by norm_num) h
    exact f2'.not_gt ((T u s2 (v U (inr (by linarith [le_abs_self s2]))) hp.ne').1 hp)
 have hd : X.Finite := by
  have c1 : Continuous fun p : E 8 × ℝ × ℝ => p.2.1 := continuous_fst.comp continuous_snd
  have c2 : Continuous fun p : E 8 × ℝ × ℝ => p.2.2 := continuous_snd.comp continuous_snd
  have cn := (af.comp (s6_e contDiff_fst s13)).continuous
  have u1 := continuous_fst.prodMk c1; have u2 := continuous_fst.prodMk c2
  have zr {u : E 8 × ℝ × ℝ → _} (h : Continuous u) :=
   isClosed_eq (l.continuous.comp h) (s1c (y := 0))
  have cl : IsClosed X := (isClosed_le (a0.comp continuous_fst) s1c).inter
   ((isClosed_Icc.preimage c1).inter ((isClosed_Icc.preimage c2).inter ((isClosed_le c1 c2).inter
   ((zr u1).inter ((zr u2).inter ((isClosed_le s1c (cn.comp u1)).inter
   (isClosed_le (cn.comp u2) s1c)))))))
  let d (p : E 8 × ℝ × ℝ) := (gt p.1 p.2.1, gt p.1 p.2.2)
  have g : ContDiff ℝ ∞ d := (l.comp (contDiff_fst.prodMk (contDiff_fst.comp s13))).prodMk
   (l.comp (contDiff_fst.prodMk (contDiff_snd.comp s13)))
  have m (p : X) : ∃ ε > 0, ∀ q ∈ X, q ∈ ball p.1 ε → q = p.1 := by
   obtain ⟨_, _, _, _, e1, e2, _⟩ := p.2
   have s : HasStrictFDerivAt d ((LinearEquiv.ofBijective (fderiv ℝ d p.1).toLinearMap
    (ac _ _ _ (z p.1 p.2).2.2.1 e1 e2)).toContinuousLinearEquiv : _ →L[ℝ] _)
    p.1 := g.contDiffAt.hasStrictFDerivAt (by simp)
   obtain ⟨ε, r, i⟩ := Metric.eventually_nhds_iff.1 s.eventually_left_inverse
   exact ⟨ε, r, fun q w x => ((Prod.ext (w.2.2.2.2.1.trans e1.symm)
    (w.2.2.2.2.2.1.trans e2.symm) : d q = d p.1) ▸ i x).symm.trans (i (mem_ball_self r))⟩
  choose ε r A using m
  obtain ⟨t, k⟩ := (((s1P 0 1).prod (isCompact_Icc.prod
   isCompact_Icc)).of_isClosed_subset cl fun p B => ⟨mem_closedBall_zero_iff.2 ((ak p.1).trans
   (B.1.trans (by norm_num))), B.2.1, B.2.2.1⟩).elim_nhds_subcover'
   (fun p B => ball p (ε ⟨p, B⟩)) fun p _ => ball_mem_nhds p (r _)
  exact (t.image Subtype.val).finite_toSet.subset fun q w =>
   let ⟨p, h, x⟩ := mem_iUnion₂.1 (k w); A p q w x ▸ Finset.mem_coe.2 (mem_image_of_mem _ h)
 let eX := (Fintype.equivFin hd.toFinset).symm; set r := Fintype.card hd.toFinset
 let I (j : Fin r) := (eX j).1; let d (j : Fin r) := (I j).1
 have D j : I j ∈ X := hd.mem_toFinset.1 (eX j).2
 have z1 j := (D j).2.2.2.2.1; have z2 j := (D j).2.2.2.2.2.1
 have b4 j s (_ : s ∈ Icc (-2) 2) (hz : gt (d j) s = 0) : s = (I j).2.1 ∨ s = (I j).2.2 :=
  by_contra fun h => by
  obtain ⟨N, h2⟩ := not_or.1 h; have hl := (z _ (D j)).2.2.1
  rcases lt_or_gt_of_ne N with g | g; · exact h8 _ s _ _ g hl ⟨hz, z1 j, z2 j⟩
  exact (lt_or_gt_of_ne h2).elim (fun k => h8 _ _ s _ g k ⟨z1 j, hz, z2 j⟩)
   fun k => h8 _ _ _ s hl k ⟨z1 j, z2 j, hz⟩
 have e9 : Injective d := fun j k h => eX.injective (Subtype.ext (Prod.ext h (Prod.ext
  ((b4 j _ (D k).2.1 (h ▸ z1 k)).resolve_right fun e => (show n (snoc (d k) (I k).2.1) < 0 by
   rw [← h, e]; exact (z _ (D j)).2.2.2.2.2).not_gt (z _ (D k)).2.2.2.2.1).symm
  ((b4 j _ (D k).2.2.1 (h ▸ z2 k)).resolve_left fun e => (show 0 < n (snoc (d k) (I k).2.2) by
   rw [← h, e]; exact (z _ (D j)).2.2.2.2.1).not_gt (z _ (D k)).2.2.2.2.2).symm)))
 choose e L1 L2 m1 m2 cL M hE fp hM o1 o2 t1 t2 using fun j =>
  local_crossing_decomp l (d j) (z1 j) (z2 j) (ac _ _ _ (z _ (D j)).2.2.1 (z1 j) (z2 j))
 choose gm bf d2 da H dc dg du dy e0 using fun j =>
  let ⟨_, s1, hf, s2, f1, f2⟩ := z _ (D j)
  hopfInv_local_crossing l af (d j) (lt_trans (by norm_num) s1) hf (lt_trans s2 (by norm_num))
   (z1 j) (z2 j) (b4 j) f1 f2 (e j) (hE j) (L1 j) (L2 j) (m1 j) (m2 j) (fp j) (hM j) (o1 j) (o2 j)
   (t1 j) (t2 j)
 let bd (p : Fin r × Fin r) := min (min (bf p.1) ((3 / 4 - o (d p.1)) / 3)) (if p.1 = p.2 then 1
  else o (d p.1 - d p.2) / 6)
 let S := insert (1 / 32) (Finset.univ.image bd); set δ := S.min' (Finset.insert_nonempty _ _)
 have f : 0 < δ := (Finset.lt_min'_iff _ _).2 fun x hx => (Finset.mem_insert.1 hx).elim
  (fun e => by norm_num [e]) fun h => by
   obtain ⟨p, _, rfl⟩ := Finset.mem_image.1 h
   refine lt_min (lt_min (H _) (by linarith [(z _ (D p.1)).1])) ?_
   split_ifs with e; exacts [one_pos, div_pos (a8 (sub_ne_zero.2 (mt (@e9 _ _) e))) (by norm_num)]
 have hv (j k) : δ ≤ bd (j, k) :=
  S.min'_le _ (mem_insert_of_mem (mem_image_of_mem bd (mem_univ _)))
 have H' j : δ ≤ bf j := ((hv j j).trans (s1M _ _)).trans (s1M _ _)
 have h4 j : o (d j) + 3 * δ ≤ 3 / 4 := by
  linarith [((hv j j).trans (s1M _ _)).trans (s1G _ _)]
 have h5 (j k) (h : j ≠ k) : 6 * δ ≤ o (d j - d k) := by
  have := (hv j k).trans (s1G _ _); rw [if_neg h] at this; linarith
 obtain ⟨ft, l', fu, gc, d1⟩ := exists_global_sep_tau l af f H' h4 h5 du R T v hh (fun u A hn x y hx
  hy zx zy fx fy => not_le.1 fun f0 => hn (eX.symm ⟨(u, y, x), hd.mem_toFinset.2 ⟨A, hy, hx, f0, zy,
  zx, fy, fx⟩⟩) (by simp [d, I])) dy
 let cc : Set (E 8) := {u | o u < 5 / 4 ∧ ∀ j, 0 < o (u - d j)}; let G (u : E 8) := gt u (ft u)
 have L {u : E 8} (h : 3 / 4 ≤ o u) : 5 / 8 ≤ o u := le_trans (by norm_num) h
 have cf u (A : 3 / 4 ≤ o u) : G u = qHopf u + a := by simp [G, fu u A, gt, hg u (L A)]
 have ch u (_ : o u < 5 / 4) (h2 : ∀ j, 0 < o (u - d j)) : G u ≠ 0 :=
  if h : 3 / 4 ≤ o u then cf u h ▸ q1 (L h) else d1 u (not_le.1 h) h2
 have cj := l.comp_contDiffOn (contDiffOn_id.prodMk l')
 have cn := hopfInv_punctured_sum d f ((S.min'_le _ (Finset.mem_insert_self _ _)).trans
  (by norm_num)) (fun j => by linarith [h4 j]) (fun j k h => by linarith [h5 j k h]) cj ch
 have x8 : ContDiffOn ℝ ∞ qHopf s6_A := fun _ h => (es (s6_b h)).contDiffWithinAt
 have x9 : hopfInv G = 1 := (s6_g (x8.add contDiffOn_const) (fun _ c => q1 (L c.1.le))
  fun u c => (cf u c.1.le).symm).symm.trans ((s6_c (H := fun p => qHopf p.2 + p.1 • a)
  ((x8.comp contDiffOn_snd fun _ h => h.2).add (contDiffOn_fst.smul contDiffOn_const))
  (fun _ g _ c => qn (L c.1.le) g) (by ext; simp) (by ext; simp)).symm.trans hopfInv_qHopf)
 have ec j : hopfInv (fun w => G (d j + δ • w)) = -2 * d2 j * da j := by
  have b8 w (hw : w ∈ s6_A) : d j + δ • w ∈ cc := by
   have dw := s1K (show o w < 5 / 4 from hw.2) f
   refine ⟨by have h := ai (d j) (δ • w); rw [a5, abs_of_pos f] at h
              linarith [h4 j], fun k => a8 fun h => ?_⟩
   by_cases e : k = j
   · subst e; exact (s6_b hw) ((smul_eq_zero.1 (add_sub_cancel_left (d k) (δ • w) ▸ h)).resolve_left
      f.ne')
   · have ht := bz (d j) (d j + δ • w) (d k)
     simp only [sub_add_cancel_left, cr, a5, abs_of_pos f, h, a4, add_zero] at ht
     linarith [h5 j k (Ne.symm e)]
  exact (s6_g (cj.comp (contDiff_const.add (contDiff_id.const_smul δ)).contDiffOn b8) (fun w h => ch
   _ (b8 w h).1 (b8 w h).2) fun w hw => congrArg (gt _) (gc j (d j + δ • w) (by
    rw [add_sub_cancel_left, a5, abs_of_pos f]
    linarith only [s1K (show o w < 5 / 4 from hw.2) f, f]))).trans
   (e0 j δ f (H' j))
 suffices (1 : ℤ) = 2 * ∑ j, (if d2 j = 1 then -1 else 1) * if da j = 1 then 1 else -1 by omega
 refine Int.cast_injective (α := ℝ) ?_
 simp only [Int.cast_one, Int.cast_mul, Int.cast_ofNat, Int.cast_sum, apply_ite Int.cast,
  Int.cast_neg, mul_sum]
 exact x9.symm.trans (cn.trans (sum_congr rfl fun j _ =>
  (ec j).trans (by rcases dc j with h | h <;> rcases dg j with g | g <;> norm_num [h, g])))

/-- Resolution of MathOverflow #312270 (Piotr Hajlasz, Question 2): a `C^1` contact map
`R^9 -> R^{11}` (`n = 5`, `k = 9`) not locally uniformly approximable by smooth contact maps. -/
theorem mathoverflow_312270 :
    ∃ f : (Fin 9 → ℝ) → (Fin 5 → ℝ) × (Fin 5 → ℝ) × ℝ,
      ContDiff ℝ 1 f ∧ (∀ p, IsContactMapAt f p) ∧ ¬IsLocallySmoothContactApproximable f := by
  let ⟨f, p, h1, h2, h3⟩ := exists_cantor_contact_and_reduction
  exact ⟨f, h1, h2, fun ha => let ⟨F, a, b, c⟩ := h3 (ha p); no_smooth_ext_suspHopf F a b c⟩

end Mathoverflow312270

theorem OMA.solution : type_of% @OMA.S_mo_312270.main :=
  let ⟨f, h1, h2, h3⟩ := Mathoverflow312270.mathoverflow_312270; ⟨5, 9, f, h1, h2, h3⟩
