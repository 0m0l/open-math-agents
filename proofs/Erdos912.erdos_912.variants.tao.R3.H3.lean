import OMAReductions.R_Erdos912_erdos_912_variants_tao_R3
import Mathlib

/-! The normalized occupancy sum converges by dominated convergence on bounded intervals.
The local stdin check used the reduction source because its compiled module was absent. -/

open Filter Asymptotics MeasureTheory Real Finset
open scoped Topology
noncomputable section
namespace Occupancy

def L (n : ℕ) := √((n : ℝ) / log n)
def B (n k : ℕ) := Icc (max 3 (n / (k + 1) + 1)) (n / k)
def F (n k : ℕ) := 1 - ∏ m ∈ B n k, (1 - (log m)⁻¹)
def H (x : ℝ) := 1 - exp (-2 / x ^ 2)
def S (n r : ℕ) := ∑ k ∈ range r, F n (k + 1)

lemma lg : Tendsto (fun n : ℕ => log n) atTop atTop :=
  tendsto_log_atTop.comp tendsto_natCast_atTop_atTop

lemma good : ∀ᶠ n : ℕ in atTop, 0 < (n : ℝ) ∧ 0 < log n ∧ 0 < L n ∧
    L n ^ 2 * log n = n := by
  filter_upwards [lg.eventually (eventually_gt_atTop 0), eventually_gt_atTop 0] with n h hn
  unfold L
  refine ⟨by positivity, h, by positivity, ?_⟩
  rw [sq_sqrt (by positivity), div_mul_cancel₀ _ h.ne']

lemma logL : Tendsto (fun n => log (L n) / log n) atTop (𝓝 (1 / 2)) := by
  have t := isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp lg
  have u := ((tendsto_const_nhds (x := (1 : ℝ))).sub t).div_const 2
  rw [sub_zero] at u
  refine u.congr' ?_
  filter_upwards [good] with n hn
  obtain ⟨p,q,_,_⟩ := hn
  simp only [Function.comp_apply, id_eq, L, log_sqrt (by positivity : 0 ≤ (n : ℝ) / log n),
    log_div p.ne' q.ne']
  field_simp

lemma liftLog {y : ℕ → ℝ} (t : Tendsto (fun n => log (y n) / log n) atTop (𝓝 (1 / 2))) :
    Tendsto (fun n => log (y n)) atTop atTop := by
  refine (t.pos_mul_atTop (by norm_num) lg).congr' ?_
  filter_upwards [good] with n hn using div_mul_cancel₀ _ hn.2.1.ne'

lemma big : Tendsto L atTop atTop := by
  refine (tendsto_exp_atTop.comp (liftLog logL)).congr' ?_
  filter_upwards [good] with n hn using exp_log hn.2.2.1

def Q (n k : ℕ) : ℝ := (n : ℝ) / k

variable {x : ℝ} {k : ℕ → ℕ}

lemma logs (hx : 0 < x) (t : Tendsto (fun n => (k n : ℝ) / L n) atTop (𝓝 x)) :
    Tendsto (fun n => log (Q n (k n)) / log n) atTop (𝓝 (1 / 2)) := by
  have u := ((tendsto_const_nhds (x := (1 : ℝ))).sub logL).sub ((t.log hx.ne').div_atTop lg)
  norm_num at u
  refine u.congr' ?_
  filter_upwards [good, t.eventually (lt_mem_nhds hx)] with n hn ht
  obtain ⟨p,q,r,_⟩ := hn
  have z : 0 < (k n : ℝ) := by simpa using (lt_div_iff₀ r).mp ht
  dsimp [Q]
  rw [log_div p.ne' z.ne', log_div z.ne' r.ne']
  field_simp
  ring

lemma floorQ (n k : ℕ) : Q n k - 1 ≤ ((n / k : ℕ) : ℝ) := by
  have t := Nat.lt_floor_add_one (Q n k)
  simp only [Q, Nat.floor_div_natCast, Nat.floor_natCast] at t
  exact sub_le_iff_le_add.mpr t.le

lemma power {y : ℕ → ℝ} {c : ℕ → ℕ}
    (hy : Tendsto (fun n => log (y n) / log n) atTop (𝓝 (1 / 2)))
    (hc : Tendsto (fun n => (c n : ℝ) / log n) atTop (𝓝 (1 / x ^ 2))) :
    Tendsto (fun n => (1 - (log (y n))⁻¹) ^ c n) atTop (𝓝 (exp (-2 / x ^ 2))) := by
  have t := (tendsto_mul_log_one_add_div_atTop (-1)).comp (liftLog hy)
  have u := ((hc.div hy (by norm_num)).mul t).rexp
  rw [show 1 / x ^ 2 / (1 / 2) * -1 = -2 / x ^ 2 by ring] at u
  refine u.congr' ?_
  filter_upwards [good, (liftLog hy).eventually (eventually_gt_atTop 1)] with n hn h
  have p := hn.2.1
  have q : 0 < log (y n) := by linarith
  have z : 0 < 1 - (log (y n))⁻¹ := sub_pos.mpr (inv_lt_one_of_one_lt₀ h)
  dsimp
  rw [neg_div, one_div, ← sub_eq_add_neg, ← exp_log z, ← exp_nat_mul, exp_log z]
  congr 1
  field_simp

lemma fac {y : ℝ} (h : 3 ≤ y) : 0 ≤ 1 - (log y)⁻¹ ∧ 1 - (log y)⁻¹ ≤ 1 := by
  have t : 1 < log y := (lt_log_iff_exp_lt (by linarith)).2 (by linarith [exp_one_lt_d9])
  exact ⟨sub_nonneg.mpr (inv_lt_one_of_one_lt₀ t).le, sub_le_self _ (inv_nonneg.mpr (by linarith))⟩

lemma lower {n k m : ℕ} (hm : m ∈ B n k) : 3 ≤ (m : ℝ) := by
  exact_mod_cast (le_max_left _ _).trans (mem_Icc.mp hm).1

lemma bounds (n k : ℕ) : 0 ≤ F n k ∧ F n k ≤ 1 := by
  unfold F
  exact ⟨sub_nonneg.mpr (prod_le_one (fun _ hm => (fac (lower hm)).1)
    (fun _ hm => (fac (lower hm)).2)), sub_le_self _ (prod_nonneg fun _ hm => (fac (lower hm)).1)⟩

lemma monoFac {u v : ℝ} (p : 3 ≤ u) (h : u ≤ v) :
    1 - (log u)⁻¹ ≤ 1 - (log v)⁻¹ :=
  sub_le_sub_left (by
    simpa only [one_div] using one_div_le_one_div_of_le (log_pos (by linarith : 1 < u))
      (log_le_log (by linarith) h)) _

lemma point (hx : 0 < x) (t : Tendsto (fun n => (k n : ℝ) / L n) atTop (𝓝 x)) :
    Tendsto (fun n => F n (k n)) atTop (𝓝 (H x)) := by
  have t' : Tendsto (fun n => ((k n + 1 : ℕ) : ℝ) / L n) atTop (𝓝 x) := by
    simpa [add_div] using t.add ((tendsto_const_nhds (x := (1 : ℝ))).div_atTop big)
  have h := logs hx t'
  have e : ∀ᶠ n in atTop, 0 < k n ∧ 3 ≤ Q n (k n + 1) := by
    filter_upwards [good, t.eventually (lt_mem_nhds hx),
      (liftLog h).eventually (eventually_gt_atTop (log 3))] with n hn ht hq
    have r := hn.2.2.1
    have z : 0 < (k n : ℝ) := by simpa using (lt_div_iff₀ r).mp ht
    have p := hn.1
    exact ⟨by exact_mod_cast z, ((log_lt_log_iff (by norm_num)
      (by unfold Q; positivity)).mp hq).le⟩
  have d : Tendsto (fun n => (Q n (k n) - Q n (k n + 1)) / log n)
      atTop (𝓝 (1 / x ^ 2)) := by
    rw [sq]
    refine ((tendsto_const_nhds (x := (1 : ℝ))).div (t.mul t') (by positivity)).congr' ?_
    filter_upwards [e, good] with n he hn
    obtain ⟨_,q,r,s⟩ := hn
    have z := he.1
    dsimp [Q]
    push_cast
    field_simp
    nlinarith
  have c : Tendsto (fun n => ((B n (k n)).card : ℝ) / log n) atTop (𝓝 (1 / x ^ 2)) := by
    have o := (tendsto_const_nhds (x := (1 : ℝ))).div_atTop lg
    have b : ∀ᶠ n in atTop, (Q n (k n) - Q n (k n + 1)) / log n - 1 / log n ≤
        ((B n (k n)).card : ℝ) / log n ∧ ((B n (k n)).card : ℝ) / log n ≤
        (Q n (k n) - Q n (k n + 1)) / log n + 1 / log n := by
      filter_upwards [e, good] with n he hn
      have u := floorQ n (k n + 1)
      have v : 2 ≤ n / (k n + 1) := by
        exact_mod_cast (show (2 : ℝ) ≤ ↑(n / (k n + 1)) by linarith [he.2])
      have w : n / (k n + 1) ≤ n / k n := Nat.div_le_div_left (by omega) he.1
      rw [B, Nat.card_Icc, max_eq_right (by omega), Nat.cast_sub (by omega),
        ← sub_div, ← add_div]
      push_cast
      have a : ((n / k n : ℕ) : ℝ) ≤ Q n (k n) := Nat.cast_div_le
      have b : ((n / (k n + 1) : ℕ) : ℝ) ≤ Q n (k n + 1) := Nat.cast_div_le
      constructor <;> apply div_le_div_of_nonneg_right _ hn.2.1.le <;>
        linarith [floorQ n (k n)]
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' (by simpa using d.sub o)
      (by simpa using d.add o) (b.mono fun _ i => i.1) (b.mono fun _ i => i.2)
  unfold F H
  refine tendsto_const_nhds.sub (tendsto_of_tendsto_of_tendsto_of_le_of_le'
    (power h c) (power (logs hx t) c) ?_ ?_)
  · filter_upwards [e] with n he
    rw [← prod_const]
    apply prod_le_prod (fun _ _ => (fac he.2).1)
    intro m hm
    apply monoFac he.2
    have a : n / (k n + 1) + 1 ≤ m := (le_max_right _ _).trans (mem_Icc.mp hm).1
    have b : ((n / (k n + 1) : ℕ) : ℝ) + 1 ≤ m := by exact_mod_cast a
    linarith [floorQ n (k n + 1)]
  · exact Eventually.of_forall fun n => by
      rw [← prod_const]
      exact prod_le_prod (fun _ hm => (fac (lower hm)).1) fun _ hm =>
        monoFac (lower hm) (le_trans (Nat.cast_le.mpr (mem_Icc.mp hm).2) Nat.cast_div_le)

lemma boundedInt {f : ℝ → ℝ} (hf : Measurable f) (h : ∀ x, 0 ≤ f x ∧ f x ≤ 1) (a b : ℝ) :
    IntervalIntegrable f volume a b := by
  apply intervalIntegrable_iff.mpr
  refine (integrableOn_const (C := (1 : ℝ)) (by simp [Set.uIoc])).mono' hf.aestronglyMeasurable ?_
  exact Eventually.of_forall fun x => by simpa [abs_of_nonneg (h x).1] using (h x).2

def step (n : ℕ) (d x : ℝ) := F n ⌈x * d⌉₊

lemma meas (n : ℕ) (d : ℝ) : Measurable (step n d) :=
  (measurable_of_countable (F n)).comp (measurable_id.mul_const d).nat_ceil

lemma integrate (n r : ℕ) {d : ℝ} (hd : 0 < d) :
    (∫ x in (0 : ℝ)..(r / d), step n d x) = S n r / d := by
  have t := intervalIntegral.sum_integral_adjacent_intervals
    (a := fun i : ℕ => i / d) (n := r)
    (fun _ _ => boundedInt (meas n d) (fun _ => bounds _ _) _ _)
  simp only [Nat.cast_zero, zero_div] at t
  rw [← t, S, sum_div]
  refine sum_congr rfl fun i _ => ?_
  have hi : (i : ℝ) / d ≤ ((i + 1 : ℕ) : ℝ) / d :=
    div_le_div_of_nonneg_right (by simp) hd.le
  calc
    _ = ∫ _ in (i : ℝ) / d..((i + 1 : ℕ) : ℝ) / d, F n (i + 1) := by
      apply intervalIntegral.integral_congr_ae
      refine Eventually.of_forall fun x hx => ?_
      rw [Set.uIoc_of_le hi] at hx
      unfold step
      congr 1
      exact (Nat.ceil_eq_iff (by omega)).2
        ⟨(div_lt_iff₀ hd).mp hx.1, (le_div_iff₀ hd).mp hx.2⟩
    _ = _ := by rw [intervalIntegral.integral_const, smul_eq_mul]; push_cast; ring

def K (A : ℝ) (n : ℕ) := ⌈A * L n⌉₊

lemma ratio (hx : 0 < x) {d : ℕ → ℝ} (hd : Tendsto d atTop atTop)
    (hr : Tendsto (fun n => d n / L n) atTop (𝓝 1)) :
    Tendsto (fun n => (⌈x * d n⌉₊ : ℝ) / L n) atTop (𝓝 x) := by
  have w := tendsto_nat_ceil_div_atTop.comp
    ((tendsto_const_nhds (x := x)).pos_mul_atTop hx hd)
  have t := w.mul (hr.const_mul x)
  rw [mul_one, one_mul] at t
  refine t.congr' ?_
  filter_upwards [hd.eventually (eventually_gt_atTop 0), good] with n hn g
  dsimp
  have p := g.2.2.1
  field_simp

lemma partialSum {A : ℝ} (ha : 0 < A) :
    Tendsto (fun n => S n (K A n) / L n) atTop (𝓝 (∫ x in (0 : ℝ)..A, H x)) := by
  let d (n : ℕ) := (K A n : ℝ) / A
  have r : Tendsto (fun n => d n / L n) atTop (𝓝 1) := by
    simpa [d, K, div_div, Function.comp_def] using
      tendsto_nat_ceil_div_atTop.comp ((tendsto_const_nhds (x := A)).pos_mul_atTop ha big)
  have u : Tendsto d atTop atTop := by
    refine (r.pos_mul_atTop one_pos big).congr' ?_
    filter_upwards [good] with n hn using div_mul_cancel₀ _ hn.2.2.1.ne'
  have t : Tendsto (fun n => ∫ x in (0 : ℝ)..A, step n (d n) x)
      atTop (𝓝 (∫ x in (0 : ℝ)..A, H x)) := by
    refine intervalIntegral.tendsto_integral_filter_of_dominated_convergence (fun _ => 1)
      (.of_forall fun n => (meas n _).aestronglyMeasurable) ?_ intervalIntegrable_const ?_
    · exact .of_forall fun n => .of_forall fun x _ => by
        unfold step
        rw [Real.norm_eq_abs, abs_of_nonneg (bounds _ _).1]
        exact (bounds _ _).2
    · refine .of_forall fun x hx => ?_
      rw [Set.uIoc_of_le ha.le] at hx
      exact point hx.1 (ratio hx.1 u r)
  have v := t.mul r
  rw [mul_one] at v
  refine v.congr' ?_
  filter_upwards [u.eventually (eventually_gt_atTop 0), good] with n hn g
  have e := integrate n (K A n) hn
  have h : (K A n : ℝ) / d n = A := by
    apply (div_eq_iff hn.ne').2
    dsimp [d]
    field_simp
  rw [h] at e
  rw [e]
  have p := g.2.2.1
  field_simp

lemma unionBound (s : Finset ℕ) (hs : ∀ m ∈ s, 3 ≤ (m : ℝ)) :
    1 - ∏ m ∈ s, (1 - (log m)⁻¹) ≤ ∑ m ∈ s, (log m)⁻¹ := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    have h : ∀ m ∈ s, 3 ≤ (m : ℝ) := fun m hm => hs m (mem_insert_of_mem hm)
    have u := prod_le_one (s := s) (f := fun m : ℕ => 1 - (log m)⁻¹)
      (fun m hm => (fac (h m hm)).1) (fun m hm => (fac (h m hm)).2)
    rw [prod_insert ha, sum_insert ha]
    have v := (fac (hs a (mem_insert_self ..))).2
    linarith [ih h, mul_nonneg (sub_nonneg.mpr v) (sub_nonneg.mpr u)]

lemma disj (n : ℕ) (s : Finset ℕ) :
    (↑s : Set ℕ).PairwiseDisjoint (fun i => B n (i + 1)) := by
  have t : ∀ i j : ℕ, i < j → Disjoint (B n (i + 1)) (B n (j + 1)) := by
    intro i j h
    apply disjoint_left.mpr
    intro m hi hj
    have a := (mem_Icc.mp hi).1
    have b := (mem_Icc.mp hj).2
    have c : n / (j + 1) ≤ n / (i + 1 + 1) := Nat.div_le_div_left (by omega) (by omega)
    omega
  intro i _ j _ h
  exact (lt_or_gt_of_ne h).elim (t i j) fun u => (t j i u).symm

lemma tail (n r : ℕ) (hr : r ≤ n) (p : 0 < L n) (q : 0 < log n)
    (h : 1 / 3 < log (L n) / log n) :
    S n n ≤ S n r + (√(L n) + Q n (r + 1) * (6 / log n)) := by
  unfold S
  rw [← sum_range_add_sum_Ico _ hr]
  apply add_le_add_right
  let s := (Ico r n).biUnion fun i => B n (i + 1)
  have a : ∀ m ∈ s, 3 ≤ (m : ℝ) ∧ m ≤ n / (r + 1) := by
    intro m hm
    obtain ⟨i,hi,hb⟩ := mem_biUnion.mp hm
    exact ⟨lower hb, (mem_Icc.mp hb).2.trans
      (Nat.div_le_div_left (Nat.succ_le_succ (mem_Ico.mp hi).1) (by omega))⟩
  calc
    _ ≤ ∑ m ∈ s, (log m)⁻¹ := by
      unfold s
      rw [sum_biUnion (disj n (Ico r n))]
      exact sum_le_sum fun i _ => unionBound _ fun _ hm => lower hm
    _ ≤ ∑ m ∈ s, ((if (m : ℝ) ≤ √(L n) then (1 : ℝ) else 0) + 6 / log n) := by
      apply sum_le_sum
      intro m hm
      split_ifs with e
      · have u := (fac (a m hm).1).1
        linarith [show 0 < 6 / log n by positivity]
      · have u := log_le_log (sqrt_pos.2 p) (le_of_not_ge e)
        rw [log_sqrt p.le] at u
        have v := (lt_div_iff₀ q).mp h
        rw [zero_add, inv_eq_one_div, div_le_div_iff₀ (by linarith) q]
        linarith
    _ ≤ _ := by
      rw [sum_add_distrib, ← sum_filter, sum_const, sum_const, nsmul_eq_mul, nsmul_eq_mul, mul_one]
      have card (t : Finset ℕ) (b : ℕ) (ht : ∀ m ∈ t, 1 ≤ m ∧ m ≤ b) : t.card ≤ b := by
        simpa using card_le_card (show t ⊆ Icc 1 b from fun m hm => mem_Icc.mpr (ht m hm))
      have pos : ∀ m ∈ s, 1 ≤ m := by
        intro m hm
        exact_mod_cast (show (1 : ℝ) ≤ m by linarith [(a m hm).1])
      apply add_le_add
      · apply le_trans _ (Nat.floor_le (sqrt_nonneg (L n)))
        apply Nat.cast_le.mpr
        exact card _ _ fun m hm => ⟨pos m (mem_filter.mp hm).1,
          Nat.le_floor (mem_filter.mp hm).2⟩
      · apply mul_le_mul_of_nonneg_right _ (by positivity)
        exact le_trans (Nat.cast_le.mpr (card s _ fun m hm => ⟨pos m hm, (a m hm).2⟩))
          Nat.cast_div_le

def G (t : ℝ) := exp (-2 * t ^ 2)
def J (x : ℝ) := ∫ t in (0 : ℝ)..x, G t
def P (x : ℝ) := x * H x - 4 * J x⁻¹

lemma derivP (hx : 0 < x) : HasDerivAt P (H x) x := by
  have g : Continuous G := by unfold G; fun_prop
  have j : HasDerivAt J (G x⁻¹) x⁻¹ :=
    intervalIntegral.integral_hasDerivAt_right (g.intervalIntegrable _ _)
      g.stronglyMeasurable.stronglyMeasurableAtFilter g.continuousAt
  have i := hasDerivAt_id' x
  have v := ((hasDerivAt_const x (-2 : ℝ)).div (i.pow 2) (by dsimp; positivity)).exp
  convert! (i.mul (v.const_sub 1)).sub ((j.comp x (i.inv hx.ne')).const_mul 4) using 1
  simp only [G, H, Pi.div_apply, Pi.pow_apply]
  rw [show -2 * x⁻¹ ^ 2 = -2 / x ^ 2 by ring]
  field_simp
  ring

lemma hb (x : ℝ) : 0 ≤ H x ∧ H x ≤ 1 := by
  unfold H
  exact ⟨sub_nonneg.mpr (exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg
    (by norm_num) (sq_nonneg _))), sub_le_self _ (exp_pos _).le⟩

lemma hi (a b : ℝ) : IntervalIntegrable H volume a b :=
  boundedInt (by unfold H; fun_prop) hb a b

def M (a : ℝ) := ∫ x in (0 : ℝ)..a, H x

lemma integralLimit : Tendsto M atTop (𝓝 (√(2 * π))) := by
  have inv : Tendsto (fun x : ℝ => x⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_zero
  have small : Tendsto (fun x : ℝ => x⁻¹ * H x⁻¹) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds inv ?_ ?_
    · filter_upwards [eventually_gt_atTop 0] with x hx using
        mul_nonneg (by positivity) (hb _).1
    · filter_upwards [eventually_gt_atTop 0] with x hx using
        mul_le_of_le_one_right (by positivity) (hb _).2
  have large : Tendsto (fun x : ℝ => x * H x) atTop (𝓝 0) := by
    have u := (tendsto_const_nhds (x := (2 : ℝ))).div_atTop tendsto_id
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds u ?_ ?_
    · filter_upwards [eventually_gt_atTop 0] with x hx using mul_nonneg hx.le (hb _).1
    · filter_upwards [eventually_gt_atTop 0] with x hx
      calc
        x * H x ≤ x * (2 / x ^ 2) := by
          apply mul_le_mul_of_nonneg_left _ hx.le
          unfold H
          rw [neg_div]
          linarith [add_one_le_exp (-(2 / x ^ 2))]
        _ = 2 / x := by field_simp
  have jc : Continuous J := intervalIntegral.continuous_primitive
    (fun a b => (show Continuous G by unfold G; fun_prop).intervalIntegrable a b) 0
  have j0 : Tendsto (fun x : ℝ => J x⁻¹) atTop (𝓝 0) := by
    simpa [Function.comp_def, J] using (jc.tendsto 0).comp inv
  have ji : Tendsto J atTop (𝓝 (√(π / 2) / 2)) := by
    rw [← integral_gaussian_Ioi]
    exact intervalIntegral_tendsto_integral_Ioi 0
      (integrable_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 2)).integrableOn tendsto_id
  have m0 : Tendsto (fun x : ℝ => M x⁻¹) atTop (𝓝 0) := by
    simpa [Function.comp_def, M] using
      ((intervalIntegral.continuous_primitive hi 0).tendsto 0).comp inv
  have t := m0.add ((large.sub (j0.const_mul 4)).sub (small.sub (ji.const_mul 4)))
  rw [show (0 : ℝ) + (0 - 4 * 0 - (0 - 4 * (√(π / 2) / 2))) = √(2 * π) by
    rw [show 2 * π = 2 ^ 2 * (π / 2) by ring, sqrt_mul (by norm_num),
      sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]
    ring] at t
  refine t.congr' ?_
  filter_upwards [eventually_gt_atTop 1] with x hx
  have p : 0 < x := by linarith
  have h : x⁻¹ ≤ x := (inv_lt_one_of_one_lt₀ hx).le.trans hx.le
  have e : (∫ y in x⁻¹..x, H y) = P x - P x⁻¹ := by
    apply intervalIntegral.integral_eq_sub_of_hasDerivAt _ (hi _ _)
    rw [Set.uIcc_of_le h]
    exact fun y hy => derivP ((inv_pos.mpr p).trans_le hy.1)
  have w := intervalIntegral.integral_add_adjacent_intervals (hi 0 x⁻¹) (hi x⁻¹ x)
  rw [e] at w
  simpa only [P, M, inv_inv] using w

lemma compare {A : ℝ} (ha : 0 < A) :
    ∀ᶠ n in atTop, S n (K A n) / L n ≤ S n n / L n ∧
      S n n / L n ≤ S n (K A n) / L n + ((√(L n))⁻¹ + 6 / A) := by
  filter_upwards [good, logL.eventually_const_lt (by norm_num : (1 : ℝ) / 3 < 1 / 2),
    big.eventually (eventually_gt_atTop A), lg.eventually (eventually_gt_atTop 1)]
    with n hn h hA hq
  obtain ⟨_,q,p,s⟩ := hn
  have r : K A n ≤ n := by
    apply Nat.ceil_le.mpr
    rw [← s, sq]
    exact (mul_le_mul_of_nonneg_right hA.le p.le).trans (le_mul_of_one_le_right
      (by positivity) hq.le)
  constructor
  · apply div_le_div_of_nonneg_right _ p.le
    exact sum_le_sum_of_subset_of_nonneg (range_mono r) (fun i _ _ => (bounds _ _).1)
  have w : A * L n ≤ ((K A n + 1 : ℕ) : ℝ) :=
    (Nat.le_ceil _).trans (Nat.cast_le.mpr (Nat.le_succ _))
  have b : Q n (K A n + 1) ≤ (n : ℝ) / (A * L n) :=
    div_le_div_of_nonneg_left (by positivity) (by positivity) w
  refine (div_le_div_of_nonneg_right (tail n _ r p q h) p.le).trans ?_
  rw [add_div, add_div]
  apply add_le_add le_rfl
  apply add_le_add
  · have u := sqrt_pos.2 p
    exact le_of_eq (by field_simp; exact sq_sqrt p.le)
  · refine (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right b
      (by positivity : 0 ≤ 6 / log n)) p.le).trans ?_
    field_simp
    nlinarith

lemma mainLimit : Tendsto (fun n => S n n / L n) atTop (𝓝 (√(2 * π))) := by
  apply tendsto_order.mpr
  constructor
  · intro a ha
    obtain ⟨A,hA,h⟩ := ((eventually_gt_atTop (0 : ℝ)).and
      (integralLimit.eventually_const_lt ha)).exists
    filter_upwards [compare hA, (partialSum hA).eventually_const_lt h] with n hn ht
    exact ht.trans_le hn.1
  · intro b hb
    have t := integralLimit.add ((tendsto_const_nhds (x := (6 : ℝ))).div_atTop tendsto_id)
    rw [add_zero] at t
    obtain ⟨A,hA,h⟩ := ((eventually_gt_atTop (0 : ℝ)).and (t.eventually_lt_const hb)).exists
    have u := (partialSum hA).add ((tendsto_inv_atTop_zero.comp
      (tendsto_sqrt_atTop.comp big)).add_const (6 / A))
    rw [zero_add] at u
    filter_upwards [compare hA, u.eventually_lt_const h] with n hn ht
    exact hn.2.trans_lt ht

lemma sumEq (n : ℕ) : ∑ k ∈ Icc 1 n, F n k = S n n := by
  rw [← Ico_add_one_right_eq_Icc, sum_Ico_eq_sum_range, Nat.add_sub_cancel]
  simp [S, add_comm]

end Occupancy

open Occupancy

theorem OMA.solution : OMA.R_Erdos912_erdos_912_variants_tao_R3.H3 := by
  change (fun n => ∑ k ∈ Icc 1 n, F n k) ~[atTop]
    (fun n : ℕ => √(2 * π) * ((n : ℝ) / log n) ^ (1 / 2 : ℝ))
  simp only [sumEq, ← Real.sqrt_eq_rpow]
  have z : √(2 * π) ≠ 0 := by positivity
  apply (isEquivalent_iff_tendsto_one ?_).2
  · have t := mainLimit.div_const (√(2 * π))
    rw [div_self z] at t
    exact t.congr fun n => by simp only [Pi.div_apply, L, div_div, mul_comm]
  · filter_upwards [good] with n hn using mul_ne_zero z hn.2.2.1.ne'