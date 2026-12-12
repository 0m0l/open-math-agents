import OMAStatements.S_mo_386445
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Algebra.Order.Ring.Pow
import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Real.Basic
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.InfiniteSum.Constructions
import Mathlib.Topology.Algebra.InfiniteSum.NatInt
import Mathlib.Topology.Algebra.InfiniteSum.Order
import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Topology.Algebra.InfiniteSum.Ring
import Mathlib.Topology.Order.IntermediateValue
/-!
Shorter proof for @brennanmceachran. The Euler expansion through phi_one_le
and exact_l are from @parthag2211’s original proof of MO 386445, blob
cc3e6c9e70f2cbf5a5f29fd085a5a880050012b7. The new argument translates
indices so that the two terms in question coincide. The ratio of translated
weights is smallest there, which gives the result by summation.
-/

open scoped BigOperators
open Finset
namespace QName386445
noncomputable def coeff (q : ℝ) (j : ℕ) : ℝ :=
  q ^ (j * (j-1) / 2) / (∏ i ∈ Icc 1 j, (1-q^i))

@[simp] theorem coeff_zero (q : ℝ) : coeff q 0 = 1 := by
  simp [coeff]

theorem pochhammer_pos {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (j : ℕ) :
    0 < ∏ i ∈ Icc 1 j, (1 - q ^ i) := by
  refine Finset.prod_pos fun i hi => sub_pos.mpr ?_
  have hi' : 1 ≤ i := (Finset.mem_Icc.mp hi).1
  exact pow_lt_one₀ hq0.le hq1 (by omega)

theorem coeff_pos {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (j : ℕ) : 0 < coeff q j :=
  div_pos (pow_pos hq0 _) (pochhammer_pos hq0 hq1 j)

private theorem tri_succ (j : ℕ) :
    (j+1) * ((j+1)-1) / 2 = j * (j-1) / 2 + j := by
  rw [← Nat.choose_two_right, ← Nat.choose_two_right]
  simpa using (Nat.choose_succ_succ' j 1).trans (add_comm _ _)

private theorem pochhammer_step (q : ℝ) (j : ℕ) :
    (∏ i ∈ Icc 1 (j+1), (1-q^i)) =
      (1-q^(j+1)) * ∏ i ∈ Icc 1 j, (1-q^i) := by
  have hI : Icc 1 (j+1) = insert (j+1) (Icc 1 j) := by
    ext i
    simp only [Finset.mem_Icc, Finset.mem_insert]
    omega
  rw [hI, Finset.prod_insert (by simp)]

theorem coeff_succ_relation {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (j : ℕ) :
    coeff q (j+1) * (1-q^(j+1)) = q^j * coeff q j := by
  have hD := (pochhammer_pos hq0 hq1 j).ne'
  have hf : 1 - q^(j+1) ≠ 0 := (sub_pos.mpr (pow_lt_one₀ hq0.le hq1 (by omega))).ne'
  unfold coeff
  rw [pochhammer_step, tri_succ, pow_add]
  field_simp [hD, hf]


end QName386445

namespace QName386445

open scoped BigOperators Topology
open Filter Finset

noncomputable def ePhi (q x : ℝ) : ℝ := ∏' j : ℕ, (1 + q ^ j * x)

noncomputable def series (q x : ℝ) : ℝ := ∑' j : ℕ, coeff q j * x ^ j

private theorem pochhammer_lower {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (j : ℕ) :
    (1-q)^j ≤ ∏ i ∈ Icc 1 j, (1-q^i) := by
  calc
    (1-q)^j = ∏ _i ∈ Icc 1 j, (1-q) := by
      simp [Finset.prod_const, Nat.card_Icc]
    _ ≤ _ := by
      apply Finset.prod_le_prod
      · intro i hi
        exact sub_nonneg.mpr hq1.le
      · intro i hi
        apply sub_le_sub_left
        have hi' := (Finset.mem_Icc.mp hi).1
        simpa only [pow_one] using pow_le_pow_of_le_one hq0.le hq1.le hi'

theorem summable_series {q x : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (hx : 0 ≤ x) :
    Summable (fun j : ℕ => coeff q j * x^j) := by
  let d := 1-q
  have hd : 0 < d := sub_pos.mpr hq1
  have hz := (tendsto_pow_atTop_nhds_zero_of_lt_one hq0.le hq1).mul_const (x/d)
  have hN : ∀ᶠ n : ℕ in atTop, q^n*(x/d) ≤ 1/2 := by
    apply Tendsto.eventually_le_const (by norm_num : (0:ℝ)*(x/d) < 1/2) hz
  obtain ⟨N,hN⟩ := eventually_atTop.1 hN
  have hbound (j : ℕ) (hj : 2*N+1 ≤ j) : coeff q j*x^j ≤ (1/2 : ℝ)^j := by
    let t := j*(j-1)/2
    have ht : j*N ≤ t := by
      dsimp [t]
      apply (Nat.le_div_iff_mul_le (by decide : 0 < 2)).2
      rw [Nat.mul_assoc, Nat.mul_comm N 2]
      exact Nat.mul_le_mul_left _ (by omega)
    have hD : (1-q)^j ≤ ∏ i ∈ Icc 1 j, (1-q^i) := pochhammer_lower hq0 hq1 j
    calc
      coeff q j * x^j ≤ (q^t/d^j)*x^j := by
        unfold coeff
        apply mul_le_mul_of_nonneg_right _ (pow_nonneg hx _)
        exact div_le_div_of_nonneg_left (pow_nonneg hq0.le _) (pow_pos hd _) hD
      _ = q^t*(x/d)^j := by rw [div_pow]; ring
      _ ≤ q^(j*N)*(x/d)^j := mul_le_mul_of_nonneg_right
        (pow_le_pow_of_le_one hq0.le hq1.le ht) (pow_nonneg (div_nonneg hx hd.le) _)
      _ = (q^N*(x/d))^j := by rw [mul_pow, ← pow_mul, Nat.mul_comm]
      _ ≤ (1/2)^j := pow_le_pow_left₀ (mul_nonneg (pow_nonneg hq0.le _) (div_nonneg hx hd.le))
        (hN N le_rfl) j
  apply (summable_nat_add_iff (2*N+1)).mp
  refine Summable.of_nonneg_of_le (fun j => mul_nonneg (coeff_pos hq0 hq1 _).le (pow_nonneg hx _))
    (fun j => hbound _ (by omega)) ?_
  exact (summable_nat_add_iff (2*N+1)).mpr (summable_geometric_of_lt_one (by norm_num) (by norm_num))

theorem series_eq_one_add {q x : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (hx : 0 ≤ x) :
    series q x = 1 + ∑' j : ℕ, coeff q (j+1) * x^(j+1) := by
  unfold series
  rw [(summable_series hq0 hq1 hx).tsum_eq_zero_add]
  simp

theorem one_le_series {q x : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (hx : 0 ≤ x) :
    1 ≤ series q x := by
  rw [series_eq_one_add hq0 hq1 hx]
  exact le_add_of_nonneg_right (tsum_nonneg fun j =>
    mul_nonneg (coeff_pos hq0 hq1 _).le (pow_nonneg hx _))

theorem series_step {q x : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (hx : 0 ≤ x) :
    series q x = (1+x)*series q (q*x) := by
  have hqx := mul_nonneg hq0.le hx
  have hs0 := summable_series hq0 hq1 hqx
  have hs : Summable (fun j : ℕ => coeff q (j+1)*(q*x)^(j+1)) :=
    (summable_nat_add_iff 1).mpr hs0
  have ht (j : ℕ) : coeff q (j+1)*x^(j+1) =
      coeff q (j+1)*(q*x)^(j+1) + x*(coeff q j*(q*x)^j) := by
    have h := congrArg (fun y : ℝ => y*(x^j*x)) (coeff_succ_relation hq0 hq1 j)
    simp only [mul_pow, pow_succ]
    simp only [pow_succ] at h
    linear_combination h
  calc
    series q x =
        1 + ∑' j : ℕ, (coeff q (j+1)*(q*x)^(j+1) + x*(coeff q j*(q*x)^j)) := by
      rw [series_eq_one_add hq0 hq1 hx]
      simp_rw [ht]
    _ = (1 + ∑' j : ℕ, coeff q (j+1)*(q*x)^(j+1)) + x*series q (q*x) := by
      rw [hs.tsum_add (hs0.mul_left x), tsum_mul_left]
      unfold series
      ring
    _ = (1+x)*series q (q*x) := by
      rw [← series_eq_one_add hq0 hq1 hqx]
      ring


end QName386445

namespace QName386445
open scoped BigOperators Topology
open Filter Finset

theorem series_geometric_bound {q x : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (hx : 0 ≤ x)
    (n : ℕ) : series q (q^n*x) ≤ 1 + q^n*(series q x - 1) := by
  have hxn := mul_nonneg (pow_nonneg hq0.le n) hx
  have hs : Summable (fun j : ℕ => coeff q (j+1)*(q^n*x)^(j+1)) :=
    (summable_nat_add_iff 1).mpr (summable_series hq0 hq1 hxn)
  have hs' : Summable (fun j : ℕ => coeff q (j+1)*x^(j+1)) :=
    (summable_nat_add_iff 1).mpr (summable_series hq0 hq1 hx)
  rw [series_eq_one_add hq0 hq1 hxn, series_eq_one_add hq0 hq1 hx, add_sub_cancel_left]
  rw [← tsum_mul_left]
  apply add_le_add_right
  refine hs.tsum_le_tsum (fun j => ?_) (hs'.mul_left (q^n))
  rw [mul_pow]
  have hpow : (q^n)^(j+1) ≤ q^n := by
    calc
      (q^n)^(j+1) ≤ (q^n)^1 :=
        pow_le_pow_of_le_one (pow_nonneg hq0.le _) (pow_le_one₀ hq0.le hq1.le) (by omega)
      _ = q^n := pow_one _
  calc
    coeff q (j+1) * ((q^n)^(j+1)*x^(j+1)) =
      (q^n)^(j+1)*(coeff q (j+1)*x^(j+1)) := by ring
    _ ≤ q^n*(coeff q (j+1)*x^(j+1)) :=
      mul_le_mul_of_nonneg_right hpow (mul_nonneg (coeff_pos hq0 hq1 _).le (pow_nonneg hx _))

theorem series_geometric_tendsto {q x : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (hx : 0 ≤ x) :
    Tendsto (fun n : ℕ => series q (q^n*x)) atTop (𝓝 1) := by
  have h := (tendsto_pow_atTop_nhds_zero_of_lt_one hq0.le hq1).mul_const (series q x - 1)
  have hu : Tendsto (fun n : ℕ => 1 + q^n*(series q x - 1)) atTop (𝓝 1) := by
    simpa using (tendsto_const_nhds (x := (1:ℝ))).add h
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hu
    (fun n => one_le_series hq0 hq1 (mul_nonneg (pow_nonneg hq0.le _) hx))
    (series_geometric_bound hq0 hq1 hx)

theorem hasProd_phi_series {q x : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (hx : 0 ≤ x) :
    HasProd (fun j : ℕ => 1+q^j*x) (series q x) := by
  have hF (n : ℕ) : series q x =
      (∏ j ∈ range n, (1+q^j*x)) * series q (q^n*x) := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Finset.prod_range_succ]
      have hqn : 0 ≤ q^n*x := mul_nonneg (pow_nonneg hq0.le _) hx
      rw [ih, series_step hq0 hq1 hqn, pow_succ]
      rw [show q^n*q*x = q*(q^n*x) by ring]
      ring
  have hs := series_geometric_tendsto hq0 hq1 hx
  have hparts (n : ℕ) :
      (∏ j ∈ range n, (1+q^j*x)) = series q x / series q (q^n*x) := by
    have hg := one_le_series hq0 hq1 (mul_nonneg (pow_nonneg hq0.le n) hx)
    exact (eq_div_iff (by linarith)).2 (hF n).symm
  have hp : Tendsto (fun n : ℕ => ∏ j ∈ range n, (1+q^j*x)) atTop (𝓝 (series q x)) := by
    have hh := (tendsto_const_nhds (x := series q x)).div hs (one_ne_zero : (1:ℝ) ≠ 0)
    rw [div_one] at hh
    apply hh.congr'
    exact Eventually.of_forall fun n => (hparts n).symm
  have hfac (i : ℕ) : 1 ≤ 1+q^i*x :=
    le_add_of_nonneg_right (mul_nonneg (pow_nonneg hq0.le _) hx)
  have hmono : Monotone (fun s : Finset ℕ => ∏ j ∈ s, (1+q^j*x)) := by
    intro s u hsu
    exact Finset.prod_le_prod_of_subset_of_one_le hsu
      (fun i _ => zero_le_one.trans (hfac i)) (fun i _ _ => hfac i)
  change Tendsto (fun s : Finset ℕ => ∏ j ∈ s, (1+q^j*x)) atTop (𝓝 (series q x))
  refine tendsto_order.2 ⟨fun a ha => ?_, fun b hb => ?_⟩
  · obtain ⟨n,hn⟩ := ((tendsto_order.1 hp).1 a ha).exists
    exact eventually_atTop.2 ⟨range n, fun s hs => hn.trans_le (hmono hs)⟩
  · exact Eventually.of_forall fun s => by
      obtain ⟨n, hsn⟩ := Finset.exists_nat_subset_range s
      have hv := one_le_series hq0 hq1 (mul_nonneg (pow_nonneg hq0.le n) hx)
      have hn0 : 0 ≤ ∏ j ∈ range n, (1+q^j*x) :=
        Finset.prod_nonneg fun j _ => zero_le_one.trans (hfac j)
      have hh := mul_le_mul_of_nonneg_left hv hn0
      rw [mul_one, ← hF n] at hh
      exact ((hmono hsn).trans hh).trans_lt hb

theorem multipliable_phi {q x : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (hx : 0 ≤ x) :
    Multipliable (fun j : ℕ => 1+q^j*x) := (hasProd_phi_series hq0 hq1 hx).multipliable

theorem euler_series {q x : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (hx : 0 ≤ x) :
    ePhi q x = series q x := (hasProd_phi_series hq0 hq1 hx).tprod_eq

theorem phi_one_le {q x : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (hx : 0 ≤ x) :
    1 ≤ ePhi q x := by
  rw [euler_series hq0 hq1 hx]
  exact one_le_series hq0 hq1 hx


/-- Successive weight multipliers, with the old and new exponents separate. -/
private noncomputable def step (q x : ℝ) (i j : ℕ) := q^i * x / (1-q^j)

private lemma step_le {q x : ℝ} (hq : 0 < q) (hq1 : q < 1) (hx : 0 ≤ x)
    {i j r s : ℕ} (hi : r ≤ i) (hj : s ≤ j) (hs : 0 < s) :
    step q x i j ≤ step q x r s :=
  div_le_div₀ (mul_nonneg (pow_pos hq _).le hx)
    (mul_le_mul_of_nonneg_right (pow_le_pow_of_le_one hq.le hq1.le hi) hx)
    (sub_pos.mpr (pow_lt_one₀ hq.le hq1 hs.ne'))
    (sub_le_sub_left (pow_le_pow_of_le_one hq.le hq1.le hj) 1)

private lemma weight_succ {q : ℝ} (hq : 0 < q) (hq1 : q < 1) (x : ℝ) (j : ℕ) :
    coeff q (j+1) * x^(j+1) = coeff q j * x^j * step q x j (j+1) := by
  unfold step
  rw [← mul_div_assoc, eq_div_iff (sub_pos.mpr (pow_lt_one₀ hq.le hq1
    (Nat.succ_ne_zero j))).ne', pow_succ x, mul_right_comm, show j.succ = j + 1 from rfl, coeff_succ_relation hq hq1]
  ring

/-- The ratio of translated fine weights to coarse weights has its minimum at k. -/
private lemma compare_weights {q x : ℝ} {m : ℕ} (hq : 0 < q) (hq1 : q < 1)
    (hm : 0 < m) (hx : 0 < x) (k j : ℕ) :
    let a := (m-1)*k
    (coeff q (k+a)*x^(k+a)) * (coeff (q^m) j*x^j) ≤
      (coeff (q^m) k*x^k) * (coeff q (j+a)*x^(j+a)) := by
  intro a
  have hQ := pow_pos hq m
  have hQ1 := pow_lt_one₀ hq.le hq1 hm.ne'
  have pos (i : ℕ) := mul_pos (coeff_pos hQ hQ1 i) (pow_pos hx i)
  let R (i : ℕ) := (coeff q (i+a) * x^(i+a)) / (coeff (q^m) i * x^i)
  have rpos (i : ℕ) : 0 < R i :=
    div_pos (mul_pos (coeff_pos hq hq1 _) (pow_pos hx _)) (pos i)
  have next (i : ℕ) : R (i+1) = R i *
      (step q x (i+a) (i+1+a) / step q x (m*i) (m*(i+1))) := by
    unfold R
    rw [show i+1+a = i+a+1 by omega, weight_succ hq hq1, weight_succ hQ hQ1,
      div_mul_div_comm]
    simp only [step, pow_mul]
  have den (i : ℕ) : 0 < step q x (m*i) (m*(i+1)) :=
    div_pos (mul_pos (pow_pos hq _) hx) (sub_pos.mpr (pow_lt_one₀ hq.le hq1
      (Nat.mul_pos hm (Nat.succ_pos i)).ne'))
  have scale (i : ℕ) : m*i = i + (m-1)*i := by
    rw [Nat.sub_mul, one_mul]
    have := Nat.mul_le_mul_right i (show 1 ≤ m from hm)
    rw [one_mul] at this
    omega
  rw [mul_comm (coeff (q^m) k * x^k), ← div_le_div_iff₀ (pos k) (pos j)]
  change R k ≤ R j
  rcases le_total k j with h | h
  · induction j, h using Nat.le_induction with
    | base => exact le_rfl
    | succ i hi ih =>
      rw [next]
      apply ih.trans
      apply le_mul_of_one_le_right (rpos i).le
      apply (one_le_div (den i)).mpr
      apply step_le hq hq1 hx.le
      · rw [scale i]; exact Nat.add_le_add_left (Nat.mul_le_mul_left _ hi) _
      · rw [scale (i+1)]; exact Nat.add_le_add_left (Nat.mul_le_mul_left _ (by omega : k ≤ i+1)) _
      · omega
  · induction h using Nat.decreasingInduction with
    | self => exact le_rfl
    | of_succ i hi ih =>
      apply ih.trans
      rw [next]
      apply mul_le_of_le_one_right (rpos i).le
      apply (div_le_one (den i)).mpr
      apply step_le hq hq1 hx.le
      · rw [scale i]; exact Nat.add_le_add_left (Nat.mul_le_mul_left _ hi.le) _
      · rw [scale (i+1)]; exact Nat.add_le_add_left (Nat.mul_le_mul_left _ hi) _
      · exact Nat.mul_pos hm (Nat.succ_pos i)
private lemma exact_l (q x : ℝ) (k : ℕ) :
    OMA.S_mo_386445.l k x q = coeff q k*x^k/ePhi q x := by
  unfold OMA.S_mo_386445.l OMA.S_mo_386445.φ coeff ePhi
  rw [div_mul_eq_div_div, div_mul_eq_mul_div]

theorem comparison (q : ℝ) (m k : ℕ) (x : ℝ) (hq : 0 < q) (hq1 : q < 1)
    (hm : 2 ≤ m) (hk : 1 ≤ k) (hx : 0 ≤ x) :
    OMA.S_mo_386445.l (m*k) x q ≤ OMA.S_mo_386445.l k x (q^m) := by
  have hm0 : 0 < m := by omega
  have hQ := pow_pos hq m
  have hQ1 := pow_lt_one₀ hq.le hq1 hm0.ne'
  rw [exact_l, exact_l]
  rcases hx.eq_or_lt with h | h
  · subst x
    simp [zero_pow (show k ≠ 0 by omega), zero_pow (Nat.mul_pos hm0 hk).ne']
  apply (div_le_div_iff₀ (lt_of_lt_of_le zero_lt_one (phi_one_le hq hq1 hx))
    (lt_of_lt_of_le zero_lt_one (phi_one_le hQ hQ1 hx))).mpr
  let a := (m-1)*k
  have shift : k+a = m*k := by
    unfold a
    rw [← one_add_mul, Nat.add_sub_of_le (show 1 ≤ m from hm0)]
  have sf := summable_series hq hq1 hx
  have sc := summable_series hQ hQ1 hx
  have st := (summable_nat_add_iff a).mpr sf
  have cmp := (sc.mul_left (coeff q (k+a)*x^(k+a))).tsum_le_tsum
    (compare_weights hq hq1 hm0 h k) (st.mul_left (coeff (q^m) k*x^k))
  rw [sc.tsum_mul_left, st.tsum_mul_left, shift] at cmp
  rw [euler_series hq hq1 hx, euler_series hQ hQ1 hx]
  unfold series
  refine cmp.trans (mul_le_mul_of_nonneg_left ?_
    (mul_nonneg (coeff_pos hQ hQ1 k).le (pow_pos h k).le))
  rw [← sf.sum_add_tsum_nat_add a]
  exact le_add_of_nonneg_left (Finset.sum_nonneg fun i _ =>
    mul_nonneg (coeff_pos hq hq1 i).le (pow_pos h i).le)

end QName386445

theorem OMA.solution : type_of% @OMA.S_mo_386445.main := QName386445.comparison
