import OMAStatements.S_oeis_a083005
import Mathlib

-- Credit: @Zihanbubu
-- OEIS A083005 and A055496 (R. Israel's prime orbit). Related observations
-- by @perturbedmuffin (#601104) and @faddat (#2540588) on the problem board.
namespace OMA.R_oeis_a083005_R1
open OMA.S_oeis_a083005 Finset Filter
open scoped Topology Classical
noncomputable section

/-- The bounded part of the waiting-time law on the prime orbit.
Waits at step i are capped at a fixed multiple of i+1 before taking limits. -/
def H1 : Prop :=
  ∀ p : ℕ → ℕ, p 0 = 2 → (∀ i, IsLeast {q | 2*p i < q ∧ Nat.Prime q} (p (i+1))) →
    ∃ c : ℝ, 0 < c ∧ ∀ e : ℝ, 0 < e → ∀ᶠ B : ℕ in atTop, ∀ᶠ k : ℕ in atTop,
      |(2 + ∑ i ∈ range k, ((min (p (i+1)-2*p i) (B*(i+1)) : ℕ):ℝ)) / (k:ℝ)^2 - c| < e

/-- Uniform integrability of the excess waits. -/
def H2 : Prop :=
  ∀ p : ℕ → ℕ, p 0 = 2 → (∀ i, IsLeast {q | 2*p i < q ∧ Nat.Prime q} (p (i+1))) →
    ∀ e : ℝ, 0 < e → ∀ᶠ B : ℕ in atTop, ∀ᶠ k : ℕ in atTop,
      (∑ i ∈ range k, ((p (i+1)-2*p i-B*(i+1) : ℕ) : ℝ)) / (k:ℝ)^2 < e

lemma walk (t p q : ℕ) (ht : 0 < t) (ha : a t = p) (hp : p.Prime)
    (hq : IsLeast {z | 2*p < z ∧ Nat.Prime z} q) (j : ℕ) (hj : j ≤ q-2*p-1) :
    a (t+1+j) = 2*p+1+j := by
  have step (n : ℕ) (hn : 0 < n) :
      a (n+1) = if (a n).Prime then 2*a n+1 else a n+1 := by
    cases n with
    | zero => omega
    | succ n => rw [a]
  induction j with
  | zero => simp [step t ht,ha,hp]
  | succ j ih =>
    have no : ¬ (2*p+1+j).Prime := fun h => by
      have : q ≤ 2*p+1+j := hq.2 ⟨by omega,h⟩
      omega
    rw [← Nat.add_assoc,step (t+1+j) (by omega),ih (by omega),if_neg no]
    omega

lemma limits (t : ℕ → ℕ) (ht : StrictMono t) (h0 : t 0 = 2)
    (hb : ∀ k n, t k ≤ n → n < t (k+1) → 2^k ≤ a n ∧ a n ≤ n*2^(k+1))
    (c : ℝ) (hc : 0 < c) (hs : Tendsto (fun k : ℕ => (t k:ℝ)/(k:ℝ)^2) atTop (𝓝 c)) :
    Tendsto (fun n : ℕ => Real.log (a n:ℝ) / Real.sqrt n)
      atTop (𝓝 (Real.log 2 / Real.sqrt c)) := by
  have ex (n : ℕ) : ∃ k, n < t (k+1) := ⟨n,lt_of_lt_of_le (Nat.lt_succ_self n) (ht.id_le _)⟩
  let j (n : ℕ) := Nat.find (ex n)
  have ju (n : ℕ) : n < t (j n+1) := Nat.find_spec (ex n)
  have jl (n : ℕ) (h : 2 ≤ n) : t (j n) ≤ n := by
    cases e : j n with
    | zero => rwa [h0]
    | succ k =>
      have hl : k < Nat.find (ex n) := by change k < j n; omega
      exact not_lt.mp (Nat.find_min (ex n) hl)
  have hj : Tendsto j atTop atTop := by
    refine tendsto_atTop.2 fun m => ?_
    filter_upwards [eventually_ge_atTop (t m)] with n hn
    have : m < j n+1 := ht.lt_iff_lt.mp (lt_of_le_of_lt hn (ju n))
    omega
  have hv : Tendsto (fun n : ℕ => ((j n:ℝ)+1)/(j n:ℝ)) atTop (𝓝 1) := by
    have hv' := (tendsto_natCast_atTop_atTop (R:=ℝ) |>.comp hj).inv_tendsto_atTop
    have H := hv'.const_add 1
    rw [add_zero] at H
    apply H.congr'
    filter_upwards [hj.eventually (eventually_gt_atTop 0)] with n hn
    change 1+(j n:ℝ)⁻¹ = _
    have : (j n:ℝ) ≠ 0 := by positivity
    field_simp
  have ratio : Tendsto (fun n : ℕ => (n:ℝ)/(j n:ℝ)^2) atTop (𝓝 c) := by
    have U := (hs.comp ((tendsto_add_atTop_nat 1).comp hj)).mul (hv.pow 2)
    rw [one_pow,mul_one] at U
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' (hs.comp hj) U
    · filter_upwards [eventually_ge_atTop 2] with n hn
      exact div_le_div_of_nonneg_right (Nat.cast_le.mpr (jl n hn)) (sq_nonneg _)
    · filter_upwards [hj.eventually (eventually_gt_atTop 0)] with n hn
      change (n:ℝ)/(j n:ℝ)^2 ≤ ((t (j n+1):ℝ)/((j n+1:ℕ):ℝ)^2)*(((j n:ℝ)+1)/(j n:ℝ))^2
      rw [Nat.cast_add,Nat.cast_one]
      calc
        _ ≤ (t (j n+1):ℝ)/(j n:ℝ)^2 :=
          div_le_div_of_nonneg_right (Nat.cast_le.mpr (ju n).le) (sq_nonneg _)
        _ = _ := by have : (j n:ℝ) ≠ 0 := by positivity
                    field_simp
  have rt : Tendsto (fun n : ℕ => Real.sqrt n / (j n:ℝ)) atTop (𝓝 (Real.sqrt c)) := by
    apply ratio.sqrt.congr'
    filter_upwards with n
    rw [Real.sqrt_div (by positivity),Real.sqrt_sq (by positivity)]
  have bot : Tendsto (fun n : ℕ => Real.log 2 / (Real.sqrt n / (j n:ℝ))) atTop
      (𝓝 (Real.log 2 / Real.sqrt c)) := (tendsto_const_nhds (x:=Real.log 2)).div rt (Real.sqrt_pos.2 hc).ne'
  have small : Tendsto (fun n : ℕ => Real.log n / Real.sqrt n) atTop (𝓝 0) := by
    simpa only [Real.sqrt_eq_rpow,Function.comp_def,Pi.div_apply] using
      (isLittleO_log_rpow_atTop (show (0:ℝ) < 1/2 by norm_num)).tendsto_div_nhds_zero.comp
        (tendsto_natCast_atTop_atTop (R:=ℝ))
  have top := small.add (hv.mul bot)
  rw [one_mul,zero_add] at top
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' bot top
  · filter_upwards [eventually_ge_atTop 2] with n hn
    have l : (2:ℝ)^(j n) ≤ a n := by exact_mod_cast (hb _ _ (jl n hn) (ju n)).1
    have ll := Real.log_le_log (by positivity) l
    rw [Real.log_pow] at ll
    rw [div_div_eq_mul_div,mul_comm]
    exact div_le_div_of_nonneg_right ll (by positivity)
  · filter_upwards [eventually_ge_atTop 2,hj.eventually (eventually_gt_atTop 0)] with n hn hjn
    obtain ⟨l,u⟩ := hb _ _ (jl n hn) (ju n)
    have p : 0 < a n := lt_of_lt_of_le (by positivity) l
    have u' : (a n:ℝ) ≤ (n:ℝ)*2^(j n+1) := by exact_mod_cast u
    have ll := Real.log_le_log (by positivity) u'
    have nn : (n:ℝ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
    rw [Real.log_mul nn (by positivity),Real.log_pow,Nat.cast_add,Nat.cast_one] at ll
    calc
      _ ≤ (Real.log n + ((j n:ℝ)+1)*Real.log 2)/Real.sqrt n :=
        div_le_div_of_nonneg_right ll (by positivity)
      _ = _ := by
        have : (j n:ℝ) ≠ 0 := by positivity
        have : Real.sqrt n ≠ 0 := (Real.sqrt_pos.2 (by positivity)).ne'
        field_simp

set_option maxHeartbeats 600000 in
theorem main : H1 → H2 → type_of% @OMA.S_oeis_a083005.main := by
  intro h g
  let p : ℕ → ℕ := Nat.rec (motive := fun _ => ℕ) 2 (fun _ x => Nat.find (Nat.exists_infinite_primes (2*x+1)))
  have p0 : p 0 = 2 := rfl
  have least (i : ℕ) : IsLeast {q | 2*p i < q ∧ Nat.Prime q} (p (i+1)) := by
    have H := Nat.exists_infinite_primes (2*p i+1)
    change IsLeast _ (Nat.find H)
    exact ⟨Nat.find_spec H,fun q hq => Nat.find_min' H hq⟩
  have pp (i : ℕ) : (p i).Prime := by
    cases i with
    | zero => rw [p0]; exact Nat.prime_two
    | succ i => exact (least i).1.2
  let w (i : ℕ) := p (i+1)-2*p i
  let t (k : ℕ) := 2 + ∑ i ∈ range k, w i
  have diff (i : ℕ) : p (i+1) = 2*p i+w i ∧ 0 < w i := by
    have s : 2*p i < p (i+1) := (least i).1.1
    unfold w
    omega
  have t0 : t 0 = 2 := by simp [t]
  have ts (i : ℕ) : t (i+1) = t i + w i := by simp [t,sum_range_succ,add_assoc]
  have ht : StrictMono t := strictMono_nat_of_lt_succ fun i => by
    rw [ts]; exact Nat.lt_add_of_pos_right (diff i).2
  have pos (k : ℕ) : 0 < t k := by have := ht.monotone (Nat.zero_le k); omega
  have hit (k : ℕ) : a (t k) = p k := by
    induction k with
    | zero => rw [t0,p0]; decide
    | succ k ih =>
      have u := walk _ _ _ (pos k) ih (pp k) (least k) (w k-1) le_rfl
      have hw := (diff k).2
      rw [ts,show t k+w k = t k+1+(w k-1) by omega,u]
      have hq := (diff k).1
      omega
  have size (k : ℕ) : 2^k ≤ p k ∧ p k ≤ t k*2^k := by
    induction k with
    | zero => simp [p0,t0]
    | succ k ih =>
      rw [(diff k).1,ts,pow_succ]
      have hp : 1 ≤ 2^k := by exact Nat.succ_le_of_lt (by positivity)
      constructor <;> nlinarith [ih.1,ih.2]
  have hb (k n : ℕ) (l : t k ≤ n) (u : n < t (k+1)) :
      2^k ≤ a n ∧ a n ≤ n*2^(k+1) := by
    obtain ⟨pm,px⟩ := size k
    rw [pow_succ]
    by_cases eq : n = t k
    · rw [eq,hit]; constructor <;> nlinarith
    rw [ts] at u
    have H := walk _ _ _ (pos k) (hit k) (pp k) (least k) (n-t k-1)
      (show n-t k-1 ≤ w k-1 by omega)
    rw [show t k+1+(n-t k-1) = n by omega] at H
    rw [H]
    have pw : 1 ≤ 2^k := by exact Nat.succ_le_of_lt (by positivity)
    have z : n = t k+1+(n-t k-1) := by omega
    constructor
    · omega
    · nlinarith [mul_le_mul_of_nonneg_right pw (Nat.zero_le (n-t k-1)),
        congrArg (fun x : ℕ => x*2^k) z]
  obtain ⟨c,hc,cap⟩ := h p p0 least
  refine ⟨Real.log 2 / Real.sqrt c, div_pos (Real.log_pos (by norm_num))
    (Real.sqrt_pos.2 hc), limits t ht t0 hb c hc ?_⟩
  rw [Metric.tendsto_nhds]
  intro e he
  obtain ⟨B,h1,h2⟩ := ((cap (e/2) (half_pos he)).and (g p p0 least (e/2) (half_pos he))).exists
  filter_upwards [h1,h2] with k l r
  let A := ∑ i ∈ range k, ((min (w i) (B*(i+1)):ℕ):ℝ)
  let D := ∑ i ∈ range k, ((w i-B*(i+1):ℕ):ℝ)
  have sum : (t k:ℝ) = 2+A+D := by
    unfold t A D
    rw [Nat.cast_add,Nat.cast_ofNat,Nat.cast_sum,add_assoc,← sum_add_distrib]
    congr 1
    apply sum_congr rfl
    intro i _
    exact_mod_cast (show w i = min (w i) (B*(i+1)) + (w i-B*(i+1)) by omega)
  change |(2+A)/(k:ℝ)^2-c| < e/2 at l
  change D/(k:ℝ)^2 < e/2 at r
  have hn : 0 ≤ D/(k:ℝ)^2 := by unfold D; positivity
  rw [Real.dist_eq,sum,add_div,abs_lt]
  rw [abs_lt] at l
  constructor <;> linarith

end
end OMA.R_oeis_a083005_R1
