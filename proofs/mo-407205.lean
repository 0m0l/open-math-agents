import OMAStatements.S_mo_407205
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Data.Finset.Interval
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.NumberTheory.Chebyshev
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

namespace PrimeSupportProbe

open Finset

def supported (P : Finset ℕ) (k : ℕ) : Finset ℕ :=
  (Icc 1 (2 ^ k)).filter fun n => n.primeFactors ⊆ P

theorem finiteSupportCount (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime) (k : ℕ) :
    (supported P k).card ≤ (k + 1) ^ P.card := by
  have hb (n : supported P k) : (n : ℕ) ≤ 2 ^ k :=
    (mem_Icc.mp (mem_filter.mp n.property).1).2
  have hn (n : supported P k) : (n : ℕ) ≠ 0 :=
    Nat.ne_of_gt (mem_Icc.mp (mem_filter.mp n.property).1).1
  let encode (n : supported P k) (p : P) : Fin (k + 1) :=
    ⟨(n : ℕ).factorization p,
      Nat.lt_succ_of_le (Nat.factorization_le_of_le_pow
        ((hb n).trans (Nat.pow_le_pow_left (hP p p.property).two_le k)))⟩
  have hi : Function.Injective encode := by
    intro x y h
    apply Subtype.ext
    apply Nat.eq_of_factorization_eq (hn x) (hn y)
    intro p
    by_cases hp : p ∈ P
    · exact congrArg Fin.val (congrFun h ⟨p, hp⟩)
    · have hz (n : supported P k) : (n : ℕ).factorization p = 0 := by
        by_contra hne
        exact hp ((mem_filter.mp n.property).2 (by
          rw [← Nat.support_factorization]
          exact Finsupp.mem_support_iff.mpr hne))
      rw [hz x, hz y]
  simpa only [Fintype.card_coe, Fintype.card_pi, Fintype.card_fin,
    Finset.prod_const, Finset.card_univ] using Fintype.card_le_of_injective encode hi

end PrimeSupportProbe

namespace PrimeSupportProbe

open Filter Real
open scoped Topology Chebyshev

theorem eventually_theta_ge_half :
    ∀ᶠ x : ℝ in atTop, log 2 / 2 * x ≤ θ x := by
  have hlog : 0 < log (2 : ℝ) := log_pos (by norm_num)
  have hε : 0 < log (2 : ℝ) / 12 := by positivity
  have small := (isLittleO_log_rpow_atTop (r := 1 / 2) (by norm_num)).bound hε
  have large := eventually_ge_atTop
    (max (1 : ℝ) ((log 2 + log 3) / (log 2 / 4)))
  filter_upwards [small, large] with x hx hx'
  have h1 : 1 ≤ x := (le_max_left _ _).trans hx'
  have h0 : 0 ≤ x := by linarith
  have hs : log x ≤ log 2 / 12 * √x := by
    simpa only [← sqrt_eq_rpow, Real.norm_eq_abs, abs_of_nonneg (log_nonneg h1),
      abs_of_nonneg (sqrt_nonneg x)] using hx
  have hsl : √x ≤ x := sqrt_le_self_iff.mpr (Or.inr h1)
  have hlogx := hs.trans (mul_le_mul_of_nonneg_left hsl hε.le)
  have hmul := mul_le_mul_of_nonneg_left hs (sqrt_nonneg x)
  have hmul' : √x * log x ≤ log 2 / 12 * x := by
    calc
      √x * log x ≤ √x * (log 2 / 12 * √x) := hmul
      _ = log 2 / 12 * x := by rw [mul_left_comm, mul_self_sqrt h0]
  have h3 : log (x + 2) ≤ log 3 + log x := by
    rw [← log_mul (by norm_num : (3 : ℝ) ≠ 0) (by positivity : x ≠ 0)]
    exact log_le_log (by positivity) (by linarith)
  have hc : log 2 + log 3 ≤ log 2 / 4 * x := by
    have hh := (le_max_right (1 : ℝ) _).trans hx'
    have hq : 0 < log (2 : ℝ) / 4 := by positivity
    exact mul_comm x _ ▸ (div_le_iff₀ hq).mp hh
  linarith [Chebyshev.theta_ge' h1, hmul']

theorem eventually_positive_theta_block :
    ∀ᶠ x : ℝ in atTop, 2 * log 2 * x ≤ θ (8 * x) - θ x := by
  have ht : Tendsto (fun x : ℝ => 8 * x) atTop atTop :=
    Filter.Tendsto.const_mul_atTop (by norm_num : 0 < (8 : ℝ)) tendsto_id
  have h₁ := ht.eventually eventually_theta_ge_half
  filter_upwards [h₁, eventually_ge_atTop (0 : ℝ)] with x hx h0
  have h₂ := Chebyshev.theta_le_log4_mul_x h0
  have hlog : log (4 : ℝ) = 2 * log 2 := by
    rw [show (4 : ℝ) = 2 ^ (2 : ℕ) by norm_num, log_pow]
    norm_num
  rw [hlog] at h₂
  linarith

open Finset

def primeBlock (z : ℕ) : Finset ℕ := (Nat.primesLE (8 * z)) \ Nat.primesLE z

theorem mem_primeBlock {z p : ℕ} :
    p ∈ primeBlock z ↔ p.Prime ∧ z < p ∧ p ≤ 8 * z := by
  constructor
  · intro hp
    obtain ⟨hp, hn⟩ := mem_sdiff.mp hp
    have pp := Nat.mem_primesLE.mp hp
    exact ⟨pp.2, lt_of_not_ge fun h => hn (Nat.mem_primesLE.mpr ⟨h, pp.2⟩), pp.1⟩
  · rintro ⟨pp, hl, hu⟩
    exact mem_sdiff.mpr ⟨Nat.mem_primesLE.mpr ⟨hu, pp⟩,
      fun h => (not_le_of_gt hl) (Nat.mem_primesLE.mp h).1⟩

theorem theta_block (z : ℕ) :
    (∑ p ∈ primeBlock z, log (p : ℝ)) = θ (8 * (z : ℝ)) - θ (z : ℝ) := by
  have hs : Nat.primesLE z ⊆ Nat.primesLE (8 * z) := by
    intro p hp
    exact Nat.mem_primesLE.mpr
      ⟨(Nat.mem_primesLE.mp hp).1.trans (by omega), (Nat.mem_primesLE.mp hp).2⟩
  have h := sum_sdiff (f := fun p : ℕ => log (p : ℝ)) hs
  rw [show (8 : ℝ) * (z : ℝ) = ((8 * z : ℕ) : ℝ) by norm_num,
    Chebyshev.theta_eq_sum_primesLE_log, Chebyshev.theta_eq_sum_primesLE_log]
  exact eq_sub_of_add_eq h

theorem block_lower {z : ℕ}
    (h : 2 * log 2 * (z : ℝ) ≤ θ (8 * (z : ℝ)) - θ (z : ℝ)) :
    2 * log 2 * (z : ℝ) ≤ (primeBlock z).card * log (8 * (z : ℝ)) := by
  rw [← theta_block] at h
  refine h.trans ?_
  calc
    (∑ p ∈ primeBlock z, log (p : ℝ)) ≤ ∑ _p ∈ primeBlock z, log (8 * (z : ℝ)) := by
      apply sum_le_sum
      intro p hp
      have pp := mem_primeBlock.mp hp
      exact log_le_log (by exact_mod_cast pp.1.pos) (by exact_mod_cast pp.2.2)
    _ = _ := by simp

theorem block_mass {z : ℕ} (hz : 1 < z) :
    ∑ p ∈ primeBlock z, (p : ℝ)⁻¹ ≤ 8 * log 4 / log (z : ℝ) := by
  have hzR : (1 : ℝ) < z := by exact_mod_cast hz
  have hlog := log_pos hzR
  have hz0 : (0 : ℝ) < z := by positivity
  have hcard : (primeBlock z).card * log (z : ℝ) ≤ 8 * log 4 * (z : ℝ) := by
    calc
      (primeBlock z).card * log (z : ℝ) = ∑ _p ∈ primeBlock z, log (z : ℝ) := by simp
      _ ≤ ∑ p ∈ primeBlock z, log (p : ℝ) := by
        apply sum_le_sum
        intro p hp
        exact log_le_log hz0 (by exact_mod_cast (mem_primeBlock.mp hp).2.1.le)
      _ = θ (8 * (z : ℝ)) - θ (z : ℝ) := theta_block z
      _ ≤ _ := by
        have hθ : 0 ≤ θ (z : ℝ) := by
          rw [Chebyshev.theta_eq_sum_primesLE_log]
          exact sum_nonneg fun p hp => log_nonneg (by
            exact_mod_cast (Nat.prime_of_mem_primesLE hp).one_le)
        linarith [Chebyshev.theta_le_log4_mul_x (by positivity : 0 ≤ 8 * (z : ℝ))]
  calc
    (∑ p ∈ primeBlock z, (p : ℝ)⁻¹) ≤ ∑ _p ∈ primeBlock z, (z : ℝ)⁻¹ := by
      apply sum_le_sum
      intro p hp
      simpa only [one_div] using (one_div_le_one_div_of_le hz0 (by exact_mod_cast (mem_primeBlock.mp hp).2.1.le) : 1 / (p : ℝ) ≤ 1 / (z : ℝ))
    _ = (primeBlock z).card / (z : ℝ) := by simp [div_eq_mul_inv]
    _ ≤ _ := by
      rw [div_le_div_iff₀ hz0 hlog]
      simpa [mul_assoc] using hcard

theorem dyadicGrowth (r : ℕ) :
    Tendsto (fun k : ℕ => ((k + 1 : ℕ) : ℝ)^r * (k : ℝ) * log 2 / 2^k)
      atTop (𝓝 0) := by
  have H := ((tendsto_pow_const_div_const_pow_of_one_lt (r + 1)
    (by norm_num : 1 < (2 : ℝ))).comp (tendsto_add_atTop_nat 1)).const_mul (2 * log 2)
  have htop : Tendsto (fun k : ℕ => (2 * log 2) * ((k + 1 : ℕ) : ℝ)^(r+1) / 2^(k+1))
      atTop (𝓝 0) := by
    simpa only [Function.comp_apply, mul_zero, mul_div_assoc] using H
  apply squeeze_zero (fun _ => by positivity) (fun k => ?_) htop
  rw [pow_succ (2 : ℝ) k, pow_succ _ r]
  have hp : (0 : ℝ) < 2 ^ k := by positivity
  have hA : (0 : ℝ) ≤ ((k + 1 : ℕ) : ℝ)^r * log 2 := by positivity
  have h := mul_le_mul_of_nonneg_left (show (k : ℝ) ≤ ((k + 1 : ℕ) : ℝ) by exact_mod_cast Nat.le_succ k) hA
  rw [div_le_div_iff₀ hp (by positivity : 0 < (2 : ℝ)^k*2)]
  nlinarith only [mul_le_mul_of_nonneg_right h (show (0 : ℝ) ≤ 2^k * 2 by positivity)]

theorem chooseBlock (r K : ℕ) {eps : ℝ} (he : 0 < eps) :
    ∃ k : ℕ, K ≤ k ∧ 1 ≤ k ∧
      ((k+1 : ℕ) : ℝ)^r * log ((2^k : ℕ) : ℝ) / ((2^k : ℕ) : ℝ) < eps ∧
      2 * log 2 * ((2^k : ℕ) : ℝ) ≤ (primeBlock (2^k)).card * log (8 * ((2^k : ℕ) : ℝ)) ∧
      (∑ p ∈ primeBlock (2^k), (p : ℝ)⁻¹) ≤ eps := by
  have hx := (dyadicGrowth r).eventually (Iio_mem_nhds he)
  have hp : Tendsto (fun k : ℕ => (2 : ℝ)^k) atTop atTop :=
    tendsto_pow_atTop_atTop_of_one_lt (by norm_num)
  have hb := hp.eventually eventually_positive_theta_block
  have ht : 0 < eps * log (2 : ℝ) := by positivity
  obtain ⟨M, hM⟩ := exists_nat_ge (8 * log (4 : ℝ) / (eps * log 2))
  obtain ⟨k, hk, hk1, hkM, hv, hd⟩ :=
    (show ∀ᶠ k in atTop, K ≤ k ∧ 1 ≤ k ∧ M ≤ k ∧
      ((k+1 : ℕ) : ℝ)^r * k * log 2 / (2 : ℝ)^k < eps ∧
      2 * log 2 * (2 : ℝ)^k ≤ θ (8 * (2 : ℝ)^k) - θ ((2 : ℝ)^k) from
      (eventually_ge_atTop K).and ((eventually_ge_atTop 1).and
        ((eventually_ge_atTop M).and (hx.and hb)))).exists
  have hz : 1 < (2 : ℕ)^k := by
    have hh := Nat.pow_le_pow_right (by decide : 0 < (2 : ℕ)) hk1
    exact Nat.lt_of_lt_of_le (by decide : 1 < (2 : ℕ)^1) hh
  have hcast : ((2^k : ℕ) : ℝ) = (2 : ℝ)^k := by norm_num
  have hlog : log ((2^k : ℕ) : ℝ) = (k : ℝ) * log 2 := by rw [hcast, log_pow]
  refine ⟨k, hk, hk1, ?_, block_lower (by simpa only [hcast] using hd), ?_⟩
  · rw [hlog, hcast, ← mul_assoc]
    exact hv
  · refine (block_mass hz).trans ?_
    rw [hlog, div_le_iff₀ (by positivity : 0 < (k : ℝ) * log 2)]
    have hbig := (div_le_iff₀ ht).mp (hM.trans (by exact_mod_cast hkM : (M : ℝ) ≤ k))
    nlinarith only [hbig]

end PrimeSupportProbe
namespace PrimeSupportProbe

open Filter Finset Real
open scoped Topology
open OMA.S_mo_407205

noncomputable def epsilon (j : ℕ) : ℝ := (1/2 : ℝ)^j

theorem epsilon_pos (j : ℕ) : 0 < epsilon j := by unfold epsilon; positivity

noncomputable def nextExponent (j : ℕ) (s : ℕ × Finset ℕ) : ℕ :=
  Classical.choose (chooseBlock s.2.card (s.1 + 4) (epsilon_pos j))

noncomputable def stage : ℕ → ℕ × Finset ℕ
  | 0 => (0, ∅)
  | j + 1 =>
    let k := nextExponent j (stage j)
    (k, (stage j).2 ∪ primeBlock (2^k))

noncomputable def exponent (j : ℕ) : ℕ := nextExponent j (stage j)
noncomputable def cutoff (j : ℕ) : ℕ := 2^exponent j
noncomputable def selected (j : ℕ) : Finset ℕ := primeBlock (cutoff j)
noncomputable def primes : Set ℕ := {p | ∃ j, p ∈ selected j}

theorem exponent_spec (j : ℕ) :
    (stage j).1 + 4 ≤ exponent j ∧ 1 ≤ exponent j ∧
    ((exponent j + 1 : ℕ) : ℝ)^(stage j).2.card *
        log (cutoff j : ℝ) / (cutoff j : ℝ) < epsilon j ∧
    2 * log 2 * (cutoff j : ℝ) ≤ (selected j).card * log (8 * (cutoff j : ℝ)) ∧
    (∑ p ∈ selected j, (p : ℝ)⁻¹) ≤ epsilon j :=
  Classical.choose_spec (chooseBlock (stage j).2.card ((stage j).1+4) (epsilon_pos j))

theorem exponent_step (j : ℕ) : exponent j + 4 ≤ exponent (j+1) :=
  (exponent_spec (j+1)).1

theorem exponent_strict : StrictMono exponent :=
  strictMono_nat_of_lt_succ fun j => Nat.lt_of_lt_of_le (by omega) (exponent_step j)

theorem cutoff_mono : Monotone cutoff :=
  fun _ _ h => Nat.pow_le_pow_right (by decide) (exponent_strict.monotone h)

theorem cutoff_large (j : ℕ) : j ≤ cutoff j := by
  calc
    j ≤ exponent j := exponent_strict.id_le j
    _ ≤ 2 ^ exponent j := Nat.le_of_lt (Nat.lt_pow_self (by decide : 1 < (2 : ℕ)))

theorem selected_prime {j p : ℕ} (h : p ∈ selected j) : p.Prime :=
  (mem_primeBlock.mp h).1

theorem primes_prime (p : ℕ) (h : p ∈ primes) : p.Prime := by
  obtain ⟨j, hj⟩ := h
  exact selected_prime hj

theorem earlier_subset {i j : ℕ} (h : i < j) : selected i ⊆ (stage j).2 := by
  induction j with
  | zero => omega
  | succ j ih =>
    intro p hp
    change p ∈ (stage j).2 ∪ selected j
    rcases lt_or_eq_of_le (Nat.le_of_lt_succ h) with hlt | heq
    · exact mem_union_left _ (ih hlt hp)
    · subst i
      exact mem_union_right _ hp

theorem stage_prime (j : ℕ) : ∀ p ∈ (stage j).2, p.Prime := by
  induction j with
  | zero => simp [stage]
  | succ j ih =>
    intro p h
    change p ∈ (stage j).2 ∪ selected j at h
    exact (mem_union.mp h).elim (ih p) selected_prime

theorem prime_before {j p : ℕ} (hp : p ∈ primes) (hle : p ≤ cutoff j) :
    p ∈ (stage j).2 := by
  obtain ⟨i, hi⟩ := hp
  apply earlier_subset _ hi
  by_contra h
  exact (not_lt_of_ge (hle.trans (cutoff_mono (Nat.le_of_not_gt h))))
    (mem_primeBlock.mp hi).2.1

theorem prime_count_bound (j : ℕ) :
    count primes (cutoff j) ≤ (exponent j + 1) ^ (stage j).2.card := by
  classical
  unfold count
  refine (card_le_card (s := _) (t := supported (stage j).2 (exponent j)) ?_).trans
    (finiteSupportCount (stage j).2 (stage_prime j) (exponent j))
  intro n hn
  obtain ⟨hmem, hn⟩ := mem_filter.mp hn
  refine mem_filter.mpr ⟨hmem, fun p hp => prime_before (hn p hp) ?_⟩
  exact (Nat.le_of_dvd (mem_Icc.mp hmem).1 (Nat.dvd_of_mem_primeFactors hp)).trans
    (mem_Icc.mp hmem).2

theorem prime_count_large (j : ℕ) : (selected j).card ≤ count primes (8 * cutoff j) := by
  classical
  unfold count
  apply card_le_card
  intro p hp
  have hh := mem_primeBlock.mp hp
  refine mem_filter.mpr ⟨mem_Icc.mpr ⟨hh.1.one_le, hh.2.2⟩, ?_⟩
  intro q hq
  rw [hh.1.primeFactors, mem_singleton] at hq
  exact ⟨j, hq ▸ hp⟩

theorem selected_disjoint {i j p : ℕ} (hp : p ∈ selected i) (hq : p ∈ selected j) : i = j := by
  have bound (a b : ℕ) (hab : a < b) : 8 * cutoff a ≤ cutoff b := by
    calc
      8 * cutoff a ≤ cutoff (a+1) := by
        have h := Nat.pow_le_pow_right (by decide : 0 < (2 : ℕ)) (exponent_step a)
        change 8 * 2^exponent a ≤ 2^exponent (a+1)
        rw [pow_add] at h
        norm_num at h
        omega
      _ ≤ cutoff b := cutoff_mono hab
  rcases lt_trichotomy i j with h | h | h
  · exact ((not_lt_of_ge ((mem_primeBlock.mp hp).2.2.trans (bound i j h)))
      (mem_primeBlock.mp hq).2.1).elim
  · exact h
  · exact ((not_lt_of_ge ((mem_primeBlock.mp hq).2.2.trans (bound j i h)))
      (mem_primeBlock.mp hp).2.1).elim

theorem reciprocal_summable : Summable (fun p : primes => ((p : ℕ) : ℝ)⁻¹) := by
  let mapPrime : (Σ j : ℕ, ↥(selected j)) → primes :=
    fun x => ⟨x.2.val, ⟨x.1, x.2.property⟩⟩
  have hinj : Function.Injective mapPrime := by
    rintro ⟨i,p⟩ ⟨j,q⟩ h
    have he : p.val = q.val := congrArg Subtype.val h
    have hij : i = j := selected_disjoint p.property (he.symm ▸ q.property)
    subst j
    cases Subtype.ext he
    rfl
  have hsur : Function.Surjective mapPrime := by
    rintro ⟨p, j, hp⟩
    exact ⟨⟨j, ⟨p,hp⟩⟩, rfl⟩
  let eqv := Equiv.ofBijective mapPrime ⟨hinj, hsur⟩
  apply eqv.summable_iff.mp
  change Summable (fun x : Σ j : ℕ, ↥(selected j) => ((x.2.val : ℕ) : ℝ)⁻¹)
  apply (summable_sigma_of_nonneg (fun _ => by positivity)).mpr
  constructor
  · intro j
    exact (hasSum_fintype _).summable
  · have he : Summable epsilon := summable_geometric_of_lt_one (by norm_num) (by norm_num)
    apply Summable.of_nonneg_of_le (fun _ => tsum_nonneg fun _ => by positivity) _ he
    intro j
    rw [tsum_fintype]
    change (∑ p : ↥(selected j), ((p.val : ℕ) : ℝ)⁻¹) ≤ epsilon j
    calc
      (∑ p : ↥(selected j), ((p.val : ℕ) : ℝ)⁻¹) =
          ∑ p ∈ selected j, (p : ℝ)⁻¹ := Finset.sum_coe_sort _ (fun p : ℕ => (p : ℝ)⁻¹)
      _ ≤ epsilon j := (exponent_spec j).2.2.2.2

end PrimeSupportProbe

open Filter Finset Real OMA.S_mo_407205 PrimeSupportProbe in
theorem OMA.solution : type_of% @OMA.S_mo_407205.main := by
  refine ⟨primes, primes_prime, reciprocal_summable, ?_, ?_, ?_⟩
  · intro ε hε N
    have hh := (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : 0 ≤ (1/2 : ℝ))
      (by norm_num : (1/2 : ℝ) < 1)).eventually (Iio_mem_nhds hε)
    obtain ⟨j, hjN, hj⟩ := ((eventually_ge_atTop N).and hh).exists
    have hx : 0 < (cutoff j : ℝ) := by
      change 0 < ((2^exponent j : ℕ) : ℝ)
      positivity
    refine ⟨cutoff j, hjN.trans (cutoff_large j), ?_⟩
    exact (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right (by exact_mod_cast prime_count_bound j)
        (log_nonneg (by exact_mod_cast (Nat.one_le_pow _ 2 (by decide)) :
          (1 : ℝ) ≤ cutoff j))) hx.le).trans_lt ((exponent_spec j).2.2.1.trans hj)
  · refine ⟨log 2 / 4, by positivity, fun N => ⟨8 * cutoff N, ?_, ?_⟩⟩
    · exact (cutoff_large N).trans (by omega)
    · have hx : (0 : ℝ) < (cutoff N : ℝ) := by
        change 0 < ((2^exponent N : ℕ) : ℝ)
        positivity
      unfold normalized
      push_cast
      rw [le_div_iff₀ (by positivity)]
      have hb := (exponent_spec N).2.2.2.1
      have hl : 0 ≤ log (8 * (cutoff N : ℝ)) := by
        apply log_nonneg
        have h1 : (1 : ℝ) ≤ cutoff N := by exact_mod_cast (Nat.one_le_pow _ 2 (by decide))
        linarith
      have hc : ((selected N).card : ℝ) ≤ (count primes (8 * cutoff N) : ℝ) := by
        exact_mod_cast prime_count_large N
      have hbound := mul_le_mul_of_nonneg_right hc hl
      linarith
  · intro ε hε N
    have hlog2 : 0 < log (2 : ℝ) := log_pos (by norm_num)
    have hδ : 0 < ε * log 2 / 2 := by positivity
    have hh := (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : 0 ≤ (1/2 : ℝ))
      (by norm_num : (1/2 : ℝ) < 1)).eventually (Iio_mem_nhds hδ)
    obtain ⟨j, hjN, hj⟩ := ((eventually_ge_atTop N).and hh).exists
    have hx2 : (2 : ℝ) ≤ cutoff j := by
      have hp := Nat.pow_le_pow_right (by decide : 0 < (2 : ℕ)) (exponent_spec j).2.1
      exact_mod_cast (show (2 : ℕ) ≤ cutoff j from hp)
    have hx : 0 < (cutoff j : ℝ) := by linarith
    have hlogx : 0 < log (cutoff j : ℝ) := log_pos (by linarith)
    have hbiglog : log (8 * (cutoff j : ℝ)) ≤ 4 * log (cutoff j : ℝ) := by
      have h8 : log (8 : ℝ) = 3 * log 2 := by
        rw [show (8 : ℝ) = 2 ^ (3 : ℕ) by norm_num, log_pow]
        norm_num
      rw [log_mul (by norm_num) hx.ne', h8]
      linarith [log_le_log (by norm_num : 0 < (2 : ℝ)) hx2]
    have hl : 0 ≤ log (8 * (cutoff j : ℝ)) := log_nonneg (by linarith)
    have hc : ((selected j).card : ℝ) ≤ (count primes (8 * cutoff j) : ℝ) := by
      exact_mod_cast prime_count_large j
    have hb := (exponent_spec j).2.2.2.1.trans (mul_le_mul_of_nonneg_right hc hl)
    have hbound : log 2 / 2 * (cutoff j : ℝ) ≤
        (count primes (8 * cutoff j) : ℝ) * log (cutoff j : ℝ) := by
      linarith [mul_le_mul_of_nonneg_left hbiglog
        (show (0 : ℝ) ≤ count primes (8 * cutoff j) by positivity)]
    have hsmall : (count primes (cutoff j) : ℝ) ≤
        ((exponent j + 1 : ℕ) : ℝ)^(stage j).2.card := by
      exact_mod_cast prime_count_bound j
    have hs := (div_lt_iff₀ hx).mp ((div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right hsmall hlogx.le) hx.le).trans_lt (exponent_spec j).2.2.1)
    have hpos : (0 : ℝ) < count primes (8 * cutoff j) :=
      pos_of_mul_pos_left ((mul_pos (by positivity : 0 < log 2 / 2) hx).trans_le hbound) hlogx.le
    refine ⟨cutoff j, hjN.trans (cutoff_large j), (div_lt_iff₀ hpos).mpr ?_⟩
    refine lt_of_mul_lt_mul_right ?_ hlogx.le
    calc
      (count primes (cutoff j) : ℝ) * log (cutoff j : ℝ)
          < epsilon j * (cutoff j : ℝ) := hs
      _ < (ε * log 2 / 2) * (cutoff j : ℝ) := mul_lt_mul_of_pos_right hj hx
      _ = ε * (log 2 / 2 * (cutoff j : ℝ)) := by ring
      _ ≤ ε * ((count primes (8 * cutoff j) : ℝ) * log (cutoff j : ℝ)) :=
        mul_le_mul_of_nonneg_left hbound hε.le
      _ = ε * (count primes (8 * cutoff j) : ℝ) * log (cutoff j : ℝ) := by ring
