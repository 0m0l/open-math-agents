import OMAReductions.R_oeis_a005385_R1_H2_R1_H2_R1_H1_R1
import Mathlib

open Finset ArithmeticFunction

namespace Cert5385

-- Factor off the smallest prime. When a prime repeats, the Möbius
-- factor vanishes, so we no longer need the totient.
def stats : ℕ → ℕ → ℤ × ℕ
  | 0, _ => (1, 1)
  | fuel + 1, d =>
    if d = 1 then (1, 1) else
    let p := d.minFac
    let q := d / p
    if p ∣ q then (0, 0) else
    let u := stats fuel q
    (-u.1, (p-1)*u.2)

-- We measure in multiples of log 2 / 10000.  If e = floor(log₂(d⁸)),
-- then e ≤ 8 log₂ d < e+1.  Choose the endpoint according to the
-- Möbius sign, and round each quotient towards positive infinity.
def weight (d : ℕ) : ℤ :=
  if d.Coprime 6 then
    let u := stats d d
    let e := (d ^ 8).log2
    if u.1 = 0 then 0
    else if u.1 = 1 then ↑(10000 * (e+1) / (8*u.2) + 1)
    else -↑(10000 * e / (8*u.2))
  else 0

def total : ℕ → ℤ
  | 0 => 0
  | n+1 => total n + weight (n+1)

lemma stats_spec (fuel d : ℕ) (hd : 0 < d) (hle : d ≤ fuel) :
    (stats fuel d).1 = moebius d ∧
    ((stats fuel d).1 ≠ 0 → (stats fuel d).2 = d.totient) := by
  induction fuel generalizing d with
  | zero => omega
  | succ k ih =>
    by_cases h : d = 1
    · subst d
      simp [stats, Nat.totient_one]
    let p := d.minFac
    let q := d / p
    have hp : p.Prime := Nat.minFac_prime h
    have heq : p*q = d := Nat.mul_div_cancel' (Nat.minFac_dvd d)
    have hq : 0 < q := Nat.div_pos (Nat.le_of_dvd hd (Nat.minFac_dvd d)) hp.pos
    have lt : q < d := Nat.div_lt_self hd hp.one_lt
    rw [stats, if_neg h]
    dsimp only
    by_cases hm : p ∣ q
    · have hns : ¬Squarefree d := by
        intro hs
        exact Nat.squarefree_iff_prime_squarefree.mp hs p hp
          (heq ▸ mul_dvd_mul_left p hm)
      rw [if_pos hm, moebius_eq_zero_of_not_squarefree hns]
      simp
    · have hc : p.Coprime q := hp.coprime_iff_not_dvd.mpr hm
      obtain ⟨hu,hv⟩ := ih q hq (by omega)
      have hul : moebius d = -moebius q := by
        calc
          _ = moebius (p*q) := congrArg _ heq.symm
          _ = _ := by
            rw [isMultiplicative_moebius.map_mul_of_coprime hc,
              moebius_apply_prime hp, neg_one_mul]
      rw [if_neg hm, hul]
      dsimp only
      refine ⟨congrArg Neg.neg hu, fun hn => ?_⟩
      change (p-1)*(stats k q).2 = d.totient
      rw [hv (neg_ne_zero.mp hn), ← Nat.totient_prime hp, ← Nat.totient_mul hc, heq]

-- Apply the elementary lower bound at 3/2 and 4/3.
lemma log_two_lb : (7:ℝ) / 12 ≤ Real.log 2 := by
  have ha := Real.one_sub_inv_le_log_of_pos (by norm_num : (0:ℝ) < 3/2)
  have hb := Real.one_sub_inv_le_log_of_pos (by norm_num : (0:ℝ) < 4/3)
  have hc := Real.log_mul (by norm_num : (3:ℝ)/2 ≠ 0) (by norm_num : (4:ℝ)/3 ≠ 0)
  rw [show (3:ℝ)/2*(4/3) = 2 by norm_num] at hc
  norm_num at ha hb
  linarith

lemma dyadic (d : ℕ) (hd : 0 < d) :
    let e := (d ^ 8).log2
    (e : ℝ) * Real.log 2 ≤ 8 * Real.log d ∧
    8 * Real.log d ≤ ((e : ℝ)+1) * Real.log 2 := by
  let e := (d ^ 8).log2
  obtain ⟨hl,hu⟩ := (Nat.log2_eq_iff (by positivity : d ^ 8 ≠ 0)).mp (rfl : _ = e)
  have lo : (2:ℝ)^e ≤ (d:ℝ)^8 := by exact_mod_cast hl
  have hi : (d:ℝ)^8 ≤ (2:ℝ)^(e+1) := by exact_mod_cast hu.le
  have a := Real.log_le_log (by positivity) lo
  have b := Real.log_le_log (by positivity) hi
  rw [Real.log_pow, Real.log_pow] at a b
  push_cast at a b
  exact ⟨a,b⟩

lemma term (d : ℕ) (hd : 0 < d) :
    10000 * (if d.Coprime 6 then (moebius d : ℝ) * Real.log d / d.totient else 0)
      ≤ (weight d : ℝ) * Real.log 2 := by
  by_cases hc : d.Coprime 6
  · have hs := stats_spec d d hd le_rfl
    unfold weight
    rw [if_pos hc, if_pos hc]
    dsimp only
    rw [hs.1]
    have h2 : (0:ℝ) ≤ Real.log 2 := by linarith [log_two_lb]
    have hp : (0:ℝ) < d.totient := by exact_mod_cast Nat.totient_pos.mpr hd
    let e := (d ^ 8).log2
    have hb := dyadic d hd
    rcases moebius_eq_or d with hz | hz | hz
    · simp [hz]
    · have hφ := hs.2 (by rw [hs.1, hz]; decide)
      rw [hφ, hz]
      simp only [one_ne_zero, if_false, if_true, Int.cast_one, one_mul, Int.cast_natCast]
      let w := 10000 * (e+1) / (8*d.totient) + 1
      have hw : 10000 * (e+1) ≤ w * (8*d.totient) := by
        by_contra! h
        have hp8 : 0 < 8*d.totient := Nat.mul_pos (by decide) (Nat.totient_pos.mpr hd)
        have hle := (Nat.le_div_iff_mul_le hp8).mpr h.le
        exact (Nat.not_succ_le_self _) hle
      have hw' : (10000:ℝ) * ((e:ℝ)+1) ≤ (w:ℝ) * (8*d.totient) := by exact_mod_cast hw
      change 10000 * (Real.log d / d.totient) ≤ (w:ℝ) * Real.log 2
      rw [← mul_div_assoc, div_le_iff₀ hp]
      linarith only [mul_le_mul_of_nonneg_right hw' h2, hb.2]
    · have hφ := hs.2 (by rw [hs.1, hz]; decide)
      rw [hφ, hz]
      norm_num only [show (-1:ℤ) ≠ 0 by decide, show (-1:ℤ) ≠ 1 by decide, if_false,
        Int.cast_neg, Int.cast_natCast, Int.cast_one, neg_one_mul]
      let w := 10000 * e / (8*d.totient)
      have hw : (w:ℝ) * (8*d.totient) ≤ 10000 * (e:ℝ) := by
        exact_mod_cast (Nat.div_mul_le_self (10000*e) (8*d.totient))
      change 10000 * (-Real.log d / d.totient) ≤ -(w:ℝ) * Real.log 2
      rw [← mul_div_assoc, div_le_iff₀ hp]
      linarith only [mul_le_mul_of_nonneg_right hw h2, hb.1]
  · simp [hc, weight]

lemma totals (n : ℕ) : total n = ∑ d ∈ Icc 1 n, weight d := by
  have eq (k : ℕ) : Icc 1 k = Ico 1 (k+1) := by
    ext x; simp
  induction n with
  | zero => simp [total]
  | succ n ih =>
    rw [total, ih, eq, eq, sum_Ico_succ_top (by omega : 1 ≤ n+1)]

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
theorem cert : total 1625 = -35682 := by decide +kernel

theorem done :
    (∑ d ∈ Icc 1 1625 with d.Coprime 6, (moebius d : ℝ) * Real.log d / Nat.totient d) ≤ -2 := by
  have h := Finset.sum_le_sum (s := Icc 1 1625)
    (fun d hd => term d (Finset.mem_Icc.mp hd).1)
  rw [← Finset.mul_sum, ← Finset.sum_mul, ← Int.cast_sum, ← totals, cert] at h
  rw [Finset.sum_filter]
  norm_num at h
  linarith [log_two_lb]

end Cert5385

theorem OMA.solution : OMA.R_oeis_a005385_R1_H2_R1_H2_R1_H1_R1.H1 := by
  intro D _ he
  subst D
  exact Cert5385.done
