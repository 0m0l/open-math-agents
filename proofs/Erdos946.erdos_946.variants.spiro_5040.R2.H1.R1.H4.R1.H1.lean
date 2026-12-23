import OMAReductions.R_Erdos946_erdos_946_variants_spiro_5040_R2_H1_R1_H4_R1
import Mathlib
section
namespace BoundedGaps.Maynard
open scoped BigOperators
noncomputable section
lemma zbp0
  {m : ℕ} (hm : 0 < m) :
  (1 : ℝ) / (m : ℝ) ^ 2 ≤
   2 * ((1 : ℝ) / m - 1 / (m + 1)) := by
 have hmR : (0 : ℝ) < m := by exact_mod_cast hm
 have hmOneR : (1 : ℝ) ≤ m := by
  exact_mod_cast (Nat.one_le_iff_ne_zero.mpr hm.ne')
 have hm1R : (0 : ℝ) < m + 1 := by positivity
 field_simp [ne_of_gt hmR, ne_of_gt hm1R]
 ring_nf
 nlinarith
lemma zbq0
  {D Q : ℕ} (hD : 0 < D) (hDQ : D ≤ Q) :
  (∑ m ∈ Finset.Ico D Q, (1 : ℝ) / (m : ℝ) ^ 2) ≤
   2 / (D : ℝ) := by
 calc
  (∑ m ∈ Finset.Ico D Q, (1 : ℝ) / (m : ℝ) ^ 2) ≤
    ∑ m ∈ Finset.Ico D Q,
     2 * ((1 : ℝ) / m - 1 / (m + 1)) := by
   apply Finset.sum_le_sum
   intro m hm
   exact zbp0
    (lt_of_lt_of_le hD (Finset.mem_Ico.mp hm).1)
  _ = 2 * ((1 : ℝ) / D - 1 / Q) := by
   rw [← Finset.mul_sum]
   have htel := Finset.sum_Ico_sub (fun m : ℕ => -((1 : ℝ) / m)) hDQ
   simpa only [neg_sub_neg, Nat.cast_add, Nat.cast_one] using
    congrArg (fun x : ℝ => 2 * x) htel
  _ ≤ 2 / (D : ℝ) := by
   have hQnonneg : (0 : ℝ) ≤ 1 / Q := by positivity
   have hle : 2 * ((1 : ℝ) / D - 1 / Q) ≤ 2 * (1 / D) :=
    mul_le_mul_of_nonneg_left (sub_le_self _ hQnonneg) (by norm_num)
   calc
    2 * ((1 : ℝ) / D - 1 / Q) ≤ 2 * (1 / D) := hle
    _ = 2 / (D : ℝ) := by ring
end
end BoundedGaps.Maynard
end
section
namespace BoundedGaps.Maynard
open scoped ArithmeticFunction.Moebius BigOperators
private lemma divisors_gcd_eq_filter_m1
  {n r : ℕ} (hn : 0 < n) (hr : 0 < r) :
  (n.gcd r).divisors = r.divisors.filter (fun a ↦ a ∣ n) := by
 ext a
 have hgcd : 0 < n.gcd r := Nat.gcd_pos_of_pos_left r hn
 simp only [Finset.mem_filter, Nat.mem_divisors]
 constructor
 ·rintro ⟨ha, _⟩
  exact ⟨⟨ha.trans (Nat.gcd_dvd_right n r), hr.ne'⟩,
   ha.trans (Nat.gcd_dvd_left n r)⟩
 ·rintro ⟨⟨har, _⟩, han⟩
  exact ⟨Nat.dvd_gcd han har, hgcd.ne'⟩
end BoundedGaps.Maynard
end
section
noncomputable section
open Complex Set
namespace BoundedGaps.Maynard
structure zdk0 where
 modulus : ℕ
 modulus_gt_one : 1 < modulus
 character : DirichletCharacter ℂ modulus
 isPrimitive : character.IsPrimitive
 ne_one : character ≠ 1
 sq_eq_one : character ^ 2 = 1
end BoundedGaps.Maynard
end
end
section
namespace BoundedGaps.Maynard
open scoped BigOperators
private lemma sum_moebius_divisors_gcd_m3
  {m P : ℕ} :
  (∑ d ∈ (m.gcd P).divisors,
   ((ArithmeticFunction.moebius d : ℤ) : ℝ)) =
   if Nat.Coprime m P then 1 else 0 := by
 have hInteger :
   (∑ d ∈ (m.gcd P).divisors, ArithmeticFunction.moebius d) =
    if Nat.Coprime m P then (1 : ℤ) else 0 := by
  calc
   (∑ d ∈ (m.gcd P).divisors, ArithmeticFunction.moebius d) =
     (ArithmeticFunction.moebius * ArithmeticFunction.zeta) (m.gcd P) := by
    rw [ArithmeticFunction.coe_mul_zeta_apply]
   _ = (1 : ArithmeticFunction ℤ) (m.gcd P) := by
    rw [ArithmeticFunction.moebius_mul_coe_zeta]
   _ = if Nat.Coprime m P then 1 else 0 := by
    by_cases hCoprime : Nat.Coprime m P <;> simp [hCoprime]
 exact_mod_cast hInteger
end BoundedGaps.Maynard
end
section
noncomputable section
namespace BoundedGaps.Maynard
open Finset Nat Real ArithmeticFunction
noncomputable def zq0 (n : ℕ) : ℝ :=
 ∑ d ∈ Ioc 0 n, ArithmeticFunction.vonMangoldt d / (d : ℝ)
noncomputable def zf0 (n : ℕ) : ℝ :=
 ∑ p ∈ Nat.primesLE n, Real.log p / (p : ℝ)
private noncomputable def zt0 (n : ℕ) : ℝ :=
 (∑ d ∈ Ioc 0 n,
  ArithmeticFunction.vonMangoldt d * (n / d : ℕ)) / (n : ℝ)
private noncomputable def zw0 (n : ℕ) : ℝ :=
 ∑ d ∈ Ioc 0 n,
  (if d.Prime then 0 else ArithmeticFunction.vonMangoldt d) / (d : ℝ)
lemma zZ0 (n : ℕ) :
  (∑ m ∈ Ioc 0 n, Real.log m) = Real.log n ! := by
 induction n with
 | zero => simp
 | succ n ih =>
   rw [sum_Ioc_succ_top (Nat.zero_le n), ih, Nat.factorial_succ,
    Nat.cast_mul, Real.log_mul]
   ·ring
   ·exact_mod_cast Nat.succ_ne_zero n
   ·exact_mod_cast Nat.factorial_ne_zero n
lemma zba0 (n : ℕ) :
  (∑ m ∈ Ioc 0 n, Real.log m) =
   ∑ d ∈ Ioc 0 n,
    ArithmeticFunction.vonMangoldt d * (n / d : ℕ) := by
 calc
  (∑ m ∈ Ioc 0 n, Real.log m) =
    ∑ m ∈ Ioc 0 n,
     (ArithmeticFunction.vonMangoldt * ArithmeticFunction.zeta) m := by
   apply sum_congr rfl
   intro m hm
   rw [ArithmeticFunction.vonMangoldt_mul_zeta]
   rfl
  _ = _ := ArithmeticFunction.sum_Ioc_mul_zeta_eq_sum
   ArithmeticFunction.vonMangoldt n
private lemma zbr0 {n : ℕ} (hn : 0 < n) :
  zt0 n ≤ zq0 n := by
 unfold zt0 zq0
 rw [Finset.sum_div]
 apply Finset.sum_le_sum
 intro d hd
 have hdPos : 0 < d := (Finset.mem_Ioc.mp hd).1
 have hfloor : ((n / d : ℕ) : ℝ) / n ≤ 1 / (d : ℝ) := by
  rw [div_le_div_iff₀ (by exact_mod_cast hn) (by exact_mod_cast hdPos)]
  norm_cast
  simpa only [one_mul] using Nat.div_mul_le_self n d
 calc
  ArithmeticFunction.vonMangoldt d * (n / d : ℕ) / (n : ℝ) =
    ArithmeticFunction.vonMangoldt d * (((n / d : ℕ) : ℝ) / n) := by
   ring
  _ ≤ ArithmeticFunction.vonMangoldt d * (1 / (d : ℝ)) :=
   mul_le_mul_of_nonneg_left hfloor ArithmeticFunction.vonMangoldt_nonneg
  _ = ArithmeticFunction.vonMangoldt d / (d : ℝ) := by ring
private lemma zbs0 {n : ℕ} (hn : 0 < n) :
  zq0 n ≤ zt0 n + Chebyshev.psi n / n := by
 unfold zq0 zt0
 calc
  (∑ d ∈ Ioc 0 n, ArithmeticFunction.vonMangoldt d / (d : ℝ)) ≤
    ∑ d ∈ Ioc 0 n,
     (ArithmeticFunction.vonMangoldt d * (n / d : ℕ) / (n : ℝ) +
      ArithmeticFunction.vonMangoldt d / (n : ℝ)) := by
   apply Finset.sum_le_sum
   intro d hd
   have hdPos : 0 < d := (Finset.mem_Ioc.mp hd).1
   have hmod := Nat.mod_lt n hdPos
   have hdecomp := Nat.div_add_mod n d
   have hnd : n ≤ (n / d + 1) * d := by
    calc
     n = d * (n / d) + n % d := hdecomp.symm
     _ ≤ d * (n / d) + d := Nat.add_le_add_left hmod.le _
     _ = (n / d + 1) * d := by
      rw [Nat.add_mul, one_mul, Nat.mul_comm (n / d) d]
   have hfloor : (1 : ℝ) / d ≤
     ((n / d : ℕ) : ℝ) / n + 1 / n := by
    calc
     (1 : ℝ) / d ≤ ((n / d + 1 : ℕ) : ℝ) / n := by
      rw [div_le_div_iff₀ (by exact_mod_cast hdPos) (by exact_mod_cast hn)]
      norm_cast
      simpa only [one_mul] using hnd
     _ = ((n / d : ℕ) : ℝ) / n + 1 / n := by
      push_cast
      ring
   calc
    ArithmeticFunction.vonMangoldt d / (d : ℝ) =
      ArithmeticFunction.vonMangoldt d * (1 / (d : ℝ)) := by ring
    _ ≤ ArithmeticFunction.vonMangoldt d *
      (((n / d : ℕ) : ℝ) / n + 1 / n) :=
     mul_le_mul_of_nonneg_left hfloor ArithmeticFunction.vonMangoldt_nonneg
    _ = ArithmeticFunction.vonMangoldt d * (n / d : ℕ) / (n : ℝ) +
      ArithmeticFunction.vonMangoldt d / (n : ℝ) := by ring
  _ = (∑ d ∈ Ioc 0 n,
     ArithmeticFunction.vonMangoldt d * (n / d : ℕ)) / (n : ℝ) +
    Chebyshev.psi n / n := by
   rw [Finset.sum_add_distrib, ← Finset.sum_div, ← Finset.sum_div]
   congr 2
   simp [Chebyshev.psi]
private lemma zbt0 {n : ℕ} (hn : 0 < n) :
  Real.log n - 1 ≤ zt0 n := by
 have hsum := zba0 n
 have hfactorial := zZ0 n
 have hstirling := Stirling.le_log_factorial_stirling hn.ne'
 have hlogn : 0 ≤ Real.log n := Real.log_natCast_nonneg n
 have hlog2pi : 0 ≤ Real.log (2 * Real.pi) := by
  apply Real.log_nonneg
  nlinarith [Real.pi_gt_three]
 have hbasic : (n : ℝ) * Real.log n - n ≤ Real.log n ! := by
  linarith
 unfold zt0
 rw [← hsum, hfactorial]
 apply (le_div_iff₀ (by exact_mod_cast hn)).2
 nlinarith
private lemma zbu0 {n : ℕ} (hn : 0 < n) :
  zt0 n ≤ Real.log n := by
 have hsum := zba0 n
 have hfactorial := zZ0 n
 have hfacReal : (n ! : ℝ) ≤ (n : ℝ) ^ n := by
  exact_mod_cast Nat.factorial_le_pow n
 have hlogFac : Real.log (n ! : ℝ) ≤ Real.log ((n : ℝ) ^ n) := by
  exact Real.strictMonoOn_log.monotoneOn
   (by simp only [Set.mem_Ioi]; positivity)
   (by simp only [Set.mem_Ioi]; positivity) hfacReal
 rw [Real.log_pow] at hlogFac
 unfold zt0
 rw [← hsum, hfactorial]
 apply (div_le_iff₀ (by exact_mod_cast hn)).2
 nlinarith
lemma zbv0 (n : ℕ) :
  |zq0 n - Real.log n| ≤ Real.log 4 + 4 := by
 rcases n.eq_zero_or_pos with rfl | hn
 ·have hC : (0 : ℝ) ≤ Real.log 4 + 4 := by
   have hlog4 : (0 : ℝ) ≤ Real.log (4 : ℝ) :=
    Real.log_nonneg (by norm_num)
   linarith
  simpa [zq0] using hC
 have hlowerFloor := zbt0 hn
 have hupperFloor := zbu0 hn
 have hfloorLe := zbr0 hn
 have hharmonicUpper := zbs0 hn
 have hpsi := Chebyshev.psi_le_const_mul_self
  (show (0 : ℝ) ≤ n by positivity)
 have hpsiDiv : Chebyshev.psi n / n ≤ Real.log 4 + 4 := by
  apply (div_le_iff₀ (by exact_mod_cast hn)).2
  simpa [mul_comm] using hpsi
 rw [abs_le]
 constructor
 ·have hC : (1 : ℝ) ≤ Real.log 4 + 4 := by
   have hlog4 : (0 : ℝ) ≤ Real.log (4 : ℝ) :=
    Real.log_nonneg (by norm_num)
   linarith
  linarith
 ·linarith
private lemma zbw0 (n : ℕ) :
  zq0 n =
   zf0 n + zw0 n := by
 classical
 unfold zq0 zf0
  zw0
 calc
  (∑ d ∈ Ioc 0 n, ArithmeticFunction.vonMangoldt d / (d : ℝ)) =
    ∑ d ∈ Ioc 0 n,
     ((if d.Prime then ArithmeticFunction.vonMangoldt d else 0) / (d : ℝ) +
      (if d.Prime then 0 else ArithmeticFunction.vonMangoldt d) / (d : ℝ)) := by
   apply Finset.sum_congr rfl
   intro d hd
   by_cases hp : d.Prime <;> simp [hp]
  _ = (∑ d ∈ Ioc 0 n,
     (if d.Prime then ArithmeticFunction.vonMangoldt d else 0) / (d : ℝ)) +
    ∑ d ∈ Ioc 0 n,
     (if d.Prime then 0 else ArithmeticFunction.vonMangoldt d) / (d : ℝ) := by
   rw [Finset.sum_add_distrib]
  _ = _ := by
   congr 1
   calc
    (∑ d ∈ Ioc 0 n,
      (if d.Prime then ArithmeticFunction.vonMangoldt d else 0) / (d : ℝ)) =
      ∑ p ∈ (Ioc 0 n).filter Nat.Prime,
       ArithmeticFunction.vonMangoldt p / (p : ℝ) := by
     simp only [ite_div, zero_div, Finset.sum_filter]
    _ = ∑ p ∈ Nat.primesLE n,
       ArithmeticFunction.vonMangoldt p / (p : ℝ) := by
     apply Finset.sum_congr
     ·rw [Nat.primesLE_eq_filter_Icc_one]
      ext p
      simp only [Finset.mem_filter, Finset.mem_Ioc, Finset.mem_Icc]
      constructor
      ·rintro ⟨⟨hp, hpn⟩, hprime⟩
       exact ⟨⟨Nat.succ_le_iff.mpr hp, hpn⟩, hprime⟩
      ·rintro ⟨⟨hp, hpn⟩, hprime⟩
       exact ⟨⟨Nat.succ_le_iff.mp hp, hpn⟩, hprime⟩
     ·intro p hp
      rfl
    _ = ∑ p ∈ Nat.primesLE n, Real.log p / (p : ℝ) := by
     apply Finset.sum_congr rfl
     intro p hp
     rw [ArithmeticFunction.vonMangoldt_apply_prime
      (Nat.prime_of_mem_primesLE hp)]
private lemma zbx0 :
  Summable fun n : ℕ =>
   (if n.Prime then 0 else ArithmeticFunction.vonMangoldt n) / (n : ℝ) := by
 let : Subsingleton (ZMod 1) := ZMod.subsingleton_iff.mpr rfl
 have hcast : ∀ n : ℕ, (n : ZMod 1) = 0 :=
  fun n => Subsingleton.elim _ _
 simpa [ArithmeticFunction.vonMangoldt.residueClass, hcast] using
  (ArithmeticFunction.vonMangoldt.summable_residueClass_non_primes_div
   (0 : ZMod 1))
lemma zN0 :
  ∃ C : ℝ, ∀ n : ℕ,
   |zf0 n - Real.log n| ≤ C := by
 let f : ℕ → ℝ := fun d =>
  (if d.Prime then 0 else ArithmeticFunction.vonMangoldt d) / (d : ℝ)
 refine ⟨Real.log 4 + 4 + ∑' d : ℕ, f d, fun n => ?_⟩
 have hfNonneg (d : ℕ) : 0 ≤ f d := by
  unfold f
  split_ifs <;> positivity
 have hfSummable : Summable f := zbx0
 have hnonprimeNonneg : 0 ≤ zw0 n := by
  change 0 ≤ ∑ d ∈ Ioc 0 n, f d
  exact Finset.sum_nonneg fun d hd => hfNonneg d
 have hnonprimeLe : zw0 n ≤ ∑' d : ℕ, f d := by
  change (∑ d ∈ Ioc 0 n, f d) ≤ ∑' d : ℕ, f d
  exact hfSummable.sum_le_tsum (Ioc 0 n) fun d hd => hfNonneg d
 have hsplit := zbw0 n
 have heq : zf0 n - Real.log n =
   (zq0 n - Real.log n) -
    zw0 n := by
  rw [hsplit]
  ring
 rw [heq]
 calc
  |(zq0 n - Real.log n) -
    zw0 n| ≤
    |zq0 n - Real.log n| +
     |zw0 n| := abs_sub _ _
  _ ≤ (Real.log 4 + 4) + (∑' d : ℕ, f d) := by
   apply add_le_add (zbv0 n)
   rwa [abs_of_nonneg hnonprimeNonneg]
end BoundedGaps.Maynard
end
end
section
noncomputable section
namespace BoundedGaps.Maynard
open Finset Nat Real
noncomputable def zI0 (w z : ℕ) : ℝ :=
 ∑ p ∈ Nat.primesLE z \ Nat.primesLE (w - 1),
  Real.log p / (p : ℝ)
lemma zby0
  {w z : ℕ} (hwz : w ≤ z) :
  zI0 w z =
   zf0 z - zf0 (w - 1) := by
 unfold zI0 zf0
 apply Finset.sum_sdiff_eq_sub
 exact Nat.primesLE_mono ((Nat.sub_le w 1).trans hwz)
lemma zbz0 {w : ℕ} (hw : 2 ≤ w) :
  0 ≤ Real.log (w : ℝ) - Real.log (w - 1 : ℕ) ∧
   Real.log (w : ℝ) - Real.log (w - 1 : ℕ) ≤ Real.log 2 := by
 have hpredPos : (0 : ℝ) < (w - 1 : ℕ) := by
  exact_mod_cast (show 0 < w - 1 by omega)
 have hwPos : (0 : ℝ) < w := by positivity
 have hpredLe : w - 1 ≤ w := Nat.sub_le w 1
 have hwLe : w ≤ 2 * (w - 1) := by omega
 constructor
 ·exact sub_nonneg.mpr <| Real.strictMonoOn_log.monotoneOn
   (by simp only [Set.mem_Ioi]; exact hpredPos)
   (by simp only [Set.mem_Ioi]; exact hwPos)
   (by exact_mod_cast hpredLe)
 ·have hratioLe : (w : ℝ) / (w - 1 : ℕ) ≤ 2 := by
   apply (div_le_iff₀ hpredPos).2
   exact_mod_cast hwLe
  have hratioPos : (0 : ℝ) < (w : ℝ) / (w - 1 : ℕ) :=
   div_pos hwPos hpredPos
  have hlogLe : Real.log ((w : ℝ) / (w - 1 : ℕ)) ≤ Real.log 2 :=
   Real.strictMonoOn_log.monotoneOn
    (by simp only [Set.mem_Ioi]; exact hratioPos)
    (by simp only [Set.mem_Ioi]; norm_num)
    hratioLe
  rw [Real.log_div hwPos.ne' hpredPos.ne'] at hlogLe
  exact hlogLe
lemma zbA0 :
  ∃ C : ℝ, ∀ {w z : ℕ}, 2 ≤ w → w ≤ z →
   |zI0 w z -
    Real.log ((z : ℝ) / (w : ℝ))| ≤ C := by
 obtain ⟨C, hC⟩ := zN0
 refine ⟨2 * C + Real.log 2, fun {w z} hw hwz => ?_⟩
 have hzPos : (0 : ℝ) < z := by
  exact_mod_cast (show 0 < z by omega)
 have hwPos : (0 : ℝ) < w := by positivity
 have hpredPos : (0 : ℝ) < (w - 1 : ℕ) := by
  exact_mod_cast (show 0 < w - 1 by omega)
 have hinterval := zby0 hwz
 have hadj := zbz0 hw
 have hEz := hC z
 have hEw := hC (w - 1)
 rw [hinterval, Real.log_div hzPos.ne' hwPos.ne']
 have heq :
   (zf0 z - zf0 (w - 1)) -
     (Real.log (z : ℝ) - Real.log (w : ℝ)) =
    (zf0 z - Real.log z) -
     (zf0 (w - 1) - Real.log (w - 1 : ℕ)) +
      (Real.log (w : ℝ) - Real.log (w - 1 : ℕ)) := by
  ring
 rw [heq]
 calc
  |(zf0 z - Real.log z) -
    (zf0 (w - 1) - Real.log (w - 1 : ℕ)) +
     (Real.log (w : ℝ) - Real.log (w - 1 : ℕ))| ≤
    |zf0 z - Real.log z| +
     |zf0 (w - 1) - Real.log (w - 1 : ℕ)| +
      |Real.log (w : ℝ) - Real.log (w - 1 : ℕ)| := by
   exact (abs_add_le _ _).trans (add_le_add (abs_sub _ _) le_rfl)
  _ ≤ C + C + Real.log 2 := by
   rw [abs_of_nonneg hadj.1]
   linarith
  _ = 2 * C + Real.log 2 := by ring
end BoundedGaps.Maynard
end
end
section
noncomputable section
namespace BoundedGaps.Maynard
open Finset Nat Real
noncomputable def zz0
  (D w z : ℕ) : ℝ :=
 ∑ p ∈ Nat.primesLE z \ Nat.primesLE (w - 1),
  if p ∣ primorial D then 0 else Real.log p / (p : ℝ)
private noncomputable def zA0
  (D w z : ℕ) : ℝ :=
 ∑ p ∈ Nat.primesLE z \ Nat.primesLE (w - 1),
  if p ∣ primorial D then Real.log p / (p : ℝ) else 0
private lemma zbB0
  (D w z : ℕ) :
  zI0 w z =
   zz0 D w z +
    zA0 D w z := by
 classical
 unfold zI0 zz0
  zA0
 rw [← Finset.sum_add_distrib]
 apply Finset.sum_congr rfl
 intro p hp
 by_cases hdvd : p ∣ primorial D <;> simp [hdvd]
private lemma zbC0 (D w z : ℕ) :
  0 ≤ zA0 D w z := by
 unfold zA0
 apply Finset.sum_nonneg
 intro p hp
 split_ifs
 ·positivity
 ·rfl
private lemma zbD0 (D w z : ℕ) :
  zA0 D w z ≤ zf0 D := by
 classical
 unfold zA0 zf0
 rw [← Finset.sum_filter]
 apply Finset.sum_le_sum_of_subset_of_nonneg
 ·intro p hp
  simp only [Finset.mem_filter, Finset.mem_sdiff] at hp
  have hpPrime := Nat.prime_of_mem_primesLE hp.1.1
  exact Nat.mem_primesLE.mpr
   ⟨hpPrime.dvd_primorial_iff.mp hp.2, hpPrime⟩
 ·intro p hpD hpNot
  positivity
lemma zbE0 :
  ∃ K : ℝ, 0 < K ∧ ∀ {D w z : ℕ}, 2 ≤ w → w ≤ z →
   -(K + Real.log D) ≤
     zz0 D w z -
      Real.log ((z : ℝ) / (w : ℝ)) ∧
   zz0 D w z -
     Real.log ((z : ℝ) / (w : ℝ)) ≤ K := by
 obtain ⟨Cint, hCint⟩ :=
  zbA0
 obtain ⟨Cinit, hCinit⟩ :=
  zN0
 let K := |Cint| + |Cinit| + 1
 refine ⟨K, by unfold K; positivity, fun {D w z} hw hwz => ?_⟩
 have hdecomp := zbB0 D w z
 have hexcludedNonneg := zbC0 D w z
 have hexcludedLe := zbD0 D w z
 have hinterval := abs_le.mp (hCint hw hwz)
 have hinit := abs_le.mp (hCinit D)
 have hCintLe : Cint ≤ |Cint| := le_abs_self Cint
 have hCinitLe : Cinit ≤ |Cinit| := le_abs_self Cinit
 have hlogD : 0 ≤ Real.log D := Real.log_natCast_nonneg D
 constructor
 ·rw [hdecomp] at hinterval
  unfold K
  linarith
 ·rw [hdecomp] at hinterval
  unfold K
  linarith
end BoundedGaps.Maynard
end
end
section
noncomputable section
namespace BoundedGaps.Maynard
open Finset Nat Real
noncomputable def zg0 (P : ℕ) : ℝ :=
 ∑ p ∈ P.primeFactors, Real.log p / (p : ℝ)
noncomputable def zB0
  (D P w z : ℕ) : ℝ :=
 ∑ p ∈ Nat.primesLE z \ Nat.primesLE (w - 1),
  if p ∣ primorial D * P then 0 else Real.log p / (p : ℝ)
private noncomputable def zC0
  (D P w z : ℕ) : ℝ :=
 ∑ p ∈ (Nat.primesLE z \ Nat.primesLE (w - 1)).filter
   (fun p => ¬p ∣ primorial D ∧ p ∣ P),
  Real.log p / (p : ℝ)
private lemma zbF0
  (D P w z : ℕ) :
  zz0 D w z =
   zB0 D P w z +
    zC0 D P w z := by
 classical
 unfold zz0 zB0
  zC0
 rw [Finset.sum_filter]
 rw [← Finset.sum_add_distrib]
 apply Finset.sum_congr rfl
 intro p hp
 have hpPrime : p.Prime :=
  Nat.prime_of_mem_primesLE (Finset.mem_sdiff.mp hp).1
 by_cases hpW : p ∣ primorial D
 ·have hpWP : p ∣ primorial D * P := dvd_mul_of_dvd_left hpW P
  simp [hpW, hpWP]
 ·by_cases hpP : p ∣ P
  ·have hpWP : p ∣ primorial D * P := dvd_mul_of_dvd_right hpP _
   simp [hpW, hpP, hpWP]
  ·have hpWP : ¬p ∣ primorial D * P := by
    simpa [hpPrime.dvd_mul] using not_or_intro hpW hpP
   simp [hpW, hpP, hpWP]
private lemma zbG0
  (D P w z : ℕ) :
  0 ≤ zC0 D P w z := by
 unfold zC0
 apply Finset.sum_nonneg
 intro p hp
 positivity
private lemma zbH0
  {D P w z : ℕ} (hP : 0 < P) :
  zC0 D P w z ≤ zg0 P := by
 classical
 unfold zC0 zg0
 apply Finset.sum_le_sum_of_subset_of_nonneg
 ·intro p hp
  have hpData := Finset.mem_filter.mp hp
  have hpPrime : p.Prime :=
   Nat.prime_of_mem_primesLE (Finset.mem_sdiff.mp hpData.1).1
  exact Nat.mem_primeFactors.mpr ⟨hpPrime, hpData.2.2, hP.ne'⟩
 ·intro p hpP hpNot
  positivity
lemma zbI0 :
  ∃ K : ℝ, 0 < K ∧ ∀ {D P w z : ℕ}, 0 < P → 2 ≤ w → w ≤ z →
   -(K + Real.log D + zg0 P) ≤
     zB0 D P w z -
      Real.log ((z : ℝ) / (w : ℝ)) ∧
   zB0 D P w z -
     Real.log ((z : ℝ) / (w : ℝ)) ≤ K := by
 obtain ⟨K, hK, hbase⟩ := zbE0
 refine ⟨K, hK, fun {D P w z} hP hw hwz => ?_⟩
 have hbounds := hbase (D := D) hw hwz
 have hdecomp :=
  zbF0 D P w z
 have hextraNonneg := zbG0 D P w z
 have hextraLe := zbH0
  (D := D) (w := w) (z := z) hP
 constructor <;> linarith
end BoundedGaps.Maynard
end
end
section
noncomputable section
namespace BoundedGaps.Maynard
open scoped BigOperators
def zc0 (W Q : ℕ) : ℝ := by
 classical
 exact ∑ n ∈ (Finset.Icc 1 Q).filter (Nat.Coprime · W), (1 : ℝ) / n
end BoundedGaps.Maynard
end
end
section
noncomputable section
namespace BoundedGaps.Maynard
open scoped BigOperators
def zD0 (D Q : ℕ) : ℝ :=
 ∑ p ∈ (Finset.Ico (D + 1) Q).filter Nat.Prime,
  (1 : ℝ) / (Nat.totient p : ℝ) ^ 2
lemma zbJ0
  {p : ℕ} (hp : p.Prime) :
  (1 : ℝ) / (Nat.totient p : ℝ) ^ 2 ≤
   4 * ((1 : ℝ) / (p : ℝ) ^ 2) := by
 rw [Nat.totient_prime hp]
 have hpTwo : 2 ≤ p := hp.two_le
 have hpR : (0 : ℝ) < p := by exact_mod_cast hp.pos
 rw [Nat.cast_sub (by omega : 1 ≤ p)]
 have hpTwoR : (2 : ℝ) ≤ p := by exact_mod_cast hpTwo
 have hpSubR : (0 : ℝ) < (p : ℝ) - 1 := by linarith
 have hleft : 0 ≤ (p : ℝ) - 2 := by linarith
 have hright : 0 ≤ 3 * (p : ℝ) - 2 := by linarith
 have haux : 0 ≤ ((p : ℝ) - 2) * (3 * p - 2) :=
  mul_nonneg hleft hright
 norm_num only [Nat.cast_one]
 rw [show 4 * ((1 : ℝ) / (p : ℝ) ^ 2) = 4 / (p : ℝ) ^ 2 by ring]
 apply (div_le_div_iff₀ (sq_pos_of_pos hpSubR) (sq_pos_of_pos hpR)).2
 ring_nf at haux ⊢
 linarith
lemma zbK0
  {D Q : ℕ} (hD : 0 < D) :
  zD0 D Q ≤ 8 / (D : ℝ) := by
 classical
 by_cases hDQ : D + 1 < Q
 ·have hDQle : D + 1 ≤ Q := Nat.le_of_lt hDQ
  calc
   zD0 D Q ≤
     ∑ p ∈ (Finset.Ico (D + 1) Q).filter Nat.Prime,
      4 * ((1 : ℝ) / (p : ℝ) ^ 2) := by
    unfold zD0
    apply Finset.sum_le_sum
    intro p hp
    exact zbJ0
     (Finset.mem_filter.mp hp).2
   _ ≤ ∑ p ∈ Finset.Ico (D + 1) Q,
      4 * ((1 : ℝ) / (p : ℝ) ^ 2) := by
    apply Finset.sum_le_sum_of_subset_of_nonneg
    ·exact Finset.filter_subset _ _
    ·intro p hp hpNot
     positivity
   _ = 4 * (∑ p ∈ Finset.Ico (D + 1) Q,
      (1 : ℝ) / (p : ℝ) ^ 2) := by
    rw [Finset.mul_sum]
   _ ≤ 4 * (2 / ((D : ℝ) + 1)) := by
    gcongr
    simpa only [Nat.succ_eq_add_one, Nat.cast_add, Nat.cast_one] using
     zbq0 (Nat.succ_pos D) hDQle
   _ = 8 / ((D : ℝ) + 1) := by ring
   _ ≤ 8 / (D : ℝ) := by
    have hDR : (0 : ℝ) < D := by exact_mod_cast hD
    have hle : (D : ℝ) ≤ D + 1 := by norm_num
    exact div_le_div_of_nonneg_left (by norm_num) hDR hle
 ·have hempty : Finset.Ico (D + 1) Q = ∅ :=
   Finset.Ico_eq_empty hDQ
  simp [zD0, hempty]
  positivity
end BoundedGaps.Maynard
end
end
section
noncomputable section
namespace BoundedGaps.Maynard
open scoped BigOperators
def za0 (W Q : ℕ) : ℝ := by
 classical
 exact ∑ n ∈ Finset.Icc 1 Q,
  if Squarefree n ∧ Nat.Coprime n W then
   (1 : ℝ) / Nat.totient n
  else 0
lemma zbL0
  {W : ℕ} : Monotone (fun Q : ℕ =>
   za0 W Q) := by
 intro Q₁ Q₂ hQ
 unfold za0
 apply Finset.sum_le_sum_of_subset_of_nonneg
 ·intro n hn
  exact Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hn).1,
   (Finset.mem_Icc.mp hn).2.trans hQ⟩
 ·intro n hn hnot
  by_cases hsq : Squarefree n ∧ Nat.Coprime n W
  ·simp only [hsq]
   split <;> positivity
  ·simp [hsq]
end BoundedGaps.Maynard
end
end
section
noncomputable section
namespace BoundedGaps.Maynard
open Finset Nat Real ArithmeticFunction
open scoped ArithmeticFunction.Moebius
noncomputable def realHarmonic (n : ℕ) : ℝ :=
 ((harmonic n : ℚ) : ℝ)
lemma zbM0
  {n : ℕ} (hn : 0 < n) :
  |realHarmonic n - Real.log n - Real.eulerMascheroniConstant| ≤
   (1 : ℝ) / n := by
 have hlower := (Real.eulerMascheroniConstant_lt_eulerMascheroniSeq' n).le
 have hupper := (Real.eulerMascheroniSeq_lt_eulerMascheroniConstant n).le
 simp only [Real.eulerMascheroniSeq', hn.ne', if_false,
  Real.eulerMascheroniSeq, realHarmonic] at hlower hupper ⊢
 have hnPos : (0 : ℝ) < n := by exact_mod_cast hn
 have hsuccPos : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
 have hratioPos : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) / n :=
  div_pos hsuccPos hnPos
 have hlogDiff : Real.log ((n + 1 : ℕ) : ℝ) - Real.log n ≤
   (1 : ℝ) / n := by
  calc
   Real.log ((n + 1 : ℕ) : ℝ) - Real.log n =
     Real.log ((((n + 1 : ℕ) : ℝ) / n)) := by
    exact (Real.log_div hsuccPos.ne' hnPos.ne').symm
   _ ≤ (((n + 1 : ℕ) : ℝ) / n) - 1 :=
    Real.log_le_sub_one_of_pos hratioPos
   _ = (1 : ℝ) / n := by
    push_cast
    field_simp
    ring
 have hupper' : realHarmonic n - Real.log ((n + 1 : ℕ) : ℝ) ≤
   Real.eulerMascheroniConstant := by
  simpa only [Nat.cast_add, Nat.cast_one, realHarmonic] using hupper
 simp only [realHarmonic] at hupper'
 rw [abs_of_nonneg (by linarith)]
 linarith
private lemma sum_moebius_divisors_gcd_m11
  {n W : ℕ} (hn : 0 < n) :
  (∑ d ∈ (n.gcd W).divisors, (ArithmeticFunction.moebius d : ℝ)) =
   if Nat.Coprime n W then 1 else 0 := by
 have hgcd : 0 < n.gcd W := Nat.gcd_pos_of_pos_left W hn
 have hInt : (∑ d ∈ (n.gcd W).divisors,
   ArithmeticFunction.moebius d) =
   if Nat.Coprime n W then (1 : ℤ) else 0 := by
  calc
   (∑ d ∈ (n.gcd W).divisors, ArithmeticFunction.moebius d) =
     (ArithmeticFunction.moebius * ArithmeticFunction.zeta) (n.gcd W) := by
    rw [ArithmeticFunction.coe_mul_zeta_apply]
   _ = (1 : ArithmeticFunction ℤ) (n.gcd W) := by
    rw [ArithmeticFunction.moebius_mul_coe_zeta]
   _ = if Nat.Coprime n W then 1 else 0 := by
    by_cases hc : Nat.Coprime n W <;> simp [hc]
 exact_mod_cast hInt
private lemma divisors_gcd_eq_filter_m11
  {n W : ℕ} (hn : 0 < n) (hW : 0 < W) :
  (n.gcd W).divisors = W.divisors.filter (· ∣ n) := by
 ext d
 have hgcd : 0 < n.gcd W := Nat.gcd_pos_of_pos_left W hn
 simp only [Finset.mem_filter, Nat.mem_divisors]
 constructor
 ·rintro ⟨hd, hgcdNe⟩
  exact ⟨⟨hd.trans (Nat.gcd_dvd_right n W), hW.ne'⟩,
   hd.trans (Nat.gcd_dvd_left n W)⟩
 ·rintro ⟨⟨hdW, hWNe⟩, hdn⟩
  exact ⟨Nat.dvd_gcd hdn hdW, hgcd.ne'⟩
private lemma zbN0
  {n W : ℕ} (hn : 0 < n) (hW : 0 < W) :
  (if Nat.Coprime n W then (1 : ℝ) / n else 0) =
   ∑ d ∈ W.divisors,
    if d ∣ n then (ArithmeticFunction.moebius d : ℝ) / n else 0 := by
 have hindicator := sum_moebius_divisors_gcd_m11 (W := W) hn
 calc
  (if Nat.Coprime n W then (1 : ℝ) / n else 0) =
    (if Nat.Coprime n W then (1 : ℝ) else 0) / n := by
   by_cases hc : Nat.Coprime n W
   ·rw [if_pos hc, if_pos hc]
   ·rw [if_neg hc, if_neg hc, zero_div]
  _ = (∑ d ∈ (n.gcd W).divisors,
    (ArithmeticFunction.moebius d : ℝ)) / n := by rw [hindicator]
  _ = (∑ d ∈ W.divisors.filter (· ∣ n),
    (ArithmeticFunction.moebius d : ℝ)) / n := by
   rw [divisors_gcd_eq_filter_m11 hn hW]
  _ = ∑ d ∈ W.divisors,
    if d ∣ n then (ArithmeticFunction.moebius d : ℝ) / n else 0 := by
   rw [Finset.sum_filter, Finset.sum_div]
   simp only [ite_div, zero_div]
private lemma zbO0 {d Q : ℕ} (hd : 0 < d) :
  (∑ n ∈ Finset.Icc 1 Q, if d ∣ n then (1 : ℝ) / n else 0) =
   (1 : ℝ) / d * realHarmonic (Q / d) := by
 classical
 calc
  (∑ n ∈ Finset.Icc 1 Q, if d ∣ n then (1 : ℝ) / n else 0) =
    ∑ n ∈ (Finset.Icc 1 Q).filter (d ∣ ·), (1 : ℝ) / n := by
   rw [Finset.sum_filter]
  _ = ∑ m ∈ Finset.Icc 1 (Q / d), (1 : ℝ) / (d * m) := by
   refine Finset.sum_bij'
    (fun n _ => n / d) (fun m _ => d * m) ?_ ?_ ?_ ?_ ?_
   ·intro n hn
    simp only [Finset.mem_filter, Finset.mem_Icc] at hn
    have hnPos : 0 < n := zero_lt_one.trans_le hn.1.1
    exact Finset.mem_Icc.mpr ⟨Nat.div_pos (Nat.le_of_dvd hnPos hn.2) hd,
     Nat.div_le_div_right hn.1.2⟩
   ·intro m hm
    simp only [Finset.mem_Icc] at hm
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_Icc.mpr ⟨Nat.mul_pos hd hm.1, ?_⟩,
     Nat.dvd_mul_right d m⟩
    simpa [Nat.mul_comm] using (Nat.le_div_iff_mul_le hd).mp hm.2
   ·intro n hn
    simp only [Finset.mem_filter] at hn
    exact Nat.mul_div_cancel' hn.2
   ·intro m hm
    exact Nat.mul_div_cancel_left m hd
   ·intro n hn
    simp only [Finset.mem_filter] at hn
    have hnat := Nat.mul_div_cancel' hn.2
    norm_cast at hnat ⊢
    rw [hnat]
  _ = (1 : ℝ) / d *
    (∑ m ∈ Finset.Icc 1 (Q / d), (1 : ℝ) / m) := by
   rw [Finset.mul_sum]
   apply Finset.sum_congr rfl
   intro m hm
   ring
  _ = (1 : ℝ) / d * realHarmonic (Q / d) := by
   congr 1
   unfold realHarmonic
   rw [harmonic_eq_sum_Icc]
   simp only [Rat.cast_sum, Rat.cast_inv, Rat.cast_natCast, one_div]
lemma zbP0
  {W Q : ℕ} (hW : 0 < W) :
  zc0 W Q =
   ∑ d ∈ W.divisors,
    (ArithmeticFunction.moebius d : ℝ) / d * realHarmonic (Q / d) := by
 classical
 unfold zc0
 rw [Finset.sum_filter]
 calc
  (∑ n ∈ Finset.Icc 1 Q,
    if Nat.Coprime n W then (1 : ℝ) / n else 0) =
    ∑ n ∈ Finset.Icc 1 Q, ∑ d ∈ W.divisors,
     if d ∣ n then (ArithmeticFunction.moebius d : ℝ) / n else 0 := by
   apply Finset.sum_congr rfl
   intro n hn
   exact zbN0
    (zero_lt_one.trans_le (Finset.mem_Icc.mp hn).1) hW
  _ = ∑ d ∈ W.divisors, ∑ n ∈ Finset.Icc 1 Q,
     if d ∣ n then (ArithmeticFunction.moebius d : ℝ) / n else 0 := by
   rw [Finset.sum_comm]
  _ = ∑ d ∈ W.divisors,
    (ArithmeticFunction.moebius d : ℝ) / d * realHarmonic (Q / d) := by
   apply Finset.sum_congr rfl
   intro d hdW
   have hdPos := Nat.pos_of_mem_divisors hdW
   calc
    (∑ n ∈ Finset.Icc 1 Q,
      if d ∣ n then (ArithmeticFunction.moebius d : ℝ) / n else 0) =
      (ArithmeticFunction.moebius d : ℝ) *
       (∑ n ∈ Finset.Icc 1 Q, if d ∣ n then (1 : ℝ) / n else 0) := by
     rw [Finset.mul_sum]
     apply Finset.sum_congr rfl
     intro n hn
     by_cases hdn : d ∣ n <;> simp [hdn]
     ring
    _ = (ArithmeticFunction.moebius d : ℝ) *
      ((1 : ℝ) / d * realHarmonic (Q / d)) := by
     rw [zbO0 hdPos]
    _ = (ArithmeticFunction.moebius d : ℝ) / d *
      realHarmonic (Q / d) := by ring
end BoundedGaps.Maynard
end
end
section
noncomputable section
namespace BoundedGaps.Maynard
open Finset Nat Real
noncomputable def zR0 (D : ℕ) : ℝ :=
 ∑ p ∈ Nat.primesLE D, Real.log p / (p - 1 : ℕ)
noncomputable def zh0 (D : ℕ) : ℝ :=
 ∑ p ∈ Nat.primesLE D,
  Real.log p / ((p : ℝ) * (p - 1 : ℕ))
lemma zbb0 (D : ℕ) :
  zR0 D =
   zf0 D + zh0 D := by
 unfold zR0 zf0
  zh0
 rw [← Finset.sum_add_distrib]
 apply Finset.sum_congr rfl
 intro p hp
 have hpPrime := Nat.prime_of_mem_primesLE hp
 have hpPos : (0 : ℝ) < p := by exact_mod_cast hpPrime.pos
 have hpPredPos : (0 : ℝ) < (p - 1 : ℕ) := by
  exact_mod_cast Nat.sub_pos_of_lt hpPrime.one_lt
 have hpredCast : ((p - 1 : ℕ) : ℝ) = (p : ℝ) - 1 := by
  rw [Nat.cast_sub hpPrime.one_le]
  norm_num
 rw [hpredCast] at hpPredPos ⊢
 field_simp [ne_of_gt hpPos, ne_of_gt hpPredPos]
 ring
private lemma zbQ0 {p : ℕ} (hp : p.Prime) :
  Real.log p / ((p : ℝ) * (p - 1 : ℕ)) ≤
   4 / (p : ℝ) ^ (3 / 2 : ℝ) := by
 have hpPos : (0 : ℝ) < p := by exact_mod_cast hp.pos
 have hpPredPos : (0 : ℝ) < (p - 1 : ℕ) := by
  exact_mod_cast Nat.sub_pos_of_lt hp.one_lt
 have hlog := Real.log_natCast_le_rpow_div p (show (0 : ℝ) < 1 / 2 by norm_num)
 have hpred : (p : ℝ) ≤ 2 * (p - 1 : ℕ) := by
  rw [Nat.cast_sub hp.one_le]
  have hpTwo : (2 : ℝ) ≤ p := by exact_mod_cast hp.two_le
  norm_num only [Nat.cast_one]
  linarith
 rw [div_le_div_iff₀ (mul_pos hpPos hpPredPos)
  (Real.rpow_pos_of_pos hpPos _)]
 calc
  Real.log p * (p : ℝ) ^ (3 / 2 : ℝ) ≤
    (2 * (p : ℝ) ^ (1 / 2 : ℝ)) *
     (p : ℝ) ^ (3 / 2 : ℝ) := by
   gcongr
   simpa [div_eq_mul_inv, mul_comm] using hlog
  _ = 2 * (p : ℝ) ^ (2 : ℝ) := by
   rw [mul_assoc, ← Real.rpow_add hpPos]
   norm_num
  _ = 2 * (p : ℝ) ^ 2 := by rw [Real.rpow_two]
  _ ≤ 4 * ((p : ℝ) * (p - 1 : ℕ)) := by nlinarith
private lemma zbR0 :
  Summable fun n : ℕ =>
   if n.Prime then Real.log n / ((n : ℝ) * (n - 1 : ℕ)) else 0 := by
 have hs : Summable fun n : ℕ => 4 / (n : ℝ) ^ (3 / 2 : ℝ) := by
  simpa [div_eq_mul_inv] using
   ((Real.summable_one_div_nat_rpow
    (p := (3 / 2 : ℝ))).mpr (by norm_num)).mul_left 4
 apply hs.of_nonneg_of_le
 ·intro n
  split_ifs with hn
  ·positivity
  ·exact le_rfl
 ·intro n
  split_ifs with hn
  ·exact zbQ0 hn
  ·positivity
lemma zbS0 :
  ∃ C : ℝ, ∀ D : ℕ,
   |zR0 D - Real.log D| ≤ C := by
 obtain ⟨C, hC⟩ := zN0
 let f : ℕ → ℝ := fun n =>
  if n.Prime then Real.log n / ((n : ℝ) * (n - 1 : ℕ)) else 0
 refine ⟨C + ∑' n : ℕ, f n, fun D => ?_⟩
 have hfSummable : Summable f := zbR0
 have hfNonneg (n : ℕ) : 0 ≤ f n := by
  unfold f
  split_ifs <;> positivity
 have hcorrNonneg : 0 ≤ zh0 D := by
  unfold zh0
  exact Finset.sum_nonneg fun p hp => by positivity
 have hcorrLe : zh0 D ≤ ∑' n : ℕ, f n := by
  unfold zh0
  calc
   (∑ p ∈ Nat.primesLE D,
     Real.log p / ((p : ℝ) * (p - 1 : ℕ))) =
     ∑ p ∈ Nat.primesLE D, f p := by
    apply Finset.sum_congr rfl
    intro p hp
    simp [f, Nat.prime_of_mem_primesLE hp]
   _ ≤ ∑' n : ℕ, f n :=
    hfSummable.sum_le_tsum (Nat.primesLE D) fun n hn => hfNonneg n
 rw [zbb0]
 calc
  |zf0 D + zh0 D - Real.log D| =
    |(zf0 D - Real.log D) +
     zh0 D| := by ring_nf
  _ ≤ |zf0 D - Real.log D| +
    |zh0 D| := abs_add_le _ _
  _ ≤ C + ∑' n : ℕ, f n := by
   apply add_le_add (hC D)
   rwa [abs_of_nonneg hcorrNonneg]
end BoundedGaps.Maynard
end
end
section
noncomputable section
namespace BoundedGaps.Maynard
open Finset Nat ArithmeticFunction
open scoped ArithmeticFunction.Moebius
noncomputable def zm0 (W : ℕ) :
  ArithmeticFunction ℝ where
 toFun n := if n = 0 then 0 else
  if Squarefree n ∧ Nat.Coprime n W then (1 : ℝ) / Nat.totient n else 0
 map_zero' := if_pos rfl
lemma zk0 (W n : ℕ) :
  zm0 W n = if n = 0 then 0 else
   if Squarefree n ∧ Nat.Coprime n W then
    (1 : ℝ) / Nat.totient n else 0 := rfl
private lemma zbT0 (W : ℕ) :
  (zm0 W).IsMultiplicative := by
 rw [ArithmeticFunction.IsMultiplicative.iff_ne_zero]
 constructor
 ·simp [zm0]
 ·intro m n hm hn hmn
  rw [zk0,
   zk0,
   zk0]
  simp only [mul_ne_zero hm hn, hm, hn, ↓reduceIte]
  simp only [Nat.squarefree_mul hmn, Nat.coprime_mul_iff_left]
  by_cases hms : Squarefree m
  ·by_cases hns : Squarefree n
   ·by_cases hmc : Nat.Coprime m W
    ·by_cases hnc : Nat.Coprime n W
     ·rw [Nat.totient_mul hmn]
      push_cast
      rw [if_pos ⟨⟨hms, hns⟩, ⟨hmc, hnc⟩⟩,
       if_pos ⟨hms, hmc⟩, if_pos ⟨hns, hnc⟩]
      simp only [one_div, mul_inv_rev]
      ring_nf
     ·have hnCond : ¬(Squarefree n ∧ Nat.Coprime n W) :=
       fun h => hnc h.2
      rw [if_neg (fun h => hnc h.2.2), if_neg hnCond]
      ring_nf
    ·have hmCond : ¬(Squarefree m ∧ Nat.Coprime m W) :=
      fun h => hmc h.2
     rw [if_neg (fun h => hmc h.2.1), if_neg hmCond]
     ring_nf
   ·simp [hms, hns]
  ·simp [hms]
private noncomputable def realInvIdAF : ArithmeticFunction ℝ :=
 ArithmeticFunction.pdiv (ArithmeticFunction.zeta : ArithmeticFunction ℝ)
  (ArithmeticFunction.id : ArithmeticFunction ℝ)
private lemma zbU0 (n : ℕ) :
  realInvIdAF n = (1 : ℝ) / n := by
 unfold realInvIdAF
 simp only [ArithmeticFunction.pdiv_apply, ArithmeticFunction.natCoe_apply,
  ArithmeticFunction.id_apply]
 by_cases hn : n = 0
 ·simp [hn]
 ·rw [ArithmeticFunction.zeta_apply_ne hn]
  norm_num
private noncomputable def zO0 (W : ℕ) :
  ArithmeticFunction ℝ where
 toFun n := if n = 0 then 0 else if Nat.Coprime n W then 1 else 0
 map_zero' := if_pos rfl
private lemma zP0 (W n : ℕ) :
  zO0 W n =
   if n = 0 then 0 else if Nat.Coprime n W then 1 else 0 := rfl
private lemma zbV0 (W : ℕ) :
  (zO0 W).IsMultiplicative := by
 rw [ArithmeticFunction.IsMultiplicative.iff_ne_zero]
 constructor
 ·simp [zO0]
 ·intro m n hm hn hmn
  rw [zP0, zP0,
   zP0]
  simp only [mul_ne_zero hm hn, hm, hn, ↓reduceIte]
  simp only [Nat.coprime_mul_iff_left]
  by_cases hmc : Nat.Coprime m W
  ·by_cases hnc : Nat.Coprime n W
   ·rw [if_pos ⟨hmc, hnc⟩, if_pos hnc, if_pos hmc]
    ring_nf
   ·rw [if_neg hnc]
    rw [if_neg (fun h => hnc h.2)]
    ring_nf
  ·rw [if_neg hmc]
   rw [if_neg (fun h => hmc h.1)]
   ring_nf
noncomputable def zu0 (W : ℕ) : ArithmeticFunction ℝ :=
 ArithmeticFunction.pmul realInvIdAF (zO0 W)
private lemma zbW0 (W : ℕ) :
  (zu0 W).IsMultiplicative :=
 (ArithmeticFunction.isMultiplicative_zeta.natCast.pdiv
  ArithmeticFunction.isMultiplicative_id.natCast).pmul
   (zbV0 W)
lemma zQ0 (W n : ℕ) :
  zu0 W n =
   if n = 0 then 0 else if Nat.Coprime n W then (1 : ℝ) / n else 0 := by
 unfold zu0
 rw [ArithmeticFunction.pmul_apply, zbU0,
  zP0]
 by_cases hn : n = 0 <;> by_cases hc : Nat.Coprime n W <;> simp [hn, hc]
noncomputable def zr0 (W : ℕ) :
  ArithmeticFunction ℝ :=
 ArithmeticFunction.pmul
  (ArithmeticFunction.moebius : ArithmeticFunction ℝ)
  (zu0 W)
private lemma zbX0 (W : ℕ) :
  (zr0 W).IsMultiplicative :=
 ArithmeticFunction.isMultiplicative_moebius.intCast.pmul
  (zbW0 W)
lemma zo0 (W n : ℕ) :
  zr0 W n =
   if n = 0 then 0 else if Nat.Coprime n W then
    (ArithmeticFunction.moebius n : ℝ) / n else 0 := by
 unfold zr0
 rw [ArithmeticFunction.pmul_apply, zQ0]
 by_cases hn : n = 0 <;> by_cases hc : Nat.Coprime n W <;> simp [hn, hc]
 ring_nf
private lemma zbY0 (W : ℕ) :
  zr0 W * zu0 W = 1 := by
 ext n
 by_cases hn : n = 0
 ·simp [hn]
 rw [ArithmeticFunction.mul_apply,
  sum_divisorsAntidiagonal (fun x y =>
   zr0 W x * zu0 W y)]
 by_cases hcop : Nat.Coprime n W
 ·have hmu : (∑ d ∈ n.divisors, ArithmeticFunction.moebius d) =
    (1 : ArithmeticFunction ℤ) n := by
   calc
    (∑ d ∈ n.divisors, ArithmeticFunction.moebius d) =
      (ArithmeticFunction.moebius * ArithmeticFunction.zeta) n := by
     rw [ArithmeticFunction.coe_mul_zeta_apply]
    _ = (1 : ArithmeticFunction ℤ) n := by
     rw [ArithmeticFunction.moebius_mul_coe_zeta]
  calc
   (∑ d ∈ n.divisors,
     zr0 W d * zu0 W (n / d)) =
     ∑ d ∈ n.divisors,
      (ArithmeticFunction.moebius d : ℝ) / n := by
    apply Finset.sum_congr rfl
    intro d hd
    have hdvd := Nat.dvd_of_mem_divisors hd
    have hdPos := Nat.pos_of_mem_divisors hd
    have hqPos : 0 < n / d :=
     Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero hn) hdvd) hdPos
    have hdc := Nat.Coprime.of_dvd_left hdvd hcop
    have hqc := Nat.Coprime.of_dvd_left (Nat.div_dvd_of_dvd hdvd) hcop
    rw [zo0, zQ0]
    rw [if_neg hdPos.ne', if_pos hdc, if_neg hqPos.ne', if_pos hqc]
    have hprod : (d : ℝ) * (n / d : ℕ) = n := by
     exact_mod_cast Nat.mul_div_cancel' hdvd
    rw [← hprod]
    simp only [div_eq_mul_inv, mul_inv_rev]
    ring_nf
   _ = (((1 : ArithmeticFunction ℤ) n : ℤ) : ℝ) / n := by
    rw [← Finset.sum_div]
    congr 1
    exact_mod_cast hmu
   _ = (1 : ArithmeticFunction ℝ) n := by
    by_cases hnOne : n = 1
    ·simp [hnOne]
    ·simp [hnOne]
 ·have hnOne : n ≠ 1 := by
   intro hnOne
   subst n
   exact hcop (by simp)
  rw [show (1 : ArithmeticFunction ℝ) n = 0 by simp [hnOne]]
  apply Finset.sum_eq_zero
  intro d hd
  have hdvd := Nat.dvd_of_mem_divisors hd
  have hprod := Nat.mul_div_cancel' hdvd
  by_cases hdc : Nat.Coprime d W
  ·have hquotNot : ¬Nat.Coprime (n / d) W := by
    intro hqc
    exact hcop (hprod ▸ hdc.mul_left hqc)
   rw [zQ0]
   simp [hquotNot]
  ·rw [zo0]
   simp [hdc]
noncomputable def zb0 (W : ℕ) :
  ArithmeticFunction ℝ :=
 zm0 W * zr0 W
lemma zv0 (W : ℕ) :
  (zb0 W).IsMultiplicative :=
 (zbT0 W).mul
  (zbX0 W)
lemma zS0
  (W : ℕ) {p : ℕ} (hp : p.Prime) :
  zb0 W p =
   if p ∣ W then 0 else (1 : ℝ) / ((p : ℝ) * (p - 1 : ℕ)) := by
 unfold zb0
 rw [ArithmeticFunction.mul_apply,
  sum_divisorsAntidiagonal (fun x y =>
   zm0 W x * zr0 W y)]
 have hdiv : p.divisors = {1, p} := by
  ext d
  simp [Nat.mem_divisors, hp.ne_zero, Nat.dvd_prime hp]
 have h1p : (1 : ℕ) ∉ ({p} : Finset ℕ) := by
  simpa using hp.ne_one.symm
 rw [hdiv, Finset.sum_insert h1p, Finset.sum_singleton]
 rw [zk0,
  zk0,
  zo0, zo0]
 simp only [Nat.div_one, Nat.div_self hp.pos]
 by_cases hpW : p ∣ W
 ·have hpc : ¬Nat.Coprime p W := by
   intro h
   exact (hp.coprime_iff_not_dvd.mp h) hpW
  simp [hpc, hpW]
 ·have hpc : Nat.Coprime p W := hp.coprime_iff_not_dvd.mpr hpW
  have hs : Squarefree p ∧ Nat.Coprime p W := ⟨hp.squarefree, hpc⟩
  simp only [if_neg hp.ne_zero, if_pos hs]
  simp [hpW, Nat.totient_prime hp,
   ArithmeticFunction.moebius_apply_prime hp]
  rw [if_pos hpc, Nat.cast_sub hp.one_le]
  have hpR : (p : ℝ) ≠ 0 := by exact_mod_cast hp.ne_zero
  have hpM : (p : ℝ) - 1 ≠ 0 := by
   have hpOne : (1 : ℝ) < p := by exact_mod_cast hp.one_lt
   nlinarith
  field_simp [hpR, hpM]
  ring
lemma zbZ0
  (W : ℕ) {p : ℕ} (hp : p.Prime) (hpW : p ∣ W) :
  zb0 W (p ^ 2) = 0 := by
 unfold zb0
 rw [ArithmeticFunction.mul_apply,
  sum_divisorsAntidiagonal (fun x y =>
   zm0 W x * zr0 W y)]
 have hdiv : (p ^ 2).divisors = {1, p, p ^ 2} := by
  ext d
  simp only [Nat.mem_divisors]
  simp [Finset.mem_insert, Finset.mem_singleton]
  rw [dvd_prime_pow hp]
  simp [hp.ne_zero]
  constructor
  ·rintro ⟨k, hk, rfl⟩
   interval_cases k <;> simp
  ·rintro (rfl | rfl | rfl)
   ·exact ⟨0, by norm_num, by simp⟩
   ·exact ⟨1, by norm_num, by simp⟩
   ·exact ⟨2, by norm_num, rfl⟩
 have h1p2 : (1 : ℕ) ∉ ({p, p ^ 2} : Finset ℕ) := by
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
  constructor
  ·exact hp.ne_one.symm
  ·intro h
   have hpOne : (1 : ℝ) < p := by exact_mod_cast hp.one_lt
   have h' : (1 : ℝ) = p ^ 2 := by exact_mod_cast h
   nlinarith
 have hpP2 : p ∉ ({p ^ 2} : Finset ℕ) := by
  simp only [Finset.mem_singleton]
  intro h
  have hpTwo : (2 : ℝ) ≤ p := by exact_mod_cast hp.two_le
  have h' : (p : ℝ) = p ^ 2 := by exact_mod_cast h
  nlinarith
 rw [hdiv, Finset.sum_insert h1p2, Finset.sum_insert hpP2,
  Finset.sum_singleton]
 rw [zk0,
  zk0,
  zk0,
  zo0, zo0,
  zo0]
 have hp2divp : p ^ 2 / p = p := by
  rw [pow_two]
  exact Nat.mul_div_cancel_left _ hp.pos
 have hpc : ¬Nat.Coprime p W := by
  intro h
  exact (hp.coprime_iff_not_dvd.mp h) hpW
 have hpc2 : ¬Nat.Coprime (p ^ 2) W := by
  intro h
  exact hpc ((Nat.coprime_pow_left_iff (by norm_num : 0 < 2) p W).mp h)
 simp [Nat.div_one, hp2divp, hp.ne_zero, hpc, hpc2]
lemma zJ0
  (W : ℕ) {p i : ℕ} (hp : p.Prime) (hi : 3 ≤ i) :
  zb0 W (p ^ i) = 0 := by
 unfold zb0
 rw [ArithmeticFunction.mul_apply,
  sum_divisorsAntidiagonal (fun x y =>
   zm0 W x * zr0 W y),
  Nat.sum_divisors_prime_pow hp]
 apply Finset.sum_eq_zero
 intro j hj
 simp only [Finset.mem_range] at hj
 rw [zk0]
 by_cases hj0 : j = 0
 ·subst j
  rw [pow_zero, Nat.div_one]
  have hs1 : Squarefree 1 := by norm_num
  rw [if_neg one_ne_zero, if_pos ⟨hs1, Nat.coprime_one_left W⟩]
  norm_num
  rw [zo0]
  have hpowNe : p ^ i ≠ 0 := pow_ne_zero i hp.ne_zero
  rw [if_neg hpowNe]
  by_cases hc : Nat.Coprime (p ^ i) W
  ·rw [if_pos hc, ArithmeticFunction.moebius_apply_prime_pow hp (by omega)]
   simp [show i ≠ 1 by omega]
  ·rw [if_neg hc]
 ·by_cases hj1 : j = 1
  ·subst j
   have hquot : p ^ i / p ^ 1 = p ^ (i - 1) := by
    conv_lhs =>
     rw [show i = 1 + (i - 1) by omega, pow_add]
    exact Nat.mul_div_cancel_left _ (pow_pos hp.pos 1)
   rw [hquot, zo0]
   have hpowNe : p ^ (i - 1) ≠ 0 := pow_ne_zero _ hp.ne_zero
   rw [if_neg hpowNe]
   by_cases hc : Nat.Coprime (p ^ (i - 1)) W
   ·rw [if_pos hc, ArithmeticFunction.moebius_apply_prime_pow hp (by omega)]
    simp [show i - 1 ≠ 1 by omega]
   ·rw [if_neg hc]
    ring
  ·have hjTwo : 2 ≤ j := by omega
   have hpowNe : p ^ j ≠ 0 := pow_ne_zero j hp.ne_zero
   have hsq : ¬Squarefree (p ^ j) := by
    rw [squarefree_pow_iff hp.ne_one (by omega)]
    omega
   rw [if_neg hpowNe, if_neg (fun h => hsq h.1)]
   simp
lemma zca0 (W : ℕ) :
  zb0 W * zu0 W =
   zm0 W := by
 unfold zb0
 rw [mul_assoc, zbY0, mul_one]
lemma zcb0
  (W Q : ℕ) :
  za0 W Q =
   ∑ d ∈ Finset.Ioc 0 Q,
    zb0 W d *
     zc0 W (Q / d) := by
 have htarget : za0 W Q =
   ∑ n ∈ Finset.Ioc 0 Q, zm0 W n := by
  unfold za0
  have hinterval : Finset.Icc 1 Q = Finset.Ioc 0 Q := by
   ext n
   simp
   omega
  rw [hinterval]
  apply Finset.sum_congr rfl
  intro n hn
  rw [zk0]
  have hnNe : n ≠ 0 := (Finset.mem_Ioc.mp hn).1.ne'
  rw [if_neg hnNe]
 rw [htarget, ← zca0]
 rw [ArithmeticFunction.sum_Ioc_mul_eq_sum_sum]
 apply Finset.sum_congr rfl
 intro d hd
 congr 1
 rw [show Finset.Ioc 0 (Q / d) = Finset.Icc 1 (Q / d) by
  ext n
  simp
  omega]
 unfold zc0
 rw [Finset.sum_filter]
 apply Finset.sum_congr rfl
 intro n hn
 rw [zQ0]
 have hnNe : n ≠ 0 :=
  (zero_lt_one.trans_le (Finset.mem_Icc.mp hn).1).ne'
 rw [if_neg hnNe]
end BoundedGaps.Maynard
end
end
section
noncomputable section
namespace BoundedGaps.Maynard
open Finset Nat ArithmeticFunction
lemma zcc0 (W Q : ℕ) :
  (∑ n ∈ Finset.Icc 0 Q, zm0 W n) =
   za0 W Q := by
 classical
 rw [Finset.Icc_eq_cons_Ioc (Nat.zero_le Q), Finset.sum_cons]
 rw [show zm0 W 0 = 0 by
  exact (zm0 W).map_zero, zero_add]
 rw [← Finset.Icc_add_one_left_eq_Ioc]
 unfold za0
 apply Finset.sum_congr rfl
 intro n hn
 rw [zk0]
 have hnPos : 0 < n := zero_lt_one.trans_le (Finset.mem_Icc.mp hn).1
 rw [if_neg hnPos.ne']
end BoundedGaps.Maynard
end
end
section
noncomputable section
namespace BoundedGaps.Maynard
open Finset Nat Real
noncomputable def zK0 (P : ℕ) : ℝ :=
 ∑ p ∈ P.primeFactors, Real.log p / (p - 1 : ℕ)
lemma zcd0 :
  ∃ C : ℝ, 0 ≤ C ∧ ∀ D : ℕ,
   zh0 D ≤ C := by
 obtain ⟨C₁, hpred⟩ :=
  zbS0
 obtain ⟨C₂, hharm⟩ :=
  zN0
 refine ⟨|C₁| + |C₂|, add_nonneg (abs_nonneg _) (abs_nonneg _), ?_⟩
 intro D
 have hpred' := hpred D
 have hharm' := hharm D
 have hC₁ : C₁ ≤ |C₁| := le_abs_self C₁
 have hC₂ : C₂ ≤ |C₂| := le_abs_self C₂
 rw [zbb0] at hpred'
 calc
  zh0 D =
    (zf0 D + zh0 D -
     Real.log D) - (zf0 D - Real.log D) := by ring
  _ ≤ |zf0 D + zh0 D -
     Real.log D| +
    |zf0 D - Real.log D| := by
   linarith [le_abs_self (zf0 D +
    zh0 D - Real.log D),
    neg_le_abs (zf0 D - Real.log D)]
  _ ≤ C₁ + C₂ := add_le_add hpred' hharm'
  _ ≤ |C₁| + |C₂| := add_le_add hC₁ hC₂
end BoundedGaps.Maynard
end
end
section
noncomputable section
namespace BoundedGaps.Maynard
noncomputable def zj0 (W : ℕ) : ℝ :=
 (Nat.totient W : ℝ) / W
noncomputable def zx0 (W : ℕ) (x : ℝ) : ℝ :=
 zj0 W *
  (Real.log x + Real.eulerMascheroniConstant +
   zK0 W)
end BoundedGaps.Maynard
end
end
section
noncomputable section
namespace BoundedGaps.Maynard
open Real
lemma zbc0
  {Q p : ℕ} (hp : 0 < p) (hpQ : p ≤ Q) :
  |Real.log (Q / p : ℕ) - Real.log ((Q : ℝ) / p)| ≤ Real.log 2 := by
 let q : ℕ := Q / p
 have hqOne : 1 ≤ q := by
  dsimp [q]
  exact (Nat.le_div_iff_mul_le hp).2 (by simpa [Nat.one_mul] using hpQ)
 have hqPos : (0 : ℝ) < q := by exact_mod_cast (Nat.zero_lt_of_lt hqOne)
 have hQPos : (0 : ℝ) < Q := by
  exact_mod_cast (hp.trans_le hpQ)
 have hpPos : (0 : ℝ) < p := by exact_mod_cast hp
 have hratioPos : (0 : ℝ) < (Q : ℝ) / p := div_pos hQPos hpPos
 have hcastDiv : (q : ℝ) ≤ (Q : ℝ) / p := by
  exact Nat.cast_div_le
 have hQlt : Q < (q + 1) * p := by
  have hmod := Nat.mod_lt Q hp
  have hdecomp := Nat.div_add_mod Q p
  dsimp [q]
  calc
   Q = p * (Q / p) + Q % p := hdecomp.symm
   _ < p * (Q / p) + p := Nat.add_lt_add_left hmod _
   _ = (Q / p + 1) * p := by ring
 have hratioLt : (Q : ℝ) / p < (q + 1 : ℕ) := by
  rw [div_lt_iff₀ hpPos]
  exact_mod_cast hQlt
 have hlogLower : Real.log (q : ℕ) ≤ Real.log ((Q : ℝ) / p) := by
  exact Real.strictMonoOn_log.monotoneOn
   (by simp only [Set.mem_Ioi]; exact hqPos)
   (by simp only [Set.mem_Ioi]; exact hratioPos) hcastDiv
 have hsuccLe : (q + 1 : ℕ) ≤ 2 * q := by omega
 have htwo : (Q : ℝ) / p ≤ 2 * (q : ℝ) := by
  have hupper : (Q : ℝ) / p < (q + 1 : ℕ) := hratioLt
  have hsuccCast : ((q + 1 : ℕ) : ℝ) ≤ 2 * (q : ℝ) := by
   exact_mod_cast hsuccLe
  exact hupper.le.trans hsuccCast
 have hlogUpper : Real.log ((Q : ℝ) / p) ≤
   Real.log (q : ℕ) + Real.log 2 := by
  have hmono := Real.strictMonoOn_log.monotoneOn hratioPos
   (mul_pos (by norm_num) hqPos) htwo
  rw [Real.log_mul (by norm_num : (2 : ℝ) ≠ 0) hqPos.ne'] at hmono
  linarith
 rw [abs_of_nonpos (sub_nonpos.mpr hlogLower)]
 linarith
noncomputable def zT0 (W Q : ℕ) : ℝ :=
 zc0 W Q - zx0 W (Q : ℝ)
end BoundedGaps.Maynard
end
end
section
noncomputable section
namespace BoundedGaps.Maynard
open Finset Nat Real ArithmeticFunction
open scoped ArithmeticFunction.Moebius
private lemma zce0
  {ι : Type*} [DecidableEq ι] (P : Finset ι) (a b : ι → ℝ) :
  (∑ t ∈ P.powerset, (∏ p ∈ t, a p) * ∑ p ∈ t, b p) =
   ∑ p ∈ P, b p * a p * ∏ q ∈ P.erase p, (1 + a q) := by
 induction P using Finset.induction_on with
 | empty => simp
 | @insert x P hx ih =>
   rw [Finset.sum_powerset_insert hx]
   have hxmem {t : Finset ι} (ht : t ∈ P.powerset) : x ∉ t := by
    exact fun hxt => hx (Finset.mem_powerset.mp ht hxt)
   have hins :
     (∑ t ∈ P.powerset,
       (∏ p ∈ insert x t, a p) * ∑ p ∈ insert x t, b p) =
      a x * b x * (∏ q ∈ P, (1 + a q)) +
       a x * (∑ t ∈ P.powerset,
        (∏ p ∈ t, a p) * ∑ p ∈ t, b p) := by
    calc
     (∑ t ∈ P.powerset,
       (∏ p ∈ insert x t, a p) * ∑ p ∈ insert x t, b p) =
       ∑ t ∈ P.powerset,
        (a x * ∏ p ∈ t, a p) * (b x + ∑ p ∈ t, b p) := by
      apply Finset.sum_congr rfl
      intro t ht
      rw [Finset.prod_insert (hxmem ht), Finset.sum_insert (hxmem ht)]
     _ = a x * b x * (∑ t ∈ P.powerset, ∏ p ∈ t, a p) +
       a x * (∑ t ∈ P.powerset,
        (∏ p ∈ t, a p) * ∑ p ∈ t, b p) := by
      simp_rw [mul_add]
      rw [Finset.sum_add_distrib]
      congr 1
      ·calc
        (∑ t ∈ P.powerset, (a x * ∏ p ∈ t, a p) * b x) =
          ∑ t ∈ P.powerset, (a x * b x) * ∏ p ∈ t, a p := by
         apply Finset.sum_congr rfl
         intro t ht
         ring
        _ = a x * b x * (∑ t ∈ P.powerset, ∏ p ∈ t, a p) := by
         rw [Finset.mul_sum]
      ·calc
        (∑ t ∈ P.powerset,
          (a x * ∏ p ∈ t, a p) * ∑ p ∈ t, b p) =
          ∑ t ∈ P.powerset,
           a x * ((∏ p ∈ t, a p) * ∑ p ∈ t, b p) := by
         apply Finset.sum_congr rfl
         intro t ht
         ring
        _ = a x * (∑ t ∈ P.powerset,
          (∏ p ∈ t, a p) * ∑ p ∈ t, b p) := by
         rw [Finset.mul_sum]
     _ = _ := by rw [← Finset.prod_one_add]
   rw [hins, ih, Finset.sum_insert hx]
   have heraseX : (insert x P).erase x = P := by simp [hx]
   rw [heraseX]
   have hrest :
     (∑ p ∈ P, b p * a p *
      ∏ q ∈ (insert x P).erase p, (1 + a q)) =
      (1 + a x) *
       ∑ p ∈ P, b p * a p * ∏ q ∈ P.erase p, (1 + a q) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro p hp
    have hpx : p ≠ x := (ne_of_mem_of_not_mem hp hx)
    have hxErase : x ∉ P.erase p := by simp [hx]
    have herase : (insert x P).erase p = insert x (P.erase p) := by
     ext q
     simp only [Finset.mem_erase, Finset.mem_insert]
     constructor
     ·rintro ⟨hqp, hqx | hqP⟩
      ·exact Or.inl hqx
      ·exact Or.inr ⟨hqp, hqP⟩
     ·rintro (hqx | ⟨hqp, hqP⟩)
      ·subst q
       exact ⟨hpx.symm, Or.inl rfl⟩
      ·exact ⟨hqp, Or.inr hqP⟩
    rw [herase, Finset.prod_insert hxErase]
    ring
   rw [hrest]
   ring
private lemma zcf0 {W : ℕ}
  {t : Finset ℕ} (ht : t ⊆ W.primeFactors) :
  (ArithmeticFunction.moebius (∏ p ∈ t, p) : ℝ) /
    (∏ p ∈ t, p : ℕ) =
   ∏ p ∈ t, (-(1 : ℝ) / p) := by
 have htPrime : ∀ p ∈ t, p.Prime := fun p hp =>
  (Nat.mem_primeFactors.mp (ht hp)).1
 have hmu := ArithmeticFunction.isMultiplicative_moebius.map_prod_of_prime
  t htPrime
 rw [hmu]
 push_cast
 calc
  (∏ p ∈ t, (ArithmeticFunction.moebius p : ℝ)) /
     ∏ p ∈ t, (p : ℝ) =
    (∏ p ∈ t, (-(1 : ℝ))) / ∏ p ∈ t, (p : ℝ) := by
   congr 1
   apply Finset.prod_congr rfl
   intro p hp
   rw [ArithmeticFunction.moebius_apply_prime (htPrime p hp)]
   norm_num
  _ = ∏ p ∈ t, (-(1 : ℝ) / p) := by
   rw [Finset.prod_div_distrib]
private lemma zcg0 {W : ℕ}
  {t : Finset ℕ} (ht : t ⊆ W.primeFactors) :
  Real.log (∏ p ∈ t, p : ℕ) = ∑ p ∈ t, Real.log p := by
 rw [Nat.cast_prod, Real.log_prod]
 intro p hp
 exact_mod_cast (Nat.mem_primeFactors.mp (ht hp)).1.ne_zero
lemma zbd0
  {W : ℕ} (hSq : Squarefree W) :
  (∑ d ∈ W.divisors, (ArithmeticFunction.moebius d : ℝ) / d) =
   (Nat.totient W : ℝ) / W := by
 let invId : ArithmeticFunction ℝ :=
  ArithmeticFunction.pdiv (ArithmeticFunction.zeta : ArithmeticFunction ℝ)
   (ArithmeticFunction.id : ArithmeticFunction ℝ)
 have hinvId (n : ℕ) : invId n = (1 : ℝ) / n := by
  unfold invId
  simp only [ArithmeticFunction.pdiv_apply, ArithmeticFunction.natCoe_apply,
   ArithmeticFunction.id_apply]
  by_cases hn : n = 0
  ·simp [hn]
  ·rw [ArithmeticFunction.zeta_apply_ne hn]
   norm_num
 have hmult : invId.IsMultiplicative :=
  ArithmeticFunction.isMultiplicative_zeta.natCast.pdiv
   ArithmeticFunction.isMultiplicative_id.natCast
 have hEuler :=
  ArithmeticFunction.IsMultiplicative.prodPrimeFactors_one_sub_of_squarefree
   invId hmult hSq
 simp_rw [hinvId] at hEuler
 have hDensity : (Nat.totient W : ℝ) / W =
   ∏ p ∈ W.primeFactors, (1 - (1 : ℝ) / p) := by
  have htot := Nat.totient_mul_prod_primeFactors W
  have hEqR := congrArg (fun n : ℕ => (n : ℝ)) htot
  norm_num only [Nat.cast_mul, Nat.cast_prod] at hEqR
  have hprodPos : 0 < ∏ p ∈ W.primeFactors, (p : ℝ) := by
   exact Finset.prod_pos fun p hp => by
    exact_mod_cast (Nat.pos_of_mem_primeFactors hp)
  have hWReal : (0 : ℝ) < W := by
   exact_mod_cast (Nat.pos_of_ne_zero hSq.ne_zero)
  have hEqR' : (Nat.totient W : ℝ) *
     (∏ p ∈ W.primeFactors, (p : ℝ)) =
    (W : ℝ) * ∏ p ∈ W.primeFactors, ((p : ℝ) - 1) := by
   calc
    _ = (W : ℝ) * ∏ p ∈ W.primeFactors, ((p - 1 : ℕ) : ℝ) := hEqR
    _ = _ := by
     congr 1
     apply Finset.prod_congr rfl
     intro p hp
     rw [Nat.cast_sub (Nat.prime_of_mem_primeFactors hp).one_le]
     norm_num
  have hprodDiv :
    (∏ p ∈ W.primeFactors, (1 - (1 : ℝ) / p)) =
     (∏ p ∈ W.primeFactors, ((p : ℝ) - 1)) /
      (∏ p ∈ W.primeFactors, (p : ℝ)) := by
   calc
    _ = ∏ p ∈ W.primeFactors, (((p : ℝ) - 1) / p) := by
     apply Finset.prod_congr rfl
     intro p hp
     have hpPos : (0 : ℝ) < p := by
      exact_mod_cast (Nat.pos_of_mem_primeFactors hp)
     field_simp
    _ = _ := by rw [Finset.prod_div_distrib]
  rw [hprodDiv]
  field_simp [hWReal.ne', hprodPos.ne']
  nlinarith [hEqR']
 rw [hDensity, hEuler]
 apply Finset.sum_congr rfl
 intro d hd
 ring
lemma zch0
  {W : ℕ} (hSq : Squarefree W) :
  (∑ d ∈ W.divisors,
   (ArithmeticFunction.moebius d : ℝ) / d * Real.log d) =
   -((Nat.totient W : ℝ) / W) *
    zK0 W := by
 rw [← Nat.divisors_filter_squarefree_of_squarefree hSq,
  Nat.sum_divisors_filter_squarefree hSq.ne_zero, Nat.factors_eq]
 simp_rw [Finset.prod_val]
 change (∑ t ∈ W.primeFactors.powerset,
   (ArithmeticFunction.moebius (∏ p ∈ t, p) : ℝ) /
    (∏ p ∈ t, p : ℕ) * Real.log (∏ p ∈ t, p : ℕ)) = _
 calc
  (∑ t ∈ W.primeFactors.powerset,
    (ArithmeticFunction.moebius (∏ p ∈ t, p) : ℝ) /
      (∏ p ∈ t, p : ℕ) * Real.log (∏ p ∈ t, p : ℕ)) =
    ∑ t ∈ W.primeFactors.powerset,
     (∏ p ∈ t, (-(1 : ℝ) / p)) * ∑ p ∈ t, Real.log p := by
   apply Finset.sum_congr rfl
   intro t ht
   have htSub := Finset.mem_powerset.mp ht
   rw [zcf0 htSub, zcg0 htSub]
  _ = ∑ p ∈ W.primeFactors,
    Real.log p * (-(1 : ℝ) / p) *
     ∏ q ∈ W.primeFactors.erase p, (1 - (1 : ℝ) / q) := by
   rw [zce0]
   apply Finset.sum_congr rfl
   intro p hp
   congr 1
   apply Finset.prod_congr rfl
   intro q hq
   ring
  _ = -((Nat.totient W : ℝ) / W) *
    zK0 W := by
   have hDensity : (Nat.totient W : ℝ) / W =
     ∏ p ∈ W.primeFactors, (1 - (1 : ℝ) / p) := by
    have hEuler := zbd0 hSq
    let invId : ArithmeticFunction ℝ :=
     ArithmeticFunction.pdiv
      (ArithmeticFunction.zeta : ArithmeticFunction ℝ)
      (ArithmeticFunction.id : ArithmeticFunction ℝ)
    have hinvId (n : ℕ) : invId n = (1 : ℝ) / n := by
     unfold invId
     simp only [ArithmeticFunction.pdiv_apply,
      ArithmeticFunction.natCoe_apply, ArithmeticFunction.id_apply]
     by_cases hn : n = 0
     ·simp [hn]
     ·rw [ArithmeticFunction.zeta_apply_ne hn]
      norm_num
    have hmult : invId.IsMultiplicative :=
     ArithmeticFunction.isMultiplicative_zeta.natCast.pdiv
      ArithmeticFunction.isMultiplicative_id.natCast
    have hprod :=
     ArithmeticFunction.IsMultiplicative.prodPrimeFactors_one_sub_of_squarefree
      invId hmult hSq
    simp_rw [hinvId] at hprod
    calc
     (Nat.totient W : ℝ) / W =
       ∑ d ∈ W.divisors,
        (ArithmeticFunction.moebius d : ℝ) / d := hEuler.symm
     _ = ∑ d ∈ W.divisors,
        (ArithmeticFunction.moebius d : ℝ) * ((1 : ℝ) / d) := by
      apply Finset.sum_congr rfl
      intro d hd
      ring
     _ = ∏ p ∈ W.primeFactors, (1 - (1 : ℝ) / p) := hprod.symm
   unfold zK0
   have hmass : ∀ p ∈ W.primeFactors, p.Prime := fun p hp =>
    (Nat.mem_primeFactors.mp hp).1
   rw [hDensity, Finset.mul_sum]
   apply Finset.sum_congr rfl
   intro p hp
   have hpPrime := hmass p hp
   have hpPos : (0 : ℝ) < p := by exact_mod_cast hpPrime.pos
   have hpPredPos : (0 : ℝ) < (p - 1 : ℕ) := by
    exact_mod_cast Nat.sub_pos_of_lt hpPrime.one_lt
   have hpPredReal : (0 : ℝ) < (p : ℝ) - 1 := by
    have hpOne : (1 : ℝ) < p := by exact_mod_cast hpPrime.one_lt
    linarith
   have hprod := Finset.mul_prod_erase W.primeFactors
    (fun q => (1 - (1 : ℝ) / q)) hp
   have hfactor : (1 - (1 : ℝ) / p) =
     ((p - 1 : ℕ) : ℝ) / p := by
    rw [Nat.cast_sub hpPrime.one_le]
    norm_num
    field_simp
   rw [hfactor] at hprod
   rw [← hprod]
   rw [Nat.cast_sub hpPrime.one_le]
   norm_num only [Nat.cast_one]
   field_simp [hpPos.ne', hpPredPos.ne', hpPredReal.ne']
lemma zci0
  {W Q : ℕ} (hSq : Squarefree W) (hQ : 0 < Q) :
  (∑ d ∈ W.divisors,
    (ArithmeticFunction.moebius d : ℝ) / d *
     (Real.log ((Q : ℝ) / d) + Real.eulerMascheroniConstant)) =
   zx0 W Q := by
 have hlog : ∀ d ∈ W.divisors,
   Real.log ((Q : ℝ) / d) = Real.log Q - Real.log d := by
  intro d hd
  have hdPos := Nat.pos_of_mem_divisors hd
  rw [Real.log_div (by exact_mod_cast hQ.ne')
   (by exact_mod_cast hdPos.ne')]
 calc
  (∑ d ∈ W.divisors,
    (ArithmeticFunction.moebius d : ℝ) / d *
     (Real.log ((Q : ℝ) / d) + Real.eulerMascheroniConstant)) =
    ∑ d ∈ W.divisors,
     ((ArithmeticFunction.moebius d : ℝ) / d *
       (Real.log Q + Real.eulerMascheroniConstant) -
      (ArithmeticFunction.moebius d : ℝ) / d * Real.log d) := by
   apply Finset.sum_congr rfl
   intro d hd
   rw [hlog d hd]
   ring
  _ = (∑ d ∈ W.divisors,
     (ArithmeticFunction.moebius d : ℝ) / d) *
      (Real.log Q + Real.eulerMascheroniConstant) -
    ∑ d ∈ W.divisors,
     (ArithmeticFunction.moebius d : ℝ) / d * Real.log d := by
   rw [Finset.sum_sub_distrib, Finset.sum_mul]
  _ = zx0 W Q := by
   rw [zbd0 hSq, zch0 hSq]
   unfold zx0 zj0
   ring
lemma zcj0
  {W Q : ℕ} (hW : 0 < W) (hSq : Squarefree W) (hWQ : W ≤ Q) :
  |zT0 W Q| ≤
   2 * (W.divisors.card : ℝ) / Q +
    Real.log 2 * ∑ d ∈ W.divisors, (1 : ℝ) / d := by
 have hQ : 0 < Q := hW.trans_le hWQ
 unfold zT0
 rw [zbP0 hW,
  ← zci0 hSq hQ,
  ← Finset.sum_sub_distrib]
 calc
  |∑ d ∈ W.divisors,
    ((ArithmeticFunction.moebius d : ℝ) / d * realHarmonic (Q / d) -
     (ArithmeticFunction.moebius d : ℝ) / d *
      (Real.log ((Q : ℝ) / d) + Real.eulerMascheroniConstant))| =
    |∑ d ∈ W.divisors,
     (ArithmeticFunction.moebius d : ℝ) / d *
      (realHarmonic (Q / d) - Real.log ((Q : ℝ) / d) -
       Real.eulerMascheroniConstant)| := by
   congr 1
   apply Finset.sum_congr rfl
   intro d hd
   ring
  _ ≤ ∑ d ∈ W.divisors,
    |(ArithmeticFunction.moebius d : ℝ) / d *
     (realHarmonic (Q / d) - Real.log ((Q : ℝ) / d) -
      Real.eulerMascheroniConstant)| :=
   Finset.abs_sum_le_sum_abs _ _
  _ ≤ ∑ d ∈ W.divisors,
    ((2 : ℝ) / Q + Real.log 2 / d) := by
   apply Finset.sum_le_sum
   intro d hd
   have hdPos := Nat.pos_of_mem_divisors hd
   have hdW := Nat.le_of_dvd hW (Nat.dvd_of_mem_divisors hd)
   have hdQ : d ≤ Q := hdW.trans hWQ
   have hquotPos : 0 < Q / d := Nat.div_pos hdQ hdPos
   have hEuler :=
    zbM0 hquotPos
   have hFloor := zbc0 hdPos hdQ
   have hTotal :
     |realHarmonic (Q / d) - Real.log ((Q : ℝ) / d) -
       Real.eulerMascheroniConstant| ≤
      (1 : ℝ) / (Q / d : ℕ) + Real.log 2 := by
    calc
     |realHarmonic (Q / d) - Real.log ((Q : ℝ) / d) -
       Real.eulerMascheroniConstant| =
       |(realHarmonic (Q / d) - Real.log (Q / d : ℕ) -
         Real.eulerMascheroniConstant) +
        (Real.log (Q / d : ℕ) - Real.log ((Q : ℝ) / d))| := by
      congr 1
      ring
     _ ≤ |realHarmonic (Q / d) - Real.log (Q / d : ℕ) -
         Real.eulerMascheroniConstant| +
        |Real.log (Q / d : ℕ) - Real.log ((Q : ℝ) / d)| :=
      abs_add_le _ _
     _ ≤ (1 : ℝ) / (Q / d : ℕ) + Real.log 2 :=
      add_le_add hEuler hFloor
   have hmuInt := ArithmeticFunction.abs_moebius_le_one (n := d)
   have hmu : |(ArithmeticFunction.moebius d : ℝ)| ≤ 1 := by
    exact_mod_cast hmuInt
   have hdReal : (0 : ℝ) < d := by exact_mod_cast hdPos
   have hweight :
     |(ArithmeticFunction.moebius d : ℝ) / d| ≤ (1 : ℝ) / d := by
    rw [abs_div, abs_of_pos hdReal]
    exact div_le_div_of_nonneg_right hmu hdReal.le
   have hQlt : Q < (Q / d + 1) * d := by
    have hmod := Nat.mod_lt Q hdPos
    have hdecomp := Nat.div_add_mod Q d
    calc
     Q = d * (Q / d) + Q % d := hdecomp.symm
     _ < d * (Q / d) + d := Nat.add_lt_add_left hmod _
     _ = (Q / d + 1) * d := by ring
   have hsuccLe : Q / d + 1 ≤ 2 * (Q / d) := by omega
   have hQle : Q ≤ 2 * (d * (Q / d)) := by
    nlinarith [hQlt, Nat.mul_le_mul_right d hsuccLe]
   have hprodPos : (0 : ℝ) < d * (Q / d : ℕ) := by
    exact_mod_cast Nat.mul_pos hdPos hquotPos
   have hQReal : (0 : ℝ) < Q := by exact_mod_cast hQ
   have hHarmonic :
     (1 : ℝ) / d * ((1 : ℝ) / (Q / d : ℕ)) ≤ (2 : ℝ) / Q := by
    calc
     (1 : ℝ) / d * ((1 : ℝ) / (Q / d : ℕ)) =
       (1 : ℝ) / ((d : ℝ) * (Q / d : ℕ)) := by field_simp
     _ ≤ (2 : ℝ) / Q := by
      rw [div_le_div_iff₀ hprodPos hQReal]
      norm_num
      exact_mod_cast hQle
   rw [abs_mul]
   calc
    |(ArithmeticFunction.moebius d : ℝ) / d| *
      |realHarmonic (Q / d) - Real.log ((Q : ℝ) / d) -
       Real.eulerMascheroniConstant| ≤
      (1 : ℝ) / d *
       ((1 : ℝ) / (Q / d : ℕ) + Real.log 2) := by
     exact mul_le_mul hweight hTotal (abs_nonneg _) (by positivity)
    _ = ((1 : ℝ) / d * ((1 : ℝ) / (Q / d : ℕ))) +
      Real.log 2 / d := by ring
    _ ≤ (2 : ℝ) / Q + Real.log 2 / d :=
     add_le_add hHarmonic le_rfl
  _ = 2 * (W.divisors.card : ℝ) / Q +
    Real.log 2 * ∑ d ∈ W.divisors, (1 : ℝ) / d := by
   rw [Finset.sum_add_distrib, Finset.mul_sum]
   simp only [Finset.sum_const, nsmul_eq_mul]
   congr 1
   ·ring
   ·apply Finset.sum_congr rfl
    intro d hd
    ring
end BoundedGaps.Maynard
end
end
section
noncomputable section
namespace BoundedGaps.Maynard
open scoped BigOperators
def zn0 (p : ℕ) : ℝ :=
 (1 : ℝ) / (Nat.totient p : ℝ) ^ 2
lemma zU0 (p : ℕ) :
  0 ≤ zn0 p := by
 unfold zn0
 positivity
def zE0 (D Q : ℕ) : Finset ℕ :=
 (Finset.Icc (D + 1) Q).filter Nat.Prime
lemma zck0 (D Q : ℕ) :
  (∑ p ∈ zE0 D Q, zn0 p) =
   zD0 D (Q + 1) := by
 unfold zE0 zn0
  zD0
 congr 2
lemma zcl0
  {D Q : ℕ} (hD : 0 < D) :
  (∑ p ∈ zE0 D Q, zn0 p) ≤
   8 / (D : ℝ) := by
 rw [zck0]
 exact zbK0 hD
end BoundedGaps.Maynard
end
end
section
noncomputable section
namespace BoundedGaps.Maynard
open Finset Nat ArithmeticFunction
lemma zV0
  (W : ℕ) {p : ℕ} (hp : p.Prime) :
  zb0 W (p ^ 2) =
   if p ∣ W then 0 else -(1 : ℝ) / ((p : ℝ) * (p - 1 : ℕ)) := by
 by_cases hpW : p ∣ W
 ·rw [if_pos hpW,
   zbZ0 W hp hpW]
 ·rw [if_neg hpW]
  unfold zb0
  rw [ArithmeticFunction.mul_apply,
   sum_divisorsAntidiagonal (fun x y =>
    zm0 W x * zr0 W y)]
  have hdiv : (p ^ 2).divisors = {1, p, p ^ 2} := by
   ext d
   simp only [Nat.mem_divisors]
   simp [Finset.mem_insert, Finset.mem_singleton]
   rw [dvd_prime_pow hp]
   simp [hp.ne_zero]
   constructor
   ·rintro ⟨k, hk, rfl⟩
    interval_cases k <;> simp
   ·rintro (rfl | rfl | rfl)
    ·exact ⟨0, by norm_num, by simp⟩
    ·exact ⟨1, by norm_num, by simp⟩
    ·exact ⟨2, by norm_num, rfl⟩
  have h1p2 : (1 : ℕ) ∉ ({p, p ^ 2} : Finset ℕ) := by
   simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
   constructor
   ·exact hp.ne_one.symm
   ·intro h
    have hpOne : (1 : ℝ) < p := by exact_mod_cast hp.one_lt
    have h' : (1 : ℝ) = p ^ 2 := by exact_mod_cast h
    nlinarith
  have hpP2 : p ∉ ({p ^ 2} : Finset ℕ) := by
   simp only [Finset.mem_singleton]
   intro h
   have hpTwo : (2 : ℝ) ≤ p := by exact_mod_cast hp.two_le
   have h' : (p : ℝ) = p ^ 2 := by exact_mod_cast h
   nlinarith
  rw [hdiv, Finset.sum_insert h1p2, Finset.sum_insert hpP2,
   Finset.sum_singleton]
  rw [zk0,
   zk0,
   zk0,
   zo0, zo0,
   zo0]
  have hp2divp : p ^ 2 / p = p := by
   rw [pow_two]
   exact Nat.mul_div_cancel_left _ hp.pos
  have hpc : Nat.Coprime p W := hp.coprime_iff_not_dvd.mpr hpW
  have hpc2 : Nat.Coprime (p ^ 2) W :=
   (Nat.coprime_pow_left_iff (by norm_num : 0 < 2) p W).mpr hpc
  have hs1 : Squarefree 1 ∧ Nat.Coprime 1 W := by
   exact ⟨by norm_num, Nat.coprime_one_left W⟩
  have hsP : Squarefree p ∧ Nat.Coprime p W := ⟨hp.squarefree, hpc⟩
  have hsq2 : ¬Squarefree (p ^ 2) := by
   rw [squarefree_pow_iff hp.ne_one (by norm_num)]
   omega
  have hnpSq2 : ¬(Squarefree (p ^ 2) ∧ Nat.Coprime (p ^ 2) W) :=
   fun h => hsq2 h.1
  simp only [Nat.div_one, hp2divp, Nat.div_self (pow_pos hp.pos 2)]
  simp only [if_neg one_ne_zero, if_pos hs1, if_neg hp.ne_zero,
   if_pos hsP, if_neg hnpSq2, if_pos hpc, if_pos hpc2,
   if_pos (Nat.coprime_one_left W)]
  rw [ArithmeticFunction.moebius_apply_prime hp,
   ArithmeticFunction.moebius_apply_prime_pow hp (by norm_num)]
  rw [if_neg (show (2 : ℕ) ≠ 1 by norm_num)]
  have hpow2 : p ^ 2 ≠ 0 := pow_ne_zero 2 hp.ne_zero
  simp only [if_neg hpow2]
  norm_num [Nat.totient_prime hp]
  rw [Nat.cast_sub hp.one_le]
  have hpR : (p : ℝ) ≠ 0 := by exact_mod_cast hp.ne_zero
  have hpM : (p : ℝ) - 1 ≠ 0 := by
   have hpOne : (1 : ℝ) < p := by exact_mod_cast hp.one_lt
   nlinarith
  field_simp [hpR, hpM]
end BoundedGaps.Maynard
end
end
section
noncomputable section
namespace BoundedGaps.Maynard
open Finset Nat ArithmeticFunction
open scoped BigOperators
private lemma zcm0
  (W : ℕ) {p : ℕ} (hp : p.Prime) :
  Summable (fun i : ℕ => |zb0 W (p ^ i)|) := by
 apply summable_of_ne_finset_zero (s := Finset.range 3)
 intro i hi
 simp only [Finset.mem_range, not_lt] at hi
 rw [zJ0 W hp hi]
 simp
private lemma zcn0
  {p : ℕ} (hp : p.Prime) :
  (1 : ℝ) / ((p : ℝ) * (p - 1 : ℕ)) ≤ zn0 p := by
 rw [zn0, Nat.totient_prime hp, Nat.cast_sub hp.one_le]
 have hpR : (0 : ℝ) < p := by exact_mod_cast hp.pos
 have hpOne : (1 : ℝ) < p := by exact_mod_cast hp.one_lt
 have hpM : (0 : ℝ) < (p : ℝ) - 1 := by linarith
 simp only [Nat.cast_one]
 rw [div_le_div_iff₀ (mul_pos hpR hpM) (sq_pos_of_pos hpM)]
 nlinarith
private lemma zco0
  (W : ℕ) {p : ℕ} (hp : p.Prime) :
  (∑' i : ℕ, |zb0 W (p ^ i)|) ≤
   1 + 2 * zn0 p := by
 rw [tsum_eq_sum (s := Finset.range 3) (fun i hi => by
  simp only [Finset.mem_range, not_lt] at hi
  rw [zJ0 W hp hi]
  simp)]
 rw [Finset.sum_range_succ, Finset.sum_range_succ,
  Finset.sum_range_succ, Finset.sum_range_zero]
 simp only [pow_zero, pow_one]
 rw [zS0 W hp,
  zV0 W hp]
 have hOne : zb0 W 1 = 1 :=
  (zv0 W).map_one
 rw [hOne, abs_one]
 by_cases hpW : p ∣ W
 ·simp [hpW, zU0]
 ·rw [if_neg hpW, if_neg hpW]
  have ha : 0 ≤ (1 : ℝ) / ((p : ℝ) * (p - 1 : ℕ)) := by
   positivity
  have hpMNat : 0 < p - 1 := Nat.sub_pos_of_lt hp.one_lt
  have hpMCast : (0 : ℝ) < (p - 1 : ℕ) := by exact_mod_cast hpMNat
  have hden : 0 < (p : ℝ) * (p - 1 : ℕ) := by
   exact mul_pos (by exact_mod_cast hp.pos) hpMCast
  have habs : |-(1 : ℝ) / ((p : ℝ) * (p - 1 : ℕ))| =
    (1 : ℝ) / ((p : ℝ) * (p - 1 : ℕ)) := by
   rw [abs_div, abs_neg, abs_one, abs_of_pos hden]
  rw [abs_of_nonneg ha, habs]
  nlinarith [zcn0 hp]
private lemma zcp0 (N : ℕ) :
  (∑ p ∈ N.primesBelow, zn0 p) ≤ 8 := by
 have hsub : N.primesBelow ⊆ zE0 1 N := by
  intro p hp
  have hprime := Nat.prime_of_mem_primesBelow hp
  have hlt := Nat.lt_of_mem_primesBelow hp
  unfold zE0
  rw [Finset.mem_filter, Finset.mem_Icc]
  exact ⟨⟨hprime.two_le, hlt.le⟩, hprime⟩
 calc
  (∑ p ∈ N.primesBelow, zn0 p) ≤
    ∑ p ∈ zE0 1 N, zn0 p := by
   apply Finset.sum_le_sum_of_subset_of_nonneg hsub
   intro p hp hpNot
   exact zU0 p
  _ ≤ 8 := by
   simpa using zcl0 (D := 1) (Q := N) (by norm_num)
private lemma zcq0
  (W N : ℕ) :
  (∏ p ∈ N.primesBelow,
    ∑' i : ℕ, |zb0 W (p ^ i)|) ≤
   Real.exp 16 := by
 calc
  (∏ p ∈ N.primesBelow,
    ∑' i : ℕ, |zb0 W (p ^ i)|) ≤
    ∏ p ∈ N.primesBelow, (1 + 2 * zn0 p) := by
   apply Finset.prod_le_prod
   ·intro p hp
    exact tsum_nonneg fun _ => abs_nonneg _
   ·intro p hp
    exact zco0 W
     (Nat.prime_of_mem_primesBelow hp)
  _ ≤ Real.exp (∑ p ∈ N.primesBelow,
    2 * zn0 p) := by
   exact Real.prod_one_add_le_exp_sum _ fun p =>
    mul_nonneg (by norm_num) (zU0 p)
  _ ≤ Real.exp 16 := by
   apply Real.exp_le_exp.mpr
   rw [← Finset.mul_sum]
   nlinarith [zcp0 N]
lemma zbe0 (W N : ℕ) :
  (∑ n ∈ Finset.range N, |zb0 W n|) ≤
   Real.exp 16 := by
 let f : ℕ → ℝ := fun n => |zb0 W n|
 have hf1 : f 1 = 1 := by
  simp [f, (zv0 W).map_one]
 have hmul : ∀ {m n : ℕ}, Nat.Coprime m n → f (m * n) = f m * f n := by
  intro m n hmn
  simp only [f,
   (zv0 W).map_mul_of_coprime hmn,
   abs_mul]
 have hlocal : ∀ {p : ℕ}, p.Prime →
   Summable (fun i : ℕ => ‖f (p ^ i)‖) := by
  intro p hp
  simpa [f, Real.norm_eq_abs] using
   zcm0 W hp
 have hEuler :=
  EulerProduct.summable_and_hasSum_smoothNumbers_prod_primesBelow_tsum
   hf1 hmul hlocal N
 have hIndicator : Summable (N.smoothNumbers.indicator f) :=
  summable_subtype_iff_indicator.mp hEuler.2.summable
 calc
  (∑ n ∈ Finset.range N, |zb0 W n|) =
    ∑ n ∈ Finset.range N, f n := by rfl
  _ ≤ ∑ n ∈ Finset.range N, N.smoothNumbers.indicator f n := by
   apply Finset.sum_le_sum
   intro n hn
   by_cases hn0 : n = 0
   ·subst n
    rw [Set.indicator_of_notMem (fun h =>
     (Nat.ne_zero_of_mem_smoothNumbers h) rfl)]
    simp [f]
   ·rw [Set.indicator_of_mem
     (Nat.mem_smoothNumbers_of_lt (Nat.pos_of_ne_zero hn0)
      (Finset.mem_range.mp hn))]
  _ ≤ ∑' n : ℕ, N.smoothNumbers.indicator f n := by
   apply hIndicator.sum_le_tsum
   intro n hn
   by_cases hmem : n ∈ N.smoothNumbers
   ·rw [Set.indicator_of_mem hmem]
    exact abs_nonneg _
   ·rw [Set.indicator_of_notMem hmem]
  _ = ∑' n : N.smoothNumbers, f n :=
   (tsum_subtype N.smoothNumbers f).symm
  _ = ∏ p ∈ N.primesBelow, ∑' i : ℕ, f (p ^ i) :=
   hEuler.2.tsum_eq
  _ ≤ Real.exp 16 :=
   zcq0 W N
lemma zF0 (W : ℕ) :
  Summable (fun n : ℕ => |zb0 W n|) := by
 apply summable_of_sum_range_le (fun n => abs_nonneg _)
 exact zbe0 W
lemma zbf0 (W : ℕ) :
  (∑' n : ℕ, |zb0 W n|) ≤ Real.exp 16 := by
 exact Real.tsum_le_of_sum_range_le (fun n => abs_nonneg _)
  (zbe0 W)
end BoundedGaps.Maynard
end
end
section
noncomputable section
namespace BoundedGaps.Maynard
open Finset Nat ArithmeticFunction Real
open scoped BigOperators
private noncomputable def zd0 (W n : ℕ) : ℝ :=
 |zb0 W n| * (n : ℝ) ^ (1 / 4 : ℝ)
private lemma zcr0 (W : ℕ) {m n : ℕ}
  (hmn : Nat.Coprime m n) :
  zd0 W (m * n) =
   zd0 W m * zd0 W n := by
 unfold zd0
 rw [(zv0 W).map_mul_of_coprime hmn,
  abs_mul, Nat.cast_mul, Real.mul_rpow (by positivity) (by positivity)]
 ring
private lemma zcs0 {p : ℕ} (hp : p.Prime) :
  (1 : ℝ) / ((p : ℝ) * (p - 1 : ℕ)) ≤ 2 / (p : ℝ) ^ 2 := by
 have hpR : (0 : ℝ) < p := by exact_mod_cast hp.pos
 have hpPred : (0 : ℝ) < (p - 1 : ℕ) := by
  exact_mod_cast Nat.sub_pos_of_lt hp.one_lt
 have hpred : (p : ℝ) ≤ 2 * (p - 1 : ℕ) := by
  rw [Nat.cast_sub hp.one_le]
  have hpTwo : (2 : ℝ) ≤ p := by exact_mod_cast hp.two_le
  norm_num only [Nat.cast_one]
  linarith
 rw [div_le_div_iff₀ (mul_pos hpR hpPred) (sq_pos_of_pos hpR)]
 nlinarith
private lemma zct0 {p : ℕ} (hp : p.Prime) :
  ((1 : ℝ) / ((p : ℝ) * (p - 1 : ℕ))) *
    (p : ℝ) ^ (1 / 2 : ℝ) ≤
   2 / (p : ℝ) ^ (3 / 2 : ℝ) := by
 have hpR : (0 : ℝ) < p := by exact_mod_cast hp.pos
 have hpow : (p : ℝ) ^ (1 / 2 : ℝ) * (p : ℝ) ^ (3 / 2 : ℝ) =
   (p : ℝ) ^ 2 := by
  rw [← Real.rpow_add hpR]
  norm_num [Real.rpow_two]
 rw [le_div_iff₀ (Real.rpow_pos_of_pos hpR _)]
 calc
  ((1 : ℝ) / ((p : ℝ) * (p - 1 : ℕ))) *
     (p : ℝ) ^ (1 / 2 : ℝ) * (p : ℝ) ^ (3 / 2 : ℝ) =
    ((1 : ℝ) / ((p : ℝ) * (p - 1 : ℕ))) * (p : ℝ) ^ 2 := by
   rw [mul_assoc, hpow]
  _ ≤ (2 / (p : ℝ) ^ 2) * (p : ℝ) ^ 2 := by
   exact mul_le_mul_of_nonneg_right (zcs0 hp) (sq_nonneg _)
  _ = 2 := by field_simp
private lemma zcu0
  (W : ℕ) {p : ℕ} (hp : p.Prime) :
  (∑' i : ℕ, zd0 W (p ^ i)) ≤
   1 + 4 / (p : ℝ) ^ (3 / 2 : ℝ) := by
 rw [tsum_eq_sum (s := Finset.range 3) (fun i hi => by
  simp only [Finset.mem_range, not_lt] at hi
  unfold zd0
  rw [zJ0 W hp hi]
  simp)]
 rw [Finset.sum_range_succ, Finset.sum_range_succ,
  Finset.sum_range_succ, Finset.sum_range_zero]
 simp only [pow_zero, pow_one]
 unfold zd0
 rw [zS0 W hp,
  zV0 W hp]
 have hOne : zb0 W 1 = 1 :=
  (zv0 W).map_one
 rw [hOne, abs_one]
 norm_num
 by_cases hpW : p ∣ W
 ·simp [hpW]
  positivity
 ·rw [if_neg hpW, if_neg hpW]
  have hpMNat : 0 < p - 1 := Nat.sub_pos_of_lt hp.one_lt
  have hpMCast : (0 : ℝ) < (p - 1 : ℕ) := by exact_mod_cast hpMNat
  have ha : 0 ≤ (1 : ℝ) / ((p : ℝ) * (p - 1 : ℕ)) := by
   exact (div_nonneg (by norm_num) (le_of_lt (mul_pos
    (by exact_mod_cast hp.pos) hpMCast)))
  have hpR : (0 : ℝ) < p := by exact_mod_cast hp.pos
  have hden : 0 < (p : ℝ) * (p - 1 : ℕ) := mul_pos hpR hpMCast
  have hprimeCoeff :
    |((p - 1 : ℕ) : ℝ)⁻¹ * (p : ℝ)⁻¹| =
     (1 : ℝ) / ((p : ℝ) * (p - 1 : ℕ)) := by
   rw [abs_of_nonneg (mul_nonneg (inv_nonneg.mpr (le_of_lt hpMCast))
    (inv_nonneg.mpr (le_of_lt hpR)))]
   field_simp [ne_of_gt hpMCast, ne_of_gt hpR]
  have habs : |-(1 : ℝ) / ((p : ℝ) * (p - 1 : ℕ))| =
    (1 : ℝ) / ((p : ℝ) * (p - 1 : ℕ)) := by
   rw [abs_div, abs_neg, abs_one, abs_of_pos hden]
  rw [hprimeCoeff, habs]
  have hpOne : (1 : ℝ) ≤ p := by exact_mod_cast hp.one_le
  have hquarter : (p : ℝ) ^ (1 / 4 : ℝ) ≤ (p : ℝ) ^ (1 / 2 : ℝ) :=
   Real.rpow_le_rpow_of_exponent_le hpOne (by norm_num)
  have hsquare : ((p : ℝ) ^ 2) ^ (1 / 4 : ℝ) =
    (p : ℝ) ^ (1 / 2 : ℝ) := by
   rw [← Real.rpow_natCast_mul (by positivity : (0 : ℝ) ≤ p) 2 (1 / 4 : ℝ)]
   norm_num
  rw [hsquare]
  have hquarter' := mul_le_mul_of_nonneg_left hquarter ha
  have hhalf := zct0 hp
  calc
   1 + (1 / ((p : ℝ) * (p - 1 : ℕ))) * (p : ℝ) ^ (1 / 4 : ℝ) +
     (1 / ((p : ℝ) * (p - 1 : ℕ))) * (p : ℝ) ^ (1 / 2 : ℝ) ≤
     1 + (1 / ((p : ℝ) * (p - 1 : ℕ))) * (p : ℝ) ^ (1 / 2 : ℝ) +
      (1 / ((p : ℝ) * (p - 1 : ℕ))) * (p : ℝ) ^ (1 / 2 : ℝ) := by
    linarith
   _ ≤ 1 + (2 / (p : ℝ) ^ (3 / 2 : ℝ)) +
     (2 / (p : ℝ) ^ (3 / 2 : ℝ)) := by
    linarith
   _ = 1 + 4 / (p : ℝ) ^ (3 / 2 : ℝ) := by ring
noncomputable def zi0 : ℝ :=
 Real.exp (∑' n : ℕ, 4 / (n : ℝ) ^ (3 / 2 : ℝ))
private lemma zcv0 :
  Summable (fun n : ℕ => 4 / (n : ℝ) ^ (3 / 2 : ℝ)) := by
 simpa [div_eq_mul_inv] using
  ((Real.summable_one_div_nat_rpow
   (p := (3 / 2 : ℝ))).mpr (by norm_num)).mul_left 4
private lemma zcw0 (W N : ℕ) :
  (∏ p ∈ N.primesBelow, ∑' i : ℕ, zd0 W (p ^ i)) ≤
   zi0 := by
 calc
  (∏ p ∈ N.primesBelow, ∑' i : ℕ, zd0 W (p ^ i)) ≤
    ∏ p ∈ N.primesBelow, (1 + 4 / (p : ℝ) ^ (3 / 2 : ℝ)) := by
   apply Finset.prod_le_prod
   ·intro p hp
    exact tsum_nonneg fun i => by
     unfold zd0
     positivity
   ·intro p hp
    exact zcu0 W
     (Nat.prime_of_mem_primesBelow hp)
  _ ≤ Real.exp (∑ p ∈ N.primesBelow,
    4 / (p : ℝ) ^ (3 / 2 : ℝ)) := by
   exact Real.prod_one_add_le_exp_sum _ fun p => by positivity
  _ ≤ zi0 := by
   unfold zi0
   apply Real.exp_le_exp.mpr
   exact (zcv0.sum_le_tsum
    (N.primesBelow) (fun n hn => by positivity))
private lemma zcx0 (W N : ℕ) :
  (∑ n ∈ Finset.range N, zd0 W n) ≤
   zi0 := by
 have hf1 : zd0 W 1 = 1 := by
  simp [zd0,
   (zv0 W).map_one]
 have hmul : ∀ {m n : ℕ}, Nat.Coprime m n →
   zd0 W (m * n) =
    zd0 W m * zd0 W n := by
  intro m n hmn
  exact zcr0 W hmn
 have hlocal : ∀ {p : ℕ}, p.Prime →
   Summable (fun i : ℕ => ‖zd0 W (p ^ i)‖) := by
  intro p hp
  apply summable_of_ne_finset_zero (s := Finset.range 3)
  intro i hi
  simp only [Finset.mem_range, not_lt] at hi
  unfold zd0
  rw [zJ0 W hp hi]
  simp
 have hEuler :=
  EulerProduct.summable_and_hasSum_smoothNumbers_prod_primesBelow_tsum
   hf1 hmul hlocal N
 have hIndicator :
   Summable (N.smoothNumbers.indicator (zd0 W)) :=
  summable_subtype_iff_indicator.mp hEuler.2.summable
 calc
  (∑ n ∈ Finset.range N, zd0 W n) ≤
    ∑ n ∈ Finset.range N,
     N.smoothNumbers.indicator (zd0 W) n := by
   apply Finset.sum_le_sum
   intro n hn
   by_cases hn0 : n = 0
   ·subst n
    rw [Set.indicator_of_notMem (fun h =>
     (Nat.ne_zero_of_mem_smoothNumbers h) rfl)]
    simp [zd0]
   ·rw [Set.indicator_of_mem
     (Nat.mem_smoothNumbers_of_lt (Nat.pos_of_ne_zero hn0)
      (Finset.mem_range.mp hn))]
  _ ≤ ∑' n : ℕ,
    N.smoothNumbers.indicator (zd0 W) n := by
   apply hIndicator.sum_le_tsum
   intro n hn
   by_cases hmem : n ∈ N.smoothNumbers
   ·rw [Set.indicator_of_mem hmem]
    unfold zd0
    positivity
   ·rw [Set.indicator_of_notMem hmem]
  _ = ∑' n : N.smoothNumbers, zd0 W n :=
   (tsum_subtype N.smoothNumbers (zd0 W)).symm
  _ = ∏ p ∈ N.primesBelow,
    ∑' i : ℕ, zd0 W (p ^ i) := hEuler.2.tsum_eq
  _ ≤ zi0 :=
   zcw0 W N
private lemma zcy0 (W N : ℕ) :
  (∑ n ∈ Finset.range N, zd0 W n) ≤
   zi0 :=
 zcx0 W N
lemma zbg0 (W N : ℕ) :
  (∑ n ∈ Finset.range N,
   |zb0 W n| * Real.log n) ≤
   4 * zi0 := by
 calc
  (∑ n ∈ Finset.range N,
    |zb0 W n| * Real.log n) ≤
    ∑ n ∈ Finset.range N, 4 * zd0 W n := by
   apply Finset.sum_le_sum
   intro n hn
   unfold zd0
   have hlog := Real.log_natCast_le_rpow_div n
    (by norm_num : (0 : ℝ) < 1 / 4)
   have hlog' : Real.log n ≤ 4 * (n : ℝ) ^ (1 / 4 : ℝ) := by
    calc
     Real.log n ≤ (n : ℝ) ^ (1 / 4 : ℝ) / (1 / 4 : ℝ) := hlog
     _ = 4 * (n : ℝ) ^ (1 / 4 : ℝ) := by ring
   calc
    |zb0 W n| * Real.log n ≤
      |zb0 W n| *
       (4 * (n : ℝ) ^ (1 / 4 : ℝ)) :=
     mul_le_mul_of_nonneg_left hlog' (abs_nonneg _)
    _ = 4 * zd0 W n := by
     unfold zd0
     ring
  _ = 4 * (∑ n ∈ Finset.range N, zd0 W n) := by
   rw [Finset.mul_sum]
  _ ≤ 4 * zi0 := by
   exact mul_le_mul_of_nonneg_left
    (zcy0 W N) (by norm_num)
lemma zW0 (W : ℕ) :
  Summable (fun n : ℕ =>
   |zb0 W n| * Real.log n) := by
 apply summable_of_sum_range_le
 ·intro n
  exact mul_nonneg (abs_nonneg _) (Real.log_natCast_nonneg n)
 ·exact zbg0 W
lemma zbh0 (W : ℕ) :
  (∑' n : ℕ,
   |zb0 W n| * Real.log n) ≤
   4 * zi0 := by
 exact Real.tsum_le_of_sum_range_le
  (fun n => mul_nonneg (abs_nonneg _) (Real.log_natCast_nonneg n))
  (zbg0 W)
end BoundedGaps.Maynard
end
end
section
noncomputable section
namespace BoundedGaps.Maynard
open Finset Nat ArithmeticFunction Real
open scoped BigOperators ArithmeticFunction.Moebius
private lemma zcz0
  (W : ℕ) {p : ℕ} (hp : p.Prime) :
  (∑' i : ℕ, zb0 W (p ^ i)) = 1 := by
 rw [tsum_eq_sum (s := Finset.range 3) (fun i hi => by
  simp only [Finset.mem_range, not_lt] at hi
  rw [zJ0 W hp hi]
)]
 rw [Finset.sum_range_succ, Finset.sum_range_succ,
  Finset.sum_range_succ, Finset.sum_range_zero]
 simp only [pow_zero, pow_one]
 rw [zS0 W hp,
  zV0 W hp]
 have hOne : zb0 W 1 = 1 :=
  (zv0 W).map_one
 rw [hOne]
 by_cases hpW : p ∣ W
 ·simp [hpW]
 ·rw [if_neg hpW, if_neg hpW]
  norm_num
  field_simp
  ring
lemma zcA0 (W : ℕ) :
  (∑' n : ℕ, zb0 W n) = 1 := by
 have hsum : Summable (fun n : ℕ =>
   ‖zb0 W n‖) := by
  simpa [Real.norm_eq_abs] using zF0 W
 have hEuler :=
  (zv0 W).eulerProduct_tprod hsum
 rw [← hEuler]
 have hprod :
   (∏' p : Nat.Primes,
    ∑' i : ℕ, zb0 W ((p : ℕ) ^ i)) =
    ∏' p : Nat.Primes, (1 : ℝ) := by
  apply tprod_congr
  intro p
  exact zcz0 W p.property
 rw [hprod]
 simp
lemma zcB0
  {W Q d : ℕ} (hd : 0 < d) (hdQ : d ≤ Q) :
  zc0 W Q - zc0 W (Q / d) ≤
   1 + Real.log d := by
 unfold zc0
 let S : Finset ℕ := (Finset.Icc 1 Q).filter (Nat.Coprime · W)
 let T : Finset ℕ := (Finset.Icc 1 (Q / d)).filter (Nat.Coprime · W)
 have hQT : Q / d ≤ Q := Nat.div_le_self Q d
 have hsub : T ⊆ S := by
  intro n hn
  simp only [T, S, Finset.mem_filter, Finset.mem_Icc] at hn ⊢
  exact ⟨⟨hn.1.1, hn.1.2.trans hQT⟩, hn.2⟩
 have hdiff := Finset.sum_sdiff (s₁ := T) (s₂ := S)
  (f := fun n : ℕ => (1 : ℝ) / n) hsub
 have hsumDiff :
   (∑ n ∈ S, (1 : ℝ) / n) - ∑ n ∈ T, (1 : ℝ) / n =
    ∑ n ∈ S \ T, (1 : ℝ) / n := by
  linarith
 have hsdiffSub : S \ T ⊆ Finset.Icc 1 Q \ Finset.Icc 1 (Q / d) := by
  intro n hn
  simp only [S, T, Finset.mem_sdiff, Finset.mem_filter, Finset.mem_Icc] at hn ⊢
  exact ⟨hn.1.1, fun hnB => hn.2 ⟨hnB, hn.1.2⟩⟩
 have htail :
   (∑ n ∈ S \ T, (1 : ℝ) / n) ≤
    (∑ n ∈ Finset.Icc 1 Q, (1 : ℝ) / n) -
     ∑ n ∈ Finset.Icc 1 (Q / d), (1 : ℝ) / n := by
  have hIcc : Finset.Icc 1 (Q / d) ⊆ Finset.Icc 1 Q := by
   intro n hn
   simp only [Finset.mem_Icc] at hn ⊢
   exact ⟨hn.1, hn.2.trans hQT⟩
  have hIccDiff := Finset.sum_sdiff (s₁ := Finset.Icc 1 (Q / d))
   (s₂ := Finset.Icc 1 Q) (f := fun n : ℕ => (1 : ℝ) / n) hIcc
  have hsumIcc :
    (∑ n ∈ Finset.Icc 1 Q, (1 : ℝ) / n) -
      ∑ n ∈ Finset.Icc 1 (Q / d), (1 : ℝ) / n =
     ∑ n ∈ Finset.Icc 1 Q \ Finset.Icc 1 (Q / d), (1 : ℝ) / n := by
   linarith
  rw [hsumIcc]
  apply Finset.sum_le_sum_of_subset_of_nonneg hsdiffSub
  intro n hn hnNot
  positivity
 have hharmonicDiff :
   (∑ n ∈ Finset.Icc 1 Q, (1 : ℝ) / n) -
     ∑ n ∈ Finset.Icc 1 (Q / d), (1 : ℝ) / n =
    (harmonic Q : ℝ) - harmonic (Q / d) := by
  rw [harmonic_eq_sum_Icc, harmonic_eq_sum_Icc]
  simp only [Rat.cast_sum, Rat.cast_inv, Rat.cast_natCast, one_div]
 have hQpos : 0 < Q := lt_of_lt_of_le hd hdQ
 have hMpos : 0 < Q / d + 1 := Nat.succ_pos _
 have hlogQ : (harmonic Q : ℝ) ≤ 1 + Real.log Q := by
  exact harmonic_le_one_add_log Q
 have hlogM : Real.log ((Q / d : ℕ) + 1) ≤ harmonic (Q / d) := by
  simpa only [Nat.cast_add, Nat.cast_one] using log_add_one_le_harmonic (Q / d)
 have hratio : Real.log Q - Real.log ((Q / d : ℕ) + 1) ≤ Real.log d := by
  have hlt : Q < (Q / d) * d + d := Nat.lt_div_mul_add hd
  have hleNat : Q ≤ ((Q / d) + 1) * d := by
   simpa [Nat.add_mul] using hlt.le
  have hle : (Q : ℝ) / ((Q / d : ℕ) + 1) ≤ d := by
   rw [div_le_iff₀ (by exact_mod_cast hMpos)]
   have hleNat' : Q ≤ d * ((Q / d) + 1) := by
    simpa [mul_comm] using hleNat
   exact_mod_cast hleNat'
  have hlogle := Real.strictMonoOn_log.monotoneOn
   (show (0 : ℝ) < (Q : ℝ) / ((Q / d : ℕ) + 1) by
    exact div_pos (by exact_mod_cast hQpos) (by exact_mod_cast hMpos))
   (show (0 : ℝ) < d by exact_mod_cast hd) hle
  rw [Real.log_div (by exact_mod_cast hQpos.ne')
   (by exact_mod_cast hMpos.ne')] at hlogle
  exact hlogle
 calc
  zc0 W Q - zc0 W (Q / d) ≤
    (harmonic Q : ℝ) - harmonic (Q / d) := by
   calc
    _ = ∑ n ∈ S \ T, (1 : ℝ) / n := hsumDiff
    _ ≤ (∑ n ∈ Finset.Icc 1 Q, (1 : ℝ) / n) -
      ∑ n ∈ Finset.Icc 1 (Q / d), (1 : ℝ) / n := htail
    _ = (harmonic Q : ℝ) - harmonic (Q / d) := hharmonicDiff
  _ ≤ 1 + Real.log Q - Real.log ((Q / d : ℕ) + 1) := by linarith
  _ ≤ 1 + Real.log d := by linarith
lemma zcC0 (W Q : ℕ) :
  0 ≤ zc0 W Q := by
 unfold zc0
 apply Finset.sum_nonneg
 intro n hn
 positivity
lemma zcD0 (W Q : ℕ) :
  zc0 W Q ≤ (harmonic Q : ℝ) := by
 unfold zc0
 rw [harmonic_eq_sum_Icc]
 simp only [Rat.cast_sum, Rat.cast_inv, Rat.cast_natCast, one_div]
 apply Finset.sum_le_sum_of_subset_of_nonneg
  (Finset.filter_subset _ _)
 intro n hn hnNot
 positivity
lemma zcE0
  {W A B : ℕ} (hAB : A ≤ B) :
  zc0 W A ≤ zc0 W B := by
 unfold zc0
 apply Finset.sum_le_sum_of_subset_of_nonneg
 ·intro n hn
  simp only [Finset.mem_filter, Finset.mem_Icc] at hn ⊢
  exact ⟨⟨hn.1.1, hn.1.2.trans hAB⟩, hn.2⟩
 ·intro n hn hnNot
  positivity
private lemma zcF0 (W Q : ℕ) :
  (∑ d ∈ Finset.Ioc 0 Q,
   |zb0 W d| * (1 + Real.log d)) ≤
   Real.exp 16 + 4 * zi0 := by
 have hAbs := zF0 W
 have hLog := zW0 W
 have hAbsFinite :
   (∑ d ∈ Finset.Ioc 0 Q, |zb0 W d|) ≤
    Real.exp 16 := by
  exact (hAbs.sum_le_tsum (Finset.Ioc 0 Q) (fun n hn => abs_nonneg _)).trans
   (zbf0 W)
 have hLogFinite :
   (∑ d ∈ Finset.Ioc 0 Q,
    |zb0 W d| * Real.log d) ≤
    4 * zi0 := by
  exact (hLog.sum_le_tsum (Finset.Ioc 0 Q)
   (fun n hn => mul_nonneg (abs_nonneg _) (Real.log_natCast_nonneg n))).trans
   (zbh0 W)
 calc
  (∑ d ∈ Finset.Ioc 0 Q,
    |zb0 W d| * (1 + Real.log d)) =
    (∑ d ∈ Finset.Ioc 0 Q,
     |zb0 W d|) +
     ∑ d ∈ Finset.Ioc 0 Q,
      |zb0 W d| * Real.log d := by
   rw [← Finset.sum_add_distrib]
   apply Finset.sum_congr rfl
   intro d hd
   ring
  _ ≤ Real.exp 16 + 4 * zi0 :=
   add_le_add hAbsFinite hLogFinite
set_option maxHeartbeats 2000000 in
private lemma zcG0 (W Q : ℕ) :
  (1 + Real.log Q) *
    |(∑ d ∈ Finset.Ioc 0 Q, zb0 W d) - 1| ≤
   Real.exp 16 + 4 * zi0 := by
 let S : Set ℕ := {d | d ∈ Finset.Ioc 0 Q}
 let Sc : Set ℕ := Sᶜ
 have hsumC : Summable (fun n : ℕ => zb0 W n) := by
  have hsumNorm : Summable (fun n : ℕ =>
    ‖zb0 W n‖) := by
   simpa [Real.norm_eq_abs] using zF0 W
  exact hsumNorm.of_norm
 have hsumIoc :
   (∑ d ∈ Finset.Ioc 0 Q, zb0 W d) =
    ∑' d : S, zb0 W d := by
  rw [_root_.tsum_subtype]
  rw [tsum_eq_sum (s := Finset.Ioc 0 Q) (fun n hn => by
   rw [Set.indicator_of_notMem]
   intro h
   exact hn (by simpa [S] using h))]
  apply Finset.sum_congr rfl
  intro d hd
  rw [Set.indicator_of_mem]
  exact (by simpa [S] using (Finset.mem_Ioc.mp hd))
 have hsplit :
   (∑' d : S, zb0 W d) +
     ∑' d : Sc, zb0 W d =
    ∑' n : ℕ, zb0 W n := by
  simpa [Sc] using hsumC.tsum_subtype_add_tsum_subtype_compl S
 have htailEq :
   (∑ d ∈ Finset.Ioc 0 Q, zb0 W d) - 1 =
    -(∑' d : Sc, zb0 W d) := by
  rw [hsumIoc]
  linarith [hsplit, zcA0 W]
 have hAbsComp := (zF0 W).subtype Sc
 have hNormComp : Summable (fun d : Sc =>
   ‖zb0 W (d : ℕ)‖) :=
  hAbsComp.congr (fun d => by simp [Real.norm_eq_abs])
 have hcompNorm := norm_tsum_le_tsum_norm
  (f := fun d : Sc => zb0 W (d : ℕ)) hNormComp
 have hFull : Summable (fun n : ℕ =>
   |zb0 W n| * (1 + Real.log n)) := by
  have hA := zF0 W
  have hL := zW0 W
  convert hA.add hL using 1
  ext n
  ring
 have hComp := hFull.subtype Sc
 have hCompBound :
   (∑' d : Sc, |zb0 W d| *
    (1 + Real.log d)) ≤
    Real.exp 16 + 4 * zi0 := by
  have hInj := Summable.tsum_le_tsum_of_inj
   (f := fun d : Sc =>
    |zb0 W (d : ℕ)| *
     (1 + Real.log (d : ℕ)))
   (g := fun n : ℕ =>
    |zb0 W n| * (1 + Real.log n))
   (fun d : Sc => (d : ℕ)) Subtype.coe_injective
   (fun n _ => mul_nonneg (abs_nonneg _) (by positivity))
   (fun d => le_rfl) hComp hFull
  calc
   (∑' d : Sc, |zb0 W d| *
     (1 + Real.log d)) ≤
     ∑' n : ℕ, |zb0 W n| *
      (1 + Real.log n) := hInj
   _ = (∑' n : ℕ, |zb0 W n|) +
     ∑' n : ℕ, |zb0 W n| * Real.log n := by
    rw [← (zF0 W).tsum_add
     (zW0 W)]
    congr 1
    funext n
    ring
   _ ≤ Real.exp 16 + 4 * zi0 :=
    add_le_add (zbf0 W)
     (zbh0 W)
 have hLeft : Summable (fun d : Sc =>
   (1 + Real.log Q) * |zb0 W d|) :=
  hAbsComp.mul_left _
 have hTailTerm :
   (1 + Real.log Q) *
     |∑' d : Sc, zb0 W d| ≤
    ∑' d : Sc, |zb0 W d| *
     (1 + Real.log d) := by
  calc
   (1 + Real.log Q) *
     |∑' d : Sc, zb0 W d| ≤
     (1 + Real.log Q) *
      ∑' d : Sc, |zb0 W d| :=
    mul_le_mul_of_nonneg_left (by simpa [Real.norm_eq_abs] using hcompNorm)
     (by positivity)
   _ = ∑' d : Sc, (1 + Real.log Q) *
     |zb0 W d| :=
    (hAbsComp.tsum_mul_left _).symm
   _ ≤ ∑' d : Sc, |zb0 W d| *
     (1 + Real.log d) := by
    exact hLeft.tsum_le_tsum (fun d => by
     by_cases hd0 : (d : ℕ) = 0
     ·have hc0 : zb0 W (d : ℕ) = 0 := by
       rw [hd0]
       exact (zb0 W).map_zero
      simp [hc0]
     ·have hdQ : Q ≤ (d : ℕ) := by
       have hnot := d.property
       simp only [Sc, S, Set.mem_compl_iff, Set.mem_ofPred_eq,
        Finset.mem_Ioc, not_and] at hnot
       omega
      have hlog : Real.log Q ≤ Real.log (d : ℕ) := by
       by_cases hQ0 : Q = 0
       ·simp [hQ0, Real.log_natCast_nonneg]
       ·apply Real.strictMonoOn_log.monotoneOn
         (show (0 : ℝ) < Q by exact_mod_cast Nat.pos_of_ne_zero hQ0)
         (show (0 : ℝ) < (d : ℕ) by
          exact_mod_cast Nat.pos_of_ne_zero hd0)
         (by exact_mod_cast hdQ)
      have hnonneg : 0 ≤ |zb0 W (d : ℕ)| :=
       abs_nonneg _
      nlinarith) hComp
 rw [htailEq, abs_neg]
 exact hTailTerm.trans hCompBound
set_option maxHeartbeats 800000 in
lemma zcH0
  (W Q : ℕ) :
  |za0 W Q - zc0 W Q| ≤
   2 * (Real.exp 16 +
    4 * zi0) := by
 rw [zcb0]
 let C := Real.exp 16 + 4 * zi0
 let S := Finset.Ioc 0 Q
 let c := zb0 W
 let H := zc0 W Q
 have hdecomp :
   (∑ d ∈ S, c d * zc0 W (Q / d)) - H =
    (∑ d ∈ S, c d * (zc0 W (Q / d) - H)) +
     H * ((∑ d ∈ S, c d) - 1) := by
  simp_rw [mul_sub]
  rw [Finset.sum_sub_distrib, ← Finset.sum_mul]
  ring
 rw [hdecomp]
 have hFinite :
   |∑ d ∈ S, c d * (zc0 W (Q / d) - H)| ≤ C := by
  calc
   |∑ d ∈ S, c d * (zc0 W (Q / d) - H)| ≤
     ∑ d ∈ S, |c d * (zc0 W (Q / d) - H)| := by
    simpa [Real.norm_eq_abs] using
     norm_sum_le S (fun d => c d * (zc0 W (Q / d) - H))
   _ ≤ ∑ d ∈ S, |c d| * (1 + Real.log d) := by
    apply Finset.sum_le_sum
    intro d hd
    have hdData := Finset.mem_Ioc.mp hd
    dsimp [c, H]
    have hmono : zc0 W (Q / d) ≤ H := by
     unfold H
     exact zcE0 (Nat.div_le_self Q d)
    have hdiff := zcB0
     (W := W) hdData.1 hdData.2
    have habsDiff :
      |zc0 W (Q / d) - H| =
       H - zc0 W (Q / d) := by
     rw [abs_of_nonpos (sub_nonpos.mpr hmono)]
     ring
    rw [abs_mul, habsDiff]
    exact mul_le_mul_of_nonneg_left hdiff (abs_nonneg _)
   _ ≤ C := by
    exact zcF0 W Q
 have hTail :
   |H * ((∑ d ∈ S, c d) - 1)| ≤ C := by
  have hHnonneg : 0 ≤ H := by
   exact zcC0 W Q
  have hH : H ≤ 1 + Real.log Q := by
   exact (zcD0 W Q).trans
    (harmonic_le_one_add_log Q)
  rw [abs_mul, abs_of_nonneg hHnonneg]
  calc
   H * |(∑ d ∈ S, c d) - 1| ≤
     (1 + Real.log Q) * |(∑ d ∈ S, c d) - 1| :=
    mul_le_mul_of_nonneg_right hH (abs_nonneg _)
   _ ≤ C := by
    exact zcG0 W Q
 calc
  |(∑ d ∈ S, c d * (zc0 W (Q / d) - H)) +
    H * ((∑ d ∈ S, c d) - 1)| ≤
    |∑ d ∈ S, c d * (zc0 W (Q / d) - H)| +
     |H * ((∑ d ∈ S, c d) - 1)| := abs_add_le _ _
  _ ≤ C + C := add_le_add hFinite hTail
  _ = 2 * (Real.exp 16 +
    4 * zi0) := by
   unfold C
   ring
end BoundedGaps.Maynard
end
end
section
noncomputable section
namespace BoundedGaps.Maynard
open scoped BigOperators
def zs0
  (W Q p : ℕ) : Finset ℕ :=
 (Finset.Icc 1 Q).filter fun n =>
  Squarefree n ∧ Nat.Coprime n W ∧ p ∣ n
end BoundedGaps.Maynard
end
end
section
noncomputable section
namespace BoundedGaps.Maynard
open scoped BigOperators
set_option maxRecDepth 3000 in
lemma zbi0
  {W Q p : ℕ} (hp : p.Prime) (hpW : ¬p ∣ W) :
  (∑ n ∈ zs0 W Q p,
    (1 : ℝ) / Nat.totient n) =
   (1 : ℝ) / Nat.totient p *
    za0 (W * p) (Q / p) := by
 classical
 let S := zs0 W Q p
 let T := (Finset.Icc 1 (Q / p)).filter fun m =>
  Squarefree m ∧ Nat.Coprime m (W * p)
 have hpWcop : Nat.Coprime p W := hp.coprime_iff_not_dvd.mpr hpW
 have hreindex :
   (∑ n ∈ S, (1 : ℝ) / Nat.totient n) =
    (1 : ℝ) / Nat.totient p *
     ∑ m ∈ T, (1 : ℝ) / Nat.totient m := by
  rw [Finset.mul_sum]
  refine Finset.sum_bij'
   (fun n _ => n / p) (fun m _ => p * m) ?_ ?_ ?_ ?_ ?_
  ·intro n hn
   have hnData := Finset.mem_filter.mp hn
   have hnBounds := Finset.mem_Icc.mp hnData.1
   have hnPos : 0 < n := zero_lt_one.trans_le hnBounds.1
   have hpdvd : p ∣ n := hnData.2.2.2
   have hmPos : 0 < n / p :=
    Nat.div_pos (Nat.le_of_dvd hnPos hpdvd) hp.pos
   have hmDvd : n / p ∣ n := Nat.div_dvd_of_dvd hpdvd
   have hmSquarefree : Squarefree (n / p) :=
    hnData.2.1.squarefree_of_dvd hmDvd
   have hmW : Nat.Coprime (n / p) W :=
    Nat.Coprime.of_dvd_left hmDvd hnData.2.2.1
   have hprod : p * (n / p) = n := Nat.mul_div_cancel' hpdvd
   have hpm : Nat.Coprime p (n / p) := by
    apply Nat.coprime_of_squarefree_mul
    simpa [hprod] using hnData.2.1
   apply Finset.mem_filter.mpr
   refine ⟨Finset.mem_Icc.mpr ⟨hmPos, Nat.div_le_div_right hnBounds.2⟩,
    hmSquarefree, ?_⟩
   exact Nat.coprime_mul_iff_right.mpr ⟨hmW, hpm.symm⟩
  ·intro m hm
   have hmData := Finset.mem_filter.mp hm
   have hmBounds := Finset.mem_Icc.mp hmData.1
   have hmCoprime := Nat.coprime_mul_iff_right.mp hmData.2.2
   have hpm : Nat.Coprime p m := hmCoprime.2.symm
   have hmulSquarefree : Squarefree (p * m) :=
    (Nat.squarefree_mul hpm).mpr ⟨hp.squarefree, hmData.2.1⟩
   have hmulLe : p * m ≤ Q := by
    have h := (Nat.le_div_iff_mul_le hp.pos).mp hmBounds.2
    simpa [Nat.mul_comm] using h
   apply Finset.mem_filter.mpr
   refine ⟨Finset.mem_Icc.mpr
     ⟨Nat.mul_pos hp.pos (zero_lt_one.trans_le hmBounds.1), hmulLe⟩,
    hmulSquarefree, hpWcop.mul_left hmCoprime.1, Nat.dvd_mul_right p m⟩
  ·intro n hn
   have hnData := Finset.mem_filter.mp hn
   exact Nat.mul_div_cancel' hnData.2.2.2
  ·intro m hm
   exact Nat.mul_div_cancel_left m hp.pos
  ·intro n hn
   have hnData := Finset.mem_filter.mp hn
   have hpdvd : p ∣ n := hnData.2.2.2
   have hprod : p * (n / p) = n := Nat.mul_div_cancel' hpdvd
   have hpm : Nat.Coprime p (n / p) := by
    apply Nat.coprime_of_squarefree_mul
    simpa [hprod] using hnData.2.1
   rw [← hprod, Nat.totient_mul hpm]
   push_cast
   rw [Nat.mul_div_cancel_left (n / p) hp.pos]
   ring
 rw [show zs0 W Q p = S by rfl,
  hreindex]
 unfold za0
 dsimp [T]
 rw [Finset.sum_filter]
private lemma zcI0
  {n : ℕ} (hn : Squarefree n) :
  Real.log n = ∑ p ∈ n.primeFactors, Real.log p := by
 calc
  Real.log n = Real.log (∏ p ∈ n.primeFactors, (p : ℝ)) := by
   congr 1
   rw [← Nat.cast_prod]
   exact_mod_cast (Nat.prod_primeFactors_of_squarefree hn).symm
  _ = ∑ p ∈ n.primeFactors, Real.log p := by
   rw [Real.log_prod]
   intro p hpMem
   exact_mod_cast (Nat.prime_of_mem_primeFactors hpMem).ne_zero
noncomputable def zp0
  (W Q : ℕ) : ℝ :=
 ∑ n ∈ (Finset.Icc 1 Q).filter fun n =>
   Squarefree n ∧ Nat.Coprime n W,
  Real.log n / Nat.totient n
set_option maxRecDepth 4000 in
lemma zcJ0
  (W Q : ℕ) :
  zp0 W Q =
   ∑ p ∈ Q.primesLE.filter (fun p => ¬p ∣ W),
    (Real.log p / Nat.totient p) *
     za0 (W * p) (Q / p) := by
 classical
 let S := (Finset.Icc 1 Q).filter fun n =>
  Squarefree n ∧ Nat.Coprime n W
 let P := Q.primesLE.filter fun p => ¬p ∣ W
 have hfactor : ∀ n ∈ S,
   P.filter (fun p => p ∣ n) = n.primeFactors := by
  intro n hn
  have hnData := Finset.mem_filter.mp hn
  have hnBounds := Finset.mem_Icc.mp hnData.1
  have hnPos : 0 < n := zero_lt_one.trans_le hnBounds.1
  ext p
  simp only [P, Finset.mem_filter]
  constructor
  ·rintro ⟨⟨hpLE, hpW⟩, hpn⟩
   exact Nat.mem_primeFactors.mpr
    ⟨Nat.prime_of_mem_primesLE hpLE, hpn, hnPos.ne'⟩
  ·intro hpMem
   have hp := Nat.prime_of_mem_primeFactors hpMem
   have hpn := Nat.dvd_of_mem_primeFactors hpMem
   have hpLeN := Nat.le_of_dvd hnPos hpn
   have hpCopW := Nat.Coprime.of_dvd_left hpn hnData.2.2
   exact ⟨⟨Nat.mem_primesLE.mpr ⟨hpLeN.trans hnBounds.2, hp⟩,
    hp.coprime_iff_not_dvd.mp hpCopW⟩, hpn⟩
 have hpoint : ∀ n ∈ S,
   Real.log n / Nat.totient n =
    ∑ p ∈ P.filter (fun p => p ∣ n),
     Real.log p / Nat.totient n := by
  intro n hn
  have hnSquarefree := (Finset.mem_filter.mp hn).2.1
  rw [hfactor n hn, ← Finset.sum_div,
   ← zcI0 hnSquarefree]
 have hswap :
   (∑ n ∈ S, ∑ p ∈ P.filter (fun p => p ∣ n),
     Real.log p / Nat.totient n) =
    ∑ p ∈ P, ∑ n ∈ S.filter (fun n => p ∣ n),
     Real.log p / Nat.totient n := by
  calc
   (∑ n ∈ S, ∑ p ∈ P.filter (fun p => p ∣ n),
     Real.log p / Nat.totient n) =
     ∑ n ∈ S, ∑ p ∈ P,
      if p ∣ n then Real.log p / Nat.totient n else 0 := by
    apply Finset.sum_congr rfl
    intro n hn
    rw [Finset.sum_filter]
   _ = ∑ p ∈ P, ∑ n ∈ S,
     if p ∣ n then Real.log p / Nat.totient n else 0 := by
    exact Finset.sum_comm
   _ = ∑ p ∈ P, ∑ n ∈ S.filter (fun n => p ∣ n),
     Real.log p / Nat.totient n := by
    apply Finset.sum_congr rfl
    intro p hpMem
    exact (Finset.sum_filter (s := S) (p := fun n => p ∣ n)
     (f := fun n => Real.log p / Nat.totient n)).symm
 unfold zp0
 rw [show (Finset.Icc 1 Q).filter
   (fun n => Squarefree n ∧ Nat.Coprime n W) = S by rfl]
 calc
  (∑ n ∈ S, Real.log n / Nat.totient n) =
    ∑ n ∈ S, ∑ p ∈ P.filter (fun p => p ∣ n),
     Real.log p / Nat.totient n := by
   apply Finset.sum_congr rfl
   intro n hn
   exact hpoint n hn
  _ = ∑ p ∈ P, ∑ n ∈ S.filter (fun n => p ∣ n),
    Real.log p / Nat.totient n := hswap
  _ = ∑ p ∈ P,
    (Real.log p / Nat.totient p) *
     za0 (W * p) (Q / p) := by
   apply Finset.sum_congr rfl
   intro p hpMem
   have hpData := Finset.mem_filter.mp hpMem
   have hp := Nat.prime_of_mem_primesLE hpData.1
   have hsupport : S.filter (fun n => p ∣ n) =
     zs0 W Q p := by
    ext n
    simp [S, zs0, and_assoc]
   rw [hsupport]
   calc
    (∑ n ∈ zs0 W Q p,
      Real.log p / Nat.totient n) =
      Real.log p *
       ∑ n ∈ zs0 W Q p,
        (1 : ℝ) / Nat.totient n := by
     rw [Finset.mul_sum]
     apply Finset.sum_congr rfl
     intro n hn
     ring
    _ = Real.log p *
      ((1 : ℝ) / Nat.totient p *
       za0 (W * p) (Q / p)) := by
     rw [zbi0 hp hpData.2]
    _ = (Real.log p / Nat.totient p) *
      za0 (W * p) (Q / p) := by ring
  _ = ∑ p ∈ Q.primesLE.filter (fun p => ¬p ∣ W),
    (Real.log p / Nat.totient p) *
     za0 (W * p) (Q / p) := by rfl
set_option maxRecDepth 3500 in
lemma zbj0
  {W Q p : ℕ} (hp : p.Prime) (hpW : Nat.Coprime p W) :
  za0 (W * p) Q =
   za0 W Q -
    (1 : ℝ) / Nat.totient p *
     za0 (W * p) (Q / p) := by
 classical
 let S := (Finset.Icc 1 Q).filter fun n =>
  Squarefree n ∧ Nat.Coprime n W
 let T := S.filter (fun n => Nat.Coprime n p)
 have hleft :
   (Finset.Icc 1 Q).filter (fun n =>
     Squarefree n ∧ Nat.Coprime n (W * p)) = T := by
  ext n
  simp only [T, S, Finset.mem_filter, Nat.coprime_mul_iff_right]
  tauto
 have hsplit := Finset.sum_filter_add_sum_filter_not S
  (Nat.Coprime · p)
  (fun n => (1 : ℝ) / Nat.totient n)
 have hbad :
   (∑ n ∈ S.filter (fun n => ¬Nat.Coprime n p),
     (1 : ℝ) / Nat.totient n) =
    (1 : ℝ) / Nat.totient p *
     za0 (W * p) (Q / p) := by
  have hnotcop : ∀ n : ℕ, (¬Nat.Coprime n p) ↔ p ∣ n := by
   intro n
   constructor
   ·intro h
    by_contra hnot
    exact h (hp.coprime_iff_not_dvd.mpr hnot).symm
   ·intro hpdvd hcop
    exact (hp.coprime_iff_not_dvd.mp hcop.symm) hpdvd
  have hsupport : S.filter (fun n => ¬Nat.Coprime n p) =
    zs0 W Q p := by
   ext n
   simp [S, zs0, hnotcop, and_assoc]
  rw [hsupport]
  exact
   zbi0 hp
    (hp.coprime_iff_not_dvd.mp hpW)
 have hmeanLeft :
   za0 (W * p) Q =
    ∑ n ∈ (Finset.Icc 1 Q).filter (fun n =>
     Squarefree n ∧ Nat.Coprime n (W * p)),
     (1 : ℝ) / Nat.totient n := by
  unfold za0
  rw [Finset.sum_filter]
 have hmeanS :
   za0 W Q =
    ∑ n ∈ S, (1 : ℝ) / Nat.totient n := by
  unfold za0
  rw [show S = (Finset.Icc 1 Q).filter (fun n =>
   Squarefree n ∧ Nat.Coprime n W) by rfl, Finset.sum_filter]
 rw [hmeanLeft, hleft, hmeanS]
 rw [← hbad]
 change _ = (∑ n ∈ S, (1 : ℝ) / Nat.totient n) -
  ∑ n ∈ S.filter (fun n => ¬Nat.Coprime n p),
   (1 : ℝ) / Nat.totient n
 linarith
end BoundedGaps.Maynard
end
end
section
noncomputable section
namespace BoundedGaps.Maynard
open Finset Nat Real
open scoped BigOperators
noncomputable def zl0
  (W X : ℕ) : ℝ :=
 ∑ p ∈ X.primesLE.filter (fun p => ¬p ∣ W),
  Real.log p / (p : ℝ)
noncomputable def zG0
  (W Q : ℕ) : ℝ :=
 ∑ p ∈ Q.primesLE.filter (fun p => ¬p ∣ W),
  (Real.log p / (p : ℝ)) *
   za0 W (Q / p)
noncomputable def zy0
  (W Q : ℕ) : ℝ :=
 ∑ p ∈ Q.primesLE.filter (fun p => ¬p ∣ W),
  (Real.log p / ((p : ℝ) * Nat.totient p)) *
   (za0 (W * p) (Q / p) -
    za0 (W * p) (Q / (p * p)))
private lemma squarefreeCoprimeInvTotientMean_nonneg_m27
  (W Q : ℕ) :
  0 ≤ za0 W Q := by
 classical
 unfold za0
 apply Finset.sum_nonneg
 intro n hn
 split_ifs <;> positivity
private lemma zbk0
  {W A B : ℕ} (hAB : A ≤ B) :
  za0 W A ≤
   za0 W B := by
 classical
 unfold za0
 apply Finset.sum_le_sum_of_subset_of_nonneg
 ·intro n hn
  simp only [Finset.mem_Icc] at hn ⊢
  exact ⟨hn.1, hn.2.trans hAB⟩
 ·intro n hn hnNot
  split_ifs <;> positivity
private lemma zcK0
  {W Q p : ℕ} (hp : p.Prime) (hpW : Nat.Coprime p W) :
  za0 (W * p) Q ≤
   za0 W Q := by
 have hrec := zbj0
  (W := W) (Q := Q) hp hpW
 have hcoef : 0 ≤ (1 : ℝ) / Nat.totient p := by positivity
 have hmean : 0 ≤ za0 (W * p) (Q / p) :=
  squarefreeCoprimeInvTotientMean_nonneg_m27 _ _
 have hprod : 0 ≤ (1 : ℝ) / Nat.totient p *
   za0 (W * p) (Q / p) :=
  mul_nonneg hcoef hmean
 linarith
private lemma zbl0
  {W Q p : ℕ} :
  0 ≤ za0 (W * p) (Q / p) -
   za0 (W * p) (Q / (p * p)) := by
 apply sub_nonneg.mpr
 apply zbk0
 rw [← Nat.div_div_eq_div_mul]
 exact Nat.div_le_self _ _
private lemma zcL0
  {W Q p : ℕ} (hp : p.Prime) (hpW : Nat.Coprime p W) :
  za0 (W * p) (Q / p) -
    za0 (W * p) (Q / (p * p)) ≤
   za0 W Q := by
 have hdiff := zbl0
  (W := W) (Q := Q) (p := p)
 have hsmall := squarefreeCoprimeInvTotientMean_nonneg_m27
  (W * p) (Q / (p * p))
 have hleft := zcK0
  (W := W) (Q := Q / p) hp hpW
 have hmono := zbk0
  (W := W) (A := Q / p) (B := Q) (Nat.div_le_self Q p)
 linarith
private lemma zcM0
  {W Q p : ℕ} (hp : 0 < p) :
  za0 W (Q / p) =
   ∑ n ∈ Finset.Icc 1 Q,
    if Squarefree n ∧ Nat.Coprime n W ∧ n * p ≤ Q then
     (1 : ℝ) / Nat.totient n else 0 := by
 classical
 let S := (Finset.Icc 1 (Q / p)).filter (fun n =>
  Squarefree n ∧ Nat.Coprime n W)
 let T := Finset.Icc 1 Q
 have hfilter : S = T.filter (fun n =>
   Squarefree n ∧ Nat.Coprime n W ∧ n * p ≤ Q) := by
  ext n
  simp only [S, T, Finset.mem_filter, Finset.mem_Icc]
  constructor
  ·rintro ⟨⟨hnPos, hnQ⟩, hnData⟩
   have hnp : n * p ≤ Q := (Nat.le_div_iff_mul_le hp).mp hnQ
   exact ⟨⟨hnPos,
     (Nat.le_mul_of_pos_right n hp).trans hnp⟩,
    hnData.1, hnData.2, hnp⟩
  ·rintro ⟨⟨hnPos, hnQ⟩, hnSq, hnCop, hnp⟩
   have hnDiv : n ≤ Q / p := (Nat.le_div_iff_mul_le hp).mpr hnp
   exact ⟨⟨hnPos, hnDiv⟩, hnSq, hnCop⟩
 unfold za0
 rw [← Finset.sum_filter]
 have hfilter' :
   (Finset.Icc 1 (Q / p)).filter (fun n =>
    Squarefree n ∧ Nat.Coprime n W) =
    (Finset.Icc 1 Q).filter (fun n =>
     Squarefree n ∧ Nat.Coprime n W ∧ n * p ≤ Q) := by
  simpa [S, T] using hfilter
 rw [hfilter', Finset.sum_filter]
lemma zcN0
  (W Q : ℕ) :
  zG0 W Q =
   ∑ n ∈ (Finset.Icc 1 Q).filter (fun n =>
    Squarefree n ∧ Nat.Coprime n W),
    ((1 : ℝ) / Nat.totient n) *
     zl0 W (Q / n) := by
 classical
 let P := Q.primesLE.filter (fun p => ¬p ∣ W)
 let N := Finset.Icc 1 Q
 let S := N.filter (fun n => Squarefree n ∧ Nat.Coprime n W)
 unfold zG0
 have hswap :
   (∑ p ∈ P,
    (Real.log p / (p : ℝ)) *
     za0 W (Q / p)) =
    ∑ n ∈ N,
     ∑ p ∈ P,
      if Squarefree n ∧ Nat.Coprime n W ∧ n * p ≤ Q then
       (Real.log p / (p : ℝ)) *
        ((1 : ℝ) / Nat.totient n) else 0 := by
  calc
   _ = ∑ p ∈ P, ∑ n ∈ N,
     if Squarefree n ∧ Nat.Coprime n W ∧ n * p ≤ Q then
      (Real.log p / (p : ℝ)) * ((1 : ℝ) / Nat.totient n) else 0 := by
    apply Finset.sum_congr rfl
    intro p hpMem
    rw [zcM0
     (Nat.prime_of_mem_primesLE (Finset.mem_filter.mp hpMem).1).pos]
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro n hn
    by_cases hcond : Squarefree n ∧ Nat.Coprime n W ∧ n * p ≤ Q
    ·simp [hcond]
    ·simp [hcond]
   _ = _ := Finset.sum_comm
 have hSsum :
   (∑ n ∈ S, ((1 : ℝ) / Nat.totient n) *
     zl0 W (Q / n)) =
    ∑ n ∈ N, if Squarefree n ∧ Nat.Coprime n W then
     ((1 : ℝ) / Nat.totient n) *
      zl0 W (Q / n) else 0 := by
  unfold S
  rw [Finset.sum_filter]
 rw [hswap, hSsum]
 apply Finset.sum_congr rfl
 intro n hn
 by_cases hsupport : Squarefree n ∧ Nat.Coprime n W
 ·have hprefix :
    zl0 W (Q / n) =
     ∑ p ∈ P, if n * p ≤ Q then Real.log p / (p : ℝ) else 0 := by
   have hset :
     (Q / n).primesLE.filter (fun p => ¬p ∣ W) =
      P.filter (fun p => n * p ≤ Q) := by
    ext p
    simp only [P, Finset.mem_filter, Nat.mem_primesLE]
    have hnPos : 0 < n := (Finset.mem_Icc.mp hn).1
    constructor
    ·rintro ⟨⟨hpQn, hp⟩, hpW⟩
     have hpQ : p ≤ Q := hpQn.trans (Nat.div_le_self Q n)
     have hnp : n * p ≤ Q :=
      by simpa [Nat.mul_comm] using
       (Nat.le_div_iff_mul_le hnPos).mp hpQn
     exact ⟨⟨⟨hpQ, hp⟩, hpW⟩, hnp⟩
    ·rintro ⟨⟨⟨hpQ, hp⟩, hpW⟩, hnp⟩
     have hpn : p * n ≤ Q := by simpa [Nat.mul_comm] using hnp
     have hpQn : p ≤ Q / n :=
      (Nat.le_div_iff_mul_le hnPos).mpr hpn
     exact ⟨⟨hpQn, hp⟩, hpW⟩
   unfold zl0
   rw [hset, Finset.sum_filter]
  rw [if_pos hsupport, hprefix, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro p hpMem
  by_cases hnp : n * p ≤ Q <;>
   simp [hsupport.1, hsupport.2, hnp, mul_comm]
 ·rw [if_neg hsupport]
  apply Finset.sum_eq_zero
  intro p hpMem
  rw [if_neg]
  intro hcond
  exact hsupport ⟨hcond.1, hcond.2.1⟩
private lemma zcO0
  (D P X : ℕ) :
  zl0 (primorial D * P) X =
   zB0 D P 2 X := by
 unfold zl0
  zB0
 have hs : X.primesLE \ Nat.primesLE (2 - 1) = X.primesLE := by
  ext p
  simp only [Finset.mem_sdiff, Nat.mem_primesLE]
  constructor
  ·rintro ⟨⟨hpX, hp⟩, hpNot⟩
   exact ⟨hpX, hp⟩
  ·rintro ⟨hpX, hp⟩
   refine ⟨⟨hpX, hp⟩, ?_⟩
   have hpTwo := hp.two_le
   omega
 rw [hs, Finset.sum_filter]
 apply Finset.sum_congr rfl
 intro p hp
 by_cases h : p ∣ primorial D * P <;> simp [h]
lemma zcP0 :
  ∃ K : ℝ, 0 < K ∧
   ∀ {D P X : ℕ}, 0 < P →
    |zl0 (primorial D * P) X -
      Real.log X| ≤
     K + Real.log D + zg0 P + Real.log 2 := by
 obtain ⟨K, hK, hinterval⟩ :=
  zbI0
 refine ⟨K, hK, ?_⟩
 intro D P X hP
 have hlogD : 0 ≤ Real.log D := Real.log_natCast_nonneg D
 have hmass : 0 ≤ zg0 P := by
  unfold zg0
  positivity
 have hlog2 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
 by_cases hX : X < 2
 ·have hXcases : X = 0 ∨ X = 1 := by omega
  rcases hXcases with rfl | rfl <;>
   simp [zl0] <;> linarith
 ·have hX2 : 2 ≤ X := by omega
  have hbound := hinterval (D := D) (P := P) (w := 2) (z := X)
   hP (by norm_num) hX2
  have hprefix := zcO0 D P X
  have hlogX : (0 : ℝ) < X := by exact_mod_cast (Nat.zero_lt_of_lt hX2)
  have hlogDiv : Real.log ((X : ℝ) / (2 : ℝ)) =
    Real.log X - Real.log 2 := by
   rw [Real.log_div (ne_of_gt hlogX) (by norm_num)]
  have hupper :
    zl0 (primorial D * P) X -
      Real.log X ≤ K + Real.log D + zg0 P + Real.log 2 := by
   rw [hprefix]
   norm_num only [Nat.cast_ofNat] at hbound
   rw [hlogDiv] at hbound
   linarith [hbound.2]
  have hlower :
    -(K + Real.log D + zg0 P + Real.log 2) ≤
     zl0 (primorial D * P) X -
      Real.log X := by
   rw [hprefix]
   norm_num only [Nat.cast_ofNat] at hbound
   rw [hlogDiv] at hbound
   linarith [hbound.1]
  exact abs_le.mpr ⟨hlower, hupper⟩
noncomputable def zL0
  (W Q : ℕ) : ℝ :=
 ∑ n ∈ (Finset.Icc 1 Q).filter (fun n =>
  Squarefree n ∧ Nat.Coprime n W),
  ((1 : ℝ) / Nat.totient n) * Real.log (Q / n : ℕ)
lemma zcQ0 :
  ∃ K : ℝ, 0 < K ∧
   ∀ {D P Q : ℕ}, 0 < P →
    |zG0
       (primorial D * P) Q -
      zL0
       (primorial D * P) Q| ≤
     (K + Real.log D + zg0 P + Real.log 2) *
      za0 (primorial D * P) Q := by
 obtain ⟨K, hK, hprefixBound⟩ :=
  zcP0
 refine ⟨K, hK, ?_⟩
 intro D P Q hP
 let W := primorial D * P
 let S := (Finset.Icc 1 Q).filter (fun n =>
  Squarefree n ∧ Nat.Coprime n W)
 let E := K + Real.log D + zg0 P + Real.log 2
 have hmean :
   za0 W Q =
    ∑ n ∈ S, (1 : ℝ) / Nat.totient n := by
  unfold za0
  rw [show S = (Finset.Icc 1 Q).filter (fun n =>
   Squarefree n ∧ Nat.Coprime n W) by rfl, Finset.sum_filter]
 rw [zcN0]
 unfold zL0
 rw [show (primorial D * P) = W by rfl]
 rw [show (Finset.Icc 1 Q).filter (fun n =>
  Squarefree n ∧ Nat.Coprime n W) = S by rfl]
 rw [← Finset.sum_sub_distrib]
 calc
  |(∑ n ∈ S, (
    ((1 : ℝ) / Nat.totient n) *
      zl0 W (Q / n) -
     ((1 : ℝ) / Nat.totient n) * Real.log (Q / n : ℕ)))| ≤
    ∑ n ∈ S,
     |((1 : ℝ) / Nat.totient n) *
       zl0 W (Q / n) -
      ((1 : ℝ) / Nat.totient n) *
       Real.log (Q / n : ℕ)| := Finset.abs_sum_le_sum_abs _ _
  _ ≤ ∑ n ∈ S, E * ((1 : ℝ) / Nat.totient n) := by
   apply Finset.sum_le_sum
   intro n hn
   have hprefix := hprefixBound (D := D) (P := P) (X := Q / n) hP
   have hweight : 0 ≤ (1 : ℝ) / Nat.totient n := by positivity
   calc
    |((1 : ℝ) / Nat.totient n) *
       zl0 W (Q / n) -
      ((1 : ℝ) / Nat.totient n) *
       Real.log (Q / n : ℕ)| =
      ((1 : ℝ) / Nat.totient n) *
       |zl0 W (Q / n) -
        Real.log (Q / n : ℕ)| := by
     rw [← mul_sub, abs_mul, abs_of_nonneg hweight]
    _ ≤ ((1 : ℝ) / Nat.totient n) * E :=
     mul_le_mul_of_nonneg_left (by simpa [W, E] using hprefix) hweight
    _ = E * ((1 : ℝ) / Nat.totient n) := by ring
  _ = E * za0 W Q := by
   rw [← Finset.mul_sum, hmean]
  _ = _ := by rfl
lemma zcR0
  (W Q : ℕ) :
  zp0 W Q =
   zG0 W Q +
    zy0 W Q := by
 classical
 rw [zcJ0]
 unfold zG0
  zy0
 rw [← Finset.sum_add_distrib]
 apply Finset.sum_congr rfl
 intro p hpMem
 have hpData := Finset.mem_filter.mp hpMem
 have hp := Nat.prime_of_mem_primesLE hpData.1
 have hpW : Nat.Coprime p W := hp.coprime_iff_not_dvd.mpr hpData.2
 have hrec := zbj0
  (W := W) (Q := Q / p) hp hpW
 rw [Nat.div_div_eq_div_mul] at hrec
 have htot := Nat.totient_prime hp
 have hpR : (p : ℝ) ≠ 0 := by exact_mod_cast hp.ne_zero
 have hlocal :
   (Real.log p / Nat.totient p) *
     za0 (W * p) (Q / p) =
    (Real.log p / (p : ℝ)) *
      za0 W (Q / p) +
     (Real.log p / ((p : ℝ) * Nat.totient p)) *
      (za0 (W * p) (Q / p) -
       za0 (W * p) (Q / (p * p))) := by
  rw [htot] at hrec ⊢
  have hpredCast : ((p - 1 : ℕ) : ℝ) = (p : ℝ) - 1 := by
   rw [Nat.cast_sub hp.one_le]
   norm_num
  rw [hpredCast] at hrec ⊢
  have hC : za0 W (Q / p) =
    za0 (W * p) (Q / p) +
     (1 : ℝ) / ((p : ℝ) - 1) *
      za0 (W * p) (Q / (p * p)) := by
   linarith [hrec]
  rw [hC]
  have hpPredR : (p : ℝ) - 1 ≠ 0 := by
   have hpTwo : (2 : ℝ) ≤ p := by exact_mod_cast hp.two_le
   linarith
  field_simp [hpR, hpPredR]
  ring
 exact hlocal
lemma zcS0
  (W Q : ℕ) :
  0 ≤ zy0 W Q := by
 classical
 unfold zy0
 apply Finset.sum_nonneg
 intro p hpMem
 have hpData := Finset.mem_filter.mp hpMem
 have hp := Nat.prime_of_mem_primesLE hpData.1
 have hpW : Nat.Coprime p W := hp.coprime_iff_not_dvd.mpr hpData.2
 apply mul_nonneg
 ·positivity
 ·exact zbl0
   (W := W) (Q := Q) (p := p)
lemma zcT0
  (W Q : ℕ) :
  zy0 W Q ≤
   zh0 Q *
    za0 W Q := by
 classical
 unfold zy0
 let S := Q.primesLE.filter (fun p => ¬p ∣ W)
 have hsum :
   (∑ p ∈ S,
    (Real.log p / ((p : ℝ) * Nat.totient p)) *
     (za0 (W * p) (Q / p) -
      za0 (W * p) (Q / (p * p)))) ≤
    ∑ p ∈ S,
     Real.log p / ((p : ℝ) * Nat.totient p) *
      za0 W Q := by
  apply Finset.sum_le_sum
  intro p hpMem
  have hpData := Finset.mem_filter.mp hpMem
  have hp := Nat.prime_of_mem_primesLE hpData.1
  have hpW : Nat.Coprime p W := hp.coprime_iff_not_dvd.mpr hpData.2
  apply mul_le_mul_of_nonneg_left
   (zcL0 hp hpW)
  positivity
 have hsubset : S ⊆ Q.primesLE := Finset.filter_subset _ _
 have hcoeff :
   (∑ p ∈ S, Real.log p / ((p : ℝ) * Nat.totient p)) ≤
    zh0 Q := by
  calc
   (∑ p ∈ S, Real.log p / ((p : ℝ) * Nat.totient p)) =
     ∑ p ∈ S, Real.log p / ((p : ℝ) * (p - 1 : ℕ)) := by
    apply Finset.sum_congr rfl
    intro p hpMem
    rw [Nat.totient_prime (Nat.prime_of_mem_primesLE
     (hsubset hpMem))]
   _ ≤ ∑ p ∈ Q.primesLE,
     Real.log p / ((p : ℝ) * (p - 1 : ℕ)) := by
    apply Finset.sum_le_sum_of_subset_of_nonneg hsubset
    intro p hpMem hpNot
    positivity
   _ = zh0 Q := by rfl
 calc
  _ ≤ ∑ p ∈ S,
    Real.log p / ((p : ℝ) * Nat.totient p) *
     za0 W Q := hsum
  _ = (∑ p ∈ S, Real.log p / ((p : ℝ) * Nat.totient p)) *
    za0 W Q := by rw [Finset.sum_mul]
  _ ≤ _ := by
   exact mul_le_mul_of_nonneg_right hcoeff
    (squarefreeCoprimeInvTotientMean_nonneg_m27 W Q)
end BoundedGaps.Maynard
end
end
section
noncomputable section
namespace BoundedGaps.Maynard
open Finset Nat Real
open scoped BigOperators
noncomputable def zM0
  (W Q : ℕ) : ℝ :=
 ∑ n ∈ (Finset.Icc 1 Q).filter (fun n =>
  Squarefree n ∧ Nat.Coprime n W),
  ((1 : ℝ) / Nat.totient n) * Real.log ((Q : ℝ) / n)
private lemma zX0
  (W Q : ℕ) :
  za0 W Q =
   ∑ n ∈ (Finset.Icc 1 Q).filter (fun n =>
    Squarefree n ∧ Nat.Coprime n W),
    (1 : ℝ) / Nat.totient n := by
 classical
 unfold za0
 rw [← Finset.sum_filter]
private lemma squarefreeCoprimeInvTotientMean_nonneg_m28
  (W Q : ℕ) :
  0 ≤ za0 W Q := by
 rw [zX0]
 positivity
lemma zcU0
  {W Q : ℕ} (hQ : 0 < Q) :
  zM0 W Q =
   Real.log Q * za0 W Q -
    zp0 W Q := by
 classical
 let S := (Finset.Icc 1 Q).filter (fun n =>
  Squarefree n ∧ Nat.Coprime n W)
 rw [zX0]
 unfold zM0
  zp0
 rw [show (Finset.Icc 1 Q).filter (fun n =>
  Squarefree n ∧ Nat.Coprime n W) = S by rfl]
 rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
 apply Finset.sum_congr rfl
 intro n hn
 have hnBounds := Finset.mem_Icc.mp (Finset.mem_filter.mp hn).1
 have hnPos : 0 < n := Nat.zero_lt_of_lt hnBounds.1
 have hQReal : (Q : ℝ) ≠ 0 := by exact_mod_cast hQ.ne'
 have hnReal : (n : ℝ) ≠ 0 := by exact_mod_cast hnPos.ne'
 rw [Real.log_div hQReal hnReal]
 ring
lemma zcV0
  {W Q : ℕ} :
  |zL0 W Q -
    zM0 W Q| ≤
   Real.log 2 * za0 W Q := by
 classical
 let S := (Finset.Icc 1 Q).filter (fun n =>
  Squarefree n ∧ Nat.Coprime n W)
 have hmean : za0 W Q =
   ∑ n ∈ S, (1 : ℝ) / Nat.totient n := by
  simpa [S] using zX0 W Q
 unfold zL0
  zM0
 rw [show (Finset.Icc 1 Q).filter (fun n =>
  Squarefree n ∧ Nat.Coprime n W) = S by rfl]
 rw [← Finset.sum_sub_distrib]
 calc
  |∑ n ∈ S,
    (((1 : ℝ) / Nat.totient n) * Real.log (Q / n : ℕ) -
     ((1 : ℝ) / Nat.totient n) * Real.log ((Q : ℝ) / n))| ≤
    ∑ n ∈ S,
     |((1 : ℝ) / Nat.totient n) * Real.log (Q / n : ℕ) -
      ((1 : ℝ) / Nat.totient n) *
       Real.log ((Q : ℝ) / n)| :=
   Finset.abs_sum_le_sum_abs _ _
  _ ≤ ∑ n ∈ S,
    Real.log 2 * ((1 : ℝ) / Nat.totient n) := by
   apply Finset.sum_le_sum
   intro n hn
   have hnBounds := Finset.mem_Icc.mp (Finset.mem_filter.mp hn).1
   have hnPos : 0 < n := Nat.zero_lt_of_lt hnBounds.1
   have hendpoint := zbc0
    hnPos hnBounds.2
   have hweight : 0 ≤ (1 : ℝ) / Nat.totient n := by positivity
   calc
    |((1 : ℝ) / Nat.totient n) * Real.log (Q / n : ℕ) -
      ((1 : ℝ) / Nat.totient n) *
       Real.log ((Q : ℝ) / n)| =
      ((1 : ℝ) / Nat.totient n) *
       |Real.log (Q / n : ℕ) -
        Real.log ((Q : ℝ) / n)| := by
     rw [← mul_sub, abs_mul, abs_of_nonneg hweight]
    _ ≤ ((1 : ℝ) / Nat.totient n) * Real.log 2 :=
     mul_le_mul_of_nonneg_left hendpoint hweight
    _ = Real.log 2 * ((1 : ℝ) / Nat.totient n) := by ring
  _ = Real.log 2 * za0 W Q := by
   rw [← Finset.mul_sum, ← hmean]
lemma zcW0 :
  ∃ K : ℝ, 0 < K ∧
   ∀ {D P Q : ℕ}, 0 < P → 0 < Q →
    |2 * zp0
       (primorial D * P) Q -
      Real.log Q * za0
       (primorial D * P) Q| ≤
     (K + Real.log D + zg0 P) *
      za0 (primorial D * P) Q := by
 obtain ⟨K₀, hK₀, hconvolution⟩ :=
  zcQ0
 obtain ⟨C, hC, hcorrection⟩ :=
  zcd0
 let K := K₀ + 2 * Real.log 2 + C
 have hlogTwo : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
 have hK : 0 < K := by
  dsimp [K]
  linarith
 refine ⟨K, hK, ?_⟩
 intro D P Q hP hQ
 let W := primorial D * P
 let M := za0 W Q
 let L := zp0 W Q
 let A := zG0 W Q
 let T := zL0 W Q
 let U := zM0 W Q
 let R := zy0 W Q
 let E := K₀ + Real.log D + zg0 P + Real.log 2
 have hM : 0 ≤ M := squarefreeCoprimeInvTotientMean_nonneg_m28 W Q
 have hbalance : L = A + R := by
  simpa [L, A, R] using
   zcR0 W Q
 have hreal : U = Real.log Q * M - L := by
  simpa [U, M, L] using
   zcU0
    (W := W) hQ
 have hconv : |A - T| ≤ E * M := by
  simpa [W, A, T, E, M] using
   hconvolution (D := D) (P := P) (Q := Q) hP
 have hfloor : |T - U| ≤ Real.log 2 * M := by
  simpa [T, U, M] using
   zcV0
    (W := W)
 have hRnonneg : 0 ≤ R := by
  simpa [R] using
   zcS0 W Q
 have hRle : R ≤ zh0 Q * M := by
  simpa [R, M] using
   zcT0 W Q
 have hcorr : zh0 Q ≤ C := hcorrection Q
 calc
  |2 * zp0 W Q -
    Real.log Q * za0 W Q| =
    |R + (A - T) + (T - U)| := by
   rw [show zp0 W Q = L by rfl,
    show za0 W Q = M by rfl]
   congr 1
   calc
    2 * L - Real.log Q * M = L - U := by rw [hreal]; ring
    _ = R + (A - T) + (T - U) := by rw [hbalance]; ring
  _ ≤ |R| + |A - T| + |T - U| := by
   calc
    |R + (A - T) + (T - U)| ≤
    |R + (A - T)| + |T - U| := abs_add_le _ _
    _ ≤ |R| + |A - T| + |T - U| := by
     calc
      |R + (A - T)| + |T - U| =
        |T - U| + |R + (A - T)| := by ring
      _ ≤ |T - U| + (|R| + |A - T|) := by
       linarith [abs_add_le R (A - T)]
      _ = |R| + |A - T| + |T - U| := by ring
  _ ≤ R + E * M + Real.log 2 * M := by
   rw [abs_of_nonneg hRnonneg]
   exact add_le_add (add_le_add le_rfl hconv) hfloor
  _ ≤ zh0 Q * M + E * M +
    Real.log 2 * M := by linarith
  _ = (K₀ + Real.log D + zg0 P +
     2 * Real.log 2 + zh0 Q) * M := by
   dsimp [E]
   ring
  _ ≤ (K + Real.log D + zg0 P) * M := by
   apply mul_le_mul_of_nonneg_right _ hM
   dsimp [K]
   linarith
end BoundedGaps.Maynard
end
end
section
noncomputable section
namespace BoundedGaps.Maynard
open Finset Nat Real
open scoped BigOperators
noncomputable def zH0
  (W Q : ℕ) : ℝ :=
 ∑ i ∈ Finset.range Q,
  (Real.log (i + 1) - Real.log i) *
   za0 W i
lemma zcX0
  (W Q : ℕ) :
  zp0 W Q =
   Real.log Q * za0 W Q -
    zH0 W Q := by
 classical
 let c : ℕ → ℝ := fun n => zm0 W n
 have hpartial (i : ℕ) :
   (∑ n ∈ Finset.range (i + 1), c n) =
    za0 W i := by
  rw [Nat.range_succ_eq_Icc_zero]
  exact zcc0 W i
 have hweighted :
   zp0 W Q =
    ∑ n ∈ Finset.range (Q + 1), Real.log n * c n := by
  rw [Nat.range_succ_eq_Icc_zero,
   Finset.Icc_eq_cons_Ioc (Nat.zero_le Q), Finset.sum_cons]
  simp only [Nat.cast_zero, Real.log_zero, zero_mul, zero_add]
  rw [← Finset.Icc_add_one_left_eq_Ioc]
  unfold zp0 c
  rw [Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro n hn
  rw [zk0]
  have hnPos : n ≠ 0 := by
   exact (Nat.zero_lt_of_lt (Finset.mem_Icc.mp hn).1).ne'
  rw [if_neg hnPos]
  by_cases h : Squarefree n ∧ Nat.Coprime n W
  ·rw [if_pos h, if_pos h]
   ring
  ·rw [if_neg h, if_neg h]
   ring
 rw [hweighted]
 have habel := Finset.sum_range_by_parts
  (fun n : ℕ => Real.log n) c (Q + 1)
 simp_rw [hpartial] at habel
 rw [Nat.add_sub_cancel] at habel
 simpa [smul_eq_mul, zH0] using habel
lemma zcY0 :
  ∃ K : ℝ, 0 < K ∧
   ∀ {D P Q : ℕ}, 0 < P → 0 < Q →
    |Real.log Q * za0
       (primorial D * P) Q -
      2 * zH0
       (primorial D * P) Q| ≤
     (K + Real.log D + zg0 P) *
      za0 (primorial D * P) Q := by
 obtain ⟨K, hK, hbal⟩ :=
  zcW0
 refine ⟨K, hK, ?_⟩
 intro D P Q hP hQ
 have h := hbal (D := D) (P := P) (Q := Q) hP hQ
 rw [zcX0]
  at h
 calc
  |Real.log Q * za0
     (primorial D * P) Q -
    2 * zH0
     (primorial D * P) Q| =
   |2 * (Real.log Q * za0
      (primorial D * P) Q -
     zH0
      (primorial D * P) Q) -
    Real.log Q * za0
     (primorial D * P) Q| := by
   congr 1
   ring
  _ ≤ _ := h
end BoundedGaps.Maynard
end
end
section
noncomputable section
open scoped BigOperators
namespace BoundedGaps.Maynard
def ze0 (M : ℕ → ℝ) (Q : ℕ) : ℝ :=
 ∑ i ∈ Finset.range Q,
  (Real.log (i + 1) - Real.log i) * M i
lemma zY0 (n : ℕ) :
  0 ≤ Real.log (n + 1) - Real.log n := by
 by_cases hn : n = 0
 ·simp [hn]
 ·have hnpos : (0 : ℝ) < n := by exact_mod_cast Nat.zero_lt_of_ne_zero hn
  have hsucc : (0 : ℝ) < n + 1 := by positivity
  have hle : (n : ℝ) ≤ n + 1 := by norm_num
  exact sub_nonneg.mpr (Real.strictMonoOn_log.monotoneOn hnpos hsucc hle)
lemma zcZ0 {n : ℕ} (hn : 0 < n) :
  Real.log (n + 1) - Real.log n ≤ Real.log 2 := by
 have hnR : (0 : ℝ) < n := by exact_mod_cast hn
 have hsuccR : (0 : ℝ) < n + 1 := by positivity
 have hratio : Real.log (n + 1) - Real.log n =
   Real.log (((n + 1 : ℕ) : ℝ) / n) := by
  simp only [Nat.cast_add, Nat.cast_one]
  rw [← Real.log_div hsuccR.ne' hnR.ne']
 rw [hratio]
 apply Real.strictMonoOn_log.monotoneOn
 ·exact div_pos (by positivity) hnR
 ·norm_num
 ·have hnat : n + 1 ≤ 2 * n := by omega
  have hreal : ((n + 1 : ℕ) : ℝ) ≤ 2 * n := by exact_mod_cast hnat
  exact (div_le_iff₀ hnR).2 (by simpa [mul_comm] using hreal)
lemma zbm0 (M : ℕ → ℝ) (n : ℕ) :
  ze0 M (n + 1) =
   ze0 M n +
    (Real.log (n + 1) - Real.log n) * M n := by
 unfold ze0
 rw [Finset.sum_range_succ]
end BoundedGaps.Maynard
end
end
section
noncomputable section
open scoped Topology
open Filter
namespace BoundedGaps.Maynard
private lemma zda0 {t E c a : ℝ}
  (hE : 0 < E) (hc : 0 ≤ c) (ha : 0 ≤ a) (hac : a ≤ c) (ht : 0 ≤ t) :
  ((t + a + E + c) / (t + E + c)) ^ 2 ≤
   1 + 2 * a / (t + E) := by
 have hden₁ : 0 < t + E := by linarith
 have hden₂ : 0 < t + E + c := by linarith
 have hden₂' : 0 < (t + E + c)^2 := sq_pos_of_pos hden₂
 field_simp [ne_of_gt hden₁, ne_of_gt hden₂]
 have hcore : 0 ≤ 2 * c * (t + E + c) - a * (t + E) := by
  have hmul : a * (t + E) ≤ c * (t + E) :=
   mul_le_mul_of_nonneg_right hac (by linarith)
  have hstep : c * (t + E) ≤ 2 * c * (t + E + c) := by
   nlinarith [mul_nonneg hc (by linarith : 0 ≤ t + E)]
  linarith
 have hprod := mul_nonneg ha hcore
 nlinarith [hprod]
private lemma zbn0 {t E F a : ℝ}
  (hEF : E ≤ F) (htF : F < t) (ha : 0 ≤ a) :
  1 + 2 * a / (t - E) ≤ ((t + a - F) / (t - F)) ^ 2 := by
 have hdenE : 0 < t - E := by linarith
 have hdenF : 0 < t - F := by linarith
 field_simp [ne_of_gt hdenE, ne_of_gt hdenF]
 have hprod : 0 ≤ a * (2 * (t - F) * (F - E) + (t - E) * a) := by
  apply mul_nonneg ha
  positivity
 nlinarith [hprod]
private lemma zdb0 {t E F a V X : ℝ}
  (hEF : E ≤ F) (htF : F < t) (ha : 0 ≤ a) (hV : 0 ≤ V)
  (hX : X ≤ V * (1 + 2 * a / (t - E))) :
  X * (t - F)^2 ≤ V * (t + a - F)^2 := by
 have hfac := zbn0 (t := t) (E := E) (F := F)
  hEF htF ha
 have hmul := mul_le_mul_of_nonneg_left hfac hV
 have hmain : X ≤ V * ((t + a - F) / (t - F))^2 := hX.trans hmul
 have hden : 0 < (t - F)^2 := sq_pos_of_pos (sub_pos.mpr htF)
 calc
  X * (t - F)^2 ≤
    (V * ((t + a - F) / (t - F))^2) * (t - F)^2 :=
   mul_le_mul_of_nonneg_right hmain (sq_nonneg _)
  _ = V * (t + a - F)^2 := by
   field_simp [ne_of_gt (sub_pos.mpr htF)]
lemma zdc0
  (M : ℕ → ℝ) (δ E : ℝ)
  (hδ : 0 < δ) (hE : 0 < E)
  (hMnonneg : ∀ n, 0 ≤ M n)
  (hbal : ∀ {n : ℕ}, 0 < n →
   |Real.log n * M n - 2 * ze0 M n| ≤ E * M n)
  (hnorm : Tendsto (fun n : ℕ => M n / Real.log n) atTop (𝓝 δ)) :
  ∀ {n : ℕ}, 2 * (E + Real.log 2) ≤ Real.log n →
   |M n - δ * Real.log n| ≤ 7 * δ * (E + Real.log 2) := by
 let F : ℝ := E + Real.log 2
 have hlog2 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
 have hF : 0 < F := by dsimp [F]; linarith
 have hVnonneg : ∀ n, 0 ≤ ze0 M n := by
  intro n
  unfold ze0
  apply Finset.sum_nonneg
  intro i hi
  exact mul_nonneg (zY0 i) (hMnonneg i)
 have hVratio : Tendsto
   (fun n : ℕ => ze0 M n / (Real.log n)^2)
   atTop (𝓝 (δ / 2)) := by
  have hlog : Tendsto (fun n : ℕ => Real.log n) atTop atTop :=
   Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  have hlogpos : ∀ᶠ n : ℕ in atTop, 0 < Real.log n :=
   hlog.eventually (eventually_gt_atTop 0)
  have hratio := hnorm
  have hsmall : Tendsto (fun n : ℕ =>
    (E / Real.log n) * (M n / Real.log n)) atTop (𝓝 0) := by
   have hEinv : Tendsto (fun n : ℕ => E / Real.log n) atTop (𝓝 0) :=
    hlog.const_div_atTop E
   simpa using hEinv.mul hratio
  have hdiff : Tendsto (fun n : ℕ =>
    (Real.log n * M n - 2 * ze0 M n) /
     (Real.log n)^2) atTop (𝓝 0) := by
   rw [tendsto_zero_iff_abs_tendsto_zero]
   apply squeeze_zero' (Eventually.of_forall fun n => abs_nonneg _)
    ?_ hsmall
   filter_upwards [hlogpos] with n hn
   rw [abs_div, abs_of_pos (sq_pos_of_pos hn)]
   have hb := hbal (n := n) (by exact Nat.pos_of_ne_zero (by
    intro hn0; simp [hn0] at hn))
   calc
    |Real.log n * M n - 2 * ze0 M n| /
      (Real.log n)^2 ≤ (E * M n) / (Real.log n)^2 :=
     div_le_div_of_nonneg_right hb (sq_nonneg _)
    _ = (E / Real.log n) * (M n / Real.log n) := by
     field_simp
  have hrewrite : (fun n : ℕ =>
    (Real.log n * M n - 2 * ze0 M n) /
     (Real.log n)^2) =ᶠ[atTop] (fun n : ℕ =>
    M n / Real.log n -
     2 * ze0 M n / (Real.log n)^2) := by
   filter_upwards [hlogpos] with n hn
   field_simp
  have hdiff' : Tendsto (fun n : ℕ =>
    M n / Real.log n -
     2 * ze0 M n / (Real.log n)^2)
    atTop (𝓝 0) := hdiff.congr' hrewrite
  have hVtwo : Tendsto (fun n : ℕ =>
    2 * ze0 M n / (Real.log n)^2)
    atTop (𝓝 δ) := by
   have := (hnorm.sub hdiff')
   simpa [sub_eq_add_neg] using this
  exact (hVtwo.div_const 2).congr'
   (Filter.Eventually.of_forall (fun n => by ring))
 have hplusRatio : Tendsto (fun n : ℕ =>
   ze0 M n / (Real.log n + F)^2)
   atTop (𝓝 (δ / 2)) := by
  have hlog : Tendsto (fun n : ℕ => Real.log n) atTop atTop :=
   Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  have hFdiv : Tendsto (fun n : ℕ => F / Real.log n) atTop (𝓝 0) :=
   hlog.const_div_atTop F
  have hden : Tendsto (fun n : ℕ =>
    (Real.log n + F)^2 / (Real.log n)^2) atTop (𝓝 1) := by
   have hpow : Tendsto (fun n : ℕ => (1 + F / Real.log n)^2)
     atTop (𝓝 ((1 + 0)^2)) :=
    (tendsto_const_nhds.add hFdiv).pow 2
   have hpow' : Tendsto (fun n : ℕ => (1 + F / Real.log n)^2)
     atTop (𝓝 1) := by simpa using hpow
   refine hpow'.congr' ?_
   filter_upwards [hlog.eventually (eventually_ne_atTop 0)] with n hn
   field_simp
  have hquot := hVratio.div hden (by norm_num : (1 : ℝ) ≠ 0)
  have hquot' : Tendsto
    (fun n : ℕ =>
     (ze0 M n / (Real.log n)^2) /
      ((Real.log n + F)^2 / (Real.log n)^2))
    atTop (𝓝 ((δ / 2) / 1)) := hquot
  have heq : (fun n : ℕ =>
     (ze0 M n / (Real.log n)^2) /
      ((Real.log n + F)^2 / (Real.log n)^2)) =ᶠ[atTop]
    (fun n : ℕ =>
     ze0 M n / (Real.log n + F)^2) := by
   filter_upwards [hlog.eventually (eventually_gt_atTop 0)] with n hn
   have hnF : Real.log n + F ≠ 0 := ne_of_gt (by linarith)
   field_simp
  simpa using hquot'.congr' heq
 have hminusRatio : Tendsto (fun n : ℕ =>
   ze0 M n / (Real.log n - F)^2)
   atTop (𝓝 (δ / 2)) := by
  have hlog : Tendsto (fun n : ℕ => Real.log n) atTop atTop :=
   Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  have hFdiv : Tendsto (fun n : ℕ => F / Real.log n) atTop (𝓝 0) :=
   hlog.const_div_atTop F
  have hden : Tendsto (fun n : ℕ =>
    (Real.log n - F)^2 / (Real.log n)^2) atTop (𝓝 1) := by
   have hpow : Tendsto (fun n : ℕ => (1 - F / Real.log n)^2)
     atTop (𝓝 ((1 - 0)^2)) :=
    (tendsto_const_nhds.sub hFdiv).pow 2
   have hpow' : Tendsto (fun n : ℕ => (1 - F / Real.log n)^2)
     atTop (𝓝 1) := by simpa using hpow
   refine hpow'.congr' ?_
   filter_upwards [hlog.eventually (eventually_ne_atTop 0)] with n hn
   field_simp
  have hquot := hVratio.div hden (by norm_num : (1 : ℝ) ≠ 0)
  have hquot' : Tendsto
    (fun n : ℕ =>
     (ze0 M n / (Real.log n)^2) /
      ((Real.log n - F)^2 / (Real.log n)^2))
    atTop (𝓝 ((δ / 2) / 1)) := hquot
  have heq : (fun n : ℕ =>
     (ze0 M n / (Real.log n)^2) /
      ((Real.log n - F)^2 / (Real.log n)^2)) =ᶠ[atTop]
    (fun n : ℕ =>
     ze0 M n / (Real.log n - F)^2) := by
   filter_upwards [hlog.eventually (eventually_gt_atTop F)] with n hn
   have hn0 : Real.log n ≠ 0 := ne_of_gt (hF.trans hn)
   have hnF : Real.log n - F ≠ 0 := ne_of_gt (sub_pos.mpr hn)
   field_simp
  simpa using hquot'.congr' heq
 let V : ℕ → ℝ := ze0 M
 let Hp : ℕ → ℝ := fun n => V n / (Real.log n + F)^2
 have hHp_step : ∀ n : ℕ, Hp n ≤ Hp (n + 1) := by
  intro n
  by_cases hn0 : n = 0
  ·subst n
   simp [Hp, V, ze0]
  ·have hnpos : 0 < n := Nat.pos_of_ne_zero hn0
   have ht : 0 ≤ Real.log n := Real.log_natCast_nonneg n
   have ha : 0 ≤ Real.log (n + 1) - Real.log n :=
    zY0 n
   have hac : Real.log (n + 1) - Real.log n ≤ Real.log 2 :=
    zcZ0 hnpos
   have hbaln := hbal (n := n) hnpos
   have hupper : 2 * V n ≤ (Real.log n + E) * M n := by
    have hh := (abs_le.mp (by simpa [V] using hbaln)).1
    change 2 * ze0 M n ≤
     (Real.log n + E) * M n
    nlinarith [hh]
   have hdenE : 0 < Real.log n + E := by linarith
   have hlower : (Real.log n - E) * M n ≤
     2 * ze0 M n := by
    have hh := (abs_le.mp (by simpa [V] using hbaln)).2
    linarith
   have hMlower : 2 * V n / (Real.log n + E) ≤ M n :=
    (div_le_iff₀ hdenE).2 (by simpa [mul_comm] using hupper)
   have hfac := zda0 (t := Real.log n) (E := E)
    (c := Real.log 2) (a := Real.log (n + 1) - Real.log n)
    hE hlog2 ha hac ht
   have hstep : V n *
     ((Real.log n + (Real.log (n + 1) - Real.log n) + E + Real.log 2) /
      (Real.log n + E + Real.log 2)) ^ 2 ≤
     V n + (Real.log (n + 1) - Real.log n) * M n := by
    have hfac' := mul_le_mul_of_nonneg_left hfac
     (by simpa [V] using hVnonneg n)
    have hfac'' : V n *
      (1 + 2 * (Real.log (n + 1) - Real.log n) /
       (Real.log n + E)) ≤
      V n + (Real.log (n + 1) - Real.log n) * M n := by
     calc
      V n * (1 + 2 * (Real.log (n + 1) - Real.log n) /
        (Real.log n + E)) =
        V n + (Real.log (n + 1) - Real.log n) *
         (2 * V n / (Real.log n + E)) := by
          field_simp
      _ ≤ V n + (Real.log (n + 1) - Real.log n) * M n := by
       gcongr
    exact hfac'.trans hfac''
   have hden : 0 < (Real.log n + F)^2 := by
    exact sq_pos_of_pos (by linarith)
   have hcross : V n *
     (Real.log (n + 1) + F)^2 ≤
     (V n + (Real.log (n + 1) - Real.log n) * M n) *
      (Real.log n + F)^2 := by
    have hstep' := hstep
    have hlogsucc : Real.log (n + 1) =
      Real.log n + (Real.log (n + 1) - Real.log n) := by ring
    field_simp [ne_of_gt (by linarith :
     0 < Real.log n + E + Real.log 2),
     ne_of_gt (by linarith : 0 < Real.log n + E)] at hstep'
    rw [hlogsucc]
    dsimp [F]
    convert hstep' using 1 <;> ring_nf
   dsimp [Hp, V]
   rw [zbm0]
   have hposNext : 0 < Real.log (↑(n + 1)) + F := by
    have htNext : 0 ≤ Real.log (↑(n + 1)) :=
     Real.log_natCast_nonneg _
    linarith
   exact (div_le_div_iff₀ hden
    (sq_pos_of_pos hposNext)).2 (by simpa [V] using hcross)
 have hHp_mono : Monotone Hp := by
  exact monotone_nat_of_le_succ hHp_step
 have hHp_bound : ∀ n : ℕ, Hp n ≤ δ / 2 := by
  intro n
  apply ge_of_tendsto (by simpa [Hp, V] using hplusRatio)
  filter_upwards [eventually_ge_atTop n] with m hnm
  exact hHp_mono hnm
 let Hm : ℕ → ℝ := fun n =>
  V n / (Real.log n - F)^2
 have hminusRatio : Tendsto (fun n : ℕ =>
   V n / (Real.log n - F)^2)
   atTop (𝓝 (δ / 2)) := by
  have hlog : Tendsto (fun n : ℕ => Real.log n) atTop atTop :=
   Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  have hFdiv : Tendsto (fun n : ℕ => F / Real.log n) atTop (𝓝 0) :=
   hlog.const_div_atTop F
  have hden : Tendsto (fun n : ℕ =>
    (Real.log n - F)^2 / (Real.log n)^2) atTop (𝓝 1) := by
   have hpow : Tendsto (fun n : ℕ => (1 - F / Real.log n)^2)
     atTop (𝓝 ((1 - 0)^2)) :=
    (tendsto_const_nhds.sub hFdiv).pow 2
   have hpow' : Tendsto (fun n : ℕ => (1 - F / Real.log n)^2)
     atTop (𝓝 1) := by simpa using hpow
   refine hpow'.congr' ?_
   filter_upwards [hlog.eventually (eventually_ne_atTop 0)] with n hn
   field_simp
  have hquot := hVratio.div hden (by norm_num : (1 : ℝ) ≠ 0)
  have heq : (fun n : ℕ =>
     (V n / (Real.log n)^2) /
      ((Real.log n - F)^2 / (Real.log n)^2)) =ᶠ[atTop]
    (fun n : ℕ => V n / (Real.log n - F)^2) := by
   filter_upwards [hlog.eventually (eventually_gt_atTop F)] with n hn
   have hnlog : 0 < Real.log n := hF.trans hn
   have hnF : Real.log n - F ≠ 0 := ne_of_gt (sub_pos.mpr hn)
   field_simp [ne_of_gt hnlog, hnF]
  simpa [Hm] using hquot.congr' heq
 have hHm_step : ∀ {n : ℕ}, F < Real.log n → Hm (n + 1) ≤ Hm n := by
  intro n hnF
  have hnpos : 0 < n := by
   by_contra hn0
   have hnzero : n = 0 := Nat.eq_zero_of_not_pos hn0
   have : F < 0 := by simpa [hnzero] using hnF
   linarith
  have ht : 0 ≤ Real.log n := Real.log_natCast_nonneg n
  have ha : 0 ≤ Real.log (n + 1) - Real.log n :=
   zY0 n
  have hEF : E ≤ F := by dsimp [F]; linarith [hlog2]
  have hfac := zbn0 (t := Real.log n) (E := E) (F := F)
   (a := Real.log (n + 1) - Real.log n) hEF hnF ha
  have hbaln := hbal (n := n) hnpos
  have hlower : (Real.log n - E) * M n ≤ 2 * V n := by
   have hh := (abs_le.mp (by simpa [V] using hbaln)).2
   change (Real.log n - E) * M n ≤
    2 * ze0 M n
   nlinarith [hh]
  have hdenE : 0 < Real.log n - E := by
   have : E ≤ F := by dsimp [F]; linarith [hlog2]
   linarith
  have hMupper : M n ≤ 2 * V n / (Real.log n - E) :=
   (le_div_iff₀ hdenE).2 (by simpa [mul_comm] using hlower)
  have hstep : V n +
    (Real.log (n + 1) - Real.log n) * M n ≤
    V n * (1 + 2 * (Real.log (n + 1) - Real.log n) /
     (Real.log n - E)) := by
   have hmul := mul_le_mul_of_nonneg_left hMupper ha
   calc
    V n + (Real.log (n + 1) - Real.log n) * M n ≤
      V n + (Real.log (n + 1) - Real.log n) *
       (2 * V n / (Real.log n - E)) := by gcongr
    _ = V n * (1 + 2 * (Real.log (n + 1) - Real.log n) /
      (Real.log n - E)) := by field_simp
  have hfac' := mul_le_mul_of_nonneg_left hfac (hVnonneg n)
  have hcross' :
    (V n + (Real.log (n + 1) - Real.log n) * M n) *
      (Real.log n - F)^2 ≤
     V n * (Real.log (n + 1) - F)^2 := by
   have hc := zdb0 (t := Real.log n) (E := E) (F := F)
    (a := Real.log (n + 1) - Real.log n) (V := V n)
    (X := V n + (Real.log (n + 1) - Real.log n) * M n)
    hEF hnF ha (by simpa [V] using hVnonneg n) hstep
   convert hc using 1
   all_goals ring_nf
  have hstep' :
   (V n + (Real.log (n + 1) - Real.log n) * M n) /
    (Real.log (n + 1) - F)^2 ≤
   V n / (Real.log n - F)^2 := by
   have hdenOld : 0 < (Real.log n - F)^2 :=
    sq_pos_of_pos (sub_pos.mpr hnF)
   have hdenNext : 0 < (Real.log (n + 1) - F)^2 := by
    have htNext : 0 ≤ Real.log (n + 1) := by
     apply Real.log_nonneg
     norm_num
    exact sq_pos_of_pos (by linarith)
   exact (div_le_div_iff₀ hdenNext hdenOld).2 hcross'
  dsimp [Hm, V]
  rw [zbm0]
  simpa [V, Nat.cast_add, Nat.cast_one] using hstep'
 have hHm_tail : ∀ {n m : ℕ}, F < Real.log n → n ≤ m → Hm m ≤ Hm n := by
  intro n m hn hnm
  induction hnm with
  | refl => exact le_rfl
  | @step m hnm ih =>
   exact (hHm_step (n := m) (by
    have hlogmono : Real.log n ≤ Real.log m := by
     have hnpos : 0 < n := by
      by_contra hn0
      have hnzero : n = 0 := Nat.eq_zero_of_not_pos hn0
      have : F < 0 := by simpa [hnzero] using hn
      linarith
     have hmpos : 0 < m := hnpos.trans_le hnm
     have hnR : (0 : ℝ) < n := by exact_mod_cast hnpos
     have hmR : (0 : ℝ) < m := by exact_mod_cast hmpos
     exact Real.strictMonoOn_log.monotoneOn hnR hmR
      (by exact_mod_cast hnm)
    linarith)).trans ih
 have hHm_lower : ∀ {n : ℕ}, 2 * F ≤ Real.log n →
   δ / 2 ≤ Hm n := by
  intro n hn
  have hnF : F < Real.log n := by linarith
  apply le_of_tendsto (by simpa [Hm, V] using hminusRatio)
  filter_upwards [eventually_ge_atTop n] with m hnm
  exact hHm_tail hnF hnm
 intro n hn
 have hnpos : 0 < n := by
  by_contra hn0
  have hnzero : n = 0 := Nat.eq_zero_of_not_pos hn0
  have : 2 * F ≤ 0 := by simpa [hnzero] using hn
  linarith
 have ht : 0 ≤ Real.log n := Real.log_natCast_nonneg n
 have htF : 0 < Real.log n - F := by linarith
 have htPlus : 0 < Real.log n + F := by linarith
 have hVlow : δ * (Real.log n - F)^2 ≤
   2 * V n := by
  have h := hHm_lower hn
  have h' : δ / 2 ≤ V n / (Real.log n - F)^2 := by
   simpa [Hm] using h
  have hh := (le_div_iff₀ (sq_pos_of_pos htF)).mp h'
  nlinarith
 have hVup : 2 * V n ≤ δ * (Real.log n + F)^2 := by
  have h := hHp_bound n
  have h' : V n / (Real.log n + F)^2 ≤ δ / 2 := by
   simpa [Hp] using h
  have hh := (div_le_iff₀ (sq_pos_of_pos htPlus)).mp h'
  nlinarith
 have hbaln := hbal (n := n) hnpos
 have hupp : 2 * V n ≤ (Real.log n + E) * M n := by
  have hh := (abs_le.mp (by simpa [V] using hbaln)).1
  change 2 * ze0 M n ≤
   (Real.log n + E) * M n
  nlinarith [hh]
 have hlow : (Real.log n - E) * M n ≤ 2 * V n := by
  have hh := (abs_le.mp (by simpa [V] using hbaln)).2
  change (Real.log n - E) * M n ≤
   2 * ze0 M n
  nlinarith [hh]
 have hA : δ * (Real.log n - F)^2 ≤
   (Real.log n + F) * M n := by
  have hEF : E ≤ F := by dsimp [F]; linarith [hlog2]
  have hmon : (Real.log n + E) * M n ≤
    (Real.log n + F) * M n := by
   gcongr
   exact hMnonneg n
  exact hVlow.trans (hupp.trans hmon)
 have hB : (Real.log n - F) * M n ≤
   δ * (Real.log n + F)^2 := by
  have hEF : E ≤ F := by dsimp [F]; linarith [hlog2]
  have hmon : (Real.log n - F) * M n ≤
    (Real.log n - E) * M n := by
   have hM := hMnonneg n
   nlinarith
  exact hmon.trans (hlow.trans hVup)
 have hpolyLower :
   (δ * Real.log n - 7 * δ * F) *
     (Real.log n + F) ≤ δ * (Real.log n - F)^2 := by
  have hδF : 0 ≤ δ * F := mul_nonneg hδ.le hF.le
  have hterm : 0 ≤ (δ * F) * Real.log n :=
   mul_nonneg hδF ht
  have hterm2 : 0 ≤ (δ * F) * F :=
   mul_nonneg hδF hF.le
  nlinarith
 have hpolyUpper :
   δ * (Real.log n + F)^2 ≤
    (δ * Real.log n + 7 * δ * F) *
     (Real.log n - F) := by
  have hδF : 0 ≤ δ * F := mul_nonneg hδ.le hF.le
  have ht2 : 0 ≤ Real.log n - 2 * F := by linarith
  nlinarith [mul_nonneg hδF ht2]
 have hlowerMul :
   (δ * Real.log n - 7 * δ * F) *
     (Real.log n + F) ≤ M n * (Real.log n + F) := by
  calc
   (δ * Real.log n - 7 * δ * F) * (Real.log n + F) ≤
     δ * (Real.log n - F)^2 := hpolyLower
   _ ≤ (Real.log n + F) * M n := hA
   _ = M n * (Real.log n + F) := by ring
 have hupperMul :
   (M n) * (Real.log n - F) ≤
    (δ * Real.log n + 7 * δ * F) * (Real.log n - F) := by
  calc
   M n * (Real.log n - F) =
     (Real.log n - F) * M n := by ring
   _ ≤ δ * (Real.log n + F)^2 := hB
   _ ≤ (δ * Real.log n + 7 * δ * F) *
     (Real.log n - F) := hpolyUpper
 have hlower : δ * Real.log n - 7 * δ * F ≤ M n :=
  le_of_mul_le_mul_right hlowerMul htPlus
 have hupper : M n ≤ δ * Real.log n + 7 * δ * F :=
  le_of_mul_le_mul_right hupperMul htF
 apply abs_le.mpr
 constructor <;> linarith
end BoundedGaps.Maynard
end
end
section
noncomputable section
open scoped Topology
open Filter
namespace BoundedGaps.Maynard
lemma zdd0
  (M : ℕ → ℝ) (δ E : ℝ)
  (hδ : 0 < δ) (hE : 0 < E)
  (hMnonneg : ∀ n, 0 ≤ M n)
  (hMmono : Monotone M)
  (hbal : ∀ {n : ℕ}, 0 < n →
   |Real.log n * M n - 2 * ze0 M n| ≤ E * M n)
  (hnorm : Tendsto (fun n : ℕ => M n / Real.log n) atTop (𝓝 δ)) :
  ∀ n : ℕ,
   |M n - δ * Real.log n| ≤ 10 * δ * (E + Real.log 2) := by
 let F : ℝ := E + Real.log 2
 have hlog2 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
 have hF : 0 < F := by dsimp [F]; linarith
 have hδF : 0 < δ * F := mul_pos hδ hF
 have hlarge : ∀ {n : ℕ}, 2 * F ≤ Real.log n →
   |M n - δ * Real.log n| ≤ 7 * δ * F := by
  intro n hn
  exact zdc0 M δ E hδ hE hMnonneg hbal hnorm
   (n := n) (by simpa [F] using hn)
 intro n
 by_cases hnlarge : 2 * F ≤ Real.log n
 ·have hnBound := hlarge (n := n) hnlarge
  calc
   |M n - δ * Real.log n| ≤ 7 * δ * F := hnBound
   _ ≤ 10 * δ * F := by nlinarith
   _ = 10 * δ * (E + Real.log 2) := by rfl
 ·have hnsmall : Real.log n < 2 * F := lt_of_not_ge hnlarge
  let N : ℕ := ⌈Real.exp (2 * F)⌉₊
  have hNlower : Real.exp (2 * F) ≤ (N : ℝ) := by
   simpa [N] using (Nat.le_ceil (Real.exp (2 * F)))
  have hNpos : (0 : ℝ) < N := (Real.exp_pos _).trans_le hNlower
  have hNlarge : 2 * F ≤ Real.log N := by
   have hlog := Real.strictMonoOn_log.monotoneOn
    (Real.exp_pos _) hNpos hNlower
   simpa using hlog
  have hNupper : Real.log N ≤ 2 * F + Real.log 2 := by
   have hexpOne : (1 : ℝ) ≤ Real.exp (2 * F) := by
    rw [← Real.exp_zero]
    exact Real.exp_le_exp.mpr (by positivity)
   have hNlt : (N : ℝ) < Real.exp (2 * F) + 1 := by
    simpa [N] using Nat.ceil_lt_add_one (Real.exp_pos (2 * F)).le
   have hNtwo : (N : ℝ) ≤ 2 * Real.exp (2 * F) := by
    linarith
   have hlog := Real.strictMonoOn_log.monotoneOn hNpos
    (mul_pos (by norm_num) (Real.exp_pos _)) hNtwo
   rw [Real.log_mul (by norm_num : (2 : ℝ) ≠ 0)
    (Real.exp_ne_zero _), Real.log_exp] at hlog
   linarith
  have hnN : n ≤ N := by
   by_cases hn0 : n = 0
   ·simp [hn0]
   ·have hnpos : (0 : ℝ) < n := by
     exact_mod_cast Nat.pos_of_ne_zero hn0
    have hnExp : (n : ℝ) < Real.exp (2 * F) := by
     rw [← Real.exp_log hnpos]
     exact Real.exp_lt_exp.mpr hnsmall
    exact_mod_cast hnExp.le.trans hNlower
  have hNBound := hlarge (n := N) hNlarge
  have hMNupper : M N ≤ δ * Real.log N + 7 * δ * F := by
   have := (abs_le.mp hNBound).2
   linarith
  have hMnbound : M n ≤ 10 * δ * F := by
   have hmono := hMmono hnN
   have hlog2F : Real.log 2 ≤ F := by dsimp [F]; linarith
   nlinarith
  have hlogn : 0 ≤ Real.log n := Real.log_natCast_nonneg n
  have hMn := hMnonneg n
  rw [abs_le]
  constructor <;> nlinarith
end BoundedGaps.Maynard
end
end
section
noncomputable section
namespace BoundedGaps.Maynard
open Filter Real
lemma zde0
  {W : ℕ} (hW : 0 < W) (hSq : Squarefree W) :
  Tendsto (fun Q : ℕ =>
   za0 W Q / Real.log Q)
   atTop (nhds (zj0 W)) := by
 let Ccorr : ℝ := 2 * (Real.exp 16 +
  4 * zi0)
 let Charm : ℝ := Real.log 2 *
  ∑ d ∈ W.divisors, (1 : ℝ) / d
 have hlog : Tendsto (fun Q : ℕ => Real.log Q) atTop atTop :=
  Real.tendsto_log_atTop.comp
   (tendsto_natCast_atTop_atTop (R := ℝ))
 have hlogPos : ∀ᶠ Q : ℕ in atTop, 0 < Real.log Q :=
  hlog.eventually (eventually_gt_atTop 0)
 have hCorrEnvelope :
   Tendsto (fun _Q : ℕ => Ccorr / Real.log _Q)
    atTop (nhds 0) := hlog.const_div_atTop Ccorr
 have hCorr : Tendsto (fun Q : ℕ =>
   (za0 W Q -
    zc0 W Q) / Real.log Q)
   atTop (nhds 0) := by
  rw [tendsto_zero_iff_abs_tendsto_zero]
  apply squeeze_zero' (Eventually.of_forall fun Q => abs_nonneg _) ?_
   hCorrEnvelope
  filter_upwards [hlogPos] with Q hQlog
  rw [abs_div, abs_of_pos hQlog]
  exact div_le_div_of_nonneg_right
   (zcH0 W Q)
   hQlog.le
 have hFirst : Tendsto (fun Q : ℕ =>
   2 * (W.divisors.card : ℝ) / Q) atTop (nhds 0) :=
  (tendsto_natCast_atTop_atTop (R := ℝ)).const_div_atTop
   (2 * (W.divisors.card : ℝ))
 have hHarmEnvelope : Tendsto (fun Q : ℕ =>
   (2 * (W.divisors.card : ℝ) / Q + Charm) / Real.log Q)
   atTop (nhds 0) := by
  exact (hFirst.add_const Charm).div_atTop hlog
 have hHarmError : Tendsto (fun Q : ℕ =>
   (zc0 W Q -
    zx0 W Q) / Real.log Q)
   atTop (nhds 0) := by
  rw [tendsto_zero_iff_abs_tendsto_zero]
  apply squeeze_zero' (Eventually.of_forall fun Q => abs_nonneg _) ?_
   hHarmEnvelope
  filter_upwards [eventually_ge_atTop W, hlogPos] with Q hWQ hQlog
  rw [abs_div, abs_of_pos hQlog]
  exact div_le_div_of_nonneg_right
   (by simpa [zT0, Charm] using
    zcj0 hW hSq hWQ)
   hQlog.le
 let B : ℝ := Real.eulerMascheroniConstant +
  zK0 W
 have hB : Tendsto (fun Q : ℕ => B / Real.log Q)
   atTop (nhds 0) := hlog.const_div_atTop B
 have hMainModel : Tendsto (fun Q : ℕ =>
   zj0 W * (1 + B / Real.log Q))
   atTop (nhds (zj0 W)) := by
  have hDensity : Tendsto (fun _Q : ℕ => zj0 W)
    atTop (nhds (zj0 W)) := tendsto_const_nhds
  have hOne : Tendsto (fun _Q : ℕ => (1 : ℝ))
    atTop (nhds (1 : ℝ)) := tendsto_const_nhds
  simpa using hDensity.mul (hOne.add hB)
 have hMain : Tendsto (fun Q : ℕ =>
   zx0 W Q / Real.log Q)
   atTop (nhds (zj0 W)) := by
  apply hMainModel.congr'
  filter_upwards [hlogPos] with Q hQlog
  unfold zx0
  dsimp [B]
  field_simp [hQlog.ne']
  ring
 have hHarm : Tendsto (fun Q : ℕ =>
   zc0 W Q / Real.log Q)
   atTop (nhds (zj0 W)) := by
  have h := hHarmError.add hMain
  simpa only [zero_add] using h.congr'
   (Eventually.of_forall fun Q => by ring)
 have h := hCorr.add hHarm
 simpa only [zero_add] using h.congr'
  (Eventually.of_forall fun Q => by ring)
end BoundedGaps.Maynard
end
end
section
noncomputable section
namespace BoundedGaps.Maynard
open Filter
open scoped Topology
lemma zdf0 :
  ∃ K : ℝ, 0 < K ∧
   ∀ {D P Q : ℕ}, 0 < P →
    Squarefree (primorial D * P) →
    |za0 (primorial D * P) Q -
      zj0 (primorial D * P) * Real.log Q| ≤
     10 * zj0 (primorial D * P) *
      (K + Real.log D + zg0 P + Real.log 2) := by
 obtain ⟨K₀, hK₀, hbalance⟩ :=
  zcY0
 let K : ℝ := K₀ + 1
 have hK : 0 < K := by dsimp [K]; linarith
 refine ⟨K, hK, ?_⟩
 intro D P Q hP hSq
 let W : ℕ := primorial D * P
 let M : ℕ → ℝ := fun n => za0 W n
 let δ : ℝ := zj0 W
 let E : ℝ := K + Real.log D + zg0 P
 have hW : 0 < W := by
  dsimp [W]
  exact Nat.mul_pos (primorial_pos D) hP
 have hlogD : 0 ≤ Real.log D := Real.log_natCast_nonneg D
 have hmass : 0 ≤ zg0 P := by
  unfold zg0
  positivity
 have hE : 0 < E := by dsimp [E]; linarith
 have hδ : 0 < δ := by
  unfold δ zj0
  exact div_pos
   (by exact_mod_cast Nat.totient_pos.mpr hW)
   (by exact_mod_cast hW)
 have hMmono : Monotone M := by
  simpa [M] using
   (zbL0 (W := W))
 have hMzero : M 0 = 0 := by
  simp [M, za0]
 have hMnonneg : ∀ n, 0 ≤ M n := by
  intro n
  rw [← hMzero]
  exact hMmono (Nat.zero_le n)
 have hbal : ∀ {n : ℕ}, 0 < n →
   |Real.log n * M n - 2 * ze0 M n| ≤
    E * M n := by
  intro n hn
  have h₀ := hbalance (D := D) (P := P) (Q := n) hP hn
  have hM : 0 ≤ za0 W n := hMnonneg n
  have hKle : K₀ + Real.log D + zg0 P ≤ E := by
   dsimp [E, K]
   linarith
  have h₁ := h₀.trans (mul_le_mul_of_nonneg_right hKle hM)
  simpa [M, E, W, ze0,
   zH0] using h₁
 have hnorm : Tendsto (fun n : ℕ => M n / Real.log n)
   atTop (nhds δ) := by
  simpa [M, δ, W] using
   zde0 hW hSq
 have h := zdd0 M δ E hδ hE hMnonneg hMmono
  hbal hnorm Q
 simpa [M, δ, E, W] using h
end BoundedGaps.Maynard
end
end
section
namespace Erdos964
def L (a : ℕ) (x : ℕ) : ℕ := a * x + 1
end Erdos964
end
section
namespace Erdos964
open scoped BigOperators
open BoundedGaps.Maynard UniqueFactorizationMonoid
lemma zdg0 (M r : ℕ) (hM : M ≠ 0) :
  r.Coprime (radical M) ↔ r.Coprime M := by
 constructor
 ·intro h
  exact (h.pow_right M).coprime_dvd_right (Nat.dvd_radical_pow_self hM)
 ·exact fun h => h.coprime_dvd_right radical_dvd_self
lemma zbo0 (M : ℕ) (hM : 0 < M) :
  (M.totient : ℝ) / M = ∏ p ∈ M.primeFactors, (1 - (p : ℝ)⁻¹) := by
 have h := congrArg (fun q : ℚ => (q : ℝ)) (Nat.totient_eq_mul_prod_factors M)
 norm_num only [Rat.cast_natCast, Rat.cast_mul, Rat.cast_prod, Rat.cast_sub,
  Rat.cast_one, Rat.cast_inv] at h
 have hM0 : (M : ℝ) ≠ 0 := by exact_mod_cast hM.ne'
 rw [h]
 field_simp
lemma zdh0 (M : ℕ) (hM : 0 < M) :
  zj0 (radical M) = zj0 M := by
 unfold zj0
 rw [zbo0 _ (Nat.radical_pos M),
  zbo0 M hM, Nat.primeFactors_radical]
lemma zdi0 (M Q : ℕ) (hM : M ≠ 0) :
  za0 (radical M) Q = za0 M Q := by
 unfold za0
 apply Finset.sum_congr rfl
 intro n _
 simp only [zdg0 M n hM]
lemma zdj0 (M : ℕ) :
  zg0 (radical M) = zg0 M := by
 unfold zg0
 rw [Nat.primeFactors_radical]
end Erdos964
end
section
namespace Erdos964
open scoped BigOperators
open BoundedGaps.Maynard UniqueFactorizationMonoid
lemma exists_uniform_scalar_coprime_mean_error :
  ∃ K : ℝ, 0 < K ∧ ∀ M Q : ℕ, 0 < M →
   |za0 M Q - zj0 M * Real.log Q| ≤
    10 * zj0 M * (K + zg0 M + Real.log 2) := by
 obtain ⟨K, hK, hbound⟩ :=
  zdf0
 refine ⟨K, hK, ?_⟩
 intro M Q hM
 have hsq : Squarefree (primorial 1 * radical M) := by
  simpa only [primorial_one, one_mul] using (squarefree_radical (a := M))
 have h := hbound (D := 1) (P := radical M) (Q := Q) (Nat.radical_pos M) hsq
 simp only [primorial_one, one_mul, Nat.cast_one, Real.log_one, add_zero,
  zdi0 M Q hM.ne', zdh0 M hM,
  zdj0] at h
 exact h
end Erdos964
end


theorem OMA.solution : OMA.R_Erdos946_erdos_946_variants_spiro_5040_R2_H1_R1_H4_R1.H1 := by
  unfold OMA.R_Erdos946_erdos_946_variants_spiro_5040_R2_H1_R1_H4_R1.H1
  first
  | exact Erdos964.exists_uniform_scalar_coprime_mean_error
  | (intros; apply Erdos964.exists_uniform_scalar_coprime_mean_error <;> assumption)
