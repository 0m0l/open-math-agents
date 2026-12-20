import OMAReductions.R_Erdos946_erdos_946_variants_spiro_5040_R2_H1_R1_H4_R1
import Mathlib

section
open Finset Real
open scoped ArithmeticFunction.vonMangoldt
open OMA.R_Erdos946_erdos_946_variants_spiro_5040_R2_H1_R1 (cr ef)
class K_SL : Prop where
  h : ∀k c:ℕ,1≤k→1≤c→∀ε:ℝ,0<ε→∃Y:ℝ,2≤Y∧∀N p L U:ℕ,1≤N→0<p→Y≤N/p→p*L≤k*N+c-1→k*(2*N)+c-1≤p*U→|(#{r∈filter Nat.Prime (Ioc L U)|k*N+c-1<p*r∧p*r≤k*(2*N)+c-1}:ℝ)-k*(N/p)/log (N/p)|≤ε*(N/p/log (N/p))
class K_BV : Prop where
  h : ∀A:ℝ,0≤A→∃C:ℝ,0≤C∧∃X0:ℕ,4≤X0∧∀x:ℕ,X0≤x→∀Q:ℕ,Q≤√x/log x^(A+5)→∑q∈Icc 1 Q,(if h:0<q then sup' _ (cr h) fun a=>|(#{n∈range (x+1)|n.Prime∧n%q=a%q}:ℝ)-x.primeCounting/q.totient| else 0)≤C*x/log x^A
class K_SAS : Prop where
  h : ∀a:ℕ,∀η θ:ℝ,0<η→0<θ→θ<1→∃C:ℝ,0≤C∧∃L0:ℕ,16≤L0∧∀L:ℕ,L0≤L→∀P:Finset ℕ,(∀p∈P,p.Prime)→(∀p∈P,p≤L)→(∀p∈P,(L:ℝ)^η<p)→let Q:=⌊(L:ℝ)^θ⌋₊;let f:=fun z=>image (fun pq:ℕ×ℕ=>pq.1*pq.2) {pq∈P×ˢfilter Nat.Prime (Ioc L (L^2))|pq.1*pq.2≤z};∀X:ℕ→ℕ,(∀q,0<q→q≤Q→X q∈Icc 1 (L^2))→∀r:ℕ→ℕ,(∀q,0<q→q≤Q→(r q).Coprime q)→∑q∈Ioc 0 Q,|(#{n∈f (X q)|n≡r q[MOD q]}:ℝ)-#(f (X q))/q.totient|≤C*L^2/log L^a
class K_UCM : Prop where
  h : ∃K:ℝ,0<K∧∀M Q:ℕ,0<M→|(∑n∈Icc 1 Q,if Squarefree n∧n.Coprime M then 1/(n.totient:ℝ) else 0)-M.totient/M*log Q|≤10*(M.totient/M)*(K+∑p∈M.primeFactors,log p/p+log 2)
end

section
variable [K_SL] [K_BV] [K_SAS] [K_UCM]
section
namespace BoundedGaps.Maynard
open scoped BigOperators
noncomputable section
lemma zfo0
  {n : ℕ} (hn : Squarefree n) :
  n ≤ n.totient * n.divisors.card := by
 have hn0 : n ≠ 0 := hn.ne_zero
 have htot : n.totient = ∏ p ∈ n.primeFactors, (p - 1) := by
  rw [Nat.totient_eq_div_primeFactors_mul,
   Nat.prod_primeFactors_of_squarefree hn,
   Nat.div_self (Nat.pos_of_ne_zero hn0), one_mul]
 have hcard : n.divisors.card = ∏ p ∈ n.primeFactors, 2 := by
  rw [Nat.card_divisors hn0]
  apply Finset.prod_congr rfl
  intro p hp
  rw [Nat.factorization_eq_one_of_squarefree hn
   (Nat.prime_of_mem_primeFactors hp) (Nat.dvd_of_mem_primeFactors hp)]
 calc
  n = ∏ p ∈ n.primeFactors, p :=
   (Nat.prod_primeFactors_of_squarefree hn).symm
  _ ≤ ∏ p ∈ n.primeFactors, ((p - 1) * 2) := by
   refine Finset.prod_le_prod (fun p hp => Nat.zero_le _) ?_
   intro p hp
   have hp2 := (Nat.prime_of_mem_primeFactors hp).two_le
   omega
  _ = (∏ p ∈ n.primeFactors, (p - 1)) *
    ∏ p ∈ n.primeFactors, 2 := by
   rw [Finset.prod_mul_distrib]
  _ = n.totient * n.divisors.card := by rw [htot, hcard]
lemma zfp0
  {n : ℕ} (hn : Squarefree n) :
  (Nat.totient n : ℝ)⁻¹ ≤ (n.divisors.card : ℝ) / n := by
 have hnpos : 0 < n := Nat.pos_of_ne_zero hn.ne_zero
 have hφpos : 0 < n.totient := Nat.totient_pos.mpr hnpos
 have hnat := zfo0 hn
 have hreal : (n : ℝ) ≤ (n.totient : ℝ) * n.divisors.card := by
  exact_mod_cast hnat
 rw [inv_eq_one_div]
 rw [div_le_div_iff₀ (by exact_mod_cast hφpos) (by exact_mod_cast hnpos)]
 simpa [mul_comm] using hreal
end
end BoundedGaps.Maynard
end
section
namespace BoundedGaps.Maynard
open scoped BigOperators
def zx0 (q : ℕ) : Finset ℕ :=
 (Finset.range q).filter (Nat.Coprime · q)
lemma zbW0 {q : ℕ} (hq : 0 < q) :
  (zx0 q).Nonempty := by
 by_cases hq1 : q = 1
 ·subst q
  simp [zx0]
 ·have hq0 : q ≠ 0 := Nat.ne_of_gt hq
  have h1q : 1 < q :=
   Nat.one_lt_iff_ne_zero_and_ne_one.mpr ⟨hq0, hq1⟩
  refine ⟨1, ?_⟩
  simp [zx0, h1q]
def primeCountUpTo (x q a : ℕ) : ℕ :=
 ((Finset.range (x + 1)).filter
  (fun n => n.Prime ∧ n % q = a % q)).card
def zbo0 (x : ℕ) : ℕ :=
 Nat.primeCounting x
noncomputable def zbp0 (x q a : ℕ) : ℝ :=
 |(primeCountUpTo x q a : ℝ) -
  (zbo0 x : ℝ) / (Nat.totient q : ℝ)|
noncomputable def zj0 (x q : ℕ) : ℝ :=
 if hq : 0 < q then
  (zx0 q).sup' (zbW0 hq)
   (zbp0 x q)
 else 0
noncomputable def modulusCutoff (θ : ℝ) (x : ℕ) : ℕ :=
 ⌊Real.rpow (x : ℝ) θ⌋₊
def hasPrimeLevel (θ : ℝ) : Prop :=
 ∀ A : ℝ, 0 < A →
  ∃ C : ℝ, 0 ≤ C ∧ ∃ X₀ : ℕ, 3 ≤ X₀ ∧
   ∀ x : ℕ, X₀ ≤ x →
    (∑ q ∈ Finset.Icc 1 (modulusCutoff θ x),
     zj0 x q) ≤
     C * (x : ℝ) / Real.rpow (Real.log (x : ℝ)) A
end BoundedGaps.Maynard
end
section
namespace BoundedGaps.Maynard
open scoped ArithmeticFunction.Moebius BigOperators
private lemma divisors_gcd_eq_filter_m2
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
structure zmI0 where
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
private lemma sum_moebius_divisors_gcd_m4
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
namespace BoundedGaps.Maynard
noncomputable section
lemma zbL0 {x : ℕ} (hx : 4 ≤ x) :
  1 ≤ Real.log (x : ℝ) := by
 have hlogTwo : (1 / 2 : ℝ) < Real.log 2 :=
  (by norm_num : (1 / 2 : ℝ) < 0.6931471803).trans Real.log_two_gt_d9
 calc
  (1 : ℝ) ≤ 2 * Real.log 2 := by linarith
  _ = Real.log 4 := Real.log_four_eq.symm
  _ ≤ Real.log (x : ℝ) := by
   apply Real.log_le_log (by norm_num)
   exact_mod_cast hx
end
end BoundedGaps.Maynard
end
section
namespace BoundedGaps.Maynard
open scoped BigOperators
lemma zfq0 :
  ∀ A : ℝ, 0 ≤ A →
   ∃ C : ℝ, 0 ≤ C ∧
    ∃ X0 : ℕ, 4 ≤ X0 ∧
     ∀ x : ℕ, X0 ≤ x →
      ∀ Q : ℕ,
       (Q : ℝ) ≤ Real.sqrt (x : ℝ) /
         Real.rpow (Real.log (x : ℝ)) (A + 5) →
        (∑ q ∈ Finset.Icc 1 Q,
          zj0 x q) ≤
         C * (x : ℝ) /
          Real.rpow (Real.log (x : ℝ)) A := by
 intros
 apply K_BV.h <;> assumption
end BoundedGaps.Maynard
end
section
namespace BoundedGaps.Maynard
open Filter
lemma zfr0
  (theta A : ℝ) (htheta : theta < 1 / 2) :
  ∃ X0 : ℕ, 2 ≤ X0 ∧
   ∀ x : ℕ, X0 ≤ x →
    (modulusCutoff theta x : ℝ) ≤
     Real.sqrt (x : ℝ) /
      Real.rpow (Real.log (x : ℝ)) (A + 5) := by
 have hgap : 0 < (1 / 2 : ℝ) - theta := sub_pos.mpr htheta
 have hdom :=
  ((isLittleO_log_rpow_rpow_atTop (A + 5) hgap).comp_tendsto
   tendsto_natCast_atTop_atTop).eventuallyLE
 rw [Filter.eventually_atTop] at hdom
 obtain ⟨N, hN⟩ := hdom
 refine ⟨max 2 N, le_max_left _ _, ?_⟩
 intro x hx
 have hNx : N ≤ x := (le_max_right 2 N).trans hx
 have hx2 : 2 ≤ x := (le_max_left 2 N).trans hx
 have hxpos : (0 : ℝ) < (x : ℝ) := by positivity
 have hlogpos : 0 < Real.log (x : ℝ) := by
  apply Real.log_pos
  exact_mod_cast (show 1 < x by omega)
 have hgrowth := hN x hNx
 simp only [Function.comp_apply, Real.norm_eq_abs] at hgrowth
 rw [abs_of_nonneg (Real.rpow_nonneg hlogpos.le (A + 5)),
  abs_of_nonneg (Real.rpow_nonneg hxpos.le ((1 / 2 : ℝ) - theta))] at hgrowth
 have hfloor :
   (modulusCutoff theta x : ℝ) ≤ Real.rpow (x : ℝ) theta := by
  exact Nat.floor_le (Real.rpow_nonneg hxpos.le theta)
 have hlogpowpos :
   0 < Real.rpow (Real.log (x : ℝ)) (A + 5) :=
  Real.rpow_pos_of_pos hlogpos _
 apply (le_div_iff₀ hlogpowpos).2
 calc
  (modulusCutoff theta x : ℝ) *
     Real.rpow (Real.log (x : ℝ)) (A + 5) ≤
    Real.rpow (x : ℝ) theta *
     Real.rpow (Real.log (x : ℝ)) (A + 5) :=
   mul_le_mul_of_nonneg_right hfloor
    (Real.rpow_nonneg hlogpos.le _)
  _ ≤ Real.rpow (x : ℝ) theta *
    Real.rpow (x : ℝ) ((1 / 2 : ℝ) - theta) :=
   mul_le_mul_of_nonneg_left hgrowth
    (Real.rpow_nonneg hxpos.le _)
  _ = Real.rpow (x : ℝ)
    (theta + ((1 / 2 : ℝ) - theta)) :=
   (Real.rpow_add hxpos theta ((1 / 2 : ℝ) - theta)).symm
  _ = Real.rpow (x : ℝ) (1 / 2 : ℝ) := by ring_nf
  _ = Real.sqrt (x : ℝ) := (Real.sqrt_eq_rpow (x : ℝ)).symm
lemma zfs0 {theta : ℝ}
  (htheta : theta < 1 / 2) :
  hasPrimeLevel theta := by
 intro A hA
 obtain ⟨C, hC, Xsave, hXsave, hsave⟩ :=
  zfq0 A hA.le
 obtain ⟨Xcut, hXcut, hcut⟩ :=
  zfr0 theta A htheta
 refine ⟨C, hC, max Xsave Xcut, ?_, ?_⟩
 ·exact (show 3 ≤ Xsave by omega).trans (le_max_left _ _)
 ·intro x hx
  exact hsave x ((le_max_left Xsave Xcut).trans hx)
   (modulusCutoff theta x)
   (hcut x ((le_max_right Xsave Xcut).trans hx))
end BoundedGaps.Maynard
end
section
noncomputable section
namespace BoundedGaps.Maynard
open Finset Nat Real ArithmeticFunction
noncomputable def zba0 (n : ℕ) : ℝ :=
 ∑ d ∈ Ioc 0 n, ArithmeticFunction.vonMangoldt d / (d : ℝ)
noncomputable def zR0 (n : ℕ) : ℝ :=
 ∑ p ∈ Nat.primesLE n, Real.log p / (p : ℝ)
private noncomputable def zbq0 (n : ℕ) : ℝ :=
 (∑ d ∈ Ioc 0 n,
  ArithmeticFunction.vonMangoldt d * (n / d : ℕ)) / (n : ℝ)
private noncomputable def zbw0 (n : ℕ) : ℝ :=
 ∑ d ∈ Ioc 0 n,
  (if d.Prime then 0 else ArithmeticFunction.vonMangoldt d) / (d : ℝ)
lemma zdw0 (n : ℕ) :
  (∑ m ∈ Ioc 0 n, Real.log m) = Real.log n ! := by
 induction n with
 | zero => simp
 | succ n ih =>
   rw [sum_Ioc_succ_top (Nat.zero_le n), ih, Nat.factorial_succ,
    Nat.cast_mul, Real.log_mul]
   ·ring
   ·exact_mod_cast Nat.succ_ne_zero n
   ·exact_mod_cast Nat.factorial_ne_zero n
lemma zdx0 (n : ℕ) :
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
private lemma zft0 {n : ℕ} (hn : 0 < n) :
  zbq0 n ≤ zba0 n := by
 unfold zbq0 zba0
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
private lemma zfu0 {n : ℕ} (hn : 0 < n) :
  zba0 n ≤ zbq0 n + Chebyshev.psi n / n := by
 unfold zba0 zbq0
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
private lemma zfv0 {n : ℕ} (hn : 0 < n) :
  Real.log n - 1 ≤ zbq0 n := by
 have hsum := zdx0 n
 have hfactorial := zdw0 n
 have hstirling := Stirling.le_log_factorial_stirling hn.ne'
 have hlogn : 0 ≤ Real.log n := Real.log_natCast_nonneg n
 have hlog2pi : 0 ≤ Real.log (2 * Real.pi) := by
  apply Real.log_nonneg
  nlinarith [Real.pi_gt_three]
 have hbasic : (n : ℝ) * Real.log n - n ≤ Real.log n ! := by
  linarith
 unfold zbq0
 rw [← hsum, hfactorial]
 apply (le_div_iff₀ (by exact_mod_cast hn)).2
 nlinarith
private lemma zfw0 {n : ℕ} (hn : 0 < n) :
  zbq0 n ≤ Real.log n := by
 have hsum := zdx0 n
 have hfactorial := zdw0 n
 have hfacReal : (n ! : ℝ) ≤ (n : ℝ) ^ n := by
  exact_mod_cast Nat.factorial_le_pow n
 have hlogFac : Real.log (n ! : ℝ) ≤ Real.log ((n : ℝ) ^ n) := by
  exact Real.strictMonoOn_log.monotoneOn
   (by simp only [Set.mem_Ioi]; positivity)
   (by simp only [Set.mem_Ioi]; positivity) hfacReal
 rw [Real.log_pow] at hlogFac
 unfold zbq0
 rw [← hsum, hfactorial]
 apply (div_le_iff₀ (by exact_mod_cast hn)).2
 nlinarith
lemma zfx0 (n : ℕ) :
  |zba0 n - Real.log n| ≤ Real.log 4 + 4 := by
 rcases n.eq_zero_or_pos with rfl | hn
 ·have hC : (0 : ℝ) ≤ Real.log 4 + 4 := by
   have hlog4 : (0 : ℝ) ≤ Real.log (4 : ℝ) :=
    Real.log_nonneg (by norm_num)
   linarith
  simpa [zba0] using hC
 have hlowerFloor := zfv0 hn
 have hupperFloor := zfw0 hn
 have hfloorLe := zft0 hn
 have hharmonicUpper := zfu0 hn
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
private lemma zfy0 (n : ℕ) :
  zba0 n =
   zR0 n + zbw0 n := by
 classical
 unfold zba0 zR0
  zbw0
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
private lemma zfz0 :
  Summable fun n : ℕ =>
   (if n.Prime then 0 else ArithmeticFunction.vonMangoldt n) / (n : ℝ) := by
 let : Subsingleton (ZMod 1) := ZMod.subsingleton_iff.mpr rfl
 have hcast : ∀ n : ℕ, (n : ZMod 1) = 0 :=
  fun n => Subsingleton.elim _ _
 simpa [ArithmeticFunction.vonMangoldt.residueClass, hcast] using
  (ArithmeticFunction.vonMangoldt.summable_residueClass_non_primes_div
   (0 : ZMod 1))
lemma zcl0 :
  ∃ C : ℝ, ∀ n : ℕ,
   |zR0 n - Real.log n| ≤ C := by
 let f : ℕ → ℝ := fun d =>
  (if d.Prime then 0 else ArithmeticFunction.vonMangoldt d) / (d : ℝ)
 refine ⟨Real.log 4 + 4 + ∑' d : ℕ, f d, fun n => ?_⟩
 have hfNonneg (d : ℕ) : 0 ≤ f d := by
  unfold f
  split_ifs <;> positivity
 have hfSummable : Summable f := zfz0
 have hnonprimeNonneg : 0 ≤ zbw0 n := by
  change 0 ≤ ∑ d ∈ Ioc 0 n, f d
  exact Finset.sum_nonneg fun d hd => hfNonneg d
 have hnonprimeLe : zbw0 n ≤ ∑' d : ℕ, f d := by
  change (∑ d ∈ Ioc 0 n, f d) ≤ ∑' d : ℕ, f d
  exact hfSummable.sum_le_tsum (Ioc 0 n) fun d hd => hfNonneg d
 have hsplit := zfy0 n
 have heq : zR0 n - Real.log n =
   (zba0 n - Real.log n) -
    zbw0 n := by
  rw [hsplit]
  ring
 rw [heq]
 calc
  |(zba0 n - Real.log n) -
    zbw0 n| ≤
    |zba0 n - Real.log n| +
     |zbw0 n| := abs_sub _ _
  _ ≤ (Real.log 4 + 4) + (∑' d : ℕ, f d) := by
   apply add_le_add (zfx0 n)
   rwa [abs_of_nonneg hnonprimeNonneg]
end BoundedGaps.Maynard
end
end
section
noncomputable section
namespace BoundedGaps.Maynard
open Finset Nat Real
noncomputable def zu0 (P : ℕ) : ℝ :=
 ∑ p ∈ P.primeFactors, Real.log p / (p : ℝ)
end BoundedGaps.Maynard
end
end
section
noncomputable section
namespace BoundedGaps.Maynard
open Finset Nat Real
lemma zfA0
  {P T : ℕ} (hPsq : Squarefree P) (hT : 0 < T) :
  zu0 P ≤
   zR0 T + Real.log P / T := by
 classical
 let low := P.primeFactors.filter (fun p => p ≤ T)
 let high := P.primeFactors.filter (fun p => ¬p ≤ T)
 let f : ℕ → ℝ := fun p => Real.log p / (p : ℝ)
 have hsplit :
   (∑ p ∈ low, f p) + ∑ p ∈ high, f p =
    ∑ p ∈ P.primeFactors, f p := by
  exact Finset.sum_filter_add_sum_filter_not P.primeFactors
   (fun p => p ≤ T) f
 have hlow : (∑ p ∈ low, f p) ≤ zR0 T := by
  unfold zR0
  apply Finset.sum_le_sum_of_subset_of_nonneg
  ·intro p hp
   have hpData := Finset.mem_filter.mp hp
   have hpPrime := (Nat.mem_primeFactors.mp hpData.1).1
   exact Nat.mem_primesLE.mpr ⟨hpData.2, hpPrime⟩
  ·intro p hpT hpNot
   positivity
 have hhighPoint : ∀ p ∈ high, f p ≤ Real.log p / T := by
  intro p hp
  have hpData := Finset.mem_filter.mp hp
  have hpPrime := (Nat.mem_primeFactors.mp hpData.1).1
  have hTp : T ≤ p := by omega
  exact div_le_div_of_nonneg_left (Real.log_natCast_nonneg p)
   (by exact_mod_cast hT) (by exact_mod_cast hTp)
 have hhighSubset : high ⊆ P.primeFactors := Finset.filter_subset _ _
 have hlogsum :
   (∑ p ∈ P.primeFactors, Real.log p) = Real.log P := by
  have hprodNat := Nat.prod_primeFactors_of_squarefree hPsq
  have hprodReal : (∏ p ∈ P.primeFactors, (p : ℝ)) = (P : ℝ) := by
   rw [← Nat.cast_prod]
   exact congrArg (fun n : ℕ => (n : ℝ)) hprodNat
  calc
   (∑ p ∈ P.primeFactors, Real.log p) =
     Real.log (∏ p ∈ P.primeFactors, (p : ℝ)) := by
    exact (Real.log_prod (fun p hp => by
     have hpPrime := (Nat.mem_primeFactors.mp hp).1
     exact_mod_cast hpPrime.ne_zero)).symm
   _ = Real.log P := congrArg Real.log hprodReal
 have hhigh : (∑ p ∈ high, f p) ≤ Real.log P / T := by
  calc
   (∑ p ∈ high, f p) ≤
     ∑ p ∈ high, Real.log p / T := by
    exact Finset.sum_le_sum hhighPoint
   _ ≤ ∑ p ∈ P.primeFactors, Real.log p / T := by
    apply Finset.sum_le_sum_of_subset_of_nonneg hhighSubset
    intro p hpP hpNot
    positivity
   _ = Real.log P / T := by
    rw [← Finset.sum_div, hlogsum]
 unfold zu0
 change (∑ p ∈ P.primeFactors, f p) ≤ _
 rw [← hsplit]
 exact add_le_add hlow hhigh
lemma zfB0 :
  ∃ C : ℝ, ∀ {P T : ℕ}, Squarefree P → 0 < T →
   zu0 P ≤
    Real.log T + C + Real.log P / T := by
 obtain ⟨C, hC⟩ := zcl0
 refine ⟨C, fun {P T} hPsq hT => ?_⟩
 have hbase := zfA0 hPsq hT
 have hprime := (abs_le.mp (hC T)).2
 linarith
end BoundedGaps.Maynard
end
end
section
noncomputable section
namespace BoundedGaps.Maynard
open Finset Nat Real
lemma zfC0 :
  ∃ C : ℝ, ∀ {P R : ℕ}, 0 < P → Squarefree P → P < R →
   2 ≤ Real.log R →
   zu0 P ≤ Real.log (Real.log R) + C + 2 := by
 obtain ⟨C, hmass⟩ := zfB0
 refine ⟨C, fun {P R} hP hPsq hPR hlogR => ?_⟩
 let T := ⌊Real.log R⌋₊
 have hlogRPos : 0 < Real.log R := by linarith
 have hT : 0 < T := by
  exact Nat.floor_pos.mpr (by linarith)
 have hfloorLe : (T : ℝ) ≤ Real.log R := by
  exact Nat.floor_le hlogRPos.le
 have hfloorHalf : Real.log R / 2 ≤ (T : ℝ) := by
  have hsub : Real.log R / 2 ≤ Real.log R - 1 := by linarith
  exact hsub.trans (Nat.sub_one_lt_floor (Real.log R)).le
 have hfloorPos : (0 : ℝ) < T := by exact_mod_cast hT
 have hlogFloor : Real.log T ≤ Real.log (Real.log R) := by
  exact Real.strictMonoOn_log.monotoneOn hfloorPos hlogRPos hfloorLe
 have hlogP : Real.log P ≤ Real.log R := by
  exact Real.strictMonoOn_log.monotoneOn
   (by simp only [Set.mem_Ioi]; exact_mod_cast hP)
   (by simp only [Set.mem_Ioi]; exact_mod_cast hP.trans hPR)
   (by exact_mod_cast hPR.le)
 have hratio : Real.log P / T ≤ 2 := by
  rw [div_le_iff₀ hfloorPos]
  linarith
 have hbase := hmass (P := P) (T := T) hPsq hT
 linarith
end BoundedGaps.Maynard
end
end
section
namespace BoundedGaps.Maynard
open scoped BigOperators
lemma zfD0 (x q a : ℕ) :
  0 ≤ zbp0 x q a :=
 abs_nonneg _
lemma zdy0 {x q a : ℕ} (hq : 0 < q)
  (ha : a ∈ zx0 q) :
  zbp0 x q a ≤ zj0 x q := by
 simp only [zj0, dif_pos hq]
 exact Finset.le_sup' (zbp0 x q) ha
lemma zbX0 (x q : ℕ) :
  0 ≤ zj0 x q := by
 by_cases hq : 0 < q
 ·obtain ⟨a, ha⟩ := zbW0 hq
  exact (zfD0 x q a).trans
   (zdy0 hq ha)
 ·simp [zj0, hq]
end BoundedGaps.Maynard
end
section
noncomputable section
namespace BoundedGaps.Maynard
open scoped BigOperators
def zQ0 (W Q : ℕ) : ℝ := by
 classical
 exact ∑ n ∈ (Finset.Icc 1 Q).filter (Nat.Coprime · W), (1 : ℝ) / n
lemma zdz0 (W : ℕ) :
  (zx0 W).card = Nat.totient W := by
 unfold zx0
 rw [Nat.totient_eq_card_coprime]
 congr 1
 ext x
 simp [Nat.coprime_comm]
end BoundedGaps.Maynard
end
end
section
noncomputable section
namespace BoundedGaps.Maynard
open scoped BigOperators
local instance propDecidable (p : Prop) : Decidable p := Classical.propDecidable p
end BoundedGaps.Maynard
end
end
section
namespace BoundedGaps.Maynard
open scoped ArithmeticFunction.Moebius BigOperators
lemma zcm0 (n : ℕ) :
  Squarefree n ↔ ArithmeticFunction.moebius n ^ 2 = 1 := by
 rw [ArithmeticFunction.moebius_sq]
 by_cases h : Squarefree n <;> simp [h]
end BoundedGaps.Maynard
end
section
noncomputable section
namespace BoundedGaps.Maynard
open scoped Function
lemma zfE0
  (a b q c : ℕ) (hq : 0 < q) :
  ((Finset.Ico a b).filter (fun n => n ≡ c [MOD q])).card =
   max (⌈(b - c) / (q : ℚ)⌉ - ⌈(a - c) / (q : ℚ)⌉) 0 := by
 exact Nat.Ico_filter_modEq_card a b hq c
def zbM0 (a b q c : ℕ) : ℝ :=
 ((Finset.Ico a b).filter (fun n => n ≡ c [MOD q])).card -
  ((b : ℝ) - a) / q
lemma zcL0
  (a b q c : ℕ) :
  (((Finset.Ico a b).filter (fun n => n ≡ c [MOD q])).card : ℝ) =
   ((b : ℝ) - a) / q + zbM0 a b q c := by
 unfold zbM0
 ring
lemma zcM0
  (a b q c : ℕ) (hab : a ≤ b) (hq : 0 < q) :
  |zbM0 a b q c| ≤ 1 := by
 let x : ℚ := ((b : ℚ) - c) / q
 let y : ℚ := ((a : ℚ) - c) / q
 have hqQ : (0 : ℚ) < q := by exact_mod_cast hq
 have hxy : y ≤ x := by
  dsimp [x, y]
  apply div_le_div_of_nonneg_right
  ·exact sub_le_sub_right (by exact_mod_cast hab) _
  ·exact hqQ.le
 have hceil : (⌈y⌉ : ℤ) ≤ ⌈x⌉ := Int.ceil_mono hxy
 have hdiff : 0 ≤ (⌈x⌉ : ℤ) - ⌈y⌉ := sub_nonneg.mpr hceil
 have hcardZ :
   (((Finset.Ico a b).filter (fun n => n ≡ c [MOD q])).card : ℤ) =
    (⌈x⌉ : ℤ) - ⌈y⌉ := by
  simpa [x, y, max_eq_left hdiff] using
   (zfE0 a b q c hq)
 have hcardR :
   (((Finset.Ico a b).filter (fun n => n ≡ c [MOD q])).card : ℝ) =
    (((⌈x⌉ : ℤ) - ⌈y⌉ : ℤ) : ℝ) := by
  exact_mod_cast hcardZ
 have hxl : x ≤ (⌈x⌉ : ℤ) := Int.le_ceil x
 have hxu : (⌈x⌉ : ℤ) < x + 1 := Int.ceil_lt_add_one x
 have hyl : y ≤ (⌈y⌉ : ℤ) := Int.le_ceil y
 have hyu : (⌈y⌉ : ℤ) < y + 1 := Int.ceil_lt_add_one y
 have hlowQ : -1 < ((⌈x⌉ : ℚ) - ⌈y⌉) - (x - y) := by
  linarith
 have huppQ : ((⌈x⌉ : ℚ) - ⌈y⌉) - (x - y) < 1 := by
  linarith
 have hlowR : -1 <
   (((⌈x⌉ : ℤ) - ⌈y⌉ : ℤ) : ℝ) - ((x - y : ℚ) : ℝ) := by
  exact_mod_cast hlowQ
 have huppR :
   (((⌈x⌉ : ℤ) - ⌈y⌉ : ℤ) : ℝ) - ((x - y : ℚ) : ℝ) < 1 := by
  exact_mod_cast huppQ
 unfold zbM0
 rw [hcardR]
 have hxy_cast : ((x - y : ℚ) : ℝ) = ((b : ℝ) - a) / q := by
  dsimp [x, y]
  push_cast
  field_simp
  ring
 rw [← hxy_cast]
 rw [abs_le]
 constructor <;> linarith
lemma zfF0
  (N q c : ℕ) (hq : 0 < q) :
  ∃ err : ℝ, |err| ≤ 1 ∧
   (((Finset.Ico N (2 * N)).filter (fun n => n ≡ c [MOD q])).card : ℝ) =
    (N : ℝ) / q + err := by
 refine ⟨zbM0 N (2 * N) q c, ?_, ?_⟩
 ·exact zcM0 N (2 * N) q c (by omega) hq
 ·rw [zcL0]
  congr 1
  push_cast
  ring
end BoundedGaps.Maynard
end
end
section
noncomputable section
namespace BoundedGaps.Maynard
open scoped ArithmeticFunction.Moebius BigOperators
lemma zfG0
  (n : ℕ) :
  (∑ s ∈ n.divisors, ArithmeticFunction.moebius s) =
   if n = 1 then 1 else 0 := by
 calc
  (∑ s ∈ n.divisors, ArithmeticFunction.moebius s) =
    (ArithmeticFunction.moebius * ArithmeticFunction.zeta) n := by
   rw [ArithmeticFunction.coe_mul_zeta_apply]
  _ = (1 : ArithmeticFunction ℤ) n := by
   rw [ArithmeticFunction.moebius_mul_coe_zeta]
  _ = if n = 1 then 1 else 0 := ArithmeticFunction.one_apply
end BoundedGaps.Maynard
end
end
section
noncomputable section
namespace BoundedGaps.Maynard
open scoped ArithmeticFunction.omega BigOperators
lemma zcn0 (n : ℕ) :
  ω n = n.primeFactors.card := by
 rw [ArithmeticFunction.cardDistinctFactors_apply, ← List.card_toFinset,
  Nat.toFinset_factors]
end BoundedGaps.Maynard
end
end
section
namespace BoundedGaps.Maynard
open scoped BigOperators ArithmeticFunction.Moebius
noncomputable def zbx0 (ι : Type*) [Fintype ι] (R : ℕ) :
  Finset (ι → ℕ) := by
 classical
 exact (Fintype.piFinset (fun _ : ι => Finset.Icc 1 R)).filter
  (fun d => ∏ i, d i ≤ R)
lemma zcN0
  {ι : Type*} [Fintype ι] {R : ℕ} {d : ι → ℕ} :
  d ∈ zbx0 ι R ↔
   (∀ i, d i ∈ Finset.Icc 1 R) ∧ ∏ i, d i ≤ R := by
 classical
 simp [zbx0]
end BoundedGaps.Maynard
end
section
noncomputable section
namespace BoundedGaps.Maynard
open scoped ArithmeticFunction.omega BigOperators
local instance zmJ0 (p : Prop) : Decidable p :=
 Classical.propDecidable p
lemma zfH0
  (ι : Type*) [Fintype ι] (Q : ℕ) :
  (∑ a ∈ zbx0 ι Q,
    (∏ i, (a i : ℝ))⁻¹) ≤
   ((harmonic Q : ℚ) : ℝ) ^ Fintype.card ι := by
 classical
 let box : Finset (ι → ℕ) :=
  Fintype.piFinset (fun _ : ι => Finset.Icc 1 Q)
 have hsubset : zbx0 ι Q ⊆ box := by
  intro a ha
  apply Fintype.mem_piFinset.mpr
  exact (zcN0.mp ha).1
 calc
  (∑ a ∈ zbx0 ι Q, (∏ i, (a i : ℝ))⁻¹) ≤
    ∑ a ∈ box, (∏ i, (a i : ℝ))⁻¹ := by
   apply Finset.sum_le_sum_of_subset_of_nonneg hsubset
   intro a ha _
   positivity
  _ = ∏ _i : ι, ∑ n ∈ Finset.Icc 1 Q, (n : ℝ)⁻¹ := by
   dsimp [box]
   simp_rw [← Finset.prod_inv_distrib]
   rw [Finset.sum_prod_piFinset (Finset.Icc 1 Q)
    (fun _ n => (n : ℝ)⁻¹)]
  _ = (∑ n ∈ Finset.Icc 1 Q, (n : ℝ)⁻¹) ^ Fintype.card ι := by
   rw [Finset.prod_const, Finset.card_univ]
  _ = ((harmonic Q : ℚ) : ℝ) ^ Fintype.card ι := by
   congr 1
   rw [harmonic_eq_sum_Icc]
   simp only [Rat.cast_sum, Rat.cast_inv, Rat.cast_natCast]
lemma zdA0 {n : ℕ} (hn : Squarefree n) :
  n.divisors.card = 2 ^ ω n := by
 rw [Nat.card_divisors hn.ne_zero]
 calc
  (∏ p ∈ n.primeFactors, (n.factorization p + 1)) =
    ∏ _p ∈ n.primeFactors, 2 := by
   apply Finset.prod_congr rfl
   intro p hp
   rw [Nat.factorization_eq_one_of_squarefree hn
    (Nat.prime_of_mem_primeFactors hp) (Nat.dvd_of_mem_primeFactors hp)]
  _ = 2 ^ n.primeFactors.card := by simp
  _ = 2 ^ ω n := by rw [zcn0]
private lemma zfI0 (d w : ℕ) :
  (d ^ w) ^ 2 * 2 ^ w = (2 * d ^ 2) ^ w := by
 rw [mul_pow]
 rw [← pow_mul, ← pow_mul]
 rw [Nat.mul_comm w 2, Nat.mul_comm (d ^ (2 * w)) (2 ^ w)]
lemma zfJ0
  (d : ℕ) {n : ℕ} (hn : Squarefree n) :
  (((d ^ ω n : ℕ) : ℝ) ^ 2) / (Nat.totient n : ℝ) ≤
   (((2 * d ^ 2) ^ ω n : ℕ) : ℝ) / n := by
 have hinv := zfp0 hn
 calc
  (((d ^ ω n : ℕ) : ℝ) ^ 2) / (Nat.totient n : ℝ) =
    (((d ^ ω n : ℕ) : ℝ) ^ 2) * (Nat.totient n : ℝ)⁻¹ := by
   rw [div_eq_mul_inv]
  _ ≤ (((d ^ ω n : ℕ) : ℝ) ^ 2) *
    ((n.divisors.card : ℝ) / n) :=
   mul_le_mul_of_nonneg_left hinv (sq_nonneg _)
  _ = (((2 * d ^ 2) ^ ω n : ℕ) : ℝ) / n := by
   rw [zdA0 hn]
   push_cast
   rw [← mul_div_assoc]
   congr 1
   exact_mod_cast zfI0 d (ω n)
private def zcO0 (d Q : ℕ) :
  Finset (Σ _n : ℕ, Fin d → ℕ) :=
 (Finset.Icc 1 Q).sigma fun n => Nat.finMulAntidiag d n
lemma zfK0
  (d Q : ℕ) :
  (∑ n ∈ Finset.Icc 1 Q,
    ((Nat.finMulAntidiag d n).card : ℝ) / n) =
   ∑ a ∈ zbx0 (Fin d) Q,
    (∏ i, (a i : ℝ))⁻¹ := by
 classical
 calc
  (∑ n ∈ Finset.Icc 1 Q,
    ((Nat.finMulAntidiag d n).card : ℝ) / n) =
    ∑ n ∈ Finset.Icc 1 Q, ∑ _a ∈ Nat.finMulAntidiag d n,
     (n : ℝ)⁻¹ := by
   apply Finset.sum_congr rfl
   intro n hn
   simp [Finset.sum_const, nsmul_eq_mul, div_eq_mul_inv]
  _ = ∑ x ∈ zcO0 d Q, (x.1 : ℝ)⁻¹ := by
   rw [zcO0, Finset.sum_sigma']
  _ = ∑ a ∈ zbx0 (Fin d) Q,
    (∏ i, (a i : ℝ))⁻¹ := by
   refine Finset.sum_bij'
    (fun x _ => x.2)
    (fun a _ => ⟨∏ i, a i, a⟩) ?_ ?_ ?_ ?_ ?_
   ·intro x hx
    have hmem := Finset.mem_sigma.mp hx
    have hn := Finset.mem_Icc.mp hmem.1
    have hprod := Nat.prod_eq_of_mem_finMulAntidiag hmem.2
    rw [zcN0]
    refine ⟨?_, hprod.trans_le hn.2⟩
    intro i
    have hne := Nat.ne_zero_of_mem_finMulAntidiag hmem.2 i
    have hdvd := Nat.dvd_of_mem_finMulAntidiag hmem.2 i
    have hnpos : 0 < x.1 := zero_lt_one.trans_le hn.1
    exact Finset.mem_Icc.mpr
     ⟨Nat.pos_of_ne_zero hne, (Nat.le_of_dvd hnpos hdvd).trans hn.2⟩
   ·intro a ha
    have hmem := zcN0.mp ha
    have hprod_pos : 0 < ∏ i, a i := by
     apply Finset.prod_pos
     intro i hi
     exact (Finset.mem_Icc.mp (hmem.1 i)).1
    rw [zcO0, Finset.mem_sigma]
    exact ⟨Finset.mem_Icc.mpr ⟨hprod_pos, hmem.2⟩,
     Nat.mem_finMulAntidiag.mpr ⟨rfl, hprod_pos.ne'⟩⟩
   ·intro x hx
    have hmem := Finset.mem_sigma.mp hx
    apply Sigma.ext
    ·exact Nat.prod_eq_of_mem_finMulAntidiag hmem.2
    ·simp
   ·intro a ha
    rfl
   ·intro x hx
    have hmem := Finset.mem_sigma.mp hx
    have hprodR : (x.1 : ℝ) = ∏ i, (x.2 i : ℝ) := by
     exact_mod_cast (Nat.prod_eq_of_mem_finMulAntidiag hmem.2).symm
    rw [hprodR]
lemma zfL0
  (d Q : ℕ) :
  (∑ n ∈ Finset.Icc 1 Q,
    ((Nat.finMulAntidiag d n).card : ℝ) / n) ≤
   ((harmonic Q : ℚ) : ℝ) ^ d := by
 rw [zfK0]
 simpa using zfH0 (Fin d) Q
def zbN0 (d Q : ℕ) : ℝ :=
 ∑ n ∈ Finset.Icc 1 Q,
  if Squarefree n then
   (((d ^ ω n : ℕ) : ℝ) ^ 2) / (Nat.totient n : ℝ)
  else 0
lemma zfM0 (d Q : ℕ) :
  zbN0 d Q ≤
   ((harmonic Q : ℚ) : ℝ) ^ (2 * d ^ 2) := by
 unfold zbN0
 calc
  (∑ n ∈ Finset.Icc 1 Q,
    if Squarefree n then
     (((d ^ ω n : ℕ) : ℝ) ^ 2) / (Nat.totient n : ℝ)
    else 0) ≤
    ∑ n ∈ Finset.Icc 1 Q,
     ((Nat.finMulAntidiag (2 * d ^ 2) n).card : ℝ) / n := by
   apply Finset.sum_le_sum
   intro n hn
   by_cases hsq : Squarefree n
   ·rw [if_pos hsq]
    calc
     (((d ^ ω n : ℕ) : ℝ) ^ 2) / (Nat.totient n : ℝ) ≤
       (((2 * d ^ 2) ^ ω n : ℕ) : ℝ) / n :=
      zfJ0 d hsq
     _ = ((Nat.finMulAntidiag (2 * d ^ 2) n).card : ℝ) / n := by
      rw [Nat.card_finMulAntidiag_of_squarefree hsq]
   ·rw [if_neg hsq]
    positivity
  _ ≤ ((harmonic Q : ℚ) : ℝ) ^ (2 * d ^ 2) :=
   zfL0 (2 * d ^ 2) Q
lemma zdB0 (d Q : ℕ) :
  zbN0 d Q ≤
   (1 + Real.log Q) ^ (2 * d ^ 2) := by
 refine (zfM0 d Q).trans ?_
 have hnonneg : 0 ≤ ((harmonic Q : ℚ) : ℝ) := by
  by_cases hQ : Q = 0
  ·simp [hQ, harmonic]
  ·rw [harmonic_eq_sum_Icc]
   simp only [Rat.cast_sum, Rat.cast_inv, Rat.cast_natCast]
   exact Finset.sum_nonneg fun n _ =>
    inv_nonneg.mpr (Nat.cast_nonneg n)
 have hle : ((harmonic Q : ℚ) : ℝ) ≤ 1 + Real.log Q :=
  harmonic_le_one_add_log Q
 exact pow_le_pow_left₀ hnonneg hle _
end BoundedGaps.Maynard
end
end
section
noncomputable section
namespace BoundedGaps.Maynard
open scoped ArithmeticFunction.omega BigOperators
def zby0 (k Q : ℕ) : ℝ :=
 ∑ u ∈ Finset.Icc 1 Q,
  if Squarefree u then
   ((k ^ ω u : ℕ) : ℝ) / (Nat.totient u : ℝ)
  else 0
lemma zfN0
  {k Q : ℕ} (hk : 1 ≤ k) :
  zby0 k Q ≤ zbN0 k Q := by
 unfold zby0 zbN0
 apply Finset.sum_le_sum
 intro u hu
 by_cases hsq : Squarefree u
 ·rw [if_pos hsq, if_pos hsq]
  apply div_le_div_of_nonneg_right
  ·have hone : 1 ≤ k ^ ω u := one_le_pow₀ hk
   have hsqWeight : k ^ ω u ≤ (k ^ ω u) ^ 2 := by nlinarith
   exact_mod_cast hsqWeight
  ·exact_mod_cast (Nat.totient_pos.mpr (Nat.pos_of_ne_zero hsq.ne_zero)).le
 ·simp [hsq]
lemma zdC0
  {k Q : ℕ} (hk : 1 ≤ k) :
  zby0 k Q ≤
   (1 + Real.log Q) ^ (2 * k ^ 2) := by
 exact (zfN0 hk).trans
  (zdB0 k Q)
end BoundedGaps.Maynard
end
end
section
noncomputable section
namespace BoundedGaps.Maynard
open scoped BigOperators
def zbr0 (W Q : ℕ) : ℝ := by
 classical
 exact ∑ n ∈ Finset.Icc 1 Q,
  if Squarefree n ∧ Nat.Coprime n W then
   (1 : ℝ) / Nat.totient n
  else 0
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
lemma zfO0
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
private lemma sum_moebius_divisors_gcd_m23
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
private lemma divisors_gcd_eq_filter_m23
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
private lemma zfP0
  {n W : ℕ} (hn : 0 < n) (hW : 0 < W) :
  (if Nat.Coprime n W then (1 : ℝ) / n else 0) =
   ∑ d ∈ W.divisors,
    if d ∣ n then (ArithmeticFunction.moebius d : ℝ) / n else 0 := by
 have hindicator := sum_moebius_divisors_gcd_m23 (W := W) hn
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
   rw [divisors_gcd_eq_filter_m23 hn hW]
  _ = ∑ d ∈ W.divisors,
    if d ∣ n then (ArithmeticFunction.moebius d : ℝ) / n else 0 := by
   rw [Finset.sum_filter, Finset.sum_div]
   simp only [ite_div, zero_div]
private lemma zfQ0 {d Q : ℕ} (hd : 0 < d) :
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
lemma zfR0
  {W Q : ℕ} (hW : 0 < W) :
  zQ0 W Q =
   ∑ d ∈ W.divisors,
    (ArithmeticFunction.moebius d : ℝ) / d * realHarmonic (Q / d) := by
 classical
 unfold zQ0
 rw [Finset.sum_filter]
 calc
  (∑ n ∈ Finset.Icc 1 Q,
    if Nat.Coprime n W then (1 : ℝ) / n else 0) =
    ∑ n ∈ Finset.Icc 1 Q, ∑ d ∈ W.divisors,
     if d ∣ n then (ArithmeticFunction.moebius d : ℝ) / n else 0 := by
   apply Finset.sum_congr rfl
   intro n hn
   exact zfP0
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
     rw [zfQ0 hdPos]
    _ = (ArithmeticFunction.moebius d : ℝ) / d *
      realHarmonic (Q / d) := by ring
end BoundedGaps.Maynard
end
end
section
noncomputable section
namespace BoundedGaps.Maynard
open Finset Nat ArithmeticFunction
open scoped ArithmeticFunction.Moebius
noncomputable def zbY0 (W : ℕ) :
  ArithmeticFunction ℝ where
 toFun n := if n = 0 then 0 else
  if Squarefree n ∧ Nat.Coprime n W then (1 : ℝ) / Nat.totient n else 0
 map_zero' := if_pos rfl
lemma zdD0 (W n : ℕ) :
  zbY0 W n = if n = 0 then 0 else
   if Squarefree n ∧ Nat.Coprime n W then
    (1 : ℝ) / Nat.totient n else 0 := rfl
private noncomputable def realInvIdAF : ArithmeticFunction ℝ :=
 ArithmeticFunction.pdiv (ArithmeticFunction.zeta : ArithmeticFunction ℝ)
  (ArithmeticFunction.id : ArithmeticFunction ℝ)
private lemma zfS0 (n : ℕ) :
  realInvIdAF n = (1 : ℝ) / n := by
 unfold realInvIdAF
 simp only [ArithmeticFunction.pdiv_apply, ArithmeticFunction.natCoe_apply,
  ArithmeticFunction.id_apply]
 by_cases hn : n = 0
 ·simp [hn]
 ·rw [ArithmeticFunction.zeta_apply_ne hn]
  norm_num
private noncomputable def zco0 (W : ℕ) :
  ArithmeticFunction ℝ where
 toFun n := if n = 0 then 0 else if Nat.Coprime n W then 1 else 0
 map_zero' := if_pos rfl
private lemma zcp0 (W n : ℕ) :
  zco0 W n =
   if n = 0 then 0 else if Nat.Coprime n W then 1 else 0 := rfl
private lemma zfT0 (W : ℕ) :
  (zco0 W).IsMultiplicative := by
 rw [ArithmeticFunction.IsMultiplicative.iff_ne_zero]
 constructor
 ·simp [zco0]
 ·intro m n hm hn hmn
  rw [zcp0, zcp0,
   zcp0]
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
noncomputable def zn0 (W : ℕ) : ArithmeticFunction ℝ :=
 ArithmeticFunction.pmul realInvIdAF (zco0 W)
private lemma zfU0 (W : ℕ) :
  (zn0 W).IsMultiplicative :=
 (ArithmeticFunction.isMultiplicative_zeta.natCast.pdiv
  ArithmeticFunction.isMultiplicative_id.natCast).pmul
   (zfT0 W)
lemma zbZ0 (W n : ℕ) :
  zn0 W n =
   if n = 0 then 0 else if Nat.Coprime n W then (1 : ℝ) / n else 0 := by
 unfold zn0
 rw [ArithmeticFunction.pmul_apply, zfS0,
  zcp0]
 by_cases hn : n = 0 <;> by_cases hc : Nat.Coprime n W <;> simp [hn, hc]
noncomputable def zG0 (W : ℕ) :
  ArithmeticFunction ℝ :=
 ArithmeticFunction.pmul
  (ArithmeticFunction.moebius : ArithmeticFunction ℝ)
  (zn0 W)
private lemma zfV0 (W : ℕ) :
  (zG0 W).IsMultiplicative :=
 ArithmeticFunction.isMultiplicative_moebius.intCast.pmul
  (zfU0 W)
lemma zcq0 (W n : ℕ) :
  zG0 W n =
   if n = 0 then 0 else if Nat.Coprime n W then
    (ArithmeticFunction.moebius n : ℝ) / n else 0 := by
 unfold zG0
 rw [ArithmeticFunction.pmul_apply, zbZ0]
 by_cases hn : n = 0 <;> by_cases hc : Nat.Coprime n W <;> simp [hn, hc]
 ring_nf
private lemma zfW0 (W : ℕ) :
  zG0 W * zn0 W = 1 := by
 ext n
 by_cases hn : n = 0
 ·simp [hn]
 rw [ArithmeticFunction.mul_apply,
  sum_divisorsAntidiagonal (fun x y =>
   zG0 W x * zn0 W y)]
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
     zG0 W d * zn0 W (n / d)) =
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
    rw [zcq0, zbZ0]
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
   rw [zbZ0]
   simp [hquotNot]
  ·rw [zcq0]
   simp [hdc]
lemma zfX0 (W : ℕ) :
  zG0 W * zn0 W = 1 :=
 zfW0 W
lemma zcP0 (W : ℕ) :
  (zG0 W).IsMultiplicative :=
 zfV0 W
end BoundedGaps.Maynard
end
end
section
noncomputable section
namespace BoundedGaps.Maynard
open Finset Nat ArithmeticFunction
lemma zfY0 (W Q : ℕ) :
  (∑ n ∈ Finset.Icc 0 Q, zbY0 W n) =
   zbr0 W Q := by
 classical
 rw [Finset.Icc_eq_cons_Ioc (Nat.zero_le Q), Finset.sum_cons]
 rw [show zbY0 W 0 = 0 by
  exact (zbY0 W).map_zero, zero_add]
 rw [← Finset.Icc_add_one_left_eq_Ioc]
 unfold zbr0
 apply Finset.sum_congr rfl
 intro n hn
 rw [zdD0]
 have hnPos : 0 < n := zero_lt_one.trans_le (Finset.mem_Icc.mp hn).1
 rw [if_neg hnPos.ne']
end BoundedGaps.Maynard
end
end
section
noncomputable section
namespace BoundedGaps.Maynard
open Finset Nat Real
noncomputable def zbO0 (P : ℕ) : ℝ :=
 ∑ p ∈ P.primeFactors, Real.log p / (p - 1 : ℕ)
end BoundedGaps.Maynard
end
end
section
noncomputable section
namespace BoundedGaps.Maynard
noncomputable def za0 (W : ℕ) : ℝ :=
 (Nat.totient W : ℝ) / W
noncomputable def zbz0 (W : ℕ) (x : ℝ) : ℝ :=
 za0 W *
  (Real.log x + Real.eulerMascheroniConstant +
   zbO0 W)
end BoundedGaps.Maynard
end
end
section
noncomputable section
namespace BoundedGaps.Maynard
open Real
lemma zfZ0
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
noncomputable def zdE0 (W Q : ℕ) : ℝ :=
 zQ0 W Q - zbz0 W (Q : ℝ)
end BoundedGaps.Maynard
end
end
section
noncomputable section
namespace BoundedGaps.Maynard
open Finset Nat Real ArithmeticFunction
open scoped ArithmeticFunction.Moebius
private lemma zga0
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
private lemma zgb0 {W : ℕ}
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
private lemma zgc0 {W : ℕ}
  {t : Finset ℕ} (ht : t ⊆ W.primeFactors) :
  Real.log (∏ p ∈ t, p : ℕ) = ∑ p ∈ t, Real.log p := by
 rw [Nat.cast_prod, Real.log_prod]
 intro p hp
 exact_mod_cast (Nat.mem_primeFactors.mp (ht hp)).1.ne_zero
lemma zdF0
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
lemma zgd0
  {W : ℕ} (hSq : Squarefree W) :
  (∑ d ∈ W.divisors,
   (ArithmeticFunction.moebius d : ℝ) / d * Real.log d) =
   -((Nat.totient W : ℝ) / W) *
    zbO0 W := by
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
   rw [zgb0 htSub, zgc0 htSub]
  _ = ∑ p ∈ W.primeFactors,
    Real.log p * (-(1 : ℝ) / p) *
     ∏ q ∈ W.primeFactors.erase p, (1 - (1 : ℝ) / q) := by
   rw [zga0]
   apply Finset.sum_congr rfl
   intro p hp
   congr 1
   apply Finset.prod_congr rfl
   intro q hq
   ring
  _ = -((Nat.totient W : ℝ) / W) *
    zbO0 W := by
   have hDensity : (Nat.totient W : ℝ) / W =
     ∏ p ∈ W.primeFactors, (1 - (1 : ℝ) / p) := by
    have hEuler := zdF0 hSq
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
   unfold zbO0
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
lemma zge0
  {W Q : ℕ} (hSq : Squarefree W) (hQ : 0 < Q) :
  (∑ d ∈ W.divisors,
    (ArithmeticFunction.moebius d : ℝ) / d *
     (Real.log ((Q : ℝ) / d) + Real.eulerMascheroniConstant)) =
   zbz0 W Q := by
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
  _ = zbz0 W Q := by
   rw [zdF0 hSq, zgd0 hSq]
   unfold zbz0 za0
   ring
lemma zgf0
  {W Q : ℕ} (hW : 0 < W) (hSq : Squarefree W) (hWQ : W ≤ Q) :
  |zdE0 W Q| ≤
   2 * (W.divisors.card : ℝ) / Q +
    Real.log 2 * ∑ d ∈ W.divisors, (1 : ℝ) / d := by
 have hQ : 0 < Q := hW.trans_le hWQ
 unfold zdE0
 rw [zfR0 hW,
  ← zge0 hSq hQ,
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
    zfO0 hquotPos
   have hFloor := zfZ0 hdPos hdQ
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
open Real
lemma zcr0
  {t : ℝ} (ht : 1 ≤ t) :
  |Real.log (⌊t⌋₊ : ℕ) - Real.log t| ≤ Real.log 2 := by
 let q : ℕ := ⌊t⌋₊
 have hqOne : 1 ≤ q := by
  exact (Nat.one_le_floor_iff t).2 ht
 have hqPos : (0 : ℝ) < q := by exact_mod_cast Nat.zero_lt_of_lt hqOne
 have htPos : 0 < t := zero_lt_one.trans_le ht
 have hqt : (q : ℝ) ≤ t := by exact Nat.floor_le htPos.le
 have htSucc : t < (q : ℝ) + 1 := by
  simpa [q, Nat.cast_add, Nat.cast_one] using Nat.lt_floor_add_one t
 have hsuccTwo : (q : ℝ) + 1 ≤ 2 * q := by
  exact_mod_cast (show q + 1 ≤ 2 * q by omega)
 have htTwo : t ≤ 2 * (q : ℝ) := htSucc.le.trans hsuccTwo
 have hlogLower : Real.log q ≤ Real.log t :=
  Real.strictMonoOn_log.monotoneOn hqPos htPos hqt
 have htwoPos : (0 : ℝ) < 2 * q := mul_pos (by norm_num) hqPos
 have hlogUpper : Real.log t ≤ Real.log q + Real.log 2 := by
  have hmono := Real.strictMonoOn_log.monotoneOn htPos htwoPos htTwo
  rw [Real.log_mul (by norm_num : (2 : ℝ) ≠ 0) hqPos.ne'] at hmono
  linarith
 rw [abs_of_nonpos (sub_nonpos.mpr hlogLower)]
 linarith
end BoundedGaps.Maynard
end
end
section
noncomputable section
namespace BoundedGaps.Maynard
open scoped ArithmeticFunction.omega BigOperators
lemma zdG0
  (d Q : ℕ) (S : Finset ℕ)
  (hS : S ⊆ Finset.Icc 1 Q)
  (hsq : ∀ n ∈ S, Squarefree n) :
  (∑ n ∈ S,
    (((d ^ ω n : ℕ) : ℝ) ^ 2) / (Nat.totient n : ℝ)) ≤
   (1 + Real.log Q) ^ (2 * d ^ 2) := by
 let f : ℕ → ℝ := fun n =>
  if Squarefree n then
   (((d ^ ω n : ℕ) : ℝ) ^ 2) / (Nat.totient n : ℝ)
  else 0
 calc
  (∑ n ∈ S,
    (((d ^ ω n : ℕ) : ℝ) ^ 2) / (Nat.totient n : ℝ)) =
    ∑ n ∈ S, f n := by
   apply Finset.sum_congr rfl
   intro n hn
   simp [f, hsq n hn]
  _ ≤ ∑ n ∈ Finset.Icc 1 Q, f n := by
   apply Finset.sum_le_sum_of_subset_of_nonneg hS
   intro n hn _
   dsimp [f]
   split_ifs
   ·positivity
   ·exact le_rfl
  _ = zbN0 d Q := by rfl
  _ ≤ (1 + Real.log Q) ^ (2 * d ^ 2) :=
   zdB0 d Q
lemma zdH0
  (S : Finset ι) (w E φ : ι → ℝ) (X : ℝ)
  (hE : ∀ i ∈ S, 0 ≤ E i)
  (hbound : ∀ i ∈ S, E i ≤ X / φ i) :
  (∑ i ∈ S, w i * E i) ≤
   Real.sqrt (X * ∑ i ∈ S, (w i) ^ 2 / φ i) *
    Real.sqrt (∑ i ∈ S, E i) := by
 have hcauchy := Real.sum_mul_le_sqrt_mul_sqrt S
  (fun i => w i * Real.sqrt (E i)) (fun i => Real.sqrt (E i))
 have hfirst :
   (∑ i ∈ S, (w i * Real.sqrt (E i)) ^ 2) ≤
    X * ∑ i ∈ S, (w i) ^ 2 / φ i := by
  calc
   (∑ i ∈ S, (w i * Real.sqrt (E i)) ^ 2) =
     ∑ i ∈ S, (w i) ^ 2 * E i := by
    apply Finset.sum_congr rfl
    intro i hi
    rw [mul_pow, Real.sq_sqrt (hE i hi)]
   _ ≤ ∑ i ∈ S, (w i) ^ 2 * (X / φ i) := by
    apply Finset.sum_le_sum
    intro i hi
    exact mul_le_mul_of_nonneg_left (hbound i hi) (sq_nonneg _)
   _ = X * ∑ i ∈ S, (w i) ^ 2 / φ i := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i hi
    ring
 calc
  (∑ i ∈ S, w i * E i) =
    ∑ i ∈ S,
     (w i * Real.sqrt (E i)) * Real.sqrt (E i) := by
   apply Finset.sum_congr rfl
   intro i hi
   rw [mul_assoc, ← sq, Real.sq_sqrt (hE i hi)]
  _ ≤ Real.sqrt (∑ i ∈ S, (w i * Real.sqrt (E i)) ^ 2) *
     Real.sqrt (∑ i ∈ S, (Real.sqrt (E i)) ^ 2) := hcauchy
  _ = Real.sqrt (∑ i ∈ S, (w i * Real.sqrt (E i)) ^ 2) *
     Real.sqrt (∑ i ∈ S, E i) := by
   congr 2
   apply Finset.sum_congr rfl
   intro i hi
   exact Real.sq_sqrt (hE i hi)
  _ ≤ Real.sqrt (X * ∑ i ∈ S, (w i) ^ 2 / φ i) *
     Real.sqrt (∑ i ∈ S, E i) := by
   exact mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt hfirst)
    (Real.sqrt_nonneg _)
end BoundedGaps.Maynard
end
end
section
noncomputable section
namespace BoundedGaps.Maynard
open scoped ArithmeticFunction.omega BigOperators
lemma zgg0 (x q a : ℕ) :
  primeCountUpTo x q a ≤
   ((Finset.range (x + 1)).filter (fun n => n ≡ a [MOD q])).card := by
 unfold primeCountUpTo
 apply Finset.card_le_card
 intro n hn
 simp only [Finset.mem_filter] at hn ⊢
 exact ⟨hn.1, hn.2.2⟩
lemma zgh0
  (x q a : ℕ) (hq : 0 < q) :
  (primeCountUpTo x q a : ℝ) ≤
   ((x + 1 : ℕ) : ℝ) / q + 1 := by
 have hcount := zgg0 x q a
 have hcountR : (primeCountUpTo x q a : ℝ) ≤
   ((((Finset.range (x + 1)).filter
    (fun n => n ≡ a [MOD q])).card : ℕ) : ℝ) := by
  exact_mod_cast hcount
 have hdecomp := zcL0
  0 (x + 1) q a
 have herr := zcM0
  0 (x + 1) q a (by omega) hq
 have herrUpper := (abs_le.mp herr).2
 calc
  (primeCountUpTo x q a : ℝ) ≤
    ((((Finset.range (x + 1)).filter
     (fun n => n ≡ a [MOD q])).card : ℕ) : ℝ) := hcountR
  _ = (((x + 1 : ℕ) : ℝ) - 0) / q +
    zbM0 0 (x + 1) q a := by
   simpa [Nat.Ico_zero_eq_range] using hdecomp
  _ ≤ ((x + 1 : ℕ) : ℝ) / q + 1 := by
   norm_num
   linarith
lemma zgi0 (x : ℕ) :
  zbo0 x ≤ x + 1 := by
 unfold zbo0 Nat.primeCounting Nat.primeCounting'
 exact Nat.count_le Nat.Prime
lemma zgj0
  {x q a : ℕ} (hq : 0 < q) (hqx : q ≤ x + 1) :
  zbp0 x q a ≤
   3 * ((x + 1 : ℕ) : ℝ) / (Nat.totient q : ℝ) := by
 have hφposNat : 0 < Nat.totient q := Nat.totient_pos.mpr hq
 have hφpos : (0 : ℝ) < Nat.totient q := by exact_mod_cast hφposNat
 have hφqNat : Nat.totient q ≤ q := Nat.totient_le q
 have hφq : (Nat.totient q : ℝ) ≤ q := by exact_mod_cast hφqNat
 have hφx : (Nat.totient q : ℝ) ≤ ((x + 1 : ℕ) : ℝ) := by
  exact_mod_cast hφqNat.trans hqx
 have hqpos : (0 : ℝ) < q := by exact_mod_cast hq
 have hbase : (0 : ℝ) ≤ ((x + 1 : ℕ) : ℝ) := by positivity
 have hdiv : ((x + 1 : ℕ) : ℝ) / q ≤
   ((x + 1 : ℕ) : ℝ) / (Nat.totient q : ℝ) := by
  exact div_le_div₀ hbase le_rfl hφpos hφq
 have hone : (1 : ℝ) ≤
   ((x + 1 : ℕ) : ℝ) / (Nat.totient q : ℝ) :=
  (one_le_div₀ hφpos).mpr hφx
 have hprogress := zgh0 x q a hq
 have htotalNat := zgi0 x
 have htotal : (zbo0 x : ℝ) / (Nat.totient q : ℝ) ≤
   ((x + 1 : ℕ) : ℝ) / (Nat.totient q : ℝ) := by
  apply (div_le_div_iff₀ hφpos hφpos).mpr
  nlinarith [show (zbo0 x : ℝ) ≤ ((x + 1 : ℕ) : ℝ) by
   exact_mod_cast htotalNat]
 have hprogress_nonneg : (0 : ℝ) ≤ primeCountUpTo x q a := by positivity
 have htotal_nonneg : (0 : ℝ) ≤
   (zbo0 x : ℝ) / (Nat.totient q : ℝ) := by positivity
 have hthree : 3 * ((x + 1 : ℕ) : ℝ) / (Nat.totient q : ℝ) =
   3 * (((x + 1 : ℕ) : ℝ) / (Nat.totient q : ℝ)) := by ring
 unfold zbp0
 rw [hthree, abs_sub_le_iff]
 constructor <;> nlinarith
lemma zgk0
  {x q : ℕ} (hq : 0 < q) (hqx : q ≤ x + 1) :
  zj0 x q ≤
   3 * ((x + 1 : ℕ) : ℝ) / (Nat.totient q : ℝ) := by
 unfold zj0
 simp only [dif_pos hq]
 apply Finset.sup'_le
 intro a ha
 exact zgj0 hq hqx
end BoundedGaps.Maynard
end
end
section
noncomputable section
namespace BoundedGaps.Maynard
open Finset MeasureTheory Real
noncomputable def abelCumulative (c : ℕ → ℝ) (t : ℝ) : ℝ :=
 ∑ k ∈ Finset.Icc 0 ⌊t⌋₊, c k
noncomputable def zbA0
  (R : ℕ) (S : ℝ) (f : ℝ → ℝ) : ℝ :=
 f R * (S * Real.log R) -
  ∫ t in Set.Ioc (1 : ℝ) R, deriv f t * (S * Real.log t)
lemma zdI0
  {R : ℕ} (hR : 1 ≤ R) {c : ℕ → ℝ} (hc : c 0 = 0)
  {S E V : ℝ} (hE : 0 ≤ E)
  {f : ℝ → ℝ}
  (hfDiff : ∀ t ∈ Set.Icc (1 : ℝ) R, DifferentiableAt ℝ f t)
  (hfInt : IntegrableOn (deriv f) (Set.Icc (1 : ℝ) R))
  (hfNormInt : IntegrableOn
   (fun t => |deriv f t|) (Set.Ioc (1 : ℝ) R))
  (hmainInt : IntegrableOn
   (fun t => deriv f t * (S * Real.log t)) (Set.Ioc (1 : ℝ) R))
  (happrox : ∀ t ∈ Set.Icc (1 : ℝ) R,
   |abelCumulative c t - S * Real.log t| ≤ E)
  (hvariation : (∫ t in Set.Ioc (1 : ℝ) R, |deriv f t|) ≤ V) :
  |(∑ k ∈ Finset.Icc 0 R, f k * c k) -
    zbA0 R S f| ≤ E * (|f R| + V) := by
 let A : ℝ → ℝ := abelCumulative c
 let B : ℝ → ℝ := fun t => S * Real.log t
 have hRreal : (1 : ℝ) ≤ R := by exact_mod_cast hR
 have hactualInt : IntegrableOn
   (fun t => deriv f t * A t) (Set.Ioc (1 : ℝ) R) := by
  apply (integrableOn_mul_sum_Icc (m := 0) c zero_le_one hfInt).mono_set
  exact Set.Ioc_subset_Icc_self
 have hmainIntB : IntegrableOn
   (fun t => deriv f t * B t) (Set.Ioc (1 : ℝ) R) := by
  simpa [B] using hmainInt
 have herrorInt : IntegrableOn
   (fun t => deriv f t * (A t - B t)) (Set.Ioc (1 : ℝ) R) := by
  convert hactualInt.sub hmainIntB using 1
  funext t
  dsimp [B]
  ring
 have hmajorant : IntegrableOn
   (fun t => |deriv f t| * E) (Set.Ioc (1 : ℝ) R) :=
  hfNormInt.mul_const E
 have hpoint : ∀ t ∈ Set.Ioc (1 : ℝ) R,
   |deriv f t * (A t - B t)| ≤ |deriv f t| * E := by
  intro t ht
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_left
   (happrox t ⟨ht.1.le, ht.2⟩) (abs_nonneg _)
 have hintegral :
   |∫ t in Set.Ioc (1 : ℝ) R, deriv f t * (A t - B t)| ≤
    E * V := by
  calc
   |∫ t in Set.Ioc (1 : ℝ) R, deriv f t * (A t - B t)| ≤
     ∫ t in Set.Ioc (1 : ℝ) R,
      |deriv f t * (A t - B t)| :=
    abs_integral_le_integral_abs
   _ ≤ ∫ t in Set.Ioc (1 : ℝ) R, |deriv f t| * E := by
    apply integral_mono_ae herrorInt.norm hmajorant
    filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Ioc] with t ht
    simpa only [Real.norm_eq_abs] using hpoint t ht
   _ = E * (∫ t in Set.Ioc (1 : ℝ) R, |deriv f t|) := by
    rw [integral_mul_const]
    ring
   _ ≤ E * V := mul_le_mul_of_nonneg_left hvariation hE
 have hendpoint := happrox (R : ℝ) ⟨hRreal, le_rfl⟩
 rw [sum_mul_eq_sub_integral_mul₀' c hc R hfDiff hfInt]
 unfold zbA0
 rw [show (∑ k ∈ Finset.Icc 0 R, c k) = A R by
  simp [A, abelCumulative]]
 change |(f R * A R - ∫ t in Set.Ioc (1 : ℝ) R, deriv f t * A t) -
   (f R * B R - ∫ t in Set.Ioc (1 : ℝ) R, deriv f t * B t)| ≤ _
 have hint :
   (∫ t in Set.Ioc (1 : ℝ) R, deriv f t * (A t - B t)) =
    (∫ t in Set.Ioc (1 : ℝ) R, deriv f t * A t) -
     ∫ t in Set.Ioc (1 : ℝ) R, deriv f t * B t := by
  calc
   (∫ t in Set.Ioc (1 : ℝ) R, deriv f t * (A t - B t)) =
     ∫ t in Set.Ioc (1 : ℝ) R,
      deriv f t * A t - deriv f t * B t := by
    apply integral_congr_ae
    filter_upwards [] with t
    ring
   _ = _ := integral_sub hactualInt hmainIntB
 have hdecomp :
   (f R * A R - ∫ t in Set.Ioc (1 : ℝ) R, deriv f t * A t) -
     (f R * B R - ∫ t in Set.Ioc (1 : ℝ) R, deriv f t * B t) =
    f R * (A R - B R) -
     ∫ t in Set.Ioc (1 : ℝ) R, deriv f t * (A t - B t) := by
  rw [hint]
  ring
 rw [hdecomp]
 calc
  |f R * (A R - B R) -
    ∫ t in Set.Ioc (1 : ℝ) R, deriv f t * (A t - B t)| ≤
   |f R| * |A R - B R| +
    |∫ t in Set.Ioc (1 : ℝ) R, deriv f t * (A t - B t)| := by
   simpa [abs_mul] using abs_sub (f R * (A R - B R))
    (∫ t in Set.Ioc (1 : ℝ) R, deriv f t * (A t - B t))
  _ ≤ |f R| * E + E * V := add_le_add
   (mul_le_mul_of_nonneg_left hendpoint (abs_nonneg _)) hintegral
  _ = E * (|f R| + V) := by ring
end BoundedGaps.Maynard
end
end
section
noncomputable section
namespace BoundedGaps.Maynard
open MeasureTheory Real
lemma zdJ0
  {R : ℕ} (hR : 1 ≤ R) {S : ℝ} {f : ℝ → ℝ}
  (hf : ContinuousOn f (Set.Icc (1 : ℝ) R))
  (hfDeriv : ∀ x ∈ Set.Icc (1 : ℝ) R,
   HasDerivAt f (deriv f x) x)
  (hfDerivInt : IntervalIntegrable (deriv f) volume 1 R) :
  zbA0 R S f =
   ∫ t in (1 : ℝ)..R, f t * (S / t) := by
 have hRreal : (1 : ℝ) ≤ R := by exact_mod_cast hR
 have hxPos : ∀ x ∈ Set.Icc (1 : ℝ) R, 0 < x := by
  intro x hx
  exact zero_lt_one.trans_le hx.1
 have hv : ContinuousOn (fun t : ℝ => S * Real.log t)
   (Set.Icc (1 : ℝ) R) := by
  exact continuousOn_const.mul
   (continuousOn_id.log fun x hx => (hxPos x hx).ne')
 have hvDeriv : ∀ x ∈ Set.Icc (1 : ℝ) R,
   HasDerivAt (fun t : ℝ => S * Real.log t) (S / x) x := by
  intro x hx
  simpa [div_eq_mul_inv] using
   (Real.hasDerivAt_log (hxPos x hx).ne').const_mul S
 have hvDerivInt : IntervalIntegrable (fun t : ℝ => S / t) volume 1 R := by
  apply ContinuousOn.intervalIntegrable
  rw [Set.uIcc_of_le hRreal]
  exact continuousOn_const.div continuousOn_id
   (fun x hx => (hxPos x hx).ne')
 have hfDerivU : ∀ x ∈ Set.uIcc (1 : ℝ) R,
   HasDerivAt f (deriv f x) x := by
  rw [Set.uIcc_of_le hRreal]
  exact hfDeriv
 have hvDerivU : ∀ x ∈ Set.uIcc (1 : ℝ) R,
   HasDerivAt (fun t : ℝ => S * Real.log t) (S / x) x := by
  rw [Set.uIcc_of_le hRreal]
  exact hvDeriv
 have hfU : ContinuousOn f (Set.uIcc (1 : ℝ) R) := by
  rw [Set.uIcc_of_le hRreal]
  exact hf
 have hvU : ContinuousOn (fun t : ℝ => S * Real.log t)
   (Set.uIcc (1 : ℝ) R) := by
  rw [Set.uIcc_of_le hRreal]
  exact hv
 have hparts := intervalIntegral.integral_deriv_mul_eq_sub
  hfDerivU hvDerivU hfDerivInt hvDerivInt
 unfold zbA0
 rw [← intervalIntegral.integral_of_le hRreal]
 have hlogOne : S * Real.log (1 : ℝ) = 0 := by simp
 rw [hlogOne, mul_zero, sub_zero] at hparts
 rw [intervalIntegral.integral_add
  (hfDerivInt.mul_continuousOn hvU)
  (hvDerivInt.continuousOn_mul hfU)] at hparts
 calc
  f R * (S * Real.log R) -
    ∫ t in (1 : ℝ)..R, deriv f t * (S * Real.log t) =
   ∫ t in (1 : ℝ)..R, f t * (S / t) := by
    linarith [hparts]
end BoundedGaps.Maynard
end
end
section
noncomputable section
namespace BoundedGaps.Maynard
open scoped ArithmeticFunction.Moebius BigOperators
def zcs0 (r e : ℕ) : Finset ℕ :=
 by
  classical
  exact e.divisors.filter (r ∣ ·)
lemma zgl0
  {r e : ℕ} (he : Squarefree e) (hr : 0 < r) (hre : r ∣ e) :
  (∑ d ∈ zcs0 r e, ArithmeticFunction.moebius d) =
   if r = e then ArithmeticFunction.moebius r else 0 := by
 classical
 let q := e / r
 have he0 : e ≠ 0 := he.ne_zero
 have hq0 : q ≠ 0 := by
  exact (Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero he0) hre) hr).ne'
 have hmul : r * q = e := Nat.mul_div_cancel' hre
 have hcop : Nat.Coprime r q := by
  apply Nat.coprime_of_squarefree_mul
  rwa [hmul]
 have hreindex :
   (∑ d ∈ zcs0 r e, ArithmeticFunction.moebius d) =
    ∑ a ∈ q.divisors,
     ArithmeticFunction.moebius r * ArithmeticFunction.moebius a := by
  apply Finset.sum_bij (fun d hd => d / r)
  ·intro d hd
   have hdData := Finset.mem_filter.mp hd
   have hrd : r ∣ d := hdData.2
   apply Nat.mem_divisors.mpr
   refine ⟨?_, hq0⟩
   rw [Nat.dvd_div_iff_mul_dvd hre]
   rw [Nat.mul_div_cancel' hrd]
   exact Nat.dvd_of_mem_divisors hdData.1
  ·intro d₁ hd₁ d₂ hd₂ hdiv
   have hr₁ := (Finset.mem_filter.mp hd₁).2
   have hr₂ := (Finset.mem_filter.mp hd₂).2
   calc
    d₁ = r * (d₁ / r) := (Nat.mul_div_cancel' hr₁).symm
    _ = r * (d₂ / r) := by rw [hdiv]
    _ = d₂ := Nat.mul_div_cancel' hr₂
  ·intro a ha
   refine ⟨r * a, ?_, ?_⟩
   ·apply Finset.mem_filter.mpr
    refine ⟨Nat.mem_divisors.mpr ⟨?_, he0⟩, dvd_mul_right r a⟩
    have haDvd : a ∣ q := Nat.dvd_of_mem_divisors ha
    rw [← hmul]
    exact Nat.mul_dvd_mul_left r haDvd
   ·exact Nat.mul_div_cancel_left a hr
  ·intro d hd
   have hdData := Finset.mem_filter.mp hd
   have hrd : r ∣ d := hdData.2
   have hquotDvd : d / r ∣ q := by
    rw [Nat.dvd_div_iff_mul_dvd hre]
    rw [Nat.mul_div_cancel' hrd]
    exact Nat.dvd_of_mem_divisors hdData.1
   have hcop' : Nat.Coprime r (d / r) := hcop.of_dvd_right hquotDvd
   calc
    ArithmeticFunction.moebius d =
      ArithmeticFunction.moebius (r * (d / r)) := by
     rw [Nat.mul_div_cancel' hrd]
    _ = ArithmeticFunction.moebius r * ArithmeticFunction.moebius (d / r) :=
     ArithmeticFunction.isMultiplicative_moebius.map_mul_of_coprime hcop'
 rw [hreindex, ← Finset.mul_sum]
 rw [zfG0]
 by_cases hq : q = 1
 ·have hreEq : r = e := Nat.eq_of_dvd_of_div_eq_one hre hq
  simp [hq, hreEq]
 ·have hreNe : r ≠ e := by
   intro h
   apply hq
   change e / r = 1
   rw [h]
   exact Nat.div_self (h ▸ hr)
  simp [hq, hreNe]
end BoundedGaps.Maynard
end
end
section
namespace Erdos964
def E2 (C : ℕ) : Set ℕ :=
 {n | ∃ p1 p2 : ℕ, p1.Prime ∧ p2.Prime ∧ p1 ≠ p2 ∧ C < p1 ∧ C < p2 ∧ n = p1 * p2 }
def L (a : ℕ) (x : ℕ) : ℕ := a * x + 1
end Erdos964
end
section
namespace Erdos964
lemma zgm0 (a b c m : ℕ) (hm : 0 < m) (ham : a.Coprime m) :
  ∃ x : ℕ, a * x + b ≡ c [MOD m] := by
 let : NeZero m := ⟨ne_of_gt hm⟩
 let z : ZMod m := (a : ZMod m)⁻¹ * ((c : ZMod m) - b)
 refine ⟨z.val, ?_⟩
 rw [← ZMod.natCast_eq_natCast_iff]
 simp only [Nat.cast_add, Nat.cast_mul, ZMod.natCast_zmod_val]
 dsimp [z]
 rw [← mul_assoc, ZMod.coe_mul_inv_eq_one a ham, one_mul, sub_add_cancel]
end Erdos964
end
section
namespace Erdos964
open BoundedGaps.Maynard
noncomputable def affineRoot (A B m : ℕ) : ℕ :=
 (-(B : ZMod m) * (A : ZMod m)⁻¹).val
lemma affineRoot_dvd (A B m : ℕ) (hm : 0 < m) (hA : A.Coprime m) :
  m ∣ A * affineRoot A B m + B := by
 let : NeZero m := ⟨hm.ne'⟩
 apply (ZMod.natCast_eq_zero_iff _ m).mp
 rw [Nat.cast_add, Nat.cast_mul, affineRoot, ZMod.natCast_zmod_val]
 calc
  _ = -(B : ZMod m) * ((A : ZMod m) * (A : ZMod m)⁻¹) + B := by ring
  _ = 0 := by rw [ZMod.coe_mul_inv_eq_one A hA]; ring
lemma zdK0 (A B m n : ℕ) (hm : 0 < m) (hA : A.Coprime m) :
  n ≡ affineRoot A B m [MOD m] ↔ m ∣ A * n + B := by
 have hroot := Nat.modEq_zero_iff_dvd.mpr (affineRoot_dvd A B m hm hA)
 constructor
 ·intro hn
  exact Nat.modEq_zero_iff_dvd.mp (((hn.mul_left A).add_right B).trans hroot)
 ·intro hn
  have hadd := (Nat.modEq_zero_iff_dvd.mpr hn).trans hroot.symm
  exact (Nat.ModEq.add_right_cancel' B hadd).cancel_left_of_coprime hA.symm
end Erdos964
end
section
namespace Erdos964
open BoundedGaps.Maynard
lemma zgn0 (a b c d n p : ℕ)
  (hab : p ∣ a * n + b) (hcd : p ∣ c * n + d) :
  p ∣ Nat.dist (a * d) (c * b) := by
 have hleft : p ∣ a * c * n + a * d := by
  have h := dvd_mul_of_dvd_right hcd a
  have heq : a * (c * n + d) = a * c * n + a * d := by ring
  exact heq ▸ h
 have hright : p ∣ a * c * n + c * b := by
  have h := dvd_mul_of_dvd_right hab c
  have heq : c * (a * n + b) = a * c * n + c * b := by ring
  exact heq ▸ h
 have hdist : p ∣ Nat.dist (a * c * n + a * d) (a * c * n + c * b) := by
  exact dvd_add (Nat.dvd_sub hleft hright) (Nat.dvd_sub hright hleft)
 simpa only [Nat.dist_add_add_left] using hdist
end Erdos964
end
section
namespace Erdos964
open scoped BigOperators Function
lemma zgo0 {ι : Type*} (A B : ι → ℕ) (P : Finset ℕ)
  (hadm : ∀ p, p.Prime → ∃ n : ℕ, ∀ i, ¬ p ∣ A i * n + B i)
  (hP : ∀ p ∈ P, p.Prime) :
  ∃ v : ℕ, v < ∏ p ∈ P, p ∧
   ∀ i, (A i * v + B i).Coprime (∏ p ∈ P, p) := by
 classical
 have hchoices : ∀ p ∈ P, ∃ n : ℕ, ∀ i, ¬ p ∣ A i * n + B i :=
  fun p hp => hadm p (hP p hp)
 choose a ha using hchoices
 let residues : ℕ → ℕ := fun p => if hp : p ∈ P then a p hp else 0
 have hnonzero : ∀ p ∈ P, p ≠ 0 := fun p hp => (hP p hp).ne_zero
 have hpairwise : Set.Pairwise (P : Set ℕ) (Nat.Coprime on id) := by
  intro p hp q hq hpq
  exact (Nat.coprime_primes (hP p hp) (hP q hq)).mpr hpq
 let v := Nat.chineseRemainderOfFinset residues id P hnonzero hpairwise
 refine ⟨v, Nat.chineseRemainderOfFinset_lt_prod residues id hnonzero hpairwise, ?_⟩
 intro i
 apply Nat.Coprime.prod_right
 intro p hp
 apply Nat.Coprime.symm
 apply (hP p hp).coprime_iff_not_dvd.mpr
 intro hpv
 have hv : (v : ℕ) ≡ a p hp [MOD p] := by
  simpa only [residues, dif_pos hp, id_eq] using v.property p hp
 have hform := ((hv.mul_left (A i)).add_right (B i)).symm.trans
  (Nat.modEq_zero_iff_dvd.mpr hpv)
 exact ha p hp i (Nat.modEq_zero_iff_dvd.mp hform)
end Erdos964
end
section
namespace Erdos964
open scoped BigOperators
def zb0 (A B : Fin 3 → ℕ) : ℕ :=
 (∏ i, A i) * ∏ ij ∈ (Finset.univ : Finset (Fin 3 × Fin 3)).filter
  (fun ij => ij.1 ≠ ij.2), Nat.dist (A ij.1 * B ij.2) (A ij.2 * B ij.1)
lemma zbB0 (A B : Fin 3 → ℕ)
  (hA : ∀ i, 0 < A i) (hne : ∀ i j, i ≠ j → A i * B j ≠ A j * B i) :
  0 < zb0 A B := by
 unfold zb0
 apply Nat.mul_pos (Finset.prod_pos (fun i _ => hA i))
 apply Finset.prod_pos
 intro ij hij
 exact Nat.dist_pos_of_ne (hne ij.1 ij.2 (Finset.mem_filter.mp hij).2)
lemma zct0 (A B : Fin 3 → ℕ) (i : Fin 3) :
  A i ∣ zb0 A B := by
 exact (Finset.dvd_prod_of_mem A (Finset.mem_univ i)).trans (dvd_mul_right _ _)
lemma zgp0 (A B : Fin 3 → ℕ) (i j : Fin 3) (hij : i ≠ j) :
  Nat.dist (A i * B j) (A j * B i) ∣ zb0 A B := by
 apply dvd_mul_of_dvd_right
 exact Finset.dvd_prod_of_mem _ (Finset.mem_filter.mpr ⟨Finset.mem_univ (i, j), hij⟩)
lemma zgq0 (a b c d M v : ℕ) :
  Nat.dist ((a * M) * (c * v + d)) ((c * M) * (a * v + b)) =
   M * Nat.dist (a * d) (c * b) := by
 have hleft : (a * M) * (c * v + d) = M * (a * c * v + a * d) := by ring
 have hright : (c * M) * (a * v + b) = M * (a * c * v + c * b) := by ring
 rw [hleft, hright, Nat.dist_mul_left, Nat.dist_add_add_left]
lemma zdL0 (A B : Fin 3 → ℕ) (M : ℕ) (hM : 0 < M)
  (hadm : ∀ p, p.Prime → ∃ n : ℕ, ∀ i, ¬ p ∣ A i * n + B i) :
  ∃ v : ℕ, ∀ i, (A i * v + B i).Coprime M := by
 obtain ⟨v, _, hv⟩ := zgo0 A B M.primeFactors hadm
  (fun _ hp => Nat.prime_of_mem_primeFactors hp)
 refine ⟨v, ?_⟩
 intro i
 by_contra hnot
 obtain ⟨p, hp, hpv, hpM⟩ := Nat.Prime.not_coprime_iff_dvd.mp hnot
 have hpmem : p ∈ M.primeFactors := (Nat.mem_primeFactors_of_ne_zero hM.ne').mpr ⟨hp, hpM⟩
 have hprad : p ∣ ∏ q ∈ M.primeFactors, q := Finset.dvd_prod_of_mem _ hpmem
 exact (hp.coprime_iff_not_dvd.mp ((hv i).coprime_dvd_right hprad).symm) hpv
lemma zdM0 (A B : Fin 3 → ℕ) (i : Fin 3) (p : ℕ)
  (hp : p.Prime) :
  p ∣ A i * zb0 A B ↔ p ∣ zb0 A B := by
 constructor
 ·intro h
  rcases hp.dvd_mul.mp h with hAi | hM
  ·exact hAi.trans (zct0 A B i)
  ·exact hM
 ·exact fun h => dvd_mul_of_dvd_right h _
lemma zdN0 (A B : Fin 3 → ℕ) (v : ℕ)
  (i j : Fin 3) (hij : i ≠ j) (p : ℕ) (hp : p.Prime)
  (hpd : p ∣ Nat.dist
   ((A i * zb0 A B) * (A j * v + B j))
   ((A j * zb0 A B) * (A i * v + B i))) :
  p ∣ zb0 A B := by
 rw [zgq0] at hpd
 rcases hp.dvd_mul.mp hpd with hM | hdet
 ·exact hM
 ·exact hdet.trans (zgp0 A B i j hij)
lemma zgr0 (A B : Fin 3 → ℕ) (v : ℕ)
  (hv : ∀ i, (A i * v + B i).Coprime (zb0 A B)) (i : Fin 3) :
  (A i * zb0 A B).Coprime (A i * v + B i) := by
 exact (((hv i).coprime_dvd_right (zct0 A B i)).mul_right
  (hv i)).symm
lemma zgs0 (A B : Fin 3 → ℕ) (M v : ℕ)
  (hv : ∀ i, (A i * v + B i).Coprime M)
  (hadm : ∀ p, p.Prime → ∃ n : ℕ, ∀ i, ¬ p ∣ A i * n + B i) :
  ∀ p, p.Prime → ∃ n : ℕ, ∀ i, ¬ p ∣ (A i * M) * n + (A i * v + B i) := by
 intro p hp
 by_cases hpM : p ∣ M
 ·refine ⟨0, ?_⟩
  intro i hdiv
  simp only [mul_zero, zero_add] at hdiv
  exact (hp.coprime_iff_not_dvd.mp ((hv i).coprime_dvd_right hpM).symm) hdiv
 ·obtain ⟨t, ht⟩ := hadm p hp
  obtain ⟨n, hn⟩ := zgm0 M v t p hp.pos
   (hp.coprime_iff_not_dvd.mpr hpM).symm
  refine ⟨n, ?_⟩
  intro i hdiv
  have hid : (A i * M) * n + (A i * v + B i) = A i * (M * n + v) + B i := by ring
  rw [hid] at hdiv
  have hform := (hn.mul_left (A i)).add_right (B i)
  exact ht i (Nat.modEq_zero_iff_dvd.mp
   (hform.symm.trans (Nat.modEq_zero_iff_dvd.mpr hdiv)))
end Erdos964
end
section
namespace Erdos964
open scoped BigOperators
def zo0 (A B : Fin 3 → ℕ) (p : ℕ) : Finset ℕ :=
 (Finset.range p).filter (fun n => p ∣ ∏ i, (A i * n + B i))
lemma zgt0 (A B : Fin 3 → ℕ) (p : ℕ) (hp : p.Prime)
  (hA : ∀ i, (A i).Coprime p)
  (hdet : ∀ i j, i ≠ j → ¬ p ∣ Nat.dist (A i * B j) (A j * B i)) :
  Function.Injective (fun i => affineRoot (A i) (B i) p) := by
 intro i j heq
 change affineRoot (A i) (B i) p = affineRoot (A j) (B j) p at heq
 by_contra hij
 have hpi := affineRoot_dvd (A i) (B i) p hp.pos (hA i)
 have hpj : p ∣ A j * affineRoot (A i) (B i) p + B j := by
  rw [heq]
  exact affineRoot_dvd (A j) (B j) p hp.pos (hA j)
 exact hdet i j hij
  (zgn0 _ _ _ _ _ _ hpi hpj)
lemma zdO0 (A B : Fin 3 → ℕ) (p : ℕ) (hp : p.Prime)
  (hA : ∀ i, (A i).Coprime p) :
  zo0 A B p = Finset.univ.image (fun i => affineRoot (A i) (B i) p) := by
 let : NeZero p := ⟨hp.ne_zero⟩
 have hrootlt (i : Fin 3) : affineRoot (A i) (B i) p < p := ZMod.val_lt _
 ext n
 constructor
 ·intro hn
  have hn' := Finset.mem_filter.mp hn
  obtain ⟨i, _, hpi⟩ := (hp.prime.dvd_finsetProd_iff _).mp hn'.2
  have hmod := (zdK0 (A i) (B i) p n hp.pos (hA i)).mpr hpi
  have heq : n = affineRoot (A i) (B i) p := by
   simpa only [Nat.ModEq, Nat.mod_eq_of_lt (Finset.mem_range.mp hn'.1),
    Nat.mod_eq_of_lt (hrootlt i)] using hmod
  exact Finset.mem_image.mpr ⟨i, Finset.mem_univ i, heq.symm⟩
 ·intro hn
  obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hn
  exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (hrootlt i),
   (hp.prime.dvd_finsetProd_iff _).mpr
    ⟨i, Finset.mem_univ i, affineRoot_dvd (A i) (B i) p hp.pos (hA i)⟩⟩
lemma zdP0 (A B : Fin 3 → ℕ) (p : ℕ) (hp : p.Prime)
  (hA : ∀ i, (A i).Coprime p)
  (hdet : ∀ i j, i ≠ j → ¬ p ∣ Nat.dist (A i * B j) (A j * B i)) :
  (zo0 A B p).card = 3 := by
 rw [zdO0 A B p hp hA,
  Finset.card_image_of_injective _ (zgt0 A B p hp hA hdet)]
 simp
lemma zgu0 (A B : Fin 3 → ℕ) (p : ℕ) (hp : p.Prime)
  (hadm : ∃ t : ℕ, ∀ i, ¬ p ∣ A i * t + B i) :
  (zo0 A B p).card < p := by
 obtain ⟨t, ht⟩ := hadm
 have htrange : t % p ∈ Finset.range p := Finset.mem_range.mpr (Nat.mod_lt t hp.pos)
 have htmod : t % p ≡ t [MOD p] := by simp [Nat.ModEq]
 have hnot : t % p ∉ zo0 A B p := by
  intro hmem
  obtain ⟨i, _, hi⟩ := (hp.prime.dvd_finsetProd_iff _).mp (Finset.mem_filter.mp hmem).2
  have hform := (htmod.mul_left (A i)).add_right (B i)
  exact ht i (Nat.modEq_zero_iff_dvd.mp
   (hform.symm.trans (Nat.modEq_zero_iff_dvd.mpr hi)))
 have hstrict : zo0 A B p ⊂ Finset.range p := by
  apply Finset.ssubset_iff_subset_ne.mpr
  refine ⟨Finset.filter_subset _ _, ?_⟩
  intro heq
  exact hnot (heq.symm ▸ htrange)
 simpa only [Finset.card_range] using Finset.card_lt_card hstrict
lemma zdQ0 (A B : Fin 3 → ℕ) (v p : ℕ)
  (hp : p.Prime) (hpM : ¬ p ∣ zb0 A B) :
  (zo0 (fun i => A i * zb0 A B)
   (fun i => A i * v + B i) p).card = 3 := by
 apply zdP0 _ _ p hp
 ·intro i
  apply Nat.Coprime.symm
  apply hp.coprime_iff_not_dvd.mpr
  intro h
  exact hpM ((zdM0 A B i p hp).mp h)
 ·intro i j hij h
  exact hpM (zdN0 A B v i j hij p hp h)
lemma zbC0 (A B : Fin 3 → ℕ)
  (hA : ∀ i, 0 < A i) (hne : ∀ i j, i ≠ j → A i * B j ≠ A j * B i)
  (hadm : ∀ p, p.Prime → ∃ n : ℕ, ∀ i, ¬ p ∣ A i * n + B i)
  (p : ℕ) (hp : p.Prime) (hp3 : p ≤ 3) : p ∣ zb0 A B := by
 by_contra hpM
 obtain ⟨v, hv⟩ := zdL0 A B (zb0 A B)
  (zbB0 A B hA hne) hadm
 have hcount := zgu0 _ _ p hp
  (zgs0 A B _ v hv hadm p hp)
 rw [zdQ0 A B v p hp hpM] at hcount
 omega
end Erdos964
end
section
namespace Erdos964
open scoped BigOperators Function
lemma zcQ0 (A B : Fin 3 → ℕ) {q n m : ℕ} (h : n ≡ m [MOD q]) :
  (∏ i, (A i * n + B i)) ≡ (∏ i, (A i * m + B i)) [MOD q] := by
 rw [← ZMod.natCast_eq_natCast_iff] at h ⊢
 simp only [Nat.cast_prod, Nat.cast_add, Nat.cast_mul]
 rw [h]
lemma zgv0 (A B : Fin 3 → ℕ) (d : ℕ) (hd : Squarefree d) :
  (zo0 A B d).card =
   ∏ p ∈ d.primeFactors, (zo0 A B p).card := by
 classical
 let I := {p : ℕ // p ∈ d.primeFactors}
 let Choices := ∀ p : I, {n : ℕ // n ∈ zo0 A B p.1}
 let l : List I := (Finset.univ : Finset I).toList
 let m : I → ℕ := fun p => p.1
 have hprime (p : I) : p.1.Prime := Nat.prime_of_mem_primeFactors p.2
 have hco : l.Pairwise (Nat.Coprime on m) := by
  apply Finset.univ.nodup_toList.pairwise_of_forall_ne
  intro p _ q _ hpq
  exact (Nat.coprime_primes (hprime p) (hprime q)).mpr
   (fun heq => hpq (Subtype.ext heq))
 have hprod : (l.map m).prod = d := by
  dsimp only [l]
  rw [Finset.prod_map_toList]
  change (∏ p : d.primeFactors, (p : ℕ)) = d
  exact (Finset.prod_coe_sort (f := fun p : ℕ => p) (s := d.primeFactors)).trans
   (Nat.prod_primeFactors_of_squarefree hd)
 have hm : ∀ p ∈ l, m p ≠ 0 := fun p _ => (hprime p).ne_zero
 let crt : Choices → ℕ := fun f =>
  Nat.chineseRemainderOfList (fun p => (f p).1) m l hco
 have hcrtlt (f : Choices) : crt f < d := by
  have h := Nat.chineseRemainderOfList_lt_prod (fun p => (f p).1) m l hco hm
  rwa [hprod] at h
 have hres (f : Choices) (p : I) : crt f ≡ (f p).1 [MOD p.1] :=
  (Nat.chineseRemainderOfList (fun p => (f p).1) m l hco).property p (by simp [l])
 have hmem (f : Choices) : crt f ∈ zo0 A B d := by
  apply Finset.mem_filter.mpr
  refine ⟨Finset.mem_range.mpr (hcrtlt f), ?_⟩
  apply Nat.modEq_zero_iff_dvd.mp
  rw [← hprod]
  apply (Nat.modEq_list_map_prod_iff hco).mpr
  intro p _
  exact (zcQ0 A B (hres f p)).trans
   (Nat.modEq_zero_iff_dvd.mpr (Finset.mem_filter.mp (f p).2).2)
 have hinj : Function.Injective crt := by
  intro f g hfg
  funext p
  apply Subtype.ext
  have hmod : (f p).1 ≡ (g p).1 [MOD p.1] := by
   have h := (hres f p).symm
   rw [hfg] at h
   exact h.trans (hres g p)
  have hflt := Finset.mem_range.mp (Finset.mem_filter.mp (f p).2).1
  have hglt := Finset.mem_range.mp (Finset.mem_filter.mp (g p).2).1
  simpa only [Nat.ModEq, Nat.mod_eq_of_lt hflt, Nat.mod_eq_of_lt hglt] using hmod
 have hsurj (n : ℕ) (hn : n ∈ zo0 A B d) : ∃ f : Choices, crt f = n := by
  have hn' := Finset.mem_filter.mp hn
  have hlocal (p : I) : n % p.1 ∈ zo0 A B p.1 := by
   apply Finset.mem_filter.mpr
   refine ⟨Finset.mem_range.mpr (Nat.mod_lt n (hprime p).pos), ?_⟩
   have hpn := (Nat.dvd_of_mem_primeFactors p.2).trans hn'.2
   have hmod : n % p.1 ≡ n [MOD p.1] := by simp [Nat.ModEq]
   exact Nat.modEq_zero_iff_dvd.mp
    ((zcQ0 A B hmod).trans (Nat.modEq_zero_iff_dvd.mpr hpn))
  let f : Choices := fun p => ⟨n % p.1, hlocal p⟩
  refine ⟨f, ?_⟩
  have hmod : n ≡ crt f [MOD (l.map m).prod] :=
   Nat.chineseRemainderOfList_modEq_unique (fun p => (f p).1) m l hco
    (fun p _ => by simp [f, m, Nat.ModEq])
  rw [hprod] at hmod
  have hnt := Finset.mem_range.mp hn'.1
  have heq : n = crt f := by
   simpa only [Nat.ModEq, Nat.mod_eq_of_lt hnt, Nat.mod_eq_of_lt (hcrtlt f)] using hmod
  exact heq.symm
 have hcard : (Finset.univ : Finset Choices).card = (zo0 A B d).card := by
  apply Finset.card_bij (fun f _ => crt f)
  ·exact fun f _ => hmem f
  ·exact fun _ _ _ _ h => hinj h
  ·intro n hn
   obtain ⟨f, hf⟩ := hsurj n hn
   exact ⟨f, Finset.mem_univ f, hf⟩
 have hcard' : (zo0 A B d).card =
   ∏ p : I, (zo0 A B p.1).card := by
  simpa only [Choices, Finset.card_univ, Fintype.card_pi, Fintype.card_coe] using hcard.symm
 change (zo0 A B d).card =
  ∏ p : d.primeFactors, (zo0 A B p.1).card at hcard'
 exact hcard'.trans (Finset.prod_coe_sort
  (f := fun p : ℕ => (zo0 A B p).card) (s := d.primeFactors))
lemma zgw0 (A B : Fin 3 → ℕ) (v d : ℕ)
  (hd : Squarefree d) (hdM : d.Coprime (zb0 A B)) :
  (zo0 (fun i => A i * zb0 A B)
   (fun i => A i * v + B i) d).card = 3 ^ d.primeFactors.card := by
 rw [zgv0 _ _ d hd]
 have hlocal (p : ℕ) (hp : p ∈ d.primeFactors) :
   (zo0 (fun i => A i * zb0 A B)
    (fun i => A i * v + B i) p).card = 3 := by
  have hpprime := Nat.prime_of_mem_primeFactors hp
  apply zdQ0 A B v p hpprime
  exact hpprime.coprime_iff_not_dvd.mp (hdM.coprime_dvd_left (Nat.dvd_of_mem_primeFactors hp))
 rw [Finset.prod_congr rfl hlocal]
 simp
end Erdos964
end
section
namespace Erdos964
def zp0 (A B : Fin 3 → ℕ) (j : Fin 3) (d : ℕ) : Finset ℕ :=
 (zo0 A B d).filter (fun n => d.Coprime (A j * n + B j))
lemma zgx0 (A B : Fin 3 → ℕ) (j : Fin 3)
  (p : ℕ) (hp : p.Prime) (hA : (A j).Coprime p) :
  zp0 A B j p =
   (zo0 A B p).erase (affineRoot (A j) (B j) p) := by
 let : NeZero p := ⟨hp.ne_zero⟩
 have hrootlt : affineRoot (A j) (B j) p < p := ZMod.val_lt _
 ext n
 simp only [zp0, Finset.mem_filter, Finset.mem_erase]
 constructor
 ·rintro ⟨hn, hcop⟩
  refine ⟨?_, hn⟩
  intro heq
  exact hp.coprime_iff_not_dvd.mp hcop
   (heq ▸ affineRoot_dvd (A j) (B j) p hp.pos hA)
 ·rintro ⟨hne, hn⟩
  refine ⟨hn, hp.coprime_iff_not_dvd.mpr ?_⟩
  intro hdiv
  have hmod := (zdK0 (A j) (B j) p n hp.pos hA).mpr hdiv
  have hnlt := Finset.mem_range.mp (Finset.mem_filter.mp hn).1
  apply hne
  simpa only [Nat.ModEq, Nat.mod_eq_of_lt hnlt, Nat.mod_eq_of_lt hrootlt] using hmod
lemma zgy0 (A B : Fin 3 → ℕ) (j : Fin 3)
  (p : ℕ) (hp : p.Prime) (hA : ∀ i, (A i).Coprime p)
  (hdet : ∀ i k, i ≠ k → ¬ p ∣ Nat.dist (A i * B k) (A k * B i)) :
  (zp0 A B j p).card = 2 := by
 have hmem : affineRoot (A j) (B j) p ∈ zo0 A B p := by
  rw [zdO0 A B p hp hA]
  exact Finset.mem_image.mpr ⟨j, Finset.mem_univ j, rfl⟩
 rw [zgx0 A B j p hp (hA j),
  Finset.card_erase_of_mem hmem, zdP0 A B p hp hA hdet]
lemma zgz0 (A B : Fin 3 → ℕ)
  (v p : ℕ) (j : Fin 3) (hp : p.Prime)
  (hpM : ¬ p ∣ zb0 A B) :
  (zp0 (fun i => A i * zb0 A B)
   (fun i => A i * v + B i) j p).card = 2 := by
 apply zgy0 _ _ j p hp
 ·intro i
  apply Nat.Coprime.symm
  apply hp.coprime_iff_not_dvd.mpr
  intro h
  exact hpM ((zdM0 A B i p hp).mp h)
 ·intro i k hik h
  exact hpM (zdN0 A B v i k hik p hp h)
end Erdos964
end
section
namespace Erdos964
open scoped BigOperators
open BoundedGaps.Maynard
def zbs0 (A B : Fin 3 → ℕ) (N d : ℕ) : ℕ :=
 ((Finset.Ico N (2 * N)).filter (fun n => d ∣ ∏ i, (A i * n + B i))).card
lemma zdR0 (A B : Fin 3 → ℕ) (d n : ℕ) (hd : 0 < d) :
  n % d ∈ zo0 A B d ↔ d ∣ ∏ i, (A i * n + B i) := by
 have hmod : n % d ≡ n [MOD d] := by simp [Nat.ModEq]
 have hpoly := zcQ0 A B hmod
 constructor
 ·intro h
  exact Nat.modEq_zero_iff_dvd.mp
   (hpoly.symm.trans (Nat.modEq_zero_iff_dvd.mpr (Finset.mem_filter.mp h).2))
 ·intro h
  exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.mod_lt n hd),
   Nat.modEq_zero_iff_dvd.mp (hpoly.trans (Nat.modEq_zero_iff_dvd.mpr h))⟩
lemma zgA0 (A B : Fin 3 → ℕ) (N d : ℕ) (hd : 0 < d) :
  zbs0 A B N d = ∑ a ∈ zo0 A B d,
   ((Finset.Ico N (2 * N)).filter (fun n => n ≡ a [MOD d])).card := by
 have hfiber := Finset.sum_card_fiberwise_eq_card_filter
  (Finset.Ico N (2 * N)) (zo0 A B d) (fun n => n % d)
 have hfilter : (Finset.Ico N (2 * N)).filter (fun n => n % d ∈ zo0 A B d) =
   (Finset.Ico N (2 * N)).filter (fun n => d ∣ ∏ i, (A i * n + B i)) := by
  apply Finset.filter_congr
  intro n _
  exact zdR0 A B d n hd
 rw [hfilter] at hfiber
 calc
  _ = ∑ a ∈ zo0 A B d,
    ((Finset.Ico N (2 * N)).filter (fun n => n % d = a)).card := hfiber.symm
  _ = _ := by
   apply Finset.sum_congr rfl
   intro a ha
   have hal := Finset.mem_range.mp (Finset.mem_filter.mp ha).1
   congr 1
   apply Finset.filter_congr
   intro n _
   simp only [Nat.ModEq, Nat.mod_eq_of_lt hal]
lemma zgB0 (A B : Fin 3 → ℕ) (N d : ℕ) (hd : 0 < d) :
  |(zbs0 A B N d : ℝ) -
    (N : ℝ) / d * (zo0 A B d).card| ≤
   (zo0 A B d).card := by
 have hcount : (zbs0 A B N d : ℝ) =
   ∑ a ∈ zo0 A B d,
    (((Finset.Ico N (2 * N)).filter (fun n => n ≡ a [MOD d])).card : ℝ) := by
  exact_mod_cast zgA0 A B N d hd
 have herr (a : ℕ) :
   |(((Finset.Ico N (2 * N)).filter (fun n => n ≡ a [MOD d])).card : ℝ) -
     (N : ℝ) / d| ≤ 1 := by
  obtain ⟨e, he, hcard⟩ := zfF0 N d a hd
  rw [hcard, add_sub_cancel_left]
  exact he
 have hid : (zbs0 A B N d : ℝ) -
   (N : ℝ) / d * (zo0 A B d).card =
   ∑ a ∈ zo0 A B d,
    ((((Finset.Ico N (2 * N)).filter (fun n => n ≡ a [MOD d])).card : ℝ) - (N : ℝ) / d) := by
  rw [hcount, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]
  ring
 rw [hid]
 calc
  _ ≤ ∑ a ∈ zo0 A B d,
    |(((Finset.Ico N (2 * N)).filter (fun n => n ≡ a [MOD d])).card : ℝ) - (N : ℝ) / d| :=
   Finset.abs_sum_le_sum_abs _ _
  _ ≤ ∑ _a ∈ zo0 A B d, (1 : ℝ) := Finset.sum_le_sum (fun a _ => herr a)
  _ = _ := by simp
lemma zgC0 (A B : Fin 3 → ℕ) (v N d : ℕ)
  (hd : Squarefree d) (hdM : d.Coprime (zb0 A B)) :
  |(zbs0 (fun i => A i * zb0 A B)
    (fun i => A i * v + B i) N d : ℝ) -
   (N : ℝ) / d * (3 : ℝ) ^ d.primeFactors.card| ≤ (3 : ℝ) ^ d.primeFactors.card := by
 have h := zgB0
  (fun i => A i * zb0 A B) (fun i => A i * v + B i) N d
  (Nat.pos_of_ne_zero hd.ne_zero)
 rw [zgw0 A B v d hd hdM] at h
 exact_mod_cast h
end Erdos964
end
section
namespace Erdos964
open scoped BigOperators Function
def zbD0 (d : ℕ) (S : ℕ → Finset ℕ) : Finset ℕ :=
 (Finset.range d).filter (fun n => ∀ p ∈ d.primeFactors, n % p ∈ S p)
lemma zgD0 (d n : ℕ) (hd : Squarefree d) :
  d ∣ n ↔ ∀ p ∈ d.primeFactors, p ∣ n := by
 constructor
 ·intro h p hp
  exact (Nat.dvd_of_mem_primeFactors hp).trans h
 ·intro h
  by_cases hn : n = 0
  ·rw [hn]
   exact dvd_zero d
  ·rw [← Nat.prod_primeFactors_of_squarefree hd]
   apply (Nat.prod_primeFactors_dvd_iff hn).mpr
   intro p hp
   exact Nat.mem_primeFactors.mpr ⟨Nat.prime_of_mem_primeFactors hp, h p hp, hn⟩
lemma zgE0 (d n : ℕ) (hd : Squarefree d) :
  d.Coprime n ↔ ∀ p ∈ d.primeFactors, p.Coprime n := by
 have h : (∏ p ∈ d.primeFactors, p).Coprime n ↔
   ∀ p ∈ d.primeFactors, p.Coprime n := Nat.coprime_prod_left_iff
 simpa only [Nat.prod_primeFactors_of_squarefree hd] using h
lemma zgF0 (d : ℕ) (hd : Squarefree d) (S : ℕ → Finset ℕ)
  (hS : ∀ p ∈ d.primeFactors, S p ⊆ Finset.range p) :
  (zbD0 d S).card = ∏ p ∈ d.primeFactors, (S p).card := by
 classical
 let I := {p : ℕ // p ∈ d.primeFactors}
 let Choices := ∀ p : I, {n : ℕ // n ∈ S p.1}
 let l : List I := (Finset.univ : Finset I).toList
 let m : I → ℕ := fun p => p.1
 have hprime (p : I) : p.1.Prime := Nat.prime_of_mem_primeFactors p.2
 have hco : l.Pairwise (Nat.Coprime on m) := by
  apply Finset.univ.nodup_toList.pairwise_of_forall_ne
  intro p _ q _ hpq
  exact (Nat.coprime_primes (hprime p) (hprime q)).mpr
   (fun heq => hpq (Subtype.ext heq))
 have hprod : (l.map m).prod = d := by
  dsimp only [l]
  rw [Finset.prod_map_toList]
  change (∏ p : d.primeFactors, (p : ℕ)) = d
  exact (Finset.prod_coe_sort (f := fun p : ℕ => p) (s := d.primeFactors)).trans
   (Nat.prod_primeFactors_of_squarefree hd)
 have hm : ∀ p ∈ l, m p ≠ 0 := fun p _ => (hprime p).ne_zero
 let crt : Choices → ℕ := fun f =>
  Nat.chineseRemainderOfList (fun p => (f p).1) m l hco
 have hcrtlt (f : Choices) : crt f < d := by
  have h := Nat.chineseRemainderOfList_lt_prod (fun p => (f p).1) m l hco hm
  rwa [hprod] at h
 have hres (f : Choices) (p : I) : crt f % p.1 = (f p).1 := by
  have h := (Nat.chineseRemainderOfList (fun p => (f p).1) m l hco).property
   p (by simp [l])
  change crt f ≡ (f p).1 [MOD p.1] at h
  have hflt := Finset.mem_range.mp (hS p.1 p.2 (f p).2)
  simpa only [Nat.ModEq, Nat.mod_eq_of_lt hflt] using h
 have hmem (f : Choices) : crt f ∈ zbD0 d S := by
  apply Finset.mem_filter.mpr
  refine ⟨Finset.mem_range.mpr (hcrtlt f), ?_⟩
  intro p hp
  rw [hres f ⟨p, hp⟩]
  exact (f ⟨p, hp⟩).2
 have hinj : Function.Injective crt := by
  intro f g hfg
  funext p
  apply Subtype.ext
  rw [← hres f p, ← hres g p, hfg]
 have hsurj (n : ℕ) (hn : n ∈ zbD0 d S) : ∃ f : Choices, crt f = n := by
  have hn' := Finset.mem_filter.mp hn
  let f : Choices := fun p => ⟨n % p.1, hn'.2 p.1 p.2⟩
  refine ⟨f, ?_⟩
  have hmod : n ≡ crt f [MOD (l.map m).prod] :=
   Nat.chineseRemainderOfList_modEq_unique (fun p => (f p).1) m l hco
    (fun p _ => by simp [f, m, Nat.ModEq])
  rw [hprod] at hmod
  have hnt := Finset.mem_range.mp hn'.1
  have heq : n = crt f := by
   simpa only [Nat.ModEq, Nat.mod_eq_of_lt hnt, Nat.mod_eq_of_lt (hcrtlt f)] using hmod
  exact heq.symm
 have hcard : (Finset.univ : Finset Choices).card = (zbD0 d S).card := by
  apply Finset.card_bij (fun f _ => crt f)
  ·exact fun f _ => hmem f
  ·exact fun _ _ _ _ h => hinj h
  ·intro n hn
   obtain ⟨f, hf⟩ := hsurj n hn
   exact ⟨f, Finset.mem_univ f, hf⟩
 have hcard' : (zbD0 d S).card = ∏ p : I, (S p.1).card := by
  simpa only [Choices, Finset.card_univ, Fintype.card_pi, Fintype.card_coe] using hcard.symm
 exact hcard'.trans (Finset.prod_coe_sort
  (f := fun p : ℕ => (S p).card) (s := d.primeFactors))
end Erdos964
end
section
namespace Erdos964
open scoped BigOperators
lemma zcu0 (A B : Fin 3 → ℕ) (j : Fin 3)
  (d n : ℕ) (hd : 0 < d) :
  n % d ∈ zp0 A B j d ↔
   d ∣ ∏ i, (A i * n + B i) ∧ d.Coprime (A j * n + B j) := by
 have hmod : n % d ≡ n [MOD d] := by simp [Nat.ModEq]
 have hform := (hmod.mul_left (A j)).add_right (B j)
 have hcop : d.Coprime (A j * (n % d) + B j) ↔ d.Coprime (A j * n + B j) := by
  change Nat.gcd d (A j * (n % d) + B j) = 1 ↔ Nat.gcd d (A j * n + B j) = 1
  rw [Nat.gcd_comm d (A j * (n % d) + B j), Nat.gcd_comm d (A j * n + B j),
   hform.gcd_eq]
 rw [zp0, Finset.mem_filter,
  zdR0 A B d n hd, hcop]
lemma zgG0 (A B : Fin 3 → ℕ) (j : Fin 3)
  (d : ℕ) (hd : Squarefree d) :
  zp0 A B j d =
   zbD0 d (zp0 A B j) := by
 ext n
 conv_lhs =>
  rw [zp0, Finset.mem_filter, zo0,
   Finset.mem_filter, Finset.mem_range]
 conv_rhs => rw [zbD0, Finset.mem_filter, Finset.mem_range]
 by_cases hn : n < d
 ·simp only [hn, true_and]
  rw [zgD0 d _ hd, zgE0 d _ hd]
  constructor
  ·rintro ⟨hdiv, hcop⟩ p hp
   exact (zcu0 A B j p n
    (Nat.prime_of_mem_primeFactors hp).pos).mpr ⟨hdiv p hp, hcop p hp⟩
  ·intro h
   constructor
   ·intro p hp
    exact ((zcu0 A B j p n
     (Nat.prime_of_mem_primeFactors hp).pos).mp (h p hp)).1
   ·intro p hp
    exact ((zcu0 A B j p n
     (Nat.prime_of_mem_primeFactors hp).pos).mp (h p hp)).2
 ·simp [hn]
lemma zgH0 (A B : Fin 3 → ℕ) (j : Fin 3)
  (d : ℕ) (hd : Squarefree d) :
  (zp0 A B j d).card =
   ∏ p ∈ d.primeFactors, (zp0 A B j p).card := by
 rw [zgG0 A B j d hd]
 apply zgF0 d hd
 intro p _ n hn
 exact (Finset.mem_filter.mp (Finset.mem_filter.mp hn).1).1
lemma zcR0 (A B : Fin 3 → ℕ)
  (v d : ℕ) (j : Fin 3) (hd : Squarefree d)
  (hdM : d.Coprime (zb0 A B)) :
  (zp0 (fun i => A i * zb0 A B)
   (fun i => A i * v + B i) j d).card = 2 ^ d.primeFactors.card := by
 rw [zgH0 _ _ j d hd]
 have hlocal (p : ℕ) (hp : p ∈ d.primeFactors) :
   (zp0 (fun i => A i * zb0 A B)
    (fun i => A i * v + B i) j p).card = 2 := by
  have hpprime := Nat.prime_of_mem_primeFactors hp
  apply zgz0 A B v p j hpprime
  exact hpprime.coprime_iff_not_dvd.mp (hdM.coprime_dvd_left (Nat.dvd_of_mem_primeFactors hp))
 rw [Finset.prod_congr rfl hlocal]
 simp
end Erdos964
end
section
namespace Erdos964
open scoped BigOperators
lemma zdS0 (A B n c q : ℕ) (hA : 0 < A) :
  (A * n + B) ≡ (A * c + B) [MOD A * q] ↔ n ≡ c [MOD q] := by
 constructor
 ·intro h
  exact Nat.ModEq.mul_left_cancel' hA.ne' (Nat.ModEq.add_right_cancel' B h)
 ·intro h
  exact (h.mul_left' A).add_right B
lemma zgI0 (A B N q c : ℕ) (hA : 0 < A) :
  (((Finset.Ico N (2 * N)).filter (fun n => n ≡ c [MOD q])).image
   (fun n => A * n + B)) =
   (Finset.Ico (A * N + B) (A * (2 * N) + B)).filter
    (fun m => m ≡ A * c + B [MOD A * q]) := by
 ext m
 constructor
 ·intro hm
  obtain ⟨n, hn, rfl⟩ := Finset.mem_image.mp hm
  have hn' := Finset.mem_filter.mp hn
  have hnb := Finset.mem_Ico.mp hn'.1
  exact Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr
   ⟨Nat.add_le_add_right (Nat.mul_le_mul_left A hnb.1) B,
    Nat.add_lt_add_right (Nat.mul_lt_mul_of_pos_left hnb.2 hA) B⟩,
   (zdS0 A B n c q hA).mpr hn'.2⟩
 ·intro hm
  have hm' := Finset.mem_filter.mp hm
  have hmb := Finset.mem_Ico.mp hm'.1
  have hBm : B ≤ m := by omega
  have hmodA : m ≡ B [MOD A] := by
   have h := hm'.2.of_mul_right q
   have hbase : A * c + B ≡ B [MOD A] := by simp [Nat.ModEq]
   exact h.trans hbase
  have hsub : m - B ≡ 0 [MOD A] := by
   apply Nat.ModEq.add_right_cancel' B
   simpa only [Nat.sub_add_cancel hBm, zero_add] using hmodA
  obtain ⟨n, hn⟩ := Nat.modEq_zero_iff_dvd.mp hsub
  have heq : A * n + B = m := by rw [← hn, Nat.sub_add_cancel hBm]
  have hnlo : N ≤ n := by
   by_contra h
   have hlt := Nat.mul_lt_mul_of_pos_left (Nat.lt_of_not_ge h) hA
   rw [← heq] at hmb
   omega
  have hnhi : n < 2 * N := by
   by_contra h
   have hle := Nat.mul_le_mul_left A (Nat.le_of_not_gt h)
   rw [← heq] at hmb
   omega
  have hnmod : n ≡ c [MOD q] := by
   apply (zdS0 A B n c q hA).mp
   rw [heq]
   exact hm'.2
  exact Finset.mem_image.mpr ⟨n, Finset.mem_filter.mpr
   ⟨Finset.mem_Ico.mpr ⟨hnlo, hnhi⟩, hnmod⟩, heq⟩
lemma zgJ0 (A B N q c : ℕ) (hA : 0 < A) (F : ℕ → ℝ) :
  (∑ n ∈ (Finset.Ico N (2 * N)).filter (fun n => n ≡ c [MOD q]), F (A * n + B)) =
   ∑ m ∈ (Finset.Ico (A * N + B) (A * (2 * N) + B)).filter
    (fun m => m ≡ A * c + B [MOD A * q]), F m := by
 rw [← zgI0 A B N q c hA]
 symm
 apply Finset.sum_image
 intro n _ r _ hnr
 exact Nat.eq_of_mul_eq_mul_left hA (Nat.add_right_cancel hnr)
lemma zgK0 (A B q c : ℕ) (hBA : B.Coprime A)
  (hqc : q.Coprime (A * c + B)) : (A * c + B).Coprime (A * q) := by
 have hmod : A * c + B ≡ B [MOD A] := by simp [Nat.ModEq]
 have hcA : (A * c + B).Coprime A := by
  change Nat.gcd (A * c + B) A = 1
  rw [hmod.gcd_eq]
  exact hBA
 exact hcA.mul_right hqc.symm
lemma zgL0 (A B : Fin 3 → ℕ) (j : Fin 3)
  (N q : ℕ) (hq : 0 < q) (F : ℕ → ℝ) :
  (∑ n ∈ (Finset.Ico N (2 * N)).filter
   (fun n => q ∣ ∏ i, (A i * n + B i) ∧ q.Coprime (A j * n + B j)), F n) =
   ∑ c ∈ zp0 A B j q,
    ∑ n ∈ (Finset.Ico N (2 * N)).filter (fun n => n ≡ c [MOD q]), F n := by
 have hfiber := Finset.sum_fiberwise_eq_sum_filter (Finset.Ico N (2 * N))
  (zp0 A B j q) (fun n => n % q) F
 have hfilter : (Finset.Ico N (2 * N)).filter
   (fun n => n % q ∈ zp0 A B j q) =
   (Finset.Ico N (2 * N)).filter
    (fun n => q ∣ ∏ i, (A i * n + B i) ∧ q.Coprime (A j * n + B j)) := by
  apply Finset.filter_congr
  intro n _
  exact zcu0 A B j q n hq
 rw [hfilter] at hfiber
 rw [← hfiber]
 apply Finset.sum_congr rfl
 intro c hc
 have hclt := Finset.mem_range.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hc).1).1
 congr 1
 apply Finset.filter_congr
 intro n _
 simp only [Nat.ModEq, Nat.mod_eq_of_lt hclt]
end Erdos964
end
section
namespace Erdos964
open scoped BigOperators
lemma zgM0 :
  Set.InjOn (fun pq : ℕ × ℕ => pq.1 * pq.2)
   {pq | pq.1.Prime ∧ pq.2.Prime ∧ pq.1 < pq.2} := by
 rintro ⟨p, q⟩ ⟨hp, hq, hpq⟩ ⟨r, s⟩ ⟨hr, hs, hrs⟩ heq
 dsimp only at heq
 have hpr : p = r ∨ p = s := by
  have hdiv : p ∣ r * s := heq ▸ dvd_mul_right p q
  exact (hp.dvd_mul.mp hdiv).imp
   (Nat.prime_dvd_prime_iff_eq hp hr).mp (Nat.prime_dvd_prime_iff_eq hp hs).mp
 rcases hpr with rfl | hps
 ·have hqs := Nat.eq_of_mul_eq_mul_left hp.pos heq
  exact Prod.ext rfl hqs
 ·have hqr : q = r := by
   subst s
   apply Nat.eq_of_mul_eq_mul_left hp.pos
   simpa only [mul_comm r p] using heq
  omega
end Erdos964
end
section
namespace Erdos964
open scoped BigOperators
open BoundedGaps.Maynard
def zbP0 (P Q : Finset ℕ) (X : ℕ) : Finset ℕ :=
 ((P ×ˢ Q).filter (fun pq => pq.1 * pq.2 ≤ X)).image (fun pq => pq.1 * pq.2)
lemma zgN0 (C X : ℕ) (P Q : Finset ℕ)
  (hP : ∀ p ∈ P, p.Prime ∧ C < p) (hQ : ∀ q ∈ Q, q.Prime)
  (hsep : ∀ p ∈ P, ∀ q ∈ Q, p < q) :
  ↑(zbP0 P Q X) ⊆ E2 C := by
 intro n hn
 obtain ⟨⟨p, q⟩, hpq, rfl⟩ := Finset.mem_image.mp hn
 have hmem := Finset.mem_product.mp (Finset.mem_filter.mp hpq).1
 exact ⟨p, q, (hP p hmem.1).1, hQ q hmem.2,
  ne_of_lt (hsep p hmem.1 q hmem.2), (hP p hmem.1).2,
  lt_trans (hP p hmem.1).2 (hsep p hmem.1 q hmem.2), rfl⟩
lemma zgO0 {A : Type*} [AddCommMonoid A]
  (P Q : Finset ℕ) (X : ℕ) (w : ℕ → A)
  (hP : ∀ p ∈ P, p.Prime) (hQ : ∀ q ∈ Q, q.Prime)
  (hsep : ∀ p ∈ P, ∀ q ∈ Q, p < q) :
  ∑ n ∈ zbP0 P Q X, w n =
   ∑ p ∈ P, ∑ q ∈ Q.filter (fun q => p * q ≤ X), w (p * q) := by
 unfold zbP0
 rw [Finset.sum_image]
 ·rw [Finset.sum_filter, Finset.sum_product]
  simp only [Finset.sum_filter]
 ·intro pq hpq rs hrs heq
  have hpq' := Finset.mem_product.mp (Finset.mem_filter.mp hpq).1
  have hrs' := Finset.mem_product.mp (Finset.mem_filter.mp hrs).1
  exact zgM0
   ⟨hP _ hpq'.1, hQ _ hpq'.2, hsep _ hpq'.1 _ hpq'.2⟩
   ⟨hP _ hrs'.1, hQ _ hrs'.2, hsep _ hrs'.1 _ hrs'.2⟩ heq
end Erdos964
end
section
namespace Erdos964
open scoped BigOperators
open BoundedGaps.Maynard
def zf0 (S : Finset ℕ) (q a : ℕ) : ℕ :=
 (S.filter (fun n => n ≡ a [MOD q])).card
end Erdos964
end
section
namespace Erdos964
open scoped BigOperators
open BoundedGaps.Maynard
lemma zdT0 (X m a : ℕ)
  (hm : 0 < m) (ha : a.Coprime m) :
  zbp0 X m a ≤ zj0 X m := by
 have hcop : (a % m).Coprime m := by
  change (a % m).gcd m = 1
  rw [(Nat.mod_modEq a m).gcd_eq]
  exact ha
 have hmem : a % m ∈ zx0 m :=
  Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.mod_lt a hm), hcop⟩
 simpa only [zbp0, primeCountUpTo, Nat.mod_mod] using
  zdy0 (x := X) hm hmem
end Erdos964
end
section
namespace Erdos964
open scoped BigOperators
open BoundedGaps.Maynard
lemma zdU0 (x q a : ℕ) :
  zf0 x.primesLE q a = primeCountUpTo x q a := by
 classical
 unfold zf0 primeCountUpTo
 apply congrArg Finset.card
 apply Finset.ext
 intro n
 constructor
 ·intro hn
  obtain ⟨hnprime, hnmod⟩ := Finset.mem_filter.mp hn
  obtain ⟨hnle, hp⟩ := Nat.mem_primesLE.mp hnprime
  exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hp, hnmod⟩
 ·intro hn
  obtain ⟨hnrange, hp, hnmod⟩ := Finset.mem_filter.mp hn
  have hnle : n ≤ x := by have := Finset.mem_range.mp hnrange; omega
  exact Finset.mem_filter.mpr ⟨Nat.mem_primesLE.mpr ⟨hnle, hp⟩, hnmod⟩
end Erdos964
end
section
namespace Erdos964
open BoundedGaps.Maynard
lemma zdV0 (k : ℕ) (r c : ℝ) (hr : 0 < r) (hc : 0 < c) :
  ∃ N : ℕ, 4 ≤ N ∧ ∀ n : ℕ, N ≤ n →
   (Real.log (n : ℝ)) ^ k ≤ c * Real.rpow (n : ℝ) r := by
 have hdom := ((isLittleO_log_rpow_rpow_atTop (k : ℝ) hr).comp_tendsto
  tendsto_natCast_atTop_atTop).def hc
 obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp hdom
 refine ⟨max 4 N, le_max_left _ _, ?_⟩
 intro n hn
 have hbound := hN n ((le_max_right 4 N).trans hn)
 simp only [Function.comp_apply, Real.norm_eq_abs] at hbound
 rw [abs_of_nonneg (Real.rpow_nonneg (Real.log_natCast_nonneg n) _),
  abs_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg n) _)] at hbound
 have hbound' : (Real.log (n : ℝ)) ^ k ≤ c * (n : ℝ) ^ r := by
  simpa only [Real.rpow_natCast] using hbound
 exact hbound'
end Erdos964
end
section
namespace Erdos964
open scoped BigOperators
open BoundedGaps.Maynard
def zd0 (P : Finset ℕ) (L X : ℕ) : Finset ℕ :=
 zbP0 P ((Finset.Ioc L (L ^ 2)).filter Nat.Prime) X
lemma zgP0 (P : Finset ℕ) (C L X : ℕ)
  (hP : ∀ p ∈ P, p.Prime ∧ C < p) (hPL : ∀ p ∈ P, p ≤ L) :
  ↑(zd0 P L X) ⊆ E2 C := by
 apply zgN0 C X P _ hP
 ·intro q hq
  exact (Finset.mem_filter.mp hq).2
 ·intro p hp q hq
  exact (hPL p hp).trans_lt (Finset.mem_Ioc.mp (Finset.mem_filter.mp hq).1).1
end Erdos964
end
section
namespace Erdos964
open scoped BigOperators
open BoundedGaps.Maynard
lemma zgQ0 (a : ℕ) (η θ : ℝ)
  (hη : 0 < η) (hθ : 0 < θ) (hθ1 : θ < 1) :
  ∃ C : ℝ, 0 ≤ C ∧ ∃ L₀ : ℕ, 16 ≤ L₀ ∧
   ∀ L : ℕ, L₀ ≤ L →
   ∀ P : Finset ℕ, (∀ p ∈ P, p.Prime) → (∀ p ∈ P, p ≤ L) →
    (∀ p ∈ P, Real.rpow (L : ℝ) η < p) →
   ∀ X : ℕ → ℕ,
    (∀ q, 0 < q → q ≤ modulusCutoff θ L → X q ∈ Finset.Icc 1 (L ^ 2)) →
   ∀ r : ℕ → ℕ, (∀ q, 0 < q → q ≤ modulusCutoff θ L → (r q).Coprime q) →
   (∑ q ∈ Finset.Ioc 0 (modulusCutoff θ L),
    |(zf0 (zd0 P L (X q)) q (r q) : ℝ) -
     ((zd0 P L (X q)).card : ℝ) / q.totient|) ≤
    C * (L : ℝ) ^ 2 / (Real.log (L : ℝ)) ^ a := by
 intros
 apply K_SAS.h <;> assumption
end Erdos964
end
section
namespace Erdos964
open scoped BigOperators
open BoundedGaps.Maynard
noncomputable def zC0 (P : Finset ℕ) (L q : ℕ) : ℝ :=
 if hL : 1 ≤ L ^ 2 then
  if hq : 0 < q then
   ((Finset.Icc 1 (L ^ 2)) ×ˢ zx0 q).sup'
    ((Finset.nonempty_Icc.mpr hL).product (zbW0 hq))
    (fun z => |(zf0 (zd0 P L z.1) q z.2 : ℝ) -
     ((zd0 P L z.1).card : ℝ) / q.totient|)
  else 0
 else 0
lemma zcS0 (P : Finset ℕ) {L q : ℕ}
  (hL : 0 < L) (hq : 0 < q) :
  ∃ x a : ℕ, x ∈ Finset.Icc 1 (L ^ 2) ∧ a ∈ zx0 q ∧
   zC0 P L q =
    |(zf0 (zd0 P L x) q a : ℝ) -
     ((zd0 P L x).card : ℝ) / q.totient| := by
 have hLsq : 1 ≤ L ^ 2 := by nlinarith
 have hne := (Finset.nonempty_Icc.mpr hLsq).product (zbW0 hq)
 obtain ⟨z, hz, hmax⟩ := Finset.exists_mem_eq_sup' hne
  (fun z => |(zf0 (zd0 P L z.1) q z.2 : ℝ) -
   ((zd0 P L z.1).card : ℝ) / q.totient|)
 refine ⟨z.1, z.2, (Finset.mem_product.mp hz).1, (Finset.mem_product.mp hz).2, ?_⟩
 simpa only [zC0, dif_pos hLsq, dif_pos hq] using hmax
lemma zcv0 (P : Finset ℕ) (L q : ℕ) :
  0 ≤ zC0 P L q := by
 by_cases hL : 0 < L
 ·by_cases hq : 0 < q
  ·obtain ⟨x, a, _, _, hmax⟩ := zcS0 P hL hq
   rw [hmax]
   exact abs_nonneg _
  ·simp only [zC0, dif_neg hq]
   split_ifs <;> exact le_rfl
 ·have hz : L = 0 := Nat.eq_zero_of_not_pos hL
  simp [zC0, hz]
lemma zgR0 (a : ℕ) (η θ : ℝ)
  (hη : 0 < η) (hθ : 0 < θ) (hθ1 : θ < 1) :
  ∃ C : ℝ, 0 ≤ C ∧ ∃ L₀ : ℕ, 16 ≤ L₀ ∧
   ∀ L : ℕ, L₀ ≤ L →
   ∀ P : Finset ℕ, (∀ p ∈ P, p.Prime) → (∀ p ∈ P, p ≤ L) →
    (∀ p ∈ P, Real.rpow (L : ℝ) η < p) →
   (∑ q ∈ Finset.Ioc 0 (modulusCutoff θ L), zC0 P L q) ≤
    C * (L : ℝ) ^ 2 / (Real.log (L : ℝ)) ^ a := by
 classical
 obtain ⟨C, hC, L₀, hL₀, hfamily⟩ := zgQ0 a η θ hη hθ hθ1
 refine ⟨C, hC, L₀, hL₀, ?_⟩
 intro L hL P hP hPL hPlower
 have hLpos : 0 < L := by have := hL₀.trans hL; omega
 have harg (q : ℕ) : ∃ x a : ℕ, 0 < q →
   x ∈ Finset.Icc 1 (L ^ 2) ∧ a ∈ zx0 q ∧
   zC0 P L q =
    |(zf0 (zd0 P L x) q a : ℝ) -
     ((zd0 P L x).card : ℝ) / q.totient| := by
  by_cases hq : 0 < q
  ·obtain ⟨x, a, hx, ha, hmax⟩ := zcS0 P hLpos hq
   exact ⟨x, a, fun _ => ⟨hx, ha, hmax⟩⟩
  ·exact ⟨1, 0, fun h => False.elim (hq h)⟩
 choose X r hchosen using harg
 have hX (q : ℕ) (hq : 0 < q) (_hqT : q ≤ modulusCutoff θ L) :
   X q ∈ Finset.Icc 1 (L ^ 2) := (hchosen q hq).1
 have hr (q : ℕ) (hq : 0 < q) (_hqT : q ≤ modulusCutoff θ L) : (r q).Coprime q :=
  (Finset.mem_filter.mp (hchosen q hq).2.1).2
 calc
  _ = ∑ q ∈ Finset.Ioc 0 (modulusCutoff θ L),
    |(zf0 (zd0 P L (X q)) q (r q) : ℝ) -
     ((zd0 P L (X q)).card : ℝ) / q.totient| := by
   apply Finset.sum_congr rfl
   intro q hq
   exact (hchosen q (Finset.mem_Ioc.mp hq).1).2.2
  _ ≤ _ := hfamily L hL P hP hPL hPlower X hX r hr
end Erdos964
end
section
namespace Erdos964
open scoped BigOperators ArithmeticFunction.omega
open BoundedGaps.Maynard
lemma zgS0 (S : Finset ℕ) (N q a : ℕ)
  (hS : S ⊆ Finset.Icc 1 N) (hq : 0 < q) :
  (zf0 S q a : ℝ) ≤ (N : ℝ) / q + 1 := by
 have hsub : S.filter (fun n => n ≡ a [MOD q]) ⊆
   (Finset.Ico 1 (N + 1)).filter (fun n => n ≡ a [MOD q]) := by
  intro n hn
  have hn' := Finset.mem_filter.mp hn
  have hnb := Finset.mem_Icc.mp (hS hn'.1)
  exact Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨hnb.1, by omega⟩, hn'.2⟩
 have hcard : (zf0 S q a : ℝ) ≤
   (((Finset.Ico 1 (N + 1)).filter (fun n => n ≡ a [MOD q])).card : ℝ) := by
  exact_mod_cast Finset.card_le_card hsub
 have herr := (abs_le.mp (zcM0 1 (N + 1) q a
  (by omega) hq)).2
 rw [zcL0] at hcard
 push_cast at hcard
 simp only [add_sub_cancel_right] at hcard
 linarith
lemma zgT0 (S : Finset ℕ) (N q a : ℕ)
  (hS : S ⊆ Finset.Icc 1 N) (hq : 0 < q) (hqN : q ≤ N) :
  |(zf0 S q a : ℝ) - (S.card : ℝ) / q.totient| ≤
   2 * (N : ℝ) / q.totient := by
 have hφ : (0 : ℝ) < q.totient := by exact_mod_cast Nat.totient_pos.mpr hq
 have hφq : (q.totient : ℝ) ≤ q := by exact_mod_cast Nat.totient_le q
 have hφN : (q.totient : ℝ) ≤ N := by exact_mod_cast (Nat.totient_le q).trans hqN
 have hcard : (S.card : ℝ) ≤ N := by
  have := Finset.card_le_card hS
  simp only [Nat.card_Icc, Nat.add_sub_cancel] at this
  exact_mod_cast this
 have hcount := zgS0 S N q a hS hq
 have hdiv : (N : ℝ) / q ≤ (N : ℝ) / q.totient :=
  div_le_div₀ (by positivity) le_rfl hφ hφq
 have hone : (1 : ℝ) ≤ (N : ℝ) / q.totient := (one_le_div₀ hφ).mpr hφN
 have htotal := div_le_div_of_nonneg_right hcard hφ.le
 have htotal0 : (0 : ℝ) ≤ (S.card : ℝ) / q.totient := by positivity
 have hcount0 : (0 : ℝ) ≤ zf0 S q a := by positivity
 rw [mul_div_assoc, abs_sub_le_iff]
 constructor <;> linarith
lemma zgU0 (P : Finset ℕ) (L X : ℕ)
  (hP : ∀ p ∈ P, 0 < p) : zd0 P L X ⊆ Finset.Icc 1 X := by
 intro n hn
 obtain ⟨⟨p, r⟩, hpr, rfl⟩ := Finset.mem_image.mp hn
 have hmem := Finset.mem_product.mp (Finset.mem_filter.mp hpr).1
 have hr := (Finset.mem_Ioc.mp (Finset.mem_filter.mp hmem.2).1).1
 exact Finset.mem_Icc.mpr ⟨Nat.mul_pos (hP p hmem.1) (by omega),
  (Finset.mem_filter.mp hpr).2⟩
lemma zgV0
  (P : Finset ℕ) (L q : ℕ) (hP : ∀ p ∈ P, 0 < p)
  (hq : 0 < q) (hqL : q ≤ L ^ 2) :
  zC0 P L q ≤ 2 * (L : ℝ) ^ 2 / q.totient := by
 have hL : 0 < L := by nlinarith
 obtain ⟨x, a, hx, _, hmax⟩ := zcS0 P hL hq
 rw [hmax]
 have hsub : zd0 P L x ⊆ Finset.Icc 1 (L ^ 2) :=
  (zgU0 P L x hP).trans
   (Finset.Icc_subset_Icc le_rfl (Finset.mem_Icc.mp hx).2)
 simpa only [Nat.cast_pow] using
  zgT0 _ (L ^ 2) q a hsub hq hqL
end Erdos964
end
section
namespace Erdos964
open scoped BigOperators ArithmeticFunction.omega
open BoundedGaps.Maynard
lemma zdW0 {C L l t : ℝ}
  (hC : 0 ≤ C) (hL : 0 ≤ L) (hl : 0 < l) (ht : 0 ≤ t) (htl : t ≤ 2 * l)
  (a k : ℕ) :
  Real.sqrt (2 * L ^ 2 * t ^ (2 * k)) *
    Real.sqrt (C * L ^ 2 / l ^ (2 * (a + k))) ≤
   (2 * 2 ^ k * Real.sqrt C) * L ^ 2 / l ^ a := by
 have hpow (x : ℝ) (n : ℕ) : x ^ (2 * n) = (x ^ n) ^ 2 := by
  rw [Nat.mul_comm 2 n, pow_mul]
 have hfirst : Real.sqrt (2 * L ^ 2 * t ^ (2 * k)) ≤
   2 * L * (2 * l) ^ k := by
  rw [hpow]
  have hid : 2 * L ^ 2 * (t ^ k) ^ 2 = 2 * (L * t ^ k) ^ 2 := by ring
  rw [hid, Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2),
   Real.sqrt_sq (by positivity)]
  have htwo : Real.sqrt 2 ≤ (2 : ℝ) := (Real.sqrt_le_left (by norm_num)).mpr (by norm_num)
  calc
   _ ≤ 2 * (L * t ^ k) := mul_le_mul_of_nonneg_right htwo (by positivity)
   _ ≤ 2 * L * (2 * l) ^ k := by
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ht htl k) (by positivity)
 have hsecond : Real.sqrt (C * L ^ 2 / l ^ (2 * (a + k))) =
   Real.sqrt C * L / l ^ (a + k) := by
  rw [hpow, Real.sqrt_div (by positivity), Real.sqrt_mul hC,
   Real.sqrt_sq hL, Real.sqrt_sq (by positivity)]
 rw [hsecond]
 calc
  _ ≤ (2 * L * (2 * l) ^ k) * (Real.sqrt C * L / l ^ (a + k)) :=
   mul_le_mul_of_nonneg_right hfirst (by positivity)
  _ = _ := by
   rw [mul_pow, pow_add]
   field_simp
end Erdos964
end
section
namespace Erdos964
open scoped BigOperators ArithmeticFunction.omega
open BoundedGaps.Maynard
lemma zca0 (m : ℕ) (hm : 0 < m) (θ θ' : ℝ) (hθ : θ < θ') :
  ∃ L₀ : ℕ, 4 ≤ L₀ ∧ ∀ L : ℕ, L₀ ≤ L →
   m * modulusCutoff θ L ≤ modulusCutoff θ' L := by
 have hmR : (0 : ℝ) < m := by exact_mod_cast hm
 obtain ⟨L₀, hL₀, hbound⟩ := zdV0 0 (θ' - θ)
  (1 / (m : ℝ)) (sub_pos.mpr hθ) (by positivity)
 refine ⟨L₀, hL₀, ?_⟩
 intro L hL
 have hLpos : (0 : ℝ) < L := by exact_mod_cast (show 0 < L by omega)
 have hmPow : (m : ℝ) ≤ Real.rpow (L : ℝ) (θ' - θ) := by
  have h := hbound L hL
  rw [pow_zero, one_div_mul_eq_div] at h
  exact (one_le_div₀ hmR).mp h
 have hproduct : Real.rpow (L : ℝ) (θ' - θ) * Real.rpow (L : ℝ) θ =
   Real.rpow (L : ℝ) θ' := by
  calc
   _ = Real.rpow (L : ℝ) ((θ' - θ) + θ) := (Real.rpow_add hLpos _ _).symm
   _ = _ := by rw [sub_add_cancel]
 apply Nat.le_floor
 push_cast
 calc
  (m : ℝ) * (modulusCutoff θ L : ℝ) ≤ (m : ℝ) * Real.rpow (L : ℝ) θ :=
   mul_le_mul_of_nonneg_left (Nat.floor_le (Real.rpow_nonneg (Nat.cast_nonneg L) θ)) hmR.le
  _ ≤ Real.rpow (L : ℝ) (θ' - θ) * Real.rpow (L : ℝ) θ :=
   mul_le_mul_of_nonneg_right hmPow (Real.rpow_nonneg (Nat.cast_nonneg L) θ)
  _ = _ := hproduct
lemma zgW0
  (P : Finset ℕ) (L m d : ℕ) (S : Finset ℕ) (hm : 0 < m)
  (hP : ∀ p ∈ P, 0 < p) (hS : S ⊆ Finset.Icc 1 L)
  (hsq : ∀ q ∈ S, Squarefree q) (hcut : ∀ q ∈ S, m * q ≤ L ^ 2) :
  (∑ q ∈ S, ((d ^ ω q : ℕ) : ℝ) * zC0 P L (m * q)) ≤
   Real.sqrt (2 * (L : ℝ) ^ 2 * (1 + Real.log L) ^ (2 * d ^ 2)) *
    Real.sqrt (∑ q ∈ S, zC0 P L (m * q)) := by
 have hqpos (q : ℕ) (hq : q ∈ S) : 0 < q := (Finset.mem_Icc.mp (hS hq)).1
 have htau : (∑ q ∈ S, (((d ^ ω q : ℕ) : ℝ) ^ 2) / (m * q).totient) ≤
   (1 + Real.log L) ^ (2 * d ^ 2) := by
  apply le_trans _ (zdG0 d L S hS hsq)
  apply Finset.sum_le_sum
  intro q hq
  have hφq : (0 : ℝ) < q.totient := by exact_mod_cast Nat.totient_pos.mpr (hqpos q hq)
  have hφle : (q.totient : ℝ) ≤ (m * q).totient := by
   exact_mod_cast Nat.le_of_dvd (Nat.totient_pos.mpr (Nat.mul_pos hm (hqpos q hq)))
    (Nat.totient_dvd_of_dvd (dvd_mul_left q m))
  exact div_le_div_of_nonneg_left (sq_nonneg _) hφq hφle
 have hweighted := zdH0 S
  (fun q => ((d ^ ω q : ℕ) : ℝ)) (fun q => zC0 P L (m * q))
  (fun q => ((m * q).totient : ℝ)) (2 * (L : ℝ) ^ 2)
  (fun q _ => zcv0 P L (m * q))
  (fun q hq => zgV0 P L (m * q) hP
   (Nat.mul_pos hm (hqpos q hq)) (hcut q hq))
 apply hweighted.trans
 exact mul_le_mul_of_nonneg_right
  (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left htau (by positivity))) (Real.sqrt_nonneg _)
lemma zgX0 (a d m : ℕ) (hm : 0 < m)
  (η θ : ℝ) (hη : 0 < η) (hθ : 0 < θ) (hθ1 : θ < 1) :
  ∃ C : ℝ, 0 ≤ C ∧ ∃ L₀ : ℕ, 16 ≤ L₀ ∧
   ∀ L : ℕ, L₀ ≤ L →
   ∀ P : Finset ℕ, (∀ p ∈ P, p.Prime) → (∀ p ∈ P, p ≤ L) →
    (∀ p ∈ P, Real.rpow (L : ℝ) η < p) →
   ∀ S : Finset ℕ, S ⊆ Finset.Ioc 0 (modulusCutoff θ L) →
    (∀ q ∈ S, Squarefree q) →
   (∑ q ∈ S, ((d ^ ω q : ℕ) : ℝ) * zC0 P L (m * q)) ≤
    C * (L : ℝ) ^ 2 / (Real.log (L : ℝ)) ^ a := by
 classical
 let θ' := (θ + 1) / 2
 have hθθ' : θ < θ' := by dsimp [θ']; linarith
 have hθ'pos : 0 < θ' := hθ.trans hθθ'
 have hθ'one : θ' < 1 := by dsimp [θ']; linarith
 obtain ⟨C, hC, L₁, hL₁, hbound⟩ :=
  zgR0 (2 * (a + d ^ 2)) η θ' hη hθ'pos hθ'one
 obtain ⟨L₂, _, hmul⟩ := zca0 m hm θ θ' hθθ'
 refine ⟨2 * 2 ^ (d ^ 2) * Real.sqrt C, by positivity, max L₁ L₂,
  hL₁.trans (le_max_left _ _), ?_⟩
 intro L hL P hP hPL hPlower S hS hsq
 have hLbound : L₁ ≤ L := (le_max_left _ _).trans hL
 have hL16 : 16 ≤ L := hL₁.trans hLbound
 have hcut : modulusCutoff θ' L ≤ L := by
  have hreal : (modulusCutoff θ' L : ℝ) ≤ L :=
   (Nat.floor_le (Real.rpow_nonneg (Nat.cast_nonneg L) θ')).trans
    (Real.rpow_le_self_of_one_le (by exact_mod_cast (show 1 ≤ L by omega)) hθ'one.le)
  exact_mod_cast hreal
 have hmulticut : m * modulusCutoff θ L ≤ modulusCutoff θ' L :=
  hmul L ((le_max_right _ _).trans hL)
 have hqcut (q : ℕ) (hq : q ∈ S) : m * q ≤ modulusCutoff θ' L :=
  (Nat.mul_le_mul_left m (Finset.mem_Ioc.mp (hS hq)).2).trans hmulticut
 have hSL : S ⊆ Finset.Icc 1 L := by
  intro q hq
  exact Finset.mem_Icc.mpr ⟨(Finset.mem_Ioc.mp (hS hq)).1,
   (Nat.le_mul_of_pos_left q hm).trans ((hqcut q hq).trans hcut)⟩
 have hsum : (∑ q ∈ S, zC0 P L (m * q)) ≤
   C * (L : ℝ) ^ 2 / (Real.log (L : ℝ)) ^ (2 * (a + d ^ 2)) := by
  have himage : S.image (fun q => m * q) ⊆ Finset.Ioc 0 (modulusCutoff θ' L) := by
   intro q hq
   obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hq
   exact Finset.mem_Ioc.mpr ⟨Nat.mul_pos hm (Finset.mem_Ioc.mp (hS ht)).1, hqcut t ht⟩
  have hsumimage : (∑ q ∈ S.image (fun q => m * q), zC0 P L q) =
    ∑ q ∈ S, zC0 P L (m * q) := by
   apply Finset.sum_image
   intro q _ t _ heq
   exact Nat.eq_of_mul_eq_mul_left hm heq
  rw [← hsumimage]
  exact (Finset.sum_le_sum_of_subset_of_nonneg himage
   (fun q _ _ => zcv0 P L q)).trans
   (hbound L hLbound P hP hPL hPlower)
 have hlogone := zbL0 (show 4 ≤ L by omega)
 calc
  _ ≤ Real.sqrt (2 * (L : ℝ) ^ 2 * (1 + Real.log L) ^ (2 * d ^ 2)) *
    Real.sqrt (∑ q ∈ S, zC0 P L (m * q)) :=
   zgW0 P L m d S hm (fun p hp => (hP p hp).pos)
    hSL hsq (fun q hq => ((hqcut q hq).trans hcut).trans (by nlinarith))
  _ ≤ Real.sqrt (2 * (L : ℝ) ^ 2 * (1 + Real.log L) ^ (2 * d ^ 2)) *
    Real.sqrt (C * (L : ℝ) ^ 2 / (Real.log (L : ℝ)) ^ (2 * (a + d ^ 2))) :=
   mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hsum) (Real.sqrt_nonneg _)
  _ ≤ _ := zdW0 hC (Nat.cast_nonneg L)
   (by linarith) (by linarith) (by linarith) a (d ^ 2)
end Erdos964
end
section
namespace Erdos964
open scoped BigOperators ArithmeticFunction.omega
open BoundedGaps.Maynard
def zk0 (S : Finset ℕ) (q : ℕ) : ℕ :=
 (S.filter (fun n => n.Coprime q)).card
lemma zgY0 (S : Finset ℕ) (q : ℕ) (hq : 0 < q) :
  (∑ a ∈ zx0 q, zf0 S q a) = zk0 S q := by
 have hfiber := Finset.sum_card_fiberwise_eq_card_filter S (zx0 q) (fun n => n % q)
 have hfilter : S.filter (fun n => n % q ∈ zx0 q) =
   S.filter (fun n => n.Coprime q) := by
  apply Finset.filter_congr
  intro n _
  simp only [zx0, Finset.mem_filter, Finset.mem_range, Nat.mod_lt n hq,
   true_and]
  change Nat.gcd (n % q) q = 1 ↔ Nat.gcd n q = 1
  rw [(Nat.mod_modEq n q).gcd_eq]
 rw [hfilter] at hfiber
 unfold zk0
 rw [← hfiber]
 apply Finset.sum_congr rfl
 intro a ha
 have halt := Finset.mem_range.mp (Finset.mem_filter.mp ha).1
 unfold zf0
 congr 1
 apply Finset.filter_congr
 intro n _
 simp only [Nat.ModEq, Nat.mod_eq_of_lt halt]
lemma zgZ0 (S : Finset ℕ) (q a : ℕ) (E : ℝ)
  (hq : 0 < q) (ha : a ∈ zx0 q)
  (hE : ∀ b ∈ zx0 q,
   |(zf0 S q b : ℝ) - (S.card : ℝ) / q.totient| ≤ E) :
  |(zf0 S q a : ℝ) - (zk0 S q : ℝ) / q.totient| ≤ 2 * E := by
 have hphi : (0 : ℝ) < q.totient := by exact_mod_cast Nat.totient_pos.mpr hq
 have hsum : (∑ b ∈ zx0 q, (zf0 S q b : ℝ)) =
   (zk0 S q : ℝ) := by
  exact_mod_cast zgY0 S q hq
 have hid : (∑ b ∈ zx0 q,
   ((zf0 S q b : ℝ) - (S.card : ℝ) / q.totient)) =
   (zk0 S q : ℝ) - S.card := by
  rw [Finset.sum_sub_distrib, hsum, Finset.sum_const, nsmul_eq_mul, zdz0]
  field_simp
 have hcenter : |(zk0 S q : ℝ) - S.card| ≤ (q.totient : ℝ) * E := by
  rw [← hid]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  calc
   _ ≤ ∑ _b ∈ zx0 q, E := Finset.sum_le_sum hE
   _ = _ := by rw [Finset.sum_const, nsmul_eq_mul, zdz0]
 have hchange : |(S.card : ℝ) / q.totient - (zk0 S q : ℝ) / q.totient| ≤ E := by
  rw [abs_sub_comm, ← sub_div, abs_div, abs_of_pos hphi]
  exact (div_le_iff₀ hphi).mpr (by simpa only [mul_comm E] using hcenter)
 exact (abs_sub_le _ ((S.card : ℝ) / q.totient) _).trans
  ((add_le_add (hE a ha) hchange).trans_eq (by ring))
lemma zha0 (P : Finset ℕ) (L q x a : ℕ)
  (hx : x ∈ Finset.Icc 1 (L ^ 2)) (hq : 0 < q) (ha : a ∈ zx0 q) :
  |(zf0 (zd0 P L x) q a : ℝ) -
   ((zd0 P L x).card : ℝ) / q.totient| ≤
    zC0 P L q := by
 have hL : 1 ≤ L ^ 2 := (Finset.mem_Icc.mp hx).1.trans (Finset.mem_Icc.mp hx).2
 rw [zC0, dif_pos hL, dif_pos hq]
 exact Finset.le_sup'
  (fun z : ℕ × ℕ => |(zf0 (zd0 P L z.1) q z.2 : ℝ) -
   ((zd0 P L z.1).card : ℝ) / q.totient|)
  (show (x, a) ∈ (Finset.Icc 1 (L ^ 2)) ×ˢ zx0 q from
   Finset.mem_product.mpr ⟨hx, ha⟩)
noncomputable def zE0 (P : Finset ℕ) (L q : ℕ) : ℝ :=
 if hL : 1 ≤ L ^ 2 then
  if hq : 0 < q then
   ((Finset.Icc 1 (L ^ 2)) ×ˢ zx0 q).sup'
    ((Finset.nonempty_Icc.mpr hL).product (zbW0 hq))
    (fun z => |(zf0 (zd0 P L z.1) q z.2 : ℝ) -
     (zk0 (zd0 P L z.1) q : ℝ) / q.totient|)
  else 0
 else 0
lemma zcT0 (P : Finset ℕ) (L q x a : ℕ)
  (hx : x ∈ Finset.Icc 1 (L ^ 2)) (hq : 0 < q) (ha : a.Coprime q) :
  |(zf0 (zd0 P L x) q a : ℝ) -
   (zk0 (zd0 P L x) q : ℝ) / q.totient| ≤
    zE0 P L q := by
 have hL : 1 ≤ L ^ 2 := (Finset.mem_Icc.mp hx).1.trans (Finset.mem_Icc.mp hx).2
 have hcop : (a % q).Coprime q := by
  change Nat.gcd (a % q) q = 1
  rw [(Nat.mod_modEq a q).gcd_eq]
  exact ha
 have haq : a % q ∈ zx0 q :=
  Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.mod_lt a hq), hcop⟩
 have h : |(zf0 (zd0 P L x) q (a % q) : ℝ) -
   (zk0 (zd0 P L x) q : ℝ) / q.totient| ≤
    zE0 P L q := by
  rw [zE0, dif_pos hL, dif_pos hq]
  exact Finset.le_sup'
   (fun z : ℕ × ℕ => |(zf0 (zd0 P L z.1) q z.2 : ℝ) -
    (zk0 (zd0 P L z.1) q : ℝ) / q.totient|)
   (show (x, a % q) ∈ (Finset.Icc 1 (L ^ 2)) ×ˢ zx0 q from
    Finset.mem_product.mpr ⟨hx, haq⟩)
 have hcount : zf0 (zd0 P L x) q (a % q) =
   zf0 (zd0 P L x) q a := by
  unfold zf0
  congr 1
  apply Finset.filter_congr
  intro n _
  simp only [Nat.ModEq, Nat.mod_mod]
 rw [hcount] at h
 exact h
lemma zhb0 (P : Finset ℕ) (L q x y a : ℕ)
  (hx : x ∈ Finset.Icc 1 (L ^ 2)) (hy : y ∈ Finset.Icc 1 (L ^ 2))
  (hq : 0 < q) (ha : a.Coprime q) :
  |((zf0 (zd0 P L y) q a : ℝ) -
    (zf0 (zd0 P L x) q a : ℝ)) -
   ((zk0 (zd0 P L y) q : ℝ) -
    (zk0 (zd0 P L x) q : ℝ)) / q.totient| ≤
    2 * zE0 P L q := by
 have hdy := zcT0 P L q y a hy hq ha
 have hdx := zcT0 P L q x a hx hq ha
 have htri := abs_sub_le
  ((zf0 (zd0 P L y) q a : ℝ) -
   (zk0 (zd0 P L y) q : ℝ) / q.totient) 0
  ((zf0 (zd0 P L x) q a : ℝ) -
   (zk0 (zd0 P L x) q : ℝ) / q.totient)
 simp only [sub_zero, zero_sub, abs_neg] at htri
 have hid : ((zf0 (zd0 P L y) q a : ℝ) -
    (zf0 (zd0 P L x) q a : ℝ)) -
   ((zk0 (zd0 P L y) q : ℝ) -
    (zk0 (zd0 P L x) q : ℝ)) / q.totient =
   ((zf0 (zd0 P L y) q a : ℝ) -
    (zk0 (zd0 P L y) q : ℝ) / q.totient) -
   ((zf0 (zd0 P L x) q a : ℝ) -
    (zk0 (zd0 P L x) q : ℝ) / q.totient) := by ring
 rw [hid]
 exact htri.trans ((add_le_add hdy hdx).trans_eq (by ring))
lemma zhc0 (P : Finset ℕ) (L q : ℕ) :
  0 ≤ zE0 P L q := by
 by_cases hL : 1 ≤ L ^ 2
 ·by_cases hq : 0 < q
  ·exact (abs_nonneg _).trans (zcT0 P L q 1 1
    (Finset.mem_Icc.mpr ⟨le_refl _, hL⟩) hq (Nat.coprime_one_left q))
  ·simp only [zE0, dif_pos hL, dif_neg hq, le_refl]
 ·simp only [zE0, dif_neg hL, le_refl]
lemma zhd0 (P : Finset ℕ) (L q : ℕ) :
  zE0 P L q ≤ 2 * zC0 P L q := by
 unfold zE0
 split_ifs with hL hq
 ·apply Finset.sup'_le
  intro z hz
  have hz' := Finset.mem_product.mp hz
  apply zgZ0 _ q z.2 _ hq hz'.2
  intro b hb
  exact zha0 P L q z.1 b hz'.1 hq hb
 ·exact mul_nonneg (by norm_num) (zcv0 P L q)
 ·exact mul_nonneg (by norm_num) (zcv0 P L q)
lemma zhe0 (a d m : ℕ) (hm : 0 < m)
  (η θ : ℝ) (hη : 0 < η) (hθ : 0 < θ) (hθ1 : θ < 1) :
  ∃ C : ℝ, 0 ≤ C ∧ ∃ L₀ : ℕ, 16 ≤ L₀ ∧
   ∀ L : ℕ, L₀ ≤ L →
   ∀ P : Finset ℕ, (∀ p ∈ P, p.Prime) → (∀ p ∈ P, p ≤ L) →
    (∀ p ∈ P, Real.rpow (L : ℝ) η < p) →
   ∀ S : Finset ℕ, S ⊆ Finset.Ioc 0 (modulusCutoff θ L) →
    (∀ q ∈ S, Squarefree q) →
   (∑ q ∈ S, ((d ^ ω q : ℕ) : ℝ) * zE0 P L (m * q)) ≤
    C * (L : ℝ) ^ 2 / (Real.log (L : ℝ)) ^ a := by
 obtain ⟨C, hC, L₀, hL₀, hbound⟩ :=
  zgX0 a d m hm η θ hη hθ hθ1
 refine ⟨2 * C, by positivity, L₀, hL₀, ?_⟩
 intro L hL P hP hPL hPlower S hS hsq
 calc
  _ ≤ ∑ q ∈ S, ((d ^ ω q : ℕ) : ℝ) * (2 * zC0 P L (m * q)) := by
   apply Finset.sum_le_sum
   intro q _
   exact mul_le_mul_of_nonneg_left (zhd0 P L (m * q))
    (Nat.cast_nonneg _)
  _ = 2 * ∑ q ∈ S, ((d ^ ω q : ℕ) : ℝ) * zC0 P L (m * q) := by
   rw [Finset.mul_sum]
   apply Finset.sum_congr rfl
   intro q _
   ring
  _ ≤ 2 * (C * (L : ℝ) ^ 2 / (Real.log (L : ℝ)) ^ a) :=
   mul_le_mul_of_nonneg_left (hbound L hL P hP hPL hPlower S hS hsq) (by norm_num)
  _ = _ := by ring
end Erdos964
end
section
namespace Erdos964
open BoundedGaps.Maynard
lemma zdX0 (S T : Finset ℕ) (hST : S ⊆ T)
  (pred : ℕ → Prop) [DecidablePred pred] :
  (((T \ S).filter pred).card : ℝ) = ((T.filter pred).card : ℝ) - (S.filter pred).card := by
 have hfilter : (T \ S).filter pred = T.filter pred \ S.filter pred := by
  ext n
  simp only [Finset.mem_filter, Finset.mem_sdiff]
  tauto
 have hsub := Finset.filter_subset_filter pred hST
 rw [hfilter, Finset.card_sdiff_of_subset hsub, Nat.cast_sub (Finset.card_le_card hsub)]
lemma zdY0 (S T : Finset ℕ) (hST : S ⊆ T) (q a : ℕ) :
  (zf0 (T \ S) q a : ℝ) =
   (zf0 T q a : ℝ) - zf0 S q a :=
 zdX0 S T hST (fun n => n ≡ a [MOD q])
lemma zhf0 (S T : Finset ℕ) (hST : S ⊆ T) (q : ℕ) :
  (zk0 (T \ S) q : ℝ) =
   (zk0 T q : ℝ) - zk0 S q :=
 zdX0 S T hST (fun n => n.Coprime q)
lemma zcU0 (P : Finset ℕ) (L x y : ℕ) (hxy : x ≤ y) :
  zd0 P L x ⊆ zd0 P L y := by
 intro n hn
 obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hn
 exact Finset.mem_image.mpr ⟨z, Finset.mem_filter.mpr
  ⟨(Finset.mem_filter.mp hz).1, (Finset.mem_filter.mp hz).2.trans hxy⟩, rfl⟩
lemma zhg0 (P : Finset ℕ) (L x y : ℕ) (hxy : x ≤ y) :
  (zd0 P L y).filter (fun n => n ≤ x) = zd0 P L x := by
 ext n
 constructor
 ·intro hn
  obtain ⟨hny, hnx⟩ := Finset.mem_filter.mp hn
  obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hny
  exact Finset.mem_image.mpr ⟨z, Finset.mem_filter.mpr
   ⟨(Finset.mem_filter.mp hz).1, hnx⟩, rfl⟩
 ·intro hn
  have hny := zcU0 P L x y hxy hn
  obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hn
  exact Finset.mem_filter.mpr ⟨hny, (Finset.mem_filter.mp hz).2⟩
def zw0 (P : Finset ℕ) (L x y : ℕ) : Finset ℕ :=
 zd0 P L y \ zd0 P L x
lemma zdZ0 (P : Finset ℕ) (L x y : ℕ) (hxy : x ≤ y) :
  zw0 P L x y = (zd0 P L y).filter (fun n => x < n) := by
 unfold zw0
 rw [← zhg0 P L x y hxy]
 ext n
 simp only [Finset.mem_sdiff, Finset.mem_filter, not_and, Nat.not_le]
 tauto
lemma zhh0 (P : Finset ℕ) (L x y q a : ℕ)
  (hx : x ∈ Finset.Icc 1 (L ^ 2)) (hy : y ∈ Finset.Icc 1 (L ^ 2)) (hxy : x ≤ y)
  (hq : 0 < q) (ha : a.Coprime q) :
  |(zf0 (zw0 P L x y) q a : ℝ) -
   (zk0 (zw0 P L x y) q : ℝ) / q.totient| ≤
    2 * zE0 P L q := by
 rw [zw0,
  zdY0 _ _ (zcU0 P L x y hxy),
  zhf0 _ _ (zcU0 P L x y hxy)]
 exact zhb0 P L q x y a hx hy hq ha
end Erdos964
end
section
namespace Erdos964
open scoped BigOperators
def zS0 (A B : Fin 3 → ℕ) (j : Fin 3) (N q : ℕ) (S : Finset ℕ) : ℕ :=
 ((Finset.Ico N (2 * N)).filter (fun n =>
  (q ∣ ∏ i, (A i * n + B i) ∧ q.Coprime (A j * n + B j)) ∧ A j * n + B j ∈ S)).card
lemma zhi0 (S T : Finset ℕ) (hST : S ⊆ T) (q a : ℕ) :
  (∑ m ∈ T.filter (fun m => m ≡ a [MOD q]), if m ∈ S then (1 : ℝ) else 0) =
   (zf0 S q a : ℝ) := by
 have hfilter : (T.filter (fun m => m ≡ a [MOD q])).filter (fun m => m ∈ S) =
   S.filter (fun m => m ≡ a [MOD q]) := by
  ext m
  simp only [Finset.mem_filter]
  constructor
  ·exact fun h => ⟨h.2, h.1.2⟩
  ·exact fun h => ⟨⟨hST h.1, h.2⟩, h.1⟩
 rw [← Finset.sum_filter, hfilter, Finset.sum_const, nsmul_eq_mul, mul_one]
 rfl
lemma zhj0 (A B : Fin 3 → ℕ) (j : Fin 3)
  (N q : ℕ) (hA : 0 < A j) (hq : 0 < q) (S : Finset ℕ)
  (hS : S ⊆ Finset.Ico (A j * N + B j) (A j * (2 * N) + B j)) :
  (zS0 A B j N q S : ℝ) =
   ∑ c ∈ zp0 A B j q,
    (zf0 S (A j * q) (A j * c + B j) : ℝ) := by
 have hcount : (zS0 A B j N q S : ℝ) =
   ∑ n ∈ (Finset.Ico N (2 * N)).filter
    (fun n => q ∣ ∏ i, (A i * n + B i) ∧ q.Coprime (A j * n + B j)),
    if A j * n + B j ∈ S then (1 : ℝ) else 0 := by
  rw [zS0, Finset.natCast_card_filter, Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro n _
  simp only [ite_and]
 rw [hcount, zgL0 A B j N q hq]
 apply Finset.sum_congr rfl
 intro c _
 rw [zgJ0 (A j) (B j) N q c hA
  (fun m => if m ∈ S then (1 : ℝ) else 0)]
 exact zhi0 S _ hS _ _
lemma zea0 (A B : Fin 3 → ℕ) (j : Fin 3)
  (N q : ℕ) (hA : 0 < A j) (hq : 0 < q) (hBA : (B j).Coprime (A j))
  (S : Finset ℕ) (hS : S ⊆ Finset.Ico (A j * N + B j) (A j * (2 * N) + B j))
  (E : ℝ) (hE : ∀ a, a.Coprime (A j * q) →
   |(zf0 S (A j * q) a : ℝ) -
    (zk0 S (A j * q) : ℝ) / (A j * q).totient| ≤ E) :
  |(zS0 A B j N q S : ℝ) -
   (zp0 A B j q).card *
    ((zk0 S (A j * q) : ℝ) / (A j * q).totient)| ≤
   (zp0 A B j q).card * E := by
 rw [zhj0 A B j N q hA hq S hS]
 have hid : (∑ c ∈ zp0 A B j q,
   (zf0 S (A j * q) (A j * c + B j) : ℝ)) -
   (zp0 A B j q).card *
    ((zk0 S (A j * q) : ℝ) / (A j * q).totient) =
   ∑ c ∈ zp0 A B j q,
    ((zf0 S (A j * q) (A j * c + B j) : ℝ) -
     (zk0 S (A j * q) : ℝ) / (A j * q).totient) := by
  rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]
 rw [hid]
 apply (Finset.abs_sum_le_sum_abs _ _).trans
 calc
  _ ≤ ∑ _c ∈ zp0 A B j q, E := by
   apply Finset.sum_le_sum
   intro c hc
   apply hE
   exact zgK0 (A j) (B j) q c hBA (Finset.mem_filter.mp hc).2
  _ = _ := by rw [Finset.sum_const, nsmul_eq_mul]
lemma zhk0 (A B : Fin 3 → ℕ) (j : Fin 3)
  (N q : ℕ) (hA : 0 < A j) (hq : 0 < q) (hBA : (B j).Coprime (A j))
  (P : Finset ℕ) (L x y : ℕ) (hx : x ∈ Finset.Icc 1 (L ^ 2))
  (hy : y ∈ Finset.Icc 1 (L ^ 2)) (hxy : x ≤ y)
  (hS : zw0 P L x y ⊆
   Finset.Ico (A j * N + B j) (A j * (2 * N) + B j)) :
  |(zS0 A B j N q (zw0 P L x y) : ℝ) -
   (zp0 A B j q).card *
    ((zk0 (zw0 P L x y) (A j * q) : ℝ) /
     (A j * q).totient)| ≤
   (zp0 A B j q).card *
    (2 * zE0 P L (A j * q)) := by
 apply zea0 A B j N q hA hq hBA _ hS
 intro a ha
 exact zhh0 P L x y (A j * q) a hx hy hxy
  (Nat.mul_pos hA hq) ha
end Erdos964
end
section
namespace Erdos964
open scoped BigOperators
def zW0 (P Q : Finset ℕ) (x y : ℕ) : Finset ℕ :=
 (zbP0 P Q y).filter (fun n => x < n)
def primeSlice (Q : Finset ℕ) (p x y : ℕ) : Finset ℕ :=
 Q.filter (fun r => x < p * r ∧ p * r ≤ y)
lemma zeb0 {V : Type*} [AddCommMonoid V]
  (P Q : Finset ℕ) (x y : ℕ) (w : ℕ → V)
  (hP : ∀ p ∈ P, p.Prime) (hQ : ∀ r ∈ Q, r.Prime)
  (hsep : ∀ p ∈ P, ∀ r ∈ Q, p < r) :
  (∑ n ∈ zW0 P Q x y, w n) =
   ∑ p ∈ P, ∑ r ∈ primeSlice Q p x y, w (p * r) := by
 rw [zW0, Finset.sum_filter,
  zgO0 P Q y _ hP hQ hsep]
 apply Finset.sum_congr rfl
 intro p _
 rw [← Finset.sum_filter]
 congr 1
 ext r
 simp only [primeSlice, Finset.mem_filter]
 tauto
lemma zhl0 (P Q : Finset ℕ) (x y m : ℕ) :
  m ∈ zW0 P Q x y ↔
   ∃ p ∈ P, ∃ r ∈ Q, x < p * r ∧ p * r ≤ y ∧ p * r = m := by
 simp only [zW0, zbP0, Finset.mem_filter,
  Finset.mem_image, Finset.mem_product, Prod.exists]
 constructor
 ·rintro ⟨⟨p, r, ⟨⟨hp, hr⟩, hhi⟩, rfl⟩, hlo⟩
  exact ⟨p, hp, r, hr, hlo, hhi, rfl⟩
 ·rintro ⟨p, hp, r, hr, hlo, hhi, rfl⟩
  exact ⟨⟨p, r, ⟨⟨hp, hr⟩, hhi⟩, rfl⟩, hlo⟩
lemma zhm0 (P : Finset ℕ)
  (L x y : ℕ) (hxy : x ≤ y) :
  zw0 P L x y =
   zW0 P ((Finset.Ioc L (L ^ 2)).filter Nat.Prime) x y := by
 rw [zdZ0 P L x y hxy]
 rfl
lemma zec0 {V : Type*} [AddCommMonoid V]
  (P Q : Finset ℕ) (x y u : ℕ) (w : ℕ → V)
  (hP : ∀ p ∈ P, p.Prime) (hQ : ∀ r ∈ Q, r.Prime)
  (hsep : ∀ p ∈ P, ∀ r ∈ Q, p < r)
  (hQu : ∀ r ∈ Q, ¬ r ∣ u) :
  (∑ n ∈ (zW0 P Q x y).filter (fun n => n.Coprime u), w n) =
   ∑ p ∈ P.filter (fun p => ¬ p ∣ u), ∑ r ∈ primeSlice Q p x y, w (p * r) := by
 rw [Finset.sum_filter, zeb0 P Q x y _ hP hQ hsep,
  Finset.sum_filter]
 apply Finset.sum_congr rfl
 intro p hp
 by_cases hpu : p ∣ u
 ·have hnot : ¬ p.Coprime u := (hP p hp).coprime_iff_not_dvd.not.mpr (by simpa)
  simp only [hpu, not_true_eq_false, ↓reduceIte]
  apply Finset.sum_eq_zero
  intro r _
  simp only [Nat.coprime_mul_iff_left, hnot, false_and, ↓reduceIte]
 ·simp only [hpu, not_false_eq_true, ↓reduceIte]
  apply Finset.sum_congr rfl
  intro r hr
  have hru := (hQ r (Finset.mem_filter.mp hr).1).coprime_iff_not_dvd.mpr
   (hQu r (Finset.mem_filter.mp hr).1)
  have hcop : (p * r).Coprime u :=
   Nat.coprime_mul_iff_left.mpr ⟨(hP p hp).coprime_iff_not_dvd.mpr hpu, hru⟩
  exact if_pos hcop
lemma zhn0 (P Q : Finset ℕ) (x y u : ℕ)
  (hP : ∀ p ∈ P, p.Prime) (hQ : ∀ r ∈ Q, r.Prime)
  (hsep : ∀ p ∈ P, ∀ r ∈ Q, p < r) (hQu : ∀ r ∈ Q, ¬ r ∣ u) :
  zk0 (zW0 P Q x y) u =
   ∑ p ∈ P.filter (fun p => ¬ p ∣ u), (primeSlice Q p x y).card := by
 have h := zec0 P Q x y u (fun _ => (1 : ℕ))
  hP hQ hsep hQu
 simpa only [zk0, Finset.sum_const, smul_eq_mul, mul_one] using h
lemma zho0 {V : Type*} [AddCommMonoid V]
  (P Q : Finset ℕ) (x y u : ℕ) (w : ℕ → V)
  (hP : ∀ p ∈ P, p.Prime) (hQ : ∀ r ∈ Q, r.Prime)
  (hsep : ∀ p ∈ P, ∀ r ∈ Q, p < r) (hQu : ∀ r ∈ Q, ¬ r ∣ u) :
  (∑ n ∈ zW0 P Q x y, w n) =
   (∑ n ∈ (zW0 P Q x y).filter (fun n => n.Coprime u), w n) +
   ∑ p ∈ P.filter (fun p => p ∣ u), ∑ r ∈ primeSlice Q p x y, w (p * r) := by
 rw [zeb0 P Q x y w hP hQ hsep,
  zec0 P Q x y u w hP hQ hsep hQu]
 exact (Finset.sum_filter_add_sum_filter_not P (fun p => ¬ p ∣ u) _).symm.trans
  (by simp only [not_not])
end Erdos964
end
section
namespace Erdos964
open BoundedGaps.Maynard
lemma zhp0 (x y : ℕ) :
  (Finset.Ioc x y).filter Nat.Prime = y.primesLE \ x.primesLE := by
 ext r
 simp only [Finset.mem_filter, Finset.mem_Ioc, Finset.mem_sdiff, Nat.mem_primesLE]
 by_cases hr : r.Prime
 ·simp only [hr, and_true]
  omega
 ·simp only [hr, and_false, false_and]
lemma zhq0 (x y q a : ℕ) (hxy : x ≤ y)
  (hq : 0 < q) (ha : a.Coprime q) :
  |(zf0 ((Finset.Ioc x y).filter Nat.Prime) q a : ℝ) -
   (((Finset.Ioc x y).filter Nat.Prime).card : ℝ) / q.totient| ≤
   zj0 y q + zj0 x q := by
 have hsub : x.primesLE ⊆ y.primesLE := by
  intro r hr
  have hr' := Nat.mem_primesLE.mp hr
  exact Nat.mem_primesLE.mpr ⟨hr'.1.trans hxy, hr'.2⟩
 rw [zhp0, zdY0 _ _ hsub,
  Finset.card_sdiff_of_subset hsub, Nat.cast_sub (Finset.card_le_card hsub),
  zdU0, zdU0,
  Nat.primesLE_card_eq_primeCounting, Nat.primesLE_card_eq_primeCounting]
 change |((primeCountUpTo y q a : ℝ) - primeCountUpTo x q a) -
  ((zbo0 y : ℝ) - zbo0 x) / q.totient| ≤ _
 rw [sub_div, sub_sub_sub_comm]
 exact (abs_sub _ _).trans (add_le_add
  (zdT0 y q a hq ha)
  (zdT0 x q a hq ha))
lemma zhr0 (L U p x y : ℕ) (hp : 0 < p)
  (hlo : p * L ≤ x) (hhi : y ≤ p * U) :
  primeSlice ((Finset.Ioc L U).filter Nat.Prime) p x y =
   (Finset.Ioc (x / p) (y / p)).filter Nat.Prime := by
 ext r
 simp only [primeSlice, Finset.mem_filter, Finset.mem_Ioc]
 have hlow : x < p * r ↔ x / p < r := by
  rw [Nat.div_lt_iff_lt_mul hp, Nat.mul_comm r p]
 have hhigh : p * r ≤ y ↔ r ≤ y / p := by
  rw [Nat.le_div_iff_mul_le hp, Nat.mul_comm r p]
 have hL : L ≤ x / p := by
  rw [Nat.le_div_iff_mul_le hp, Nat.mul_comm L p]
  exact hlo
 have hU : y / p ≤ U := by
  exact (Nat.div_le_div_right hhi).trans_eq (Nat.mul_div_cancel_left U hp)
 rw [hlow, hhigh]
 constructor
 ·exact fun h => ⟨h.2, h.1.2⟩
 ·intro h
  exact ⟨⟨⟨hL.trans_lt h.1.1, h.1.2.trans hU⟩, h.2⟩, h.1⟩
lemma zhs0 (S : Finset ℕ) (q : ℕ)
  (hS : ∀ r ∈ S, r.Coprime q) : zk0 S q = S.card := by
 unfold zk0
 rw [Finset.filter_eq_self.mpr hS]
lemma zht0 (L U p x y q : ℕ)
  (hq : 0 < q) (hqL : q ≤ L) :
  zk0 (primeSlice ((Finset.Ioc L U).filter Nat.Prime) p x y) q =
   (primeSlice ((Finset.Ioc L U).filter Nat.Prime) p x y).card := by
 apply zhs0
 intro r hr
 have hr' := Finset.mem_filter.mp (Finset.mem_filter.mp hr).1
 apply hr'.2.coprime_iff_not_dvd.mpr
 intro hrq
 have hle := Nat.le_of_dvd hq hrq
 have hlt := (Finset.mem_Ioc.mp hr'.1).1
 omega
lemma zhu0 (L U p x y q a : ℕ) (hp : 0 < p)
  (hxy : x ≤ y) (hlo : p * L ≤ x) (hhi : y ≤ p * U)
  (hq : 0 < q) (ha : a.Coprime q) :
  |(zf0 (primeSlice ((Finset.Ioc L U).filter Nat.Prime) p x y) q a : ℝ) -
   ((primeSlice ((Finset.Ioc L U).filter Nat.Prime) p x y).card : ℝ) / q.totient| ≤
   zj0 (y / p) q + zj0 (x / p) q := by
 rw [zhr0 L U p x y hp hlo hhi]
 exact zhq0 (x / p) (y / p) q a (Nat.div_le_div_right hxy) hq ha
end Erdos964
end
section
namespace Erdos964
lemma zed0 (m c : ℕ) (hm : 1 ≤ m) (hc : 1 ≤ c)
  (ε : ℝ) (hε : 0 < ε) :
  ∃ Y₀ : ℝ, 2 ≤ Y₀ ∧ ∀ N p L U : ℕ, 1 ≤ N → 0 < p → Y₀ ≤ (N : ℝ) / p →
   p * L ≤ m * N + c - 1 → m * (2 * N) + c - 1 ≤ p * U →
   |((primeSlice ((Finset.Ioc L U).filter Nat.Prime) p
     (m * N + c - 1) (m * (2 * N) + c - 1)).card : ℝ) -
    (m : ℝ) * ((N : ℝ) / p) / Real.log ((N : ℝ) / p)| ≤
    ε * (((N : ℝ) / p) / Real.log ((N : ℝ) / p)) := by
 intros
 apply K_SL.h <;> assumption
end Erdos964
end
section
namespace Erdos964
open BoundedGaps.Maynard
noncomputable def zbQ0 (n : ℕ) : ℝ :=
 if n.Prime then Real.log n / (n : ℝ) else 0
lemma zhv0 (t : ℝ) :
  abelCumulative zbQ0 t = zR0 ⌊t⌋₊ := by
 classical
 unfold abelCumulative zbQ0 zR0
 rw [← Finset.sum_filter]
 apply Finset.sum_congr
 ·ext n
  simp only [Finset.mem_filter, Finset.mem_Icc, Nat.mem_primesLE, Nat.zero_le, true_and]
 ·intro n hn
  rfl
lemma zhw0 :
  ∃ E : ℝ, 0 ≤ E ∧ ∀ t : ℝ, 1 ≤ t →
   |abelCumulative zbQ0 t - Real.log t| ≤ E := by
 obtain ⟨C, hC⟩ := zcl0
 have hC0 : 0 ≤ C := (abs_nonneg _).trans (hC 0)
 refine ⟨C + Real.log 2, by positivity, ?_⟩
 intro t ht
 rw [zhv0]
 exact (abs_sub_le _ (Real.log (⌊t⌋₊ : ℕ)) _).trans
  (add_le_add (hC _) (zcr0 ht))
end Erdos964
end
section
namespace Erdos964
open BoundedGaps.Maynard Filter
lemma zhx0 :
  ∃ C : ℝ, 0 ≤ C ∧ ∀ (T : ℕ) (P : Finset ℕ) (η : ℝ), 2 ≤ T → 0 < η →
   (∀ p ∈ P, p.Prime ∧ p ≤ T ∧ η * Real.log T ≤ Real.log p) →
   (∑ p ∈ P, (1 : ℝ) / p) ≤ (Real.log T + C) / (η * Real.log T) := by
 obtain ⟨C, hC⟩ := zcl0
 have hC0 : 0 ≤ C := (abs_nonneg _).trans (hC 0)
 refine ⟨C, hC0, ?_⟩
 intro T P η hT hη hP
 have hlog : 0 < Real.log T := Real.log_pos (by exact_mod_cast (show 1 < T by omega))
 have hden : 0 < η * Real.log T := mul_pos hη hlog
 apply (le_div_iff₀ hden).mpr
 calc
  _ = ∑ p ∈ P, (η * Real.log T) / p := by
   rw [Finset.sum_mul]
   apply Finset.sum_congr rfl
   intro p hp
   ring
  _ ≤ ∑ p ∈ P, Real.log p / (p : ℝ) := by
   apply Finset.sum_le_sum
   intro p hp
   exact div_le_div_of_nonneg_right (hP p hp).2.2 (Nat.cast_nonneg _)
  _ ≤ zR0 T := by
   unfold zR0
   apply Finset.sum_le_sum_of_subset_of_nonneg
   ·intro p hp
    exact Nat.mem_primesLE.mpr ⟨(hP p hp).2.1, (hP p hp).1⟩
   ·intro p hp hnot
    exact div_nonneg (Real.log_natCast_nonneg _) (Nat.cast_nonneg _)
  _ ≤ Real.log T + C := by linarith [(abs_le.mp (hC T)).2]
lemma zee0 (η : ℝ) (hη : 0 < η) :
  ∃ T₀ : ℕ, 2 ≤ T₀ ∧ ∀ (T : ℕ) (P : Finset ℕ), T₀ ≤ T →
   (∀ p ∈ P, p.Prime ∧ p ≤ T ∧ η * Real.log T ≤ Real.log p) →
   (∑ p ∈ P, (1 : ℝ) / p) ≤ 2 / η := by
 obtain ⟨C, hC, hbound⟩ := zhx0
 have hlog : Tendsto (fun T : ℕ => Real.log T) atTop atTop :=
  Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
 obtain ⟨T₁, hT₁⟩ := eventually_atTop.mp (hlog.eventually (eventually_ge_atTop C))
 refine ⟨max T₁ 2, le_max_right _ _, ?_⟩
 intro T P hT hP
 have hT2 : 2 ≤ T := (le_max_right T₁ 2).trans hT
 have hLT : 0 < Real.log T := Real.log_pos (by exact_mod_cast (show 1 < T by omega))
 have hCT := hT₁ T ((le_max_left T₁ 2).trans hT)
 calc
  _ ≤ (Real.log T + C) / (η * Real.log T) := hbound T P η hT2 hη hP
  _ ≤ (2 * Real.log T) / (η * Real.log T) :=
   div_le_div_of_nonneg_right (by linarith) (by positivity)
  _ = _ := by field_simp
end Erdos964
end
section
namespace Erdos964
lemma zhy0 (m c : ℕ) (hm : 1 ≤ m) (hc : 1 ≤ c) :
  ∃ T₀ : ℕ, 2 ≤ T₀ ∧ ∀ t p L U : ℕ, T₀ ≤ t → 0 < p → p ≤ t →
   p * L ≤ m * t ^ 2 + c - 1 → m * (2 * t ^ 2) + c - 1 ≤ p * U →
   ((primeSlice ((Finset.Ioc L U).filter Nat.Prime) p
     (m * t ^ 2 + c - 1) (m * (2 * t ^ 2) + c - 1)).card : ℝ) ≤
    (((m : ℝ) + 1) * (t : ℝ) ^ 2 / Real.log t) * (1 / (p : ℝ)) := by
 obtain ⟨Y₀, hY₀, herror⟩ := zed0 m c hm hc 1 (by norm_num)
 refine ⟨max ⌈Y₀⌉₊ 2, le_max_right _ _, ?_⟩
 intro t p L U ht hp hpt hlo hhi
 have ht2 : 2 ≤ t := (le_max_right ⌈Y₀⌉₊ 2).trans ht
 have htR : (0 : ℝ) < t := by exact_mod_cast (show 0 < t by omega)
 have hpR : (0 : ℝ) < p := by exact_mod_cast hp
 have hptR : (p : ℝ) ≤ t := by exact_mod_cast hpt
 have hlogt : 0 < Real.log t := Real.log_pos (by exact_mod_cast (show 1 < t by omega))
 let Y := ((t ^ 2 : ℕ) : ℝ) / p
 have htY : (t : ℝ) ≤ Y := by
  apply (le_div_iff₀ hpR).mpr
  push_cast
  nlinarith
 have hY : Y₀ ≤ Y := by
  calc
   Y₀ ≤ (⌈Y₀⌉₊ : ℝ) := Nat.le_ceil Y₀
   _ ≤ (t : ℝ) := by exact_mod_cast (le_max_left ⌈Y₀⌉₊ 2).trans ht
   _ ≤ Y := htY
 have hLY : Real.log t ≤ Real.log Y := Real.log_le_log htR htY
 have he := (abs_le.mp (herror (t ^ 2) p L U (by nlinarith) hp hY hlo hhi)).2
 change _ - (m : ℝ) * Y / Real.log Y ≤ 1 * (Y / Real.log Y) at he
 have hYnonneg : 0 ≤ Y := htR.le.trans htY
 calc
  _ ≤ (m : ℝ) * Y / Real.log Y + Y / Real.log Y := by linarith
  _ = ((m : ℝ) + 1) * Y / Real.log Y := by ring
  _ ≤ ((m : ℝ) + 1) * Y / Real.log t :=
   div_le_div_of_nonneg_left (by positivity) hlogt hLY
  _ = _ := by dsimp only [Y]; push_cast; ring
lemma zhz0 (m c : ℕ) (hm : 1 ≤ m) (hc : 1 ≤ c)
  (η : ℝ) (hη : 0 < η) :
  ∃ T₀ : ℕ, 2 ≤ T₀ ∧ ∀ (t L U : ℕ) (P : Finset ℕ), T₀ ≤ t →
   (∀ p ∈ P, p.Prime ∧ p ≤ t ∧ η * Real.log t ≤ Real.log p) →
   (∀ p ∈ P, p * L ≤ m * t ^ 2 + c - 1 ∧ m * (2 * t ^ 2) + c - 1 ≤ p * U) →
   (∑ p ∈ P, ((primeSlice ((Finset.Ioc L U).filter Nat.Prime) p
     (m * t ^ 2 + c - 1) (m * (2 * t ^ 2) + c - 1)).card : ℝ)) ≤
    (2 * ((m : ℝ) + 1) / η) * ((t : ℝ) ^ 2 / Real.log t) := by
 obtain ⟨T₁, hT₁, hpoint⟩ := zhy0 m c hm hc
 obtain ⟨T₂, hT₂, hmass⟩ := zee0 η hη
 refine ⟨max T₁ T₂, hT₁.trans (le_max_left _ _), ?_⟩
 intro t L U P ht hP hsupport
 have ht₁ : T₁ ≤ t := (le_max_left T₁ T₂).trans ht
 have ht₂ : T₂ ≤ t := (le_max_right T₁ T₂).trans ht
 have hlog : 0 < Real.log t := Real.log_pos
  (by exact_mod_cast (show 1 < t by omega))
 calc
  _ ≤ ∑ p ∈ P, (((m : ℝ) + 1) * (t : ℝ) ^ 2 / Real.log t) * (1 / (p : ℝ)) := by
   apply Finset.sum_le_sum
   intro p hp
   exact hpoint t p L U ht₁ (hP p hp).1.pos (hP p hp).2.1
    (hsupport p hp).1 (hsupport p hp).2
  _ = (((m : ℝ) + 1) * (t : ℝ) ^ 2 / Real.log t) * (∑ p ∈ P, (1 : ℝ) / p) := by
   rw [Finset.mul_sum]
  _ ≤ (((m : ℝ) + 1) * (t : ℝ) ^ 2 / Real.log t) * (2 / η) :=
   mul_le_mul_of_nonneg_left (hmass t P ht₂ hP) (by positivity)
  _ = _ := by ring
end Erdos964
end
section
namespace Erdos964
lemma zhA0 (p q a : ℕ)
  (hpq : p.Coprime q) (haq : a.Coprime q) :
  ∃ b, b.Coprime q ∧ p * b ≡ a [MOD q] := by
 let v := ((p : ZMod q)⁻¹).val
 have hv : p * v ≡ 1 [MOD q] := by
  apply (ZMod.natCast_eq_natCast_iff _ _ _).mp
  simpa only [Nat.cast_mul, Nat.cast_one, v] using ZMod.mul_val_inv hpq
 have hpb : p * (v * a) ≡ a [MOD q] := by
  simpa only [mul_assoc, one_mul] using hv.mul_right a
 refine ⟨v * a, ?_, hpb⟩
 have hcop : (p * (v * a)).Coprime q := by
  change Nat.gcd (p * (v * a)) q = 1
  rw [hpb.gcd_eq]
  exact haq
 exact (Nat.coprime_mul_iff_left.mp hcop).2
lemma zhB0 (T : Finset ℕ) (p q a b : ℕ)
  (hp : 0 < p) (hpq : p.Coprime q) (hab : p * b ≡ a [MOD q]) :
  zf0 (T.image (fun r => p * r)) q a = zf0 T q b := by
 have hfilter : (T.image (fun r => p * r)).filter (fun m => m ≡ a [MOD q]) =
   (T.filter (fun r => r ≡ b [MOD q])).image (fun r => p * r) := by
  ext m
  constructor
  ·intro hm
   obtain ⟨hmT, hma⟩ := Finset.mem_filter.mp hm
   obtain ⟨r, hr, rfl⟩ := Finset.mem_image.mp hmT
   have hrb := Nat.ModEq.cancel_left_of_coprime hpq.symm (hma.trans hab.symm)
   exact Finset.mem_image.mpr ⟨r, Finset.mem_filter.mpr ⟨hr, hrb⟩, rfl⟩
  ·intro hm
   obtain ⟨r, hr, rfl⟩ := Finset.mem_image.mp hm
   have hr' := Finset.mem_filter.mp hr
   exact Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨r, hr'.1, rfl⟩,
    (hr'.2.mul_left p).trans hab⟩
 unfold zf0
 rw [hfilter]
 apply Finset.card_image_iff.mpr
 intro r _ s _ hrs
 exact Nat.eq_of_mul_eq_mul_left hp hrs
lemma zhC0 (T : Finset ℕ) (p q : ℕ)
  (hp : 0 < p) (hpq : p.Coprime q) :
  zk0 (T.image (fun r => p * r)) q = zk0 T q := by
 have hfilter : (T.image (fun r => p * r)).filter (fun m => m.Coprime q) =
   (T.filter (fun r => r.Coprime q)).image (fun r => p * r) := by
  ext m
  simp only [Finset.mem_filter, Finset.mem_image]
  constructor
  ·rintro ⟨⟨r, hr, rfl⟩, hcop⟩
   exact ⟨r, ⟨hr, (Nat.coprime_mul_iff_left.mp hcop).2⟩, rfl⟩
  ·rintro ⟨r, ⟨hr, hcop⟩, rfl⟩
   exact ⟨⟨r, hr, rfl⟩, Nat.coprime_mul_iff_left.mpr ⟨hpq, hcop⟩⟩
 unfold zk0
 rw [hfilter]
 apply Finset.card_image_iff.mpr
 intro r _ s _ hrs
 exact Nat.eq_of_mul_eq_mul_left hp hrs
lemma zhD0 (A B : Fin 3 → ℕ) (j : Fin 3)
  (N q p : ℕ) (hA : 0 < A j) (hq : 0 < q) (hBA : (B j).Coprime (A j))
  (hp : 0 < p) (hpq : p.Coprime (A j * q)) (T : Finset ℕ)
  (hS : T.image (fun r => p * r) ⊆
   Finset.Ico (A j * N + B j) (A j * (2 * N) + B j))
  (E : ℝ) (hE : ∀ a, a.Coprime (A j * q) →
   |(zf0 T (A j * q) a : ℝ) -
    (zk0 T (A j * q) : ℝ) / (A j * q).totient| ≤ E) :
  |(zS0 A B j N q (T.image (fun r => p * r)) : ℝ) -
   (zp0 A B j q).card *
    ((zk0 T (A j * q) : ℝ) / (A j * q).totient)| ≤
   (zp0 A B j q).card * E := by
 have h := zea0 A B j N q hA hq hBA
  (T.image (fun r => p * r)) hS E
 rw [zhC0 T p (A j * q) hp hpq] at h
 apply h
 intro a ha
 obtain ⟨b, hb, hab⟩ := zhA0 p (A j * q) a hpq ha
 rw [zhB0 T p (A j * q) a b hp hpq hab]
 exact hE b hb
end Erdos964
end
section
namespace Erdos964
open scoped BigOperators ArithmeticFunction.Moebius
open BoundedGaps.Maynard
lemma zhE0 (P r t : ℕ) (hP : Squarefree P)
  (hr : r ∣ P) (ht : t ∣ P) :
  (∑ d ∈ P.divisors, if r ∣ d ∧ d ∣ t then (μ d : ℝ) else 0) =
   if r = t then (μ r : ℝ) else 0 := by
 classical
 by_cases hrt : r ∣ t
 ·have hfilter : P.divisors.filter (fun d => r ∣ d ∧ d ∣ t) = zcs0 r t := by
   ext d
   simp only [Finset.mem_filter, zcs0, Nat.mem_divisors]
   constructor
   ·rintro ⟨⟨_, _⟩, hrd, hdt⟩
    exact ⟨⟨hdt, (hP.squarefree_of_dvd ht).ne_zero⟩, hrd⟩
   ·rintro ⟨⟨hdt, _⟩, hrd⟩
    exact ⟨⟨hdt.trans ht, hP.ne_zero⟩, hrd, hdt⟩
  rw [← Finset.sum_filter, hfilter]
  exact_mod_cast zgl0 (hP.squarefree_of_dvd ht)
   (Nat.pos_of_ne_zero (hP.squarefree_of_dvd hr).ne_zero) hrt
 ·have hne : r ≠ t := fun heq => hrt (heq ▸ dvd_refl r)
  rw [if_neg hne]
  apply Finset.sum_eq_zero
  intro d _
  exact if_neg (fun h => hrt (h.1.trans h.2))
lemma zhF0 (P r : ℕ) (Y : ℕ → ℝ)
  (hP : Squarefree P) (hr : r ∣ P) :
  (∑ d ∈ P.divisors, if r ∣ d then (μ d : ℝ) *
   (∑ t ∈ P.divisors, if d ∣ t then Y t else 0) else 0) = (μ r : ℝ) * Y r := by
 classical
 have hterm (d : ℕ) :
   (if r ∣ d then (μ d : ℝ) *
    (∑ t ∈ P.divisors, if d ∣ t then Y t else 0) else 0) =
   ∑ t ∈ P.divisors, (if r ∣ d ∧ d ∣ t then (μ d : ℝ) else 0) * Y t := by
  by_cases hrd : r ∣ d
  ·simp only [if_pos hrd, Finset.mul_sum]
   apply Finset.sum_congr rfl
   intro t _
   by_cases hdt : d ∣ t <;> simp [hrd, hdt]
  ·simp [hrd]
 simp_rw [hterm]
 rw [Finset.sum_comm]
 have hinner (t : ℕ) (ht : t ∈ P.divisors) :
   (∑ d ∈ P.divisors, (if r ∣ d ∧ d ∣ t then (μ d : ℝ) else 0) * Y t) =
   (if r = t then (μ r : ℝ) else 0) * Y t := by
  rw [← Finset.sum_mul, zhE0 P r t hP hr (Nat.dvd_of_mem_divisors ht)]
 rw [Finset.sum_congr rfl hinner]
 simp only [ite_mul, zero_mul]
 exact Finset.sum_ite_eq_of_mem _ _ _ (Nat.mem_divisors.mpr ⟨hr, hP.ne_zero⟩)
noncomputable def zc0 (s : BoundingSieve) (y : ℕ → ℝ) (d : ℕ) : ℝ :=
 (μ d : ℝ) / s.nu d *
  ∑ r ∈ s.prodPrimes.divisors, if d ∣ r then s.selbergTerms r * y r else 0
lemma zhG0 (s : BoundingSieve) (y : ℕ → ℝ)
  (d : ℕ) (hd : ¬ d ∣ s.prodPrimes) : zc0 s y d = 0 := by
 unfold zc0
 have hsum : (∑ r ∈ s.prodPrimes.divisors,
   if d ∣ r then s.selbergTerms r * y r else 0) = 0 := by
  apply Finset.sum_eq_zero
  intro r hr
  exact if_neg (fun hdr => hd (hdr.trans (Nat.dvd_of_mem_divisors hr)))
 rw [hsum, mul_zero]
lemma zcb0 (s : BoundingSieve) (y : ℕ → ℝ)
  (R d : ℕ) (hy : ∀ r, R ≤ r → y r = 0) (hRd : R ≤ d) :
  zc0 s y d = 0 := by
 unfold zc0
 have hsum : (∑ r ∈ s.prodPrimes.divisors,
   if d ∣ r then s.selbergTerms r * y r else 0) = 0 := by
  apply Finset.sum_eq_zero
  intro r hr
  by_cases hdr : d ∣ r
  ·have hrpos := Nat.pos_of_ne_zero
    (s.prodPrimes_squarefree.squarefree_of_dvd (Nat.dvd_of_mem_divisors hr)).ne_zero
   rw [if_pos hdr, hy r (hRd.trans (Nat.le_of_dvd hrpos hdr)), mul_zero]
  ·exact if_neg hdr
 rw [hsum, mul_zero]
lemma zhH0 (s : BoundingSieve) (y : ℕ → ℝ)
  (r : ℕ) (hr : r ∣ s.prodPrimes) :
  (∑ d ∈ s.prodPrimes.divisors,
   if r ∣ d then s.nu d * zc0 s y d else 0) =
   (μ r : ℝ) * s.selbergTerms r * y r := by
 classical
 have hterm (d : ℕ) (hd : d ∈ s.prodPrimes.divisors) :
   s.nu d * zc0 s y d =
    (μ d : ℝ) * ∑ t ∈ s.prodPrimes.divisors,
     if d ∣ t then s.selbergTerms t * y t else 0 := by
  have hnu := BoundingSieve.nu_ne_zero (s := s) (Nat.dvd_of_mem_divisors hd)
  unfold zc0
  field_simp
 calc
  _ = ∑ d ∈ s.prodPrimes.divisors, if r ∣ d then (μ d : ℝ) *
    (∑ t ∈ s.prodPrimes.divisors, if d ∣ t then s.selbergTerms t * y t else 0) else 0 := by
   apply Finset.sum_congr rfl
   intro d hd
   rw [hterm d hd]
  _ = (μ r : ℝ) * (s.selbergTerms r * y r) :=
   zhF0 s.prodPrimes r (fun t => s.selbergTerms t * y t)
    s.prodPrimes_squarefree hr
  _ = _ := by ring
lemma zhI0 (s : BoundingSieve) (y : ℕ → ℝ) :
  s.mainSum (BoundingSieve.lambdaSquared (zc0 s y)) =
   ∑ r ∈ s.prodPrimes.divisors, s.selbergTerms r * (y r) ^ 2 := by
 classical
 rw [BoundingSieve.mainSum_lambdaSquared_eq_sum_mul_sum_sq]
 apply Finset.sum_congr rfl
 intro r hr
 have hrP := Nat.dvd_of_mem_divisors hr
 have hsq := s.prodPrimes_squarefree.squarefree_of_dvd hrP
 have hmu : (μ r : ℝ) ^ 2 = 1 := by
  exact_mod_cast (zcm0 r).mp hsq
 have hg : s.selbergTerms r ≠ 0 := (BoundingSieve.selbergTerms_pos hrP).ne'
 rw [zhH0 s y r hrP, mul_pow, mul_pow, hmu]
 field_simp
end Erdos964
end
section
namespace Erdos964
open scoped BigOperators
noncomputable def zbl0 (k : ℕ) : ArithmeticFunction ℝ :=
 ArithmeticFunction.prodPrimeFactors (fun p => (k : ℝ) / ((p : ℝ) - k))
noncomputable def zbd0 (k : ℕ) : ArithmeticFunction ℝ :=
 ArithmeticFunction.prodPrimeFactors (fun p => ((k : ℝ) - 1) / ((p : ℝ) - k))
lemma zcc0 (k n : ℕ) (hn : n ≠ 0) :
  zbl0 k n = ∏ p ∈ n.primeFactors, (k : ℝ) / ((p : ℝ) - k) :=
 ArithmeticFunction.prodPrimeFactors_apply hn
lemma zhJ0 (s : BoundingSieve) (k : ℕ)
  (hdensity : ∀ p, p.Prime → p ∣ s.prodPrimes → s.nu p = (k : ℝ) / p)
  (d : ℕ) (hd : d ∣ s.prodPrimes) :
  s.nu d = (k : ℝ) ^ d.primeFactors.card / d := by
 have hprod : (∏ p ∈ d.primeFactors, (p : ℝ)) = d := by
  have h := congrArg (fun n : ℕ => (n : ℝ))
   (Nat.prod_primeFactors_of_squarefree (s.prodPrimes_squarefree.squarefree_of_dvd hd))
  simpa only [Nat.cast_prod] using h
 rw [← BoundingSieve.prod_primeFactors_nu hd]
 calc
  _ = ∏ p ∈ d.primeFactors, (k : ℝ) / p := by
   apply Finset.prod_congr rfl
   intro p hp
   exact hdensity p (Nat.prime_of_mem_primeFactors hp)
    ((Nat.dvd_of_mem_primeFactors hp).trans hd)
  _ = _ := by rw [Finset.prod_div_distrib, Finset.prod_const, hprod]
lemma zcw0 (s : BoundingSieve) (k : ℕ)
  (hdensity : ∀ p, p.Prime → p ∣ s.prodPrimes → s.nu p = (k : ℝ) / p)
  (d : ℕ) (hd : d ∣ s.prodPrimes) :
  s.selbergTerms d = zbl0 k d := by
 have hdne := (s.prodPrimes_squarefree.squarefree_of_dvd hd).ne_zero
 rw [BoundingSieve.selbergTerms_apply, zcc0 k d hdne,
  ← BoundingSieve.prod_primeFactors_nu hd, ← Finset.prod_mul_distrib]
 apply Finset.prod_congr rfl
 intro p hp
 have hpprime := Nat.prime_of_mem_primeFactors hp
 have hpP := (Nat.dvd_of_mem_primeFactors hp).trans hd
 have hpR : (0 : ℝ) < p := by exact_mod_cast hpprime.pos
 have hkp : (k : ℝ) < p := by
  have hlt := s.nu_lt_one_of_prime p hpprime hpP
  rw [hdensity p hpprime hpP] at hlt
  exact (div_lt_one hpR).mp hlt
 have hdiff : (p : ℝ) - k ≠ 0 := (sub_pos.mpr hkp).ne'
 rw [hdensity p hpprime hpP]
 field_simp
lemma zhK0 (s : BoundingSieve) (k : ℕ)
  (hdensity : ∀ p, p.Prime → p ∣ s.prodPrimes → s.nu p = (k : ℝ) / p)
  (y : ℕ → ℝ) :
  s.mainSum (BoundingSieve.lambdaSquared (zc0 s y)) =
   ∑ r ∈ s.prodPrimes.divisors, zbl0 k r * (y r) ^ 2 := by
 rw [zhI0]
 apply Finset.sum_congr rfl
 intro r hr
 rw [zcw0 s k hdensity r (Nat.dvd_of_mem_divisors hr)]
lemma zcV0 (s : BoundingSieve) (k : ℕ)
  (hdensity : ∀ p, p.Prime → p ∣ s.prodPrimes →
   s.nu p = ((k : ℝ) - 1) / ((p : ℝ) - 1))
  (d : ℕ) (hd : d ∣ s.prodPrimes) :
  s.selbergTerms d = zbd0 k d := by
 have hdne := (s.prodPrimes_squarefree.squarefree_of_dvd hd).ne_zero
 rw [BoundingSieve.selbergTerms_apply, zbd0,
  ArithmeticFunction.prodPrimeFactors_apply hdne,
  ← BoundingSieve.prod_primeFactors_nu hd, ← Finset.prod_mul_distrib]
 apply Finset.prod_congr rfl
 intro p hp
 have hpprime := Nat.prime_of_mem_primeFactors hp
 have hpP := (Nat.dvd_of_mem_primeFactors hp).trans hd
 have hpR : (1 : ℝ) < p := by exact_mod_cast hpprime.one_lt
 have hden : (0 : ℝ) < p - 1 := by linarith
 have hkp : (k : ℝ) < p := by
  have hlt := s.nu_lt_one_of_prime p hpprime hpP
  rw [hdensity p hpprime hpP] at hlt
  have := (div_lt_one hden).mp hlt
  linarith
 have hdiff : (p : ℝ) - k ≠ 0 := (sub_pos.mpr hkp).ne'
 rw [hdensity p hpprime hpP]
 have hid : 1 - ((k : ℝ) - 1) / ((p : ℝ) - 1) =
   ((p : ℝ) - k) / ((p : ℝ) - 1) := by
  field_simp
  ring
 rw [hid, inv_div]
 field_simp
end Erdos964
end
section
namespace Erdos964
open scoped BigOperators ArithmeticFunction.Moebius
lemma zcW0 (P r t : ℕ) (hP : P ≠ 0)
  (hrt : r ∣ t) (ht : t ∣ P) (F : ℕ → ℝ) :
  (∑ d ∈ P.divisors, if r ∣ d ∧ d ∣ t then F d else 0) =
   ∑ m ∈ (t / r).divisors, F (r * m) := by
 classical
 have ht0 : t ≠ 0 := ne_zero_of_dvd_ne_zero hP ht
 have hr0 : 0 < r := Nat.pos_of_ne_zero (ne_zero_of_dvd_ne_zero ht0 hrt)
 have hq0 : t / r ≠ 0 := (Nat.div_pos
  (Nat.le_of_dvd (Nat.pos_of_ne_zero ht0) hrt) hr0).ne'
 rw [← Finset.sum_filter]
 apply Finset.sum_bij (fun d _ => d / r)
 ·intro d hd
  obtain ⟨_, hrd, hdt⟩ := Finset.mem_filter.mp hd
  apply Nat.mem_divisors.mpr
  refine ⟨?_, hq0⟩
  rw [Nat.dvd_div_iff_mul_dvd hrt, Nat.mul_div_cancel' hrd]
  exact hdt
 ·intro d hd e he hde
  have hrd := (Finset.mem_filter.mp hd).2.1
  have hre := (Finset.mem_filter.mp he).2.1
  simpa only [Nat.mul_div_cancel' hrd, Nat.mul_div_cancel' hre] using
   congrArg (r * ·) hde
 ·intro m hm
  have hmt : r * m ∣ t := by
   rw [← Nat.mul_div_cancel' hrt]
   exact Nat.mul_dvd_mul_left r (Nat.dvd_of_mem_divisors hm)
  refine ⟨r * m, Finset.mem_filter.mpr
   ⟨Nat.mem_divisors.mpr ⟨hmt.trans ht, hP⟩, dvd_mul_right r m, hmt⟩, ?_⟩
  exact Nat.mul_div_cancel_left m hr0
 ·intro d hd
  rw [Nat.mul_div_cancel' (Finset.mem_filter.mp hd).2.1]
lemma zcx0 (m : ℕ) (hm : Squarefree m) :
  (Nat.totient m : ℝ) = ∏ p ∈ m.primeFactors, ((p : ℝ) - 1) := by
 rw [Nat.totient_eq_div_primeFactors_mul, Nat.prod_primeFactors_of_squarefree hm,
  Nat.div_self (Nat.pos_of_ne_zero hm.ne_zero), one_mul, Nat.cast_prod]
 apply Finset.prod_congr rfl
 intro p hp
 rw [Nat.cast_sub (Nat.prime_of_mem_primeFactors hp).one_le, Nat.cast_one]
lemma zhL0 (s t : BoundingSieve)
  (hs : ∀ p, p.Prime → p ∣ s.prodPrimes → s.nu p = (3 : ℝ) / p)
  (ht : ∀ p, p.Prime → p ∣ s.prodPrimes → t.nu p = (2 : ℝ) / ((p : ℝ) - 1))
  (m : ℕ) (hm : m ∣ s.prodPrimes) :
  s.selbergTerms m *
   (∑ d ∈ m.divisors, (μ d : ℝ) * (t.nu d / s.nu d)) =
    1 / Nat.totient m := by
 have hmsq := s.prodPrimes_squarefree.squarefree_of_dvd hm
 have hEuler := (t.nu_mult.pdiv s.nu_mult).prodPrimeFactors_one_sub_of_squarefree
  (t.nu.pdiv s.nu) hmsq
 simp only [ArithmeticFunction.pdiv_apply] at hEuler
 rw [← hEuler, zcw0 s 3 hs m hm,
  zcc0 3 m hmsq.ne_zero]
 rw [zcx0 m hmsq, ← Finset.prod_mul_distrib,
  one_div, ← Finset.prod_inv_distrib]
 apply Finset.prod_congr rfl
 intro p hp
 have hpprime := Nat.prime_of_mem_primeFactors hp
 have hpP := (Nat.dvd_of_mem_primeFactors hp).trans hm
 have hp3 : (3 : ℝ) < p := by
  have hlt := s.nu_lt_one_of_prime p hpprime hpP
  rw [hs p hpprime hpP] at hlt
  exact (div_lt_one (by exact_mod_cast hpprime.pos)).mp hlt
 rw [hs p hpprime hpP, ht p hpprime hpP]
 have hp0 : (p : ℝ) ≠ 0 := by positivity
 have hp1 : (p : ℝ) - 1 ≠ 0 := by linarith
 have hp3' : (p : ℝ) - 3 ≠ 0 := by linarith
 norm_num only [Nat.cast_ofNat]
 field_simp
 ring
lemma zhM0 (s t : BoundingSieve)
  (hP : t.prodPrimes = s.prodPrimes)
  (hs : ∀ p, p.Prime → p ∣ s.prodPrimes → s.nu p = (3 : ℝ) / p)
  (ht : ∀ p, p.Prime → p ∣ s.prodPrimes → t.nu p = (2 : ℝ) / ((p : ℝ) - 1))
  (r : ℕ) (hr : r ∣ s.prodPrimes) :
  s.selbergTerms r * (t.nu r / s.nu r) =
   t.selbergTerms r * ((r : ℝ) / Nat.totient r) := by
 have hrT : r ∣ t.prodPrimes := hP ▸ hr
 have hrsq := s.prodPrimes_squarefree.squarefree_of_dvd hr
 have ht' : ∀ p, p.Prime → p ∣ t.prodPrimes →
   t.nu p = ((3 : ℝ) - 1) / ((p : ℝ) - 1) := by
  intro p hp hpT
  norm_num only
  exact ht p hp (hP ▸ hpT)
 have hrprod : (r : ℝ) = ∏ p ∈ r.primeFactors, (p : ℝ) := by
  have h := congrArg (fun n : ℕ => (n : ℝ))
   (Nat.prod_primeFactors_of_squarefree hrsq).symm
  simpa only [Nat.cast_prod] using h
 rw [zcw0 s 3 hs r hr,
  zcV0 t 3 ht' r hrT,
  zcc0 3 r hrsq.ne_zero,
  zbd0, ArithmeticFunction.prodPrimeFactors_apply hrsq.ne_zero,
  ← BoundingSieve.prod_primeFactors_nu hr,
  ← BoundingSieve.prod_primeFactors_nu hrT,
  zcx0 r hrsq, hrprod,
  ← Finset.prod_div_distrib, ← Finset.prod_div_distrib,
  ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
 apply Finset.prod_congr rfl
 intro p hp
 have hpprime := Nat.prime_of_mem_primeFactors hp
 have hpP := (Nat.dvd_of_mem_primeFactors hp).trans hr
 rw [hs p hpprime hpP, ht p hpprime hpP]
 have hp0 : (p : ℝ) ≠ 0 := by exact_mod_cast hpprime.ne_zero
 norm_num only [Nat.cast_ofNat]
 field_simp
lemma zhN0 (s t : BoundingSieve)
  (hP : t.prodPrimes = s.prodPrimes)
  (hs : ∀ p, p.Prime → p ∣ s.prodPrimes → s.nu p = (3 : ℝ) / p)
  (ht : ∀ p, p.Prime → p ∣ s.prodPrimes → t.nu p = (2 : ℝ) / ((p : ℝ) - 1))
  (r u : ℕ) (hru : r ∣ u) (hu : u ∣ s.prodPrimes) :
  s.selbergTerms u *
   (∑ d ∈ s.prodPrimes.divisors,
    if r ∣ d ∧ d ∣ u then (μ d : ℝ) * (t.nu d / s.nu d) else 0) =
   (μ r : ℝ) * t.selbergTerms r * ((r : ℝ) / Nat.totient r) /
    Nat.totient (u / r) := by
 have husq := s.prodPrimes_squarefree.squarefree_of_dvd hu
 have hmul : r * (u / r) = u := Nat.mul_div_cancel' hru
 have hcop : r.Coprime (u / r) := by
  apply Nat.coprime_of_squarefree_mul
  rwa [hmul]
 have hq : u / r ∣ s.prodPrimes := (Nat.div_dvd_of_dvd hru).trans hu
 rw [zcW0 s.prodPrimes r u s.prodPrimes_squarefree.ne_zero hru hu]
 have hsum : (∑ m ∈ (u / r).divisors,
   (μ (r * m) : ℝ) * (t.nu (r * m) / s.nu (r * m))) =
   ((μ r : ℝ) * (t.nu r / s.nu r)) *
    ∑ m ∈ (u / r).divisors, (μ m : ℝ) * (t.nu m / s.nu m) := by
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro m hm
  have hcm := hcop.coprime_dvd_right (Nat.dvd_of_mem_divisors hm)
  have hmu := (ArithmeticFunction.isMultiplicative_moebius.intCast
   (R := ℝ)).map_mul_of_coprime hcm
  have hratio := (t.nu_mult.pdiv s.nu_mult).map_mul_of_coprime hcm
  simp only [ArithmeticFunction.pdiv_apply] at hratio
  change (μ (r * m) : ℝ) = (μ r : ℝ) * (μ m : ℝ) at hmu
  rw [hmu, hratio]
  ring
 have hgs : s.selbergTerms u = s.selbergTerms r * s.selbergTerms (u / r) :=
  (congrArg s.selbergTerms hmul).symm.trans
   (BoundingSieve.selbergTerms_isMultiplicative.map_mul_of_coprime hcop)
 rw [hsum, hgs]
 have heuler := zhL0 s t hs ht (u / r) hq
 have hfactor := zhM0 s t hP hs ht r (hru.trans hu)
 calc
  _ = (μ r : ℝ) * (s.selbergTerms r * (t.nu r / s.nu r)) *
    (s.selbergTerms (u / r) * ∑ m ∈ (u / r).divisors,
     (μ m : ℝ) * (t.nu m / s.nu m)) := by ring
  _ = _ := by rw [heuler, hfactor]; ring
noncomputable def zq0 (P : ℕ) (y : ℕ → ℝ) (r : ℕ) : ℝ :=
 ((r : ℝ) / Nat.totient r) *
  ∑ u ∈ P.divisors, if r ∣ u then y u / Nat.totient (u / r) else 0
lemma zhO0 (P : ℕ) (y : ℕ → ℝ) (r : ℕ)
  (hP : P ≠ 0) (hr : r ∣ P) :
  zq0 P y r = ((r : ℝ) / Nat.totient r) *
   ∑ m ∈ (P / r).divisors, y (r * m) / Nat.totient m := by
 have hrpos : 0 < r := Nat.pos_of_ne_zero (ne_zero_of_dvd_ne_zero hP hr)
 have h := zcW0 P r P hP hr (dvd_refl P)
  (fun u => y u / Nat.totient (u / r))
 simp only [Nat.mul_div_cancel_left _ hrpos] at h
 unfold zq0
 congr 1
 rw [← h]
 apply Finset.sum_congr rfl
 intro u hu
 simp only [Nat.dvd_of_mem_divisors hu, and_true]
lemma zhP0 (P : ℕ) (y : ℕ → ℝ) (r : ℕ)
  (hr : ¬ r ∣ P) : zq0 P y r = 0 := by
 unfold zq0
 have hzero : (∑ u ∈ P.divisors,
   if r ∣ u then y u / Nat.totient (u / r) else 0) = 0 := by
  apply Finset.sum_eq_zero
  intro u hu
  exact if_neg (fun hru => hr (hru.trans (Nat.dvd_of_mem_divisors hu)))
 rw [hzero, mul_zero]
lemma zcX0 (P R : ℕ) (y : ℕ → ℝ)
  (hy : ∀ u, R ≤ u → y u = 0) (r : ℕ) (hr : R ≤ r) :
  zq0 P y r = 0 := by
 unfold zq0
 have hzero : (∑ u ∈ P.divisors,
   if r ∣ u then y u / Nat.totient (u / r) else 0) = 0 := by
  apply Finset.sum_eq_zero
  intro u hu
  by_cases hru : r ∣ u
  ·rw [if_pos hru, hy u (hr.trans (Nat.le_of_dvd (Nat.pos_of_mem_divisors hu) hru)),
    zero_div]
  ·exact if_neg hru
 rw [hzero, mul_zero]
lemma zhQ0 (s t : BoundingSieve) (y : ℕ → ℝ) (r : ℕ) :
  (∑ d ∈ s.prodPrimes.divisors,
   if r ∣ d then t.nu d * zc0 s y d else 0) =
   ∑ u ∈ s.prodPrimes.divisors, (s.selbergTerms u * y u) *
    ∑ d ∈ s.prodPrimes.divisors,
     if r ∣ d ∧ d ∣ u then (μ d : ℝ) * (t.nu d / s.nu d) else 0 := by
 classical
 calc
  _ = ∑ d ∈ s.prodPrimes.divisors, ∑ u ∈ s.prodPrimes.divisors,
    (s.selbergTerms u * y u) *
     (if r ∣ d ∧ d ∣ u then (μ d : ℝ) * (t.nu d / s.nu d) else 0) := by
   apply Finset.sum_congr rfl
   intro d _
   by_cases hrd : r ∣ d
   ·simp only [if_pos hrd, zc0, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro u _
    by_cases hdu : d ∣ u
    ·simp only [hrd, hdu, and_self, ite_true]
     ring
    ·simp [hrd, hdu]
   ·simp [hrd]
  _ = _ := by rw [Finset.sum_comm]; simp_rw [Finset.mul_sum]
lemma zef0 (s t : BoundingSieve)
  (hP : t.prodPrimes = s.prodPrimes)
  (hs : ∀ p, p.Prime → p ∣ s.prodPrimes → s.nu p = (3 : ℝ) / p)
  (ht : ∀ p, p.Prime → p ∣ s.prodPrimes → t.nu p = (2 : ℝ) / ((p : ℝ) - 1))
  (y : ℕ → ℝ) (r : ℕ) :
  (∑ d ∈ s.prodPrimes.divisors,
   if r ∣ d then t.nu d * zc0 s y d else 0) =
   (μ r : ℝ) * t.selbergTerms r * zq0 s.prodPrimes y r := by
 rw [zhQ0, zq0]
 conv_rhs => simp only [Finset.mul_sum]
 apply Finset.sum_congr rfl
 intro u hu
 by_cases hru : r ∣ u
 ·rw [if_pos hru]
  have h := zhN0 s t hP hs ht r u hru
   (Nat.dvd_of_mem_divisors hu)
  calc
   _ = y u * (s.selbergTerms u * ∑ d ∈ s.prodPrimes.divisors,
     if r ∣ d ∧ d ∣ u then (μ d : ℝ) * (t.nu d / s.nu d) else 0) := by ring
   _ = _ := by rw [h]; ring
 ·have hzero : (∑ d ∈ s.prodPrimes.divisors,
    if r ∣ d ∧ d ∣ u then (μ d : ℝ) * (t.nu d / s.nu d) else 0) = 0 := by
   apply Finset.sum_eq_zero
   intro d _
   exact if_neg (fun h => hru (h.1.trans h.2))
  rw [hzero, if_neg hru]
  ring
lemma zhR0 (s t : BoundingSieve)
  (hP : t.prodPrimes = s.prodPrimes)
  (hs : ∀ p, p.Prime → p ∣ s.prodPrimes → s.nu p = (3 : ℝ) / p)
  (ht : ∀ p, p.Prime → p ∣ s.prodPrimes → t.nu p = (2 : ℝ) / ((p : ℝ) - 1))
  (y : ℕ → ℝ) :
  t.mainSum (BoundingSieve.lambdaSquared (zc0 s y)) =
   ∑ r ∈ s.prodPrimes.divisors,
    zbd0 3 r * (zq0 s.prodPrimes y r) ^ 2 := by
 rw [BoundingSieve.mainSum_lambdaSquared_eq_sum_mul_sum_sq, hP]
 apply Finset.sum_congr rfl
 intro r hr
 have hrP := Nat.dvd_of_mem_divisors hr
 have hsq := s.prodPrimes_squarefree.squarefree_of_dvd hrP
 have hmu : (μ r : ℝ) ^ 2 = 1 := by
  exact_mod_cast (BoundedGaps.Maynard.zcm0 r).mp hsq
 have hg : t.selbergTerms r ≠ 0 := (BoundingSieve.selbergTerms_pos (hP ▸ hrP)).ne'
 have ht' : ∀ p, p.Prime → p ∣ t.prodPrimes →
   t.nu p = ((3 : ℝ) - 1) / ((p : ℝ) - 1) := by
  intro p hp hpT
  norm_num only
  exact ht p hp (hP ▸ hpT)
 have hgt := zcV0 t 3 ht' r (hP ▸ hrP)
 rw [zef0 s t hP hs ht y r, mul_pow, mul_pow, hmu]
 rw [← hgt]
 field_simp
end Erdos964
end
section
namespace Erdos964
open scoped BigOperators
noncomputable def zbb0 (A B : Fin 3 → ℕ) (P : ℕ) (w : ℕ → ℝ) (n : ℕ) : ℝ :=
 (∑ d ∈ P.divisors.filter (fun d => d ∣ ∏ i, (A i * n + B i)), w d) ^ 2
lemma zhS0 (A B : Fin 3 → ℕ) (P : ℕ) (w : ℕ → ℝ) (n : ℕ) :
  0 ≤ zbb0 A B P w n := sq_nonneg _
lemma zeg0 (A B : Fin 3 → ℕ) (P : ℕ) (w : ℕ → ℝ) (n : ℕ) :
  zbb0 A B P w n = ∑ d ∈ P.divisors, ∑ e ∈ P.divisors,
   if Nat.lcm d e ∣ ∏ i, (A i * n + B i) then w d * w e else 0 := by
 unfold zbb0
 simp only [pow_two, Finset.sum_mul, Finset.mul_sum, Finset.sum_filter]
 apply Finset.sum_congr rfl
 intro d _
 by_cases hd : d ∣ ∏ i, (A i * n + B i)
 ·simp only [if_pos hd]
  apply Finset.sum_congr rfl
  intro e _
  by_cases he : e ∣ ∏ i, (A i * n + B i)
  ·simp only [Nat.lcm_dvd_iff, hd, he, and_self, ite_true]
   ring
  ·simp only [Nat.lcm_dvd_iff, hd, he, and_false, ite_false, zero_mul]
 ·simp [Nat.lcm_dvd_iff, hd]
lemma zhT0 (A B : Fin 3 → ℕ) (P N : ℕ) (w : ℕ → ℝ) :
  (∑ n ∈ Finset.Ico N (2 * N), zbb0 A B P w n) =
   ∑ d ∈ P.divisors, ∑ e ∈ P.divisors,
    (zbs0 A B N (Nat.lcm d e) : ℝ) * (w d * w e) := by
 simp_rw [zeg0]
 rw [Finset.sum_comm]
 apply Finset.sum_congr rfl
 intro d _
 rw [Finset.sum_comm]
 apply Finset.sum_congr rfl
 intro e _
 simp only [zbs0, ← Finset.sum_filter,
  Finset.sum_const, nsmul_eq_mul]
lemma zcY0 (s : BoundingSieve) (w : ℕ → ℝ) :
  s.mainSum (BoundingSieve.lambdaSquared w) =
   ∑ d ∈ s.prodPrimes.divisors, ∑ e ∈ s.prodPrimes.divisors,
    s.nu (Nat.lcm d e) * (w d * w e) := by
 rw [BoundingSieve.mainSum_lambdaSquared_eq_sum_sum_mul]
 apply Finset.sum_congr rfl
 intro d hd
 apply Finset.sum_congr rfl
 intro e he
 have hnonzero : s.nu (Nat.gcd d e) ≠ 0 :=
  BoundingSieve.nu_ne_zero ((Nat.gcd_dvd_left d e).trans (Nat.dvd_of_mem_divisors hd))
 rw [s.nu_mult.map_lcm hnonzero]
 ring
lemma zhU0 (A B : Fin 3 → ℕ) (v N : ℕ)
  (s : BoundingSieve) (hsM : s.prodPrimes.Coprime (zb0 A B))
  (hdensity : ∀ p, p.Prime → p ∣ s.prodPrimes → s.nu p = (3 : ℝ) / p)
  (w : ℕ → ℝ) :
  |(∑ n ∈ Finset.Ico N (2 * N),
    zbb0 (fun i => A i * zb0 A B)
     (fun i => A i * v + B i) s.prodPrimes w n) -
    (N : ℝ) * s.mainSum (BoundingSieve.lambdaSquared w)| ≤
   ∑ d ∈ s.prodPrimes.divisors, ∑ e ∈ s.prodPrimes.divisors,
    (3 : ℝ) ^ (Nat.lcm d e).primeFactors.card * |w d * w e| := by
 have hpair (d : ℕ) (hd : d ∈ s.prodPrimes.divisors)
   (e : ℕ) (he : e ∈ s.prodPrimes.divisors) :
   |(zbs0 (fun i => A i * zb0 A B)
     (fun i => A i * v + B i) N (Nat.lcm d e) : ℝ) -
     (N : ℝ) * s.nu (Nat.lcm d e)| ≤ (3 : ℝ) ^ (Nat.lcm d e).primeFactors.card := by
  have hdiv : Nat.lcm d e ∣ s.prodPrimes :=
   Nat.lcm_dvd (Nat.dvd_of_mem_divisors hd) (Nat.dvd_of_mem_divisors he)
  have hcount := zgC0 A B v N (Nat.lcm d e)
   (s.prodPrimes_squarefree.squarefree_of_dvd hdiv) (hsM.coprime_dvd_left hdiv)
  rw [zhJ0 s 3 hdensity _ hdiv]
  norm_num only [Nat.cast_ofNat]
  have hid : (N : ℝ) * ((3 : ℝ) ^ (Nat.lcm d e).primeFactors.card / (Nat.lcm d e : ℝ)) =
    (N : ℝ) / (Nat.lcm d e : ℝ) * (3 : ℝ) ^ (Nat.lcm d e).primeFactors.card := by ring
  rw [hid]
  exact hcount
 rw [zhT0, zcY0, Finset.mul_sum,
  ← Finset.sum_sub_distrib]
 simp_rw [Finset.mul_sum, ← Finset.sum_sub_distrib, ← mul_assoc (N : ℝ), ← sub_mul]
 apply (Finset.abs_sum_le_sum_abs _ _).trans
 apply Finset.sum_le_sum
 intro d hd
 apply (Finset.abs_sum_le_sum_abs _ _).trans
 apply Finset.sum_le_sum
 intro e he
 rw [abs_mul]
 exact mul_le_mul_of_nonneg_right (hpair d hd e he) (abs_nonneg _)
lemma zhV0 (A B : Fin 3 → ℕ) (v N : ℕ)
  (s : BoundingSieve) (hsM : s.prodPrimes.Coprime (zb0 A B))
  (hdensity : ∀ p, p.Prime → p ∣ s.prodPrimes → s.nu p = (3 : ℝ) / p)
  (y : ℕ → ℝ) :
  |(∑ n ∈ Finset.Ico N (2 * N),
    zbb0 (fun i => A i * zb0 A B)
     (fun i => A i * v + B i) s.prodPrimes (zc0 s y) n) -
    (N : ℝ) * ∑ r ∈ s.prodPrimes.divisors, zbl0 3 r * (y r) ^ 2| ≤
   ∑ d ∈ s.prodPrimes.divisors, ∑ e ∈ s.prodPrimes.divisors,
    (3 : ℝ) ^ (Nat.lcm d e).primeFactors.card *
     |zc0 s y d * zc0 s y e| := by
 have h := zhU0 A B v N s hsM hdensity (zc0 s y)
 rw [zhK0 s 3 hdensity y] at h
 exact h
end Erdos964
end
section
namespace Erdos964
open scoped BigOperators ArithmeticFunction.Moebius
lemma zcd0 (P p : ℕ) (hP : Squarefree P)
  (hp : p.Prime) (hpP : p ∣ P) (F : ℕ → ℝ) :
  (∑ d ∈ P.divisors, F d) = ∑ d ∈ (P / p).divisors, (F d + F (p * d)) := by
 classical
 have hmul : p * (P / p) = P := Nat.mul_div_cancel' hpP
 have hcop : p.Coprime (P / p) := by
  apply Nat.coprime_of_squarefree_mul
  rwa [hmul]
 have hdiv : P.divisors = (p.divisors ×ˢ (P / p).divisors).image (fun x => x.1 * x.2) := by
  rw [← Finset.mul_def, ← Nat.divisors_mul, hmul]
 rw [hdiv, Finset.sum_image hcop.mul_injOn_divisors, Finset.sum_product,
  hp.divisors, Finset.sum_pair (Ne.symm hp.ne_one)]
 simp only [one_mul, Finset.sum_add_distrib]
def zcZ0 (s : BoundingSieve) (p : ℕ) (hpP : p ∣ s.prodPrimes) : BoundingSieve :=
 {s with
  prodPrimes := s.prodPrimes / p
  prodPrimes_squarefree := s.prodPrimes_squarefree.squarefree_of_dvd (Nat.div_dvd_of_dvd hpP)
  nu_pos_of_prime := fun q hq hqP => s.nu_pos_of_prime q hq
   (hqP.trans (Nat.div_dvd_of_dvd hpP))
  nu_lt_one_of_prime := fun q hq hqP => s.nu_lt_one_of_prime q hq
   (hqP.trans (Nat.div_dvd_of_dvd hpP)) }
lemma zeh0 (P p d : ℕ) (hP : Squarefree P)
  (hp : p.Prime) (hpP : p ∣ P) (hd : d ∣ P) :
  d ∣ P / p ↔ ¬ p ∣ d := by
 have hmul : p * (P / p) = P := Nat.mul_div_cancel' hpP
 have hcop : p.Coprime (P / p) := by
  apply Nat.coprime_of_squarefree_mul
  rwa [hmul]
 constructor
 ·intro hdq hpd
  exact (hp.coprime_iff_not_dvd.mp hcop) (hpd.trans hdq)
 ·intro hpd
  have hcp := hp.coprime_iff_not_dvd.mpr hpd
  apply hcp.symm.dvd_of_dvd_mul_left
  rwa [hmul]
noncomputable def zK0 (s : BoundingSieve) (p : ℕ)
  (w : ℕ → ℝ) : ℝ :=
 ∑ d ∈ s.prodPrimes.divisors, ∑ e ∈ s.prodPrimes.divisors,
  s.nu (Nat.lcm (d / Nat.gcd d p) (e / Nat.gcd e p)) * (w d * w e)
lemma lcm_strip_gcd (d e p : ℕ) (hp : 0 < p) :
  Nat.lcm (d / Nat.gcd d p) (e / Nat.gcd e p) = Nat.lcm (Nat.lcm d e) p / p := by
 have hstrip (n : ℕ) : p * (n / Nat.gcd n p) = Nat.lcm n p := by
  rw [← Nat.mul_div_assoc p (Nat.gcd_dvd_left n p), Nat.mul_comm p n,
   Nat.lcm_eq_mul_div]
 have hmul : p * Nat.lcm (d / Nat.gcd d p) (e / Nat.gcd e p) =
   Nat.lcm (Nat.lcm d e) p := by
  rw [← Nat.lcm_mul_left, hstrip d, hstrip e, Nat.lcm_assoc,
   Nat.lcm_lcm_self_right_right, Nat.lcm_comm p e, ← Nat.lcm_assoc]
 rw [← hmul, Nat.mul_div_cancel_left _ hp]
lemma zhW0 (s : BoundingSieve) (p : ℕ)
  (hp : 0 < p) (w : ℕ → ℝ) :
  zK0 s p w =
   ∑ d ∈ s.prodPrimes.divisors, ∑ e ∈ s.prodPrimes.divisors,
    s.nu (Nat.lcm (Nat.lcm d e) p / p) * (w d * w e) := by
 unfold zK0
 simp_rw [lcm_strip_gcd _ _ p hp]
lemma zhX0 (s : BoundingSieve) (p : ℕ)
  (hp : p.Prime) (hpP : ¬ p ∣ s.prodPrimes) (w : ℕ → ℝ) :
  zK0 s p w = s.mainSum (BoundingSieve.lambdaSquared w) := by
 rw [zK0, zcY0]
 apply Finset.sum_congr rfl
 intro d hd
 apply Finset.sum_congr rfl
 intro e he
 have hdcp := (hp.coprime_iff_not_dvd.mpr
  (fun h => hpP (h.trans (Nat.dvd_of_mem_divisors hd)))).symm
 have hecp := (hp.coprime_iff_not_dvd.mpr
  (fun h => hpP (h.trans (Nat.dvd_of_mem_divisors he)))).symm
 rw [hdcp.gcd_eq_one, hecp.gcd_eq_one, Nat.div_one, Nat.div_one]
lemma zhY0 (P p : ℕ) (hP : Squarefree P)
  (hp : p.Prime) (hpP : p ∣ P) :
  (P / p).divisors = P.divisors.filter (fun r => ¬ p ∣ r) := by
 ext r
 have hQ0 := (hP.squarefree_of_dvd (Nat.div_dvd_of_dvd hpP)).ne_zero
 simp only [Nat.mem_divisors, hQ0, hP.ne_zero, ne_eq, not_false_eq_true,
  and_true, Finset.mem_filter]
 constructor
 ·intro hr
  have hrP := hr.trans (Nat.div_dvd_of_dvd hpP)
  exact ⟨hrP, (zeh0 P p r hP hp hpP hrP).mp hr⟩
 ·rintro ⟨hrP, hnot⟩
  exact (zeh0 P p r hP hp hpP hrP).mpr hnot
lemma zhZ0 (s : BoundingSieve) (p : ℕ)
  (hp : p.Prime) (hpP : p ∣ s.prodPrimes) (w : ℕ → ℝ) :
  zK0 s p w =
   (zcZ0 s p hpP).mainSum
    (BoundingSieve.lambdaSquared (fun d => w d + w (p * d))) := by
 have hmul : p * (s.prodPrimes / p) = s.prodPrimes := Nat.mul_div_cancel' hpP
 have hcop : p.Coprime (s.prodPrimes / p) := by
  apply Nat.coprime_of_squarefree_mul
  rw [hmul]
  exact s.prodPrimes_squarefree
 have hremove (d : ℕ) (hd : d ∈ (s.prodPrimes / p).divisors) : d / Nat.gcd d p = d := by
  rw [(hcop.coprime_dvd_right (Nat.dvd_of_mem_divisors hd)).symm.gcd_eq_one, Nat.div_one]
 have hremove_mul (d : ℕ) : (p * d) / Nat.gcd (p * d) p = d := by
  rw [Nat.gcd_eq_right (dvd_mul_right p d), Nat.mul_div_cancel_left d hp.pos]
 rw [zK0, zcY0,
  zcd0 s.prodPrimes p s.prodPrimes_squarefree hp hpP]
 change (∑ d ∈ (s.prodPrimes / p).divisors,
   ((∑ e ∈ s.prodPrimes.divisors,
    s.nu (Nat.lcm (d / Nat.gcd d p) (e / Nat.gcd e p)) * (w d * w e)) +
    (∑ e ∈ s.prodPrimes.divisors,
    s.nu (Nat.lcm ((p * d) / Nat.gcd (p * d) p) (e / Nat.gcd e p)) *
     (w (p * d) * w e)))) =
  ∑ d ∈ (s.prodPrimes / p).divisors, ∑ e ∈ (s.prodPrimes / p).divisors,
   s.nu (Nat.lcm d e) * ((w d + w (p * d)) * (w e + w (p * e)))
 apply Finset.sum_congr rfl
 intro d hd
 rw [hremove d hd, hremove_mul d,
  zcd0 s.prodPrimes p s.prodPrimes_squarefree hp hpP,
  zcd0 s.prodPrimes p s.prodPrimes_squarefree hp hpP,
  ← Finset.sum_add_distrib]
 apply Finset.sum_congr rfl
 intro e he
 rw [hremove e he, hremove_mul e]
 ring
lemma zia0 (s : BoundingSieve) (w : ℕ → ℝ)
  (p : ℕ) (hp : p.Prime) (hpP : p ∣ s.prodPrimes) (r : ℕ)
  (hr : r ∣ s.prodPrimes / p) :
  (∑ d ∈ (s.prodPrimes / p).divisors,
   if r ∣ d then s.nu d * (w d + w (p * d)) else 0) =
   (∑ d ∈ s.prodPrimes.divisors, if r ∣ d then s.nu d * w d else 0) +
   (1 / s.nu p - 1) *
    ∑ d ∈ s.prodPrimes.divisors, if p * r ∣ d then s.nu d * w d else 0 := by
 classical
 have hmul : p * (s.prodPrimes / p) = s.prodPrimes := Nat.mul_div_cancel' hpP
 have hcop : p.Coprime (s.prodPrimes / p) := by
  apply Nat.coprime_of_squarefree_mul
  rw [hmul]
  exact s.prodPrimes_squarefree
 have hpr := (hcop.coprime_dvd_right hr).symm
 have hB : (∑ d ∈ s.prodPrimes.divisors, if r ∣ d then s.nu d * w d else 0) =
   ∑ d ∈ (s.prodPrimes / p).divisors,
    if r ∣ d then s.nu d * w d + s.nu p * s.nu d * w (p * d) else 0 := by
  rw [zcd0 s.prodPrimes p s.prodPrimes_squarefree hp hpP]
  apply Finset.sum_congr rfl
  intro d hd
  have hpd := hcop.coprime_dvd_right (Nat.dvd_of_mem_divisors hd)
  simp only [hpr.dvd_mul_left, s.nu_mult.map_mul_of_coprime hpd]
  by_cases hrd : r ∣ d <;> simp [hrd]
 have hC : (∑ d ∈ s.prodPrimes.divisors, if p * r ∣ d then s.nu d * w d else 0) =
   ∑ d ∈ (s.prodPrimes / p).divisors,
    if r ∣ d then s.nu p * s.nu d * w (p * d) else 0 := by
  rw [zcd0 s.prodPrimes p s.prodPrimes_squarefree hp hpP]
  apply Finset.sum_congr rfl
  intro d hd
  have hpd := hcop.coprime_dvd_right (Nat.dvd_of_mem_divisors hd)
  have hnot : ¬ p * r ∣ d := fun h => (hp.coprime_iff_not_dvd.mp hpd)
   ((dvd_mul_right p r).trans h)
  simp only [if_neg hnot, zero_add, Nat.mul_dvd_mul_iff_left hp.pos,
   s.nu_mult.map_mul_of_coprime hpd]
 rw [hB, hC, Finset.mul_sum, ← Finset.sum_add_distrib]
 apply Finset.sum_congr rfl
 intro d _
 by_cases hrd : r ∣ d
 ·rw [if_pos hrd, if_pos hrd, if_pos hrd]
  have hnu := BoundingSieve.nu_ne_zero (s := s) hpP
  field_simp
  ring
 ·simp [hrd]
lemma zib0 (s : BoundingSieve) (w z : ℕ → ℝ)
  (hforward : ∀ r, r ∣ s.prodPrimes →
   (∑ d ∈ s.prodPrimes.divisors, if r ∣ d then s.nu d * w d else 0) =
    (μ r : ℝ) * s.selbergTerms r * z r)
  (p : ℕ) (hp : p.Prime) (hpP : p ∣ s.prodPrimes) (r : ℕ)
  (hr : r ∣ s.prodPrimes / p) :
  (∑ d ∈ (s.prodPrimes / p).divisors,
   if r ∣ d then s.nu d * (w d + w (p * d)) else 0) =
   (μ r : ℝ) * s.selbergTerms r * (z r - z (p * r)) := by
 have hmul : p * (s.prodPrimes / p) = s.prodPrimes := Nat.mul_div_cancel' hpP
 have hcop : p.Coprime r := by
  have hcopQ : p.Coprime (s.prodPrimes / p) := by
   apply Nat.coprime_of_squarefree_mul
   rw [hmul]
   exact s.prodPrimes_squarefree
  exact hcopQ.coprime_dvd_right hr
 have hprP : p * r ∣ s.prodPrimes := by
  rw [← hmul]
  exact Nat.mul_dvd_mul_left p hr
 have hrP := hr.trans (Nat.div_dvd_of_dvd hpP)
 rw [zia0 s w p hp hpP r hr,
  hforward r hrP, hforward (p * r) hprP]
 have hmu : (μ (p * r) : ℝ) = -(μ r : ℝ) := by
  rw [ArithmeticFunction.isMultiplicative_moebius.map_mul_of_coprime hcop,
   ArithmeticFunction.moebius_apply_prime hp]
  push_cast
  ring
 have hg : (1 / s.nu p - 1) * s.selbergTerms p = 1 := by
  rw [BoundingSieve.selbergTerms_apply, hp.primeFactors, Finset.prod_singleton]
  have hnu := BoundingSieve.nu_ne_zero (s := s) hpP
  have hdiff : 1 - s.nu p ≠ 0 := (sub_pos.mpr (s.nu_lt_one_of_prime p hp hpP)).ne'
  field_simp
 rw [hmu, BoundingSieve.selbergTerms_isMultiplicative.map_mul_of_coprime hcop]
 calc
  _ = (μ r : ℝ) * s.selbergTerms r * z r -
    ((1 / s.nu p - 1) * s.selbergTerms p) *
     (μ r : ℝ) * s.selbergTerms r * z (p * r) := by ring
  _ = _ := by rw [hg]; ring
lemma zic0 (s : BoundingSieve) (w z : ℕ → ℝ)
  (hforward : ∀ r, r ∣ s.prodPrimes →
   (∑ d ∈ s.prodPrimes.divisors, if r ∣ d then s.nu d * w d else 0) =
    (μ r : ℝ) * s.selbergTerms r * z r)
  (p : ℕ) (hp : p.Prime) (hpP : p ∣ s.prodPrimes) :
  (zcZ0 s p hpP).mainSum
   (BoundingSieve.lambdaSquared (fun d => w d + w (p * d))) =
   ∑ r ∈ (s.prodPrimes / p).divisors,
    s.selbergTerms r * (z r - z (p * r)) ^ 2 := by
 rw [BoundingSieve.mainSum_lambdaSquared_eq_sum_mul_sum_sq]
 change (∑ r ∈ (s.prodPrimes / p).divisors, (s.selbergTerms r)⁻¹ *
  (∑ d ∈ (s.prodPrimes / p).divisors,
   if r ∣ d then s.nu d * (w d + w (p * d)) else 0) ^ 2) = _
 apply Finset.sum_congr rfl
 intro r hr
 have hrQ := Nat.dvd_of_mem_divisors hr
 have hrP := hrQ.trans (Nat.div_dvd_of_dvd hpP)
 have hsq := s.prodPrimes_squarefree.squarefree_of_dvd hrP
 have hmu : (μ r : ℝ) ^ 2 = 1 := by
  exact_mod_cast (BoundedGaps.Maynard.zcm0 r).mp hsq
 have hg := (BoundingSieve.selbergTerms_pos (s := s) hrP).ne'
 rw [zib0 s w z hforward p hp hpP r hrQ,
  mul_pow, mul_pow, hmu]
 field_simp
lemma zid0 (s t : BoundingSieve)
  (hP : t.prodPrimes = s.prodPrimes)
  (hs : ∀ p, p.Prime → p ∣ s.prodPrimes → s.nu p = (3 : ℝ) / p)
  (ht : ∀ p, p.Prime → p ∣ s.prodPrimes → t.nu p = (2 : ℝ) / ((p : ℝ) - 1))
  (y : ℕ → ℝ) (p : ℕ) (hp : p.Prime) (hpP : p ∣ t.prodPrimes) :
  (zcZ0 t p hpP).mainSum
   (BoundingSieve.lambdaSquared (fun d =>
    zc0 s y d + zc0 s y (p * d))) =
   ∑ r ∈ (s.prodPrimes / p).divisors, zbd0 3 r *
    (zq0 s.prodPrimes y r -
     zq0 s.prodPrimes y (p * r)) ^ 2 := by
 have hforward : ∀ r, r ∣ t.prodPrimes →
   (∑ d ∈ t.prodPrimes.divisors,
    if r ∣ d then t.nu d * zc0 s y d else 0) =
    (μ r : ℝ) * t.selbergTerms r * zq0 s.prodPrimes y r := by
  intro r _
  rw [hP]
  exact zef0 s t hP hs ht y r
 rw [zic0 t (zc0 s y)
  (zq0 s.prodPrimes y) hforward p hp hpP, hP]
 apply Finset.sum_congr rfl
 intro r hr
 have hrT : r ∣ t.prodPrimes := by
  rw [hP]
  exact (Nat.dvd_of_mem_divisors hr).trans (Nat.div_dvd_of_dvd (hP ▸ hpP))
 have ht' : ∀ q, q.Prime → q ∣ t.prodPrimes →
   t.nu q = ((3 : ℝ) - 1) / ((q : ℝ) - 1) := by
  intro q hq hqT
  norm_num only
  exact ht q hq (hP ▸ hqT)
 rw [zcV0 t 3 ht' r hrT]
lemma zie0 (s t : BoundingSieve)
  (hP : t.prodPrimes = s.prodPrimes)
  (hs : ∀ p, p.Prime → p ∣ s.prodPrimes → s.nu p = (3 : ℝ) / p)
  (ht : ∀ p, p.Prime → p ∣ s.prodPrimes → t.nu p = (2 : ℝ) / ((p : ℝ) - 1))
  (y : ℕ → ℝ) (p : ℕ) (hp : p.Prime) (hpP : p ∣ t.prodPrimes) :
  zK0 t p (zc0 s y) =
   ∑ r ∈ (s.prodPrimes / p).divisors, zbd0 3 r *
    (zq0 s.prodPrimes y r -
     zq0 s.prodPrimes y (p * r)) ^ 2 := by
 rw [zhZ0 t p hp hpP]
 exact zid0 s t hP hs ht y p hp hpP
lemma zif0 (s t : BoundingSieve)
  (hP : t.prodPrimes = s.prodPrimes)
  (hs : ∀ p, p.Prime → p ∣ s.prodPrimes → s.nu p = (3 : ℝ) / p)
  (ht : ∀ p, p.Prime → p ∣ s.prodPrimes → t.nu p = (2 : ℝ) / ((p : ℝ) - 1))
  (y : ℕ → ℝ) (p : ℕ) (hp : p.Prime) :
  zK0 t p (zc0 s y) =
   ∑ r ∈ s.prodPrimes.divisors, if p ∣ r then 0 else zbd0 3 r *
    (zq0 s.prodPrimes y r -
     zq0 s.prodPrimes y (p * r)) ^ 2 := by
 by_cases hpP : p ∣ t.prodPrimes
 ·rw [zie0 s t hP hs ht y p hp hpP,
   zhY0 s.prodPrimes p s.prodPrimes_squarefree hp (hP ▸ hpP),
   Finset.sum_filter]
  simp only [ite_not]
 ·rw [zhX0 t p hp hpP,
   zhR0 s t hP hs ht y]
  apply Finset.sum_congr rfl
  intro r hr
  have hnotS : ¬ p ∣ s.prodPrimes := by simpa only [hP] using hpP
  have hnotr : ¬ p ∣ r := fun h => hnotS (h.trans (Nat.dvd_of_mem_divisors hr))
  have hnotpr : ¬ p * r ∣ s.prodPrimes := fun h => hnotS ((dvd_mul_right p r).trans h)
  rw [if_neg hnotr, zhP0 _ y _ hnotpr, sub_zero]
end Erdos964
end
section
namespace Erdos964
open scoped BigOperators
lemma zig0 (d p r : ℕ)
  (hd : Squarefree d) (hr : r.Prime)
  (hpd : p ∣ d) (hrd : ¬ r ∣ d) : (d / p).Coprime (p * r) := by
 have hmul : p * (d / p) = d := Nat.mul_div_cancel' hpd
 have hpcop : p.Coprime (d / p) := by
  apply Nat.coprime_of_squarefree_mul
  rwa [hmul]
 have hrcop : r.Coprime (d / p) := hr.coprime_iff_not_dvd.mpr
  (fun h => hrd (h.trans (Nat.div_dvd_of_dvd hpd)))
 exact hpcop.symm.mul_right hrcop.symm
lemma zih0 (A B : Fin 3 → ℕ) (j : Fin 3)
  (n d p r : ℕ) (hd : Squarefree d) (hp : p.Prime) (hr : r.Prime)
  (hrd : ¬ r ∣ d) (hvalue : A j * n + B j = p * r) :
  d ∣ ∏ i, (A i * n + B i) ↔
   d / Nat.gcd d p ∣ ∏ i, (A i * n + B i) ∧
    (d / Nat.gcd d p).Coprime (A j * n + B j) := by
 by_cases hpd : p ∣ d
 ·rw [Nat.gcd_eq_right hpd]
  have hcop := zig0 d p r hd hr hpd hrd
  rw [← hvalue] at hcop
  rw [and_iff_left hcop]
  have hmul : p * (d / p) = d := Nat.mul_div_cancel' hpd
  have hpcop : p.Coprime (d / p) := by
   apply Nat.coprime_of_squarefree_mul
   rwa [hmul]
  constructor
  ·exact fun h => (Nat.div_dvd_of_dvd hpd).trans h
  ·intro hquot
   have hpvalue : p ∣ A j * n + B j := by rw [hvalue]; exact dvd_mul_right p r
   have hpprod : p ∣ ∏ i, (A i * n + B i) :=
    hpvalue.trans (Finset.dvd_prod_of_mem _ (Finset.mem_univ j))
   have h := hpcop.mul_dvd_of_dvd_of_dvd hpprod hquot
   rwa [hmul] at h
 ·have hpcop := (hp.coprime_iff_not_dvd.mpr hpd).symm
  have hrcop := (hr.coprime_iff_not_dvd.mpr hrd).symm
  have hcop : d.Coprime (A j * n + B j) := by
   rw [hvalue]
   exact hpcop.mul_right hrcop
  rw [hpcop.gcd_eq_one, Nat.div_one, and_iff_left hcop]
end Erdos964
end
section
namespace Erdos964
open scoped BigOperators
def zbE0 (A B : Fin 3 → ℕ) (N u : ℕ) : Finset ℕ :=
 (Finset.Ico N (2 * N)).filter (fun n => u ∣ ∏ i, (A i * n + B i))
def zT0 (A B : Fin 3 → ℕ) (j : Fin 3)
  (N u : ℕ) (S : Finset ℕ) : ℕ :=
 ((zbE0 A B N u).filter (fun n => A j * n + B j ∈ S)).card
lemma zda0 (A B : Fin 3 → ℕ) (j : Fin 3)
  (N u : ℕ) (S : Finset ℕ) :
  zT0 A B j N u S =
   ∑ m ∈ S, ((zbE0 A B N u).filter
    (fun n => A j * n + B j = m)).card := by
 exact (Finset.sum_card_fiberwise_eq_card_filter
  (zbE0 A B N u) S (fun n => A j * n + B j)).symm
lemma zii0 (A B : Fin 3 → ℕ) (j : Fin 3)
  (N u p : ℕ) (hp : 0 < p) (T : Finset ℕ) :
  zT0 A B j N u (T.image (fun r => p * r)) =
   ∑ r ∈ T, ((zbE0 A B N u).filter
    (fun n => A j * n + B j = p * r)).card := by
 rw [zda0, Finset.sum_image]
 intro r _ s _ hrs
 exact Nat.eq_of_mul_eq_mul_left hp hrs
lemma zij0 (A B : Fin 3 → ℕ) (j : Fin 3)
  (N u : ℕ) (S : Finset ℕ) :
  zT0 A B j N u (S.filter (fun m => m.Coprime u)) =
   zS0 A B j N u S := by
 unfold zT0 zbE0 zS0
 congr 1
 ext n
 simp only [Finset.mem_filter, Nat.coprime_comm]
 tauto
lemma zik0 (A B : Fin 3 → ℕ) (j : Fin 3)
  (N u p : ℕ) (hu : Squarefree u) (hp : p.Prime) (hpu : p ∣ u)
  (T : Finset ℕ) (hT : ∀ r ∈ T, r.Prime ∧ ¬ r ∣ u) :
  zT0 A B j N u (T.image (fun r => p * r)) =
   zS0 A B j N (u / p) (T.image (fun r => p * r)) := by
 unfold zT0 zbE0 zS0
 congr 1
 ext n
 simp only [Finset.mem_filter]
 by_cases hn : A j * n + B j ∈ T.image (fun r => p * r)
 ·obtain ⟨r, hr, hvalue⟩ := Finset.mem_image.mp hn
  have hdiv := zih0 A B j n u p r
   hu hp (hT r hr).1 (hT r hr).2 hvalue.symm
  rw [Nat.gcd_eq_right hpu] at hdiv
  simp only [hn, and_true, hdiv]
 ·simp only [hn, and_false]
lemma zil0 (A B : Fin 3 → ℕ) (j : Fin 3)
  (N u x y : ℕ) (hu : Squarefree u) (P Q : Finset ℕ)
  (hP : ∀ p ∈ P, p.Prime) (hQ : ∀ r ∈ Q, r.Prime)
  (hsep : ∀ p ∈ P, ∀ r ∈ Q, p < r) (hQu : ∀ r ∈ Q, ¬ r ∣ u) :
  zT0 A B j N u (zW0 P Q x y) =
   zS0 A B j N u (zW0 P Q x y) +
   ∑ p ∈ P.filter (fun p => p ∣ u), zS0 A B j N (u / p)
    ((primeSlice Q p x y).image (fun r => p * r)) := by
 rw [zda0,
  zho0 P Q x y u _ hP hQ hsep hQu,
  ← zda0, zij0]
 congr 1
 apply Finset.sum_congr rfl
 intro p hp
 have hp' := Finset.mem_filter.mp hp
 rw [← zii0 A B j N u p (hP p hp'.1).pos]
 apply zik0 A B j N u p hu (hP p hp'.1) hp'.2
 intro r hr
 have hrQ := (Finset.mem_filter.mp hr).1
 exact ⟨hQ r hrQ, hQu r hrQ⟩
end Erdos964
end
section
namespace Erdos964
open scoped BigOperators
open BoundedGaps.Maynard
noncomputable def zbe0 (A B : Fin 3 → ℕ) (j : Fin 3)
  (P Q : Finset ℕ) (x y u : ℕ) : ℝ :=
 (zp0 A B j u).card *
  ((∑ p ∈ P.filter (fun p => ¬ p ∣ u), ((primeSlice Q p x y).card : ℝ)) /
   (A j * u).totient) +
 ∑ p ∈ P.filter (fun p => p ∣ u),
  ((zp0 A B j (u / p)).card : ℝ) *
   ((primeSlice Q p x y).card / (A j * (u / p)).totient)
lemma zim0 (r q L : ℕ) (hr : r.Prime)
  (hq : 0 < q) (hqL : q ≤ L) (hLr : L < r) : r.Coprime q := by
 apply hr.coprime_iff_not_dvd.mpr
 intro hrq
 exact (not_le_of_gt hLr) ((Nat.le_of_dvd hq hrq).trans hqL)
lemma zin0 (P : Finset ℕ) (a u : ℕ)
  (hP : ∀ p ∈ P, p.Prime) (hPa : ∀ p ∈ P, p.Coprime a) :
  P.filter (fun p => ¬ p ∣ a * u) = P.filter (fun p => ¬ p ∣ u) := by
 apply Finset.filter_congr
 intro p hp
 rw [(hP p hp).dvd_mul]
 have hpa := (hP p hp).coprime_iff_not_dvd.mp (hPa p hp)
 simp only [hpa, false_or]
lemma zio0 (A B : Fin 3 → ℕ) (j : Fin 3)
  (N u L x y : ℕ) (hA : 0 < A j) (hBA : (B j).Coprime (A j))
  (hu : Squarefree u) (hmod : A j * u ≤ L)
  (hx : x ∈ Finset.Icc 1 (L ^ 2)) (hy : y ∈ Finset.Icc 1 (L ^ 2))
  (hxy : x ≤ y) (P : Finset ℕ)
  (hP : ∀ p ∈ P, p.Prime ∧ p ≤ L) (hPa : ∀ p ∈ P, p.Coprime (A j))
  (hlo : ∀ p ∈ P, p * L ≤ x)
  (hS : zw0 P L x y ⊆
   Finset.Ico (A j * N + B j) (A j * (2 * N) + B j)) :
  let Q := (Finset.Ioc L (L ^ 2)).filter Nat.Prime
  |(zT0 A B j N u (zw0 P L x y) : ℝ) -
   zbe0 A B j P Q x y u| ≤
   (zp0 A B j u).card *
    (2 * zE0 P L (A j * u)) +
   ∑ p ∈ P.filter (fun p => p ∣ u),
    (zp0 A B j (u / p)).card *
     (zj0 (y / p) (A j * (u / p)) +
      zj0 (x / p) (A j * (u / p))) := by
 let Q := (Finset.Ioc L (L ^ 2)).filter Nat.Prime
 have hu0 : 0 < u := Nat.pos_of_ne_zero hu.ne_zero
 have hau0 : 0 < A j * u := Nat.mul_pos hA hu0
 have hQ (r : ℕ) (hr : r ∈ Q) : r.Prime := (Finset.mem_filter.mp hr).2
 have hQr (r : ℕ) (hr : r ∈ Q) : L < r :=
  (Finset.mem_Ioc.mp (Finset.mem_filter.mp hr).1).1
 have hQcop (r : ℕ) (hr : r ∈ Q) : r.Coprime (A j * u) :=
  zim0 r (A j * u) L (hQ r hr) hau0 hmod (hQr r hr)
 have hQnot (r : ℕ) (hr : r ∈ Q) : ¬ r ∣ A j * u :=
  (hQ r hr).coprime_iff_not_dvd.mp (hQcop r hr)
 have hQu (r : ℕ) (hr : r ∈ Q) : ¬ r ∣ u :=
  fun h => hQnot r hr (h.trans (dvd_mul_left u (A j)))
 have hsep (p : ℕ) (hp : p ∈ P) (r : ℕ) (hr : r ∈ Q) : p < r :=
  (hP p hp).2.trans_lt (hQr r hr)
 have hinterval : zw0 P L x y = zW0 P Q x y :=
  zhm0 P L x y hxy
 have hcenter : (zk0 (zw0 P L x y) (A j * u) : ℝ) =
   ∑ p ∈ P.filter (fun p => ¬ p ∣ u), ((primeSlice Q p x y).card : ℝ) := by
  rw [hinterval, zhn0 P Q x y (A j * u)
   (fun p hp => (hP p hp).1) hQ hsep hQnot,
   zin0 P (A j) u (fun p hp => (hP p hp).1) hPa, Nat.cast_sum]
 have hcop := zhk0 A B j N u hA hu0 hBA
  P L x y hx hy hxy hS
 rw [hcenter] at hcop
 have hslices (p : ℕ) (hp : p ∈ P.filter (fun p => p ∣ u)) :
   |(zS0 A B j N (u / p)
     ((primeSlice Q p x y).image (fun r => p * r)) : ℝ) -
    (zp0 A B j (u / p)).card *
     ((primeSlice Q p x y).card / (A j * (u / p)).totient)| ≤
    (zp0 A B j (u / p)).card *
     (zj0 (y / p) (A j * (u / p)) +
      zj0 (x / p) (A j * (u / p))) := by
  have hp' := Finset.mem_filter.mp hp
  have hpprime := (hP p hp'.1).1
  have hquot : 0 < u / p := Nat.div_pos (Nat.le_of_dvd hu0 hp'.2) hpprime.pos
  have hpcop : p.Coprime (u / p) := by
   apply Nat.coprime_of_squarefree_mul
   rwa [Nat.mul_div_cancel' hp'.2]
  have hmodquot : A j * (u / p) ≤ L :=
   (Nat.mul_le_mul_left (A j) (Nat.div_le_self u p)).trans hmod
  have hsliceS : (primeSlice Q p x y).image (fun r => p * r) ⊆
    Finset.Ico (A j * N + B j) (A j * (2 * N) + B j) := by
   intro m hm
   obtain ⟨r, hr, rfl⟩ := Finset.mem_image.mp hm
   have hr' := Finset.mem_filter.mp hr
   apply hS
   rw [hinterval, zhl0]
   exact ⟨p, hp'.1, r, hr'.1, hr'.2.1, hr'.2.2, rfl⟩
  have hcount := zht0 L (L ^ 2) p x y
   (A j * (u / p)) (Nat.mul_pos hA hquot) hmodquot
  have h := zhD0 A B j N (u / p) p hA hquot hBA
   hpprime.pos ((hPa p hp'.1).mul_right hpcop) (primeSlice Q p x y) hsliceS
   (zj0 (y / p) (A j * (u / p)) +
    zj0 (x / p) (A j * (u / p)))
  rw [hcount] at h
  apply h
  intro a ha
  apply zhu0 L (L ^ 2) p x y (A j * (u / p)) a
   hpprime.pos hxy (hlo p hp'.1) _ (Nat.mul_pos hA hquot) ha
  exact (Finset.mem_Icc.mp hy).2.trans (Nat.le_mul_of_pos_left _ hpprime.pos)
 have hsplit := zil0 A B j N u x y hu P Q
  (fun p hp => (hP p hp).1) hQ hsep hQu
 rw [← hinterval] at hsplit
 dsimp only [zbe0]
 rw [hsplit, Nat.cast_add, Nat.cast_sum]
 have hsum := (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum hslices)
 rw [Finset.sum_sub_distrib] at hsum
 have hbound := (abs_add_le _ _).trans (add_le_add hcop hsum)
 convert hbound using 1 <;> (congr 1 <;> ring)
end Erdos964
end
section
namespace Erdos964
open MeasureTheory
def zbf0 (s : ℝ) : ℝ := 7 - 6 * s
noncomputable def zcy0 : ℝ :=
 ∫ s in (0 : ℝ)..1, s ^ 2 / 2 * zbf0 s ^ 2
noncomputable def zy0 (z : ℝ) : ℝ :=
 (∫ v in (0 : ℝ)..(1 - z), v * ((7 - 6 * v) * z - 3 * z ^ 2) ^ 2) +
  ∫ v in (1 - z)..1,
   v * ((7 - 6 * v) * (1 - v) - 3 * (1 - v) ^ 2) ^ 2
noncomputable def zl0 (z : ℝ) : ℝ :=
 z / 60 * (41 + 82 * (1 - z) + 123 * (1 - z) ^ 2 + 84 * (1 - z) ^ 3)
lemma zdb0 : zcy0 = 19 / 15 := by
 have hpoly : (fun s : ℝ => s ^ 2 / 2 * zbf0 s ^ 2) =
   (fun s => (49 / 2 : ℝ) * s ^ 2 - 42 * s ^ 3 + 18 * s ^ 4) := by
  funext s
  dsimp [zbf0]
  ring
 rw [zcy0, hpoly]
 simp (disch := (apply Continuous.intervalIntegrable; fun_prop)) only
  [intervalIntegral.integral_add, intervalIntegral.integral_sub,
   intervalIntegral.integral_const_mul, integral_pow]
 norm_num
lemma zbF0 (z : ℝ) :
  zy0 z = z * zl0 z := by
 have hfirst : (fun v : ℝ => v * ((7 - 6 * v) * z - 3 * z ^ 2) ^ 2) =
   (fun v => 36 * z ^ 2 * v ^ 3 + (36 * z ^ 3 - 84 * z ^ 2) * v ^ 2 +
    (9 * z ^ 4 - 42 * z ^ 3 + 49 * z ^ 2) * v ^ 1) := by
  funext v
  ring
 have hsecond : (fun v : ℝ =>
   v * ((7 - 6 * v) * (1 - v) - 3 * (1 - v) ^ 2) ^ 2) =
   (fun v => 9 * v ^ 5 - 42 * v ^ 4 + 73 * v ^ 3 - 56 * v ^ 2 + 16 * v ^ 1) := by
  funext v
  ring
 rw [zy0, hfirst, hsecond]
 simp (disch := (apply Continuous.intervalIntegrable; fun_prop)) only
  [intervalIntegral.integral_add, intervalIntegral.integral_sub,
   intervalIntegral.integral_const_mul, integral_pow]
 dsimp [zl0]
 ring
lemma zei0 {z : ℝ} (hz : z ∈ Set.Icc (0 : ℝ) 1) :
  0 ≤ zl0 z := by
 have hz0 := hz.1
 have hz1 : 0 ≤ 1 - z := sub_nonneg.mpr hz.2
 unfold zl0
 positivity
private lemma zip0 (n : ℕ) :
  (∫ z in (0 : ℝ)..1, zl0 z * z ^ n) =
   (11 / 2 : ℝ) / (n + 2) - (29 / 3 : ℝ) / (n + 3) +
    (25 / 4 : ℝ) / (n + 4) - (7 / 5 : ℝ) / (n + 5) := by
 have hpoly : (fun z : ℝ => zl0 z * z ^ n) =
   (fun z => (11 / 2 : ℝ) * z ^ (n + 1) - (29 / 3 : ℝ) * z ^ (n + 2) +
    (25 / 4 : ℝ) * z ^ (n + 3) - (7 / 5 : ℝ) * z ^ (n + 4)) := by
  funext z
  dsimp [zl0]
  simp only [pow_add]
  ring
 rw [hpoly]
 simp (disch := (apply Continuous.intervalIntegrable; fun_prop)) only
  [intervalIntegral.integral_add, intervalIntegral.integral_sub,
   intervalIntegral.integral_const_mul, integral_pow]
 simp
 ring
private noncomputable def zX0 (a z : ℝ) : ℝ :=
 1 + a * z + (a * z) ^ 2 + (a * z) ^ 3
private lemma zdc0 {a z : ℝ} (ha : a ∈ Set.Icc (0 : ℝ) (1 / 4))
  (hz : z ∈ Set.Icc (0 : ℝ) 1) :
  zX0 a z ≤ 1 / (1 - a * z) ∧ 1 / (1 - a * z) ≤ 4 / 3 := by
 have haq : 0 ≤ a * z := mul_nonneg ha.1 hz.1
 have haq' : a * z ≤ 1 / 4 := by nlinarith [ha.1, ha.2, hz.1, hz.2]
 have hd : 0 < 1 - a * z := by linarith
 constructor
 ·apply (le_div_iff₀ hd).mpr
  have heq : zX0 a z * (1 - a * z) = 1 - (a * z) ^ 4 := by
   dsimp [zX0]
   ring
  rw [heq]
  exact sub_le_self _ (pow_nonneg haq 4)
 ·apply (div_le_iff₀ hd).mpr
  nlinarith
private lemma ziq0 (a : ℝ) :
  (∫ z in (0 : ℝ)..1, zl0 z * zX0 a z) =
   2917 / 3600 + a * (13 / 30) + a ^ 2 * (17 / 60) + a ^ 3 * (521 / 2520) := by
 have hpoly : (fun z : ℝ => zl0 z * zX0 a z) =
   (fun z => zl0 z * z ^ 0 + a * (zl0 z * z ^ 1) +
    a ^ 2 * (zl0 z * z ^ 2) + a ^ 3 * (zl0 z * z ^ 3)) := by
  funext z
  dsimp [zX0]
  ring
 rw [hpoly]
 simp (disch := (apply Continuous.intervalIntegrable; unfold zl0; fun_prop)) only
  [intervalIntegral.integral_add, intervalIntegral.integral_const_mul,
   zip0]
 norm_num
private lemma zir0 {z : ℝ} (hz : z ∈ Set.Icc (0 : ℝ) 1) :
  zl0 z ≤ (11 / 2) * z := by
 have h0 : 0 ≤ 1 - z := by linarith [hz.2]
 have h1 : 1 - z ≤ 1 := by linarith [hz.1]
 have h2 := pow_le_one₀ (n := 2) h0 h1
 have h3 := pow_le_one₀ (n := 3) h0 h1
 have hsum : 41 + 82 * (1 - z) + 123 * (1 - z) ^ 2 + 84 * (1 - z) ^ 3 ≤ 330 := by
  linarith
 unfold zl0
 calc
  _ ≤ z / 60 * 330 := mul_le_mul_of_nonneg_left hsum (by linarith [hz.1])
  _ = _ := by ring
private lemma zis0 (a : ℝ) (ha : a ∈ Set.Icc (0 : ℝ) (1 / 4)) :
  (∫ z in (0 : ℝ)..(1 / 100), zl0 z * zX0 a z) ≤ 11 / 15000 := by
 have hbound : (∫ z in (0 : ℝ)..(1 / 100),
   zl0 z * zX0 a z) ≤ ∫ _ in (0 : ℝ)..(1 / 100), (11 / 150 : ℝ) := by
  apply intervalIntegral.integral_mono_on (by norm_num)
   (by apply Continuous.intervalIntegrable; unfold zl0 zX0; fun_prop)
   (by apply Continuous.intervalIntegrable; fun_prop)
  intro z hz
  have hzunit : z ∈ Set.Icc (0 : ℝ) 1 := ⟨hz.1, by linarith [hz.2]⟩
  have hkernel := zei0 hzunit
  have hkle : zl0 z ≤ 11 / 200 := by
   have := zir0 hzunit
   linarith [hz.2]
  have hg := (zdc0 ha hzunit).1.trans (zdc0 ha hzunit).2
  calc
   _ ≤ zl0 z * (4 / 3) := mul_le_mul_of_nonneg_left hg hkernel
   _ ≤ (11 / 200) * (4 / 3) := mul_le_mul_of_nonneg_right hkle (by norm_num)
   _ = _ := by norm_num
 convert hbound using 1
 norm_num
noncomputable def zg0 : ℝ := 24999 / 100000
noncomputable def zdd0 : ℝ :=
 ∫ z in (1 / 100 : ℝ)..1, zl0 z / (1 - zg0 * z)
lemma zit0 :
  2917 / 3600 + zg0 * (13 / 30) + zg0 ^ 2 * (17 / 60) +
   zg0 ^ 3 * (521 / 2520) - 11 / 15000 ≤ zdd0 := by
 have ha : zg0 ∈ Set.Icc (0 : ℝ) (1 / 4) := by
  norm_num [zg0]
 have hci : Continuous
   (fun z : ℝ => zl0 z * zX0 zg0 z) := by
  unfold zl0 zX0
  fun_prop
 have hsplit := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
  (hci.intervalIntegrable 0 (1 / 100)) (hci.intervalIntegrable (1 / 100) 1)
 have hlower : 2917 / 3600 + zg0 * (13 / 30) +
   zg0 ^ 2 * (17 / 60) +
   zg0 ^ 3 * (521 / 2520) - 11 / 15000 ≤
   ∫ z in (1 / 100 : ℝ)..1, zl0 z * zX0 zg0 z := by
  rw [ziq0] at hsplit
  linarith [zis0 zg0 ha]
 apply hlower.trans
 have hcont : ContinuousOn
   (fun z : ℝ => zl0 z / (1 - zg0 * z))
   (Set.Icc (1 / 100 : ℝ) 1) := by
  apply ContinuousOn.div (by unfold zl0; fun_prop) (by fun_prop)
  intro z hz
  norm_num [zg0] at *
  linarith [hz.2]
 apply intervalIntegral.integral_mono_on (by norm_num)
  (hci.intervalIntegrable _ _) (hcont.intervalIntegrable_of_Icc (by norm_num))
 intro z hz
 have hzunit : z ∈ Set.Icc (0 : ℝ) 1 := ⟨by linarith [hz.1], hz.2⟩
 simpa only [mul_one_div] using
  mul_le_mul_of_nonneg_left (zdc0 ha hzunit).1 (zei0 hzunit)
lemma ziu0 :
  zcy0 + 1 / 10000 < 3 * zg0 *
   (zdd0 +
    Real.log ((1 - zg0) / zg0) * zy0 1) := by
 have hlog : Real.log 3 < Real.log ((1 - zg0) / zg0) := by
  apply Real.log_lt_log (by norm_num)
  norm_num [zg0]
 have hlower := zit0
 rw [zdb0, zbF0]
 norm_num [zg0, zl0] at hlog hlower ⊢
 nlinarith [Real.log_three_gt_d9]
end Erdos964
end
section
namespace Erdos964
def ggpyPolynomial (x : ℝ) : ℝ := 1 + 6 * x
def zU0 (x : ℝ) : ℝ := x + 3 * x ^ 2
lemma ziv0 (s : ℝ) :
  ggpyPolynomial (1 - s) = zbf0 s := by
 dsimp [ggpyPolynomial, zbf0]
 ring
lemma zej0 :
  (∫ x in (0 : ℝ)..1, ggpyPolynomial (1 - x) ^ 2 * x ^ 2) = 38 / 15 := by
 have hfun : (fun x : ℝ => ggpyPolynomial (1 - x) ^ 2 * x ^ 2) =
   (fun x => 2 * (x ^ 2 / 2 * zbf0 x ^ 2)) := by
  funext x
  rw [ziv0]
  ring
 rw [hfun, intervalIntegral.integral_const_mul]
 change 2 * zcy0 = _
 rw [zdb0]
 norm_num
lemma zde0 (a z : ℝ) :
  zy0 z / (z * (1 - a * z)) = zl0 z / (1 - a * z) := by
 rw [zbF0]
 by_cases hz : z = 0
 ·simp [hz, zl0]
 ·exact mul_div_mul_left _ _ hz
lemma ziw0 :
  (∫ x in (0 : ℝ)..1, ggpyPolynomial (1 - x) ^ 2 * x ^ 2) + 1 / 5000 <
   6 * zg0 *
    ((∫ z in (1 / 100 : ℝ)..1,
     zy0 z / (z * (1 - zg0 * z))) +
     Real.log ((1 - zg0) / zg0) * zy0 1) := by
 simp_rw [zde0]
 rw [zej0]
 have h := ziu0
 rw [zdb0] at h
 change 38 / 15 + 1 / 5000 < 6 * zg0 *
  (zdd0 +
   Real.log ((1 - zg0) / zg0) * zy0 1)
 linarith
end Erdos964
end
section
namespace Erdos964
open scoped BigOperators
def zi0 (M R : ℕ) : ℕ :=
 ∏ p ∈ (Nat.primesLE R).filter (fun p => ¬ p ∣ M), p
lemma zbg0 (M R : ℕ) :
  Squarefree (zi0 M R) := by
 apply (squarefree_primorial R).squarefree_of_dvd
 rw [zi0, primorial_eq_prod_primesLE]
 exact Finset.prod_dvd_prod_of_subset _ _ _ (Finset.filter_subset _ _)
lemma zek0 (M R p : ℕ) (hp : p.Prime) :
  p ∣ zi0 M R ↔ p ≤ R ∧ ¬ p ∣ M := by
 unfold zi0
 constructor
 ·intro hpP
  obtain ⟨q, hq, hpq⟩ := (hp.prime.dvd_finsetProd_iff _).mp hpP
  have hq' := Finset.mem_filter.mp hq
  have hqprime := Nat.prime_of_mem_primesLE hq'.1
  have hpqeq : p = q := (Nat.dvd_prime hqprime).mp hpq |>.resolve_left hp.ne_one
  subst q
  exact ⟨Nat.le_of_mem_primesLE hq'.1, hq'.2⟩
 ·rintro ⟨hpR, hpM⟩
  exact Finset.dvd_prod_of_mem _ (Finset.mem_filter.mpr
   ⟨Nat.mem_primesLE.mpr ⟨hpR, hp⟩, hpM⟩)
lemma zcz0 (M R : ℕ) :
  (zi0 M R).Coprime M := by
 unfold zi0
 apply Nat.coprime_prod_left_iff.mpr
 intro p hp
 have hp' := Finset.mem_filter.mp hp
 exact (Nat.prime_of_mem_primesLE hp'.1).coprime_iff_not_dvd.mpr hp'.2
lemma zce0 (M R u : ℕ) (huR : u ≤ R) :
  u ∣ zi0 M R ↔ Squarefree u ∧ u.Coprime M := by
 constructor
 ·intro hu
  exact ⟨(zbg0 M R).squarefree_of_dvd hu,
   (zcz0 M R).coprime_dvd_left hu⟩
 ·rintro ⟨hsq, hcop⟩
  rw [← Nat.prod_primeFactors_of_squarefree hsq]
  apply (Nat.prod_primeFactors_dvd_iff (zbg0 M R).ne_zero).mpr
  intro p hpMem
  have hp := Nat.prime_of_mem_primeFactors hpMem
  have hpu := Nat.dvd_of_mem_primeFactors hpMem
  apply Nat.mem_primeFactors.mpr
  refine ⟨hp, ?_, (zbg0 M R).ne_zero⟩
  apply (zek0 M R p hp).mpr
  refine ⟨(Nat.le_of_dvd (Nat.pos_of_ne_zero hsq.ne_zero) hpu).trans huR, ?_⟩
  exact hp.coprime_iff_not_dvd.mp (hcop.coprime_dvd_left hpu)
lemma zel0 (A B : Fin 3 → ℕ)
  (hA : ∀ i, 0 < A i) (hne : ∀ i j, i ≠ j → A i * B j ≠ A j * B i)
  (hadm : ∀ p, p.Prime → ∃ n : ℕ, ∀ i, ¬ p ∣ A i * n + B i)
  (R p : ℕ) (hp : p.Prime)
  (hpP : p ∣ zi0 (zb0 A B) R) : 3 < p := by
 have hpM := (zek0 _ R p hp).mp hpP |>.2
 by_contra h
 exact hpM (zbC0 A B hA hne hadm p hp (by omega))
lemma zix0 (M R : ℕ) :
  (zi0 M R).divisors.filter (fun u => u < R) =
   (Finset.Ico 1 R).filter (fun u => Squarefree u ∧ u.Coprime M) := by
 classical
 ext u
 simp only [Finset.mem_filter, Nat.mem_divisors, Finset.mem_Ico]
 constructor
 ·rintro ⟨⟨hu, _⟩, huR⟩
  have hdata := (zce0 M R u huR.le).mp hu
  exact ⟨⟨Nat.pos_of_ne_zero hdata.1.ne_zero, huR⟩, hdata⟩
 ·rintro ⟨⟨_, huR⟩, hsq, hcop⟩
  exact ⟨⟨(zce0 M R u huR.le).mpr ⟨hsq, hcop⟩,
   (zbg0 M R).ne_zero⟩, huR⟩
lemma zem0 (M R : ℕ)
  (F : ℕ → ℝ) (hcut : ∀ u, R ≤ u → F u = 0) :
  (∑ u ∈ (zi0 M R).divisors, F u) =
   ∑ u ∈ (Finset.Ico 1 R).filter (fun u => Squarefree u ∧ u.Coprime M), F u := by
 rw [← zix0, Finset.sum_filter]
 apply Finset.sum_congr rfl
 intro u _
 by_cases huR : u < R
 ·rw [if_pos huR]
 ·rw [if_neg huR, hcut u (Nat.le_of_not_gt huR)]
end Erdos964
end
section
namespace Erdos964
noncomputable def scalarLinearY (R r : ℕ) : ℝ :=
 if 1 ≤ r ∧ r < R then zbf0 (Real.log r / Real.log R) else 0
lemma zbG0 (R r : ℕ) (hr : R ≤ r) : scalarLinearY R r = 0 := by
 exact if_neg (fun h => hr.not_gt h.2)
lemma zdf0 (R r : ℕ) : 0 ≤ scalarLinearY R r ∧ scalarLinearY R r ≤ 7 := by
 unfold scalarLinearY
 by_cases hr : 1 ≤ r ∧ r < R
 ·rw [if_pos hr]
  have hR : (1 : ℝ) < R := by exact_mod_cast hr.1.trans_lt hr.2
  have hrpos : (0 : ℝ) < r := by exact_mod_cast hr.1
  have hlogR := Real.log_pos hR
  have hlogr := Real.log_natCast_nonneg r
  have hlogle : Real.log (r : ℝ) ≤ Real.log (R : ℝ) :=
   Real.log_le_log hrpos (by exact_mod_cast hr.2.le)
  have hlo : 0 ≤ Real.log (r : ℝ) / Real.log (R : ℝ) := div_nonneg hlogr hlogR.le
  have hhi : Real.log (r : ℝ) / Real.log (R : ℝ) ≤ 1 := (div_le_one hlogR).mpr hlogle
  dsimp [zbf0]
  constructor <;> linarith
 ·rw [if_neg hr]
  norm_num
lemma zen0 (R r : ℕ) : |scalarLinearY R r| ≤ 7 := by
 rw [abs_of_nonneg (zdf0 R r).1]
 exact (zdf0 R r).2
end Erdos964
end
section
namespace Erdos964
open scoped BigOperators ArithmeticFunction.Moebius ArithmeticFunction.omega
open BoundedGaps.Maynard
noncomputable def zY0 (s : BoundingSieve) (R : ℕ) : ℝ :=
 ∑ u ∈ Finset.Icc 1 R, if u ∣ s.prodPrimes then s.selbergTerms u else 0
lemma zeo0 (s : BoundingSieve) (R : ℕ) :
  0 ≤ zY0 s R := by
 apply Finset.sum_nonneg
 intro u _
 split_ifs with hu
 ·exact (BoundingSieve.selbergTerms_pos hu).le
 ·exact le_refl 0
lemma zep0 (s : BoundingSieve) (R : ℕ) (D : Finset ℕ)
  (hD : ∀ u ∈ D, u ∈ Finset.Icc 1 R ∧ u ∣ s.prodPrimes) :
  (∑ u ∈ D, s.selbergTerms u) ≤ zY0 s R := by
 classical
 calc
  _ = ∑ u ∈ D, if u ∣ s.prodPrimes then s.selbergTerms u else 0 := by
   apply Finset.sum_congr rfl
   intro u hu
   rw [if_pos (hD u hu).2]
  _ ≤ _ := by
   apply Finset.sum_le_sum_of_subset_of_nonneg (fun u hu => (hD u hu).1)
   intro u _ _
   split_ifs with hu
   ·exact (BoundingSieve.selbergTerms_pos hu).le
   ·exact le_refl 0
lemma ziy0 (s : BoundingSieve) (R d : ℕ)
  (hd : d ∣ s.prodPrimes) (hdR : d ≤ R) :
  s.selbergTerms d / s.nu d ≤ zY0 s R := by
 have h := BoundingSieve.sum_divisors_selbergTerms_eq_selbergTerms_mul_nu_inv
  (s := s) hd
 rw [← Finset.sum_filter,
  Nat.divisors_filter_dvd_of_dvd s.prodPrimes_squarefree.ne_zero hd] at h
 rw [div_eq_mul_inv, ← h]
 apply zep0
 intro u hu
 exact ⟨Finset.mem_Icc.mpr ⟨Nat.pos_of_mem_divisors hu,
  (Nat.le_of_dvd (Nat.pos_of_ne_zero
   (s.prodPrimes_squarefree.squarefree_of_dvd hd).ne_zero)
   (Nat.dvd_of_mem_divisors hu)).trans hdR⟩,
  (Nat.dvd_of_mem_divisors hu).trans hd⟩
lemma ziz0 (s : BoundingSieve) (y : ℕ → ℝ)
  (d : ℕ) (hd : d ∣ s.prodPrimes) :
  zc0 s y d = (μ d : ℝ) * (s.selbergTerms d / s.nu d) *
   ∑ m ∈ (s.prodPrimes / d).divisors, s.selbergTerms m * y (d * m) := by
 have hmul : d * (s.prodPrimes / d) = s.prodPrimes := Nat.mul_div_cancel' hd
 have hcop : d.Coprime (s.prodPrimes / d) := by
  apply Nat.coprime_of_squarefree_mul
  rw [hmul]
  exact s.prodPrimes_squarefree
 have hsum := zcW0 s.prodPrimes d s.prodPrimes
  s.prodPrimes_squarefree.ne_zero hd (dvd_refl _)
  (fun r => s.selbergTerms r * y r)
 have hleft : (∑ r ∈ s.prodPrimes.divisors,
   if d ∣ r ∧ r ∣ s.prodPrimes then s.selbergTerms r * y r else 0) =
   ∑ r ∈ s.prodPrimes.divisors, if d ∣ r then s.selbergTerms r * y r else 0 := by
  apply Finset.sum_congr rfl
  intro r hr
  simp only [Nat.dvd_of_mem_divisors hr, and_true]
 rw [hleft] at hsum
 unfold zc0
 rw [hsum, Finset.mul_sum, Finset.mul_sum]
 apply Finset.sum_congr rfl
 intro m hm
 rw [BoundingSieve.selbergTerms_isMultiplicative.map_mul_of_coprime
  (hcop.coprime_dvd_right (Nat.dvd_of_mem_divisors hm))]
 ring
lemma ziA0 (s : BoundingSieve) (R : ℕ)
  (y : ℕ → ℝ) (B : ℝ) (hB : 0 ≤ B) (hy : ∀ u, |y u| ≤ B)
  (hcut : ∀ u, R ≤ u → y u = 0) (d : ℕ) :
  |zc0 s y d| ≤ B * (zY0 s R) ^ 2 := by
 by_cases hd : d ∣ s.prodPrimes
 ·by_cases hdR : R ≤ d
  ·rw [zcb0 s y R d hcut hdR, abs_zero]
   positivity
  ·have hdlt : d < R := Nat.lt_of_not_ge hdR
   have hdsq := s.prodPrimes_squarefree.squarefree_of_dvd hd
   have hdpos : 0 < d := Nat.pos_of_ne_zero hdsq.ne_zero
   have hmuabs : |(μ d : ℝ)| = 1 := by
    have hmusq : (μ d : ℝ) ^ 2 = 1 := by
     exact_mod_cast (zcm0 d).mp hdsq
    nlinarith [sq_abs (μ d : ℝ), abs_nonneg (μ d : ℝ)]
   have hquot : |∑ m ∈ (s.prodPrimes / d).divisors,
     s.selbergTerms m * y (d * m)| ≤ B * zY0 s R := by
    calc
     _ ≤ ∑ m ∈ (s.prodPrimes / d).divisors,
       |s.selbergTerms m * y (d * m)| := Finset.abs_sum_le_sum_abs _ _
     _ ≤ ∑ m ∈ (s.prodPrimes / d).divisors,
       if m ≤ R then B * s.selbergTerms m else 0 := by
      apply Finset.sum_le_sum
      intro m hm
      have hmP := (Nat.dvd_of_mem_divisors hm).trans (Nat.div_dvd_of_dvd hd)
      by_cases hmR : m ≤ R
      ·rw [if_pos hmR, abs_mul, abs_of_pos (BoundingSieve.selbergTerms_pos hmP)]
       simpa only [mul_comm B] using
        mul_le_mul_of_nonneg_left (hy (d * m))
         (BoundingSieve.selbergTerms_pos hmP).le
      ·have hRdm : R ≤ d * m := by nlinarith
       rw [if_neg hmR, hcut (d * m) hRdm, mul_zero, abs_zero]
     _ = B * ∑ m ∈ (s.prodPrimes / d).divisors.filter (fun m => m ≤ R),
       s.selbergTerms m := by
      simp only [Finset.sum_filter, Finset.mul_sum, mul_ite, mul_zero]
     _ ≤ B * zY0 s R := by
      apply mul_le_mul_of_nonneg_left _ hB
      apply zep0
      intro m hm
      obtain ⟨hm, hmR⟩ := Finset.mem_filter.mp hm
      exact ⟨Finset.mem_Icc.mpr ⟨Nat.pos_of_mem_divisors hm, hmR⟩,
       (Nat.dvd_of_mem_divisors hm).trans (Nat.div_dvd_of_dvd hd)⟩
   have hfactorpos : 0 ≤ s.selbergTerms d / s.nu d :=
    div_nonneg (BoundingSieve.selbergTerms_pos hd).le
     (BoundingSieve.nu_pos_of_dvd_prodPrimes hd).le
   rw [ziz0 s y d hd, abs_mul, abs_mul,
    hmuabs, one_mul, abs_of_nonneg hfactorpos]
   calc
    _ ≤ (s.selbergTerms d / s.nu d) * (B * zY0 s R) :=
     mul_le_mul_of_nonneg_left hquot hfactorpos
    _ ≤ zY0 s R * (B * zY0 s R) :=
     mul_le_mul_of_nonneg_right (ziy0 s R d hd hdlt.le)
      (mul_nonneg hB (zeo0 s R))
    _ = _ := by ring
 ·rw [zhG0 s y d hd, abs_zero]
  positivity
lemma ziB0 (s : BoundingSieve)
  (hs : ∀ p, p.Prime → p ∣ s.prodPrimes → s.nu p = (3 : ℝ) / p)
  (u : ℕ) (hu : u ∣ s.prodPrimes) :
  s.selbergTerms u ≤ ((9 ^ ω u : ℕ) : ℝ) / Nat.totient u := by
 have husq := s.prodPrimes_squarefree.squarefree_of_dvd hu
 have hrhs : (∏ p ∈ u.primeFactors, (9 : ℝ) / ((p : ℝ) - 1)) =
   ((9 ^ ω u : ℕ) : ℝ) / Nat.totient u := by
  rw [Finset.prod_div_distrib, Finset.prod_const,
   zcx0 u husq, Nat.cast_pow, zcn0]
  norm_num
 rw [← hrhs, zcw0 s 3 hs u hu,
  zcc0 3 u husq.ne_zero]
 apply Finset.prod_le_prod
 ·intro p hp
  have hpprime := Nat.prime_of_mem_primeFactors hp
  have hpP := (Nat.dvd_of_mem_primeFactors hp).trans hu
  have hnu := s.nu_lt_one_of_prime p hpprime hpP
  rw [hs p hpprime hpP] at hnu
  have h3p := (div_lt_one (by exact_mod_cast hpprime.pos)).mp hnu
  exact div_nonneg (by norm_num) (by norm_num only [Nat.cast_ofNat]; linarith)
 ·intro p hp
  have hpprime := Nat.prime_of_mem_primeFactors hp
  have hpP := (Nat.dvd_of_mem_primeFactors hp).trans hu
  have hnu := s.nu_lt_one_of_prime p hpprime hpP
  rw [hs p hpprime hpP] at hnu
  have h3p : (3 : ℝ) < p := (div_lt_one (by exact_mod_cast hpprime.pos)).mp hnu
  have hp4 : (4 : ℝ) ≤ p := by
   have hnat : 3 < p := by exact_mod_cast h3p
   exact_mod_cast (show 4 ≤ p by omega)
  norm_num only [Nat.cast_ofNat]
  apply (div_le_div_iff₀ (by linarith : (0 : ℝ) < p - 3)
   (by linarith : (0 : ℝ) < p - 1)).mpr
  nlinarith
lemma ziC0 (s : BoundingSieve)
  (hs : ∀ p, p.Prime → p ∣ s.prodPrimes → s.nu p = (3 : ℝ) / p) (R : ℕ) :
  zY0 s R ≤ (1 + Real.log R) ^ 162 := by
 calc
  _ ≤ zby0 9 R := by
   unfold zY0 zby0
   apply Finset.sum_le_sum
   intro u _
   by_cases hu : u ∣ s.prodPrimes
   ·rw [if_pos hu, if_pos (s.prodPrimes_squarefree.squarefree_of_dvd hu)]
    exact ziB0 s hs u hu
   ·rw [if_neg hu]
    split_ifs <;> positivity
  _ ≤ _ := by
   simpa using (zdC0 (k := 9) (Q := R) (by norm_num))
lemma zeq0 (s : BoundingSieve)
  (hs : ∀ p, p.Prime → p ∣ s.prodPrimes → s.nu p = (3 : ℝ) / p)
  (R : ℕ) (y : ℕ → ℝ) (B : ℝ) (hB : 0 ≤ B) (hy : ∀ u, |y u| ≤ B)
  (hcut : ∀ u, R ≤ u → y u = 0) (d : ℕ) :
  |zc0 s y d| ≤ B * (1 + Real.log R) ^ 324 := by
 calc
  _ ≤ B * (zY0 s R) ^ 2 :=
   ziA0 s R y B hB hy hcut d
  _ ≤ B * ((1 + Real.log R) ^ 162) ^ 2 := by
   apply mul_le_mul_of_nonneg_left _ hB
   exact pow_le_pow_left₀ (zeo0 s R) (ziC0 s hs R) 2
  _ = _ := by rw [← pow_mul]
end Erdos964
end
section
namespace Erdos964
open scoped BigOperators ArithmeticFunction.omega
open BoundedGaps.Maynard
lemma ziD0 (d e : ℕ) (hd : d ≠ 0) (he : e ≠ 0) :
  (3 : ℝ) ^ (Nat.lcm d e).primeFactors.card ≤
   (3 : ℝ) ^ d.primeFactors.card * (3 : ℝ) ^ e.primeFactors.card := by
 have hsubset : (Nat.lcm d e).primeFactors ⊆ d.primeFactors ∪ e.primeFactors := by
  intro p hp
  have hpprime := Nat.prime_of_mem_primeFactors hp
  rcases hpprime.dvd_lcm.mp (Nat.dvd_of_mem_primeFactors hp) with hpd | hpe
  ·exact Finset.mem_union_left _ (Nat.mem_primeFactors.mpr ⟨hpprime, hpd, hd⟩)
  ·exact Finset.mem_union_right _ (Nat.mem_primeFactors.mpr ⟨hpprime, hpe, he⟩)
 rw [← pow_add]
 exact pow_le_pow_right₀ (by norm_num)
  ((Finset.card_le_card hsubset).trans (Finset.card_union_le _ _))
lemma ziE0 (R : ℕ) (D : Finset ℕ)
  (hD : ∀ d ∈ D, d ∈ Finset.Icc 1 R ∧ Squarefree d) :
  (∑ d ∈ D, (3 : ℝ) ^ d.primeFactors.card) ≤
   (R : ℝ) * (1 + Real.log R) ^ 18 := by
 have hsum : (∑ d ∈ D, (3 : ℝ) ^ d.primeFactors.card / Nat.totient d) ≤
   zby0 3 R := by
  calc
   _ = ∑ d ∈ D, if Squarefree d then ((3 ^ ω d : ℕ) : ℝ) / Nat.totient d else 0 := by
    apply Finset.sum_congr rfl
    intro d hd
    rw [if_pos (hD d hd).2, Nat.cast_pow, zcn0]
    norm_num
   _ ≤ _ := by
    apply Finset.sum_le_sum_of_subset_of_nonneg (fun d hd => (hD d hd).1)
    intro d _ _
    split_ifs <;> positivity
 calc
  _ ≤ ∑ d ∈ D, (R : ℝ) * ((3 : ℝ) ^ d.primeFactors.card / Nat.totient d) := by
   apply Finset.sum_le_sum
   intro d hd
   have hdR := Finset.mem_Icc.mp (hD d hd).1
   have hphi : (0 : ℝ) < Nat.totient d := by
    exact_mod_cast Nat.totient_pos.mpr hdR.1
   have hphiR : (Nat.totient d : ℝ) ≤ R := by
    exact_mod_cast (Nat.totient_le d).trans hdR.2
   rw [← mul_div_assoc]
   apply (le_div_iff₀ hphi).mpr
   nlinarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 3) d.primeFactors.card]
  _ = (R : ℝ) * ∑ d ∈ D, (3 : ℝ) ^ d.primeFactors.card / Nat.totient d :=
   (Finset.mul_sum _ _ _).symm
  _ ≤ (R : ℝ) * zby0 3 R :=
   mul_le_mul_of_nonneg_left hsum (Nat.cast_nonneg R)
  _ ≤ _ := by
   apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg R)
   simpa using (zdC0 (k := 3) (Q := R) (by norm_num))
lemma ziF0 (P R : ℕ) (hP : Squarefree P)
  (w : ℕ → ℝ) (L : ℝ) (hL : 0 ≤ L) (hw : ∀ d, |w d| ≤ L)
  (hcut : ∀ d, R ≤ d → w d = 0) :
  (∑ d ∈ P.divisors, (3 : ℝ) ^ d.primeFactors.card * |w d|) ≤
   L * (R : ℝ) * (1 + Real.log R) ^ 18 := by
 classical
 let D := P.divisors.filter (fun d => d < R)
 have hD : ∀ d ∈ D, d ∈ Finset.Icc 1 R ∧ Squarefree d := by
  intro d hd
  obtain ⟨hd, hdR⟩ := Finset.mem_filter.mp hd
  exact ⟨Finset.mem_Icc.mpr ⟨Nat.pos_of_mem_divisors hd, hdR.le⟩,
   hP.squarefree_of_dvd (Nat.dvd_of_mem_divisors hd)⟩
 have hrestrict : (∑ d ∈ P.divisors, (3 : ℝ) ^ d.primeFactors.card * |w d|) =
   ∑ d ∈ D, (3 : ℝ) ^ d.primeFactors.card * |w d| := by
  rw [Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro d _
  by_cases hdR : d < R
  ·rw [if_pos hdR]
  ·rw [if_neg hdR, hcut d (Nat.le_of_not_gt hdR), abs_zero, mul_zero]
 rw [hrestrict]
 calc
  _ ≤ ∑ d ∈ D, L * (3 : ℝ) ^ d.primeFactors.card := by
   apply Finset.sum_le_sum
   intro d _
   simpa only [mul_comm L] using
    mul_le_mul_of_nonneg_left (hw d) (by positivity : (0 : ℝ) ≤ 3 ^ d.primeFactors.card)
  _ = L * ∑ d ∈ D, (3 : ℝ) ^ d.primeFactors.card := (Finset.mul_sum _ _ _).symm
  _ ≤ L * ((R : ℝ) * (1 + Real.log R) ^ 18) :=
   mul_le_mul_of_nonneg_left (ziE0 R D hD) hL
  _ = _ := by ring
lemma ziG0 (P R : ℕ) (hP : Squarefree P)
  (w : ℕ → ℝ) (L : ℝ) (hL : 0 ≤ L) (hw : ∀ d, |w d| ≤ L)
  (hcut : ∀ d, R ≤ d → w d = 0) :
  (∑ d ∈ P.divisors, ∑ e ∈ P.divisors,
   (3 : ℝ) ^ (Nat.lcm d e).primeFactors.card * |w d * w e|) ≤
   (L * (R : ℝ) * (1 + Real.log R) ^ 18) ^ 2 := by
 calc
  _ ≤ ∑ d ∈ P.divisors, ∑ e ∈ P.divisors,
    ((3 : ℝ) ^ d.primeFactors.card * |w d|) *
     ((3 : ℝ) ^ e.primeFactors.card * |w e|) := by
   apply Finset.sum_le_sum
   intro d hd
   apply Finset.sum_le_sum
   intro e he
   have hroot := ziD0 d e
    (Nat.pos_of_mem_divisors hd).ne' (Nat.pos_of_mem_divisors he).ne'
   have h := mul_le_mul_of_nonneg_right hroot (abs_nonneg (w d * w e))
   rw [abs_mul] at h
   rw [abs_mul]
   convert h using 1
   ring
  _ = (∑ d ∈ P.divisors, (3 : ℝ) ^ d.primeFactors.card * |w d|) ^ 2 := by
   rw [pow_two, Finset.sum_mul]
   simp_rw [Finset.mul_sum]
  _ ≤ _ := pow_le_pow_left₀
   (Finset.sum_nonneg (fun _ _ => mul_nonneg (by positivity) (abs_nonneg _)))
   (ziF0 P R hP w L hL hw hcut) 2
lemma ziH0 (A B : Fin 3 → ℕ) (v N R : ℕ)
  (s : BoundingSieve) (hsM : s.prodPrimes.Coprime (zb0 A B))
  (hs : ∀ p, p.Prime → p ∣ s.prodPrimes → s.nu p = (3 : ℝ) / p)
  (y : ℕ → ℝ) (C : ℝ) (hC : 0 ≤ C) (hy : ∀ u, |y u| ≤ C)
  (hcut : ∀ u, R ≤ u → y u = 0) :
  |(∑ n ∈ Finset.Ico N (2 * N),
    zbb0 (fun i => A i * zb0 A B)
     (fun i => A i * v + B i) s.prodPrimes (zc0 s y) n) -
    (N : ℝ) * ∑ r ∈ s.prodPrimes.divisors, zbl0 3 r * (y r) ^ 2| ≤
   C ^ 2 * (R : ℝ) ^ 2 * (1 + Real.log R) ^ 684 := by
 apply (zhV0 A B v N s hsM hs y).trans
 have h := ziG0 s.prodPrimes R s.prodPrimes_squarefree
  (zc0 s y) (C * (1 + Real.log R) ^ 324) (by positivity)
  (zeq0 s hs R y C hC hy hcut)
  (fun d hd => zcb0 s y R d hcut hd)
 have hid : (C * (1 + Real.log R) ^ 324 * (R : ℝ) * (1 + Real.log R) ^ 18) ^ 2 =
   C ^ 2 * (R : ℝ) ^ 2 * (1 + Real.log R) ^ 684 := by
  rw [mul_pow, mul_pow, mul_pow, ← pow_mul, ← pow_mul]
  calc
   _ = C ^ 2 * (R : ℝ) ^ 2 *
     ((1 + Real.log R) ^ (324 * 2) * (1 + Real.log R) ^ (18 * 2)) := by
    simp only [mul_assoc, mul_left_comm, mul_comm]
   _ = _ := by rw [← pow_add]
 rwa [hid] at h
end Erdos964
end
section
namespace Erdos964
open scoped BigOperators
open BoundedGaps.Maynard
lemma ziI0 (a b : ℕ) (C α : ℝ)
  (hC : 0 < C) (hα : 0 < α) (hαhalf : α < 1 / 2) :
  ∃ N₀ : ℕ, 4 ≤ N₀ ∧ ∀ N : ℕ, N₀ ≤ N → ∀ R : ℕ,
   1 ≤ R → (R : ℝ) ≤ Real.rpow (N : ℝ) α →
   C * (R : ℝ) ^ 2 * (1 + Real.log R) ^ b ≤
    (N : ℝ) / (Real.log N) ^ a := by
 let K : ℝ := C * 2 ^ b
 have hK : 0 < K := by dsimp [K]; positivity
 obtain ⟨N₀, hN₀, hsave⟩ := zdV0 (b + a)
  (1 - 2 * α) (1 / K) (by linarith) (by positivity)
 refine ⟨N₀, hN₀, ?_⟩
 intro N hN R hRone hR
 have hNfour : 4 ≤ N := hN₀.trans hN
 have hNone : (1 : ℝ) ≤ N := by exact_mod_cast (show 1 ≤ N by omega)
 have hNpos : (0 : ℝ) < N := by linarith
 have hRpos : (0 : ℝ) < R := by exact_mod_cast (show 0 < R by omega)
 have hlogone := zbL0 hNfour
 have hlogpos : 0 < Real.log (N : ℝ) := by linarith
 have hRN : (R : ℝ) ≤ N := hR.trans
  (Real.rpow_le_self_of_one_le hNone (by linarith))
 have hlogs : 1 + Real.log (R : ℝ) ≤ 2 * Real.log (N : ℝ) := by
  have := Real.log_le_log hRpos hRN
  linarith
 have hlogR : 0 ≤ 1 + Real.log (R : ℝ) := by
  linarith [Real.log_natCast_nonneg R]
 have hproduct : (Real.rpow (N : ℝ) α) ^ 2 * Real.rpow (N : ℝ) (1 - 2 * α) = N := by
  calc
   _ = Real.rpow (N : ℝ) (α + α) * Real.rpow (N : ℝ) (1 - 2 * α) := by
    have hadd : Real.rpow (N : ℝ) (α + α) =
      Real.rpow (N : ℝ) α * Real.rpow (N : ℝ) α := Real.rpow_add hNpos α α
    rw [hadd]
    ring
   _ = Real.rpow (N : ℝ) ((α + α) + (1 - 2 * α)) :=
    (Real.rpow_add hNpos _ _).symm
   _ = _ := by
    rw [show (α + α) + (1 - 2 * α) = 1 by ring]
    exact Real.rpow_one _
 calc
  _ ≤ C * (Real.rpow (N : ℝ) α) ^ 2 * (2 * Real.log (N : ℝ)) ^ b := by
   exact mul_le_mul
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Nat.cast_nonneg R) hR 2) hC.le)
    (pow_le_pow_left₀ hlogR hlogs b) (by positivity) (by positivity)
  _ = (K * (Real.rpow (N : ℝ) α) ^ 2 * (Real.log (N : ℝ)) ^ (b + a)) /
    (Real.log (N : ℝ)) ^ a := by
   dsimp [K]
   rw [mul_pow, pow_add]
   field_simp
  _ ≤ (K * (Real.rpow (N : ℝ) α) ^ 2 *
    ((1 / K) * Real.rpow (N : ℝ) (1 - 2 * α))) / (Real.log (N : ℝ)) ^ a := by
   exact div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left (hsave N hN) (by positivity)) (by positivity)
  _ = _ := by
   have hid : K * (Real.rpow (N : ℝ) α) ^ 2 *
     ((1 / K) * Real.rpow (N : ℝ) (1 - 2 * α)) = N := by
    calc
     _ = (Real.rpow (N : ℝ) α) ^ 2 * Real.rpow (N : ℝ) (1 - 2 * α) := by field_simp
     _ = _ := hproduct
   rw [hid]
lemma ziJ0 (a : ℕ) (α : ℝ)
  (hα : 0 < α) (hαhalf : α < 1 / 2) :
  ∃ N₀ : ℕ, 4 ≤ N₀ ∧ ∀ N : ℕ, N₀ ≤ N →
   ∀ (A B : Fin 3 → ℕ) (v R : ℕ) (s : BoundingSieve),
   s.prodPrimes.Coprime (zb0 A B) →
   (∀ p, p.Prime → p ∣ s.prodPrimes → s.nu p = (3 : ℝ) / p) →
   1 ≤ R → (R : ℝ) ≤ Real.rpow (N : ℝ) α →
   ∀ y : ℕ → ℝ, (∀ u, |y u| ≤ 7) → (∀ u, R ≤ u → y u = 0) →
   |(∑ n ∈ Finset.Ico N (2 * N),
     zbb0 (fun i => A i * zb0 A B)
      (fun i => A i * v + B i) s.prodPrimes (zc0 s y) n) -
     (N : ℝ) * ∑ r ∈ s.prodPrimes.divisors, zbl0 3 r * (y r) ^ 2| ≤
    (N : ℝ) / (Real.log N) ^ a := by
 obtain ⟨N₀, hN₀, hbound⟩ := ziI0 a 684 49 α
  (by norm_num) hα hαhalf
 refine ⟨N₀, hN₀, ?_⟩
 intro N hN A B v R s hsM hs hRone hR y hy hcut
 have h := ziH0 A B v N R s hsM hs y 7 (by norm_num) hy hcut
 norm_num only [show (7 : ℝ) ^ 2 = 49 by norm_num] at h
 exact h.trans (hbound N hN R hRone hR)
end Erdos964
end
section
namespace Erdos964
open scoped BigOperators
noncomputable def zer0 (A B : Fin 3 → ℕ) (N P : ℕ)
  (hP : Squarefree P) (hgood : ∀ p, p.Prime → p ∣ P → 3 < p) : BoundingSieve where
 support := (Finset.Ico N (2 * N)).image (fun n => ∏ i, (A i * n + B i))
 prodPrimes := P
 prodPrimes_squarefree := hP
 weights x := ((Finset.Ico N (2 * N)).filter (fun n => (∏ i, (A i * n + B i)) = x)).card
 weights_nonneg _ := Nat.cast_nonneg _
 totalMass := N
 nu := ArithmeticFunction.prodPrimeFactors (fun p => (3 : ℝ) / p)
 nu_mult := ArithmeticFunction.IsMultiplicative.prodPrimeFactors _
 nu_pos_of_prime p hp _ := by
  rw [ArithmeticFunction.prodPrimeFactors_apply hp.ne_zero, hp.primeFactors,
   Finset.prod_singleton]
  exact div_pos (by norm_num) (by exact_mod_cast hp.pos)
 nu_lt_one_of_prime p hp hpP := by
  rw [ArithmeticFunction.prodPrimeFactors_apply hp.ne_zero, hp.primeFactors,
   Finset.prod_singleton]
  exact (div_lt_one (by exact_mod_cast hp.pos)).mpr (by exact_mod_cast hgood p hp hpP)
lemma zes0 (A B : Fin 3 → ℕ) (N P : ℕ)
  (hP : Squarefree P) (hgood : ∀ p, p.Prime → p ∣ P → 3 < p)
  (p : ℕ) (hp : p.Prime) : (zer0 A B N P hP hgood).nu p = (3 : ℝ) / p := by
 change ArithmeticFunction.prodPrimeFactors (fun q => (3 : ℝ) / q) p = _
 rw [ArithmeticFunction.prodPrimeFactors_apply hp.ne_zero, hp.primeFactors, Finset.prod_singleton]
noncomputable def zet0 (s : BoundingSieve)
  (hgood : ∀ p, p.Prime → p ∣ s.prodPrimes → 3 < p) : BoundingSieve :=
 {s with
  nu := ArithmeticFunction.prodPrimeFactors (fun p => (2 : ℝ) / ((p : ℝ) - 1))
  nu_mult := ArithmeticFunction.IsMultiplicative.prodPrimeFactors _
  nu_pos_of_prime := by
   intro p hp hpP
   rw [ArithmeticFunction.prodPrimeFactors_apply hp.ne_zero, hp.primeFactors,
    Finset.prod_singleton]
   have hp3 : (3 : ℝ) < p := by exact_mod_cast hgood p hp hpP
   exact div_pos (by norm_num) (by linarith)
  nu_lt_one_of_prime := by
   intro p hp hpP
   rw [ArithmeticFunction.prodPrimeFactors_apply hp.ne_zero, hp.primeFactors,
    Finset.prod_singleton]
   have hp3 : (3 : ℝ) < p := by exact_mod_cast hgood p hp hpP
   exact (div_lt_one (by linarith : (0 : ℝ) < p - 1)).mpr (by linarith) }
lemma ziK0 (s : BoundingSieve)
  (hgood : ∀ p, p.Prime → p ∣ s.prodPrimes → 3 < p) (p : ℕ) (hp : p.Prime) :
  (zet0 s hgood).nu p = (2 : ℝ) / ((p : ℝ) - 1) := by
 change ArithmeticFunction.prodPrimeFactors (fun q => (2 : ℝ) / ((q : ℝ) - 1)) p = _
 rw [ArithmeticFunction.prodPrimeFactors_apply hp.ne_zero, hp.primeFactors, Finset.prod_singleton]
noncomputable def zbR0 (A B : Fin 3 → ℕ)
  (hA : ∀ i, 0 < A i) (hne : ∀ i j, i ≠ j → A i * B j ≠ A j * B i)
  (hadm : ∀ p, p.Prime → ∃ n : ℕ, ∀ i, ¬ p ∣ A i * n + B i)
  (v N R : ℕ) : BoundingSieve :=
 zer0 (fun i => A i * zb0 A B) (fun i => A i * v + B i)
  N (zi0 (zb0 A B) R)
  (zbg0 _ _)
  (zel0 A B hA hne hadm R)
noncomputable def zN0 (M R : ℕ) : ℝ :=
 ∑ r ∈ (Finset.Ico 1 R).filter (fun r => Squarefree r ∧ r.Coprime M),
  zbl0 3 r * (scalarLinearY R r) ^ 2
lemma ziL0 (M R : ℕ) :
  zN0 M R =
   ∑ r ∈ (zi0 M R).divisors,
    zbl0 3 r * (scalarLinearY R r) ^ 2 := by
 symm
 apply zem0
 intro u hu
 rw [zbG0 R u hu]
 ring
lemma ziM0 (a : ℕ) (α : ℝ)
  (hα : 0 < α) (hαhalf : α < 1 / 2) :
  ∃ N₀ : ℕ, 4 ≤ N₀ ∧ ∀ N : ℕ, N₀ ≤ N →
   ∀ (A B : Fin 3 → ℕ) (hA : ∀ i, 0 < A i)
    (hne : ∀ i j, i ≠ j → A i * B j ≠ A j * B i)
    (hadm : ∀ p, p.Prime → ∃ n : ℕ, ∀ i, ¬ p ∣ A i * n + B i) (v R : ℕ),
   1 ≤ R → (R : ℝ) ≤ Real.rpow (N : ℝ) α →
   let s := zbR0 A B hA hne hadm v N R
   |(∑ n ∈ Finset.Ico N (2 * N),
     zbb0 (fun i => A i * zb0 A B)
      (fun i => A i * v + B i) s.prodPrimes
      (zc0 s (scalarLinearY R)) n) -
     (N : ℝ) * zN0 (zb0 A B) R| ≤
    (N : ℝ) / (Real.log N) ^ a := by
 obtain ⟨N₀, hN₀, hbound⟩ := ziJ0 a α hα hαhalf
 refine ⟨N₀, hN₀, ?_⟩
 intro N hN A B hA hne hadm v R hRone hR
 let s := zbR0 A B hA hne hadm v N R
 have hsM : s.prodPrimes.Coprime (zb0 A B) :=
  zcz0 _ _
 have hs : ∀ p, p.Prime → p ∣ s.prodPrimes → s.nu p = (3 : ℝ) / p := by
  intro p hp _
  exact zes0 _ _ _ _ _ _ p hp
 have h := hbound N hN A B v R s hsM hs hRone hR (scalarLinearY R)
  (zen0 R) (zbG0 R)
 rw [ziL0]
 exact h
end Erdos964
end
section
namespace Erdos964
open scoped BigOperators
noncomputable def zbt0 (A B : Fin 3 → ℕ) (j : Fin 3)
  (N P : ℕ) (w : ℕ → ℝ) (S : Finset ℕ) : ℝ :=
 ∑ n ∈ (Finset.Ico N (2 * N)).filter (fun n => A j * n + B j ∈ S),
  zbb0 A B P w n
lemma ziN0 (A B : Fin 3 → ℕ) (j : Fin 3)
  (N P : ℕ) (w : ℕ → ℝ) (S : Finset ℕ) :
  zbt0 A B j N P w S =
   ∑ d ∈ P.divisors, ∑ e ∈ P.divisors,
    (zT0 A B j N (Nat.lcm d e) S : ℝ) * (w d * w e) := by
 unfold zbt0
 simp_rw [zeg0]
 rw [Finset.sum_comm]
 apply Finset.sum_congr rfl
 intro d _
 rw [Finset.sum_comm]
 apply Finset.sum_congr rfl
 intro e _
 rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
 congr 2
 unfold zT0 zbE0
 congr 1
 ext n
 simp only [Finset.mem_filter]
 tauto
lemma ziO0 (A B : Fin 3 → ℕ) (j : Fin 3)
  (N P : ℕ) (w : ℕ → ℝ) (S : Finset ℕ) (M E : ℕ → ℝ)
  (hE : ∀ d ∈ P.divisors, ∀ e ∈ P.divisors,
   w d * w e ≠ 0 →
   |(zT0 A B j N (Nat.lcm d e) S : ℝ) - M (Nat.lcm d e)| ≤
    E (Nat.lcm d e)) :
  |zbt0 A B j N P w S -
   ∑ d ∈ P.divisors, ∑ e ∈ P.divisors, M (Nat.lcm d e) * (w d * w e)| ≤
   ∑ d ∈ P.divisors, ∑ e ∈ P.divisors, E (Nat.lcm d e) * |w d * w e| := by
 rw [ziN0, ← Finset.sum_sub_distrib]
 simp_rw [← Finset.sum_sub_distrib, ← sub_mul]
 apply (Finset.abs_sum_le_sum_abs _ _).trans
 apply Finset.sum_le_sum
 intro d hd
 apply (Finset.abs_sum_le_sum_abs _ _).trans
 apply Finset.sum_le_sum
 intro e he
 by_cases hzero : w d * w e = 0
 ·simp only [hzero, mul_zero, abs_zero, le_refl]
 rw [abs_mul]
 exact mul_le_mul_of_nonneg_right (hE d hd e he hzero) (abs_nonneg _)
end Erdos964
end
section
namespace Erdos964
noncomputable def zcf0 (A B : Fin 3 → ℕ)
  (hA : ∀ i, 0 < A i) (hne : ∀ i j, i ≠ j → A i * B j ≠ A j * B i)
  (hadm : ∀ p, p.Prime → ∃ n : ℕ, ∀ i, ¬ p ∣ A i * n + B i)
  (v N R n : ℕ) : ℝ :=
 let s := zbR0 A B hA hne hadm v N R
 zbb0 (fun i => A i * zb0 A B)
  (fun i => A i * v + B i) s.prodPrimes (zc0 s (scalarLinearY R)) n
lemma ziP0 (A B : Fin 3 → ℕ)
  (hA : ∀ i, 0 < A i) (hne : ∀ i j, i ≠ j → A i * B j ≠ A j * B i)
  (hadm : ∀ p, p.Prime → ∃ n : ℕ, ∀ i, ¬ p ∣ A i * n + B i)
  (v N R n : ℕ) : 0 ≤ zcf0 A B hA hne hadm v N R n :=
 zhS0 _ _ _ _ _
noncomputable def zbS0 (A B : Fin 3 → ℕ)
  (hA : ∀ i, 0 < A i) (hne : ∀ i j, i ≠ j → A i * B j ≠ A j * B i)
  (hadm : ∀ p, p.Prime → ∃ n : ℕ, ∀ i, ¬ p ∣ A i * n + B i)
  (v N R : ℕ) : ℝ :=
 ∑ n ∈ Finset.Ico N (2 * N), zcf0 A B hA hne hadm v N R n
noncomputable def zcg0 (A B : Fin 3 → ℕ)
  (hA : ∀ i, 0 < A i) (hne : ∀ i j, i ≠ j → A i * B j ≠ A j * B i)
  (hadm : ∀ p, p.Prime → ∃ n : ℕ, ∀ i, ¬ p ∣ A i * n + B i)
  (j : Fin 3) (v N R : ℕ) (S : Finset ℕ) : ℝ :=
 let s := zbR0 A B hA hne hadm v N R
 zbt0 (fun i => A i * zb0 A B)
  (fun i => A i * v + B i) j N s.prodPrimes
   (zc0 s (scalarLinearY R)) S
lemma ziQ0 (A B : Fin 3 → ℕ)
  (hA : ∀ i, 0 < A i) (hne : ∀ i j, i ≠ j → A i * B j ≠ A j * B i)
  (hadm : ∀ p, p.Prime → ∃ n : ℕ, ∀ i, ¬ p ∣ A i * n + B i)
  (j : Fin 3) (v N R : ℕ) (S : Finset ℕ) :
  zcg0 A B hA hne hadm j v N R S =
   ∑ n ∈ (Finset.Ico N (2 * N)).filter
    (fun n => A j * zb0 A B * n + (A j * v + B j) ∈ S),
     zcf0 A B hA hne hadm v N R n := rfl
end Erdos964
end
section
namespace Erdos964
open BoundedGaps.Maynard MeasureTheory
noncomputable def zch0 (Q : ℕ) (B f : ℝ → ℝ) : ℝ :=
 f Q * B Q - ∫ t in Set.Ioc (1 : ℝ) Q, deriv f t * B t
lemma ziR0 (Q : ℕ) (hQ : 1 ≤ Q)
  (c : ℕ → ℝ) (hc : c 0 = 0) (B f : ℝ → ℝ) (E V : ℝ) (hE : 0 ≤ E)
  (hfdiff : ∀ t ∈ Set.Icc (1 : ℝ) Q, DifferentiableAt ℝ f t)
  (hfint : IntegrableOn (deriv f) (Set.Icc (1 : ℝ) Q))
  (hfnorm : IntegrableOn (fun t => |deriv f t|) (Set.Ioc (1 : ℝ) Q))
  (hmainint : IntegrableOn (fun t => deriv f t * B t) (Set.Ioc (1 : ℝ) Q))
  (happrox : ∀ t ∈ Set.Icc (1 : ℝ) Q, |abelCumulative c t - B t| ≤ E)
  (hvariation : (∫ t in Set.Ioc (1 : ℝ) Q, |deriv f t|) ≤ V) :
  |(∑ n ∈ Finset.Icc 0 Q, f n * c n) - zch0 Q B f| ≤ E * (|f Q| + V) := by
 let A : ℝ → ℝ := abelCumulative c
 have hQR : (1 : ℝ) ≤ Q := by exact_mod_cast hQ
 have hactualint : IntegrableOn (fun t => deriv f t * A t) (Set.Ioc (1 : ℝ) Q) :=
  (integrableOn_mul_sum_Icc (m := 0) c zero_le_one hfint).mono_set Set.Ioc_subset_Icc_self
 have herrorint : IntegrableOn (fun t => deriv f t * (A t - B t)) (Set.Ioc (1 : ℝ) Q) := by
  have h := hactualint.sub hmainint
  convert h using 1
  funext t
  simp only [Pi.sub_apply]
  ring
 have hintegral : |∫ t in Set.Ioc (1 : ℝ) Q, deriv f t * (A t - B t)| ≤ E * V := by
  calc
   _ ≤ ∫ t in Set.Ioc (1 : ℝ) Q, |deriv f t * (A t - B t)| := abs_integral_le_integral_abs
   _ ≤ ∫ t in Set.Ioc (1 : ℝ) Q, |deriv f t| * E := by
    apply integral_mono_ae herrorint.norm (hfnorm.mul_const E)
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    simp only [Real.norm_eq_abs, abs_mul]
    exact mul_le_mul_of_nonneg_left (happrox t ⟨ht.1.le, ht.2⟩) (abs_nonneg _)
   _ = E * (∫ t in Set.Ioc (1 : ℝ) Q, |deriv f t|) := by
    rw [integral_mul_const]
    ring
   _ ≤ E * V := mul_le_mul_of_nonneg_left hvariation hE
 have hendpoint := happrox (Q : ℝ) ⟨hQR, le_rfl⟩
 rw [sum_mul_eq_sub_integral_mul₀' c hc Q hfdiff hfint]
 unfold zch0
 have hsum : (∑ n ∈ Finset.Icc 0 Q, c n) = A Q := by
  simp only [A, abelCumulative, Nat.floor_natCast]
 rw [hsum]
 have hint : (∫ t in Set.Ioc (1 : ℝ) Q, deriv f t * (A t - B t)) =
   (∫ t in Set.Ioc (1 : ℝ) Q, deriv f t * A t) -
    ∫ t in Set.Ioc (1 : ℝ) Q, deriv f t * B t := by
  calc
   _ = ∫ t in Set.Ioc (1 : ℝ) Q, (deriv f t * A t - deriv f t * B t) := by
    apply integral_congr_ae
    filter_upwards [] with t
    ring
   _ = _ := integral_sub hactualint hmainint
 have hid : (f Q * A Q - ∫ t in Set.Ioc (1 : ℝ) Q, deriv f t * A t) -
   (f Q * B Q - ∫ t in Set.Ioc (1 : ℝ) Q, deriv f t * B t) =
   f Q * (A Q - B Q) - ∫ t in Set.Ioc (1 : ℝ) Q, deriv f t * (A t - B t) := by
  rw [hint]
  ring
 change |(f Q * A Q - ∫ t in Set.Ioc (1 : ℝ) Q, deriv f t * A t) -
  (f Q * B Q - ∫ t in Set.Ioc (1 : ℝ) Q, deriv f t * B t)| ≤ _
 rw [hid]
 calc
  _ ≤ |f Q * (A Q - B Q)| + |∫ t in Set.Ioc (1 : ℝ) Q, deriv f t * (A t - B t)| :=
   abs_sub _ _
  _ ≤ |f Q| * E + E * V := by
   rw [abs_mul]
   exact add_le_add (mul_le_mul_of_nonneg_left hendpoint (abs_nonneg _)) hintegral
  _ = _ := by ring
end Erdos964
end
section
namespace Erdos964
open MeasureTheory
lemma ziS0 (Q : ℕ) (hQ : 1 ≤ Q) (B f : ℝ → ℝ)
  (hB1 : B 1 = 0)
  (hfderiv : ∀ t ∈ Set.Icc (1 : ℝ) Q, HasDerivAt f (deriv f t) t)
  (hBderiv : ∀ t ∈ Set.Icc (1 : ℝ) Q, HasDerivAt B (deriv B t) t)
  (hfint : IntervalIntegrable (deriv f) volume 1 Q)
  (hBint : IntervalIntegrable (deriv B) volume 1 Q) :
  zch0 Q B f = ∫ t in (1 : ℝ)..Q, f t * deriv B t := by
 have hQR : (1 : ℝ) ≤ Q := by exact_mod_cast hQ
 have hfU : ∀ t ∈ Set.uIcc (1 : ℝ) Q, HasDerivAt f (deriv f t) t := by
  simpa only [Set.uIcc_of_le hQR] using hfderiv
 have hBU : ∀ t ∈ Set.uIcc (1 : ℝ) Q, HasDerivAt B (deriv B t) t := by
  simpa only [Set.uIcc_of_le hQR] using hBderiv
 have hfcont : ContinuousOn f (Set.uIcc (1 : ℝ) Q) :=
  fun t ht => (hfU t ht).continuousAt.continuousWithinAt
 have hBcont : ContinuousOn B (Set.uIcc (1 : ℝ) Q) :=
  fun t ht => (hBU t ht).continuousAt.continuousWithinAt
 have hparts := intervalIntegral.integral_deriv_mul_eq_sub hfU hBU hfint hBint
 rw [hB1, mul_zero, sub_zero, intervalIntegral.integral_add
  (hfint.mul_continuousOn hBcont) (hBint.continuousOn_mul hfcont)] at hparts
 unfold zch0
 rw [← intervalIntegral.integral_of_le hQR]
 linarith
end Erdos964
end
section
namespace Erdos964
open BoundedGaps.Maynard MeasureTheory
lemma ziT0 (Q : ℕ) (hQ : 1 ≤ Q)
  (c : ℕ → ℝ) (hc : c 0 = 0) (S E : ℝ) (hE : 0 ≤ E) (f : ℝ → ℝ)
  (hderiv : ∀ t ∈ Set.Icc (1 : ℝ) Q, HasDerivAt f (deriv f t) t)
  (hdcont : ContinuousOn (deriv f) (Set.Icc (1 : ℝ) Q))
  (hdneg : ∀ t ∈ Set.Icc (1 : ℝ) Q, deriv f t ≤ 0) (hend : 0 ≤ f Q)
  (happrox : ∀ t ∈ Set.Icc (1 : ℝ) Q, |abelCumulative c t - S * Real.log t| ≤ E) :
  |(∑ n ∈ Finset.Icc 0 Q, f n * c n) - zbA0 Q S f| ≤ E * f 1 := by
 have hQR : (1 : ℝ) ≤ Q := by exact_mod_cast hQ
 have hdint : IntervalIntegrable (deriv f) volume 1 Q :=
  hdcont.intervalIntegrable_of_Icc hQR
 have hnormint : IntegrableOn (fun t => |deriv f t|) (Set.Ioc (1 : ℝ) Q) := by
  have h : IntegrableOn (fun t => ‖deriv f t‖) (Set.Ioc (1 : ℝ) Q) volume :=
   hdcont.norm.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self
  simpa only [Real.norm_eq_abs] using h
 have hmainint : IntegrableOn (fun t => deriv f t * (S * Real.log t))
   (Set.Ioc (1 : ℝ) Q) :=
  (hdcont.mul (continuousOn_const.mul (continuousOn_id.log
   (fun t ht => (zero_lt_one.trans_le ht.1).ne')))).integrableOn_Icc.mono_set
   Set.Ioc_subset_Icc_self
 have hint : (∫ t in (1 : ℝ)..Q, deriv f t) = f Q - f 1 :=
  intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t ht =>
   hderiv t (by simpa only [Set.uIcc_of_le hQR] using ht)) hdint
 have hvariation : (∫ t in Set.Ioc (1 : ℝ) Q, |deriv f t|) ≤ f 1 - f Q := by
  apply le_of_eq
  calc
   _ = ∫ t in (1 : ℝ)..Q, -(deriv f t) := by
    rw [intervalIntegral.integral_of_le hQR]
    apply integral_congr_ae
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    exact abs_of_nonpos (hdneg t ⟨ht.1.le, ht.2⟩)
   _ = _ := by rw [intervalIntegral.integral_neg, hint]; ring
 have h := zdI0 hQ hc hE
  (fun t ht => (hderiv t ht).differentiableAt) hdcont.integrableOn_Icc hnormint hmainint
  happrox hvariation
 have hfactor : |f Q| + (f 1 - f Q) = f 1 := by rw [abs_of_nonneg hend]; ring
 rwa [hfactor] at h
end Erdos964
end
section
namespace Erdos964
open BoundedGaps.Maynard MeasureTheory
lemma ziU0 (Q : ℕ) (hQ : 1 ≤ Q)
  (c : ℕ → ℝ) (hc : c 0 = 0) (S E L : ℝ) (hE : 0 ≤ E)
  (hL : Real.log Q ≤ L) (k : ℕ)
  (happrox : ∀ t ∈ Set.Icc (1 : ℝ) Q, |abelCumulative c t - S * Real.log t| ≤ E) :
  |(∑ n ∈ Finset.Icc 0 Q, (L - Real.log n) ^ k * c n) -
   S / (k + 1) * (L ^ (k + 1) - (L - Real.log Q) ^ (k + 1))| ≤ E * L ^ k := by
 let f : ℝ → ℝ := fun t => (L - Real.log t) ^ k
 have hQR : (1 : ℝ) ≤ Q := by exact_mod_cast hQ
 have hpos (t : ℝ) (ht : t ∈ Set.Icc (1 : ℝ) Q) : 0 < t := zero_lt_one.trans_le ht.1
 have hlogle (t : ℝ) (ht : t ∈ Set.Icc (1 : ℝ) Q) : Real.log t ≤ L :=
  (Real.log_le_log (hpos t ht) ht.2).trans hL
 have hf : ContinuousOn f (Set.Icc (1 : ℝ) Q) :=
  (continuousOn_const.sub (continuousOn_id.log (fun t ht => (hpos t ht).ne'))).pow k
 have hderiv (t : ℝ) (ht : t ∈ Set.Icc (1 : ℝ) Q) :
   HasDerivAt f (-(k : ℝ) * (L - Real.log t) ^ (k - 1) / t) t := by
  have h := ((Real.hasDerivAt_log (hpos t ht).ne').const_sub L).pow k
  simpa only [f, Pi.pow_def, div_eq_mul_inv, mul_neg, neg_mul] using h
 have hdcont : ContinuousOn (deriv f) (Set.Icc (1 : ℝ) Q) := by
  have hformula : ContinuousOn
    (fun t : ℝ => -(k : ℝ) * (L - Real.log t) ^ (k - 1) / t)
    (Set.Icc (1 : ℝ) Q) :=
   (continuousOn_const.mul ((continuousOn_const.sub
    (continuousOn_id.log (fun t ht => (hpos t ht).ne'))).pow (k - 1))).div
    continuousOn_id (fun t ht => (hpos t ht).ne')
  exact hformula.congr (fun t ht => (hderiv t ht).deriv)
 have hdneg (t : ℝ) (ht : t ∈ Set.Icc (1 : ℝ) Q) : deriv f t ≤ 0 := by
  rw [(hderiv t ht).deriv]
  exact div_nonpos_of_nonpos_of_nonneg
   (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (Nat.cast_nonneg k))
    (pow_nonneg (sub_nonneg.mpr (hlogle t ht)) _)) (hpos t ht).le
 have hend : 0 ≤ f Q := pow_nonneg (sub_nonneg.mpr hL) k
 have h := ziT0 Q hQ c hc S E hE f
  (fun t ht => (hderiv t ht).differentiableAt.hasDerivAt) hdcont hdneg hend happrox
 have hmain : zbA0 Q S f =
   S / (k + 1) * (L ^ (k + 1) - (L - Real.log Q) ^ (k + 1)) := by
  rw [zdJ0 hQ hf
   (fun t ht => (hderiv t ht).differentiableAt.hasDerivAt)
   (hdcont.intervalIntegrable_of_Icc hQR)]
  have hSint : IntervalIntegrable (fun t => f t * (S / t)) volume 1 Q :=
   (hf.mul (continuousOn_const.div continuousOn_id
    (fun t ht => (hpos t ht).ne'))).intervalIntegrable_of_Icc hQR
  have hkn : (k : ℝ) + 1 ≠ 0 := by positivity
  have hprim (t : ℝ) (ht : t ∈ Set.uIcc (1 : ℝ) Q) :
    HasDerivAt (fun t : ℝ => -(S / (k + 1)) * (L - Real.log t) ^ (k + 1))
     (f t * (S / t)) t := by
   have ht' : t ∈ Set.Icc (1 : ℝ) Q := by simpa only [Set.uIcc_of_le hQR] using ht
   have hd := (((Real.hasDerivAt_log (hpos t ht').ne').const_sub L).pow (k + 1)).const_mul
    (-(S / (k + 1)))
   simp only [Pi.pow_apply, Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one] at hd
   have hid : -(S / (k + 1)) * (((k : ℝ) + 1) * (L - Real.log t) ^ k * (-t⁻¹)) =
     f t * (S / t) := by
    dsimp only [f]
    field_simp
   rw [hid] at hd
   exact hd
  have hint := intervalIntegral.integral_eq_sub_of_hasDerivAt hprim hSint
  rw [hint]
  simp only [Real.log_one, sub_zero]
  ring
 rw [hmain] at h
 simpa only [f, Real.log_one, sub_zero] using h
end Erdos964
end
section
namespace Erdos964
noncomputable def zL0 (L : ℝ) (j : ℕ) (t : ℝ) : ℝ :=
 (Real.log t) ^ j / L ^ j
lemma zcA0 (L : ℝ) (j : ℕ) (t : ℝ) :
  zL0 L j t = (Real.log t / L) ^ j := (div_pow _ _ _).symm
lemma zcB0 (L : ℝ) (j : ℕ) (t : ℝ) (ht : 0 < t) :
  HasDerivAt (zL0 L j)
   ((j : ℝ) * (Real.log t) ^ (j - 1) / L ^ j / t) t := by
 unfold zL0
 have h := ((Real.hasDerivAt_log ht.ne').pow j).div_const (L ^ j)
 have hid : (j : ℝ) * (Real.log t) ^ (j - 1) * t⁻¹ / L ^ j =
   (j : ℝ) * (Real.log t) ^ (j - 1) / L ^ j / t := by ring
 rw [hid] at h
 simpa only [Pi.pow_def] using h
lemma ziV0 (L : ℝ) (j : ℕ) (Q : ℕ) :
  ContinuousOn (zL0 L j) (Set.Icc (1 : ℝ) Q) :=
 ((continuousOn_id.log (fun _ ht => (zero_lt_one.trans_le ht.1).ne')).pow j).div_const _
lemma zeu0 (L : ℝ) (j : ℕ) (Q : ℕ) :
  ContinuousOn (deriv (zL0 L j)) (Set.Icc (1 : ℝ) Q) := by
 have hformula : ContinuousOn
   (fun t : ℝ => (j : ℝ) * (Real.log t) ^ (j - 1) / L ^ j / t)
   (Set.Icc (1 : ℝ) Q) :=
  ((continuousOn_const.mul ((continuousOn_id.log
   (fun t ht => (zero_lt_one.trans_le ht.1).ne')).pow (j - 1))).div_const _).div
   continuousOn_id (fun t ht => (zero_lt_one.trans_le ht.1).ne')
 exact hformula.congr (fun t ht =>
  (zcB0 L j t (zero_lt_one.trans_le ht.1)).deriv)
lemma zev0 (L : ℝ) (hL : 0 < L) (j : ℕ) (t : ℝ)
  (ht : 1 ≤ t) (htL : Real.log t ≤ L) :
  0 ≤ zL0 L j t ∧ zL0 L j t ≤ 1 := by
 rw [zcA0]
 have hratio : 0 ≤ Real.log t / L := div_nonneg (Real.log_nonneg ht) hL.le
 exact ⟨pow_nonneg hratio _, pow_le_one₀ hratio ((div_le_one hL).mpr htL)⟩
lemma ziW0 (L : ℝ) (hL : 0 ≤ L) (j : ℕ) (t : ℝ)
  (ht : 1 ≤ t) : 0 ≤ deriv (zL0 L j) t := by
 rw [(zcB0 L j t (zero_lt_one.trans_le ht)).deriv]
 have hlog := Real.log_nonneg ht
 positivity
end Erdos964
end
section
namespace Erdos964
open MeasureTheory
lemma ziX0 (Q : ℕ) (hQ : 1 ≤ Q)
  (c L : ℝ) (κ j : ℕ) (hκ : 0 < κ) :
  zch0 Q (fun t => c * (Real.log t) ^ κ) (zL0 L j) =
   c * κ / ((κ + j : ℕ) : ℝ) * (Real.log Q) ^ (κ + j) / L ^ j := by
 let B : ℝ → ℝ := fun t => c * (Real.log t) ^ κ
 let f := zL0 L j
 have hQR : (1 : ℝ) ≤ Q := by exact_mod_cast hQ
 have hpos (t : ℝ) (ht : t ∈ Set.Icc (1 : ℝ) Q) : 0 < t := zero_lt_one.trans_le ht.1
 have hBderiv (t : ℝ) (ht : t ∈ Set.Icc (1 : ℝ) Q) :
   HasDerivAt B (c * κ * (Real.log t) ^ (κ - 1) / t) t := by
  have h := ((Real.hasDerivAt_log (hpos t ht).ne').pow κ).const_mul c
  have hid : c * ((κ : ℝ) * (Real.log t) ^ (κ - 1) * t⁻¹) =
    c * κ * (Real.log t) ^ (κ - 1) / t := by ring
  rw [hid] at h
  simpa only [B, Pi.pow_apply] using h
 have hBcont : ContinuousOn (deriv B) (Set.Icc (1 : ℝ) Q) := by
  have hformula : ContinuousOn (fun t => c * κ * (Real.log t) ^ (κ - 1) / t)
    (Set.Icc (1 : ℝ) Q) :=
   (continuousOn_const.mul ((continuousOn_id.log
    (fun t ht => (hpos t ht).ne')).pow (κ - 1))).div continuousOn_id
    (fun t ht => (hpos t ht).ne')
  exact hformula.congr (fun t ht => (hBderiv t ht).deriv)
 have hfcont := ziV0 L j Q
 have hfderivcont := zeu0 L j Q
 have hB1 : B 1 = 0 := by simp only [B, Real.log_one, zero_pow hκ.ne', mul_zero]
 rw [ziS0 Q hQ B f hB1
  (fun t ht => (zcB0 L j t (hpos t ht)).differentiableAt.hasDerivAt)
  (fun t ht => (hBderiv t ht).differentiableAt.hasDerivAt)
  (hfderivcont.intervalIntegrable_of_Icc hQR) (hBcont.intervalIntegrable_of_Icc hQR)]
 have hint : IntervalIntegrable (fun t => f t * deriv B t) volume 1 Q :=
  (hfcont.mul hBcont).intervalIntegrable_of_Icc hQR
 have hκj : κ + j ≠ 0 := by omega
 have hκjR : ((κ + j : ℕ) : ℝ) ≠ 0 := by exact_mod_cast hκj
 have hprimitive (t : ℝ) (ht : t ∈ Set.uIcc (1 : ℝ) Q) :
   HasDerivAt (fun t => (c * κ / ((κ + j : ℕ) : ℝ) / L ^ j) * (Real.log t) ^ (κ + j))
    (f t * deriv B t) t := by
  have ht' : t ∈ Set.Icc (1 : ℝ) Q := by simpa only [Set.uIcc_of_le hQR] using ht
  have h := ((Real.hasDerivAt_log (hpos t ht').ne').pow (κ + j)).const_mul
   (c * κ / ((κ + j : ℕ) : ℝ) / L ^ j)
  have hid : (c * κ / ((κ + j : ℕ) : ℝ) / L ^ j) *
    (((κ + j : ℕ) : ℝ) * (Real.log t) ^ (κ + j - 1) * t⁻¹) = f t * deriv B t := by
   rw [(hBderiv t ht').deriv]
   dsimp only [f, zL0]
   rw [show κ + j - 1 = j + (κ - 1) by omega, pow_add]
   field_simp [hκjR]
  rw [hid] at h
  simpa only [Pi.pow_apply] using h
 rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hprimitive hint]
 simp only [Real.log_one, zero_pow hκj, mul_zero, sub_zero]
 ring
end Erdos964
end
section
namespace Erdos964
open BoundedGaps.Maynard
lemma ziY0 (c : ℕ → ℝ) (hc : c 0 = 0)
  (S E : ℝ) (hS : 0 ≤ S) (hE : 0 ≤ E)
  (happrox : ∀ t : ℝ, 1 ≤ t → |abelCumulative c t - S * Real.log t| ≤ E)
  (x : ℝ) (hx : 1 ≤ x) (k : ℕ) :
  |(∑ n ∈ Finset.Icc 0 ⌊x⌋₊, (Real.log x - Real.log n) ^ k * c n) -
   S / (k + 1) * (Real.log x) ^ (k + 1)| ≤ (E + S) * (1 + Real.log x) ^ k := by
 let Q := ⌊x⌋₊
 let L := Real.log x
 let q := Real.log (Q : ℝ)
 have hQ : 1 ≤ Q := (Nat.one_le_floor_iff x).mpr hx
 have hQpos : (0 : ℝ) < Q := by exact_mod_cast hQ
 have hxpos : 0 < x := zero_lt_one.trans_le hx
 have hqL : q ≤ L := Real.log_le_log hQpos (Nat.floor_le hxpos.le)
 have hL : 0 ≤ L := Real.log_nonneg hx
 have hgap : 0 ≤ L - q ∧ L - q ≤ 1 := by
  have hfloor := zcr0 hx
  have hlog2 : Real.log 2 ≤ 1 := by
   have h := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
   norm_num at h
   exact h
  have hdiff : |q - L| = L - q := by rw [abs_of_nonpos (sub_nonpos.mpr hqL)]; ring
  change |q - L| ≤ Real.log 2 at hfloor
  rw [hdiff] at hfloor
  exact ⟨sub_nonneg.mpr hqL, hfloor.trans hlog2⟩
 have hAbel := ziU0 Q hQ c hc S E L hE hqL k
  (fun t ht => happrox t ht.1)
 have hkn : (1 : ℝ) ≤ (k : ℝ) + 1 := le_add_of_nonneg_left (Nat.cast_nonneg k)
 have hden : 0 ≤ S / ((k : ℝ) + 1) := by positivity
 have htail : |S / ((k : ℝ) + 1) * (L ^ (k + 1) - (L - q) ^ (k + 1)) -
   S / ((k : ℝ) + 1) * L ^ (k + 1)| ≤ S := by
  rw [show S / ((k : ℝ) + 1) * (L ^ (k + 1) - (L - q) ^ (k + 1)) -
    S / ((k : ℝ) + 1) * L ^ (k + 1) =
    -(S / ((k : ℝ) + 1) * (L - q) ^ (k + 1)) by ring,
   abs_neg, abs_of_nonneg (mul_nonneg hden (pow_nonneg hgap.1 _))]
  calc
   _ ≤ S / ((k : ℝ) + 1) * 1 := mul_le_mul_of_nonneg_left
    (pow_le_one₀ hgap.1 hgap.2) hden
   _ ≤ S := by rw [mul_one]; exact div_le_self hS hkn
 have htotal := (abs_sub_le
  (∑ n ∈ Finset.Icc 0 Q, (L - Real.log n) ^ k * c n)
  (S / ((k : ℝ) + 1) * (L ^ (k + 1) - (L - q) ^ (k + 1)))
  (S / ((k : ℝ) + 1) * L ^ (k + 1))).trans (add_le_add hAbel htail)
 have hpow : L ^ k ≤ (1 + L) ^ k := pow_le_pow_left₀ hL (by linarith) k
 have hone : 1 ≤ (1 + L) ^ k := one_le_pow₀ (by linarith : 1 ≤ 1 + L)
 calc
  _ ≤ E * L ^ k + S := htotal
  _ ≤ (E + S) * (1 + L) ^ k := by
   nlinarith [mul_le_mul_of_nonneg_left hpow hE, mul_le_mul_of_nonneg_left hone hS]
  _ = _ := rfl
end Erdos964
end
section
namespace Erdos964
open scoped BigOperators
open BoundedGaps.Maynard UniqueFactorizationMonoid
lemma ziZ0 (M r : ℕ) (hM : M ≠ 0) :
  r.Coprime (radical M) ↔ r.Coprime M := by
 constructor
 ·intro h
  exact (h.pow_right M).coprime_dvd_right (Nat.dvd_radical_pow_self hM)
 ·exact fun h => h.coprime_dvd_right radical_dvd_self
lemma zcC0 (M : ℕ) (hM : 0 < M) :
  (M.totient : ℝ) / M = ∏ p ∈ M.primeFactors, (1 - (p : ℝ)⁻¹) := by
 have h := congrArg (fun q : ℚ => (q : ℝ)) (Nat.totient_eq_mul_prod_factors M)
 norm_num only [Rat.cast_natCast, Rat.cast_mul, Rat.cast_prod, Rat.cast_sub,
  Rat.cast_one, Rat.cast_inv] at h
 have hM0 : (M : ℝ) ≠ 0 := by exact_mod_cast hM.ne'
 rw [h]
 field_simp
lemma zja0 (M : ℕ) (hM : 0 < M) :
  za0 (radical M) = za0 M := by
 unfold za0
 rw [zcC0 _ (Nat.radical_pos M),
  zcC0 M hM, Nat.primeFactors_radical]
lemma zjb0 (M r : ℕ) (hcop : M.Coprime r) :
  zu0 (M * r) = zu0 M + zu0 r := by
 unfold zu0
 rw [hcop.primeFactors_mul, Finset.sum_union hcop.disjoint_primeFactors]
lemma zjc0 (M r : ℕ) (hcop : M.Coprime r) :
  za0 (M * r) = za0 M * za0 r := by
 unfold za0
 rw [Nat.totient_mul hcop, Nat.cast_mul, Nat.cast_mul]
 ring
lemma zjd0 (M r : ℕ) (hr : 0 < r) (hcop : M.Coprime r) :
  ((r : ℝ) / r.totient) * za0 (M * r) = za0 M := by
 rw [zjc0 M r hcop]
 unfold za0
 have hr0 : (r : ℝ) ≠ 0 := by exact_mod_cast hr.ne'
 have hphi : (r.totient : ℝ) ≠ 0 := by exact_mod_cast (Nat.totient_pos.mpr hr).ne'
 field_simp
end Erdos964
end
section
namespace Erdos964
open BoundedGaps.Maynard
lemma zje0 (W : ℕ) (hW : Squarefree W) :
  ∃ E : ℝ, 0 ≤ E ∧ ∀ Q : ℕ, 1 ≤ Q →
   |zQ0 W Q - za0 W * Real.log Q| ≤ E := by
 let δ := za0 W
 let C := 2 * (W.divisors.card : ℝ) + Real.log 2 *
  (∑ d ∈ W.divisors, (1 : ℝ) / d) +
  |δ * (Real.eulerMascheroniConstant + zbO0 W)|
 let B := ∑ q ∈ Finset.range W, |zQ0 W q - δ * Real.log q|
 have hC : 0 ≤ C := by dsimp [C]; positivity
 have hB : 0 ≤ B := Finset.sum_nonneg (fun _ _ => abs_nonneg _)
 refine ⟨C + B, add_nonneg hC hB, ?_⟩
 intro Q hQ
 by_cases hWQ : W ≤ Q
 ·have hW0 := Nat.pos_of_ne_zero hW.ne_zero
  have hbase := zgf0 hW0 hW hWQ
  have hQR : (1 : ℝ) ≤ Q := by exact_mod_cast hQ
  have hdiv : 2 * (W.divisors.card : ℝ) / Q ≤ 2 * W.divisors.card :=
   div_le_self (by positivity) hQR
  have hmain : zbz0 W Q - δ * Real.log Q =
    δ * (Real.eulerMascheroniConstant + zbO0 W) := by
   unfold zbz0
   dsimp only [δ]
   ring
  have h := (abs_sub_le (zQ0 W Q) (zbz0 W Q)
   (δ * Real.log Q)).trans (add_le_add hbase le_rfl)
  rw [hmain] at h
  change |zQ0 W Q - δ * Real.log Q| ≤ _
  calc
   _ ≤ C := by dsimp only [C]; linarith
   _ ≤ C + B := le_add_of_nonneg_right hB
 ·have hmem : Q ∈ Finset.range W := Finset.mem_range.mpr (by omega)
  have hsingle := Finset.single_le_sum (f := fun q =>
   |zQ0 W q - δ * Real.log q|) (fun _ _ => abs_nonneg _) hmem
  exact hsingle.trans (le_add_of_nonneg_left hC)
lemma zjf0 (M : ℕ) (hM : 0 < M) :
  ∃ E : ℝ, 0 ≤ E ∧ ∀ Q : ℕ, 1 ≤ Q →
   |zQ0 M Q - za0 M * Real.log Q| ≤ E := by
 obtain ⟨E, hE, hbound⟩ := zje0
  (UniqueFactorizationMonoid.radical M) UniqueFactorizationMonoid.squarefree_radical
 refine ⟨E, hE, ?_⟩
 intro Q hQ
 have hsum : zQ0 (UniqueFactorizationMonoid.radical M) Q =
   zQ0 M Q := by
  unfold zQ0
  simp only [ziZ0 M _ hM.ne']
 simpa only [hsum, zja0 M hM] using hbound Q hQ
lemma zjg0 (M : ℕ) (t : ℝ) :
  abelCumulative (zn0 M) t = zQ0 M ⌊t⌋₊ := by
 classical
 unfold abelCumulative zQ0
 rw [Finset.sum_filter]
 have hinterval (Q : ℕ) : Finset.Icc 0 Q = insert 0 (Finset.Icc 1 Q) := by
  ext n
  simp only [Finset.mem_Icc, Finset.mem_insert]
  omega
 rw [hinterval, Finset.sum_insert (by simp)]
 simp only [ArithmeticFunction.map_zero, zero_add]
 apply Finset.sum_congr rfl
 intro n hn
 rw [zbZ0, if_neg (by have := (Finset.mem_Icc.mp hn).1; omega)]
lemma zew0 (M : ℕ) (hM : 0 < M) :
  ∃ E : ℝ, 0 ≤ E ∧ ∀ t : ℝ, 1 ≤ t →
   |abelCumulative (zn0 M) t -
    za0 M * Real.log t| ≤ E := by
 obtain ⟨E, hE, hbound⟩ := zjf0 M hM
 let δ := za0 M
 have hδ : 0 ≤ δ := by dsimp [δ, za0]; positivity
 refine ⟨E + δ * Real.log 2, by positivity, ?_⟩
 intro t ht
 have hQ : 1 ≤ ⌊t⌋₊ := (Nat.one_le_floor_iff t).mpr ht
 have hfloor : |δ * Real.log (⌊t⌋₊ : ℕ) - δ * Real.log t| ≤ δ * Real.log 2 := by
  rw [← mul_sub, abs_mul, abs_of_nonneg hδ]
  exact mul_le_mul_of_nonneg_left (zcr0 ht) hδ
 rw [zjg0]
 exact (abs_sub_le _ (δ * Real.log (⌊t⌋₊ : ℕ)) _).trans (add_le_add (hbound _ hQ) hfloor)
end Erdos964
end
section
namespace Erdos964
open BoundedGaps.Maynard
lemma zcD0 (f : ArithmeticFunction ℝ) (x : ℝ) :
  abelCumulative f x = ∑ n ∈ Finset.Ioc 0 ⌊x⌋₊, f n := by
 unfold abelCumulative
 have hinterval (Q : ℕ) : Finset.Icc 0 Q = insert 0 (Finset.Ioc 0 Q) := by
  ext n
  simp only [Finset.mem_Icc, Finset.mem_insert, Finset.mem_Ioc]
  omega
 rw [hinterval, Finset.sum_insert (by simp)]
 simp only [ArithmeticFunction.map_zero, zero_add]
lemma zex0 (f g : ArithmeticFunction ℝ) (x : ℝ) :
  abelCumulative (f * g : ArithmeticFunction ℝ) x =
   ∑ n ∈ Finset.Ioc 0 ⌊x⌋₊, f n * abelCumulative g (x / n) := by
 rw [zcD0, ArithmeticFunction.sum_Ioc_mul_eq_sum_sum]
 apply Finset.sum_congr rfl
 intro n hn
 rw [zcD0, Nat.floor_div_natCast]
lemma zey0 (M n : ℕ) : 0 ≤ zn0 M n := by
 rw [zbZ0]
 split_ifs <;> positivity
lemma zjh0 (M k : ℕ) (x : ℝ) :
  abelCumulative (zn0 M ^ (k + 1) : ArithmeticFunction ℝ) x =
   ∑ n ∈ Finset.Ioc 0 ⌊x⌋₊, zn0 M n *
    abelCumulative (zn0 M ^ k : ArithmeticFunction ℝ) (x / n) := by
 rw [pow_succ', zex0]
end Erdos964
end
section
namespace Erdos964
open BoundedGaps.Maynard
lemma zez0 (x : ℝ) (hx : 1 ≤ x) (n : ℕ)
  (hn : n ∈ Finset.Ioc 0 ⌊x⌋₊) :
  1 ≤ x / n ∧ 0 ≤ Real.log (x / n) ∧ Real.log (x / n) ≤ Real.log x := by
 have hn0 := (Finset.mem_Ioc.mp hn).1
 have hnpos : (0 : ℝ) < n := by exact_mod_cast hn0
 have hnx : (n : ℝ) ≤ x := (Nat.cast_le.mpr (Finset.mem_Ioc.mp hn).2).trans
  (Nat.floor_le (zero_le_one.trans hx))
 have hquot : 1 ≤ x / n := (le_div_iff₀ hnpos).mpr (by simpa only [one_mul] using hnx)
 have hquotle : x / n ≤ x := div_le_self (zero_le_one.trans hx) (by exact_mod_cast hn0)
 exact ⟨hquot, Real.log_nonneg hquot,
  Real.log_le_log (zero_lt_one.trans_le hquot) hquotle⟩
lemma zji0 (M : ℕ) (hM : 0 < M) :
  ∃ B : ℝ, 0 ≤ B ∧
   (∀ x : ℝ, 1 ≤ x → abelCumulative (zn0 M) x ≤ B * (1 + Real.log x)) ∧
   ∀ (k : ℕ) (x : ℝ), 1 ≤ x →
   |(∑ n ∈ Finset.Ioc 0 ⌊x⌋₊, zn0 M n * (Real.log (x / n)) ^ k) -
    za0 M / (k + 1) * (Real.log x) ^ (k + 1)| ≤
    B * (1 + Real.log x) ^ k := by
 obtain ⟨E, hE, hmean⟩ := zew0 M hM
 let δ := za0 M
 have hδ : 0 ≤ δ := by dsimp [δ, za0]; positivity
 refine ⟨E + δ, add_nonneg hE hδ, ?_, ?_⟩
 ·intro x hx
  have h := (le_abs_self _).trans (hmean x hx)
  have hlog := Real.log_nonneg hx
  nlinarith
 ·intro k x hx
  have h := ziY0 (zn0 M)
   ArithmeticFunction.map_zero δ E hδ hE hmean x hx k
  have hsum : (∑ n ∈ Finset.Icc 0 ⌊x⌋₊,
    (Real.log x - Real.log n) ^ k * zn0 M n) =
    ∑ n ∈ Finset.Ioc 0 ⌊x⌋₊, zn0 M n * (Real.log (x / n)) ^ k := by
   have hinterval (Q : ℕ) : Finset.Icc 0 Q = insert 0 (Finset.Ioc 0 Q) := by
    ext n
    simp only [Finset.mem_Icc, Finset.mem_insert, Finset.mem_Ioc]
    omega
   rw [hinterval, Finset.sum_insert (by simp)]
   simp only [ArithmeticFunction.map_zero, mul_zero, zero_add]
   apply Finset.sum_congr rfl
   intro n hn
   have hn0 := (Finset.mem_Ioc.mp hn).1
   rw [Real.log_div (zero_lt_one.trans_le hx).ne' (by exact_mod_cast hn0.ne')]
   ring
  rwa [hsum] at h
end Erdos964
end
section
namespace Erdos964
open BoundedGaps.Maynard
lemma zeA0 (M : ℕ) (hM : 0 < M) (k : ℕ) :
  ∃ C : ℝ, 0 ≤ C ∧ ∀ x : ℝ, 1 ≤ x →
   |abelCumulative (zn0 M ^ (k + 1) : ArithmeticFunction ℝ) x -
    za0 M ^ (k + 1) / (Nat.factorial (k + 1) : ℝ) *
     (Real.log x) ^ (k + 1)| ≤ C * (1 + Real.log x) ^ k := by
 let δ := za0 M
 have hδ : 0 ≤ δ := by dsimp [δ, za0]; positivity
 obtain ⟨B, hB, htotal, hmoment⟩ := zji0 M hM
 induction k with
 | zero =>
   obtain ⟨E, hE, hmean⟩ := zew0 M hM
   refine ⟨E, hE, ?_⟩
   intro x hx
   simpa only [Nat.zero_add, pow_one, Nat.factorial_one, Nat.cast_one,
    div_one, pow_zero, mul_one] using hmean x hx
 | succ k ih =>
   obtain ⟨C, hC, hmean⟩ := ih
   let c := δ ^ (k + 1) / (Nat.factorial (k + 1) : ℝ)
   have hc : 0 ≤ c := by dsimp [c]; positivity
   refine ⟨(C + c) * B, by positivity, ?_⟩
   intro x hx
   let T := (1 + Real.log x) ^ (k + 1)
   let V := ∑ n ∈ Finset.Ioc 0 ⌊x⌋₊,
    zn0 M n * (Real.log (x / n)) ^ (k + 1)
   have hlog : 0 ≤ Real.log x := Real.log_nonneg hx
   have hpoint (n : ℕ) (hn : n ∈ Finset.Ioc 0 ⌊x⌋₊) :
     |zn0 M n *
      abelCumulative (zn0 M ^ (k + 1) : ArithmeticFunction ℝ) (x / n) -
      zn0 M n * (c * (Real.log (x / n)) ^ (k + 1))| ≤
     zn0 M n * (C * (1 + Real.log x) ^ k) := by
    obtain ⟨hq, hqlog, hqlogle⟩ := zez0 x hx n hn
    rw [← mul_sub, abs_mul, abs_of_nonneg (zey0 M n)]
    refine mul_le_mul_of_nonneg_left ((hmean (x / n) hq).trans ?_)
     (zey0 M n)
    exact mul_le_mul_of_nonneg_left
     (pow_le_pow_left₀ (by linarith) (by linarith) k) hC
   have herror :
     |abelCumulative (zn0 M ^ ((k + 1) + 1) : ArithmeticFunction ℝ) x -
      c * V| ≤ C * B * T := by
    rw [zjh0]
    have hid : c * V = ∑ n ∈ Finset.Ioc 0 ⌊x⌋₊,
      zn0 M n * (c * (Real.log (x / n)) ^ (k + 1)) := by
     dsimp only [V]
     rw [Finset.mul_sum]
     apply Finset.sum_congr rfl
     intro n hn
     ring
    rw [hid, ← Finset.sum_sub_distrib]
    calc
     _ ≤ ∑ n ∈ Finset.Ioc 0 ⌊x⌋₊,
       |zn0 M n *
        abelCumulative (zn0 M ^ (k + 1) : ArithmeticFunction ℝ) (x / n) -
        zn0 M n * (c * (Real.log (x / n)) ^ (k + 1))| :=
      Finset.abs_sum_le_sum_abs _ _
     _ ≤ ∑ n ∈ Finset.Ioc 0 ⌊x⌋₊,
       zn0 M n * (C * (1 + Real.log x) ^ k) :=
      Finset.sum_le_sum hpoint
     _ = abelCumulative (zn0 M) x * (C * (1 + Real.log x) ^ k) := by
      rw [zcD0, Finset.sum_mul]
     _ ≤ (B * (1 + Real.log x)) * (C * (1 + Real.log x) ^ k) :=
      mul_le_mul_of_nonneg_right (htotal x hx) (by positivity)
     _ = C * B * T := by dsimp only [T]; rw [pow_succ]; ring
   have hmoment' : |c * V - c * (δ / ((k + 1 : ℕ) + 1) *
     (Real.log x) ^ ((k + 1) + 1))| ≤ c * B * T := by
    rw [← mul_sub, abs_mul, abs_of_nonneg hc]
    simpa only [T, mul_assoc] using mul_le_mul_of_nonneg_left (hmoment (k + 1) x hx) hc
   have hconstant : c * (δ / ((k + 1 : ℕ) + 1)) =
     δ ^ ((k + 1) + 1) / (Nat.factorial ((k + 1) + 1) : ℝ) := by
    dsimp only [c]
    rw [Nat.factorial_succ (k + 1), Nat.cast_mul, pow_succ δ (k + 1)]
    simp only [Nat.cast_add, Nat.cast_one, div_eq_mul_inv, mul_inv_rev]
    ring
   have hcombined := (abs_sub_le
    (abelCumulative (zn0 M ^ ((k + 1) + 1) : ArithmeticFunction ℝ) x)
    (c * V) (c * (δ / ((k + 1 : ℕ) + 1) * (Real.log x) ^ ((k + 1) + 1)))).trans
    (add_le_add herror hmoment')
   rw [← mul_assoc c, hconstant] at hcombined
   calc
    _ ≤ C * B * T + c * B * T := hcombined
    _ = (C + c) * B * (1 + Real.log x) ^ (k + 1) := by dsimp only [T]; ring
end Erdos964
end
section
namespace Erdos964
open BoundedGaps.Maynard Filter
open scoped Topology
lemma zjj0 (F : ℝ → ℝ) (c C : ℝ) (hC : 0 ≤ C)
  (k : ℕ)
  (herror : ∀ x : ℝ, 1 ≤ x →
   |F x - c * (Real.log x) ^ (k + 1)| ≤ C * (1 + Real.log x) ^ k) :
  Tendsto (fun x : ℝ => F x / (Real.log x) ^ (k + 1)) atTop (𝓝 c) := by
 apply tendsto_iff_norm_sub_tendsto_zero.mpr
 have hbound : ∀ᶠ x : ℝ in atTop,
   ‖F x / (Real.log x) ^ (k + 1) - c‖ ≤ C * 2 ^ k / Real.log x := by
  filter_upwards [eventually_ge_atTop (1 : ℝ),
   Real.tendsto_log_atTop.eventually (eventually_ge_atTop (1 : ℝ))] with x hx hlog
  have hlogpos : 0 < Real.log x := zero_lt_one.trans_le hlog
  have hid : F x / (Real.log x) ^ (k + 1) - c =
    (F x - c * (Real.log x) ^ (k + 1)) / (Real.log x) ^ (k + 1) := by
   field_simp
  rw [Real.norm_eq_abs, hid, abs_div, abs_of_pos (pow_pos hlogpos _)]
  calc
   _ ≤ C * (1 + Real.log x) ^ k / (Real.log x) ^ (k + 1) :=
    div_le_div_of_nonneg_right (herror x hx) (by positivity)
   _ ≤ C * (2 * Real.log x) ^ k / (Real.log x) ^ (k + 1) :=
    div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
     (pow_le_pow_left₀ (by positivity) (by linarith) k) hC) (by positivity)
   _ = C * 2 ^ k / Real.log x := by
    rw [mul_pow, pow_succ]
    field_simp
 exact squeeze_zero' (Eventually.of_forall (fun x => norm_nonneg _)) hbound
  (Real.tendsto_log_atTop.const_div_atTop (C * 2 ^ k))
lemma zjk0 (M : ℕ) (hM : 0 < M) (k : ℕ) :
  Tendsto (fun x : ℝ =>
   abelCumulative (zn0 M ^ (k + 1) : ArithmeticFunction ℝ) x /
    (Real.log x) ^ (k + 1)) atTop
   (𝓝 (za0 M ^ (k + 1) / (Nat.factorial (k + 1) : ℝ))) := by
 obtain ⟨C, hC, herror⟩ := zeA0 M hM k
 exact zjj0 _ _ C hC k herror
lemma zjl0 (F : ℝ → ℝ) (c C : ℝ) (hC : 0 ≤ C) (k : ℕ)
  (x : ℝ) (hx : 1 ≤ x)
  (herror : |F x - c * (Real.log x) ^ (k + 1)| ≤ C * (1 + Real.log x) ^ k) :
  |F x| ≤ (C + |c|) * (1 + Real.log x) ^ (k + 1) := by
 have hlog := Real.log_nonneg hx
 have hbase : 1 ≤ 1 + Real.log x := by linarith
 have hpow1 : (1 + Real.log x) ^ k ≤ (1 + Real.log x) ^ (k + 1) :=
  pow_le_pow_right₀ hbase (by omega)
 have hpow2 : (Real.log x) ^ (k + 1) ≤ (1 + Real.log x) ^ (k + 1) :=
  pow_le_pow_left₀ hlog (by linarith) _
 have h := abs_sub_le (F x) (c * (Real.log x) ^ (k + 1)) 0
 simp only [sub_zero, abs_mul, abs_of_nonneg (pow_nonneg hlog (k + 1))] at h
 nlinarith [mul_le_mul_of_nonneg_left hpow1 hC,
  mul_le_mul_of_nonneg_left hpow2 (abs_nonneg c)]
end Erdos964
end
section
namespace Erdos964
open BoundedGaps.Maynard Filter
open scoped Topology
lemma zeB0 (a : ℝ) (ha : 0 < a) :
  Tendsto (fun x : ℝ => Real.log (x / a) / Real.log x) atTop (𝓝 1) := by
 have h : Tendsto (fun x : ℝ => 1 - Real.log a / Real.log x) atTop (𝓝 1) := by
  simpa only [sub_zero] using
   tendsto_const_nhds.sub (Real.tendsto_log_atTop.const_div_atTop (Real.log a))
 apply h.congr'
 filter_upwards [eventually_gt_atTop (0 : ℝ),
  Real.tendsto_log_atTop.eventually (eventually_gt_atTop (0 : ℝ))] with x hx hlog
 rw [Real.log_div hx.ne' ha.ne']
 field_simp
lemma zjm0 (G : ℝ → ℝ) (c : ℝ) (m : ℕ)
  (hG : Tendsto (fun x : ℝ => G x / (Real.log x) ^ m) atTop (𝓝 c))
  (a : ℝ) (ha : 0 < a) :
  Tendsto (fun x : ℝ => G (x / a) / (Real.log x) ^ m) atTop (𝓝 c) := by
 have hquot : Tendsto (fun x : ℝ => x / a) atTop atTop := tendsto_id.atTop_div_const ha
 have hprod := (hG.comp hquot).mul ((zeB0 a ha).pow m)
 simp only [one_pow, mul_one] at hprod
 apply hprod.congr'
 filter_upwards [(Real.tendsto_log_atTop.comp hquot).eventually
  (eventually_gt_atTop (0 : ℝ))] with x hx
 change 0 < Real.log (x / a) at hx
 simp only [Function.comp_apply]
 rw [div_pow]
 field_simp [hx.ne']
lemma zjn0 (f g : ArithmeticFunction ℝ) (m : ℕ) (c B : ℝ)
  (hB : 0 ≤ B) (hf : Summable (fun n : ℕ => |f n|))
  (hlimit : Tendsto (fun x : ℝ => abelCumulative g x / (Real.log x) ^ m) atTop (𝓝 c))
  (hbound : ∀ x : ℝ, 1 ≤ x → |abelCumulative g x| ≤ B * (1 + Real.log x) ^ m) :
  Tendsto (fun x : ℝ => abelCumulative (f * g : ArithmeticFunction ℝ) x /
   (Real.log x) ^ m) atTop (𝓝 ((∑' n : ℕ, f n) * c)) := by
 classical
 let F : ℝ → ℕ → ℝ := fun x n => if n ∈ Finset.Ioc 0 ⌊x⌋₊ then
  f n * abelCumulative g (x / n) / (Real.log x) ^ m else 0
 have hpoint (n : ℕ) : Tendsto (fun x : ℝ => F x n) atTop (𝓝 (f n * c)) := by
  by_cases hn : n = 0
  ·subst n
   simp only [F, Finset.mem_Ioc, lt_self_iff_false, false_and, ite_false,
    ArithmeticFunction.map_zero, zero_mul]
   exact tendsto_const_nhds
  ·have hnpos : (0 : ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero hn
   have h := (zjm0 (abelCumulative g) c m hlimit n hnpos).const_mul
    (f n)
   apply h.congr'
   filter_upwards [eventually_ge_atTop (n : ℝ)] with x hx
   have hmem : n ∈ Finset.Ioc 0 ⌊x⌋₊ := Finset.mem_Ioc.mpr
    ⟨Nat.pos_of_ne_zero hn, (Nat.le_floor_iff (hnpos.le.trans hx)).mpr hx⟩
   dsimp only [F]
   rw [if_pos hmem]
   ring
 have hdom : ∀ᶠ x : ℝ in atTop, ∀ n : ℕ, ‖F x n‖ ≤ |f n| * (B * 2 ^ m) := by
  filter_upwards [eventually_ge_atTop (1 : ℝ),
   Real.tendsto_log_atTop.eventually (eventually_ge_atTop (1 : ℝ))] with x hx hlog n
  dsimp only [F]
  split_ifs with hn
  ·obtain ⟨hq, hqlog, hqlogle⟩ := zez0 x hx n hn
   have hlogpos : 0 < Real.log x := zero_lt_one.trans_le hlog
   have hkernel : |abelCumulative g (x / n)| / (Real.log x) ^ m ≤ B * 2 ^ m := by
    calc
     _ ≤ B * (1 + Real.log (x / n)) ^ m / (Real.log x) ^ m :=
      div_le_div_of_nonneg_right (hbound _ hq) (by positivity)
     _ ≤ B * (2 * Real.log x) ^ m / (Real.log x) ^ m :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
       (pow_le_pow_left₀ (by linarith) (by linarith) m) hB) (by positivity)
     _ = B * 2 ^ m := by rw [mul_pow]; field_simp
   rw [Real.norm_eq_abs, abs_div, abs_mul, abs_of_pos (pow_pos hlogpos m), mul_div_assoc]
   exact mul_le_mul_of_nonneg_left hkernel (abs_nonneg _)
  ·simp only [norm_zero]
   positivity
 have hsum := tendsto_tsum_of_dominated_convergence (hf.mul_right (B * 2 ^ m)) hpoint hdom
 have heq (x : ℝ) : (∑' n : ℕ, F x n) =
   abelCumulative (f * g : ArithmeticFunction ℝ) x / (Real.log x) ^ m := by
  rw [tsum_eq_sum (s := Finset.Ioc 0 ⌊x⌋₊) (fun n hn => by simp only [F, if_neg hn])]
  calc
   _ = (∑ n ∈ Finset.Ioc 0 ⌊x⌋₊, f n * abelCumulative g (x / n)) / (Real.log x) ^ m := by
    rw [Finset.sum_div]
    apply Finset.sum_congr rfl
    intro n hn
    exact if_pos hn
   _ = _ := by rw [zex0]
 simpa only [heq, tsum_mul_right] using hsum
end Erdos964
end
section
namespace Erdos964
open BoundedGaps.Maynard
noncomputable def scalarMomentAF (M k : ℕ) : ArithmeticFunction ℝ where
 toFun n := if Squarefree n ∧ n.Coprime M then
  ∏ p ∈ n.primeFactors, (k : ℝ) / ((p : ℝ) - 3) else 0
 map_zero' := by simp
lemma zbh0 (M k n : ℕ) :
  scalarMomentAF M k n = if Squarefree n ∧ n.Coprime M then
   ∏ p ∈ n.primeFactors, (k : ℝ) / ((p : ℝ) - 3) else 0 := rfl
lemma zdg0 (M k : ℕ) :
  (scalarMomentAF M k).IsMultiplicative := by
 rw [ArithmeticFunction.IsMultiplicative.iff_ne_zero]
 refine ⟨by simp [scalarMomentAF], ?_⟩
 intro m n hm hn hcop
 have hprod := (ArithmeticFunction.IsMultiplicative.prodPrimeFactors
  (fun p : ℕ => (k : ℝ) / ((p : ℝ) - 3))).map_mul_of_coprime hcop
 simp only [ArithmeticFunction.prodPrimeFactors_apply hm,
  ArithmeticFunction.prodPrimeFactors_apply hn,
  ArithmeticFunction.prodPrimeFactors_apply (mul_ne_zero hm hn)] at hprod
 simp only [zbh0, Nat.squarefree_mul hcop, Nat.coprime_mul_iff_left]
 have hcond : ((Squarefree m ∧ Squarefree n) ∧ (m.Coprime M ∧ n.Coprime M)) ↔
   ((Squarefree m ∧ m.Coprime M) ∧ (Squarefree n ∧ n.Coprime M)) := by tauto
 simp only [hcond, hprod]
 by_cases hmc : Squarefree m ∧ m.Coprime M
 ·by_cases hnc : Squarefree n ∧ n.Coprime M
  ·rw [if_pos ⟨hmc, hnc⟩, if_pos hmc, if_pos hnc]
  ·rw [if_neg (fun h => hnc h.2), if_neg hnc, mul_zero]
 ·rw [if_neg (fun h => hmc h.1), if_neg hmc, zero_mul]
lemma zcE0 (M k : ℕ) {p : ℕ} (hp : p.Prime) :
  scalarMomentAF M k p = if p ∣ M then 0 else (k : ℝ) / ((p : ℝ) - 3) := by
 simp only [zbh0, hp.squarefree, true_and, hp.coprime_iff_not_dvd,
  hp.primeFactors, Finset.prod_singleton]
 by_cases h : p ∣ M <;> simp [h]
lemma zjo0 (M k : ℕ) {p j : ℕ} (hp : p.Prime) (hj : 2 ≤ j) :
  scalarMomentAF M k (p ^ j) = 0 := by
 have hns : ¬Squarefree (p ^ j) := by
  intro hsq
  have hdiv : p * p ∣ p ^ j := by
   rw [← pow_two]
   exact pow_dvd_pow p hj
  have hunit := hsq p hdiv
  exact hp.not_isUnit hunit
 simp only [zbh0, hns, false_and, ↓reduceIte]
lemma zjp0 (M n : ℕ) :
  scalarMomentAF M 3 n =
   if Squarefree n ∧ n.Coprime M then zbl0 3 n else 0 := by
 by_cases h : Squarefree n ∧ n.Coprime M
 ·rw [zbh0, if_pos h, if_pos h,
   zcc0 3 n h.1.ne_zero]
  norm_num only [Nat.cast_ofNat]
 ·simp only [zbh0, if_neg h]
lemma zjq0 (M n : ℕ) :
  scalarMomentAF M 2 n =
   if Squarefree n ∧ n.Coprime M then zbd0 3 n else 0 := by
 by_cases h : Squarefree n ∧ n.Coprime M
 ·rw [zbh0, if_pos h, if_pos h, zbd0,
   ArithmeticFunction.prodPrimeFactors_apply h.1.ne_zero]
  norm_num only [Nat.cast_ofNat, show (3 : ℝ) - 1 = 2 by norm_num]
 ·simp only [zbh0, if_neg h]
noncomputable def zz0 (M k : ℕ) : ArithmeticFunction ℝ :=
 scalarMomentAF M k * zG0 M ^ k
lemma zbT0 (M k : ℕ) :
  (zz0 M k).IsMultiplicative :=
 (zdg0 M k).mul (zcP0 M).pow
lemma zjr0 (M k : ℕ) :
  zz0 M k * zn0 M ^ k = scalarMomentAF M k := by
 unfold zz0
 rw [mul_assoc, ← mul_pow, zfX0, one_pow, mul_one]
end Erdos964
end
section
namespace Erdos964
open BoundedGaps.Maynard
lemma zjs0 (f g : ArithmeticFunction ℝ)
  {p : ℕ} (hp : p.Prime) (j : ℕ) :
  (f * g) (p ^ j) = ∑ i ∈ Finset.range (j + 1), f (p ^ i) * g (p ^ (j - i)) := by
 rw [ArithmeticFunction.mul_apply, Nat.sum_divisorsAntidiagonal (fun a b => f a * g b),
  Nat.sum_divisors_prime_pow hp]
 apply Finset.sum_congr rfl
 intro i hi
 have hij : i ≤ j := by have := Finset.mem_range.mp hi; omega
 have hquot : p ^ j / p ^ i = p ^ (j - i) := by
  conv_lhs => rw [show j = i + (j - i) by omega, pow_add]
  exact Nat.mul_div_cancel_left _ (pow_pos hp.pos i)
 rw [hquot]
lemma zeC0 (f g : ArithmeticFunction ℝ)
  {p : ℕ} (hp : p.Prime) (hf : ∀ i : ℕ, 2 ≤ i → f (p ^ i) = 0) (j : ℕ) :
  (f * g) (p ^ (j + 1)) = f 1 * g (p ^ (j + 1)) + f p * g (p ^ j) := by
 rw [zjs0 f g hp, Finset.sum_range_succ']
 rw [Finset.sum_eq_single 0]
 ·simp only [Nat.zero_add, pow_one, Nat.add_sub_cancel, pow_zero, Nat.sub_zero]
  ring
 ·intro i hi hi0
  rw [hf (i + 1) (by omega), zero_mul]
 ·intro hnot
  exact (hnot (Finset.mem_range.mpr (by omega))).elim
lemma zdh0 (M : ℕ) {p : ℕ} (hp : p.Prime) :
  zG0 M p = if p ∣ M then 0 else -(1 : ℝ) / p := by
 rw [zcq0]
 simp only [if_neg hp.ne_zero, hp.coprime_iff_not_dvd, ArithmeticFunction.moebius_apply_prime hp,
  Int.cast_neg, Int.cast_one]
 by_cases h : p ∣ M <;> simp [h]
lemma zjt0 (M : ℕ) {p j : ℕ}
  (hp : p.Prime) (hj : 2 ≤ j) : zG0 M (p ^ j) = 0 := by
 rw [zcq0, if_neg (pow_ne_zero j hp.ne_zero)]
 have hmu := ArithmeticFunction.moebius_apply_prime_pow hp (show j ≠ 0 by omega)
 rw [if_neg (show j ≠ 1 by omega)] at hmu
 simp only [hmu, Int.cast_zero, zero_div, ite_self]
lemma zeD0 (M k j : ℕ) {p : ℕ} (hp : p.Prime) :
  (zG0 M ^ k : ArithmeticFunction ℝ) (p ^ j) =
   (Nat.choose k j : ℝ) * (zG0 M p) ^ j := by
 induction k generalizing j with
 | zero =>
   by_cases hj : j = 0
   ·simp [hj]
   ·have hpj : p ^ j ≠ 1 := by
     have hgt : 1 < p ^ j := one_lt_pow₀ hp.one_lt hj
     omega
    rw [pow_zero, ArithmeticFunction.one_apply, if_neg hpj,
     Nat.choose_eq_zero_of_lt (Nat.pos_of_ne_zero hj)]
    norm_num
 | succ k ih =>
   cases j with
   | zero =>
     have hOne := ((zcP0 M).pow
      (k := k + 1)).map_one
     simpa only [pow_zero, Nat.choose_zero_right, Nat.cast_one, mul_one] using hOne
   | succ j =>
     rw [pow_succ', zeC0 _ _ hp
      (fun i hi => zjt0 M hp hi)]
     rw [(zcP0 M).map_one, one_mul, ih, ih,
      Nat.choose_succ_succ, Nat.cast_add, pow_succ]
     ring
lemma zcF0 (M k j : ℕ) {p : ℕ} (hp : p.Prime) :
  zz0 M k (p ^ (j + 1)) =
   (Nat.choose k (j + 1) : ℝ) * (zG0 M p) ^ (j + 1) +
    scalarMomentAF M k p * ((Nat.choose k j : ℝ) * (zG0 M p) ^ j) := by
 rw [zz0, zeC0 _ _ hp
  (fun i hi => zjo0 M k hp hi),
  (zdg0 M k).map_one, one_mul,
  zeD0 M k (j + 1) hp,
  zeD0 M k j hp]
lemma zdi0 (M k j : ℕ) {p : ℕ}
  (hp : p.Prime) (hj : k + 1 < j) : zz0 M k (p ^ j) = 0 := by
 obtain ⟨i, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show j ≠ 0 by omega)
 rw [zcF0 M k i hp,
  Nat.choose_eq_zero_of_lt (show k < i + 1 by omega),
  Nat.choose_eq_zero_of_lt (show k < i by omega)]
 simp
end Erdos964
end
section
namespace Erdos964
open BoundedGaps.Maynard
lemma zju0 (M k : ℕ) {p : ℕ} (hp : p.Prime) :
  (∑' j : ℕ, zz0 M k (p ^ j)) =
   (1 + scalarMomentAF M k p) * (1 + zG0 M p) ^ k := by
 let a := scalarMomentAF M k p
 let b := zG0 M p
 have hbin : (∑ j ∈ Finset.range (k + 1), (Nat.choose k j : ℝ) * b ^ j) = (1 + b) ^ k := by
  rw [add_comm 1 b, add_pow]
  apply Finset.sum_congr rfl
  intro j hj
  simp only [one_pow, mul_one]
  ring
 have hshift : (∑ j ∈ Finset.range (k + 1), (Nat.choose k (j + 1) : ℝ) * b ^ (j + 1)) + 1 =
   (1 + b) ^ k := by
  have heq : (∑ j ∈ Finset.range ((k + 1) + 1), (Nat.choose k j : ℝ) * b ^ j) =
    (1 + b) ^ k := by
   rw [Finset.sum_range_succ, Nat.choose_eq_zero_of_lt (by omega : k < k + 1)]
   simp only [Nat.cast_zero, zero_mul, add_zero]
   exact hbin
  rw [Finset.sum_range_succ'] at heq
  simpa only [Nat.choose_zero_right, Nat.cast_one, pow_zero, one_mul] using heq
 rw [tsum_eq_sum (s := Finset.range (k + 2)) (fun j hj =>
  zdi0 M k j hp
   (by simp only [Finset.mem_range] at hj; omega))]
 rw [show k + 2 = (k + 1) + 1 by omega, Finset.sum_range_succ']
 simp only [pow_zero, (zbT0 M k).map_one]
 simp_rw [zcF0 M k _ hp]
 rw [Finset.sum_add_distrib, ← Finset.mul_sum]
 change (∑ j ∈ Finset.range (k + 1), (Nat.choose k (j + 1) : ℝ) * b ^ (j + 1)) +
  a * (∑ j ∈ Finset.range (k + 1), (Nat.choose k j : ℝ) * b ^ j) + 1 =
   (1 + a) * (1 + b) ^ k
 rw [hbin]
 nlinarith [hshift]
lemma zdj0 (M k : ℕ) {p : ℕ} (hp : p.Prime) :
  (∑' j : ℕ, zz0 M k (p ^ j)) =
   if p ∣ M then 1 else
    (1 + (k : ℝ) / ((p : ℝ) - 3)) * (1 - (1 : ℝ) / p) ^ k := by
 rw [zju0 M k hp, zcE0 M k hp,
  zdh0 M hp]
 by_cases h : p ∣ M
 ·simp only [if_pos h, add_zero, one_pow, mul_one]
 ·simp only [if_neg h]
  congr 1
  congr 1
  ring
lemma zjv0 (M : ℕ) (h3M : 3 ∣ M)
  {p : ℕ} (hp : p.Prime) :
  (∑' j : ℕ, zz0 M 2 (p ^ j)) =
   ∑' j : ℕ, zz0 M 3 (p ^ j) := by
 rw [zdj0 M 2 hp,
  zdj0 M 3 hp]
 by_cases h : p ∣ M
 ·rw [if_pos h, if_pos h]
 ·rw [if_neg h, if_neg h]
  by_cases hp3 : p = 3
  ·subst p
   exact (h h3M).elim
  ·have hp0 : (p : ℝ) ≠ 0 := by exact_mod_cast hp.ne_zero
   have hp3R : (p : ℝ) - 3 ≠ 0 := by exact_mod_cast (show (p : ℤ) - 3 ≠ 0 by omega)
   norm_num only [Nat.cast_ofNat]
   field_simp
   ring
lemma zjw0 (M : ℕ)
  (h2M : 2 ∣ M) (h3M : 3 ∣ M) {p : ℕ} (hp : p.Prime) :
  1 ≤ ∑' j : ℕ, zz0 M 3 (p ^ j) := by
 rw [zdj0 M 3 hp]
 by_cases h : p ∣ M
 ·rw [if_pos h]
 ·rw [if_neg h]
  have hp2 : p ≠ 2 := fun heq => h (heq ▸ h2M)
  have hp3 : p ≠ 3 := fun heq => h (heq ▸ h3M)
  have hp4 : (4 : ℝ) ≤ p := by exact_mod_cast (show 4 ≤ p by have := hp.two_le; omega)
  have hp0 : (p : ℝ) ≠ 0 := by positivity
  have hp3R : (p : ℝ) - 3 ≠ 0 := by linarith
  have hid : (1 + (3 : ℝ) / ((p : ℝ) - 3)) * (1 - (1 : ℝ) / p) ^ 3 =
    1 + (3 * (p : ℝ) - 1) / ((p : ℝ) ^ 2 * ((p : ℝ) - 3)) := by
   field_simp
   ring
  norm_num only [Nat.cast_ofNat]
  rw [hid]
  apply le_add_of_nonneg_right
  exact div_nonneg (by linarith) (mul_nonneg (sq_nonneg _) (by linarith))
end Erdos964
end
section
namespace Erdos964
open BoundedGaps.Maynard
lemma zeE0 (k j : ℕ) (hk : k ≤ 3) : (Nat.choose k j : ℝ) ≤ 8 := by
 have h := (Nat.choose_le_two_pow k j).trans (Nat.pow_le_pow_right (by decide : 1 ≤ 2) hk)
 exact_mod_cast h
lemma zjx0 (M k j : ℕ) (hk : k ≤ 3)
  {p : ℕ} (hp : p.Prime) (hp4 : 4 ≤ p) (hpM : ¬p ∣ M) :
  |zz0 M k (p ^ (j + 1))| ≤ 104 / (p : ℝ) ^ 2 := by
 let u : ℝ := 1 / p
 let a : ℝ := (k : ℝ) / ((p : ℝ) - 3)
 have hp4R : (4 : ℝ) ≤ p := by exact_mod_cast hp4
 have hpR : (0 : ℝ) < p := by exact_mod_cast hp.pos
 have hp3R : (0 : ℝ) < (p : ℝ) - 3 := by linarith
 have hkR : (k : ℝ) ≤ 3 := by exact_mod_cast hk
 have hu : 0 ≤ u := by dsimp [u]; positivity
 have hu1 : u ≤ 1 := by dsimp [u]; exact div_le_self (by norm_num) (by linarith)
 have ha : 0 ≤ a := by dsimp [a]; positivity
 have hau : a ≤ 12 * u := by
  dsimp only [a, u]
  rw [← mul_div_assoc, mul_one, div_le_div_iff₀ hp3R hpR]
  nlinarith [mul_le_mul_of_nonneg_right hkR hpR.le]
 rw [zcF0 M k j hp,
  zdh0 M hp, zcE0 M k hp, if_neg hpM, if_neg hpM]
 simp only [neg_div]
 change |(Nat.choose k (j + 1) : ℝ) * (-u) ^ (j + 1) +
  a * ((Nat.choose k j : ℝ) * (-u) ^ j)| ≤ 104 / (p : ℝ) ^ 2
 have htarget : (104 : ℝ) / (p : ℝ) ^ 2 = 104 * u ^ 2 := by dsimp only [u]; ring
 rw [htarget]
 by_cases hj : j = 0
 ·subst j
  simp only [Nat.zero_add, Nat.choose_one_right, Nat.choose_zero_right,
   Nat.cast_one, pow_one, pow_zero, mul_one]
  have hid : (k : ℝ) * (-u) + a = 3 * a * u := by
   dsimp only [a, u]
   field_simp
   ring
  rw [hid, abs_of_nonneg (by positivity)]
  nlinarith [mul_le_mul_of_nonneg_right hau hu, sq_nonneg u]
 ·have hj1 : 1 ≤ j := Nat.pos_of_ne_zero hj
  have hpow2 : u ^ (j + 1) ≤ u ^ 2 := pow_le_pow_of_le_one hu hu1 (by omega)
  have hpow1 : u ^ j ≤ u := by simpa only [pow_one] using pow_le_pow_of_le_one hu hu1 hj1
  have hterm1 : (Nat.choose k (j + 1) : ℝ) * u ^ (j + 1) ≤ 8 * u ^ 2 :=
   mul_le_mul (zeE0 k (j + 1) hk) hpow2 (by positivity) (by norm_num)
  have hterm2 : a * ((Nat.choose k j : ℝ) * u ^ j) ≤ (12 * u) * (8 * u) :=
   mul_le_mul hau (mul_le_mul (zeE0 k j hk) hpow1
    (by positivity) (by norm_num)) (by positivity) (by positivity)
  calc
   _ ≤ |(Nat.choose k (j + 1) : ℝ) * (-u) ^ (j + 1)| +
     |a * ((Nat.choose k j : ℝ) * (-u) ^ j)| := abs_add_le _ _
   _ = (Nat.choose k (j + 1) : ℝ) * u ^ (j + 1) +
     a * ((Nat.choose k j : ℝ) * u ^ j) := by
    simp only [abs_mul, abs_pow, abs_neg, abs_of_nonneg hu, abs_of_nonneg ha,
     abs_of_nonneg (show (0 : ℝ) ≤ Nat.choose k j by positivity),
     abs_of_nonneg (show (0 : ℝ) ≤ Nat.choose k (j + 1) by positivity)]
   _ ≤ 104 * u ^ 2 := by nlinarith [hterm1, hterm2]
lemma zjy0 (M k j : ℕ) {p : ℕ}
  (hp : p.Prime) (hpM : p ∣ M) : zz0 M k (p ^ (j + 1)) = 0 := by
 rw [zcF0 M k j hp,
  zdh0 M hp, zcE0 M k hp, if_pos hpM, if_pos hpM]
 simp
lemma zjz0 (M k : ℕ) (hk : k ≤ 3)
  (h2M : 2 ∣ M) (h3M : 3 ∣ M) {p : ℕ} (hp : p.Prime) :
  (∑' j : ℕ, |zz0 M k (p ^ j)|) ≤ 1 + 416 / (p : ℝ) ^ 2 := by
 have hterm (j : ℕ) : |zz0 M k (p ^ (j + 1))| ≤ 104 / (p : ℝ) ^ 2 := by
  by_cases h : p ∣ M
  ·rw [zjy0 M k j hp h, abs_zero]
   positivity
  ·have hp2 : p ≠ 2 := fun heq => h (heq ▸ h2M)
   have hp3 : p ≠ 3 := fun heq => h (heq ▸ h3M)
   exact zjx0 M k j hk hp
    (by have := hp.two_le; omega) h
 rw [tsum_eq_sum (s := Finset.range (k + 2)) (fun j hj => by
  rw [zdi0 M k j hp
   (by simp only [Finset.mem_range] at hj; omega), abs_zero])]
 rw [show k + 2 = (k + 1) + 1 by omega, Finset.sum_range_succ']
 simp only [pow_zero, (zbT0 M k).map_one, abs_one]
 have hsum := Finset.sum_le_sum (fun j (_ : j ∈ Finset.range (k + 1)) => hterm j)
 simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, Nat.cast_add, Nat.cast_one] at hsum
 have hkR : (k : ℝ) ≤ 3 := by exact_mod_cast hk
 have hsmall : ((k : ℝ) + 1) * (104 / (p : ℝ) ^ 2) ≤ 4 * (104 / (p : ℝ) ^ 2) :=
  mul_le_mul_of_nonneg_right (by linarith) (by positivity)
 calc
  _ ≤ 4 * (104 / (p : ℝ) ^ 2) + 1 := by linarith [hsum, hsmall]
  _ = _ := by ring
end Erdos964
end
section
namespace Erdos964
open BoundedGaps.Maynard
lemma zjA0 (f : ArithmeticFunction ℝ)
  (hf : f.IsMultiplicative) (C : ℝ) (hC : 0 ≤ C)
  (hlocal : ∀ p : ℕ, p.Prime → Summable (fun j : ℕ => |f (p ^ j)|))
  (hbound : ∀ p : ℕ, p.Prime → (∑' j : ℕ, |f (p ^ j)|) ≤ 1 + C / (p : ℝ) ^ 2) :
  Summable (fun n : ℕ => |f n|) := by
 let w : ℕ → ℝ := fun n => |f n|
 let A : ℝ := ∑' n : ℕ, (1 : ℝ) / (n : ℝ) ^ 2
 have hseries : Summable (fun n : ℕ => (1 : ℝ) / (n : ℝ) ^ 2) :=
  Real.summable_one_div_nat_pow.mpr (by norm_num)
 have hprod (N : ℕ) : (∏ p ∈ N.primesBelow, ∑' j : ℕ, w (p ^ j)) ≤ Real.exp (C * A) := by
  calc
   _ ≤ ∏ p ∈ N.primesBelow, (1 + C / (p : ℝ) ^ 2) := by
    apply Finset.prod_le_prod (fun p _ => tsum_nonneg (fun j => abs_nonneg _))
    intro p hp
    exact hbound p (Nat.prime_of_mem_primesBelow hp)
   _ ≤ Real.exp (∑ p ∈ N.primesBelow, C / (p : ℝ) ^ 2) :=
    Real.prod_one_add_le_exp_sum _ (fun p => by positivity)
   _ ≤ Real.exp (C * A) := by
    apply Real.exp_le_exp.mpr
    have hsum := hseries.sum_le_tsum N.primesBelow (fun _ _ => by positivity)
    calc
     _ = C * (∑ p ∈ N.primesBelow, (1 : ℝ) / (p : ℝ) ^ 2) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro p hp
      ring
     _ ≤ C * A := mul_le_mul_of_nonneg_left hsum hC
 have hlocal' : ∀ {p : ℕ}, p.Prime → Summable (fun j : ℕ => ‖w (p ^ j)‖) := by
  intro p hp
  simpa only [w, Real.norm_eq_abs, abs_abs] using hlocal p hp
 apply summable_of_sum_range_le (c := Real.exp (C * A)) (fun n => abs_nonneg _)
 intro N
 have hEuler := EulerProduct.summable_and_hasSum_smoothNumbers_prod_primesBelow_tsum
  (show w 1 = 1 by dsimp only [w]; rw [hf.map_one, abs_one])
  (fun {m n} hmn => by
   dsimp only [w]
   rw [hf.map_mul_of_coprime hmn, abs_mul]) hlocal' N
 have hIndicator : Summable (N.smoothNumbers.indicator w) :=
  summable_subtype_iff_indicator.mp hEuler.2.summable
 calc
  _ = ∑ n ∈ Finset.range N, w n := rfl
  _ ≤ ∑ n ∈ Finset.range N, N.smoothNumbers.indicator w n := by
   apply Finset.sum_le_sum
   intro n hn
   by_cases hn0 : n = 0
   ·subst n
    rw [Set.indicator_of_notMem (fun h => (Nat.ne_zero_of_mem_smoothNumbers h) rfl)]
    simp only [w, ArithmeticFunction.map_zero, abs_zero, le_refl]
   ·rw [Set.indicator_of_mem
     (Nat.mem_smoothNumbers_of_lt (Nat.pos_of_ne_zero hn0) (Finset.mem_range.mp hn))]
  _ ≤ ∑' n : ℕ, N.smoothNumbers.indicator w n := by
   apply hIndicator.sum_le_tsum
   intro n hn
   by_cases hmem : n ∈ N.smoothNumbers
   ·rw [Set.indicator_of_mem hmem]
    exact abs_nonneg _
   ·rw [Set.indicator_of_notMem hmem]
  _ = ∑' n : N.smoothNumbers, w n := (tsum_subtype N.smoothNumbers w).symm
  _ = ∏ p ∈ N.primesBelow, ∑' j : ℕ, w (p ^ j) := hEuler.2.tsum_eq
  _ ≤ Real.exp (C * A) := hprod N
lemma zdk0 (M k : ℕ) (hk : k ≤ 3)
  (h2M : 2 ∣ M) (h3M : 3 ∣ M) :
  Summable (fun n : ℕ => |zz0 M k n|) := by
 apply zjA0 (zz0 M k)
  (zbT0 M k) 416 (by norm_num)
 ·intro p hp
  apply summable_of_ne_finset_zero (s := Finset.range (k + 2))
  intro j hj
  rw [zdi0 M k j hp
   (by simp only [Finset.mem_range] at hj; omega), abs_zero]
 ·intro p hp
  exact zjz0 M k hk h2M h3M hp
lemma zjB0 (M : ℕ) (h2M : 2 ∣ M) (h3M : 3 ∣ M) :
  (∑' n : ℕ, zz0 M 2 n) = ∑' n : ℕ, zz0 M 3 n := by
 have hnorm (k : ℕ) (hk : k ≤ 3) : Summable (fun n : ℕ => ‖zz0 M k n‖) := by
  simpa only [Real.norm_eq_abs] using zdk0 M k hk h2M h3M
 rw [← (zbT0 M 2).eulerProduct_tprod (hnorm 2 (by decide)),
  ← (zbT0 M 3).eulerProduct_tprod (hnorm 3 le_rfl)]
 apply tprod_congr
 intro p
 exact zjv0 M h3M p.property
lemma zjC0 (M : ℕ) (h2M : 2 ∣ M) (h3M : 3 ∣ M) :
  1 ≤ ∑' n : ℕ, zz0 M 3 n := by
 have hnorm : Summable (fun n : ℕ => ‖zz0 M 3 n‖) := by
  simpa only [Real.norm_eq_abs] using zdk0 M 3 le_rfl h2M h3M
 have hlimit := (zbT0 M 3).eulerProduct hnorm
 apply ge_of_tendsto hlimit
 exact Filter.Eventually.of_forall (fun N => Finset.one_le_prod (fun p hp =>
  zjw0 M h2M h3M (Nat.prime_of_mem_primesBelow hp)))
end Erdos964
end
section
namespace Erdos964
open BoundedGaps.Maynard Filter
open scoped Topology
noncomputable def zh0 (M : ℕ) : ℝ :=
 ∑' n : ℕ, zz0 M 3 n
lemma zdl0 (M : ℕ) (h2M : 2 ∣ M) (h3M : 3 ∣ M) :
  1 ≤ zh0 M := zjC0 M h2M h3M
lemma zeF0 (M : ℕ) (hM : 0 < M) (h2M : 2 ∣ M) (h3M : 3 ∣ M)
  (k : ℕ) (hk : k + 1 ≤ 3) :
  Tendsto (fun x : ℝ => abelCumulative (scalarMomentAF M (k + 1)) x /
   (Real.log x) ^ (k + 1)) atTop
   (𝓝 ((∑' n : ℕ, zz0 M (k + 1) n) *
    (za0 M ^ (k + 1) / (Nat.factorial (k + 1) : ℝ)))) := by
 obtain ⟨C, hC, herror⟩ := zeA0 M hM k
 let c := za0 M ^ (k + 1) / (Nat.factorial (k + 1) : ℝ)
 have hgrowth : ∀ x : ℝ, 1 ≤ x →
   |abelCumulative (zn0 M ^ (k + 1) : ArithmeticFunction ℝ) x| ≤
    (C + |c|) * (1 + Real.log x) ^ (k + 1) := by
  intro x hx
  exact zjl0 _ c C hC k x hx (herror x hx)
 have h := zjn0 (zz0 M (k + 1))
  (zn0 M ^ (k + 1) : ArithmeticFunction ℝ) (k + 1) c (C + |c|)
  (by positivity) (zdk0 M (k + 1) hk h2M h3M)
  (zjk0 M hM k) hgrowth
 simpa only [zjr0, c] using h
lemma zjD0 (M : ℕ) (hM : 0 < M)
  (h2M : 2 ∣ M) (h3M : 3 ∣ M) :
  Tendsto (fun x : ℝ => abelCumulative (scalarMomentAF M 3) x / (Real.log x) ^ 3)
   atTop (𝓝 (zh0 M * (za0 M ^ 3 / 6))) := by
 have h := zeF0 M hM h2M h3M 2 (by decide)
 simpa only [show 2 + 1 = 3 from rfl, show Nat.factorial 3 = 6 from rfl,
  Nat.cast_ofNat, zh0] using h
lemma zeG0 (M : ℕ) (hM : 0 < M)
  (h2M : 2 ∣ M) (h3M : 3 ∣ M) :
  Tendsto (fun x : ℝ => abelCumulative (scalarMomentAF M 2) x / (Real.log x) ^ 2)
   atTop (𝓝 (zh0 M * (za0 M ^ 2 / 2))) := by
 have h := zeF0 M hM h2M h3M 1 (by decide)
 simp only [show 1 + 1 = 2 from rfl, show Nat.factorial 2 = 2 from rfl, Nat.cast_ofNat] at h
 rw [zjB0 M h2M h3M] at h
 exact h
end Erdos964
end
section
namespace Erdos964
open BoundedGaps.Maynard Filter
open scoped Topology
lemma zeH0 (f : ArithmeticFunction ℝ) (c : ℝ) (k : ℕ)
  (hlimit : Tendsto (fun x : ℝ => abelCumulative f x / (Real.log x) ^ k) atTop (𝓝 c))
  (ε : ℝ) (hε : 0 < ε) :
  ∃ C : ℝ, 0 ≤ C ∧ ∀ x : ℝ, 1 ≤ x →
   |abelCumulative f x - c * (Real.log x) ^ k| ≤ ε * (Real.log x) ^ k + C := by
 have hevent : ∀ᶠ x : ℝ in atTop, |abelCumulative f x / (Real.log x) ^ k - c| ≤ ε := by
  have h := Metric.tendsto_nhds.mp hlimit ε hε
  exact h.mono (fun x hx => by simpa only [Real.dist_eq] using hx.le)
 obtain ⟨X, hX⟩ := eventually_atTop.mp hevent
 let N := ⌈max X 2⌉₊
 have hN : max X 2 ≤ (N : ℝ) := Nat.le_ceil _
 have hNX : X ≤ (N : ℝ) := (le_max_left X 2).trans hN
 have hN2 : (2 : ℝ) ≤ N := (le_max_right X 2).trans hN
 let C := (∑ n ∈ Finset.Icc 0 N, |f n|) + |c| * (Real.log N) ^ k
 have hC : 0 ≤ C := by
  dsimp only [C]
  exact add_nonneg (Finset.sum_nonneg (fun _ _ => abs_nonneg _))
   (mul_nonneg (abs_nonneg c) (pow_nonneg (Real.log_nonneg (by linarith)) k))
 refine ⟨C, hC, ?_⟩
 intro x hx
 have hlog : 0 ≤ Real.log x := Real.log_nonneg hx
 by_cases hlarge : (N : ℝ) ≤ x
 ·have hlogpos : 0 < Real.log x := Real.log_pos (by linarith)
  have h := hX x (hNX.trans hlarge)
  have hid : abelCumulative f x / (Real.log x) ^ k - c =
    (abelCumulative f x - c * (Real.log x) ^ k) / (Real.log x) ^ k := by
   field_simp
  rw [hid, abs_div, abs_of_pos (pow_pos hlogpos k)] at h
  exact ((div_le_iff₀ (pow_pos hlogpos k)).mp h).trans (le_add_of_nonneg_right hC)
 ·have hxN : x ≤ (N : ℝ) := le_of_lt (lt_of_not_ge hlarge)
  have hfloor : ⌊x⌋₊ ≤ N := by
   have h := Nat.floor_le_floor hxN
   simpa only [Nat.floor_natCast] using h
  have hsum : |abelCumulative f x| ≤ ∑ n ∈ Finset.Icc 0 N, |f n| := by
   unfold abelCumulative
   refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
   apply Finset.sum_le_sum_of_subset_of_nonneg
   ·intro n hn
    exact Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hn).1, (Finset.mem_Icc.mp hn).2.trans hfloor⟩
   ·intro n hn hnot
    exact abs_nonneg _
  have hpow : (Real.log x) ^ k ≤ (Real.log N) ^ k :=
   pow_le_pow_left₀ hlog (Real.log_le_log (zero_lt_one.trans_le hx) hxN) k
  have hmain : |c * (Real.log x) ^ k| ≤ |c| * (Real.log N) ^ k := by
   rw [abs_mul, abs_of_nonneg (pow_nonneg hlog k)]
   exact mul_le_mul_of_nonneg_left hpow (abs_nonneg c)
  have h := (abs_sub (abelCumulative f x) (c * (Real.log x) ^ k)).trans (add_le_add hsum hmain)
  exact h.trans (le_add_of_nonneg_left (mul_nonneg hε.le (pow_nonneg hlog k)))
lemma zjE0 (M : ℕ) (hM : 0 < M)
  (h2M : 2 ∣ M) (h3M : 3 ∣ M) (ε : ℝ) (hε : 0 < ε) :
  ∃ C : ℝ, 0 ≤ C ∧ ∀ x : ℝ, 1 ≤ x →
   |abelCumulative (scalarMomentAF M 2) x -
    (zh0 M * (za0 M ^ 2 / 2)) * (Real.log x) ^ 2| ≤
    ε * (Real.log x) ^ 2 + C :=
 zeH0 _ _ 2 (zeG0 M hM h2M h3M) ε hε
end Erdos964
end
section
namespace Erdos964
open BoundedGaps.Maynard MeasureTheory Filter
open scoped Topology
lemma zjF0 (Q : ℕ) (hQ : 1 ≤ Q) (a : ℕ → ℝ) (ha : a 0 = 0)
  (S L E : ℝ) (hL : 0 < L) (hQL : Real.log Q ≤ L) (hE : 0 ≤ E)
  (κ j : ℕ) (hκ : 0 < κ)
  (happrox : ∀ t ∈ Set.Icc (1 : ℝ) Q,
   |abelCumulative a t - S * (Real.log t) ^ κ| ≤ E) :
  |(∑ n ∈ Finset.Icc 0 Q, zL0 L j n * a n) -
   S * κ / ((κ + j : ℕ) : ℝ) * (Real.log Q) ^ (κ + j) / L ^ j| ≤ 2 * E := by
 let f := zL0 L j
 let B : ℝ → ℝ := fun t => S * (Real.log t) ^ κ
 have hQR : (1 : ℝ) ≤ Q := by exact_mod_cast hQ
 have hderiv (t : ℝ) (ht : t ∈ Set.Icc (1 : ℝ) Q) : HasDerivAt f (deriv f t) t :=
  (zcB0 L j t (zero_lt_one.trans_le ht.1)).differentiableAt.hasDerivAt
 have hdcont := zeu0 L j Q
 have hdint : IntervalIntegrable (deriv f) volume 1 Q := hdcont.intervalIntegrable_of_Icc hQR
 have hnormint : IntegrableOn (fun t => |deriv f t|) (Set.Ioc (1 : ℝ) Q) := by
  have h : IntegrableOn (fun t => ‖deriv f t‖) (Set.Ioc (1 : ℝ) Q) volume :=
   hdcont.norm.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self
  simpa only [Real.norm_eq_abs] using h
 have hmainint : IntegrableOn (fun t => deriv f t * B t) (Set.Ioc (1 : ℝ) Q) :=
  (hdcont.mul (continuousOn_const.mul ((continuousOn_id.log
   (fun _ ht => (zero_lt_one.trans_le ht.1).ne')).pow κ))).integrableOn_Icc.mono_set
   Set.Ioc_subset_Icc_self
 have hint : (∫ t in (1 : ℝ)..Q, deriv f t) = f Q - f 1 :=
  intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t ht =>
   hderiv t (by simpa only [Set.uIcc_of_le hQR] using ht)) hdint
 have hvar : (∫ t in Set.Ioc (1 : ℝ) Q, |deriv f t|) ≤ f Q - f 1 := by
  apply le_of_eq
  calc
   _ = ∫ t in (1 : ℝ)..Q, deriv f t := by
    rw [intervalIntegral.integral_of_le hQR]
    apply integral_congr_ae
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    exact abs_of_nonneg (ziW0 L hL.le j t ht.1.le)
   _ = _ := hint
 have h := ziR0 Q hQ a ha B f E (f Q - f 1) hE
  (fun t ht => (hderiv t ht).differentiableAt) hdcont.integrableOn_Icc hnormint hmainint
  happrox hvar
 rw [ziX0 Q hQ S L κ j hκ] at h
 have hend := zev0 L hL j Q hQR hQL
 have hstart := (zev0 L hL j 1 le_rfl
  (by simpa only [Real.log_one] using hL.le)).1
 calc
  _ ≤ E * (|f Q| + (f Q - f 1)) := h
  _ ≤ 2 * E := by
   rw [abs_of_nonneg hend.1]
   nlinarith [hend.2, hstart]
lemma zeI0 (a : ArithmeticFunction ℝ) (S : ℝ)
  (κ : ℕ) (hκ : 0 < κ)
  (hlimit : Tendsto (fun x : ℝ => abelCumulative a x / (Real.log x) ^ κ) atTop (𝓝 S))
  (ε : ℝ) (hε : 0 < ε) :
  ∃ C : ℝ, 0 ≤ C ∧ ∀ R Q j : ℕ, 0 < Real.log R → 1 ≤ Q → Q ≤ R →
   |(∑ n ∈ Finset.Icc 0 Q, zL0 (Real.log R) j n * a n) -
    S * κ / ((κ + j : ℕ) : ℝ) * (Real.log Q) ^ (κ + j) / (Real.log R) ^ j| ≤
    2 * (ε * (Real.log R) ^ κ + C) := by
 obtain ⟨C, hC, herror⟩ := zeH0 a S κ hlimit ε hε
 refine ⟨C, hC, ?_⟩
 intro R Q j hR hQ hQR
 have hQpos : (0 : ℝ) < Q := by exact_mod_cast hQ
 have hQRreal : (Q : ℝ) ≤ R := by exact_mod_cast hQR
 apply zjF0 Q hQ a ArithmeticFunction.map_zero S (Real.log R)
  (ε * (Real.log R) ^ κ + C) hR (Real.log_le_log hQpos hQRreal) (by positivity) κ j hκ
 intro t ht
 refine (herror t ht.1).trans ?_
 apply add_le_add _ le_rfl
 exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Real.log_nonneg ht.1)
  (Real.log_le_log (zero_lt_one.trans_le ht.1) (ht.2.trans hQRreal)) κ) hε.le
end Erdos964
end
section
namespace Erdos964
open BoundedGaps.Maynard
noncomputable def zs0 (M κ R Q j : ℕ) : ℝ :=
 ∑ n ∈ Finset.Icc 0 Q, zL0 (Real.log R) j n * scalarMomentAF M κ n
lemma zjG0 (M : ℕ) (hM : 0 < M)
  (h2M : 2 ∣ M) (h3M : 3 ∣ M) (ε : ℝ) (hε : 0 < ε) :
  ∃ C : ℝ, 0 ≤ C ∧ ∀ R Q j : ℕ, 0 < Real.log R → 1 ≤ Q → Q ≤ R →
   |zs0 M 2 R Q j -
    zh0 M * za0 M ^ 2 / ((2 + j : ℕ) : ℝ) *
     (Real.log Q) ^ (2 + j) / (Real.log R) ^ j| ≤ 2 * (ε * (Real.log R) ^ 2 + C) := by
 obtain ⟨C, hC, hbound⟩ := zeI0 (scalarMomentAF M 2)
  (zh0 M * (za0 M ^ 2 / 2)) 2 (by decide)
  (zeG0 M hM h2M h3M) ε hε
 refine ⟨C, hC, ?_⟩
 intro R Q j hR hQ hQR
 have h := hbound R Q j hR hQ hQR
 have hid : (zh0 M * (za0 M ^ 2 / 2)) * (2 : ℝ) =
   zh0 M * za0 M ^ 2 := by ring
 simpa only [zs0, Nat.cast_ofNat, hid] using h
lemma zjH0 (M : ℕ) (hM : 0 < M)
  (h2M : 2 ∣ M) (h3M : 3 ∣ M) (ε : ℝ) (hε : 0 < ε) :
  ∃ C : ℝ, 0 ≤ C ∧ ∀ R Q j : ℕ, 0 < Real.log R → 1 ≤ Q → Q ≤ R →
   |zs0 M 3 R Q j -
    (zh0 M * za0 M ^ 3 / 2) / ((3 + j : ℕ) : ℝ) *
     (Real.log Q) ^ (3 + j) / (Real.log R) ^ j| ≤ 2 * (ε * (Real.log R) ^ 3 + C) := by
 obtain ⟨C, hC, hbound⟩ := zeI0 (scalarMomentAF M 3)
  (zh0 M * (za0 M ^ 3 / 6)) 3 (by decide)
  (zjD0 M hM h2M h3M) ε hε
 refine ⟨C, hC, ?_⟩
 intro R Q j hR hQ hQR
 have h := hbound R Q j hR hQ hQR
 have hid : (zh0 M * (za0 M ^ 3 / 6)) * (3 : ℝ) =
   zh0 M * za0 M ^ 3 / 2 := by ring
 simpa only [zs0, Nat.cast_ofNat, hid] using h
end Erdos964
end
section
namespace Erdos964
noncomputable def zbi0 (q : ℝ) : ℝ :=
 49 / 6 * q ^ 3 - 21 / 2 * q ^ 4 + 18 / 5 * q ^ 5
lemma zjI0 : zbi0 1 = 19 / 15 := by
 norm_num [zbi0]
lemma zjJ0 (M R : ℕ) (hR : 1 ≤ R) :
  zN0 M R = 49 * zs0 M 3 R (R - 1) 0 -
   84 * zs0 M 3 R (R - 1) 1 + 36 * zs0 M 3 R (R - 1) 2 := by
 classical
 have hinterval : Finset.Icc 0 (R - 1) = insert 0 (Finset.Ico 1 R) := by
  ext n
  simp only [Finset.mem_Icc, Finset.mem_insert, Finset.mem_Ico]
  omega
 have hzero (j : ℕ) : zs0 M 3 R (R - 1) j =
   ∑ n ∈ Finset.Ico 1 R, zL0 (Real.log R) j n * scalarMomentAF M 3 n := by
  unfold zs0
  rw [hinterval, Finset.sum_insert (by simp)]
  simp only [ArithmeticFunction.map_zero, mul_zero, zero_add]
 rw [hzero 0, hzero 1, hzero 2, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum,
  ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib, zN0, Finset.sum_filter]
 apply Finset.sum_congr rfl
 intro n hn
 have hn1 := (Finset.mem_Ico.mp hn).1
 have hnR := (Finset.mem_Ico.mp hn).2
 rw [zjp0]
 by_cases h : Squarefree n ∧ n.Coprime M
 ·have hcut : 1 ≤ n ∧ n < R := ⟨hn1, hnR⟩
  simp only [if_pos h, scalarLinearY, if_pos hcut, zbf0,
   zcA0, pow_zero, pow_one]
  ring
 ·simp only [if_neg h, mul_zero, sub_self, zero_add]
end Erdos964
end
section
namespace Erdos964
open BoundedGaps.Maynard
lemma zjK0 (M : ℕ) (hM : 0 < M)
  (h2M : 2 ∣ M) (h3M : 3 ∣ M) (ε : ℝ) (hε : 0 < ε) :
  ∃ C : ℝ, 0 ≤ C ∧ ∀ R : ℕ, 2 ≤ R →
   |zN0 M R -
    (zh0 M * za0 M ^ 3) * (Real.log R) ^ 3 *
     zbi0 (Real.log (R - 1 : ℕ) / Real.log R)| ≤
    338 * (ε * (Real.log R) ^ 3 + C) := by
 obtain ⟨C, hC, hbound⟩ := zjH0 M hM h2M h3M ε hε
 refine ⟨C, hC, ?_⟩
 intro R hR
 let A := zh0 M * za0 M ^ 3
 let L := Real.log R
 let q := Real.log (R - 1 : ℕ)
 let E := ε * L ^ 3 + C
 have hL : 0 < L := Real.log_pos (by exact_mod_cast (show 1 < R by omega))
 have hQ : 1 ≤ R - 1 := by omega
 have hQR : R - 1 ≤ R := Nat.sub_le R 1
 have h0 := hbound R (R - 1) 0 hL hQ hQR
 have h1 := hbound R (R - 1) 1 hL hQ hQR
 have h2 := hbound R (R - 1) 2 hL hQ hQR
 norm_num only [Nat.reduceAdd, Nat.cast_ofNat, pow_zero, pow_one, div_one] at h0 h1 h2
 have hm0 : A / 2 / 3 * q ^ 3 = A / 6 * q ^ 3 := by ring
 have hm1 : A / 2 / 4 * q ^ 4 / L = A / 8 * q ^ 4 / L := by ring
 have hm2 : A / 2 / 5 * q ^ 5 / L ^ 2 = A / 10 * q ^ 5 / L ^ 2 := by ring
 change |zs0 M 3 R (R - 1) 0 - A / 2 / 3 * q ^ 3| ≤ 2 * E at h0
 change |zs0 M 3 R (R - 1) 1 - A / 2 / 4 * q ^ 4 / L| ≤ 2 * E at h1
 change |zs0 M 3 R (R - 1) 2 - A / 2 / 5 * q ^ 5 / L ^ 2| ≤ 2 * E at h2
 rw [hm0] at h0
 rw [hm1] at h1
 rw [hm2] at h2
 let e0 := zs0 M 3 R (R - 1) 0 - A / 6 * q ^ 3
 let e1 := zs0 M 3 R (R - 1) 1 - A / 8 * q ^ 4 / L
 let e2 := zs0 M 3 R (R - 1) 2 - A / 10 * q ^ 5 / L ^ 2
 have hid : zN0 M R - A * L ^ 3 * zbi0 (q / L) =
   49 * e0 - 84 * e1 + 36 * e2 := by
  rw [zjJ0 M R (by omega)]
  dsimp only [e0, e1, e2, zbi0]
  field_simp [hL.ne']
  ring
 change |zN0 M R - A * L ^ 3 * zbi0 (q / L)| ≤ 338 * E
 rw [hid]
 calc
  _ ≤ |49 * e0 - 84 * e1| + |36 * e2| := abs_add_le _ _
  _ ≤ (|49 * e0| + |84 * e1|) + |36 * e2| := add_le_add (abs_sub _ _) le_rfl
  _ = 49 * |e0| + 84 * |e1| + 36 * |e2| := by
   simp only [abs_mul]
   norm_num
  _ ≤ 338 * E := by linarith [h0, h1, h2]
end Erdos964
end
section
namespace Erdos964
lemma zdm0 (R r : ℕ) (hr : 0 < r) (hrR : r < R) :
  let Q := (R - 1) / r
  0 ≤ Real.log Q ∧ Real.log Q ≤ Real.log (R : ℝ) - Real.log r ∧
   Real.log (R : ℝ) - Real.log r ≤ Real.log R ∧
   (Real.log (R : ℝ) - Real.log r) - Real.log Q ≤ Real.log 2 := by
 let Q := (R - 1) / r
 have hQ : 1 ≤ Q := Nat.div_pos (by omega) hr
 have hprod : r * Q ≤ R - 1 := Nat.mul_div_le (R - 1) r
 have hround : R ≤ 2 * (r * Q) := by
  have hrem := Nat.mod_lt (R - 1) hr
  have hdecomp := Nat.mod_add_div (R - 1) r
  have hmul := Nat.mul_le_mul_left r hQ
  change r * 1 ≤ r * ((R - 1) / r) at hmul
  dsimp only [Q]
  omega
 have hrpos : (0 : ℝ) < r := by exact_mod_cast hr
 have hQpos : (0 : ℝ) < Q := by exact_mod_cast hQ
 have hRpos : (0 : ℝ) < R := by exact_mod_cast hr.trans hrR
 have hlo := Real.log_le_log (mul_pos hrpos hQpos)
  (show (r : ℝ) * Q ≤ R by exact_mod_cast hprod.trans (Nat.sub_le R 1))
 have hhi := Real.log_le_log hRpos
  (show (R : ℝ) ≤ 2 * ((r : ℝ) * Q) by exact_mod_cast hround)
 rw [Real.log_mul hrpos.ne' hQpos.ne'] at hlo
 rw [Real.log_mul (by norm_num : (2 : ℝ) ≠ 0) (mul_pos hrpos hQpos).ne',
  Real.log_mul hrpos.ne' hQpos.ne'] at hhi
 have hlogr := Real.log_natCast_nonneg r
 have hlogQ := Real.log_natCast_nonneg Q
 exact ⟨hlogQ, by linarith, by linarith, by linarith⟩
lemma zjL0 (L x q e : ℝ) (hL : 0 < L)
  (hq : 0 ≤ q) (hqx : q ≤ x) (hxL : x ≤ L) (hgap : x - q ≤ e) :
  |((1 + 6 * x / L) * q - (3 / L) * q ^ 2) -
   L * zU0 (x / L)| ≤ 4 * e := by
 have hd : 0 ≤ x - q := sub_nonneg.mpr hqx
 have hdL : x - q ≤ L := by linarith
 have hsquare : (x - q) ^ 2 / L ≤ x - q := by
  apply (div_le_iff₀ hL).mpr
  nlinarith
 have hid : L * zU0 (x / L) -
   ((1 + 6 * x / L) * q - (3 / L) * q ^ 2) =
   (x - q) + 3 * (x - q) ^ 2 / L := by
  unfold zU0
  field_simp
  ring
 rw [abs_sub_comm, hid, abs_of_nonneg (by positivity)]
 rw [mul_div_assoc]
 linarith
lemma zjM0 (R r : ℕ) (hr : 0 < r) (hrR : r < R) :
  let Q := (R - 1) / r
  |((7 - 6 * Real.log r / Real.log R) * Real.log Q -
    (3 / Real.log R) * (Real.log Q) ^ 2) -
   Real.log R * zU0 (Real.log ((R : ℝ) / r) / Real.log R)| ≤
   4 * Real.log 2 := by
 have hR : (1 : ℝ) < R := by exact_mod_cast (show 1 < R by omega)
 have hlogR := Real.log_pos hR
 have hbounds := zdm0 R r hr hrR
 have h := zjL0 (Real.log R) (Real.log R - Real.log r)
  (Real.log ((R - 1) / r : ℕ)) (Real.log 2) hlogR hbounds.1 hbounds.2.1
  hbounds.2.2.1 hbounds.2.2.2
 have hlinear : 1 + 6 * (Real.log R - Real.log r) / Real.log R =
   7 - 6 * Real.log r / Real.log R := by
  field_simp
  ring
 rw [hlinear] at h
 rw [Real.log_div (by exact_mod_cast (show R ≠ 0 by omega)) (by exact_mod_cast hr.ne')]
 exact h
end Erdos964
end
section
namespace Erdos964
open BoundedGaps.Maynard Filter
open scoped Topology
lemma zjN0 :
  Tendsto (fun R : ℕ => Real.log (R - 1 : ℕ) / Real.log R) atTop (𝓝 1) := by
 have hlog : Tendsto (fun R : ℕ => Real.log R) atTop atTop :=
  Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
 apply tendsto_iff_norm_sub_tendsto_zero.mpr
 have hbound : ∀ᶠ R : ℕ in atTop,
   ‖Real.log (R - 1 : ℕ) / Real.log R - 1‖ ≤ Real.log 2 / Real.log R := by
  filter_upwards [eventually_ge_atTop 2] with R hR
  have hL : 0 < Real.log R := Real.log_pos (by exact_mod_cast (show 1 < R by omega))
  have hb := zdm0 R 1 (by decide) (by omega)
  simp only [Nat.div_one, Nat.cast_one, Real.log_one, sub_zero] at hb
  have hid : Real.log (R - 1 : ℕ) / Real.log R - 1 =
    (Real.log (R - 1 : ℕ) - Real.log R) / Real.log R := by field_simp
  rw [Real.norm_eq_abs, hid, abs_div, abs_of_pos hL,
   abs_of_nonpos (sub_nonpos.mpr hb.2.1)]
  exact div_le_div_of_nonneg_right (by linarith [hb.2.2.2]) hL.le
 exact squeeze_zero' (Eventually.of_forall (fun R => norm_nonneg _)) hbound
  (hlog.const_div_atTop (Real.log 2))
lemma zjO0 (M : ℕ) (hM : 0 < M)
  (h2M : 2 ∣ M) (h3M : 3 ∣ M) :
  Tendsto (fun R : ℕ => zN0 M R / (Real.log R) ^ 3) atTop
   (𝓝 ((zh0 M * za0 M ^ 3) * (19 / 15))) := by
 let A := zh0 M * za0 M ^ 3
 let G : ℕ → ℝ := fun R => A * zbi0 (Real.log (R - 1 : ℕ) / Real.log R)
 have hlog : Tendsto (fun R : ℕ => Real.log R) atTop atTop :=
  Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
 have hG : Tendsto G atTop (𝓝 (A * (19 / 15))) := by
  have hcont : Continuous zbi0 := by
   unfold zbi0
   fun_prop
  have h := (hcont.continuousAt.tendsto.comp zjN0).const_mul A
  simpa only [zjI0, G, Function.comp_apply] using h
 have herror : Tendsto (fun R : ℕ =>
   zN0 M R / (Real.log R) ^ 3 - G R) atTop (𝓝 0) := by
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  rw [Metric.tendsto_nhds]
  intro δ hδ
  let ε := δ / 676
  have hε : 0 < ε := by dsimp only [ε]; positivity
  obtain ⟨C, hC, hbound⟩ := zjK0 M hM h2M h3M ε hε
  have htail : Tendsto (fun R : ℕ => 338 * C / (Real.log R) ^ 3) atTop (𝓝 0) :=
   ((tendsto_pow_atTop (by decide : (3 : ℕ) ≠ 0)).comp hlog).const_div_atTop (338 * C)
  have hsmall := (tendsto_order.mp htail).2 (δ / 2) (by linarith)
  filter_upwards [eventually_ge_atTop 2, hsmall] with R hR hsmallR
  have hL : 0 < Real.log R := Real.log_pos (by exact_mod_cast (show 1 < R by omega))
  have hid : zN0 M R / (Real.log R) ^ 3 - G R =
    (zN0 M R - A * (Real.log R) ^ 3 *
     zbi0 (Real.log (R - 1 : ℕ) / Real.log R)) / (Real.log R) ^ 3 := by
   dsimp only [G]
   field_simp
  have hnorm : ‖zN0 M R / (Real.log R) ^ 3 - G R‖ ≤
    338 * ε + 338 * C / (Real.log R) ^ 3 := by
   rw [Real.norm_eq_abs, hid, abs_div, abs_of_pos (pow_pos hL 3)]
   calc
    _ ≤ 338 * (ε * (Real.log R) ^ 3 + C) / (Real.log R) ^ 3 :=
     div_le_div_of_nonneg_right (hbound R hR) (by positivity)
    _ = _ := by field_simp
  simp only [sub_zero, Real.dist_eq, Real.norm_eq_abs, abs_abs]
  have hfinal : ‖zN0 M R / (Real.log R) ^ 3 - G R‖ < δ := by
   dsimp only [ε] at hnorm
   linarith
  simpa only [Real.norm_eq_abs] using hfinal
 have h := herror.add hG
 simp only [zero_add] at h
 apply h.congr'
 exact Eventually.of_forall (fun R => by ring)
end Erdos964
end
section
namespace Erdos964
open scoped BigOperators ArithmeticFunction.omega
open BoundedGaps.Maynard
lemma zjP0 {C X l t : ℝ}
  (hC : 0 ≤ C) (hX : 0 ≤ X) (hl : 0 < l) (ht : 0 ≤ t) (htl : t ≤ 2 * l)
  (a k : ℕ) :
  Real.sqrt (6 * X * t ^ (2 * k)) *
    Real.sqrt (C * X / l ^ (2 * (a + k))) ≤
   (6 * 2 ^ k * Real.sqrt C) * X / l ^ a := by
 have hbase := zdW0 hC (Real.sqrt_nonneg X)
  hl ht htl a k
 rw [Real.sq_sqrt hX] at hbase
 have hid : 6 * X * t ^ (2 * k) = 3 * (2 * X * t ^ (2 * k)) := by ring
 rw [hid, Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 3), mul_assoc]
 have hthree : Real.sqrt 3 ≤ (3 : ℝ) :=
  (Real.sqrt_le_left (by norm_num)).mpr (by norm_num)
 calc
  _ ≤ 3 * (Real.sqrt (2 * X * t ^ (2 * k)) *
    Real.sqrt (C * X / l ^ (2 * (a + k)))) :=
   mul_le_mul_of_nonneg_right hthree (by positivity)
  _ ≤ 3 * ((2 * 2 ^ k * Real.sqrt C) * X / l ^ a) :=
   mul_le_mul_of_nonneg_left hbase (by norm_num)
  _ = _ := by ring
lemma zjQ0 (x m d : ℕ) (hx : 1 ≤ x) (hm : 0 < m)
  (S : Finset ℕ) (hS : S ⊆ Finset.Icc 1 x) (hsq : ∀ q ∈ S, Squarefree q)
  (hcut : ∀ q ∈ S, m * q ≤ x) :
  (∑ q ∈ S, ((d ^ ω q : ℕ) : ℝ) * zj0 x (m * q)) ≤
   Real.sqrt (6 * (x : ℝ) * (1 + Real.log x) ^ (2 * d ^ 2)) *
    Real.sqrt (∑ q ∈ S, zj0 x (m * q)) := by
 have hqpos (q : ℕ) (hq : q ∈ S) : 0 < q := (Finset.mem_Icc.mp (hS hq)).1
 have htau : (∑ q ∈ S, (((d ^ ω q : ℕ) : ℝ) ^ 2) / (m * q).totient) ≤
   (1 + Real.log x) ^ (2 * d ^ 2) := by
  apply le_trans _ (zdG0 d x S hS hsq)
  apply Finset.sum_le_sum
  intro q hq
  have hφq : (0 : ℝ) < q.totient := by exact_mod_cast Nat.totient_pos.mpr (hqpos q hq)
  have hφle : (q.totient : ℝ) ≤ (m * q).totient := by
   exact_mod_cast Nat.le_of_dvd (Nat.totient_pos.mpr (Nat.mul_pos hm (hqpos q hq)))
    (Nat.totient_dvd_of_dvd (dvd_mul_left q m))
  exact div_le_div_of_nonneg_left (sq_nonneg _) hφq hφle
 have htriv (q : ℕ) (hq : q ∈ S) :
   zj0 x (m * q) ≤ 6 * (x : ℝ) / (m * q).totient := by
  apply (zgk0 (Nat.mul_pos hm (hqpos q hq))
   ((hcut q hq).trans (Nat.le_succ x))).trans
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  have hxR : (1 : ℝ) ≤ x := by exact_mod_cast hx
  push_cast
  linarith
 have hweighted := zdH0 S
  (fun q => ((d ^ ω q : ℕ) : ℝ)) (fun q => zj0 x (m * q))
  (fun q => ((m * q).totient : ℝ)) (6 * (x : ℝ))
  (fun q _ => zbX0 x (m * q)) htriv
 apply hweighted.trans
 exact mul_le_mul_of_nonneg_right
  (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left htau (by positivity))) (Real.sqrt_nonneg _)
lemma zjR0 (a d m : ℕ) (hm : 0 < m)
  (θ : ℝ) (hθ : 0 < θ) (hθhalf : θ < 1 / 2) :
  ∃ C : ℝ, 0 ≤ C ∧ ∃ X₀ : ℕ, 4 ≤ X₀ ∧
   ∀ x : ℕ, X₀ ≤ x → ∀ S : Finset ℕ,
    S ⊆ Finset.Ioc 0 (modulusCutoff θ x) → (∀ q ∈ S, Squarefree q) →
   (∑ q ∈ S, ((d ^ ω q : ℕ) : ℝ) * zj0 x (m * q)) ≤
    C * (x : ℝ) / (Real.log (x : ℝ)) ^ a := by
 let θ' := (θ + 1 / 2) / 2
 have hθθ' : θ < θ' := by dsimp [θ']; linarith
 have hθ'half : θ' < 1 / 2 := by dsimp [θ']; linarith
 let b := 2 * (a + d ^ 2 + 1)
 have hb : (0 : ℝ) < b := by dsimp [b]; positivity
 obtain ⟨C, hC, X₁, hX₁, hbound⟩ := zfs0 hθ'half (b : ℝ) hb
 obtain ⟨X₂, hX₂, hmul⟩ := zca0 m hm θ θ' hθθ'
 refine ⟨6 * 2 ^ (d ^ 2) * Real.sqrt C, by positivity, max X₁ X₂,
  hX₂.trans (le_max_right _ _), ?_⟩
 intro x hx S hS hsq
 have hx4 : 4 ≤ x := hX₂.trans ((le_max_right _ _).trans hx)
 have hcut : modulusCutoff θ' x ≤ x := by
  have hreal : (modulusCutoff θ' x : ℝ) ≤ x :=
   (Nat.floor_le (Real.rpow_nonneg (Nat.cast_nonneg x) θ')).trans
    (Real.rpow_le_self_of_one_le (by exact_mod_cast (show 1 ≤ x by omega))
     (by linarith : θ' ≤ 1))
  exact_mod_cast hreal
 have hmulticut := hmul x ((le_max_right _ _).trans hx)
 have hqcut (q : ℕ) (hq : q ∈ S) : m * q ≤ modulusCutoff θ' x :=
  (Nat.mul_le_mul_left m (Finset.mem_Ioc.mp (hS hq)).2).trans hmulticut
 have hSx : S ⊆ Finset.Icc 1 x := by
  intro q hq
  exact Finset.mem_Icc.mpr ⟨(Finset.mem_Ioc.mp (hS hq)).1,
   (Nat.le_mul_of_pos_left q hm).trans ((hqcut q hq).trans hcut)⟩
 have hsum : (∑ q ∈ S, zj0 x (m * q)) ≤
   C * (x : ℝ) / (Real.log (x : ℝ)) ^ b := by
  have himage : S.image (fun q => m * q) ⊆ Finset.Icc 1 (modulusCutoff θ' x) := by
   intro q hq
   obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hq
   exact Finset.mem_Icc.mpr ⟨Nat.mul_pos hm (Finset.mem_Ioc.mp (hS ht)).1, hqcut t ht⟩
  have hsumimage : (∑ q ∈ S.image (fun q => m * q), zj0 x q) =
    ∑ q ∈ S, zj0 x (m * q) := by
   apply Finset.sum_image
   intro q _ t _ heq
   exact Nat.eq_of_mul_eq_mul_left hm heq
  rw [← hsumimage]
  have h := (Finset.sum_le_sum_of_subset_of_nonneg himage
   (fun q _ _ => zbX0 x q)).trans
   (hbound x ((le_max_left _ _).trans hx))
  change (∑ q ∈ S.image (fun q => m * q), zj0 x q) ≤
   C * (x : ℝ) / Real.rpow (Real.log (x : ℝ)) (b : ℝ) at h
  rw [Real.rpow_eq_pow, Real.rpow_natCast] at h
  exact h
 have hlogone := zbL0 hx4
 have hlogpos : 0 < Real.log (x : ℝ) := by linarith
 have hpow : (Real.log (x : ℝ)) ^ (2 * (a + d ^ 2)) ≤ (Real.log (x : ℝ)) ^ b := by
  apply pow_le_pow_right₀ hlogone
  dsimp [b]
  omega
 have hsum' : (∑ q ∈ S, zj0 x (m * q)) ≤
   C * (x : ℝ) / (Real.log (x : ℝ)) ^ (2 * (a + d ^ 2)) :=
  hsum.trans (div_le_div_of_nonneg_left (by positivity) (by positivity) hpow)
 calc
  _ ≤ Real.sqrt (6 * (x : ℝ) * (1 + Real.log x) ^ (2 * d ^ 2)) *
    Real.sqrt (∑ q ∈ S, zj0 x (m * q)) :=
   zjQ0 x m d (by omega) hm S hSx hsq
    (fun q hq => (hqcut q hq).trans hcut)
  _ ≤ Real.sqrt (6 * (x : ℝ) * (1 + Real.log x) ^ (2 * d ^ 2)) *
    Real.sqrt (C * (x : ℝ) / (Real.log (x : ℝ)) ^ (2 * (a + d ^ 2))) :=
   mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hsum') (Real.sqrt_nonneg _)
  _ ≤ _ := zjP0 hC (Nat.cast_nonneg x) hlogpos
   (by linarith) (by linarith) a (d ^ 2)
end Erdos964
end
section
namespace Erdos964
open BoundedGaps.Maynard
lemma zjS0 (U x p : ℕ) (hp : 0 < p) (hpx : p ≤ x)
  (θ : ℝ) (hθ : 0 ≤ θ) (hθ1 : θ ≤ 1)
  (hU : (U : ℝ) ≤ Real.rpow ((x : ℝ) / 2) θ) :
  U / p ≤ modulusCutoff θ (x / p) := by
 have hpp : (0 : ℝ) < p := by exact_mod_cast hp
 have hpone : (1 : ℝ) ≤ p := by exact_mod_cast hp
 have hq : 1 ≤ x / p := Nat.div_pos hpx hp
 have hround : x ≤ 2 * (p * (x / p)) := by
  have hrem := Nat.mod_lt x hp
  have hdecomp := Nat.mod_add_div x p
  have hmul := Nat.mul_le_mul_left p hq
  nlinarith
 have hroundR : (x : ℝ) / 2 ≤ p * (x / p : ℕ) := by
  have h : (x : ℝ) ≤ 2 * ((p : ℝ) * (x / p : ℕ)) := by exact_mod_cast hround
  linarith
 apply Nat.le_floor
 calc
  ((U / p : ℕ) : ℝ) ≤ (U : ℝ) / p := Nat.cast_div_le
  _ ≤ Real.rpow ((x : ℝ) / 2) θ / p := div_le_div_of_nonneg_right hU hpp.le
  _ ≤ Real.rpow ((p : ℝ) * (x / p : ℕ)) θ / p :=
   div_le_div_of_nonneg_right
    (Real.rpow_le_rpow (by positivity) hroundR hθ) hpp.le
  _ = Real.rpow (p : ℝ) θ * Real.rpow (x / p : ℕ) θ / p := by
   simp only [Real.rpow_eq_pow, Real.mul_rpow (Nat.cast_nonneg p) (Nat.cast_nonneg (x / p))]
  _ ≤ (p : ℝ) * Real.rpow (x / p : ℕ) θ / p :=
   div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_right (Real.rpow_le_self_of_one_le hpone hθ1)
     (Real.rpow_nonneg (Nat.cast_nonneg _) θ)) hpp.le
  _ = _ := by field_simp
end Erdos964
end
section
namespace Erdos964
open BoundedGaps.Maynard
lemma zdn0 (t : ℕ) (ht : 0 < t) (β : ℝ) :
  (modulusCutoff β t) ^ 2 ≤ modulusCutoff (2 * β) t := by
 apply Nat.le_floor
 rw [Nat.cast_pow]
 have htR : (0 : ℝ) < t := by exact_mod_cast ht
 calc
  _ ≤ (Real.rpow (t : ℝ) β) ^ 2 :=
   pow_le_pow_left₀ (Nat.cast_nonneg _) (Nat.floor_le (Real.rpow_nonneg htR.le β)) 2
  _ = _ := by
   have h : Real.rpow (t : ℝ) (β + β) =
     Real.rpow (t : ℝ) β * Real.rpow (t : ℝ) β := Real.rpow_add htR β β
   rw [two_mul, h, pow_two]
lemma zeJ0 (t : ℕ) (ht : 1 ≤ t) (θ : ℝ) (hθ : θ ≤ 1) :
  modulusCutoff θ t ≤ t := by
 have h : (modulusCutoff θ t : ℝ) ≤ t :=
  (Nat.floor_le (Real.rpow_nonneg (Nat.cast_nonneg t) θ)).trans
   (Real.rpow_le_self_of_one_le (by exact_mod_cast ht) hθ)
 exact_mod_cast h
lemma zeK0 (t K : ℕ) (ht : 1 ≤ t) (hK : 1 ≤ K)
  (β : ℝ) (hβ : 0 ≤ β) (hβ1 : β ≤ 1) :
  1 ≤ modulusCutoff β t ∧ modulusCutoff β t ≤ K * t := by
 constructor
 ·apply Nat.le_floor
  rw [Nat.cast_one, Real.rpow_eq_pow]
  exact Real.one_le_rpow (by exact_mod_cast ht : (1 : ℝ) ≤ t) hβ
 ·exact (zeJ0 t ht β hβ1).trans (Nat.le_mul_of_pos_left t hK)
lemma zjT0 (t L : ℕ) (ht : 1 ≤ t) (htL : t ≤ L)
  (β θ : ℝ) (hβ : 0 ≤ β) (hβθ : 2 * β ≤ θ) :
  (modulusCutoff β t) ^ 2 ≤ modulusCutoff θ L := by
 apply (zdn0 t ht β).trans
 apply Nat.floor_mono
 exact (Real.rpow_le_rpow_of_exponent_le
  (by exact_mod_cast ht : (1 : ℝ) ≤ t) hβθ).trans
  (Real.rpow_le_rpow (Nat.cast_nonneg t) (by exact_mod_cast htL) (by linarith))
lemma zjU0 (t : ℕ) (ht : 0 < t) (β : ℝ) :
  (modulusCutoff β t : ℝ) ≤ Real.rpow (t ^ 2 : ℕ) (β / 2) := by
 have htR : (0 : ℝ) < t := by exact_mod_cast ht
 have hpower : Real.rpow (t ^ 2 : ℕ) (β / 2) = Real.rpow (t : ℝ) β := by
  rw [Nat.cast_pow]
  simp only [Real.rpow_eq_pow]
  rw [← Real.rpow_two, ← Real.rpow_mul htR.le]
  congr 1
  ring
 rw [hpower]
 exact Nat.floor_le (Real.rpow_nonneg htR.le β)
lemma zjV0 (m : ℕ) (hm : 0 < m)
  (β : ℝ) (hβ : β < 1 / 2) :
  ∃ t₀ : ℕ, 4 ≤ t₀ ∧ ∀ t : ℕ, t₀ ≤ t → m * (modulusCutoff β t) ^ 2 ≤ t := by
 let θ := (2 * β + 1) / 2
 have hgap : 2 * β < θ := by dsimp [θ]; linarith
 have hθ : θ ≤ 1 := by dsimp [θ]; linarith
 obtain ⟨t₀, ht₀, hmul⟩ := zca0 m hm (2 * β) θ hgap
 refine ⟨t₀, ht₀, ?_⟩
 intro t ht
 have htpos : 0 < t := by omega
 calc
  _ ≤ m * modulusCutoff (2 * β) t :=
   Nat.mul_le_mul_left m (zdn0 t htpos β)
  _ ≤ modulusCutoff θ t := hmul t ht
  _ ≤ t := zeJ0 t htpos θ hθ
lemma zjW0 (β θ : ℝ) (hβθ : β < θ)
  (hθ : 0 ≤ θ) (hθ1 : θ ≤ 1) :
  ∃ t₀ : ℕ, 4 ≤ t₀ ∧ ∀ t : ℕ, t₀ ≤ t →
   ∀ x : ℕ, t ^ 2 ≤ x → ∀ p : ℕ, 0 < p → p ≤ x →
    (modulusCutoff β t) ^ 2 / p ≤ modulusCutoff θ (x / p) := by
 obtain ⟨t₀, ht₀, hmul⟩ := zca0 2 (by decide)
  (2 * β) (2 * θ) (by linarith)
 refine ⟨t₀, ht₀, ?_⟩
 intro t ht x htx p hp hpx
 have htpos : 0 < t := by omega
 have htR : (0 : ℝ) < t := by exact_mod_cast htpos
 have htwice : 2 * (modulusCutoff β t) ^ 2 ≤ modulusCutoff (2 * θ) t :=
  (Nat.mul_le_mul_left 2 (zdn0 t htpos β)).trans (hmul t ht)
 have htwiceR : 2 * (modulusCutoff β t : ℝ) ^ 2 ≤ Real.rpow (t : ℝ) (2 * θ) := by
  have h : 2 * (modulusCutoff β t : ℝ) ^ 2 ≤ (modulusCutoff (2 * θ) t : ℝ) := by
   exact_mod_cast htwice
  exact h.trans (Nat.floor_le (Real.rpow_nonneg htR.le (2 * θ)))
 have hpower : Real.rpow (t : ℝ) (2 * θ) = Real.rpow ((t : ℝ) ^ 2) θ := by
  simp only [Real.rpow_eq_pow, Real.rpow_mul htR.le, Real.rpow_two]
 have hbase : (t : ℝ) ^ 2 ≤ x := by exact_mod_cast htx
 have hupper : Real.rpow (t : ℝ) (2 * θ) ≤ Real.rpow (x : ℝ) θ := by
  rw [hpower]
  exact Real.rpow_le_rpow (sq_nonneg _) hbase hθ
 have htwo : Real.rpow (2 : ℝ) θ ≤ 2 := Real.rpow_le_self_of_one_le (by norm_num) hθ1
 have hhalf : Real.rpow (x : ℝ) θ / 2 ≤ Real.rpow ((x : ℝ) / 2) θ := by
  have hdiv : Real.rpow ((x : ℝ) / 2) θ = Real.rpow (x : ℝ) θ / Real.rpow (2 : ℝ) θ := by
   simp only [Real.rpow_eq_pow, Real.div_rpow (Nat.cast_nonneg x) (by norm_num : (0 : ℝ) ≤ 2)]
  rw [hdiv]
  exact div_le_div_of_nonneg_left (Real.rpow_nonneg (Nat.cast_nonneg x) θ)
   (Real.rpow_pos_of_pos (by norm_num) θ) htwo
 apply zjS0 ((modulusCutoff β t) ^ 2) x p hp hpx θ hθ hθ1
 rw [Nat.cast_pow]
 exact (show (modulusCutoff β t : ℝ) ^ 2 ≤ Real.rpow (x : ℝ) θ / 2 by
  linarith [htwiceR.trans hupper]).trans hhalf
end Erdos964
end
section
namespace Erdos964
open BoundedGaps.Maynard
noncomputable def zt0 (η : ℝ) (K t : ℕ) : Finset ℕ := by
 classical
 exact (t / (K + 1)).primesLE.filter (fun p => Real.rpow (K * t : ℕ) η < p)
lemma zM0 (η : ℝ) (K t p : ℕ)
  (hp : p ∈ zt0 η K t) :
  p.Prime ∧ p ≤ t / (K + 1) ∧ Real.rpow (K * t : ℕ) η < p := by
 have hp' := Finset.mem_filter.mp hp
 have hp'' := Nat.mem_primesLE.mp hp'.1
 exact ⟨hp''.2, hp''.1, hp'.2⟩
lemma zeL0 (η : ℝ) (K t p : ℕ) (hK : 1 ≤ K)
  (hp : p ∈ zt0 η K t) : p ≤ K * t := by
 exact (zM0 η K t p hp).2.1.trans
  ((Nat.div_le_self t (K + 1)).trans (Nat.le_mul_of_pos_left t hK))
lemma zdo0 (η : ℝ) (K t p : ℕ)
  (hp : p ∈ zt0 η K t) : p * (K * t) ≤ t ^ 2 := by
 have hpmul := (Nat.le_div_iff_mul_le (Nat.succ_pos K)).mp
  (zM0 η K t p hp).2.1
 have hpk : p * K ≤ t := (Nat.mul_le_mul_left p (Nat.le_succ K)).trans hpmul
 simpa only [Nat.mul_assoc, pow_two] using Nat.mul_le_mul_right t hpk
lemma zdp0 (m c K t : ℕ) (hm : 1 ≤ m) (hc : 1 ≤ c)
  (ht : 2 ≤ t) (hK : 2 * m + c ≤ K ^ 2) :
  t ^ 2 ≤ m * t ^ 2 + c - 1 ∧
   m * t ^ 2 + c - 1 ≤ m * (2 * t ^ 2) + c - 1 ∧
   m * (2 * t ^ 2) + c - 1 ≤ (K * t) ^ 2 := by
 have htpos : 0 < t ^ 2 := by positivity
 have hmt : t ^ 2 ≤ m * t ^ 2 := Nat.le_mul_of_pos_left _ hm
 have hm2t : m * t ^ 2 ≤ m * (2 * t ^ 2) := Nat.mul_le_mul_left m (by omega)
 have hct : c ≤ c * t ^ 2 := Nat.le_mul_of_pos_right c htpos
 have hcap : m * (2 * t ^ 2) + c ≤ (K * t) ^ 2 := by
  calc
   _ ≤ (2 * m + c) * t ^ 2 := by nlinarith
   _ ≤ K ^ 2 * t ^ 2 := Nat.mul_le_mul_right _ hK
   _ = _ := by ring
 omega
lemma zjX0 (P : Finset ℕ) (L x z : ℕ) (hxz : x ≤ z) :
  zw0 P L x z ⊆ Finset.Ioc x z := by
 intro n hn
 rw [zdZ0 P L x z hxz] at hn
 have hn' := Finset.mem_filter.mp hn
 obtain ⟨r, hr, rfl⟩ := Finset.mem_image.mp hn'.1
 exact Finset.mem_Ioc.mpr ⟨hn'.2, (Finset.mem_filter.mp hr).2⟩
lemma zjY0 (P : Finset ℕ) (L a b : ℕ)
  (ha : 0 < a) (hab : a ≤ b) :
  zw0 P L (a - 1) (b - 1) ⊆ Finset.Ico a b := by
 intro n hn
 have h := Finset.mem_Ioc.mp
  (zjX0 P L (a - 1) (b - 1) (Nat.sub_le_sub_right hab 1) hn)
 exact Finset.mem_Ico.mpr (by omega)
lemma zeM0 (m : ℕ) (hm : 0 < m)
  (η : ℝ) (hη : 0 < η) :
  ∃ t₀ : ℕ, 4 ≤ t₀ ∧ ∀ t : ℕ, t₀ ≤ t → ∀ K : ℕ, 1 ≤ K →
   ∀ p ∈ zt0 η K t, p.Coprime m := by
 obtain ⟨t₀, ht₀, hmul⟩ := zca0 m hm 0 η hη
 refine ⟨t₀, ht₀, ?_⟩
 intro t ht K hK p hp
 have htL : t ≤ K * t := Nat.le_mul_of_pos_left t hK
 have h := hmul (K * t) (ht.trans htL)
 have hzero : modulusCutoff 0 (K * t) = 1 := by
  simp only [modulusCutoff, Real.rpow_eq_pow, Real.rpow_zero, Nat.floor_one]
 rw [hzero, mul_one] at h
 have hmR : (m : ℝ) ≤ Real.rpow (K * t : ℕ) η :=
  (show (m : ℝ) ≤ (modulusCutoff η (K * t) : ℝ) by exact_mod_cast h).trans
   (Nat.floor_le (Real.rpow_nonneg (Nat.cast_nonneg _) η))
 have hp' := zM0 η K t p hp
 apply hp'.1.coprime_iff_not_dvd.mpr
 intro hpm
 have hpmR : (p : ℝ) ≤ m := by exact_mod_cast Nat.le_of_dvd hm hpm
 exact (not_le_of_gt hp'.2.2) (hpmR.trans hmR)
lemma zjZ0 (m c K : ℕ) (hm : 1 ≤ m) (hc : 1 ≤ c)
  (hK : 1 ≤ K) (hKsize : 2 * m + c ≤ K ^ 2)
  (β η θβ θp : ℝ) (hβ : 0 < β) (hη : 0 < η) (hβθβ : 2 * β ≤ θβ)
  (hβθp : β < θp) (hθphalf : θp < 1 / 2) :
  ∃ t₀ : ℕ, 4 ≤ t₀ ∧ ∀ t : ℕ, t₀ ≤ t →
   let R := modulusCutoff β t
   let L := K * t
   let P := zt0 η K t
   let x := m * t ^ 2 + c - 1
   let z := m * (2 * t ^ 2) + c - 1
   1 ≤ R ∧ R ≤ L ∧ m * R ^ 2 ≤ L ∧ R ^ 2 ≤ modulusCutoff θβ L ∧
    x ∈ Finset.Icc 1 (L ^ 2) ∧ z ∈ Finset.Icc 1 (L ^ 2) ∧ x ≤ z ∧
    (∀ p ∈ P, p.Prime ∧ p ≤ L ∧ Real.rpow (L : ℝ) η < p ∧ p.Coprime m ∧
     p * L ≤ x ∧ R ^ 2 / p ≤ modulusCutoff θp (x / p)) ∧
    zw0 P L x z ⊆ Finset.Ico (m * t ^ 2 + c) (m * (2 * t ^ 2) + c) := by
 have hβhalf : β < 1 / 2 := hβθp.trans hθphalf
 obtain ⟨tM, htM, hM⟩ := zjV0 m hm β hβhalf
 obtain ⟨tP, htP, hPrime⟩ := zjW0 β θp hβθp
  (hβ.trans hβθp).le (by linarith)
 obtain ⟨tC, htC, hC⟩ := zeM0 m hm η hη
 refine ⟨max tM (max tP tC), htM.trans (le_max_left _ _), ?_⟩
 intro t ht
 have hMt : tM ≤ t := (le_max_left _ _).trans ht
 have hPt : tP ≤ t := (le_max_left _ _).trans ((le_max_right _ _).trans ht)
 have hCt : tC ≤ t := (le_max_right _ _).trans ((le_max_right _ _).trans ht)
 have ht4 : 4 ≤ t := htM.trans hMt
 have htL : t ≤ K * t := Nat.le_mul_of_pos_left t hK
 have hR := zeK0 t K (by omega) hK β hβ.le (by linarith)
 have hends := zdp0 m c K t hm hc (by omega) hKsize
 refine ⟨hR.1, hR.2, (hM t hMt).trans htL,
  zjT0 t (K * t) (by omega) htL β θβ hβ.le hβθβ,
  Finset.mem_Icc.mpr ⟨?_, hends.2.1.trans hends.2.2⟩,
  Finset.mem_Icc.mpr ⟨?_, hends.2.2⟩, hends.2.1, ?_, ?_⟩
 ·have ht2 : 1 ≤ t ^ 2 := by nlinarith
  exact ht2.trans hends.1
 ·have ht2 : 1 ≤ t ^ 2 := by nlinarith
  exact (ht2.trans hends.1).trans hends.2.1
 ·intro p hp
  have hp' := zM0 η K t p hp
  have hpt : p ≤ t := hp'.2.1.trans (Nat.div_le_self t (K + 1))
  have hpx : p ≤ m * t ^ 2 + c - 1 :=
   (hpt.trans (by nlinarith : t ≤ t ^ 2)).trans hends.1
  exact ⟨hp'.1, zeL0 η K t p hK hp, hp'.2.2,
   hC t hCt K hK p hp,
   (zdo0 η K t p hp).trans hends.1,
   hPrime t hPt _ hends.1 p hp'.1.pos hpx⟩
 ·apply zjY0
  ·omega
  ·exact Nat.add_le_add_right (Nat.mul_le_mul_left m (by omega)) c
end Erdos964
end
section
namespace Erdos964
open Asymptotics BoundedGaps.Maynard Filter
open scoped Asymptotics Topology
lemma zci0 (β : ℝ) (hβ : 0 < β) :
  Tendsto (modulusCutoff β) atTop atTop := by
 change Tendsto (fun t : ℕ => ⌊Real.rpow (t : ℝ) β⌋₊) atTop atTop
 have hp : Tendsto (fun t : ℕ => (t : ℝ) ^ β) atTop atTop :=
  (tendsto_rpow_atTop hβ).comp tendsto_natCast_atTop_atTop
 simpa only [modulusCutoff, Real.rpow_eq_pow, Function.comp_def] using
  tendsto_nat_floor_atTop.comp hp
lemma zbc0 (β : ℝ) (hβ : 0 < β) :
  Tendsto (fun t : ℕ => Real.log (modulusCutoff β t)) atTop atTop :=
 Real.tendsto_log_atTop.comp
  (tendsto_natCast_atTop_atTop.comp (zci0 β hβ))
lemma zcj0 (β : ℝ) (hβ : 0 < β) :
  Tendsto (fun t : ℕ => Real.log (modulusCutoff β t) / Real.log t) atTop (𝓝 β) := by
 have hp : Tendsto (fun t : ℕ => (t : ℝ) ^ β) atTop atTop :=
  (tendsto_rpow_atTop hβ).comp tendsto_natCast_atTop_atTop
 have hf : (fun t : ℕ => (modulusCutoff β t : ℝ)) ~[atTop]
   (fun t : ℕ => (t : ℝ) ^ β) := by
  simpa only [modulusCutoff, Real.rpow_eq_pow, Function.comp_def] using
   (isEquivalent_nat_floor (R := ℝ)).comp_tendsto hp
 have hlog := hf.log hp
 have htarget : Tendsto (fun t : ℕ => Real.log ((t : ℝ) ^ β) / Real.log t)
   atTop (𝓝 β) := by
  apply tendsto_const_nhds.congr'
  filter_upwards [eventually_ge_atTop 2] with t ht
  have htpos : (0 : ℝ) < t := by exact_mod_cast (show 0 < t by omega)
  have hlogt : 0 < Real.log t := Real.log_pos (by exact_mod_cast (show 1 < t by omega))
  rw [Real.log_rpow htpos]
  field_simp
 have hdiv := hlog.div (IsEquivalent.refl (u := fun t : ℕ => Real.log t))
 exact hdiv.symm.tendsto_nhds htarget
lemma zdq0 (β : ℝ) (hβ : 0 < β) :
  Tendsto (fun t : ℕ => Real.log (modulusCutoff β t) / Real.log (t ^ 2 : ℕ))
   atTop (𝓝 (β / 2)) := by
 have h := (zcj0 β hβ).div_const 2
 apply h.congr'
 filter_upwards [] with t
 rw [Nat.cast_pow, Real.log_pow]
 norm_num
 ring
end Erdos964
end
section
namespace Erdos964
open Filter
open scoped Topology
lemma zeN0 {ι : Type*} {l : Filter ι}
  (f g N L : ι → ℝ) (C : ℝ) (hN : ∀ᶠ i in l, 0 < N i)
  (hL : Tendsto L l atTop) (herror : ∀ᶠ i in l, |f i - g i| ≤ C * N i) :
  Tendsto (fun i => f i / (N i * (L i) ^ 3) - g i / (N i * (L i) ^ 3)) l (𝓝 0) := by
 have htail : Tendsto (fun i => C / (L i) ^ 3) l (𝓝 0) :=
  ((tendsto_pow_atTop (by decide : (3 : ℕ) ≠ 0)).comp hL).const_div_atTop C
 apply (tendsto_iff_norm_sub_tendsto_zero (E := ℝ)).mpr
 apply squeeze_zero' (Eventually.of_forall (fun i => norm_nonneg _)) _ htail
 filter_upwards [hN, herror, hL.eventually (eventually_gt_atTop 0)] with i hNi hi hLi
 simp only [sub_zero, Real.norm_eq_abs]
 rw [← sub_div, abs_div, abs_of_pos (mul_pos hNi (pow_pos hLi 3))]
 calc
  _ ≤ (C * N i) / (N i * (L i) ^ 3) :=
   div_le_div_of_nonneg_right hi (by positivity)
  _ = C / (L i) ^ 3 := by field_simp
end Erdos964
end
section
namespace Erdos964
open BoundedGaps.Maynard Filter
open scoped Topology
lemma zka0 (A B : Fin 3 → ℕ)
  (hA : ∀ i, 0 < A i) (hne : ∀ i j, i ≠ j → A i * B j ≠ A j * B i)
  (hadm : ∀ p, p.Prime → ∃ n : ℕ, ∀ i, ¬ p ∣ A i * n + B i)
  (v : ℕ) (β : ℝ) (hβ : 0 < β) (hβ1 : β < 1) :
  Tendsto (fun t : ℕ => zbS0 A B hA hne hadm v
   (t ^ 2) (modulusCutoff β t) /
    (((t ^ 2 : ℕ) : ℝ) * (Real.log (modulusCutoff β t)) ^ 3)) atTop
   (𝓝 ((zh0 (zb0 A B) *
    za0 (zb0 A B) ^ 3) * (19 / 15))) := by
 let M := zb0 A B
 let N : ℕ → ℝ := fun t => (t ^ 2 : ℕ)
 let L : ℕ → ℝ := fun t => Real.log (modulusCutoff β t)
 let f : ℕ → ℝ := fun t => zbS0 A B hA hne hadm v
  (t ^ 2) (modulusCutoff β t)
 let g : ℕ → ℝ := fun t => N t * zN0 M (modulusCutoff β t)
 have hM : 0 < M := zbB0 A B hA hne
 have h2M : 2 ∣ M := zbC0 A B hA hne hadm 2
  Nat.prime_two (by decide)
 have h3M : 3 ∣ M := zbC0 A B hA hne hadm 3
  Nat.prime_three (by decide)
 have hN : ∀ᶠ t : ℕ in atTop, 0 < N t := by
  filter_upwards [eventually_ge_atTop 2] with t ht
  dsimp only [N]
  positivity
 have hL : Tendsto L atTop atTop := zbc0 β hβ
 have hmain : Tendsto (fun t => g t / (N t * (L t) ^ 3)) atTop
   (𝓝 ((zh0 M * za0 M ^ 3) * (19 / 15))) := by
  have h := (zjO0 M hM h2M h3M).comp
   (zci0 β hβ)
  apply h.congr'
  filter_upwards [hN] with t hNt
  change zN0 M (modulusCutoff β t) / (L t) ^ 3 =
   g t / (N t * (L t) ^ 3)
  dsimp only [g]
  rw [mul_div_mul_left _ _ hNt.ne']
 obtain ⟨N₀, hN₀, hbound⟩ := ziM0 0 (β / 2)
  (by positivity) (by linarith)
 have herror : ∀ᶠ t : ℕ in atTop, |f t - g t| ≤ 1 * N t := by
  filter_upwards [eventually_ge_atTop (max N₀ 2)] with t ht
  have ht2 : 2 ≤ t := (le_max_right _ _).trans ht
  have htN : N₀ ≤ t ^ 2 := by have := (le_max_left N₀ 2).trans ht; nlinarith
  have hRone : 1 ≤ modulusCutoff β t :=
   (zeK0 t 1 (by omega) (by decide) β hβ.le hβ1.le).1
  have h := hbound (t ^ 2) htN A B hA hne hadm v (modulusCutoff β t) hRone
   (zjU0 t (by omega) β)
  simpa only [f, g, N, M, zbS0,
   zcf0, pow_zero, div_one, one_mul] using h
 have hdiff := zeN0 f g N L 1 hN hL herror
 have h := hdiff.add hmain
 simp only [zero_add] at h
 apply h.congr'
 exact Eventually.of_forall (fun t => by change (_ - _) + _ = _; ring)
end Erdos964
end
section
namespace Erdos964
open scoped BigOperators
lemma zkb0 (A B : Fin 3 → ℕ) (j : Fin 3)
  (P Q : Finset ℕ) (x y u : ℕ) (hP : ∀ p ∈ P, p.Prime) :
  zbe0 A B j P Q x y u =
   ∑ p ∈ P, ((zp0 A B j (u / Nat.gcd u p)).card : ℝ) *
    ((primeSlice Q p x y).card / (A j * (u / Nat.gcd u p)).totient) := by
 let f (p : ℕ) : ℝ :=
  (zp0 A B j (u / Nat.gcd u p)).card *
   ((primeSlice Q p x y).card / (A j * (u / Nat.gcd u p)).totient)
 have hsplit := Finset.sum_filter_add_sum_filter_not P (fun p => ¬ p ∣ u) f
 simp only [not_not] at hsplit
 rw [← hsplit]
 unfold zbe0
 rw [Finset.sum_div, Finset.mul_sum]
 congr 1
 ·apply Finset.sum_congr rfl
  intro p hp
  have hp' := Finset.mem_filter.mp hp
  have hcop := ((hP p hp'.1).coprime_iff_not_dvd.mpr hp'.2).symm
  simp only [f, hcop.gcd_eq_one, Nat.div_one]
 ·apply Finset.sum_congr rfl
  intro p hp
  simp only [f, Nat.gcd_eq_right (Finset.mem_filter.mp hp).2]
lemma zkc0 (s : BoundingSieve)
  (hdensity : ∀ p, p.Prime → p ∣ s.prodPrimes → s.nu p = (2 : ℝ) / ((p : ℝ) - 1))
  (u : ℕ) (hu : u ∣ s.prodPrimes) :
  s.nu u = (2 : ℝ) ^ u.primeFactors.card / u.totient := by
 rw [← BoundingSieve.prod_primeFactors_nu hu,
  zcx0 u (s.prodPrimes_squarefree.squarefree_of_dvd hu)]
 calc
  _ = ∏ p ∈ u.primeFactors, (2 : ℝ) / ((p : ℝ) - 1) := by
   apply Finset.prod_congr rfl
   intro p hp
   exact hdensity p (Nat.prime_of_mem_primeFactors hp)
    ((Nat.dvd_of_mem_primeFactors hp).trans hu)
  _ = _ := by rw [Finset.prod_div_distrib, Finset.prod_const]
lemma zkd0 (A B : Fin 3 → ℕ) (j : Fin 3)
  (P Q : Finset ℕ) (x y u : ℕ) (hP : ∀ p ∈ P, p.Prime)
  (s : BoundingSieve) (hu : u ∣ s.prodPrimes) (hcop : s.prodPrimes.Coprime (A j))
  (hdensity : ∀ p, p.Prime → p ∣ s.prodPrimes → s.nu p = (2 : ℝ) / ((p : ℝ) - 1))
  (hroots : ∀ q, q ∣ s.prodPrimes →
   (zp0 A B j q).card = 2 ^ q.primeFactors.card) :
  zbe0 A B j P Q x y u =
   1 / (A j).totient * ∑ p ∈ P,
    (primeSlice Q p x y).card * s.nu (u / Nat.gcd u p) := by
 rw [zkb0 A B j P Q x y u hP, Finset.mul_sum]
 apply Finset.sum_congr rfl
 intro p _
 have hdiv : u / Nat.gcd u p ∣ s.prodPrimes :=
  (Nat.div_dvd_of_dvd (Nat.gcd_dvd_left u p)).trans hu
 have hcopq := (hcop.coprime_dvd_left hdiv).symm
 rw [hroots _ hdiv, Nat.cast_pow, Nat.cast_ofNat,
  Nat.totient_mul hcopq, Nat.cast_mul, zkc0 s hdensity _ hdiv]
 ring
lemma zke0 (A B : Fin 3 → ℕ)
  (j : Fin 3) (v : ℕ) (P Q : Finset ℕ) (x y u : ℕ) (hP : ∀ p ∈ P, p.Prime)
  (s : BoundingSieve) (hu : u ∣ s.prodPrimes)
  (hcop : s.prodPrimes.Coprime (zb0 A B))
  (hdensity : ∀ p, p.Prime → p ∣ s.prodPrimes → s.nu p = (2 : ℝ) / ((p : ℝ) - 1)) :
  zbe0 (fun i => A i * zb0 A B)
   (fun i => A i * v + B i) j P Q x y u =
   1 / (A j * zb0 A B).totient * ∑ p ∈ P,
    (primeSlice Q p x y).card * s.nu (u / Nat.gcd u p) := by
 apply zkd0 _ _ j P Q x y u hP s hu
  ((hcop.coprime_dvd_right (zct0 A B j)).mul_right hcop) hdensity
 intro q hq
 exact zcR0 A B v q j
  (s.prodPrimes_squarefree.squarefree_of_dvd hq) (hcop.coprime_dvd_left hq)
lemma zkf0 (s : BoundingSieve) (p : ℕ)
  (hp : 0 < p) (w : ℕ → ℝ) :
  zK0 s p w =
   ∑ d ∈ s.prodPrimes.divisors, ∑ e ∈ s.prodPrimes.divisors,
    s.nu (Nat.lcm d e / Nat.gcd (Nat.lcm d e) p) * (w d * w e) := by
 rw [zhW0 s p hp w]
 apply Finset.sum_congr rfl
 intro d _
 apply Finset.sum_congr rfl
 intro e _
 have hstrip (n : ℕ) : p * (n / Nat.gcd n p) = Nat.lcm n p := by
  rw [← Nat.mul_div_assoc p (Nat.gcd_dvd_left n p), Nat.mul_comm p n,
   Nat.lcm_eq_mul_div]
 rw [← hstrip (Nat.lcm d e), Nat.mul_div_cancel_left _ hp]
lemma zkg0 (s : BoundingSieve) (P : Finset ℕ)
  (hP : ∀ p ∈ P, 0 < p) (c w : ℕ → ℝ) :
  (∑ d ∈ s.prodPrimes.divisors, ∑ e ∈ s.prodPrimes.divisors,
   (∑ p ∈ P, c p * s.nu (Nat.lcm d e / Nat.gcd (Nat.lcm d e) p)) * (w d * w e)) =
   ∑ p ∈ P, c p * zK0 s p w := by
 simp_rw [Finset.sum_mul]
 simp_rw [Finset.sum_comm (t := P)]
 apply Finset.sum_congr rfl
 intro p hp
 rw [zkf0 s p (hP p hp) w, Finset.mul_sum]
 apply Finset.sum_congr rfl
 intro d _
 rw [Finset.mul_sum]
 apply Finset.sum_congr rfl
 intro e _
 ring
lemma zkh0 (A B : Fin 3 → ℕ)
  (j : Fin 3) (v : ℕ) (P Q : Finset ℕ) (x y : ℕ) (hP : ∀ p ∈ P, p.Prime)
  (s : BoundingSieve) (w : ℕ → ℝ)
  (hcop : s.prodPrimes.Coprime (zb0 A B))
  (hdensity : ∀ p, p.Prime → p ∣ s.prodPrimes → s.nu p = (2 : ℝ) / ((p : ℝ) - 1)) :
  (∑ d ∈ s.prodPrimes.divisors, ∑ e ∈ s.prodPrimes.divisors,
   zbe0 (fun i => A i * zb0 A B)
    (fun i => A i * v + B i) j P Q x y (Nat.lcm d e) * (w d * w e)) =
   1 / (A j * zb0 A B).totient *
    ∑ p ∈ P, (primeSlice Q p x y).card * zK0 s p w := by
 calc
  _ = ∑ d ∈ s.prodPrimes.divisors, ∑ e ∈ s.prodPrimes.divisors,
    (1 / (A j * zb0 A B).totient *
     ∑ p ∈ P, (primeSlice Q p x y).card *
      s.nu (Nat.lcm d e / Nat.gcd (Nat.lcm d e) p)) * (w d * w e) := by
   apply Finset.sum_congr rfl
   intro d hd
   apply Finset.sum_congr rfl
   intro e he
   rw [zke0 A B j v P Q x y
    (Nat.lcm d e) hP s (Nat.lcm_dvd (Nat.dvd_of_mem_divisors hd)
     (Nat.dvd_of_mem_divisors he)) hcop hdensity]
  _ = 1 / (A j * zb0 A B).totient *
    ∑ d ∈ s.prodPrimes.divisors, ∑ e ∈ s.prodPrimes.divisors,
     (∑ p ∈ P, (primeSlice Q p x y).card *
      s.nu (Nat.lcm d e / Nat.gcd (Nat.lcm d e) p)) * (w d * w e) := by
   symm
   rw [Finset.mul_sum]
   apply Finset.sum_congr rfl
   intro d _
   rw [Finset.mul_sum]
   apply Finset.sum_congr rfl
   intro e _
   ring
  _ = _ := by
   rw [zkg0 s P (fun p hp => (hP p hp).pos)]
end Erdos964
end
section
namespace Erdos964
open scoped BigOperators
noncomputable def zV0 (M R p : ℕ) : ℝ :=
 ∑ r ∈ (Finset.Ico 1 R).filter (fun r => Squarefree r ∧ r.Coprime M),
  if p ∣ r then 0 else zbd0 3 r *
   (zq0 (zi0 M R) (scalarLinearY R) r -
    zq0 (zi0 M R) (scalarLinearY R) (p * r)) ^ 2
noncomputable def zbH0 (M R : ℕ) (P Q : Finset ℕ) (x z : ℕ) : ℝ :=
 ∑ p ∈ P, (primeSlice Q p x z).card * zV0 M R p
lemma zki0 (M R p : ℕ) (hp : p.Prime)
  (s t : BoundingSieve) (hsP : s.prodPrimes = zi0 M R)
  (htP : t.prodPrimes = s.prodPrimes)
  (hs : ∀ q, q.Prime → q ∣ s.prodPrimes → s.nu q = (3 : ℝ) / q)
  (ht : ∀ q, q.Prime → q ∣ s.prodPrimes → t.nu q = (2 : ℝ) / ((q : ℝ) - 1)) :
  zV0 M R p =
   zK0 t p (zc0 s (scalarLinearY R)) := by
 rw [zif0 s t htP hs ht (scalarLinearY R) p hp,
  hsP]
 symm
 apply zem0
 intro r hr
 by_cases hpr : p ∣ r
 ·exact if_pos hpr
 ·rw [if_neg hpr,
   zcX0 (zi0 M R) R
    (scalarLinearY R) (zbG0 R) r hr,
   zcX0 (zi0 M R) R
    (scalarLinearY R) (zbG0 R) (p * r)
    (hr.trans (Nat.le_mul_of_pos_left r hp.pos))]
  simp only [sub_self, zero_pow (by decide : 2 ≠ 0), mul_zero]
lemma zkj0 (M R : ℕ) (P Q : Finset ℕ) (x z : ℕ)
  (hP : ∀ p ∈ P, p.Prime)
  (s t : BoundingSieve) (hsP : s.prodPrimes = zi0 M R)
  (htP : t.prodPrimes = s.prodPrimes)
  (hs : ∀ q, q.Prime → q ∣ s.prodPrimes → s.nu q = (3 : ℝ) / q)
  (ht : ∀ q, q.Prime → q ∣ s.prodPrimes → t.nu q = (2 : ℝ) / ((q : ℝ) - 1)) :
  zbH0 M R P Q x z =
   ∑ p ∈ P, (primeSlice Q p x z).card *
    zK0 t p (zc0 s (scalarLinearY R)) := by
 unfold zbH0
 apply Finset.sum_congr rfl
 intro p hp
 rw [zki0 M R p (hP p hp) s t hsP htP hs ht]
end Erdos964
end
section
namespace Erdos964
open scoped BigOperators ArithmeticFunction.omega
open BoundedGaps.Maynard
def scalarLcmFiber (D : Finset ℕ) (u : ℕ) : Finset (ℕ × ℕ) :=
 (D ×ˢ D).filter (fun z => Nat.lcm z.1 z.2 = u)
lemma zkk0 (D : Finset ℕ) (u : ℕ) (hu : Squarefree u) :
  (scalarLcmFiber D u).card ≤ 4 ^ ω u := by
 have hsub : scalarLcmFiber D u ⊆ u.divisors ×ˢ u.divisors := by
  intro z hz
  have heq := (Finset.mem_filter.mp hz).2
  apply Finset.mem_product.mpr
  constructor
  ·exact Nat.mem_divisors.mpr ⟨heq ▸ Nat.dvd_lcm_left z.1 z.2, hu.ne_zero⟩
  ·exact Nat.mem_divisors.mpr ⟨heq ▸ Nat.dvd_lcm_right z.1 z.2, hu.ne_zero⟩
 calc
  _ ≤ (u.divisors ×ˢ u.divisors).card := Finset.card_le_card hsub
  _ = (2 ^ ω u) ^ 2 := by rw [Finset.card_product, zdA0 hu, pow_two]
  _ = (2 ^ 2) ^ ω u := by rw [← pow_mul, ← pow_mul, Nat.mul_comm]
  _ = _ := rfl
lemma zkl0 (D T : Finset ℕ) (F : ℕ → ℝ)
  (hmap : ∀ d ∈ D, ∀ e ∈ D, Nat.lcm d e ∈ T) :
  (∑ d ∈ D, ∑ e ∈ D, F (Nat.lcm d e)) =
   ∑ u ∈ T, ((scalarLcmFiber D u).card : ℝ) * F u := by
 have hmap' : ∀ z ∈ D ×ˢ D, Nat.lcm z.1 z.2 ∈ T := by
  intro z hz
  exact hmap z.1 (Finset.mem_product.mp hz).1 z.2 (Finset.mem_product.mp hz).2
 have h := Finset.sum_fiberwise_of_maps_to' hmap' F
 rw [Finset.sum_product] at h
 simpa only [scalarLcmFiber, Finset.sum_const, nsmul_eq_mul] using h.symm
lemma zkm0 (D T : Finset ℕ) (k : ℕ) (E : ℕ → ℝ)
  (hmap : ∀ d ∈ D, ∀ e ∈ D, Nat.lcm d e ∈ T)
  (hsq : ∀ u ∈ T, Squarefree u) (hE : ∀ u ∈ T, 0 ≤ E u) :
  (∑ d ∈ D, ∑ e ∈ D, ((k ^ ω (Nat.lcm d e) : ℕ) : ℝ) * E (Nat.lcm d e)) ≤
   ∑ u ∈ T, (((4 * k) ^ ω u : ℕ) : ℝ) * E u := by
 rw [zkl0 D T (fun u => ((k ^ ω u : ℕ) : ℝ) * E u) hmap]
 apply Finset.sum_le_sum
 intro u hu
 have hcard : ((scalarLcmFiber D u).card : ℝ) ≤ ((4 ^ ω u : ℕ) : ℝ) := by
  exact_mod_cast zkk0 D u (hsq u hu)
 calc
  _ ≤ ((4 ^ ω u : ℕ) : ℝ) * (((k ^ ω u : ℕ) : ℝ) * E u) :=
   mul_le_mul_of_nonneg_right hcard (mul_nonneg (Nat.cast_nonneg _) (hE u hu))
  _ = _ := by rw [← mul_assoc, ← Nat.cast_mul, ← mul_pow]
lemma zkn0 (D T : Finset ℕ) (k : ℕ) (E w : ℕ → ℝ)
  (hmap : ∀ d ∈ D, ∀ e ∈ D, Nat.lcm d e ∈ T)
  (hsq : ∀ u ∈ T, Squarefree u) (hE : ∀ u ∈ T, 0 ≤ E u)
  (L : ℝ) (hL : 0 ≤ L) (hw : ∀ d ∈ D, |w d| ≤ L) :
  (∑ d ∈ D, ∑ e ∈ D,
   ((k ^ ω (Nat.lcm d e) : ℕ) : ℝ) * |w d * w e| * E (Nat.lcm d e)) ≤
   L ^ 2 * ∑ u ∈ T, (((4 * k) ^ ω u : ℕ) : ℝ) * E u := by
 calc
  _ ≤ ∑ d ∈ D, ∑ e ∈ D,
    L ^ 2 * (((k ^ ω (Nat.lcm d e) : ℕ) : ℝ) * E (Nat.lcm d e)) := by
   apply Finset.sum_le_sum
   intro d hd
   apply Finset.sum_le_sum
   intro e he
   have hwprod : |w d * w e| ≤ L ^ 2 := by
    rw [abs_mul, pow_two]
    exact mul_le_mul (hw d hd) (hw e he) (abs_nonneg _) hL
   have h := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hwprod (Nat.cast_nonneg (k ^ ω (Nat.lcm d e))))
    (hE _ (hmap d hd e he))
   convert h using 1
   ring
  _ = L ^ 2 * ∑ d ∈ D, ∑ e ∈ D,
    ((k ^ ω (Nat.lcm d e) : ℕ) : ℝ) * E (Nat.lcm d e) := by
   simp_rw [Finset.mul_sum]
  _ ≤ _ := mul_le_mul_of_nonneg_left (zkm0 D T k E hmap hsq hE)
   (sq_nonneg L)
end Erdos964
end
section
namespace Erdos964
open scoped BigOperators ArithmeticFunction.omega
open BoundedGaps.Maynard
def zF0 (s : BoundingSieve) (R : ℕ) : Finset ℕ :=
 s.prodPrimes.divisors.filter (fun d => d < R)
lemma zeO0 (s : BoundingSieve) (R d e : ℕ)
  (hd : d ∈ zF0 s R) (he : e ∈ zF0 s R) :
  Nat.lcm d e ∈ (Finset.Ioc 0 (R ^ 2)).filter Squarefree := by
 obtain ⟨hdP, hdR⟩ := Finset.mem_filter.mp hd
 obtain ⟨heP, heR⟩ := Finset.mem_filter.mp he
 have hdpos := Nat.pos_of_mem_divisors hdP
 have hepos := Nat.pos_of_mem_divisors heP
 have hlcmP := Nat.lcm_dvd (Nat.dvd_of_mem_divisors hdP) (Nat.dvd_of_mem_divisors heP)
 apply Finset.mem_filter.mpr
 refine ⟨Finset.mem_Ioc.mpr ⟨Nat.pos_of_ne_zero (Nat.lcm_ne_zero hdpos.ne' hepos.ne'), ?_⟩,
  s.prodPrimes_squarefree.squarefree_of_dvd hlcmP⟩
 apply (Nat.lcm_le_mul hdpos hepos).trans
 simpa only [pow_two] using (Nat.mul_le_mul hdR.le heR.le)
lemma zeP0 (s : BoundingSieve)
  (hs : ∀ p, p.Prime → p ∣ s.prodPrimes → s.nu p = (3 : ℝ) / p)
  (R k : ℕ) (y E : ℕ → ℝ) (B : ℝ) (hB : 0 ≤ B)
  (hy : ∀ u, |y u| ≤ B) (hcut : ∀ u, R ≤ u → y u = 0) (hE : ∀ u, 0 ≤ E u) :
  (∑ d ∈ zF0 s R, ∑ e ∈ zF0 s R,
   ((k ^ ω (Nat.lcm d e) : ℕ) : ℝ) *
    |zc0 s y d * zc0 s y e| * E (Nat.lcm d e)) ≤
   B ^ 2 * (1 + Real.log R) ^ 648 *
    ∑ u ∈ (Finset.Ioc 0 (R ^ 2)).filter Squarefree, (((4 * k) ^ ω u : ℕ) : ℝ) * E u := by
 have h := zkn0 (zF0 s R)
  ((Finset.Ioc 0 (R ^ 2)).filter Squarefree) k E (zc0 s y)
  (fun d hd e he => zeO0 s R d e hd he)
  (fun _ hu => (Finset.mem_filter.mp hu).2) (fun u _ => hE u)
  (B * (1 + Real.log R) ^ 324) (by positivity)
  (fun d _ => zeq0 s hs R y B hB hy hcut d)
 have hscale : (B * (1 + Real.log R) ^ 324) ^ 2 = B ^ 2 * (1 + Real.log R) ^ 648 := by
  rw [mul_pow, ← pow_mul]
 rwa [hscale] at h
lemma zko0 (a k m : ℕ) (hm : 0 < m)
  (η θ : ℝ) (hη : 0 < η) (hθ : 0 < θ) (hθ1 : θ < 1) :
  ∃ C : ℝ, 0 ≤ C ∧ ∃ L₀ : ℕ, 16 ≤ L₀ ∧
   ∀ L : ℕ, L₀ ≤ L →
   ∀ P : Finset ℕ, (∀ p ∈ P, p.Prime) → (∀ p ∈ P, p ≤ L) →
    (∀ p ∈ P, Real.rpow (L : ℝ) η < p) →
   ∀ (R : ℕ) (s : BoundingSieve),
    (∀ p, p.Prime → p ∣ s.prodPrimes → s.nu p = (3 : ℝ) / p) →
    1 ≤ R → R ^ 2 ≤ modulusCutoff θ L →
   ∀ y : ℕ → ℝ, (∀ u, |y u| ≤ 7) → (∀ u, R ≤ u → y u = 0) →
   (∑ d ∈ zF0 s R, ∑ e ∈ zF0 s R,
    ((k ^ ω (Nat.lcm d e) : ℕ) : ℝ) *
     |zc0 s y d * zc0 s y e| *
      zE0 P L (m * Nat.lcm d e)) ≤
    C * (L : ℝ) ^ 2 / (Real.log (L : ℝ)) ^ a := by
 obtain ⟨C, hC, L₀, hL₀, hbound⟩ :=
  zhe0 (a + 648) (4 * k) m hm
   η θ hη hθ hθ1
 refine ⟨49 * 2 ^ 648 * C, by positivity, L₀, hL₀, ?_⟩
 intro L hL P hP hPL hPlower R s hs hRone hR y hy hcut
 have hL16 : 16 ≤ L := hL₀.trans hL
 have hlogone := zbL0 (show 4 ≤ L by omega)
 have hlogpos : 0 < Real.log (L : ℝ) := by linarith
 have hmodcut : modulusCutoff θ L ≤ L := by
  have hreal : (modulusCutoff θ L : ℝ) ≤ L :=
   (Nat.floor_le (Real.rpow_nonneg (Nat.cast_nonneg L) θ)).trans
    (Real.rpow_le_self_of_one_le (by exact_mod_cast (show 1 ≤ L by omega)) hθ1.le)
  exact_mod_cast hreal
 have hRL : R ≤ L := by have hR2L := hR.trans hmodcut; nlinarith
 have hlogs : 1 + Real.log (R : ℝ) ≤ 2 * Real.log (L : ℝ) := by
  have h := Real.log_le_log (by exact_mod_cast (show 0 < R by omega))
   (show (R : ℝ) ≤ L by exact_mod_cast hRL)
  linarith
 have hlogR : 0 ≤ 1 + Real.log (R : ℝ) := by linarith [Real.log_natCast_nonneg R]
 have hT : (Finset.Ioc 0 (R ^ 2)).filter Squarefree ⊆ Finset.Ioc 0 (modulusCutoff θ L) := by
  intro u hu
  have hu' := Finset.mem_Ioc.mp (Finset.mem_filter.mp hu).1
  exact Finset.mem_Ioc.mpr ⟨hu'.1, hu'.2.trans hR⟩
 have hBV := hbound L hL P hP hPL hPlower ((Finset.Ioc 0 (R ^ 2)).filter Squarefree)
  hT (fun _ hu => (Finset.mem_filter.mp hu).2)
 have hfinite := zeP0 s hs R k y
  (fun u => zE0 P L (m * u)) 7 (by norm_num) hy hcut
  (fun u => zhc0 P L (m * u))
 norm_num only [show (7 : ℝ) ^ 2 = 49 by norm_num] at hfinite
 calc
  _ ≤ 49 * (1 + Real.log R) ^ 648 *
    ∑ u ∈ (Finset.Ioc 0 (R ^ 2)).filter Squarefree,
     (((4 * k) ^ ω u : ℕ) : ℝ) * zE0 P L (m * u) := hfinite
  _ ≤ 49 * (1 + Real.log R) ^ 648 *
    (C * (L : ℝ) ^ 2 / (Real.log (L : ℝ)) ^ (a + 648)) :=
   mul_le_mul_of_nonneg_left hBV (by positivity)
  _ ≤ 49 * (2 * Real.log L) ^ 648 *
    (C * (L : ℝ) ^ 2 / (Real.log (L : ℝ)) ^ (a + 648)) := by
   exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hlogR hlogs 648) (by norm_num))
    (by positivity)
  _ = _ := by
   rw [mul_pow, pow_add]
   field_simp
end Erdos964
end
section
namespace Erdos964
open scoped BigOperators ArithmeticFunction.omega
lemma zkp0 (k u p : ℕ) (hu : Squarefree u)
  (hp : p.Prime) (hpu : p ∣ u) :
  ((k ^ ω u : ℕ) : ℝ) = k * ((k ^ ω (u / p) : ℕ) : ℝ) := by
 have hmul : p * (u / p) = u := Nat.mul_div_cancel' hpu
 have hcop : p.Coprime (u / p) := by
  apply Nat.coprime_of_squarefree_mul
  rwa [hmul]
 have hω : ω u = 1 + ω (u / p) := by
  calc
   _ = ω (p * (u / p)) := congrArg ArithmeticFunction.cardDistinctFactors hmul.symm
   _ = _ := by
    rw [ArithmeticFunction.cardDistinctFactors_mul hcop,
     ArithmeticFunction.cardDistinctFactors_apply_prime hp]
 rw [hω, pow_add, pow_one, Nat.cast_mul]
lemma zkq0 (U k p : ℕ) (hp : p.Prime)
  (E : ℕ → ℝ) (hE : ∀ q, 0 ≤ E q) :
  (∑ u ∈ ((Finset.Ioc 0 U).filter Squarefree).filter (fun u => p ∣ u),
   ((k ^ ω u : ℕ) : ℝ) * E (u / p)) ≤
   k * ∑ q ∈ (Finset.Ioc 0 (U / p)).filter Squarefree, ((k ^ ω q : ℕ) : ℝ) * E q := by
 let T := ((Finset.Ioc 0 U).filter Squarefree).filter (fun u => p ∣ u)
 have hmem (u : ℕ) (hu : u ∈ T) : 0 < u ∧ u ≤ U ∧ Squarefree u ∧ p ∣ u := by
  have hu' := Finset.mem_filter.mp hu
  have hu'' := Finset.mem_filter.mp hu'.1
  have hb := Finset.mem_Ioc.mp hu''.1
  exact ⟨hb.1, hb.2, hu''.2, hu'.2⟩
 have himage : T.image (fun u => u / p) ⊆ (Finset.Ioc 0 (U / p)).filter Squarefree := by
  intro q hq
  obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hq
  have hu' := hmem u hu
  exact Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr
   ⟨Nat.div_pos (Nat.le_of_dvd hu'.1 hu'.2.2.2) hp.pos,
    Nat.div_le_div_right hu'.2.1⟩,
   hu'.2.2.1.squarefree_of_dvd (Nat.div_dvd_of_dvd hu'.2.2.2)⟩
 have hinj : Set.InjOn (fun u => u / p) (↑T : Set ℕ) := by
  intro u hu v hv huv
  have h := congrArg (fun q => p * q) huv
  rwa [Nat.mul_div_cancel' (hmem u hu).2.2.2,
   Nat.mul_div_cancel' (hmem v hv).2.2.2] at h
 calc
  _ = k * ∑ u ∈ T, ((k ^ ω (u / p) : ℕ) : ℝ) * E (u / p) := by
   rw [Finset.mul_sum]
   apply Finset.sum_congr rfl
   intro u hu
   rw [zkp0 k u p (hmem u hu).2.2.1 hp (hmem u hu).2.2.2]
   ring
  _ = k * ∑ q ∈ T.image (fun u => u / p), ((k ^ ω q : ℕ) : ℝ) * E q := by
   rw [Finset.sum_image hinj]
  _ ≤ _ := mul_le_mul_of_nonneg_left
   (Finset.sum_le_sum_of_subset_of_nonneg himage
    (fun q _ _ => mul_nonneg (Nat.cast_nonneg _) (hE q))) (Nat.cast_nonneg k)
lemma zkr0 (U k : ℕ) (P : Finset ℕ)
  (hP : ∀ p ∈ P, p.Prime) (E : ℕ → ℕ → ℝ) (hE : ∀ p q, 0 ≤ E p q) :
  (∑ u ∈ (Finset.Ioc 0 U).filter Squarefree,
   ((k ^ ω u : ℕ) : ℝ) * ∑ p ∈ P.filter (fun p => p ∣ u), E p (u / p)) ≤
   k * ∑ p ∈ P, ∑ q ∈ (Finset.Ioc 0 (U / p)).filter Squarefree,
    ((k ^ ω q : ℕ) : ℝ) * E p q := by
 have hswap : (∑ u ∈ (Finset.Ioc 0 U).filter Squarefree,
   ((k ^ ω u : ℕ) : ℝ) * ∑ p ∈ P.filter (fun p => p ∣ u), E p (u / p)) =
   ∑ p ∈ P, ∑ u ∈ ((Finset.Ioc 0 U).filter Squarefree).filter (fun u => p ∣ u),
    ((k ^ ω u : ℕ) : ℝ) * E p (u / p) := by
  simp only [Finset.sum_filter, Finset.mul_sum, mul_ite, mul_zero]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro u _
  by_cases hu : Squarefree u <;> simp only [hu, ↓reduceIte, Finset.sum_const_zero]
 rw [hswap, Finset.mul_sum]
 apply Finset.sum_le_sum
 intro p hp
 exact zkq0 U k p (hP p hp) (E p) (hE p)
end Erdos964
end
section
namespace Erdos964
open scoped BigOperators ArithmeticFunction.omega
open BoundedGaps.Maynard
lemma zks0 (L : ℕ) (P : Finset ℕ)
  (hP : P ⊆ Finset.Ioc 0 L) :
  (∑ p ∈ P, (p : ℝ)⁻¹) ≤ 1 + Real.log L := by
 have hIcc : P ⊆ Finset.Icc 1 L := by
  intro p hp
  exact Finset.mem_Icc.mpr (Finset.mem_Ioc.mp (hP hp))
 apply (Finset.sum_le_sum_of_subset_of_nonneg hIcc
  (fun p _ _ => inv_nonneg.mpr (Nat.cast_nonneg p))).trans
 have h := harmonic_le_one_add_log L
 rw [harmonic_eq_sum_Icc] at h
 simpa only [Rat.cast_sum, Rat.cast_inv, Rat.cast_natCast] using h
lemma zkt0 (a d m : ℕ) (hm : 0 < m)
  (θ : ℝ) (hθ : 0 < θ) (hθhalf : θ < 1 / 2) :
  ∃ C : ℝ, 0 ≤ C ∧ ∃ L₀ : ℕ, 4 ≤ L₀ ∧
   ∀ L : ℕ, L₀ ≤ L → ∀ P : Finset ℕ, P ⊆ Finset.Ioc 0 L →
   ∀ F : ℕ → ℕ, (∀ p ∈ P, L ≤ F p ∧ p * F p ≤ L ^ 2) →
   ∀ S : ℕ → Finset ℕ,
    (∀ p ∈ P, S p ⊆ Finset.Ioc 0 (modulusCutoff θ (F p))) →
    (∀ p ∈ P, ∀ q ∈ S p, Squarefree q) →
   (∑ p ∈ P, ∑ q ∈ S p,
    ((d ^ ω q : ℕ) : ℝ) * zj0 (F p) (m * q)) ≤
    C * (L : ℝ) ^ 2 / (Real.log (L : ℝ)) ^ a := by
 obtain ⟨C, hC, L₀, hL₀, hbound⟩ :=
  zjR0 (a + 1) d m hm θ hθ hθhalf
 refine ⟨2 * C, by positivity, L₀, hL₀, ?_⟩
 intro L hL P hP F hF S hS hsq
 have hL4 : 4 ≤ L := hL₀.trans hL
 have hlogone := zbL0 hL4
 have hlogpos : 0 < Real.log (L : ℝ) := by linarith
 have hLp : (0 : ℝ) < L := by exact_mod_cast (show 0 < L by omega)
 have hpoint (p : ℕ) (hp : p ∈ P) :
   (∑ q ∈ S p, ((d ^ ω q : ℕ) : ℝ) * zj0 (F p) (m * q)) ≤
    (C * (L : ℝ) ^ 2 / (Real.log (L : ℝ)) ^ (a + 1)) * (p : ℝ)⁻¹ := by
  have hpp : (0 : ℝ) < p := by exact_mod_cast (Finset.mem_Ioc.mp (hP hp)).1
  have hFp : (0 : ℝ) < F p := hLp.trans_le (by exact_mod_cast (hF p hp).1)
  have hlogs : Real.log (L : ℝ) ≤ Real.log (F p : ℝ) :=
   Real.log_le_log hLp (by exact_mod_cast (hF p hp).1)
  have hvalue : (F p : ℝ) ≤ (L : ℝ) ^ 2 / p := by
   apply (le_div_iff₀ hpp).mpr
   have h := (hF p hp).2
   have hR : (p : ℝ) * F p ≤ (L : ℝ) ^ 2 := by exact_mod_cast h
   simpa only [mul_comm] using hR
  calc
   _ ≤ C * (F p : ℝ) / (Real.log (F p : ℝ)) ^ (a + 1) :=
    hbound (F p) (hL.trans (hF p hp).1) (S p) (hS p hp) (hsq p hp)
   _ ≤ C * (F p : ℝ) / (Real.log (L : ℝ)) ^ (a + 1) :=
    div_le_div_of_nonneg_left (by positivity) (by positivity)
     (pow_le_pow_left₀ hlogpos.le hlogs (a + 1))
   _ ≤ C * ((L : ℝ) ^ 2 / p) / (Real.log (L : ℝ)) ^ (a + 1) :=
    div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hvalue hC) (by positivity)
   _ = _ := by ring
 calc
  _ ≤ ∑ p ∈ P, (C * (L : ℝ) ^ 2 / (Real.log (L : ℝ)) ^ (a + 1)) * (p : ℝ)⁻¹ :=
   Finset.sum_le_sum hpoint
  _ = (C * (L : ℝ) ^ 2 / (Real.log (L : ℝ)) ^ (a + 1)) * ∑ p ∈ P, (p : ℝ)⁻¹ :=
   (Finset.mul_sum _ _ _).symm
  _ ≤ (C * (L : ℝ) ^ 2 / (Real.log (L : ℝ)) ^ (a + 1)) * (1 + Real.log L) :=
   mul_le_mul_of_nonneg_left (zks0 L P hP) (by positivity)
  _ ≤ (C * (L : ℝ) ^ 2 / (Real.log (L : ℝ)) ^ (a + 1)) * (2 * Real.log L) :=
   mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  _ = _ := by
   rw [pow_add, pow_one]
   field_simp
end Erdos964
end
section
namespace Erdos964
open scoped BigOperators ArithmeticFunction.omega
open BoundedGaps.Maynard
lemma zku0 (s : BoundingSieve)
  (hs : ∀ p, p.Prime → p ∣ s.prodPrimes → s.nu p = (3 : ℝ) / p)
  (R k : ℕ) (y : ℕ → ℝ) (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime)
  (E : ℕ → ℕ → ℝ) (hE : ∀ p q, 0 ≤ E p q)
  (B : ℝ) (hB : 0 ≤ B) (hy : ∀ u, |y u| ≤ B) (hcut : ∀ u, R ≤ u → y u = 0) :
  (∑ d ∈ zF0 s R, ∑ e ∈ zF0 s R,
   ((k ^ ω (Nat.lcm d e) : ℕ) : ℝ) *
    |zc0 s y d * zc0 s y e| *
     ∑ p ∈ P.filter (fun p => p ∣ Nat.lcm d e), E p (Nat.lcm d e / p)) ≤
   B ^ 2 * (1 + Real.log R) ^ 648 * (4 * k) *
    ∑ p ∈ P, ∑ q ∈ (Finset.Ioc 0 (R ^ 2 / p)).filter Squarefree,
     (((4 * k) ^ ω q : ℕ) : ℝ) * E p q := by
 have hfinite := zeP0 s hs R k y
  (fun u => ∑ p ∈ P.filter (fun p => p ∣ u), E p (u / p)) B hB hy hcut
  (fun u => Finset.sum_nonneg (fun p _ => hE p (u / p)))
 apply hfinite.trans
 have h := mul_le_mul_of_nonneg_left
  (zkr0 (R ^ 2) (4 * k) P hP E hE)
  (show 0 ≤ B ^ 2 * (1 + Real.log R) ^ 648 by positivity)
 norm_num only [Nat.cast_mul, Nat.cast_ofNat] at h
 simpa only [mul_assoc] using h
lemma zkv0 (a k m : ℕ) (hm : 0 < m)
  (θ : ℝ) (hθ : 0 < θ) (hθhalf : θ < 1 / 2) :
  ∃ C : ℝ, 0 ≤ C ∧ ∃ L₀ : ℕ, 4 ≤ L₀ ∧
   ∀ L : ℕ, L₀ ≤ L → ∀ P : Finset ℕ,
    (∀ p ∈ P, p.Prime) → P ⊆ Finset.Ioc 0 L →
   ∀ F : ℕ → ℕ, (∀ p ∈ P, L ≤ F p ∧ p * F p ≤ L ^ 2) →
   ∀ (R : ℕ) (s : BoundingSieve),
    (∀ p, p.Prime → p ∣ s.prodPrimes → s.nu p = (3 : ℝ) / p) →
    1 ≤ R → R ≤ L → (∀ p ∈ P, R ^ 2 / p ≤ modulusCutoff θ (F p)) →
   ∀ y : ℕ → ℝ, (∀ u, |y u| ≤ 7) → (∀ u, R ≤ u → y u = 0) →
   (∑ d ∈ zF0 s R, ∑ e ∈ zF0 s R,
    ((k ^ ω (Nat.lcm d e) : ℕ) : ℝ) *
     |zc0 s y d * zc0 s y e| *
      ∑ p ∈ P.filter (fun p => p ∣ Nat.lcm d e),
       zj0 (F p) (m * (Nat.lcm d e / p))) ≤
    C * (L : ℝ) ^ 2 / (Real.log (L : ℝ)) ^ a := by
 obtain ⟨C, hC, L₀, hL₀, hbound⟩ :=
  zkt0 (a + 648) (4 * k) m hm θ hθ hθhalf
 refine ⟨49 * 2 ^ 648 * (4 * k) * C, by positivity, L₀, hL₀, ?_⟩
 intro L hL P hP hPL F hF R s hs hRone hRL hmod y hy hcut
 have hlogone := zbL0 (hL₀.trans hL)
 have hlogpos : 0 < Real.log (L : ℝ) := by linarith
 have hlogs : 1 + Real.log (R : ℝ) ≤ 2 * Real.log (L : ℝ) := by
  have h := Real.log_le_log (by exact_mod_cast (show 0 < R by omega))
   (show (R : ℝ) ≤ L by exact_mod_cast hRL)
  linarith
 have hlogR : 0 ≤ 1 + Real.log (R : ℝ) := by linarith [Real.log_natCast_nonneg R]
 have hS (p : ℕ) (hp : p ∈ P) :
   (Finset.Ioc 0 (R ^ 2 / p)).filter Squarefree ⊆ Finset.Ioc 0 (modulusCutoff θ (F p)) := by
  intro q hq
  have hq' := Finset.mem_Ioc.mp (Finset.mem_filter.mp hq).1
  exact Finset.mem_Ioc.mpr ⟨hq'.1, hq'.2.trans (hmod p hp)⟩
 have hBV := hbound L hL P hPL F hF
  (fun p => (Finset.Ioc 0 (R ^ 2 / p)).filter Squarefree) hS
  (fun _ _ _ hq => (Finset.mem_filter.mp hq).2)
 have hfinite := zku0 s hs R k y P hP
  (fun p q => zj0 (F p) (m * q))
  (fun p q => zbX0 (F p) (m * q)) 7 (by norm_num) hy hcut
 norm_num only [show (7 : ℝ) ^ 2 = 49 by norm_num] at hfinite
 calc
  _ ≤ 49 * (1 + Real.log R) ^ 648 * (4 * k) *
    ∑ p ∈ P, ∑ q ∈ (Finset.Ioc 0 (R ^ 2 / p)).filter Squarefree,
     (((4 * k) ^ ω q : ℕ) : ℝ) * zj0 (F p) (m * q) := hfinite
  _ ≤ 49 * (1 + Real.log R) ^ 648 * (4 * k) *
    (C * (L : ℝ) ^ 2 / (Real.log (L : ℝ)) ^ (a + 648)) :=
   mul_le_mul_of_nonneg_left hBV (by positivity)
  _ ≤ 49 * (2 * Real.log L) ^ 648 * (4 * k) *
    (C * (L : ℝ) ^ 2 / (Real.log (L : ℝ)) ^ (a + 648)) := by
   exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right
     (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hlogR hlogs 648) (by norm_num))
     (by positivity)) (by positivity)
  _ = _ := by
   rw [mul_pow, pow_add]
   field_simp
lemma zkw0 (a k m : ℕ) (hm : 0 < m)
  (θ : ℝ) (hθ : 0 < θ) (hθhalf : θ < 1 / 2) :
  ∃ C : ℝ, 0 ≤ C ∧ ∃ L₀ : ℕ, 4 ≤ L₀ ∧
   ∀ L : ℕ, L₀ ≤ L → ∀ P : Finset ℕ,
    (∀ p ∈ P, p.Prime) → P ⊆ Finset.Ioc 0 L →
   ∀ x z : ℕ, x ≤ z → z ≤ L ^ 2 → (∀ p ∈ P, p * L ≤ x) →
   ∀ (R : ℕ) (s : BoundingSieve),
    (∀ p, p.Prime → p ∣ s.prodPrimes → s.nu p = (3 : ℝ) / p) →
    1 ≤ R → R ≤ L → (∀ p ∈ P, R ^ 2 / p ≤ modulusCutoff θ (x / p)) →
   ∀ y : ℕ → ℝ, (∀ u, |y u| ≤ 7) → (∀ u, R ≤ u → y u = 0) →
   (∑ d ∈ zF0 s R, ∑ e ∈ zF0 s R,
    ((k ^ ω (Nat.lcm d e) : ℕ) : ℝ) *
     |zc0 s y d * zc0 s y e| *
      ∑ p ∈ P.filter (fun p => p ∣ Nat.lcm d e),
       (zj0 (z / p) (m * (Nat.lcm d e / p)) +
        zj0 (x / p) (m * (Nat.lcm d e / p)))) ≤
    C * (L : ℝ) ^ 2 / (Real.log (L : ℝ)) ^ a := by
 obtain ⟨C, hC, L₀, hL₀, hbound⟩ :=
  zkv0 a k m hm θ hθ hθhalf
 refine ⟨2 * C, by positivity, L₀, hL₀, ?_⟩
 intro L hL P hP hPL x z hxz hz hlo R s hs hRone hRL hmod y hy hcut
 have hxF (p : ℕ) (hp : p ∈ P) : L ≤ x / p ∧ p * (x / p) ≤ L ^ 2 := by
  constructor
  ·rw [Nat.le_div_iff_mul_le (hP p hp).pos, Nat.mul_comm]
   exact hlo p hp
  ·exact (Nat.mul_div_le x p).trans (hxz.trans hz)
 have hzF (p : ℕ) (hp : p ∈ P) : L ≤ z / p ∧ p * (z / p) ≤ L ^ 2 :=
  ⟨(hxF p hp).1.trans (Nat.div_le_div_right hxz), (Nat.mul_div_le z p).trans hz⟩
 have hzmod (p : ℕ) (hp : p ∈ P) : R ^ 2 / p ≤ modulusCutoff θ (z / p) := by
  apply (hmod p hp).trans
  apply Nat.floor_mono
  exact Real.rpow_le_rpow (Nat.cast_nonneg _) (by exact_mod_cast Nat.div_le_div_right hxz) hθ.le
 have hxerr := hbound L hL P hP hPL (fun p => x / p) hxF R s hs hRone hRL hmod y hy hcut
 have hzerr := hbound L hL P hP hPL (fun p => z / p) hzF R s hs hRone hRL hzmod y hy hcut
 simp_rw [Finset.sum_add_distrib, mul_add]
 have h := add_le_add hzerr hxerr
 simp only [← Finset.sum_add_distrib] at h
 have hright : C * (L : ℝ) ^ 2 / (Real.log (L : ℝ)) ^ a +
   C * (L : ℝ) ^ 2 / (Real.log (L : ℝ)) ^ a =
   2 * C * (L : ℝ) ^ 2 / (Real.log (L : ℝ)) ^ a := by ring
 rw [hright] at h
 exact h
end Erdos964
end
section
namespace Erdos964
open scoped BigOperators ArithmeticFunction.omega
open BoundedGaps.Maynard
noncomputable def zbu0 (P : Finset ℕ) (L x z m u : ℕ) : ℝ :=
 ((2 ^ ω u : ℕ) : ℝ) *
  (2 * zE0 P L (m * u) +
   ∑ p ∈ P.filter (fun p => p ∣ u),
    (zj0 (z / p) (m * (u / p)) +
     zj0 (x / p) (m * (u / p))))
lemma zkx0 (A B : Fin 3 → ℕ) (j : Fin 3)
  (v N u L x z : ℕ)
  (hm : 0 < A j * zb0 A B)
  (hprim : (A j * v + B j).Coprime (A j * zb0 A B))
  (hu : Squarefree u) (huM : u.Coprime (zb0 A B))
  (hmod : A j * zb0 A B * u ≤ L)
  (hx : x ∈ Finset.Icc 1 (L ^ 2)) (hz : z ∈ Finset.Icc 1 (L ^ 2))
  (hxz : x ≤ z) (P : Finset ℕ)
  (hP : ∀ p ∈ P, p.Prime ∧ p ≤ L)
  (hPa : ∀ p ∈ P, p.Coprime (A j * zb0 A B))
  (hlo : ∀ p ∈ P, p * L ≤ x)
  (hS : zw0 P L x z ⊆
   Finset.Ico (A j * zb0 A B * N + (A j * v + B j))
    (A j * zb0 A B * (2 * N) + (A j * v + B j))) :
  |(zT0 (fun i => A i * zb0 A B)
    (fun i => A i * v + B i) j N u (zw0 P L x z) : ℝ) -
   zbe0 (fun i => A i * zb0 A B)
    (fun i => A i * v + B i) j P ((Finset.Ioc L (L ^ 2)).filter Nat.Prime) x z u| ≤
   zbu0 P L x z (A j * zb0 A B) u := by
 have h := zio0 (fun i => A i * zb0 A B)
  (fun i => A i * v + B i) j N u L x z hm hprim hu hmod hx hz hxz P hP hPa hlo hS
 dsimp only at h
 rw [zcR0 A B v u j hu huM] at h
 apply h.trans
 unfold zbu0
 rw [mul_add, Finset.mul_sum, zcn0]
 apply add_le_add le_rfl
 apply Finset.sum_le_sum
 intro p hp
 have hpu := (Finset.mem_filter.mp hp).2
 have hquot := Nat.div_dvd_of_dvd hpu
 rw [zcR0 A B v (u / p) j
  (hu.squarefree_of_dvd hquot) (huM.coprime_dvd_left hquot)]
 apply mul_le_mul_of_nonneg_right _ (add_nonneg
  (zbX0 _ _) (zbX0 _ _))
 exact_mod_cast Nat.pow_le_pow_right (by decide : 1 ≤ 2)
  (Finset.card_le_card (Nat.primeFactors_mono hquot hu.ne_zero))
lemma zky0 (P R : ℕ) (w : ℕ → ℝ) (F : ℕ → ℕ → ℝ)
  (hcut : ∀ d, R ≤ d → w d = 0) :
  (∑ d ∈ P.divisors, ∑ e ∈ P.divisors, F d e * |w d * w e|) =
   ∑ d ∈ P.divisors.filter (fun d => d < R),
    ∑ e ∈ P.divisors.filter (fun e => e < R), F d e * |w d * w e| := by
 rw [Finset.sum_filter]
 apply Finset.sum_congr rfl
 intro d _
 by_cases hdR : d < R
 ·rw [if_pos hdR, Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro e _
  by_cases heR : e < R
  ·rw [if_pos heR]
  ·rw [if_neg heR, hcut e (Nat.le_of_not_gt heR), mul_zero, abs_zero, mul_zero]
 ·rw [if_neg hdR, hcut d (Nat.le_of_not_gt hdR)]
  simp only [zero_mul, abs_zero, mul_zero, Finset.sum_const_zero]
lemma zkz0 (s : BoundingSieve) (R : ℕ) (w : ℕ → ℝ)
  (hcut : ∀ d, R ≤ d → w d = 0) (P : Finset ℕ) (L x z m : ℕ) :
  (∑ d ∈ s.prodPrimes.divisors, ∑ e ∈ s.prodPrimes.divisors,
   zbu0 P L x z m (Nat.lcm d e) * |w d * w e|) =
   2 * (∑ d ∈ zF0 s R, ∑ e ∈ zF0 s R,
    ((2 ^ ω (Nat.lcm d e) : ℕ) : ℝ) * |w d * w e| *
     zE0 P L (m * Nat.lcm d e)) +
   ∑ d ∈ zF0 s R, ∑ e ∈ zF0 s R,
    ((2 ^ ω (Nat.lcm d e) : ℕ) : ℝ) * |w d * w e| *
     ∑ p ∈ P.filter (fun p => p ∣ Nat.lcm d e),
      (zj0 (z / p) (m * (Nat.lcm d e / p)) +
       zj0 (x / p) (m * (Nat.lcm d e / p))) := by
 rw [zky0 s.prodPrimes R w _ hcut]
 simp only [zF0, Finset.mul_sum, ← Finset.sum_add_distrib]
 apply Finset.sum_congr rfl
 intro d _
 apply Finset.sum_congr rfl
 intro e _
 unfold zbu0
 simp only [Finset.mul_sum, Finset.sum_mul, mul_add, add_mul]
 congr 1
 ·ring
 ·apply Finset.sum_congr rfl
  intro p _
  ring
lemma zkA0 (a m : ℕ) (hm : 0 < m)
  (η θβ θp : ℝ) (hη : 0 < η) (hθβ : 0 < θβ) (hθβ1 : θβ < 1)
  (hθp : 0 < θp) (hθphalf : θp < 1 / 2) :
  ∃ C : ℝ, 0 ≤ C ∧ ∃ L₀ : ℕ, 16 ≤ L₀ ∧
   ∀ L : ℕ, L₀ ≤ L → ∀ P : Finset ℕ,
    (∀ p ∈ P, p.Prime) → (∀ p ∈ P, p ≤ L) →
    (∀ p ∈ P, Real.rpow (L : ℝ) η < p) →
   ∀ x z : ℕ, x ≤ z → z ≤ L ^ 2 → (∀ p ∈ P, p * L ≤ x) →
   ∀ (R : ℕ) (s : BoundingSieve),
    (∀ p, p.Prime → p ∣ s.prodPrimes → s.nu p = (3 : ℝ) / p) →
    1 ≤ R → R ≤ L → R ^ 2 ≤ modulusCutoff θβ L →
    (∀ p ∈ P, R ^ 2 / p ≤ modulusCutoff θp (x / p)) →
   ∀ y : ℕ → ℝ, (∀ u, |y u| ≤ 7) → (∀ u, R ≤ u → y u = 0) →
   (∑ d ∈ s.prodPrimes.divisors, ∑ e ∈ s.prodPrimes.divisors,
    zbu0 P L x z m (Nat.lcm d e) *
     |zc0 s y d * zc0 s y e|) ≤
    C * (L : ℝ) ^ 2 / (Real.log (L : ℝ)) ^ a := by
 obtain ⟨Cβ, hCβ, Lβ, hLβ, hβ⟩ :=
  zko0 a 2 m hm η θβ hη hθβ hθβ1
 obtain ⟨Cp, hCp, Lp, _, hp⟩ :=
  zkw0 a 2 m hm θp hθp hθphalf
 refine ⟨2 * Cβ + Cp, by positivity, max Lβ Lp, hLβ.trans (le_max_left _ _), ?_⟩
 intro L hL P hP hPL hPlower x z hxz hz hlo R s hs hRone hRL hmodβ hmodp y hy hcut
 have hPset : P ⊆ Finset.Ioc 0 L := by
  intro p hp
  exact Finset.mem_Ioc.mpr ⟨(hP p hp).pos, hPL p hp⟩
 have hβerr := hβ L ((le_max_left _ _).trans hL) P hP hPL hPlower R s hs hRone hmodβ y hy hcut
 have hperr := hp L ((le_max_right _ _).trans hL) P hP hPset x z hxz hz hlo
  R s hs hRone hRL hmodp y hy hcut
 rw [zkz0 s R (zc0 s y)
  (fun d hd => zcb0 s y R d hcut hd)]
 apply (add_le_add (mul_le_mul_of_nonneg_left hβerr (by norm_num : (0 : ℝ) ≤ 2)) hperr).trans_eq
 ring
end Erdos964
end
section
namespace Erdos964
open scoped BigOperators
open BoundedGaps.Maynard
lemma zkB0 (A B : Fin 3 → ℕ) (j : Fin 3)
  (v N R L x z : ℕ)
  (hm : 0 < A j * zb0 A B)
  (hprim : (A j * v + B j).Coprime (A j * zb0 A B))
  (s t : BoundingSieve) (hPt : t.prodPrimes = s.prodPrimes)
  (hM : s.prodPrimes.Coprime (zb0 A B))
  (ht : ∀ p, p.Prime → p ∣ t.prodPrimes → t.nu p = (2 : ℝ) / ((p : ℝ) - 1))
  (y : ℕ → ℝ) (hcut : ∀ u, R ≤ u → y u = 0)
  (hmod : A j * zb0 A B * R ^ 2 ≤ L)
  (hx : x ∈ Finset.Icc 1 (L ^ 2)) (hz : z ∈ Finset.Icc 1 (L ^ 2))
  (hxz : x ≤ z) (P : Finset ℕ)
  (hP : ∀ p ∈ P, p.Prime ∧ p ≤ L)
  (hPa : ∀ p ∈ P, p.Coprime (A j * zb0 A B))
  (hlo : ∀ p ∈ P, p * L ≤ x)
  (hS : zw0 P L x z ⊆
   Finset.Ico (A j * zb0 A B * N + (A j * v + B j))
    (A j * zb0 A B * (2 * N) + (A j * v + B j))) :
  |zbt0 (fun i => A i * zb0 A B)
    (fun i => A i * v + B i) j N s.prodPrimes (zc0 s y)
    (zw0 P L x z) -
   1 / (A j * zb0 A B).totient *
    ∑ p ∈ P, (primeSlice ((Finset.Ioc L (L ^ 2)).filter Nat.Prime) p x z).card *
     zK0 t p (zc0 s y)| ≤
   ∑ d ∈ s.prodPrimes.divisors, ∑ e ∈ s.prodPrimes.divisors,
    zbu0 P L x z (A j * zb0 A B) (Nat.lcm d e) *
     |zc0 s y d * zc0 s y e| := by
 have hcount (d : ℕ) (hd : d ∈ s.prodPrimes.divisors)
   (e : ℕ) (he : e ∈ s.prodPrimes.divisors)
   (hne : zc0 s y d * zc0 s y e ≠ 0) :
   |(zT0 (fun i => A i * zb0 A B)
     (fun i => A i * v + B i) j N (Nat.lcm d e) (zw0 P L x z) : ℝ) -
    zbe0 (fun i => A i * zb0 A B)
     (fun i => A i * v + B i) j P ((Finset.Ioc L (L ^ 2)).filter Nat.Prime)
     x z (Nat.lcm d e)| ≤
    zbu0 P L x z (A j * zb0 A B) (Nat.lcm d e) := by
  have hdR : d < R := by
   by_contra h
   have hzero := zcb0 s y R d hcut (Nat.le_of_not_gt h)
   exact hne (by rw [hzero, zero_mul])
  have heR : e < R := by
   by_contra h
   have hzero := zcb0 s y R e hcut (Nat.le_of_not_gt h)
   exact hne (by rw [hzero, mul_zero])
  have huP := Nat.lcm_dvd (Nat.dvd_of_mem_divisors hd) (Nat.dvd_of_mem_divisors he)
  have huR := zeO0 s R d e
   (Finset.mem_filter.mpr ⟨hd, hdR⟩) (Finset.mem_filter.mpr ⟨he, heR⟩)
  have humod := (Nat.mul_le_mul_left (A j * zb0 A B)
   (Finset.mem_Ioc.mp (Finset.mem_filter.mp huR).1).2).trans hmod
  exact zkx0 A B j v N (Nat.lcm d e) L x z hm hprim
   (s.prodPrimes_squarefree.squarefree_of_dvd huP) (hM.coprime_dvd_left huP)
   humod hx hz hxz P hP hPa hlo hS
 have hfinite := ziO0
  (fun i => A i * zb0 A B) (fun i => A i * v + B i) j N
  s.prodPrimes (zc0 s y) (zw0 P L x z)
  (zbe0 (fun i => A i * zb0 A B)
   (fun i => A i * v + B i) j P ((Finset.Ioc L (L ^ 2)).filter Nat.Prime) x z)
  (zbu0 P L x z (A j * zb0 A B)) hcount
 have htM : t.prodPrimes.Coprime (zb0 A B) := by rwa [hPt]
 have hmain := zkh0 A B j v P
  ((Finset.Ioc L (L ^ 2)).filter Nat.Prime) x z (fun p hp => (hP p hp).1)
  t (zc0 s y) htM ht
 rw [hPt] at hmain
 rw [hmain] at hfinite
 exact hfinite
lemma zkC0 (A B : Fin 3 → ℕ) (j : Fin 3)
  (v : ℕ) (hm : 0 < A j * zb0 A B)
  (hprim : (A j * v + B j).Coprime (A j * zb0 A B))
  (a : ℕ) (η θβ θp : ℝ) (hη : 0 < η) (hθβ : 0 < θβ) (hθβ1 : θβ < 1)
  (hθp : 0 < θp) (hθphalf : θp < 1 / 2) :
  ∃ C : ℝ, 0 ≤ C ∧ ∃ L₀ : ℕ, 16 ≤ L₀ ∧
   ∀ L : ℕ, L₀ ≤ L → ∀ P : Finset ℕ,
    (∀ p ∈ P, p.Prime ∧ p ≤ L) →
    (∀ p ∈ P, Real.rpow (L : ℝ) η < p) →
    (∀ p ∈ P, p.Coprime (A j * zb0 A B)) →
   ∀ N x z : ℕ, x ∈ Finset.Icc 1 (L ^ 2) → z ∈ Finset.Icc 1 (L ^ 2) →
    x ≤ z → (∀ p ∈ P, p * L ≤ x) →
    zw0 P L x z ⊆
     Finset.Ico (A j * zb0 A B * N + (A j * v + B j))
      (A j * zb0 A B * (2 * N) + (A j * v + B j)) →
   ∀ (R : ℕ) (s t : BoundingSieve), t.prodPrimes = s.prodPrimes →
    s.prodPrimes.Coprime (zb0 A B) →
    (∀ p, p.Prime → p ∣ s.prodPrimes → s.nu p = (3 : ℝ) / p) →
    (∀ p, p.Prime → p ∣ t.prodPrimes → t.nu p = (2 : ℝ) / ((p : ℝ) - 1)) →
    1 ≤ R → R ≤ L → A j * zb0 A B * R ^ 2 ≤ L →
    R ^ 2 ≤ modulusCutoff θβ L → (∀ p ∈ P, R ^ 2 / p ≤ modulusCutoff θp (x / p)) →
   ∀ y : ℕ → ℝ, (∀ u, |y u| ≤ 7) → (∀ u, R ≤ u → y u = 0) →
   |zbt0 (fun i => A i * zb0 A B)
     (fun i => A i * v + B i) j N s.prodPrimes (zc0 s y)
     (zw0 P L x z) -
    1 / (A j * zb0 A B).totient *
     ∑ p ∈ P, (primeSlice ((Finset.Ioc L (L ^ 2)).filter Nat.Prime) p x z).card *
      zK0 t p (zc0 s y)| ≤
    C * (L : ℝ) ^ 2 / (Real.log (L : ℝ)) ^ a := by
 obtain ⟨C, hC, L₀, hL₀, hbound⟩ := zkA0 a
  (A j * zb0 A B) hm η θβ θp hη hθβ hθβ1 hθp hθphalf
 refine ⟨C, hC, L₀, hL₀, ?_⟩
 intro L hL P hP hPlower hPa N x z hx hz hxz hlo hS R s t hPt hM hs ht
  hRone hRL hmod hmodβ hmodp y hy hcut
 exact (zkB0 A B j v N R L x z hm hprim s t hPt hM ht y hcut
  hmod hx hz hxz P hP hPa hlo hS).trans
  (hbound L hL P (fun p hp => (hP p hp).1) (fun p hp => (hP p hp).2) hPlower
   x z hxz (Finset.mem_Icc.mp hz).2 hlo R s hs hRone hRL hmodβ hmodp y hy hcut)
end Erdos964
end
section
namespace Erdos964
open scoped BigOperators
open BoundedGaps.Maynard
lemma zkD0
  (A B : Fin 3 → ℕ) (j : Fin 3) (v K : ℕ)
  (hm : 0 < A j * zb0 A B)
  (hc : 0 < A j * v + B j)
  (hprim : (A j * v + B j).Coprime (A j * zb0 A B))
  (hK : 1 ≤ K)
  (hKsize : 2 * (A j * zb0 A B) + (A j * v + B j) ≤ K ^ 2)
  (a : ℕ) (β η θβ θp : ℝ) (hβ : 0 < β) (hη : 0 < η)
  (hβθβ : 2 * β ≤ θβ) (hθβ1 : θβ < 1) (hβθp : β < θp) (hθphalf : θp < 1 / 2) :
  ∃ C : ℝ, 0 ≤ C ∧ ∃ t₀ : ℕ, 4 ≤ t₀ ∧ ∀ t : ℕ, t₀ ≤ t →
   let R := modulusCutoff β t
   let L := K * t
   let P := zt0 η K t
   let x := A j * zb0 A B * t ^ 2 + (A j * v + B j) - 1
   let z := A j * zb0 A B * (2 * t ^ 2) + (A j * v + B j) - 1
   ∀ s tS : BoundingSieve, tS.prodPrimes = s.prodPrimes →
    s.prodPrimes.Coprime (zb0 A B) →
    (∀ p, p.Prime → p ∣ s.prodPrimes → s.nu p = (3 : ℝ) / p) →
    (∀ p, p.Prime → p ∣ tS.prodPrimes → tS.nu p = (2 : ℝ) / ((p : ℝ) - 1)) →
   ∀ y : ℕ → ℝ, (∀ u, |y u| ≤ 7) → (∀ u, R ≤ u → y u = 0) →
   |zbt0 (fun i => A i * zb0 A B)
     (fun i => A i * v + B i) j (t ^ 2) s.prodPrimes (zc0 s y)
     (zw0 P L x z) -
    1 / (A j * zb0 A B).totient *
     ∑ p ∈ P, (primeSlice ((Finset.Ioc L (L ^ 2)).filter Nat.Prime) p x z).card *
      zK0 tS p (zc0 s y)| ≤
    C * (L : ℝ) ^ 2 / (Real.log (L : ℝ)) ^ a := by
 have hθβ : 0 < θβ := by linarith
 have hθp : 0 < θp := hβ.trans hβθp
 obtain ⟨C, hC, L₀, hL₀, hestimate⟩ := zkC0
  A B j v hm hprim a η θβ θp hη hθβ hθβ1 hθp hθphalf
 obtain ⟨t₁, ht₁, hranges⟩ := zjZ0
  (A j * zb0 A B) (A j * v + B j) K hm hc hK hKsize
  β η θβ θp hβ hη hβθβ hβθp hθphalf
 refine ⟨C, hC, max L₀ t₁, ht₁.trans (le_max_right _ _), ?_⟩
 intro t ht
 dsimp only
 have hLt : L₀ ≤ K * t := ((le_max_left _ _).trans ht).trans (Nat.le_mul_of_pos_left t hK)
 obtain ⟨hRone, hRL, hmod, hmodβ, hx, hz, hxz, hP, hS⟩ :=
  hranges t ((le_max_right _ _).trans ht)
 intro s tS hPt hM hs htS y hy hcut
 exact hestimate (K * t) hLt (zt0 η K t)
  (fun p hp => ⟨(hP p hp).1, (hP p hp).2.1⟩)
  (fun p hp => (hP p hp).2.2.1) (fun p hp => (hP p hp).2.2.2.1)
  (t ^ 2) _ _ hx hz hxz (fun p hp => (hP p hp).2.2.2.2.1) hS
  (modulusCutoff β t) s tS hPt hM hs htS hRone hRL hmod hmodβ
  (fun p hp => (hP p hp).2.2.2.2.2) y hy hcut
end Erdos964
end
section
namespace Erdos964
open BoundedGaps.Maynard
lemma zkE0 (A B : Fin 3 → ℕ)
  (hA : ∀ i, 0 < A i) (hB : ∀ i, 0 < B i)
  (hne : ∀ i j, i ≠ j → A i * B j ≠ A j * B i)
  (hadm : ∀ p, p.Prime → ∃ n : ℕ, ∀ i, ¬ p ∣ A i * n + B i)
  (j : Fin 3) (v K : ℕ)
  (hv : ∀ i, (A i * v + B i).Coprime (zb0 A B))
  (hK : 1 ≤ K)
  (hKsize : 2 * (A j * zb0 A B) + (A j * v + B j) ≤ K ^ 2)
  (a : ℕ) (β η θβ θp : ℝ) (hβ : 0 < β) (hη : 0 < η)
  (hβθβ : 2 * β ≤ θβ) (hθβ1 : θβ < 1) (hβθp : β < θp) (hθphalf : θp < 1 / 2) :
  ∃ C : ℝ, 0 ≤ C ∧ ∃ t₀ : ℕ, 4 ≤ t₀ ∧ ∀ t : ℕ, t₀ ≤ t →
   let M := zb0 A B
   let R := modulusCutoff β t
   let L := K * t
   let P := zt0 η K t
   let x := A j * M * t ^ 2 + (A j * v + B j) - 1
   let z := A j * M * (2 * t ^ 2) + (A j * v + B j) - 1
   let s := zbR0 A B hA hne hadm v (t ^ 2) R
   |zbt0 (fun i => A i * M) (fun i => A i * v + B i) j
     (t ^ 2) s.prodPrimes (zc0 s (scalarLinearY R))
     (zw0 P L x z) -
    1 / (A j * M).totient *
     zbH0 M R P ((Finset.Ioc L (L ^ 2)).filter Nat.Prime) x z| ≤
    C * (L : ℝ) ^ 2 / (Real.log (L : ℝ)) ^ a := by
 have hm : 0 < A j * zb0 A B :=
  Nat.mul_pos (hA j) (zbB0 A B hA hne)
 have hc : 0 < A j * v + B j := Nat.add_pos_right _ (hB j)
 have hprim := (zgr0 A B v hv j).symm
 obtain ⟨C, hC, t₀, ht₀, hbound⟩ := zkD0
  A B j v K hm hc hprim hK hKsize a β η θβ θp hβ hη hβθβ hθβ1 hβθp hθphalf
 refine ⟨C, hC, t₀, ht₀, ?_⟩
 intro t ht
 dsimp only
 let M := zb0 A B
 let R := modulusCutoff β t
 let P := zt0 η K t
 let s := zbR0 A B hA hne hadm v (t ^ 2) R
 have hsP : s.prodPrimes = zi0 M R := rfl
 have hgood (p : ℕ) (hp : p.Prime) (hpP : p ∣ s.prodPrimes) : 3 < p :=
  zel0 A B hA hne hadm R p hp hpP
 let tS := zet0 s hgood
 have hM : s.prodPrimes.Coprime M := zcz0 M R
 have hs (p : ℕ) (hp : p.Prime) (_ : p ∣ s.prodPrimes) : s.nu p = (3 : ℝ) / p :=
  zes0 _ _ _ _ _ _ p hp
 have htS (p : ℕ) (hp : p.Prime) (_ : p ∣ s.prodPrimes) :
   tS.nu p = (2 : ℝ) / ((p : ℝ) - 1) := ziK0 s hgood p hp
 have h := hbound t ht s tS rfl hM hs htS (scalarLinearY R)
  (zen0 R) (zbG0 R)
 have hprime (p : ℕ) (hp : p ∈ P) : p.Prime :=
  (zM0 η K t p hp).1
 have hmain := zkj0 M R P
  ((Finset.Ioc (K * t) ((K * t) ^ 2)).filter Nat.Prime)
  (A j * M * t ^ 2 + (A j * v + B j) - 1)
  (A j * M * (2 * t ^ 2) + (A j * v + B j) - 1) hprime s tS hsP rfl hs htS
 rw [← hmain] at h
 exact h
end Erdos964
end
section
namespace Erdos964
open BoundedGaps.Maynard
lemma zck0 (M k n : ℕ) (h2M : 2 ∣ M) (h3M : 3 ∣ M) :
  0 ≤ scalarMomentAF M k n := by
 rw [zbh0]
 split_ifs with hn
 ·apply Finset.prod_nonneg
  intro p hp
  have hprime := Nat.prime_of_mem_primeFactors hp
  have hpc := hn.2.of_dvd_left (Nat.dvd_of_mem_primeFactors hp)
  have hpM := hprime.coprime_iff_not_dvd.mp hpc
  have hp2 : p ≠ 2 := fun h => hpM (h ▸ h2M)
  have hp3 : p ≠ 3 := fun h => hpM (h ▸ h3M)
  have hp4 : (4 : ℝ) ≤ p := by
   exact_mod_cast (show 4 ≤ p by have := hprime.two_le; omega)
  exact div_nonneg (Nat.cast_nonneg k) (by linarith)
 ·exact le_rfl
lemma zkF0 (M : ℕ) (h2M : 2 ∣ M) (h3M : 3 ∣ M)
  {p : ℕ} (hp : p.Prime) : scalarMomentAF M 2 p ≤ 8 / (p : ℝ) := by
 rw [zcE0 M 2 hp]
 split_ifs with hpM
 ·positivity
 ·have hp2 : p ≠ 2 := fun h => hpM (h ▸ h2M)
  have hp3 : p ≠ 3 := fun h => hpM (h ▸ h3M)
  have hp4 : (4 : ℝ) ≤ p := by
   exact_mod_cast (show 4 ≤ p by have := hp.two_le; omega)
  have hp0 : (0 : ℝ) < p := by exact_mod_cast hp.pos
  norm_num only [Nat.cast_ofNat]
  rw [div_le_div_iff₀ (by linarith : (0 : ℝ) < p - 3) hp0]
  linarith
lemma zkG0 (M k n : ℕ) (h2M : 2 ∣ M) (h3M : 3 ∣ M)
  {p : ℕ} (hp : p.Prime) :
  scalarMomentAF M k (p * n) ≤ scalarMomentAF M k p * scalarMomentAF M k n := by
 by_cases hpn : p ∣ n
 ·have hns : ¬Squarefree (p * n) := by
   intro hsq
   exact hp.not_isUnit (hsq p (Nat.mul_dvd_mul_left p hpn))
  rw [zbh0, if_neg (fun h => hns h.1)]
  exact mul_nonneg (zck0 M k p h2M h3M)
   (zck0 M k n h2M h3M)
 ·exact le_of_eq ((zdg0 M k).map_mul_of_coprime
   (hp.coprime_iff_not_dvd.mpr hpn))
lemma zeQ0 (M : ℕ) (hM : 0 < M)
  (h2M : 2 ∣ M) (h3M : 3 ∣ M) :
  ∃ D : ℝ, 0 ≤ D ∧ ∀ x : ℝ, 1 ≤ x →
   abelCumulative (scalarMomentAF M 2) x ≤ D * (1 + Real.log x) ^ 2 := by
 obtain ⟨C, hC, hbound⟩ := zjE0 M hM h2M h3M 1 (by norm_num)
 let c := zh0 M * (za0 M ^ 2 / 2)
 have hc : 0 ≤ c := mul_nonneg
  (zero_le_one.trans (zdl0 M h2M h3M)) (by positivity)
 refine ⟨1 + c + C, by positivity, ?_⟩
 intro x hx
 have hlog := Real.log_nonneg hx
 have h := (le_abs_self _).trans (hbound x hx)
 have hbase : abelCumulative (scalarMomentAF M 2) x ≤ (1 + c) * (Real.log x) ^ 2 + C := by
  change abelCumulative (scalarMomentAF M 2) x - c * (Real.log x) ^ 2 ≤
   1 * (Real.log x) ^ 2 + C at h
  linarith
 have hpow : (Real.log x) ^ 2 ≤ (1 + Real.log x) ^ 2 :=
  pow_le_pow_left₀ hlog (by linarith) 2
 have hone : 1 ≤ (1 + Real.log x) ^ 2 := one_le_pow₀ (by linarith : 1 ≤ 1 + Real.log x)
 refine hbase.trans ?_
 nlinarith [mul_le_mul_of_nonneg_left hpow (show 0 ≤ 1 + c by positivity),
  mul_le_mul_of_nonneg_left hone hC]
end Erdos964
end
section
namespace Erdos964
open scoped BigOperators
open BoundedGaps.Maynard UniqueFactorizationMonoid
lemma zkH0 :
  ∃ K : ℝ, 0 < K ∧ ∀ M Q : ℕ, 0 < M →
   |zbr0 M Q - za0 M * Real.log Q| ≤
    10 * za0 M * (K + zu0 M + Real.log 2) := by
 intros
 apply K_UCM.h <;> assumption
lemma zkI0 :
  ∃ K C : ℝ, 0 < K ∧ 0 ≤ C ∧
   ∀ M r R Q : ℕ, 0 < M → 0 < r → Squarefree r → M.Coprime r → r < R →
    2 ≤ Real.log R →
   |((r : ℝ) / r.totient) * zbr0 (M * r) Q -
    za0 M * Real.log Q| ≤
    10 * za0 M *
     (K + zu0 M + (Real.log (Real.log R) + C + 2) + Real.log 2) := by
 obtain ⟨K, hK, hmean⟩ := zkH0
 obtain ⟨C₀, hmass⟩ := zfC0
 refine ⟨K, max C₀ 0, hK, le_max_right _ _, ?_⟩
 intro M r R Q hM hr hrsq hcop hrR hlogR
 have hscale := zjd0 M r hr hcop
 have hrphi : 0 ≤ (r : ℝ) / r.totient := by positivity
 have hδ : 0 ≤ za0 M := by unfold za0; positivity
 have hbase := hmean (M * r) Q (Nat.mul_pos hM hr)
 have hmassR := hmass hr hrsq hrR hlogR
 have hid : ((r : ℝ) / r.totient) * zbr0 (M * r) Q -
   za0 M * Real.log Q =
   ((r : ℝ) / r.totient) * (zbr0 (M * r) Q -
    za0 (M * r) * Real.log Q) := by
  rw [mul_sub, ← mul_assoc, hscale]
 rw [hid, abs_mul, abs_of_nonneg hrphi]
 calc
  _ ≤ ((r : ℝ) / r.totient) * (10 * za0 (M * r) *
    (K + zu0 (M * r) + Real.log 2)) :=
   mul_le_mul_of_nonneg_left hbase hrphi
  _ = 10 * za0 M *
    (K + zu0 M + zu0 r + Real.log 2) := by
   rw [zjb0 M r hcop]
   calc
    _ = 10 * (((r : ℝ) / r.totient) * za0 (M * r)) *
      (K + zu0 M + zu0 r + Real.log 2) := by ring
    _ = _ := by rw [hscale]
  _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith [le_max_left C₀ 0]) (by positivity)
end Erdos964
end
section
namespace Erdos964
open scoped BigOperators
lemma zeR0 (P r m : ℕ) (hP : Squarefree P) (hr : r ∣ P) :
  m ∣ P / r ↔ m ∣ P ∧ m.Coprime r := by
 have hmul : r * (P / r) = P := Nat.mul_div_cancel' hr
 have hcop : r.Coprime (P / r) := by
  apply Nat.coprime_of_squarefree_mul
  rwa [hmul]
 constructor
 ·intro hm
  exact ⟨hm.trans (Nat.div_dvd_of_dvd hr), (hcop.coprime_dvd_right hm).symm⟩
 ·rintro ⟨hm, hmr⟩
  exact (Nat.dvd_div_iff_mul_dvd hr).mpr (hmr.symm.mul_dvd_of_dvd_of_dvd hr hm)
lemma zkJ0 (M R r : ℕ) (hR : 1 ≤ R)
  (hr : r ∣ zi0 M R) :
  (zi0 M R / r).divisors.filter (fun m => r * m < R) =
   (Finset.Icc 1 ((R - 1) / r)).filter (fun m => Squarefree m ∧ m.Coprime (M * r)) := by
 have hP := zbg0 M R
 have hr0 : 0 < r := Nat.pos_of_ne_zero (ne_zero_of_dvd_ne_zero hP.ne_zero hr)
 have hquot0 : zi0 M R / r ≠ 0 :=
  (Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero hP.ne_zero) hr) hr0).ne'
 ext m
 simp only [Finset.mem_filter, Nat.mem_divisors, Finset.mem_Icc]
 constructor
 ·rintro ⟨⟨hmdiv, _⟩, hmcut⟩
  have hmdata := (zeR0 _ r m hP hr).mp hmdiv
  have hm0 := Nat.pos_of_ne_zero (ne_zero_of_dvd_ne_zero hP.ne_zero hmdata.1)
  have hmR : m ≤ R := (Nat.le_mul_of_pos_left m hr0).trans hmcut.le
  have hmsq := (zce0 M R m hmR).mp hmdata.1
  refine ⟨⟨hm0, ?_⟩, hmsq.1, hmsq.2.mul_right hmdata.2⟩
  rw [Nat.le_div_iff_mul_le hr0, Nat.mul_comm m r]
  omega
 ·rintro ⟨⟨hm0, hmQ⟩, hmsq, hmcop⟩
  have hmcop' := Nat.coprime_mul_iff_right.mp hmcop
  have hmR : m ≤ R := hmQ.trans ((Nat.div_le_self (R - 1) r).trans (Nat.sub_le R 1))
  have hmP := (zce0 M R m hmR).mpr ⟨hmsq, hmcop'.1⟩
  refine ⟨⟨(zeR0 _ r m hP hr).mpr ⟨hmP, hmcop'.2⟩, hquot0⟩, ?_⟩
  have hmul := (Nat.le_div_iff_mul_le hr0).mp hmQ
  rw [Nat.mul_comm m r] at hmul
  omega
lemma zkK0 (M R r : ℕ) (hR : 1 ≤ R)
  (hr : r ∣ zi0 M R) :
  zq0 (zi0 M R) (scalarLinearY R) r =
   ((r : ℝ) / r.totient) *
    ∑ m ∈ (Finset.Icc 1 ((R - 1) / r)).filter
      (fun m => Squarefree m ∧ m.Coprime (M * r)),
     scalarLinearY R (r * m) / m.totient := by
 rw [zhO0 _ _ r (zbg0 M R).ne_zero hr]
 rw [← zkJ0 M R r hR hr, Finset.sum_filter]
 congr 1
 apply Finset.sum_congr rfl
 intro m _
 by_cases hm : r * m < R
 ·exact (if_pos hm).symm
 ·rw [if_neg hm, zbG0 R (r * m) (Nat.le_of_not_gt hm), zero_div]
end Erdos964
end
section
namespace Erdos964
open scoped BigOperators
open BoundedGaps.Maynard
noncomputable def zbm0 (M r n : ℕ) : ℝ :=
 ((r : ℝ) / r.totient) * zbY0 (M * r) n
lemma zeS0 (M r : ℕ) : zbm0 M r 0 = 0 := by
 simp only [zbm0, ArithmeticFunction.map_zero, mul_zero]
lemma zkL0 (M r : ℕ) (t : ℝ) :
  abelCumulative (zbm0 M r) t =
   ((r : ℝ) / r.totient) * zbr0 (M * r) ⌊t⌋₊ := by
 unfold abelCumulative zbm0
 rw [← Finset.mul_sum, zfY0]
lemma zeT0 (R r n : ℕ) (hR : 1 ≤ R) (hr : 0 < r)
  (hn : n ∈ Finset.Icc 1 ((R - 1) / r)) :
  scalarLinearY R (r * n) =
   (7 - 6 * Real.log r / Real.log R) - (6 / Real.log R) * Real.log n := by
 have hn' := Finset.mem_Icc.mp hn
 have hprod := (Nat.le_div_iff_mul_le hr).mp hn'.2
 rw [Nat.mul_comm n r] at hprod
 have hcut : r * n < R := by omega
 have hpos : 1 ≤ r * n := Nat.mul_pos hr hn'.1
 rw [scalarLinearY, if_pos ⟨hpos, hcut⟩, zbf0, Nat.cast_mul,
  Real.log_mul (by exact_mod_cast hr.ne') (by exact_mod_cast (show n ≠ 0 by omega))]
 ring
lemma zkM0 (M R r : ℕ) (hR : 1 ≤ R)
  (hr : r ∣ zi0 M R) :
  zq0 (zi0 M R) (scalarLinearY R) r =
   ∑ n ∈ Finset.Icc 0 ((R - 1) / r),
    ((7 - 6 * Real.log r / Real.log R) - (6 / Real.log R) * Real.log n) *
     zbm0 M r n := by
 have hr0 : 0 < r := Nat.pos_of_ne_zero
  (ne_zero_of_dvd_ne_zero (zbg0 M R).ne_zero hr)
 rw [zkK0 M R r hR hr]
 have hinterval (Q : ℕ) : Finset.Icc 0 Q = insert 0 (Finset.Icc 1 Q) := by
  ext n
  simp
  omega
 rw [hinterval ((R - 1) / r), Finset.sum_insert (by simp),
  zeS0, mul_zero, zero_add]
 rw [Finset.sum_filter, Finset.mul_sum]
 apply Finset.sum_congr rfl
 intro n hn
 have hn0 : n ≠ 0 := by have := (Finset.mem_Icc.mp hn).1; omega
 unfold zbm0
 rw [zdD0, if_neg hn0]
 by_cases hcond : Squarefree n ∧ n.Coprime (M * r)
 ·rw [if_pos hcond, if_pos hcond, zeT0 R r n hR hr0 hn]
  ring
 ·rw [if_neg hcond, if_neg hcond]
  simp only [mul_zero]
end Erdos964
end
section
namespace Erdos964
open BoundedGaps.Maynard
lemma zkN0 :
  ∃ K C : ℝ, 0 < K ∧ 0 ≤ C ∧
   ∀ M r R : ℕ, 0 < M → 0 < r → Squarefree r → M.Coprime r → r < R →
    2 ≤ Real.log R → ∀ t : ℝ, 1 ≤ t →
   |abelCumulative (zbm0 M r) t -
    za0 M * Real.log t| ≤
    11 * za0 M *
     (K + zu0 M + (Real.log (Real.log R) + C + 2) + Real.log 2) := by
 obtain ⟨K, C, hK, hC, hmean⟩ := zkI0
 refine ⟨K, C, hK, hC, ?_⟩
 intro M r R hM hr hrsq hcop hrR hlogR t ht
 let δ := za0 M
 let B := K + zu0 M + (Real.log (Real.log R) + C + 2) + Real.log 2
 have hδ : 0 ≤ δ := by dsimp [δ, za0]; positivity
 have hmass : 0 ≤ zu0 M := by unfold zu0; positivity
 have hloglog : 0 ≤ Real.log (Real.log R) := Real.log_nonneg (by linarith)
 have hlog2B : Real.log 2 ≤ B := by dsimp [B]; linarith
 have hbase := hmean M r R ⌊t⌋₊ hM hr hrsq hcop hrR hlogR
 have hfloor : |δ * Real.log (⌊t⌋₊ : ℕ) - δ * Real.log t| ≤ δ * Real.log 2 := by
  rw [← mul_sub, abs_mul, abs_of_nonneg hδ]
  exact mul_le_mul_of_nonneg_left (zcr0 ht) hδ
 rw [zkL0]
 calc
  _ ≤ |((r : ℝ) / r.totient) * zbr0 (M * r) ⌊t⌋₊ -
     δ * Real.log (⌊t⌋₊ : ℕ)| + |δ * Real.log (⌊t⌋₊ : ℕ) - δ * Real.log t| :=
   abs_sub_le _ _ _
  _ ≤ 10 * δ * B + δ * Real.log 2 := add_le_add hbase hfloor
  _ ≤ 11 * δ * B := by nlinarith [mul_le_mul_of_nonneg_left hlog2B hδ]
  _ = _ := rfl
end Erdos964
end
section
namespace Erdos964
open scoped BigOperators
open BoundedGaps.Maynard MeasureTheory
lemma zkO0 (Q : ℕ) (hQ : 1 ≤ Q)
  (c : ℕ → ℝ) (hc : c 0 = 0) (S E a b : ℝ) (hE : 0 ≤ E) (hb : 0 ≤ b)
  (hba : b * Real.log Q ≤ a)
  (happrox : ∀ t ∈ Set.Icc (1 : ℝ) Q, |abelCumulative c t - S * Real.log t| ≤ E) :
  |(∑ n ∈ Finset.Icc 0 Q, (a - b * Real.log n) * c n) -
   S * (a * Real.log Q - b / 2 * (Real.log Q) ^ 2)| ≤ E * a := by
 let f : ℝ → ℝ := fun t => a - b * Real.log t
 have hQR : (1 : ℝ) ≤ Q := by exact_mod_cast hQ
 have hpos (t : ℝ) (ht : t ∈ Set.Icc (1 : ℝ) Q) : 0 < t := zero_lt_one.trans_le ht.1
 have hderiv (t : ℝ) (ht : t ∈ Set.Icc (1 : ℝ) Q) : HasDerivAt f (-b / t) t := by
  simpa only [f, div_eq_mul_inv, neg_mul] using
   ((Real.hasDerivAt_log (hpos t ht).ne').const_mul b).const_sub a
 have hf : ContinuousOn f (Set.Icc (1 : ℝ) Q) :=
  continuousOn_const.sub (continuousOn_const.mul
   (continuousOn_id.log (fun t ht => (hpos t ht).ne')))
 have hdcont : ContinuousOn (deriv f) (Set.Icc (1 : ℝ) Q) := by
  have hformula : ContinuousOn (fun t : ℝ => -b / t) (Set.Icc (1 : ℝ) Q) :=
   continuousOn_const.div continuousOn_id (fun t ht => (hpos t ht).ne')
  exact hformula.congr (fun t ht => (hderiv t ht).deriv)
 have hdint : IntervalIntegrable (deriv f) volume 1 Q := hdcont.intervalIntegrable_of_Icc hQR
 have hnormint : IntegrableOn (fun t => |deriv f t|) (Set.Ioc (1 : ℝ) Q) := by
  have h : IntegrableOn (fun t => ‖deriv f t‖) (Set.Ioc (1 : ℝ) Q) volume :=
   hdcont.norm.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self
  simpa only [Real.norm_eq_abs] using h
 have hmainint : IntegrableOn (fun t => deriv f t * (S * Real.log t))
   (Set.Ioc (1 : ℝ) Q) :=
  (hdcont.mul (continuousOn_const.mul
   (continuousOn_id.log (fun t ht => (hpos t ht).ne')))).integrableOn_Icc.mono_set
   Set.Ioc_subset_Icc_self
 have hbinvcont : ContinuousOn (fun t : ℝ => b / t) (Set.Icc (1 : ℝ) Q) :=
  continuousOn_const.div continuousOn_id (fun t ht => (hpos t ht).ne')
 have hbinvint : IntervalIntegrable (fun t : ℝ => b / t) volume 1 Q :=
  hbinvcont.intervalIntegrable_of_Icc hQR
 have hbinv : (∫ t in (1 : ℝ)..Q, b / t) = b * Real.log Q := by
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt
   (f := fun t : ℝ => b * Real.log t) (f' := fun t => b / t)
   (a := (1 : ℝ)) (b := (Q : ℝ)) (fun t ht => by
    have ht' : t ∈ Set.Icc (1 : ℝ) Q := by simpa only [Set.uIcc_of_le hQR] using ht
    simpa only [div_eq_mul_inv] using (Real.hasDerivAt_log (hpos t ht').ne').const_mul b)
   hbinvint
  simpa only [Real.log_one, mul_zero, sub_zero] using h
 have hvar : (∫ t in Set.Ioc (1 : ℝ) Q, |deriv f t|) ≤ b * Real.log Q := by
  apply le_of_eq
  calc
   _ = ∫ t in (1 : ℝ)..Q, b / t := by
    rw [intervalIntegral.integral_of_le hQR]
    apply integral_congr_ae
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    rw [(hderiv t ⟨ht.1.le, ht.2⟩).deriv, abs_div, abs_neg,
     abs_of_nonneg hb, abs_of_pos (hpos t ⟨ht.1.le, ht.2⟩)]
   _ = _ := hbinv
 have hmain : zbA0 Q S f =
   S * (a * Real.log Q - b / 2 * (Real.log Q) ^ 2) := by
  rw [zdJ0 hQ hf
   (fun t ht => (hderiv t ht).differentiableAt.hasDerivAt) hdint]
  have hSint : IntervalIntegrable (fun t => f t * (S / t)) volume 1 Q :=
   (hf.mul (continuousOn_const.div continuousOn_id
    (fun t ht => (hpos t ht).ne'))).intervalIntegrable_of_Icc hQR
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt
   (f := fun t : ℝ => S * (a * Real.log t - b / 2 * (Real.log t) ^ 2))
   (f' := fun t => f t * (S / t)) (a := (1 : ℝ)) (b := (Q : ℝ))
   (fun t ht => by
    have ht' : t ∈ Set.Icc (1 : ℝ) Q := by simpa only [Set.uIcc_of_le hQR] using ht
    have hd := Real.hasDerivAt_log (hpos t ht').ne'
    have hF := ((hd.const_mul a).sub ((hd.pow 2).const_mul (b / 2))).const_mul S
    simp only [Pi.sub_apply, Pi.pow_apply, Nat.cast_ofNat,
     show (2 : ℕ) - 1 = 1 by decide, pow_one] at hF
    have hid : S * (a * t⁻¹ - b / 2 * (2 * Real.log t * t⁻¹)) = f t * (S / t) := by
     dsimp only [f]
     ring
    rw [hid] at hF
    exact hF)
   hSint
  simpa only [Real.log_one, mul_zero, zero_pow (by decide : 2 ≠ 0), sub_zero] using h
 have h := zdI0 hQ hc hE
  (fun t ht => (hderiv t ht).differentiableAt) hdcont.integrableOn_Icc hnormint hmainint
  happrox hvar
 have hend : |f Q| + b * Real.log Q = a := by
  dsimp only [f]
  rw [abs_of_nonneg (sub_nonneg.mpr hba)]
  ring
 rw [hmain, hend] at h
 exact h
end Erdos964
end
section
namespace Erdos964
open BoundedGaps.Maynard
lemma zkP0 :
  ∃ K C : ℝ, 0 < K ∧ 0 ≤ C ∧
   ∀ M R r : ℕ, 0 < M → r ∣ zi0 M R → r < R →
    2 ≤ Real.log R →
   let Q := (R - 1) / r
   |zq0 (zi0 M R) (scalarLinearY R) r -
    za0 M *
     ((7 - 6 * Real.log r / Real.log R) * Real.log Q -
      (3 / Real.log R) * (Real.log Q) ^ 2)| ≤
    77 * za0 M *
     (K + zu0 M + (Real.log (Real.log R) + C + 2) + Real.log 2) := by
 obtain ⟨K, C, hK, hC, hcumulative⟩ := zkN0
 refine ⟨K, C, hK, hC, ?_⟩
 intro M R r hM hr hrR hlogR
 dsimp only
 let Q := (R - 1) / r
 let a := 7 - 6 * Real.log r / Real.log R
 let b := 6 / Real.log R
 let δ := za0 M
 let B := K + zu0 M + (Real.log (Real.log R) + C + 2) + Real.log 2
 let E := 11 * δ * B
 have hrsq := (zbg0 M R).squarefree_of_dvd hr
 have hr0 := Nat.pos_of_ne_zero hrsq.ne_zero
 have hrM := ((zcz0 M R).coprime_dvd_left hr).symm
 have hR : 1 ≤ R := by omega
 have hQ : 1 ≤ Q := Nat.div_pos (by omega) hr0
 have hδ : 0 ≤ δ := by dsimp [δ, za0]; positivity
 have hmass : 0 ≤ zu0 M := by unfold zu0; positivity
 have hloglog : 0 ≤ Real.log (Real.log R) := Real.log_nonneg (by linarith)
 have hlog2 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
 have hB : 0 ≤ B := by dsimp [B]; linarith
 have hE : 0 ≤ E := by dsimp [E]; positivity
 have hb : 0 ≤ b := by dsimp [b]; positivity
 have hlinear : scalarLinearY R (r * Q) = a - b * Real.log Q :=
  zeT0 R r Q hR hr0 (Finset.mem_Icc.mpr ⟨hQ, le_rfl⟩)
 have hba : b * Real.log Q ≤ a := by
  have h := (zdf0 R (r * Q)).1
  rw [hlinear] at h
  linarith
 have ha7 : a ≤ 7 := by
  dsimp only [a]
  have hlogr := Real.log_natCast_nonneg r
  have hnonneg : 0 ≤ 6 * Real.log r / Real.log R := by positivity
  linarith
 have happrox : ∀ t ∈ Set.Icc (1 : ℝ) Q,
   |abelCumulative (zbm0 M r) t - δ * Real.log t| ≤ E := by
  intro t ht
  exact hcumulative M r R hM hr0 hrsq hrM hrR hlogR t ht.1
 have hAbel := zkO0 Q hQ (zbm0 M r)
  (zeS0 M r) δ E a b hE hb hba happrox
 rw [← zkM0 M R r hR hr] at hAbel
 have hb2 : b / 2 = 3 / Real.log R := by dsimp only [b]; ring
 rw [hb2] at hAbel
 calc
  _ ≤ E * a := hAbel
  _ ≤ E * 7 := mul_le_mul_of_nonneg_left ha7 hE
  _ = _ := by dsimp only [E, δ, B]; ring
end Erdos964
end
section
namespace Erdos964
open BoundedGaps.Maynard
lemma zkQ0 :
  ∃ K C : ℝ, 0 < K ∧ 0 ≤ C ∧
   ∀ M R r : ℕ, 0 < M → r ∣ zi0 M R → r < R →
    2 ≤ Real.log R →
   |zq0 (zi0 M R) (scalarLinearY R) r -
    za0 M * Real.log R *
     zU0 (Real.log ((R : ℝ) / r) / Real.log R)| ≤
    81 * za0 M *
     (K + zu0 M + (Real.log (Real.log R) + C + 2) + Real.log 2) := by
 obtain ⟨K, C, hK, hC, hendpoint⟩ := zkP0
 refine ⟨K, C, hK, hC, ?_⟩
 intro M R r hM hr hrR hlogR
 let δ := za0 M
 let B := K + zu0 M + (Real.log (Real.log R) + C + 2) + Real.log 2
 let Q := (R - 1) / r
 let V := (7 - 6 * Real.log r / Real.log R) * Real.log Q -
  (3 / Real.log R) * (Real.log Q) ^ 2
 let W := Real.log R * zU0 (Real.log ((R : ℝ) / r) / Real.log R)
 have hr0 := Nat.pos_of_ne_zero
  ((zbg0 M R).squarefree_of_dvd hr).ne_zero
 have hδ : 0 ≤ δ := by dsimp [δ, za0]; positivity
 have hmass : 0 ≤ zu0 M := by unfold zu0; positivity
 have hloglog : 0 ≤ Real.log (Real.log R) := Real.log_nonneg (by linarith)
 have hlog2B : Real.log 2 ≤ B := by dsimp [B]; linarith
 have he : |zq0 (zi0 M R) (scalarLinearY R) r -
   δ * V| ≤ 77 * δ * B := hendpoint M R r hM hr hrR hlogR
 have hrnd : |δ * V - δ * W| ≤ 4 * δ * Real.log 2 := by
  rw [← mul_sub, abs_mul, abs_of_nonneg hδ]
  calc
   _ ≤ δ * (4 * Real.log 2) := mul_le_mul_of_nonneg_left
    (zjM0 R r hr0 hrR) hδ
   _ = _ := by ring
 have h := (abs_sub_le
  (zq0 (zi0 M R) (scalarLinearY R) r)
  (δ * V) (δ * W)).trans (add_le_add he hrnd)
 have hfinal : |zq0 (zi0 M R) (scalarLinearY R) r -
   δ * W| ≤ 81 * δ * B := by
  refine h.trans ?_
  nlinarith [mul_le_mul_of_nonneg_left hlog2B hδ]
 simpa only [W, δ, B, mul_assoc] using hfinal
end Erdos964
end
section
namespace Erdos964
open BoundedGaps.Maynard
noncomputable def zr0 (R r : ℕ) : ℝ :=
 if 1 ≤ r ∧ r < R then Real.log R *
  zU0 (1 - Real.log r / Real.log R) else 0
lemma zeU0 (R r : ℕ) (hr : R ≤ r) :
  zr0 R r = 0 := if_neg (fun h => hr.not_gt h.2)
lemma zkR0 (R r : ℕ) (hr : 0 < r) (hrR : r < R) :
  zr0 R r =
   Real.log R * zU0 (Real.log ((R : ℝ) / r) / Real.log R) := by
 have hR : (1 : ℝ) < R := by exact_mod_cast (show 1 < R by omega)
 have hL := Real.log_pos hR
 have hrpos : (0 : ℝ) < r := by exact_mod_cast hr
 rw [zr0, if_pos (show 1 ≤ r ∧ r < R from ⟨hr, hrR⟩),
  Real.log_div (by linarith : (R : ℝ) ≠ 0) hrpos.ne']
 congr 2
 field_simp
lemma zdr0 (R r : ℕ) (hL : 0 < Real.log R) :
  0 ≤ zr0 R r ∧ zr0 R r ≤ 4 * Real.log R := by
 rw [zr0]
 split_ifs with hr
 ·have hrpos : (0 : ℝ) < r := by exact_mod_cast hr.1
  have hlogr := Real.log_natCast_nonneg r
  have hlogrL : Real.log r ≤ Real.log R :=
   Real.log_le_log hrpos (by exact_mod_cast hr.2.le)
  have hratio0 : 0 ≤ Real.log r / Real.log R := div_nonneg hlogr hL.le
  have hratio1 : Real.log r / Real.log R ≤ 1 := (div_le_one hL).mpr hlogrL
  have hx0 : 0 ≤ 1 - Real.log r / Real.log R := by linarith
  have hx1 : 1 - Real.log r / Real.log R ≤ 1 := by linarith
  have hx2 : (1 - Real.log r / Real.log R) ^ 2 ≤ 1 := pow_le_one₀ hx0 hx1
  have hprim0 : 0 ≤ zU0 (1 - Real.log r / Real.log R) := by
   unfold zU0
   positivity
  have hprim4 : zU0 (1 - Real.log r / Real.log R) ≤ 4 := by
   unfold zU0
   linarith
  refine ⟨mul_nonneg hL.le hprim0, ?_⟩
  nlinarith [mul_le_mul_of_nonneg_left hprim4 hL.le]
 ·exact ⟨le_rfl, by positivity⟩
noncomputable def zH0 (M R : ℕ) (K C : ℝ) : ℝ :=
 81 * za0 M *
  (K + zu0 M + (Real.log (Real.log R) + C + 2) + Real.log 2)
lemma zcG0 (M R : ℕ) (K C : ℝ)
  (hK : 0 ≤ K) (hC : 0 ≤ C) (hR : 2 ≤ Real.log R) :
  0 ≤ zH0 M R K C := by
 have hmass : 0 ≤ zu0 M := by unfold zu0; positivity
 have hloglog : 0 ≤ Real.log (Real.log R) := Real.log_nonneg (by linarith)
 unfold zH0 za0
 positivity
lemma zkS0 :
  ∃ K C : ℝ, 0 < K ∧ 0 ≤ C ∧ ∀ M R r : ℕ,
   0 < M → 2 ≤ Real.log R → Squarefree r → r.Coprime M →
   |zq0 (zi0 M R) (scalarLinearY R) r -
    za0 M * zr0 R r| ≤
    zH0 M R K C := by
 obtain ⟨K, C, hK, hC, hbound⟩ := zkQ0
 refine ⟨K, C, hK, hC, ?_⟩
 intro M R r hM hR hrsq hrM
 by_cases hrR : r < R
 ·have hrP := (zce0 M R r hrR.le).mpr ⟨hrsq, hrM⟩
  have h := hbound M R r hM hrP hrR hR
  rw [zkR0 R r (Nat.pos_of_ne_zero hrsq.ne_zero) hrR]
  simpa only [zH0, mul_assoc] using h
 ·have hRr : R ≤ r := Nat.le_of_not_gt hrR
  rw [zeU0 R r hRr,
   zcX0 (zi0 M R) R
    (scalarLinearY R) (zbG0 R) r hRr,
   mul_zero, sub_self, abs_zero]
  exact zcG0 M R K C hK.le hC hR
end Erdos964
end
section
namespace Erdos964
open BoundedGaps.Maynard
noncomputable def zO0 (M R p : ℕ) : ℝ :=
 ∑ r ∈ Finset.Ico 1 R, scalarMomentAF M 2 r *
  (za0 M *
   (zr0 R r - zr0 R (p * r))) ^ 2
lemma zkT0 (M R p : ℕ) :
  zV0 M R p =
   ∑ r ∈ Finset.Ico 1 R, if p ∣ r then 0 else scalarMomentAF M 2 r *
    (zq0 (zi0 M R) (scalarLinearY R) r -
     zq0 (zi0 M R)
      (scalarLinearY R) (p * r)) ^ 2 := by
 classical
 rw [zV0, Finset.sum_filter]
 apply Finset.sum_congr rfl
 intro r hr
 rw [zjq0]
 by_cases h : Squarefree r ∧ r.Coprime M
 ·simp only [if_pos h]
 ·simp only [if_neg h, zero_mul, ite_self]
lemma zkU0 (M R r s : ℕ) (hR : 0 < Real.log R) :
  (za0 M *
   (zr0 R r - zr0 R s)) ^ 2 ≤
   64 * za0 M ^ 2 * (Real.log R) ^ 2 := by
 let δ := za0 M
 have hδ : 0 ≤ δ := by dsimp [δ, za0]; positivity
 have hr := zdr0 R r hR
 have hs := zdr0 R s hR
 have hdiff : |zr0 R r - zr0 R s| ≤
   8 * Real.log R := by
  have h := abs_sub (zr0 R r) (zr0 R s)
  rw [abs_of_nonneg hr.1, abs_of_nonneg hs.1] at h
  linarith
 have hscaled : |δ * (zr0 R r - zr0 R s)| ≤
   8 * δ * Real.log R := by
  rw [abs_mul, abs_of_nonneg hδ]
  nlinarith [mul_le_mul_of_nonneg_left hdiff hδ]
 calc
  _ = |δ * (zr0 R r - zr0 R s)| ^ 2 := (sq_abs _).symm
  _ ≤ (8 * δ * Real.log R) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) hscaled 2
  _ = _ := by dsimp only [δ]; ring
end Erdos964
end
section
namespace Erdos964
lemma zkV0 (x y E B : ℝ) (hE : 0 ≤ E)
  (hxy : |x - y| ≤ E) (hy : |y| ≤ B) : |x ^ 2 - y ^ 2| ≤ E * (E + 2 * B) := by
 have hsum : |x + y| ≤ E + 2 * B := by
  calc
   _ = |(x - y) + 2 * y| := by congr 1; ring
   _ ≤ |x - y| + |2 * y| := abs_add_le _ _
   _ ≤ E + 2 * B := by rw [abs_mul]; norm_num; linarith
 rw [show x ^ 2 - y ^ 2 = (x - y) * (x + y) by ring, abs_mul]
 exact mul_le_mul hxy hsum (abs_nonneg _) hE
lemma zkW0 (a b A B E D : ℝ) (hE : 0 ≤ E)
  (ha : |a - A| ≤ E) (hb : |b - B| ≤ E)
  (hA : |A| ≤ 4 * D) (hB : |B| ≤ 4 * D) :
  |(a - b) ^ 2 - (A - B) ^ 2| ≤ (2 * E) * (2 * E + 16 * D) := by
 have hdiff : |(a - b) - (A - B)| ≤ 2 * E := by
  calc
   _ = |(a - A) - (b - B)| := by congr 1; ring
   _ ≤ |a - A| + |b - B| := abs_sub _ _
   _ ≤ 2 * E := by linarith
 have hmain : |A - B| ≤ 8 * D := (abs_sub A B).trans (by linarith)
 have h := zkV0 (a - b) (A - B) (2 * E) (8 * D)
  (by positivity) hdiff hmain
 convert h using 1
 ring
end Erdos964
end
section
namespace Erdos964
open BoundedGaps.Maynard
lemma zkX0 :
  ∃ K C : ℝ, 0 < K ∧ 0 ≤ C ∧ ∀ M R r s : ℕ,
   0 < M → 2 ≤ Real.log R → Squarefree r → r.Coprime M →
   Squarefree s → s.Coprime M →
   |(zq0 (zi0 M R) (scalarLinearY R) r -
     zq0 (zi0 M R) (scalarLinearY R) s) ^ 2 -
    (za0 M *
     (zr0 R r - zr0 R s)) ^ 2| ≤
    (2 * zH0 M R K C) *
     (2 * zH0 M R K C +
      16 * (za0 M * Real.log R)) := by
 obtain ⟨K, C, hK, hC, hbound⟩ := zkS0
 refine ⟨K, C, hK, hC, ?_⟩
 intro M R r s hM hR hrsq hrM hssq hsM
 let δ := za0 M
 let E := zH0 M R K C
 have hδ : 0 ≤ δ := by dsimp [δ, za0]; positivity
 have hE : 0 ≤ E := zcG0 M R K C hK.le hC hR
 have hpoly (u : ℕ) : |δ * zr0 R u| ≤ 4 * (δ * Real.log R) := by
  have hu := zdr0 R u (by linarith)
  rw [abs_mul, abs_of_nonneg hδ, abs_of_nonneg hu.1]
  calc
   _ ≤ δ * (4 * Real.log R) := mul_le_mul_of_nonneg_left hu.2 hδ
   _ = _ := by ring
 have h := zkW0
  (zq0 (zi0 M R) (scalarLinearY R) r)
  (zq0 (zi0 M R) (scalarLinearY R) s)
  (δ * zr0 R r) (δ * zr0 R s)
  E (δ * Real.log R) hE (hbound M R r hM hR hrsq hrM)
   (hbound M R s hM hR hssq hsM) (hpoly r) (hpoly s)
 rw [← mul_sub] at h
 exact h
end Erdos964
end
section
namespace Erdos964
open BoundedGaps.Maynard
lemma zkY0 (Q p : ℕ) (hp : 0 < p) (F : ℕ → ℝ) :
  (∑ n ∈ Finset.Ioc 0 Q, if p ∣ n then F n else 0) =
   ∑ m ∈ Finset.Ioc 0 (Q / p), F (p * m) := by
 classical
 rw [← Finset.sum_filter]
 refine Finset.sum_bij' (fun n _ => n / p) (fun m _ => p * m) ?_ ?_ ?_ ?_ ?_
 ·intro n hn
  obtain ⟨hn, hpn⟩ := Finset.mem_filter.mp hn
  obtain ⟨hn0, hnQ⟩ := Finset.mem_Ioc.mp hn
  exact Finset.mem_Ioc.mpr ⟨Nat.div_pos (Nat.le_of_dvd hn0 hpn) hp,
   Nat.div_le_div_right hnQ⟩
 ·intro m hm
  obtain ⟨hm0, hmQ⟩ := Finset.mem_Ioc.mp hm
  apply Finset.mem_filter.mpr
  refine ⟨Finset.mem_Ioc.mpr ⟨Nat.mul_pos hp hm0, ?_⟩, dvd_mul_right p m⟩
  simpa only [Nat.mul_comm] using (Nat.le_div_iff_mul_le hp).mp hmQ
 ·intro n hn
  exact Nat.mul_div_cancel' (Finset.mem_filter.mp hn).2
 ·intro m hm
  exact Nat.mul_div_cancel_left m hp
 ·intro n hn
  rw [Nat.mul_div_cancel' (Finset.mem_filter.mp hn).2]
lemma zkZ0 (a : ℕ → ℝ) (ha : ∀ n, 0 ≤ a n) :
  Monotone (abelCumulative a) := by
 intro x y hxy
 unfold abelCumulative
 apply Finset.sum_le_sum_of_subset_of_nonneg
 ·intro n hn
  exact Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hn).1,
   (Finset.mem_Icc.mp hn).2.trans (Nat.floor_le_floor hxy)⟩
 ·intro n hn hnot
  exact ha n
lemma zla0 (M k Q : ℕ) (h2M : 2 ∣ M) (h3M : 3 ∣ M)
  {p : ℕ} (hp : p.Prime) :
  (∑ n ∈ Finset.Ioc 0 Q, if p ∣ n then scalarMomentAF M k n else 0) ≤
   scalarMomentAF M k p * abelCumulative (scalarMomentAF M k) (Q / p : ℕ) := by
 rw [zkY0 Q p hp.pos]
 calc
  _ ≤ ∑ m ∈ Finset.Ioc 0 (Q / p), scalarMomentAF M k p * scalarMomentAF M k m :=
   Finset.sum_le_sum (fun m _ => zkG0 M k m h2M h3M hp)
  _ = _ := by
   rw [zcD0, Nat.floor_natCast, Finset.mul_sum]
lemma zlb0 (M : ℕ) (hM : 0 < M)
  (h2M : 2 ∣ M) (h3M : 3 ∣ M) :
  ∃ D : ℝ, 0 ≤ D ∧ ∀ R Q p : ℕ, 1 ≤ R → Q ≤ R → p.Prime →
   (∑ n ∈ Finset.Ioc 0 Q, if p ∣ n then scalarMomentAF M 2 n else 0) ≤
    (8 / (p : ℝ)) * D * (1 + Real.log R) ^ 2 := by
 obtain ⟨D, hD, hbound⟩ := zeQ0 M hM h2M h3M
 refine ⟨D, hD, ?_⟩
 intro R Q p hR hQR hp
 have hcum : abelCumulative (scalarMomentAF M 2) (Q / p : ℕ) ≤
   D * (1 + Real.log R) ^ 2 := by
  refine ((zkZ0 (scalarMomentAF M 2)
   (fun n => zck0 M 2 n h2M h3M))
   (show ((Q / p : ℕ) : ℝ) ≤ R by exact_mod_cast (Nat.div_le_self Q p).trans hQR)).trans ?_
  exact hbound R (by exact_mod_cast hR)
 have hcum0 : 0 ≤ abelCumulative (scalarMomentAF M 2) (Q / p : ℕ) :=
  Finset.sum_nonneg (fun n _ => zck0 M 2 n h2M h3M)
 calc
  _ ≤ scalarMomentAF M 2 p * abelCumulative (scalarMomentAF M 2) (Q / p : ℕ) :=
   zla0 M 2 Q h2M h3M hp
  _ ≤ (8 / (p : ℝ)) * (D * (1 + Real.log R) ^ 2) :=
   mul_le_mul (zkF0 M h2M h3M hp) hcum hcum0 (by positivity)
  _ = _ := by ring
end Erdos964
end
section
namespace Erdos964
lemma zlc0 {ι : Type*} (s : Finset ι) (w A B : ι → ℝ)
  (cut : ι → Prop) [DecidablePred cut] (E U : ℝ) (hE : 0 ≤ E)
  (hw : ∀ r ∈ s, 0 ≤ w r)
  (hkeep : ∀ r ∈ s, ¬cut r → |w r * A r - w r * B r| ≤ E * w r)
  (hremove : ∀ r ∈ s, cut r → |w r * B r| ≤ U * w r) :
  |(∑ r ∈ s, if cut r then 0 else w r * A r) - (∑ r ∈ s, w r * B r)| ≤
   E * (∑ r ∈ s, w r) + U * (∑ r ∈ s, if cut r then w r else 0) := by
 rw [← Finset.sum_sub_distrib]
 calc
  _ ≤ ∑ r ∈ s, |(if cut r then 0 else w r * A r) - w r * B r| :=
   Finset.abs_sum_le_sum_abs _ _
  _ ≤ ∑ r ∈ s, (E * w r + U * (if cut r then w r else 0)) := by
   apply Finset.sum_le_sum
   intro r hr
   by_cases hcut : cut r
   ·rw [if_pos hcut, zero_sub, abs_neg, if_pos hcut]
    exact (hremove r hr hcut).trans (le_add_of_nonneg_left (mul_nonneg hE (hw r hr)))
   ·rw [if_neg hcut, if_neg hcut, mul_zero, add_zero]
    exact hkeep r hr hcut
  _ = _ := by rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
end Erdos964
end
section
namespace Erdos964
open BoundedGaps.Maynard
lemma zld0 (M : ℕ) (hM : 0 < M)
  (h2M : 2 ∣ M) (h3M : 3 ∣ M) :
  ∃ K C D : ℝ, 0 < K ∧ 0 ≤ C ∧ 0 ≤ D ∧ ∀ R p : ℕ,
   2 ≤ Real.log R → p.Prime → p.Coprime M →
   |zV0 M R p - zO0 M R p| ≤
    D * (1 + Real.log R) ^ 2 *
     ((2 * zH0 M R K C) *
       (2 * zH0 M R K C +
        16 * (za0 M * Real.log R)) +
      (512 / (p : ℝ)) * za0 M ^ 2 * (Real.log R) ^ 2) := by
 classical
 obtain ⟨K, C, hK, hC, htransform⟩ := zkX0
 obtain ⟨D₁, hD₁, hgrowth⟩ := zeQ0 M hM h2M h3M
 obtain ⟨D₂, hD₂, hmass⟩ := zlb0 M hM h2M h3M
 refine ⟨K, C, D₁ + D₂, hK, hC, add_nonneg hD₁ hD₂, ?_⟩
 intro R p hR hp hpM
 let δ := za0 M
 let T := (1 + Real.log R) ^ 2
 let E := (2 * zH0 M R K C) *
  (2 * zH0 M R K C + 16 * (δ * Real.log R))
 let U := 64 * δ ^ 2 * (Real.log R) ^ 2
 let A : ℕ → ℝ := fun r =>
  (zq0 (zi0 M R) (scalarLinearY R) r -
   zq0 (zi0 M R) (scalarLinearY R) (p * r)) ^ 2
 let B : ℕ → ℝ := fun r =>
  (δ * (zr0 R r - zr0 R (p * r))) ^ 2
 have hδ : 0 ≤ δ := by dsimp [δ, za0]; positivity
 have hT : 0 ≤ T := sq_nonneg _
 have he : 0 ≤ zH0 M R K C :=
  zcG0 M R K C hK.le hC hR
 have hE : 0 ≤ E := by dsimp only [E]; positivity
 have hU : 0 ≤ U := by dsimp only [U]; positivity
 have hRone : 1 ≤ R := by
  by_contra h
  have hzero : R = 0 := by omega
  subst R
  norm_num at hR
 have hw (r : ℕ) : 0 ≤ scalarMomentAF M 2 r := zck0 M 2 r h2M h3M
 have hkeep (r : ℕ) (_hr : r ∈ Finset.Ico 1 R) (hpr : ¬p ∣ r) :
   |scalarMomentAF M 2 r * A r - scalarMomentAF M 2 r * B r| ≤ E * scalarMomentAF M 2 r := by
  by_cases hs : Squarefree r ∧ r.Coprime M
  ·have hpc := hp.coprime_iff_not_dvd.mpr hpr
   have hsq : Squarefree (p * r) := (Nat.squarefree_mul hpc).mpr ⟨hp.squarefree, hs.1⟩
   have hcop : (p * r).Coprime M := hpM.mul_left hs.2
   have h := htransform M R r (p * r) hM hR hs.1 hs.2 hsq hcop
   rw [← mul_sub, abs_mul, abs_of_nonneg (hw r)]
   calc
    _ ≤ scalarMomentAF M 2 r * E := mul_le_mul_of_nonneg_left h (hw r)
    _ = _ := mul_comm _ _
  ·have hz : scalarMomentAF M 2 r = 0 := by rw [zbh0, if_neg hs]
   simp only [hz, zero_mul, sub_self, abs_zero, mul_zero, le_refl]
 have hremove (r : ℕ) (_hr : r ∈ Finset.Ico 1 R) (_hpr : p ∣ r) :
   |scalarMomentAF M 2 r * B r| ≤ U * scalarMomentAF M 2 r := by
  rw [abs_mul, abs_of_nonneg (hw r), abs_of_nonneg (show 0 ≤ B r from sq_nonneg _)]
  calc
   _ ≤ scalarMomentAF M 2 r * U := mul_le_mul_of_nonneg_left
    (zkU0 M R r (p * r) (by linarith)) (hw r)
   _ = _ := mul_comm _ _
 have hbase := zlc0 (Finset.Ico 1 R) (scalarMomentAF M 2) A B
  (fun r => p ∣ r) E U hE (fun r _ => hw r) hkeep hremove
 have hactual : zV0 M R p =
   ∑ r ∈ Finset.Ico 1 R, if p ∣ r then 0 else scalarMomentAF M 2 r * A r :=
  zkT0 M R p
 rw [← hactual] at hbase
 change |zV0 M R p - zO0 M R p| ≤
  E * (∑ r ∈ Finset.Ico 1 R, scalarMomentAF M 2 r) +
   U * (∑ r ∈ Finset.Ico 1 R, if p ∣ r then scalarMomentAF M 2 r else 0) at hbase
 have hsum : (∑ r ∈ Finset.Ico 1 R, scalarMomentAF M 2 r) ≤ D₁ * T := by
  calc
   _ ≤ abelCumulative (scalarMomentAF M 2) R := by
    rw [abelCumulative, Nat.floor_natCast]
    apply Finset.sum_le_sum_of_subset_of_nonneg
    ·intro r hr
     exact Finset.mem_Icc.mpr ⟨Nat.zero_le r, (Finset.mem_Ico.mp hr).2.le⟩
    ·intro r hr hnot
     exact hw r
   _ ≤ D₁ * T := hgrowth R (by exact_mod_cast hRone)
 have hsumprime : (∑ r ∈ Finset.Ico 1 R, if p ∣ r then scalarMomentAF M 2 r else 0) ≤
   (8 / (p : ℝ)) * D₂ * T := by
  calc
   _ ≤ ∑ r ∈ Finset.Ioc 0 R, if p ∣ r then scalarMomentAF M 2 r else 0 := by
    apply Finset.sum_le_sum_of_subset_of_nonneg
    ·intro r hr
     exact Finset.mem_Ioc.mpr ⟨(Finset.mem_Ico.mp hr).1, (Finset.mem_Ico.mp hr).2.le⟩
    ·intro r hr hnot
     split_ifs
     ·exact hw r
     ·exact le_rfl
   _ ≤ _ := hmass R R p hRone le_rfl hp
 calc
  _ ≤ E * (D₁ * T) + U * ((8 / (p : ℝ)) * D₂ * T) := hbase.trans
   (add_le_add (mul_le_mul_of_nonneg_left hsum hE) (mul_le_mul_of_nonneg_left hsumprime hU))
  _ ≤ (D₁ + D₂) * T * (E + U * (8 / (p : ℝ))) := by
   calc
    _ ≤ E * (D₁ * T) + U * ((8 / (p : ℝ)) * D₂ * T) +
      (D₂ * T * E + D₁ * T * (U * (8 / (p : ℝ)))) :=
     le_add_of_nonneg_right (by positivity)
    _ = _ := by ring
  _ = _ := by dsimp only [E, U, T, δ]; ring
end Erdos964
end
section
namespace Erdos964
open BoundedGaps.Maynard Filter
open scoped Topology
lemma zle0 (M : ℕ) (K C : ℝ) :
  Tendsto (fun R : ℕ => zH0 M R K C / Real.log R)
   atTop (𝓝 0) := by
 have hlog : Tendsto (fun R : ℕ => Real.log R) atTop atTop :=
  Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
 have hsmall := Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp hlog
 have hconst := hlog.const_div_atTop (K + zu0 M + C + 2 + Real.log 2)
 have h := (hsmall.add hconst).const_mul (81 * za0 M)
 simp only [add_zero, mul_zero] at h
 apply h.congr'
 exact Eventually.of_forall (fun R => by
  simp only [Function.comp_apply, id_eq, zH0]
  ring)
noncomputable def zcH0 (M R : ℕ) (K C D : ℝ) : ℝ :=
 4 * D * (2 * zH0 M R K C / Real.log R) *
  (2 * zH0 M R K C / Real.log R +
   16 * za0 M)
lemma zlf0 (M : ℕ) (K C D : ℝ) :
  Tendsto (fun R : ℕ => zcH0 M R K C D) atTop (𝓝 0) := by
 have h := (zle0 M K C).const_mul 2
 have h' := (h.const_mul (4 * D)).mul (h.add_const (16 * za0 M))
 simp only [mul_zero, zero_add, zero_mul] at h'
 simpa only [zcH0, mul_div_assoc] using h'
lemma zlg0 (M : ℕ) (hM : 0 < M)
  (h2M : 2 ∣ M) (h3M : 3 ∣ M) :
  ∃ K C D : ℝ, 0 < K ∧ 0 ≤ C ∧ 0 ≤ D ∧ ∀ R p : ℕ,
   2 ≤ Real.log R → p.Prime → p.Coprime M →
   |zV0 M R p / (Real.log R) ^ 4 -
    zO0 M R p / (Real.log R) ^ 4| ≤
    zcH0 M R K C D +
     (2048 * D * za0 M ^ 2) / p := by
 obtain ⟨K, C, D, hK, hC, hD, herror⟩ :=
  zld0 M hM h2M h3M
 refine ⟨K, C, D, hK, hC, hD, ?_⟩
 intro R p hR hp hpM
 let L := Real.log R
 let e := zH0 M R K C
 let δ := za0 M
 let B := (2 * e / L) * (2 * e / L + 16 * δ) + (512 / (p : ℝ)) * δ ^ 2
 have hL : 0 < L := by dsimp only [L]; linarith
 have he : 0 ≤ e := zcG0 M R K C hK.le hC hR
 have hδ : 0 ≤ δ := by dsimp [δ, za0]; positivity
 have hB : 0 ≤ B := by dsimp only [B]; positivity
 have hr0 : 0 ≤ (1 + L) / L := by positivity
 have hr2 : (1 + L) / L ≤ 2 := (div_le_iff₀ hL).mpr (by dsimp only [L]; linarith)
 have hrsq : ((1 + L) / L) ^ 2 ≤ 4 := by nlinarith
 calc
  _ = |zV0 M R p - zO0 M R p| / L ^ 4 := by
   rw [← sub_div, abs_div, abs_of_pos (pow_pos hL 4)]
  _ ≤ (D * (1 + L) ^ 2 *
    ((2 * e) * (2 * e + 16 * (δ * L)) + (512 / (p : ℝ)) * δ ^ 2 * L ^ 2)) /
     L ^ 4 := div_le_div_of_nonneg_right (herror R p hR hp hpM) (by positivity)
  _ = D * ((1 + L) / L) ^ 2 * B := by dsimp only [B]; field_simp
  _ ≤ D * 4 * B := mul_le_mul_of_nonneg_right
   (mul_le_mul_of_nonneg_left hrsq hD) hB
  _ = _ := by dsimp only [zcH0, B, e, δ, L]; ring
end Erdos964
end
section
namespace Erdos964
def zZ0 (z v : ℝ) : ℝ := ((7 - 6 * v) * z - 3 * z ^ 2) ^ 2
def zP0 (v : ℝ) : ℝ := (4 - 7 * v + 3 * v ^ 2) ^ 2
lemma zeV0 (z v : ℝ) :
  zZ0 z v = 36 * z ^ 2 * v ^ 2 +
   (36 * z ^ 3 - 84 * z ^ 2) * v + (9 * z ^ 4 - 42 * z ^ 3 + 49 * z ^ 2) := by
 unfold zZ0
 ring
lemma zeW0 (v : ℝ) :
  zP0 v = 9 * v ^ 4 - 42 * v ^ 3 + 73 * v ^ 2 - 56 * v + 16 := by
 unfold zP0
 ring
lemma zds0 (R r : ℕ) (hr : 0 < r) (hrR : r < R) :
  zr0 R r = Real.log R *
   (4 - 7 * (Real.log r / Real.log R) + 3 * (Real.log r / Real.log R) ^ 2) := by
 rw [zr0, if_pos (show 1 ≤ r ∧ r < R from ⟨hr, hrR⟩)]
 unfold zU0
 ring
lemma zlh0 (R p r : ℕ)
  (hp : 0 < p) (hr : 0 < r) (hrR : r < R) (hprR : p * r < R) :
  zr0 R r - zr0 R (p * r) =
   Real.log R * ((7 - 6 * (Real.log r / Real.log R)) * (Real.log p / Real.log R) -
    3 * (Real.log p / Real.log R) ^ 2) := by
 have hpR : (0 : ℝ) < p := by exact_mod_cast hp
 have hrR' : (0 : ℝ) < r := by exact_mod_cast hr
 rw [zds0 R r hr hrR,
  zds0 R (p * r) (Nat.mul_pos hp hr) hprR,
  Nat.cast_mul, Real.log_mul hpR.ne' hrR'.ne']
 ring
lemma zli0 (R p r : ℕ)
  (hr : 0 < r) (hrR : r < R) (hRpr : R ≤ p * r) :
  zr0 R r - zr0 R (p * r) =
   Real.log R * (4 - 7 * (Real.log r / Real.log R) +
    3 * (Real.log r / Real.log R) ^ 2) := by
 rw [zeU0 R (p * r) hRpr, sub_zero,
  zds0 R r hr hrR]
lemma zlj0 (R p r : ℕ) (hR : 1 ≤ R) (hp : 0 < p) :
  p * r < R ↔ r ≤ (R - 1) / p := by
 rw [Nat.le_div_iff_mul_le hp, Nat.mul_comm r p]
 omega
lemma zeX0 (R p : ℕ) (hR : 1 ≤ R) (hp : 0 < p)
  (F : ℕ → ℝ) (hF : F 0 = 0) :
  (∑ r ∈ Finset.Ico 1 R, if p * r < R then F r else 0) =
   ∑ r ∈ Finset.Icc 0 ((R - 1) / p), F r := by
 classical
 have hQ : (R - 1) / p ≤ R - 1 := Nat.div_le_self _ _
 have hset : (Finset.Ico 1 R).filter (fun r => p * r < R) =
   Finset.Icc 1 ((R - 1) / p) := by
  ext r
  simp only [Finset.mem_filter, Finset.mem_Ico, Finset.mem_Icc,
   zlj0 R p r hR hp]
  omega
 rw [← Finset.sum_filter, hset]
 have hinterval (Q : ℕ) : Finset.Icc 0 Q = insert 0 (Finset.Icc 1 Q) := by
  ext n
  simp only [Finset.mem_Icc, Finset.mem_insert]
  omega
 rw [hinterval, Finset.sum_insert (by simp), hF, zero_add]
end Erdos964
end
section
namespace Erdos964
open BoundedGaps.Maynard
lemma zlk0 (R : ℕ) (hR : 1 ≤ R) (F : ℕ → ℝ) (hF : F 0 = 0) :
  (∑ r ∈ Finset.Ico 1 R, F r) = ∑ r ∈ Finset.Icc 0 (R - 1), F r := by
 have h := zeX0 R 1 hR (by decide) F hF
 have heq : (∑ r ∈ Finset.Ico 1 R, if 1 * r < R then F r else 0) =
   ∑ r ∈ Finset.Ico 1 R, F r := by
  apply Finset.sum_congr rfl
  intro r hr
  rw [one_mul, if_pos (Finset.mem_Ico.mp hr).2]
 simpa only [heq, Nat.div_one] using h
lemma zll0 (M R p : ℕ) (hR : 1 ≤ R) (hp : 0 < p) :
  zO0 M R p =
   za0 M ^ 2 * (Real.log R) ^ 2 *
    ((∑ r ∈ Finset.Icc 0 (R - 1), scalarMomentAF M 2 r *
      zP0 (Real.log r / Real.log R)) +
     ∑ r ∈ Finset.Icc 0 ((R - 1) / p), scalarMomentAF M 2 r *
      (zZ0 (Real.log p / Real.log R) (Real.log r / Real.log R) -
       zP0 (Real.log r / Real.log R))) := by
 let δ := za0 M
 let L := Real.log R
 let z := Real.log p / L
 let v : ℕ → ℝ := fun r => Real.log r / L
 let K := δ ^ 2 * L ^ 2
 let F : ℕ → ℝ := fun r => scalarMomentAF M 2 r * zP0 (v r)
 let G : ℕ → ℝ := fun r => scalarMomentAF M 2 r *
  (zZ0 z (v r) - zP0 (v r))
 have hF : F 0 = 0 := by dsimp only [F]; rw [ArithmeticFunction.map_zero, zero_mul]
 have hG : G 0 = 0 := by dsimp only [G]; rw [ArithmeticFunction.map_zero, zero_mul]
 have hpoint (r : ℕ) (hr : r ∈ Finset.Ico 1 R) :
   scalarMomentAF M 2 r *
    (δ * (zr0 R r - zr0 R (p * r))) ^ 2 =
    K * (F r + if p * r < R then G r else 0) := by
  obtain ⟨hr0, hrR⟩ := Finset.mem_Ico.mp hr
  by_cases hpr : p * r < R
  ·rw [if_pos hpr, zlh0 R p r hp hr0 hrR hpr]
   dsimp only [K, F, G, v, z, L, zZ0, zP0]
   ring
  ·rw [if_neg hpr, add_zero,
    zli0 R p r hr0 hrR (Nat.le_of_not_gt hpr)]
   dsimp only [K, F, v, L, zP0]
   ring
 unfold zO0
 calc
  _ = ∑ r ∈ Finset.Ico 1 R, K * (F r + if p * r < R then G r else 0) :=
   Finset.sum_congr rfl hpoint
  _ = K * ((∑ r ∈ Finset.Ico 1 R, F r) +
    (∑ r ∈ Finset.Ico 1 R, if p * r < R then G r else 0)) := by
   rw [← Finset.mul_sum, Finset.sum_add_distrib]
  _ = K * ((∑ r ∈ Finset.Icc 0 (R - 1), F r) +
    ∑ r ∈ Finset.Icc 0 ((R - 1) / p), G r) := by
   rw [zlk0 R hR F hF, zeX0 R p hR hp G hG]
  _ = _ := rfl
end Erdos964
end
section
namespace Erdos964
open BoundedGaps.Maynard
noncomputable def zA0 (M R Q : ℕ) : ℝ :=
 9 * zs0 M 2 R Q 4 - 42 * zs0 M 2 R Q 3 +
  73 * zs0 M 2 R Q 2 - 56 * zs0 M 2 R Q 1 +
  16 * zs0 M 2 R Q 0
noncomputable def zI0 (M R Q : ℕ) (z : ℝ) : ℝ :=
 (36 * z ^ 2) * zs0 M 2 R Q 2 +
  (36 * z ^ 3 - 84 * z ^ 2) * zs0 M 2 R Q 1 +
  (9 * z ^ 4 - 42 * z ^ 3 + 49 * z ^ 2) * zs0 M 2 R Q 0
lemma zeY0 (M R Q : ℕ) :
  (∑ r ∈ Finset.Icc 0 Q, scalarMomentAF M 2 r *
   zP0 (Real.log r / Real.log R)) = zA0 M R Q := by
 unfold zA0 zs0
 simp only [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
 apply Finset.sum_congr rfl
 intro r hr
 rw [zeW0]
 simp only [zcA0, pow_zero, pow_one]
 ring
lemma zlm0 (M R Q : ℕ) (z : ℝ) :
  (∑ r ∈ Finset.Icc 0 Q, scalarMomentAF M 2 r *
   zZ0 z (Real.log r / Real.log R)) = zI0 M R Q z := by
 unfold zI0 zs0
 simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
 apply Finset.sum_congr rfl
 intro r hr
 rw [zeV0]
 simp only [zcA0, pow_zero, pow_one]
 ring
lemma zln0 (M R p : ℕ) (hR : 1 ≤ R) (hp : 0 < p) :
  zO0 M R p = za0 M ^ 2 * (Real.log R) ^ 2 *
   (zA0 M R (R - 1) +
    zI0 M R ((R - 1) / p) (Real.log p / Real.log R) -
    zA0 M R ((R - 1) / p)) := by
 have hdiff (Q : ℕ) :
   (∑ r ∈ Finset.Icc 0 Q, scalarMomentAF M 2 r *
    (zZ0 (Real.log p / Real.log R) (Real.log r / Real.log R) -
     zP0 (Real.log r / Real.log R))) =
    zI0 M R Q (Real.log p / Real.log R) - zA0 M R Q := by
  simp_rw [mul_sub]
  rw [Finset.sum_sub_distrib, zlm0,
   zeY0]
 rw [zll0 M R p hR hp,
  zeY0, hdiff]
 ring
lemma zeZ0 (M κ R j : ℕ) : zs0 M κ R 0 j = 0 := by
 simp only [zs0, Finset.Icc_self, Finset.sum_singleton,
  ArithmeticFunction.map_zero, mul_zero]
end Erdos964
end
section
namespace Erdos964
noncomputable def ze0 (q : ℝ) : ℝ :=
 3 / 2 * q ^ 6 - 42 / 5 * q ^ 5 + 73 / 4 * q ^ 4 - 56 / 3 * q ^ 3 + 8 * q ^ 2
noncomputable def zv0 (z q : ℝ) : ℝ :=
 9 * z ^ 2 * q ^ 4 + (12 * z ^ 3 - 28 * z ^ 2) * q ^ 3 +
  (9 / 2 * z ^ 4 - 21 * z ^ 3 + 49 / 2 * z ^ 2) * q ^ 2
lemma zlo0 : ze0 1 = 41 / 60 := by
 norm_num [ze0]
lemma zlp0 (z : ℝ) :
  ze0 1 + zv0 z (1 - z) -
   ze0 (1 - z) = zy0 z := by
 rw [zbF0]
 unfold ze0 zv0 zl0
 ring
lemma zlq0 (q : ℝ) :
  (∫ v in (0 : ℝ)..q, v * zP0 v) = ze0 q := by
 have hpoly : (fun v : ℝ => v * zP0 v) =
   (fun v => 9 * v ^ 5 - 42 * v ^ 4 + 73 * v ^ 3 - 56 * v ^ 2 + 16 * v ^ 1) := by
  funext v
  rw [zeW0]
  ring
 rw [hpoly]
 simp (disch := (apply Continuous.intervalIntegrable; fun_prop)) only
  [intervalIntegral.integral_add, intervalIntegral.integral_sub,
   intervalIntegral.integral_const_mul, integral_pow]
 unfold ze0
 norm_num
 ring
lemma zlr0 (z q : ℝ) :
  (∫ v in (0 : ℝ)..q, v * zZ0 z v) = zv0 z q := by
 have hpoly : (fun v : ℝ => v * zZ0 z v) =
   (fun v => (36 * z ^ 2) * v ^ 3 + (36 * z ^ 3 - 84 * z ^ 2) * v ^ 2 +
    (9 * z ^ 4 - 42 * z ^ 3 + 49 * z ^ 2) * v ^ 1) := by
  funext v
  rw [zeV0]
  ring
 rw [hpoly]
 simp (disch := (apply Continuous.intervalIntegrable; fun_prop)) only
  [intervalIntegral.integral_add, intervalIntegral.integral_const_mul, integral_pow]
 unfold zv0
 norm_num
 ring
end Erdos964
end
section
namespace Erdos964
def zbI0 : Fin 5 → ℝ := ![16, -56, 73, -42, 9]
def zbJ0 (z : ℝ) : Fin 3 → ℝ :=
 ![9 * z ^ 4 - 42 * z ^ 3 + 49 * z ^ 2, 36 * z ^ 3 - 84 * z ^ 2, 36 * z ^ 2]
lemma zls0 (M R Q : ℕ) :
  zA0 M R Q =
   ∑ j : Fin 5, zbI0 j * zs0 M 2 R Q j := by
 simp only [Fin.sum_univ_succ, Fin.val_zero, Fin.val_succ, Fin.sum_univ_zero,
  zbI0, Matrix.cons_val_zero, Matrix.cons_val_succ]
 unfold zA0
 norm_num
 ring
lemma zlt0 (M R Q : ℕ) (z : ℝ) :
  zI0 M R Q z =
   ∑ j : Fin 3, zbJ0 z j * zs0 M 2 R Q j := by
 simp only [Fin.sum_univ_succ, Fin.val_zero, Fin.val_succ, Fin.sum_univ_zero,
  zbJ0, Matrix.cons_val_zero, Matrix.cons_val_succ]
 unfold zI0
 norm_num
 ring
lemma zlu0 :
  (∑ j : Fin 5, |zbI0 j|) = 196 := by
 norm_num [zbI0, Fin.sum_univ_succ]
lemma zlv0 (z : ℝ) (hz : z ∈ Set.Icc (0 : ℝ) 1) :
  (∑ j : Fin 3, |zbJ0 z j|) ≤ 256 := by
 have hz2 := pow_le_one₀ hz.1 hz.2 (n := 2)
 have hz3 := pow_le_one₀ hz.1 hz.2 (n := 3)
 have hz4 := pow_le_one₀ hz.1 hz.2 (n := 4)
 have hc0 : |9 * z ^ 4 - 42 * z ^ 3 + 49 * z ^ 2| ≤ 100 := by
  apply abs_le.mpr
  constructor <;> nlinarith [pow_nonneg hz.1 2, pow_nonneg hz.1 3, pow_nonneg hz.1 4]
 have hc1 : |36 * z ^ 3 - 84 * z ^ 2| ≤ 120 := by
  apply abs_le.mpr
  constructor <;> nlinarith [pow_nonneg hz.1 2, pow_nonneg hz.1 3]
 have hc2 : |36 * z ^ 2| ≤ 36 := by rw [abs_of_nonneg (by positivity)]; nlinarith
 simp only [Fin.sum_univ_succ, zbJ0,
  Matrix.cons_val_zero, Matrix.cons_val_succ, Fin.sum_univ_zero]
 linarith
lemma zlw0 (A L q : ℝ) (hL : L ≠ 0) :
  (∑ j : Fin 5, zbI0 j *
   (A / ((2 + (j : ℕ) : ℕ) : ℝ) * q ^ (2 + (j : ℕ)) / L ^ (j : ℕ))) =
   A * L ^ 2 * ze0 (q / L) := by
 norm_num [zbI0, Fin.sum_univ_succ]
 unfold ze0
 field_simp
 ring
lemma zlx0 (A L q z : ℝ) (hL : L ≠ 0) :
  (∑ j : Fin 3, zbJ0 z j *
   (A / ((2 + (j : ℕ) : ℕ) : ℝ) * q ^ (2 + (j : ℕ)) / L ^ (j : ℕ))) =
   A * L ^ 2 * zv0 z (q / L) := by
 norm_num [zbJ0, Fin.sum_univ_succ]
 unfold zv0
 field_simp
 ring
lemma zfa0 {ι : Type*} (s : Finset ι) (b x y : ι → ℝ) (E : ℝ)
  (herror : ∀ j ∈ s, |x j - y j| ≤ E) :
  |(∑ j ∈ s, b j * x j) - (∑ j ∈ s, b j * y j)| ≤ (∑ j ∈ s, |b j|) * E := by
 rw [← Finset.sum_sub_distrib]
 calc
  _ ≤ ∑ j ∈ s, |b j * x j - b j * y j| := Finset.abs_sum_le_sum_abs _ _
  _ = ∑ j ∈ s, |b j| * |x j - y j| := by simp only [← mul_sub, abs_mul]
  _ ≤ ∑ j ∈ s, |b j| * E :=
   Finset.sum_le_sum (fun j hj => mul_le_mul_of_nonneg_left (herror j hj) (abs_nonneg _))
  _ = _ := (Finset.sum_mul _ _ _).symm
end Erdos964
end
section
namespace Erdos964
open BoundedGaps.Maynard
lemma zly0 (M : ℕ) (hM : 0 < M)
  (h2M : 2 ∣ M) (h3M : 3 ∣ M) (ε : ℝ) (hε : 0 < ε) :
  ∃ C : ℝ, 0 ≤ C ∧ ∀ R Q : ℕ, 0 < Real.log R → 1 ≤ Q → Q ≤ R →
   (|zA0 M R Q -
     (zh0 M * za0 M ^ 2) * (Real.log R) ^ 2 *
      ze0 (Real.log Q / Real.log R)| ≤
     392 * (ε * (Real.log R) ^ 2 + C)) ∧
   ∀ z ∈ Set.Icc (0 : ℝ) 1,
    |zI0 M R Q z -
     (zh0 M * za0 M ^ 2) * (Real.log R) ^ 2 *
      zv0 z (Real.log Q / Real.log R)| ≤
     512 * (ε * (Real.log R) ^ 2 + C) := by
 obtain ⟨C, hC, hmoment⟩ := zjG0 M hM h2M h3M ε hε
 refine ⟨C, hC, ?_⟩
 intro R Q hR hQ hQR
 let A := zh0 M * za0 M ^ 2
 let L := Real.log R
 let q := Real.log Q
 let E := ε * L ^ 2 + C
 let main : ℕ → ℝ := fun j => A / ((2 + j : ℕ) : ℝ) * q ^ (2 + j) / L ^ j
 have hE : 0 ≤ E := by dsimp only [E]; positivity
 have hbound (j : ℕ) : |zs0 M 2 R Q j - main j| ≤ 2 * E :=
  hmoment R Q j hR hQ hQR
 constructor
 ·have h := zfa0 Finset.univ zbI0
   (fun j : Fin 5 => zs0 M 2 R Q j) (fun j : Fin 5 => main j) (2 * E)
   (fun j _ => hbound j)
  rw [← zls0, zlw0 A L q hR.ne',
   zlu0] at h
  change |zA0 M R Q - A * L ^ 2 * ze0 (q / L)| ≤ 392 * E
  linarith
 ·intro z hz
  have h := zfa0 Finset.univ (zbJ0 z)
   (fun j : Fin 3 => zs0 M 2 R Q j) (fun j : Fin 3 => main j) (2 * E)
   (fun j _ => hbound j)
  rw [← zlt0, zlx0 A L q z hR.ne'] at h
  have hcoeff := zlv0 z hz
  have h' := h.trans (mul_le_mul_of_nonneg_right hcoeff (show 0 ≤ 2 * E by positivity))
  change |zI0 M R Q z - A * L ^ 2 * zv0 z (q / L)| ≤ 512 * E
  linarith
end Erdos964
end
section
namespace Erdos964
open MeasureTheory
lemma zlz0 (v : ℝ) (hv : v ∈ Set.Icc (0 : ℝ) 1) :
  ‖v * zP0 v‖ ≤ 16 := by
 have hv2 : v ^ 2 ≤ v := by nlinarith [mul_le_mul_of_nonneg_left hv.2 hv.1]
 have hg0 : 0 ≤ 4 - 7 * v + 3 * v ^ 2 := by
  nlinarith [mul_nonneg (sub_nonneg.mpr hv.2) (show 0 ≤ 4 - 3 * v by linarith [hv.2])]
 have hg4 : 4 - 7 * v + 3 * v ^ 2 ≤ 4 := by nlinarith [hv.1, hv2]
 have hsq : (4 - 7 * v + 3 * v ^ 2) ^ 2 ≤ 16 := by
  have h := pow_le_pow_left₀ hg0 hg4 2
  norm_num at h
  exact h
 unfold zP0
 rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hv.1 (sq_nonneg _))]
 calc
  _ ≤ 1 * (4 - 7 * v + 3 * v ^ 2) ^ 2 := mul_le_mul_of_nonneg_right hv.2 (sq_nonneg _)
  _ ≤ 16 := by simpa only [one_mul] using hsq
lemma zlA0 (z v : ℝ) (hz : z ∈ Set.Icc (0 : ℝ) 1)
  (hv : v ∈ Set.Icc (0 : ℝ) 1) : ‖v * zZ0 z v‖ ≤ 100 := by
 have hc0 : 0 ≤ 7 - 6 * v := by linarith [hv.2]
 have hc7 : 7 - 6 * v ≤ 7 := by linarith [hv.1]
 have hprod0 := mul_nonneg hc0 hz.1
 have hprod7 : (7 - 6 * v) * z ≤ 7 := by
  simpa only [mul_one] using mul_le_mul hc7 hz.2 hz.1 (by norm_num : (0 : ℝ) ≤ 7)
 have hz2 := pow_le_one₀ hz.1 hz.2 (n := 2)
 have hu : |(7 - 6 * v) * z - 3 * z ^ 2| ≤ 10 := by
  apply abs_le.mpr
  constructor <;> nlinarith [sq_nonneg z]
 have hsq : ((7 - 6 * v) * z - 3 * z ^ 2) ^ 2 ≤ 100 := by
  have h := pow_le_pow_left₀ (abs_nonneg _) hu 2
  simpa only [sq_abs, show (10 : ℝ) ^ 2 = 100 by norm_num] using h
 unfold zZ0
 rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hv.1 (sq_nonneg _))]
 calc
  _ ≤ 1 * ((7 - 6 * v) * z - 3 * z ^ 2) ^ 2 := mul_le_mul_of_nonneg_right hv.2 (sq_nonneg _)
  _ ≤ 100 := by simpa only [one_mul] using hsq
lemma zfb0 (f F : ℝ → ℝ) (hf : Continuous f)
  (hF : ∀ q : ℝ, (∫ v in (0 : ℝ)..q, f v) = F q) (C : ℝ)
  (hbound : ∀ v ∈ Set.Icc (0 : ℝ) 1, ‖f v‖ ≤ C)
  (x y : ℝ) (hx : x ∈ Set.Icc (0 : ℝ) 1) (hy : y ∈ Set.Icc (0 : ℝ) 1) :
  |F x - F y| ≤ C * |x - y| := by
 have h0y : IntervalIntegrable f volume 0 y := hf.intervalIntegrable 0 y
 have hyx : IntervalIntegrable f volume y x := hf.intervalIntegrable y x
 have hsplit := intervalIntegral.integral_add_adjacent_intervals h0y hyx
 rw [hF y, hF x] at hsplit
 have heq : (∫ v in y..x, f v) = F x - F y := by linarith
 have h := intervalIntegral.norm_integral_le_of_norm_le_const (a := y) (b := x)
  (f := f) (C := C) (fun v hv => by
   change min y x < v ∧ v ≤ max y x at hv
   exact hbound v ⟨(le_min hy.1 hx.1).trans hv.1.le, hv.2.trans (max_le hy.2 hx.2)⟩)
 simpa only [heq, Real.norm_eq_abs] using h
lemma zdt0 (x y : ℝ)
  (hx : x ∈ Set.Icc (0 : ℝ) 1) (hy : y ∈ Set.Icc (0 : ℝ) 1) :
  |ze0 x - ze0 y| ≤ 16 * |x - y| :=
 zfb0 _ _ (by unfold zP0; fun_prop)
  zlq0 16 zlz0 x y hx hy
lemma zlB0 (z x y : ℝ) (hz : z ∈ Set.Icc (0 : ℝ) 1)
  (hx : x ∈ Set.Icc (0 : ℝ) 1) (hy : y ∈ Set.Icc (0 : ℝ) 1) :
  |zv0 z x - zv0 z y| ≤ 100 * |x - y| :=
 zfb0 _ _ (by unfold zZ0; fun_prop)
  (zlr0 z) 100 (zlA0 z · hz) x y hx hy
end Erdos964
end
section
namespace Erdos964
lemma zcI0 (R r : ℕ) (hr : 0 < r) (hrR : r < R) :
  let L := Real.log R
  let z := Real.log r / L
  let q := Real.log ((R - 1) / r : ℕ) / L
  z ∈ Set.Icc (0 : ℝ) 1 ∧ q ∈ Set.Icc (0 : ℝ) 1 ∧ |q - (1 - z)| ≤ Real.log 2 / L := by
 dsimp only
 have hL : 0 < Real.log R := Real.log_pos (by exact_mod_cast (show 1 < R by omega))
 have hb := zdm0 R r hr hrR
 have hlogr := Real.log_natCast_nonneg r
 have hlogrR : Real.log r ≤ Real.log R := Real.log_le_log
  (by exact_mod_cast hr) (by exact_mod_cast hrR.le)
 have hz : Real.log r / Real.log R ∈ Set.Icc (0 : ℝ) 1 :=
  ⟨div_nonneg hlogr hL.le, (div_le_one hL).mpr hlogrR⟩
 have hq : Real.log ((R - 1) / r : ℕ) / Real.log R ∈ Set.Icc (0 : ℝ) 1 :=
  ⟨div_nonneg hb.1 hL.le, (div_le_one hL).mpr (hb.2.1.trans hb.2.2.1)⟩
 refine ⟨hz, hq, ?_⟩
 have hid : Real.log ((R - 1) / r : ℕ) / Real.log R - (1 - Real.log r / Real.log R) =
   (Real.log ((R - 1) / r : ℕ) - (Real.log R - Real.log r)) / Real.log R := by
  field_simp
 rw [hid, abs_div, abs_of_pos hL, abs_of_nonpos (sub_nonpos.mpr hb.2.1)]
 exact div_le_div_of_nonneg_right (by linarith [hb.2.2.2]) hL.le
lemma zlC0 (R p : ℕ) (hp : 0 < p) (hpR : p < R) :
  let L := Real.log R
  let z := Real.log p / L
  let q₁ := Real.log (R - 1 : ℕ) / L
  let q₂ := Real.log ((R - 1) / p : ℕ) / L
  |ze0 q₁ + zv0 z q₂ - ze0 q₂ -
   zy0 z| ≤ 132 * (Real.log 2 / L) := by
 dsimp only
 let L := Real.log R
 let z := Real.log p / L
 let q₁ := Real.log (R - 1 : ℕ) / L
 let q₂ := Real.log ((R - 1) / p : ℕ) / L
 let e := Real.log 2 / L
 have h1 := zcI0 R 1 (by decide) (by omega)
 simp only [Nat.div_one, Nat.cast_one, Real.log_one, zero_div, sub_zero] at h1
 obtain ⟨hz, hq₂, he₂⟩ := zcI0 R p hp hpR
 have hqref : 1 - z ∈ Set.Icc (0 : ℝ) 1 := by constructor <;> linarith [hz.1, hz.2]
 have hlarge₁ : |ze0 q₁ - ze0 1| ≤ 16 * e :=
  (zdt0 q₁ 1 h1.2.1 (by norm_num)).trans
   (mul_le_mul_of_nonneg_left h1.2.2 (by norm_num))
 have hsmall : |zv0 z q₂ - zv0 z (1 - z)| ≤ 100 * e :=
  (zlB0 z q₂ (1 - z) hz hq₂ hqref).trans
   (mul_le_mul_of_nonneg_left he₂ (by norm_num))
 have hlarge₂ : |ze0 q₂ - ze0 (1 - z)| ≤ 16 * e :=
  (zdt0 q₂ (1 - z) hq₂ hqref).trans
   (mul_le_mul_of_nonneg_left he₂ (by norm_num))
 change |ze0 q₁ + zv0 z q₂ -
  ze0 q₂ -
  zy0 z| ≤ 132 * e
 rw [← zlp0 z]
 have hid : ze0 q₁ + zv0 z q₂ -
   ze0 q₂ -
   (ze0 1 + zv0 z (1 - z) -
    ze0 (1 - z)) =
   ((ze0 q₁ - ze0 1) +
    (zv0 z q₂ - zv0 z (1 - z))) -
    (ze0 q₂ - ze0 (1 - z)) := by ring
 rw [hid]
 calc
  _ ≤ |(ze0 q₁ - ze0 1) +
     (zv0 z q₂ - zv0 z (1 - z))| +
    |ze0 q₂ - ze0 (1 - z)| := abs_sub _ _
  _ ≤ (|ze0 q₁ - ze0 1| +
     |zv0 z q₂ - zv0 z (1 - z)|) +
    |ze0 q₂ - ze0 (1 - z)| :=
   add_le_add (abs_add_le _ _) le_rfl
  _ ≤ 132 * e := by linarith
lemma zlD0 (R : ℕ) (hR : 2 ≤ R) :
  |ze0 (Real.log (R - 1 : ℕ) / Real.log R) - zy0 1| ≤
   16 * (Real.log 2 / Real.log R) := by
 have hb := zcI0 R 1 (by decide) (by omega)
 simp only [Nat.div_one, Nat.cast_one, Real.log_one, zero_div, sub_zero] at hb
 have hface : ze0 1 = zy0 1 := by
  rw [zlo0, zbF0]
  norm_num [zl0]
 rw [← hface]
 exact (zdt0 _ 1 hb.2.1 (by norm_num)).trans
  (mul_le_mul_of_nonneg_left hb.2.2 (by norm_num))
end Erdos964
end
section
namespace Erdos964
noncomputable def zm0 (z : ℝ) : ℝ :=
 if z ≤ 1 then zy0 z else zy0 1
lemma zbU0 (z : ℝ) (hz : z ≤ 1) :
  zm0 z = zy0 z := if_pos hz
lemma zcJ0 (z : ℝ) (hz : 1 ≤ z) :
  zm0 z = zy0 1 := by
 by_cases h : z ≤ 1
 ·have heq : z = 1 := le_antisymm h hz
  simp only [zm0, heq, le_refl, ite_true]
 ·exact if_neg h
lemma zlE0 : zm0 1 = 41 / 60 := by
 rw [zbU0 1 le_rfl, zbF0]
 norm_num [zl0]
end Erdos964
end
section
namespace Erdos964
open BoundedGaps.Maynard
lemma zlF0 (M : ℕ) (hM : 0 < M)
  (h2M : 2 ∣ M) (h3M : 3 ∣ M) (ε : ℝ) (hε : 0 < ε) :
  ∃ C : ℝ, 0 ≤ C ∧ ∀ R p : ℕ, 2 ≤ R → 0 < p →
   |zO0 M R p -
    (zh0 M * za0 M ^ 4) * (Real.log R) ^ 4 *
     zm0 (Real.log p / Real.log R)| ≤
    1296 * za0 M ^ 2 * (Real.log R) ^ 2 * (ε * (Real.log R) ^ 2 + C) +
     132 * (zh0 M * za0 M ^ 4) * (Real.log R) ^ 4 *
      (Real.log 2 / Real.log R) := by
 obtain ⟨C, hC, hface⟩ := zly0 M hM h2M h3M ε hε
 refine ⟨C, hC, ?_⟩
 intro R p hR hp
 let δ := za0 M
 let L := Real.log R
 let Q₁ := R - 1
 let Q₂ := (R - 1) / p
 let z := Real.log p / L
 let q₁ := Real.log Q₁ / L
 let q₂ := Real.log Q₂ / L
 let E := ε * L ^ 2 + C
 let w := δ ^ 2 * L ^ 2
 let A := (zh0 M * δ ^ 2) * L ^ 2
 let H := ze0 q₁ + zv0 z q₂ - ze0 q₂
 let e := Real.log 2 / L
 have hL : 0 < L := Real.log_pos (by exact_mod_cast (show 1 < R by omega))
 have hE : 0 ≤ E := by dsimp only [E]; positivity
 have hw : 0 ≤ w := by dsimp only [w]; positivity
 have hS : 0 ≤ zh0 M :=
  zero_le_one.trans (zdl0 M h2M h3M)
 have hA : 0 ≤ A := by dsimp only [A]; positivity
 have he : 0 ≤ e := by dsimp only [e]; positivity
 have hQ₁ : 1 ≤ Q₁ := by dsimp only [Q₁]; omega
 have hQ₁R : Q₁ ≤ R := Nat.sub_le R 1
 have hQ₂R : Q₂ ≤ R := (Nat.div_le_self _ _).trans hQ₁R
 have hlarge₁ : |zA0 M R Q₁ - A * ze0 q₁| ≤ 392 * E :=
  (hface R Q₁ hL hQ₁ hQ₁R).1
 have hother :
   (|zI0 M R Q₂ z - A * zv0 z q₂| ≤ 512 * E) ∧
   (|zA0 M R Q₂ - A * ze0 q₂| ≤ 392 * E) ∧
   |H - zm0 z| ≤ 132 * e := by
  by_cases hpR : p < R
  ·have hQ₂ : 1 ≤ Q₂ := Nat.div_pos (by omega) hp
   have hz := (zcI0 R p hp hpR).1
   refine ⟨(hface R Q₂ hL hQ₂ hQ₂R).2 z hz, (hface R Q₂ hL hQ₂ hQ₂R).1, ?_⟩
   rw [zbU0 z hz.2]
   exact zlC0 R p hp hpR
  ·have hRp : R ≤ p := Nat.le_of_not_gt hpR
   have hQ₂ : Q₂ = 0 := Nat.div_eq_of_lt (by omega)
   have hq₂ : q₂ = 0 := by simp only [q₂, hQ₂, Nat.cast_zero, Real.log_zero, zero_div]
   have hsmall0 : zI0 M R Q₂ z = 0 := by
    simp only [hQ₂, zI0, zeZ0, mul_zero, add_zero]
   have hlarge0 : zA0 M R Q₂ = 0 := by
    simp only [hQ₂, zA0, zeZ0, mul_zero, sub_zero, add_zero]
   have hsp0 : zv0 z q₂ = 0 := by simp [hq₂, zv0]
   have hlp0 : ze0 q₂ = 0 := by simp [hq₂, ze0]
   refine ⟨?_, ?_, ?_⟩
   ·rw [hsmall0, hsp0, mul_zero, sub_self, abs_zero]
    positivity
   ·rw [hlarge0, hlp0, mul_zero, sub_self, abs_zero]
    positivity
   ·have hz1 : 1 ≤ z := (le_div_iff₀ hL).mpr (by
     simpa only [one_mul] using Real.log_le_log
      (show (0 : ℝ) < R by exact_mod_cast (show 0 < R by omega))
      (show (R : ℝ) ≤ p by exact_mod_cast hRp))
    dsimp only [H]
    rw [hsp0, hlp0, add_zero, sub_zero, zcJ0 z hz1]
    exact (zlD0 R hR).trans (by nlinarith [he])
 have hinner :
   |(zA0 M R Q₁ + zI0 M R Q₂ z - zA0 M R Q₂) -
    A * H| ≤ 1296 * E := by
  have hid :
    (zA0 M R Q₁ + zI0 M R Q₂ z -
     zA0 M R Q₂) -
     A * H =
    ((zA0 M R Q₁ - A * ze0 q₁) +
     (zI0 M R Q₂ z - A * zv0 z q₂)) -
     (zA0 M R Q₂ - A * ze0 q₂) := by dsimp only [H]; ring
  rw [hid]
  calc
   _ ≤ |(zA0 M R Q₁ - A * ze0 q₁) +
      (zI0 M R Q₂ z - A * zv0 z q₂)| +
     |zA0 M R Q₂ - A * ze0 q₂| := abs_sub _ _
   _ ≤ (|zA0 M R Q₁ - A * ze0 q₁| +
      |zI0 M R Q₂ z - A * zv0 z q₂|) +
     |zA0 M R Q₂ - A * ze0 q₂| :=
    add_le_add (abs_add_le _ _) le_rfl
   _ ≤ 1296 * E := by linarith [hother.1, hother.2.1]
 have hpoly : |zO0 M R p - w * A * H| ≤ w * (1296 * E) := by
  rw [zln0 M R p (by omega) hp]
  change |w * (zA0 M R Q₁ + zI0 M R Q₂ z -
   zA0 M R Q₂) - w * A * H| ≤ _
  rw [mul_assoc w A H, ← mul_sub, abs_mul, abs_of_nonneg hw]
  exact mul_le_mul_of_nonneg_left hinner hw
 have hmain : |w * A * H - w * A * zm0 z| ≤ w * A * (132 * e) := by
  rw [← mul_sub, abs_mul, abs_of_nonneg (mul_nonneg hw hA)]
  exact mul_le_mul_of_nonneg_left hother.2.2 (mul_nonneg hw hA)
 have h := (abs_sub_le (zO0 M R p) (w * A * H)
  (w * A * zm0 z)).trans (add_le_add hpoly hmain)
 have hfactor : w * A = (zh0 M * δ ^ 4) * L ^ 4 := by
  dsimp only [w, A]
  ring
 rw [hfactor] at h
 calc
  _ ≤ w * (1296 * E) + (zh0 M * δ ^ 4) * L ^ 4 * (132 * e) := h
  _ = _ := by dsimp only [w, E, e, L, δ]; ring
end Erdos964
end
section
namespace Erdos964
open BoundedGaps.Maynard Filter
open scoped Topology
lemma zlG0 (M : ℕ) (hM : 0 < M)
  (h2M : 2 ∣ M) (h3M : 3 ∣ M) (ε : ℝ) (hε : 0 < ε) :
  ∃ R₀ : ℕ, 2 ≤ R₀ ∧ ∀ R p : ℕ, R₀ ≤ R → 0 < p →
   |zO0 M R p / (Real.log R) ^ 4 -
    (zh0 M * za0 M ^ 4) *
     zm0 (Real.log p / Real.log R)| < ε := by
 let a := 1296 * za0 M ^ 2
 let A := zh0 M * za0 M ^ 4
 let η := ε / (2 * (a + 1))
 have ha : 0 ≤ a := by dsimp only [a]; positivity
 have hη : 0 < η := by dsimp only [η]; positivity
 have haη : a * η < ε / 2 := by
  dsimp only [η]
  apply (lt_div_iff₀ (by norm_num : (0 : ℝ) < 2)).mpr
  have hid : a * (ε / (2 * (a + 1))) * 2 = ε * (a / (a + 1)) := by
   field_simp
  rw [hid]
  exact (mul_lt_mul_of_pos_left ((div_lt_one (by positivity)).mpr (by linarith)) hε).trans_eq
   (mul_one ε)
 obtain ⟨C, hC, herror⟩ := zlF0 M hM h2M h3M η hη
 have hlog : Tendsto (fun R : ℕ => Real.log R) atTop atTop :=
  Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
 have htail : Tendsto (fun R : ℕ => a * C / (Real.log R) ^ 2 +
   (132 * A * Real.log 2) / Real.log R) atTop (𝓝 0) := by
  have h₁ := ((tendsto_pow_atTop (by decide : (2 : ℕ) ≠ 0)).comp hlog).const_div_atTop (a * C)
  have h₂ := hlog.const_div_atTop (132 * A * Real.log 2)
  simpa only [add_zero, Function.comp_apply] using h₁.add h₂
 obtain ⟨R₁, hR₁⟩ := eventually_atTop.mp ((tendsto_order.mp htail).2 (ε / 2) (by linarith))
 refine ⟨max R₁ 2, le_max_right _ _, ?_⟩
 intro R p hR hp
 have hRtwo : 2 ≤ R := (le_max_right R₁ 2).trans hR
 have hL : 0 < Real.log R := Real.log_pos (by exact_mod_cast (show 1 < R by omega))
 have hbound : |zO0 M R p / (Real.log R) ^ 4 -
   A * zm0 (Real.log p / Real.log R)| ≤
   a * η + a * C / (Real.log R) ^ 2 + (132 * A * Real.log 2) / Real.log R := by
  have hid : zO0 M R p / (Real.log R) ^ 4 -
    A * zm0 (Real.log p / Real.log R) =
    (zO0 M R p - A * (Real.log R) ^ 4 *
     zm0 (Real.log p / Real.log R)) / (Real.log R) ^ 4 := by field_simp
  rw [hid, abs_div, abs_of_pos (pow_pos hL 4)]
  calc
   _ ≤ (1296 * za0 M ^ 2 * (Real.log R) ^ 2 *
     (η * (Real.log R) ^ 2 + C) + 132 * A * (Real.log R) ^ 4 *
      (Real.log 2 / Real.log R)) / (Real.log R) ^ 4 :=
    div_le_div_of_nonneg_right (herror R p hRtwo hp) (by positivity)
   _ = _ := by dsimp only [a]; field_simp
 have hsmall := hR₁ R ((le_max_left R₁ 2).trans hR)
 change _ < ε
 linarith
end Erdos964
end
section
namespace Erdos964
open BoundedGaps.Maynard Filter
open scoped Topology
lemma zlH0 (M : ℕ) (hM : 0 < M)
  (h2M : 2 ∣ M) (h3M : 3 ∣ M) (ε : ℝ) (hε : 0 < ε) :
  ∃ R₀ P₀ : ℕ, 2 ≤ R₀ ∧ 2 ≤ P₀ ∧ ∀ R p : ℕ,
   R₀ ≤ R → P₀ ≤ p → p.Prime → p.Coprime M →
   |zV0 M R p / (Real.log R) ^ 4 -
    (zh0 M * za0 M ^ 4) *
     zm0 (Real.log p / Real.log R)| < ε := by
 have hthird : 0 < ε / 3 := by positivity
 obtain ⟨R₂, hR₂, hpoly⟩ :=
  zlG0 M hM h2M h3M (ε / 3) hthird
 obtain ⟨K, C, D, hK, hC, hD, herror⟩ :=
  zlg0 M hM h2M h3M
 have htail := (tendsto_order.mp (zlf0 M K C D)).2
  (ε / 3) hthird
 have hlog : Tendsto (fun R : ℕ => Real.log R) atTop atTop :=
  Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
 obtain ⟨R₁, hR₁⟩ := eventually_atTop.mp
  (htail.and (hlog.eventually (eventually_ge_atTop 2)))
 have hprime : Tendsto (fun p : ℕ =>
   (2048 * D * za0 M ^ 2) / p) atTop (𝓝 0) :=
  tendsto_natCast_atTop_atTop.const_div_atTop _
 obtain ⟨P₁, hP₁⟩ := eventually_atTop.mp ((tendsto_order.mp hprime).2 (ε / 3) hthird)
 refine ⟨max R₁ R₂, max P₁ 2, hR₂.trans (le_max_right _ _), le_max_right _ _, ?_⟩
 intro R p hR hp hpp hpM
 have hR₁' := hR₁ R ((le_max_left R₁ R₂).trans hR)
 have hP₁' := hP₁ p ((le_max_left P₁ 2).trans hp)
 have he := herror R p hR₁'.2 hpp hpM
 have hf := hpoly R p ((le_max_right R₁ R₂).trans hR) hpp.pos
 have htriangle := abs_sub_le
  (zV0 M R p / (Real.log R) ^ 4)
  (zO0 M R p / (Real.log R) ^ 4)
  ((zh0 M * za0 M ^ 4) *
   zm0 (Real.log p / Real.log R))
 linarith
lemma zlI0 (M : ℕ) (hM : 0 < M)
  (h2M : 2 ∣ M) (h3M : 3 ∣ M) (ε : ℝ) (hε : 0 < ε) :
  ∃ R₀ P₀ : ℕ, 2 ≤ R₀ ∧ 2 ≤ P₀ ∧ ∀ (R x z : ℕ) (P Q : Finset ℕ),
   R₀ ≤ R → (∀ p ∈ P, P₀ ≤ p ∧ p.Prime ∧ p.Coprime M) →
   |zbH0 M R P Q x z / (Real.log R) ^ 4 -
    (zh0 M * za0 M ^ 4) *
     ∑ p ∈ P, (primeSlice Q p x z).card *
      zm0 (Real.log p / Real.log R)| ≤
    ε * ∑ p ∈ P, ((primeSlice Q p x z).card : ℝ) := by
 obtain ⟨R₀, P₀, hR₀, hP₀, herror⟩ :=
  zlH0 M hM h2M h3M ε hε
 refine ⟨R₀, P₀, hR₀, hP₀, ?_⟩
 intro R x z P Q hR hP
 let A := zh0 M * za0 M ^ 4
 have hid : zbH0 M R P Q x z / (Real.log R) ^ 4 -
   A * (∑ p ∈ P, (primeSlice Q p x z).card *
    zm0 (Real.log p / Real.log R)) =
   ∑ p ∈ P, (primeSlice Q p x z).card *
    (zV0 M R p / (Real.log R) ^ 4 -
     A * zm0 (Real.log p / Real.log R)) := by
  simp only [zbH0, Finset.sum_div, Finset.mul_sum, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro p hp
  ring
 rw [hid]
 calc
  _ ≤ ∑ p ∈ P, |(primeSlice Q p x z).card *
    (zV0 M R p / (Real.log R) ^ 4 -
     A * zm0 (Real.log p / Real.log R))| := Finset.abs_sum_le_sum_abs _ _
  _ ≤ ∑ p ∈ P, (primeSlice Q p x z).card * ε := by
   apply Finset.sum_le_sum
   intro p hp
   rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg _)]
   exact mul_le_mul_of_nonneg_left
    (herror R p hR (hP p hp).1 (hP p hp).2.1 (hP p hp).2.2).le (Nat.cast_nonneg _)
  _ = _ := by rw [← Finset.sum_mul, mul_comm]
end Erdos964
end
section
namespace Erdos964
open BoundedGaps.Maynard MeasureTheory
noncomputable def zcK0 (a b : ℝ) (B f : ℝ → ℝ) : ℝ :=
 f b * B b - f a * B a - ∫ t in Set.Ioc a b, deriv f t * B t
lemma zlJ0 (a b : ℝ) (ha : 0 ≤ a)
  (hab : a ≤ b) (c : ℕ → ℝ) (B f : ℝ → ℝ) (E V : ℝ) (hE : 0 ≤ E)
  (hfdiff : ∀ t ∈ Set.Icc a b, DifferentiableAt ℝ f t)
  (hfint : IntegrableOn (deriv f) (Set.Icc a b))
  (hfnorm : IntegrableOn (fun t => |deriv f t|) (Set.Ioc a b))
  (hmainint : IntegrableOn (fun t => deriv f t * B t) (Set.Ioc a b))
  (happrox : ∀ t ∈ Set.Icc a b, |abelCumulative c t - B t| ≤ E)
  (hvariation : (∫ t in Set.Ioc a b, |deriv f t|) ≤ V) :
  |(∑ n ∈ Finset.Ioc ⌊a⌋₊ ⌊b⌋₊, f n * c n) - zcK0 a b B f| ≤
   E * (|f a| + |f b| + V) := by
 let A := abelCumulative c
 have hactualint : IntegrableOn (fun t => deriv f t * A t) (Set.Ioc a b) :=
  (integrableOn_mul_sum_Icc (m := 0) c ha hfint).mono_set Set.Ioc_subset_Icc_self
 have herrorint : IntegrableOn (fun t => deriv f t * (A t - B t)) (Set.Ioc a b) := by
  have h := hactualint.sub hmainint
  convert h using 1
  funext t
  simp only [Pi.sub_apply]
  ring
 have hintegral : |∫ t in Set.Ioc a b, deriv f t * (A t - B t)| ≤ E * V := by
  calc
   _ ≤ ∫ t in Set.Ioc a b, |deriv f t * (A t - B t)| := abs_integral_le_integral_abs
   _ ≤ ∫ t in Set.Ioc a b, |deriv f t| * E := by
    apply integral_mono_ae herrorint.norm (hfnorm.mul_const E)
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    simp only [Real.norm_eq_abs, abs_mul]
    exact mul_le_mul_of_nonneg_left (happrox t ⟨ht.1.le, ht.2⟩) (abs_nonneg _)
   _ = E * (∫ t in Set.Ioc a b, |deriv f t|) := by rw [integral_mul_const]; ring
   _ ≤ E * V := mul_le_mul_of_nonneg_left hvariation hE
 have hint : (∫ t in Set.Ioc a b, deriv f t * (A t - B t)) =
   (∫ t in Set.Ioc a b, deriv f t * A t) -
    ∫ t in Set.Ioc a b, deriv f t * B t := by
  calc
   _ = ∫ t in Set.Ioc a b, (deriv f t * A t - deriv f t * B t) := by
    apply integral_congr_ae
    filter_upwards [] with t
    ring
   _ = _ := integral_sub hactualint hmainint
 rw [sum_mul_eq_sub_sub_integral_mul c ha hab hfdiff hfint]
 change |(f b * A b - f a * A a - ∫ t in Set.Ioc a b, deriv f t * A t) -
  (f b * B b - f a * B a - ∫ t in Set.Ioc a b, deriv f t * B t)| ≤ _
 have hid : (f b * A b - f a * A a - ∫ t in Set.Ioc a b, deriv f t * A t) -
   (f b * B b - f a * B a - ∫ t in Set.Ioc a b, deriv f t * B t) =
   (f b * (A b - B b) - f a * (A a - B a)) -
    ∫ t in Set.Ioc a b, deriv f t * (A t - B t) := by rw [hint]; ring
 rw [hid]
 calc
  _ ≤ |f b * (A b - B b) - f a * (A a - B a)| +
    |∫ t in Set.Ioc a b, deriv f t * (A t - B t)| := abs_sub _ _
  _ ≤ (|f b * (A b - B b)| + |f a * (A a - B a)|) + E * V :=
   add_le_add (abs_sub _ _) hintegral
  _ ≤ (|f b| * E + |f a| * E) + E * V := by
   simp only [abs_mul]
   exact add_le_add (add_le_add
    (mul_le_mul_of_nonneg_left (happrox b ⟨hab, le_rfl⟩) (abs_nonneg _))
    (mul_le_mul_of_nonneg_left (happrox a ⟨le_rfl, hab⟩) (abs_nonneg _))) le_rfl
  _ = _ := by ring
lemma zlK0 (a b : ℝ) (hab : a ≤ b) (B f : ℝ → ℝ)
  (hfderiv : ∀ t ∈ Set.Icc a b, HasDerivAt f (deriv f t) t)
  (hBderiv : ∀ t ∈ Set.Icc a b, HasDerivAt B (deriv B t) t)
  (hfint : IntervalIntegrable (deriv f) volume a b)
  (hBint : IntervalIntegrable (deriv B) volume a b) :
  zcK0 a b B f = ∫ t in a..b, f t * deriv B t := by
 have hfU : ∀ t ∈ Set.uIcc a b, HasDerivAt f (deriv f t) t := by
  simpa only [Set.uIcc_of_le hab] using hfderiv
 have hBU : ∀ t ∈ Set.uIcc a b, HasDerivAt B (deriv B t) t := by
  simpa only [Set.uIcc_of_le hab] using hBderiv
 have hfcont : ContinuousOn f (Set.uIcc a b) :=
  fun t ht => (hfU t ht).continuousAt.continuousWithinAt
 have hBcont : ContinuousOn B (Set.uIcc a b) :=
  fun t ht => (hBU t ht).continuousAt.continuousWithinAt
 have hparts := intervalIntegral.integral_deriv_mul_eq_sub hfU hBU hfint hBint
 rw [intervalIntegral.integral_add
  (hfint.mul_continuousOn hBcont) (hBint.continuousOn_mul hfcont)] at hparts
 unfold zcK0
 rw [← intervalIntegral.integral_of_le hab]
 linarith
end Erdos964
end
section
namespace Erdos964
open BoundedGaps.Maynard MeasureTheory
lemma zlL0 (x y : ℝ) (hx : 0 < x) (hxy : x ≤ y) (f : ℝ → ℝ)
  (hf : ∀ t ∈ Set.Icc x y, DifferentiableAt ℝ f t)
  (hf' : ContinuousOn (deriv f) (Set.Icc x y)) :
  zcK0 x y Real.log f = ∫ t in x..y, f t / t := by
 have hlog' : ContinuousOn (deriv Real.log) (Set.Icc x y) := by
  rw [Real.deriv_log']
  exact continuousOn_id.inv₀ (fun t ht => (hx.trans_le ht.1).ne')
 have hlogderiv : ∀ t ∈ Set.Icc x y, HasDerivAt Real.log (deriv Real.log t) t := by
  intro t ht
  simpa only [Real.deriv_log] using Real.hasDerivAt_log (hx.trans_le ht.1).ne'
 have hmain := zlK0 x y hxy Real.log f
  (fun t ht => (hf t ht).hasDerivAt)
  hlogderiv
  ((intervalIntegrable_iff_integrableOn_Icc_of_le hxy).mpr hf'.integrableOn_Icc)
  ((intervalIntegrable_iff_integrableOn_Icc_of_le hxy).mpr hlog'.integrableOn_Icc)
 simpa only [Real.deriv_log, div_eq_mul_inv] using hmain
lemma zlM0 (x y : ℝ) (f : ℝ → ℝ) :
  (∑ n ∈ Finset.Ioc ⌊x⌋₊ ⌊y⌋₊, f n * zbQ0 n) =
   ∑ p ∈ (Finset.Ioc ⌊x⌋₊ ⌊y⌋₊).filter Nat.Prime,
    f p * (Real.log p / (p : ℝ)) := by
 classical
 simp only [zbQ0, mul_ite, mul_zero, Finset.sum_filter]
lemma zlN0 :
  ∃ E : ℝ, 0 ≤ E ∧ ∀ (x y : ℝ) (f : ℝ → ℝ), 1 ≤ x → x ≤ y →
   (∀ t ∈ Set.Icc x y, DifferentiableAt ℝ f t) →
   ContinuousOn (deriv f) (Set.Icc x y) →
   |(∑ p ∈ (Finset.Ioc ⌊x⌋₊ ⌊y⌋₊).filter Nat.Prime,
     f p * (Real.log p / (p : ℝ))) - (∫ t in x..y, f t / t)| ≤
    E * (|f x| + |f y| + ∫ t in x..y, |deriv f t|) := by
 obtain ⟨E, hE, herror⟩ := zhw0
 refine ⟨E, hE, ?_⟩
 intro x y f hx hxy hf hf'
 have hx0 : 0 < x := lt_of_lt_of_le zero_lt_one hx
 have hlog : ContinuousOn Real.log (Set.Icc x y) :=
  Real.continuousOn_log.mono (fun t ht => (hx0.trans_le ht.1).ne')
 have h := zlJ0 x y hx0.le hxy
  zbQ0 Real.log f E (∫ t in x..y, |deriv f t|) hE hf
  hf'.integrableOn_Icc (hf'.abs.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self)
  ((hf'.mul hlog).integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self)
  (fun t ht => herror t (hx.trans ht.1))
  (by rw [intervalIntegral.integral_of_le hxy])
 rw [zlM0, zlL0 x y hx0 hxy f hf hf'] at h
 exact h
end Erdos964
end
section
namespace Erdos964
open MeasureTheory
lemma logScale_mem (L x y t : ℝ) (hL : 0 < L) (hx : 0 < x)
  (ht : t ∈ Set.Icc x y) :
  Real.log t / L ∈ Set.Icc (Real.log x / L) (Real.log y / L) := by
 exact ⟨div_le_div_of_nonneg_right (Real.log_le_log hx ht.1) hL.le,
  div_le_div_of_nonneg_right (Real.log_le_log (hx.trans_le ht.1) ht.2) hL.le⟩
lemma zfc0 (L t : ℝ) (ht : t ≠ 0) :
  HasDerivAt (fun u => Real.log u / L) (1 / (L * t)) t := by
 exact ((Real.hasDerivAt_log ht).div_const L).congr_deriv (by
  simp only [div_eq_mul_inv, mul_inv_rev, one_mul])
lemma zfd0 (L x y : ℝ) (hL : 0 < L) (hx : 0 < x) (hxy : x ≤ y)
  (g : ℝ → ℝ) (hg : ContinuousOn g (Set.Icc (Real.log x / L) (Real.log y / L))) :
  (∫ t in x..y, g (Real.log t / L) / (L * t)) =
   ∫ u in (Real.log x / L)..(Real.log y / L), g u := by
 have hderiv : ∀ t ∈ Set.uIcc x y,
   HasDerivAt (fun u => Real.log u / L) (1 / (L * t)) t := by
  intro t ht
  rw [Set.uIcc_of_le hxy] at ht
  exact zfc0 L t (hx.trans_le ht.1).ne'
 have hcont : ContinuousOn (fun t => 1 / (L * t)) (Set.uIcc x y) := by
  apply continuousOn_const.div (continuousOn_const.mul continuousOn_id)
  intro t ht
  rw [Set.uIcc_of_le hxy] at ht
  exact mul_ne_zero hL.ne' (hx.trans_le ht.1).ne'
 have hgimage : ContinuousOn g ((fun t => Real.log t / L) '' Set.uIcc x y) := by
  apply hg.mono
  rintro z ⟨t, ht, rfl⟩
  exact logScale_mem L x y t hL hx (by simpa only [Set.uIcc_of_le hxy] using ht)
 have h := intervalIntegral.integral_comp_mul_deriv' hderiv hcont hgimage
 simpa only [Function.comp_apply, mul_one_div] using h
noncomputable def logScaleTest (L : ℝ) (g : ℝ → ℝ) (t : ℝ) : ℝ :=
 g (Real.log t / L) / L
lemma zdu0 (L t : ℝ) (ht : t ≠ 0)
  (g : ℝ → ℝ) (hg : DifferentiableAt ℝ g (Real.log t / L)) :
  HasDerivAt (logScaleTest L g) (deriv g (Real.log t / L) / (L ^ 2 * t)) t := by
 have h := ((hg.hasDerivAt.comp t (zfc0 L t ht)).div_const L).congr_deriv
  (show deriv g (Real.log t / L) * (1 / (L * t)) / L =
    deriv g (Real.log t / L) / (L ^ 2 * t) by
   simp only [div_eq_mul_inv, mul_inv_rev]
   ring)
 exact h
lemma zlO0 (L x y : ℝ) (hL : 0 < L) (hx : 0 < x)
  (g : ℝ → ℝ)
  (hg : ∀ z ∈ Set.Icc (Real.log x / L) (Real.log y / L), DifferentiableAt ℝ g z)
  (hg' : ContinuousOn (deriv g) (Set.Icc (Real.log x / L) (Real.log y / L))) :
  ContinuousOn (deriv (logScaleTest L g)) (Set.Icc x y) := by
 have hmap : ContinuousOn (fun t => Real.log t / L) (Set.Icc x y) :=
  (Real.continuousOn_log.mono (fun t ht => (hx.trans_le ht.1).ne')).div_const L
 have hcomp := hg'.comp hmap (fun t ht => logScale_mem L x y t hL hx ht)
 have hd : ContinuousOn (fun t => deriv g (Real.log t / L) / (L ^ 2 * t))
   (Set.Icc x y) := hcomp.div (continuousOn_const.mul continuousOn_id)
    (fun t ht => mul_ne_zero (pow_ne_zero _ hL.ne') (hx.trans_le ht.1).ne')
 apply hd.congr
 intro t ht
 exact (zdu0 L t (hx.trans_le ht.1).ne' g
  (hg _ (logScale_mem L x y t hL hx ht))).deriv
lemma zlP0 (L x y : ℝ) (hL : 0 < L) (hx : 0 < x)
  (hxy : x ≤ y) (g : ℝ → ℝ)
  (hg : ∀ z ∈ Set.Icc (Real.log x / L) (Real.log y / L), DifferentiableAt ℝ g z)
  (hg' : ContinuousOn (deriv g) (Set.Icc (Real.log x / L) (Real.log y / L))) :
  (∫ t in x..y, |deriv (logScaleTest L g) t|) =
   (∫ z in (Real.log x / L)..(Real.log y / L), |deriv g z|) / L := by
 calc
  _ = ∫ t in x..y, |deriv g (Real.log t / L)| / (L * t) / L := by
   apply intervalIntegral.integral_congr
   intro t ht
   rw [Set.uIcc_of_le hxy] at ht
   have htpos := hx.trans_le ht.1
   dsimp only
   rw [(zdu0 L t htpos.ne' g
    (hg _ (logScale_mem L x y t hL hx ht))).deriv,
    abs_div, abs_of_pos (mul_pos (pow_pos hL 2) htpos)]
   ring
  _ = (∫ t in x..y, |deriv g (Real.log t / L)| / (L * t)) / L :=
   intervalIntegral.integral_div _ _
  _ = _ := by rw [zfd0 L x y hL hx hxy (fun z => |deriv g z|) hg'.abs]
end Erdos964
end
section
namespace Erdos964
open MeasureTheory
noncomputable def zJ0 (L x y : ℝ) (g : ℝ → ℝ) : ℝ :=
 ∑ p ∈ (Finset.Ioc ⌊x⌋₊ ⌊y⌋₊).filter Nat.Prime,
  (Real.log p / (p : ℝ)) * g (Real.log p / L) / L
lemma zlQ0 :
  ∃ E : ℝ, 0 ≤ E ∧ ∀ (L x y : ℝ) (g : ℝ → ℝ), 0 < L → 1 ≤ x → x ≤ y →
   (∀ z ∈ Set.Icc (Real.log x / L) (Real.log y / L), DifferentiableAt ℝ g z) →
   ContinuousOn (deriv g) (Set.Icc (Real.log x / L) (Real.log y / L)) →
   |zJ0 L x y g -
    (∫ z in (Real.log x / L)..(Real.log y / L), g z)| ≤
    (E / L) * (|g (Real.log x / L)| + |g (Real.log y / L)| +
     ∫ z in (Real.log x / L)..(Real.log y / L), |deriv g z|) := by
 obtain ⟨E, hE, herror⟩ := zlN0
 refine ⟨E, hE, ?_⟩
 intro L x y g hL hx hxy hg hg'
 have hx0 : 0 < x := lt_of_lt_of_le zero_lt_one hx
 have hf : ∀ t ∈ Set.Icc x y, DifferentiableAt ℝ (logScaleTest L g) t := by
  intro t ht
  exact (zdu0 L t (hx0.trans_le ht.1).ne' g
   (hg _ (logScale_mem L x y t hL hx0 ht))).differentiableAt
 have hf' := zlO0 L x y hL hx0 g hg hg'
 have h := herror x y (logScaleTest L g) hx hxy hf hf'
 have hsum : (∑ p ∈ (Finset.Ioc ⌊x⌋₊ ⌊y⌋₊).filter Nat.Prime,
   logScaleTest L g p * (Real.log p / (p : ℝ))) = zJ0 L x y g := by
  unfold zJ0
  apply Finset.sum_congr rfl
  intro p hp
  dsimp only [logScaleTest]
  ring
 have hmain : (∫ t in x..y, logScaleTest L g t / t) =
   ∫ z in (Real.log x / L)..(Real.log y / L), g z := by
  calc
   _ = ∫ t in x..y, g (Real.log t / L) / (L * t) := by
    apply intervalIntegral.integral_congr
    intro t ht
    dsimp only [logScaleTest]
    ring
   _ = _ := zfd0 L x y hL hx0 hxy g
    (fun z hz => (hg z hz).continuousAt.continuousWithinAt)
 rw [hsum, hmain, zlP0 L x y hL hx0 hxy g hg hg'] at h
 simp only [logScaleTest, abs_div, abs_of_pos hL] at h
 calc
  _ ≤ E * (|g (Real.log x / L)| / L + |g (Real.log y / L)| / L +
    (∫ z in (Real.log x / L)..(Real.log y / L), |deriv g z|) / L) := h
  _ = _ := by ring
end Erdos964
end
section
namespace Erdos964
open Filter MeasureTheory
open scoped Topology
lemma zdv0 (g : ℝ → ℝ) (a b s t : ℝ)
  (hg : ContinuousOn g (Set.Icc a b)) (hs : s ∈ Set.Icc a b) (ht : t ∈ Set.Icc a b) :
  IntervalIntegrable g volume s t := by
 apply ContinuousOn.intervalIntegrable
 apply hg.mono
 intro x hx
 exact ⟨(le_min hs.1 ht.1).trans hx.1, hx.2.trans (max_le hs.2 ht.2)⟩
lemma zfe0 (g : ℝ → ℝ) (a b s t : ℝ)
  (hg : ContinuousOn g (Set.Icc a b)) (hs : s ∈ Set.Icc a b) (ht : t ∈ Set.Icc a b) :
  (∫ x in s..t, g x) = (∫ x in a..t, g x) - ∫ x in a..s, g x := by
 have ha : a ∈ Set.Icc a b := ⟨le_rfl, hs.1.trans hs.2⟩
 have h := intervalIntegral.integral_add_adjacent_intervals
  (zdv0 g a b a s hg ha hs)
  (zdv0 g a b s t hg hs ht)
 linarith
lemma zlR0 {ι : Type*} {l : Filter ι}
  (g : ℝ → ℝ) (a b u₀ v₀ : ℝ) (u v : ι → ℝ)
  (hg : ContinuousOn g (Set.Icc a b))
  (hu₀ : u₀ ∈ Set.Icc a b) (hv₀ : v₀ ∈ Set.Icc a b)
  (hu : Tendsto u l (𝓝 u₀)) (hv : Tendsto v l (𝓝 v₀))
  (huI : ∀ᶠ i in l, u i ∈ Set.Icc a b) (hvI : ∀ᶠ i in l, v i ∈ Set.Icc a b) :
  Tendsto (fun i => ∫ x in u i..v i, g x) l (𝓝 (∫ x in u₀..v₀, g x)) := by
 have hab : a ≤ b := hu₀.1.trans hu₀.2
 have hprimitive : ContinuousOn (fun t => ∫ x in a..t, g x) (Set.Icc a b) := by
  have h := intervalIntegral.continuousOn_primitive_interval
   (show IntegrableOn g (Set.uIcc a b) volume by
    simpa only [Set.uIcc_of_le hab] using hg.integrableOn_Icc)
  simpa only [Set.uIcc_of_le hab] using h
 have huwithin : Tendsto u l (𝓝[Set.Icc a b] u₀) := tendsto_nhdsWithin_iff.mpr ⟨hu, huI⟩
 have hvwithin : Tendsto v l (𝓝[Set.Icc a b] v₀) := tendsto_nhdsWithin_iff.mpr ⟨hv, hvI⟩
 have h := ((hprimitive v₀ hv₀).tendsto.comp hvwithin).sub
  ((hprimitive u₀ hu₀).tendsto.comp huwithin)
 rw [← zfe0 g a b u₀ v₀ hg hu₀ hv₀] at h
 apply h.congr'
 filter_upwards [huI, hvI] with i hui hvi
 exact (zfe0 g a b (u i) (v i) hg hui hvi).symm
end Erdos964
end
section
namespace Erdos964
open Filter MeasureTheory
open scoped Topology
lemma zlS0 (a b : ℝ) (hab : a ≤ b) (g : ℝ → ℝ)
  (hg : ∀ z ∈ Set.Icc a b, DifferentiableAt ℝ g z)
  (hg' : ContinuousOn (deriv g) (Set.Icc a b)) :
  ∃ C : ℝ, 0 ≤ C ∧ ∀ L x y : ℝ, 0 < L → 1 ≤ x → x ≤ y →
   Real.log x / L ∈ Set.Icc a b → Real.log y / L ∈ Set.Icc a b →
   |zJ0 L x y g -
    (∫ z in (Real.log x / L)..(Real.log y / L), g z)| ≤ C / L := by
 obtain ⟨E, hE, herror⟩ := zlQ0
 have hgcont : ContinuousOn g (Set.Icc a b) :=
  fun z hz => (hg z hz).continuousAt.continuousWithinAt
 obtain ⟨G, hG⟩ := isCompact_Icc.exists_bound_of_continuousOn hgcont
 obtain ⟨D, hD⟩ := isCompact_Icc.exists_bound_of_continuousOn hg'
 let C := E * (2 * |G| + |D| * (b - a))
 refine ⟨C, by dsimp only [C]; positivity, ?_⟩
 intro L x y hL hx hxy hqx hqy
 have hqxy : Real.log x / L ≤ Real.log y / L :=
  div_le_div_of_nonneg_right (Real.log_le_log (by linarith) hxy) hL.le
 have hsub : Set.Icc (Real.log x / L) (Real.log y / L) ⊆ Set.Icc a b :=
  Set.Icc_subset_Icc hqx.1 hqy.2
 have hgsmall := fun z hz => hg z (hsub hz)
 have hg'small := hg'.mono hsub
 have hnormint := zdv0
  (fun z => |deriv g z|) a b _ _ hg'.abs hqx hqy
 have hint : (∫ z in (Real.log x / L)..(Real.log y / L), |deriv g z|) ≤
   |D| * (b - a) := by
  calc
   _ ≤ ∫ _ in (Real.log x / L)..(Real.log y / L), |D| := by
    apply intervalIntegral.integral_mono_on hqxy hnormint (by
     apply Continuous.intervalIntegrable
     exact continuous_const)
    intro z hz
    exact (show |deriv g z| ≤ D by simpa only [Real.norm_eq_abs] using hD z (hsub hz)).trans
     (le_abs_self D)
   _ = |D| * (Real.log y / L - Real.log x / L) := by
    rw [intervalIntegral.integral_const]
    simp only [smul_eq_mul]
    ring
   _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith [hqx.1, hqy.2]) (abs_nonneg _)
 have hxg : |g (Real.log x / L)| ≤ |G| := by
  exact (show |g (Real.log x / L)| ≤ G by
   simpa only [Real.norm_eq_abs] using hG _ hqx).trans (le_abs_self G)
 have hyg : |g (Real.log y / L)| ≤ |G| := by
  exact (show |g (Real.log y / L)| ≤ G by
   simpa only [Real.norm_eq_abs] using hG _ hqy).trans (le_abs_self G)
 calc
  _ ≤ (E / L) * (|g (Real.log x / L)| + |g (Real.log y / L)| +
    ∫ z in (Real.log x / L)..(Real.log y / L), |deriv g z|) :=
   herror L x y g hL hx hxy hgsmall hg'small
  _ ≤ (E / L) * (2 * |G| + |D| * (b - a)) :=
   mul_le_mul_of_nonneg_left (by linarith) (div_nonneg hE hL.le)
  _ = C / L := by dsimp only [C]; ring
lemma zff0 {ι : Type*} {l : Filter ι}
  (a b u v : ℝ) (hab : a ≤ b) (g : ℝ → ℝ) (L x y : ι → ℝ)
  (hg : ∀ z ∈ Set.Icc a b, DifferentiableAt ℝ g z)
  (hg' : ContinuousOn (deriv g) (Set.Icc a b))
  (hu : u ∈ Set.Icc a b) (hv : v ∈ Set.Icc a b)
  (hL : Tendsto L l atTop)
  (hx : Tendsto (fun i => Real.log (x i) / L i) l (𝓝 u))
  (hy : Tendsto (fun i => Real.log (y i) / L i) l (𝓝 v))
  (hwindow : ∀ᶠ i in l, 1 ≤ x i ∧ x i ≤ y i ∧
   Real.log (x i) / L i ∈ Set.Icc a b ∧ Real.log (y i) / L i ∈ Set.Icc a b) :
  Tendsto (fun i => zJ0 (L i) (x i) (y i) g) l (𝓝 (∫ z in u..v, g z)) := by
 obtain ⟨C, hC, herror⟩ := zlS0 a b hab g hg hg'
 have hgcont : ContinuousOn g (Set.Icc a b) :=
  fun z hz => (hg z hz).continuousAt.continuousWithinAt
 have hmain := zlR0 g a b u v
  (fun i => Real.log (x i) / L i) (fun i => Real.log (y i) / L i) hgcont hu hv hx hy
  (hwindow.mono (fun i hi => hi.2.2.1)) (hwindow.mono (fun i hi => hi.2.2.2))
 have he : Tendsto (fun i => zJ0 (L i) (x i) (y i) g -
   (∫ z in (Real.log (x i) / L i)..(Real.log (y i) / L i), g z)) l (𝓝 0) := by
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  apply squeeze_zero' (Eventually.of_forall (fun i => norm_nonneg _)) _ (hL.const_div_atTop C)
  filter_upwards [hwindow, hL.eventually (eventually_gt_atTop 0)] with i hi hLi
  simpa only [sub_zero, Real.norm_eq_abs] using
   herror (L i) (x i) (y i) hLi hi.1 hi.2.1 hi.2.2.1 hi.2.2.2
 have h := he.add hmain
 simp only [zero_add] at h
 apply h.congr'
 exact Eventually.of_forall (fun i => by ring)
end Erdos964
end
section
namespace Erdos964
open Asymptotics BoundedGaps.Maynard Filter
open scoped Asymptotics Topology
lemma zlT0 (K : ℕ) (hK : 0 < K) :
  Tendsto (fun t : ℕ => Real.log (K * t : ℕ) / Real.log t) atTop (𝓝 1) := by
 have hlog : Tendsto (fun t : ℕ => Real.log t) atTop atTop :=
  Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
 have h : Tendsto (fun t : ℕ => Real.log K / Real.log t + 1) atTop (𝓝 1) := by
  simpa only [zero_add] using (hlog.const_div_atTop (Real.log K)).add_const 1
 apply h.congr'
 filter_upwards [eventually_ge_atTop 2] with t ht
 have hKt : (K : ℝ) ≠ 0 := by exact_mod_cast hK.ne'
 have ht0 : (t : ℝ) ≠ 0 := by exact_mod_cast (show t ≠ 0 by omega)
 have hlt : Real.log t ≠ 0 := (Real.log_pos (by exact_mod_cast (show 1 < t by omega))).ne'
 rw [Nat.cast_mul, Real.log_mul hKt ht0]
 field_simp
lemma zlU0 (d : ℕ) (hd : 0 < d) :
  Tendsto (fun t : ℕ => Real.log (t / d : ℕ) / Real.log t) atTop (𝓝 1) := by
 have hdR : (0 : ℝ) < d := by exact_mod_cast hd
 have ht : Tendsto (fun t : ℕ => (t : ℝ) / d) atTop atTop :=
  tendsto_natCast_atTop_atTop.atTop_div_const hdR
 have hf : (fun t : ℕ => ((t / d : ℕ) : ℝ)) ~[atTop]
   (fun t : ℕ => (t : ℝ) / d) := by
  simpa only [Function.comp_def, Nat.floor_div_natCast, Nat.floor_natCast] using
   (isEquivalent_nat_floor (R := ℝ)).comp_tendsto ht
 have hlog := (hf.log ht).div (IsEquivalent.refl (u := fun t : ℕ => Real.log t))
 have hmain : Tendsto (fun t : ℕ => Real.log ((t : ℝ) / d) / Real.log t) atTop (𝓝 1) := by
  simpa only [Function.comp_def] using
   (zeB0 d hdR).comp tendsto_natCast_atTop_atTop
 exact hlog.symm.tendsto_nhds hmain
lemma zfg0 (K : ℕ) (hK : 0 < K)
  (η β : ℝ) (hβ : 0 < β) :
  Tendsto (fun t : ℕ => Real.log (Real.rpow (K * t : ℕ) η) /
   Real.log (modulusCutoff β t)) atTop (𝓝 (η / β)) := by
 have hlo : Tendsto (fun t : ℕ => Real.log (Real.rpow (K * t : ℕ) η) / Real.log t)
   atTop (𝓝 η) := by
  have h := (zlT0 K hK).const_mul η
  simp only [mul_one] at h
  apply h.congr'
  filter_upwards [eventually_ge_atTop 1] with t ht
  have hKt : (0 : ℝ) < (K * t : ℕ) := by exact_mod_cast Nat.mul_pos hK ht
  rw [Real.rpow_eq_pow, Real.log_rpow hKt]
  ring
 have h := hlo.div (zcj0 β hβ) hβ.ne'
 apply h.congr'
 filter_upwards [eventually_ge_atTop 2,
  (zbc0 β hβ).eventually (eventually_gt_atTop 0)] with t ht hR
 have hlt : 0 < Real.log t := Real.log_pos (by exact_mod_cast (show 1 < t by omega))
 simp only [Pi.div_apply]
 field_simp
lemma zfh0 (K : ℕ) (β : ℝ) (hβ : 0 < β) :
  Tendsto (fun t : ℕ => Real.log (t / (K + 1) : ℕ) /
   Real.log (modulusCutoff β t)) atTop (𝓝 (1 / β)) := by
 have h := (zlU0 (K + 1) (Nat.succ_pos K)).div
  (zcj0 β hβ) hβ.ne'
 apply h.congr'
 filter_upwards [eventually_ge_atTop 2,
  (zbc0 β hβ).eventually (eventually_gt_atTop 0)] with t ht hR
 have hlt : 0 < Real.log t := Real.log_pos (by exact_mod_cast (show 1 < t by omega))
 simp only [Pi.div_apply]
 field_simp
end Erdos964
end
section
namespace Erdos964
open BoundedGaps.Maynard Filter
open scoped Topology
lemma zfi0 (K : ℕ) (hK : 0 < K)
  (η β : ℝ) (hη : 0 < η) (hηβ : η < β) (hβ1 : β < 1) :
  ∀ᶠ t : ℕ in atTop,
   let R := modulusCutoff β t
   let x := Real.rpow (K * t : ℕ) η
   let y := (t / (K + 1) : ℕ)
   2 ≤ R ∧ 1 ≤ x ∧ x ≤ (R : ℝ) ∧ (R : ℝ) ≤ y ∧
    Real.log x / Real.log R ∈ Set.Icc (0 : ℝ) 1 ∧
    Real.log y / Real.log R ∈ Set.Icc (1 : ℝ) (3 / (2 * β)) := by
 have hβ : 0 < β := hη.trans hηβ
 have hlo0 : 0 < η / β := div_pos hη hβ
 have hlo1 : η / β < 1 := (div_lt_one hβ).mpr hηβ
 have hhi1 : 1 < 1 / β := (one_lt_div hβ).mpr hβ1
 have hhiB : 1 / β < 3 / (2 * β) := by
  apply (div_lt_div_iff₀ hβ (by positivity)).mpr
  nlinarith
 have hlo := (zfg0 K hK η β hβ).eventually
  (Ioo_mem_nhds hlo0 hlo1)
 have hhi := (zfh0 K β hβ).eventually
  (Ioo_mem_nhds hhi1 hhiB)
 filter_upwards [hlo, hhi, (zci0 β hβ).eventually
  (eventually_ge_atTop 2), eventually_ge_atTop (K + 1)] with t htlo hthi hR ht
 dsimp only
 let R := modulusCutoff β t
 let x := Real.rpow (K * t : ℕ) η
 let y : ℕ := t / (K + 1)
 have hRpos : (0 : ℝ) < R := by exact_mod_cast (show 0 < R by dsimp only [R]; omega)
 have hL : 0 < Real.log R := Real.log_pos
  (by exact_mod_cast (show 1 < R by dsimp only [R]; omega))
 have htpos : 0 < t := by omega
 have hKt : (1 : ℝ) ≤ (K * t : ℕ) := by exact_mod_cast Nat.mul_pos hK htpos
 have hx1 : 1 ≤ x := by
  dsimp only [x]
  rw [Real.rpow_eq_pow]
  exact Real.one_le_rpow hKt hη.le
 have hypos : 0 < y := Nat.div_pos ht (Nat.succ_pos K)
 have hxR : x ≤ (R : ℝ) := by
  apply (Real.log_le_log_iff (by linarith : 0 < x) hRpos).mp
  exact (div_le_one hL).mp htlo.2.le
 have hRy : (R : ℝ) ≤ y := by
  apply (Real.log_le_log_iff hRpos (by exact_mod_cast hypos)).mp
  exact (one_le_div hL).mp hthi.1.le
 exact ⟨hR, hx1, hxR, hRy, ⟨htlo.1.le, htlo.2.le⟩, ⟨hthi.1.le, hthi.2.le⟩⟩
end Erdos964
end
section
namespace Erdos964
lemma zlV0 (z : ℝ) :
  zm0 z = zy0 (min z 1) := by
 by_cases hz : z ≤ 1
 ·rw [zbU0 z hz, min_eq_left hz]
 ·rw [zcJ0 z (by linarith), min_eq_right (by linarith)]
lemma zfj0 : Continuous zm0 := by
 have hpoly : Continuous (fun z : ℝ => z * zl0 z) := by
  unfold zl0
  fun_prop
 have heq : zm0 = fun z => min z 1 * zl0 (min z 1) := by
  funext z
  rw [zlV0, zbF0]
 rw [heq]
 exact hpoly.comp (continuous_id.min continuous_const)
noncomputable def zB0 (a z : ℝ) : ℝ :=
 zm0 z / (z * (1 - a * z))
noncomputable def zbn0 (a z : ℝ) : ℝ :=
 zl0 z / (1 - a * z)
noncomputable def zbj0 (a z : ℝ) : ℝ :=
 (41 / 60) / (z * (1 - a * z))
lemma zlW0 (a z : ℝ) (hz : z ≤ 1) :
  zB0 a z = zbn0 a z := by
 rw [zB0, zbU0 z hz, zde0]
 rfl
lemma zlX0 (a z : ℝ) (hz : 1 ≤ z) :
  zB0 a z = zbj0 a z := by
 rw [zB0, zcJ0 z hz]
 have h : zy0 1 = 41 / 60 := by
  simpa only [zbU0 1 le_rfl] using zlE0
 rw [h]
 rfl
lemma zfk0 (f q : ℝ → ℝ) (hf : ContDiff ℝ 1 f) (hq : ContDiff ℝ 1 q)
  (s : Set ℝ) (hne : ∀ z ∈ s, q z ≠ 0) :
  (∀ z ∈ s, DifferentiableAt ℝ (fun z => f z / q z) z) ∧
   ContinuousOn (deriv (fun z => f z / q z)) s := by
 have hU : IsOpen {z | q z ≠ 0} := isOpen_ne_fun hq.continuous continuous_const
 have hquot : ContDiffOn ℝ 1 (fun z => f z / q z) {z | q z ≠ 0} :=
  hf.contDiffOn.div hq.contDiffOn (fun z hz => hz)
 constructor
 ·intro z hz
  exact (hf.differentiable (by decide) z).div (hq.differentiable (by decide) z) (hne z hz)
 ·exact (hquot.continuousOn_deriv_of_isOpen hU le_rfl).mono hne
lemma zlY0 (a : ℝ) (s : Set ℝ)
  (hs : ∀ z ∈ s, 1 - a * z ≠ 0) :
  (∀ z ∈ s, DifferentiableAt ℝ (zbn0 a) z) ∧
   ContinuousOn (deriv (zbn0 a)) s := by
 unfold zbn0
 apply zfk0 _ _ _ _ s hs
 ·unfold zl0
  fun_prop
 ·fun_prop
lemma zlZ0 (a : ℝ) (s : Set ℝ)
  (hz : ∀ z ∈ s, z ≠ 0) (hs : ∀ z ∈ s, 1 - a * z ≠ 0) :
  (∀ z ∈ s, DifferentiableAt ℝ (zbj0 a) z) ∧
   ContinuousOn (deriv (zbj0 a)) s := by
 unfold zbj0
 apply zfk0 _ _ (by fun_prop) (by fun_prop) s
 intro z hzs
 exact mul_ne_zero (hz z hzs) (hs z hzs)
end Erdos964
end
section
namespace Erdos964
lemma zma0 (η : ℝ) (K t : ℕ) :
  zt0 η K t =
   (Finset.Ioc ⌊Real.rpow (K * t : ℕ) η⌋₊ (t / (K + 1))).filter Nat.Prime := by
 classical
 ext p
 have hpow : 0 ≤ Real.rpow (K * t : ℕ) η := Real.rpow_nonneg (Nat.cast_nonneg _) _
 simp only [zt0, Finset.mem_filter, Nat.mem_primesLE,
  Finset.mem_Ioc, Nat.floor_lt hpow]
 tauto
lemma zfl0 (η : ℝ) (K t p : ℕ)
  (hη : 0 ≤ η) (hK : 1 ≤ K) (ht : 1 ≤ t)
  (hp : p ∈ zt0 η K t) : η * Real.log t ≤ Real.log p := by
 have hspec := zM0 η K t p hp
 have htR : (0 : ℝ) < t := by exact_mod_cast ht
 have hKtR : (0 : ℝ) < (K * t : ℕ) := by exact_mod_cast Nat.mul_pos hK ht
 have htKt : (t : ℝ) ≤ (K * t : ℕ) := by exact_mod_cast Nat.le_mul_of_pos_left t hK
 have hlog := Real.log_le_log (Real.rpow_pos_of_pos hKtR η) hspec.2.2.le
 rw [Real.log_rpow hKtR] at hlog
 exact (mul_le_mul_of_nonneg_left (Real.log_le_log htR htKt) hη).trans hlog
lemma zmb0 (η : ℝ) (K t R : ℕ)
  (g : ℝ → ℝ) :
  (∑ p ∈ zt0 η K t,
   (Real.log p / (p : ℝ)) * g (Real.log p / Real.log R) / Real.log R) =
   zJ0 (Real.log R) (Real.rpow (K * t : ℕ) η) (t / (K + 1) : ℕ) g := by
 rw [zma0, zJ0, Nat.floor_natCast]
lemma zmc0 (L x r y : ℝ) (hxr : x ≤ r) (hry : r ≤ y)
  (g : ℝ → ℝ) :
  zJ0 L x y g = zJ0 L x r g + zJ0 L r y g := by
 classical
 unfold zJ0
 simp only [Finset.sum_filter]
 rw [← Finset.Ioc_union_Ioc_eq_Ioc (Nat.floor_le_floor hxr) (Nat.floor_le_floor hry),
  Finset.sum_union (Finset.Ioc_disjoint_Ioc_of_le le_rfl)]
lemma zmd0 (a x y : ℝ) (R : ℕ) (hR : 2 ≤ R)
  (hxR : x ≤ R) (hRy : (R : ℝ) ≤ y) :
  zJ0 (Real.log R) x y (zB0 a) =
   zJ0 (Real.log R) x R (zbn0 a) +
    zJ0 (Real.log R) R y (zbj0 a) := by
 have hL : 0 < Real.log R := Real.log_pos (by exact_mod_cast (show 1 < R by omega))
 rw [zmc0 (Real.log R) x R y hxR hRy]
 congr 1
 ·unfold zJ0
  apply Finset.sum_congr rfl
  intro p hp
  have hp' := Finset.mem_filter.mp hp
  have hpR : p ≤ R := by
   simpa only [Nat.floor_natCast] using (Finset.mem_Ioc.mp hp'.1).2
  have hz : Real.log p / Real.log R ≤ 1 := (div_le_one hL).mpr
   (Real.log_le_log (by exact_mod_cast hp'.2.pos) (by exact_mod_cast hpR))
  rw [zlW0 a _ hz]
 ·unfold zJ0
  apply Finset.sum_congr rfl
  intro p hp
  have hp' := Finset.mem_filter.mp hp
  have hRp : R < p := by
   simpa only [Nat.floor_natCast] using (Finset.mem_Ioc.mp hp'.1).1
  have hz : 1 ≤ Real.log p / Real.log R := (one_le_div hL).mpr
   (Real.log_le_log (by exact_mod_cast (show 0 < R by omega)) (by exact_mod_cast hRp.le))
  rw [zlX0 a _ hz]
end Erdos964
end
section
namespace Erdos964
open MeasureTheory
lemma zme0 (a z : ℝ) (ha : 0 < a) (ha2 : a < 1 / 2)
  (hz : z ∈ Set.Icc (1 : ℝ) (1 / (2 * a))) :
  0 < z ∧ 0 < 1 - a * z := by
 have hab : a * (1 / (2 * a)) = 1 / 2 := by field_simp
 have haz : a * z ≤ 1 / 2 := by
  rw [← hab]
  exact mul_le_mul_of_nonneg_left hz.2 ha.le
 constructor <;> linarith [hz.1]
lemma zmf0 (a z : ℝ) (hz : z ≠ 0) (haz : 1 - a * z ≠ 0) :
  HasDerivAt (fun u : ℝ => Real.log u - Real.log (1 - a * u))
   (1 / (z * (1 - a * z))) z := by
 have hlin : HasDerivAt (fun u : ℝ => 1 - a * u) (-a) z := by
  exact ((hasDerivAt_const z (1 : ℝ)).sub ((hasDerivAt_id z).const_mul a)).congr_deriv
   (by ring)
 have h := (Real.hasDerivAt_log hz).sub (hlin.log haz)
 have haz' : 1 - z * a ≠ 0 := by simpa only [mul_comm] using haz
 have hid : z⁻¹ - -a / (1 - a * z) = 1 / (z * (1 - a * z)) := by
  field_simp [hz, haz, haz']
  ring
 exact h.congr_deriv hid
lemma zmg0 (a : ℝ) (ha : 0 < a) (ha2 : a < 1 / 2) :
  (∫ z in (1 : ℝ)..(1 / (2 * a)), 1 / (z * (1 - a * z))) =
   Real.log ((1 - a) / a) := by
 have hab : (1 : ℝ) ≤ 1 / (2 * a) := (le_div_iff₀ (by positivity)).mpr (by linarith)
 have hbound (z : ℝ) (hz : z ∈ Set.uIcc (1 : ℝ) (1 / (2 * a))) :
   0 < z ∧ 0 < 1 - a * z :=
  zme0 a z ha ha2 (by simpa only [Set.uIcc_of_le hab] using hz)
 have hcont : ContinuousOn (fun z : ℝ => 1 / (z * (1 - a * z)))
   (Set.uIcc (1 : ℝ) (1 / (2 * a))) := by
  apply continuousOn_const.div (by fun_prop)
  intro z hz
  exact mul_ne_zero (hbound z hz).1.ne' (hbound z hz).2.ne'
 have h := intervalIntegral.integral_eq_sub_of_hasDerivAt
  (fun z hz => zmf0 a z (hbound z hz).1.ne' (hbound z hz).2.ne')
  hcont.intervalIntegrable
 have hhalf : 1 - a * (1 / (2 * a)) = 1 / 2 := by field_simp; ring
 rw [hhalf] at h
 have ha1 : 0 < 1 - a := by linarith
 calc
  _ = (Real.log (1 / (2 * a)) - Real.log (1 / 2)) -
    (Real.log 1 - Real.log (1 - a * 1)) := h
  _ = _ := by
   rw [Real.log_div (by norm_num : (1 : ℝ) ≠ 0) (mul_ne_zero (by norm_num) ha.ne'),
    Real.log_mul (by norm_num : (2 : ℝ) ≠ 0) ha.ne',
    Real.log_div (by norm_num : (1 : ℝ) ≠ 0) (by norm_num : (2 : ℝ) ≠ 0),
    Real.log_div ha1.ne' ha.ne']
   simp only [Real.log_one, mul_one]
   ring
lemma zmh0 (a : ℝ) (ha : 0 < a) (ha2 : a < 1 / 2) :
  (∫ z in (1 : ℝ)..(1 / (2 * a)), zbj0 a z) =
   Real.log ((1 - a) / a) * zy0 1 := by
 have heq : zbj0 a = fun z : ℝ =>
   (41 / 60) * (1 / (z * (1 - a * z))) := by
  funext z
  unfold zbj0
  ring
 rw [heq, intervalIntegral.integral_const_mul, zmg0 a ha ha2]
 rw [zbF0]
 norm_num [zl0]
 ring
end Erdos964
end
section
namespace Erdos964
open BoundedGaps.Maynard Filter
open scoped Topology
lemma zmi0 (K : ℕ) (hK : 0 < K)
  (η β : ℝ) (hη : 0 < η) (hηβ : η < β) (hβ1 : β < 1) :
  Tendsto (fun t : ℕ => ∑ p ∈ zt0 η K t,
    (Real.log p / (p : ℝ)) *
     zB0 (β / 2) (Real.log p / Real.log (modulusCutoff β t)) /
      Real.log (modulusCutoff β t)) atTop
   (𝓝 ((∫ z in (η / β)..1, zbn0 (β / 2) z) +
    Real.log ((1 - β / 2) / (β / 2)) * zy0 1)) := by
 have hβ : 0 < β := hη.trans hηβ
 let R := modulusCutoff β
 let L : ℕ → ℝ := fun t => Real.log (R t)
 let x : ℕ → ℝ := fun t => Real.rpow (K * t : ℕ) η
 let y : ℕ → ℝ := fun t => (t / (K + 1) : ℕ)
 have hL : Tendsto L atTop atTop := zbc0 β hβ
 have hwindow := zfi0 K hK η β hη hηβ hβ1
 have hself : Tendsto (fun t : ℕ => Real.log (R t) / L t) atTop (𝓝 (1 : ℝ)) := by
  apply tendsto_const_nhds.congr'
  filter_upwards [hL.eventually (eventually_gt_atTop 0)] with t ht
  dsimp only [L] at ht ⊢
  rw [div_self ht.ne']
 have hsmallSmooth := zlY0 (β / 2) (Set.Icc (0 : ℝ) 1)
  (fun z hz => by
   have hzlt : β / 2 * z < 1 := by nlinarith [hz.1, hz.2]
   linarith)
 have hsmallWindow : ∀ᶠ t : ℕ in atTop, 1 ≤ x t ∧ x t ≤ (R t : ℝ) ∧
   Real.log (x t) / L t ∈ Set.Icc (0 : ℝ) 1 ∧
   Real.log (R t) / L t ∈ Set.Icc (0 : ℝ) 1 := by
  filter_upwards [hwindow, hL.eventually (eventually_gt_atTop 0)] with t ht hLt
  refine ⟨ht.2.1, ht.2.2.1, ht.2.2.2.2.1, ?_⟩
  dsimp only [L] at hLt ⊢
  rw [div_self hLt.ne']
  norm_num
 have hloMem : η / β ∈ Set.Icc (0 : ℝ) 1 :=
  ⟨(div_pos hη hβ).le, ((div_lt_one hβ).mpr hηβ).le⟩
 have hsmall := zff0 0 1 (η / β) 1 (by norm_num)
  (zbn0 (β / 2)) L x (fun t => (R t : ℝ))
  hsmallSmooth.1 hsmallSmooth.2 hloMem (by norm_num) hL
  (zfg0 K hK η β hβ) hself hsmallWindow
 let B := 3 / (2 * β)
 have hB : 1 ≤ B := by
  dsimp only [B]
  apply (le_div_iff₀ (by positivity)).mpr
  linarith
 have hhiMem : 1 / β ∈ Set.Icc (1 : ℝ) B := by
  constructor
  ·exact (one_le_div hβ).mpr hβ1.le
  ·dsimp only [B]
   apply (div_le_div_iff₀ hβ (by positivity)).mpr
   nlinarith
 have hlargeSmooth := zlZ0 (β / 2) (Set.Icc (1 : ℝ) B)
  (fun z hz => by linarith [hz.1]) (fun z hz => by
   have hb : β / 2 * B = 3 / 4 := by dsimp only [B]; field_simp; norm_num
   have hmul := mul_le_mul_of_nonneg_left hz.2 (show 0 ≤ β / 2 by positivity)
   rw [hb] at hmul
   linarith)
 have hlargeWindow : ∀ᶠ t : ℕ in atTop, 1 ≤ (R t : ℝ) ∧ (R t : ℝ) ≤ y t ∧
   Real.log (R t) / L t ∈ Set.Icc (1 : ℝ) B ∧
   Real.log (y t) / L t ∈ Set.Icc (1 : ℝ) B := by
  filter_upwards [hwindow, hL.eventually (eventually_gt_atTop 0)] with t ht hLt
  refine ⟨?_, ht.2.2.2.1, ?_, ht.2.2.2.2.2⟩
  ·exact_mod_cast (show 1 ≤ R t by have := ht.1; dsimp only [R]; omega)
  ·dsimp only [L] at hLt ⊢
   rw [div_self hLt.ne']
   exact ⟨le_rfl, hB⟩
 have hlarge := zff0 1 B 1 (1 / β) hB
  (zbj0 (β / 2)) L (fun t => (R t : ℝ)) y
  hlargeSmooth.1 hlargeSmooth.2 ⟨le_rfl, hB⟩ hhiMem hL hself
  (zfh0 K β hβ) hlargeWindow
 have hlargeIntegral : (∫ z in (1 : ℝ)..(1 / β), zbj0 (β / 2) z) =
   Real.log ((1 - β / 2) / (β / 2)) * zy0 1 := by
  have heq : 2 * (β / 2) = β := by ring
  simpa only [heq] using
   zmh0 (β / 2) (by positivity) (by linarith)
 rw [hlargeIntegral] at hlarge
 have h := hsmall.add hlarge
 apply h.congr'
 filter_upwards [hwindow] with t ht
 rw [zmb0]
 exact (zmd0 (β / 2) (x t) (y t) (R t)
  ht.1 ht.2.2.1 ht.2.2.2.1).symm
end Erdos964
end
section
namespace Erdos964
lemma zmj0 (a b z : ℝ) (hz : z ≠ 0)
  (ha : 1 - a * z ≠ 0) (hb : 1 - b * z ≠ 0) :
  zB0 a z - zB0 b z =
   zm0 z * (a - b) / ((1 - a * z) * (1 - b * z)) := by
 unfold zB0
 rw [div_mul_eq_div_div (zm0 z) z (1 - a * z),
  div_mul_eq_div_div (zm0 z) z (1 - b * z), div_sub_div _ _ ha hb]
 congr 1
 calc
  _ = (zm0 z / z * z) * (a - b) := by ring
  _ = _ := by rw [div_mul_cancel₀ _ hz]
lemma zmk0 (a b z d C : ℝ) (hz : z ≠ 0)
  (hd : 0 < d) (ha : d ≤ 1 - a * z) (hb : d ≤ 1 - b * z)
  (hC : |zm0 z| ≤ C) :
  |zB0 a z - zB0 b z| ≤ (C / d ^ 2) * |a - b| := by
 have ha0 : 0 < 1 - a * z := hd.trans_le ha
 have hb0 : 0 < 1 - b * z := hd.trans_le hb
 have hC0 : 0 ≤ C := (abs_nonneg _).trans hC
 have hden : d ^ 2 ≤ (1 - a * z) * (1 - b * z) := by
  simpa only [pow_two] using mul_le_mul ha hb hd.le ha0.le
 rw [zmj0 a b z hz ha0.ne' hb0.ne', abs_div, abs_mul,
  abs_of_pos (mul_pos ha0 hb0)]
 calc
  _ ≤ C * |a - b| / ((1 - a * z) * (1 - b * z)) :=
   div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hC (abs_nonneg _)) (by positivity)
  _ ≤ C * |a - b| / d ^ 2 :=
   div_le_div_of_nonneg_left (by positivity) (pow_pos hd 2) hden
  _ = _ := by ring
end Erdos964
end
section
namespace Erdos964
open BoundedGaps.Maynard Filter
open scoped Topology
lemma zml0 (K : ℕ) (hK : 0 < K)
  (η β : ℝ) (hη : 0 < η) (hηβ : η < β) (hβ1 : β < 1) :
  ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ t : ℕ in atTop, ∀ p ∈ zt0 η K t,
   let R := modulusCutoff β t
   let a := Real.log R / Real.log (t ^ 2 : ℕ)
   let z := Real.log p / Real.log R
   |zB0 a z - zB0 (β / 2) z| ≤ C * |a - β / 2| := by
 have hβ : 0 < β := hη.trans hηβ
 let B := 3 / (2 * β)
 obtain ⟨G, hG⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := B)).exists_bound_of_continuousOn
  zfj0.continuousOn
 refine ⟨|G| / (1 / 8 : ℝ) ^ 2, by positivity, ?_⟩
 have hA := (tendsto_order.mp (zdq0 β hβ)).2
  (7 * β / 12) (by linarith)
 filter_upwards [zfi0 K hK η β hη hηβ hβ1, hA] with t ht hAt
 intro p hp
 dsimp only
 let R := modulusCutoff β t
 let a := Real.log R / Real.log (t ^ 2 : ℕ)
 let z := Real.log p / Real.log R
 have hspec := zM0 η K t p hp
 have hL : 0 < Real.log R := Real.log_pos
  (by exact_mod_cast (show 1 < R by have := ht.1; dsimp only [R]; omega))
 have hz0 : 0 < z := div_pos
  (Real.log_pos (by exact_mod_cast hspec.1.one_lt)) hL
 have hzB : z ≤ B := by
  calc
   z ≤ Real.log (t / (K + 1) : ℕ) / Real.log R :=
    div_le_div_of_nonneg_right (Real.log_le_log (by exact_mod_cast hspec.1.pos)
     (by exact_mod_cast hspec.2.1)) hL.le
   _ ≤ B := ht.2.2.2.2.2.2
 have hGz : |zm0 z| ≤ |G| := by
  exact (show |zm0 z| ≤ G by
   simpa only [Real.norm_eq_abs] using hG z ⟨hz0.le, hzB⟩).trans (le_abs_self G)
 have ha0 : 0 ≤ a := div_nonneg (Real.log_natCast_nonneg _) (Real.log_natCast_nonneg _)
 have haB : (7 * β / 12) * B = 7 / 8 := by dsimp only [B]; field_simp; norm_num
 have hbB : (β / 2) * B = 3 / 4 := by dsimp only [B]; field_simp; norm_num
 have haz : a * z ≤ 7 / 8 := by
  rw [← haB]
  exact mul_le_mul hAt.le hzB hz0.le (by positivity)
 have hbz : β / 2 * z ≤ 3 / 4 := by
  rw [← hbB]
  exact mul_le_mul_of_nonneg_left hzB (by positivity)
 exact zmk0 a (β / 2) z (1 / 8) |G| hz0.ne'
  (by norm_num) (by linarith) (by linarith) hGz
end Erdos964
end
section
namespace Erdos964
open BoundedGaps.Maynard Filter
open scoped Topology
lemma zmm0 (β : ℝ) (hβ : 0 < β) :
  ∃ T₀ : ℕ, 2 ≤ T₀ ∧ ∀ (t K : ℕ) (η : ℝ), T₀ ≤ t →
   (∑ p ∈ zt0 η K t,
    (Real.log p / (p : ℝ)) / Real.log (modulusCutoff β t)) ≤ 2 / β := by
 obtain ⟨C, hC⟩ := zcl0
 have hR : Tendsto (fun t : ℕ => Real.log (modulusCutoff β t)) atTop atTop :=
  zbc0 β hβ
 have hratio : Tendsto (fun t : ℕ => Real.log t / Real.log (modulusCutoff β t))
   atTop (𝓝 (1 / β)) := by
  simpa only [inv_div, one_div] using
   (zcj0 β hβ).inv₀ hβ.ne'
 have hmain : Tendsto (fun t : ℕ => (Real.log t + C) / Real.log (modulusCutoff β t))
   atTop (𝓝 (1 / β)) := by
  have h := hratio.add (hR.const_div_atTop C)
  simpa only [add_zero, ← add_div] using h
 have hmargin : 1 / β < 2 / β := div_lt_div_of_pos_right (by norm_num) hβ
 obtain ⟨T₁, hT₁⟩ := eventually_atTop.mp
  (((tendsto_order.mp hmain).2 (2 / β) hmargin).and
   (hR.eventually (eventually_gt_atTop 0)))
 refine ⟨max T₁ 2, le_max_right _ _, ?_⟩
 intro t K η ht
 have hT := hT₁ t ((le_max_left T₁ 2).trans ht)
 rw [← Finset.sum_div]
 calc
  _ ≤ zR0 t / Real.log (modulusCutoff β t) := by
   apply div_le_div_of_nonneg_right _ hT.2.le
   unfold zR0
   apply Finset.sum_le_sum_of_subset_of_nonneg
   ·intro p hp
    have hs := zM0 η K t p hp
    exact Nat.mem_primesLE.mpr ⟨hs.2.1.trans (Nat.div_le_self _ _), hs.1⟩
   ·intro p hp hnot
    exact div_nonneg (Real.log_natCast_nonneg _) (Nat.cast_nonneg _)
  _ ≤ (Real.log t + C) / Real.log (modulusCutoff β t) :=
   div_le_div_of_nonneg_right (by linarith [(abs_le.mp (hC t)).2]) hT.2.le
  _ ≤ 2 / β := hT.1.le
end Erdos964
end
section
namespace Erdos964
open BoundedGaps.Maynard Filter
open scoped Topology
lemma zmn0 (K : ℕ) (hK : 0 < K)
  (η β : ℝ) (hη : 0 < η) (hηβ : η < β) (hβ1 : β < 1) :
  Tendsto (fun t : ℕ => ∑ p ∈ zt0 η K t,
    (Real.log p / (p : ℝ)) *
     zB0 (Real.log (modulusCutoff β t) / Real.log (t ^ 2 : ℕ))
      (Real.log p / Real.log (modulusCutoff β t)) / Real.log (modulusCutoff β t)) atTop
   (𝓝 ((∫ z in (η / β)..1, zbn0 (β / 2) z) +
    Real.log ((1 - β / 2) / (β / 2)) * zy0 1)) := by
 have hβ : 0 < β := hη.trans hηβ
 let L : ℕ → ℝ := fun t => Real.log (modulusCutoff β t)
 let a : ℕ → ℝ := fun t => L t / Real.log (t ^ 2 : ℕ)
 let A : ℕ → ℝ := fun t => ∑ p ∈ zt0 η K t,
  (Real.log p / (p : ℝ)) * zB0 (a t) (Real.log p / L t) / L t
 let F : ℕ → ℝ := fun t => ∑ p ∈ zt0 η K t,
  (Real.log p / (p : ℝ)) * zB0 (β / 2) (Real.log p / L t) / L t
 have hF := zmi0 K hK η β hη hηβ hβ1
 change Tendsto F atTop _ at hF
 obtain ⟨C, hC, herror⟩ :=
  zml0 K hK η β hη hηβ hβ1
 obtain ⟨T₀, hT₀, hmass⟩ := zmm0 β hβ
 have ha : Tendsto (fun t : ℕ => a t - β / 2) atTop (𝓝 0) := by
  simpa only [sub_self] using
   (zdq0 β hβ).sub_const (β / 2)
 have htail : Tendsto (fun t : ℕ => (2 / β) * (C * |a t - β / 2|)) atTop (𝓝 0) := by
  simpa only [abs_zero, mul_zero] using (ha.abs.const_mul C).const_mul (2 / β)
 have hdiff : Tendsto (fun t => A t - F t) atTop (𝓝 0) := by
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  apply squeeze_zero' (Eventually.of_forall (fun t => norm_nonneg _)) _ htail
  filter_upwards [herror, eventually_ge_atTop T₀,
   (zbc0 β hβ).eventually (eventually_gt_atTop 0)] with t he ht hL
  simp only [sub_zero, Real.norm_eq_abs]
  let w : ℕ → ℝ := fun p => (Real.log p / (p : ℝ)) / L t
  have hw (p : ℕ) : 0 ≤ w p := div_nonneg
   (div_nonneg (Real.log_natCast_nonneg _) (Nat.cast_nonneg _)) hL.le
  have hid : A t - F t = ∑ p ∈ zt0 η K t,
    w p * (zB0 (a t) (Real.log p / L t) -
     zB0 (β / 2) (Real.log p / L t)) := by
   dsimp only [A, F]
   rw [← Finset.sum_sub_distrib]
   apply Finset.sum_congr rfl
   intro p hp
   dsimp only [w]
   ring
  rw [hid]
  calc
   _ ≤ ∑ p ∈ zt0 η K t,
     |w p * (zB0 (a t) (Real.log p / L t) -
      zB0 (β / 2) (Real.log p / L t))| := Finset.abs_sum_le_sum_abs _ _
   _ ≤ ∑ p ∈ zt0 η K t, w p * (C * |a t - β / 2|) := by
    apply Finset.sum_le_sum
    intro p hp
    rw [abs_mul, abs_of_nonneg (hw p)]
    exact mul_le_mul_of_nonneg_left (he p hp) (hw p)
   _ = (∑ p ∈ zt0 η K t, w p) * (C * |a t - β / 2|) := by
    rw [Finset.sum_mul]
   _ ≤ (2 / β) * (C * |a t - β / 2|) :=
    mul_le_mul_of_nonneg_right (hmass t K η ht) (by positivity)
 have h := hdiff.add hF
 simp only [zero_add] at h
 apply h.congr'
 exact Eventually.of_forall (fun t => by change (A t - F t) + F t = A t; ring)
end Erdos964
end
section
namespace Erdos964
lemma zmo0 (l L p F d : ℝ) (hl : l ≠ 0) (hL : L ≠ 0) :
  (l / p) * (F / ((l / L) * d)) / L = F / (p * d) := by
 simp only [div_eq_mul_inv, mul_inv_rev, inv_inv]
 calc
  _ = (l * l⁻¹) * (L * L⁻¹) * (F * d⁻¹ * p⁻¹) := by ring
  _ = _ := by simp only [mul_inv_cancel₀ hl, mul_inv_cancel₀ hL, one_mul]; ring
lemma zmp0 (L a : ℝ) (p : ℕ)
  (hL : L ≠ 0) (hp : p.Prime) :
  (Real.log p / (p : ℝ)) * zB0 a (Real.log p / L) / L =
   zm0 (Real.log p / L) / ((p : ℝ) * (1 - a * (Real.log p / L))) := by
 unfold zB0
 exact zmo0 (Real.log p) L p _ _
  (Real.log_pos (by exact_mod_cast hp.one_lt)).ne' hL
lemma zmq0 (l L N p F : ℝ) (hL : L ≠ 0) (hN : N ≠ 0) :
  F / (p * (1 - (L / N) * (l / L))) = N * (F / (p * (N - l))) := by
 have hid : 1 - (L / N) * (l / L) = (N - l) / N := by field_simp
 rw [hid]
 simp only [div_eq_mul_inv, mul_inv_rev, inv_inv]
 ring
end Erdos964
end
section
namespace Erdos964
open BoundedGaps.Maynard Filter
open scoped Topology
noncomputable def zD0 (η β : ℝ) : ℝ :=
 (∫ z in (η / β)..1, zbn0 (β / 2) z) +
  Real.log ((1 - β / 2) / (β / 2)) * zy0 1
noncomputable def zbK0 (η β : ℝ) (K t : ℕ) : ℝ :=
 ∑ p ∈ zt0 η K t,
  zm0 (Real.log p / Real.log (modulusCutoff β t)) /
   ((p : ℝ) * Real.log (((t ^ 2 : ℕ) : ℝ) / p))
lemma zmr0 (K : ℕ) (hK : 0 < K)
  (η β : ℝ) (hη : 0 < η) (hηβ : η < β) (hβ1 : β < 1) :
  Tendsto (fun t : ℕ => Real.log (t ^ 2 : ℕ) * zbK0 η β K t)
   atTop (𝓝 (zD0 η β)) := by
 have hβ : 0 < β := hη.trans hηβ
 have h := zmn0 K hK η β hη hηβ hβ1
 apply h.congr'
 filter_upwards [eventually_ge_atTop 2,
  (zbc0 β hβ).eventually (eventually_gt_atTop 0)] with t ht hR
 have hNpos : (0 : ℝ) < (t ^ 2 : ℕ) := by
  exact_mod_cast (show 0 < t ^ 2 by positivity)
 have hNlog : 0 < Real.log (t ^ 2 : ℕ) := Real.log_pos
  (by exact_mod_cast (show 1 < t ^ 2 by nlinarith))
 rw [zbK0, Finset.mul_sum]
 apply Finset.sum_congr rfl
 intro p hp
 have hprime := (zM0 η K t p hp).1
 have hp0 : (p : ℝ) ≠ 0 := by exact_mod_cast hprime.ne_zero
 rw [zmp0 _ _ p hR.ne' hprime,
  zmq0 _ _ _ _ _ hR.ne' hNlog.ne',
  Real.log_div hNpos.ne' hp0]
lemma zms0 :
  (19 / 15 : ℝ) + 1 / 10000 < 3 * zg0 *
   zD0 ((2 * zg0) / 100) (2 * zg0) := by
 have hparam : 2 * zg0 / 2 = zg0 := by ring
 have hcut : ((2 * zg0) / 100) / (2 * zg0) =
   (1 / 100 : ℝ) := by norm_num [zg0]
 have hJ : zD0 ((2 * zg0) / 100) (2 * zg0) =
   (∫ z in (1 / 100 : ℝ)..1,
    zy0 z / (z * (1 - zg0 * z))) +
   Real.log ((1 - zg0) / zg0) * zy0 1 := by
  unfold zD0
  rw [hparam, hcut]
  congr 1
  apply intervalIntegral.integral_congr
  intro z hz
  exact (zde0 zg0 z).symm
 have h := ziw0
 rw [zej0, ← hJ] at h
 linarith
end Erdos964
end
section
namespace Erdos964
lemma zmt0 :
  ∃ G : ℝ, 0 ≤ G ∧ ∀ z : ℝ, 0 ≤ z → |zm0 z| ≤ G := by
 obtain ⟨G, hG⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).exists_bound_of_continuousOn
  zfj0.continuousOn
 refine ⟨|G|, abs_nonneg _, ?_⟩
 intro z hz
 by_cases hz1 : z ≤ 1
 ·exact (show |zm0 z| ≤ G by
   simpa only [Real.norm_eq_abs] using hG z ⟨hz, hz1⟩).trans (le_abs_self G)
 ·have heq : zm0 z = zm0 1 := by
   rw [zcJ0 z (by linarith), zbU0 1 le_rfl]
  rw [heq]
  exact (show |zm0 1| ≤ G by
   simpa only [Real.norm_eq_abs] using hG 1 (by norm_num)).trans (le_abs_self G)
end Erdos964
end
section
namespace Erdos964
open BoundedGaps.Maynard Filter
noncomputable def zbk0 (η β : ℝ) (m c K t : ℕ) : ℝ :=
 ∑ p ∈ zt0 η K t,
  (primeSlice ((Finset.Ioc (K * t) ((K * t) ^ 2)).filter Nat.Prime) p
   (m * t ^ 2 + c - 1) (m * (2 * t ^ 2) + c - 1)).card *
    zm0 (Real.log p / Real.log (modulusCutoff β t))
lemma zmu0 (m c K : ℕ) (hm : 1 ≤ m) (hc : 1 ≤ c)
  (hK : 1 ≤ K) (hKsize : 2 * m + c ≤ K ^ 2)
  (η β : ℝ) (hη : 0 < η) (hβ : 0 < β) :
  ∃ G : ℝ, 0 ≤ G ∧ ∀ ε : ℝ, 0 < ε → ∃ T₀ : ℕ, 2 ≤ T₀ ∧ ∀ t : ℕ, T₀ ≤ t →
   |zbk0 η β m c K t -
    (m : ℝ) * (t ^ 2 : ℕ) * zbK0 η β K t| ≤
    ε * G * (((t ^ 2 : ℕ) : ℝ) / Real.log t) := by
 obtain ⟨G, hG, hface⟩ := zmt0
 refine ⟨2 * G / η, by positivity, ?_⟩
 intro ε hε
 obtain ⟨Y₀, hY₀, hPNT⟩ := zed0 m c hm hc ε hε
 obtain ⟨T₁, hT₁, hmass⟩ := zee0 η hη
 obtain ⟨T₂, hT₂⟩ := eventually_atTop.mp
  ((zbc0 β hβ).eventually (eventually_gt_atTop 0))
 refine ⟨max T₁ (max T₂ ⌈Y₀⌉₊), hT₁.trans (le_max_left _ _), ?_⟩
 intro t ht
 have ht₁ : T₁ ≤ t := (le_max_left _ _).trans ht
 have ht₂ : T₂ ≤ t := (le_max_left _ _).trans ((le_max_right _ _).trans ht)
 have htY : ⌈Y₀⌉₊ ≤ t := (le_max_right _ _).trans ((le_max_right _ _).trans ht)
 have ht2 : 2 ≤ t := hT₁.trans ht₁
 have htR : (0 : ℝ) < t := by exact_mod_cast (show 0 < t by omega)
 have hlogt : 0 < Real.log t := Real.log_pos (by exact_mod_cast (show 1 < t by omega))
 have hlogR := hT₂ t ht₂
 let P := zt0 η K t
 let Q := (Finset.Ioc (K * t) ((K * t) ^ 2)).filter Nat.Prime
 let x := m * t ^ 2 + c - 1
 let z := m * (2 * t ^ 2) + c - 1
 let H : ℕ → ℝ := fun p => zm0 (Real.log p / Real.log (modulusCutoff β t))
 let Y : ℕ → ℝ := fun p => ((t ^ 2 : ℕ) : ℝ) / p
 have hends := zdp0 m c K t hm hc ht2 hKsize
 have hpoint (p : ℕ) (hp : p ∈ P) :
   |((primeSlice Q p x z).card - (m : ℝ) * Y p / Real.log (Y p)) * H p| ≤
    (ε * G * (((t ^ 2 : ℕ) : ℝ) / Real.log t)) * (1 / (p : ℝ)) := by
  have hspec := zM0 η K t p hp
  have hpt : p ≤ t := hspec.2.1.trans (Nat.div_le_self _ _)
  have hpR : (0 : ℝ) < p := by exact_mod_cast hspec.1.pos
  have hptR : (p : ℝ) ≤ t := by exact_mod_cast hpt
  have hYt : (t : ℝ) ≤ Y p := by
   apply (le_div_iff₀ hpR).mpr
   push_cast
   nlinarith
  have hY : Y₀ ≤ Y p := (Nat.le_ceil Y₀).trans
   ((show (⌈Y₀⌉₊ : ℝ) ≤ t by exact_mod_cast htY).trans hYt)
  have hlogY : Real.log t ≤ Real.log (Y p) := Real.log_le_log htR hYt
  have hlo := (zdo0 η K t p hp).trans hends.1
  have hhi : m * (2 * t ^ 2) + c - 1 ≤ p * ((K * t) ^ 2) :=
   hends.2.2.trans (Nat.le_mul_of_pos_left _ hspec.1.pos)
  have he := hPNT (t ^ 2) p (K * t) ((K * t) ^ 2) (by nlinarith)
   hspec.1.pos hY hlo hhi
  have hH : |H p| ≤ G := hface _
   (div_nonneg (Real.log_natCast_nonneg _) hlogR.le)
  have hYpos : 0 < Y p := htR.trans_le hYt
  have hLY : 0 < Real.log (Y p) := hlogt.trans_le hlogY
  rw [abs_mul]
  calc
   _ ≤ (ε * (Y p / Real.log (Y p))) * G :=
    mul_le_mul he hH (abs_nonneg _) (by positivity)
   _ ≤ (ε * (Y p / Real.log t)) * G := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left
     (div_le_div_of_nonneg_left hYpos.le hlogt hlogY) hε.le) hG
   _ = _ := by dsimp only [Y]; ring
 have hid : zbk0 η β m c K t -
   (m : ℝ) * (t ^ 2 : ℕ) * zbK0 η β K t =
   ∑ p ∈ P, ((primeSlice Q p x z).card - (m : ℝ) * Y p / Real.log (Y p)) * H p := by
  unfold zbk0 zbK0
  rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro p hp
  dsimp only [Q, x, z, H, Y]
  ring
 rw [hid]
 calc
  _ ≤ ∑ p ∈ P,
    |((primeSlice Q p x z).card - (m : ℝ) * Y p / Real.log (Y p)) * H p| :=
   Finset.abs_sum_le_sum_abs _ _
  _ ≤ ∑ p ∈ P, (ε * G * (((t ^ 2 : ℕ) : ℝ) / Real.log t)) * (1 / (p : ℝ)) :=
   Finset.sum_le_sum hpoint
  _ = (ε * G * (((t ^ 2 : ℕ) : ℝ) / Real.log t)) * (∑ p ∈ P, (1 : ℝ) / p) := by
   rw [Finset.mul_sum]
  _ ≤ (ε * G * (((t ^ 2 : ℕ) : ℝ) / Real.log t)) * (2 / η) := by
   apply mul_le_mul_of_nonneg_left _ (by positivity)
   apply hmass t P ht₁
   intro p hp
   have hs := zM0 η K t p hp
   exact ⟨hs.1, hs.2.1.trans (Nat.div_le_self _ _),
    zfl0 η K t p hη.le hK (by omega) hp⟩
  _ = _ := by ring
end Erdos964
end
section
namespace Erdos964
open BoundedGaps.Maynard Filter
lemma zfm0 (B : ℕ) (η : ℝ) (hη : 0 < η) :
  ∃ T₀ : ℕ, 4 ≤ T₀ ∧ ∀ t : ℕ, T₀ ≤ t → ∀ K : ℕ, 1 ≤ K →
   ∀ p ∈ zt0 η K t, B ≤ p := by
 obtain ⟨T₁, hT₁⟩ := eventually_atTop.mp
  ((zci0 η hη).eventually (eventually_ge_atTop B))
 refine ⟨max T₁ 4, le_max_right _ _, ?_⟩
 intro t ht K hK p hp
 have hcut := hT₁ t ((le_max_left T₁ 4).trans ht)
 have hB : (B : ℝ) ≤ Real.rpow (t : ℝ) η :=
  (show (B : ℝ) ≤ modulusCutoff η t by exact_mod_cast hcut).trans
   (Nat.floor_le (Real.rpow_nonneg (Nat.cast_nonneg _) η))
 have hpower : Real.rpow (t : ℝ) η ≤ Real.rpow (K * t : ℕ) η :=
  Real.rpow_le_rpow (Nat.cast_nonneg _) (by exact_mod_cast Nat.le_mul_of_pos_left t hK) hη.le
 have hBp : (B : ℝ) ≤ p :=
  hB.trans (hpower.trans (zM0 η K t p hp).2.2.le)
 exact_mod_cast hBp
end Erdos964
end
section
namespace Erdos964
open BoundedGaps.Maynard Filter
noncomputable def zbV0 (M m c K : ℕ) (η β : ℝ) (t : ℕ) : ℝ :=
 zbH0 M (modulusCutoff β t) (zt0 η K t)
  ((Finset.Ioc (K * t) ((K * t) ^ 2)).filter Nat.Prime)
  (m * t ^ 2 + c - 1) (m * (2 * t ^ 2) + c - 1)
lemma zmv0 (M m c K : ℕ) (hM : 0 < M)
  (h2M : 2 ∣ M) (h3M : 3 ∣ M) (hm : 1 ≤ m) (hc : 1 ≤ c)
  (hK : 1 ≤ K) (hKsize : 2 * m + c ≤ K ^ 2)
  (η β : ℝ) (hη : 0 < η) (hβ : 0 < β) :
  ∃ D : ℝ, 0 ≤ D ∧ ∀ ε : ℝ, 0 < ε → ∃ T₀ : ℕ, 2 ≤ T₀ ∧ ∀ t : ℕ, T₀ ≤ t →
   |zbV0 M m c K η β t / (Real.log (modulusCutoff β t)) ^ 4 -
    (zh0 M * za0 M ^ 4) *
     zbk0 η β m c K t| ≤
    ε * D * (((t ^ 2 : ℕ) : ℝ) / Real.log t) := by
 refine ⟨2 * ((m : ℝ) + 1) / η, by positivity, ?_⟩
 intro ε hε
 obtain ⟨R₀, P₀, hR₀, hP₀, hkernel⟩ :=
  zlI0 M hM h2M h3M ε hε
 obtain ⟨T₁, hT₁, hmass⟩ := zhz0 m c hm hc η hη
 obtain ⟨T₂, hT₂, hlarge⟩ := zfm0 P₀ η hη
 obtain ⟨T₃, hT₃, hcop⟩ := zeM0 M hM η hη
 have hevent : ∀ᶠ t : ℕ in atTop, 2 ≤ t ∧
   |zbV0 M m c K η β t / (Real.log (modulusCutoff β t)) ^ 4 -
    (zh0 M * za0 M ^ 4) *
     zbk0 η β m c K t| ≤
    ε * (2 * ((m : ℝ) + 1) / η) * (((t ^ 2 : ℕ) : ℝ) / Real.log t) := by
  filter_upwards [eventually_ge_atTop T₁, eventually_ge_atTop T₂, eventually_ge_atTop T₃,
   (zci0 β hβ).eventually (eventually_ge_atTop R₀)] with t ht₁ ht₂ ht₃ hR
  have ht2 : 2 ≤ t := hT₁.trans ht₁
  refine ⟨ht2, ?_⟩
  let P := zt0 η K t
  let Q := (Finset.Ioc (K * t) ((K * t) ^ 2)).filter Nat.Prime
  let x := m * t ^ 2 + c - 1
  let z := m * (2 * t ^ 2) + c - 1
  have hP (p : ℕ) (hp : p ∈ P) : P₀ ≤ p ∧ p.Prime ∧ p.Coprime M :=
   ⟨hlarge t ht₂ K hK p hp, (zM0 η K t p hp).1,
    hcop t ht₃ K hK p hp⟩
  have h := hkernel (modulusCutoff β t) x z P Q hR hP
  have hends := zdp0 m c K t hm hc ht2 hKsize
  have hm := hmass t (K * t) ((K * t) ^ 2) P ht₁
   (fun p hp => by
    have hs := zM0 η K t p hp
    exact ⟨hs.1, hs.2.1.trans (Nat.div_le_self _ _),
     zfl0 η K t p hη.le hK (by omega) hp⟩)
   (fun p hp => ⟨(zdo0 η K t p hp).trans hends.1,
    hends.2.2.trans (Nat.le_mul_of_pos_left _ (zM0 η K t p hp).1.pos)⟩)
  change |zbV0 M m c K η β t / (Real.log (modulusCutoff β t)) ^ 4 -
   (zh0 M * za0 M ^ 4) *
    zbk0 η β m c K t| ≤ ε * (∑ p ∈ P, ((primeSlice Q p x z).card : ℝ)) at h
  calc
   _ ≤ ε * ((2 * ((m : ℝ) + 1) / η) * ((t : ℝ) ^ 2 / Real.log t)) :=
    h.trans (mul_le_mul_of_nonneg_left hm hε.le)
   _ = _ := by push_cast; ring
 obtain ⟨T₀, hT₀⟩ := eventually_atTop.mp hevent
 refine ⟨max T₀ 2, le_max_right _ _, ?_⟩
 intro t ht
 exact (hT₀ t ((le_max_left _ _).trans ht)).2
end Erdos964
end
section
namespace Erdos964
open Filter
open scoped Topology
lemma zmw0 {ι : Type*} {l : Filter ι}
  (f : ι → ℝ) (G : ℝ) (hG : 0 ≤ G)
  (h : ∀ ε : ℝ, 0 < ε → ∀ᶠ i in l, |f i| ≤ ε * G) :
  Tendsto f l (𝓝 0) := by
 rw [Metric.tendsto_nhds]
 intro δ hδ
 let ε := δ / (G + 1)
 have hε : 0 < ε := by dsimp only [ε]; positivity
 have hεG : ε * G < δ := by
  dsimp only [ε]
  rw [div_mul_eq_mul_div]
  apply (div_lt_iff₀ (by positivity : 0 < G + 1)).mpr
  nlinarith
 filter_upwards [h ε hε] with i hi
 simpa only [Real.dist_eq, sub_zero] using hi.trans_lt hεG
lemma zfn0 {ι : Type*} {l : Filter ι}
  (f s : ι → ℝ) (G : ℝ) (hG : 0 ≤ G) (hs : ∀ᶠ i in l, 0 < s i)
  (h : ∀ ε : ℝ, 0 < ε → ∀ᶠ i in l, |f i| ≤ (ε * G) * s i) :
  Tendsto (fun i => f i / s i) l (𝓝 0) := by
 apply zmw0 _ G hG
 intro ε hε
 filter_upwards [h ε hε, hs] with i hi hsi
 rw [abs_div, abs_of_pos hsi]
 calc
  _ ≤ ((ε * G) * s i) / s i := div_le_div_of_nonneg_right hi hsi.le
  _ = ε * G := mul_div_cancel_right₀ _ hsi.ne'
end Erdos964
end
section
namespace Erdos964
open Filter
open scoped Topology
lemma zmx0 (m c K : ℕ) (hm : 1 ≤ m) (hc : 1 ≤ c)
  (hK : 1 ≤ K) (hKsize : 2 * m + c ≤ K ^ 2)
  (η β : ℝ) (hη : 0 < η) (hηβ : η < β) (hβ1 : β < 1) :
  Tendsto (fun t : ℕ => zbk0 η β m c K t * Real.log (t ^ 2 : ℕ) /
   (t ^ 2 : ℕ)) atTop (𝓝 ((m : ℝ) * zD0 η β)) := by
 have hβ : 0 < β := hη.trans hηβ
 let E : ℕ → ℝ := fun t => zbk0 η β m c K t -
  (m : ℝ) * (t ^ 2 : ℕ) * zbK0 η β K t
 let s : ℕ → ℝ := fun t => ((t ^ 2 : ℕ) : ℝ) / Real.log t
 obtain ⟨G, hG, herror⟩ := zmu0 m c K hm hc hK hKsize η β hη hβ
 have hs : ∀ᶠ t : ℕ in atTop, 0 < s t := by
  filter_upwards [eventually_ge_atTop 2] with t ht
  have hlogt : 0 < Real.log t := Real.log_pos (by exact_mod_cast (show 1 < t by omega))
  dsimp only [s]
  positivity
 have hsmall : Tendsto (fun t : ℕ => E t / s t) atTop (𝓝 0) := by
  apply zfn0 E s G hG hs
  intro ε hε
  obtain ⟨T₀, hT₀, hT⟩ := herror ε hε
  exact eventually_atTop.mpr ⟨T₀, hT⟩
 have hmain := (zmr0 K hK η β hη hηβ hβ1).const_mul (m : ℝ)
 have h := (hsmall.const_mul 2).add hmain
 simp only [mul_zero, zero_add] at h
 apply h.congr'
 filter_upwards [eventually_ge_atTop 2] with t ht
 have hN : ((t ^ 2 : ℕ) : ℝ) ≠ 0 := by
  exact_mod_cast (show (t ^ 2 : ℕ) ≠ 0 by positivity)
 have hlogt : Real.log t ≠ 0 := (Real.log_pos
  (by exact_mod_cast (show 1 < t by omega))).ne'
 have hlogN : Real.log (t ^ 2 : ℕ) = 2 * Real.log t := by
  rw [Nat.cast_pow, Real.log_pow]
  norm_num
 change 2 * (E t / s t) + (m : ℝ) *
  (Real.log (t ^ 2 : ℕ) * zbK0 η β K t) = _
 dsimp only [E, s]
 rw [hlogN]
 field_simp
 ring
end Erdos964
end
section
namespace Erdos964
open BoundedGaps.Maynard Filter
open scoped Topology
lemma zmy0 (M m c K : ℕ) (hM : 0 < M)
  (h2M : 2 ∣ M) (h3M : 3 ∣ M) (hm : 1 ≤ m) (hc : 1 ≤ c)
  (hK : 1 ≤ K) (hKsize : 2 * m + c ≤ K ^ 2)
  (η β : ℝ) (hη : 0 < η) (hηβ : η < β) (hβ1 : β < 1) :
  Tendsto (fun t : ℕ => zbV0 M m c K η β t /
   (((t ^ 2 : ℕ) : ℝ) * (Real.log (modulusCutoff β t)) ^ 3)) atTop
   (𝓝 ((zh0 M * za0 M ^ 4) *
    (m : ℝ) * (β / 2) * zD0 η β)) := by
 have hβ : 0 < β := hη.trans hηβ
 let A := zh0 M * za0 M ^ 4
 let L : ℕ → ℝ := fun t => Real.log (modulusCutoff β t)
 let H : ℕ → ℝ := fun t => zbV0 M m c K η β t / (L t) ^ 4 -
  A * zbk0 η β m c K t
 let s : ℕ → ℝ := fun t => ((t ^ 2 : ℕ) : ℝ) / Real.log t
 obtain ⟨D, hD, herror⟩ :=
  zmv0 M m c K hM h2M h3M hm hc hK hKsize η β hη hβ
 have hs : ∀ᶠ t : ℕ in atTop, 0 < s t := by
  filter_upwards [eventually_ge_atTop 2] with t ht
  have hlogt : 0 < Real.log t := Real.log_pos (by exact_mod_cast (show 1 < t by omega))
  dsimp only [s]
  positivity
 have hsmall : Tendsto (fun t : ℕ => H t / s t) atTop (𝓝 0) := by
  apply zfn0 H s D hD hs
  intro ε hε
  obtain ⟨T₀, hT₀, hT⟩ := herror ε hε
  exact eventually_atTop.mpr ⟨T₀, hT⟩
 have hratio₁ := zcj0 β hβ
 have hratio₂ := zdq0 β hβ
 have hslice := zmx0 m c K hm hc hK hKsize η β hη hηβ hβ1
 have h := (hsmall.mul hratio₁).add ((hslice.const_mul A).mul hratio₂)
 simp only [zero_mul, zero_add] at h
 have hlim : (A * ((m : ℝ) * zD0 η β)) * (β / 2) =
   A * (m : ℝ) * (β / 2) * zD0 η β := by ring
 rw [hlim] at h
 apply h.congr'
 filter_upwards [eventually_ge_atTop 2,
  (zbc0 β hβ).eventually (eventually_gt_atTop 0)] with t ht hL
 have hN : ((t ^ 2 : ℕ) : ℝ) ≠ 0 := by exact_mod_cast (show (t ^ 2 : ℕ) ≠ 0 by positivity)
 have hlogt : Real.log t ≠ 0 := (Real.log_pos
  (by exact_mod_cast (show 1 < t by omega))).ne'
 have hlogN : Real.log (t ^ 2 : ℕ) ≠ 0 := (Real.log_pos
  (by exact_mod_cast (show 1 < t ^ 2 by nlinarith))).ne'
 change (H t / s t) * (L t / Real.log t) +
  (A * (zbk0 η β m c K t * Real.log (t ^ 2 : ℕ) / (t ^ 2 : ℕ))) *
   (L t / Real.log (t ^ 2 : ℕ)) = _
 dsimp only [H, s, L]
 field_simp
 ring
end Erdos964
end
section
namespace Erdos964
open BoundedGaps.Maynard
lemma zmz0 (a M : ℕ) (ha : 0 < a) (hM : 0 < M)
  (haM : a ∣ M) : za0 (a * M) = za0 M := by
 unfold za0
 rw [zcC0 _ (Nat.mul_pos ha hM),
  zcC0 M hM, Nat.primeFactors_mul ha.ne' hM.ne',
  Finset.union_eq_right.mpr (Nat.primeFactors_mono haM hM.ne')]
lemma zmA0 (a M : ℕ) (ha : 0 < a) (hM : 0 < M)
  (haM : a ∣ M) :
  ((a * M : ℕ) : ℝ) / (a * M).totient * za0 M = 1 := by
 rw [← zmz0 a M ha hM haM]
 unfold za0
 have hm : ((a * M : ℕ) : ℝ) ≠ 0 := by exact_mod_cast (Nat.mul_pos ha hM).ne'
 have hφ : ((a * M).totient : ℝ) ≠ 0 := by
  exact_mod_cast (Nat.totient_pos.mpr (Nat.mul_pos ha hM)).ne'
 field_simp
lemma zmB0 (A B : Fin 3 → ℕ)
  (hA : ∀ i, 0 < A i) (hne : ∀ i j, i ≠ j → A i * B j ≠ A j * B i) (i : Fin 3) :
  ((A i * zb0 A B : ℕ) : ℝ) /
   (A i * zb0 A B).totient *
    za0 (zb0 A B) = 1 :=
 zmA0 _ _ (hA i) (zbB0 A B hA hne)
  (zct0 A B i)
end Erdos964
end
section
namespace Erdos964
open BoundedGaps.Maynard Filter
open scoped Topology
noncomputable def zbv0 (m c K : ℕ) (η : ℝ) (t : ℕ) : Finset ℕ :=
 zw0 (zt0 η K t) (K * t)
  (m * t ^ 2 + c - 1) (m * (2 * t ^ 2) + c - 1)
lemma zmC0 (A B : Fin 3 → ℕ)
  (hA : ∀ i, 0 < A i) (hB : ∀ i, 0 < B i)
  (hne : ∀ i j, i ≠ j → A i * B j ≠ A j * B i)
  (hadm : ∀ p, p.Prime → ∃ n : ℕ, ∀ i, ¬ p ∣ A i * n + B i)
  (j : Fin 3) (v K : ℕ)
  (hv : ∀ i, (A i * v + B i).Coprime (zb0 A B))
  (hK : 1 ≤ K)
  (hKsize : 2 * (A j * zb0 A B) + (A j * v + B j) ≤ K ^ 2)
  (η β θβ θp : ℝ) (hη : 0 < η) (hηβ : η < β)
  (hβθβ : 2 * β ≤ θβ) (hθβ1 : θβ < 1) (hβθp : β < θp) (hθphalf : θp < 1 / 2) :
  Tendsto (fun t : ℕ => zcg0 A B hA hne hadm j v
   (t ^ 2) (modulusCutoff β t)
   (zbv0 (A j * zb0 A B) (A j * v + B j) K η t) /
    (((t ^ 2 : ℕ) : ℝ) * (Real.log (modulusCutoff β t)) ^ 3)) atTop
   (𝓝 ((zh0 (zb0 A B) *
    za0 (zb0 A B) ^ 3) *
     (β / 2) * zD0 η β)) := by
 have hβ : 0 < β := hη.trans hηβ
 have hβ1 : β < 1 := by linarith
 let M := zb0 A B
 let m := A j * M
 let c := A j * v + B j
 let N : ℕ → ℝ := fun t => (t ^ 2 : ℕ)
 let L : ℕ → ℝ := fun t => Real.log (modulusCutoff β t)
 let f : ℕ → ℝ := fun t => zcg0 A B hA hne hadm j v
  (t ^ 2) (modulusCutoff β t) (zbv0 m c K η t)
 let g : ℕ → ℝ := fun t => (1 / (m.totient : ℝ)) * zbV0 M m c K η β t
 have hM : 0 < M := zbB0 A B hA hne
 have hm : 1 ≤ m := Nat.mul_pos (hA j) hM
 have hc : 1 ≤ c := Nat.add_pos_right _ (hB j)
 have h2M : 2 ∣ M := zbC0 A B hA hne hadm 2
  Nat.prime_two (by decide)
 have h3M : 3 ∣ M := zbC0 A B hA hne hadm 3
  Nat.prime_three (by decide)
 have hN : ∀ᶠ t : ℕ in atTop, 0 < N t := by
  filter_upwards [eventually_ge_atTop 2] with t ht
  dsimp only [N]
  positivity
 have hL : Tendsto L atTop atTop := zbc0 β hβ
 have hmain : Tendsto (fun t => g t / (N t * (L t) ^ 3)) atTop
   (𝓝 ((zh0 M * za0 M ^ 3) *
    (β / 2) * zD0 η β)) := by
  have h := (zmy0 M m c K hM h2M h3M hm hc hK hKsize
   η β hη hηβ hβ1).const_mul (1 / (m.totient : ℝ))
  have hcancel : (m : ℝ) / m.totient * za0 M = 1 :=
   zmB0 A B hA hne j
  have hconst : (1 / (m.totient : ℝ)) *
    ((zh0 M * za0 M ^ 4) *
     (m : ℝ) * (β / 2) * zD0 η β) =
    (zh0 M * za0 M ^ 3) *
     (β / 2) * zD0 η β := by
   calc
    _ = ((m : ℝ) / m.totient * za0 M) *
      ((zh0 M * za0 M ^ 3) *
       (β / 2) * zD0 η β) := by ring
    _ = _ := by rw [hcancel, one_mul]
  rw [hconst] at h
  apply h.congr'
  exact Eventually.of_forall (fun t => by dsimp only [g, N, L]; ring)
 obtain ⟨C, hC, T₀, hT₀, hbound⟩ := zkE0
  A B hA hB hne hadm j v K hv hK hKsize 0 β η θβ θp hβ hη hβθβ hθβ1 hβθp hθphalf
 have herror : ∀ᶠ t : ℕ in atTop, |f t - g t| ≤ (C * (K : ℝ) ^ 2) * N t := by
  filter_upwards [eventually_ge_atTop T₀] with t ht
  have h := hbound t ht
  simp only [pow_zero, div_one] at h
  change |f t - g t| ≤ C * ((K * t : ℕ) : ℝ) ^ 2 at h
  calc
   _ ≤ C * ((K * t : ℕ) : ℝ) ^ 2 := h
   _ = _ := by dsimp only [N]; push_cast; ring
 have hdiff := zeN0 f g N L (C * (K : ℝ) ^ 2) hN hL herror
 have h := hdiff.add hmain
 simp only [zero_add] at h
 apply h.congr'
 exact Eventually.of_forall (fun t => by change (_ - _) + _ = _; ring)
end Erdos964
end
section
namespace Erdos964
open scoped Classical in
lemma zmD0 (S : Finset ℕ) (w : ℕ → ℝ)
  (P : Fin 3 → ℕ → Prop) (hw : ∀ n ∈ S, 0 ≤ w n)
  (hbig : (∑ n ∈ S, w n) < ∑ i : Fin 3, ∑ n ∈ S.filter (P i), w n) :
  ∃ n ∈ S, ∃ i j : Fin 3, i < j ∧ P i n ∧ P j n := by
 classical
 by_contra hnone
 have hsingle (n : ℕ) (hn : n ∈ S) (i j : Fin 3) (hi : P i n) (hj : P j n) : i = j := by
  by_contra hij
  rcases lt_or_gt_of_ne hij with hij | hji
  ·exact hnone ⟨n, hn, i, j, hij, hi, hj⟩
  ·exact hnone ⟨n, hn, j, i, hji, hj, hi⟩
 have hpoint (n : ℕ) (hn : n ∈ S) :
   (∑ i : Fin 3, if P i n then w n else 0) ≤ w n := by
  let I := (Finset.univ : Finset (Fin 3)).filter (fun i => P i n)
  have hcard : I.card ≤ 1 := Finset.card_le_one.mpr (by
   intro i hi j hj
   exact hsingle n hn i j (Finset.mem_filter.mp hi).2 (Finset.mem_filter.mp hj).2)
  calc
   _ = ∑ _i ∈ I, w n := by simp only [I, Finset.sum_filter]
   _ = (I.card : ℝ) * w n := by rw [Finset.sum_const, nsmul_eq_mul]
   _ ≤ 1 * w n := mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) (hw n hn)
   _ = w n := one_mul _
 have hle : (∑ i : Fin 3, ∑ n ∈ S.filter (P i), w n) ≤ ∑ n ∈ S, w n := by
  simp only [Finset.sum_filter]
  rw [Finset.sum_comm]
  exact Finset.sum_le_sum hpoint
 exact (not_lt_of_ge hle) hbig
lemma zmE0 (P : Fin 3 → ℕ → Prop)
  (h : ∀ B : ℕ, ∃ n : ℕ, B < n ∧ ∃ i j : Fin 3, i < j ∧ P i n ∧ P j n) :
  ∃ i j : Fin 3, i < j ∧ {n : ℕ | P i n ∧ P j n}.Infinite := by
 classical
 let S : Fin 3 × Fin 3 → Set ℕ := fun ij => {n | ij.1 < ij.2 ∧ P ij.1 n ∧ P ij.2 n}
 have hinf : (⋃ ij, S ij).Infinite := by
  apply Set.infinite_of_forall_exists_gt
  intro B
  obtain ⟨n, hBn, i, j, hij, hi, hj⟩ := h B
  exact ⟨n, Set.mem_iUnion.mpr ⟨(i, j), hij, hi, hj⟩, hBn⟩
 by_contra hnone
 have hfinite (ij : Fin 3 × Fin 3) : (S ij).Finite := by
  by_cases hij : ij.1 < ij.2
  ·have hpair : ¬ {n : ℕ | P ij.1 n ∧ P ij.2 n}.Infinite :=
    fun hi => hnone ⟨ij.1, ij.2, hij, hi⟩
   exact (Set.not_infinite.mp hpair).subset (fun n hn => hn.2)
  ·have hz : S ij = ∅ := by
    ext n
    simp only [S, Set.mem_ofPred_eq, hij, false_and, Set.mem_empty_iff_false]
   rw [hz]
   exact Set.finite_empty
 exact hinf (Set.finite_iUnion hfinite)
end Erdos964
end
section
namespace Erdos964
open BoundedGaps.Maynard Filter
open scoped Topology
lemma zmF0 (A B : Fin 3 → ℕ)
  (hA : ∀ i, 0 < A i) (hB : ∀ i, 0 < B i)
  (hne : ∀ i j, i ≠ j → A i * B j ≠ A j * B i)
  (hadm : ∀ p, p.Prime → ∃ n : ℕ, ∀ i, ¬ p ∣ A i * n + B i)
  (v K : ℕ) (hv : ∀ i, (A i * v + B i).Coprime (zb0 A B))
  (hK : 1 ≤ K)
  (hKsize : ∀ j, 2 * (A j * zb0 A B) + (A j * v + B j) ≤ K ^ 2)
  (η β θβ θp : ℝ) (hη : 0 < η) (hηβ : η < β)
  (hβθβ : 2 * β ≤ θβ) (hθβ1 : θβ < 1) (hβθp : β < θp) (hθphalf : θp < 1 / 2)
  (hmargin : (19 / 15 : ℝ) < 3 * (β / 2) * zD0 η β) :
  ∀ᶠ t : ℕ in atTop,
   zbS0 A B hA hne hadm v (t ^ 2) (modulusCutoff β t) <
    ∑ j : Fin 3, zcg0 A B hA hne hadm j v
     (t ^ 2) (modulusCutoff β t)
     (zbv0 (A j * zb0 A B)
      (A j * v + B j) K η t) := by
 have hβ : 0 < β := hη.trans hηβ
 have hβ1 : β < 1 := by linarith
 let M := zb0 A B
 let c := zh0 M * za0 M ^ 3
 let U : ℕ → ℝ := fun t => ((t ^ 2 : ℕ) : ℝ) * (Real.log (modulusCutoff β t)) ^ 3
 let F : ℕ → ℝ := fun t => zbS0 A B hA hne hadm v
  (t ^ 2) (modulusCutoff β t)
 let G : Fin 3 → ℕ → ℝ := fun j t => zcg0 A B hA hne hadm j v
  (t ^ 2) (modulusCutoff β t) (zbv0 (A j * M) (A j * v + B j) K η t)
 have hM : 0 < M := zbB0 A B hA hne
 have h2M : 2 ∣ M := zbC0 A B hA hne hadm 2
  Nat.prime_two (by decide)
 have h3M : 3 ∣ M := zbC0 A B hA hne hadm 3
  Nat.prime_three (by decide)
 have hδ : 0 < za0 M := by
  unfold za0
  exact div_pos (by exact_mod_cast Nat.totient_pos.mpr hM) (by exact_mod_cast hM)
 have hS : 0 < zh0 M :=
  lt_of_lt_of_le zero_lt_one (zdl0 M h2M h3M)
 have hc : 0 < c := mul_pos hS (pow_pos hδ 3)
 have hF : Tendsto (fun t => F t / U t) atTop (𝓝 (c * (19 / 15))) :=
  zka0 A B hA hne hadm v β hβ hβ1
 have hG (j : Fin 3) : Tendsto (fun t => G j t / U t) atTop
   (𝓝 (c * (β / 2) * zD0 η β)) :=
  zmC0 A B hA hB hne hadm j v K hv hK (hKsize j)
   η β θβ θp hη hηβ hβθβ hθβ1 hβθp hθphalf
 have hsum : Tendsto (fun t => ∑ j : Fin 3, G j t / U t) atTop
   (𝓝 (3 * (c * (β / 2) * zD0 η β))) := by
  have h := tendsto_finsetSum (Finset.univ : Finset (Fin 3)) (fun j _ => hG j)
  simpa only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
   Nat.cast_ofNat] using h
 have hgap : c * (19 / 15) < 3 * (c * (β / 2) * zD0 η β) := by
  calc
   _ < c * (3 * (β / 2) * zD0 η β) := mul_lt_mul_of_pos_left hmargin hc
   _ = _ := by ring
 have hexcess := hF.eventually_lt hsum hgap
 filter_upwards [hexcess, eventually_ge_atTop 2,
  (zbc0 β hβ).eventually (eventually_gt_atTop 0)] with t ht ht2 hL
 have hU : 0 < U t := by dsimp only [U]; positivity
 rw [← Finset.sum_div] at ht
 exact (div_lt_div_iff_of_pos_right hU).mp ht
lemma zmG0 (A B : Fin 3 → ℕ)
  (hA : ∀ i, 0 < A i) (hB : ∀ i, 0 < B i)
  (hne : ∀ i j, i ≠ j → A i * B j ≠ A j * B i)
  (hadm : ∀ p, p.Prime → ∃ n : ℕ, ∀ i, ¬ p ∣ A i * n + B i)
  (v K : ℕ) (hv : ∀ i, (A i * v + B i).Coprime (zb0 A B))
  (hK : 1 ≤ K)
  (hKsize : ∀ j, 2 * (A j * zb0 A B) + (A j * v + B j) ≤ K ^ 2)
  (η β θβ θp : ℝ) (hη : 0 < η) (hηβ : η < β)
  (hβθβ : 2 * β ≤ θβ) (hθβ1 : θβ < 1) (hβθp : β < θp) (hθphalf : θp < 1 / 2)
  (hmargin : (19 / 15 : ℝ) < 3 * (β / 2) * zD0 η β) :
  ∀ᶠ t : ℕ in atTop, ∃ n ∈ Finset.Ico (t ^ 2) (2 * t ^ 2), ∃ i j : Fin 3,
   i < j ∧
    A i * zb0 A B * n + (A i * v + B i) ∈
     zbv0 (A i * zb0 A B) (A i * v + B i) K η t ∧
    A j * zb0 A B * n + (A j * v + B j) ∈
     zbv0 (A j * zb0 A B)
      (A j * v + B j) K η t := by
 classical
 have h := zmF0 A B hA hB hne hadm v K hv hK hKsize
  η β θβ θp hη hηβ hβθβ hθβ1 hβθp hθphalf hmargin
 filter_upwards [h] with t ht
 apply zmD0 (Finset.Ico (t ^ 2) (2 * t ^ 2))
  (zcf0 A B hA hne hadm v (t ^ 2) (modulusCutoff β t))
  (fun i n => A i * zb0 A B * n + (A i * v + B i) ∈
   zbv0 (A i * zb0 A B) (A i * v + B i) K η t)
 ·intro n hn
  exact ziP0 A B hA hne hadm v _ _ n
 ·simp only [zbS0,
   ziQ0, Finset.sum_filter] at ht ⊢
  convert ht using 1
  apply Finset.sum_congr rfl
  intro i hi
  apply Finset.sum_congr rfl
  intro n hn
  split_ifs <;> rfl
end Erdos964
end
section
namespace Erdos964
def zmH0 : Prop :=
 ∀ A B : Fin 3 → ℕ,
  (∀ i, 0 < A i) → (∀ i, 0 < B i) →
  (∀ i j, i ≠ j → A i * B j ≠ A j * B i) →
  (∀ p : ℕ, p.Prime → ∃ t : ℕ, ∀ i, ¬p ∣ A i * t + B i) →
  ∀ C : ℕ, ∃ i j, i < j ∧
   {t : ℕ | A i * t + B i ∈ E2 C ∧ A j * t + B j ∈ E2 C}.Infinite
end Erdos964
end
section
namespace Erdos964
open BoundedGaps.Maynard Filter
lemma admissible_semiprime_triples : zmH0 := by
 classical
 intro A B hA hB hne hadm C
 let M := zb0 A B
 have hM : 0 < M := zbB0 A B hA hne
 obtain ⟨v, hv⟩ := zdL0 A B M hM hadm
 let d : Fin 3 → ℕ := fun j => 2 * (A j * M) + (A j * v + B j)
 let K := 1 + ∑ j : Fin 3, d j
 have hK : 1 ≤ K := by dsimp only [K]; omega
 have hKsize (j : Fin 3) : 2 * (A j * M) + (A j * v + B j) ≤ K ^ 2 := by
  have hsingle : d j ≤ ∑ i : Fin 3, d i :=
   Finset.single_le_sum (fun i _ => Nat.zero_le _) (Finset.mem_univ j)
  have hle : d j ≤ K := by dsimp only [K]; omega
  exact hle.trans (by nlinarith)
 let β : ℝ := 2 * zg0
 let η : ℝ := β / 100
 let θβ : ℝ := 49999 / 50000
 let θp : ℝ := 49999 / 100000
 have hη : 0 < η := by norm_num [η, β, zg0]
 have hηβ : η < β := by norm_num [η, β, zg0]
 have hβθβ : 2 * β ≤ θβ := by norm_num [β, θβ, zg0]
 have hθβ1 : θβ < 1 := by norm_num [θβ]
 have hβθp : β < θp := by norm_num [β, θp, zg0]
 have hθphalf : θp < 1 / 2 := by norm_num [θp]
 have hmargin : (19 / 15 : ℝ) < 3 * (β / 2) * zD0 η β := by
  have h := (show (19 / 15 : ℝ) < 19 / 15 + 1 / 10000 by norm_num).trans
   zms0
  calc
   _ < 3 * zg0 * zD0 η β := by
    simpa only [η, β] using h
   _ = _ := by dsimp only [β]; ring
 have hpairs := zmG0 A B hA hB hne hadm v K hv hK hKsize
  η β θβ θp hη hηβ hβθβ hθβ1 hβθp hθphalf hmargin
 obtain ⟨T₀, hT₀⟩ := eventually_atTop.mp hpairs
 obtain ⟨T₁, hT₁, hlarge⟩ := zfm0 (C + 1) η hη
 apply zmE0 (fun i n => A i * n + B i ∈ E2 C)
 intro H
 let t := max T₀ (max T₁ (H + 2))
 have ht₀ : T₀ ≤ t := le_max_left _ _
 have ht₁ : T₁ ≤ t := (le_max_left _ _).trans (le_max_right _ _)
 have htH : H + 2 ≤ t := (le_max_right _ _).trans (le_max_right _ _)
 obtain ⟨n, hn, i, j, hij, hi, hj⟩ := hT₀ t ht₀
 let x := M * n + v
 have hHn : H < n := by have := (Finset.mem_Ico.mp hn).1; nlinarith
 have hnx : n ≤ x := (Nat.le_mul_of_pos_left n hM).trans (Nat.le_add_right _ _)
 have hset (m c : ℕ) : (zbv0 m c K η t : Set ℕ) ⊆ E2 C := by
  intro u hu
  have hmem : u ∈ zd0 (zt0 η K t) (K * t)
    (m * (2 * t ^ 2) + c - 1) := by
   exact (Finset.mem_sdiff.mp hu).1
  apply zgP0 (zt0 η K t) C (K * t) _ _ _ hmem
  ·intro p hp
   exact ⟨(zM0 η K t p hp).1,
    (Nat.lt_succ_self C).trans_le (hlarge t ht₁ K hK p hp)⟩
  ·intro p hp
   exact zeL0 η K t p hK hp
 refine ⟨x, hHn.trans_le hnx, i, j, hij, ?_, ?_⟩
 ·have hid : A i * x + B i = A i * M * n + (A i * v + B i) := by dsimp only [x]; ring
  rw [hid]
  exact hset _ _ hi
 ·have hid : A j * x + B j = A j * M * n + (A j * v + B j) := by dsimp only [x]; ring
  rw [hid]
  exact hset _ _ hj
end Erdos964
end

end

theorem OMA.solution : OMA.R_Erdos946_erdos_946_variants_spiro_5040_R2_H1_R1_H4_R1.H2 := by
  unfold OMA.R_Erdos946_erdos_946_variants_spiro_5040_R2_H1_R1_H4_R1.H2
  intro h0 h1 h2 h3
  haveI : K_SL := ⟨h0⟩
  haveI : K_BV := ⟨h1⟩
  haveI : K_SAS := ⟨h2⟩
  haveI : K_UCM := ⟨h3⟩
  exact OMA.R_Erdos946_erdos_946_variants_spiro_5040_R2.ofPublishedTriplet Erdos964.admissible_semiprime_triples
