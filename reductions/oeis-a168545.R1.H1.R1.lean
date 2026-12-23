import OMAReductions.R_oeis_a168545_R1
import Mathlib.Tactic.IntervalCases
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Tactic.NormNum.LegendreSymbol
import Mathlib.NumberTheory.ArithmeticFunction.Moebius
import Mathlib.NumberTheory.LSeries.RiemannZeta
import Mathlib.NumberTheory.EulerProduct.Basic
import Mathlib.NumberTheory.LegendreSymbol.JacobiSymbol
import Mathlib.Data.Nat.Squarefree
import Mathlib.Data.Nat.ChineseRemainder
import Mathlib.NumberTheory.ArithmeticFunction.VonMangoldt
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FieldSimp

-- Reduction oeis-a168545.R1.H1.R1 of step oeis-a168545.R1.H1
-- Credit: @NotAnonymous33

/- Sum the von Mangoldt weights over the two progressions on the
interval [N,2N), N = D^4. Möbius inversion produces three disjoint
ranges. Below D (inclusive) both quadratics have the same complete
residue counts by reflection, and incomplete blocks cost at most D³
per polynomial. In the range with a small cofactor switch divisors.
The two remaining estimates imply total weight at least N.
The complete residue counts have an explicit product formula on
squarefree moduli. A comparison with zeta and the L-series for the
quadratic character modulo 29 gives an unconditional lower bound
for the small-divisor contribution along an unbounded sequence.
Only the middle divisors and the small cofactors remain open. -/

open Finset
namespace OMA.R_oeis_a168545_R1_H1_R1

/-- The integral of a periodic sequence over a complete period is
independent of where that period starts. -/
lemma shifted_period (f : ℕ → ℝ) (d : ℕ) (hf : ∀ i, f (i+d) = f i) (t : ℕ) :
    ∑ i ∈ range d, f (t+i) = ∑ i ∈ range d, f i := by
  induction t with
  | zero => simp
  | succ t ih =>
    have h := sum_range_succ (fun i => f (t+i)) d
    rw [sum_range_succ', hf, Nat.add_zero] at h
    simpa only [show ∀ i : ℕ, t+1+i = t+(i+1) by intro; omega] using
      (add_right_cancel h).trans ih

lemma partial_range {f : ℕ → ℝ} (hf : ∀ i, 0 ≤ f i ∧ f i ≤ 1) (n : ℕ) :
    0 ≤ ∑ i ∈ range n, f i ∧ ∑ i ∈ range n, f i ≤ (n : ℝ) := by
  constructor
  · exact sum_nonneg fun i _ => (hf i).1
  · simpa using sum_le_sum (s:=range n) (fun i _ => (hf i).2)

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/4669dde67fc63e1c1ae76325e54f72e71f049b96/reductions/mse-2615963.R3.lean#L55-L76 (via LTS Wiki)
-- Adapted block induction from the LTS Wiki lemma sum_range_mul_modEq.
/-- The error in any interval is bounded by one incomplete period. -/
lemma periodic_error {f : ℕ → ℝ} {d : ℕ} (hd : 0 < d)
    (hp : ∀ i, f (i+d) = f i) (hf : ∀ i, 0 ≤ f i ∧ f i ≤ 1) (n t : ℕ) :
    |(∑ i ∈ range n, f (t+i)) - (n : ℝ) * ((∑ i ∈ range d, f i) / d)| ≤ d := by
  let S := ∑ i ∈ range d, f i
  have blocks (q : ℕ) :
      (∑ i ∈ range (q*d), f (t+i)) = (q : ℝ) * S := by
    induction q with
    | zero => simp
    | succ q ih =>
      rw [Nat.succ_mul, sum_range_add, ih]
      simp only [← Nat.add_assoc t, shifted_period _ _ hp, Nat.cast_succ, S]
      ring
  let q := n/d
  let r := n%d
  have eqn : n = q*d + r := (Nat.div_add_mod' n d).symm
  have rd : (r : ℝ) ≤ d := by exact_mod_cast (Nat.mod_lt n hd).le
  have dp : 0 < (d : ℝ) := by exact_mod_cast hd
  have hs : 0 ≤ S ∧ S ≤ (d : ℝ) := partial_range hf d
  have hr := partial_range (f:=fun i => f (t+(q*d+i))) (fun _ => hf _) r
  have est : (r : ℝ) * (S/d) ≤ d := by
    exact (mul_le_of_le_one_right (by positivity) ((div_le_one dp).mpr hs.2)).trans rd
  have pos : 0 ≤ (r : ℝ) * (S/d) := mul_nonneg (by positivity) (div_nonneg hs.1 dp.le)
  have main : (n : ℝ) * (S/d) = (q : ℝ)*S + (r : ℝ)*(S/d) := by
    rw [eqn, Nat.cast_add, Nat.cast_mul, add_mul, mul_assoc, mul_div_cancel₀ _ dp.ne']
  change |(∑ i ∈ range n, f (t+i)) - (n : ℝ)*(S/d)| ≤ _
  rw [main, eqn, sum_range_add, blocks]
  exact abs_le.mpr ⟨by linarith [hr.1],by linarith [hr.2]⟩

lemma residue_error (b d : ℕ) (hb : b ≤ 1) (hd : 0 < d) (N : ℕ) :
    let F := fun k => 25*k^2+(23+4*b)*k+(5+2*b)
    let ρ := ∑ i ∈ range d, if d ∣ 25*i^2 + 23*i + 5 then (1 : ℝ) else 0
    |(∑ i ∈ range N, if d ∣ F (N+i) then (1 : ℝ) else 0) - (N : ℝ)*(ρ/d)| ≤ d := by
  intro F ρ
  let f := fun k => if d ∣ F k then (1 : ℝ) else 0
  have hp (i : ℕ) : f (i+d) = f i := by
    have eqn : F (i+d) = F i + d*(50*i + 25*d + (23+4*b)) := by unfold F; ring
    simp only [f, eqn, Nat.dvd_add_left (dvd_mul_right d _)]
  have same : (∑ i ∈ range d, f i) = ρ := by
    unfold ρ
    rcases Nat.eq_zero_or_pos b with he|he
    · subst b; simp [F,f]
    have h1 : b = 1 := by omega
    rw [← sum_range_reflect]
    apply sum_congr rfl
    intro i hi
    have heq : F (d-1-i) + d*25*d = 25*i^2 + 23*i + 5 + d*(50*(d-1-i)+27) := by
      have he : d = d-1-i+i+1 := by have := mem_range.mp hi; omega
      unfold F
      rw [h1]
      generalize hz : d-1-i = z at *
      rw [he]
      ring
    have iff : d ∣ F (d-1-i) ↔ d ∣ 25*i^2+23*i+5 := by
      rw [← Nat.dvd_add_left (show d ∣ d*25*d from dvd_mul_left _ _),heq,
        Nat.dvd_add_left (dvd_mul_right d _)]
    simp only [f, iff]
  rw [← same]
  exact periodic_error hd hp (by intro i; unfold f; split <;> norm_num) N N

lemma log_weight_le (d : ℕ) (hd : 0 < d) :
    |(ArithmeticFunction.moebius d : ℝ) * Real.log (d : ℝ)| ≤ (d : ℝ) := by
  have hu : |(ArithmeticFunction.moebius d : ℝ)| ≤ 1 := by
    exact_mod_cast (ArithmeticFunction.abs_moebius_le_one (n:=d))
  have hd1 : 1 ≤ (d : ℝ) := by exact_mod_cast hd
  rw [abs_mul, abs_of_nonneg (Real.log_nonneg hd1)]
  exact (mul_le_of_le_one_left (Real.log_nonneg hd1) hu).trans
    ((Real.log_le_sub_one_of_pos (by linarith)).trans (by linarith))

/-- For each polynomial the Möbius sum over divisors up to D is
within D³ of its complete-period main term. -/
lemma small_error {b : ℕ} (hb : b ≤ 1) (D N : ℕ) :
    let F := fun k => 25*k^2+(23+4*b)*k+(5+2*b)
    let w := fun d : ℕ => (ArithmeticFunction.moebius d : ℝ) * Real.log (d : ℝ)
    let ρ := fun d : ℕ => ∑ i ∈ range d, if d ∣ 25*i^2 + 23*i + 5 then (1 : ℝ) else 0
    |(∑ i ∈ range N, ∑ d ∈ (F (N+i)).divisors.filter (· ≤ D), w d) -
      (N : ℝ) * (∑ d ∈ Icc 1 D, w d * (ρ d / d))| ≤ (D : ℝ)^3 := by
  intro F w ρ
  let f := fun d i : ℕ => if d ∣ F (N+i) then (1 : ℝ) else 0
  have inner (i : ℕ) :
      ∑ d ∈ (F (N+i)).divisors.filter (· ≤ D), w d =
      ∑ d ∈ Icc 1 D, w d * f d i := by
    have hn : 0 < F (N+i) := by unfold F; omega
    have hs : (F (N+i)).divisors.filter (· ≤ D) =
        (Icc 1 D).filter (fun d => d ∣ F (N+i)) := by
      ext d
      simp only [mem_filter,Nat.mem_divisors,mem_Icc]
      constructor
      · rintro ⟨⟨h,_⟩,l⟩
        exact ⟨⟨Nat.pos_of_dvd_of_pos h hn,l⟩,h⟩
      · rintro ⟨⟨_,l⟩,h⟩
        exact ⟨⟨h,hn.ne'⟩,l⟩
    rw [hs,sum_filter]
    apply sum_congr rfl
    intro d _
    simp [f]
  simp_rw [inner]
  rw [sum_comm, mul_sum, ← sum_sub_distrib]
  refine le_trans (abs_sum_le_sum_abs _ _) ?_
  calc
    _ ≤ ∑ _d ∈ Icc 1 D, (D : ℝ) * D := by
      apply sum_le_sum
      intro d hd
      obtain ⟨hd,hD⟩ := mem_Icc.mp hd
      have le : (d : ℝ) ≤ D := by exact_mod_cast hD
      rw [← mul_sum, mul_left_comm (N : ℝ), ← mul_sub, abs_mul]
      exact mul_le_mul ((log_weight_le d hd).trans le)
        ((residue_error b d hb hd N).trans le) (abs_nonneg _) (by positivity)
    _ = (D : ℝ)^3 := by
      rw [sum_const, nsmul_eq_mul, Nat.card_Icc, Nat.add_sub_cancel]
      ring

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/4669dde67fc63e1c1ae76325e54f72e71f049b96/reductions/GoldbachConjecture.goldbach.R2.lean#L68-L85 (via LTS Wiki)
lemma vonMangoldt_divisor_split {m D : ℕ} :
    ArithmeticFunction.vonMangoldt m =
      -(∑ d ∈ m.divisors.filter (fun d => d ≤ D), (ArithmeticFunction.moebius d : ℝ) * Real.log (d : ℝ)) -
      (∑ d ∈ m.divisors.filter (fun d => D < d), (ArithmeticFunction.moebius d : ℝ) * Real.log (d : ℝ)) := by
  have h := @ArithmeticFunction.sum_moebius_mul_log_eq m
  have hsplit : ∑ d ∈ m.divisors, (ArithmeticFunction.moebius d : ℝ) * Real.log (d : ℝ) =
      (∑ d ∈ m.divisors.filter (fun d => d ≤ D), (ArithmeticFunction.moebius d : ℝ) * Real.log (d : ℝ)) +
      (∑ d ∈ m.divisors.filter (fun d => D < d), (ArithmeticFunction.moebius d : ℝ) * Real.log (d : ℝ)) := by
    have hs := Finset.sum_filter_add_sum_filter_not m.divisors (fun d => d ≤ D)
      (fun d => (ArithmeticFunction.moebius d : ℝ) * Real.log (d : ℝ))
    have hnot : m.divisors.filter (fun d => ¬d ≤ D) = m.divisors.filter (fun d => D < d) := by
      ext d; simp [not_le]
    rw [hnot] at hs
    exact hs.symm
  have h' : (∑ d ∈ m.divisors, (ArithmeticFunction.moebius d : ℝ) * Real.log (d : ℝ)) =
      -ArithmeticFunction.vonMangoldt m := by
    simpa [ArithmeticFunction.log_apply] using h
  linarith
/-- Switch divisors in the range with cofactor at most D. The two
short ranges do not overlap when D² < m. -/
lemma three_ranges (D m : ℕ) (hm : D^2 < m) :
    let w := fun d : ℕ => (ArithmeticFunction.moebius d : ℝ) * Real.log (d : ℝ)
    ArithmeticFunction.vonMangoldt m =
      -(∑ d ∈ m.divisors.filter (· ≤ D), w d) -
      (∑ d ∈ m.divisors.filter (fun d => D < d ∧ D < m/d), w d) -
      (∑ e ∈ m.divisors.filter (· ≤ D), w (m/e)) := by
  intro w
  have flip :
      (∑ e ∈ m.divisors.filter (· ≤ D), w (m/e)) =
      ∑ d ∈ m.divisors, if m/d ≤ D then w d else 0 := by
    rw [sum_filter, ← Nat.sum_div_divisors m (fun e => if e ≤ D then w (m/e) else 0)]
    apply sum_congr rfl
    intro d hd
    rw [Nat.div_div_self (Nat.dvd_of_mem_divisors hd) (by omega)]
  have split :
      (∑ d ∈ m.divisors.filter (fun d => D < d), w d) =
      (∑ d ∈ m.divisors.filter (fun d => D < d ∧ D < m/d), w d) +
      (∑ d ∈ m.divisors, if m/d ≤ D then w d else 0) := by
    rw [sum_filter, sum_filter, ← sum_add_distrib]
    apply sum_congr rfl
    intro d hd
    by_cases hc : m/d ≤ D
    · have h : D < d := by
        by_contra! hh
        have le := Nat.mul_le_mul hh hc
        rw [Nat.mul_div_cancel' (Nat.dvd_of_mem_divisors hd),← sq] at le
        omega
      simp [h,hc]
    · simp [hc, Nat.lt_of_not_ge hc]
  rw [flip, sub_sub, ← split]
  exact vonMangoldt_divisor_split

/-- Local factors for 25x²+23x+5. The discriminant is 29. -/
lemma prime_roots (p : ℕ) (hp : p.Prime) :
    (((range p).filter (fun i => p ∣ 25*i^2+23*i+5)).card : ℝ) =
      if p = 2 then 0 else if p = 5 then 1 else (jacobiSym 29 p : ℝ) + 1 := by
  by_cases h2 : p = 2
  · subst p
    rw [if_pos rfl, show ((range 2).filter (fun i => 2 ∣ 25*i^2+23*i+5)).card = 0 by decide]
    norm_num
  by_cases h5 : p = 5
  · subst p
    rw [if_neg h2, if_pos rfl, show ((range 5).filter (fun i => 5 ∣ 25*i^2+23*i+5)).card = 1 by decide]
    norm_num
  rw [if_neg h2,if_neg h5]
  let : Fact p.Prime := ⟨hp⟩
  have h50 : (50 : ZMod p) ≠ 0 := by
    have hn : ¬p ∣ 50 := by
      rw [show 50 = 2 * 5^2 by decide, hp.dvd_mul]
      exact fun h => h.elim (fun h => h2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp h))
        (fun h => h5 ((Nat.prime_dvd_prime_iff_eq hp (by decide)).mp (hp.dvd_of_dvd_pow h)))
    simpa only [Nat.cast_ofNat] using mt (ZMod.natCast_eq_zero_iff 50 p).mp hn
  have h100 : (100 : ZMod p) ≠ 0 := by
    have ht : (2 : ZMod p) ≠ 0 := fun h => h50 (by rw [show (50 : ZMod p) = 2 * 25 by norm_num, h, zero_mul])
    rw [show (100 : ZMod p) = 2 * 50 by norm_num]
    exact mul_ne_zero ht h50
  let g := fun i : ℕ => 50*(i : ZMod p)+23
  have good (i : ℕ) : p ∣ 25*i^2+23*i+5 ↔ g i ^ 2 = (29 : ℤ) := by
    rw [← ZMod.natCast_eq_zero_iff]
    push_cast
    rw [← mul_right_inj' h100, mul_zero]
    have eq : (g i)^2 = 100 * (25*(i : ZMod p)^2+23*i+5) + 29 := by unfold g; ring
    rw [eq,add_eq_right]
  have bij : ((range p).filter (fun i => p ∣ 25*i^2+23*i+5)).card =
      {x : ZMod p | x^2 = (29 : ℤ)}.toFinset.card := by
    refine card_bij (fun i _ => g i) ?_ ?_ ?_
    · intro i hi
      exact Set.mem_toFinset.mpr ((good i).mp (mem_filter.mp hi).2)
    · intro i hi j hj heq
      have e : (i : ZMod p) = (j : ZMod p) := mul_left_cancel₀ h50 (add_right_cancel heq)
      have he := congrArg ZMod.val e
      rwa [ZMod.val_natCast_of_lt (mem_range.mp (mem_filter.mp hi).1),
        ZMod.val_natCast_of_lt (mem_range.mp (mem_filter.mp hj).1)] at he
    · intro x hx
      let u := (x-23)/50
      have hu : g u.val = x := by
        unfold g
        rw [ZMod.natCast_zmod_val,show u = (x-23)/50 from rfl,mul_div_cancel₀ _ h50, sub_add_cancel]
      refine ⟨u.val,mem_filter.mpr ⟨mem_range.mpr (ZMod.val_lt u), (good _).mpr ?_⟩,hu⟩
      rw [hu]
      simpa using hx
  rw [bij,← jacobiSym.legendreSym.to_jacobiSym]
  exact_mod_cast legendreSym.card_sqrts p h2 29

lemma periodic {d : ℕ} (_hd : 0 < d) {i : ℕ} :
    d ∣ 25*i^2+23*i+5 ↔ d ∣ 25*(i%d)^2+23*(i%d)+5 := by
  have h := (Nat.mod_modEq i d).symm
  exact ((((h.pow 2).mul_left 25).add (h.mul_left 23)).add_right 5).dvd_iff (dvd_refl _)

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/4669dde67fc63e1c1ae76325e54f72e71f049b96/proofs/oeis-a358149.R1.H2.lean#L1384-L1457 (via LTS Wiki)
-- Adapted to a quadratic whose local root count varies with the prime.
lemma card_roots_squarefree {d : ℕ} (hd0 : 0 < d) (hsf : Squarefree d) :
    (((range d).filter (fun i => d ∣ 25*i^2+23*i+5)).card : ℝ) =
      ∏ p ∈ d.primeFactors, if p = 2 then 0 else if p = 5 then 1
        else (jacobiSym 29 p : ℝ) + 1 := by
  let F := fun i : ℕ => 25*i^2+23*i+5
  induction hd_card : d.primeFactors.card generalizing d with
  | zero =>
    have hd1 : d = 1 := by
      by_contra hne
      have hne' := Nat.nonempty_primeFactors.mpr (by omega : 1 < d)
      have := Finset.card_pos.mpr hne'
      omega
    subst hd1
    simp
  | succ k ih =>
    have hne : d.primeFactors.Nonempty := Finset.card_pos.mp (by omega)
    obtain ⟨p, hp⟩ := hne
    have hpr : p.Prime := Nat.prime_of_mem_primeFactors hp
    have hpd : p ∣ d := Nat.dvd_of_mem_primeFactors hp
    set q := d / p
    have hmul : p * q = d := Nat.mul_div_cancel' hpd
    have hq0 : 0 < q := Nat.div_pos (Nat.le_of_dvd hd0 hpd) hpr.pos
    have hqsf : Squarefree q := hsf.squarefree_of_dvd (Nat.div_dvd_of_dvd hpd)
    have hcop : p.Coprime q := by
      refine Nat.coprime_of_dvd fun l hl hlp hlq => ?_
      have : l * l ∣ d := by rw [← hmul]; exact mul_dvd_mul hlp hlq
      exact (Nat.squarefree_iff_prime_squarefree.mp hsf l hl) this
    have hpf_eq : d.primeFactors = insert p q.primeFactors := by
      rw [← hmul, Nat.primeFactors_mul hpr.ne_zero hq0.ne', hpr.primeFactors]
      ext l; simp
    have hp_not_q : p ∉ q.primeFactors := by
      intro hmem
      have : p ∣ q := Nat.dvd_of_mem_primeFactors hmem
      exact hpr.not_dvd_one (hcop.gcd_eq_one ▸ Nat.dvd_gcd (dvd_refl p) this)
    have hqcard : q.primeFactors.card = k := by
      rw [hpf_eq, Finset.card_insert_of_notMem hp_not_q] at hd_card
      omega
    have ihq := ih hq0 hqsf hqcard
    have ihp := prime_roots p hpr
    set Rd := (range d).filter (fun r => d ∣ F r)
    set Rp := (range p).filter (fun r => p ∣ F r)
    set Rq := (range q).filter (fun r => q ∣ F r)
    have hbij : Rd.card = (Rp ×ˢ Rq).card := by
      refine Finset.card_bij (fun r _ => (r % p, r % q)) ?_ ?_ ?_
      · intro r hr
        have hdr := (mem_filter.mp hr).2
        have hpr' : p ∣ F (r % p) := (periodic hpr.pos).mp (hpd.trans hdr)
        have hqr' : q ∣ F (r % q) := (periodic hq0).mp ((Nat.div_dvd_of_dvd hpd).trans hdr)
        exact mem_product.mpr ⟨mem_filter.mpr ⟨mem_range.mpr (Nat.mod_lt r hpr.pos), hpr'⟩,
          mem_filter.mpr ⟨mem_range.mpr (Nat.mod_lt r hq0), hqr'⟩⟩
      · intro r1 hr1 r2 hr2 heq
        have h1lt : r1 < p * q := hmul ▸ mem_range.mp (mem_filter.mp hr1).1
        have h2lt : r2 < p * q := hmul ▸ mem_range.mp (mem_filter.mp hr2).1
        have hp_eq : r1 ≡ r2 [MOD p] := congrArg Prod.fst heq
        have hq_eq : r1 ≡ r2 [MOD q] := congrArg Prod.snd heq
        have hpq_eq : r1 ≡ r2 [MOD p * q] := (Nat.modEq_and_modEq_iff_modEq_mul hcop).mp ⟨hp_eq, hq_eq⟩
        change r1 % (p * q) = r2 % (p * q) at hpq_eq
        rwa [Nat.mod_eq_of_lt h1lt, Nat.mod_eq_of_lt h2lt] at hpq_eq
      · intro ⟨a, b⟩ hab
        obtain ⟨ha, hb⟩ := mem_product.mp hab
        let c := Nat.chineseRemainder hcop a b
        have hc_lt : c.val < d := by rw [← hmul]; exact Nat.chineseRemainder_lt_mul hcop a b hpr.ne_zero hq0.ne'
        have hca : c.val % p = a := by
          have := c.property.1; change c.val % p = a % p at this
          rwa [Nat.mod_eq_of_lt (mem_range.mp (mem_filter.mp ha).1)] at this
        have hcb : c.val % q = b := by
          have := c.property.2; change c.val % q = b % q at this
          rwa [Nat.mod_eq_of_lt (mem_range.mp (mem_filter.mp hb).1)] at this
        have hpc : p ∣ F c.val := (periodic hpr.pos).mpr (by rw [hca]; exact (mem_filter.mp ha).2)
        have hqc : q ∣ F c.val := (periodic hq0).mpr (by rw [hcb]; exact (mem_filter.mp hb).2)
        have hdc : d ∣ F c.val := hmul ▸ hcop.mul_dvd_of_dvd_of_dvd hpc hqc
        exact ⟨c.val, mem_filter.mpr ⟨mem_range.mpr hc_lt, hdc⟩, Prod.ext hca hcb⟩
    unfold Rd Rp Rq F at hbij
    rw [hbij, Finset.card_product, Nat.cast_mul, ihp, ihq, hpf_eq, prod_insert hp_not_q]

open Filter Topology

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/4669dde67fc63e1c1ae76325e54f72e71f049b96/proofs/Erdos687.erdos_687.variants.maier_pomerance.R2.H1.R1.H1.R1.H2.R1.H4.R1.H4.R1.H1.R1.H3.R1.H1.R1.H2.lean#L17-L45 (via LTS Wiki)
-- One-sided adaptation of abel_aux allowing a finite exceptional prefix.
lemma abel_upper (a w : ℕ → ℝ) (B : ℝ) {T : ℕ}
    (hw : ∀ n, T ≤ n → w (n+1) ≤ w n)
    (hp : ∀ n, T ≤ n → 0 ≤ w n)
    (hA : ∀ n, T ≤ n → (∑ i ∈ Icc 1 n, a i) ≤ B)
    (N : ℕ) (hn : T ≤ N) :
    (∑ i ∈ Icc 1 N, a i * w i) ≤
      (∑ i ∈ Icc 1 T, a i * w i) + (B - ∑ i ∈ Icc 1 T, a i) * w T := by
  have aux : (∑ i ∈ Icc 1 N, a i * w i) + (B - ∑ i ∈ Icc 1 N, a i) * w N ≤
      (∑ i ∈ Icc 1 T, a i * w i) + (B - ∑ i ∈ Icc 1 T, a i) * w T := by
    induction N, hn using Nat.le_induction with
    | base => exact le_rfl
    | succ n h ih =>
      rw [sum_Icc_succ_top (by omega : 1 ≤ n+1),sum_Icc_succ_top (by omega : 1 ≤ n+1)]
      linarith only [ih, mul_le_mul_of_nonneg_left (hw n h) (sub_nonneg.mpr (hA n h))]
  exact (le_add_of_nonneg_right
    (mul_nonneg (sub_nonneg.mpr (hA N hn)) (hp N hn))).trans aux

lemma sum_Icc_limit {f : ℕ → ℝ} (hf : Summable f) (h0 : f 0 = 0) :
    Tendsto (fun N => ∑ i ∈ Icc 1 N, f i) atTop (𝓝 (∑' i, f i)) := by
  have eq (N : ℕ) : ∑ i ∈ Icc 1 N, f i = ∑ i ∈ range (N+1), f i := by
    rw [show Icc 1 N = (range (N+1)).erase 0 by ext i; simp; omega]
    simpa only [h0,add_zero] using sum_erase_add (range (N+1)) f (mem_range.mpr (Nat.succ_pos N))
  simp_rw [eq]
  exact hf.tendsto_sum_tsum_nat.comp (tendsto_add_atTop_nat 1)

lemma fp_deriv (a : ℕ → ℝ) (N : ℕ) (s : ℝ) :
    HasDerivAt (fun x : ℝ => ∑ n ∈ Icc 1 N, a n * (n : ℝ)^(-x))
      (∑ n ∈ Icc 1 N, -(a n * Real.log n / n) * (n : ℝ)^(1-s)) s := by
  apply HasDerivAt.fun_sum
  intro n hn
  have hn' : (0 : ℝ) < n := by exact_mod_cast (mem_Icc.mp hn).1
  have hd := ((hasDerivAt_id' s).neg.const_rpow hn').const_mul (a n)
  rw [show -(a n * Real.log n / n) * (n : ℝ)^(1-s) =
      a n * (Real.log n * (-1) * (n : ℝ)^(-s)) by
    rw [sub_eq_add_neg, Real.rpow_add hn', Real.rpow_one]
    field_simp]
  exact hd

lemma eventual_deriv_bound (a : ℕ → ℝ) {T : ℕ} (ht : 1 ≤ T)
    (ha : ∀ N ≥ T, (∑ n ∈ Icc 1 N, -(a n * Real.log n / n)) ≤ 2) :
    ∀ᶠ s : ℝ in 𝓝[>] 1, ∀ N ≥ T,
      (∑ n ∈ Icc 1 N, -(a n * Real.log n / n) * (n : ℝ)^(1-s)) ≤ 21/10 := by
  let f := fun n : ℕ => -(a n * Real.log n / n)
  let B := fun s : ℝ => (∑ n ∈ Icc 1 T, f n * (n : ℝ)^(1-s)) +
    (2 - ∑ n ∈ Icc 1 T, f n) * (T : ℝ)^(1-s)
  have c : Continuous B := by
    unfold B
    apply Continuous.add
    · apply continuous_finsetSum
      intro n hn
      have hn' : (0 : ℝ) < n := by exact_mod_cast (mem_Icc.mp hn).1
      exact continuous_const.mul ((Real.continuous_const_rpow hn'.ne').comp
        (continuous_const.sub continuous_id))
    · have ht' : (0 : ℝ) < T := by exact_mod_cast ht
      exact continuous_const.mul ((Real.continuous_const_rpow ht'.ne').comp
        (continuous_const.sub continuous_id))
  have eq : B 1 = 2 := by simp [B]
  have lim : Tendsto B (𝓝[>] 1) (𝓝 2) := by rw [← eq]; exact c.continuousAt.continuousWithinAt
  filter_upwards [self_mem_nhdsWithin,lim.eventually (gt_mem_nhds (by norm_num : (2:ℝ) < 21/10))]
    with s hs hB N hN
  have hs' : 1 < s := hs
  refine le_trans (abel_upper f (fun n => (n : ℝ)^(1-s)) 2 ?_ ?_ ha N hN) (le_of_lt hB)
  · intro n hn
    exact Real.rpow_le_rpow_of_nonpos (by exact_mod_cast (ht.trans hn : 0 < n))
      (by exact_mod_cast n.le_succ) (by linarith)
  · intros; positivity

/-- A lower bound for a Dirichlet series with a simple zero at 1 gives
large cutoffs for its logarithmically weighted partial sums. The
derivative argument only concerns finite sums. -/
lemma abel_large (a : ℕ → ℝ)
    (hs : ∀ s : ℝ, 1 < s → Summable (fun n : ℕ => a n * (n : ℝ)^(-s)))
    (hl : ∀ᶠ s : ℝ in 𝓝[>] 1,
      (53/25) * (s-1) ≤ (∑' n : ℕ, a n * (n : ℝ)^(-s)) ∧
      (∑' n : ℕ, a n * (n : ℝ)^(-s)) ≤ 100 * (s-1)) (T : ℕ) :
    ∃ D ≥ T, 2 ≤ (∑ n ∈ Icc 1 D, -(a n * Real.log n / n)) := by
  by_contra! h
  have hd := eventual_deriv_bound a (T:=T+1) (by omega)
    (fun N hN => (h N (by omega)).le)
  obtain ⟨v,hv,hprop⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp (hl.and hd)
  change 1 < v at hv
  obtain ⟨s,hs1,hsv⟩ := exists_between hv
  let u := 1 + (s-1)/10000
  have hu : 1 < u := by unfold u; linarith
  have hus : u < s := by unfold u; linarith
  have lim (x : ℝ) (hx : 1 < x) := sum_Icc_limit (hs x hx) (by
    simp [Real.zero_rpow (show -x ≠ 0 by linarith)])
  have up : (∑' n : ℕ, a n * (n : ℝ)^(-s)) - (∑' n : ℕ, a n * (n : ℝ)^(-u)) ≤
      21/10 * (s-u) := by
    apply le_of_tendsto ((lim s hs1).sub (lim u hu))
    filter_upwards [eventually_ge_atTop (T+1)] with N hN
    let f := fun x : ℝ => ∑ n ∈ Icc 1 N, a n * (n : ℝ)^(-x)
    let g := fun x : ℝ => ∑ n ∈ Icc 1 N, -(a n * Real.log n / n) * (n : ℝ)^(1-x)
    have der (x : ℝ) : HasDerivAt f (g x) x := fp_deriv a N x
    obtain ⟨x,hx,hxg⟩ := exists_hasDerivAt_eq_slope f g hus
      (fun y _ => (der y).continuousAt.continuousWithinAt) (fun y _ => der y)
    have le : g x ≤ 21/10 :=
      (hprop (show x ∈ Set.Ioo 1 v from ⟨hu.trans hx.1,hx.2.trans hsv⟩)).2 N hN
    rw [hxg] at le
    exact (div_le_iff₀ (sub_pos.mpr hus)).mp le
  have low := (hprop (show s ∈ Set.Ioo 1 v from ⟨hs1,hsv⟩)).1.1
  have early := (hprop (show u ∈ Set.Ioo 1 v from ⟨hu,hus.trans hsv⟩)).1.2
  unfold u at up early
  linarith only [hs1, up, low, early]

lemma chi29_partials (χ : ℕ → ℝ) (hc : ∀ n, χ n = (jacobiSym n 29 : ℝ)) :
    (∀ N : ℕ, |∑ i ∈ Icc 1 N, χ i| ≤ 3) ∧ (∑ i ∈ Icc 1 29, χ i) = 0 := by
  let vals : List ℤ := [0,1,0,-1,0,1,2,3,2,3,2,1,0,1,0,-1,0,-1,-2,-3,-2,-3,-2,-1,0,1,0,-1,0]
  let A := fun n : ℕ => ((vals[n%29]?.getD 0 : ℤ) : ℝ)
  have ha (n : ℕ) (hn : n ≤ 28) : A (n+1) = A n + χ (n+1) := by
    rw [hc]
    interval_cases n <;> norm_num [A, vals, List.getElem?_cons_succ]
  have shift (n : ℕ) : χ (n%29+1) = χ (n+1) := by
    rw [hc,hc]
    congr 1
    apply jacobiSym.mod_left'
    push_cast
    omega
  have eq (N : ℕ) : (∑ i ∈ Icc 1 N, χ i) = A N := by
    induction N with
    | zero => simp [A,vals]
    | succ N ih =>
      rw [sum_Icc_succ_top (by omega : 1 ≤ N+1), ih, ← shift N]
      have h := ha (N%29) (by omega)
      simpa only [A, show (N%29+1)%29 = (N+1)%29 by omega, Nat.mod_mod] using h.symm
  constructor
  · intro N
    rw [eq]
    have aux (n : ℕ) (hn : n ≤ 28) : |A n| ≤ 3 := by
      interval_cases n <;> norm_num [A,vals,List.getElem?_cons_succ]
    simpa only [A,Nat.mod_mod] using aux (N%29) (by omega)
  · rw [eq]; norm_num [A,vals]

lemma chi29_prefix (χ : ℕ → ℝ) (hc : ∀ n, χ n = (jacobiSym n 29 : ℝ)) :
    60/100 < ∑ i ∈ Icc 1 29, χ i * (i : ℝ)^(-(1 : ℝ)) ∧
    (∑ i ∈ Icc 1 29, χ i * (i : ℝ)^(-(1 : ℝ))) < 61/100 := by
  rw [show Icc 1 29 = (range 30).erase 0 by ext i; simp; omega]
  have eq := sum_erase_add (range 30) (fun i : ℕ => χ i * (i : ℝ)^(-(1 : ℝ)))
    (show 0 ∈ range 30 by decide)
  simp only [Nat.cast_zero,Real.rpow_neg_one,inv_zero,mul_zero,add_zero] at eq
  simp only [Real.rpow_neg_one,eq]
  norm_num [sum_range_succ,hc]

lemma chi29_control (χ : ℕ → ℝ) (hc : ∀ n, χ n = (jacobiSym n 29 : ℝ)) :
    ∀ᶠ s : ℝ in 𝓝[>] 1, (∀ N : ℕ, 29 ≤ N →
      (2/5 : ℝ) ≤ (∑ i ∈ Icc 1 N, χ i * (i : ℝ)^(-s)) ∧
      (∑ i ∈ Icc 1 N, χ i * (i : ℝ)^(-s)) ≤ 72/100) := by
  let S := fun s : ℝ => ∑ i ∈ Icc 1 29, χ i * (i : ℝ)^(-s)
  have c : Continuous S := by
    apply continuous_finsetSum
    intro i hi
    have pos : 0 < (i : ℝ) := by exact_mod_cast (mem_Icc.mp hi).1
    exact continuous_const.mul ((Real.continuous_const_rpow pos.ne').comp continuous_id.neg)
  obtain ⟨hlo,hhi⟩ := chi29_prefix χ hc
  have lim : Tendsto S (𝓝[>] 1) (𝓝 (S 1)) := c.continuousAt.continuousWithinAt
  have ok : ∀ᶠ s : ℝ in 𝓝[>] 1, S s ∈ Set.Ioo (60/100) (61/100) :=
    lim.eventually (Ioo_mem_nhds hlo hhi)
  obtain ⟨hb,h29⟩ := chi29_partials χ hc
  filter_upwards [ok,self_mem_nhdsWithin] with s hs h1 N hN
  have h1' : 1 < s := h1
  let w := fun n : ℕ => (n : ℝ)^(-s)
  have hw (n : ℕ) (hn : 29 ≤ n) : w (n+1) ≤ w n :=
    Real.rpow_le_rpow_of_nonpos (by exact_mod_cast (show 0 < n by omega))
      (by exact_mod_cast n.le_succ) (by linarith)
  have hp (n : ℕ) (_ : 29 ≤ n) : 0 ≤ w n := by unfold w; positivity
  have h29w : w 29 ≤ 1/29 := by
    calc
      w 29 ≤ ((29 : ℕ) : ℝ)^(-(1:ℝ)) :=
        Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
      _ = _ := by norm_num [Real.rpow_neg_one]
  have pos := abel_upper χ w 3 hw hp (fun n _ => (abs_le.mp (hb n)).2) N hN
  have neg := abel_upper (fun i => -χ i) w 3 hw hp (fun n _ => by
    rw [sum_neg_distrib]; linarith [(abs_le.mp (hb n)).1]) N hN
  rw [h29] at pos
  simp only [neg_mul,sum_neg_distrib,h29] at neg
  change 60/100 < S s ∧ S s < 61/100 at hs
  unfold S at hs
  unfold w at pos neg h29w
  simp only [neg_zero,sub_zero,Nat.cast_ofNat] at pos neg h29w
  constructor <;> linarith! only [hs.1,hs.2,pos,neg,h29w]

lemma prime_product_growth (r : ℕ → ℝ) (hr : ∀ p : ℕ, p.Prime → |r p| ≤ 2)
    (a : ℕ → ℝ) (ha : ∀ n : ℕ, a n =
      (ArithmeticFunction.moebius n : ℝ) * ∏ p ∈ n.primeFactors, r p)
    (t : ℝ) (ht : 0 < t) :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, |a n| ≤ C * (n : ℝ)^t := by
  have lim : Tendsto (fun p : ℕ => (p : ℝ)^t) atTop atTop :=
    (tendsto_rpow_atTop ht).comp tendsto_natCast_atTop_atTop
  obtain ⟨k,hk⟩ := eventually_atTop.1 (lim.eventually (eventually_ge_atTop 2))
  refine ⟨2^k,by positivity,?_⟩
  intro n
  by_cases hn : n = 0
  · simp [hn,ha, Real.zero_rpow ht.ne']
  have key (p : ℕ) (hp : p ∈ n.primeFactors) :
      |r p| ≤ (if p < k then (2 : ℝ) else 1) * (p : ℝ)^t := by
    apply (hr p (Nat.prime_of_mem_primeFactors hp)).trans
    split
    · have h1 : (1 : ℝ) ≤ p := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).one_le
      exact le_mul_of_one_le_right (by norm_num) (Real.one_le_rpow h1 ht.le)
    · rw [one_mul]; exact hk p (by omega)
  have hq : |(ArithmeticFunction.moebius n : ℝ)| ≤ 1 :=
    by exact_mod_cast (ArithmeticFunction.abs_moebius_le_one (n:=n))
  rw [ha, abs_mul, Finset.abs_prod]
  apply le_trans (mul_le_of_le_one_left (by positivity) hq)
  refine (prod_le_prod (fun _ _ => abs_nonneg _) key).trans ?_
  rw [prod_mul_distrib, ← prod_filter, prod_const,
    Real.finsetProd_rpow _ _ (by intros; positivity), ← Nat.cast_prod]
  apply mul_le_mul _ _ (by positivity) (by positivity)
  · apply pow_le_pow_right₀ (by norm_num)
    have small : n.primeFactors.filter (· < k) ⊆ range k :=
      fun _ h => mem_range.mpr (mem_filter.mp h).2
    exact (card_le_card small).trans_eq (card_range _)
  · apply Real.rpow_le_rpow (by positivity) _ ht.le
    exact_mod_cast Nat.le_of_dvd (Nat.pos_of_ne_zero hn) n.prod_primeFactors_dvd

lemma coeff_summable (r : ℕ → ℝ) (hr : ∀ p : ℕ, p.Prime → |r p| ≤ 2)
    (a : ℕ → ℝ) (ha : ∀ n : ℕ, a n =
      (ArithmeticFunction.moebius n : ℝ) * ∏ p ∈ n.primeFactors, r p)
    (s : ℝ) (hs : 1 < s) : Summable (fun n : ℕ => a n * (n : ℝ)^(-s)) := by
  let t := (s-1)/2
  obtain ⟨C,hC,hbound⟩ := prime_product_growth r hr a ha t (by unfold t; linarith)
  have H := (Real.summable_nat_rpow.mpr (show t + -s < -1 by unfold t; linarith)).mul_left C
  apply Summable.of_norm_bounded H
  intro n
  by_cases hn : n = 0
  · simp [hn, ha, Real.zero_rpow (show t + -s ≠ 0 by unfold t;linarith)]
  have npos : (0 : ℝ) < n := by exact_mod_cast (Nat.pos_of_ne_zero hn)
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (Real.rpow_nonneg npos.le _),
    Real.rpow_add npos, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right (hbound n) (by positivity)

lemma coeff_euler (r : ℕ → ℝ) (hr : ∀ p : ℕ, p.Prime → |r p| ≤ 2)
    (a : ℕ → ℝ) (ha : ∀ n : ℕ, a n =
      (ArithmeticFunction.moebius n : ℝ) * ∏ p ∈ n.primeFactors, r p)
    (s : ℝ) (hs : 1 < s) :
    Tendsto (fun N : ℕ => ∏ p ∈ N.primesBelow, (1 - r p * (p:ℝ)^(-s)))
      atTop (𝓝 (∑' n : ℕ, a n * (n : ℝ)^(-s))) := by
  let f := fun n : ℕ => a n * (n : ℝ)^(-s)
  have f1 : f 1 = 1 := by simp [f,ha]
  have f0 : f 0 = 0 := by simp [f,ha]
  have fm {m n : ℕ} (hc : m.Coprime n) : f (m*n) = f m * f n := by
    simp only [f,ha,ArithmeticFunction.isMultiplicative_moebius.map_mul_of_coprime hc,
      hc.primeFactors_mul,prod_union hc.disjoint_primeFactors,Int.cast_mul,Nat.cast_mul,
      Real.mul_rpow (Nat.cast_nonneg _) (Nat.cast_nonneg _)]
    ring
  have local_eq (p : ℕ) (hp : p.Prime) :
      (∑' e : ℕ, f (p^e)) = 1 - r p * (p:ℝ)^(-s) := by
    refine (tsum_eq_sum (s:=range 2) ?_).trans ?_
    · intro e he
      have h : 2 ≤ e := Nat.le_of_not_gt (fun t => he (mem_range.mpr t))
      simp [f,ha,ArithmeticFunction.moebius_apply_prime_pow hp (by omega : e ≠ 0),
        show e ≠ 1 by omega]
    · rw [sum_range_succ,sum_range_one,pow_zero,f1,pow_one]
      simp [f,ha,hp.primeFactors,ArithmeticFunction.moebius_apply_prime hp,sub_eq_add_neg]
  have tsum : Summable (fun n => ‖f n‖) := (coeff_summable r hr a ha s hs).norm
  refine (EulerProduct.eulerProduct f1 fm tsum f0).congr' (Eventually.of_forall ?_)
  intro N
  exact prod_congr rfl fun p hp => local_eq p (Nat.prime_of_mem_primesBelow hp)

lemma zeta_real_limit :
    Tendsto (fun s : ℝ => (s-1) * ∑' n : ℕ, (n : ℝ)^(-s))
      (𝓝[>] 1) (𝓝 1) := by
  have t : Tendsto (fun s : ℝ => (s : ℂ)) (𝓝[>] 1) (𝓝[≠] 1) := by
    apply tendsto_nhdsWithin_iff.mpr
    constructor
    · simpa [ContinuousWithinAt] using (Complex.continuous_ofReal.continuousAt (x:=(1:ℝ))).continuousWithinAt
        (s:=Set.Ioi (1:ℝ))
    · filter_upwards [self_mem_nhdsWithin] with s hs
      have h : 1 < s := hs
      simpa using (ne_of_gt h)
  have lim := Complex.continuous_re.continuousAt.tendsto.comp (riemannZeta_residue_one.comp t)
  rw [Complex.one_re] at lim
  refine lim.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with s hs
  have h : 1 < s := hs
  have z : riemannZeta s = ((∑' n : ℕ, (n : ℝ)^(-s) : ℝ) : ℂ) := by
    rw [zeta_eq_tsum_one_div_nat_cpow (by simpa using h : 1 < (s:ℂ).re),Complex.ofReal_tsum]
    apply tsum_congr
    intro n
    rw [Real.rpow_neg (by positivity),Complex.ofReal_inv,Complex.ofReal_cpow (by positivity)]
    simp
  change Complex.re (((s : ℂ) - 1) * riemannZeta s) = _
  rw [z]
  simp

lemma ordinary_euler (s : ℝ) (hs : 1 < s) :
    Tendsto (fun N : ℕ => ∏ p ∈ N.primesBelow, (1 - (p:ℝ)^(-s))⁻¹)
      atTop (𝓝 (∑' n : ℕ, (n : ℝ)^(-s))) := by
  let u : ℕ →*₀ ℝ :=
    { toFun := fun n => (n : ℝ)^(-s)
      map_zero' := by simp [Real.zero_rpow (by linarith : -s ≠ 0)]
      map_one' := by simp
      map_mul' := by
        intro m n
        rw [Nat.cast_mul,Real.mul_rpow (by positivity) (by positivity)] }
  have su : Summable (fun n => ‖u n‖) := (Real.summable_nat_rpow.mpr (by linarith : -s < -1)).norm
  exact EulerProduct.eulerProduct_completely_multiplicative su

lemma character_euler (χ : ℕ → ℝ) (hc : ∀ n, χ n = (jacobiSym n 29 : ℝ))
    (s : ℝ) (hs : 1 < s) :
    Summable (fun n : ℕ => χ n * (n : ℝ)^(-s)) ∧
    Tendsto (fun N : ℕ => ∏ p ∈ N.primesBelow, (1 - χ p * (p:ℝ)^(-s))⁻¹)
      atTop (𝓝 (∑' n : ℕ, χ n * (n : ℝ)^(-s))) := by
  let u : ℕ →*₀ ℝ :=
    { toFun := fun n => χ n * (n : ℝ)^(-s)
      map_zero' := by simp [Real.zero_rpow (by linarith : -s ≠ 0)]
      map_one' := by simp [hc]
      map_mul' := by
        intro m n
        simp only [hc,Nat.cast_mul,jacobiSym.mul_left,Int.cast_mul,
          Real.mul_rpow (Nat.cast_nonneg _) (Nat.cast_nonneg _)]
        ring }
  have su : Summable (fun n => u n) := by
    apply Summable.of_norm_bounded (Real.summable_nat_rpow.mpr (by linarith : -s < -1))
    intro n
    change ‖χ n * (n : ℝ)^(-s)‖ ≤ _
    rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _)]
    apply mul_le_of_le_one_left (by positivity)
    rcases jacobiSym.trichotomy n 29 with h|h|h <;> norm_num [hc,h]
  exact ⟨su,EulerProduct.eulerProduct_completely_multiplicative su.norm⟩

lemma ratio_bounds (P x y : ℝ) (hp : 7 ≤ P) (h0 : 0 ≤ x) (hx : x ≤ P⁻¹)
    (hy0 : -1 ≤ y) (hy : y ≤ 1) :
    let R := (1-(y+1)*x)*(1-x)⁻¹*(1-y*x)⁻¹
    let c := 1 - (1/(P-1))^2
    c ≤ R ∧ c*R ≤ 1 := by
  intro R c
  have hp0 : 0 < P := by linarith
  have hp1 : 0 < P-1 := by linarith
  have hpx : x*P ≤ 1 := (le_div_iff₀ hp0).mp (by simpa using hx)
  have hx1 : 0 < 1-x := by nlinarith
  have hy1 : 1-x ≤ 1-y*x := by nlinarith
  let den := (1-x)*(1-y*x)
  have hden : 0 < den := mul_pos hx1 (hx1.trans_le hy1)
  have eq : R = 1 - y*x^2 / den := by
    have hpos := hx1.trans_le hy1
    unfold R den
    field_simp
    ring
  have haux : x^2 ≤ (1/(P-1))^2 * den := by
    rw [div_pow, one_pow, div_mul_eq_mul_div, one_mul, le_div_iff₀ (by positivity), ← mul_pow]
    calc
      _ ≤ (1-x)^2 := pow_le_pow_left₀ (by positivity) (by linarith) _
      _ ≤ den := by unfold den; rw [sq]; exact mul_le_mul_of_nonneg_left hy1 hx1.le
  have upper : y*x^2/den ≤ (1/(P-1))^2 :=
    (div_le_iff₀ hden).mpr ((mul_le_of_le_one_left (sq_nonneg _) hy).trans haux)
  have lower : -(1/(P-1))^2 ≤ y*x^2/den := by
    rw [le_div_iff₀ hden,neg_mul]
    nlinarith only [haux,mul_le_mul_of_nonneg_right hy0 (sq_nonneg x)]
  have h1 : c ≤ R := by rw [eq]; unfold c; linarith
  have hc : 0 ≤ c := by
    have hr : 1/(P-1) ≤ 1 := (div_le_one hp1).mpr (by linarith)
    unfold c
    nlinarith [show 0 ≤ 1/(P-1) by positivity]
  refine ⟨h1,?_⟩
  have h2 : R ≤ 1 + (1/(P-1))^2 := by rw [eq]; linarith
  apply (mul_le_mul_of_nonneg_left h2 hc).trans
  unfold c
  nlinarith [sq_nonneg ((1/(P-1))^2)]

lemma ratio_product (R : ℕ → ℝ)
    (ini : 186/100 ≤ ∏ p ∈ Nat.primesBelow 7, R p)
    (ini' : (∏ p ∈ Nat.primesBelow 7, R p) ≤ 2)
    (hr : ∀ p : ℕ, 7 ≤ p → p.Prime →
      (1 - (1/((p:ℝ)-1))^2 ≤ R p ∧ (1 - (1/((p:ℝ)-1))^2)*R p ≤ 1))
    (N : ℕ) (hN : 7 ≤ N) :
    31/20 ≤ ∏ p ∈ N.primesBelow, R p ∧ (∏ p ∈ N.primesBelow, R p) ≤ 3 := by
  let C := fun n : ℕ => 5/6 * ((n:ℝ)-1)/((n:ℝ)-2)
  let P := fun n : ℕ => ∏ p ∈ n.primesBelow, R p
  have lo (n : ℕ) (hn : 7 ≤ n) : 5/6 ≤ C n := by
    have hh : (7:ℝ) ≤ n := by exact_mod_cast hn
    unfold C
    rw [le_div_iff₀ (by linarith)]
    linarith
  have aux : 186/100 * C N ≤ P N ∧ C N * P N ≤ 2 := by
    induction N, hN using Nat.le_induction with
    | base => simpa [show C 7 = 1 by norm_num [C],P] using And.intro ini ini'
    | succ n hn ih =>
      have hh : (7:ℝ) ≤ n := by exact_mod_cast hn
      let c := 1 - (1/((n:ℝ)-1))^2
      have cp : C (n+1) = C n * c := by
        unfold C c
        push_cast
        rw [show (n:ℝ)+1-2=n-1 by ring]
        have d1 : 0 < (n : ℝ) - 1 := by linarith
        have d2 : 0 < (n : ℝ) - 2 := by linarith
        field_simp
        ring
      let r := if n.Prime then R n else 1
      have rp : P (n+1) = P n * r := by
        unfold P r
        rw [Nat.primesBelow_succ]
        split
        · rw [prod_insert (by simp [Nat.mem_primesBelow]),mul_comm]
        · rw [mul_one]
      have cr : c ≤ r ∧ c*r ≤ 1 := by
        unfold r
        split
        · exact hr n hn (by assumption)
        · have h : c ≤ 1 := sub_le_self _ (sq_nonneg _)
          exact ⟨h,by rwa [mul_one]⟩
      have hc : 0 ≤ c := by
        have e : 1/((n:ℝ)-1) ≤ 1 := (div_le_one (by linarith : 0 < (n:ℝ)-1)).mpr (by linarith)
        unfold c
        nlinarith [show 0 ≤ 1/((n:ℝ)-1) from div_nonneg (by norm_num) (by linarith)]
      have ha : 0 ≤ C n := (by norm_num : (0:ℝ) ≤ 5/6).trans (lo n hn)
      have hb : 0 ≤ P n := (mul_nonneg (by norm_num : (0:ℝ) ≤ 186/100) ha).trans ih.1
      rw [cp,rp,← mul_assoc (186/100),mul_mul_mul_comm (C n)]
      exact ⟨mul_le_mul ih.1 cr.1 hc hb,
        (mul_le_of_le_one_right (mul_nonneg ha hb) cr.2).trans ih.2⟩
  have l := lo N hN
  have p : 31/20 ≤ P N := by linarith [aux.1]
  exact ⟨p,by change P N ≤ _; nlinarith [aux.2]⟩

lemma ratio_initial (r χ : ℕ → ℝ)
    (hr : ∀ p, r p = if p = 2 then 0 else if p = 5 then 1 else (jacobiSym 29 p : ℝ)+1)
    (hc : ∀ p, χ p = (jacobiSym p 29 : ℝ)) :
    let R := fun s : ℝ => fun p : ℕ =>
      (1-r p * (p:ℝ)^(-s)) * (1-(p:ℝ)^(-s))⁻¹ * (1-χ p * (p:ℝ)^(-s))⁻¹
    ∀ᶠ s : ℝ in 𝓝[>] 1, 186/100 ≤ ∏ p ∈ Nat.primesBelow 7, R s p ∧
      (∏ p ∈ Nat.primesBelow 7, R s p) ≤ 2 := by
  intro R
  have key : Nat.primesBelow 7 = {2,3,5} := by decide
  have lim : Tendsto (fun s => ∏ p ∈ Nat.primesBelow 7, R s p)
      (𝓝[>] (1:ℝ)) (𝓝 (∏ p ∈ Nat.primesBelow 7, R 1 p)) := by
    apply tendsto_finsetProd
    intro p hp
    have h : 1 < (p:ℝ) := by exact_mod_cast (Nat.prime_of_mem_primesBelow hp).one_lt
    have hpow : Tendsto (fun s : ℝ => (p:ℝ)^(-s)) (𝓝[>] 1) (𝓝 ((p:ℝ)^(-(1:ℝ)))) :=
      ((Real.continuous_const_rpow (show (p:ℝ) ≠ 0 by linarith)).comp
        continuous_id.neg).continuousAt.continuousWithinAt
    have h1 : 1-(p:ℝ)^(-(1:ℝ)) ≠ 0 := by
      rw [Real.rpow_neg_one]; exact (sub_pos.mpr (inv_lt_one_of_one_lt₀ h)).ne'
    have h2 : 1-χ p * (p:ℝ)^(-(1:ℝ)) ≠ 0 := by
      rw [key] at hp
      simp only [mem_insert,mem_singleton] at hp
      rcases hp with rfl|rfl|rfl <;> norm_num [hc,Real.rpow_neg_one]
    exact ((tendsto_const_nhds.sub (tendsto_const_nhds.mul hpow)).mul
       ((tendsto_const_nhds.sub hpow).inv₀ h1)).mul
       ((tendsto_const_nhds.sub (tendsto_const_nhds.mul hpow)).inv₀ h2)
  have val : (∏ p ∈ Nat.primesBelow 7, R 1 p) = 15/8 := by
    rw [key]
    norm_num [R,hr,hc,Real.rpow_neg_one]
  rw [val] at lim
  filter_upwards [lim.eventually (Ioo_mem_nhds (by norm_num : (186:ℝ)/100 < 15/8)
    (by norm_num : (15:ℝ)/8 < 2))] with s hs
  exact ⟨hs.1.le,hs.2.le⟩

lemma ratio_tail (r χ : ℕ → ℝ)
    (hr : ∀ p, r p = if p = 2 then 0 else if p = 5 then 1 else (jacobiSym 29 p : ℝ)+1)
    (hc : ∀ p, χ p = (jacobiSym p 29 : ℝ)) (s : ℝ) (hs : 1 < s)
    (p : ℕ) (hp : 7 ≤ p) (prime : p.Prime) :
    let R := (1-r p * (p:ℝ)^(-s)) * (1-(p:ℝ)^(-s))⁻¹ * (1-χ p * (p:ℝ)^(-s))⁻¹
    (1 - (1/((p:ℝ)-1))^2 ≤ R ∧ (1 - (1/((p:ℝ)-1))^2)*R ≤ 1) := by
  let : Fact p.Prime := ⟨prime⟩
  let : Fact (Nat.Prime 29) := ⟨by decide⟩
  have e : r p = χ p + 1 := by
    rw [hr,if_neg (by omega : p ≠ 2),if_neg (by omega : p ≠ 5),hc,
      ← jacobiSym.legendreSym.to_jacobiSym,← jacobiSym.legendreSym.to_jacobiSym]
    have eq := legendreSym.quadratic_reciprocity_one_mod_four
      (by decide : 29%4=1) (show p ≠ 2 by omega)
    norm_num at eq
    rw [eq]
  dsimp only
  rw [e]
  have h : 7 ≤ (p : ℝ) := by exact_mod_cast hp
  have hx : (p:ℝ)^(-s) ≤ (p:ℝ)⁻¹ := by
    rw [← Real.rpow_neg_one]
    exact Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
  apply ratio_bounds _ _ _ h (by positivity) hx
  all_goals rcases jacobiSym.trichotomy p 29 with a|a|a <;> norm_num [hc,a]

lemma normalized_bounds (Y Z L : ℝ)
    (hz : 99/100 < Z ∧ Z < 101/100)
    (hl : 2/5 ≤ L ∧ L ≤ 72/100)
    (h : 31/20 ≤ Y*Z*L ∧ Y*Z*L ≤ 3) :
    (53/25) ≤ Y ∧ Y ≤ 100 := by
  have lo : 99/100 * (2/5) ≤ Z*L :=
    mul_le_mul hz.1.le hl.1 (by norm_num) (by linarith [hz.1])
  have hi : Z*L ≤ 101/100 * (72/100) :=
    mul_le_mul hz.2.le hl.2 (by linarith [hl.1]) (by norm_num)
  have pos : 0 < Z*L := by linarith
  constructor
  · by_contra! c
    have := mul_lt_mul_of_pos_right c pos
    linarith only [this,h.1,hi]
  · by_contra! c
    have := mul_lt_mul_of_pos_right c pos
    linarith only [this,h.2,lo]

lemma series_bounds (r χ : ℕ → ℝ)
    (hr : ∀ p, r p = if p = 2 then 0 else if p = 5 then 1 else (jacobiSym 29 p : ℝ)+1)
    (hc : ∀ p, χ p = (jacobiSym p 29 : ℝ))
    (hr' : ∀ p : ℕ, p.Prime → |r p| ≤ 2)
    (a : ℕ → ℝ) (ha : ∀ n : ℕ, a n =
      (ArithmeticFunction.moebius n : ℝ) * ∏ p ∈ n.primeFactors, r p) :
    ∀ᶠ s : ℝ in 𝓝[>] 1,
      (53/25) * (s-1) ≤ (∑' n : ℕ, a n * (n : ℝ)^(-s)) ∧
      (∑' n : ℕ, a n * (n : ℝ)^(-s)) ≤ 100 * (s-1) := by
  have init := ratio_initial r χ hr hc
  dsimp only at init
  filter_upwards [init, chi29_control χ hc, self_mem_nhdsWithin,
    zeta_real_limit.eventually (Ioo_mem_nhds (by norm_num : (99:ℝ)/100 < 1)
      (by norm_num : (1:ℝ) < 101/100))] with s hinit hl hs hz
  have hs1 : 1 < s := hs
  let Y := ∑' n : ℕ, a n * (n:ℝ)^(-s)
  let Z := ∑' n : ℕ, (n:ℝ)^(-s)
  let L := ∑' n : ℕ, χ n * (n:ℝ)^(-s)
  let R := fun p : ℕ => (1-r p * (p:ℝ)^(-s)) * (1-(p:ℝ)^(-s))⁻¹ *
    (1-χ p * (p:ℝ)^(-s))⁻¹
  obtain ⟨summ,el⟩ := character_euler χ hc s hs1
  have limL := sum_Icc_limit summ (by simp [Real.zero_rpow (by linarith : -s ≠ 0)])
  have hL : 2/5 ≤ L ∧ L ≤ 72/100 := by
    constructor
    · apply ge_of_tendsto limL
      exact (eventually_ge_atTop 29).mono fun N hN => (hl N hN).1
    · apply le_of_tendsto limL
      exact (eventually_ge_atTop 29).mono fun N hN => (hl N hN).2
  have lim : Tendsto (fun N : ℕ => ∏ p ∈ N.primesBelow, R p)
      atTop (𝓝 (Y*Z*L)) := by
    simp only [R,prod_mul_distrib]
    exact ((coeff_euler r hr' a ha s hs1).mul (ordinary_euler s hs1)).mul el
  have pp (N : ℕ) (hN : 7 ≤ N) :=
    ratio_product R hinit.1 hinit.2 (ratio_tail r χ hr hc s hs1) N hN
  have hP : 31/20 ≤ Y*Z*L ∧ Y*Z*L ≤ 3 := by
    constructor
    · exact ge_of_tendsto lim ((eventually_ge_atTop 7).mono fun N hN => (pp N hN).1)
    · exact le_of_tendsto lim ((eventually_ge_atTop 7).mono fun N hN => (pp N hN).2)
  have eq : Y / (s-1) * ((s-1) * Z) * L = Y * Z * L := by
    rw [← mul_assoc (Y / (s-1)), div_mul_cancel₀ _ (sub_pos.mpr hs1).ne']
  have B := normalized_bounds (Y / (s-1)) ((s-1)*Z) L hz hL (by rw [eq]; exact hP)
  exact ⟨(le_div_iff₀ (sub_pos.mpr hs1)).mp B.1, (div_le_iff₀ (sub_pos.mpr hs1)).mp B.2⟩

/-- The small-divisor main term is at least 2 for arbitrarily large cutoffs. -/
lemma complete_mean : ∀ T : ℕ, ∃ D : ℕ, T ≤ D ∧
    (∑ d ∈ Icc 1 D, (ArithmeticFunction.moebius d : ℝ) * Real.log (d : ℝ) *
        ((∏ p ∈ d.primeFactors, if p = 2 then 0 else if p = 5 then 1
          else (jacobiSym 29 p : ℝ) + 1) / d)) ≤ -2 := by
  let r := fun p : ℕ =>
    if p = 2 then (0 : ℝ) else if p = 5 then 1 else (jacobiSym 29 p : ℝ)+1
  let χ := fun p : ℕ => (jacobiSym p 29 : ℝ)
  let a := fun n : ℕ => (ArithmeticFunction.moebius n : ℝ) * ∏ p ∈ n.primeFactors, r p
  have hr (p : ℕ) (_ : p.Prime) : |r p| ≤ 2 := by
    unfold r
    split
    · norm_num
    split
    · norm_num
    rcases jacobiSym.trichotomy 29 p with h|h|h <;> norm_num [h]
  intro T
  obtain ⟨D,hD,h⟩ := abel_large a (coeff_summable r hr a (fun _ => rfl))
    (series_bounds r χ (fun _ => rfl) (fun _ => rfl) hr a (fun _ => rfl)) T
  refine ⟨D,hD,?_⟩
  apply le_trans _ (neg_le_neg h)
  rw [← sum_neg_distrib]
  apply le_of_eq
  apply sum_congr rfl
  intro i _
  unfold a r
  ring

/-- The central divisor sum, with both factors larger than D. -/
def H1 : Prop := ∃ T : ℕ, ∀ D : ℕ, T ≤ D →
    let N := D^4
    let F := fun b k : ℕ => 25*k^2+(23+4*b)*k+(5+2*b)
    (∑ b ∈ range 2, ∑ i ∈ range N,
      ∑ d ∈ (F b (N+i)).divisors.filter (fun d => D < d ∧ D < F b (N+i)/d),
        (ArithmeticFunction.moebius d : ℝ) * Real.log (d : ℝ)) ≤ (N : ℝ)

/-- Cancellation on quadratic quotients with a short divisor e. -/
def H2 : Prop := ∃ T : ℕ, ∀ D : ℕ, T ≤ D →
    let N := D^4
    let F := fun b k : ℕ => 25*k^2+(23+4*b)*k+(5+2*b)
    (∑ b ∈ range 2, ∑ i ∈ range N,
      ∑ e ∈ (F b (N+i)).divisors.filter (· ≤ D),
        (ArithmeticFunction.moebius (F b (N+i)/e) : ℝ) *
          Real.log ((F b (N+i)/e : ℕ) : ℝ)) ≤ (N : ℝ)

/-- The estimates in fact give at least N in total von Mangoldt weight. -/
lemma mass (h1 : H1) (h2 : H2) (M : ℕ) :
    let F := fun b k : ℕ => 25*k^2+(23+4*b)*k+(5+2*b)
    ∃ N : ℕ, M < N ∧ (N : ℝ) ≤
      ∑ b ∈ range 2, ∑ i ∈ range N, ArithmeticFunction.vonMangoldt (F b (N+i)) := by
  intro F
  obtain ⟨T₂,h₂⟩ := h1
  obtain ⟨T₃,h₃⟩ := h2
  obtain ⟨D,hD,hm⟩ := complete_mean (M+T₂+T₃+2)
  have rewrite_mean :
      (∑ d ∈ Icc 1 D, (ArithmeticFunction.moebius d : ℝ) * Real.log (d : ℝ) *
        ((∑ j ∈ range d, if d ∣ 25*j^2+23*j+5 then (1 : ℝ) else 0) / d)) ≤ -2 := by
    refine le_trans (le_of_eq ?_) hm
    apply sum_congr rfl
    intro d hd
    by_cases sf : Squarefree d
    · rw [← card_roots_squarefree (mem_Icc.mp hd).1 sf]
      simp
    · simp [ArithmeticFunction.moebius_eq_zero_of_not_squarefree sf]
  let N := D^4
  let w := fun d : ℕ => (ArithmeticFunction.moebius d : ℝ) * Real.log (d : ℝ)
  have dn : D ≤ N := Nat.le_self_pow (by decide : 4 ≠ 0) _
  have dp : 2 ≤ (D : ℝ) := by exact_mod_cast (by omega : 2 ≤ D)
  have err : 2 * (D : ℝ)^3 ≤ (N : ℝ) := by
    have z := mul_le_mul_of_nonneg_right dp (pow_nonneg (by linarith : (0 : ℝ) ≤ D) 3)
    unfold N
    rw [Nat.cast_pow, pow_succ' (D : ℝ) 3]
    exact z
  let S := fun b : ℕ => ∑ i ∈ range N, ∑ d ∈ (F b (N+i)).divisors.filter (· ≤ D), w d
  let B := fun b : ℕ => ∑ i ∈ range N,
      ∑ d ∈ (F b (N+i)).divisors.filter (fun d => D < d ∧ D < F b (N+i)/d), w d
  let C := fun b : ℕ => ∑ i ∈ range N,
      ∑ e ∈ (F b (N+i)).divisors.filter (· ≤ D), w (F b (N+i)/e)
  have hsmall (b : ℕ) (hb : b ≤ 1) : S b ≤ -2 * (N : ℝ) + (D : ℝ)^3 := by
    have hx := (abs_le.mp (small_error hb D N)).2
    have hy := mul_le_mul_of_nonneg_left rewrite_mean (by positivity : (0 : ℝ) ≤ N)
    unfold S F w
    linarith only [hx,hy]
  have hs : ∑ b ∈ range 2, S b ≤ -3 * (N : ℝ) := by
    rw [sum_range_succ, sum_range_succ, sum_range_zero]
    linarith only [hsmall 0 (by decide), hsmall 1 le_rfl, err]
  have hB : ∑ b ∈ range 2, B b ≤ (N : ℝ) := h₂ D (by omega)
  have hC : ∑ b ∈ range 2, C b ≤ (N : ℝ) := h₃ D (by omega)
  have dec (b : ℕ) :
      (∑ i ∈ range N, ArithmeticFunction.vonMangoldt (F b (N+i))) =
        -S b - B b - C b := by
    unfold S B C
    rw [← sum_neg_distrib, ← sum_sub_distrib, ← sum_sub_distrib]
    apply sum_congr rfl
    intro i _
    exact three_ranges D _ (by
      have hi := Nat.pow_le_pow_left (show D ≤ N+i by omega) 2
      unfold F
      omega)
  refine ⟨N, by omega, ?_⟩
  simp_rw [dec]
  rw [sum_sub_distrib, sum_sub_distrib, sum_neg_distrib]
  linarith only [hs,hB,hC]

theorem main : H1 → H2 → OMA.R_oeis_a168545_R1.H1 := by
  intro h1 h2 M
  obtain ⟨N,hN,hs⟩ := mass h1 h2 M
  have hp : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  obtain ⟨b,hb,ht⟩ := exists_ne_zero_of_sum_ne_zero (hp.trans_le hs).ne'
  obtain ⟨i,_,hx⟩ := exists_ne_zero_of_sum_ne_zero ht
  obtain ⟨p,e,hp,he,eq⟩ :=
    (isPrimePow_nat_iff _).mp (ArithmeticFunction.vonMangoldt_ne_zero_iff.mp hx)
  exact ⟨N+i,b,p,e,by omega,by have := mem_range.mp hb; omega,hp,he,eq.symm⟩

end OMA.R_oeis_a168545_R1_H1_R1
