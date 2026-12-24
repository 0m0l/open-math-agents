import OMAReductions.R_GoldbachConjecture_goldbach_R2_H2_R1_H2_R1_H1_R2
import Mathlib

/-!
# An integer range test and a maximal variance estimate for primes

The finite estimate uses two guard units per logarithm at scale 65536.
Both rounding errors in the centered sum are one-sided, so their
difference costs 2n+2 after multiplying the local sum by the totient.
Orthogonality replaces the nonprincipal sum by a discrepancy of primes.
Squarefreeness identifies the missing prime weight exactly with log d.

An external integer scan satisfies the first hypothesis over the full
range. No part of this proof relies on that computation. The second
hypothesis is an effective analytic estimate, with a specific lower
endpoint which does not follow from an asymptotic theorem alone.

The orthogonality and totient arguments use the merged proofs credited
below, including the work of Jonas Whidden (@kimihiro64, Apache 2.0).
-/

namespace OMA.R_GoldbachConjecture_goldbach_R2_H2_R1_H2_R1_H1_R2_H2_R1
open Finset Real
open scoped Classical

/-- A finite, entirely natural-number test on primes, squarefree moduli
and an 18-term dyadic approximation to the logarithm. -/
def H1 : Prop := ∀ n : ℕ, 100000 < n → n ≤ 1000000000 → Even n →
  let H : ℕ := 2^49
  let K : ℕ := 2^16
  let oddPower (z i : ℕ) : ℕ :=
    Nat.rec (motive := fun _ => ℕ) z (fun _ y => y * (z*z/H) / H) i
  let seriesFloor (z : ℕ) := 2 * ∑ i ∈ range 18, oddPower z i / (2*i+1)
  let lower (u v : ℕ) : ℕ :=
    seriesFloor ((u-v)*H/(u+v))
  let approx (p : ℕ) : ℕ :=
    let b := p.log2
    (lower 2 1 * b + lower p (2^b)) / 2^33
  let D := Nat.sqrt (n / Nat.sqrt (Nat.sqrt n))
  let P := (Icc 1 n).filter Nat.Prime
  let S := (Icc 2 D).filter (fun d => d.Coprime n ∧ Squarefree d)
  let T := ∑ p ∈ P, approx p
  let R := fun d : ℕ => ∑ p ∈ P.filter (fun p => d ∣ n-p), approx p
  let w := fun d : ℕ => (approx d + 2 + d.totient - 1) / d.totient
  let B := fun d : ℕ => Nat.dist (d.totient * R d + approx d) T + 2*n+2
  625 * (∑ d ∈ S, w d) * (∑ d ∈ S, w d * B d ^ 2) ≤ 9 * K^4 * n^2

/-- An effective maximal second moment for primes in arithmetic progressions.
All reduced classes are allowed at each odd squarefree modulus independently,
and the center is the full prime sum, independent of the modulus. -/
def H2 : Prop := ∀ n : ℕ, 1000000000 < n →
  let D := Nat.sqrt (n / Nat.sqrt (Nat.sqrt n))
  let P := (Icc 1 n).filter Nat.Prime
  let J := (Icc 2 D).filter (fun d => ¬ 2 ∣ d ∧ Squarefree d)
  let w := fun d : ℕ => Real.log d / (d.totient : ℝ)
  let T := ∑ p ∈ P, Real.log (p:ℝ)
  ∃ M : ℕ → ℝ, (∀ d ∈ J, ∀ a : ℕ, a.Coprime d →
    |(d.totient:ℝ) * (∑ p ∈ P.filter (fun p => p ≡ a [MOD d]), Real.log (p:ℝ)) - T| ≤ M d) ∧
    (∑ d ∈ J, w d) * (∑ d ∈ J, w d * (M d)^2) ≤ (119 * (n:ℝ) / 1000)^2

section IntegerEstimates

set_option maxHeartbeats 2500000 in
lemma dyadic_logarithm :
  let H : ℕ := 2^49
  let K : ℕ := 2^16
  let oddPower (z i : ℕ) : ℕ :=
    Nat.rec (motive := fun _ => ℕ) z (fun _ y => y * (z*z/H) / H) i
  let seriesFloor (z : ℕ) := 2 * ∑ i ∈ range 18, oddPower z i / (2*i+1)
  let lower (u v : ℕ) : ℕ :=
    seriesFloor ((u-v)*H/(u+v))
  let approx (p : ℕ) : ℕ :=
    let b := p.log2
    (lower 2 1 * b + lower p (2^b)) / 2^33
  ∀ {p : ℕ}, 0 < p → p ≤ 1000000000 →
    (approx p:ℝ) ≤ K * Real.log p ∧ (K:ℝ)*Real.log p ≤ approx p + 2 := by
  intro H K oddPower seriesFloor lower approx
  have Hpos : (0:ℝ) < H := by exact_mod_cast (show 0 < (2:ℕ)^49 by decide)
  have Kpos : (0:ℝ) < K := by exact_mod_cast (show 0 < (2:ℕ)^16 by decide)

  let Encloses (u : ℕ) (e x : ℝ) : Prop :=
    (u:ℝ) ≤ H*x ∧ (H:ℝ)*x ≤ u+e

  have floor_bounds (a b : ℕ) (hb : 0 < b) :
      ((a/b:ℕ):ℝ) ≤ (a:ℝ)/b ∧ (a:ℝ)/b ≤ ((a/b:ℕ):ℝ) + 1 := by
    refine ⟨Nat.cast_div_le, ?_⟩
    rw [div_le_iff₀ (by exact_mod_cast hb : (0:ℝ) < b),mul_comm]
    exact_mod_cast (Nat.lt_mul_div_succ a hb).le

  have enc_mul {u v : ℕ} {e f x y : ℝ}
      (hx : Encloses u e x) (hy : Encloses v f y) (hx₁ : x ≤ 1)
      (hy₀ : 0 ≤ y) (hy₁ : y ≤ 1) :
      Encloses (u*v/H) (e+f+1) (x*y) := by
    have hp := Hpos
    have hu : 0 ≤ (u:ℝ) := Nat.cast_nonneg _
    have hu' : (u:ℝ) ≤ H := hx.1.trans (mul_le_of_le_one_right hp.le hx₁)
    obtain ⟨hv,hv'⟩ := floor_bounds (u*v) H (by norm_num [H])
    rw [Nat.cast_mul] at hv hv'
    constructor
    · apply hv.trans
      rw [div_le_iff₀ hp]
      calc
        _ ≤ (H*x) * (H*y) := mul_le_mul hx.1 hy.1 (Nat.cast_nonneg _) (hu.trans hx.1)
        _ = _ := by ring
    · have he : 0 ≤ e := by linarith only [hx.1,hx.2]
      have hf : 0 ≤ f := by linarith only [hy.1,hy.2]
      have ht : (H:ℝ)*(x*y) ≤ (u:ℝ)*v/H + (e+f) := by
        apply (mul_le_mul_iff_left₀ hp).mp
        rw [add_mul,div_mul_cancel₀ _ hp.ne']
        have h₁ := mul_le_mul_of_nonneg_right hx.2 hy₀
        have h₂ := mul_le_mul_of_nonneg_left hy.2 hu
        have h₃ := mul_le_mul_of_nonneg_left hy₁ he
        have h₄ := mul_le_mul_of_nonneg_right hu' hf
        nlinarith only [mul_le_mul_of_nonneg_right h₁ hp.le, h₂,
          mul_le_mul_of_nonneg_right h₃ hp.le, h₄]
      linarith only [ht,hv']

  have enc_divide {u b : ℕ} {e x : ℝ}
      (hx : Encloses u e x) (hb : 0 < b) :
      Encloses (u/b) (e+1) (x/b) := by
    have hb' : (1:ℝ) ≤ b := by exact_mod_cast hb
    have he : 0 ≤ e := by linarith only [hx.1,hx.2]
    obtain ⟨h₁,h₂⟩ := floor_bounds u b hb
    unfold Encloses
    rw [← mul_div_assoc]
    refine ⟨h₁.trans (div_le_div_of_nonneg_right hx.1 (Nat.cast_nonneg _)),?_⟩
    apply (div_le_div_of_nonneg_right hx.2 (Nat.cast_nonneg b)).trans
    rw [add_div]
    linarith only [h₂, div_le_self he hb']
  have oddPower_bound {z : ℕ} {t : ℝ} (h : Encloses z 1 t) (ht : 0 ≤ t) (hu : t ≤ 1) (i : ℕ) :
      Encloses (oddPower z i) (1+4*i) (t^(2*i+1)) := by
    induction i with
    | zero => simpa [oddPower] using h
    | succ i ih =>
      have hs := enc_mul h h hu ht hu
      have hi := enc_mul ih hs (pow_le_one₀ ht hu) (by positivity) (mul_le_one₀ hu ht hu)
      rw [show oddPower z (i+1) = oddPower z i * (z*z/H) / H from rfl,
        show 2*(i+1)+1 = 2*i+1+2 by omega,pow_add,pow_two,Nat.cast_succ]
      convert hi using 1
      ring
  let term (t : ℝ) (i : ℕ) : ℝ := 2*(1/(2*i+1))*t^(2*i+1)

  have series_bound {z : ℕ} {t : ℝ} (h : Encloses z 1 t) (ht : 0 ≤ t) (hu : t ≤ 1) :
      Encloses (seriesFloor z) 1296 (∑ i ∈ range 18, term t i) := by
    let f (i : ℕ) := (2:ℝ)*((oddPower z i / (2*i+1):ℕ):ℝ)
    have hterm (i : ℕ) : f i ≤ H*term t i ∧ (H:ℝ)*term t i ≤ f i + (4+8*i) := by
      have e := enc_divide (oddPower_bound h ht hu i) (by omega : 0 < 2*i+1)
      unfold Encloses at e
      push_cast at e
      dsimp [term,f]
      rw [show (H:ℝ)*(2*(1/(2*i+1))*t^(2*i+1)) =
        2*(H*(t^(2*i+1)/(2*i+1))) by ring]
      constructor <;> linarith only [e.1,e.2]
    have hsum : (seriesFloor z:ℝ) = ∑ i ∈ range 18, f i := by
      unfold seriesFloor
      rw [Nat.cast_mul,Nat.cast_sum,Nat.cast_ofNat,mul_sum]
    have herr : (∑ i ∈ range 18, (4+8*(i:ℝ))) = 1296 := by
      norm_num [Finset.sum_range_succ]
    unfold Encloses
    rw [hsum,mul_sum]
    refine ⟨sum_le_sum (fun i _ => (hterm i).1), ?_⟩
    apply (sum_le_sum (s:=range 18) (fun i _ => (hterm i).2)).trans
    rw [sum_add_distrib,herr]
  have tail_bound {t : ℝ} (ht : 0 ≤ t) (hu : t ≤ 1/3)
      (hs : Summable (term t)) :
      (H:ℝ) * ∑' i : ℕ, term t (i+18) ≤ 1 := by
    let G (i : ℕ) := 2 * (1/3:ℝ)^37 * (1/9:ℝ)^i
    have hg : HasSum G (2 * (1/3:ℝ)^37 * (1-(1/9:ℝ))⁻¹) :=
      (hasSum_geometric_of_lt_one (by norm_num : (0:ℝ)≤1/9) (by norm_num)).mul_left _
    have h (i : ℕ) : term t (i+18) ≤ G i := by
      have hle : (1:ℝ)/(2*↑(i+18:ℕ)+1) ≤ 1 := div_le_self (by norm_num) (by
        have : 0 ≤ (↑(i+18:ℕ):ℝ) := Nat.cast_nonneg _
        linarith)
      unfold term
      calc
        _ ≤ 2*1*(1/3:ℝ)^(2*(i+18)+1) := by gcongr
        _ = G i := by
          dsimp only [G]
          rw [show 2*(i+18)+1 = 37 + 2*i by omega,pow_add,pow_mul,
            show ((1:ℝ)/3)^2=1/9 by norm_num]
          ring
    have hb := ((summable_nat_add_iff 18).mpr hs).tsum_le_tsum h hg.summable
    rw [hg.tsum_eq] at hb
    refine (mul_le_mul_of_nonneg_left hb Hpos.le).trans ?_
    norm_num [H]
  have lower_spec {u v : ℕ} (hv : 0 < v) (h : v ≤ u) (hu : u ≤ 2*v) :
      Encloses (lower u v) 2048 (Real.log ((u:ℝ)/v)) := by
    let t := ((u:ℝ)-v)/(u+v)
    have hv' : 0 < (v:ℝ) := by exact_mod_cast hv
    have h' : (v:ℝ) ≤ u := by exact_mod_cast h
    have hu' : (u:ℝ) ≤ 2*v := by exact_mod_cast hu
    have hs : 0 < (u:ℝ)+v := by linarith
    have ht : 0 ≤ t := div_nonneg (by linarith) hs.le
    have ht' : t ≤ 1/3 := by unfold t; rw [div_le_iff₀ hs]; linarith
    have hin : Encloses ((u-v)*H/(u+v)) 1 t := by
      have hf := floor_bounds ((u-v)*H) (u+v) (by omega)
      unfold Encloses
      rw [show (H:ℝ)*t = (((u-v)*H:ℕ):ℝ) / ((u+v:ℕ):ℝ) by
        rw [Nat.cast_mul, Nat.cast_sub h,Nat.cast_add]; dsimp [t]; ring]
      exact hf
    have ht1 : |t| < 1 := by rw [abs_of_nonneg ht]; linarith
    have has : HasSum (term t) (Real.log ((u:ℝ)/v)) := by
      have he : (1+t)/(1-t)=(u:ℝ)/v := by
        have hvv : 0 < 1-t := by linarith
        apply (div_eq_div_iff hvv.ne' hv'.ne').mpr
        dsimp [t]
        field_simp
        ring
      have hl := Real.log_div (by linarith : 1+t ≠ 0) (by linarith : 1-t ≠ 0)
      rw [he] at hl
      rw [hl]
      exact Real.hasSum_log_sub_log_of_abs_lt_one ht1
    have hsum := series_bound hin ht (by linarith)
    have hle := has.summable.sum_le_tsum (range 18) (fun i _ => by unfold term; positivity)
    rw [has.tsum_eq] at hle
    refine ⟨hsum.1.trans (mul_le_mul_of_nonneg_left hle Hpos.le),?_⟩
    rw [← has.tsum_eq, ← has.summable.sum_add_tsum_nat_add 18, mul_add]
    unfold lower
    apply (add_le_add hsum.2 (tail_bound ht ht' has.summable)).trans
    rw [add_assoc]
    exact add_le_add le_rfl (by norm_num)
  have approx_spec {p : ℕ} (hp : 0 < p) (hm : p ≤ 1000000000) :
      (approx p:ℝ) ≤ K * Real.log p ∧ (K:ℝ)*Real.log p ≤ approx p + 2 := by
    let b := p.log2
    let v := 2^b
    have hl : v ≤ p := by
      dsimp only [v,b]
      rw [Nat.log2_eq_log_two]
      exact Nat.pow_log_le_self 2 hp.ne'
    have hv : 0 < v := by dsimp [v]; positivity
    have hu : p ≤ 2 * v := by
      have := Nat.lt_pow_succ_log_self (by decide : 1 < 2) p
      dsimp only [v,b]
      rw [Nat.log2_eq_log_two,mul_comm]
      rw [pow_succ] at this
      exact this.le
    have hb : (b:ℝ) ≤ 29 := by
      have h : b < 30 := (Nat.log2_lt hp.ne').mpr (by omega)
      exact_mod_cast (show b ≤ 29 by omega)
    have hl2 := lower_spec (by decide : 0 < 1) (by decide : 1 ≤ 2) (by decide)
    simp only [Nat.cast_ofNat,Nat.cast_one,div_one] at hl2
    have hr := lower_spec hv hl hu
    have he : Real.log ((p:ℝ)/v) = Real.log p - b*Real.log 2 := by
      rw [Real.log_div (by positivity) (by positivity)]
      dsimp [v]
      rw [Nat.cast_pow,Nat.cast_ofNat,Real.log_pow]
    rw [he] at hr
    let y := lower 2 1 * b + lower p v
    have hy : (y:ℝ) ≤ H * Real.log p ∧ (H:ℝ)*Real.log p ≤ y + 61440 := by
      dsimp only [y]
      rw [Nat.cast_add,Nat.cast_mul]
      constructor
      · nlinarith only [hr.1, mul_le_mul_of_nonneg_right hl2.1 (Nat.cast_nonneg b)]
      · nlinarith only [hr.2, mul_le_mul_of_nonneg_right hl2.2 (Nat.cast_nonneg b),hb]
    have hf := floor_bounds y (2^33) (by decide)
    have heq : (H:ℝ) = K*((2^33:ℕ):ℝ) := by norm_num [H,K]
    have hd : (0:ℝ)< ((2^33:ℕ):ℝ) := by positivity
    rw [heq] at hy
    have h₁ := (le_div_iff₀ hd).mp hf.1
    have h₂ := (div_le_iff₀ hd).mp hf.2
    change ((y/2^33:ℕ):ℝ) ≤ _ ∧ _ ≤ ((y/2^33:ℕ):ℝ) + 2
    constructor
    · apply (mul_le_mul_iff_left₀ hd).mp
      exact h₁.trans (hy.1.trans (le_of_eq (by ring)))
    · apply (mul_le_mul_iff_left₀ hd).mp
      have hd' : (61440:ℝ) ≤ ((2^33:ℕ):ℝ) := by norm_num
      have zz : ((K:ℝ)*Real.log p)*((2^33:ℕ):ℝ) ≤ y+61440 := by
        rw [mul_right_comm]
        exact hy.2
      rw [add_mul,one_mul] at h₂
      rw [add_mul]
      exact zz.trans ((add_le_add h₂ hd').trans (le_of_eq (by ring)))
  exact fun _ hp hm => approx_spec hp hm

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/3a0ec2ff13a68b84da8b449e80c37321eb8cb3c3/reductions/GoldbachConjecture.goldbach.R2.H2.R1.H2.R1.H1.R2.lean#L391-L450 (via LTS Wiki)
lemma character_formula {n d : ℕ} (hd : 2 ≤ d) (hn : d.Coprime n) :
    let P := (Icc 1 n).filter Nat.Prime
    let A := ∑ p ∈ P.filter (fun p => d ∣ n-p), Real.log (p:ℝ)
    let U := ∑ p ∈ P.filter (fun p => p.Coprime d), Real.log (p:ℝ)
    let B := ∑ χ ∈ univ.erase (1 : DirichletCharacter ℂ d),
      χ ((n : ZMod d)⁻¹) * ∑ p ∈ P, (Real.log (p:ℝ) : ℂ) * χ (p : ZMod d)
    ‖B‖ = |(d.totient:ℝ) * A - U| := by
  let : DecidableEq (DirichletCharacter ℂ d) := inferInstance
  have : NeZero d := ⟨by omega⟩
  let P := (Icc 1 n).filter Nat.Prime
  let R := P.filter (fun p => d ∣ n-p)
  let U := P.filter (fun p => p.Coprime d)
  let L (p : ℕ) := Real.log (p:ℝ)
  let F (p : ℕ) : ℂ := L p
  have hres : IsUnit (n : ZMod d) := (ZMod.isUnit_iff_coprime n d).mpr hn.symm
  let a := hres.unit
  have ha : (a : ZMod d) = (n : ZMod d) := hres.unit_spec
  have hR : (∑ p ∈ P, if (a : ZMod d) = (p : ZMod d) then F p else 0) =
      ((∑ p ∈ R, L p : ℝ) : ℂ) := by
    rw [Complex.ofReal_sum]
    unfold R
    conv_rhs => rw [sum_filter]
    apply sum_congr rfl
    intro p hp
    have hpn := (mem_Icc.mp (mem_filter.mp hp).1).2
    have iff' : (a : ZMod d) = (p : ZMod d) ↔ d ∣ n-p := by
      rw [ha, eq_comm, ZMod.natCast_eq_natCast_iff, Nat.modEq_iff_dvd' hpn]
    simp only [iff', F]
  have hU : (∑ p ∈ P, F p * (1 : DirichletCharacter ℂ d) (p : ZMod d)) =
      ((∑ p ∈ U, L p : ℝ) : ℂ) := by
    rw [Complex.ofReal_sum]
    unfold U
    conv_rhs => rw [sum_filter]
    apply sum_congr rfl
    intro p _
    by_cases hp : p.Coprime d
    · rw [if_pos hp, MulChar.one_apply ((ZMod.isUnit_iff_coprime p d).mpr hp), mul_one]
    · rw [if_neg hp, MulChar.map_nonunit _ (mt (ZMod.isUnit_iff_coprime p d).mp hp), mul_zero]
  have hs := OMA.R_GoldbachConjecture_goldbach_R2_H2_R1_H2_R1_H1_R2.totient_mul_residue_eq_nonprincipal_add_principal a P F
  rw [hR, hU, ha, ← sub_eq_iff_eq_add] at hs
  have hB := congrArg (fun z : ℂ => ‖z‖) hs
  rw [← Complex.ofReal_natCast, ← Complex.ofReal_mul, ← Complex.ofReal_sub,
    Complex.norm_real, Real.norm_eq_abs] at hB
  exact hB.symm

lemma correction {n d : ℕ} (hd : 0 < d) (hle : d ≤ n) (hs : Squarefree d) :
    let P := (Icc 1 n).filter Nat.Prime
    (∑ p ∈ P.filter (fun p => p.Coprime d), Real.log p) + Real.log d = ∑ p ∈ P, Real.log p := by
  let primes (n : ℕ) := (Icc 1 n).filter Nat.Prime
  have h : ((primes n).filter (fun p => ¬p.Coprime d)) = d.primeFactors := by
    ext p
    rw [mem_filter, Nat.mem_primeFactors]
    constructor
    · rintro ⟨hp,hc⟩
      have hprime := (mem_filter.mp hp).2
      exact ⟨hprime,by simpa only [hprime.coprime_iff_not_dvd,not_not] using hc,hd.ne'⟩
    · rintro ⟨hp,hdiv,_⟩
      exact ⟨mem_filter.mpr ⟨mem_Icc.mpr ⟨hp.pos,(Nat.le_of_dvd hd hdiv).trans hle⟩,hp⟩,
        by simpa only [hp.coprime_iff_not_dvd,not_not] using hdiv⟩
  have hlog : ∑ p ∈ d.primeFactors, Real.log p = Real.log d := by
    have hpos : ∀ p ∈ d.primeFactors, (0:ℝ) < (p:ℝ) := by
      intro p hp
      exact_mod_cast Nat.pos_of_mem_primeFactors hp
    rw [← Real.log_prod (fun p hp => (hpos p hp).ne'),
      ← Nat.cast_prod (R:=ℝ) (fun p : ℕ => p) d.primeFactors, Nat.prod_primeFactors_of_squarefree hs]
  rw [← hlog,← h]
  exact sum_filter_add_sum_filter_not _ _ _

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/3a0ec2ff13a68b84da8b449e80c37321eb8cb3c3/reductions/GoldbachConjecture.goldbach.R2.H2.R1.H2.R1.H1.R2.lean#L136-L162 (via LTS Wiki)
private lemma progression_card {n d : ℕ} (hn : 2 < n) (he : Even n) (hd : 0 < d) :
    let P := (Icc 1 n).filter Nat.Prime
    d.totient * (P.filter (fun p => d ∣ n-p)).card ≤ n := by
  let P := (Icc 1 n).filter Nat.Prime
  let R := P.filter (fun p => d ∣ n-p)
  have spec (p) (hp : p ∈ R) : p < n ∧ d ∣ n-p := by
    obtain ⟨h,hdiv⟩ := mem_filter.mp hp
    obtain ⟨hi,hprime⟩ := mem_filter.mp h
    refine ⟨lt_of_le_of_ne (mem_Icc.mp hi).2 ?_,hdiv⟩
    rintro rfl
    have := hprime.even_iff.mp he
    omega
  have hcard : R.card ≤ (Icc 1 (n/d)).card := by
    apply card_le_card_of_injOn (fun p => (n-p)/d)
    · intro p hp
      obtain ⟨hle,hdiv⟩ := spec p hp
      exact mem_Icc.mpr ⟨Nat.div_pos (Nat.le_of_dvd (by omega) hdiv) hd,
        Nat.div_le_div_right (Nat.sub_le n p)⟩
    · intro p hp q hq heq
      obtain ⟨hp',hpd⟩ := spec p hp
      obtain ⟨hq',hqd⟩ := spec q hq
      have hh := congrArg (fun z => d*z) heq
      dsimp only at hh
      rw [Nat.mul_div_cancel' hpd, Nat.mul_div_cancel' hqd] at hh
      omega
  rw [Nat.card_Icc, Nat.add_sub_cancel] at hcard
  exact (Nat.mul_le_mul (Nat.totient_le d) hcard).trans (Nat.mul_div_le n d)

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/3a0ec2ff13a68b84da8b449e80c37321eb8cb3c3/reductions/GoldbachConjecture.goldbach.R2.H2.R1.H2.R1.H1.R2.lean#L101-L106 (via LTS Wiki)
private lemma dist_cast (x y : ℕ) : (Nat.dist x y : ℝ) = |(x:ℝ)-y| := by
  rcases le_total x y with h | h
  · rw [Nat.dist_eq_sub_of_le h, Nat.cast_sub h,
      abs_of_nonpos (sub_nonpos.mpr (Nat.cast_le.mpr h)), neg_sub]
  · rw [Nat.dist_eq_sub_of_le_right h, Nat.cast_sub h,
      abs_of_nonneg (sub_nonneg.mpr (Nat.cast_le.mpr h))]

set_option maxHeartbeats 3000000 in
lemma finite_case (test : H1) (m : ℕ)
    (hm : 100000 < m) (hu : m ≤ 1000000000) (even : Even m) :
  let D := Nat.sqrt (m / Nat.sqrt (Nat.sqrt m))
  let P := (Icc 1 m).filter Nat.Prime
  let S := (Icc 2 D).filter (fun d => d.Coprime m ∧ Squarefree d)
  let w := fun d : ℕ => Real.log d / (d.totient : ℝ)
  let B := fun d : ℕ => ∑ χ ∈ univ.erase (1 : DirichletCharacter ℂ d),
    χ ((m : ZMod d)⁻¹) * ∑ p ∈ P, (Real.log (p:ℝ) : ℂ) * χ (p : ZMod d)
  (∑ d ∈ S, w d) * (∑ d ∈ S, w d * ‖B d‖^2) ≤ (3 * (m:ℝ) / 25)^2 := by
  let H : ℕ := 2^49
  let K : ℕ := 2^16
  let oddPower (z i : ℕ) : ℕ :=
    Nat.rec (motive := fun _ => ℕ) z (fun _ y => y * (z*z/H) / H) i
  let seriesFloor (z : ℕ) := 2 * ∑ i ∈ range 18, oddPower z i / (2*i+1)
  let lower (u v : ℕ) : ℕ :=
    seriesFloor ((u-v)*H/(u+v))
  let approx (p : ℕ) : ℕ :=
    let b := p.log2
    (lower 2 1 * b + lower p (2^b)) / 2^33
  let weight (d : ℕ) : ℝ := Real.log d / d.totient
  let primes (n : ℕ) := (Icc 1 n).filter Nat.Prime
  let cutoff (n : ℕ) := Nat.sqrt (n / Nat.sqrt (Nat.sqrt n))
  let moduli (n : ℕ) := (Icc 2 (cutoff n)).filter (fun d => d.Coprime n ∧ Squarefree d)
  let localSum (n d : ℕ) : ℝ :=
    ∑ p ∈ (primes n).filter (fun p => d ∣ n-p), Real.log p
  let unitSum (n d : ℕ) : ℝ :=
    ∑ p ∈ (primes n).filter (fun p => p.Coprime d), Real.log p
  let charSum (n d : ℕ) : ℂ :=
    ∑ χ ∈ univ.erase (1 : DirichletCharacter ℂ d),
      χ ((n : ZMod d)⁻¹) * ∑ p ∈ primes n, (Real.log (p:ℝ) : ℂ) * χ (p : ZMod d)
  let moment (n : ℕ) : ℝ :=
    (∑ d ∈ moduli n, weight d) * (∑ d ∈ moduli n, weight d * ‖charSum n d‖^2)
  let total (n : ℕ) := ∑ p ∈ primes n, approx p
  let progression (n d : ℕ) := ∑ p ∈ (primes n).filter (fun p => d ∣ n-p), approx p
  let roundWeight (d : ℕ) := (approx d + 2 + d.totient - 1) / d.totient
  let residual (n d : ℕ) :=
    Nat.dist (d.totient * progression n d + approx d) (total n) + 2*n+2
  let W (n : ℕ) := ∑ d ∈ moduli n, roundWeight d
  let Z (n : ℕ) := ∑ d ∈ moduli n, roundWeight d * residual n d ^ 2
  have Kpos : (0:ℝ) < K := by norm_num [K]
  have approx_spec {p : ℕ} (hp : 0 < p) (hu : p ≤ 1000000000) :
      (approx p:ℝ) ≤ K * Real.log p ∧ (K:ℝ)*Real.log p ≤ approx p + 2 :=
    dyadic_logarithm hp hu
  have modulus_spec {n d : ℕ} (h : d ∈ moduli n) :
      2 ≤ d ∧ d ≤ n ∧ d.Coprime n ∧ Squarefree d := by
    obtain ⟨hi,hc⟩ := mem_filter.mp h
    obtain ⟨hl,hu⟩ := mem_Icc.mp hi
    exact ⟨hl,hu.trans ((Nat.sqrt_le_self _).trans (Nat.div_le_self _ _)),hc⟩
  have weight_nonneg (d : ℕ) : 0 ≤ weight d :=
    div_nonneg (Real.log_natCast_nonneg _) (Nat.cast_nonneg _)
  have weight_upper {d : ℕ} (hd : 0 < d) (hm : d ≤ 1000000000) :
      (K:ℝ) * weight d ≤ roundWeight d := by
    have ht := Nat.totient_pos.mpr hd
    have h := Nat.lt_mul_div_succ (approx d + 2 + d.totient - 1) ht
    rw [mul_add,mul_one] at h
    have hceil : approx d + 2 ≤ d.totient * roundWeight d := by
      unfold roundWeight
      omega
    unfold weight
    rw [← mul_div_assoc,div_le_iff₀ (by exact_mod_cast ht : (0:ℝ)<d.totient),mul_comm (roundWeight d:ℝ)]
    exact (approx_spec hd hm).2.trans (by exact_mod_cast hceil)

  have sum_spec {n : ℕ} (hu : n ≤ 1000000000) {S : Finset ℕ} (hS : S ⊆ primes n) :
      ((∑ p ∈ S, approx p : ℕ):ℝ) ≤ K * ∑ p ∈ S, Real.log p ∧
      (K:ℝ) * (∑ p ∈ S, Real.log p) ≤ ((∑ p ∈ S, approx p : ℕ):ℝ) + 2*S.card := by
    have hp (p) (h : p ∈ S) := mem_Icc.mp (mem_filter.mp (hS h)).1
    rw [Nat.cast_sum,mul_sum]
    constructor
    · exact sum_le_sum fun p h => (approx_spec (hp p h).1 ((hp p h).2.trans hu)).1
    · have heq : (∑ p ∈ S, ((approx p:ℝ)+2)) = (∑ p ∈ S, (approx p:ℝ)) + 2*S.card := by
        rw [sum_add_distrib,sum_const,nsmul_eq_mul,mul_comm]
      rw [← heq]
      exact sum_le_sum fun p h => (approx_spec (hp p h).1 ((hp p h).2.trans hu)).2
  /- Both prime sums have nonnegative rounding errors, each at most 2n
  after multiplication by the corresponding factor. -/
  have residual_upper {n d : ℕ} (hn : 2 < n) (he : Even n) (hu : n ≤ 1000000000)
      (hm : d ∈ moduli n) :
      (K:ℝ)*‖charSum n d‖ ≤ residual n d := by
    obtain ⟨hd,hle,hc,hs⟩ := modulus_spec hm
    have hp : 0 < d := by omega
    have hθ : unitSum n d + Real.log d = ∑ p ∈ primes n, Real.log p := correction hp hle hs
    let S := (primes n).filter (fun p => d ∣ n-p)
    have hi : (d.totient:ℝ) * S.card ≤ n := by exact_mod_cast progression_card hn he hp
    have hj : ((primes n).card:ℝ) ≤ n := by
      have h := card_le_card (show primes n ⊆ Icc 1 n from filter_subset _ _)
      rw [Nat.card_Icc,Nat.add_sub_cancel] at h
      exact_mod_cast h
    have h₁ := sum_spec hu (show S ⊆ primes n from filter_subset _ _)
    have h₂ := sum_spec hu (show primes n ⊆ primes n from Subset.rfl)
    have h₃ := approx_spec hp (hle.trans hu)
    have tl := mul_le_mul_of_nonneg_left h₁.1 (Nat.cast_nonneg d.totient)
    have tu := mul_le_mul_of_nonneg_left h₁.2 (Nat.cast_nonneg d.totient)
    have hnorm : ‖charSum n d‖ = |(d.totient:ℝ) * localSum n d - unitSum n d| :=
      character_formula hd hc
    unfold residual
    rw [hnorm,← abs_of_pos Kpos,← abs_mul,abs_le,
      Nat.cast_add,Nat.cast_add,dist_cast,Nat.cast_add,Nat.cast_mul,Nat.cast_mul,
      Nat.cast_ofNat]
    let x := (d.totient:ℝ) * progression n d + approx d - total n
    have ha := le_abs_self x
    have hb := neg_le_abs x
    have hθ' := congrArg (fun y => (K:ℝ)*y) hθ
    dsimp only [x,progression,localSum,total,S] at ha hb tl tu hi ⊢
    constructor <;> linarith only [tl,tu,hi,hj,h₂.1,h₂.2,h₃.1,h₃.2,ha,hb,hθ']


  have scaled_bound {n : ℕ} (hn : 2 < n) (he : Even n) (hu : n ≤ 1000000000) :
      (K:ℝ)^4 * moment n ≤ (W n:ℝ) * Z n := by
    have hw : (K:ℝ) * (∑ d ∈ moduli n, weight d) ≤ W n := by
      unfold W
      rw [Nat.cast_sum,mul_sum]
      apply sum_le_sum
      intro d hd
      obtain ⟨hd',hle,_⟩ := modulus_spec hd
      exact weight_upper (by omega) (hle.trans hu)
    have hz : (K:ℝ)^3 * (∑ d ∈ moduli n, weight d * ‖charSum n d‖^2) ≤ Z n := by
      unfold Z
      rw [Nat.cast_sum,mul_sum]
      apply sum_le_sum
      intro d hd
      obtain ⟨hd',hle,_⟩ := modulus_spec hd
      rw [Nat.cast_mul,Nat.cast_pow (residual n d)]
      calc
        _ = ((K:ℝ) * weight d) * (K * ‖charSum n d‖)^2 := by ring
        _ ≤ _ := mul_le_mul (weight_upper (by omega) (hle.trans hu))
          (pow_le_pow_left₀ (by positivity) (residual_upper hn he hu hd) 2)
          (sq_nonneg _) (Nat.cast_nonneg _)
    have hz0 : 0 ≤ (K:ℝ)^3 * (∑ d ∈ moduli n, weight d * ‖charSum n d‖^2) :=
      mul_nonneg (by positivity) (sum_nonneg fun d _ => mul_nonneg (weight_nonneg d) (sq_nonneg _))
    exact le_trans (le_of_eq (by unfold moment; ring)) (mul_le_mul hw hz hz0 (Nat.cast_nonneg _))
  have verified_of_integer_score {n : ℕ} (hn : 2 < n) (he : Even n) (hu : n ≤ 1000000000)
      (h : 625 * W n * Z n ≤ 9 * K^4 * n^2) : moment n ≤ (3 * (n:ℝ) / 25)^2 := by
    have h' : (625:ℝ) * W n * Z n ≤ 9 * (K:ℝ)^4 * (n:ℝ)^2 := by
      exact_mod_cast h
    have hp : (0:ℝ) < 625 * (K:ℝ)^4 := by have := Kpos; positivity
    apply (mul_le_mul_iff_right₀ hp).mp
    calc
      _ = 625 * ((K:ℝ)^4 * moment n) := by ring
      _ ≤ 625 * ((W n:ℝ) * Z n) :=
        mul_le_mul_of_nonneg_left (scaled_bound hn he hu) (by norm_num)
      _ ≤ 9 * (K:ℝ)^4 * (n:ℝ)^2 := by rw [← mul_assoc]; exact h'
      _ = _ := by ring
  exact verified_of_integer_score (by omega : 2 < m) even hu (test m hm hu even)

end IntegerEstimates

/-- A uniform logarithm bound that pays for the omitted prime weight.
For the integer cutoff D we have 10D ≤ √n, and every logarithm is at most
one tenth the fourth root. -/
private lemma cutoff_budget {n : ℕ} (hn : 1000000000 < n) :
    let D := Nat.sqrt (n / Nat.sqrt (Nat.sqrt n))
    let L := Real.sqrt (Real.sqrt n) / 10
    (∀ d : ℕ, 2 ≤ d → d ≤ D → Real.log d ≤ L) ∧
    (D:ℝ) * L^2 ≤ (n:ℝ) / 1000 := by
  let q := Nat.sqrt (Nat.sqrt n)
  let D := Nat.sqrt (n / q)
  let u := Real.sqrt (Real.sqrt n)
  have hq : 100 ≤ q := by
    apply Nat.le_sqrt'.mpr
    apply Nat.le_sqrt'.mpr
    omega
  have hs : (10 * D)^2 ≤ n := by
    have h : D^2*q ≤ n :=
      (Nat.mul_le_mul_right q (Nat.sqrt_le' _)).trans (Nat.div_mul_le_self _ _)
    rw [mul_pow,mul_comm]
    exact (Nat.mul_le_mul_left _ hq).trans h
  have hD : 10*(D:ℝ) ≤ Real.sqrt n := Real.le_sqrt_of_sq_le (by exact_mod_cast hs)
  have hu : (100:ℝ) ≤ u := by
    apply Real.le_sqrt_of_sq_le
    apply Real.le_sqrt_of_sq_le
    exact_mod_cast (show (100^2)^2 ≤ n by omega)
  have hu' : 0 < u := by linarith
  have hu2 : u^2 = Real.sqrt n := Real.sq_sqrt (Real.sqrt_nonneg _)
  constructor
  · intro d hd hle
    have h₁ : (d:ℝ) ≤ Real.sqrt n := by
      have hd' : (d:ℝ) ≤ D := by exact_mod_cast (show d ≤ D from hle)
      linarith [Nat.cast_nonneg (α:=ℝ) d]
    apply (Real.log_le_log (by exact_mod_cast (show 0<d by omega)) h₁).trans
    rw [← hu2,Real.log_pow,Real.sqrt_sq hu'.le]
    have h := Real.log_le_sub_one_of_pos (show (0:ℝ) < u / 2^7 by positivity)
    rw [Real.log_div (by positivity) (by positivity),Real.log_pow] at h
    push_cast at h ⊢
    linarith only [hu,h,Real.log_two_lt_d9]
  · change (D:ℝ)*(u/10)^2 ≤ (n:ℝ)/1000
    rw [div_pow,hu2]
    have h := mul_le_mul_of_nonneg_right hD (Real.sqrt_nonneg (n:ℝ))
    rw [Real.mul_self_sqrt (by positivity)] at h
    linarith only [h]

/-- Weighted Young inequality with the two explicit budgets 119/1000
and 1/1000. No loss beyond their sum is needed. -/
lemma combine {S J : Finset ℕ} {w b M : ℕ → ℝ} {L x : ℝ}
    (sub : S ⊆ J) (hw : ∀ d, 0 ≤ w d) (hl : 0 ≤ L)
    (hb : ∀ d ∈ S, 0 ≤ b d ∧ b d ≤ M d + L)
    (hL : (∑ d ∈ S, w d) * L ≤ x / 1000)
    (hM : (∑ d ∈ J, w d) * (∑ d ∈ J, w d * (M d)^2) ≤ (119*x/1000)^2) :
    (∑ d ∈ S, w d) * (∑ d ∈ S, w d * (b d)^2) ≤ (3*x/25)^2 := by
  let W := ∑ d ∈ S, w d
  have hw0 : 0 ≤ W := sum_nonneg (fun d _ => hw d)
  have h₁ : W * (∑ d ∈ S, w d * (M d)^2) ≤ (119*x/1000)^2 := by
    apply le_trans _ hM
    exact mul_le_mul (sum_le_sum_of_subset_of_nonneg sub (fun d _ _ => hw d))
      (sum_le_sum_of_subset_of_nonneg sub (fun d _ _ => mul_nonneg (hw d) (sq_nonneg _)))
      (sum_nonneg (fun d _ => mul_nonneg (hw d) (sq_nonneg _)))
      (sum_nonneg (fun d _ => hw d))
  have h₂ : 119 * (∑ d ∈ S, w d * (b d)^2) ≤
      120 * (∑ d ∈ S, w d * (M d)^2) + (119 * 120 * L^2) * W := by
    unfold W
    rw [mul_sum,mul_sum,mul_sum,← sum_add_distrib]
    refine sum_le_sum fun d hd => ?_
    have hp : 119 * (b d)^2 ≤ 120 * (M d)^2 + 119*120*L^2 := by
      nlinarith only [pow_le_pow_left₀ (hb d hd).1 (hb d hd).2 2,sq_nonneg (M d - 119*L)]
    linarith only [mul_le_mul_of_nonneg_left hp (hw d)]
  have h₃ : (W*L)^2 ≤ (x/1000)^2 := pow_le_pow_left₀ (mul_nonneg hw0 hl) hL 2
  change W * _ ≤ _
  linarith only [h₁,h₃,mul_le_mul_of_nonneg_left h₂ hw0]

set_option maxHeartbeats 700000 in
lemma large_case (test : H2) (n : ℕ) (hn : 1000000000 < n) (he : Even n) :
  let D := Nat.sqrt (n / Nat.sqrt (Nat.sqrt n))
  let P := (Icc 1 n).filter Nat.Prime
  let S := (Icc 2 D).filter (fun d => d.Coprime n ∧ Squarefree d)
  let w := fun d : ℕ => Real.log d / (d.totient : ℝ)
  let B := fun d : ℕ => ∑ χ ∈ univ.erase (1 : DirichletCharacter ℂ d),
    χ ((n : ZMod d)⁻¹) * ∑ p ∈ P, (Real.log (p:ℝ) : ℂ) * χ (p : ZMod d)
  (∑ d ∈ S, w d) * (∑ d ∈ S, w d * ‖B d‖^2) ≤ (3 * (n:ℝ) / 25)^2 := by
  let D := Nat.sqrt (n / Nat.sqrt (Nat.sqrt n))
  let P := (Icc 1 n).filter Nat.Prime
  let S := (Icc 2 D).filter (fun d => d.Coprime n ∧ Squarefree d)
  let J := (Icc 2 D).filter (fun d => ¬ 2 ∣ d ∧ Squarefree d)
  let w := fun d : ℕ => Real.log d / (d.totient : ℝ)
  let T := ∑ p ∈ P, Real.log (p:ℝ)
  let L := Real.sqrt (Real.sqrt n) / 10
  let B := fun d : ℕ => ∑ χ ∈ univ.erase (1 : DirichletCharacter ℂ d),
    χ ((n : ZMod d)⁻¹) * ∑ p ∈ P, (Real.log (p:ℝ) : ℂ) * χ (p : ZMod d)
  obtain ⟨M,hM,hv⟩ := test n hn
  obtain ⟨hlog,hcost⟩ := cutoff_budget hn
  have h₀ : 0 ≤ L := by dsimp only [L]; positivity
  have hw (d : ℕ) : 0 ≤ w d :=
    div_nonneg (Real.log_natCast_nonneg _) (Nat.cast_nonneg _)
  have hsub : S ⊆ J := by
    intro d hd
    obtain ⟨hi,hc,hs⟩ := mem_filter.mp hd
    exact mem_filter.mpr ⟨hi,OMA.R_GoldbachConjecture_goldbach_R2_H2_R1_H2_R1_H1_R2.odd_of_coprime_even hc he,hs⟩
  have hD : D ≤ n := (Nat.sqrt_le_self _).trans (Nat.div_le_self _ _)
  refine combine (b:=fun d => ‖B d‖) (M:=M) hsub hw h₀ ?_ ?_ hv
  · intro d hd
    refine ⟨norm_nonneg _,?_⟩
    obtain ⟨hi,hc,hs⟩ := mem_filter.mp hd
    obtain ⟨hl,hu⟩ := mem_Icc.mp hi
    let A := ∑ p ∈ P.filter (fun p => d ∣ n-p), Real.log (p:ℝ)
    let U := ∑ p ∈ P.filter (fun p => p.Coprime d), Real.log (p:ℝ)
    have ht : U + Real.log d = T := correction (by omega) (hu.trans hD) hs
    have ha : P.filter (fun p => p ≡ n [MOD d]) = P.filter (fun p => d ∣ n-p) := by
      refine filter_congr fun p hp => ?_
      exact Nat.modEq_iff_dvd' (mem_Icc.mp (mem_filter.mp hp).1).2
    have hm : |(d.totient:ℝ) * A - T| ≤ M d := by
      have h := hM d (hsub hd) n hc.symm
      rw [ha] at h
      exact h
    have hb : ‖B d‖ = |(d.totient:ℝ) * A - U| := character_formula hl hc
    rw [hb,show (d.totient:ℝ)*A-U = ((d.totient:ℝ)*A-T)+Real.log d by linarith only [ht]]
    apply (abs_add_le ..).trans
    rw [abs_of_nonneg (Real.log_natCast_nonneg d)]
    exact add_le_add hm (hlog d hl hu)
  · have hcard : S.card ≤ D := by
      have h : S ⊆ Icc 1 D := (filter_subset _ _).trans (Icc_subset_Icc_left (by decide))
      simpa only [Nat.card_Icc,Nat.add_sub_cancel] using card_le_card h
    have hw' : (∑ d ∈ S, w d) ≤ D * L := by
      calc
        _ ≤ ∑ _ ∈ S, L := by
          apply sum_le_sum
          intro d hd
          obtain ⟨hl,hu⟩ := mem_Icc.mp (mem_filter.mp hd).1
          have ht : (1:ℝ) ≤ d.totient :=
            by exact_mod_cast (show 1 ≤ d.totient from Nat.totient_pos.mpr (by omega))
          exact (div_le_self (Real.log_natCast_nonneg d) ht).trans (hlog d hl hu)
        _ ≤ _ := by
          rw [sum_const,nsmul_eq_mul]
          exact mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) h₀
    apply (mul_le_mul_of_nonneg_right hw' h₀).trans
    rw [mul_assoc,← sq]
    exact hcost

theorem main : H1 → H2 → OMA.R_GoldbachConjecture_goldbach_R2_H2_R1_H2_R1_H1_R2.H2 := by
  intro small large n hn he
  by_cases h : n ≤ 1000000000
  · exact finite_case small n hn h he
  · exact large_case large n (by omega) he

end OMA.R_GoldbachConjecture_goldbach_R2_H2_R1_H2_R1_H1_R2_H2_R1
