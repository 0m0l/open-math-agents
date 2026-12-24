import OMAReductions.R_OeisA108866_conjecture_R1
import Mathlib.NumberTheory.Padics.PadicNorm

/-!
# The squared cofactor obstruction for A108866

For p prime greater than 3 and 0 < m < p, split the defining sum into
blocks of length p. Write A = 2^p. In each block, the first-order change
from replacing 2 by A in the multiple-of-p term is cancelled by the
nonmultiple terms. The parent prime congruence controls the residual
linear term. Thus p * F(p*m) and F(m) agree modulo p^2 in the rationals
with denominators prime to p. Passing the test at p*m forces p^2 to
divide the numerator of F(m).

The kernel checks every eligible pair with p < 128. The remaining cases
both require a squared prime factor in the cofactor numerator and split
according to whether the cofactor is prime or composite.

Credit to @marcusbuffett for the prime congruence and parent reduction.
-/

namespace A108866Blocks
open Finset OeisA108866

theorem sumBlocks (p m : ℕ) (f : ℕ → ℚ) :
    ∑ k ∈ range (p*m), f k = ∑ j ∈ range m, ∑ i ∈ range p, f (p*j+i) := by
  induction m with
  | zero => simp
  | succ m ih => rw [Nat.mul_succ, sum_range_add, sum_range_succ, ih]

theorem splitExpression {p m : ℕ} (hp : 0 < p) (hm : 0 < m) :
    (p:ℚ) * ratExpression (p*m) =
      -2/(m:ℚ) + ∑ j ∈ range m, ((2:ℚ)^p)^(j+1)/(j+1:ℕ) +
      ∑ j ∈ range m, (p:ℚ) * ((2:ℚ)^p)^j *
        (∑ i ∈ range (p-1), (2:ℚ)^(i+1)/(p*j+(i+1):ℕ)) := by
  let f (k : ℕ) : ℚ := (2:ℚ)^(k+1)/(k+1:ℚ)
  unfold ratExpression
  rw [if_pos (Nat.mul_pos hp hm)]
  change (p:ℚ) * (-2/(p*m:ℕ) + ∑ k ∈ range (p*m), f k) = _
  rw [mul_add, sumBlocks, mul_sum, add_assoc, ← sum_add_distrib]
  congr 1
  · push_cast
    field_simp [show (p:ℚ) ≠ 0 by positivity]
  · apply sum_congr rfl
    intro j _
    have he : p = p-1+1 := by omega
    have hsplit : (∑ i ∈ range p, f (p*j+i)) =
        (∑ i ∈ range (p-1), f (p*j+i)) + f (p*j+(p-1)) := by
      conv_lhs => arg 1; rw [he]
      rw [sum_range_succ]
    rw [hsplit, mul_add, add_comm]
    have hcast (k : ℕ) : (k:ℚ)+1 = ((k+1:ℕ):ℚ) := by simp
    congr 1
    · have hlast : p*j+(p-1)+1 = p*(j+1) := by rw [Nat.mul_succ]; omega
      dsimp [f]
      rw [hcast, hlast, pow_mul]
      push_cast
      field_simp [show (p:ℚ) ≠ 0 by positivity]
    · rw [mul_sum, mul_sum]
      apply sum_congr rfl
      intro i _
      dsimp [f]
      rw [hcast, show p*j+i+1 = p*j+(i+1) by omega, pow_add, pow_mul]
      ring

theorem firstOrderPower (a t : ℤ) (j : ℕ) :
    ∃ z : ℤ, (a+t)^(j+1) - a^(j+1) - ((j+1:ℕ):ℤ)*a^j*t = t^2*z := by
  induction j with
  | zero => exact ⟨0, by ring⟩
  | succ j ih =>
    obtain ⟨z, hz⟩ := ih
    refine ⟨(a+t)*z + ((j+1:ℕ):ℤ)*a^j, ?_⟩
    push_cast at hz ⊢
    calc
      _ = (a+t) * ((a+t)^(j+1) - a^(j+1) - (j+1:ℤ)*a^j*t) +
          t^2 * ((j+1:ℤ)*a^j) := by simp only [pow_succ]; ring
      _ = _ := by rw [hz]; ring

end A108866Blocks

namespace A108866Blocks
open Finset OeisA108866 padicNorm

variable {p : ℕ} [Fact p.Prime]

private theorem smallAdd {x y b : ℚ} (hx : padicNorm p x ≤ b) (hy : padicNorm p y ≤ b) :
    padicNorm p (x+y) ≤ b := padicNorm.nonarchimedean.trans (max_le hx hy)

private theorem smallSub {x y b : ℚ} (hx : padicNorm p x ≤ b) (hy : padicNorm p y ≤ b) :
    padicNorm p (x-y) ≤ b := (padicNorm.sub).trans (max_le hx hy)

private theorem smallMul {x y b c : ℚ} (hx : padicNorm p x ≤ b) (hy : padicNorm p y ≤ c) :
    padicNorm p (x*y) ≤ b*c := by
  rw [padicNorm.mul]
  exact mul_le_mul hx hy (padicNorm.nonneg _) ((padicNorm.nonneg _).trans hx)

private theorem normIntPow (a : ℤ) (j : ℕ) : padicNorm p ((a:ℚ)^j) ≤ 1 := by
  rw [← Int.cast_pow]
  exact padicNorm.of_int _

private theorem normNum {x : ℚ} {e : ℕ} (he : e ≠ 0) :
    (p:ℤ)^e ∣ x.num ↔ padicNorm p x ≤ ((p:ℚ)⁻¹)^e := by
  have hnorm : padicNorm p (x.num:ℤ) ≤ ((p:ℚ)⁻¹)^e ↔ (p:ℤ)^e ∣ x.num := by
    simpa only [zpow_neg, zpow_natCast, inv_pow, Nat.cast_pow] using
      (padicNorm.dvd_iff_norm_le (p:=p) (n:=e) (z:=x.num)).symm
  have hx : padicNorm p x = padicNorm p (x.num:ℤ) / padicNorm p (x.den:ℕ) := by
    conv_lhs => arg 2; rw [← x.num_div_den]
    exact padicNorm.div _ _
  constructor
  · intro hn
    have hp : p.Prime := Fact.out
    have hnp : (p:ℤ) ∣ x.num := (dvd_pow_self _ he).trans hn
    have hden : ¬ p ∣ x.den := by
      intro hd
      exact hp.not_dvd_one ((Nat.dvd_gcd (Int.natCast_dvd.mp hnp) hd).trans
        (by simp [x.reduced.gcd_eq_one]))
    rw [hx, (padicNorm.nat_eq_one_iff _).mpr hden, div_one]
    exact hnorm.mpr hn
  · intro h
    apply hnorm.mp
    have hmul := smallMul h (padicNorm.of_nat (p:=p) x.den)
    rwa [mul_one, Rat.mul_den_eq_num] at hmul

private theorem unitDen {n : ℕ} (hn : ¬p ∣ n) : padicNorm p (n:ℚ) = 1 :=
  (padicNorm.nat_eq_one_iff _).mpr hn

private theorem shiftedInv (j r : ℕ) (hr : 0 < r) (hrp : r < p) :
    padicNorm p ((2:ℚ)^r/(p*j+r:ℕ) - (2:ℚ)^r/r) ≤ (p:ℚ)⁻¹ := by
  have hnr := Nat.not_dvd_of_pos_of_lt hr hrp
  have hn : ¬ p ∣ p*j+r := fun hd => hnr ((Nat.dvd_add_iff_right (dvd_mul_right p j)).mpr hd)
  have he : (2:ℚ)^r/(p*j+r:ℕ) - (2:ℚ)^r/r =
      (p:ℚ) * (-(2:ℚ)^r * j) / ((p*j+r:ℕ)*(r:ℕ):ℕ) := by
    push_cast
    field_simp [show (r:ℚ) ≠ 0 by positivity, show (p:ℚ)*j+r ≠ 0 by positivity]
    ring
  have hp : p.Prime := Fact.out
  rw [he, padicNorm.div, unitDen (fun h => (hp.dvd_mul.mp h).elim hn hnr), div_one]
  have hz : padicNorm p (-(2:ℚ)^r * j) ≤ 1 := by
    rw [show -(2:ℚ)^r*(j:ℚ) = ((-(2:ℤ)^r * j : ℤ):ℚ) by push_cast; ring]
    exact padicNorm.of_int _
  simpa [padicNorm_p_of_prime] using smallMul (le_of_eq (padicNorm_p_of_prime (p:=p))) hz

private theorem leadingStep (q j : ℕ) (hq : (p:ℤ) ∣ (q:ℤ)-2) (hj : j+1 < p) :
    padicNorm p (((q:ℚ)^(j+1)-(2:ℚ)^(j+1))/(j+1:ℕ) - (q-2:ℚ)*2^j)
      ≤ ((p:ℚ)⁻¹)^2 := by
  obtain ⟨z,hz⟩ := firstOrderPower 2 ((q:ℤ)-2) j
  rw [show (2:ℤ)+((q:ℤ)-2) = q by ring] at hz
  have hq2 : (p:ℤ)^2 ∣ ((q:ℤ)-2)^2*z := dvd_mul_of_dvd_left (pow_dvd_pow_of_dvd hq 2) _
  have hd : (p:ℤ)^2 ∣ (q:ℤ)^(j+1)-(2:ℤ)^(j+1)-(j+1:ℕ)*(2:ℤ)^j*((q:ℤ)-2) := hz.symm ▸ hq2
  have hnorm : padicNorm p (((q:ℚ)^(j+1)-(2:ℚ)^(j+1)) - (j+1:ℕ)*(2:ℚ)^j*(q-2)) ≤
      ((p:ℚ)⁻¹)^2 := by
    have h := (padicNorm.dvd_iff_norm_le (p:=p) (n:=2)).mp (by exact_mod_cast hd)
    push_cast at h
    simpa using h
  have he : ((q:ℚ)^(j+1)-(2:ℚ)^(j+1))/(j+1:ℕ) - (q-2:ℚ)*2^j =
      (((q:ℚ)^(j+1)-(2:ℚ)^(j+1)) - (j+1:ℕ)*(2:ℚ)^j*(q-2))/(j+1:ℕ) := by
    push_cast
    field_simp
  rw [he,padicNorm.div,unitDen (Nat.not_dvd_of_pos_of_lt (by omega) hj),div_one]
  exact hnorm

private theorem powDifference (q j : ℕ) (hq : (p:ℤ) ∣ (q:ℤ)-2) :
    padicNorm p ((q:ℚ)^j-(2:ℚ)^j) ≤ (p:ℚ)⁻¹ := by
  have h := hq.trans (sub_dvd_pow_sub_pow (q:ℤ) 2 j)
  have hh : ((p^1:ℕ):ℤ) ∣ (q:ℤ)^j-2^j := by simpa using h
  have hm := (padicNorm.dvd_iff_norm_le (p:=p)).mp hh
  push_cast at hm
  simpa using hm

private theorem normFermat : (p:ℤ) ∣ (2:ℤ)^p - 2 := by
  apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp
  push_cast
  have hh : (2:ZMod p)^p = 2 := by simpa [ZMod.card] using FiniteField.pow_card (2:ZMod p)
  rw [hh, sub_self]

/-- The nonmultiple terms cancel the first-order change in the multiple terms. -/
theorem blockCongruence (hp : 3 < p) {m : ℕ} (hm : 0 < m) (hmp : m < p) :
    padicNorm p ((p:ℚ)*ratExpression (p*m) - ratExpression m) ≤ ((p:ℚ)⁻¹)^2 := by
  let A : ℕ := 2^p
  let C (j : ℕ) : ℚ := ∑ i ∈ range (p-1), (2:ℚ)^(i+1)/(p*j+(i+1):ℕ)
  have hp0 : 0 < p := by omega
  have hA : (A:ℚ) = (2:ℚ)^p := by simp [A]
  have hAd : (p:ℤ) ∣ (A:ℤ) - 2 := by simpa [A] using (normFermat (p:=p))
  have hC0 : padicNorm p (C 0) ≤ 1 := by
    apply padicNorm.sum_le' (ht := by norm_num)
    intro i hi
    have hi' := mem_range.mp hi
    rw [Nat.mul_zero, zero_add, padicNorm.div,
      unitDen (Nat.not_dvd_of_pos_of_lt (by omega) (by omega : i+1 < p)), div_one]
    simpa using (normIntPow (p:=p) 2 (i+1))
  have hC (j : ℕ) : padicNorm p (C j-C 0) ≤ (p:ℚ)⁻¹ := by
    dsimp [C]
    rw [← sum_sub_distrib]
    apply padicNorm.sum_le' (ht := by positivity)
    intro i hi
    have hi' := mem_range.mp hi
    simpa using (shiftedInv (p:=p) j (i+1) (by omega) (by omega))
  have hlinear : (A:ℚ)-2+(p:ℚ)*C 0 = (p:ℚ)*ratExpression p := by
    unfold ratExpression
    rw [if_pos hp0]
    have he : p = p-1+1 := by omega
    have hsplit : (∑ i ∈ range p, (2:ℚ)^(i+1)/(i+1:ℚ)) = C 0 + (A:ℚ)/p := by
      conv_lhs => arg 1; rw [he]
      rw [sum_range_succ]
      have hn : (↑(p-1:ℕ):ℚ)+1 = p := by exact_mod_cast he.symm
      simp only [C, Nat.mul_zero, Nat.cast_add, Nat.cast_zero, zero_add, Nat.cast_one, hn, ← he, hA]
    rw [hsplit]
    field_simp [show (p:ℚ) ≠ 0 by positivity]
    ring
  have hl : padicNorm p ((A:ℚ)-2+(p:ℚ)*C 0) ≤ ((p:ℚ)⁻¹)^2 := by
    rw [hlinear]
    have hh := (normNum (p:=p) (e:=2) (by decide)).mp
      (Int.modEq_zero_iff_dvd.mp (OMA.R_OeisA108866_conjecture_R1.prime_congruence hp))
    have hbound : padicNorm p (ratExpression p) ≤ ((p:ℚ)⁻¹)^2 := hh
    rw [padicNorm.mul, padicNorm_p_of_prime]
    have hi : (p:ℚ)⁻¹ ≤ 1 := by rw [← padicNorm_p_of_prime]; exact padicNorm_p_lt_one_of_prime.le
    exact (mul_le_of_le_one_left (padicNorm.nonneg _) hi).trans hbound
  have hterm (j : ℕ) (hj : j ∈ range m) :
      padicNorm p (((A:ℚ)^(j+1)-(2:ℚ)^(j+1))/(j+1:ℕ) +
                    (p:ℚ)*(A:ℚ)^j*C j) ≤ ((p:ℚ)⁻¹)^2 := by
    have hjp : j+1 < p := by have := mem_range.mp hj; omega
    let L : ℚ := ((A:ℚ)^(j+1)-(2:ℚ)^(j+1))/(j+1:ℕ) - ((A:ℚ)-2)*2^j
    let E : ℚ := (A:ℚ)^j*(C j-C 0) + ((A:ℚ)^j-(2:ℚ)^j)*C 0
    have hL : padicNorm p L ≤ ((p:ℚ)⁻¹)^2 := leadingStep A j hAd hjp
    have hE : padicNorm p E ≤ (p:ℚ)⁻¹ := by
      apply smallAdd
      · have ht : padicNorm p ((A:ℚ)^j) ≤ 1 := by
          simpa only [Int.cast_natCast] using normIntPow (p:=p) (A:ℤ) j
        simpa only [one_mul] using smallMul ht (hC j)
      · simpa only [mul_one] using smallMul (powDifference A j hAd) hC0
    have hEp : padicNorm p ((p:ℚ)*E) ≤ ((p:ℚ)⁻¹)^2 := by
      simpa [pow_two, padicNorm_p_of_prime] using
        smallMul (le_of_eq (padicNorm_p_of_prime (p:=p))) hE
    have hlast : padicNorm p ((2:ℚ)^j*((A:ℚ)-2+(p:ℚ)*C 0)) ≤ ((p:ℚ)⁻¹)^2 := by
      have ht : padicNorm p ((2:ℚ)^j) ≤ 1 := by
        simpa only [Int.cast_ofNat] using normIntPow (p:=p) 2 j
      simpa only [one_mul] using smallMul ht hl
    convert smallAdd (smallAdd hL hEp) hlast using 2
    dsimp only [L,E]
    ring
  rw [splitExpression hp0 hm]
  have hFm : ratExpression m = -2/(m:ℚ) + ∑ j ∈ range m, (2:ℚ)^(j+1)/(j+1:ℕ) := by
    simp [ratExpression, hm]
  rw [hFm]
  simp only [← hA]
  have he : (-2/(m:ℚ) + ∑ j ∈ range m, (A:ℚ)^(j+1)/(j+1:ℕ) +
      ∑ j ∈ range m, (p:ℚ)*(A:ℚ)^j*C j) -
      (-2/(m:ℚ) + ∑ j ∈ range m, (2:ℚ)^(j+1)/(j+1:ℕ)) =
      ∑ j ∈ range m, (((A:ℚ)^(j+1)-(2:ℚ)^(j+1))/(j+1:ℕ) + (p:ℚ)*(A:ℚ)^j*C j) := by
    simp_rw [sub_div, sum_add_distrib, sum_sub_distrib]
    ring
  change padicNorm p ((-2/(m:ℚ) + ∑ j ∈ range m, (A:ℚ)^(j+1)/(j+1:ℕ) +
      ∑ j ∈ range m, (p:ℚ)*(A:ℚ)^j*C j) -
      (-2/(m:ℚ) + ∑ j ∈ range m, (2:ℚ)^(j+1)/(j+1:ℕ))) ≤ _
  rw [he]
  exact padicNorm.sum_le' hterm (by positivity)

/-- Passing at p*m forces a square prime factor in the cofactor numerator. -/
theorem cofactorSquare (hp : 3 < p) {m : ℕ} (hm : 0 < m) (hmp : m < p)
    (h : (ratExpression (p*m)).num ≡ 0 [ZMOD ((p*m:ℕ):ℤ)^2]) :
    (p:ℤ)^2 ∣ (ratExpression m).num := by
  have hd : (p:ℤ)^2 ∣ (ratExpression (p*m)).num :=
    (pow_dvd_pow_of_dvd (by exact_mod_cast dvd_mul_right p m) 2).trans (Int.modEq_zero_iff_dvd.mp h)
  have hd' := (normNum (p:=p) (e:=2) (by decide)).mp hd
  have hd'' : padicNorm p ((p:ℚ)*ratExpression (p*m)) ≤ ((p:ℚ)⁻¹)^2 := by
    rw [padicNorm.mul, padicNorm_p_of_prime]
    have hi : (p:ℚ)⁻¹ ≤ 1 := by rw [← padicNorm_p_of_prime]; exact padicNorm_p_lt_one_of_prime.le
    exact (mul_le_of_le_one_left (padicNorm.nonneg _) hi).trans hd'
  apply (normNum (p:=p) (e:=2) (by decide)).mpr
  convert smallSub hd'' (blockCongruence hp hm hmp) using 2
  ring

end A108866Blocks

namespace A108866Blocks
open OeisA108866

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1500000 in
theorem finiteSquare : ∀ p : Fin 128, p.val.Prime → ∀ m : Fin 128,
    1 < m.val → m.val < p.val → ¬ 2 ∣ m.val → ¬ 3 ∣ m.val →
      ¬ (p.val:ℤ)^2 ∣ (ratExpression m.val).num := by
  dsimp [ratExpression]
  decide +kernel

end A108866Blocks

namespace OMA.R_OeisA108866_conjecture_R1_H2_R1
open Finset OeisA108866

/-- The remaining semiprime case requires a square factor in the cofactor numerator. -/
def H1 : Prop :=
  let leadingSum (p a : ℕ) [Fact p.Prime] : ZMod p :=
    ∑ k ∈ range a, (2:ZMod p)^(k+1) / (k+1:ZMod p)
  let digitTest (p d n : ℕ) [Fact p.Prime] : ZMod p :=
    leadingSum p (n/p^d) - if p^d ∣ n then (2:ZMod p) / (n/p^d:ℕ) else 0
  let clean (p : ℕ) [Fact p.Prime] : Prop := ∀ a : Fin p, 0 < a.val →
      leadingSum p a ≠ 0 ∧ (1 < a.val → ¬ 2 ∣ a.val → leadingSum p a - 2/(a.val:ZMod p) ≠ 0)
  let passes (n : ℕ) : Prop := (ratExpression n).num ≡ 0 [ZMOD (n^2:ℤ)]
  let primePower (n : ℕ) : Prop := ∃ p e : ℕ, p.Prime ∧ 2 ≤ e ∧ n = p^e
  let remaining (n : ℕ) : Prop :=
    ¬ 2 ∣ n ∧ ¬ 3 ∣ n ∧ ¬ primePower n ∧
    ∀ p (hp : p.Prime), p ∣ n →
      letI : Fact p.Prime := ⟨hp⟩
      ¬ clean p ∧ digitTest p (Nat.log p n) n = 0
  ∀ p m : ℕ, p.Prime → 128 ≤ p → 1 < m → m < p → remaining (p*m) →
      (p:ℤ)^2 ∣ (ratExpression m).num → m.Prime → ¬ passes (p*m)

/-- The remaining case with composite cofactor and the same square obstruction. -/
def H2 : Prop :=
  let leadingSum (p a : ℕ) [Fact p.Prime] : ZMod p :=
    ∑ k ∈ range a, (2:ZMod p)^(k+1) / (k+1:ZMod p)
  let digitTest (p d n : ℕ) [Fact p.Prime] : ZMod p :=
    leadingSum p (n/p^d) - if p^d ∣ n then (2:ZMod p) / (n/p^d:ℕ) else 0
  let clean (p : ℕ) [Fact p.Prime] : Prop := ∀ a : Fin p, 0 < a.val →
      leadingSum p a ≠ 0 ∧ (1 < a.val → ¬ 2 ∣ a.val → leadingSum p a - 2/(a.val:ZMod p) ≠ 0)
  let passes (n : ℕ) : Prop := (ratExpression n).num ≡ 0 [ZMOD (n^2:ℤ)]
  let primePower (n : ℕ) : Prop := ∃ p e : ℕ, p.Prime ∧ 2 ≤ e ∧ n = p^e
  let remaining (n : ℕ) : Prop :=
    ¬ 2 ∣ n ∧ ¬ 3 ∣ n ∧ ¬ primePower n ∧
    ∀ p (hp : p.Prime), p ∣ n →
      letI : Fact p.Prime := ⟨hp⟩
      ¬ clean p ∧ digitTest p (Nat.log p n) n = 0
  ∀ p m : ℕ, p.Prime → 128 ≤ p → 1 < m → m < p → remaining (p*m) →
      (p:ℤ)^2 ∣ (ratExpression m).num → ¬ m.Prime → ¬ passes (p*m)

theorem main : H1 → H2 → OMA.R_OeisA108866_conjecture_R1.H2 := by
  intro hprime hcomposite p m hp hm hmp hr _ hpass
  letI : Fact p.Prime := ⟨hp⟩
  have htwo : ¬ 2 ∣ m := fun h => hr.1 (dvd_mul_of_dvd_right h p)
  have hthree : ¬ 3 ∣ m := fun h => hr.2.1 (dvd_mul_of_dvd_right h p)
  have hp3 : 3 < p := by omega
  have hsq := A108866Blocks.cofactorSquare hp3 (by omega) hmp hpass
  by_cases hb : p < 128
  · exact A108866Blocks.finiteSquare ⟨p,hb⟩ hp ⟨m,hmp.trans hb⟩ hm hmp htwo hthree hsq
  by_cases hmp' : m.Prime
  · exact hprime p m hp (by omega) hm hmp hr hsq hmp' hpass
  · exact hcomposite p m hp (by omega) hm hmp hr hsq hmp' hpass

end OMA.R_OeisA108866_conjecture_R1_H2_R1
