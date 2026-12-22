import FormalConjectures.Paper.PartitionParity
import Mathlib

/-!
Reduction of `bellaiche_nicolas.odd_explicit` to a support estimate for the single mod-2 form
`Delta^5` on the middle range, plus its already-known large-range companion.

`Delta^5 mod 2` is completely explicit (Nicolas, IJNT 2 (2006) 469-487): `Delta = sum q^((2m+1)^2)`
and `Delta^5 = Delta * Delta(q^4)`, so `coeff_n (Delta^5)` is the parity of the number of
representations `n = x^2 + 4y^2` with `x, y` positive odd (i.e. `r_2(n)/8 mod 2`); the support is
`{n = p^(4m+1) h^2 : p prime, p = 5 mod 8}` and is asymptotic to `(pi^2/32) y/log y`.

Proved here, with no sorry: the (6.13)-(6.16) transfer in the `k = 5`, `h = 1` instance,
`supp(Delta^5)(8x) <= #odd p(n) * sqrt(3 x)` for `x >= 4` (the lemmas `support_witness` and
`transfer` are the merged proof of the step `...R1.H2.R1.H1`, PR #93037, re-stated for an
arbitrary `h <= (2/3) sqrt x` rather than the paper's `h >= 4` regime), and the arithmetic
comparison `0.037 (log 8x) <= (8/(5 sqrt 3)) (log x)^(7/8)` on `2 <= x` with `8x <= exp (exp 24)`,
which only needs `log x <= 21^8` and `log x >= log 4`. Hence `H1` and `H2` together give the whole
target.
-/

open PowerSeries PowerSeries.WithPiTopology Finset

namespace OMA.R_PartitionParity_bellaiche_nicolas_odd_explicit_R4

namespace PartitionTransfer

-- The inverse-series lemma is from the merged proof of PartitionParity.kolberg by @LordMike.
theorem prod_eq_one :
    (PowerSeries.mk fun n => (Nat.partitionNumber n : ZMod 2)) * pentagonalSeries (ZMod 2) = 1 := by
  let _ : TopologicalSpace (ZMod 2) := ⊥
  have _ : DiscreteTopology (ZMod 2) := ⟨rfl⟩
  have h1 : (PowerSeries.mk fun n => (Nat.partitionNumber n : ZMod 2)) =
      ∏' i, ∑' j : ℕ, (X ^ ((i + 1) * j) : (ZMod 2)⟦X⟧) := by
    have := Nat.Partition.powerSeriesMk_card_restricted_eq_tprod (ZMod 2) (fun _ => True)
    simpa [Nat.Partition.restricted, Nat.partitionNumber] using this
  have hm : Multipliable (fun i : ℕ => ∑' j : ℕ, (X ^ ((i + 1) * j) : (ZMod 2)⟦X⟧)) := by
    simpa using Nat.Partition.multipliable_powerSeriesMk_card_restricted (ZMod 2) (fun _ => True)
  rw [← tprod_one_sub_X_pow, h1, ← hm.tprod_mul (multipliable_one_sub_X_pow _)]
  have h2 : ∀ i : ℕ, (∑' j : ℕ, (X ^ ((i + 1) * j) : (ZMod 2)⟦X⟧)) * (1 - X ^ (i + 1)) = 1 := by
    intro i
    have := tsum_pow_mul_one_sub_of_constantCoeff_eq_zero (R := ZMod 2)
      (f := (X ^ (i+1) : (ZMod 2)⟦X⟧)) (by simp)
    simpa [pow_mul] using this
  simp_rw [h2]
  exact tprod_one


theorem char_two_expand (P : PowerSeries (ZMod 2)) (i : ℕ) :
    P^(2^i) = PowerSeries.expand (2^i) (by positivity) P := by
  have f : iterateFrobenius (ZMod 2) 2 i = RingHom.id _ := by
    apply RingHom.ext
    intro x
    obtain ⟨n, rfl⟩ := ZMod.natCast_zmod_surjective x
    simp
  have g := MvPowerSeries.map_iterateFrobenius_expand 2 (by decide : 2 ≠ 0) P i
  rw [f,MvPowerSeries.map_id] at g
  exact g.symm

theorem support_witness (e n : ℕ) :
    let t := 4^(e+1)
    let k := (t-1)/3
    let E := pentagonalSeries (ZMod 2)
    let Δ := X * E^24
    coeff n (Δ^k) ≠ 0 →
      ∃ a : ℕ, Odd (Nat.partitionNumber a) ∧ ∃ z : ℤ,
        n = k + 8*a + (8*t)*pentagonal z := by
  classical
  intro t k E Δ hn
  let P := PowerSeries.mk fun a => (Nat.partitionNumber a : ZMod 2)
  have hp : P*E=1 := prod_eq_one
  have hmod : t % 3 = 1 := by
    dsimp [t]; rw [Nat.pow_mod]; norm_num
  have ht : 0 < t := by dsimp [t]; positivity
  have hpow : 24*k+8 = 8*t := by dsimp [k]; omega
  have texp : 8*t = 2^(3+2*(e+1)) := by
    dsimp [t]; rw [pow_add 2 3, pow_mul 2 2]; norm_num
  have factor : Δ^k = X^k * (PowerSeries.expand 8 (by decide) P *
      PowerSeries.expand (8*t) (by positivity) E) := by
    have h₈ : P^8 = PowerSeries.expand 8 (by decide) P := char_two_expand P 3
    have ht' : E^(8*t) = PowerSeries.expand (8*t) (by positivity) E := by
      simpa only [texp] using char_two_expand E (3+2*(e+1))
    dsimp [Δ]; rw [mul_pow, ←pow_mul, ←h₈, ←ht', ←hpow, pow_add]
    have hunit : P^8*E^8=1 := by rw [←mul_pow, hp, one_pow]
    rw [show P ^ 8 * (E ^ (24*k) * E ^ 8) = E ^ (24*k) * (P^8*E^8) by ring,hunit,mul_one]
  rw [factor,coeff_X_pow_mul'] at hn
  split at hn
  next hkn =>
    rw [coeff_mul] at hn
    obtain ⟨ij, hij, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hn
    obtain ⟨u,v⟩ := ij
    have huv : u+v=n-k := by simpa using hij
    obtain ⟨hu,hv⟩ := mul_ne_zero_iff.mp hne
    rw [coeff_expand] at hu hv
    split at hu
    next h8 =>
      split at hv
      next ht8 =>
        have hpodd : Odd (Nat.partitionNumber (u/8)) := by
          simpa [P, ZMod.natCast_eq_zero_iff_even] using hu
        have hz : v/(8*t) ∈ Set.range pentagonal := by
          by_contra hz
          exact hv (coeff_pentagonalSeries_eq_zero _ hz)
        obtain ⟨z,hz⟩ := hz
        refine ⟨u/8,hpodd,z,?_⟩
        rw [hz, Nat.mul_div_cancel' h8, Nat.mul_div_cancel' ht8]
        omega
      next => contradiction
    next => contradiction
  next => contradiction

open Real

theorem z_square (z : ℤ) : z^2 ≤ (pentagonal z : ℤ) := by
  have hh := two_mul_natCast_pentagonal z
  rcases le_or_gt z 0 with hn|hp
  · nlinarith [mul_nonneg_of_nonpos_of_nonpos hn (show z-1≤0 by omega)]
  · nlinarith [mul_nonneg hp.le (show 0≤z-1 by omega)]

theorem transfer (x : ℝ) (hx : 2 ≤ x)
    (e h : ℕ) (he : h+1=2^e) (hsmall : (h:ℝ) ≤ 2/3 * sqrt x) :
    let t := 4^(e+1)
    let k := (t-1)/3
    let Δ : PowerSeries (ZMod 2) := X * pentagonalSeries (ZMod 2)^24
    let W := ((Finset.range (⌊8*x⌋₊+1)).filter fun n => coeff n (Δ^k) ≠ 0).card
    (h:ℝ)*W ≤ ({n : ℕ | n ≤ x ∧ Odd (Nat.partitionNumber n)}.ncard:ℝ)*sqrt (3*x) := by
  classical
  intro t k Δ W
  have xp : 0 ≤ x := by linarith
  have teq : t=4*(h+1)^2 := by
    dsimp [t]
    rw [he, ←pow_mul, Nat.mul_comm e 2, pow_mul, pow_succ]
    ring
  let d : ℝ := 2*((h:ℝ)+1)
  have dp : 0 < d := by dsimp [d]; positivity
  have td : (t:ℝ)=d^2 := by rw [teq]; push_cast; dsimp [d]; ring
  let B := ⌊sqrt x / d⌋₊
  let I := Finset.Icc (-(B:ℤ)) (B:ℤ)
  let A := (Finset.range (⌊x⌋₊+1)).filter fun a => Odd (Nat.partitionNumber a)
  let F (az : ℕ × ℤ) := k+8*az.1+8*t*pentagonal az.2
  have cardW : W ≤ A.card * (2*B+1) := by
    have sub : ((Finset.range (⌊8*x⌋₊+1)).filter fun n => coeff n (Δ^k) ≠ 0) ⊆
        (A ×ˢ I).image F := by
      intro n hn
      obtain ⟨hn₁,hn₂⟩ := Finset.mem_filter.mp hn
      have nr : (n:ℝ) ≤ 8*x := (Nat.le_floor_iff (by positivity)).mp (by simpa using hn₁)
      obtain ⟨a,ha,z,hz⟩ := support_witness e n hn₂
      change n=k+8*a+8*t*pentagonal z at hz
      have nr' : (k:ℝ)+8*a+8*t*(pentagonal z:ℝ) ≤ 8*x := by
        rw [hz] at nr; push_cast at nr; exact nr
      have ar : (a:ℝ) ≤ x := by nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) t) (Nat.cast_nonneg (pentagonal z))]
      have zsq : (z:ℝ)^2 ≤ (pentagonal z:ℝ) := by exact_mod_cast z_square z
      have bound : (d * |(z:ℝ)|)^2 ≤ x := by
        rw [mul_pow, sq_abs, ←td]
        nlinarith [mul_le_mul_of_nonneg_left zsq (Nat.cast_nonneg t)]
      have za : (z.natAbs:ℝ) ≤ sqrt x / d := by
        rw [le_div_iff₀ dp, Nat.cast_natAbs, Int.cast_abs, mul_comm]
        exact le_sqrt_of_sq_le bound
      have zb : z.natAbs ≤ B := Nat.le_floor za
      have zi : z ∈ I := by
        change z ∈ Finset.Icc _ _
        rw [Finset.mem_Icc]
        omega
      refine Finset.mem_image.mpr ⟨(a,z), Finset.mem_product.mpr ⟨?_,zi⟩,hz.symm⟩
      exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by have := Nat.le_floor ar; omega),ha⟩
    have ci : I.card = 2*B+1 := by dsimp [I]; rw [Int.card_Icc]; omega
    exact (Finset.card_le_card sub).trans ((Finset.card_image_le).trans (by rw [Finset.card_product,ci]))
  have ca : ({n : ℕ | n ≤ x ∧ Odd (Nat.partitionNumber n)} : Set ℕ) = (A : Set ℕ) := by
    ext n; simp [A, Nat.le_floor_iff xp]
  rw [ca, Set.ncard_coe_finset]
  have bb : (B:ℝ) * d ≤ sqrt x := (le_div_iff₀ dp).mp (Nat.floor_le (by positivity))
  have small : (h:ℝ) ≤ 2/3 * sqrt x := hsmall
  have rad : (5/3:ℝ)*sqrt x ≤ sqrt (3*x) := by
    apply le_sqrt_of_sq_le
    nlinarith [Real.sq_sqrt xp]
  have bound : (h:ℝ)*(2*(B:ℝ)+1) ≤ sqrt (3*x) := by
    dsimp [d] at bb
    apply le_trans _ rad
    nlinarith [Nat.cast_nonneg (α := ℝ) B]
  have cw : (W:ℝ) ≤ (A.card:ℝ)*(2*(B:ℝ)+1) := by exact_mod_cast cardW
  calc (h:ℝ)*W ≤ h*((A.card:ℝ)*(2*(B:ℝ)+1)) := by gcongr
       _ = (A.card:ℝ)*(h*(2*(B:ℝ)+1)) := by ring
       _ ≤ _ := by gcongr



end PartitionTransfer

open Real

lemma bound_of_coefficient {x c : ℝ} (hlog : 0 < log x)
    (hc : 0.037 * (log x) ^ (1 / 8 : ℝ) ≤ c) :
    0.037 * √x / (log x) ^ (7 / 8 : ℝ) ≤ c * √x / log x := by
  have hpow : 0 < (log x) ^ (7 / 8 : ℝ) := rpow_pos_of_pos hlog _
  have hsplit : (log x) ^ (7 / 8 : ℝ) * (log x) ^ (1 / 8 : ℝ) = log x := by
    rw [← rpow_add hlog, show (7 / 8 : ℝ) + 1 / 8 = 1 by norm_num, rpow_one]
  apply (div_le_div_iff₀ hpow hlog).2
  calc
    (0.037 * √x) * log x =
        (0.037 * √x) * ((log x) ^ (7 / 8 : ℝ) * (log x) ^ (1 / 8 : ℝ)) :=
      congrArg ((0.037 * √x) * ·) hsplit.symm
    _ = (0.037 * (log x) ^ (1 / 8 : ℝ)) * √x * (log x) ^ (7 / 8 : ℝ) := by ring
    _ ≤ (c * √x) * (log x) ^ (7 / 8 : ℝ) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hc (sqrt_nonneg x)) hpow.le

lemma large_bridge {x h : ℝ} (hx : 2 ≤ x) (hh : log (log x) ≤ 8 * h) :
    0.037 * √x / (log x) ^ (7 / 8 : ℝ) ≤ 0.28 * exp (h - 2) * √x / log x := by
  have hlog : 0 < log x := log_pos (by linarith)
  have hpow : (log x) ^ (1 / 8 : ℝ) ≤ exp h := by
    rw [rpow_def_of_pos hlog]
    exact exp_le_exp.mpr (by linarith)
  have hexp : exp 2 ≤ (2.72 : ℝ) ^ (2 : ℕ) := by
    rw [show exp 2 = (exp 1) ^ (2 : ℕ) by rw [← exp_nat_mul]; norm_num]
    exact pow_le_pow_left₀ (exp_pos _).le (by linarith [exp_one_lt_d9]) _
  have hconst : (0.037 : ℝ) * exp 2 ≤ 0.28 := by nlinarith only [hexp]
  apply bound_of_coefficient hlog
  calc
    0.037 * (log x) ^ (1 / 8 : ℝ) ≤ 0.037 * exp h := mul_le_mul_of_nonneg_left hpow (by norm_num)
    _ ≤ 0.28 * exp (h - 2) := by
      rw [exp_sub, ← mul_div_assoc]
      apply (le_div_iff₀ (exp_pos 2)).2
      calc
        (0.037 * exp h) * exp 2 = (0.037 * exp 2) * exp h := by ring
        _ ≤ 0.28 * exp h := mul_le_mul_of_nonneg_right hconst (exp_pos _).le

/-- The middle-range input, in the effective form in which Nicolas proves it: the support of
`Delta^5` up to `y` is at least `y / (5 log y)`.

Nicolas, *Valeurs impaires de la fonction de partition p(n)*, IJNT 2 (2006) 469-487 proves
`0.249 y/log y <= B_5(y) <= 0.87 y/log y` for `y >= 10^10` from `Delta^5` mod 2, the two-square
divisor formula and explicit estimates for `theta(y; 8, 5)`, plus a finite computation below that;
the measured quotient `B_5(y) log y / y` is `0.40` at `y = 10^4` and `0.36` at `y = 2*10^6`
(against the `0.2` required here). -/
def H1 : Prop := ∀ y : ℝ, 32 ≤ y →
    y / (5 * Real.log y) ≤
      (((Finset.range (⌊y⌋₊ + 1)).filter fun n =>
        PowerSeries.coeff n ((X * pentagonalSeries (ZMod 2) ^ 24) ^ 5) ≠ 0).card : ℝ)

/-- The large-range companion, the paper's (6.18)-(6.20) assembled (this is the open step `R1.H2`
of the merged reduction `R1`; kept here as a hypothesis so that the file is self-contained). -/
def H2 : Prop := ∀ x : ℝ, 2 ≤ x → exp (exp 24) / 8 < x →
  ∃ h : ℕ, log (log x) ≤ 8 * (h : ℝ) ∧
    0.28 * exp ((h : ℝ) - 2) * sqrt x / log x ≤
      ({n : ℕ | n ≤ x ∧ Odd (Nat.partitionNumber n)}.ncard : ℝ)

theorem k5 : (4 ^ (1 + 1) - 1) / 3 = 5 := by norm_num

lemma log8_le : Real.log 8 ≤ 2.0797 := by
  have h2 : Real.log 2 ≤ 0.6931471808 := Real.log_two_lt_d9.le
  have h : Real.log 8 = 3 * Real.log 2 := by
    rw [show (8:ℝ) = 2 ^ 3 by norm_num, Real.log_pow]; norm_num
  rw [h]; linarith

lemma exp24_le : Real.exp 24 ≤ (21:ℝ) ^ 8 := by
  have h1 : Real.exp 1 ≤ 2.7182818286 := Real.exp_one_lt_d9.le
  have h2 : (2.7182818286:ℝ) ^ 3 ≤ 20.09 := by norm_num
  have h3 : Real.exp 3 ≤ 20.09 := by
    have e : Real.exp 3 = (Real.exp 1) ^ 3 := by
      rw [← Real.exp_nat_mul]; norm_num
    rw [e]
    exact (pow_le_pow_left₀ (by positivity) h1 3).trans h2
  have e : Real.exp 24 = (Real.exp 3) ^ 8 := by
    rw [← Real.exp_nat_mul]; norm_num
  rw [e]
  exact (pow_le_pow_left₀ (Real.exp_pos 3).le h3 8).trans (by norm_num)

lemma supp_aux (x : ℝ) (hlx : 0 < Real.log x) (hlog8 : Real.log 8 ≤ 2.0797)
    (hs3 : Real.sqrt 3 ≤ 1.74) :
    0.037 * (Real.log 8 + Real.log x) * (5 * Real.sqrt 3) ≤
      0.3219 * (Real.log x + 2.0797) := by
  have h1 : Real.log 8 + Real.log x ≤ 2.0797 + Real.log x := by linarith
  calc 0.037 * (Real.log 8 + Real.log x) * (5 * Real.sqrt 3)
      = 0.037 * 5 * ((Real.log 8 + Real.log x) * Real.sqrt 3) := by ring
    _ ≤ 0.037 * 5 * ((2.0797 + Real.log x) * 1.74) := by
        have h2 : (0:ℝ) ≤ Real.log 8 + Real.log x :=
          add_nonneg (Real.log_nonneg (by norm_num)) hlx.le
        gcongr
    _ = 0.3219 * (Real.log x + 2.0797) := by ring

lemma log_ge_one (x : ℝ) (hx : 4 ≤ x) : (1:ℝ) ≤ Real.log x := by
  have h1 : Real.exp 1 ≤ 2.7182818286 := Real.exp_one_lt_d9.le
  have hx0 : 0 < x := by linarith
  have h2 : Real.exp 1 ≤ x := by linarith
  exact (Real.le_log_iff_exp_le hx0).mpr h2

lemma key_ineq (x : ℝ) (hlx : 0 < Real.log x) (hx : 4 ≤ x)
    (hlog8 : Real.log 8 ≤ 2.0797) (hs3 : Real.sqrt 3 ≤ 1.74)
    (hpow : Real.log x / 21 ≤ (Real.log x) ^ (7 / 8 : ℝ)) :
    0.037 * (Real.log 8 + Real.log x) * (5 * Real.sqrt 3) ≤
      8 * (Real.log x) ^ (7 / 8 : ℝ) := by
  have hA := supp_aux x hlx hlog8 hs3
  rcases le_or_gt 12 (Real.log x) with ht | ht
  · have hB : 0.3219 * (Real.log x + 2.0797) ≤ (8 / 21) * Real.log x := by
      have hv : (0.3219:ℝ) * 2.0797 ≤ 0.67 := by norm_num
      have hc : (0:ℝ) ≤ 8 / 21 - 0.3219 := by norm_num
      have h2 : (0.67:ℝ) ≤ (8 / 21 - 0.3219) * Real.log x := by
        have h3 := mul_le_mul_of_nonneg_left ht hc
        linarith
      linarith
    have hC : (8 / 21) * Real.log x ≤ 8 * (Real.log x) ^ (7 / 8 : ℝ) := by
      have h2 : (8 / 21) * Real.log x = 8 * (Real.log x / 21) := by ring
      have h3 : 8 * (Real.log x / 21) ≤ 8 * (Real.log x) ^ (7 / 8 : ℝ) := by
        have h4 := mul_le_mul_of_nonneg_left hpow (by norm_num : (0:ℝ) ≤ 8)
        linarith
      linarith [h2, h3]
    linarith [hB, hC]
  · have ht1 : (1:ℝ) ≤ Real.log x := log_ge_one x hx
    have h3 : (1:ℝ) ≤ (Real.log x) ^ (7 / 8 : ℝ) := by
      have h := Real.rpow_le_rpow (by norm_num : (0:ℝ) ≤ 1) ht1 (by norm_num : (0:ℝ) ≤ 7 / 8)
      rwa [Real.one_rpow] at h
    have hB : 0.3219 * (Real.log x + 2.0797) ≤ 8 := by
      have hle : Real.log x + 2.0797 ≤ 12 + 2.0797 := by linarith
      have hv : (0.3219:ℝ) * (12 + 2.0797) ≤ 8 := by norm_num
      have h2 := mul_le_mul_of_nonneg_left hle (by norm_num : (0:ℝ) ≤ 0.3219)
      linarith
    have h4 : (8:ℝ) ≤ 8 * (Real.log x) ^ (7 / 8 : ℝ) := by linarith
    linarith [hA, hB, h4]

lemma key_full (x : ℝ) (hx : 4 ≤ x) (hxe : Real.log x ≤ 21 ^ 8) :
    0.037 * (Real.log 8 + Real.log x) * (5 * Real.sqrt 3) ≤ 8 * (Real.log x) ^ (7 / 8 : ℝ) := by
  have hlx : 0 < Real.log x := Real.log_pos (by linarith)
  have hlog8 : Real.log 8 ≤ 2.0797 := log8_le
  have hs3 : Real.sqrt 3 ≤ 1.74 := (Real.sqrt_le_iff).2 ⟨by norm_num, by norm_num⟩
  have h18 : (Real.log x) ^ (1 / 8 : ℝ) ≤ 21 := by
    have h1 : (Real.log x) ^ (1 / 8 : ℝ) ≤ ((21:ℝ) ^ 8) ^ (1 / 8 : ℝ) :=
      Real.rpow_le_rpow hlx.le hxe (by norm_num)
    have h2 : ((21:ℝ) ^ 8) ^ (1 / 8 : ℝ) = 21 := by
      rw [← Real.rpow_natCast (21:ℝ) 8, ← Real.rpow_mul (by norm_num : (0:ℝ) ≤ 21)]
      norm_num
    linarith
  have hpow : Real.log x / 21 ≤ (Real.log x) ^ (7 / 8 : ℝ) := by
    have hm : (Real.log x) ^ (1 / 8 : ℝ) * (Real.log x) ^ (7 / 8 : ℝ) = Real.log x := by
      rw [← Real.rpow_add hlx]; norm_num
    have h2 := mul_le_mul_of_nonneg_right h18 (Real.rpow_nonneg hlx.le (7 / 8 : ℝ))
    rw [hm] at h2
    linarith
  exact key_ineq x hlx hx hlog8 hs3 hpow

lemma tail5 (x : ℝ) (hx : 4 ≤ x) (hxe : Real.log x ≤ 21 ^ 8) :
    0.037 * Real.sqrt x / (Real.log x) ^ (7 / 8 : ℝ) ≤
      (8 * x / (5 * Real.log (8 * x))) / Real.sqrt (3 * x) := by
  have hx0 : 0 < x := by linarith
  have hlx : 0 < Real.log x := Real.log_pos (by linarith)
  have hL : 0 < (Real.log x) ^ (7 / 8 : ℝ) := Real.rpow_pos_of_pos hlx _
  have key := key_full x hx hxe
  have hsx3 : Real.sqrt (3 * x) = Real.sqrt 3 * Real.sqrt x := Real.sqrt_mul (by norm_num) x
  have hsq3 : Real.sqrt 3 * Real.sqrt 3 = 3 := Real.mul_self_sqrt (by norm_num)
  have hsqx : Real.sqrt x * Real.sqrt x = x := Real.mul_self_sqrt hx0.le
  have hexpand : Real.log (8 * x) = Real.log 8 + Real.log x := Real.log_mul (by norm_num) hx0.ne'
  have hden : 0 < 5 * (Real.log 8 + Real.log x) := by
    have := Real.log_pos (by norm_num : (1:ℝ) < 8); linarith
  rw [hsx3, hexpand, div_le_div_iff₀ hL (by positivity : (0:ℝ) < Real.sqrt 3 * Real.sqrt x)]
  rw [div_mul_eq_mul_div, le_div_iff₀ hden]
  nlinarith [key, hsq3, hsqx, hL, hx0, Real.sqrt_nonneg 3, Real.sqrt_nonneg x,
    Real.rpow_pos_of_pos hlx (7 / 8 : ℝ)]

lemma step5 (x W A : ℝ) (hx : 4 ≤ x) (htr : W ≤ A * Real.sqrt (3 * x))
    (hW : 8 * x / (5 * Real.log (8 * x)) ≤ W) :
    (8 * x / (5 * Real.log (8 * x))) / Real.sqrt (3 * x) ≤ A := by
  rw [div_le_iff₀ (Real.sqrt_pos.2 (by linarith))]
  exact hW.trans htr

lemma arith5 (x W A : ℝ) (hx : 4 ≤ x) (hxe : Real.log x ≤ 21 ^ 8)
    (htr : W ≤ A * Real.sqrt (3 * x))
    (hW : 8 * x / (5 * Real.log (8 * x)) ≤ W) :
    0.037 * Real.sqrt x / (Real.log x) ^ (7 / 8 : ℝ) ≤ A :=
  (tail5 x hx hxe).trans (step5 x W A hx htr hW)

theorem main : H1 → H2 → type_of% @PartitionParity.bellaiche_nicolas.odd_explicit := by
  intro H1 H2 x hx
  by_cases hx4 : x ≤ 4
  · have hx0 : 0 ≤ x := by linarith
    have hlog : (1 / 2 : ℝ) ≤ Real.log x :=
      (show (1 / 2 : ℝ) ≤ Real.log 2 by linarith [Real.log_two_gt_d9]).trans
        (Real.log_le_log (by norm_num) hx)
    have hpow : (1 / 2 : ℝ) ≤ Real.log x ^ (7 / 8 : ℝ) := by
      calc
        (1 / 2 : ℝ) = (1 / 2 : ℝ) ^ (1 : ℝ) := by norm_num
        _ ≤ (1 / 2 : ℝ) ^ (7 / 8 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_ge (by norm_num) (by norm_num) (by norm_num)
        _ ≤ Real.log x ^ (7 / 8 : ℝ) := Real.rpow_le_rpow (by norm_num) hlog (by norm_num)
    have hsqrt : Real.sqrt x ≤ 2 := (Real.sqrt_le_left (by norm_num)).2 (by linarith)
    have hbound : 0.037 * Real.sqrt x / Real.log x ^ (7 / 8 : ℝ) ≤ 1 := by
      apply (div_le_iff₀ (lt_of_lt_of_le (by norm_num) hpow)).2
      linarith
    have hfinite : {n : ℕ | n ≤ x ∧ Odd (Nat.partitionNumber n)}.Finite := by
      refine (Set.finite_Iic ⌊x⌋₊).subset ?_
      intro n hn
      exact (Nat.le_floor_iff hx0).2 hn.1
    have hnonempty : {n : ℕ | n ≤ x ∧ Odd (Nat.partitionNumber n)}.Nonempty := by
      refine ⟨0, ?_, ?_⟩
      · simpa using hx0
      · rw [Nat.partitionNumber_zero]
        exact odd_one
    have hcount : 1 ≤ ({n : ℕ | n ≤ x ∧ Odd (Nat.partitionNumber n)}.ncard : ℝ) := by
      exact_mod_cast hnonempty.ncard_pos hfinite
    exact hbound.trans hcount
  · push_neg at hx4
    by_cases hmid : 8 * x ≤ Real.exp (Real.exp 24)
    · have htr := PartitionTransfer.transfer x hx 1 1 (by norm_num) (by
        show ((1:ℕ) : ℝ) ≤ 2/3 * Real.sqrt x
        have h2 : (1.5:ℝ) ≤ Real.sqrt x := Real.le_sqrt_of_sq_le (by linarith)
        push_cast
        linarith)
      simp only [k5] at htr
      have hxe : Real.log x ≤ 21 ^ 8 := by
        have hxle : x ≤ Real.exp (Real.exp 24) := by linarith
        have h1 : Real.log x ≤ Real.log (Real.exp (Real.exp 24)) :=
          Real.log_le_log (by linarith) hxle
        rw [Real.log_exp] at h1
        exact h1.trans exp24_le
      have hW := H1 (8 * x) (by linarith)
      simp only [Nat.cast_one, one_mul] at htr
      exact arith5 x _ _ hx4.le hxe htr hW
    · push_neg at hmid
      obtain ⟨h, hlog, hbound⟩ := H2 x hx (by linarith)
      exact (large_bridge hx hlog).trans hbound

end OMA.R_PartitionParity_bellaiche_nicolas_odd_explicit_R4
