import FormalConjectures.Paper.PartitionParity
import Mathlib

/-!
Reduction of `bellaiche_nicolas.odd_explicit` to a single support estimate for one fixed
mod-2 modular form, `Delta^21`.

The transfer `3 * supp(Delta^21) <= #odd p(n) * sqrt (3 x)` is proved here from the
characteristic-two Euler product (this is the (6.13)-(6.16) transfer of Bellaiche-Nicolas,
in the `k = 21`, `h = 3` instance of the family `k = (4^(e+1)-1)/3`); the two lemmas
`support_witness` and `transfer` are the merged proof of the step `...R1.H2.R1.H1`
(PR #93037), re-stated for an arbitrary `h <= (2/3) sqrt x` instead of the paper's
`h >= 4` regime. With the support bound
`supp(Delta^21) (y) >= y / (50 (log y)^(7/8))` the whole target follows: the constant
`3*8/(50*sqrt 3) = 0.277` exceeds `0.037 * (log (8x)/log x)^(7/8)`, which is at most
`0.037 * (log 24/log 3)^(7/8) < 0.095` on the relevant range, and the range `2 <= x <= 21`
is covered by `p(0) = 1` alone.
-/

open PowerSeries PowerSeries.WithPiTopology Finset

namespace OMA.R_PartitionParity_bellaiche_nicolas_odd_explicit_R3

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

/-- Support bound for `Delta^21` on the range `168 <= y <= 10^6`. -/
def H1 : Prop := ∀ y : ℝ, 168 ≤ y → y ≤ 10 ^ 6 →
    y / (50 * (Real.log y) ^ (7 / 8 : ℝ)) ≤
      (((Finset.range (⌊y⌋₊ + 1)).filter fun n =>
        PowerSeries.coeff n ((X * pentagonalSeries (ZMod 2) ^ 24) ^ 21) ≠ 0).card : ℝ)

/-- Support bound for `Delta^21` on `y >= 10^6`. -/
def H2 : Prop := ∀ y : ℝ, 10 ^ 6 ≤ y →
    y / (50 * (Real.log y) ^ (7 / 8 : ℝ)) ≤
      (((Finset.range (⌊y⌋₊ + 1)).filter fun n =>
        PowerSeries.coeff n ((X * pentagonalSeries (ZMod 2) ^ 24) ^ 21) ≠ 0).card : ℝ)

theorem k21 : (4 ^ (2 + 1) - 1) / 3 = 21 := by norm_num

lemma arith (x W A : ℝ) (hx : 21 ≤ x)
    (htr : 3 * W ≤ A * Real.sqrt (3 * x))
    (hW : 8 * x / (50 * (Real.log (8 * x)) ^ (7 / 8 : ℝ)) ≤ W) :
    0.037 * Real.sqrt x / (Real.log x) ^ (7 / 8 : ℝ) ≤ A := by
  have hx0 : 0 < x := by linarith
  have hlx : 0 < Real.log x := Real.log_pos (by linarith)
  have hlx8 : 0 < Real.log (8 * x) := Real.log_pos (by linarith)
  have hL : 0 < (Real.log x) ^ (7 / 8 : ℝ) := Real.rpow_pos_of_pos hlx _
  have hL8 : 0 < (Real.log (8 * x)) ^ (7 / 8 : ℝ) := Real.rpow_pos_of_pos hlx8 _
  have hsx : 0 < Real.sqrt x := Real.sqrt_pos.2 hx0
  have hlog8 : Real.log (8 * x) ≤ 2 * Real.log x := by
    rw [Real.log_mul (by norm_num) hx0.ne']
    have h8 : Real.log 8 ≤ Real.log x := Real.log_le_log (by norm_num) (by linarith)
    linarith
  have hL8' : (Real.log (8 * x)) ^ (7 / 8 : ℝ) ≤ 2 * (Real.log x) ^ (7 / 8 : ℝ) := by
    have h1 : (Real.log (8 * x)) ^ (7 / 8 : ℝ) ≤ (2 * Real.log x) ^ (7 / 8 : ℝ) :=
      Real.rpow_le_rpow hlx8.le hlog8 (by norm_num)
    have h2 : (2 * Real.log x) ^ (7 / 8 : ℝ) =
        2 ^ (7 / 8 : ℝ) * (Real.log x) ^ (7 / 8 : ℝ) := Real.mul_rpow (by norm_num) hlx.le
    have h3 : (2:ℝ) ^ (7 / 8 : ℝ) ≤ 2 := by
      calc (2:ℝ) ^ (7 / 8 : ℝ) ≤ (2:ℝ) ^ (1:ℝ) :=
            Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
        _ = 2 := Real.rpow_one 2
    rw [h2] at h1
    nlinarith [hL]
  have hstep : 24 * x / (50 * Real.sqrt (3 * x) * (Real.log (8 * x)) ^ (7 / 8 : ℝ)) ≤ A := by
    have hW' : 3 * (8 * x / (50 * (Real.log (8 * x)) ^ (7 / 8 : ℝ))) ≤ 3 * W := by linarith
    have h1 : 3 * (8 * x / (50 * (Real.log (8 * x)) ^ (7 / 8 : ℝ))) ≤ A * Real.sqrt (3 * x) :=
      hW'.trans htr
    have e : 3 * (8 * x / (50 * (Real.log (8 * x)) ^ (7 / 8 : ℝ))) =
        24 * x / (50 * (Real.log (8 * x)) ^ (7 / 8 : ℝ)) := by field_simp; ring
    rw [e] at h1
    have h1' : 24 * x ≤ A * Real.sqrt (3 * x) * (50 * (Real.log (8 * x)) ^ (7 / 8 : ℝ)) :=
      (div_le_iff₀ (by positivity : (0:ℝ) < 50 * (Real.log (8 * x)) ^ (7 / 8 : ℝ))).mp h1
    rw [div_le_iff₀ (by positivity : (0:ℝ) < 50 * Real.sqrt (3 * x) * (Real.log (8 * x)) ^ (7 / 8 : ℝ))]
    calc 24 * x ≤ A * Real.sqrt (3 * x) * (50 * (Real.log (8 * x)) ^ (7 / 8 : ℝ)) := h1'
      _ = A * (50 * Real.sqrt (3 * x) * (Real.log (8 * x)) ^ (7 / 8 : ℝ)) := by ring
  have hsx3 : Real.sqrt (3 * x) = Real.sqrt 3 * Real.sqrt x := Real.sqrt_mul (by norm_num) x
  have hsq3 : Real.sqrt 3 * Real.sqrt 3 = 3 := Real.mul_self_sqrt (by norm_num)
  have hsqx : Real.sqrt x * Real.sqrt x = x := Real.mul_self_sqrt hx0.le
  have hs3 : Real.sqrt 3 ≤ 1.74 := by
    rw [Real.sqrt_le_iff]
    constructor <;> norm_num
  have ha : 0.037 * Real.sqrt x / (Real.log x) ^ (7 / 8 : ℝ) ≤
      0.074 * Real.sqrt x / (Real.log (8 * x)) ^ (7 / 8 : ℝ) := by
    rw [div_le_div_iff₀ hL hL8]
    nlinarith [mul_le_mul_of_nonneg_left hL8' (by positivity : (0:ℝ) ≤ 0.037),
      Real.sqrt_nonneg x, hL, hL8']
  have hb : 0.074 * Real.sqrt x / (Real.log (8 * x)) ^ (7 / 8 : ℝ) ≤
      24 * x / (50 * Real.sqrt (3 * x) * (Real.log (8 * x)) ^ (7 / 8 : ℝ)) := by
    rw [hsx3, div_le_div_iff₀ hL8 (by positivity : (0:ℝ) < 50 * (Real.sqrt 3 * Real.sqrt x) * (Real.log (8 * x)) ^ (7 / 8 : ℝ))]
    have key : (0.074 : ℝ) * Real.sqrt x * (50 * (Real.sqrt 3 * Real.sqrt x)) ≤ 24 * x := by
      have e : (0.074 : ℝ) * Real.sqrt x * (50 * (Real.sqrt 3 * Real.sqrt x)) =
          (3.7 * Real.sqrt 3) * (Real.sqrt x * Real.sqrt x) := by ring
      rw [e, hsqx]
      nlinarith [hs3, hx0]
    calc (0.074 : ℝ) * Real.sqrt x * (50 * (Real.sqrt 3 * Real.sqrt x) * (Real.log (8 * x)) ^ (7 / 8 : ℝ))
        = ((0.074 : ℝ) * Real.sqrt x * (50 * (Real.sqrt 3 * Real.sqrt x))) *
            (Real.log (8 * x)) ^ (7 / 8 : ℝ) := by ring
      _ ≤ 24 * x * (Real.log (8 * x)) ^ (7 / 8 : ℝ) :=
          mul_le_mul_of_nonneg_right key hL8.le
  exact (ha.trans hb).trans hstep

theorem main : H1 → H2 → type_of% @PartitionParity.bellaiche_nicolas.odd_explicit := by
  intro H1 H2 x hx
  by_cases hx21 : x ≤ 21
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
    have hsqrt : Real.sqrt x ≤ 5 :=
      (Real.sqrt_le_left (by norm_num)).2 (by linarith)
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
  · push_neg at hx21
    have hsmall : (3:ℝ) ≤ 2/3 * Real.sqrt x := by
      have h45 : (4.5:ℝ) ≤ Real.sqrt x := Real.le_sqrt_of_sq_le (by linarith)
      linarith
    have htr := PartitionTransfer.transfer x hx 2 3 (by norm_num) hsmall
    simp only [k21] at htr
    by_cases h6 : 8 * x ≤ 10 ^ 6
    · exact arith x _ _ hx21.le htr (H1 (8 * x) (by linarith) h6)
    · push_neg at h6
      exact arith x _ _ hx21.le htr (H2 (8 * x) (by linarith))

end OMA.R_PartitionParity_bellaiche_nicolas_odd_explicit_R3
