import OMAReductions.R_PartitionParity_bellaiche_nicolas_odd_explicit_R4
import Mathlib

-- Reduction PartitionParity.bellaiche_nicolas.odd_explicit.R4.H2.R1 of step PartitionParity.bellaiche_nicolas.odd_explicit.R4.H2
-- Credit: @ordinarybob
-- Consolidates the verified large-range chain for `R1.H2` (identical to `R4.H2`):
-- * Bellaïche–Nicolas Theorem 6 transfer & parameter reduction (`R1.H2.R1`, `R1.H2.R1.H1`) by `@physbuzz` (using `@LordMike`'s inverse-series lemma);
-- * Jacobi's cube identity mod 2 (`R1.H2.R1.H2.R1.H1`) by `@illya-naumov`;
-- * Weighted-odd-squares support reduction (`R1.H2.R1.H2.R1`, `R1.H2.R1.H2.R1.H2.R1`) by `@ordinarybob`.

/-!
Reduces `PartitionParity.bellaiche_nicolas.odd_explicit.R4.H2` directly to three ingredients:
* `H1`: mod-2 Hecke algebra support witnesses (`(∏ p ∈ S, p) * r^2` for `|S| = 2^e - 1` primes `p ≡ 5 (mod 8)`);
* `H2`: explicit prime number theorem lower bound `π(X; 8, 5) ≥ 0.85 X / (4 log X)` for `X ≥ exp(10^9)`;
* `H3`: explicit Mertens lower bound `∑_{p ≤ Y, p ≡ 5 (mod 8)} 1/p ≥ (1/4) log(log Y) - 0.71` for `Y ≥ 200`.
-/

namespace OMA.R_PartitionParity_bellaiche_nicolas_odd_explicit_R4_H2_R1

open Real Filter Finset
open scoped BigOperators Classical

def H1 : Prop := ∀ (e h : ℕ), h + 1 = 2 ^ e → ∀ (S : Finset ℕ), S.card = h →
  (∀ p ∈ S, p.Prime ∧ p % 8 = 5) → ∀ r : ℕ, Odd r → (∀ p ∈ S, ¬ p ∣ r) →
  Odd ((((Finset.range (e + 1)).finsuppAntidiag ((∏ p ∈ S, p) * r ^ 2)).filter fun parts =>
    ∀ place ∈ Finset.range (e + 1), ∃ root : ℕ, parts place = 4 ^ place * (2 * root + 1) ^ 2).card)

def H2 : Prop := ∀ X : ℝ, Real.exp (10 ^ 9 : ℝ) ≤ X →
  0.85 * X / (4 * Real.log X) ≤
    (((Finset.range (⌊X⌋₊ + 1)).filter fun p => p.Prime ∧ p % 8 = 5).card : ℝ)

def H3 : Prop := ∀ Y : ℝ, 200 ≤ Y →
  (1 / 4 : ℝ) * Real.log (Real.log Y) - 0.71 ≤
    ∑ p ∈ (Finset.range (⌊Y⌋₊ + 1)).filter (fun p => p.Prime ∧ p % 8 = 5), (p : ℝ)⁻¹

section Step1Sec

/-
Bellaïche and Nicolas, *Parité des coefficients de formes modulaires*, Theorem 6.
The transfer inequality (6.16) and Hecke support estimate (6.18) imply the requested
large-range bound. The proof chooses a dyadic nilpotence parameter and accounts for
the factorial and logarithmic losses, including the explicit numerical constant.
We use the Euler product Δ = q E(q)^24 in characteristic two, with E the Euler pentagonal series.
-/
namespace Step1

open Real
open scoped Classical


theorem parameter (L : ℝ) (hL : 24 < L) :
    ∃ e h : ℕ, h+1 = 2^e ∧ 4 ≤ h ∧ L ≤ 8*h ∧ 4*((h:ℝ)-1) < L := by
  obtain ⟨q,lo,hi⟩ := exists_nat_pow_near (x := L/8+1) (by linarith) (by norm_num : 1 < (2:ℝ))
  have choose (e : ℕ) (a : L/8+1 ≤ (2:ℝ)^e) (b : (2:ℝ)^e < L/4+2) :
      ∃ e h : ℕ, h+1 = 2^e ∧ 4 ≤ h ∧ L ≤ 8*h ∧ 4*((h:ℝ)-1) < L := by
    let h := 2^e - 1
    have eqn : h+1 = 2^e := by
      have : 0 < (2:ℕ)^e := by positivity
      dsimp [h]; omega
    have ec : (h:ℝ)+1 = (2:ℝ)^e := by exact_mod_cast eqn
    have : (3:ℝ) < h := by linarith
    exact ⟨e,h,eqn,by exact_mod_cast this,by linarith,by linarith⟩
  rcases lo.lt_or_eq with h|h
  · exact choose (q+1) hi.le (by rw [pow_succ]; linarith)
  · exact choose q h.ge (by linarith)

theorem factorial_scaled (m : ℕ) (hm : 1 ≤ m) :
    (m.factorial:ℝ) * exp ((m:ℝ)-1) ≤ sqrt m * (m:ℝ)^m := by
  have hs := Stirling.stirlingSeq'_antitone (Nat.zero_le (m-1))
  change Stirling.stirlingSeq ((m-1)+1) ≤ Stirling.stirlingSeq 1 at hs
  rw [Nat.sub_add_cancel hm, Stirling.stirlingSeq_one, Stirling.stirlingSeq] at hs
  have mp : (0:ℝ) < m := by exact_mod_cast (by omega : 0 < m)
  have two : 0 < sqrt (2:ℝ) := by positivity
  have hd : 0 < sqrt (2*(m:ℝ))*((m:ℝ)/exp 1)^m := by positivity
  have h := (div_le_div_iff₀ hd two).mp hs
  rw [sqrt_mul (by norm_num : (0:ℝ) ≤ 2), div_pow] at h
  rw [exp_sub, show (m:ℝ) = (m:ℝ)*1 by ring, Real.exp_nat_mul]
  field_simp [ne_of_gt (Real.exp_pos 1)] at h ⊢
  nlinarith only [h,two,mul_pos two (show 0 < exp 1 by positivity)]

theorem log_loss (m : ℕ) (hm : 1 ≤ m) (L : ℝ) (hL : 4*(m:ℝ) ≤ L) :
    (4*(m:ℝ))^m ≤ (L - log L)^m * (2*sqrt m) := by
  have mp : (0:ℝ) < m := by exact_mod_cast (by omega : 0 < m)
  have m1 : (1:ℝ) ≤ m := by exact_mod_cast hm
  let b : ℝ := 4*m
  have bp : 0 < b := by dsimp [b]; positivity
  have b1 : 1 ≤ b := by dsimp [b]; linarith
  have LL : 0 < L := lt_of_lt_of_le bp hL
  have hg : b - log b ≤ L - log L := by
    have hh := log_le_sub_one_of_pos (div_pos LL bp)
    rw [log_div LL.ne' bp.ne'] at hh
    have hq : L/b - 1 ≤ L-b := by
      rw [sub_le_iff_le_add,div_le_iff₀ bp]
      nlinarith [mul_nonneg (sub_nonneg.mpr hL) (sub_nonneg.mpr b1)]
    linarith
  let z := log b / b
  have z0 : 0 ≤ z := div_nonneg (log_nonneg b1) bp.le
  have zhalf : z ≤ 1/2 := by
    apply (div_le_iff₀ bp).mpr
    have hf : log 4 ≤ 2 := by
      rw [show (4:ℝ) = 2^2 by norm_num,log_pow]
      norm_num
      linarith [log_le_sub_one_of_pos (by norm_num : 0 < (2:ℝ))]
    dsimp [b]; rw [log_mul (by norm_num) mp.ne']
    linarith [log_le_sub_one_of_pos mp]
  have zp : 0 < 1-z := by linarith
  have lower : -(2*z) ≤ log (1-z) := by
    have hz := one_sub_inv_le_log_of_pos zp
    have hrec : (1-z)⁻¹ ≤ 1+2*z := by
      rw [inv_le_iff_one_le_mul₀ zp]
      nlinarith [mul_nonneg z0 (show 0 ≤ 1-2*z by linarith)]
    linarith
  have hz : z*b = log b := div_mul_cancel₀ _ bp.ne'
  have hl : -log b/2 ≤ (m:ℝ)*log (1-z) := by
    dsimp [b] at hz
    nlinarith [mul_le_mul_of_nonneg_left lower mp.le]
  have hpow := Real.exp_le_exp.mpr hl
  rw [Real.exp_nat_mul, Real.exp_log zp] at hpow
  have hs : exp (-log b/2) = (sqrt b)⁻¹ := by
    rw [neg_div,exp_neg,exp_half,exp_log bp]
  rw [hs] at hpow
  have hmul := (inv_le_iff_one_le_mul₀ (show 0 < sqrt b from sqrt_pos.mpr bp)).mp hpow
  have e : b * (1-z) = b-log b := by nlinarith
  have hbn : 0 ≤ b-log b := e ▸ mul_nonneg bp.le zp.le
  have ha := pow_le_pow_left₀ hbn hg m
  have hb := mul_le_mul_of_nonneg_left hmul (pow_nonneg bp.le m)
  rw [← e, mul_pow] at ha
  have sq : sqrt b = 2*sqrt m := by dsimp [b]; rw [sqrt_mul (by norm_num)]; norm_num
  rw [sq] at hb
  change b^m ≤ _
  nlinarith only [hb,mul_le_mul_of_nonneg_right ha (show 0 ≤ 2*sqrt (m:ℝ) by positivity)]

theorem combined_loss (m : ℕ) (hm : 1 ≤ m) (L : ℝ) (hL : 4*(m:ℝ) ≤ L) :
    ((4:ℝ)^m * m.factorial) * exp ((m:ℝ)-1) ≤
      2*((m:ℝ)+1)*(L-log L)^m := by
  have hf := factorial_scaled m hm
  have ht := log_loss m hm L hL
  rw [mul_pow] at ht
  have lpos : 0 < L := by
    have : (1:ℝ) ≤ m := by exact_mod_cast hm
    linarith
  have nonneg : 0 ≤ L-log L := by linarith [log_le_sub_one_of_pos lpos]
  have sq := Real.sq_sqrt (Nat.cast_nonneg m)
  calc
    _ ≤ (4:ℝ)^m * (sqrt m * (m:ℝ)^m) := by
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left hf (by positivity)
    _ = sqrt m * ((4:ℝ)^m * (m:ℝ)^m) := by ring
    _ ≤ sqrt m * ((L-log L)^m * (2*sqrt m)) :=
          mul_le_mul_of_nonneg_left ht (sqrt_nonneg _)
    _ = 2*(m:ℝ)*(L-log L)^m := by linear_combination 2*(L-log L)^m*sq
    _ ≤ _ := by nlinarith [pow_nonneg nonneg m]

theorem numeric_transfer (x W A : ℝ) (m : ℕ) (hm : 1 ≤ m) (hx : 2 ≤ x)
    (hL : 4*(m:ℝ) ≤ log (log (8*x))) (lg : log (8*x) ≤ 1.001 * log x)
    (hA : 0 ≤ A)
    (transfer : ((m:ℝ)+1)*W ≤ A*sqrt (3*x))
    (support : 0.4*π^2*x*(log (log (8*x))-log (log (log (8*x))))^m ≤
      W*((m.factorial:ℝ)*4^(m+1))*log (8*x)) :
    0.28*exp ((m:ℝ)-1)*sqrt x / log x ≤ A := by
  let L := log (log (8*x))
  let F := (4:ℝ)^m * m.factorial
  let E := exp ((m:ℝ)-1)
  let Y := (L-log L)^m
  have hp : 0 < F := by dsimp [F]; positivity
  have he : 0 < E := exp_pos _
  have hx0 : 0 < x := by linarith
  have lx : 0 < log x := log_pos (by linarith)
  have lx8 : 0 < log (8*x) := log_pos (by linarith)
  have sqp : 0 < sqrt x := sqrt_pos.mpr hx0
  have c := combined_loss m hm L hL
  change F*E ≤ 2*((m:ℝ)+1)*Y at c
  change 0.4*π^2*x*Y ≤ _ at support
  have su : 0.4*π^2*x*Y ≤ W*F*4*log (8*x) := by
    convert support using 1; dsimp [F]; rw [pow_succ]; ring
  have prod : (0.4*π^2*sqrt x*E)*(F*sqrt x) ≤
        (8*sqrt 3*A*log (8*x))*(F*sqrt x) := by
    calc
      _ = (0.4*π^2*x)*(F*E) := by linear_combination 0.4*π^2*F*E * (Real.sq_sqrt hx0.le)
      _ ≤ (0.4*π^2*x)*(2*((m:ℝ)+1)*Y) := by gcongr
      _ = (2*((m:ℝ)+1))*(0.4*π^2*x*Y) := by ring
      _ ≤ (2*((m:ℝ)+1))*(W*F*4*log (8*x)) := by gcongr
      _ = (2*F*4*log (8*x))*(((m:ℝ)+1)*W) := by ring
      _ ≤ (2*F*4*log (8*x))*(A*sqrt (3*x)) := by gcongr
      _ = _ := by rw [sqrt_mul (by norm_num : (0:ℝ) ≤ 3)]; ring
  have clean := le_of_mul_le_mul_right prod (mul_pos hp sqp)
  have cc : 0.28*(8*sqrt 3*1.001) ≤ 0.4*π^2 := by
    have hs : sqrt 3 ≤ 1.74 := (sqrt_le_left (by norm_num)).mpr (by norm_num)
    nlinarith [Real.pi_gt_d4, sq_nonneg (π-3.1415)]
  apply (div_le_iff₀ lx).mpr
  change 0.28*E*sqrt x ≤ A*log x
  apply le_of_mul_le_mul_left (a := 8*sqrt 3*1.001) _ (by positivity)
  calc
    _ = (0.28*(8*sqrt 3*1.001))*(sqrt x*E) := by ring
    _ ≤ 0.4*π^2*(sqrt x*E) := by gcongr
    _ = _ := (mul_assoc _ _ _).symm
    _ ≤ 8*sqrt 3*A*log (8*x) := clean
    _ ≤ 8*sqrt 3*A*(1.001*log x) := by gcongr
    _ = _ := by ring

/-- Comparison of odd partition counts with the support of a power of Δ, (6.16). -/
private def S1H1 : Prop := ∀ x : ℝ, 2 ≤ x → exp (exp 24) / 8 < x →
  let L := log (log (8*x))
  ∀ e h : ℕ, h+1 = 2^e → 4 ≤ h → L ≤ 8*(h:ℝ) → 4*((h:ℝ)-1) < L →
    let k := (4^(e+1)-1)/3
    let Δ : PowerSeries (ZMod 2) := PowerSeries.X * PowerSeries.pentagonalSeries (ZMod 2) ^ 24
    let W := ((Finset.range (⌊8*x⌋₊+1)).filter fun n => PowerSeries.coeff n (Δ^k) ≠ 0).card
    (h:ℝ)*W ≤ ({n : ℕ | n ≤ x ∧ Odd (Nat.partitionNumber n)}.ncard:ℝ) * sqrt (3*x)

/-- Explicit lower bound for the support of the chosen mod-2 form, (6.18). -/
private def S1H2 : Prop := ∀ x : ℝ, 2 ≤ x → exp (exp 24) / 8 < x →
  let L := log (log (8*x))
  ∀ e h : ℕ, h+1 = 2^e → 4 ≤ h → L ≤ 8*(h:ℝ) → 4*((h:ℝ)-1) < L →
    let k := (4^(e+1)-1)/3
    let Δ : PowerSeries (ZMod 2) := PowerSeries.X * PowerSeries.pentagonalSeries (ZMod 2) ^ 24
    let W := ((Finset.range (⌊8*x⌋₊+1)).filter fun n => PowerSeries.coeff n (Δ^k) ≠ 0).card
    let m := h-1
    0.4*π^2*x*(L-log L)^m ≤ (W:ℝ)*((m.factorial:ℝ)*4^(m+1))*log (8*x)

theorem main : S1H1 → S1H2 → OMA.R_PartitionParity_bellaiche_nicolas_odd_explicit_R4.H2 := by
  intro transfer support x hx hlarge
  have h8 : exp (exp 24) < 8*x := by linarith
  have lx8 : exp 24 < log (8*x) := Real.lt_log_iff_exp_lt (by linarith) |>.mpr h8
  have hL : 24 < log (log (8*x)) := (Real.lt_log_iff_exp_lt (lt_trans (exp_pos _) lx8)).mpr lx8
  obtain ⟨e,h,he,hh,hlo,hhi⟩ := parameter _ hL
  have hx8 : log x ≤ log (8*x) := log_le_log (by linarith) (by linarith)
  have lpos : 0 < log x := log_pos (by linarith)
  have ratio : log (8*x) ≤ 1.001 * log x := by
    have hnum : (8000:ℝ) ≤ exp 24 := by
      calc (8000:ℝ) ≤ 2^(24:ℕ) := by norm_num
           _ ≤ (exp 1)^(24:ℕ) := pow_le_pow_left₀ (by norm_num) (by linarith [Real.exp_one_gt_d9]) _
           _ = exp 24 := by rw [← Real.exp_nat_mul]; norm_num
    rw [log_mul (by norm_num) (by linarith : x ≠ 0)] at lx8 ⊢
    linarith [log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 8)]
  refine ⟨h, (log_le_log lpos hx8).trans hlo, ?_⟩
  have one : 1 ≤ h-1 := by omega
  have heq : ((h-1:ℕ):ℝ) = (h:ℝ)-1 := by rw [Nat.cast_sub (by omega : 1 ≤ h)]; norm_num
  have hval : ((h-1:ℕ):ℝ)+1 = h := by linarith
  have shift : ((h-1:ℕ):ℝ)-1 = (h:ℝ)-2 := by linarith
  have t := transfer x hx hlarge e h he hh hlo hhi
  have s := support x hx hlarge e h he hh hlo hhi
  have v := numeric_transfer x _ _ (h-1) one hx (by rw [heq]; exact hhi.le) ratio
    (Nat.cast_nonneg _) (by rw [hval]; exact t) s
  simpa only [shift] using v

end Step1
end Step1Sec

section Step1H1Sec
namespace Step1H1

/- The characteristic-two Euler product bounds the support by odd partition numbers and generalized pentagonal shifts. -/

open PowerSeries PowerSeries.WithPiTopology Finset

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

theorem parameter_small (x : ℝ) (hx : 2 ≤ x) (hlarge : exp (exp 24) / 8 < x)
    (h : ℕ) (hlog : 4*((h:ℝ)-1) < log (log (8*x))) :
    (h:ℝ) ≤ 2/3 * sqrt x := by
  have xp : 0 < x := by linarith
  have e1 : 2 ≤ exp 1 := by linarith [Real.add_one_le_exp (1:ℝ)]
  have e24 : 12 ≤ exp 24 := by linarith [Real.add_one_le_exp (24:ℝ)]
  have e12 : (2:ℝ)^12 ≤ exp 12 := by
    calc _ ≤ (exp 1)^12 := by gcongr
         _ = exp 12 := by rw [← Real.exp_nat_mul]; norm_num
  have rx : 12 ≤ sqrt x := Real.le_sqrt_of_sq_le (by linarith [exp_le_exp.mpr e24])
  have hp : 0 < log (8*x) := log_pos (by linarith)
  have l1 := Real.log_le_sub_one_of_pos hp
  have l2 := Real.log_le_sub_one_of_pos (sqrt_pos.2 xp)
  have l3 := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)
  rw [Real.log_sqrt xp.le] at l2
  rw [Real.log_mul (by norm_num) xp.ne',show (8:ℝ)=2^3 by norm_num, Real.log_pow] at l1 hlog
  norm_num at l1 hlog
  linarith

theorem z_square (z : ℤ) : z^2 ≤ (pentagonal z : ℤ) := by
  have hh := two_mul_natCast_pentagonal z
  rcases le_or_gt z 0 with hn|hp
  · nlinarith [mul_nonneg_of_nonpos_of_nonpos hn (show z-1≤0 by omega)]
  · nlinarith [mul_nonneg hp.le (show 0≤z-1 by omega)]

theorem transfer (x : ℝ) (hx : 2 ≤ x) (hlarge : exp (exp 24)/8 < x)
    (e h : ℕ) (he : h+1=2^e) (hlog : 4*((h:ℝ)-1) < log (log (8*x))) :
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
  have small := parameter_small x hx hlarge h hlog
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

theorem sol : Step1.S1H1 := by
  intro x hx hlarge L e h he _ _ hlog
  exact PartitionTransfer.transfer x hx hlarge e h he hlog

end Step1H1
end Step1H1Sec

section Step2Sec

/- The support in Bellaïche–Nicolas (6.18) counts integers with an odd number of
representations by weighted odd squares, conditional only on Jacobi's cube identity. -/

-- uses note #439252

namespace Step2

open Finset Real
open scoped Classical

private def S2H1 : Prop := ∀ degree : ℕ, PowerSeries.coeff degree (PowerSeries.pentagonalSeries (ZMod 2) ^ 3) =
    if ∃ root : ℕ, 2 * degree = root * (root + 1) then 1 else 0

private def S2H2 : Prop := ∀ bound : ℝ, exp (exp 24) < bound →
  let logHeight := log (log bound)
  ∀ exponent height : ℕ, height + 1 = 2 ^ exponent → 4 ≤ height →
    logHeight ≤ 8 * (height : ℝ) → 4 * ((height : ℝ) - 1) < logHeight →
    let places := range (exponent + 1)
    let count := ((range (⌊bound⌋₊ + 1)).filter fun degree =>
      Odd (((places.finsuppAntidiag degree).filter fun parts =>
        ∀ place ∈ places, ∃ root : ℕ, parts place = 4 ^ place * (2 * root + 1) ^ 2).card)).card
    let order := height - 1
    0.05 * π ^ 2 * bound * (logHeight - log logHeight) ^ order ≤
      (count : ℝ) * ((order.factorial : ℝ) * 4 ^ (order + 1)) * log bound

section Coefficients

private theorem binary_power (series : PowerSeries (ZMod 2)) (exponent : ℕ) :
    series ^ (2 ^ exponent) = PowerSeries.expand (2 ^ exponent) (by positivity) series := by
  have same : iterateFrobenius (ZMod 2) 2 exponent = RingHom.id (ZMod 2) := Subsingleton.elim _ _
  have power := MvPowerSeries.map_iterateFrobenius_expand 2 (by decide) series exponent
  rw [same, MvPowerSeries.map_id] at power
  exact power.symm

private theorem triangular_iff (degree : ℕ) :
    (∃ root : ℕ, degree + 1 = (2 * root + 1) ^ 2) ↔
    8 ∣ degree ∧ ∃ root : ℕ, 2 * (degree / 8) = root * (root + 1) := by
  constructor
  · rintro ⟨root, square⟩
    obtain ⟨half, twice⟩ := Nat.two_dvd_mul_add_one root
    have shape : degree = 8 * half := by nlinarith [square, twice]
    subst degree
    exact ⟨dvd_mul_right _ _, root, by simpa using twice.symm⟩
  · rintro ⟨⟨half, rfl⟩, root, triangle⟩
    simp at triangle
    exact ⟨root, by nlinarith [triangle]⟩

private theorem delta_coeff (jacobi : S2H1) (degree : ℕ) :
    PowerSeries.coeff degree (PowerSeries.X * PowerSeries.pentagonalSeries (ZMod 2) ^ 24) =
      if ∃ root : ℕ, degree = (2 * root + 1) ^ 2 then 1 else 0 := by
  let euler := PowerSeries.pentagonalSeries (ZMod 2)
  have expanded : euler ^ 24 = PowerSeries.expand 8 (by decide) (euler ^ 3) := by
    calc
      euler ^ 24 = (euler ^ 3) ^ (2 ^ 3) := by rw [← pow_mul]; norm_num
      _ = _ := binary_power _ 3
  change PowerSeries.coeff degree (PowerSeries.X * euler ^ 24) = _
  rw [expanded]
  cases degree with
  | zero =>
    have absent : ¬ ∃ root : ℕ, 0 = (2 * root + 1) ^ 2 := by
      rintro ⟨root, same⟩
      have positive : 0 < (2 * root + 1) ^ 2 := by positivity
      omega
    simp [PowerSeries.coeff_zero_eq_constantCoeff, absent]
  | succ degree =>
    rw [PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_expand]
    change (if 8 ∣ degree then PowerSeries.coeff (degree / 8) (PowerSeries.pentagonalSeries (ZMod 2) ^ 3) else 0) = _
    rw [jacobi]
    by_cases square : ∃ root : ℕ, degree + 1 = (2 * root + 1) ^ 2
    · obtain ⟨divisible, triangle⟩ := (triangular_iff degree).mp square
      simp [divisible, triangle, square]
    · have incompatible := (triangular_iff degree).not.mp square
      by_cases divisible : 8 ∣ degree
      · have triangle : ¬ ∃ root : ℕ, 2 * (degree / 8) = root * (root + 1) :=
          fun witness => incompatible ⟨divisible, witness⟩
        rw [if_pos divisible, if_neg triangle, if_neg square]
      · simp [divisible, square]

private theorem scaled_coeff (jacobi : S2H1) (place degree : ℕ) :
    PowerSeries.coeff degree ((PowerSeries.X * PowerSeries.pentagonalSeries (ZMod 2) ^ 24) ^ (4 ^ place)) =
      if ∃ root : ℕ, degree = 4 ^ place * (2 * root + 1) ^ 2 then 1 else 0 := by
  have base : (4 : ℕ) ^ place = 2 ^ (2 * place) := by rw [pow_mul]; norm_num
  conv_lhs => rw [base, binary_power, PowerSeries.coeff_expand, ← base, delta_coeff jacobi]
  by_cases square : ∃ root : ℕ, degree = 4 ^ place * (2 * root + 1) ^ 2
  · obtain ⟨root, same⟩ := square
    have divisible : 4 ^ place ∣ degree := ⟨_, same⟩
    have divided : ∃ root : ℕ, degree / 4 ^ place = (2 * root + 1) ^ 2 :=
      ⟨root, by rw [same, Nat.mul_div_cancel_left _ (by positivity)]⟩
    rw [if_pos divisible, if_pos divided, if_pos ⟨root, same⟩]
  · by_cases divisible : 4 ^ place ∣ degree
    · have missing : ¬ ∃ root : ℕ, degree / 4 ^ place = (2 * root + 1) ^ 2 := by
        rintro ⟨root, same⟩
        exact square ⟨root, by rw [← same, Nat.mul_div_cancel' divisible]⟩
      simp [divisible, missing, square]
    · simp [divisible, square]

private theorem geometric (length : ℕ) : (4 ^ length - 1) / 3 = ∑ place ∈ range length, 4 ^ place := by
  have exactSum : 3 * (∑ place ∈ range length, 4 ^ place) + 1 = 4 ^ length := by
    induction length with
    | zero => simp
    | succ length previous => rw [sum_range_succ, pow_succ]; omega
  omega

private theorem geometric_product (series : PowerSeries (ZMod 2)) (length : ℕ) :
    series ^ (∑ place ∈ range length, 4 ^ place) = ∏ place ∈ range length, series ^ (4 ^ place) := by
  induction length with
  | zero => simp
  | succ length previous => rw [sum_range_succ, prod_range_succ, pow_add, previous]

private theorem odd_representations (jacobi : S2H1) (length degree : ℕ) :
    PowerSeries.coeff degree ((PowerSeries.X * PowerSeries.pentagonalSeries (ZMod 2) ^ 24) ^
      ((4 ^ length - 1) / 3)) ≠ 0 ↔ Odd ((((range length).finsuppAntidiag degree).filter fun parts =>
      ∀ place ∈ range length, ∃ root : ℕ, parts place = 4 ^ place * (2 * root + 1) ^ 2).card) := by
  rw [geometric, geometric_product, PowerSeries.coeff_prod]
  simp_rw [scaled_coeff jacobi, Finset.prod_boole]
  rw [Finset.sum_boole, ZMod.natCast_ne_zero_iff_odd]

end Coefficients

theorem main : S2H1 → S2H2 → Step1.S1H2 := by
  intro jacobi arithmetic limit _ large
  dsimp only
  intro exponent height power minimum lower upper
  have bound : exp (exp 24) < 8 * limit := by linarith
  have counted := arithmetic (8 * limit) bound exponent height power minimum lower upper
  dsimp only at counted ⊢
  simp_rw [odd_representations jacobi]
  rw [show 0.4 * π ^ 2 * limit = 0.05 * π ^ 2 * (8 * limit) by ring]
  exact counted

end Step2
end Step2Sec

section Step2H1Sec
namespace Step2H1

/- Proof of Jacobi cube identity mod 2 for PartitionParity reduction H1. -/

open Finset
open scoped Classical

private def qBinom {R : Type*} [CommRing R] (q : R) : ℕ → ℕ → R
  | 0, 0 => 1
  | 0, _ + 1 => 0
  | _ + 1, 0 => 1
  | n + 1, k + 1 => qBinom q n (k + 1) + q ^ (n - k) * qBinom q n k

private lemma qBinom_eq_zero_of_lt {R : Type*} [CommRing R] (q : R) {n k : ℕ} (h : n < k) :
    qBinom q n k = 0 := by
  induction n generalizing k with
  | zero =>
    cases k with
    | zero => omega
    | succ _ => simp [qBinom]
  | succ n ih =>
    cases k with
    | zero => omega
    | succ k =>
      have hk1 : n < k + 1 := by omega
      have hk2 : n < k := by omega
      simp [qBinom, ih hk1, ih hk2]

private lemma qBinom_self {R : Type*} [CommRing R] (q : R) (n : ℕ) : qBinom q n n = 1 := by
  induction n with
  | zero => simp [qBinom]
  | succ n ih =>
    have h0 : qBinom q n (n + 1) = 0 := qBinom_eq_zero_of_lt q (Nat.lt_succ_self n)
    simp [qBinom, h0, ih]

private lemma qBinom_zero_right {R : Type*} [CommRing R] (q : R) (n : ℕ) :
    qBinom q n 0 = 1 := by
  cases n <;> rfl

private def qProd {R : Type*} [CommRing R] (q : R) (n : ℕ) : R :=
  ∏ i ∈ Finset.range n, (1 - q ^ (i + 1))

private lemma qProd_zero {R : Type*} [CommRing R] (q : R) : qProd q 0 = 1 := by simp [qProd]

private lemma qProd_succ {R : Type*} [CommRing R] (q : R) (n : ℕ) :
    qProd q (n + 1) = qProd q n * (1 - q ^ (n + 1)) := by
  simp [qProd, Finset.prod_range_succ]

private lemma qBinom_mul_qProd {R : Type*} [CommRing R] (q : R) {n k : ℕ} (h : k ≤ n) :
    qProd q k * qProd q (n - k) * qBinom q n k = qProd q n := by
  induction n generalizing k with
  | zero =>
    obtain rfl : k = 0 := by omega
    simp [qProd_zero, qBinom]
  | succ n ih =>
    cases k with
    | zero =>
      simp [qProd_zero, qBinom]
    | succ k =>
      by_cases hkn : k = n
      · subst hkn
        simp [qBinom_self, qProd_zero]
      · have hkle : k ≤ n := by omega
        have hk1le : k + 1 ≤ n := by omega
        have hnk : n - k = (n - (k + 1)) + 1 := by omega
        have ih1 := ih hk1le
        have ih2 := ih hkle
        have hq1 : qProd q (k + 1) = qProd q k * (1 - q ^ (k + 1)) := qProd_succ q k
        have hq2 : qProd q (n - k) = qProd q (n - (k + 1)) * (1 - q ^ (n - k)) := by
          conv_lhs => rw [hnk, qProd_succ]
          have hpow : n - (k + 1) + 1 = n - k := by omega
          rw [hpow]
        have hqb : qBinom q (n + 1) (k + 1) =
            qBinom q n (k + 1) + q ^ (n - k) * qBinom q n k := rfl
        have hsub : n + 1 - (k + 1) = n - k := Nat.succ_sub_succ n k
        rw [hsub, hqb, mul_add]
        have hterm1 : qProd q (k + 1) * qProd q (n - k) * qBinom q n (k + 1) =
            qProd q n * (1 - q ^ (n - k)) := by
          rw [hq2]
          calc
            qProd q (k + 1) * (qProd q (n - (k + 1)) * (1 - q ^ (n - k))) * qBinom q n (k + 1)
                = (qProd q (k + 1) * qProd q (n - (k + 1)) * qBinom q n (k + 1)) *
                    (1 - q ^ (n - k)) := by ring
            _ = qProd q n * (1 - q ^ (n - k)) := by rw [ih1]
        have hterm2 : qProd q (k + 1) * qProd q (n - k) * (q ^ (n - k) * qBinom q n k) =
            qProd q n * (q ^ (n - k) * (1 - q ^ (k + 1))) := by
          rw [hq1]
          calc
            qProd q k * (1 - q ^ (k + 1)) * qProd q (n - k) * (q ^ (n - k) * qBinom q n k)
                = (qProd q k * qProd q (n - k) * qBinom q n k) *
                    (q ^ (n - k) * (1 - q ^ (k + 1))) := by ring
            _ = qProd q n * (q ^ (n - k) * (1 - q ^ (k + 1))) := by rw [ih2]
        rw [hterm1, hterm2]
        calc
          qProd q n * (1 - q ^ (n - k)) + qProd q n * (q ^ (n - k) * (1 - q ^ (k + 1)))
              = qProd q n * (1 - q ^ (n - k + (k + 1))) := by
                rw [pow_add]
                ring
          _ = qProd q (n + 1) := by
                have hexp : n - k + (k + 1) = n + 1 := by omega
                rw [hexp, qProd_succ]

private lemma choose_two_mul_two (n : ℕ) : 2 * n.choose 2 = n * (n - 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.choose_succ_succ, Nat.choose_one_right, show Nat.succ 1 = 2 from rfl]
    simp only [Nat.add_sub_cancel]
    have hmul : 2 * (n + n.choose 2) = 2 * n + 2 * n.choose 2 := by ring
    rw [hmul, ih]
    cases n with
    | zero => simp
    | succ m =>
      simp only [Nat.add_sub_cancel]
      ring

private lemma choose_two_mul_two_int (n : ℕ) :
    2 * (n.choose 2 : ℤ) = (n : ℤ) * ((n : ℤ) - 1) := by
  have h := choose_two_mul_two n
  cases n with
  | zero => simp
  | succ m =>
    simp only [Nat.add_sub_cancel] at h
    have hz : (2 * (m + 1).choose 2 : ℤ) = ((m + 1) * m : ℤ) := by exact_mod_cast h
    push_cast at hz ⊢
    linarith

private lemma sum_range_id_eq_choose_two (n : ℕ) :
    ∑ i ∈ Finset.range n, i = n.choose 2 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ih, Nat.choose_succ_succ, Nat.choose_one_right,
      show Nat.succ 1 = 2 from rfl, add_comm]

private lemma qBinom_theorem {R : Type*} [CommRing R] (q : R) (N : ℕ) (a : R) :
    (∏ k ∈ Finset.range N, (Polynomial.C a - Polynomial.C (q ^ k) * Polynomial.X)) =
      ∑ r ∈ Finset.range (N + 1),
        Polynomial.C ((-1 : R) ^ r * q ^ (r.choose 2) * qBinom q N r * a ^ (N - r)) *
          Polynomial.X ^ r := by
  induction N with
  | zero =>
    simp [qBinom]
  | succ N ih =>
    rw [Finset.prod_range_succ, ih]
    let c : ℕ → R := fun r =>
      (-1 : R) ^ r * q ^ (r.choose 2) * qBinom q N r * a ^ (N - r)
    let d : ℕ → R := fun r =>
      (-1 : R) ^ r * q ^ (r.choose 2) * qBinom q (N + 1) r * a ^ (N + 1 - r)
    change (∑ r ∈ Finset.range (N + 1), Polynomial.C (c r) * Polynomial.X ^ r) *
        (Polynomial.C a - Polynomial.C (q ^ N) * Polynomial.X) =
      ∑ r ∈ Finset.range (N + 2), Polynomial.C (d r) * Polynomial.X ^ r
    have hsplit :
        (∑ r ∈ Finset.range (N + 1), Polynomial.C (c r) * Polynomial.X ^ r) *
          (Polynomial.C a - Polynomial.C (q ^ N) * Polynomial.X) =
        (∑ r ∈ Finset.range (N + 1), Polynomial.C (c r * a) * Polynomial.X ^ r) -
        (∑ r ∈ Finset.range (N + 1), Polynomial.C (c r * q ^ N) * Polynomial.X ^ (r + 1)) := by
      rw [mul_sub, Finset.sum_mul, Finset.sum_mul]
      refine congrArg₂ Sub.sub ?_ ?_
      · refine Finset.sum_congr rfl fun r _ => ?_
        rw [mul_assoc, mul_comm (Polynomial.X ^ r), ← mul_assoc, ← map_mul]
      · refine Finset.sum_congr rfl fun r _ => ?_
        rw [← mul_assoc]
        have hswap : Polynomial.C (c r) * Polynomial.X ^ r * Polynomial.C (q ^ N) =
            Polynomial.C (c r * q ^ N) * Polynomial.X ^ r := by
          rw [mul_assoc, mul_comm (Polynomial.X ^ r), ← mul_assoc, ← map_mul]
        rw [hswap, mul_assoc, ← pow_succ]
    rw [hsplit]
    apply Polynomial.ext
    intro m
    rw [Polynomial.coeff_sub, Polynomial.finsetSum_coeff, Polynomial.finsetSum_coeff,
      Polynomial.finsetSum_coeff]
    simp only [Polynomial.coeff_C_mul_X_pow]
    have h1 : (∑ r ∈ Finset.range (N + 1), if m = r then c r * a else 0) =
        if m < N + 1 then c m * a else 0 := by
      by_cases hm : m < N + 1
      · rw [if_pos hm, Finset.sum_eq_single m]
        · simp
        · intro r _ hrm; simp [Ne.symm hrm]
        · intro hmem; exact False.elim (hmem (Finset.mem_range.mpr hm))
      · rw [if_neg hm, Finset.sum_eq_zero]
        intro r hr
        have hmr : m ≠ r := by
          intro heq
          subst heq
          exact hm (Finset.mem_range.mp hr)
        simp [hmr]
    have h2 : (∑ r ∈ Finset.range (N + 1), if m = r + 1 then c r * q ^ N else 0) =
        if 1 ≤ m ∧ m - 1 < N + 1 then c (m - 1) * q ^ N else 0 := by
      by_cases hm : 1 ≤ m ∧ m - 1 < N + 1
      · rw [if_pos hm, Finset.sum_eq_single (m - 1)]
        · have hmeq : m = m - 1 + 1 := by omega
          rw [if_pos hmeq]
        · intro r _ hrm
          have hne : m ≠ r + 1 := by omega
          simp [hne]
        · intro hmem; exact False.elim (hmem (Finset.mem_range.mpr hm.2))
      · rw [if_neg hm, Finset.sum_eq_zero]
        intro r hr
        have hne : m ≠ r + 1 := by
          intro heq
          apply hm
          refine ⟨by omega, ?_⟩
          have hrlt := Finset.mem_range.mp hr
          omega
        simp [hne]
    have h3 : (∑ r ∈ Finset.range (N + 2), if m = r then d r else 0) =
        if m < N + 2 then d m else 0 := by
      by_cases hm : m < N + 2
      · rw [if_pos hm, Finset.sum_eq_single m]
        · simp
        · intro r _ hrm; simp [Ne.symm hrm]
        · intro hmem; exact False.elim (hmem (Finset.mem_range.mpr hm))
      · rw [if_neg hm, Finset.sum_eq_zero]
        intro r hr
        have hmr : m ≠ r := by
          intro heq
          subst heq
          exact hm (Finset.mem_range.mp hr)
        simp [hmr]
    rw [h1, h2, h3]
    cases m with
    | zero =>
      simp [c, d, qBinom_zero_right, pow_succ]
    | succ k =>
      by_cases hkN : k < N
      · have h1m : k + 1 < N + 1 := by omega
        have h2m : 1 ≤ k + 1 ∧ k + 1 - 1 < N + 1 := ⟨by omega, by omega⟩
        have h3m : k + 1 < N + 2 := by omega
        rw [if_pos h1m, if_pos h2m, if_pos h3m]
        simp only [Nat.add_sub_cancel, c, d]
        have hch : (k + 1).choose 2 = k.choose 2 + k := by
          rw [Nat.choose_succ_succ, Nat.choose_one_right, show Nat.succ 1 = 2 from rfl, add_comm]
        have hpowX : k.choose 2 + N = (k + 1).choose 2 + (N - k) := by omega
        have hpowA : N - (k + 1) + 1 = N - k := by omega
        have hpowA2 : N + 1 - (k + 1) = N - k := by omega
        rw [hpowA2]
        have hqb : qBinom q (N + 1) (k + 1) =
            qBinom q N (k + 1) + q ^ (N - k) * qBinom q N k := rfl
        rw [hqb]
        calc
          (-1 : R) ^ (k + 1) * q ^ (k + 1).choose 2 * qBinom q N (k + 1) * a ^ (N - (k + 1)) * a -
              (-1 : R) ^ k * q ^ k.choose 2 * qBinom q N k * a ^ (N - k) * q ^ N
              = (-1 : R) ^ (k + 1) * q ^ (k + 1).choose 2 * qBinom q N (k + 1) *
                  a ^ (N - (k + 1) + 1) -
                (-1 : R) ^ k * q ^ (k.choose 2 + N) * qBinom q N k * a ^ (N - k) := by
                rw [pow_succ _ (N - (k + 1)), pow_add]
                ring
          _ = (-1 : R) ^ (k + 1) * q ^ (k + 1).choose 2 * qBinom q N (k + 1) * a ^ (N - k) +
                (-1 : R) ^ (k + 1) * (q ^ (k + 1).choose 2 * q ^ (N - k)) * qBinom q N k *
                  a ^ (N - k) := by
                rw [hpowA, hpowX, pow_add q, pow_succ (-1 : R) k]
                ring
          _ = _ := by ring
      · by_cases hkEq : k = N
        · subst hkEq
          rw [if_neg (by omega), if_pos ⟨by omega, by omega⟩, if_pos (by omega)]
          simp only [Nat.add_sub_cancel, c, d, qBinom_self, Nat.sub_self, pow_zero, mul_one, zero_sub]
          have hch : (k + 1).choose 2 = k.choose 2 + k := by
            rw [Nat.choose_succ_succ, Nat.choose_one_right, show Nat.succ 1 = 2 from rfl, add_comm]
          rw [hch, pow_add q, pow_succ (-1 : R) k]
          ring
        · rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), sub_zero]

private def tri (r M : ℕ) : ℕ :=
  if M ≤ r then (r - M + 1).choose 2 else (M - r).choose 2

private def baseExp (M : ℕ) : ℕ :=
  (M - 1) + (M - 1).choose 2 + M * (M - 1)

private lemma exp_identity {M r : ℕ} (hM : 1 ≤ M) (hr : r ≤ 2 * M) :
    r.choose 2 + (M - 1) * (2 * M - r) = baseExp M + tri r M := by
  have h2 : (2 * (r.choose 2 + (M - 1) * (2 * M - r)) : ℤ) = (2 * (baseExp M + tri r M) : ℤ) := by
    dsimp [baseExp, tri]
    by_cases hMr : M ≤ r
    · rw [if_pos hMr]
      have h1 := choose_two_mul_two_int r
      have h2' := choose_two_mul_two_int (M - 1)
      have h3 := choose_two_mul_two_int (r - M + 1)
      push_cast [hM, hr, hMr] at h1 h2' h3 ⊢
      linarith
    · rw [if_neg hMr]
      have h1 := choose_two_mul_two_int r
      have h2' := choose_two_mul_two_int (M - 1)
      have h3 := choose_two_mul_two_int (M - r)
      push_cast [hM, hr, (show r ≤ M by omega)] at h1 h2' h3 ⊢
      linarith
  have hnat : 2 * (r.choose 2 + (M - 1) * (2 * M - r)) = 2 * (baseExp M + tri r M) := by
    exact_mod_cast h2
  omega

private lemma jacobi_poly_identity {R : Type*} [CommRing R] [IsDomain R] (q : R) (hq : q ≠ 0)
    {M : ℕ} (hM : 1 ≤ M) :
    qProd q M * qProd q (M - 1) =
      ∑ r ∈ Finset.range (2 * M + 1),
        (r : R) * (-1 : R) ^ (r + M) * q ^ (tri r M) * qBinom q (2 * M) r := by
  have hthm := qBinom_theorem q (2 * M) (q ^ (M - 1))
  have hderiv := congrArg (fun P : Polynomial R => Polynomial.eval 1 (Polynomial.derivative P)) hthm
  have h2M : 2 * M = (M - 1) + 1 + M := by omega
  let f : ℕ → Polynomial R := fun k =>
    Polynomial.C (q ^ (M - 1)) - Polynomial.C (q ^ k) * Polynomial.X
  have hL_split : (∏ k ∈ Finset.range (2 * M), f k) =
      (∏ k ∈ Finset.range (M - 1), f k) * (Polynomial.C (q ^ (M - 1)) * (1 - Polynomial.X)) *
        (∏ j ∈ Finset.range M, f (M + j)) := by
    conv_lhs => rw [h2M, Finset.prod_range_add, Finset.prod_range_succ]
    have hmid : f (M - 1) = Polynomial.C (q ^ (M - 1)) * (1 - Polynomial.X) := by
      dsimp [f]
      rw [mul_sub, mul_one]
    have htail : (∏ x ∈ Finset.range M, f (M - 1 + 1 + x)) = ∏ j ∈ Finset.range M, f (M + j) := by
      refine Finset.prod_congr rfl fun j _ => ?_
      have hidx : M - 1 + 1 + j = M + j := by omega
      rw [hidx]
    rw [hmid, htail]
  let G : Polynomial R :=
    (∏ k ∈ Finset.range (M - 1), f k) * (∏ j ∈ Finset.range M, f (M + j)) *
      Polynomial.C (q ^ (M - 1))
  have hL_eq : (∏ k ∈ Finset.range (2 * M), f k) = G * (1 - Polynomial.X) := by
    rw [hL_split]
    dsimp [G]
    ring
  have hL_eval : Polynomial.eval 1 (Polynomial.derivative (∏ k ∈ Finset.range (2 * M), f k)) =
      - G.eval 1 := by
    rw [hL_eq, Polynomial.derivative_mul]
    have h1mx : Polynomial.derivative (1 - Polynomial.X : Polynomial R) = -1 := by
      simp
    rw [h1mx]
    simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_sub,
      Polynomial.eval_one, Polynomial.eval_X, Polynomial.eval_neg, sub_self, mul_zero, zero_add]
    ring
  have hf1_eval : ∀ k : ℕ, (f k).eval 1 = q ^ (M - 1) - q ^ k := by
    intro k
    dsimp [f]
    simp
  have hL1 : (∏ k ∈ Finset.range (M - 1), f k).eval 1 =
      (-1 : R) ^ (M - 1) * q ^ ((M - 1).choose 2) * qProd q (M - 1) := by
    rw [Polynomial.eval_prod]
    calc
      ∏ k ∈ Finset.range (M - 1), (f k).eval 1
          = ∏ k ∈ Finset.range (M - 1), (q ^ (M - 1) - q ^ k) := by
            refine Finset.prod_congr rfl fun k _ => hf1_eval k
      _ = ∏ k ∈ Finset.range (M - 1),
            ((-1 : R) * q ^ k * (1 - q ^ (M - 1 - k))) := by
            refine Finset.prod_congr rfl fun k hk => ?_
            have hklt := Finset.mem_range.mp hk
            have hadd : k + (M - 1 - k) = M - 1 := by omega
            calc
              q ^ (M - 1) - q ^ k
                  = q ^ k * q ^ (M - 1 - k) - q ^ k := by
                    rw [← pow_add, hadd]
              _ = (-1 : R) * q ^ k * (1 - q ^ (M - 1 - k)) := by ring
      _ = (∏ _k ∈ Finset.range (M - 1), (-1 : R)) *
            (∏ k ∈ Finset.range (M - 1), q ^ k) *
            (∏ k ∈ Finset.range (M - 1), (1 - q ^ (M - 1 - k))) := by
            rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib]
      _ = (-1 : R) ^ (M - 1) * q ^ ((M - 1).choose 2) * qProd q (M - 1) := by
            rw [Finset.prod_const, Finset.card_range]
            rw [Finset.prod_pow_eq_pow_sum, sum_range_id_eq_choose_two]
            have hrefl : (∏ k ∈ Finset.range (M - 1), (1 - q ^ (M - 1 - k))) = qProd q (M - 1) := by
              have hcon : (∏ k ∈ Finset.range (M - 1), (1 - q ^ (M - 1 - k))) =
                  ∏ k ∈ Finset.range (M - 1), (1 - q ^ ((M - 1 - 1 - k) + 1)) := by
                refine Finset.prod_congr rfl fun k hk => ?_
                have hklt := Finset.mem_range.mp hk
                have heq : M - 1 - k = M - 1 - 1 - k + 1 := by omega
                rw [heq]
              rw [hcon]
              exact Finset.prod_range_reflect (fun j => (1 : R) - q ^ (j + 1)) (M - 1)
            rw [hrefl]
  have hL2 : (∏ j ∈ Finset.range M, f (M + j)).eval 1 =
      q ^ (M * (M - 1)) * qProd q M := by
    rw [Polynomial.eval_prod]
    calc
      ∏ j ∈ Finset.range M, (f (M + j)).eval 1
          = ∏ j ∈ Finset.range M, (q ^ (M - 1) - q ^ (M + j)) := by
            refine Finset.prod_congr rfl fun j _ => hf1_eval (M + j)
      _ = ∏ j ∈ Finset.range M, (q ^ (M - 1) * (1 - q ^ (j + 1))) := by
            refine Finset.prod_congr rfl fun j _ => ?_
            have hMj : M + j = (M - 1) + (j + 1) := by omega
            rw [hMj, pow_add]
            ring
      _ = (∏ _j ∈ Finset.range M, q ^ (M - 1)) * qProd q M := by
            rw [Finset.prod_mul_distrib]
            rfl
      _ = q ^ (M * (M - 1)) * qProd q M := by
            rw [Finset.prod_const, Finset.card_range, ← pow_mul, mul_comm (M - 1) M]
  have hG_eval : - G.eval 1 =
      (-1 : R) ^ M * q ^ (baseExp M) * (qProd q M * qProd q (M - 1)) := by
    dsimp [G]
    rw [Polynomial.eval_mul, Polynomial.eval_mul, Polynomial.eval_C, hL1, hL2]
    have hsign : -((-1 : R) ^ (M - 1)) = (-1 : R) ^ M := by
      have hM1 : M = (M - 1) + 1 := by omega
      conv_rhs => rw [hM1, pow_succ]
      ring
    have hexp : baseExp M = (M - 1).choose 2 + M * (M - 1) + (M - 1) := by
      dsimp [baseExp]
      ring
    rw [hexp, pow_add, pow_add]
    calc
      -((-1 : R) ^ (M - 1) * q ^ (M - 1).choose 2 * qProd q (M - 1) *
          (q ^ (M * (M - 1)) * qProd q M) * q ^ (M - 1))
          = -((-1 : R) ^ (M - 1)) *
              (q ^ (M - 1).choose 2 * q ^ (M * (M - 1)) * q ^ (M - 1)) *
              (qProd q M * qProd q (M - 1)) := by ring
      _ = (-1 : R) ^ M *
              (q ^ (M - 1).choose 2 * q ^ (M * (M - 1)) * q ^ (M - 1)) *
              (qProd q M * qProd q (M - 1)) := by rw [hsign]
  have hR_eval : Polynomial.eval 1 (Polynomial.derivative (∑ r ∈ Finset.range (2 * M + 1),
        Polynomial.C ((-1 : R) ^ r * q ^ (r.choose 2) * qBinom q (2 * M) r *
          (q ^ (M - 1)) ^ (2 * M - r)) * Polynomial.X ^ r)) =
      q ^ (baseExp M) * ∑ r ∈ Finset.range (2 * M + 1),
        (r : R) * (-1 : R) ^ r * q ^ (tri r M) * qBinom q (2 * M) r := by
    rw [map_sum, Polynomial.eval_finsetSum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun r hr => ?_
    have hrle : r ≤ 2 * M := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
    rw [Polynomial.derivative_C_mul_X_pow, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_pow, Polynomial.eval_X, one_pow, mul_one]
    have hexp := exp_identity hM hrle
    rw [← pow_mul]
    calc
      (-1 : R) ^ r * q ^ r.choose 2 * qBinom q (2 * M) r * q ^ ((M - 1) * (2 * M - r)) * (r : R)
          = (r : R) * (-1 : R) ^ r * q ^ (r.choose 2 + (M - 1) * (2 * M - r)) *
              qBinom q (2 * M) r := by
            rw [pow_add]
            ring
      _ = (r : R) * (-1 : R) ^ r * q ^ (baseExp M + tri r M) * qBinom q (2 * M) r := by rw [hexp]
      _ = q ^ (baseExp M) * ((r : R) * (-1 : R) ^ r * q ^ (tri r M) * qBinom q (2 * M) r) := by
            rw [pow_add]
            ring
  change Polynomial.eval 1 (Polynomial.derivative (∏ k ∈ Finset.range (2 * M), f k)) = _ at hderiv
  rw [hL_eval, hG_eval, hR_eval] at hderiv
  have hqne : q ^ (baseExp M) ≠ 0 := pow_ne_zero _ hq
  have hcancel : (-1 : R) ^ M * (qProd q M * qProd q (M - 1)) =
      ∑ r ∈ Finset.range (2 * M + 1),
        (r : R) * (-1 : R) ^ r * q ^ (tri r M) * qBinom q (2 * M) r := by
    apply mul_left_cancel₀ hqne
    calc
      q ^ (baseExp M) * ((-1 : R) ^ M * (qProd q M * qProd q (M - 1)))
          = (-1 : R) ^ M * q ^ (baseExp M) * (qProd q M * qProd q (M - 1)) := by ring
      _ = _ := hderiv
  have hmul := congrArg (fun p : R => (-1 : R) ^ M * p) hcancel
  have hsign2 : (-1 : R) ^ M * (-1 : R) ^ M = 1 := by
    rw [← mul_pow]
    norm_num
  calc
    qProd q M * qProd q (M - 1)
        = (-1 : R) ^ M * ((-1 : R) ^ M * (qProd q M * qProd q (M - 1))) := by
          rw [← mul_assoc, hsign2, one_mul]
    _ = (-1 : R) ^ M * ∑ r ∈ Finset.range (2 * M + 1),
          (r : R) * (-1 : R) ^ r * q ^ (tri r M) * qBinom q (2 * M) r := hmul
    _ = ∑ r ∈ Finset.range (2 * M + 1),
          (r : R) * (-1 : R) ^ (r + M) * q ^ (tri r M) * qBinom q (2 * M) r := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun r _ => ?_
          rw [pow_add]
          ring

private def AgreesBelow (D : ℕ) (f g : PowerSeries ℤ) : Prop :=
  ∀ k < D, PowerSeries.coeff k f = PowerSeries.coeff k g

private lemma agreesBelow_refl (D : ℕ) (f : PowerSeries ℤ) : AgreesBelow D f f :=
  fun _ _ => rfl

private lemma agreesBelow_symm {D : ℕ} {f g : PowerSeries ℤ} (h : AgreesBelow D f g) :
    AgreesBelow D g f :=
  fun k hk => (h k hk).symm

private lemma agreesBelow_trans {D : ℕ} {f g h : PowerSeries ℤ}
    (h1 : AgreesBelow D f g) (h2 : AgreesBelow D g h) : AgreesBelow D f h :=
  fun k hk => (h1 k hk).trans (h2 k hk)

private lemma agreesBelow_sum {ι : Type*} {s : Finset ι} {D : ℕ} {f g : ι → PowerSeries ℤ}
    (h : ∀ i ∈ s, AgreesBelow D (f i) (g i)) :
    AgreesBelow D (∑ i ∈ s, f i) (∑ i ∈ s, g i) := by
  intro k hk
  simp only [map_sum]
  exact Finset.sum_congr rfl fun i hi => h i hi k hk

private lemma agreesBelow_mul {D : ℕ} {f1 f2 g1 g2 : PowerSeries ℤ}
    (h1 : AgreesBelow D f1 g1) (h2 : AgreesBelow D f2 g2) :
    AgreesBelow D (f1 * f2) (g1 * g2) := by
  intro k hk
  simp only [PowerSeries.coeff_mul]
  refine Finset.sum_congr rfl fun p hp => ?_
  have hpadd : p.1 + p.2 = k := mem_antidiagonal.mp hp
  have hp1 : p.1 < D := by omega
  have hp2 : p.2 < D := by omega
  rw [h1 p.1 hp1, h2 p.2 hp2]

private lemma agreesBelow_cancel_left {D : ℕ} {a f g : PowerSeries ℤ}
    (ha : PowerSeries.coeff 0 a = 1) (h : AgreesBelow D (a * f) (a * g)) :
    AgreesBelow D f g := by
  intro k hk
  induction k using Nat.strong_induction_on with
  | h k ih =>
    have hcoeff := h k hk
    simp only [PowerSeries.coeff_mul] at hcoeff
    have h0mem : (0, k) ∈ antidiagonal k := mem_antidiagonal.mpr (zero_add k)
    rw [← Finset.add_sum_erase _ _ h0mem, ← Finset.add_sum_erase _ _ h0mem] at hcoeff
    have hrest : ∑ x ∈ (antidiagonal k).erase (0, k),
          PowerSeries.coeff x.1 a * PowerSeries.coeff x.2 f =
        ∑ x ∈ (antidiagonal k).erase (0, k),
          PowerSeries.coeff x.1 a * PowerSeries.coeff x.2 g := by
      refine Finset.sum_congr rfl fun x hx => ?_
      have hxne : x ≠ (0, k) := (Finset.mem_erase.mp hx).1
      have hxadd : x.1 + x.2 = k := mem_antidiagonal.mp (Finset.mem_erase.mp hx).2
      have hx2lt : x.2 < k := by
        by_contra hge
        have hx2eq : x.2 = k := by omega
        have hx1eq : x.1 = 0 := by omega
        exact hxne (Prod.ext hx1eq hx2eq)
      rw [ih x.2 hx2lt (by omega)]
    rw [hrest, ha, one_mul, one_mul] at hcoeff
    exact add_right_cancel hcoeff

private lemma agreesBelow_one_sub_X_pow {D m : ℕ} (h : D ≤ m) :
    AgreesBelow D (1 - PowerSeries.X ^ m : PowerSeries ℤ) 1 := by
  intro k hk
  rw [map_sub, PowerSeries.coeff_X_pow, if_neg (by omega), sub_zero]

private lemma agreesBelow_X_pow_mul_zero {D n : ℕ} (h : D ≤ n) (f : PowerSeries ℤ) :
    AgreesBelow D (f * PowerSeries.X ^ n) 0 := by
  intro k hk
  rw [mul_comm, PowerSeries.coeff_X_pow_mul', if_neg (by omega), map_zero]

private lemma coeff_zero_qProd (n : ℕ) :
    PowerSeries.coeff 0 (qProd (PowerSeries.X : PowerSeries ℤ) n) = 1 := by
  rw [PowerSeries.coeff_zero_eq_constantCoeff]
  dsimp [qProd]
  simp only [map_prod, map_sub, map_one, map_pow, PowerSeries.constantCoeff_X]
  refine Finset.prod_eq_one fun i _ => ?_
  rw [zero_pow (Nat.succ_ne_zero i), sub_zero]

private lemma agreesBelow_prod_one {D : ℕ} {t : Finset ℕ} {f : ℕ → PowerSeries ℤ}
    (h : ∀ i ∈ t, AgreesBelow D (f i) 1) :
    AgreesBelow D (∏ i ∈ t, f i) 1 := by
  induction t using Finset.induction_on with
  | empty => simpa using agreesBelow_refl D 1
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha]
    have ha1 := h a (Finset.mem_insert_self a s)
    have hs1 := ih (fun i hi => h i (Finset.mem_insert_of_mem hi))
    simpa only [mul_one] using agreesBelow_mul ha1 hs1

private lemma agreesBelow_qProd_pentagonal {D M : ℕ} (h : D ≤ M) :
    AgreesBelow D (qProd (PowerSeries.X : PowerSeries ℤ) M) (PowerSeries.pentagonalSeries ℤ) := by
  intro k hk
  have hev := PowerSeries.coeff_prod_one_sub_X_pow_eventually_eq ℤ k
  rw [Filter.eventually_atTop] at hev
  obtain ⟨s₀, hs₀⟩ := hev
  let s : Finset ℕ := s₀ ∪ Finset.range M
  have h1 : (∏ n ∈ s, (1 - PowerSeries.X ^ (n + 1) : PowerSeries ℤ)).coeff k =
      (PowerSeries.pentagonalSeries ℤ).coeff k := hs₀ s Finset.subset_union_left
  have hs_split : s = Finset.range M ∪ (s \ Finset.range M) := by
    ext i
    simp only [s, Finset.mem_union, Finset.mem_sdiff]
    tauto
  have htail : AgreesBelow D
      (∏ n ∈ s \ Finset.range M, (1 - PowerSeries.X ^ (n + 1) : PowerSeries ℤ)) 1 := by
    refine agreesBelow_prod_one fun i hi => ?_
    have hi_not : i ∉ Finset.range M := (Finset.mem_sdiff.mp hi).2
    rw [Finset.mem_range, not_lt] at hi_not
    exact agreesBelow_one_sub_X_pow (by omega)
  have hprod : AgreesBelow D (∏ n ∈ s, (1 - PowerSeries.X ^ (n + 1) : PowerSeries ℤ))
      (qProd (PowerSeries.X : PowerSeries ℤ) M) := by
    change AgreesBelow D (∏ n ∈ s, (1 - PowerSeries.X ^ (n + 1) : PowerSeries ℤ))
      (∏ i ∈ Finset.range M, (1 - PowerSeries.X ^ (i + 1) : PowerSeries ℤ))
    rw [hs_split, Finset.prod_union disjoint_sdiff_self_right]
    simpa only [mul_one] using agreesBelow_mul (agreesBelow_refl D _) htail
  exact (hprod k hk).symm.trans h1

private lemma qProd_mul_qBinom_agreesBelow_one {D M r : ℕ}
    (hD : D ≤ M) (hr1 : D ≤ r) (hr2 : D ≤ 2 * M - r) (hr : r ≤ 2 * M) :
    AgreesBelow D (qProd (PowerSeries.X : PowerSeries ℤ) M *
      qBinom (PowerSeries.X : PowerSeries ℤ) (2 * M) r) 1 := by
  let Xps : PowerSeries ℤ := PowerSeries.X
  let a : PowerSeries ℤ := qProd Xps r * qProd Xps (2 * M - r)
  have ha0 : PowerSeries.coeff 0 a = 1 := by
    dsimp [a, Xps]
    rw [PowerSeries.coeff_zero_eq_constantCoeff, map_mul,
      ← PowerSeries.coeff_zero_eq_constantCoeff,
      coeff_zero_qProd, coeff_zero_qProd, mul_one]
  refine agreesBelow_cancel_left ha0 ?_
  have hmul : a * (qProd Xps M * qBinom Xps (2 * M) r) = qProd Xps M * qProd Xps (2 * M) := by
    dsimp [a]
    have hqb := qBinom_mul_qProd Xps hr
    calc
      qProd Xps r * qProd Xps (2 * M - r) * (qProd Xps M * qBinom Xps (2 * M) r)
          = qProd Xps M * (qProd Xps r * qProd Xps (2 * M - r) * qBinom Xps (2 * M) r) := by ring
      _ = qProd Xps M * qProd Xps (2 * M) := by rw [hqb]
  rw [hmul, mul_one]
  have hL : AgreesBelow D (qProd Xps M * qProd Xps (2 * M))
      (PowerSeries.pentagonalSeries ℤ * PowerSeries.pentagonalSeries ℤ) :=
    agreesBelow_mul (agreesBelow_qProd_pentagonal hD) (agreesBelow_qProd_pentagonal (by omega))
  have hR : AgreesBelow D a (PowerSeries.pentagonalSeries ℤ * PowerSeries.pentagonalSeries ℤ) :=
    agreesBelow_mul (agreesBelow_qProd_pentagonal hr1) (agreesBelow_qProd_pentagonal hr2)
  exact agreesBelow_trans hL (agreesBelow_symm hR)

private lemma mul_succ_injective : Function.Injective (fun r : ℕ => r * (r + 1)) := by
  intro a b hab
  dsimp only at hab
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt <;> nlinarith

private lemma pentagonalSeries_cube_coeff_int (degree : ℕ) :
    PowerSeries.coeff degree (PowerSeries.pentagonalSeries ℤ ^ 3) =
      if h : ∃ root : ℕ, 2 * degree = root * (root + 1) then
        ((2 * Classical.choose h + 1 : ℕ) : ℤ) * (-1 : ℤ) ^ Classical.choose h
      else 0 := by
  let D : ℕ := degree + 1
  let M : ℕ := 2 * D
  let Xps : PowerSeries ℤ := PowerSeries.X
  have hM : 1 ≤ M := by omega
  have hDM1 : D ≤ M - 1 := by omega
  have hpoly := congrArg (fun p : PowerSeries ℤ => qProd Xps M * p)
    (jacobi_poly_identity Xps PowerSeries.X_ne_zero hM)
  have hLHS : AgreesBelow D (qProd Xps M * (qProd Xps M * qProd Xps (M - 1)))
      (PowerSeries.pentagonalSeries ℤ ^ 3) := by
    rw [pow_three]
    exact agreesBelow_mul (agreesBelow_qProd_pentagonal (by omega))
      (agreesBelow_mul (agreesBelow_qProd_pentagonal (by omega)) (agreesBelow_qProd_pentagonal hDM1))
  have hRHS_eq : qProd Xps M * (∑ r ∈ Finset.range (2 * M + 1),
        (r : PowerSeries ℤ) * (-1 : PowerSeries ℤ) ^ (r + M) * Xps ^ (tri r M) *
          qBinom Xps (2 * M) r) =
      ∑ r ∈ Finset.range (2 * M + 1),
        ((r : PowerSeries ℤ) * (-1 : PowerSeries ℤ) ^ (r + M) * Xps ^ (tri r M)) *
          (qProd Xps M * qBinom Xps (2 * M) r) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun r _ => ?_
    ring
  have hRHS : AgreesBelow D
      (∑ r ∈ Finset.range (2 * M + 1),
        ((r : PowerSeries ℤ) * (-1 : PowerSeries ℤ) ^ (r + M) * Xps ^ (tri r M)) *
          (qProd Xps M * qBinom Xps (2 * M) r))
      (∑ r ∈ Finset.range (2 * M + 1),
        (r : PowerSeries ℤ) * (-1 : PowerSeries ℤ) ^ (r + M) * Xps ^ (tri r M)) := by
    refine agreesBelow_sum fun r hr => ?_
    have hrle : r ≤ 2 * M := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
    by_cases htri : D ≤ tri r M
    · have ha : AgreesBelow D
          (((r : PowerSeries ℤ) * (-1 : PowerSeries ℤ) ^ (r + M) * Xps ^ (tri r M)) *
            (qProd Xps M * qBinom Xps (2 * M) r)) 0 := by
        have hrew : ((r : PowerSeries ℤ) * (-1 : PowerSeries ℤ) ^ (r + M) * Xps ^ (tri r M)) *
              (qProd Xps M * qBinom Xps (2 * M) r) =
            ((r : PowerSeries ℤ) * (-1 : PowerSeries ℤ) ^ (r + M) *
              (qProd Xps M * qBinom Xps (2 * M) r)) * Xps ^ (tri r M) := by ring
        rw [hrew]
        exact agreesBelow_X_pow_mul_zero htri _
      have hb : AgreesBelow D
          ((r : PowerSeries ℤ) * (-1 : PowerSeries ℤ) ^ (r + M) * Xps ^ (tri r M)) 0 :=
        agreesBelow_X_pow_mul_zero htri _
      exact agreesBelow_trans ha (agreesBelow_symm hb)
    · have htrilt : tri r M < D := Nat.lt_of_not_ge htri
      have hr1 : D ≤ r := by
        by_contra hlt
        have hrD : r < D := Nat.lt_of_not_ge hlt
        have hrm : ¬ M ≤ r := by omega
        have htri_eq : tri r M = (M - r).choose 2 := by rw [tri, if_neg hrm]
        have hch := choose_two_mul_two (M - r)
        have h1 : D + 1 ≤ M - r := by omega
        have h2 : D ≤ M - r - 1 := by omega
        have h3 : 1 ≤ D := by omega
        have hge : 2 * D ≤ (M - r) * (M - r - 1) := by nlinarith
        linarith [htri_eq, hch, hge, htrilt]
      have hr2 : D ≤ 2 * M - r := by
        by_contra hlt
        have h2mrD : 2 * M - r < D := Nat.lt_of_not_ge hlt
        have hrm : M ≤ r := by omega
        have htri_eq : tri r M = (r - M + 1).choose 2 := by rw [tri, if_pos hrm]
        have hch := choose_two_mul_two (r - M + 1)
        simp only [Nat.add_sub_cancel] at hch
        have h1 : D + 1 ≤ r - M := by omega
        have h2 : 1 ≤ D := by omega
        have hge : 2 * D ≤ (r - M + 1) * (r - M) := by nlinarith
        linarith [htri_eq, hch, hge, htrilt]
      simpa only [mul_one] using agreesBelow_mul (agreesBelow_refl D _)
        (qProd_mul_qBinom_agreesBelow_one (by omega) hr1 hr2 hrle)
  have hall : AgreesBelow D (PowerSeries.pentagonalSeries ℤ ^ 3)
      (∑ r ∈ Finset.range (2 * M + 1),
        (r : PowerSeries ℤ) * (-1 : PowerSeries ℤ) ^ (r + M) * Xps ^ (tri r M)) := by
    have hL' : AgreesBelow D (PowerSeries.pentagonalSeries ℤ ^ 3)
        (qProd Xps M * (qProd Xps M * qProd Xps (M - 1))) :=
      agreesBelow_symm hLHS
    rw [hpoly, hRHS_eq] at hL'
    exact agreesBelow_trans hL' hRHS
  have hdeg := hall degree (Nat.lt_succ_self degree)
  rw [hdeg]
  let term : ℕ → PowerSeries ℤ := fun r =>
    (r : PowerSeries ℤ) * (-1 : PowerSeries ℤ) ^ (r + M) * Xps ^ (tri r M)
  change PowerSeries.coeff degree (∑ r ∈ Finset.range (2 * M + 1), term r) = _
  rw [Finset.sum_range_succ, map_add]
  have hlast : PowerSeries.coeff degree (term (2 * M)) = 0 := by
    dsimp [term]
    have htri2M : D ≤ tri (2 * M) M := by
      have htri_eq : tri (2 * M) M = (M + 1).choose 2 := by
        rw [tri, if_pos (by omega)]
        have hsub : 2 * M - M + 1 = M + 1 := by omega
        rw [hsub]
      have hch := choose_two_mul_two (M + 1)
      simp only [Nat.add_sub_cancel] at hch
      have hge : 2 * D ≤ (M + 1) * M := by dsimp [M, D]; nlinarith
      linarith [htri_eq, hch, hge]
    exact agreesBelow_X_pow_mul_zero htri2M ((2 * M : ℕ) * (-1 : PowerSeries ℤ) ^ (2 * M + M))
      degree (Nat.lt_succ_self degree)
  rw [hlast, add_zero]
  have h2M_add : 2 * M = M + M := by omega
  rw [h2M_add, Finset.sum_range_add]
  have hrefl : (∑ j ∈ Finset.range M, term j) = ∑ j ∈ Finset.range M, term (M - 1 - j) :=
    (Finset.sum_range_reflect term M).symm
  rw [hrefl, ← Finset.sum_add_distrib]
  have hpair : (∑ j ∈ Finset.range M, (term (M - 1 - j) + term (M + j))) =
      ∑ j ∈ Finset.range M,
        PowerSeries.C (((2 * j + 1 : ℕ) : ℤ) * (-1 : ℤ) ^ j) *
          Xps ^ ((j + 1).choose 2) := by
    refine Finset.sum_congr rfl fun j hj => ?_
    have hjM : j < M := Finset.mem_range.mp hj
    have htri1 : tri (M - 1 - j) M = (j + 1).choose 2 := by
      rw [tri, if_neg (by omega)]
      have heq : M - (M - 1 - j) = j + 1 := by omega
      rw [heq]
    have htri2 : tri (M + j) M = (j + 1).choose 2 := by
      rw [tri, if_pos (by omega)]
      have heq : M + j - M + 1 = j + 1 := by omega
      rw [heq]
    dsimp [term]
    rw [htri1, htri2]
    have hs1 : (-1 : PowerSeries ℤ) ^ (M + j + M) = (-1 : PowerSeries ℤ) ^ j := by
      have hexp : M + j + M = 2 * M + j := by omega
      rw [hexp, pow_add, pow_mul]
      norm_num
    have hs2 : (-1 : PowerSeries ℤ) ^ (M - 1 - j + M) = - (-1 : PowerSeries ℤ) ^ j := by
      have hmul : (-1 : PowerSeries ℤ) ^ (M - 1 - j + M) * (-1 : PowerSeries ℤ) ^ j = -1 := by
        rw [← pow_add]
        have hexp : M - 1 - j + M + j = 2 * (M - 1) + 1 := by omega
        rw [hexp, pow_succ, pow_mul]
        norm_num
      have hsq : (-1 : PowerSeries ℤ) ^ j * (-1 : PowerSeries ℤ) ^ j = 1 := by
        rw [← mul_pow]
        norm_num
      calc
        (-1 : PowerSeries ℤ) ^ (M - 1 - j + M)
            = (-1 : PowerSeries ℤ) ^ (M - 1 - j + M) *
                ((-1 : PowerSeries ℤ) ^ j * (-1 : PowerSeries ℤ) ^ j) := by rw [hsq, mul_one]
        _ = ((-1 : PowerSeries ℤ) ^ (M - 1 - j + M) * (-1 : PowerSeries ℤ) ^ j) *
              (-1 : PowerSeries ℤ) ^ j := by ring
        _ = - (-1 : PowerSeries ℤ) ^ j := by rw [hmul]; ring
    rw [hs1, hs2]
    have hcoeff_sum : ((M - 1 - j : ℕ) : PowerSeries ℤ) * (- (-1 : PowerSeries ℤ) ^ j) +
          ((M + j : ℕ) : PowerSeries ℤ) * (-1 : PowerSeries ℤ) ^ j =
        PowerSeries.C (((2 * j + 1 : ℕ) : ℤ) * (-1 : ℤ) ^ j) := by
      have hnat : (M - 1 - j) + (2 * j + 1) = M + j := by omega
      have hps : ((M - 1 - j : ℕ) : PowerSeries ℤ) + ((2 * j + 1 : ℕ) : PowerSeries ℤ) =
          ((M + j : ℕ) : PowerSeries ℤ) := by rw [← Nat.cast_add, hnat]
      rw [map_mul, map_pow, map_neg, map_one, map_natCast, ← hps]
      ring
    calc
      ((M - 1 - j : ℕ) : PowerSeries ℤ) * (- (-1 : PowerSeries ℤ) ^ j) *
            Xps ^ (j + 1).choose 2 +
          ((M + j : ℕ) : PowerSeries ℤ) * (-1 : PowerSeries ℤ) ^ j *
            Xps ^ (j + 1).choose 2
          = (((M - 1 - j : ℕ) : PowerSeries ℤ) * (- (-1 : PowerSeries ℤ) ^ j) +
              ((M + j : ℕ) : PowerSeries ℤ) * (-1 : PowerSeries ℤ) ^ j) *
              Xps ^ (j + 1).choose 2 := by ring
      _ = _ := by rw [hcoeff_sum]; push_cast; rfl
  rw [hpair, map_sum]
  have hterm_coeff : ∀ j : ℕ,
      PowerSeries.coeff degree (PowerSeries.C (((2 * j + 1 : ℕ) : ℤ) * (-1 : ℤ) ^ j) *
        Xps ^ (j + 1).choose 2) =
      if 2 * degree = j * (j + 1) then ((2 * j + 1 : ℕ) : ℤ) * (-1 : ℤ) ^ j else 0 := by
    intro j
    rw [PowerSeries.coeff_C_mul_X_pow]
    have hiff : (j + 1).choose 2 = degree ↔ 2 * degree = j * (j + 1) := by
      have hch : 2 * (j + 1).choose 2 = (j + 1) * j := by
        simpa only [Nat.add_sub_cancel] using choose_two_mul_two (j + 1)
      have hcomm : (j + 1) * j = j * (j + 1) := mul_comm _ _
      omega
    by_cases hcond : 2 * degree = j * (j + 1)
    · rw [if_pos (hiff.mpr hcond).symm, if_pos hcond]
    · have hne : (j + 1).choose 2 ≠ degree := fun heq => hcond (hiff.mp heq)
      rw [if_neg hne.symm, if_neg hcond]
  simp_rw [hterm_coeff]
  by_cases h : ∃ root : ℕ, 2 * degree = root * (root + 1)
  · rw [dif_pos h]
    let root := Classical.choose h
    have hroot : 2 * degree = root * (root + 1) := Classical.choose_spec h
    have hrootM : root < M := by
      by_contra hge
      have h1 : root * (root + 1) ≥ M * (M + 1) := by nlinarith
      have h2 : M * (M + 1) > 2 * degree := by
        dsimp [M, D]
        nlinarith
      omega
    rw [Finset.sum_eq_single root]
    · rw [if_pos hroot]
    · intro j _ hjne
      have hne : 2 * degree ≠ j * (j + 1) := by
        intro heq
        exact hjne (mul_succ_injective (heq.symm.trans hroot))
      rw [if_neg hne]
    · intro hmem
      exact False.elim (hmem (Finset.mem_range.mpr hrootM))
  · rw [dif_neg h]
    exact Finset.sum_eq_zero fun j _ => by
      have hne : 2 * degree ≠ j * (j + 1) := fun heq => h ⟨j, heq⟩
      rw [if_neg hne]

private lemma map_pentagonalSeries :
    PowerSeries.map (Int.castRingHom (ZMod 2)) (PowerSeries.pentagonalSeries ℤ) =
      PowerSeries.pentagonalSeries (ZMod 2) := by
  ext n
  rw [PowerSeries.coeff_map]
  by_cases hn : n ∈ Set.range pentagonal
  · obtain ⟨k, rfl⟩ := hn
    rw [PowerSeries.coeff_pentagonalSeries_pentagonal, PowerSeries.coeff_pentagonalSeries_pentagonal]
    simp
  · rw [PowerSeries.coeff_pentagonalSeries_eq_zero _ hn,
      PowerSeries.coeff_pentagonalSeries_eq_zero _ hn, map_zero]

theorem sol :
    Step2.S2H1 := by
  intro degree
  have hpow : PowerSeries.pentagonalSeries (ZMod 2) ^ 3 =
      PowerSeries.map (Int.castRingHom (ZMod 2)) (PowerSeries.pentagonalSeries ℤ ^ 3) := by
    rw [map_pow, map_pentagonalSeries]
  rw [hpow, PowerSeries.coeff_map, pentagonalSeries_cube_coeff_int degree]
  by_cases h : ∃ root : ℕ, 2 * degree = root * (root + 1)
  · rw [dif_pos h, if_pos h]
    simp only [eq_intCast, Int.cast_mul, Int.cast_natCast, Int.cast_pow, Int.cast_neg,
      Int.cast_one]
    have h2 : (2 : ZMod 2) = 0 := by decide
    have hn1 : (-1 : ZMod 2) = 1 := by decide
    simp [h2, hn1]
  · rw [dif_neg h, if_neg h, map_zero]

end Step2H1
end Step2H1Sec

section Step3Sec
namespace Step3
open Real Filter Finset
open scoped BigOperators Classical
section
noncomputable section

/- ### 1. Upper bound on `∑_{p ≡ 5 (mod 8)} 1 / p^2` -/

lemma sum_inv_sq_mod8_five_le (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime ∧ p % 8 = 5) :
    ∑ p ∈ P, ((p : ℝ)⁻¹) ^ 2 ≤ 1 / 25 + 1 / 64 := by
  let M := P.sup id
  have hsub : P ⊆ insert 5 ((Finset.Icc 1 (M + 1)).image (fun k => 8 * k + 5)) := by
    intro p hp
    have hp5 := (hP p hp).2
    by_cases h5 : p = 5
    · subst h5; exact Finset.mem_insert_self 5 _
    · apply Finset.mem_insert_of_mem
      rw [Finset.mem_image]
      refine ⟨p / 8, Finset.mem_Icc.mpr ⟨?_, ?_⟩, ?_⟩
      · omega
      · have hle : p ≤ M := Finset.le_sup (f := id) hp
        omega
      · omega
  have h1 : ∑ p ∈ P, ((p : ℝ)⁻¹) ^ 2 ≤
      ∑ p ∈ (insert (5 : ℕ) ((Finset.Icc 1 (M + 1)).image (fun k => 8 * k + 5)) : Finset ℕ),
        ((p : ℝ)⁻¹) ^ 2 :=
    Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => sq_nonneg _
  have hnot5 : (5 : ℕ) ∉ (Finset.Icc 1 (M + 1)).image (fun k => 8 * k + 5) := by
    simp only [Finset.mem_image, Finset.mem_Icc]; rintro ⟨k, hk, heq⟩; omega
  rw [Finset.sum_insert hnot5,
      Finset.sum_image (fun a _ b _ h => by omega)] at h1
  have htail : ∑ k ∈ Finset.Icc 1 (M + 1), (((8 * k + 5 : ℕ) : ℝ)⁻¹) ^ 2 ≤ 1 / 64 := by
    have hterm : ∀ k ∈ Finset.Icc 1 (M + 1),
        (((8 * k + 5 : ℕ) : ℝ)⁻¹) ^ 2 ≤ (1 / 64 : ℝ) * (1 / (k : ℝ) - 1 / ((k : ℝ) + 1)) := by
      intro k hk
      have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
      have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk1
      have hk1_pos : (0 : ℝ) < (k : ℝ) + 1 := by linarith
      rw [show (1 / 64 : ℝ) * (1 / (k : ℝ) - 1 / ((k : ℝ) + 1)) =
            1 / (64 * (k : ℝ) * ((k : ℝ) + 1)) by field_simp [hk_pos.ne', hk1_pos.ne']; ring]
      rw [inv_pow, ← one_div]
      refine one_div_le_one_div_of_le (by positivity) ?_
      push_cast
      nlinarith
    have htele : ∑ k ∈ Finset.Icc 1 (M + 1), (1 / (k : ℝ) - 1 / ((k : ℝ) + 1)) =
        1 - 1 / ((M + 2 : ℕ) : ℝ) := by
      induction M with
      | zero => simp; norm_num
      | succ m ih =>
        rw [show Finset.Icc 1 (m + 1 + 1) = insert (m + 2) (Finset.Icc 1 (m + 1)) by
              ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega,
            Finset.sum_insert (by simp), ih]
        push_cast; ring
    calc ∑ k ∈ Finset.Icc 1 (M + 1), (((8 * k + 5 : ℕ) : ℝ)⁻¹) ^ 2
        ≤ ∑ k ∈ Finset.Icc 1 (M + 1), (1 / 64 : ℝ) * (1 / (k : ℝ) - 1 / ((k : ℝ) + 1)) :=
          Finset.sum_le_sum hterm
      _ = (1 / 64 : ℝ) * ∑ k ∈ Finset.Icc 1 (M + 1), (1 / (k : ℝ) - 1 / ((k : ℝ) + 1)) := by
          rw [← Finset.mul_sum]
      _ = (1 / 64 : ℝ) * (1 - 1 / ((M + 2 : ℕ) : ℝ)) := by rw [htele]
      _ ≤ 1 / 64 := by
          have : 0 ≤ 1 / ((M + 2 : ℕ) : ℝ) := by positivity
          nlinarith
  have h5 : (((5 : ℕ) : ℝ)⁻¹) ^ 2 = 1 / 25 := by norm_num
  linarith

/- ### 2. Elementary symmetric polynomial lower bound via induction on `k` -/

private lemma powersetCard_step {P : Finset ℕ} (w : ℕ → ℝ) (_hw : ∀ p ∈ P, 0 ≤ w p) (k : ℕ) :
    ((k + 1 : ℕ) : ℝ) * (∑ T ∈ P.powersetCard (k + 1), ∏ q ∈ T, w q) +
      (∑ S ∈ P.powersetCard k, ∑ p ∈ S, w p * ∏ q ∈ S, w q) =
      (∑ p ∈ P, w p) * (∑ S ∈ P.powersetCard k, ∏ q ∈ S, w q) := by
  have hrhs : (∑ p ∈ P, w p) * (∑ S ∈ P.powersetCard k, ∏ q ∈ S, w q) =
      (∑ S ∈ P.powersetCard k, ∑ p ∈ P \ S, w p * ∏ q ∈ S, w q) +
        (∑ S ∈ P.powersetCard k, ∑ p ∈ S, w p * ∏ q ∈ S, w q) := by
    rw [Finset.sum_mul_sum, Finset.sum_comm, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun S hS => ?_
    have hsub : S ⊆ P := (Finset.mem_powersetCard.mp hS).1
    rw [← Finset.sum_union (Finset.disjoint_sdiff.symm), Finset.sdiff_union_of_subset hsub]
  rw [hrhs]
  congr 1
  -- Bijection between (T ∈ P.powersetCard (k + 1), p ∈ T) and (S ∈ P.powersetCard k, p ∈ P \ S)
  have hcard_mul : ((k + 1 : ℕ) : ℝ) * (∑ T ∈ P.powersetCard (k + 1), ∏ q ∈ T, w q) =
      ∑ T ∈ P.powersetCard (k + 1), ∑ _p ∈ T, ∏ q ∈ T, w q := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun T hT => ?_
    rw [Finset.sum_const, (Finset.mem_powersetCard.mp hT).2, nsmul_eq_mul]
  rw [hcard_mul, Finset.sum_sigma', Finset.sum_sigma']
  refine Finset.sum_bij (fun (x : Σ _ : Finset ℕ, ℕ) _ => (⟨x.1.erase x.2, x.2⟩ : Σ _ : Finset ℕ, ℕ))
    ?_ ?_ ?_ ?_
  · intro ⟨T, p⟩ hx
    simp only [Finset.mem_sigma, Finset.mem_powersetCard, Finset.mem_sdiff] at hx ⊢
    exact ⟨⟨(Finset.erase_subset p T).trans hx.1.1, by rw [Finset.card_erase_of_mem hx.2, hx.1.2]; omega⟩,
      ⟨hx.1.1 hx.2, Finset.notMem_erase p T⟩⟩
  · intro ⟨T1, p1⟩ h1 ⟨T2, p2⟩ h2 heq
    simp only [Finset.mem_sigma] at h1 h2
    have hp : p1 = p2 := by have := congrArg Sigma.snd heq; simpa using this
    have hT : T1.erase p1 = T2.erase p2 := congrArg Sigma.fst heq
    subst hp
    have hTeq : T1 = T2 := by
      rw [← Finset.insert_erase h1.2, ← Finset.insert_erase h2.2, hT]
    subst hTeq; rfl
  · intro ⟨S, p⟩ hx
    simp only [Finset.mem_sigma, Finset.mem_powersetCard, Finset.mem_sdiff] at hx
    refine ⟨⟨insert p S, p⟩, ?_, ?_⟩
    · simp only [Finset.mem_sigma, Finset.mem_powersetCard]
      exact ⟨⟨Finset.insert_subset hx.2.1 hx.1.1, by rw [Finset.card_insert_of_notMem hx.2.2, hx.1.2]⟩,
        Finset.mem_insert_self p S⟩
    · simp [Finset.erase_insert hx.2.2]
  · intro ⟨T, p⟩ hx
    simp only [Finset.mem_sigma] at hx
    exact (Finset.mul_prod_erase T w hx.2).symm

private lemma powersetCard_diag_le {P : Finset ℕ} (w : ℕ → ℝ) (hw : ∀ p ∈ P, 0 ≤ w p) (k : ℕ) :
    ∑ S ∈ P.powersetCard (k + 1), ∑ p ∈ S, w p * ∏ q ∈ S, w q ≤
      (∑ p ∈ P, w p ^ 2) * (∑ S' ∈ P.powersetCard k, ∏ q ∈ S', w q) := by
  have hrew : (∑ p ∈ P, w p ^ 2) * (∑ S' ∈ P.powersetCard k, ∏ q ∈ S', w q) =
      ∑ x ∈ P.powersetCard k ×ˢ P, w x.2 ^ 2 * ∏ q ∈ x.1, w q := by
    rw [Finset.sum_product, Finset.mul_sum]
    refine Finset.sum_congr rfl fun S' _ => by rw [Finset.sum_mul]
  rw [hrew, Finset.sum_sigma']
  have hmap : ∑ x ∈ (P.powersetCard (k + 1)).sigma (fun S => S), w x.2 * ∏ q ∈ x.1, w q =
      ∑ y ∈ ((P.powersetCard (k + 1)).sigma (fun S => S)).image (fun x => (x.1.erase x.2, x.2)),
        w y.2 ^ 2 * ∏ q ∈ y.1, w q := by
    rw [Finset.sum_image]
    · refine Finset.sum_congr rfl fun ⟨S, p⟩ hx => ?_
      simp only [Finset.mem_sigma] at hx
      rw [← Finset.mul_prod_erase S w hx.2]; ring
    · intro ⟨S1, p1⟩ h1 ⟨S2, p2⟩ h2 heq
      simp only [Finset.mem_coe, Finset.mem_sigma] at h1 h2
      have hp : p1 = p2 := congrArg Prod.snd heq
      have hS : S1.erase p1 = S2.erase p2 := congrArg Prod.fst heq
      subst hp
      have : S1 = S2 := by rw [← Finset.insert_erase h1.2, ← Finset.insert_erase h2.2, hS]
      subst this; rfl
  rw [hmap]
  refine Finset.sum_le_sum_of_subset_of_nonneg ?_ ?_
  · intro ⟨S', p⟩ hy
    simp only [Finset.mem_image, Finset.mem_sigma, Finset.mem_powersetCard, Finset.mem_product] at hy ⊢
    rcases hy with ⟨⟨S, q⟩, ⟨⟨hsub, hcard⟩, hqS⟩, heq⟩
    have hq : q = p := congrArg Prod.snd heq
    have hSe : S.erase q = S' := congrArg Prod.fst heq
    subst hq; subst hSe
    exact ⟨⟨(Finset.erase_subset q S).trans hsub, by rw [Finset.card_erase_of_mem hqS, hcard]; omega⟩,
      hsub hqS⟩
  · intro ⟨S', p⟩ hx _
    simp only [Finset.mem_product, Finset.mem_powersetCard] at hx
    exact mul_nonneg (sq_nonneg _) (Finset.prod_nonneg fun q hq => hw q (hx.1.1 hq))

private lemma powersetCard_upper {P : Finset ℕ} (w : ℕ → ℝ) (hw : ∀ p ∈ P, 0 ≤ w p) (k : ℕ) :
    (k.factorial : ℝ) * ∑ S ∈ P.powersetCard k, ∏ q ∈ S, w q ≤ (∑ p ∈ P, w p) ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hstep := powersetCard_step w hw k
    have hdiag_nn : 0 ≤ ∑ S ∈ P.powersetCard k, ∑ p ∈ S, w p * ∏ q ∈ S, w q :=
      Finset.sum_nonneg fun S hS => Finset.sum_nonneg fun p hp =>
        mul_nonneg (hw p ((Finset.mem_powersetCard.mp hS).1 hp))
          (Finset.prod_nonneg fun q hq => hw q ((Finset.mem_powersetCard.mp hS).1 hq))
    have h1 : ((k + 1 : ℕ) : ℝ) * ∑ T ∈ P.powersetCard (k + 1), ∏ q ∈ T, w q ≤
        (∑ p ∈ P, w p) * ∑ S ∈ P.powersetCard k, ∏ q ∈ S, w q := by linarith
    have hfac : ((k + 1).factorial : ℝ) = ((k + 1 : ℕ) : ℝ) * (k.factorial : ℝ) := by
      rw [Nat.factorial_succ]; push_cast; rfl
    have hA_nn : 0 ≤ ∑ p ∈ P, w p := Finset.sum_nonneg hw
    rw [hfac, pow_succ']
    calc ((k + 1 : ℕ) : ℝ) * (k.factorial : ℝ) * ∑ T ∈ P.powersetCard (k + 1), ∏ q ∈ T, w q
        = (k.factorial : ℝ) * (((k + 1 : ℕ) : ℝ) * ∑ T ∈ P.powersetCard (k + 1), ∏ q ∈ T, w q) := by ring
      _ ≤ (k.factorial : ℝ) * ((∑ p ∈ P, w p) * ∑ S ∈ P.powersetCard k, ∏ q ∈ S, w q) :=
          mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg _)
      _ = (∑ p ∈ P, w p) * ((k.factorial : ℝ) * ∑ S ∈ P.powersetCard k, ∏ q ∈ S, w q) := by ring
      _ ≤ (∑ p ∈ P, w p) * (∑ p ∈ P, w p) ^ k := mul_le_mul_of_nonneg_left ih hA_nn

lemma powersetCard_sum_ge {P : Finset ℕ} (w : ℕ → ℝ) (hw : ∀ p ∈ P, 0 ≤ w p)
    {m : ℕ} (hm : 2 ≤ m) :
    (∑ p ∈ P, w p) ^ m - ((m * (m - 1) : ℕ) : ℝ) / 2 * (∑ p ∈ P, w p ^ 2) * (∑ p ∈ P, w p) ^ (m - 2) ≤
      (m.factorial : ℝ) * ∑ S ∈ P.powersetCard m, ∏ p ∈ S, w p := by
  let A := ∑ p ∈ P, w p
  let S2 := ∑ p ∈ P, w p ^ 2
  have hA_nn : 0 ≤ A := Finset.sum_nonneg hw
  have hS2_nn : 0 ≤ S2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  obtain ⟨d, rfl⟩ : ∃ d, m = 2 + d := ⟨m - 2, by omega⟩
  induction d with
  | zero =>
    have hstep1 := powersetCard_step w hw 1
    have hdiag1 := powersetCard_diag_le w hw 0
    have h1 : ∑ S ∈ P.powersetCard 1, ∏ q ∈ S, w q = A := by
      rw [Finset.powersetCard_one, Finset.sum_map]
      simp [A]
    have h0 : ∑ S ∈ P.powersetCard 0, ∏ q ∈ S, w q = 1 := by simp
    rw [h1] at hstep1; rw [h0, mul_one] at hdiag1
    have hfac : ((2 + 0).factorial : ℝ) = 2 := by norm_num [Nat.factorial]
    have hnum : (((2 + 0) * (2 + 0 - 1) : ℕ) : ℝ) / 2 = 1 := by norm_num
    rw [hfac, hnum]
    change A ^ 2 - 1 * S2 * A ^ 0 ≤ 2 * ∑ S ∈ P.powersetCard 2, ∏ p ∈ S, w p
    norm_num at hstep1 ⊢
    linarith
  | succ d ih =>
    have hk : 2 + (d + 1) = (2 + d) + 1 := by omega
    have hstep := powersetCard_step w hw (2 + d)
    have hdiag := powersetCard_diag_le w hw (1 + d)
    have hup := powersetCard_upper w hw (1 + d)
    have hfac_succ : ((2 + (d + 1)).factorial : ℝ) = ((2 + d + 1 : ℕ) : ℝ) * ((2 + d).factorial : ℝ) := by
      rw [hk, Nat.factorial_succ]; push_cast; rfl
    have hfac_pred : ((2 + d).factorial : ℝ) = ((2 + d : ℕ) : ℝ) * ((1 + d).factorial : ℝ) := by
      rw [show 2 + d = (1 + d) + 1 by omega, Nat.factorial_succ]; push_cast; rfl
    have hdiag_fac : ((2 + d).factorial : ℝ) *
        (∑ S ∈ P.powersetCard (2 + d), ∑ p ∈ S, w p * ∏ q ∈ S, w q) ≤
        ((2 + d : ℕ) : ℝ) * S2 * A ^ (1 + d) := by
      rw [hfac_pred]
      have h1 : ((2 + d : ℕ) : ℝ) * ((1 + d).factorial : ℝ) *
          (∑ S ∈ P.powersetCard ((1 + d) + 1), ∑ p ∈ S, w p * ∏ q ∈ S, w q) ≤
          ((2 + d : ℕ) : ℝ) * ((1 + d).factorial : ℝ) *
            (S2 * ∑ S' ∈ P.powersetCard (1 + d), ∏ q ∈ S', w q) :=
        mul_le_mul_of_nonneg_left hdiag (by positivity)
      have h2 : ((2 + d : ℕ) : ℝ) * ((1 + d).factorial : ℝ) *
          (S2 * ∑ S' ∈ P.powersetCard (1 + d), ∏ q ∈ S', w q) =
          ((2 + d : ℕ) : ℝ) * S2 * (((1 + d).factorial : ℝ) * ∑ S' ∈ P.powersetCard (1 + d), ∏ q ∈ S', w q) := by
        ring
      have h3 : ((2 + d : ℕ) : ℝ) * S2 *
          (((1 + d).factorial : ℝ) * ∑ S' ∈ P.powersetCard (1 + d), ∏ q ∈ S', w q) ≤
          ((2 + d : ℕ) : ℝ) * S2 * A ^ (1 + d) :=
        mul_le_mul_of_nonneg_left hup (by positivity)
      have heq : 2 + d = (1 + d) + 1 := by omega
      rw [← heq] at h1
      exact (h1.trans h2.le).trans h3
    have hstep_fac : ((2 + (d + 1)).factorial : ℝ) * ∑ T ∈ P.powersetCard (2 + (d + 1)), ∏ q ∈ T, w q +
        ((2 + d).factorial : ℝ) * (∑ S ∈ P.powersetCard (2 + d), ∑ p ∈ S, w p * ∏ q ∈ S, w q) =
        A * (((2 + d).factorial : ℝ) * ∑ S ∈ P.powersetCard (2 + d), ∏ q ∈ S, w q) := by
      rw [hfac_succ, hk]
      have := congrArg (fun x => ((2 + d).factorial : ℝ) * x) hstep
      linarith
    have ih' := mul_le_mul_of_nonneg_left (ih (by omega)) hA_nn
    have hexp1 : 2 + d - 2 = d := by omega
    have hexp2 : 2 + (d + 1) - 2 = 1 + d := by omega
    have hpow1 : A * A ^ (2 + d) = A ^ (2 + (d + 1)) := by rw [hk, pow_succ']
    have hpow2 : A * A ^ d = A ^ (1 + d) := by rw [show 1 + d = d + 1 by omega, pow_succ']
    have hcoef : (((2 + d) * (2 + d - 1) : ℕ) : ℝ) / 2 + ((2 + d : ℕ) : ℝ) =
        (((2 + (d + 1)) * (2 + (d + 1) - 1) : ℕ) : ℝ) / 2 := by
      have h1 : 2 + d - 1 = d + 1 := by omega
      have h2 : 2 + (d + 1) - 1 = d + 2 := by omega
      rw [h1, h2]; push_cast; ring
    rw [hexp1] at ih'
    rw [hexp2]
    have hlhs_eq : A * (A ^ (2 + d) - (((2 + d) * (2 + d - 1) : ℕ) : ℝ) / 2 * S2 * A ^ d) -
        ((2 + d : ℕ) : ℝ) * S2 * A ^ (1 + d) =
        A ^ (2 + (d + 1)) - (((2 + (d + 1)) * (2 + (d + 1) - 1) : ℕ) : ℝ) / 2 * S2 * A ^ (1 + d) := by
      calc A * (A ^ (2 + d) - (((2 + d) * (2 + d - 1) : ℕ) : ℝ) / 2 * S2 * A ^ d) -
            ((2 + d : ℕ) : ℝ) * S2 * A ^ (1 + d)
          = (A * A ^ (2 + d)) - (((2 + d) * (2 + d - 1) : ℕ) : ℝ) / 2 * S2 * (A * A ^ d) -
            ((2 + d : ℕ) : ℝ) * S2 * A ^ (1 + d) := by ring
        _ = A ^ (2 + (d + 1)) - ((((2 + d) * (2 + d - 1) : ℕ) : ℝ) / 2 + ((2 + d : ℕ) : ℝ)) * S2 * A ^ (1 + d) := by
            rw [hpow1, hpow2]; ring
        _ = A ^ (2 + (d + 1)) - (((2 + (d + 1)) * (2 + (d + 1) - 1) : ℕ) : ℝ) / 2 * S2 * A ^ (1 + d) := by
            rw [hcoef]
    linarith

/- ### 3. Injectivity of `(S, r, q) ↦ (∏ p ∈ insert q S, p) * r^2` via `Nat.factorization` -/

lemma tuple_prod_inj {Y : ℕ}
    {S1 S2 : Finset ℕ} {r1 r2 q1 q2 : ℕ}
    (hS1 : ∀ p ∈ S1, p.Prime ∧ p % 8 = 5 ∧ p ≤ Y)
    (hS2 : ∀ p ∈ S2, p.Prime ∧ p % 8 = 5 ∧ p ≤ Y)
    (hr1 : r1 = 1 ∨ r1 = 3 ∨ r1 = 7) (hr2 : r2 = 1 ∨ r2 = 3 ∨ r2 = 7)
    (hq1 : q1.Prime ∧ q1 % 8 = 5 ∧ Y < q1) (hq2 : q2.Prime ∧ q2 % 8 = 5 ∧ Y < q2)
    (heq : (∏ p ∈ insert q1 S1, p) * r1 ^ 2 = (∏ p ∈ insert q2 S2, p) * r2 ^ 2) :
    S1 = S2 ∧ r1 = r2 ∧ q1 = q2 := by
  have hodd_iff : ∀ (S : Finset ℕ) (r : ℕ),
      (∀ p ∈ S, p.Prime ∧ p % 8 = 5) → (r = 1 ∨ r = 3 ∨ r = 7) →
      ∀ p : ℕ, Odd (((∏ x ∈ S, x) * r ^ 2).factorization p) ↔ p ∈ S := by
    intro S r hS hr p
    have hprod_ne : ∏ x ∈ S, x ≠ 0 := Finset.prod_ne_zero_iff.mpr fun x hx => (hS x hx).1.ne_zero
    have hr_ne : r ≠ 0 := by rcases hr with rfl | rfl | rfl <;> decide
    rw [Nat.factorization_mul hprod_ne (pow_ne_zero 2 hr_ne), Finsupp.add_apply,
        Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul]
    have hprod_fac : (∏ x ∈ S, x).factorization p = if p ∈ S then 1 else 0 := by
      rw [Nat.factorization_prod (fun x hx => (hS x hx).1.ne_zero), Finsupp.finsetSum_apply]
      have hterm : ∀ x ∈ S, x.factorization p = if x = p then 1 else 0 := fun x hx => by
        rw [(hS x hx).1.factorization]
        by_cases hxp : x = p
        · subst hxp; simp
        · simp [hxp]
      rw [Finset.sum_congr rfl hterm]
      by_cases hpS : p ∈ S
      · rw [if_pos hpS, Finset.sum_ite_eq' S p, if_pos hpS]
      · rw [if_neg hpS, Finset.sum_ite_eq' S p, if_neg hpS]
    rw [hprod_fac]
    by_cases hpS : p ∈ S
    · rw [if_pos hpS]; exact ⟨fun _ => hpS, fun _ => ⟨r.factorization p, by ring⟩⟩
    · rw [if_neg hpS, zero_add]
      exact ⟨fun h => absurd h (Nat.not_odd_iff_even.mpr (even_two_mul _)), fun h => absurd h hpS⟩
  have hT1 : ∀ p ∈ insert q1 S1, p.Prime ∧ p % 8 = 5 := fun p hp => by
    rcases Finset.mem_insert.mp hp with rfl | hpS
    · exact ⟨hq1.1, hq1.2.1⟩
    · exact ⟨(hS1 p hpS).1, (hS1 p hpS).2.1⟩
  have hT2 : ∀ p ∈ insert q2 S2, p.Prime ∧ p % 8 = 5 := fun p hp => by
    rcases Finset.mem_insert.mp hp with rfl | hpS
    · exact ⟨hq2.1, hq2.2.1⟩
    · exact ⟨(hS2 p hpS).1, (hS2 p hpS).2.1⟩
  have hTeq : insert q1 S1 = insert q2 S2 := by
    ext p
    rw [← hodd_iff (insert q1 S1) r1 hT1 hr1 p, ← hodd_iff (insert q2 S2) r2 hT2 hr2 p, heq]
  have hq1_le : q1 ≤ q2 := by
    have hmem : q1 ∈ insert q2 S2 := hTeq ▸ Finset.mem_insert_self q1 S1
    rcases Finset.mem_insert.mp hmem with rfl | hpS2
    · exact le_rfl
    · exfalso; linarith [(hS2 q1 hpS2).2.2, hq1.2.2]
  have hq2_le : q2 ≤ q1 := by
    have hmem : q2 ∈ insert q1 S1 := hTeq.symm ▸ Finset.mem_insert_self q2 S2
    rcases Finset.mem_insert.mp hmem with rfl | hpS1
    · exact le_rfl
    · exfalso; linarith [(hS1 q2 hpS1).2.2, hq2.2.2]
  have hq_eq : q1 = q2 := le_antisymm hq1_le hq2_le
  subst hq_eq
  have hq_not1 : q1 ∉ S1 := fun h => by linarith [(hS1 q1 h).2.2, hq1.2.2]
  have hq_not2 : q1 ∉ S2 := fun h => by linarith [(hS2 q1 h).2.2, hq1.2.2]
  have hS_eq : S1 = S2 := by
    rw [← Finset.erase_insert hq_not1, ← Finset.erase_insert hq_not2, hTeq]
  subst hS_eq
  have hprod_pos : 0 < ∏ p ∈ insert q1 S1, p :=
    Finset.prod_pos fun p hp => (hT1 p hp).1.pos
  have hr_sq : r1 ^ 2 = r2 ^ 2 := Nat.eq_of_mul_eq_mul_left hprod_pos heq
  have hr_eq : r1 = r2 := by
    rcases hr1 with rfl | rfl | rfl <;> rcases hr2 with rfl | rfl | rfl <;>
      first | rfl | (exfalso; norm_num at hr_sq)
  exact ⟨rfl, hr_eq, rfl⟩

/- ### 4. Analytic constants and final counting theorem `main_H2` -/

private lemma exp_24_gt : (2.64e10 : ℝ) < Real.exp 24 := by
  have he : (2.7182818283 : ℝ) < Real.exp 1 := Real.exp_one_gt_d9
  have hpow := pow_lt_pow_left₀ he (by norm_num) (show 24 ≠ 0 by decide)
  rw [← Real.exp_nat_mul] at hpow
  norm_num at hpow ⊢
  linarith

private lemma log_24_lt : Real.log 24 ≤ 3.18 := by
  rw [Real.log_le_iff_le_exp (by norm_num)]
  have he1 : (2.7182818283 : ℝ) < Real.exp 1 := Real.exp_one_gt_d9
  have he3 : (20.085 : ℝ) ≤ Real.exp 3 := by
    have h := pow_le_pow_left₀ (by norm_num) he1.le 3
    rw [← Real.exp_nat_mul] at h; norm_num at h ⊢; linarith
  have he18 : (1.197 : ℝ) ≤ Real.exp 0.18 := by
    have h := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 0.18) 4
    simp [Finset.sum_range_succ, Nat.factorial] at h; linarith
  have hsum : Real.exp 3.18 = Real.exp 3 * Real.exp 0.18 := by rw [← Real.exp_add]; congr 1; norm_num
  rw [hsum]; nlinarith

private lemma log_3_2_ge : (1.16 : ℝ) ≤ Real.log 3.2 := by
  rw [Real.le_log_iff_exp_le (by norm_num)]
  have he1 : Real.exp 1 < (2.7182818286 : ℝ) := Real.exp_one_lt_d9
  have he16 : Real.exp 0.16 ≤ 1.175 := by
    -- 1.175^6 > 2.63, better: exp(0.16) ≤ 1 / (1 - 0.16 - 0.16^2/2)? Use exp(-0.16) ≥ 1 - 0.16 + 0.16^2/2 - 0.16^3/6?
    -- Even simpler: exp(0.16)^5 = exp(0.8), exp(0.8)^5 = exp(4) < 54.60, and 1.175^25 > 56.2!
    have h25 : (Real.exp 0.16) ^ 25 = Real.exp 4 := by
      rw [← Real.exp_nat_mul]; congr 1; norm_num
    have he4 : Real.exp 4 ≤ (2.7182818286 : ℝ) ^ 4 := by
      have h := pow_le_pow_left₀ (Real.exp_pos 1).le he1.le 4
      rwa [← Real.exp_nat_mul, show ((4 : ℕ) : ℝ) * 1 = 4 by norm_num] at h
    by_contra hgt; push Not at hgt
    have hpow := pow_lt_pow_left₀ hgt (by norm_num) (show 25 ≠ 0 by decide)
    rw [h25] at hpow
    have hnum : (2.7182818286 : ℝ) ^ 4 < (1.175 : ℝ) ^ 25 := by norm_num
    linarith
  have h116 : Real.exp 1.16 = Real.exp 1 * Real.exp 0.16 := by rw [← Real.exp_add]; congr 1; norm_num
  rw [h116]; nlinarith [Real.exp_pos 1, Real.exp_pos 0.16]

private lemma exp_neg_053_ge : (0.585 : ℝ) ≤ Real.exp (-0.53) := by
  rw [Real.exp_neg, le_inv_comm₀ (by norm_num) (Real.exp_pos _)]
  have he1 : Real.exp 1 < (2.7182818286 : ℝ) := Real.exp_one_lt_d9
  have h2 : Real.exp 0.53 ≤ (0.585 : ℝ)⁻¹ := by
    -- exp(0.53)^2 = exp(1.06), better: exp(0.53)^10 = exp(5.3) < 201, (1/0.585)^10 = 213.6!
    -- Even simpler: exp(0.53)^20 = exp(10.6)? No, exp(0.53) ≤ 1.709 since (1.709)^100 > e^53!
    -- Check n = 17: exp(0.53)^17 = exp(9.01)? Check n = 10: exp(0.53)^10 < exp(6) too loose.
    -- Check exp(0.53) = exp(0.5) * exp(0.03): exp(0.5)^2 = exp(1) < 2.7183 < 1.649^2;
    -- exp(0.03) ≤ 1 / (1 - 0.03) = 1 / 0.97 < 1.031 (from 1 - 0.03 ≤ exp(-0.03) by Real.add_one_le_exp!!)!
    -- 1.649 * 1.031 = 1.7001 < 1.7094 = 1 / 0.585!! GENIUS!!
    have h05 : Real.exp 0.5 ≤ 1.649 := by
      have h2 : (Real.exp 0.5) ^ 2 = Real.exp 1 := by rw [← Real.exp_nat_mul]; congr 1; norm_num
      nlinarith [Real.exp_pos 0.5]
    have h03 : Real.exp 0.03 ≤ 1.031 := by
      have hneg : (0.97 : ℝ) ≤ Real.exp (-0.03) := by linarith [Real.add_one_le_exp (-0.03 : ℝ)]
      rw [Real.exp_neg] at hneg
      have hinv := inv_anti₀ (by norm_num : (0 : ℝ) < 0.97) hneg
      rw [inv_inv] at hinv
      linarith [show (0.97 : ℝ)⁻¹ ≤ 1.031 by norm_num]
    have hsum : Real.exp 0.53 = Real.exp 0.5 * Real.exp 0.03 := by rw [← Real.exp_add]; congr 1; norm_num
    rw [hsum]
    have hprod : Real.exp 0.5 * Real.exp 0.03 ≤ 1.649 * 1.031 :=
      mul_le_mul h05 h03 (Real.exp_pos _).le (by norm_num)
    linarith [show (1.649 : ℝ) * 1.031 ≤ (0.585 : ℝ)⁻¹ by norm_num]
  exact h2

private lemma final_algebra
    (bound logHeight logB A S2 E countR : ℝ) (order : ℕ)
    (hbound_pos : 0 < bound) (hlogB_pos : 0 < logB)
    (hL_gt24 : 24 < logHeight) (h4m_lt_L : 4 * (order : ℝ) < logHeight)
    (horder6 : 6 ≤ order)
    (hA_ge : (logHeight - Real.log logHeight - 1.68) / 4 ≤ A)
    (hS2_le : S2 ≤ 0.056)
    (hsym : A ^ order - ((order * (order - 1) : ℕ) : ℝ) / 2 * S2 * A ^ (order - 2) ≤
      (order.factorial : ℝ) * E)
    (hcount_low : (0.84 * (1 + 1 / 9 + 1 / 49) * bound / (4 * logB)) * E ≤ countR) :
    0.05 * Real.pi ^ 2 * bound * (logHeight - Real.log logHeight) ^ order ≤
      countR * ((order.factorial : ℝ) * 4 ^ (order + 1)) * logB := by
  set u : ℝ := logHeight - Real.log logHeight
  have horder_pos : (0 : ℝ) < (order : ℝ) := Nat.cast_pos.mpr (by omega)
  have hu_ge : (20.82 : ℝ) ≤ u := by
    have h1 : Real.log logHeight - Real.log 24 ≤ (logHeight - 24) / 24 := by
      rw [← Real.log_div (by linarith) (by norm_num)]
      have := Real.log_le_sub_one_of_pos (div_pos (by linarith : 0 < logHeight) (by norm_num : (0 : ℝ) < 24))
      linarith
    linarith [log_24_lt]
  have hu_ge_m : 3.47 * (order : ℝ) ≤ u := by
    have h1 : Real.log logHeight ≤ 3.18 + (logHeight - 24) / 24 := by
      have h2 : Real.log logHeight - Real.log 24 ≤ (logHeight - 24) / 24 := by
        rw [← Real.log_div (by linarith) (by norm_num)]
        have := Real.log_le_sub_one_of_pos (div_pos (by linarith : 0 < logHeight) (by norm_num : (0 : ℝ) < 24))
        linarith
      linarith [log_24_lt]
    have h2 : Real.log logHeight ≤ (3.18 / 24) * logHeight := by nlinarith
    linarith [h4m_lt_L]
  have hu_pos : 0 < u := by linarith
  have hu_sub_pos : 0 < u - 1.68 := by linarith
  have hratio : (order : ℝ) / (u - 1.68) ≤ 0.314 := by
    rw [div_le_iff₀ hu_sub_pos]
    by_cases h6 : order = 6
    · rw [h6]; norm_num; linarith
    · have h7 : (7 : ℝ) ≤ (order : ℝ) := by exact_mod_cast (by omega : 7 ≤ order)
      nlinarith
  have hA_pos : 0 < A := by linarith
  have hpen : 0.955 * A ^ order ≤
      A ^ order - ((order * (order - 1) : ℕ) : ℝ) / 2 * S2 * A ^ (order - 2) := by
    have hpow : A ^ order = A ^ 2 * A ^ (order - 2) := by
      rw [← pow_add, show 2 + (order - 2) = order by omega]
    have hquad : ((order * (order - 1) : ℕ) : ℝ) / 2 * S2 ≤ 0.045 * A ^ 2 := by
      have h1 : ((order * (order - 1) : ℕ) : ℝ) ≤ (order : ℝ) ^ 2 := by
        have : order * (order - 1) ≤ order ^ 2 := by
          rw [sq]; exact Nat.mul_le_mul_left order (Nat.sub_le order 1)
        exact_mod_cast this
      have h2 : (order : ℝ) ^ 2 / (u - 1.68) ^ 2 ≤ 0.314 ^ 2 := by
        rw [← div_pow]
        exact pow_le_pow_left₀ (by positivity) hratio 2
      have h3 : (order : ℝ) ^ 2 ≤ 0.314 ^ 2 * (u - 1.68) ^ 2 := (div_le_iff₀ (sq_pos_of_pos hu_sub_pos)).mp h2
      have h4 : (u - 1.68) ^ 2 / 16 ≤ A ^ 2 := by
        have := pow_le_pow_left₀ (by positivity) hA_ge 2
        linarith [show ((u - 1.68) / 4) ^ 2 = (u - 1.68) ^ 2 / 16 by ring]
      nlinarith [hS2_le, sq_nonneg (u - 1.68)]
    rw [hpow]
    nlinarith [pow_nonneg hA_pos.le (order - 2)]
  have hA_pow : 0.585 * u ^ order ≤ (4 * A) ^ order := by
    have hbase : u - 1.68 ≤ 4 * A := by linarith
    have hpow_le : (u - 1.68) ^ order ≤ (4 * A) ^ order := pow_le_pow_left₀ hu_sub_pos.le hbase order
    have hratio_pow : 0.585 ≤ ((u - 1.68) / u) ^ order := by
      have hpos_r : 0 < (u - 1.68) / u := div_pos hu_sub_pos hu_pos
      have hlog_step : -1.68 / (u - 1.68) ≤ Real.log ((u - 1.68) / u) := by
        have h1 := Real.log_le_sub_one_of_pos (div_pos hu_pos hu_sub_pos)
        rw [Real.log_div hu_pos.ne' hu_sub_pos.ne'] at h1
        rw [Real.log_div hu_sub_pos.ne' hu_pos.ne']
        have h2 : u / (u - 1.68) - 1 = 1.68 / (u - 1.68) := by field_simp [hu_sub_pos.ne']; ring
        rw [neg_div]
        linarith
      have hlog_mul : -0.53 ≤ (order : ℝ) * Real.log ((u - 1.68) / u) := by
        have h1 : (order : ℝ) * (-1.68 / (u - 1.68)) ≤ (order : ℝ) * Real.log ((u - 1.68) / u) :=
          mul_le_mul_of_nonneg_left hlog_step horder_pos.le
        have h2 : (order : ℝ) * (-1.68 / (u - 1.68)) = -1.68 * ((order : ℝ) / (u - 1.68)) := by ring
        linarith [hratio]
      have hexp := Real.exp_le_exp.mpr hlog_mul
      rw [Real.exp_nat_mul, Real.exp_log hpos_r] at hexp
      exact exp_neg_053_ge.trans hexp
    have hmul := mul_le_mul_of_nonneg_right hratio_pow (pow_nonneg hu_pos.le order)
    rw [div_pow, div_mul_cancel₀ _ (pow_pos hu_pos order).ne'] at hmul
    exact hmul.trans hpow_le
  have hpi_sq : 0.05 * Real.pi ^ 2 ≤ 0.4936 := by
    have hpi : Real.pi < 3.1416 := Real.pi_lt_d4
    nlinarith [Real.pi_pos]
  have hconst : 0.05 * Real.pi ^ 2 ≤ 0.84 * (1 + 1 / 9 + 1 / 49) * 0.955 * 0.585 := by
    linarith [hpi_sq]
  have hstep_final :
      0.84 * (1 + 1 / 9 + 1 / 49) * 0.955 * 0.585 * bound * u ^ order ≤
        countR * ((order.factorial : ℝ) * 4 ^ (order + 1)) * logB := by
    have h1 : 0.955 * (4 * A) ^ order ≤ ((order.factorial : ℝ) * 4 ^ order) * E := by
      have h4 : (4 * A) ^ order = 4 ^ order * A ^ order := mul_pow 4 A order
      have hcomb := hpen.trans hsym
      have hmul4 := mul_le_mul_of_nonneg_left hcomb (by positivity : (0 : ℝ) ≤ 4 ^ order)
      calc 0.955 * (4 * A) ^ order
          = 4 ^ order * (0.955 * A ^ order) := by rw [h4]; ring
        _ ≤ 4 ^ order * ((order.factorial : ℝ) * E) := hmul4
        _ = ((order.factorial : ℝ) * 4 ^ order) * E := by ring
    have h2 : 0.955 * 0.585 * u ^ order ≤ ((order.factorial : ℝ) * 4 ^ order) * E := by
      nlinarith [hA_pow, h1]
    have h4 := mul_le_mul_of_nonneg_right hcount_low
      (by positivity : 0 ≤ ((order.factorial : ℝ) * 4 ^ (order + 1)) * logB)
    have h5 : (0.84 * (1 + 1 / 9 + 1 / 49) * bound / (4 * logB)) * E *
          (((order.factorial : ℝ) * 4 ^ (order + 1)) * logB) =
        (0.84 * (1 + 1 / 9 + 1 / 49) * bound) * (((order.factorial : ℝ) * 4 ^ order) * E) := by
      rw [pow_succ]
      field_simp [hlogB_pos.ne']
    rw [h5] at h4
    have h6 := mul_le_mul_of_nonneg_left h2 (by positivity : 0 ≤ 0.84 * (1 + 1 / 9 + 1 / 49) * bound)
    calc 0.84 * (1 + 1 / 9 + 1 / 49) * 0.955 * 0.585 * bound * u ^ order
        = (0.84 * (1 + 1 / 9 + 1 / 49) * bound) * (0.955 * 0.585 * u ^ order) := by ring
      _ ≤ countR * (((order.factorial : ℝ) * 4 ^ (order + 1)) * logB) := h6.trans h4
      _ = countR * ((order.factorial : ℝ) * 4 ^ (order + 1)) * logB := by ring
  have hmul_const : 0.05 * Real.pi ^ 2 * bound * u ^ order ≤
      0.84 * (1 + 1 / 9 + 1 / 49) * 0.955 * 0.585 * bound * u ^ order := by
    have hbu : 0 ≤ bound * u ^ order := mul_nonneg hbound_pos.le (pow_nonneg hu_pos.le order)
    nlinarith [hconst, hbu]
  exact hmul_const.trans hstep_final

theorem main_H2
    (hsupport : ∀ (e h : ℕ), h + 1 = 2 ^ e → ∀ (S : Finset ℕ), S.card = h →
      (∀ p ∈ S, p.Prime ∧ p % 8 = 5) → ∀ r : ℕ, Odd r → (∀ p ∈ S, ¬ p ∣ r) →
      Odd ((((Finset.range (e + 1)).finsuppAntidiag ((∏ p ∈ S, p) * r ^ 2)).filter fun parts =>
        ∀ place ∈ Finset.range (e + 1), ∃ root : ℕ, parts place = 4 ^ place * (2 * root + 1) ^ 2).card))
    (hpnt : ∀ X : ℝ, Real.exp (10 ^ 9 : ℝ) ≤ X →
      0.85 * X / (4 * Real.log X) ≤
        (((Finset.range (⌊X⌋₊ + 1)).filter fun p => p.Prime ∧ p % 8 = 5).card : ℝ))
    (hmertens : ∀ Y : ℝ, 200 ≤ Y →
      (1 / 4 : ℝ) * Real.log (Real.log Y) - 0.71 ≤
        ∑ p ∈ (Finset.range (⌊Y⌋₊ + 1)).filter (fun p => p.Prime ∧ p % 8 = 5), (p : ℝ)⁻¹) :
    ∀ bound : ℝ, Real.exp (Real.exp 24) < bound →
      let logHeight := Real.log (Real.log bound)
      ∀ exponent height : ℕ, height + 1 = 2 ^ exponent → 4 ≤ height →
        logHeight ≤ 8 * (height : ℝ) → 4 * ((height : ℝ) - 1) < logHeight →
        let places := Finset.range (exponent + 1)
        let count := ((Finset.range (⌊bound⌋₊ + 1)).filter fun degree =>
          Odd (((places.finsuppAntidiag degree).filter fun parts =>
            ∀ place ∈ places, ∃ root : ℕ, parts place = 4 ^ place * (2 * root + 1) ^ 2).card)).card
        let order := height - 1
        0.05 * Real.pi ^ 2 * bound * (logHeight - Real.log logHeight) ^ order ≤
          (count : ℝ) * ((order.factorial : ℝ) * 4 ^ (order + 1)) * Real.log bound := by
  intro bound hbound logHeight exponent height hexp hheight hL_hi hL_lo places count order
  -- Basic parameter bounds
  have hexp3 : 3 ≤ exponent := by
    by_contra hlt; push Not at hlt
    interval_cases exponent <;> omega
  have hheight7 : 7 ≤ height := by
    have : 8 ≤ 2 ^ exponent := Nat.pow_le_pow_right (by decide : 0 < 2) hexp3
    omega
  have horder6 : 6 ≤ order := by change 6 ≤ height - 1; omega
  have horder_pos : (0 : ℝ) < (order : ℝ) := Nat.cast_pos.mpr (by omega)
  have hbound_pos : 0 < bound := lt_trans (Real.exp_pos _) hbound
  have hlogB_gt : Real.exp 24 < Real.log bound := by
    have := Real.log_lt_log (Real.exp_pos _) hbound
    rwa [Real.log_exp] at this
  have hlogB_264 : (2.64e10 : ℝ) < Real.log bound := lt_trans exp_24_gt hlogB_gt
  have hlogB_pos : 0 < Real.log bound := by linarith
  have hL_gt24 : (24 : ℝ) < logHeight := by
    have := Real.log_lt_log (Real.exp_pos _) hlogB_gt
    rwa [Real.log_exp] at this
  have horder_cast : (order : ℝ) = (height : ℝ) - 1 := by
    change ((height - 1 : ℕ) : ℝ) = (height : ℝ) - 1
    rw [Nat.cast_sub (by omega)]; simp
  have h4m_lt_L : 4 * (order : ℝ) < logHeight := by rw [horder_cast]; exact hL_lo
  -- Set Y = bound ^ (1 / (1.25 * order))
  set Y : ℝ := bound ^ (1 / (1.25 * (order : ℝ))) with hY_def
  have hY_pos : 0 < Y := Real.rpow_pos_of_pos hbound_pos _
  have hlogY_eq : Real.log Y = Real.log bound / (1.25 * (order : ℝ)) := by
    rw [hY_def, Real.log_rpow hbound_pos]; ring
  have hlogB_div_L : (1e9 : ℝ) ≤ Real.log bound / logHeight := by
    rw [le_div_iff₀ (by linarith)]
    have hexp_L : Real.log bound = Real.exp logHeight := (Real.exp_log hlogB_pos).symm
    have hsplit : Real.exp logHeight = Real.exp 24 * Real.exp (logHeight - 24) := by
      rw [← Real.exp_add]; ring_nf
    have hlin : logHeight / 24 ≤ Real.exp (logHeight - 24) := by
      have h1 := Real.add_one_le_exp (logHeight - 24)
      linarith
    have hmul : (2.64e10 : ℝ) * (logHeight / 24) ≤ Real.exp 24 * Real.exp (logHeight - 24) :=
      mul_le_mul exp_24_gt.le hlin (by linarith) (Real.exp_pos _).le
    rw [hexp_L, hsplit]
    linarith
  have hlogY_gt : (100 : ℝ) < Real.log Y := by
    rw [hlogY_eq]
    have h1 : Real.log bound / (1.25 * (logHeight / 4)) ≤ Real.log bound / (1.25 * (order : ℝ)) :=
      div_le_div_of_nonneg_left hlogB_pos.le (by positivity) (by linarith)
    have h2 : Real.log bound / (1.25 * (logHeight / 4)) = (3.2 : ℝ) * (Real.log bound / logHeight) := by ring
    linarith
  have hY_ge200 : (200 : ℝ) ≤ Y := by
    rw [← Real.exp_log hY_pos]
    have h1 := Real.add_one_le_exp (Real.log Y)
    have h2 : (200 : ℝ) ≤ Real.exp 6 := by
      have he1 : (2.718 : ℝ) ≤ Real.exp 1 := by linarith [Real.exp_one_gt_d9]
      have h := pow_le_pow_left₀ (by norm_num) he1 6
      rw [← Real.exp_nat_mul] at h; norm_num at h ⊢; linarith
    exact h2.trans (Real.exp_le_exp.mpr (by linarith))
  -- Define P_small, R_set, and P_large
  let P_small : Finset ℕ := (Finset.range (⌊Y⌋₊ + 1)).filter (fun p => p.Prime ∧ p % 8 = 5)
  let R_set : Finset ℕ := {1, 3, 7}
  let P_large : Finset ℕ → ℕ → Finset ℕ := fun S r =>
    ((Finset.range (⌊bound / (((∏ p ∈ S, p) * r ^ 2 : ℕ) : ℝ)⌋₊ + 1)).filter
      (fun q => q.Prime ∧ q % 8 = 5 ∧ ⌊Y⌋₊ < q))
  -- Lower bound |P_large S r| for every S ∈ P_small.powersetCard order and r ∈ R_set
  have hPlarge_ge : ∀ S ∈ P_small.powersetCard order, ∀ r ∈ R_set,
      0.84 * bound / (4 * ((r ^ 2 : ℕ) : ℝ) * ((∏ p ∈ S, p : ℕ) : ℝ) * Real.log bound) ≤
        ((P_large S r).card : ℝ) := by
    intro S hS r hr
    have hS_sub : S ⊆ P_small := (Finset.mem_powersetCard.mp hS).1
    have hS_card : S.card = order := (Finset.mem_powersetCard.mp hS).2
    have hprod_pos : 0 < ∏ p ∈ S, p :=
      Finset.prod_pos fun p hp => (Finset.mem_filter.mp (hS_sub hp)).2.1.pos
    have hprod_le : ((∏ p ∈ S, p : ℕ) : ℝ) ≤ bound ^ (4 / 5 : ℝ) := by
      have h1 : ((∏ p ∈ S, p : ℕ) : ℝ) ≤ Y ^ order := by
        rw [Nat.cast_prod, ← hS_card, ← Finset.prod_const]
        refine Finset.prod_le_prod (fun _ _ => Nat.cast_nonneg _) fun p hp => ?_
        have hmem := Finset.mem_filter.mp (hS_sub hp)
        exact le_trans (Nat.cast_le.mpr (Nat.lt_succ_iff.mp (Finset.mem_range.mp hmem.1)))
          (Nat.floor_le hY_pos.le)
      have h2 : Y ^ order = bound ^ (4 / 5 : ℝ) := by
        rw [hY_def, ← Real.rpow_natCast, ← Real.rpow_mul hbound_pos.le]
        congr 1; field_simp [horder_pos.ne']; norm_num
      linarith
    have hr_sq_le : ((r ^ 2 : ℕ) : ℝ) ≤ 49 := by
      simp only [R_set, Finset.mem_insert, Finset.mem_singleton] at hr
      rcases hr with rfl | rfl | rfl <;> norm_num
    have hr_sq_pos : (0 : ℝ) < ((r ^ 2 : ℕ) : ℝ) := by
      simp only [R_set, Finset.mem_insert, Finset.mem_singleton] at hr
      rcases hr with rfl | rfl | rfl <;> norm_num
    set X : ℝ := bound / (((∏ p ∈ S, p) * r ^ 2 : ℕ) : ℝ) with hX_def
    have hden_pos : (0 : ℝ) < (((∏ p ∈ S, p) * r ^ 2 : ℕ) : ℝ) := by
      rw [Nat.cast_mul]; exact mul_pos (Nat.cast_pos.mpr hprod_pos) hr_sq_pos
    have hX_ge_pow : bound ^ (1 / 5 : ℝ) / 49 ≤ X := by
      rw [hX_def]
      have hden_le : (((∏ p ∈ S, p) * r ^ 2 : ℕ) : ℝ) ≤ bound ^ (4 / 5 : ℝ) * 49 := by
        rw [Nat.cast_mul]
        exact mul_le_mul hprod_le hr_sq_le hr_sq_pos.le (Real.rpow_nonneg hbound_pos.le _)
      have h1 : bound / (bound ^ (4 / 5 : ℝ) * 49) ≤ bound / (((∏ p ∈ S, p) * r ^ 2 : ℕ) : ℝ) :=
        div_le_div_of_nonneg_left hbound_pos.le hden_pos hden_le
      have h2 : bound / (bound ^ (4 / 5 : ℝ) * 49) = bound ^ (1 / 5 : ℝ) / 49 := by
        have hmul : bound ^ (1 / 5 : ℝ) * bound ^ (4 / 5 : ℝ) = bound := by
          rw [← Real.rpow_add hbound_pos]; norm_num
        rw [div_eq_div_iff (by positivity) (by norm_num)]
        calc bound * 49 = (bound ^ (1 / 5 : ℝ) * bound ^ (4 / 5 : ℝ)) * 49 := by rw [hmul]
          _ = bound ^ (1 / 5 : ℝ) * (bound ^ (4 / 5 : ℝ) * 49) := by ring
      linarith
    have hX_pos : 0 < X := lt_of_lt_of_le (by positivity) hX_ge_pow
    have hX_le_B : X ≤ bound := by
      rw [hX_def]
      have hden_ge1 : (1 : ℝ) ≤ (((∏ p ∈ S, p) * r ^ 2 : ℕ) : ℝ) := by
        have : 1 ≤ (∏ p ∈ S, p) * r ^ 2 := by
          have : 1 ≤ r ^ 2 := by
            simp only [R_set, Finset.mem_insert, Finset.mem_singleton] at hr
            rcases hr with rfl | rfl | rfl <;> decide
          exact Nat.mul_pos hprod_pos this
        exact_mod_cast this
      exact div_le_self hbound_pos.le hden_ge1
    have hX_big : Real.exp (10 ^ 9 : ℝ) ≤ X := by
      have hlog49 : Real.log 49 ≤ 4 := by
        rw [Real.log_le_iff_le_exp (by norm_num)]
        have he1 : (2.718 : ℝ) ≤ Real.exp 1 := by linarith [Real.exp_one_gt_d9]
        have h := pow_le_pow_left₀ (by norm_num) he1 4
        rw [← Real.exp_nat_mul] at h; norm_num at h ⊢; linarith
      have hlogX_ge : (10 ^ 9 : ℝ) ≤ Real.log X := by
        have h1 := Real.log_le_log (by positivity) hX_ge_pow
        rw [Real.log_div (Real.rpow_pos_of_pos hbound_pos _).ne' (by norm_num),
            Real.log_rpow hbound_pos] at h1
        linarith
      rw [← Real.exp_log hX_pos]
      exact Real.exp_le_exp.mpr hlogX_ge
    have hpnt_X := hpnt X hX_big
    -- Subtract Y from pi(X; 8, 5)
    have hcard_sub : (((Finset.range (⌊X⌋₊ + 1)).filter fun p => p.Prime ∧ p % 8 = 5).card : ℝ) - Y ≤
        ((P_large S r).card : ℝ) := by
      have hsub_tot : (Finset.range (⌊X⌋₊ + 1)).filter (fun p => p.Prime ∧ p % 8 = 5) ⊆
          P_large S r ∪ Finset.range (⌊Y⌋₊ + 1) := by
        intro q hq
        simp only [P_large, Finset.mem_filter, Finset.mem_union, Finset.mem_range] at hq ⊢
        by_cases hqY : ⌊Y⌋₊ < q
        · left; exact ⟨by simpa [hX_def] using hq.1, hq.2.1, hq.2.2, hqY⟩
        · right; omega
      -- Actually even simpler: filter by q ≤ ⌊Y⌋₊ has card ≤ ⌊Y⌋₊ ≤ Y (since 0 is not prime!)
      have hsub_tot2 : (Finset.range (⌊X⌋₊ + 1)).filter (fun p => p.Prime ∧ p % 8 = 5) ⊆
          P_large S r ∪ Finset.Icc 1 ⌊Y⌋₊ := by
        intro q hq
        simp only [P_large, Finset.mem_filter, Finset.mem_union, Finset.mem_range, Finset.mem_Icc] at hq ⊢
        by_cases hqY : ⌊Y⌋₊ < q
        · left; exact ⟨by simpa [hX_def] using hq.1, hq.2.1, hq.2.2, hqY⟩
        · right; exact ⟨hq.2.1.one_le, by omega⟩
      have hcard_le : ((Finset.range (⌊X⌋₊ + 1)).filter (fun p => p.Prime ∧ p % 8 = 5)).card ≤
          (P_large S r).card + ⌊Y⌋₊ := by
        calc ((Finset.range (⌊X⌋₊ + 1)).filter (fun p => p.Prime ∧ p % 8 = 5)).card
            ≤ (P_large S r ∪ Finset.Icc 1 ⌊Y⌋₊).card := Finset.card_le_card hsub_tot2
          _ ≤ (P_large S r).card + (Finset.Icc 1 ⌊Y⌋₊).card := Finset.card_union_le _ _
          _ = (P_large S r).card + ⌊Y⌋₊ := by rw [Nat.card_Icc]; omega
      have hcardR : (((Finset.range (⌊X⌋₊ + 1)).filter (fun p => p.Prime ∧ p % 8 = 5)).card : ℝ) ≤
          ((P_large S r).card : ℝ) + (⌊Y⌋₊ : ℝ) := by exact_mod_cast hcard_le
      have hflY : (⌊Y⌋₊ : ℝ) ≤ Y := Nat.floor_le hY_pos.le
      linarith
    -- Show Y ≤ 0.01 * X / (4 * log X)
    have hY_tiny : Y ≤ 0.01 * X / (4 * Real.log X) := by
      have hlogX_pos : 0 < Real.log X := by
        have := Real.log_le_log (Real.exp_pos _) hX_big; rw [Real.log_exp] at this; linarith
      have hlogX_le : Real.log X ≤ Real.log bound := Real.log_le_log hX_pos hX_le_B
      have hY_le_pow : Y ≤ bound ^ (2 / 15 : ℝ) := by
        rw [hY_def]
        refine Real.rpow_le_rpow_of_exponent_le
          (by linarith [Real.add_one_le_exp (Real.exp 24), Real.exp_pos 24]) ?_
        rw [div_le_iff₀ (by positivity)]
        have : (6 : ℝ) ≤ (order : ℝ) := by exact_mod_cast horder6
        linarith
      -- Need 400 * log B * Y ≤ X, suffice 400 * log B * B^(2/15) ≤ B^(1/5) / 49, i.e., 19600 * log B ≤ B^(1/15)
      have hB15 : 19600 * Real.log bound ≤ bound ^ (1 / 15 : ℝ) := by
        have heq : bound ^ (1 / 15 : ℝ) = Real.exp (Real.log bound / 15) := by
          rw [Real.rpow_def_of_pos hbound_pos]; congr 1; ring
        rw [heq]
        have hsum := Real.sum_le_exp_of_nonneg (by positivity : 0 ≤ Real.log bound / 15) 3
        simp [Finset.sum_range_succ, Nat.factorial] at hsum
        nlinarith [hlogB_264]
      have hmul_pow : bound ^ (2 / 15 : ℝ) * bound ^ (1 / 15 : ℝ) = bound ^ (1 / 5 : ℝ) := by
        rw [← Real.rpow_add hbound_pos]; norm_num
      have h400 : 400 * Real.log X * Y ≤ X := by
        have h1 : 400 * Real.log bound * Y ≤ bound ^ (1 / 5 : ℝ) / 49 := by
          have h2 : 19600 * Real.log bound * Y ≤ bound ^ (1 / 5 : ℝ) := by
            rw [← hmul_pow, mul_comm (bound ^ (2 / 15 : ℝ))]
            exact mul_le_mul hB15 hY_le_pow hY_pos.le (Real.rpow_nonneg hbound_pos.le _)
          linarith
        have h2 : 400 * Real.log X * Y ≤ 400 * Real.log bound * Y := by nlinarith [hY_pos]
        linarith
      rw [le_div_iff₀ (by positivity)]
      linarith
    have hlogX_pos : 0 < Real.log X := by
      have := Real.log_le_log (Real.exp_pos _) hX_big; rw [Real.log_exp] at this; linarith
    have hlogX_le : Real.log X ≤ Real.log bound := Real.log_le_log hX_pos hX_le_B
    have hX_div : 0.84 * X / (4 * Real.log bound) ≤ 0.84 * X / (4 * Real.log X) :=
      div_le_div_of_nonneg_left (by positivity) (by positivity) (by linarith)
    have hX_rewrite : 0.84 * X / (4 * Real.log bound) =
        0.84 * bound / (4 * ((r ^ 2 : ℕ) : ℝ) * ((∏ p ∈ S, p : ℕ) : ℝ) * Real.log bound) := by
      rw [hX_def]; push_cast; ring
    have h084 : 0.84 * X / (4 * Real.log X) ≤ 0.85 * X / (4 * Real.log X) - 0.01 * X / (4 * Real.log X) := by
      ring_nf; exact le_rfl
    linarith
  -- Map (S, r, q) into the counted set via Finset.sigma + Finset.card_image_of_injOn
  let triples : Finset (Σ _ : (Finset ℕ × ℕ), ℕ) :=
    ((P_small.powersetCard order) ×ˢ R_set).sigma (fun sr => P_large sr.1 sr.2)
  let phi : (Σ _ : (Finset ℕ × ℕ), ℕ) → ℕ := fun t => (∏ p ∈ insert t.2 t.1.1, p) * t.1.2 ^ 2
  have hphi_mem : ∀ t ∈ triples,
      t ∈ triples → phi t ∈ (Finset.range (⌊bound⌋₊ + 1)).filter (fun degree =>
        Odd (((places.finsuppAntidiag degree).filter fun parts =>
          ∀ place ∈ places, ∃ root : ℕ, parts place = 4 ^ place * (2 * root + 1) ^ 2).card)) := by
    intro ⟨⟨S, r⟩, q⟩ ht _
    simp only [triples, P_large, Finset.mem_sigma, Finset.mem_product, Finset.mem_powersetCard,
      Finset.mem_filter, Finset.mem_range] at ht ⊢
    have hS_sub : S ⊆ P_small := ht.1.1.1
    have hS_card : S.card = order := ht.1.1.2
    have hr_mem : r = 1 ∨ r = 3 ∨ r = 7 := by
      simpa [R_set] using ht.1.2
    have hq_not_S : q ∉ S := fun hqS => by
      have h1 := (Finset.mem_filter.mp (hS_sub hqS)).1
      rw [Finset.mem_range] at h1
      omega
    have hdeg_le : phi ⟨⟨S, r⟩, q⟩ ≤ ⌊bound⌋₊ := by
      simp only [phi]
      rw [Finset.prod_insert hq_not_S]
      have hq_le : q ≤ ⌊bound / (((∏ p ∈ S, p) * r ^ 2 : ℕ) : ℝ)⌋₊ := Nat.lt_succ_iff.mp ht.2.1
      have hprod_pos : 0 < (∏ p ∈ S, p) * r ^ 2 := by
        have h1 : 0 < ∏ p ∈ S, p := Finset.prod_pos fun p hp => (Finset.mem_filter.mp (hS_sub hp)).2.1.pos
        have h2 : 0 < r ^ 2 := by rcases hr_mem with rfl | rfl | rfl <;> decide
        exact Nat.mul_pos h1 h2
      have hqR : (q : ℝ) ≤ bound / (((∏ p ∈ S, p) * r ^ 2 : ℕ) : ℝ) :=
        le_trans (Nat.cast_le.mpr hq_le) (Nat.floor_le (by positivity))
      have hmulR : ((q * ((∏ p ∈ S, p) * r ^ 2) : ℕ) : ℝ) ≤ bound := by
        rw [Nat.cast_mul]
        exact (le_div_iff₀ (Nat.cast_pos.mpr hprod_pos)).mp hqR
      have hrew : q * (∏ p ∈ S, p) * r ^ 2 = q * ((∏ p ∈ S, p) * r ^ 2) := by ring
      rw [hrew]
      exact Nat.le_floor hmulR
    refine ⟨Nat.lt_succ_of_le hdeg_le, ?_⟩
    have hT_card : (insert q S).card = height := by
      rw [Finset.card_insert_of_notMem hq_not_S, hS_card]; change height - 1 + 1 = height; omega
    have hT_pr : ∀ p ∈ insert q S, p.Prime ∧ p % 8 = 5 := fun p hp => by
      rcases Finset.mem_insert.mp hp with rfl | hpS
      · exact ⟨ht.2.2.1, ht.2.2.2.1⟩
      · exact (Finset.mem_filter.mp (hS_sub hpS)).2
    have hr_odd : Odd r := by rcases hr_mem with rfl | rfl | rfl <;> [exact ⟨0, rfl⟩; exact ⟨1, rfl⟩; exact ⟨3, rfl⟩]
    have hr_cop : ∀ p ∈ insert q S, ¬ p ∣ r := by
      intro p hp hdvd
      have hp5 := (hT_pr p hp).2
      have hp_prime := (hT_pr p hp).1
      rcases hr_mem with rfl | rfl | rfl
      · have := Nat.le_of_dvd (by decide) hdvd; have := hp_prime.two_le; omega
      · have := (Nat.prime_dvd_prime_iff_eq hp_prime (by decide)).mp hdvd; omega
      · have := (Nat.prime_dvd_prime_iff_eq hp_prime (by decide)).mp hdvd; omega
    exact hsupport exponent height hexp (insert q S) hT_card hT_pr r hr_odd hr_cop
  have hphi_inj : Set.InjOn phi (triples : Set _) := by
    intro ⟨⟨S1, r1⟩, q1⟩ h1 ⟨⟨S2, r2⟩, q2⟩ h2 heq
    simp only [Finset.mem_coe, triples, P_large, Finset.mem_sigma, Finset.mem_product,
      Finset.mem_powersetCard, Finset.mem_filter, Finset.mem_range] at h1 h2
    have hS1 : ∀ p ∈ S1, p.Prime ∧ p % 8 = 5 ∧ p ≤ ⌊Y⌋₊ := fun p hp => by
      have hm := Finset.mem_filter.mp (h1.1.1.1 hp)
      exact ⟨hm.2.1, hm.2.2, Nat.lt_succ_iff.mp (Finset.mem_range.mp hm.1)⟩
    have hS2 : ∀ p ∈ S2, p.Prime ∧ p % 8 = 5 ∧ p ≤ ⌊Y⌋₊ := fun p hp => by
      have hm := Finset.mem_filter.mp (h2.1.1.1 hp)
      exact ⟨hm.2.1, hm.2.2, Nat.lt_succ_iff.mp (Finset.mem_range.mp hm.1)⟩
    have hr1 : r1 = 1 ∨ r1 = 3 ∨ r1 = 7 := by simpa [R_set] using h1.1.2
    have hr2 : r2 = 1 ∨ r2 = 3 ∨ r2 = 7 := by simpa [R_set] using h2.1.2
    obtain ⟨rfl, rfl, rfl⟩ := tuple_prod_inj hS1 hS2 hr1 hr2
      ⟨h1.2.2.1, h1.2.2.2.1, h1.2.2.2.2⟩ ⟨h2.2.2.1, h2.2.2.2.1, h2.2.2.2.2⟩ heq
    rfl
  have hcount_ge_triples : (triples.card : ℝ) ≤ (count : ℝ) := by
    have hsub : triples.image phi ⊆ (Finset.range (⌊bound⌋₊ + 1)).filter (fun degree =>
        Odd (((places.finsuppAntidiag degree).filter fun parts =>
          ∀ place ∈ places, ∃ root : ℕ, parts place = 4 ^ place * (2 * root + 1) ^ 2).card)) := by
      intro n hn
      rcases Finset.mem_image.mp hn with ⟨t, ht, rfl⟩
      exact hphi_mem t ht ht
    have hcard : triples.card ≤ count := by
      rw [← Finset.card_image_of_injOn hphi_inj]
      exact Finset.card_le_card hsub
    exact_mod_cast hcard
  -- Sum lower bound over triples
  have htriples_card : (triples.card : ℝ) =
      ∑ S ∈ P_small.powersetCard order, ∑ r ∈ R_set, ((P_large S r).card : ℝ) := by
    simp only [triples, Finset.card_sigma, Finset.sum_product, Nat.cast_sum]
  have hsum_R : ∑ r ∈ R_set, ((r ^ 2 : ℕ) : ℝ)⁻¹ = 1 + 1 / 9 + 1 / 49 := by
    norm_num [R_set, Finset.sum_insert, Finset.sum_singleton]
  have htriples_low :
      (0.84 * (1 + 1 / 9 + 1 / 49) * bound / (4 * Real.log bound)) *
        (∑ S ∈ P_small.powersetCard order, ∏ p ∈ S, (p : ℝ)⁻¹) ≤ (triples.card : ℝ) := by
    rw [htriples_card]
    calc (0.84 * (1 + 1 / 9 + 1 / 49) * bound / (4 * Real.log bound)) *
          (∑ S ∈ P_small.powersetCard order, ∏ p ∈ S, (p : ℝ)⁻¹)
        = ∑ S ∈ P_small.powersetCard order, ∑ r ∈ R_set,
            0.84 * bound / (4 * ((r ^ 2 : ℕ) : ℝ) * ((∏ p ∈ S, p : ℕ) : ℝ) * Real.log bound) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun S _ => ?_
          have hprod_inv : ∏ p ∈ S, (p : ℝ)⁻¹ = ((∏ p ∈ S, p : ℕ) : ℝ)⁻¹ := by
            rw [Nat.cast_prod, Finset.prod_inv_distrib]
          rw [hprod_inv, ← hsum_R]
          have hpull : (0.84 * (∑ r ∈ R_set, ((r ^ 2 : ℕ) : ℝ)⁻¹) * bound / (4 * Real.log bound)) *
              ((∏ p ∈ S, p : ℕ) : ℝ)⁻¹ =
              (∑ r ∈ R_set, ((r ^ 2 : ℕ) : ℝ)⁻¹) *
                (0.84 * bound / (4 * ((∏ p ∈ S, p : ℕ) : ℝ) * Real.log bound)) := by ring
          rw [hpull, Finset.sum_mul]
          refine Finset.sum_congr rfl fun r _ => by ring
      _ ≤ ∑ S ∈ P_small.powersetCard order, ∑ r ∈ R_set, ((P_large S r).card : ℝ) :=
          Finset.sum_le_sum fun S hS => Finset.sum_le_sum fun r hr => hPlarge_ge S hS r hr
  -- Apply Mertens lower bound on A := ∑ p ∈ P_small, 1/p
  set A : ℝ := ∑ p ∈ P_small, (p : ℝ)⁻¹ with hA_def
  set S2 : ℝ := ∑ p ∈ P_small, ((p : ℝ)⁻¹) ^ 2 with hS2_def
  set u : ℝ := logHeight - Real.log logHeight with hu_def
  have hloglogY : u + 1.16 ≤ Real.log (Real.log Y) := by
    rw [hlogY_eq, Real.log_div hlogB_pos.ne' (by positivity)]
    have hlt : 1.25 * (order : ℝ) ≤ logHeight / 3.2 := by
      rw [le_div_iff₀ (by norm_num)]; linarith only [h4m_lt_L]
    have hlog_le : Real.log (1.25 * (order : ℝ)) ≤ Real.log (logHeight / 3.2) :=
      Real.log_le_log (by positivity) hlt
    rw [Real.log_div (by linarith only [hL_gt24]) (by norm_num)] at hlog_le
    have hL_def : Real.log (Real.log bound) = logHeight := rfl
    rw [hL_def, hu_def]
    linarith only [hlog_le, log_3_2_ge]
  have hA_ge : (logHeight - Real.log logHeight - 1.68) / 4 ≤ A := by
    have hm := hmertens Y hY_ge200
    change (1 / 4 : ℝ) * Real.log (Real.log Y) - 0.71 ≤ A at hm
    rw [← hu_def]
    linarith only [hm, hloglogY]
  have hS2_le : S2 ≤ 0.056 := by
    have h1 := sum_inv_sq_mod8_five_le P_small (fun p hp => (Finset.mem_filter.mp hp).2)
    change S2 ≤ 1 / 25 + 1 / 64 at h1
    linarith only [h1]
  have hsym := powersetCard_sum_ge (P := P_small) (fun p => (p : ℝ)⁻¹)
    (fun _ _ => by positivity) (by omega : 2 ≤ order)
  exact final_algebra bound logHeight (Real.log bound) A S2
    (∑ S ∈ P_small.powersetCard order, ∏ p ∈ S, (p : ℝ)⁻¹) (count : ℝ) order
    hbound_pos hlogB_pos hL_gt24 h4m_lt_L horder6
    hA_ge hS2_le hsym (htriples_low.trans hcount_ge_triples)

theorem main : H1 → H2 → H3 → Step2.S2H2 := main_H2

end
end

end Step3

end Step3Sec

theorem main : H1 → H2 → H3 → OMA.R_PartitionParity_bellaiche_nicolas_odd_explicit_R4.H2 :=
  fun h1 h2 h3 => Step1.main Step1H1.sol (Step2.main Step2H1.sol (Step3.main h1 h2 h3))

end OMA.R_PartitionParity_bellaiche_nicolas_odd_explicit_R4_H2_R1
