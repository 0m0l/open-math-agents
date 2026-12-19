import FormalConjectures.Paper.LatinSquare
import Mathlib

/-!
# An entropy upper bound for cyclic Latin transversals

The finite product in H1 comes from averaging exposed choices over row orders.
The merged proof of LatinSquare.maxTransversalsBound contains the stronger
per-square inequality as LatinBound.per_square_mean_product. Here a shift of
one plus the integer square root bounds the product by a shifted factorial.
Its logarithmic rate is at most minus one after division by n!.

H2 requires only a lower bound on the probability that an odd cyclic
permutation is a complete mapping. Eberhard, Manners and Mrazović prove
the full asymptotic in https://arxiv.org/abs/1510.05987.
The Stirling calculation is adapted from @caa1982's proof of
LatinSquare.growthRateZn.R1.H2. The complete-mapping equivalence is the one
in the merged proof of LatinSquare.numTransversalsZn.R1.H1.R1.H2.
-/

-- Credit: @peters
namespace OMA.R_LatinSquare_growthRateZn_R2

open Finset Filter Real LatinSquare
open scoped Topology

def H1 : Prop :=
  ∀ n : ℕ, 3 ≤ n → ∀ L : LatinSquare n, (numTransversals L : ℝ) ≤
    ∏ j ∈ range n, (1 + (↑(j*(j-1)) : ℝ)/((n:ℝ)-2))

def H2 : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ k : ℕ in atTop, let n := 2*k+1
    (n.factorial:ℝ)*exp (-(1+ε)*(n:ℝ)) ≤
      (Nat.card {σ : Equiv.Perm (ZMod n) // Function.Bijective fun x => x+σ x}:ℝ)

theorem shiftedFactorials (n t : ℕ) :
    (∏ j ∈ range n, (j+t+1)) * t.factorial = (n+t).factorial := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [prod_range_succ, show n+1+t = n+t+1 by omega, Nat.factorial_succ, ← ih]
    ring

theorem factorialShiftLe (n t : ℕ) : (n+t).factorial ≤ n.factorial*(n+t)^t := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [show n+(t+1) = (n+t)+1 by omega, Nat.factorial_succ, pow_succ]
    calc
      _ ≤ (n+t+1)*(n.factorial*(n+t)^t) := Nat.mul_le_mul_left _ ih
      _ ≤ (n+t+1)*(n.factorial*(n+t+1)^t) :=
        Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.le_succ _) t))
      _ = _ := by ring

theorem shiftedProductLe (n t : ℕ) :
    ∏ j ∈ range n, ((j:ℝ)+t+1) ≤ (n.factorial:ℝ)*(n+t:ℝ)^t := by
  have hn : ∏ j ∈ range n, (j+t+1) ≤ (n+t).factorial := by
    rw [← shiftedFactorials]
    exact Nat.le_mul_of_pos_right _ (Nat.factorial_pos _)
  exact_mod_cast hn.trans (factorialShiftLe n t)

theorem entropyProductLe (n t : ℕ) (hn : 3 ≤ n) (ht : n ≤ t^2) :
    ∏ j ∈ range n, (1 + (↑(j*(j-1)) : ℝ)/((n:ℝ)-2)) ≤
      ((n.factorial:ℝ)*(n+t:ℝ)^t)^2 / ((n:ℝ)-2)^n := by
  have nd : 0 < (n:ℝ)-2 := sub_pos.mpr (by exact_mod_cast (show 2 < n by omega))
  have factor (j : ℕ) : 1 + (↑(j*(j-1)) : ℝ)/((n:ℝ)-2) ≤
      ((j:ℝ)+t+1)^2 / ((n:ℝ)-2) := by
    have jj : j*(j-1) ≤ j*j := Nat.mul_le_mul_left j (Nat.sub_le _ _)
    have jj' : (↑(j*(j-1)) : ℝ) ≤ (j:ℝ)*(j:ℝ) := by exact_mod_cast jj
    have tt : (n:ℝ) ≤ (t:ℝ)^2 := by exact_mod_cast ht
    rw [le_div_iff₀ nd, add_mul, div_mul_cancel₀ _ nd.ne']
    nlinarith [mul_nonneg (Nat.cast_nonneg j : (0:ℝ) ≤ j) (Nat.cast_nonneg t : (0:ℝ) ≤ t)]
  calc
    _ ≤ ∏ j ∈ range n, (((j:ℝ)+t+1)^2 / ((n:ℝ)-2)) :=
      Finset.prod_le_prod (fun i _ => by positivity) (fun i _ => factor i)
    _ = (∏ j ∈ range n, ((j:ℝ)+t+1))^2 / ((n:ℝ)-2)^n := by
      rw [Finset.prod_div_distrib, Finset.prod_pow]; simp
    _ ≤ _ := by
      apply div_le_div_of_nonneg_right _ (pow_nonneg nd.le _)
      exact pow_le_pow_left₀ (Finset.prod_nonneg (fun j _ => by positivity)) (shiftedProductLe n t) 2

theorem shiftError (n : ℕ) (hn : 3 ≤ n) :
    2*(↑(n.sqrt+1):ℝ)*log ((n:ℝ)+(n.sqrt+1:ℕ)) / n ≤ 4*log (3*(n:ℝ)) / sqrt n := by
  have nr : (3:ℝ) ≤ n := by exact_mod_cast hn
  have pos : (0:ℝ) < n := lt_of_lt_of_le (by norm_num) nr
  have sr := sqrt_pos.mpr pos
  have hs : (n.sqrt:ℝ) ≤ sqrt n := (Real.le_sqrt (Nat.cast_nonneg _) pos.le).mpr (by exact_mod_cast Nat.sqrt_le' n)
  have h1 : (1:ℝ) ≤ sqrt n := (Real.le_sqrt (by norm_num) pos.le).mpr (by nlinarith only [nr])
  have ht : (↑(n.sqrt+1):ℝ) ≤ 2*sqrt n := by push_cast; linarith only [hs,h1]
  have hnt : (n:ℝ)+(n.sqrt+1:ℕ) ≤ 3*(n:ℝ) := by
    push_cast
    have hl : (n.sqrt:ℝ) ≤ n := by exact_mod_cast Nat.sqrt_le_self n
    linarith only [hl,nr]
  have hlog := Real.log_le_log (by positivity : 0 < (n:ℝ)+(n.sqrt+1:ℕ)) hnt
  have lpos : 0 ≤ log ((n:ℝ)+(n.sqrt+1:ℕ)) := log_nonneg (by push_cast; linarith only [nr, (Nat.cast_nonneg n.sqrt : (0:ℝ) ≤ n.sqrt)])
  have hmul : 2*(↑(n.sqrt+1):ℝ)*log ((n:ℝ)+(n.sqrt+1:ℕ)) ≤ 4*sqrt n*log (3*(n:ℝ)) := calc
    _ ≤ 2*(2*sqrt n)*log (3*(n:ℝ)) := mul_le_mul (mul_le_mul_of_nonneg_left ht (by norm_num)) hlog lpos (by positivity)
    _ = _ := by ring
  calc
    _ ≤ (4*sqrt n*log (3*(n:ℝ)))/(n:ℝ) := div_le_div_of_nonneg_right hmul pos.le
    _ = _ := by
      field_simp [pos.ne',sr.ne']
      linear_combination (log (3*(n:ℝ))) * (Real.sq_sqrt pos.le)

theorem entropyLogLe {n f : ℕ} (hn : 3 ≤ n) (pos : 0 < f)
    (h : (f:ℝ) ≤ ∏ j ∈ range n, (1+(↑(j*(j-1)):ℝ)/((n:ℝ)-2))) :
    log ((f:ℝ)/n.factorial)/n ≤ log (n.factorial:ℝ)/n-log ((n:ℝ)-2)+4*log (3*(n:ℝ))/sqrt n := by
  let t := n.sqrt+1
  have nd : 0 < (n:ℝ)-2 := sub_pos.mpr (by exact_mod_cast (show 2 < n by omega))
  have np : (0:ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have fp : (0:ℝ) < f := by exact_mod_cast pos
  have xp : (0:ℝ) < n.factorial := by positivity
  have tp : 0 < (n+t:ℝ) := by positivity
  have hl := log_le_log fp (h.trans (entropyProductLe n t hn (Nat.lt_succ_sqrt' n).le))
  rw [log_div (by positivity) (by positivity), log_pow, log_mul xp.ne' (by positivity), log_pow, log_pow] at hl
  norm_num only [Nat.cast_ofNat] at hl
  rw [log_div fp.ne' xp.ne']
  calc
    _ ≤ log (n.factorial:ℝ)/n-log ((n:ℝ)-2)+2*(t:ℝ)*log (n+t:ℝ)/n := by
      apply (div_le_iff₀ np).mpr
      field_simp [np.ne']
      ring_nf at hl ⊢
      linarith only [hl]
    _ ≤ _ := add_le_add (le_refl _) (shiftError n hn)

theorem envelopeLimit
    (stirling : Tendsto (fun n : ℕ => (log (n.factorial:ℝ)-((n:ℝ)-1)*log n) / n) atTop (𝓝 (-1))) :
    Tendsto (fun n : ℕ => log (n.factorial:ℝ)/n-log ((n:ℝ)-2)+4*log (3*(n:ℝ))/sqrt n) atTop (𝓝 (-1)) := by
  have castTop : Tendsto (fun n : ℕ => (n:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have logn : Tendsto (fun n : ℕ => log (n:ℝ)/(n:ℝ)) atTop (𝓝 0) :=
    Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp castTop
  have small : Tendsto (fun n : ℕ => (2:ℝ)/(n:ℝ)) atTop (𝓝 0) := tendsto_const_nhds.div_atTop castTop
  have recent : Tendsto (fun n : ℕ => 1-(2:ℝ)/(n:ℝ)) atTop (𝓝 1) := by
    simpa using (tendsto_const_nhds (x := (1:ℝ))).sub small
  have lg : Tendsto (fun n : ℕ => log (1-(2:ℝ)/(n:ℝ))) atTop (𝓝 0) := by simpa using recent.log one_ne_zero
  have sqrtTop : Tendsto (fun n : ℕ => sqrt (n:ℝ)) atTop atTop := Real.tendsto_sqrt_atTop.comp castTop
  have lc : Tendsto (fun n : ℕ => log 3 / sqrt (n:ℝ)) atTop (𝓝 0) := tendsto_const_nhds.div_atTop sqrtTop
  have lx : Tendsto (fun n : ℕ => log (n:ℝ) / sqrt (n:ℝ)) atTop (𝓝 0) := by
    simpa only [sqrt_eq_rpow, Function.comp_def] using (isLittleO_log_rpow_atTop (by norm_num : (0:ℝ) < 1/2)).tendsto_div_nhds_zero.comp castTop
  have comb := (((stirling.sub logn).sub lg).add ((lc.add lx).const_mul (4:ℝ)))
  simp only [sub_zero, add_zero, mul_zero] at comb
  refine comb.congr' ?_
  filter_upwards [eventually_ge_atTop 3] with n hn
  have np : (0:ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have nd : 0 < (n:ℝ)-2 := sub_pos.mpr (by exact_mod_cast (show 2 < n by omega))
  have hd : 1-(2:ℝ)/(n:ℝ) = ((n:ℝ)-2)/(n:ℝ) := by field_simp [np.ne']
  rw [hd, log_div nd.ne' np.ne', log_mul (by norm_num) np.ne']
  field_simp [np.ne', (sqrt_pos.mpr np).ne']
  ring

theorem stirlingTerm : Tendsto (fun n : ℕ => (log (n.factorial:ℝ)-((n:ℝ)-1)*log n) / n) atTop (𝓝 (-1)) := by
  have hst : Tendsto Stirling.stirlingSeq atTop (𝓝 (Real.sqrt Real.pi)) :=
    Stirling.tendsto_stirlingSeq_sqrt_pi
  have hlogst : Tendsto (fun n : ℕ => Real.log (Stirling.stirlingSeq n) / (n : ℝ)) atTop (𝓝 0) :=
    (hst.log (Real.sqrt_pos.mpr Real.pi_pos).ne').div_atTop tendsto_natCast_atTop_atTop
  have hlogn : Tendsto (fun n : ℕ => Real.log (n : ℝ) / (n : ℝ)) atTop (𝓝 0) :=
    Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp tendsto_natCast_atTop_atTop
  have hconst : Tendsto (fun n : ℕ => (Real.log 2 / 2) / (n : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have hcomb : Tendsto (fun n : ℕ =>
      -1 + Real.log (Stirling.stirlingSeq n) / (n : ℝ) +
        (Real.log 2 / 2) / (n : ℝ) + (3 / 2 : ℝ) * (Real.log (n : ℝ) / (n : ℝ)))
      atTop (𝓝 (-1)) := by
    simpa using (((tendsto_const_nhds (x := (-1 : ℝ))).add hlogst).add hconst).add
      (hlogn.const_mul (3 / 2 : ℝ))
  refine hcomb.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn
  have hfac_pos : (0 : ℝ) < (n.factorial : ℝ) := by positivity
  have hst_pos : 0 < Stirling.stirlingSeq n := by
    rw [Stirling.stirlingSeq]
    positivity
  have hfac_eq : (n.factorial : ℝ) =
      Stirling.stirlingSeq n * (Real.sqrt (2 * (n : ℝ)) * ((n : ℝ) / Real.exp 1) ^ n) := by
    rw [Stirling.stirlingSeq]
    have hden : Real.sqrt (2 * (n : ℝ)) * ((n : ℝ) / Real.exp 1) ^ n ≠ 0 := by positivity
    field_simp [hden]
  have hlog_fac : Real.log (n.factorial : ℝ) =
      Real.log (Stirling.stirlingSeq n) + (Real.log 2 + Real.log (n : ℝ)) / 2 +
        (n : ℝ) * (Real.log (n : ℝ) - 1) := by
    rw [hfac_eq, Real.log_mul hst_pos.ne' (by positivity),
      Real.log_mul (by positivity) (by positivity),
      Real.log_sqrt (by positivity), Real.log_mul (by norm_num) hn_pos.ne',
      Real.log_pow, Real.log_div hn_pos.ne' (Real.exp_pos 1).ne', Real.log_exp]
    ring
  rw [hlog_fac]
  field_simp [hn_pos.ne']
  ring

theorem oddOrders : Tendsto (fun k : ℕ => 2*k+1) atTop atTop := by
  refine tendsto_atTop.2 fun b => ?_
  filter_upwards [eventually_ge_atTop b] with k hk
  omega

theorem oddPositive (k : ℕ) : 0 < LatinSquare.z (2*k+1) := by
  rw [z, numTransversals, Fintype.card_pos_iff]
  refine ⟨⟨id, Function.injective_id, ?_⟩⟩
  intro i j hij
  simp only [Matrix.of_apply, id_eq] at hij
  have hval := congrArg Fin.val hij
  simp only [Fin.val_add] at hval
  have twoMod (a : Fin (2*k+1)) : (a.val+a.val)%(2*k+1) =
      if a.val+a.val < 2*k+1 then a.val+a.val else a.val+a.val-(2*k+1) := by
    have := a.isLt
    split_ifs with h
    · exact Nat.mod_eq_of_lt h
    · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
  rw [twoMod, twoMod] at hval
  apply Fin.ext
  split_ifs at hval <;> omega

theorem completeCount (n : ℕ) (hn : 0 < n) : LatinSquare.z n =
    Nat.card {σ : Equiv.Perm (ZMod n) // Function.Bijective fun x => x+σ x} := by
  obtain ⟨k,rfl⟩ : ∃ k, n = k+1 := ⟨n-1,by omega⟩
  unfold LatinSquare.z numTransversals
  rw [← Nat.card_eq_fintype_card]
  apply Nat.card_congr
  exact {
    toFun := fun σ => ⟨Equiv.ofBijective σ.1 (Finite.injective_iff_bijective.1 σ.2.1),
      Finite.injective_iff_bijective.1 σ.2.2⟩
    invFun := fun σ => ⟨σ.1,σ.1.injective,σ.2.injective⟩
    left_inv := fun σ => rfl
    right_inv := fun σ => by ext; rfl }

theorem sharpUpper (hfinite : ∀ n : ℕ, 3 ≤ n → (z n:ℝ) ≤
      ∏ j ∈ range n, (1+(↑(j*(j-1)):ℝ)/((n:ℝ)-2)))
    (b : ℝ) (hb : -1 < b) :
    ∀ᶠ k : ℕ in atTop, 1/(2*(k:ℝ)+1)*log ((z (2*k+1):ℝ)/(2*k+1).factorial) < b := by
  have small := ((envelopeLimit stirlingTerm).comp oddOrders).eventually (gt_mem_nhds hb)
  filter_upwards [small, eventually_ge_atTop 1] with k he hk
  let n := 2*k+1
  have hn : 3 ≤ n := by dsimp [n]; omega
  have hcast : (n:ℝ) = 2*(k:ℝ)+1 := by simp [n]
  have hu := entropyLogLe hn (oddPositive k) (hfinite n hn)
  change log (n.factorial:ℝ)/n-log ((n:ℝ)-2)+4*log (3*(n:ℝ))/sqrt n < b at he
  simpa only [hcast, one_div, div_eq_inv_mul, mul_one, n] using (hu.trans_lt he)

theorem growthFromLower
    (hfinite : ∀ n : ℕ, 3 ≤ n → (z n:ℝ) ≤ ∏ j ∈ range n, (1+(↑(j*(j-1)):ℝ)/((n:ℝ)-2)))
    (hlower : ∀ ε : ℝ, 0 < ε → ∀ᶠ k : ℕ in atTop, let n := 2*k+1
      (n.factorial:ℝ)*exp (-(1+ε)*(n:ℝ)) ≤
        (Nat.card {σ : Equiv.Perm (ZMod n) // Function.Bijective fun x => x+σ x}:ℝ)) :
    type_of% @LatinSquare.growthRateZn := by
  apply tendsto_order.mpr
  constructor
  · intro a ha
    let ε := (-1-a)/2
    have hε : 0 < ε := by dsimp [ε]; linarith
    filter_upwards [hlower ε hε] with k hk
    let n := 2*k+1
    have hn : 0 < n := by dsimp [n]; omega
    have nr : (0:ℝ) < n := by exact_mod_cast hn
    have nf : (0:ℝ) < n.factorial := by positivity
    change (n.factorial:ℝ)*exp (-(1+ε)*(n:ℝ)) ≤ _ at hk
    rw [← completeCount n hn] at hk
    have ph : exp (-(1+ε)*(n:ℝ)) ≤ (z n:ℝ)/n.factorial :=
      (le_div_iff₀ nf).2 (by rw [mul_comm]; exact hk)
    have h := log_le_log (exp_pos _) ph
    rw [log_exp] at h
    have term : a < log ((z n:ℝ)/n.factorial)/n := by
      apply (lt_div_iff₀ nr).mpr
      refine lt_of_lt_of_le ?_ h
      apply mul_lt_mul_of_pos_right _ nr
      dsimp [ε]
      linarith
    have hcast : (n:ℝ) = 2*(k:ℝ)+1 := by simp [n]
    simpa only [hcast, one_div, div_eq_inv_mul, mul_one, n] using term
  · exact fun b hb => sharpUpper hfinite b hb

theorem main : H1 → H2 → type_of% @LatinSquare.growthRateZn := by
  intro finiteMean lower
  apply growthFromLower _ lower
  intro n hn
  unfold LatinSquare.z
  exact finiteMean n hn _

end OMA.R_LatinSquare_growthRateZn_R2
