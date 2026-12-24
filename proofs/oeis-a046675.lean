import OMAStatements.S_oeis_a046675
import Mathlib

namespace A046675

open Polynomial

private theorem coeff_comp_negX (f : ℤ[X]) (n : ℕ) :
    (f.comp (-X)).coeff n = (-1 : ℤ) ^ n * f.coeff n := by
  induction f using Polynomial.induction_on' with
  | add f g hf hg => simp [add_comp, hf, hg, mul_add]
  | monomial k b =>
    rw [monomial_comp, show (-X : ℤ[X]) = C (-1) * X by simp, mul_pow, ← C_pow,
      ← mul_assoc, ← C_mul, C_mul_X_pow_eq_monomial]
    by_cases h : k = n
    · subst k
      simp [mul_comm]
    · simp [coeff_monomial, h]

private noncomputable def positiveProduct (s : Finset ℕ) : ℤ[X] :=
  ∏ p ∈ s, (1 + X ^ p)

def oddPrimes (n : ℕ) : Finset ℕ :=
  ((Finset.range (n + 1)).filter Nat.Prime).erase 2

noncomputable def q (n : ℕ) : ℤ :=
  (positiveProduct (oddPrimes n)).coeff n

private theorem coeff_positiveProduct_filter (s : Finset ℕ) (b n : ℕ) (hn : n ≤ b) :
    (positiveProduct s).coeff n =
      (positiveProduct (s.filter (· ≤ b))).coeff n := by
  induction s using Finset.induction_on generalizing n with
  | empty => simp
  | @insert p s hp ih =>
    have split (t : Finset ℕ) (hpt : p ∉ t) :
        positiveProduct (insert p t) = positiveProduct t + X ^ p * positiveProduct t := by
      simp [positiveProduct, Finset.prod_insert hpt, add_mul]
    rw [split s hp, coeff_add, coeff_X_pow_mul']
    by_cases hb : p ≤ b
    · rw [Finset.filter_insert, if_pos hb, split _ (fun h => hp (Finset.mem_filter.mp h).1),
        coeff_add, coeff_X_pow_mul', ih n hn]
      split_ifs <;> try rfl
      rw [ih (n - p) (by omega)]
    · rw [Finset.filter_insert, if_neg hb, if_neg (show ¬ p ≤ n by omega), add_zero,
        ih n hn]

theorem q_eq_cutoff (n N : ℕ) (h : n ≤ N) :
    q n = (∏ p ∈ oddPrimes N, (1 + X ^ p : ℤ[X])).coeff n := by
  have hs : (oddPrimes N).filter (· ≤ n) = oddPrimes n := by
    ext p
    simp only [oddPrimes, Finset.mem_filter, Finset.mem_erase, Finset.mem_range]
    constructor
    · rintro ⟨⟨hne, _, hp⟩, hle⟩
      exact ⟨hne, by omega, hp⟩
    · rintro ⟨hne, hlt, hp⟩
      exact ⟨⟨hne, by omega, hp⟩, by omega⟩
  simpa only [hs, q, positiveProduct] using
    (coeff_positiveProduct_filter (oddPrimes N) n n le_rfl).symm

theorem coefficient_identity (n : ℕ) (hn : 2 ≤ n) :
    (-1 : ℤ) ^ n * OMA.S_oeis_a046675.a n = q n - q (n - 2) := by
  let s := (Finset.range (n + 1)).filter Nat.Prime
  have htwo : 2 ∈ s := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), Nat.prime_two⟩
  have hfactor : ∀ p ∈ s.erase 2, ((1 - X ^ p : ℤ[X]).comp (-X)) = 1 + X ^ p := by
    intro p hp
    have hprime : p.Prime := (Finset.mem_filter.mp (Finset.mem_erase.mp hp).2).2
    have ho : Odd p := hprime.odd_of_ne_two (Finset.mem_erase.mp hp).1
    simp [sub_comp, ho.neg_pow]
  change (-1 : ℤ) ^ n * (∏ p ∈ s, (1 - X ^ p : ℤ[X])).coeff n = _
  rw [← coeff_comp_negX, ← Finset.insert_erase htwo, Finset.prod_insert (Finset.notMem_erase 2 s),
    mul_comp]
  have hprod : (∏ p ∈ s.erase 2, (1 - X ^ p : ℤ[X])).comp (-X) = positiveProduct (s.erase 2) := by
    rw [prod_comp]
    exact Finset.prod_congr rfl hfactor
  rw [hprod, sub_comp, one_comp, pow_comp, X_comp]
  norm_num [sub_mul, coeff_sub, coeff_X_pow_mul', hn]
  change _ - (positiveProduct (oddPrimes n)).coeff (n - 2) = _
  have hc := coeff_positiveProduct_filter (oddPrimes n) (n - 2) (n - 2) le_rfl
  have hs : (oddPrimes n).filter (· ≤ n - 2) = oddPrimes (n - 2) := by
    ext p
    simp only [oddPrimes, Finset.mem_filter, Finset.mem_erase, Finset.mem_range]
    constructor
    · rintro ⟨⟨hne, _, hprime⟩, hle⟩
      exact ⟨hne, by omega, hprime⟩
    · rintro ⟨hne, hlt, hprime⟩
      exact ⟨⟨hne, by omega, hprime⟩, by omega⟩
  rw [hs] at hc
  rw [hc]
  rfl

end A046675

namespace A046675

open Polynomial

theorem coeff_eq_digit_eval (f : ℕ[X]) (b : ℕ) (hb : 0 < b)
    (hfit : ∀ k, f.coeff k < b) (n : ℕ) :
    f.coeff n = (f.eval b / b ^ n) % b := by
  have he (g : ℕ[X]) : g.eval b = b * g.divX.eval b + g.coeff 0 := by
    simpa using (congrArg (Polynomial.eval b) (X_mul_divX_add g)).symm
  induction n generalizing f with
  | zero =>
    rw [pow_zero, Nat.div_one, he f, Nat.mul_add_mod, Nat.mod_eq_of_lt (hfit 0)]
  | succ n ih =>
    have hd (k : ℕ) : f.divX.coeff k < b := by rw [coeff_divX]; exact hfit _
    rw [pow_succ', ← Nat.div_div_eq_div_mul, he f, Nat.mul_add_div hb,
      Nat.div_eq_of_lt (hfit 0), add_zero, ← ih f.divX hd, coeff_divX]

theorem digit_mod (a b n N : ℕ) (hn : n ≤ N) :
    ((a % b ^ (N + 1)) / b ^ n) % b = (a / b ^ n) % b := by
  have ha := Nat.mod_add_div a (b ^ (N + 1))
  have hpow : b ^ (N + 1) = b ^ n * b * b ^ (N - n) := by
    rw [← pow_succ, ← pow_add]
    congr 1
    omega
  by_cases hb : b = 0
  · subst b
    simp_all
  conv_rhs => rw [← ha]
  have hd : (a % b ^ (N + 1) + b ^ (N + 1) * (a / b ^ (N + 1))) / b ^ n =
      (a % b ^ (N + 1)) / b ^ n + b * (b ^ (N - n) * (a / b ^ (N + 1))) := by
    conv_lhs =>
      congr
      · congr
        · skip
        · congr
          · rw [hpow]
          · skip
      · skip
    simp only [mul_assoc]
    exact Nat.add_mul_div_left _ _ (by positivity)
  rw [hd, Nat.add_mul_mod_self_left]

end A046675

open scoped BigOperators

namespace A046675

def thetaIntervalFold (f : ℕ → ℕ) (a count : ℕ) : ℕ :=
  if _h : count ≤ 1 then
    if count = 0 then 0 else f a
  else
    let half := count / 2
    thetaIntervalFold f a half + thetaIntervalFold f (a + half) (count - half)
termination_by count
decreasing_by
  · omega
  · omega

theorem thetaIntervalFold_eq_sum (f : ℕ → ℕ) (a count : ℕ) :
    thetaIntervalFold f a count = ∑ i ∈ Finset.range count, f (a + i) := by
  induction count using Nat.strong_induction_on generalizing a with
  | h count ih =>
    rw [thetaIntervalFold]
    split_ifs with _h hzero
    · simp [hzero]
    · have hone : count = 1 := by omega
      simp [hone]
    · have h1 := ih (count / 2) (by omega) a
      have h2 := ih (count - count / 2) (by omega) (a + count / 2)
      simp only [h1, h2]
      conv_rhs => rw [show count = count / 2 + (count - count / 2) by omega,
        Finset.sum_range_add]
      simp only [Nat.add_assoc]

def thetaPeriodicMask (step count : ℕ) : ℕ :=
  (2 ^ (step * count) - 1) / (2 ^ step - 1)

private theorem thetaPeriodicMask_succ {d : ℕ} (hd : 0 < d) (k : ℕ) :
    thetaPeriodicMask d (k + 1) = 2 ^ d * thetaPeriodicMask d k + 1 := by
  have hb : 2 ≤ (2 : ℕ) ^ d := Nat.one_lt_two_pow (by omega)
  simp only [thetaPeriodicMask, pow_mul, ← Nat.geomSum_eq hb, geom_sum_succ]

private theorem thetaPeriodicMask_testBit {d : ℕ} (hd : 0 < d) (k i : ℕ) :
    (thetaPeriodicMask d k).testBit i = true ↔ ∃ j < k, i = d * j := by
  induction k generalizing i with
  | zero => simp [thetaPeriodicMask]
  | succ k ih =>
    rw [thetaPeriodicMask_succ hd, Nat.testBit_two_pow_mul_add _ (Nat.one_lt_two_pow (by omega))]
    by_cases hi : i < d
    · simp only [if_pos hi, show (1 : ℕ) = 2 ^ 0 by rfl, Nat.testBit_two_pow, decide_eq_true_eq]
      constructor
      · rintro rfl
        exact ⟨0, Nat.zero_lt_succ _, by simp⟩
      · rintro ⟨j, _, hj⟩
        by_cases hj0 : j = 0
        · simp [hj, hj0]
        · have := Nat.mul_le_mul_left d (show 1 ≤ j by omega)
          simp only [mul_one] at this
          omega
    · rw [if_neg hi, ih]
      constructor
      · rintro ⟨j, hj, he⟩
        refine ⟨j + 1, by omega, ?_⟩
        rw [Nat.mul_succ]
        omega
      · rintro ⟨j, hj, he⟩
        cases j with
        | zero => simp at he; omega
        | succ j =>
          refine ⟨j, by omega, ?_⟩
          rw [Nat.mul_succ] at he
          omega

private theorem thetaCeilDiv_le_iff {a d j : ℕ} (hd : 0 < d) :
    (a + d - 1) / d ≤ j ↔ a ≤ d * j := by
  rw [← Nat.lt_succ_iff, Nat.div_lt_iff_lt_mul hd, Nat.succ_mul, Nat.mul_comm j d]
  omega

private theorem thetaDiv_bound {a d j : ℕ} (ha : 0 < a) (hd : 0 < d) :
    j < (a - 1) / d + 1 ↔ d * j < a := by
  rw [Nat.lt_succ_iff, Nat.le_div_iff_mul_le hd, Nat.mul_comm j d]
  omega

def thetaMultipleMask (a width d : ℕ) : ℕ :=
  let first := max d ((a + d - 1) / d)
  let past := (a + width - 1) / d + 1
  if first < past then
    thetaPeriodicMask d (past - first) <<< (d * first - a)
  else 0

theorem thetaMultipleMask_testBit {a width d i : ℕ} (ha : 0 < a) (hd : 0 < d) :
    (thetaMultipleMask a width d).testBit i = true ↔
      i < width ∧ d * d ≤ a + i ∧ d ∣ a + i := by
  let first := max d ((a + d - 1) / d)
  let past := (a + width - 1) / d + 1
  have hfirst (j : ℕ) : first ≤ j ↔ d ≤ j ∧ a ≤ d * j := by
    simp only [first, max_le_iff, thetaCeilDiv_le_iff hd]
  have hpast (j : ℕ) : j < past ↔ d * j < a + width := thetaDiv_bound (by omega) hd
  have hstart : a ≤ d * first := ((hfirst first).mp le_rfl).2
  change (if first < past then thetaPeriodicMask d (past - first) <<< (d * first - a) else 0).testBit i = true ↔ _
  by_cases hfp : first < past
  · rw [if_pos hfp, Nat.testBit_shiftLeft, Bool.and_eq_true, decide_eq_true_eq,
      thetaPeriodicMask_testBit hd]
    constructor
    · rintro ⟨hoff, j, hj, he⟩
      have hp : d * (first + j) = a + i := by rw [Nat.mul_add]; omega
      have hlt := (hpast (first + j)).mp (by omega)
      have hge := Nat.mul_le_mul_left d (((hfirst (first + j)).mp (by omega)).1)
      exact ⟨by omega, by omega, ⟨first + j, hp.symm⟩⟩
    · rintro ⟨hi, hsq, j, hj⟩
      have hdj : d ≤ j := by
        apply Nat.le_of_mul_le_mul_left (c := d) _ hd
        omega
      have hfj := (hfirst j).mpr ⟨hdj, by omega⟩
      have hpj := (hpast j).mpr (by omega)
      have he : d * j = d * first + d * (j - first) := by
        rw [← Nat.mul_add, Nat.add_sub_cancel' hfj]
      exact ⟨by omega, j - first, by omega, by omega⟩
  · simp only [if_neg hfp, Nat.zero_testBit, Bool.false_eq_true, false_iff]
    rintro ⟨hi, hsq, j, hj⟩
    have hdj : d ≤ j := by
      apply Nat.le_of_mul_le_mul_left (c := d) _ hd
      omega
    have hfj := (hfirst j).mpr ⟨hdj, by omega⟩
    have hpj := (hpast j).mpr (by omega)
    omega

def thetaCompositeMask (a width : ℕ) : ℕ → ℕ
  | 0 => 0
  | k + 1 => thetaCompositeMask a width k ||| thetaMultipleMask a width (k + 2)

private theorem thetaCompositeMask_testBit {a width i : ℕ} (ha : 0 < a) (k : ℕ) :
    (thetaCompositeMask a width k).testBit i = true ↔
      i < width ∧ ∃ d, 2 ≤ d ∧ d ≤ k + 1 ∧ d * d ≤ a + i ∧ d ∣ a + i := by
  induction k with
  | zero =>
    simp only [thetaCompositeMask, Nat.zero_testBit, Bool.false_eq_true, false_iff]
    rintro ⟨_, d, hd, hdk, _, _⟩
    omega
  | succ k ih =>
    rw [thetaCompositeMask, Nat.testBit_or, Bool.or_eq_true, ih,
      thetaMultipleMask_testBit ha (by omega)]
    constructor
    · rintro (⟨hi, d, hd, hdk, hsq, hdvd⟩ | ⟨hi, hsq, hdvd⟩)
      · exact ⟨hi, d, hd, by omega, hsq, hdvd⟩
      · exact ⟨hi, k + 2, by omega, by omega, hsq, hdvd⟩
    · rintro ⟨hi, d, hd, hdk, hsq, hdvd⟩
      by_cases hlast : d = k + 2
      · subst d
        exact Or.inr ⟨hi, hsq, hdvd⟩
      · exact Or.inl ⟨hi, d, hd, by omega, hsq, hdvd⟩

def thetaSieveMask (a width : ℕ) : ℕ :=
  thetaCompositeMask a width ((a + width - 1).sqrt - 1)

theorem thetaSieveMask_testBit {a width i : ℕ} (ha : 2 ≤ a) :
    (thetaSieveMask a width).testBit i = true ↔ i < width ∧ ¬(a + i).Prime := by
  rw [thetaSieveMask, thetaCompositeMask_testBit (by omega)]
  constructor
  · rintro ⟨hi, d, hd, _, hsq, hdvd⟩
    exact ⟨hi, fun hp => (Nat.prime_def_le_sqrt.mp hp).2 d hd (Nat.le_sqrt.mpr hsq) hdvd⟩
  · rintro ⟨hi, hn⟩
    have hsq := Nat.minFac_sq_le_self (n := a + i) (by omega) hn
    have hprime := Nat.minFac_prime (n := a + i) (by omega)
    have hsqrt := (Nat.le_sqrt'.mpr hsq).trans (Nat.sqrt_le_sqrt (by omega : a + i ≤ a + width - 1))
    exact ⟨hi, (a + i).minFac, hprime.two_le, by omega, by simpa [pow_two] using hsq,
      Nat.minFac_dvd _⟩

def thetaSievedFold (weight : ℕ → ℕ) (a width : ℕ) : ℕ :=
  let mask := thetaSieveMask a width
  thetaIntervalFold (fun i => if mask.testBit i then 0 else weight (a + i)) 0 width

theorem thetaSievedFold_eq_sum (weight : ℕ → ℕ) (a width : ℕ) (ha : 2 ≤ a) :
    thetaSievedFold weight a width =
      ∑ i ∈ (Finset.range width).filter (fun i => (a + i).Prime), weight (a + i) := by
  rw [thetaSievedFold, thetaIntervalFold_eq_sum, Finset.sum_filter]
  simp only [Nat.zero_add]
  apply Finset.sum_congr rfl
  intro i hi
  have hiw := Finset.mem_range.mp hi
  by_cases hp : (a + i).Prime
  · have hm : (thetaSieveMask a width).testBit i = false := by
      rw [← Bool.not_eq_true, thetaSieveMask_testBit ha]
      simp [hp]
    simp [hp, hm]
  · have hm := (thetaSieveMask_testBit ha).mpr ⟨hiw, hp⟩
    simp [hp, hm]

private theorem thetaPackedColumn_mod (s : ℕ) (hs : 2 ≤ s) (rows bits : ℕ) :
    (bits &&& thetaPeriodicMask s rows) % (2 ^ s - 1) =
      (∑ j ∈ Finset.range rows, (bits.testBit (j * s)).toNat) % (2 ^ s - 1) := by
  have hs0 : 0 < s := by omega
  have hb : 1 < (2 : ℕ) ^ s := Nat.one_lt_two_pow (by omega)
  have oneAnd (x : ℕ) : x &&& 1 = (x.testBit 0).toNat := by
    simpa using Nat.and_two_pow x 0
  induction rows generalizing bits with
  | zero => simp [thetaPeriodicMask]
  | succ rows ih =>
    have hsplit :
        bits &&& thetaPeriodicMask s (rows + 1) =
          2 ^ s * ((bits / 2 ^ s) &&& thetaPeriodicMask s rows) + (bits.testBit 0).toNat := by
      conv_lhs => rw [← Nat.div_add_mod (bits &&& thetaPeriodicMask s (rows + 1)) (2 ^ s)]
      rw [Nat.and_div_two_pow, Nat.and_mod_two_pow, thetaPeriodicMask_succ hs0,
        Nat.mul_add_div (pow_pos (by decide) _), Nat.mul_add_mod,
        Nat.div_eq_of_lt hb, Nat.mod_eq_of_lt hb, Nat.add_zero, oneAnd, Nat.testBit_mod_two_pow]
      simp [hs0]
    have hscaled (u v : ℕ) : (2 ^ s * u + v) % (2 ^ s - 1) = (u + v) % (2 ^ s - 1) := by
      conv_lhs =>
        arg 1
        arg 1
        arg 1
        rw [show (2 : ℕ) ^ s = (2 ^ s - 1) + 1 by omega]
      rw [Nat.add_mul, Nat.one_mul, Nat.add_assoc, Nat.mul_add_mod]
    rw [hsplit, hscaled, Nat.add_mod_eq_add_mod_right _ (ih _), Finset.sum_range_succ']
    simp only [Nat.testBit_div_two_pow, Nat.zero_mul, Nat.succ_mul]

def thetaPopCount (step rows bits : ℕ) : ℕ :=
  thetaIntervalFold (fun i =>
    ((bits / 2 ^ i) &&& thetaPeriodicMask step rows) % (2 ^ step - 1)) 0 step

theorem thetaSumRectangle (f : ℕ → ℕ) (step rows : ℕ) :
    (∑ i ∈ Finset.range step, ∑ j ∈ Finset.range rows, f (j * step + i)) =
      ∑ i ∈ Finset.range (rows * step), f i := by
  induction rows with
  | zero => simp
  | succ rows ih =>
    simp only [Finset.sum_range_succ, Finset.sum_add_distrib]
    rw [ih, Nat.succ_mul, Finset.sum_range_add]

theorem thetaPopCount_eq_sum (step rows bits : ℕ) (hstep : 2 ≤ step)
    (hrows : rows < 2 ^ step - 1) :
    thetaPopCount step rows bits =
      ∑ i ∈ Finset.range (rows * step), (bits.testBit i).toNat := by
  rw [thetaPopCount, thetaIntervalFold_eq_sum, ← thetaSumRectangle]
  simp only [Nat.zero_add]
  apply Finset.sum_congr rfl
  intro i _
  rw [thetaPackedColumn_mod _ hstep]
  have hsum : (∑ j ∈ Finset.range rows, ((bits / 2 ^ i).testBit (j * step)).toNat) ≤ rows := by
    calc
      _ ≤ ∑ _ ∈ Finset.range rows, (1 : ℕ) := Finset.sum_le_sum (by
        intro j _; cases (bits / 2 ^ i).testBit (j * step) <;> decide)
      _ = rows := by simp
  rw [Nat.mod_eq_of_lt (hsum.trans_lt hrows)]
  simp only [Nat.testBit_div_two_pow]

def thetaSievedCount (a width : ℕ) : ℕ :=
  width - thetaPopCount 16 ((width + 15) / 16) (thetaSieveMask a width)

theorem thetaSievedCount_eq_fold (a width : ℕ) (ha : 2 ≤ a) (hw : width ≤ 65536) :
    thetaSievedCount a width = thetaSievedFold (fun _ => 1) a width := by
  rw [thetaSievedCount, thetaPopCount_eq_sum _ _ _ (by decide) (by omega),
    thetaSievedFold, thetaIntervalFold_eq_sum]
  simp only [Nat.zero_add]
  have hsum :
      (∑ i ∈ Finset.range (((width + 15) / 16) * 16), (thetaSieveMask a width |>.testBit i).toNat) =
        ∑ i ∈ Finset.range width, (thetaSieveMask a width |>.testBit i).toNat := by
    symm
    apply Finset.sum_subset (Finset.range_mono (by omega))
    intro i _ hi
    rw [Finset.mem_range] at hi
    have hbit : (thetaSieveMask a width).testBit i = false := by
      rw [← Bool.not_eq_true, thetaSieveMask_testBit ha]
      simp [hi]
    simp [hbit]
  rw [hsum]
  have htotal :
      (∑ i ∈ Finset.range width, (if (thetaSieveMask a width |>.testBit i) then 0 else 1)) +
        (∑ i ∈ Finset.range width, (thetaSieveMask a width |>.testBit i).toNat) = width := by
    rw [← Finset.sum_add_distrib]
    calc
      _ = ∑ _ ∈ Finset.range width, (1 : ℕ) := Finset.sum_congr rfl (by
        intro i _; cases (thetaSieveMask a width).testBit i <;> decide)
      _ = width := by simp
  omega

theorem thetaSievedCount_eq_card (a b : ℕ) (ha : 0 < a) (hw : b - a ≤ 65536) :
    thetaSievedCount (a + 1) (b - a) = (Nat.primesLE b \ Nat.primesLE a).card := by
  rw [thetaSievedCount_eq_fold _ _ (by omega) hw, thetaSievedFold_eq_sum _ _ _ (by omega)]
  simp only [Finset.sum_const, nsmul_eq_mul, mul_one]
  have hmem (p : ℕ) : p ∈ Nat.primesLE b \ Nat.primesLE a ↔ a < p ∧ p ≤ b ∧ p.Prime := by
    simp only [Finset.mem_sdiff, Nat.mem_primesLE]
    constructor
    · rintro ⟨⟨hpb, hp⟩, hpa⟩
      exact ⟨not_le.mp (fun h => hpa ⟨h, hp⟩), hpb, hp⟩
    · rintro ⟨hpa, hpb, hp⟩
      exact ⟨⟨hpb, hp⟩, fun h => (not_le.mpr hpa) h.1⟩
  refine Finset.card_bij (fun i _ => a + 1 + i) ?_ ?_ ?_
  · intro i hi
    rw [Finset.mem_filter, Finset.mem_range] at hi
    exact (hmem _).mpr ⟨by omega, by omega, hi.2⟩
  · intros
    omega
  · intro p hp
    obtain ⟨hpa, hpb, hp⟩ := (hmem _).mp hp
    have he : a + 1 + (p - (a + 1)) = p := by omega
    refine ⟨p - (a + 1), ?_, he⟩
    rw [Finset.mem_filter, Finset.mem_range, he]
    exact ⟨by omega, hp⟩

end A046675

namespace A046675

open Polynomial

private theorem oddPrimes_filter (k : ℕ) :
    oddPrimes k = (Finset.range (k + 1)).filter (fun p => p.Prime ∧ p ≠ 2) := by
  ext p
  simp only [oddPrimes, Finset.mem_erase, Finset.mem_filter, Finset.mem_range]
  tauto

def packedPrefix (b N : ℕ) : ℕ → ℕ
  | 0 => 1 % b ^ (N + 1)
  | k + 1 =>
    let current := packedPrefix b N k
    if (k + 1).Prime ∧ k + 1 ≠ 2 then
      (current + b ^ (k + 1) * current) % b ^ (N + 1)
    else
      current

theorem packedPrefix_eq (b N k : ℕ) :
    packedPrefix b N k = (∏ p ∈ oddPrimes k, (1 + b ^ p)) % b ^ (N + 1) := by
  induction k with
  | zero =>
    have hzero : oddPrimes 0 = ∅ := by decide
    simp [packedPrefix, hzero]
  | succ k ih =>
    have hnot : k + 1 ∉ (Finset.range (k + 1)).filter (fun p => p.Prime ∧ p ≠ 2) :=
      fun h => (Nat.lt_irrefl _ (Finset.mem_range.mp (Finset.mem_filter.mp h).1))
    rw [packedPrefix, ih, oddPrimes_filter, oddPrimes_filter,
      Finset.range_add_one (n := k + 1), Finset.filter_insert]
    split_ifs with h
    · rw [Finset.prod_insert hnot, ← one_add_mul, Nat.mul_mod_mod]
    · rfl

end A046675

namespace A046675

def prefixGuard (w m : ℕ) : ℕ :=
  (((1 <<< ((w + 1) * m)) - 1) / (2 ^ (w + 1) - 1)) <<< w

private theorem prefixGuard_succ (w m : ℕ) :
    prefixGuard w (m + 1) = 2 ^ (w + 1) * prefixGuard w m + 2 ^ w := by
  have hb : 2 ≤ (2 : ℕ) ^ (w + 1) := Nat.one_lt_two_pow (by omega)
  simp only [prefixGuard, Nat.shiftLeft_eq, one_mul, pow_mul, ← Nat.geomSum_eq hb, geom_sum_succ]
  ring

private theorem guardDigit_div (b i x : ℕ) :
    ((x / b) / b ^ i) % b = (x / b ^ (i + 1)) % b := by
  rw [Nat.div_div_eq_div_mul, pow_succ']

private theorem guardDominates (w m a : ℕ) (ha : a < (2 ^ (w + 1)) ^ m)
    (hfit : ∀ i < m, (a / (2 ^ (w + 1)) ^ i) % 2 ^ (w + 1) < 2 ^ w) :
    a ≤ prefixGuard w m := by
  induction m generalizing a with
  | zero =>
    simp_all [prefixGuard]
  | succ m ih =>
    let b := (2 : ℕ) ^ (w + 1)
    have hb : 0 < b := Nat.two_pow_pos _
    have hq : a / b < b ^ m := (Nat.div_lt_iff_lt_mul hb).mpr (by
      simpa only [← pow_succ] using ha)
    have hfit0 : a % b < 2 ^ w := by simpa [b] using hfit 0 (by omega)
    have hqfit (i : ℕ) (hi : i < m) : ((a / b) / b ^ i) % b < 2 ^ w := by
      rw [guardDigit_div]
      exact hfit (i + 1) (by omega)
    have hqguard := ih (a / b) hq hqfit
    rw [prefixGuard_succ, ← Nat.div_add_mod a b]
    exact Nat.add_le_add (Nat.mul_le_mul_left b hqguard) (by omega)

def guardDigitsLe (w m a c : ℕ) : Bool :=
  let guard := prefixGuard w m
  decide ((c + guard - a) &&& guard = guard)

theorem guardDigitsLe_sound (w m a c : ℕ) (hcheck : guardDigitsLe w m a c = true)
    (ha : a < (2 ^ (w + 1)) ^ m) (hc : c < (2 ^ (w + 1)) ^ m)
    (hafit : ∀ i < m, (a / (2 ^ (w + 1)) ^ i) % 2 ^ (w + 1) < 2 ^ w)
    (hcfit : ∀ i < m, (c / (2 ^ (w + 1)) ^ i) % 2 ^ (w + 1) < 2 ^ w)
    (i : ℕ) (hi : i < m) : (a / (2 ^ (w + 1)) ^ i) % 2 ^ (w + 1)
      ≤ (c / (2 ^ (w + 1)) ^ i) % 2 ^ (w + 1) := by
  induction m generalizing a c i with
  | zero => omega
  | succ m ih =>
    let b := (2 : ℕ) ^ (w + 1)
    let g := (2 : ℕ) ^ w
    let a₁ := a / b
    let c₁ := c / b
    let a₀ := a % b
    let c₀ := c % b
    have hb : 0 < b := Nat.two_pow_pos _
    have hbg : b = g + g := by simp [b, g, pow_succ, mul_two]
    have hgb : g < b := by have := Nat.two_pow_pos w; omega
    have ha₁ : a₁ < b ^ m := (Nat.div_lt_iff_lt_mul hb).mpr (by
      simpa only [← pow_succ] using ha)
    have hc₁ : c₁ < b ^ m := (Nat.div_lt_iff_lt_mul hb).mpr (by
      simpa only [← pow_succ] using hc)
    have ha₀ : a₀ < g := by simpa [a₀, b, g] using hafit 0 (by omega)
    have hc₀ : c₀ < g := by simpa [c₀, b, g] using hcfit 0 (by omega)
    have ha₁fit (j : ℕ) (hj : j < m) : (a₁ / b ^ j) % b < g := by
      change ((a / b) / b ^ j) % b < g
      rw [guardDigit_div]
      exact hafit (j + 1) (by omega)
    have hc₁fit (j : ℕ) (hj : j < m) : (c₁ / b ^ j) % b < g := by
      change ((c / b) / b ^ j) % b < g
      rw [guardDigit_div]
      exact hcfit (j + 1) (by omega)
    have hhi : a₁ ≤ c₁ + prefixGuard w m :=
      (guardDominates w m a₁ ha₁ ha₁fit).trans (Nat.le_add_left _ _)
    have hlo : a₀ ≤ c₀ + g := by omega
    have hlowBound : c₀ + g - a₀ < b := by omega
    change decide ((c + prefixGuard w (m + 1) - a) &&& prefixGuard w (m + 1) =
      prefixGuard w (m + 1)) = true at hcheck
    rw [decide_eq_true_eq] at hcheck
    have he : c + prefixGuard w (m + 1) - a =
        b * (c₁ + prefixGuard w m - a₁) + (c₀ + g - a₀) := by
      rw [prefixGuard_succ]
      change c + (b * prefixGuard w m + g) - a = _
      conv_lhs => rw [← Nat.div_add_mod c b, ← Nat.div_add_mod a b]
      change (b * c₁ + c₀) + (b * prefixGuard w m + g) - (b * a₁ + a₀) = _
      have hl : (b * c₁ + c₀) + (b * prefixGuard w m + g) =
          b * (c₁ + prefixGuard w m) + (c₀ + g) := by ring
      have hhi' := Nat.mul_le_mul_left b hhi
      have hsplit : b * (c₁ + prefixGuard w m) + (c₀ + g) - (b * a₁ + a₀) =
          (b * (c₁ + prefixGuard w m) - b * a₁) + (c₀ + g - a₀) := by omega
      rw [hl, hsplit, ← Nat.mul_sub_left_distrib]
    obtain rfl | i := i
    · have ht := congrArg (fun x => x.testBit w) hcheck
      rw [Nat.testBit_and, he, prefixGuard_succ] at ht
      change ((b * (c₁ + prefixGuard w m - a₁) + (c₀ + g - a₀)).testBit w &&
        (b * prefixGuard w m + g).testBit w) = (b * prefixGuard w m + g).testBit w at ht
      have hw : w < w + 1 := by omega
      change ((2 ^ (w + 1) * (c₁ + prefixGuard w m - a₁) + (c₀ + g - a₀)).testBit w &&
        (2 ^ (w + 1) * prefixGuard w m + g).testBit w) =
        (2 ^ (w + 1) * prefixGuard w m + g).testBit w at ht
      simp only [Nat.testBit_two_pow_mul_add _ hlowBound, Nat.testBit_two_pow_mul_add _ hgb,
        if_pos hw, g, Nat.testBit_two_pow, decide_true, Bool.and_true] at ht
      have htest := Nat.ge_two_pow_of_testBit ht
      simp only [pow_zero, Nat.div_one]
      change a₀ ≤ c₀
      omega
    · have hcheck₁ : guardDigitsLe w m a₁ c₁ = true := by
        have ht := congrArg (fun x => x / b) hcheck
        rw [he, prefixGuard_succ] at ht
        change ((b * (c₁ + prefixGuard w m - a₁) + (c₀ + g - a₀)) &&&
          (b * prefixGuard w m + g)) / 2 ^ (w + 1) = (b * prefixGuard w m + g) / b at ht
        rw [Nat.and_div_two_pow] at ht
        simp only [show (2 : ℕ) ^ (w + 1) = b from rfl, Nat.mul_add_div hb,
          Nat.div_eq_of_lt hlowBound, Nat.div_eq_of_lt hgb, add_zero] at ht
        exact decide_eq_true_eq.mpr ht
      have hnext := ih a₁ c₁ hcheck₁ ha₁ hc₁ ha₁fit hc₁fit i (by omega)
      change ((a / b) / b ^ i) % b ≤ ((c / b) / b ^ i) % b at hnext
      rw [guardDigit_div, guardDigit_div] at hnext
      exact hnext

end A046675

namespace A046675

open Polynomial

def packedShiftPrefix (w N : ℕ) : ℕ → ℕ
  | 0 => 1 &&& ((1 <<< (w * (N + 1))) - 1)
  | k + 1 =>
    let current := packedShiftPrefix w N k
    if (k + 1).Prime ∧ k + 1 ≠ 2 then
      (current + (current <<< (w * (k + 1)))) &&& ((1 <<< (w * (N + 1))) - 1)
    else current

theorem packedShiftPrefix_eq (w N k : ℕ) :
    packedShiftPrefix w N k = packedPrefix (2 ^ w) N k := by
  induction k with
  | zero => rw [packedShiftPrefix, Nat.shiftLeft_eq, Nat.one_mul,
      Nat.and_two_pow_sub_one_eq_mod, pow_mul, packedPrefix]
  | succ k ih =>
    rw [packedShiftPrefix, packedPrefix, ih]
    split_ifs
    · rw [Nat.shiftLeft_eq, Nat.shiftLeft_eq, one_mul, Nat.and_two_pow_sub_one_eq_mod,
        pow_mul, pow_mul, Nat.mul_comm (packedPrefix (2 ^ w) N k)]
    · rfl

private theorem coeff_eq_digit_eval_prefix (f : ℕ[X]) (b : ℕ) (hb : 0 < b) (n : ℕ)
    (hfit : ∀ i ≤ n, f.coeff i < b) : f.coeff n = (f.eval b / b ^ n) % b := by
  have he (g : ℕ[X]) : g.eval b = b * g.divX.eval b + g.coeff 0 := by
    simpa using (congrArg (Polynomial.eval b) (X_mul_divX_add g)).symm
  induction n generalizing f with
  | zero =>
    rw [pow_zero, Nat.div_one, he f, Nat.mul_add_mod, Nat.mod_eq_of_lt (hfit 0 le_rfl)]
  | succ n ih =>
    have hd (i : ℕ) (hi : i ≤ n) : f.divX.coeff i < b := by
      rw [coeff_divX]
      exact hfit _ (by omega)
    rw [pow_succ', ← Nat.div_div_eq_div_mul, he f, Nat.mul_add_div hb,
      Nat.div_eq_of_lt (hfit 0 (Nat.zero_le _)), add_zero, ← ih f.divX hd, coeff_divX]

private theorem natCoeff_eq_packed_shift (w N k : ℕ) (hk : k ≤ N)
    (hfit : ∀ i ≤ N, (∏ p ∈ oddPrimes N, (1 + X ^ p : ℕ[X])).coeff i < 2 ^ w) :
    (∏ p ∈ oddPrimes N, (1 + X ^ p : ℕ[X])).coeff k =
      (packedShiftPrefix (w + 1) N N / (2 ^ (w + 1)) ^ k) % 2 ^ (w + 1) := by
  let P : ℕ[X] := ∏ p ∈ oddPrimes N, (1 + X ^ p)
  let b := (2 : ℕ) ^ (w + 1)
  have hp (i : ℕ) (hi : i ≤ k) : P.coeff i < b :=
    (hfit i (hi.trans hk)).trans (Nat.pow_lt_pow_right (by decide) (by omega))
  have he : P.eval b = ∏ p ∈ oddPrimes N, (1 + b ^ p) := by
    change (Polynomial.evalRingHom b) (∏ p ∈ oddPrimes N, _) = _
    simp only [map_prod, map_add, map_one, map_pow, coe_evalRingHom, eval_X]
  change P.coeff k = (packedShiftPrefix (w + 1) N N / b ^ k) % b
  rw [packedShiftPrefix_eq, packedPrefix_eq, digit_mod _ _ _ _ hk, ← he]
  exact coeff_eq_digit_eval_prefix P b (Nat.two_pow_pos _) k hp

theorem q_eq_packed_shift (w N k : ℕ) (hk : k ≤ N)
    (hfit : ∀ i ≤ N, (∏ p ∈ oddPrimes N, (1 + X ^ p : ℕ[X])).coeff i < 2 ^ w) :
    q k = ((packedShiftPrefix (w + 1) N N / (2 ^ (w + 1)) ^ k) % 2 ^ (w + 1) : ℕ) := by
  let P : ℕ[X] := ∏ p ∈ oddPrimes N, (1 + X ^ p)
  have hm : P.map (Nat.castRingHom ℤ) = ∏ p ∈ oddPrimes N, (1 + X ^ p : ℤ[X]) := by
    change (Polynomial.mapRingHom (Nat.castRingHom ℤ)) (∏ p ∈ oddPrimes N, _) = _
    simp only [map_prod, map_add, map_one, map_pow, coe_mapRingHom, map_X]
  rw [q_eq_cutoff k N hk]
  change (∏ p ∈ oddPrimes N, (1 + X ^ p : ℤ[X])).coeff k = _
  rw [← hm, coeff_map]
  exact congrArg (fun x : ℕ => (x : ℤ)) (natCoeff_eq_packed_shift w N k hk hfit)

def guardedPrefixValueCheck (w N z : ℕ) : Bool :=
  let m := N + 1 - 50
  let mask := (1 <<< ((w + 1) * m)) - 1
  guardDigitsLe w m ((z >>> ((w + 1) * 48)) &&& mask) (z >>> ((w + 1) * 50))

def guardedPrefixCheck (w N : ℕ) : Bool :=
  guardedPrefixValueCheck w N (packedShiftPrefix (w + 1) N N)

theorem guardedPrefixCheck_sound (w N : ℕ) (hcheck : guardedPrefixCheck w N = true)
    (hfit : ∀ i ≤ N, (∏ p ∈ oddPrimes N, (1 + X ^ p : ℕ[X])).coeff i < 2 ^ w) :
    ∀ n, 50 ≤ n → n ≤ N → 0 ≤ (-1 : ℤ) ^ n * OMA.S_oeis_a046675.a n := by
  intro n hn hnN
  let z := packedShiftPrefix (w + 1) N N
  let b := (2 : ℕ) ^ (w + 1)
  let m := N + 1 - 50
  have hm : 0 < m := by omega
  have hb : 0 < b := Nat.two_pow_pos _
  have hm50 : m + 50 = N + 1 := by omega
  have hcheck' : guardDigitsLe w m ((z / b ^ 48) % b ^ m) (z / b ^ 50) = true := by
    simpa only [guardedPrefixCheck, guardedPrefixValueCheck, Nat.shiftRight_eq_div_pow,
      Nat.shiftLeft_eq, one_mul, Nat.and_two_pow_sub_one_eq_mod, ← pow_mul, z, b, m] using hcheck
  have hlow : (z / b ^ 48) % b ^ m < b ^ m := Nat.mod_lt _ (pow_pos hb _)
  have hhigh : z / b ^ 50 < b ^ m := by
    refine (Nat.div_lt_iff_lt_mul (pow_pos hb _)).mpr ?_
    rw [← pow_add, hm50]
    change packedShiftPrefix (w + 1) N N < b ^ (N + 1)
    rw [packedShiftPrefix_eq, packedPrefix_eq]
    exact Nat.mod_lt _ (pow_pos hb _)
  have hlowDigit (i : ℕ) (hi : i < m) :
      (((z / b ^ 48) % b ^ m) / b ^ i) % b = (z / b ^ (i + 48)) % b := by
    have he : m = m - 1 + 1 := by omega
    conv_lhs => rw [he, digit_mod _ _ _ _ (show i ≤ m - 1 by omega),
      Nat.div_div_eq_div_mul, ← pow_add, Nat.add_comm 48 i]
  have hhighDigit (i : ℕ) : ((z / b ^ 50) / b ^ i) % b = (z / b ^ (i + 50)) % b := by
    rw [Nat.div_div_eq_div_mul, ← pow_add, Nat.add_comm 50 i]
  have hlowFit (i : ℕ) (hi : i < m) : (((z / b ^ 48) % b ^ m) / b ^ i) % b < 2 ^ w := by
    rw [hlowDigit i hi, ← natCoeff_eq_packed_shift w N (i + 48) (by omega) hfit]
    exact hfit _ (by omega)
  have hhighFit (i : ℕ) (hi : i < m) : ((z / b ^ 50) / b ^ i) % b < 2 ^ w := by
    rw [hhighDigit, ← natCoeff_eq_packed_shift w N (i + 50) (by omega) hfit]
    exact hfit _ (by omega)
  have hi : n - 50 < m := by omega
  have hle := guardDigitsLe_sound w m _ _ hcheck' hlow hhigh hlowFit hhighFit (n - 50) hi
  change (((z / b ^ 48) % b ^ m) / b ^ (n - 50)) % b ≤ ((z / b ^ 50) / b ^ (n - 50)) % b at hle
  rw [hlowDigit _ hi, hhighDigit, show n - 50 + 48 = n - 2 by omega,
    show n - 50 + 50 = n by omega] at hle
  rw [coefficient_identity n (by omega), sub_nonneg,
    q_eq_packed_shift w N n hnN hfit, q_eq_packed_shift w N (n - 2) (by omega) hfit]
  exact_mod_cast hle

end A046675

namespace A046675

def shiftSieveFold (w mask composite : ℕ) : ℕ → ℕ
  | 0 => 1 &&& mask
  | k + 1 =>
    let previous := shiftSieveFold w mask composite k
    if composite.testBit k then previous else
      (previous + (previous <<< (w * (k + 3)))) &&& mask

private theorem shiftSieveFold_eq (w N k : ℕ) (hk : k ≤ N - 2) :
    shiftSieveFold w ((1 <<< (w * (N + 1))) - 1) (thetaSieveMask 3 (N - 2)) k =
      packedShiftPrefix w N (k + 2) := by
  induction k with
  | zero => simp [shiftSieveFold, packedShiftPrefix, Nat.not_prime_one]
  | succ k ih =>
    have hm := @thetaSieveMask_testBit 3 (N - 2) k (by omega)
    rw [shiftSieveFold, ih (by omega)]
    change _ = packedShiftPrefix w N ((k + 2) + 1)
    conv_rhs => rw [packedShiftPrefix]
    have hp : k + 2 + 1 = k + 3 := by omega
    rw [hp]
    by_cases h : Nat.Prime (k + 3)
    · have hfalse : (thetaSieveMask 3 (N - 2)).testBit k = false := by
        rw [← Bool.not_eq_true, hm]
        exact fun hm => hm.2 (by simpa [Nat.add_comm] using h)
      simp [hfalse, h, show k + 3 ≠ 2 by omega]
    · have htrue : (thetaSieveMask 3 (N - 2)).testBit k = true :=
        hm.mpr ⟨by omega, by simpa [Nat.add_comm] using h⟩
      simp [htrue, h]

def shiftSievePacked (w N : ℕ) : ℕ :=
  shiftSieveFold w ((1 <<< (w * (N + 1))) - 1) (thetaSieveMask 3 (N - 2)) (N - 2)

theorem shiftSievePacked_eq (w N : ℕ) (hN : 2 ≤ N) :
    shiftSievePacked w N = packedShiftPrefix w N N := by
  rw [shiftSievePacked, shiftSieveFold_eq _ _ _ le_rfl, Nat.sub_add_cancel hN]

def shiftSieveCheck (w N : ℕ) : Bool :=
  guardedPrefixValueCheck w N (shiftSievePacked (w + 1) N)

theorem shiftSieveCheck_sound (w N : ℕ) (hN : 2 ≤ N) (hcheck : shiftSieveCheck w N = true)
    (hfit : ∀ i ≤ N,
      (∏ p ∈ oddPrimes N, (1 + Polynomial.X ^ p : Polynomial ℕ)).coeff i < 2 ^ w) :
    ∀ n, 50 ≤ n → n ≤ N → 0 ≤ (-1 : ℤ) ^ n * OMA.S_oeis_a046675.a n := by
  apply guardedPrefixCheck_sound w N _ hfit
  rwa [shiftSieveCheck, shiftSievePacked_eq _ _ hN] at hcheck

end A046675

namespace A046675.PrefixCompact

def gridPackBinary (radix : ℕ) (entry : ℕ → ℕ) : ℕ → ℕ → ℕ
  | 0, start => entry start
  | level + 1, start =>
      gridPackBinary radix entry level start +
        radix ^ (2 ^ level) * gridPackBinary radix entry level (start + 2 ^ level)

theorem gridPackBinary_eq_sum (radix : ℕ) (entry : ℕ → ℕ) (level start : ℕ) :
    gridPackBinary radix entry level start =
      ∑ i ∈ Finset.range (2 ^ level), radix ^ i * entry (start + i) := by
  induction level generalizing start with
  | zero => simp [gridPackBinary]
  | succ level ih =>
    rw [gridPackBinary, ih, ih, pow_succ, mul_two, Finset.sum_range_add, Finset.mul_sum]
    congr 1
    apply Finset.sum_congr rfl
    intro i _
    rw [pow_add, Nat.add_assoc, Nat.mul_assoc]

theorem packedHighFactors_mod (b N : ℕ) (s : Finset ℕ) (hs : ∀ p ∈ s, N / 2 < p) :
    (∏ p ∈ s, (1 + b ^ p)) % b ^ (N + 1) =
      (1 + ∑ p ∈ s, b ^ p) % b ^ (N + 1) := by
  apply (ZMod.natCast_eq_natCast_iff' _ _ _).mp
  push_cast
  let z : ZMod (b ^ (N + 1)) := b
  change (∏ p ∈ s, (1 + z ^ p)) = 1 + ∑ p ∈ s, z ^ p
  induction s using Finset.induction_on with
  | empty => simp
  | @insert p s hp ih =>
    rw [Finset.prod_insert hp, Finset.sum_insert hp, ih (fun q hq => hs q (Finset.mem_insert_of_mem hq))]
    have hcross : z ^ p * (∑ q ∈ s, z ^ q) = 0 := by
      rw [Finset.mul_sum]
      apply Finset.sum_eq_zero
      intro q hq
      rw [← pow_add]
      change ((b : ZMod (b ^ (N + 1))) ^ (p + q)) = 0
      rw [← Nat.cast_pow, ZMod.natCast_eq_zero_iff]
      have hp' := hs p (Finset.mem_insert_self p s)
      have hq' := hs q (Finset.mem_insert_of_mem hq)
      exact pow_dvd_pow b (by omega)
    linear_combination hcross

private theorem prefixOddPrime_mem {N p : ℕ} :
    p ∈ oddPrimes N ↔ p ≤ N ∧ p.Prime ∧ 2 < p := by
  simp only [oddPrimes, Finset.mem_erase, Finset.mem_filter, Finset.mem_range]
  constructor
  · rintro ⟨hne, hpN, hp⟩
    exact ⟨by omega, hp, by have := hp.two_le; omega⟩
  · rintro ⟨hpN, hp, hp2⟩
    exact ⟨by omega, by omega, hp⟩

theorem packedPrefix_split_upper (b N k : ℕ) (hhalf : N / 2 ≤ k) (hk : k ≤ N) :
    packedPrefix b N N =
      (packedPrefix b N k * (1 + ∑ p ∈ oddPrimes N \ oddPrimes k, b ^ p)) % b ^ (N + 1) := by
  have hsubset : oddPrimes k ⊆ oddPrimes N := by
    intro p hp
    rw [prefixOddPrime_mem] at hp ⊢
    exact ⟨hp.1.trans hk, hp.2⟩
  have hupper (p : ℕ) (hp : p ∈ oddPrimes N \ oddPrimes k) : N / 2 < p := by
    rw [Finset.mem_sdiff, prefixOddPrime_mem, prefixOddPrime_mem] at hp
    have hkp : k < p := lt_of_not_ge (fun hpk => hp.2 ⟨hpk, hp.1.2⟩)
    exact hhalf.trans_lt hkp
  have hlinear := packedHighFactors_mod b N (oddPrimes N \ oddPrimes k) hupper
  rw [packedPrefix_eq b N N, packedPrefix_eq b N k, ← Finset.prod_sdiff hsubset]
  rw [Nat.mul_comm, Nat.mod_mul_mod, Nat.mul_mod (∏ p ∈ oddPrimes k, (1 + b ^ p)), hlinear,
    ← Nat.mul_mod]

def prefixUpperEntry (N k composite p : ℕ) : ℕ :=
  if k < p ∧ 2 < p ∧ p ≤ N ∧ composite.testBit (p - 3) = false then 1 else 0

def prefixUpperPack (w N k level composite : ℕ) : ℕ :=
  gridPackBinary (2 ^ w) (prefixUpperEntry N k composite) level 0

theorem prefixUpperPack_eq_sum (w N k level : ℕ) (hN : N < 2 ^ level) :
    prefixUpperPack w N k level (thetaSieveMask 3 (N - 2)) =
      ∑ p ∈ oddPrimes N \ oddPrimes k, (2 ^ w) ^ p := by
  let s := oddPrimes N \ oddPrimes k
  have hs (p : ℕ) : p ∈ s ↔ k < p ∧ 2 < p ∧ p ≤ N ∧ p.Prime := by
    simp only [s, Finset.mem_sdiff, prefixOddPrime_mem]
    constructor
    · rintro ⟨⟨hN, hpr, hp2⟩, hk⟩
      exact ⟨lt_of_not_ge (fun hpk => hk ⟨hpk, hpr, hp2⟩), hp2, hN, hpr⟩
    · rintro ⟨hkp, hp2, hpN, hpr⟩
      exact ⟨⟨hpN, hpr, hp2⟩, fun hp => (not_le_of_gt hkp) hp.1⟩
  have htest (p : ℕ) (hp2 : 2 < p) (hpN : p ≤ N) :
      (thetaSieveMask 3 (N - 2)).testBit (p - 3) = false ↔ p.Prime := by
    have he : 3 + (p - 3) = p := by omega
    have hwidth : p - 3 < N - 2 := by omega
    rw [← Bool.not_eq_true, thetaSieveMask_testBit (by decide : 2 ≤ 3), he]
    simp [hwidth]
  have hentry (p : ℕ) :
      prefixUpperEntry N k (thetaSieveMask 3 (N - 2)) p = if p ∈ s then 1 else 0 := by
    have hc :
        (k < p ∧ 2 < p ∧ p ≤ N ∧ (thetaSieveMask 3 (N - 2)).testBit (p - 3) = false)
          ↔ p ∈ s := by
      rw [hs]
      constructor
      · rintro ⟨hkp, hp2, hpN, ht⟩
        exact ⟨hkp, hp2, hpN, (htest p hp2 hpN).mp ht⟩
      · rintro ⟨hkp, hp2, hpN, hpr⟩
        exact ⟨hkp, hp2, hpN, (htest p hp2 hpN).mpr hpr⟩
    unfold prefixUpperEntry
    simp only [hc]
  have hset : (Finset.range (2 ^ level)).filter (fun p => p ∈ s) = s := by
    ext p
    simp only [Finset.mem_filter, Finset.mem_range]
    exact ⟨And.right, fun hp => ⟨((hs p).mp hp).2.2.1.trans_lt hN, hp⟩⟩
  rw [prefixUpperPack, gridPackBinary_eq_sum]
  simp only [zero_add, hentry]
  calc
    _ = ∑ p ∈ Finset.range (2 ^ level), if p ∈ s then (2 ^ w) ^ p else 0 := by
      apply Finset.sum_congr rfl
      intro p _
      split_ifs <;> simp
    _ = _ := by rw [← Finset.sum_filter, hset]

def shiftSieveJoinUpper (w N k level composite low : ℕ) : ℕ :=
  (low * (1 + prefixUpperPack w N k level composite)) &&& ((1 <<< (w * (N + 1))) - 1)

theorem shiftSieveJoinUpper_eq (w N k level low : ℕ)
    (hhalf : N / 2 ≤ k) (h2 : 2 ≤ k) (hk : k ≤ N) (hN : N < 2 ^ level)
    (hlow : low =
      shiftSieveFold w ((1 <<< (w * (N + 1))) - 1) (thetaSieveMask 3 (N - 2)) (k - 2)) :
    shiftSieveJoinUpper w N k level (thetaSieveMask 3 (N - 2)) low = shiftSievePacked w N := by
  rw [shiftSieveJoinUpper, hlow, A046675.shiftSieveFold_eq _ _ _ (by omega),
    Nat.sub_add_cancel h2, packedShiftPrefix_eq, prefixUpperPack_eq_sum _ _ _ _ hN,
    Nat.shiftLeft_eq, one_mul, Nat.and_two_pow_sub_one_eq_mod, pow_mul,
    shiftSievePacked_eq _ _ (h2.trans hk), packedShiftPrefix_eq,
    packedPrefix_split_upper _ _ _ hhalf hk]

def prefixSpreadBits (w : ℕ) : ℕ → ℕ → ℕ
  | 0, word => if word.testBit 0 then 1 else 0
  | level + 1, word =>
    if word = 0 then 0
    else
      let half := 2 ^ level
      let mask := (1 <<< half) - 1
      prefixSpreadBits w level (word &&& mask) +
        (prefixSpreadBits w level (word >>> half) <<< (w * half))

private theorem prefixGridPack_congr (w level startA startB : ℕ) (a b : ℕ → ℕ)
    (h : ∀ i < 2 ^ level, a (startA + i) = b (startB + i)) :
    gridPackBinary (2 ^ w) a level startA = gridPackBinary (2 ^ w) b level startB := by
  rw [gridPackBinary_eq_sum, gridPackBinary_eq_sum]
  apply Finset.sum_congr rfl
  intro i hi
  rw [h i (Finset.mem_range.mp hi)]

theorem prefixSpreadBits_eq (w level word : ℕ) :
    prefixSpreadBits w level word =
      gridPackBinary (2 ^ w) (fun i => if word.testBit i then 1 else 0) level 0 := by
  induction level generalizing word with
  | zero => rfl
  | succ level ih =>
    rw [prefixSpreadBits]
    by_cases hword : word = 0
    · simp [hword, gridPackBinary_eq_sum]
    · simp only [if_neg hword]
      rw [ih, ih, gridPackBinary]
      have hleft : gridPackBinary (2 ^ w)
          (fun i => if (word &&& ((1 <<< (2 ^ level)) - 1)).testBit i then 1 else 0)
          level 0 = gridPackBinary (2 ^ w) (fun i => if word.testBit i then 1 else 0) level 0 := by
        apply prefixGridPack_congr
        intro i hi
        simp [Nat.shiftLeft_eq, hi]
      have hright : gridPackBinary (2 ^ w)
          (fun i => if (word >>> (2 ^ level)).testBit i then 1 else 0)
          level 0 = gridPackBinary (2 ^ w) (fun i => if word.testBit i then 1 else 0) level (2 ^ level) := by
        apply prefixGridPack_congr
        intro i _
        simp
      rw [hleft, hright, Nat.shiftLeft_eq, pow_mul, zero_add,
        Nat.mul_comm (gridPackBinary _ _ _ _)]

def prefixUpperBitWord (N k composite : ℕ) : ℕ :=
  let mask := (1 <<< (N - 2)) - 1
  ((((mask ^^^ composite) &&& mask) >>> (k - 2)) <<< (k + 1))

theorem prefixUpperBitWord_entry (N k composite p : ℕ) (h2 : 2 ≤ k) :
    (if (prefixUpperBitWord N k composite).testBit p then 1 else 0) =
      prefixUpperEntry N k composite p := by
  unfold prefixUpperBitWord prefixUpperEntry
  dsimp only
  rw [Nat.testBit_shiftLeft]
  by_cases hkp : k + 1 ≤ p
  · have he : k - 2 + (p - (k + 1)) = p - 3 := by omega
    simp only [hkp, decide_true, Bool.true_and, Nat.testBit_shiftRight, he,
      Nat.testBit_and, Nat.testBit_xor]
    rw [show (1 <<< (N - 2)) - 1 = 2 ^ (N - 2) - 1 by rw [Nat.shiftLeft_eq, one_mul]]
    by_cases hpN : p ≤ N
    · have hw : p - 3 < N - 2 := by omega
      cases hb : composite.testBit (p - 3) <;>
        simp [hw, show k < p by omega, show 2 < p by omega, hpN]
    · have hw : ¬p - 3 < N - 2 := by omega
      simp [hw, hpN]
  · simp [hkp, show ¬k < p by omega]

theorem prefixSpreadUpper_eq (w N k level composite : ℕ) (h2 : 2 ≤ k) :
    prefixSpreadBits w level (prefixUpperBitWord N k composite) =
      prefixUpperPack w N k level composite := by
  rw [prefixSpreadBits_eq, prefixUpperPack]
  apply prefixGridPack_congr
  intro i _
  exact prefixUpperBitWord_entry N k composite (0 + i) h2

end A046675.PrefixCompact

namespace A046675.PrefixCompact

open Polynomial

private theorem weightedCoefficientBound (N K L : ℕ) (S : ℝ) (hK : 0 < K)
    (hN : N ≤ K * L) (hsum : (∑ p ∈ oddPrimes N, ((K : ℝ) / (K + 1)) ^ p) ≤ S) :
    ∀ i ≤ N, ((∏ p ∈ oddPrimes N, (1 + X ^ p : ℕ[X])).coeff i : ℝ) ≤ Real.exp (S + L) := by
  intro i hi
  let P : ℕ[X] := ∏ p ∈ oddPrimes N, (1 + X ^ p)
  let r : ℝ := K / ((K : ℝ) + 1)
  let t : ℝ := ((K : ℝ) + 1) / K
  have hK' : (0 : ℝ) < K := by exact_mod_cast hK
  have hr : 0 < r := by dsimp [r]; positivity
  have hrt : r * t = 1 := by dsimp [r, t]; field_simp
  have htpos : 0 < t := by dsimp [t]; positivity
  have heval : P.eval₂ (Nat.castRingHom ℝ) r = ∏ p ∈ oddPrimes N, (1 + r ^ p) := by
    change (Polynomial.eval₂RingHom (Nat.castRingHom ℝ) r) (∏ p ∈ oddPrimes N, _) = _
    simp only [map_prod, map_add, map_one, map_pow, coe_eval₂RingHom, eval₂_X]
  have hupper : P.eval₂ (Nat.castRingHom ℝ) r ≤ Real.exp S := by
    rw [heval]
    calc
      _ ≤ ∏ p ∈ oddPrimes N, Real.exp (r ^ p) := by
        refine Finset.prod_le_prod (fun p _ => by positivity) (fun p _ => ?_)
        simpa only [add_comm] using Real.add_one_le_exp (r ^ p)
      _ = Real.exp (∑ p ∈ oddPrimes N, r ^ p) := (Real.exp_sum _ _).symm
      _ ≤ _ := Real.exp_le_exp.mpr hsum
  have hcoeff : (P.coeff i : ℝ) * r ^ i ≤ P.eval₂ (Nat.castRingHom ℝ) r := by
    by_cases hmem : i ∈ P.support
    · rw [eval₂_eq_sum, Polynomial.sum]
      exact Finset.single_le_sum (fun p _ => mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hr.le p)) hmem
    · rw [show P.coeff i = 0 by simpa [mem_support_iff] using hmem, Nat.cast_zero, zero_mul]
      rw [heval]
      exact Finset.prod_nonneg (fun p _ => by positivity)
  have ht_le : t ≤ Real.exp (1 / (K : ℝ)) := by
    convert Real.add_one_le_exp (1 / (K : ℝ)) using 1
    dsimp [t]
    field_simp
    ring
  have hiexp : (i : ℝ) / K ≤ L := by
    apply (div_le_iff₀ hK').mpr
    exact_mod_cast (show i ≤ L * K by simpa only [Nat.mul_comm L K] using hi.trans hN)
  have ht_pow : t ^ i ≤ Real.exp L := by
    calc
      t ^ i ≤ (Real.exp (1 / (K : ℝ))) ^ i := pow_le_pow_left₀ htpos.le ht_le _
      _ = Real.exp ((i : ℝ) / K) := by rw [← Real.exp_nat_mul, mul_one_div]
      _ ≤ _ := Real.exp_le_exp.mpr hiexp
  change (P.coeff i : ℝ) ≤ Real.exp (S + L)
  calc
    _ = ((P.coeff i : ℝ) * r ^ i) * t ^ i := by
      rw [mul_assoc, ← mul_pow, hrt, one_pow, mul_one]
    _ ≤ Real.exp S * Real.exp L := by
      exact mul_le_mul (hcoeff.trans hupper) ht_pow (pow_nonneg htpos.le _) (Real.exp_pos _).le
    _ = _ := (Real.exp_add _ _).symm

theorem packedCoefficientFitOdd (N K L M : ℕ) (hK : 0 < K) (hN : N ≤ K * L) (hM : 0 < M)
    (hwidth : K + 1 + 2 * L ≤ 4 * M) :
    ∀ i ≤ N, (∏ p ∈ oddPrimes N, (1 + X ^ p : ℕ[X])).coeff i < 2 ^ (3 * M) := by
  let r : ℝ := K / ((K : ℝ) + 1)
  have hr : 0 < r := by dsimp [r]; positivity
  have hr1 : r < 1 := by
    dsimp [r]
    apply (div_lt_one (by positivity)).mpr
    linarith
  let s := Finset.range (N / 2 + 1)
  have hgeom : r * (∑ j ∈ s, (r ^ 2) ^ j) ≤ ((K : ℝ) + 1) / 2 := by
    have hd : 0 < 1 - r ^ 2 := by nlinarith
    have he : (1 - r) * ((K : ℝ) + 1) = 1 := by dsimp [r]; field_simp; ring
    have hleft : (1 - r ^ 2) * (r * (∑ j ∈ s, (r ^ 2) ^ j)) =
        r * (1 - (r ^ 2) ^ (N / 2 + 1)) := by
      calc
        _ = r * ((∑ j ∈ s, (r ^ 2) ^ j) * (1 - r ^ 2)) := by ring
        _ = _ := by dsimp only [s]; rw [geom_sum_mul_neg]
    have hright : (1 - r ^ 2) * (((K : ℝ) + 1) / 2) = (1 + r) / 2 := by
      calc
        _ = (1 - r) * ((K : ℝ) + 1) * (1 + r) / 2 := by ring
        _ = _ := by rw [he, one_mul]
    apply (mul_le_mul_iff_right₀ hd).mp
    rw [hleft, hright]
    nlinarith [mul_nonneg hr.le (pow_nonneg (sq_nonneg r) (N / 2 + 1))]
  have hsum : (∑ p ∈ oddPrimes N, r ^ p) ≤ ((K : ℝ) + 1) / 2 := by
    calc
      _ ≤ ∑ p ∈ s.image (fun j => 2 * j + 1), r ^ p := by
        refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun p _ _ => pow_nonneg hr.le p)
        intro p hp
        obtain ⟨hnot, hp⟩ := Finset.mem_erase.mp hp
        obtain ⟨hprange, hpprime⟩ := Finset.mem_filter.mp hp
        have hpn := Finset.mem_range.mp hprange
        obtain ⟨j, hj⟩ := hpprime.odd_of_ne_two hnot
        exact Finset.mem_image.mpr ⟨j, Finset.mem_range.mpr (by omega), by omega⟩
      _ = r * (∑ j ∈ s, (r ^ 2) ^ j) := by
        rw [Finset.sum_image (fun j _ k _ h => by omega), Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro j _
        rw [pow_succ, pow_mul, mul_comm]
      _ ≤ _ := hgeom
  have hexp2 : Real.exp (2 : ℝ) < (2 : ℝ) ^ 3 := by
    have he : Real.exp 1 < 11 / 4 := by linarith [Real.exp_one_lt_d9]
    calc
      _ = Real.exp 1 ^ 2 := by norm_num [pow_two, ← Real.exp_add]
      _ < (11 / 4 : ℝ) ^ 2 := pow_lt_pow_left₀ he (Real.exp_pos _).le (by decide)
      _ < _ := by norm_num
  have hwidth' : ((K : ℝ) + 1) / 2 + L ≤ 2 * M := by
    have hwidthReal : (K : ℝ) + 1 + 2 * L ≤ 4 * M := by exact_mod_cast hwidth
    linarith
  intro i hi
  have hcoeff := weightedCoefficientBound N K L (((K : ℝ) + 1) / 2) hK hN hsum i hi
  have hb : ((∏ p ∈ oddPrimes N, (1 + X ^ p : ℕ[X])).coeff i : ℝ) < (2 : ℝ) ^ (3 * M) := by
    calc
      _ ≤ Real.exp (((K : ℝ) + 1) / 2 + L) := hcoeff
      _ ≤ Real.exp (2 * (M : ℝ)) := Real.exp_le_exp.mpr hwidth'
      _ = Real.exp 2 ^ M := by rw [mul_comm, Real.exp_nat_mul]
      _ < ((2 : ℝ) ^ 3) ^ M := pow_lt_pow_left₀ hexp2 (Real.exp_pos _).le hM.ne'
      _ = _ := by rw [← pow_mul]
  exact_mod_cast hb

end A046675.PrefixCompact

namespace A046675

def shiftSieveSegment (w mask composite offset initial : ℕ) : ℕ → ℕ
  | 0 => initial
  | len + 1 =>
    let p := offset + len
    let previous := shiftSieveSegment w mask composite offset initial len
    if composite.testBit p then previous else
      (previous + (previous <<< (w * (p + 3)))) &&& mask

theorem shiftSieveSegment_eq (w mask composite offset len : ℕ) :
    shiftSieveSegment w mask composite offset (shiftSieveFold w mask composite offset) len =
      shiftSieveFold w mask composite (offset + len) := by
  induction len with
  | zero => rfl
  | succ len ih =>
    rw [shiftSieveSegment, ih, Nat.add_succ]
    rfl

theorem shiftSieveSegment_cert (w mask composite offset len previous z : ℕ)
    (hprevious : previous = shiftSieveFold w mask composite offset)
    (hz : z = shiftSieveSegment w mask composite offset previous len) :
    z = shiftSieveFold w mask composite (offset + len) := by
  rw [hz, hprevious, shiftSieveSegment_eq]

end A046675

namespace A046675.PrefixCompact

private def cMultiple (a width d : ℕ) : ℕ :=
  let first := max d ((a + d - 1) / d)
  let past := (a + width - 1) / d + 1
  if first < past then
    (((1 <<< (d * (past - first))) - 1) / ((1 <<< d) - 1)) <<< (d * first - a)
  else 0

private theorem cMultiple_eq (a width d : ℕ) : cMultiple a width d = thetaMultipleMask a width d := by
  simp only [cMultiple, thetaMultipleMask, thetaPeriodicMask, Nat.shiftLeft_eq, one_mul]

private def cComposite (a width : ℕ) : ℕ → ℕ
  | 0 => 0
  | k + 1 => cComposite a width k ||| cMultiple a width (k + 2)

private theorem cComposite_eq (a width k : ℕ) : cComposite a width k = thetaCompositeMask a width k := by
  induction k with
  | zero => rfl
  | succ k ih => rw [cComposite, thetaCompositeMask, ih, cMultiple_eq]

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private noncomputable def cMask : {z : ℕ // z = cComposite 3 99998 315} := by
  refine ⟨?_, ?_⟩
  swap
  conv_rhs => reduce

private theorem cMask_eq : cMask.val = thetaSieveMask 3 (100000 - 2) := by
  have h : (3 + (100000 - 2) - 1 : ℕ).sqrt - 1 = 315 := by decide +kernel
  exact cMask.property.trans ((cComposite_eq 3 99998 315).trans
    (congrArg (thetaCompositeMask 3 99998) h.symm))

private def cLimit := (1 <<< (673 * (100000 + 1))) - 1
private abbrev CState (i : ℕ) := {z : ℕ // z = shiftSieveFold 673 cLimit cMask.val i}
private noncomputable def c0 : CState 0 := ⟨1, rfl⟩

private noncomputable def cStep {i : ℕ} (k : ℕ) (a : CState i) (z : ℕ)
    (h : z = shiftSieveSegment 673 cLimit cMask.val i a.val k) : CState (i + k) :=
  ⟨z, shiftSieveSegment_cert _ _ _ _ _ _ _ a.property h⟩

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
noncomputable def c500 := cStep 500 c0 _ (by conv_rhs => reduce)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
noncomputable def c1000 := cStep 500 c500 _ (by conv_rhs => reduce)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
noncomputable def c1500 := cStep 500 c1000 _ (by conv_rhs => reduce)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
noncomputable def c2000 := cStep 500 c1500 _ (by conv_rhs => reduce)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
noncomputable def c2500 := cStep 500 c2000 _ (by conv_rhs => reduce)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
noncomputable def c3000 := cStep 500 c2500 _ (by conv_rhs => reduce)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
noncomputable def c3500 := cStep 500 c3000 _ (by conv_rhs => reduce)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
noncomputable def c4000 := cStep 500 c3500 _ (by conv_rhs => reduce)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
noncomputable def c4500 := cStep 500 c4000 _ (by conv_rhs => reduce)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
noncomputable def c5000 := cStep 500 c4500 _ (by conv_rhs => reduce)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
noncomputable def c5500 := cStep 500 c5000 _ (by conv_rhs => reduce)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
noncomputable def c6000 := cStep 500 c5500 _ (by conv_rhs => reduce)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
noncomputable def c6500 := cStep 500 c6000 _ (by conv_rhs => reduce)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
noncomputable def c7000 := cStep 500 c6500 _ (by conv_rhs => reduce)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
noncomputable def c7500 := cStep 500 c7000 _ (by conv_rhs => reduce)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
noncomputable def c8000 := cStep 500 c7500 _ (by conv_rhs => reduce)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
noncomputable def c8500 := cStep 500 c8000 _ (by conv_rhs => reduce)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
noncomputable def c9000 := cStep 500 c8500 _ (by conv_rhs => reduce)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
noncomputable def c9500 := cStep 500 c9000 _ (by conv_rhs => reduce)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
noncomputable def c10000 := cStep 500 c9500 _ (by conv_rhs => reduce)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
noncomputable def c10500 := cStep 500 c10000 _ (by conv_rhs => reduce)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
noncomputable def c11000 := cStep 500 c10500 _ (by conv_rhs => reduce)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
noncomputable def c11500 := cStep 500 c11000 _ (by conv_rhs => reduce)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
noncomputable def c12000 := cStep 500 c11500 _ (by conv_rhs => reduce)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
noncomputable def c12500 := cStep 500 c12000 _ (by conv_rhs => reduce)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
noncomputable def c13000 := cStep 500 c12500 _ (by conv_rhs => reduce)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
noncomputable def c13500 := cStep 500 c13000 _ (by conv_rhs => reduce)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
noncomputable def c14000 := cStep 500 c13500 _ (by conv_rhs => reduce)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
noncomputable def c14500 := cStep 500 c14000 _ (by conv_rhs => reduce)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
noncomputable def c15000 := cStep 500 c14500 _ (by conv_rhs => reduce)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
noncomputable def c15500 := cStep 500 c15000 _ (by conv_rhs => reduce)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
noncomputable def c16000 := cStep 500 c15500 _ (by conv_rhs => reduce)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
noncomputable def c16500 := cStep 500 c16000 _ (by conv_rhs => reduce)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
noncomputable def c17000 := cStep 500 c16500 _ (by conv_rhs => reduce)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
noncomputable def c17500 := cStep 500 c17000 _ (by conv_rhs => reduce)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
noncomputable def c18000 := cStep 500 c17500 _ (by conv_rhs => reduce)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
noncomputable def c18500 := cStep 500 c18000 _ (by conv_rhs => reduce)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
noncomputable def c19000 := cStep 500 c18500 _ (by conv_rhs => reduce)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
noncomputable def c19500 := cStep 500 c19000 _ (by conv_rhs => reduce)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
noncomputable def c20000 := cStep 500 c19500 _ (by conv_rhs => reduce)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
noncomputable def c20500 := cStep 500 c20000 _ (by conv_rhs => reduce)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
noncomputable def c21000 := cStep 500 c20500 _ (by conv_rhs => reduce)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
noncomputable def c21500 := cStep 500 c21000 _ (by conv_rhs => reduce)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
noncomputable def c22000 := cStep 500 c21500 _ (by conv_rhs => reduce)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
noncomputable def c22500 := cStep 500 c22000 _ (by conv_rhs => reduce)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
noncomputable def c23000 := cStep 500 c22500 _ (by conv_rhs => reduce)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
noncomputable def c23500 := cStep 500 c23000 _ (by conv_rhs => reduce)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
noncomputable def c24000 := cStep 500 c23500 _ (by conv_rhs => reduce)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
noncomputable def c24500 := cStep 500 c24000 _ (by conv_rhs => reduce)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
noncomputable def c25000 := cStep 500 c24500 _ (by conv_rhs => reduce)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
noncomputable def c25500 := cStep 500 c25000 _ (by conv_rhs => reduce)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
noncomputable def c26000 := cStep 500 c25500 _ (by conv_rhs => reduce)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
noncomputable def c26500 := cStep 500 c26000 _ (by conv_rhs => reduce)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
noncomputable def c27000 := cStep 500 c26500 _ (by conv_rhs => reduce)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
noncomputable def c27500 := cStep 500 c27000 _ (by conv_rhs => reduce)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
noncomputable def c28000 := cStep 500 c27500 _ (by conv_rhs => reduce)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
noncomputable def c28500 := cStep 500 c28000 _ (by conv_rhs => reduce)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
noncomputable def c29000 := cStep 500 c28500 _ (by conv_rhs => reduce)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
noncomputable def c29500 := cStep 500 c29000 _ (by conv_rhs => reduce)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
noncomputable def c30000 := cStep 500 c29500 _ (by conv_rhs => reduce)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
noncomputable def c30500 := cStep 500 c30000 _ (by conv_rhs => reduce)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
noncomputable def c31000 := cStep 500 c30500 _ (by conv_rhs => reduce)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
noncomputable def c31500 := cStep 500 c31000 _ (by conv_rhs => reduce)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
noncomputable def c32000 := cStep 500 c31500 _ (by conv_rhs => reduce)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
noncomputable def c32500 := cStep 500 c32000 _ (by conv_rhs => reduce)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
noncomputable def c33000 := cStep 500 c32500 _ (by conv_rhs => reduce)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
noncomputable def c33500 := cStep 500 c33000 _ (by conv_rhs => reduce)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
noncomputable def c34000 := cStep 500 c33500 _ (by conv_rhs => reduce)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
noncomputable def c34500 := cStep 500 c34000 _ (by conv_rhs => reduce)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
noncomputable def c35000 := cStep 500 c34500 _ (by conv_rhs => reduce)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
noncomputable def c35500 := cStep 500 c35000 _ (by conv_rhs => reduce)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
noncomputable def c36000 := cStep 500 c35500 _ (by conv_rhs => reduce)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
noncomputable def c36500 := cStep 500 c36000 _ (by conv_rhs => reduce)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
noncomputable def c37000 := cStep 500 c36500 _ (by conv_rhs => reduce)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
noncomputable def c37500 := cStep 500 c37000 _ (by conv_rhs => reduce)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
noncomputable def c38000 := cStep 500 c37500 _ (by conv_rhs => reduce)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
noncomputable def c38500 := cStep 500 c38000 _ (by conv_rhs => reduce)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
noncomputable def c39000 := cStep 500 c38500 _ (by conv_rhs => reduce)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
noncomputable def c39500 := cStep 500 c39000 _ (by conv_rhs => reduce)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
noncomputable def c40000 := cStep 500 c39500 _ (by conv_rhs => reduce)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
noncomputable def c40500 := cStep 500 c40000 _ (by conv_rhs => reduce)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
noncomputable def c41000 := cStep 500 c40500 _ (by conv_rhs => reduce)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
noncomputable def c41500 := cStep 500 c41000 _ (by conv_rhs => reduce)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
noncomputable def c42000 := cStep 500 c41500 _ (by conv_rhs => reduce)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
noncomputable def c42500 := cStep 500 c42000 _ (by conv_rhs => reduce)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
noncomputable def c43000 := cStep 500 c42500 _ (by conv_rhs => reduce)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
noncomputable def c43500 := cStep 500 c43000 _ (by conv_rhs => reduce)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
noncomputable def c44000 := cStep 500 c43500 _ (by conv_rhs => reduce)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
noncomputable def c44500 := cStep 500 c44000 _ (by conv_rhs => reduce)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
noncomputable def c45000 := cStep 500 c44500 _ (by conv_rhs => reduce)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
noncomputable def c45500 := cStep 500 c45000 _ (by conv_rhs => reduce)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
noncomputable def c46000 := cStep 500 c45500 _ (by conv_rhs => reduce)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
noncomputable def c46500 := cStep 500 c46000 _ (by conv_rhs => reduce)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
noncomputable def c47000 := cStep 500 c46500 _ (by conv_rhs => reduce)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
noncomputable def c47500 := cStep 500 c47000 _ (by conv_rhs => reduce)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
noncomputable def c48000 := cStep 500 c47500 _ (by conv_rhs => reduce)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
noncomputable def c48500 := cStep 500 c48000 _ (by conv_rhs => reduce)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
noncomputable def c49000 := cStep 500 c48500 _ (by conv_rhs => reduce)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
noncomputable def c49500 := cStep 500 c49000 _ (by conv_rhs => reduce)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
noncomputable def c49998 := cStep 498 c49500 _ (by conv_rhs => reduce)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private noncomputable def cUpper :
    {z : ℕ // z = prefixSpreadBits 673 17 (prefixUpperBitWord 100000 50000 cMask.val)} := by
  refine ⟨?_, ?_⟩
  swap
  conv_rhs => reduce

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private noncomputable def cValue :
    {z : ℕ // z = (c49998.val * (1 + cUpper.val)) &&& cLimit} := by
  refine ⟨?_, ?_⟩
  swap
  conv_rhs => reduce

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private theorem cGuard : guardedPrefixValueCheck 672 100000 cValue.val = true := by
  decide +kernel

private theorem cJoin (low : CState 49998) :
    ((low.val * (1 + cUpper.val)) &&& cLimit) = shiftSievePacked 673 100000 := by
  have hlo : low.val = shiftSieveFold 673 cLimit (thetaSieveMask 3 (100000 - 2)) 49998 :=
    low.property.trans (congrArg (fun m => shiftSieveFold 673 cLimit m 49998) cMask_eq)
  have hhi : cUpper.val = prefixUpperPack 673 100000 50000 17 (thetaSieveMask 3 (100000 - 2)) :=
    cUpper.property.trans ((prefixSpreadUpper_eq 673 100000 50000 17 _ (by decide)).trans
      (congrArg (prefixUpperPack 673 100000 50000 17) cMask_eq))
  have hMerge := shiftSieveJoinUpper_eq 673 100000 50000 17 low.val (by decide) (by decide)
    (by decide) (by decide) hlo
  change ((low.val * (1 + prefixUpperPack 673 100000 50000 17 (thetaSieveMask 3 (100000 - 2)))) &&&
    cLimit) = shiftSievePacked 673 100000 at hMerge
  exact (congrArg (fun z => (low.val * (1 + z)) &&& cLimit) hhi).trans hMerge

theorem through_100000 :
    ∀ n, 50 ≤ n → n ≤ 100000 → 0 ≤ (-1 : ℤ) ^ n * OMA.S_oeis_a046675.a n := by
  have hpacked : cValue.val = shiftSievePacked 673 100000 :=
    cValue.property.trans (cJoin c49998)
  exact shiftSieveCheck_sound 672 100000 (by decide)
    ((congrArg (guardedPrefixValueCheck 672 100000) hpacked).symm.trans cGuard)
    (packedCoefficientFitOdd 100000 447 224 224 (by decide) (by decide) (by decide) (by decide))

end A046675.PrefixCompact

namespace A046675

theorem central_pointwise_comparison
    (A B θ ψ s v u d e : ℝ)
    (hA : 0 ≤ A) (hB : 0 ≤ B) (hc : 0 ≤ Real.cos θ)
    (hd : 0 ≤ d) (hs : -v * θ^2/2 - d ≤ s)
    (he : |ψ| ≤ e) (hu : Real.exp s ≤ Real.exp (-u * θ^2/2)) :
    A * Real.exp (-v * θ^2/2) * (1 - θ^2/2 - d) -
        A * Real.exp (-u * θ^2/2) * (e^2/2) -
        B * Real.exp (-u * θ^2/2) * (|θ| * e) ≤
      A * Real.exp s * Real.cos θ * Real.cos ψ +
        B * Real.exp s * Real.sin θ * Real.sin ψ := by
  have he0 : 0 ≤ e := (abs_nonneg _).trans he
  have hpos : 0 ≤ Real.exp s := (Real.exp_pos _).le
  have hcos := Real.one_sub_sq_div_two_le_cos (x := θ)
  have hexp : Real.exp (-v * θ^2/2) * (1-d) ≤ Real.exp s := by
    have h := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (-d))
      (Real.exp_pos (-v * θ^2/2)).le
    rw [← Real.exp_add] at h
    exact (by simpa [sub_eq_add_neg, add_comm] using h :
      Real.exp (-v * θ^2/2) * (1-d) ≤ Real.exp (-v * θ^2/2 - d)).trans
      (Real.exp_le_exp.mpr hs)
  have hmain : Real.exp (-v * θ^2/2) * (1 - θ^2/2 - d) ≤ Real.exp s * Real.cos θ := by
    calc
      _ ≤ Real.exp (-v * θ^2/2) * (Real.cos θ * (1-d)) := by
        apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
        nlinarith [mul_nonneg hd (sub_nonneg.mpr (Real.cos_le_one θ))]
      _ = (Real.exp (-v * θ^2/2) * (1-d)) * Real.cos θ := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hexp hc
  have hphase : 1 - e^2/2 ≤ Real.cos ψ := by
    have hsq := pow_le_pow_left₀ (abs_nonneg ψ) he 2
    rw [sq_abs] at hsq
    linarith [Real.one_sub_sq_div_two_le_cos (x := ψ)]
  have hphaseCost : Real.exp s * Real.cos θ * (e^2/2) ≤
      Real.exp (-u * θ^2/2) * (e^2/2) := by
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    exact (mul_le_of_le_one_right hpos (Real.cos_le_one θ)).trans hu
  have hfirst : A * Real.exp (-v * θ^2/2) * (1 - θ^2/2 - d) -
      A * Real.exp (-u * θ^2/2) * (e^2/2) ≤
        A * Real.exp s * Real.cos θ * Real.cos ψ := by
    have h := mul_le_mul_of_nonneg_left hphase (mul_nonneg (mul_nonneg hA hpos) hc)
    nlinarith [mul_le_mul_of_nonneg_left hmain hA, mul_le_mul_of_nonneg_left hphaseCost hA]
  have hsin : -(|θ| * e) ≤ Real.sin θ * Real.sin ψ := by
    have h := mul_le_mul Real.abs_sin_le_abs (Real.abs_sin_le_abs.trans he)
      (abs_nonneg (Real.sin ψ)) (abs_nonneg θ)
    rw [← abs_mul] at h
    exact (abs_le.mp h).1
  have hcost := mul_le_mul_of_nonneg_right hu (by positivity : 0 ≤ B * (|θ| * e))
  have hphaseTerm := mul_le_mul_of_nonneg_left hsin (mul_nonneg hB hpos)
  nlinarith

end A046675

namespace A046675

open MeasureTheory Set Filter
open scoped Topology

noncomputable section

def gaussianWeight (v θ : ℝ) : ℝ := Real.exp (-(v / 2) * θ ^ 2)

def gaussianMass (v : ℝ) : ℝ := Real.sqrt (2 * Real.pi / v)

private def gaussianPower (v : ℝ) (n : ℕ) (θ : ℝ) : ℝ := θ ^ n * gaussianWeight v θ

private theorem gaussianWeight_eq (v θ : ℝ) :
    gaussianWeight v θ = Real.exp (-v * θ ^ 2 / 2) := by
  unfold gaussianWeight
  congr 1
  ring

private theorem gaussianWeight_pos (v θ : ℝ) : 0 < gaussianWeight v θ :=
  Real.exp_pos _

private theorem gaussianMass_eq (v : ℝ) :
    gaussianMass v = Real.sqrt (2 * Real.pi) / Real.sqrt v := by
  unfold gaussianMass
  exact Real.sqrt_div (by positivity) _

private theorem integrable_gaussianWeight {v : ℝ} (hv : 0 < v) :
    Integrable (gaussianWeight v) :=
  integrable_exp_neg_mul_sq (by positivity : 0 < v / 2)

private theorem integrable_gaussianPower {v : ℝ} (hv : 0 < v) (n : ℕ) :
    Integrable (gaussianPower v n) := by
  change Integrable (fun θ : ℝ => θ ^ n * Real.exp (-(v / 2) * θ ^ 2))
  simpa only [Real.rpow_natCast] using
    (integrable_rpow_mul_exp_neg_mul_sq (b := v / 2) (by positivity)
      (s := (n : ℝ)) (lt_of_lt_of_le (by norm_num) (Nat.cast_nonneg n)))

private theorem hasDerivAt_gaussianWeight (v θ : ℝ) :
    HasDerivAt (gaussianWeight v) (-v * gaussianPower v 1 θ) θ := by
  unfold gaussianPower gaussianWeight
  convert (((hasDerivAt_pow 2 θ).const_mul (-(v / 2))).exp) using 1
  simp only [Nat.cast_ofNat, Nat.reduceSub, pow_one]
  ring

private theorem integral_gaussianWeight (v : ℝ) :
    (∫ θ : ℝ, gaussianWeight v θ) = gaussianMass v := by
  unfold gaussianWeight gaussianMass
  rw [integral_gaussian]
  congr 1
  rw [div_div_eq_mul_div, mul_comm]

private theorem integral_gaussianPower_step {v : ℝ} (hv : 0 < v) (n : ℕ) :
    (∫ θ : ℝ, gaussianPower v (n + 2) θ) =
      ((n : ℝ) + 1) / v * (∫ θ : ℝ, gaussianPower v n θ) := by
  let f := gaussianPower v (n + 1)
  let g : ℝ → ℝ := fun θ =>
    ((n : ℝ) + 1) * gaussianPower v n θ - v * gaussianPower v (n + 2) θ
  have hd (θ : ℝ) : HasDerivAt f (g θ) θ := by
    have hprod := (hasDerivAt_pow (n + 1) θ).mul (hasDerivAt_gaussianWeight v θ)
    have heq : ((n + 1 : ℕ) : ℝ) * θ ^ (n + 1 - 1) * gaussianWeight v θ +
        θ ^ (n + 1) * (-v * gaussianPower v 1 θ) = g θ := by
      simp only [g, gaussianPower, Nat.cast_add, Nat.cast_one, Nat.add_sub_cancel, pow_one]
      rw [show n + 2 = (n + 1) + 1 from rfl, pow_succ θ (n + 1)]
      ring
    rwa [heq] at hprod
  have h1 := (integrable_gaussianPower hv n).const_mul ((n : ℝ) + 1)
  have h2 := (integrable_gaussianPower hv (n + 2)).const_mul v
  have hi := integral_eq_zero_of_hasDerivAt_of_integrable hd (h1.sub h2)
    (integrable_gaussianPower hv (n + 1))
  change (∫ θ : ℝ, ((n : ℝ) + 1) * gaussianPower v n θ - v *
    gaussianPower v (n + 2) θ) = 0 at hi
  rw [integral_sub h1 h2, integral_const_mul, integral_const_mul] at hi
  rw [div_mul_eq_mul_div]
  apply (eq_div_iff hv.ne').2
  linear_combination -hi

private theorem integral_gaussianPower_two {v : ℝ} (hv : 0 < v) :
    (∫ θ : ℝ, gaussianPower v 2 θ) = gaussianMass v / v := by
  have he : gaussianPower v 0 = gaussianWeight v := by
    funext θ
    simp [gaussianPower]
  simpa [he, integral_gaussianWeight, div_eq_inv_mul] using
    integral_gaussianPower_step hv 0

private theorem integral_gaussianPower_four {v : ℝ} (hv : 0 < v) :
    (∫ θ : ℝ, gaussianPower v 4 θ) = 3 * gaussianMass v / v ^ 2 := by
  rw [show (4 : ℕ) = 2 + 2 by decide, integral_gaussianPower_step hv 2,
    integral_gaussianPower_two hv]
  ring

private theorem integral_gaussianPower_six {v : ℝ} (hv : 0 < v) :
    (∫ θ : ℝ, gaussianPower v 6 θ) = 15 * gaussianMass v / v ^ 3 := by
  rw [show (6 : ℕ) = 4 + 2 by decide, integral_gaussianPower_step hv 4,
    integral_gaussianPower_four hv]
  ring

private theorem integral_gaussianPower_Ioi_one {v : ℝ} (hv : 0 < v) (h : ℝ) :
    (∫ θ in Ioi h, gaussianPower v 1 θ) = gaussianWeight v h / v := by
  have hd (θ : ℝ) :
      HasDerivAt (fun x => -v⁻¹ * gaussianWeight v x) (gaussianPower v 1 θ) θ := by
    have hderiv := (hasDerivAt_gaussianWeight v θ).const_mul (-v⁻¹)
    have heq : -v⁻¹ * (-v * gaussianPower v 1 θ) = gaussianPower v 1 θ := by
      field_simp [hv.ne']
    rwa [heq] at hderiv
  have ht : Tendsto (gaussianWeight v) atTop (𝓝 0) :=
    (exp_neg_mul_sq_isLittleO_exp_neg (by positivity : 0 < v / 2)).trans_tendsto
      Real.tendsto_exp_neg_atTop_nhds_zero
  rw [integral_Ioi_of_hasDerivAt_of_tendsto' (fun x _ => hd x)
    (integrable_gaussianPower hv 1).integrableOn (by simpa using ht.const_mul (-v⁻¹))]
  ring

private theorem integral_gaussianWeight_tail {v h : ℝ} (hv : 0 < v) (hh : 0 < h) :
    (∫ θ in Ioi h, gaussianWeight v θ) ≤ gaussianWeight v h / (v * h) := by
  calc
    _ ≤ ∫ θ in Ioi h, h⁻¹ * gaussianPower v 1 θ := by
      refine setIntegral_mono_on (integrable_gaussianWeight hv).integrableOn
        ((integrable_gaussianPower hv 1).const_mul _).integrableOn measurableSet_Ioi ?_
      intro θ hθ
      have hle : h ≤ θ := hθ.le
      have hone : 1 ≤ h⁻¹ * θ := by
        rw [← div_eq_inv_mul, le_div_iff₀ hh, one_mul]
        exact hle
      simpa only [gaussianPower, pow_one, mul_assoc, one_mul] using
        mul_le_mul_of_nonneg_right hone (gaussianWeight_pos v θ).le
    _ = _ := by
      rw [integral_const_mul, integral_gaussianPower_Ioi_one hv]
      ring

theorem gaussian_integral_central_lower {v h : ℝ} (hv : 0 < v) (hh : 0 < h) :
    gaussianMass v * (1 - gaussianWeight v h / (h * Real.sqrt v)) ≤
      ∫ θ in -h..h, gaussianWeight v θ := by
  have hhh : -h ≤ h := by linarith
  rw [intervalIntegral.integral_of_le hhh]
  have hi := integrable_gaussianWeight hv
  have hsplit := integral_add_compl (s := Ioc (-h) h) measurableSet_Ioc hi
  have hleft : (∫ θ in Iic (-h), gaussianWeight v θ) =
      ∫ θ in Ioi h, gaussianWeight v θ := by
    simpa [gaussianWeight] using (integral_comp_neg_Ioi h (gaussianWeight v)).symm
  rw [compl_Ioc, setIntegral_union (Iic_disjoint_Ioi hhh) measurableSet_Ioi hi.integrableOn
    hi.integrableOn, hleft, integral_gaussianWeight] at hsplit
  have htail := integral_gaussianWeight_tail hv hh
  have hπ : 2 ≤ Real.sqrt (2 * Real.pi) := by
    rw [Real.le_sqrt (by norm_num : (0 : ℝ) ≤ 2) (by positivity)]
    linarith [Real.pi_gt_three]
  have hfac := mul_le_mul_of_nonneg_right hπ
    (div_nonneg (gaussianWeight_pos v h).le (by positivity : 0 ≤ v * h))
  have hr : gaussianMass v * (gaussianWeight v h / (h * Real.sqrt v)) =
      Real.sqrt (2 * Real.pi) * (gaussianWeight v h / (v * h)) := by
    rw [gaussianMass_eq]
    calc
      _ = Real.sqrt (2 * Real.pi) * (gaussianWeight v h / (h * Real.sqrt v ^ 2)) := by ring
      _ = _ := by rw [Real.sq_sqrt hv.le, mul_comm h v]
  rw [mul_sub, mul_one, hr]
  linarith

private theorem integral_gaussianPower_central_le {v h : ℝ} (hv : 0 < v) (hh : 0 < h)
    {n : ℕ} (hn : Even n) {c : ℝ} (hc : 0 ≤ c) :
    (∫ θ in -h..h, c * gaussianPower v n θ) ≤
      c * (∫ θ : ℝ, gaussianPower v n θ) := by
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_of_le (by linarith)]
  exact mul_le_mul_of_nonneg_left
    (setIntegral_le_integral (integrable_gaussianPower hv n)
      (ae_of_all _ fun θ => mul_nonneg (hn.pow_nonneg θ) (gaussianWeight_pos v θ).le)) hc

theorem central_integral_comparison
    (A B v u h K₃ K₄ : ℝ) (s ψ : ℝ → ℝ)
    (hA : 0 < A) (hB : 0 ≤ B) (hv : 0 < v) (hu : 0 < u)
    (hh : 0 < h) (hcut : h ≤ Real.pi / 2) (hK₃ : 0 ≤ K₃) (hK₄ : 0 ≤ K₄)
    (hscont : ContinuousOn s (Icc (-h) h)) (hψcont : ContinuousOn ψ (Icc (-h) h))
    (hs : ∀ θ ∈ Icc (-h) h, -v * θ ^ 2 / 2 - K₄ * θ ^ 4 / 24 ≤ s θ)
    (hψ : ∀ θ ∈ Icc (-h) h, |ψ θ| ≤ K₃ * |θ| ^ 3 / 6)
    (hmod : ∀ θ ∈ Icc (-h) h, Real.exp (s θ) ≤ gaussianWeight u θ) :
    A * gaussianMass v *
      (1 - gaussianWeight v h / (h * Real.sqrt v) - 1 / (2 * v) - K₄ / (8 * v ^ 2)
        - 5 * K₃ ^ 2 * Real.sqrt v / (24 * u ^ 3 * Real.sqrt u)
        - (B / A) * K₃ * Real.sqrt v / (2 * u ^ 2 * Real.sqrt u)) ≤
      ∫ θ in -h..h,
        A * Real.exp (s θ) * Real.cos θ * Real.cos (ψ θ) +
          B * Real.exp (s θ) * Real.sin θ * Real.sin (ψ θ) := by
  let f : ℝ → ℝ := fun θ =>
    A * Real.exp (s θ) * Real.cos θ * Real.cos (ψ θ) +
      B * Real.exp (s θ) * Real.sin θ * Real.sin (ψ θ)
  let main : ℝ → ℝ := fun θ => A * gaussianWeight v θ
  let err₂ : ℝ → ℝ := fun θ => (A / 2) * gaussianPower v 2 θ
  let err₄ : ℝ → ℝ := fun θ => (A * K₄ / 24) * gaussianPower v 4 θ
  let err₆ : ℝ → ℝ := fun θ => (A * K₃ ^ 2 / 72) * gaussianPower u 6 θ
  let errPhase : ℝ → ℝ := fun θ => (B * K₃ / 6) * gaussianPower u 4 θ
  have hhh : -h ≤ h := by linarith
  have hpoint (θ : ℝ) (hθ : θ ∈ Icc (-h) h) :
      main θ - err₂ θ - err₄ θ - err₆ θ - errPhase θ ≤ f θ := by
    have hc := Real.cos_nonneg_of_mem_Icc
      (show θ ∈ Icc (-(Real.pi / 2)) (Real.pi / 2) from
        ⟨(neg_le_neg hcut).trans hθ.1, hθ.2.trans hcut⟩)
    have hlower := central_pointwise_comparison A B θ (ψ θ) (s θ) v u
      (K₄ * θ ^ 4 / 24) (K₃ * |θ| ^ 3 / 6) hA.le hB hc (by positivity) (hs θ hθ)
      (hψ θ hθ) (by simpa only [gaussianWeight_eq] using hmod θ hθ)
    convert hlower using 1
    dsimp only [main, err₂, err₄, err₆, errPhase, gaussianPower]
    rw [← (show Even (6 : ℕ) by decide).pow_abs θ,
      ← (show Even (4 : ℕ) by decide).pow_abs θ]
    rw [gaussianWeight_eq v, gaussianWeight_eq u]
    ring
  have hf : IntervalIntegrable f volume (-h) h := by
    apply ContinuousOn.intervalIntegrable_of_Icc hhh
    dsimp only [f]
    fun_prop
  have hmain : IntervalIntegrable main volume (-h) h :=
    (integrable_gaussianWeight hv).intervalIntegrable.const_mul A
  have h₂ : IntervalIntegrable err₂ volume (-h) h :=
    (integrable_gaussianPower hv 2).intervalIntegrable.const_mul _
  have h₄ : IntervalIntegrable err₄ volume (-h) h :=
    (integrable_gaussianPower hv 4).intervalIntegrable.const_mul _
  have h₆ : IntervalIntegrable err₆ volume (-h) h :=
    (integrable_gaussianPower hu 6).intervalIntegrable.const_mul _
  have hPhase : IntervalIntegrable errPhase volume (-h) h :=
    (integrable_gaussianPower hu 4).intervalIntegrable.const_mul _
  have hmon := intervalIntegral.integral_mono_on hhh
    ((((hmain.sub h₂).sub h₄).sub h₆).sub hPhase) hf hpoint
  rw [intervalIntegral.integral_sub (((hmain.sub h₂).sub h₄).sub h₆) hPhase,
    intervalIntegral.integral_sub ((hmain.sub h₂).sub h₄) h₆,
    intervalIntegral.integral_sub (hmain.sub h₂) h₄,
    intervalIntegral.integral_sub hmain h₂] at hmon
  have bmain := mul_le_mul_of_nonneg_left (gaussian_integral_central_lower hv hh) hA.le
  rw [← intervalIntegral.integral_const_mul] at bmain
  have b₂ : (∫ θ in -h..h, err₂ θ) ≤ (A / 2) * (gaussianMass v / v) := by
    simpa only [integral_gaussianPower_two hv] using
      integral_gaussianPower_central_le hv hh (show Even (2 : ℕ) by decide)
        (show 0 ≤ A / 2 by positivity)
  have b₄ : (∫ θ in -h..h, err₄ θ) ≤ (A * K₄ / 24) * (3 * gaussianMass v / v ^ 2) := by
    simpa only [integral_gaussianPower_four hv] using
      integral_gaussianPower_central_le hv hh (show Even (4 : ℕ) by decide)
        (show 0 ≤ A * K₄ / 24 by positivity)
  have b₆ : (∫ θ in -h..h, err₆ θ) ≤ (A * K₃ ^ 2 / 72) * (15 * gaussianMass u / u ^ 3) := by
    simpa only [integral_gaussianPower_six hu] using
      integral_gaussianPower_central_le hu hh (show Even (6 : ℕ) by decide)
        (show 0 ≤ A * K₃ ^ 2 / 72 by positivity)
  have bPhase : (∫ θ in -h..h, errPhase θ) ≤ (B * K₃ / 6) * (3 * gaussianMass u / u ^ 2) := by
    simpa only [integral_gaussianPower_four hu] using
      integral_gaussianPower_central_le hu hh (show Even (4 : ℕ) by decide)
        (show 0 ≤ B * K₃ / 6 by positivity)
  have hnormalize :
      A * gaussianMass v *
        (1 - gaussianWeight v h / (h * Real.sqrt v) - 1 / (2 * v) - K₄ / (8 * v ^ 2)
          - 5 * K₃ ^ 2 * Real.sqrt v / (24 * u ^ 3 * Real.sqrt u)
          - (B / A) * K₃ * Real.sqrt v / (2 * u ^ 2 * Real.sqrt u)) =
      A * (gaussianMass v * (1 - gaussianWeight v h / (h * Real.sqrt v))) -
        (A / 2) * (gaussianMass v / v) - (A * K₄ / 24) * (3 * gaussianMass v / v ^ 2) -
        (A * K₃ ^ 2 / 72) * (15 * gaussianMass u / u ^ 3) -
        (B * K₃ / 6) * (3 * gaussianMass u / u ^ 2) := by
    rw [gaussianMass_eq v, gaussianMass_eq u]
    field_simp [hA.ne', hv.ne', hu.ne', hh.ne', (Real.sqrt_pos.2 hv).ne',
      (Real.sqrt_pos.2 hu).ne']
    ring
  rw [hnormalize]
  change _ ≤ ∫ θ in -h..h, f θ
  change _ ≤ ∫ θ in -h..h, main θ at bmain
  linarith only [hmon, bmain, b₂, b₄, b₆, bPhase]

theorem central_integral_comparison_uniform
    (A B v vLower vUpper uLower h K₃ K₄ R : ℝ) (s ψ : ℝ → ℝ)
    (hA : 0 < A) (hB : 0 ≤ B) (hvLower : 0 < vLower) (huLower : 0 < uLower)
    (hvMin : vLower ≤ v) (hvMax : v ≤ vUpper) (hRatio : B / A ≤ R)
    (hh : 0 < h) (hcut : h ≤ Real.pi / 2) (hK₃ : 0 ≤ K₃) (hK₄ : 0 ≤ K₄)
    (hscont : ContinuousOn s (Icc (-h) h)) (hψcont : ContinuousOn ψ (Icc (-h) h))
    (hs : ∀ θ ∈ Icc (-h) h, -v * θ ^ 2 / 2 - K₄ * θ ^ 4 / 24 ≤ s θ)
    (hψ : ∀ θ ∈ Icc (-h) h, |ψ θ| ≤ K₃ * |θ| ^ 3 / 6)
    (hmod : ∀ θ ∈ Icc (-h) h, Real.exp (s θ) ≤ gaussianWeight uLower θ) :
    A * gaussianMass v *
      (1 - gaussianWeight vLower h / (h * Real.sqrt vLower) - 1 / (2 * vLower)
        - K₄ / (8 * vLower ^ 2)
        - 5 * K₃ ^ 2 * Real.sqrt vUpper / (24 * uLower ^ 3 * Real.sqrt uLower)
        - R * K₃ * Real.sqrt vUpper / (2 * uLower ^ 2 * Real.sqrt uLower)) ≤
      ∫ θ in -h..h,
        A * Real.exp (s θ) * Real.cos θ * Real.cos (ψ θ) +
          B * Real.exp (s θ) * Real.sin θ * Real.sin (ψ θ) := by
  have hv := hvLower.trans_le hvMin
  have hweight : gaussianWeight v h ≤ gaussianWeight vLower h := by
    unfold gaussianWeight
    apply Real.exp_le_exp.mpr
    nlinarith [mul_nonneg (sub_nonneg.mpr hvMin) (sq_nonneg h)]
  have hweightNonneg := (gaussianWeight_pos vLower h).le
  have hR := (div_nonneg hB hA.le).trans hRatio
  have hmass : 0 ≤ A * gaussianMass v := by
    unfold gaussianMass
    positivity
  refine le_trans ?_ (central_integral_comparison A B v uLower h K₃ K₄ s ψ
    hA hB hv huLower hh hcut hK₃ hK₄ hscont hψcont hs hψ hmod)
  apply mul_le_mul_of_nonneg_left _ hmass
  gcongr <;> positivity

end

end A046675

namespace A046675

open Real

private theorem sqrt_scaled_lower (c Y r : ℝ) (hc : 0 ≤ c) (hc' : c ≤ 1)
    (hY : 0 ≤ Y) (hr : 0 ≤ r) :
    c * Y * sqrt r ≤ sqrt (c * Y^2 * r) := by
  apply (sq_le_sq₀ (by positivity) (sqrt_nonneg _)).mp
  rw [sq_sqrt (by positivity), mul_pow, mul_pow, sq_sqrt hr]
  calc
    _ ≤ (c * Y^2) * r := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (by simpa [pow_two] using mul_le_of_le_one_right hc hc')
        (sq_nonneg Y)) hr
    _ = _ := rfl

private theorem sqrt_scaled_upper (Y r : ℝ) (hY : 0 ≤ Y) (hr : 0 ≤ r) :
    sqrt (5 * Y^2 * r) ≤ (9/4) * Y * sqrt r := by
  apply (sq_le_sq₀ (sqrt_nonneg _) (by positivity)).mp
  rw [sq_sqrt (by positivity), mul_pow, mul_pow, sq_sqrt hr]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by norm_num) (sq_nonneg Y)) hr

theorem central_scaled_error (c u Y r : ℝ) (hc : 33/100 ≤ c) (hc' : c ≤ 1)
    (hu : 0 < u) (hu' : u ≤ 1) (hY : 30 ≤ Y) (hr : 2500 ≤ r) :
    let h : ℝ := 1 / (3*Y)
    let vL := c * Y^2 * r
    let vU := 5 * Y^2 * r
    let uL := u * Y^2 * r
    let K₃ := 20 * Y^3 * r
    let K₄ := 98 * Y^4 * r
    gaussianWeight vL h / (h * sqrt vL) + 1 / (2 * vL)
      + K₄ / (8 * vL^2)
      + 5 * K₃^2 * sqrt vU / (24 * uL^3 * sqrt uL)
      + (2*Y) * K₃ * sqrt vU / (2 * uL^2 * sqrt uL) ≤
      1 / 40 + (1 + 98/(8*c^2) + 4500/(24*u^4) + 45/u^3)/r := by
  intro h vL vU uL K₃ K₄
  have hc0 : 0 < c := by linarith
  have hY0 : 0 < Y := by linarith
  have hr0 : 0 < r := by linarith
  have hvL : 0 < vL := by dsimp [vL]; positivity
  have huL : 0 < uL := by dsimp [uL]; positivity
  have hh : 0 < h := by dsimp [h]; positivity
  have hsL : c * Y * sqrt r ≤ sqrt vL := sqrt_scaled_lower c Y r hc0.le hc' hY0.le hr0.le
  have hsU : u * Y * sqrt r ≤ sqrt uL := sqrt_scaled_lower u Y r hu.le hu' hY0.le hr0.le
  have hsV : sqrt vU ≤ (9/4) * Y * sqrt r := sqrt_scaled_upper Y r hY0.le hr0.le
  have hsR : 50 ≤ sqrt r := (Real.le_sqrt (by norm_num) hr0.le).mpr (by norm_num; exact hr)
  have htailDen : 1 ≤ h * sqrt vL := by
    calc
      _ ≤ c * sqrt r / 3 := by nlinarith [mul_le_mul hc hsR (by norm_num) hc0.le]
      _ = h * (c * Y * sqrt r) := by dsimp [h]; field_simp <;> ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hsL hh.le
  have htailExp : 39 ≤ vL * h^2 / 2 := by
    have he : vL * h^2 / 2 = c*r/18 := by dsimp [vL,h]; field_simp; ring
    rw [he]
    nlinarith [mul_le_mul hc hr (by norm_num) hc0.le]
  have htail : gaussianWeight vL h / (h * sqrt vL) ≤ 1/40 := by
    unfold gaussianWeight
    have he : Real.exp (-vL * h^2 / 2) ≤ (1/40 : ℝ) := by
      rw [show -vL * h^2 / 2 = -(vL * h^2 / 2) by ring, Real.exp_neg]
      apply (inv_le_iff_one_le_mul₀ (Real.exp_pos _)).mpr
      linarith [Real.add_one_le_exp (vL * h^2 / 2)]
    rw [show -(vL / 2) * h^2 = -vL * h^2 / 2 by ring]
    exact (div_le_self (Real.exp_pos _).le htailDen).trans he
  have h₁ : 1 / (2*vL) ≤ 1/r := by
    apply (div_le_div_iff₀ (by positivity) hr0).mpr
    simp only [one_mul]
    have hYsq := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 30) hY 2
    have hcY : 1 ≤ 2*c*Y^2 := by
      nlinarith [mul_le_mul hc hYsq (by norm_num) hc0.le]
    dsimp [vL]
    nlinarith [mul_le_mul_of_nonneg_right hcY hr0.le]
  have h₂ : K₄ / (8*vL^2) = (98/(8*c^2))/r := by
    dsimp [K₄,vL]
    field_simp
    <;> ring
  have h₃ : 5*K₃^2*sqrt vU/(24*uL^3*sqrt uL) ≤ (4500/(24*u^4))/r := by
    calc
      _ ≤ 5*K₃^2*((9/4)*Y*sqrt r)/(24*uL^3*(u*Y*sqrt r)) := by
        gcongr
      _ = _ := by
        dsimp [K₃,uL]
        field_simp
        <;> ring
  have h₄ : (2*Y)*K₃*sqrt vU/(2*uL^2*sqrt uL) ≤ (45/u^3)/r := by
    calc
      _ ≤ (2*Y)*K₃*((9/4)*Y*sqrt r)/(2*uL^2*(u*Y*sqrt r)) := by
        gcongr
      _ = _ := by
        dsimp [K₃,uL]
        field_simp
        <;> ring
  rw [h₂]
  have he : (1 + 98/(8*c^2) + 4500/(24*u^4) + 45/u^3)/r =
      1/r + (98/(8*c^2))/r + (4500/(24*u^4))/r + (45/u^3)/r := by ring
  rw [he]
  linarith

end A046675

namespace A046675

open Complex
noncomputable section

def bernoulliLog₁ (c w : ℂ) : ℂ := c * w / (1 + w)
def bernoulliLog₂ (c w : ℂ) : ℂ := c^2 * w / (1 + w)^2
def bernoulliLog₃ (c w : ℂ) : ℂ := c^3 * w * (1 - w) / (1 + w)^3
def bernoulliLog₄ (c w : ℂ) : ℂ := c^4 * w * (1 - 4*w + w^2) / (1 + w)^4

theorem bernoulliLog_hasDerivAt (w : ℂ → ℂ) (x c : ℂ)
    (hw : HasDerivAt w (c * w x) x) (hx : 1 + w x ∈ slitPlane) :
    HasDerivAt (fun y => log (1 + w y)) (bernoulliLog₁ c (w x)) x ∧
      HasDerivAt (fun y => bernoulliLog₁ c (w y)) (bernoulliLog₂ c (w x)) x ∧
      HasDerivAt (fun y => bernoulliLog₂ c (w y)) (bernoulliLog₃ c (w x)) x ∧
      HasDerivAt (fun y => bernoulliLog₃ c (w y)) (bernoulliLog₄ c (w x)) x := by
  have hden := hw.const_add 1
  have hn : 1 + w x ≠ 0 := slitPlane_ne_zero hx
  constructor
  · convert (hasDerivAt_log hx).comp x hden using 1
    all_goals first | rfl | simp [bernoulliLog₁, div_eq_mul_inv, mul_comm]
  constructor
  · unfold bernoulliLog₁ bernoulliLog₂
    convert (hw.const_mul c).div hden hn using 1
    all_goals first | rfl | (field_simp [hn] <;> ring)
  constructor
  · unfold bernoulliLog₂ bernoulliLog₃
    convert (hw.const_mul (c^2)).div (hden.pow 2) (pow_ne_zero _ hn) using 1
    all_goals first | rfl | (simp only [Pi.pow_apply]; field_simp [hn] <;> ring)
  · unfold bernoulliLog₃ bernoulliLog₄
    convert ((hw.const_mul (c^3)).mul (hw.const_sub 1)).div (hden.pow 3) (pow_ne_zero _ hn) using 1
    all_goals first | rfl | (simp only [Pi.pow_apply, Pi.mul_apply] <;> field_simp [hn] <;> ring)

def tiltedTerm (q p : ℝ) (z : ℂ) : ℂ :=
  q * exp (I * p * z)

theorem tiltedTerm_hasDerivAt (q p : ℝ) (z : ℂ) :
    HasDerivAt (tiltedTerm q p) ((I * p) * tiltedTerm q p z) z := by
  unfold tiltedTerm
  convert (((hasDerivAt_id z).const_mul (I * (p : ℂ))).cexp).const_mul (q : ℂ) using 1
  all_goals first | rfl | (simp only [id_eq]; ring)

theorem tiltedTerm_norm (q p x : ℝ) (hq : 0 ≤ q) :
    ‖tiltedTerm q p x‖ = q := by
  simp [tiltedTerm, Real.norm_eq_abs, abs_of_nonneg hq, norm_exp, mul_re,
    mul_im, ofReal_re, ofReal_im]

theorem tiltedTerm_slitPlane (q p x : ℝ) (hq : 0 ≤ q) (hq' : q < 1) :
    1 + tiltedTerm q p x ∈ slitPlane := by
  apply mem_slitPlane_iff.mpr
  left
  have h := abs_re_le_norm (tiltedTerm q p x)
  rw [tiltedTerm_norm q p x hq] at h
  simp only [add_re, one_re]
  linarith [(abs_le.mp h).1]

end
end A046675

namespace A046675

open Complex Set

noncomputable section

def centeredTiltedLog {ι : Type*} (parts : Finset ι) (q p : ι → ℝ) (μ θ : ℝ) : ℂ :=
  (∑ i ∈ parts, (log (1 + tiltedTerm (q i) (p i) (θ : ℂ)) - log (1 + (q i : ℂ)))) -
    (I * (μ : ℂ)) * (θ : ℂ)

def tiltedMean {ι : Type*} (parts : Finset ι) (q p : ι → ℝ) : ℝ :=
  ∑ i ∈ parts, p i * q i / (1 + q i)

def tiltedVariance {ι : Type*} (parts : Finset ι) (q p : ι → ℝ) : ℝ :=
  ∑ i ∈ parts, (p i) ^ 2 * q i / (1 + q i) ^ 2

private theorem contDiff_tiltedLog (q p : ℝ) (hq : 0 ≤ q) (hq' : q < 1) :
    ContDiff ℝ ⊤ (fun θ : ℝ => log (1 + tiltedTerm q p (θ : ℂ))) := by
  have harg : ContDiff ℂ ⊤ (fun z : ℂ => 1 + tiltedTerm q p z) := by
    unfold tiltedTerm
    fun_prop
  have hreal : ContDiff ℝ ⊤ (fun θ : ℝ => 1 + tiltedTerm q p (θ : ℂ)) :=
    (harg.restrict_scalars ℝ).comp ofRealCLM.contDiff
  apply contDiff_iff_contDiffAt.mpr
  intro θ
  have hlog : ContDiffAt ℝ ⊤ log (1 + tiltedTerm q p (θ : ℂ)) :=
    (Complex.contDiffAt_log (tiltedTerm_slitPlane q p θ hq hq')).restrict_scalars ℝ
  exact hlog.comp θ hreal.contDiffAt

theorem contDiff_centeredTiltedLog {ι : Type*} (parts : Finset ι) (q p : ι → ℝ) (μ : ℝ)
    (hq : ∀ i ∈ parts, 0 ≤ q i) (hq' : ∀ i ∈ parts, q i < 1) :
    ContDiff ℝ ⊤ (centeredTiltedLog parts q p μ) := by
  have hlinear : ContDiff ℝ ⊤ (fun θ : ℝ => (I * (μ : ℂ)) * (θ : ℂ)) :=
    contDiff_const.mul ofRealCLM.contDiff
  unfold centeredTiltedLog
  exact (ContDiff.sum (fun i hi =>
    (contDiff_tiltedLog (q i) (p i) (hq i hi) (hq' i hi)).sub contDiff_const)).sub hlinear

private theorem hasDerivAt_tiltedLog_real (q p θ : ℝ) (hq : 0 ≤ q) (hq' : q < 1) :
    HasDerivAt (fun x : ℝ => log (1 + tiltedTerm q p (x : ℂ)))
      (bernoulliLog₁ (I * (p : ℂ)) (tiltedTerm q p (θ : ℂ))) θ ∧
    HasDerivAt (fun x : ℝ => bernoulliLog₁ (I * (p : ℂ)) (tiltedTerm q p (x : ℂ)))
      (bernoulliLog₂ (I * (p : ℂ)) (tiltedTerm q p (θ : ℂ))) θ ∧
    HasDerivAt (fun x : ℝ => bernoulliLog₂ (I * (p : ℂ)) (tiltedTerm q p (x : ℂ)))
      (bernoulliLog₃ (I * (p : ℂ)) (tiltedTerm q p (θ : ℂ))) θ ∧
    HasDerivAt (fun x : ℝ => bernoulliLog₃ (I * (p : ℂ)) (tiltedTerm q p (x : ℂ)))
      (bernoulliLog₄ (I * (p : ℂ)) (tiltedTerm q p (θ : ℂ))) θ := by
  obtain ⟨h₁, h₂, h₃, h₄⟩ := bernoulliLog_hasDerivAt (tiltedTerm q p) (θ : ℂ)
    (I * (p : ℂ)) (tiltedTerm_hasDerivAt q p (θ : ℂ)) (tiltedTerm_slitPlane q p θ hq hq')
  exact ⟨h₁.comp_ofReal, h₂.comp_ofReal, h₃.comp_ofReal, h₄.comp_ofReal⟩

theorem iteratedDeriv_centeredTiltedLog {ι : Type*} (parts : Finset ι) (q p : ι → ℝ) (μ θ : ℝ)
    (hq : ∀ i ∈ parts, 0 ≤ q i) (hq' : ∀ i ∈ parts, q i < 1) :
    iteratedDeriv 1 (centeredTiltedLog parts q p μ) θ =
      (∑ i ∈ parts, bernoulliLog₁ (I * (p i : ℂ)) (tiltedTerm (q i) (p i) (θ : ℂ))) -
        I * (μ : ℂ) ∧
    iteratedDeriv 2 (centeredTiltedLog parts q p μ) θ =
      (∑ i ∈ parts, bernoulliLog₂ (I * (p i : ℂ)) (tiltedTerm (q i) (p i) (θ : ℂ))) ∧
    iteratedDeriv 3 (centeredTiltedLog parts q p μ) θ =
      (∑ i ∈ parts, bernoulliLog₃ (I * (p i : ℂ)) (tiltedTerm (q i) (p i) (θ : ℂ))) ∧
    iteratedDeriv 4 (centeredTiltedLog parts q p μ) θ =
      (∑ i ∈ parts, bernoulliLog₄ (I * (p i : ℂ)) (tiltedTerm (q i) (p i) (θ : ℂ))) := by
  let d₁ : ℝ → ℂ := fun x =>
    (∑ i ∈ parts, bernoulliLog₁ (I * (p i : ℂ)) (tiltedTerm (q i) (p i) (x : ℂ))) - I * (μ : ℂ)
  let d₂ : ℝ → ℂ := fun x =>
    ∑ i ∈ parts, bernoulliLog₂ (I * (p i : ℂ)) (tiltedTerm (q i) (p i) (x : ℂ))
  let d₃ : ℝ → ℂ := fun x =>
    ∑ i ∈ parts, bernoulliLog₃ (I * (p i : ℂ)) (tiltedTerm (q i) (p i) (x : ℂ))
  let d₄ : ℝ → ℂ := fun x =>
    ∑ i ∈ parts, bernoulliLog₄ (I * (p i : ℂ)) (tiltedTerm (q i) (p i) (x : ℂ))
  have hterm (i : ι) (hi : i ∈ parts) (x : ℝ) :=
    hasDerivAt_tiltedLog_real (q i) (p i) x (hq i hi) (hq' i hi)
  have h₀ (x : ℝ) : HasDerivAt (centeredTiltedLog parts q p μ) (d₁ x) x := by
    have hsum := HasDerivAt.fun_sum (fun i hi => (hterm i hi x).1.sub_const (log (1 + (q i : ℂ))))
    unfold centeredTiltedLog
    simpa only [d₁, Complex.ofReal_one, mul_one, id_eq] using
      hsum.fun_sub ((hasDerivAt_id x).ofReal_comp.const_mul (I * (μ : ℂ)))
  have h₁ (x : ℝ) : HasDerivAt d₁ (d₂ x) x :=
    (HasDerivAt.fun_sum (fun i hi => (hterm i hi x).2.1)).sub_const (I * (μ : ℂ))
  have h₂ (x : ℝ) : HasDerivAt d₂ (d₃ x) x :=
    HasDerivAt.fun_sum (fun i hi => (hterm i hi x).2.2.1)
  have h₃ (x : ℝ) : HasDerivAt d₃ (d₄ x) x :=
    HasDerivAt.fun_sum (fun i hi => (hterm i hi x).2.2.2)
  have hD₁ : iteratedDeriv 1 (centeredTiltedLog parts q p μ) = d₁ := by
    rw [iteratedDeriv_one]
    exact funext fun x => (h₀ x).deriv
  have hD₂ : iteratedDeriv 2 (centeredTiltedLog parts q p μ) = d₂ := by
    rw [show (2 : ℕ) = 1 + 1 from rfl, iteratedDeriv_succ, hD₁]
    exact funext fun x => (h₁ x).deriv
  have hD₃ : iteratedDeriv 3 (centeredTiltedLog parts q p μ) = d₃ := by
    rw [show (3 : ℕ) = 2 + 1 from rfl, iteratedDeriv_succ, hD₂]
    exact funext fun x => (h₂ x).deriv
  have hD₄ : iteratedDeriv 4 (centeredTiltedLog parts q p μ) = d₄ := by
    rw [show (4 : ℕ) = 3 + 1 from rfl, iteratedDeriv_succ, hD₃]
    exact funext fun x => (h₃ x).deriv
  exact ⟨congrFun hD₁ θ, congrFun hD₂ θ, congrFun hD₃ θ, congrFun hD₄ θ⟩

end

end A046675

namespace A046675

open MeasureTheory Polynomial

private theorem integral_mode (k n : ℕ) :
    (∫ θ : ℝ in -Real.pi..Real.pi,
      Complex.exp (((k : ℂ) - n) * Complex.I * θ)) =
    if n = k then 2 * (Real.pi : ℂ) else 0 := by
  by_cases h : n = k
  · subst k
    simp [two_mul]
  · rw [if_neg h, integral_exp_mul_complex]
    · have heq :
          (((k : ℂ) - n) * Complex.I) * (Real.pi : ℂ) =
          (((k : ℂ) - n) * Complex.I) * (-(Real.pi : ℂ)) +
            ((k : ℤ) - (n : ℤ) : ℤ) * (2 * (Real.pi : ℂ) * Complex.I) := by
        push_cast
        ring
      simp only [Complex.ofReal_neg, heq, Complex.exp_add,
        Complex.exp_int_mul_two_pi_mul_I, mul_one, sub_self, zero_div]
    · exact mul_ne_zero (sub_ne_zero.mpr (by exact_mod_cast Ne.symm h)) Complex.I_ne_zero

theorem fourier_coeff (f : ℂ[X]) (r : ℂ) (n : ℕ) :
    (∫ θ : ℝ in -Real.pi..Real.pi,
      f.eval (r * Complex.exp (Complex.I * θ)) *
        Complex.exp (-(n : ℂ) * Complex.I * θ)) =
      (2 * (Real.pi : ℂ)) * f.coeff n * r ^ n := by
  induction f using Polynomial.induction_on' with
  | add f g hf hg =>
    simp only [eval_add, add_mul, coeff_add, mul_add]
    rw [intervalIntegral.integral_add, hf, hg]
    all_goals
      apply Continuous.intervalIntegrable
      fun_prop
  | monomial k c =>
    simp only [eval_monomial, coeff_monomial]
    have heq (θ : ℝ) :
        c * (r * Complex.exp (Complex.I * θ)) ^ k *
          Complex.exp (-(n : ℂ) * Complex.I * θ) =
        (c * r ^ k) * Complex.exp (((k : ℂ) - n) * Complex.I * θ) := by
      rw [mul_pow, ← Complex.exp_nat_mul, ← mul_assoc c,
        mul_assoc (c * r ^ k), ← Complex.exp_add]
      congr 2
      ring
    simp_rw [heq]
    rw [intervalIntegral.integral_const_mul, integral_mode]
    by_cases h : n = k
    · subst k
      simp only [if_true]
      ring
    · simp [h, Ne.symm h]

theorem norm_bernoulli_sq (h θ : ℝ) :
    ‖(1 - (h : ℂ)) + h * Complex.exp (Complex.I * θ)‖ ^ 2 =
      1 - 4 * h * (1 - h) * Real.sin (θ / 2) ^ 2 := by
  rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
  simp only [Complex.add_re, Complex.sub_re, Complex.one_re, Complex.ofReal_re,
    Complex.add_im, Complex.sub_im, Complex.one_im, Complex.ofReal_im, Complex.mul_re,
    Complex.mul_im, Complex.exp_re, Complex.exp_im, Complex.I_re, Complex.I_im,
    zero_mul, mul_zero, zero_add, add_zero, sub_zero, one_mul,
    Real.exp_zero]
  have hc : Real.cos θ = 1 - 2 * Real.sin (θ/2) ^ 2 := by
    have hd := Real.cos_two_mul' (θ / 2)
    rw [show 2 * (θ / 2) = θ by ring] at hd
    nlinarith [Real.sin_sq_add_cos_sq (θ / 2)]
  calc
    _ = (1 - h)^2 + 2 * (1 - h) * h * Real.cos θ +
        h^2 * (Real.sin θ^2 + Real.cos θ^2) := by ring
    _ = _ := by rw [Real.sin_sq_add_cos_sq, hc]; ring

theorem norm_bernoulli_le (h θ : ℝ) :
    ‖(1 - (h : ℂ)) + h * Complex.exp (Complex.I * θ)‖ ≤
      Real.exp (-2 * h * (1 - h) * Real.sin (θ / 2) ^ 2) := by
  apply (sq_le_sq₀ (norm_nonneg _) (Real.exp_pos _).le).mp
  rw [norm_bernoulli_sq, ← Real.exp_nat_mul]
  have hleft : 1 - 4 * h * (1 - h) * Real.sin (θ / 2) ^ 2 =
      -4 * h * (1 - h) * Real.sin (θ / 2) ^ 2 + 1 := by ring
  have hright : (2 : ℝ) * (-2 * h * (1 - h) * Real.sin (θ / 2) ^ 2) =
      -4 * h * (1 - h) * Real.sin (θ / 2) ^ 2 := by ring
  norm_num only [Nat.cast_ofNat]
  rw [hleft, hright]
  exact Real.add_one_le_exp _

theorem norm_product_le {ι : Type*} (s : Finset ι) (h a : ι → ℝ) :
    ‖∏ p ∈ s, ((1 - (h p : ℂ)) + h p * Complex.exp (Complex.I * a p))‖ ≤
      Real.exp (∑ p ∈ s, -2 * h p * (1 - h p) * Real.sin (a p / 2) ^ 2) := by
  rw [norm_prod, Real.exp_sum]
  exact Finset.prod_le_prod (fun _ _ => norm_nonneg _) (fun p _ => norm_bernoulli_le (h p) (a p))

end A046675

namespace A046675

open Complex

theorem exp_centeredTiltedLog {ι : Type*} (parts : Finset ι) (q p : ι → ℝ) (μ θ : ℝ)
    (hq : ∀ i ∈ parts, 0 ≤ q i) (hq' : ∀ i ∈ parts, q i < 1) :
    exp (centeredTiltedLog parts q p μ θ) =
      exp (-(I * (μ : ℂ) * (θ : ℂ))) *
        (∏ i ∈ parts, ((1 - ((q i / (1 + q i) : ℝ) : ℂ)) +
          ((q i / (1 + q i) : ℝ) : ℂ) * exp (I * ((p i * θ : ℝ) : ℂ)))) := by
  unfold centeredTiltedLog
  rw [sub_eq_add_neg, Complex.exp_add, Complex.exp_sum, mul_comm]
  congr 1
  refine Finset.prod_congr rfl fun i hi => ?_
  have hden : (1 + (q i : ℂ)) ≠ 0 := by
    rw [← Complex.ofReal_one, ← Complex.ofReal_add]
    exact Complex.ofReal_ne_zero.mpr (by have := hq i hi; positivity)
  rw [Complex.exp_sub, Complex.exp_log (slitPlane_ne_zero (tiltedTerm_slitPlane
    (q i) (p i) θ (hq i hi) (hq' i hi))), Complex.exp_log hden]
  unfold tiltedTerm
  push_cast
  rw [← mul_assoc]
  field_simp [hden]
  ring

theorem exp_re_centeredTiltedLog_le {ι : Type*} (parts : Finset ι) (q p : ι → ℝ) (μ θ : ℝ)
    (hq : ∀ i ∈ parts, 0 ≤ q i) (hq' : ∀ i ∈ parts, q i < 1) :
    Real.exp (centeredTiltedLog parts q p μ θ).re ≤
      Real.exp (∑ i ∈ parts, -2 * (q i / (1 + q i)) * (1 - q i / (1 + q i)) *
        Real.sin (p i * θ / 2) ^ 2) := by
  rw [← Complex.norm_exp, exp_centeredTiltedLog parts q p μ θ hq hq', norm_mul,
    Complex.norm_exp]
  have hphase : (-((I * (μ : ℂ)) * (θ : ℂ))).re = 0 := by
    simp [Complex.mul_re, Complex.mul_im]
  rw [hphase, Real.exp_zero, one_mul]
  exact norm_product_le parts (fun i => q i / (1 + q i)) (fun i => p i * θ)

end A046675

namespace A046675

private theorem sine_sq_ge_four_fifths {x : ℝ} (hx : |x| ≤ 2 / 3) :
    (4 / 5 : ℝ) * x ^ 2 ≤ Real.sin x ^ 2 := by
  have ha := abs_nonneg x
  have hsq := pow_le_pow_left₀ ha hx 2
  have hsmall : (9 / 10 : ℝ) ≤ 1 - |x| ^ 2 / 6 := by linarith
  have hsin : (9 / 10 : ℝ) * |x| ≤ |Real.sin x| := by
    rw [Real.abs_sin_eq_sin_abs_of_abs_le_pi (hx.trans (by linarith [Real.pi_gt_three]))]
    calc
      _ ≤ (1 - |x| ^ 2 / 6) * |x| := mul_le_mul_of_nonneg_right hsmall ha
      _ = |x| - |x| ^ 3 / 6 := by ring
      _ ≤ Real.sin |x| := Real.sin_ge_sub_cube ha
  have h := pow_le_pow_left₀ (by positivity : 0 ≤ (9 / 10 : ℝ) * |x|) hsin 2
  rw [mul_pow, sq_abs, sq_abs] at h
  nlinarith [sq_nonneg x]

theorem exp_re_centeredTiltedLog_le_gaussianWeight {ι : Type*}
    (parts retained : Finset ι) (q p : ι → ℝ) (μ θ u : ℝ)
    (hsub : retained ⊆ parts) (hq : ∀ i ∈ parts, 0 ≤ q i) (hq' : ∀ i ∈ parts, q i < 1)
    (hangle : ∀ i ∈ retained, |p i * θ / 2| ≤ 2 / 3)
    (hu : u ≤ (4 / 5 : ℝ) * tiltedVariance retained q p) :
    Real.exp (centeredTiltedLog parts q p μ θ).re ≤ gaussianWeight u θ := by
  let w (i : ι) := q i / (1 + q i) ^ 2
  have hw (i : ι) (hi : i ∈ parts) : 0 ≤ w i := by
    have hqi := hq i hi
    dsimp [w]
    positivity
  have hsum :
      (∑ i ∈ parts, -2 * (q i / (1 + q i)) * (1 - q i / (1 + q i)) *
        Real.sin (p i * θ / 2) ^ 2) =
      -2 * (∑ i ∈ parts, w i * Real.sin (p i * θ / 2) ^ 2) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i hi => ?_
    have hden : 1 + q i ≠ 0 := by have := hq i hi; positivity
    dsimp [w]
    field_simp [hden]
    ring
  have hmod := exp_re_centeredTiltedLog_le parts q p μ θ hq hq'
  rw [hsum] at hmod
  refine hmod.trans ?_
  apply Real.exp_le_exp.mpr
  have hlower : θ ^ 2 / 5 * tiltedVariance retained q p ≤
      ∑ i ∈ retained, w i * Real.sin (p i * θ / 2) ^ 2 := by
    unfold tiltedVariance
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun i hi => ?_
    have hone := mul_le_mul_of_nonneg_left (sine_sq_ge_four_fifths (hangle i hi)) (hw i (hsub hi))
    convert hone using 1
    dsimp [w]
    ring
  have hsubset := Finset.sum_le_sum_of_subset_of_nonneg hsub
    (f := fun i => w i * Real.sin (p i * θ / 2) ^ 2)
    (fun i hi _ => mul_nonneg (hw i hi) (sq_nonneg _))
  have huθ := mul_le_mul_of_nonneg_right hu (sq_nonneg θ)
  nlinarith only [hlower.trans hsubset, huθ]

end A046675

namespace A046675

open Complex

private theorem norm_tilted_derivative_quotient_le
    (c w z : ℂ) (k : ℕ) {d C : ℝ} (hd : 0 < d) (hden : d ≤ ‖1 + w‖)
    (hC : 0 ≤ C) (hnum : ‖z‖ ≤ C * d ^ k) :
    ‖c ^ k * w * z / (1 + w) ^ k‖ ≤ C * ‖c‖ ^ k * ‖w‖ := by
  simp only [norm_div, norm_mul, norm_pow]
  have hpos := hd.trans_le hden
  apply (div_le_iff₀ (by positivity : 0 < ‖1 + w‖ ^ k)).2
  calc
    _ ≤ ‖c‖ ^ k * ‖w‖ * (C * d ^ k) := mul_le_mul_of_nonneg_left hnum (by positivity)
    _ = (C * ‖c‖ ^ k * ‖w‖) * d ^ k := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hd.le hden k) (by positivity)

private theorem norm_tilted_third_numerator_le (q p θ : ℝ) (hq : 0 ≤ q) :
    ‖1 - tiltedTerm q p θ‖ ≤ 1 + q := by
  simpa only [norm_one, tiltedTerm_norm q p θ hq] using norm_sub_le (1 : ℂ) (tiltedTerm q p θ)

private theorem norm_tilted_fourth_numerator_le (q p θ : ℝ) (hq : 0 ≤ q) :
    ‖1 - 4 * tiltedTerm q p θ + tiltedTerm q p θ ^ 2‖ ≤ 1 + 4 * q + q ^ 2 := by
  let w := tiltedTerm q p θ
  have hw : ‖w‖ = q := tiltedTerm_norm q p θ hq
  calc
    ‖1 - 4 * w + w ^ 2‖ ≤ ‖1 - 4 * w‖ + ‖w ^ 2‖ := norm_add_le _ _
    _ ≤ ‖(1 : ℂ)‖ + ‖4 * w‖ + ‖w ^ 2‖ := add_le_add (norm_sub_le _ _) le_rfl
    _ = _ := by simp only [norm_one, norm_mul, norm_ofNat, norm_pow, hw]

private theorem norm_tilted_denominator_smallAngle (q p θ : ℝ) (hq : 0 ≤ q)
    (hθ : |p * θ| ≤ 1) :
    1 + q / 2 ≤ ‖1 + tiltedTerm q p θ‖ := by
  have hsq := pow_le_pow_left₀ (abs_nonneg (p * θ)) hθ 2
  rw [sq_abs] at hsq
  have hc : (1 / 2 : ℝ) ≤ Real.cos (p * θ) := by
    linarith [Real.one_sub_sq_div_two_le_cos (x := p * θ)]
  calc
    _ ≤ 1 + q * Real.cos (p * θ) := by linarith [mul_le_mul_of_nonneg_left hc hq]
    _ = (1 + tiltedTerm q p θ).re := by
      simp [tiltedTerm, Complex.mul_re, Complex.mul_im, Complex.exp_re, Complex.exp_im]
    _ ≤ _ := Complex.re_le_norm _

private theorem norm_tilted_denominator_lower (q p θ : ℝ) (hq : 0 ≤ q) :
    1 - q ≤ ‖1 + tiltedTerm q p θ‖ := by
  have h := norm_sub_le (1 + tiltedTerm q p θ) (tiltedTerm q p θ)
  rw [add_sub_cancel_right, norm_one, tiltedTerm_norm q p θ hq] at h
  linarith

theorem tilted_derivative_norms_le_smallAngle (q p θ : ℝ) (hq : 0 ≤ q) (hp : 0 ≤ p)
    (hθ : |p * θ| ≤ 1) :
    ‖bernoulliLog₃ (I * (p : ℂ)) (tiltedTerm q p θ)‖ ≤ p ^ 3 * q ∧
    ‖bernoulliLog₄ (I * (p : ℂ)) (tiltedTerm q p θ)‖ ≤ 2 * p ^ 4 * q := by
  have hd := norm_tilted_denominator_smallAngle q p θ hq hθ
  have hdpos : 0 < 1 + q / 2 := by positivity
  have hn₃ : ‖1 - tiltedTerm q p θ‖ ≤ 1 * (1 + q / 2) ^ 3 := by
    refine (norm_tilted_third_numerator_le q p θ hq).trans ?_
    nlinarith only [hq, sq_nonneg q, show 0 ≤ q ^ 3 by positivity]
  have hn₄ : ‖1 - 4 * tiltedTerm q p θ + tiltedTerm q p θ ^ 2‖ ≤ 2 * (1 + q / 2) ^ 4 := by
    refine (norm_tilted_fourth_numerator_le q p θ hq).trans ?_
    nlinarith only [sq_nonneg q, show 0 ≤ q ^ 3 by positivity, show 0 ≤ q ^ 4 by positivity]
  have h₃ := norm_tilted_derivative_quotient_le (I * (p : ℂ)) _ _ 3 hdpos hd (by norm_num) hn₃
  have h₄ := norm_tilted_derivative_quotient_le (I * (p : ℂ)) _ _ 4 hdpos hd (by norm_num) hn₄
  have hc : ‖I * (p : ℂ)‖ = p := by
    rw [norm_mul, norm_I, Complex.norm_of_nonneg hp, one_mul]
  exact ⟨by simpa only [bernoulliLog₃, hc, tiltedTerm_norm q p θ hq, one_mul] using h₃,
    by simpa only [bernoulliLog₄, hc, tiltedTerm_norm q p θ hq] using h₄⟩

theorem tilted_derivative_norms_le_smallOdds (q p θ : ℝ) (hq : 0 ≤ q) (hp : 0 ≤ p)
    (hqsmall : q ≤ 1 / 20) :
    ‖bernoulliLog₃ (I * (p : ℂ)) (tiltedTerm q p θ)‖ ≤ (3 / 2 : ℝ) * p ^ 3 * q ∧
    ‖bernoulliLog₄ (I * (p : ℂ)) (tiltedTerm q p θ)‖ ≤ 2 * p ^ 4 * q := by
  have hd : (19 / 20 : ℝ) ≤ ‖1 + tiltedTerm q p θ‖ :=
    (by linarith : (19 / 20 : ℝ) ≤ 1 - q).trans (norm_tilted_denominator_lower q p θ hq)
  have hn₃ : ‖1 - tiltedTerm q p θ‖ ≤ (3 / 2 : ℝ) * (19 / 20 : ℝ) ^ 3 := by
    calc
      _ ≤ 1 + q := norm_tilted_third_numerator_le q p θ hq
      _ ≤ 21 / 20 := by linarith
      _ ≤ _ := by norm_num
  have hn₄ : ‖1 - 4 * tiltedTerm q p θ + tiltedTerm q p θ ^ 2‖ ≤ 2 * (19 / 20 : ℝ) ^ 4 := by
    calc
      _ ≤ 1 + 4 * q + q ^ 2 := norm_tilted_fourth_numerator_le q p θ hq
      _ ≤ 481 / 400 := by linarith [pow_le_pow_left₀ hq hqsmall 2]
      _ ≤ _ := by norm_num
  have h₃ := norm_tilted_derivative_quotient_le (I * (p : ℂ)) _ _ 3 (by norm_num) hd
    (by norm_num) hn₃
  have h₄ := norm_tilted_derivative_quotient_le (I * (p : ℂ)) _ _ 4 (by norm_num) hd
    (by norm_num) hn₄
  have hc : ‖I * (p : ℂ)‖ = p := by
    rw [norm_mul, norm_I, Complex.norm_of_nonneg hp, one_mul]
  exact ⟨by simpa only [bernoulliLog₃, hc, tiltedTerm_norm q p θ hq] using h₃,
    by simpa only [bernoulliLog₄, hc, tiltedTerm_norm q p θ hq] using h₄⟩

theorem tilted_derivative_norms_le (q p θ : ℝ) (hq : 0 ≤ q) (hp : 0 ≤ p)
    (hsmall : |p * θ| ≤ 1 ∨ q ≤ 1 / 20) :
    ‖bernoulliLog₃ (I * (p : ℂ)) (tiltedTerm q p θ)‖ ≤ (3 / 2 : ℝ) * p ^ 3 * q ∧
    ‖bernoulliLog₄ (I * (p : ℂ)) (tiltedTerm q p θ)‖ ≤ 2 * p ^ 4 * q := by
  rcases hsmall with hθ | hqsmall
  · obtain ⟨h₃, h₄⟩ := tilted_derivative_norms_le_smallAngle q p θ hq hp hθ
    exact ⟨h₃.trans (by nlinarith only [show 0 ≤ p ^ 3 * q by positivity]), h₄⟩
  · exact tilted_derivative_norms_le_smallOdds q p θ hq hp hqsmall

private theorem exp_neg_three_lt_one_twentieth : Real.exp (-3) < (1 / 20 : ℝ) := by
  have hE : (20 : ℝ) < Real.exp 3 := by
    rw [show (3 : ℝ) = ((3 : ℕ) : ℝ) * 1 by norm_num, Real.exp_nat_mul]
    exact (by norm_num : (20 : ℝ) < (2.7182818283 : ℝ) ^ 3).trans
      (pow_lt_pow_left₀ Real.exp_one_gt_d9 (by norm_num) (by decide : (3 : ℕ) ≠ 0))
  rw [Real.exp_neg, ← one_div]
  exact one_div_lt_one_div_of_lt (by norm_num) hE

theorem tilted_derivative_norms_le_saddle (t U p θ : ℝ)
    (hU : 0 < U) (ht : 1 / U ≤ t) (hp : 0 ≤ p) (hθ : |θ| ≤ 1 / (3 * U)) :
    ‖bernoulliLog₃ (I * (p : ℂ)) (tiltedTerm (Real.exp (-t * p)) p θ)‖ ≤
      (3 / 2 : ℝ) * p ^ 3 * Real.exp (-t * p) ∧
    ‖bernoulliLog₄ (I * (p : ℂ)) (tiltedTerm (Real.exp (-t * p)) p θ)‖ ≤
      2 * p ^ 4 * Real.exp (-t * p) := by
  apply tilted_derivative_norms_le _ _ _ (by positivity) hp
  by_cases hcut : p ≤ 3 * U
  · left
    rw [abs_mul, abs_of_nonneg hp]
    calc
      _ ≤ 3 * U * (1 / (3 * U)) := mul_le_mul hcut hθ (abs_nonneg θ) (by positivity)
      _ = 1 := by field_simp
  · right
    have ht0 : 0 ≤ t := (by positivity : 0 ≤ 1 / U).trans ht
    have htp : (3 : ℝ) ≤ t * p := by
      calc
        _ = (1 / U) * (3 * U) := by field_simp
        _ ≤ _ := mul_le_mul ht (le_of_not_ge hcut) (by positivity) ht0
    exact (Real.exp_le_exp.mpr (by linarith : -t * p ≤ -3)).trans
      exp_neg_three_lt_one_twentieth.le

end A046675

namespace A046675

open Set
open scoped Nat

private theorem abs_taylor_remainder_at_zero
    {f : ℝ → ℝ} {n : ℕ} {θ h K : ℝ}
    (hθ0 : θ ≠ 0) (hθ : θ ∈ Icc (-h) h) (hh : 0 ≤ h)
    (hf : ContDiff ℝ ((n : WithTop ℕ∞) + 1) f)
    (hK : ∀ x ∈ Icc (-h) h, |iteratedDeriv (n + 1) f x| ≤ K) :
    |f θ - ∑ k ∈ Finset.range (n + 1), (θ ^ k / (k ! : ℝ)) * iteratedDeriv k f 0| ≤
      K * |θ| ^ (n + 1) / (n + 1)! := by
  obtain ⟨x, hx, hT⟩ :=
    taylor_mean_remainder_lagrange_iteratedDeriv (n := n) hθ0.symm hf.contDiffOn
  have hpoly : taylorWithinEval f n (uIcc 0 θ) 0 θ =
      ∑ k ∈ Finset.range (n + 1), (θ ^ k / (k ! : ℝ)) * iteratedDeriv k f 0 := by
    rw [taylor_within_apply]
    refine Finset.sum_congr rfl fun k hk => ?_
    have hkn : (k : WithTop ℕ∞) ≤ (n : WithTop ℕ∞) + 1 := by
      exact_mod_cast (Finset.mem_range.mp hk).le
    rw [iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_uIcc hθ0.symm)
      (hf.of_le hkn).contDiffAt left_mem_uIcc]
    simp only [sub_zero, smul_eq_mul, div_eq_inv_mul]
  rw [hpoly, sub_zero] at hT
  rw [hT, abs_div, abs_mul, abs_pow, abs_of_nonneg (by positivity : (0 : ℝ) ≤ (n + 1)!)]
  apply div_le_div_of_nonneg_right _ (by positivity)
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  exact hK x (uIcc_subset_Icc ⟨by linarith, hh⟩ hθ (uIoo_subset_uIcc_self hx))

theorem central_log_taylor_bounds
    (s ψ : ℝ → ℝ) (v h K₃ K₄ : ℝ) (hh : 0 ≤ h)
    (hsdiff : ContDiff ℝ 4 s) (hψdiff : ContDiff ℝ 3 ψ)
    (hs₀ : s 0 = 0) (hs₁ : deriv s 0 = 0)
    (hs₂ : iteratedDeriv 2 s 0 = -v) (hs₃ : iteratedDeriv 3 s 0 = 0)
    (hψ₀ : ψ 0 = 0) (hψ₁ : deriv ψ 0 = 0) (hψ₂ : iteratedDeriv 2 ψ 0 = 0)
    (hK₃ : ∀ θ ∈ Icc (-h) h, |iteratedDeriv 3 ψ θ| ≤ K₃)
    (hK₄ : ∀ θ ∈ Icc (-h) h, |iteratedDeriv 4 s θ| ≤ K₄)
    (θ : ℝ) (hθ : θ ∈ Icc (-h) h) :
    |s θ + v * θ ^ 2 / 2| ≤ K₄ * θ ^ 4 / 24 ∧ |ψ θ| ≤ K₃ * |θ| ^ 3 / 6 := by
  by_cases hθ0 : θ = 0
  · subst θ
    simp [hs₀, hψ₀]
  have hreal := abs_taylor_remainder_at_zero (n := 3) hθ0 hθ hh hsdiff hK₄
  have himag := abs_taylor_remainder_at_zero (n := 2) hθ0 hθ hh hψdiff hK₃
  have hrealPoly :
      (∑ k ∈ Finset.range (3 + 1), (θ ^ k / (k ! : ℝ)) * iteratedDeriv k s 0) =
        -(v * θ ^ 2 / 2) := by
    norm_num [Finset.sum_range_succ, hs₀, hs₁, hs₂, hs₃, Nat.factorial]
    ring
  have himagPoly :
      (∑ k ∈ Finset.range (2 + 1), (θ ^ k / (k ! : ℝ)) * iteratedDeriv k ψ 0) = 0 := by
    norm_num [Finset.sum_range_succ, hψ₀, hψ₁, hψ₂, Nat.factorial]
  rw [hrealPoly, sub_neg_eq_add, (show Even (4 : ℕ) by decide).pow_abs θ] at hreal
  rw [himagPoly, sub_zero] at himag
  exact ⟨by norm_num [Nat.factorial] at hreal ⊢; exact hreal,
    by norm_num [Nat.factorial] at himag ⊢; exact himag⟩

end A046675

namespace A046675

open Complex Set

private theorem iteratedDeriv_clm_comp {f : ℝ → ℂ} (C : ℂ →L[ℝ] ℝ)
    (hf : ContDiff ℝ ⊤ f) (n : ℕ) :
    iteratedDeriv n (fun x => C (f x)) = fun x => C (iteratedDeriv n f x) := by
  induction n with
  | zero => simp only [iteratedDeriv_zero]
  | succ n ih =>
    rw [iteratedDeriv_succ, ih, iteratedDeriv_succ]
    funext x
    have hd := hf.differentiable_iteratedDeriv n (by simp)
    exact (C.hasFDerivAt.comp_hasDerivAt x (hd x).hasDerivAt).deriv

private theorem tiltedTerm_zero (q p : ℝ) : tiltedTerm q p 0 = q := by
  simp [tiltedTerm]

private theorem bernoulliLog₁_at_zero (q p : ℝ) :
    bernoulliLog₁ (I * (p : ℂ)) (q : ℂ) = I * ((p * q / (1 + q) : ℝ) : ℂ) := by
  unfold bernoulliLog₁
  push_cast
  ring

private theorem bernoulliLog₂_at_zero (q p : ℝ) :
    bernoulliLog₂ (I * (p : ℂ)) (q : ℂ) = -((p ^ 2 * q / (1 + q) ^ 2 : ℝ) : ℂ) := by
  unfold bernoulliLog₂
  push_cast
  rw [mul_pow, I_sq]
  ring

private theorem bernoulliLog₃_at_zero (q p : ℝ) :
    bernoulliLog₃ (I * (p : ℂ)) (q : ℂ) =
      -I * ((p ^ 3 * q * (1 - q) / (1 + q) ^ 3 : ℝ) : ℂ) := by
  unfold bernoulliLog₃
  push_cast
  rw [mul_pow, I_pow_three]
  ring

theorem centeredTiltedLog_derivatives_zero {ι : Type*} (parts : Finset ι) (q p : ι → ℝ)
    (hq : ∀ i ∈ parts, 0 ≤ q i) (hq' : ∀ i ∈ parts, q i < 1) :
    centeredTiltedLog parts q p (tiltedMean parts q p) 0 = 0 ∧
    iteratedDeriv 1 (centeredTiltedLog parts q p (tiltedMean parts q p)) 0 = 0 ∧
    iteratedDeriv 2 (centeredTiltedLog parts q p (tiltedMean parts q p)) 0 =
      -(tiltedVariance parts q p : ℂ) ∧
    (iteratedDeriv 3 (centeredTiltedLog parts q p (tiltedMean parts q p)) 0).re = 0 := by
  obtain ⟨h₁, h₂, h₃, _⟩ := iteratedDeriv_centeredTiltedLog
    parts q p (tiltedMean parts q p) 0 hq hq'
  simp only [Complex.ofReal_zero, tiltedTerm_zero] at h₁ h₂ h₃
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp [centeredTiltedLog, tiltedTerm_zero]
  · rw [h₁]
    simp_rw [bernoulliLog₁_at_zero]
    rw [← Finset.mul_sum, ← Complex.ofReal_sum]
    exact sub_self _
  · rw [h₂]
    simp_rw [bernoulliLog₂_at_zero]
    rw [Finset.sum_neg_distrib, ← Complex.ofReal_sum]
    rfl
  · rw [h₃, Complex.re_sum]
    simp only [bernoulliLog₃_at_zero, Complex.mul_re, Complex.neg_re, Complex.neg_im,
      Complex.I_re, Complex.I_im, Complex.ofReal_im, neg_zero, zero_mul, mul_zero, sub_zero,
      Finset.sum_const_zero]

theorem centeredTiltedLog_taylor_bounds {ι : Type*} (parts : Finset ι) (q p : ι → ℝ)
    (hq : ∀ i ∈ parts, 0 ≤ q i) (hq' : ∀ i ∈ parts, q i < 1)
    (h K₃ K₄ : ℝ) (hh : 0 ≤ h)
    (hK₃ : ∀ θ ∈ Icc (-h) h,
      (∑ i ∈ parts, ‖bernoulliLog₃ (I * (p i : ℂ)) (tiltedTerm (q i) (p i) (θ : ℂ))‖) ≤ K₃)
    (hK₄ : ∀ θ ∈ Icc (-h) h,
      (∑ i ∈ parts, ‖bernoulliLog₄ (I * (p i : ℂ)) (tiltedTerm (q i) (p i) (θ : ℂ))‖) ≤ K₄)
    (θ : ℝ) (hθ : θ ∈ Icc (-h) h) :
    |(centeredTiltedLog parts q p (tiltedMean parts q p) θ).re +
        tiltedVariance parts q p * θ ^ 2 / 2| ≤ K₄ * θ ^ 4 / 24 ∧
      |(centeredTiltedLog parts q p (tiltedMean parts q p) θ).im| ≤ K₃ * |θ| ^ 3 / 6 := by
  let μ := tiltedMean parts q p
  let L := centeredTiltedLog parts q p μ
  let s : ℝ → ℝ := fun x => (L x).re
  let ψ : ℝ → ℝ := fun x => (L x).im
  have hL := contDiff_centeredTiltedLog parts q p μ hq hq'
  have hs : ContDiff ℝ 4 s := ((reCLM.contDiff.comp hL).of_le le_top)
  have hψ : ContDiff ℝ 3 ψ := ((imCLM.contDiff.comp hL).of_le le_top)
  have hsD (n : ℕ) (x : ℝ) : iteratedDeriv n s x = (iteratedDeriv n L x).re :=
    congrFun (iteratedDeriv_clm_comp reCLM hL n) x
  have hψD (n : ℕ) (x : ℝ) : iteratedDeriv n ψ x = (iteratedDeriv n L x).im :=
    congrFun (iteratedDeriv_clm_comp imCLM hL n) x
  have ⟨hL₀, hL₁, hL₂, hL₃⟩ := centeredTiltedLog_derivatives_zero parts q p hq hq'
  have hs₀ : s 0 = 0 := by dsimp only [s, L, μ]; simp [hL₀]
  have hψ₀ : ψ 0 = 0 := by dsimp only [ψ, L, μ]; simp [hL₀]
  have hs₁ : deriv s 0 = 0 := by
    rw [← iteratedDeriv_one, hsD]
    dsimp only [L, μ]
    simp [hL₁]
  have hψ₁ : deriv ψ 0 = 0 := by
    rw [← iteratedDeriv_one, hψD]
    dsimp only [L, μ]
    simp [hL₁]
  have hs₂ : iteratedDeriv 2 s 0 = -tiltedVariance parts q p := by
    rw [hsD]
    dsimp only [L, μ]
    simp [hL₂]
  have hψ₂ : iteratedDeriv 2 ψ 0 = 0 := by
    rw [hψD]
    dsimp only [L, μ]
    simp [hL₂]
  have hs₃ : iteratedDeriv 3 s 0 = 0 := (hsD 3 0).trans hL₃
  have hψ₃ (x : ℝ) (hx : x ∈ Icc (-h) h) : |iteratedDeriv 3 ψ x| ≤ K₃ := by
    rw [hψD]
    refine (Complex.abs_im_le_norm _).trans ?_
    dsimp only [L]
    rw [(iteratedDeriv_centeredTiltedLog parts q p μ x hq hq').2.2.1]
    exact (norm_sum_le _ _).trans (hK₃ x hx)
  have hs₄ (x : ℝ) (hx : x ∈ Icc (-h) h) : |iteratedDeriv 4 s x| ≤ K₄ := by
    rw [hsD]
    refine (Complex.abs_re_le_norm _).trans ?_
    dsimp only [L]
    rw [(iteratedDeriv_centeredTiltedLog parts q p μ x hq hq').2.2.2]
    exact (norm_sum_le _ _).trans (hK₄ x hx)
  exact central_log_taylor_bounds s ψ (tiltedVariance parts q p) h K₃ K₄ hh hs hψ
    hs₀ hs₁ hs₂ hs₃ hψ₀ hψ₁ hψ₂ hψ₃ hs₄ θ hθ

end A046675

namespace A046675

open Set Complex

theorem centeredTiltedLog_saddle_taylor_bounds {ι : Type*}
    (parts : Finset ι) (p : ι → ℝ) (t U M₃ M₄ : ℝ)
    (hp : ∀ i ∈ parts, 0 < p i) (hU : 0 < U) (ht : 1 / U ≤ t)
    (hM₃ : (∑ i ∈ parts, p i ^ 3 * Real.exp (-t * p i)) ≤ M₃)
    (hM₄ : (∑ i ∈ parts, p i ^ 4 * Real.exp (-t * p i)) ≤ M₄)
    (θ : ℝ) (hθ : |θ| ≤ 1 / (3 * U)) :
    let q := fun i => Real.exp (-t * p i)
    |(centeredTiltedLog parts q p (tiltedMean parts q p) θ).re +
        tiltedVariance parts q p * θ ^ 2 / 2| ≤ (2 * M₄) * θ ^ 4 / 24 ∧
      |(centeredTiltedLog parts q p (tiltedMean parts q p) θ).im| ≤
        ((3 / 2 : ℝ) * M₃) * |θ| ^ 3 / 6 := by
  let q := fun i => Real.exp (-t * p i)
  let h : ℝ := 1 / (3 * U)
  have hh : 0 ≤ h := by dsimp [h]; positivity
  have ht0 : 0 < t := (by positivity : 0 < 1 / U).trans_le ht
  have hq (i : ι) (_ : i ∈ parts) : 0 ≤ q i := (Real.exp_pos _).le
  have hq' (i : ι) (hi : i ∈ parts) : q i < 1 :=
    Real.exp_lt_one_iff.mpr (mul_neg_of_neg_of_pos (neg_neg_of_pos ht0) (hp i hi))
  have hθmem : θ ∈ Icc (-h) h := abs_le.mp hθ
  refine centeredTiltedLog_taylor_bounds parts q p hq hq' h ((3 / 2 : ℝ) * M₃) (2 * M₄)
    hh ?_ ?_ θ hθmem
  · intro x hx
    calc
      _ ≤ ∑ i ∈ parts, (3 / 2 : ℝ) * (p i ^ 3 * q i) := by
        refine Finset.sum_le_sum fun i hi => ?_
        simpa only [mul_assoc] using
          (tilted_derivative_norms_le_saddle t U (p i) x hU ht (hp i hi).le (abs_le.mpr hx)).1
      _ = (3 / 2 : ℝ) * (∑ i ∈ parts, p i ^ 3 * q i) := (Finset.mul_sum _ _ _).symm
      _ ≤ _ := mul_le_mul_of_nonneg_left hM₃ (by norm_num)
  · intro x hx
    calc
      _ ≤ ∑ i ∈ parts, 2 * (p i ^ 4 * q i) := by
        refine Finset.sum_le_sum fun i hi => ?_
        simpa only [mul_assoc] using
          (tilted_derivative_norms_le_saddle t U (p i) x hU ht (hp i hi).le (abs_le.mpr hx)).2
      _ = 2 * (∑ i ∈ parts, p i ^ 4 * q i) := (Finset.mul_sum _ _ _).symm
      _ ≤ _ := mul_le_mul_of_nonneg_left hM₄ (by norm_num)

end A046675

namespace A046675

open Real Set Finset MeasureTheory
open scoped Interval

theorem primeCounting_le_three (x : ℝ) (hx : 32768 ≤ x) :
    (Nat.primeCounting ⌊x⌋₊ : ℝ) ≤ 3 * x / log x := by
  have hx₁ : 1 < x := by linarith
  have hx₀ : 0 < x := by linarith
  have hl := log_pos hx₁
  have h4 : log 4 = 2 * log 2 := by
    rw [show (4 : ℝ) = 2^2 by norm_num, log_pow]
    norm_num
  have hlogs : log (√x) = 1/2 * log x := by
    rw [Real.log_sqrt hx₀.le]
    ring
  have he : exp 2 ≤ 32768 := by
    have h := pow_lt_pow_left₀ Real.exp_one_lt_three (Real.exp_pos 1).le (by decide : 2 ≠ 0)
    rw [← Real.exp_nat_mul] at h
    norm_num at h
    linarith
  have h32768 : log 32768 = 15 * log 2 := by
    rw [show (32768 : ℝ) = 2^15 by norm_num, log_pow]
    norm_num
  have hsqrt : √(32768 : ℝ) ≥ 128 := by
    apply (Real.le_sqrt (by norm_num) (by norm_num)).mpr
    norm_num
  have hb := Real.log_div_sqrt_antitoneOn
    (show (32768 : ℝ) ∈ Set.Ici (exp 2) from he)
    (show x ∈ Set.Ici (exp 2) from he.trans hx) hx
  change log x / √x ≤ log 32768 / √32768 at hb
  have hmin : log x / √x ≤ 1/10 := by
    apply hb.trans
    apply (div_le_iff₀ (by linarith : 0 < √(32768 : ℝ))).mpr
    rw [h32768]
    linarith [Real.log_two_lt_d9]
  have hmul := (div_le_iff₀ (Real.sqrt_pos.2 hx₀)).mp hmin
  have hroot : √x ≤ (1/10) * x / log x := by
    apply (le_div_iff₀ hl).mpr
    have ht := mul_le_mul_of_nonneg_left hmul (Real.sqrt_nonneg x)
    calc
      _ ≤ √x * (1 / 10 * √x) := ht
      _ = _ := by rw [← mul_assoc, mul_comm (√x) (1/10), mul_assoc, Real.mul_self_sqrt hx₀.le]
  have hp := Chebyshev.pi_le_log4_mul_div hx₁
  rw [hlogs, h4] at hp
  have hh : 2 * log 2 * x / (1 / 2 * log x) ≤ (28/10) * x / log x := by
    rw [show 2 * log 2 * x / (1 / 2 * log x) = 4 * log 2 * x / log x by
      field_simp <;> ring]
    exact div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right (by linarith [Real.log_two_lt_d9]) hx₀.le) hl.le
  calc
    _ ≤ _ := hp
    _ ≤ (28/10) * x / log x + (1/10) * x / log x := add_le_add hh hroot
    _ = (29/10) * x / log x := by ring
    _ ≤ _ := div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right (by norm_num) hx₀.le) hl.le

noncomputable def thetaWeight (n : ℕ) : ℝ := if n.Prime then log n else 0

theorem sum_thetaWeight (x : ℝ) :
    (∑ n ∈ Finset.Icc 0 ⌊x⌋₊, thetaWeight n) = Chebyshev.theta x := by
  rw [Chebyshev.theta_eq_sum_Icc, Finset.sum_filter]
  rfl

theorem theta_abel {a b : ℝ} {f : ℝ → ℝ} (ha : 0 ≤ a) (hab : a ≤ b)
    (hf : ∀ t ∈ Set.Icc a b, DifferentiableAt ℝ f t)
    (hg : ContinuousOn (deriv f) (Set.Icc a b)) :
    (∑ n ∈ Finset.Ioc ⌊a⌋₊ ⌊b⌋₊, f n * thetaWeight n) =
      f b * Chebyshev.theta b - f a * Chebyshev.theta a -
        ∫ t in a..b, deriv f t * Chebyshev.theta t := by
  have hint : IntegrableOn (deriv f) (Set.Icc a b) := hg.integrableOn_compact isCompact_Icc
  have h := sum_mul_eq_sub_sub_integral_mul thetaWeight ha hab hf hint
  convert h using 1 <;> simp_rw [sum_thetaWeight, intervalIntegral.integral_of_le hab]

end A046675

namespace A046675

open Set Finset MeasureTheory Real
open scoped Interval

theorem theta_mul_intervalIntegrable {a b : ℝ} {g : ℝ → ℝ} (ha : 0 ≤ a) (hab : a ≤ b)
    (hg : ContinuousOn g (Set.Icc a b)) :
    IntervalIntegrable (fun t => g t * Chebyshev.theta t) volume a b := by
  apply (intervalIntegrable_iff_integrableOn_Icc_of_le hab).mpr
  simp_rw [← sum_thetaWeight]
  exact integrableOn_mul_sum_Icc thetaWeight ha (hg.integrableOn_compact isCompact_Icc)

theorem theta_abel_upper {a c b C : ℝ} {f : ℝ → ℝ}
    (ha : 0 ≤ a) (hac : a ≤ c) (hcb : c ≤ b)
    (hf : ∀ t ∈ Set.Icc a b, DifferentiableAt ℝ f t)
    (hg : ContinuousOn (deriv f) (Set.Icc a b))
    (hfa : 0 ≤ f a) (hfb : 0 ≤ f b)
    (hinc : ∀ t ∈ Set.Icc a c, 0 ≤ deriv f t)
    (hdec : ∀ t ∈ Set.Icc c b, deriv f t ≤ 0)
    (hθ : ∀ t ∈ Set.Icc c b, Chebyshev.theta t ≤ C * t) :
    (∑ n ∈ Finset.Ioc ⌊a⌋₊ ⌊b⌋₊, f n * thetaWeight n) ≤
      C * (c * f c + ∫ t in c..b, f t) := by
  have hab := hac.trans hcb
  have hfg : ContinuousOn f (Set.Icc a b) :=
    fun t ht => (hf t ht).continuousAt.continuousWithinAt
  have hgc : ContinuousOn (deriv f) (Set.Icc c b) :=
    hg.mono (Set.Icc_subset_Icc_left hac)
  have hfc : ContinuousOn f (Set.Icc c b) :=
    hfg.mono (Set.Icc_subset_Icc_left hac)
  have hia := theta_mul_intervalIntegrable ha hac (hg.mono (Set.Icc_subset_Icc_right hcb))
  have hib := theta_mul_intervalIntegrable (ha.trans hac) hcb hgc
  have hacint : 0 ≤ ∫ t in a..c, deriv f t * Chebyshev.theta t :=
    intervalIntegral.integral_nonneg hac
      (fun t ht => mul_nonneg (hinc t ht) (Chebyshev.theta_nonneg t))
  have hC : IntervalIntegrable (fun t => deriv f t * (C * t)) volume c b := by
    apply (intervalIntegrable_iff_integrableOn_Icc_of_le hcb).mpr
    exact (hgc.mul (continuousOn_const.mul continuousOn_id)).integrableOn_compact isCompact_Icc
  have hcbint := intervalIntegral.integral_mono_on hcb hC hib
    (fun t ht => mul_le_mul_of_nonpos_left (hθ t ht) (hdec t ht))
  have hprod :
      (∫ t in c..b, deriv f t * (C * t)) =
        C * (b * f b - c * f c - ∫ t in c..b, f t) := by
    have hI : IntervalIntegrable (fun t => t * deriv f t) volume c b := by
      apply (intervalIntegrable_iff_integrableOn_Icc_of_le hcb).mpr
      exact (continuousOn_id.mul hgc).integrableOn_compact isCompact_Icc
    have hJ : IntervalIntegrable f volume c b :=
      (intervalIntegrable_iff_integrableOn_Icc_of_le hcb).mpr
        (hfc.integrableOn_compact isCompact_Icc)
    have hft : (∫ t in c..b, (f t + t * deriv f t)) = b * f b - c * f c := by
      refine intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun t : ℝ => t * f t) ?_ (hJ.add hI)
      rw [Set.uIcc_of_le hcb]
      intro t ht
      change HasDerivAt (id * f) (f t + t * deriv f t) t
      simpa [one_mul] using (hasDerivAt_id t).mul (hf t ⟨hac.trans ht.1, ht.2⟩).hasDerivAt
    rw [intervalIntegral.integral_add hJ hI] at hft
    have he : (fun t => deriv f t * (C * t)) = fun t => C * (t * deriv f t) := by
      funext t
      ring
    rw [he, intervalIntegral.integral_const_mul]
    congr 1
    linarith
  rw [hprod] at hcbint
  have he := intervalIntegral.integral_add_adjacent_intervals hia hib
  have hsum := theta_abel ha hab hf hg
  rw [← he] at hsum
  have hleft := mul_nonneg hfa (Chebyshev.theta_nonneg a)
  have hright := mul_le_mul_of_nonneg_left (hθ b ⟨hcb, le_rfl⟩) hfb
  linarith [show C * (b * f b - c * f c - ∫ t in c..b, f t) =
    f b * (C * b) - C * (c * f c + ∫ t in c..b, f t) by ring]

end A046675

namespace A046675

open Real Set MeasureTheory
open scoped Interval

noncomputable def saddleWeight (k : ℕ) (Y t : ℝ) : ℝ :=
  t^k * Real.exp (-t/Y)

theorem saddleWeight_hasDerivAt (k : ℕ) (Y t : ℝ) (hY : 0 < Y) :
    HasDerivAt (saddleWeight (k+1) Y)
      (t^k * Real.exp (-t/Y) * ((k+1 : ℕ) * Y - t) / Y) t := by
  have he := (((hasDerivAt_id t).neg.div_const Y).exp)
  have hf := ((hasDerivAt_id t).pow (k+1)).mul he
  convert hf using 1 <;> first | rfl | skip
  simp only [Nat.cast_add, Nat.cast_one, Nat.add_sub_cancel, id_eq, Pi.pow_apply, Pi.neg_apply,
    mul_one, pow_succ]
  field_simp [hY.ne'] <;> ring

theorem saddleWeight_nonneg (k : ℕ) {Y t : ℝ} (ht : 0 ≤ t) :
    0 ≤ saddleWeight k Y t :=
  mul_nonneg (pow_nonneg ht _) (Real.exp_pos _).le

private noncomputable def tailPoly (Y : ℝ) : ℕ → ℝ → ℝ
  | 0, _ => 1
  | k+1, t => t^(k+1) + ((k : ℝ)+1)*Y*tailPoly Y k t

private theorem tailPoly_nonneg {Y t : ℝ} (hy : 0 ≤ Y) (ht : 0 ≤ t) (k : ℕ) :
    0 ≤ tailPoly Y k t := by
  induction k with
  | zero => simp [tailPoly]
  | succ k ih =>
    unfold tailPoly
    positivity

private theorem tailPoly_hasDerivAt {Y : ℝ} (hy : 0 < Y) (k : ℕ) (t : ℝ) :
    HasDerivAt (tailPoly Y k) ((tailPoly Y k t - t^k)/Y) t := by
  induction k with
  | zero => simpa [tailPoly] using (hasDerivAt_const t (1 : ℝ))
  | succ k ih =>
    have h := ((hasDerivAt_id t).pow (k+1)).add (ih.const_mul (((k : ℝ)+1)*Y))
    convert h using 1 <;> first | rfl | skip
    simp only [tailPoly, Nat.cast_add, Nat.cast_one, Nat.add_sub_cancel, id_eq, mul_one]
    field_simp [hy.ne'] <;> ring

noncomputable def saddleMomentTail (k : ℕ) (Y t : ℝ) : ℝ :=
  Y * Real.exp (-t/Y) * tailPoly Y k t

theorem saddleMomentTail_nonneg {Y t : ℝ} (hy : 0 ≤ Y) (ht : 0 ≤ t) (k : ℕ) :
    0 ≤ saddleMomentTail k Y t := by
  unfold saddleMomentTail
  exact mul_nonneg (mul_nonneg hy (Real.exp_pos _).le) (tailPoly_nonneg hy ht k)

theorem saddleMomentTail_hasDerivAt {Y : ℝ} (hy : 0 < Y) (k : ℕ) (t : ℝ) :
    HasDerivAt (saddleMomentTail k Y) (-saddleWeight k Y t) t := by
  have he := ((((hasDerivAt_id t).neg.div_const Y).exp).const_mul Y)
  have h := he.mul (tailPoly_hasDerivAt hy k t)
  convert h using 1 <;> first | rfl | skip
  simp only [saddleWeight, id_eq, Pi.neg_apply]
  field_simp [hy.ne'] <;> ring

theorem saddleWeight_integral_upper {a b Y : ℝ} (hy : 0 < Y) (ha : 0 ≤ a) (hab : a ≤ b) (k : ℕ) :
    (∫ t in a..b, saddleWeight k Y t) ≤ saddleMomentTail k Y a := by
  have hcon : Continuous (saddleWeight k Y) := by unfold saddleWeight; fun_prop
  have h : (∫ t in a..b, saddleWeight k Y t) =
      -saddleMomentTail k Y b - (-saddleMomentTail k Y a) := by
    apply intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun t => -saddleMomentTail k Y t)
    · intro t _
      change HasDerivAt (-saddleMomentTail k Y) (saddleWeight k Y t) t
      simpa only [neg_neg] using (saddleMomentTail_hasDerivAt hy k t).neg
    · exact hcon.intervalIntegrable a b
  rw [h]
  linarith [saddleMomentTail_nonneg hy.le (ha.trans hab) k]

theorem saddleWeight_total2 {Y : ℝ} (hy : 0 < Y) :
    2*Y * saddleWeight 2 Y (2*Y) + saddleMomentTail 2 Y (2*Y) =
      18 * Y^3 * Real.exp (-2) := by
  simp only [saddleWeight, saddleMomentTail, tailPoly, Nat.cast_succ, Nat.cast_zero]
  rw [show -(2*Y)/Y = -2 by field_simp]
  ring

theorem saddleWeight_total3 {Y : ℝ} (hy : 0 < Y) :
    3*Y * saddleWeight 3 Y (3*Y) + saddleMomentTail 3 Y (3*Y) =
      159 * Y^4 * Real.exp (-3) := by
  simp only [saddleWeight, saddleMomentTail, tailPoly, Nat.cast_succ, Nat.cast_zero]
  rw [show -(3*Y)/Y = -3 by field_simp]
  ring

theorem saddleWeight_total4 {Y : ℝ} (hy : 0 < Y) :
    4*Y * saddleWeight 4 Y (4*Y) + saddleMomentTail 4 Y (4*Y) =
      1848 * Y^5 * Real.exp (-4) := by
  simp only [saddleWeight, saddleMomentTail, tailPoly, Nat.cast_succ, Nat.cast_zero]
  rw [show -(4*Y)/Y = -4 by field_simp]
  ring

end A046675

namespace A046675

open Real

theorem theta_lower (x : ℝ) (hx : 1000000 ≤ x) :
    (13 / 20 : ℝ) * x ≤ Chebyshev.theta x := by
  have hx0 : 0 < x := by linarith
  have he : exp 2 < 1000000 := by
    have h := pow_lt_pow_left₀ Real.exp_one_lt_three (Real.exp_pos 1).le (by decide : 2 ≠ 0)
    rw [← Real.exp_nat_mul] at h
    norm_num at h
    linarith
  have hlog16 : log 16 = 4 * log 2 := by
    rw [show (16 : ℝ) = 2 ^ 4 by norm_num, log_pow]
    norm_num
  have hlog10 : log 10 < 3 := by
    have h := Real.log_le_log (by norm_num : 0 < (10 : ℝ)) (by norm_num : (10 : ℝ) ≤ 16)
    rw [hlog16] at h
    linarith [Real.log_two_lt_d9]
  have hlogmil : log 1000000 < 18 := by
    rw [show (1000000 : ℝ) = 10 ^ 6 by norm_num, log_pow]
    norm_num
    linarith
  have hs1000 : sqrt (1000000 : ℝ) = 1000 := by
    rw [show (1000000 : ℝ) = (1000 : ℝ) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hs := Real.sqrt_le_sqrt hx
  rw [hs1000] at hs
  have hs0 := sqrt_nonneg x
  have hsx := Real.mul_self_sqrt hx0.le
  have hb := Real.log_div_sqrt_antitoneOn
    (show (1000000 : ℝ) ∈ Set.Ici (exp 2) from he.le)
    (show x ∈ Set.Ici (exp 2) from he.le.trans hx) hx
  change log x / sqrt x ≤ log 1000000 / sqrt 1000000 at hb
  rw [hs1000] at hb
  have hlx : log x ≤ (18 / 1000 : ℝ) * sqrt x :=
    (div_le_iff₀ (by linarith : 0 < sqrt x)).mp
      (hb.trans (by linarith : log 1000000 / 1000 ≤ 18 / 1000))
  have hroot : 1000 * sqrt x ≤ x := by
    exact (mul_le_mul_of_nonneg_right hs hs0).trans_eq hsx
  have he1 : 2 * sqrt x * log x ≤ (36 / 1000 : ℝ) * x := by
    calc
      _ ≤ (2 * sqrt x) * ((18 / 1000 : ℝ) * sqrt x) :=
        mul_le_mul_of_nonneg_left hlx (by positivity)
      _ = (36 / 1000 : ℝ) * (sqrt x * sqrt x) := by ring
      _ = _ := by rw [hsx]
  have hlogadd : log (x + 2) ≤ (1 / 1000 : ℝ) * x := by
    have h := Real.log_le_log (by linarith : 0 < x + 2) (by linarith : x + 2 ≤ 2*x)
    rw [Real.log_mul (by norm_num) hx0.ne'] at h
    linarith [hroot, hlx, Real.log_two_lt_d9]
  have hlower : (x - 1) * (69 / 100 : ℝ) ≤ (x - 1) * log 2 :=
    mul_le_mul_of_nonneg_left (by linarith [Real.log_two_gt_d9]) (by linarith)
  linarith [Chebyshev.theta_ge' (show 1 ≤ x by linarith)]

theorem theta_upper (x : ℝ) (hx : 0 ≤ x) :
    Chebyshev.theta x ≤ (7 / 5 : ℝ) * x := by
  have h4 : log 4 = 2 * log 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, log_pow]
    norm_num
  refine (Chebyshev.theta_le_log4_mul_x hx).trans (mul_le_mul_of_nonneg_right ?_ hx)
  rw [h4]
  linarith [Real.log_two_lt_d9]

theorem theta_lower_262144 (x : ℝ) (hx : 262144 ≤ x) :
    (63 / 100 : ℝ) * x ≤ Chebyshev.theta x := by
  have hx0 : 0 < x := by linarith
  have he : exp 2 < 262144 := by
    have h := pow_lt_pow_left₀ Real.exp_one_lt_three (Real.exp_pos 1).le (by decide : 2 ≠ 0)
    rw [← Real.exp_nat_mul] at h
    norm_num at h
    linarith
  have hlog : log 262144 < (63 / 5 : ℝ) := by
    rw [show (262144 : ℝ) = 2 ^ 18 by norm_num, log_pow]
    norm_num
    linarith [Real.log_two_lt_d9]
  have hs512 : sqrt (262144 : ℝ) = 512 := by
    rw [show (262144 : ℝ) = (512 : ℝ) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hs := Real.sqrt_le_sqrt hx
  rw [hs512] at hs
  have hs0 := sqrt_nonneg x
  have hsx := Real.mul_self_sqrt hx0.le
  have hb := Real.log_div_sqrt_antitoneOn
    (show (262144 : ℝ) ∈ Set.Ici (exp 2) from he.le)
    (show x ∈ Set.Ici (exp 2) from he.le.trans hx) hx
  change log x / sqrt x ≤ log 262144 / sqrt 262144 at hb
  rw [hs512] at hb
  have hlx : log x ≤ (1 / 40 : ℝ) * sqrt x :=
    (div_le_iff₀ (by linarith : 0 < sqrt x)).mp
      (hb.trans (by linarith : log 262144 / 512 ≤ 1 / 40))
  have hroot : 512 * sqrt x ≤ x :=
    (mul_le_mul_of_nonneg_right hs hs0).trans_eq hsx
  have he1 : 2 * sqrt x * log x ≤ (1 / 20 : ℝ) * x := by
    calc
      _ ≤ (2 * sqrt x) * ((1 / 40 : ℝ) * sqrt x) :=
        mul_le_mul_of_nonneg_left hlx (by positivity)
      _ = (1 / 20 : ℝ) * (sqrt x * sqrt x) := by ring
      _ = _ := by rw [hsx]
  have hlogadd : log (x + 2) ≤ (1 / 1000 : ℝ) * x := by
    have h := Real.log_le_log (by linarith : 0 < x + 2) (by linarith : x + 2 ≤ 2*x)
    rw [Real.log_mul (by norm_num) hx0.ne'] at h
    linarith [hroot, hlx, Real.log_two_lt_d9]
  have hlower : (x - 1) * (69 / 100 : ℝ) ≤ (x - 1) * log 2 :=
    mul_le_mul_of_nonneg_left (by linarith [Real.log_two_gt_d9]) (by linarith)
  linarith [Chebyshev.theta_ge' (show 1 ≤ x by linarith)]

end A046675

namespace A046675

open Real Set Finset MeasureTheory
open scoped Interval

theorem saddleWeight_deriv (k : ℕ) {Y : ℝ} (hY : 0 < Y) (t : ℝ) :
    deriv (saddleWeight (k+1) Y) t =
      t^k * Real.exp (-t/Y) * ((k+1 : ℕ) * Y - t) / Y :=
  (saddleWeight_hasDerivAt k Y t hY).deriv

private theorem saddleWeight_mono (k : ℕ) {Y : ℝ} (hY : 0 < Y) :
    MonotoneOn (saddleWeight (k+1) Y) (Set.Icc 0 ((k+1 : ℕ)*Y)) := by
  apply monotoneOn_of_deriv_nonneg (convex_Icc _ _)
  · intro t _
    exact (saddleWeight_hasDerivAt k Y t hY).continuousAt.continuousWithinAt
  · intro t _
    exact (saddleWeight_hasDerivAt k Y t hY).differentiableAt.differentiableWithinAt
  · intro t ht
    rw [interior_Icc] at ht
    rw [saddleWeight_deriv k hY]
    exact div_nonneg (mul_nonneg (by positivity [ht.1.le]) (sub_nonneg.mpr ht.2.le)) hY.le

theorem saddleMoment_elementary_upper (k : ℕ) {Y : ℝ} (hY : 32768 ≤ Y) (N : ℕ) :
    (∑ p ∈ Nat.primesLE N, saddleWeight (k+1) Y p) ≤
      (3 * Y^(k+2) * Real.exp (-1) + (7/5) *
        (((k+1 : ℕ) * Y) * saddleWeight (k+1) Y ((k+1 : ℕ) * Y) +
          saddleMomentTail (k+1) Y ((k+1 : ℕ) * Y))) / Real.log Y := by
  have hY0 : 0 < Y := by linarith
  have hL : 0 < Real.log Y := Real.log_pos (by linarith)
  let c : ℝ := (k+1 : ℕ) * Y
  let B : ℝ := max (N : ℝ) c
  have hYc : Y ≤ c := by
    apply le_mul_of_one_le_left hY0.le
    exact_mod_cast (by omega : 1 ≤ k+1)
  have hcB : c ≤ B := le_max_right _ _
  have hYB := hYc.trans hcB
  have hN : N ≤ ⌊B⌋₊ := by
    exact (Nat.le_floor_iff (by linarith : 0 ≤ B)).mpr (le_max_left _ _)
  let f := saddleWeight (k+1) Y
  have hderiv (t : ℝ) := saddleWeight_hasDerivAt k Y t hY0
  have hcon : Continuous (deriv f) := by
    have hd : deriv f = fun t : ℝ =>
        t^k * Real.exp (-t/Y) * ((k+1 : ℕ) * Y - t) / Y :=
      funext (fun t => (hderiv t).deriv)
    rw [hd]
    fun_prop
  have hsmall :
      (∑ p ∈ (Nat.primesLE N).filter (fun p => p ≤ ⌊Y⌋₊), f p) ≤
        3 * Y^(k+2) * Real.exp (-1) / Real.log Y := by
    have hs : (Nat.primesLE N).filter (fun p => p ≤ ⌊Y⌋₊) ⊆ Nat.primesLE ⌊Y⌋₊ := by
      intro p hp
      obtain ⟨hp, hy⟩ := Finset.mem_filter.mp hp
      exact Nat.mem_primesLE.mpr ⟨hy, (Nat.mem_primesLE.mp hp).2⟩
    have hterm (p : ℕ) (hp : p ∈ (Nat.primesLE N).filter (fun p => p ≤ ⌊Y⌋₊)) :
        f p ≤ f Y := by
      have hy := (Nat.le_floor_iff hY0.le).mp (Finset.mem_filter.mp hp).2
      exact saddleWeight_mono k hY0 ⟨by positivity, hy.trans hYc⟩ ⟨hY0.le,hYc⟩ hy
    have hcount := Finset.card_le_card hs
    rw [Nat.primesLE_card_eq_primeCounting] at hcount
    have hcount' : (((Nat.primesLE N).filter (fun p => p ≤ ⌊Y⌋₊)).card : ℝ) ≤
        3 * Y / Real.log Y := (by exact_mod_cast hcount :
          (((Nat.primesLE N).filter (fun p => p ≤ ⌊Y⌋₊)).card : ℝ) ≤ Nat.primeCounting ⌊Y⌋₊).trans
            (primeCounting_le_three Y hY)
    calc
      _ ≤ ∑ p ∈ (Nat.primesLE N).filter (fun p => p ≤ ⌊Y⌋₊), f Y :=
        Finset.sum_le_sum hterm
      _ = _ := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (3 * Y / Real.log Y) * f Y :=
        mul_le_mul_of_nonneg_right hcount' (saddleWeight_nonneg _ hY0.le)
      _ = _ := by
        simp only [f, saddleWeight, show -Y/Y = -1 by field_simp [hY0.ne'], pow_succ]
        ring
  have hlarge :
      (∑ p ∈ (Nat.primesLE N).filter (fun p => ¬ p ≤ ⌊Y⌋₊), f p) ≤
        (7/5) * (c * f c + saddleMomentTail (k+1) Y c) / Real.log Y := by
    apply (le_div_iff₀ hL).mpr
    rw [Finset.sum_mul]
    have hs : (Nat.primesLE N).filter (fun p => ¬ p ≤ ⌊Y⌋₊) ⊆
        (Finset.Ioc ⌊Y⌋₊ ⌊B⌋₊).filter Nat.Prime := by
      intro p hp
      obtain ⟨hp, hpy⟩ := Finset.mem_filter.mp hp
      obtain ⟨hpN, hpp⟩ := Nat.mem_primesLE.mp hp
      exact Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨lt_of_not_ge hpy, hpN.trans hN⟩, hpp⟩
    calc
      _ ≤ ∑ p ∈ (Nat.primesLE N).filter (fun p => ¬ p ≤ ⌊Y⌋₊), f p * Real.log p := by
        apply Finset.sum_le_sum
        intro p hp
        apply mul_le_mul_of_nonneg_left _ (saddleWeight_nonneg _ (by positivity : 0 ≤ (p : ℝ)))
        apply Real.log_le_log hY0
        have hpy := (Finset.mem_filter.mp hp).2
        exact le_of_lt ((Nat.floor_lt hY0.le).mp (lt_of_not_ge hpy))
      _ ≤ ∑ p ∈ (Finset.Ioc ⌊Y⌋₊ ⌊B⌋₊).filter Nat.Prime, f p * Real.log p :=
        Finset.sum_le_sum_of_subset_of_nonneg hs (fun p _ _ =>
          mul_nonneg (saddleWeight_nonneg _ (by positivity : 0 ≤ (p : ℝ))) (Real.log_natCast_nonneg p))
      _ = ∑ p ∈ Finset.Ioc ⌊Y⌋₊ ⌊B⌋₊, f p * thetaWeight p := by
        rw [Finset.sum_filter]
        apply Finset.sum_congr rfl
        intro p _
        by_cases hp : p.Prime <;> simp [thetaWeight, hp]
      _ ≤ (7/5) * (c * f c + ∫ t in c..B, f t) := by
        refine theta_abel_upper hY0.le hYc hcB (fun t _ => (hderiv t).differentiableAt)
          hcon.continuousOn (saddleWeight_nonneg _ hY0.le)
          (saddleWeight_nonneg _ (by linarith)) ?_ ?_ ?_
        · intro t ht
          rw [show deriv f t = _ from (hderiv t).deriv]
          exact div_nonneg (mul_nonneg (by positivity [hY0.le.trans ht.1])
            (sub_nonneg.mpr ht.2)) hY0.le
        · intro t ht
          rw [show deriv f t = _ from (hderiv t).deriv]
          exact div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos
            (by positivity [hY0.le.trans (hYc.trans ht.1)]) (sub_nonpos.mpr ht.1)) hY0.le
        · intro t ht
          exact theta_upper t (hY0.le.trans (hYc.trans ht.1))
      _ ≤ _ := mul_le_mul_of_nonneg_left
        (add_le_add_right (saddleWeight_integral_upper hY0 (hY0.le.trans hYc) hcB (k+1)) _)
        (by norm_num)
  rw [← Finset.sum_filter_add_sum_filter_not (s := Nat.primesLE N) (p := fun p => p ≤ ⌊Y⌋₊) (f := fun p => f p)]
  exact (add_le_add hsmall hlarge).trans_eq (by ring)

end A046675

namespace A046675

private theorem exp_neg_certificate (k : ℕ) :
    Real.exp (-(k : ℝ)) ≤ (1000/2718 : ℝ)^k := by
  rw [Real.exp_neg, show (k : ℝ) = (k : ℝ) * 1 by ring, Real.exp_nat_mul, ← inv_pow]
  apply pow_le_pow_left₀ (by positivity) _ k
  rw [show (1000/2718 : ℝ) = (2718/1000 : ℝ)⁻¹ by norm_num]
  exact (inv_le_inv₀ (by positivity) (by positivity)).2 (by linarith [Real.exp_one_gt_d9])

theorem saddleMoment2_upper {Y : ℝ} (hY : 32768 ≤ Y) (N : ℕ) :
    (∑ p ∈ Nat.primesLE N, saddleWeight 2 Y p) ≤ 5 * Y^3 / Real.log Y := by
  have hy : 0 < Y := by linarith
  have hlog : 0 ≤ Real.log Y := Real.log_nonneg (by linarith)
  have h := saddleMoment_elementary_upper 1 hY N
  norm_num at h
  rw [saddleWeight_total2 hy] at h
  apply h.trans
  apply div_le_div_of_nonneg_right _ hlog
  calc
    _ = (3 * Real.exp (-1) + (7/5) * 18 * Real.exp (-2)) * Y^3 := by ring
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      have h₁ := exp_neg_certificate 1
      have hj := exp_neg_certificate 2
      norm_num at h₁ hj
      linarith

theorem saddleMoment3_upper {Y : ℝ} (hY : 32768 ≤ Y) (N : ℕ) :
    (∑ p ∈ Nat.primesLE N, saddleWeight 3 Y p) ≤ 13 * Y^4 / Real.log Y := by
  have hy : 0 < Y := by linarith
  have hlog : 0 ≤ Real.log Y := Real.log_nonneg (by linarith)
  have h := saddleMoment_elementary_upper 2 hY N
  norm_num at h
  rw [saddleWeight_total3 hy] at h
  apply h.trans
  apply div_le_div_of_nonneg_right _ hlog
  calc
    _ = (3 * Real.exp (-1) + (7/5) * 159 * Real.exp (-3)) * Y^4 := by ring
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      have h₁ := exp_neg_certificate 1
      have hj := exp_neg_certificate 3
      norm_num at h₁ hj
      linarith

theorem saddleMoment4_upper {Y : ℝ} (hY : 32768 ≤ Y) (N : ℕ) :
    (∑ p ∈ Nat.primesLE N, saddleWeight 4 Y p) ≤ 49 * Y^5 / Real.log Y := by
  have hy : 0 < Y := by linarith
  have hlog : 0 ≤ Real.log Y := Real.log_nonneg (by linarith)
  have h := saddleMoment_elementary_upper 3 hY N
  norm_num at h
  rw [saddleWeight_total4 hy] at h
  apply h.trans
  apply div_le_div_of_nonneg_right _ hlog
  calc
    _ = (3 * Real.exp (-1) + (7/5) * 1848 * Real.exp (-4)) * Y^5 := by ring
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      have h₁ := exp_neg_certificate 1
      have hj := exp_neg_certificate 4
      norm_num at h₁ hj
      linarith

end A046675

namespace A046675

open Real Finset

structure VarianceLayer where
  lo : ℕ
  hi : ℕ
  weight : ℕ
  deriving Inhabited

noncomputable def logisticWeight (r : ℝ) : ℝ := r / (1+r)^2

theorem logisticWeight_mono {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 1) :
    logisticWeight a ≤ logisticWeight b := by
  unfold logisticWeight
  have hb0 := ha.trans hab
  apply (div_le_div_iff₀ (pow_pos (by linarith) 2) (pow_pos (by linarith) 2)).mpr
  have h : 0 ≤ 1-a*b := by
    apply sub_nonneg.mpr
    calc
      a*b ≤ 1*b := mul_le_mul_of_nonneg_right (hab.trans hb) hb0
      _ ≤ 1 := by simpa
  nlinarith only [mul_nonneg (sub_nonneg.mpr hab) h]

noncomputable def varianceShape (s : ℝ) : ℝ :=
  s^2 * logisticWeight (Real.exp (-s))

def layerCellWeight (rows : List VarianceLayer) (k : ℕ) : ℕ :=
  ∑ i ∈ Finset.range rows.length,
    if rows[i]!.lo ≤ k ∧ k < rows[i]!.hi then rows[i]!.weight else 0

noncomputable def layerProfile (rows : List VarianceLayer) (s : ℝ) : ℝ :=
  ∑ i ∈ Finset.range rows.length,
    if (rows[i]!.lo : ℝ) / 64 < s ∧ s ≤ (rows[i]!.hi : ℝ) / 64
      then (rows[i]!.weight : ℝ) / 100 else 0

def layerCellCheck (rows : List VarianceLayer) (k : ℕ) : Bool :=
  let p := 63^(k+1)
  let q := 64^(k+1)
  decide (layerCellWeight rows k * 4096 * (p+q)^2 ≤ 100 * k^2 * p * q)

theorem layerCellCheck_sound (rows : List VarianceLayer) (k : ℕ)
    (h : layerCellCheck rows k = true) {s : ℝ}
    (hlo : (k : ℝ)/64 < s) (hhi : s ≤ ((k+1 : ℕ) : ℝ)/64) :
    layerProfile rows s ≤ varianceShape s := by
  let p : ℝ := 63^(k+1)
  let q : ℝ := 64^(k+1)
  have hp : 0 < p := by dsimp [p]; positivity
  have hq : 0 < q := by dsimp [q]; positivity
  have hs : 0 ≤ s := (show 0 ≤ (k : ℝ)/64 by positivity).trans hlo.le
  have hsum : layerProfile rows s = (layerCellWeight rows k : ℝ) / 100 := by
    unfold layerProfile layerCellWeight
    push_cast
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    let a := rows[i]!.lo
    let b := rows[i]!.hi
    change (if (a : ℝ)/64 < s ∧ s ≤ (b : ℝ)/64 then _ else _) =
      (if a ≤ k ∧ k < b then _ else _) / 100
    have he : ((a : ℝ)/64 < s ∧ s ≤ (b : ℝ)/64) ↔ (a ≤ k ∧ k < b) := by
      constructor
      · rintro ⟨ha,hb⟩
        constructor
        · by_contra! hn
          have hc : (k : ℝ)+1 ≤ a := by exact_mod_cast hn
          push_cast at hhi
          linarith
        · by_contra! hn
          have hc : (b : ℝ) ≤ k := by exact_mod_cast hn
          linarith
      · rintro ⟨ha,hb⟩
        have hac : (a : ℝ) ≤ k := by exact_mod_cast ha
        have hbc : (k : ℝ)+1 ≤ b := by exact_mod_cast hb
        push_cast at hhi
        exact ⟨by linarith, by linarith⟩
    by_cases h : a ≤ k ∧ k < b
    · simp only [if_pos h, if_pos (he.mpr h)]
    · simp only [if_neg h, if_neg (fun ht => h (he.mp ht)), zero_div]
  rw [hsum]
  have hh : (layerCellWeight rows k : ℝ)*4096*(p+q)^2 ≤ 100*(k : ℝ)^2*p*q := by
    rw [layerCellCheck, decide_eq_true_eq] at h
    dsimp [p, q]
    exact_mod_cast h
  have hgeom : p/q ≤ Real.exp (-s) := by
    calc
      _ = (63/64 : ℝ)^(k+1) := by simp [p, q, div_pow]
      _ ≤ Real.exp (-(1/64 : ℝ))^(k+1) :=
        pow_le_pow_left₀ (by positivity) (by linarith [Real.add_one_le_exp (-(1/64 : ℝ))]) _
      _ = Real.exp (-(((k+1 : ℕ) : ℝ)/64)) := by rw [← Real.exp_nat_mul]; congr 1; ring
      _ ≤ _ := Real.exp_le_exp.mpr (neg_le_neg hhi)
  have hlog := logisticWeight_mono (show 0 ≤ p/q by positivity) hgeom
    (Real.exp_le_one_iff.mpr (by linarith))
  have hde : logisticWeight (p/q) = p*q/(p+q)^2 := by
    unfold logisticWeight
    field_simp
    <;> ring
  have hl : (layerCellWeight rows k : ℝ) / 100 ≤ ((k : ℝ)/64)^2 * logisticWeight (p/q) := by
    rw [hde]
    have hn : ((k : ℝ)/64)^2 * (p*q/(p+q)^2) = ((k : ℝ)^2*p*q)/(4096*(p+q)^2) := by
      field_simp <;> ring
    rw [hn]
    exact (div_le_div_iff₀ (by norm_num) (by positivity)).mpr (by linarith only [hh])
  unfold varianceShape
  exact hl.trans (mul_le_mul
    (pow_le_pow_left₀ (by positivity) hlo.le 2) hlog
    (by unfold logisticWeight; positivity) (by positivity))

def allLayerCells (rows : List VarianceLayer) (limit : ℕ) : Bool :=
  (List.range (64*limit)).all (layerCellCheck rows)

theorem allLayerCells_sound (rows : List VarianceLayer) (limit : ℕ)
    (h : allLayerCells rows limit = true) {s : ℝ} (hpos : 0 < s) (hle : s ≤ limit) :
    layerProfile rows s ≤ varianceShape s := by
  let n := ⌈64*s⌉₊
  have hn : 0 < n := Nat.lt_ceil.mpr (by norm_num; positivity)
  have hlim : n ≤ 64*limit := Nat.ceil_le.mpr (by push_cast; linarith)
  let k := n-1
  have hk : k < n := by omega
  have he : k+1 = n := by omega
  have hlo : (k : ℝ)/64 < s := by
    have := Nat.lt_ceil.mp hk
    linarith
  have hhi : s ≤ ((k+1 : ℕ) : ℝ)/64 := by
    rw [he]
    have := Nat.le_ceil (64*s)
    linarith
  have hc : layerCellCheck rows k = true :=
    (List.all_eq_true.mp h) k (List.mem_range.mpr (hk.trans_le hlim))
  exact layerCellCheck_sound rows k hc hlo hhi

end A046675

namespace A046675

open Real Finset

noncomputable def variancePrimeSet (Y : ℝ) (d : ℕ) : Finset ℕ :=
  (Nat.primesLE ⌊(d : ℝ)*Y⌋₊).filter (fun p => 2 < p)

noncomputable def varianceAt (Y : ℝ) (p : ℕ) : ℝ :=
  (p : ℝ)^2 * logisticWeight (Real.exp (-(p : ℝ)/Y))

noncomputable def varianceThrough (Y : ℝ) (d : ℕ) : ℝ :=
  ∑ p ∈ variancePrimeSet Y d, varianceAt Y p

private theorem log_prime_band {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) :
    (∑ p ∈ Nat.primesLE ⌊b⌋₊ \ Nat.primesLE ⌊a⌋₊, Real.log p) =
      Chebyshev.theta b - Chebyshev.theta a := by
  rw [Chebyshev.theta_eq_sum_primesLE, Chebyshev.theta_eq_sum_primesLE]
  have h := Finset.sum_sdiff (f := fun p : ℕ => Real.log p)
    (Nat.primesLE_mono (Nat.floor_le_floor hab))
  linarith

private theorem mem_prime_band {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) {p : ℕ} :
    p ∈ Nat.primesLE ⌊b⌋₊ \ Nat.primesLE ⌊a⌋₊ ↔ a < p ∧ (p : ℝ) ≤ b ∧ p.Prime := by
  simp only [Finset.mem_sdiff, Nat.mem_primesLE, Nat.le_floor_iff hb, Nat.le_floor_iff ha]
  constructor
  · rintro ⟨⟨hpb,hp⟩,hpa⟩
    exact ⟨lt_of_not_ge (fun h => hpa ⟨h,hp⟩), hpb, hp⟩
  · rintro ⟨hpa,hpb,hp⟩
    exact ⟨⟨hpb,hp⟩, fun h => hpa.not_ge h.1⟩

private theorem layer_mass {Y : ℝ} (hY : 0 < Y) (d : ℕ) (r : VarianceLayer)
    (hlo : 2 ≤ ((r.lo : ℝ)/64)*Y) (hab : r.lo ≤ r.hi) (hhi : r.hi ≤ 64*d) :
    (∑ p ∈ variancePrimeSet Y d,
      (if (r.lo : ℝ)/64 < (p : ℝ)/Y ∧ (p : ℝ)/Y ≤ (r.hi : ℝ)/64
        then (r.weight : ℝ)/100 else 0) * Real.log p) =
      (r.weight : ℝ)/100 *
        (Chebyshev.theta (((r.hi : ℝ)/64)*Y) - Chebyshev.theta (((r.lo : ℝ)/64)*Y)) := by
  let a : ℝ := ((r.lo : ℝ)/64)*Y
  let b : ℝ := ((r.hi : ℝ)/64)*Y
  have ha : 0 ≤ a := (by norm_num : (0 : ℝ) ≤ 2).trans hlo
  have hab' : a ≤ b := by
    dsimp [a, b]
    exact mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right (by exact_mod_cast hab) (by norm_num)) hY.le
  have hb : 0 ≤ b := ha.trans hab'
  have hbd : b ≤ (d : ℝ)*Y := by
    apply mul_le_mul_of_nonneg_right _ hY.le
    have hc : (r.hi : ℝ) ≤ 64*(d : ℝ) := by exact_mod_cast hhi
    linarith
  have hset : (variancePrimeSet Y d).filter (fun p : ℕ =>
      (r.lo : ℝ)/64 < (p : ℝ)/Y ∧ (p : ℝ)/Y ≤ (r.hi : ℝ)/64) =
        Nat.primesLE ⌊b⌋₊ \ Nat.primesLE ⌊a⌋₊ := by
    ext p
    have hd : 0 ≤ (d : ℝ)*Y := by positivity
    rw [mem_prime_band ha hb]
    simp only [Finset.mem_filter, variancePrimeSet, Nat.mem_primesLE, Nat.le_floor_iff hd,
      lt_div_iff₀ hY, div_le_iff₀ hY]
    constructor
    · rintro ⟨⟨⟨_, hpp⟩, _⟩, hap, hpb⟩
      exact ⟨hap, hpb, hpp⟩
    · rintro ⟨hap, hpb, hpp⟩
      have hp : (2 : ℝ) < (p : ℝ) := hlo.trans_lt hap
      exact ⟨⟨⟨hpb.trans hbd, hpp⟩, by exact_mod_cast hp⟩, hap, hpb⟩
  have hsum : (∑ p ∈ variancePrimeSet Y d,
      (if (r.lo : ℝ)/64 < (p : ℝ)/Y ∧ (p : ℝ)/Y ≤ (r.hi : ℝ)/64
        then (r.weight : ℝ)/100 else 0) * Real.log p) =
      ∑ p ∈ (variancePrimeSet Y d).filter (fun p : ℕ =>
        (r.lo : ℝ)/64 < (p : ℝ)/Y ∧ (p : ℝ)/Y ≤ (r.hi : ℝ)/64),
        (r.weight : ℝ)/100 * Real.log p := by
    rw [Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro p _
    split <;> simp_all
  rw [hsum, hset, ← Finset.mul_sum, log_prime_band ha hab']

theorem variance_layers_bound {Y : ℝ} (hY : 0 < Y) (d : ℕ)
    (rows : List VarianceLayer) (hrows : allLayerCells rows d = true)
    (hlo : ∀ i < rows.length, 2 ≤ ((rows[i]!.lo : ℝ)/64)*Y)
    (hab : ∀ i < rows.length, rows[i]!.lo ≤ rows[i]!.hi)
    (hhi : ∀ i < rows.length, rows[i]!.hi ≤ 64*d) :
    Y^2 * (∑ i ∈ Finset.range rows.length, (rows[i]!.weight : ℝ)/100 *
      (Chebyshev.theta (((rows[i]!.hi : ℝ)/64)*Y) -
        Chebyshev.theta (((rows[i]!.lo : ℝ)/64)*Y))) ≤
      Real.log ((d : ℝ)*Y) * varianceThrough Y d := by
  have hsum : (∑ i ∈ Finset.range rows.length, (rows[i]!.weight : ℝ)/100 *
      (Chebyshev.theta (((rows[i]!.hi : ℝ)/64)*Y) -
        Chebyshev.theta (((rows[i]!.lo : ℝ)/64)*Y))) =
      ∑ p ∈ variancePrimeSet Y d, layerProfile rows ((p : ℝ)/Y) * Real.log p := by
    unfold layerProfile
    simp_rw [Finset.sum_mul]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i hi => (layer_mass hY d rows[i]!
      (hlo i (Finset.mem_range.mp hi)) (hab i (Finset.mem_range.mp hi))
      (hhi i (Finset.mem_range.mp hi))).symm
  rw [hsum, varianceThrough, Finset.mul_sum, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro p hp
  have hnd := (Finset.mem_filter.mp hp).1
  have hpp := (Nat.mem_primesLE.mp hnd).2
  have hcast : 0 < (p : ℝ) := by exact_mod_cast hpp.pos
  have hd : 0 ≤ (d : ℝ)*Y := by positivity
  have hpd : (p : ℝ) ≤ (d : ℝ)*Y :=
    (Nat.le_floor_iff hd).mp (Nat.mem_primesLE.mp hnd).1
  have hpd' : (p : ℝ)/Y ≤ d := (div_le_iff₀ hY).mpr hpd
  have hshape := allLayerCells_sound rows d hrows (div_pos hcast hY) hpd'
  have hEq : Y^2 * varianceShape ((p : ℝ)/Y) = varianceAt Y p := by
    unfold varianceShape varianceAt
    rw [neg_div]
    field_simp
  calc
    _ ≤ Y^2 * (varianceShape ((p : ℝ)/Y) * Real.log p) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hshape (Real.log_natCast_nonneg p))
        (sq_nonneg Y)
    _ = Real.log p * varianceAt Y p := by rw [← hEq]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (Real.log_le_log hcast hpd) (by
      unfold varianceAt logisticWeight
      positivity)

end A046675

namespace A046675

open Real Finset

theorem varianceThrough_nonneg {Y : ℝ} (d : ℕ) : 0 ≤ varianceThrough Y d := by
  unfold varianceThrough
  exact Finset.sum_nonneg (by
    intro p _
    unfold varianceAt logisticWeight
    positivity)

theorem variance_layers_normalized {Y : ℝ} (hY : 1 < Y) (d : ℕ) (hd : 0 < d)
    (rows : List VarianceLayer) (hrows : allLayerCells rows d = true)
    (hlo : ∀ i < rows.length, 2 ≤ ((rows[i]!.lo : ℝ)/64)*Y)
    (hab : ∀ i < rows.length, rows[i]!.lo ≤ rows[i]!.hi)
    (hhi : ∀ i < rows.length, rows[i]!.hi ≤ 64*d)
    (m j : ℕ) (hm : 0 < m) (hYlog : (m : ℝ)*log 2 ≤ log Y)
    (hlogd : log d = (j : ℝ)*log 2) (C lower upper : ℝ)
    (hlower : ∀ i < rows.length, (lower*(rows[i]!.hi : ℝ)/64)*Y ≤
      Chebyshev.theta (((rows[i]!.hi : ℝ)/64)*Y))
    (hupper : ∀ i < rows.length, Chebyshev.theta (((rows[i]!.lo : ℝ)/64)*Y) ≤
      (upper*(rows[i]!.lo : ℝ)/64)*Y)
    (hcoef : C*((m + (j : ℝ))/m) ≤ ∑ i ∈ Finset.range rows.length,
      ((rows[i]!.weight : ℝ)/100) * (lower*(rows[i]!.hi : ℝ)/64 - upper*(rows[i]!.lo : ℝ)/64)) :
    C * Y^3 / Real.log Y ≤ varianceThrough Y d := by
  have hY0 : 0 < Y := by linarith
  have hm0 : 0 < (m : ℝ) := by exact_mod_cast hm
  let R : ℝ := (m + (j : ℝ))/m
  have hR : 0 < R := by dsimp [R]; positivity
  have hlog : log ((d : ℝ)*Y) ≤ R * log Y := by
    rw [Real.log_mul (by exact_mod_cast hd.ne') hY0.ne', hlogd]
    dsimp [R]
    have hJ := mul_le_mul_of_nonneg_left hYlog (by positivity : 0 ≤ (j : ℝ))
    rw [div_mul_eq_mul_div]
    exact (le_div_iff₀ hm0).mpr (by nlinarith)
  have lowerSum : C*R*Y ≤ ∑ i ∈ Finset.range rows.length, ((rows[i]!.weight : ℝ)/100) *
      (Chebyshev.theta (((rows[i]!.hi : ℝ)/64)*Y) -
        Chebyshev.theta (((rows[i]!.lo : ℝ)/64)*Y)) := by
    apply (mul_le_mul_of_nonneg_right hcoef hY0.le).trans
    rw [Finset.sum_mul]
    apply Finset.sum_le_sum
    intro i hi
    have hi' := Finset.mem_range.mp hi
    rw [mul_assoc, sub_mul]
    exact mul_le_mul_of_nonneg_left
      (sub_le_sub (hlower i hi') (hupper i hi')) (by positivity)
  have hvol := variance_layers_bound hY0 d rows hrows hlo hab hhi
  apply (div_le_iff₀ (log_pos hY)).mpr
  apply le_of_mul_le_mul_right _ hR
  calc
    (C*Y^3)*R = Y^2 * (C*R*Y) := by ring
    _ ≤ _ := (mul_le_mul_of_nonneg_left lowerSum (sq_nonneg Y)).trans hvol
    _ ≤ (R * log Y) * varianceThrough Y d := mul_le_mul_of_nonneg_right hlog (varianceThrough_nonneg d)
    _ = _ := by ring

end A046675

namespace A046675

def smallCompositeMask : ℕ := 481395976886971544487112030381632728748607946667798043901013569490005716538238018862342047889989404178163952509437825744977414471856141129753582142786919059963422720260287793538391755160753932314469034913367260424902766592514143329335136714922592985627044703876274815133597717320449328930001381238945058162949996806723386869208741333560098593817464727772454936169601631835191556365871443058910770904985197254770307056562278292354231113945846534058615608125537029965370223654518778232996828820859830102675595891091456842651716146262762701064307413545493158342748125201860936333578372150416568841039665934195101661476796353692681928405942851305959468691856814852403990843345263932198401029747688002091432173144006378815652189510184105795225331947323951513702306200443833862086662104289105556602780549218484343167839690603772327300971953156829204112264585128329358530980039409435163445566276456873979631782405108041572944777599367531966634250099364891316186914492184190656228873166367455398935272604833097837697020219449696314788528352438760628046598424612107909764606982648598967990666542963698996897516641968608952536326485574041537227487122194983919292470564564706558008253033945988221576939380843072807794995990100325714546244023764

set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem smallCompositeMask_eq : smallCompositeMask = thetaSieveMask 2 4095 := by
  decide +kernel

def smallPrimeDivisors : List ℕ := [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199, 211, 223, 227, 229, 233, 239, 241, 251, 257, 263, 269, 271, 277, 281, 283, 293, 307, 311, 313, 317, 331, 337, 347, 349, 353, 359, 367, 373, 379, 383, 389, 397, 401, 409, 419, 421, 431, 433, 439, 443, 449, 457, 461, 463, 467, 479, 487, 491, 499, 503, 509, 521, 523, 541, 547, 557, 563, 569, 571, 577, 587, 593, 599, 601, 607, 613, 617, 619, 631, 641, 643, 647, 653, 659, 661, 673, 677, 683, 691, 701, 709, 719, 727, 733, 739, 743, 751, 757, 761, 769, 773, 787, 797, 809, 811, 821, 823, 827, 829, 839, 853, 857, 859, 863, 877, 881, 883, 887, 907, 911, 919, 929, 937, 941, 947, 953, 967, 971, 977, 983, 991, 997, 1009, 1013, 1019, 1021, 1031, 1033, 1039, 1049, 1051, 1061, 1063, 1069, 1087, 1091, 1093, 1097, 1103, 1109, 1117, 1123, 1129, 1151, 1153, 1163, 1171, 1181, 1187, 1193, 1201, 1213, 1217, 1223, 1229, 1231, 1237, 1249, 1259, 1277, 1279, 1283, 1289, 1291, 1297, 1301, 1303, 1307, 1319, 1321, 1327, 1361, 1367, 1373, 1381, 1399, 1409, 1423, 1427, 1429, 1433, 1439, 1447, 1451, 1453, 1459, 1471, 1481, 1483, 1487, 1489, 1493, 1499, 1511, 1523, 1531, 1543, 1549, 1553, 1559, 1567, 1571, 1579, 1583, 1597, 1601, 1607, 1609, 1613, 1619, 1621, 1627, 1637, 1657, 1663, 1667, 1669, 1693, 1697, 1699, 1709, 1721, 1723, 1733, 1741, 1747, 1753, 1759, 1777, 1783, 1787, 1789, 1801, 1811, 1823, 1831, 1847, 1861, 1867, 1871, 1873, 1877, 1879, 1889, 1901, 1907, 1913, 1931, 1933, 1949, 1951, 1973, 1979, 1987, 1993, 1997, 1999, 2003, 2011, 2017, 2027, 2029, 2039, 2053, 2063, 2069, 2081, 2083, 2087, 2089, 2099, 2111, 2113, 2129, 2131, 2137, 2141, 2143, 2153, 2161, 2179, 2203, 2207, 2213, 2221, 2237, 2239, 2243, 2251, 2267, 2269, 2273, 2281, 2287, 2293, 2297, 2309, 2311, 2333, 2339, 2341, 2347, 2351, 2357, 2371, 2377, 2381, 2383, 2389, 2393, 2399, 2411, 2417, 2423, 2437, 2441, 2447, 2459, 2467, 2473, 2477, 2503, 2521, 2531, 2539, 2543, 2549, 2551, 2557, 2579, 2591, 2593, 2609, 2617, 2621, 2633, 2647, 2657, 2659, 2663, 2671, 2677, 2683, 2687, 2689, 2693, 2699, 2707, 2711, 2713, 2719, 2729, 2731, 2741, 2749, 2753, 2767, 2777, 2789, 2791, 2797, 2801, 2803, 2819, 2833, 2837, 2843, 2851, 2857, 2861, 2879, 2887, 2897, 2903, 2909, 2917, 2927, 2939, 2953, 2957, 2963, 2969, 2971, 2999, 3001, 3011, 3019, 3023, 3037, 3041, 3049, 3061, 3067, 3079, 3083, 3089, 3109, 3119, 3121, 3137, 3163, 3167, 3169, 3181, 3187, 3191, 3203, 3209, 3217, 3221, 3229, 3251, 3253, 3257, 3259, 3271, 3299, 3301, 3307, 3313, 3319, 3323, 3329, 3331, 3343, 3347, 3359, 3361, 3371, 3373, 3389, 3391, 3407, 3413, 3433, 3449, 3457, 3461, 3463, 3467, 3469, 3491, 3499, 3511, 3517, 3527, 3529, 3533, 3539, 3541, 3547, 3557, 3559, 3571, 3581, 3583, 3593, 3607, 3613, 3617, 3623, 3631, 3637, 3643, 3659, 3671, 3673, 3677, 3691, 3697, 3701, 3709, 3719, 3727, 3733, 3739, 3761, 3767, 3769, 3779, 3793, 3797, 3803, 3821, 3823, 3833, 3847, 3851, 3853, 3863, 3877, 3881, 3889, 3907, 3911, 3917, 3919, 3923, 3929, 3931, 3943, 3947, 3967, 3989, 4001, 4003, 4007, 4013, 4019, 4021, 4027, 4049, 4051, 4057, 4073, 4079, 4091, 4093]

theorem smallPrimeDivisors_eq : smallPrimeDivisors =
    ((List.range 4095).filter (fun i => !(smallCompositeMask.testBit i))).map (· + 2) := by
  decide +kernel

theorem mem_smallPrimeDivisors {p : ℕ} :
    p ∈ smallPrimeDivisors ↔ p.Prime ∧ p ≤ 4096 := by
  rw [smallPrimeDivisors_eq, List.mem_map]
  constructor
  · rintro ⟨i, hi, rfl⟩
    rw [List.mem_filter, List.mem_range, Bool.not_eq_true'] at hi
    obtain ⟨hi, hm⟩ := hi
    have hp : (2 + i).Prime := by
      by_contra hn
      have h := (thetaSieveMask_testBit (a := 2) (by decide)).mpr ⟨hi, hn⟩
      rw [← smallCompositeMask_eq, hm] at h
      contradiction
    exact ⟨by simpa only [Nat.add_comm] using hp, by omega⟩
  · rintro ⟨hp, hcap⟩
    have hp2 := hp.two_le
    have he : p - 2 + 2 = p := by omega
    refine ⟨p - 2, List.mem_filter.mpr ⟨List.mem_range.mpr (by omega), ?_⟩, he⟩
    rw [Bool.not_eq_true', smallCompositeMask_eq, ← Bool.not_eq_true,
      thetaSieveMask_testBit (a := 2) (by decide)]
    simpa [show 2 + (p - 2) = p by omega] using (fun _ : p - 2 < 4095 => hp)

def primeDivisorMask (a width : ℕ) : List ℕ → ℕ
  | [] => 0
  | p :: ps =>
    if p*p < a+width then thetaMultipleMask a width p ||| primeDivisorMask a width ps else
      primeDivisorMask a width ps

theorem primeDivisorMask_testBit {a width i : ℕ} (ha : 0 < a)
    (ps : List ℕ) (hps : ∀ p ∈ ps, 0 < p) :
    (primeDivisorMask a width ps).testBit i = true ↔
      i < width ∧ ∃ p ∈ ps, p*p ≤ a+i ∧ p ∣ a+i := by
  induction ps with
  | nil => simp [primeDivisorMask]
  | cons p ps ih =>
    have hp := hps p (List.mem_cons_self ..)
    have ht : ∀ q ∈ ps, 0 < q := fun q hq => hps q (List.mem_cons_of_mem _ hq)
    rw [primeDivisorMask]
    split
    · rw [Nat.testBit_or, Bool.or_eq_true, thetaMultipleMask_testBit ha hp, ih ht]
      simp only [List.mem_cons]
      constructor
      · rintro (⟨hw, hsq, hd⟩ | ⟨hw, q, hq, hsq, hd⟩)
        · exact ⟨hw, p, Or.inl rfl, hsq, hd⟩
        · exact ⟨hw, q, Or.inr hq, hsq, hd⟩
      · rintro ⟨hw, q, rfl | hq, hsq, hd⟩
        · exact Or.inl ⟨hw, hsq, hd⟩
        · exact Or.inr ⟨hw, q, hq, hsq, hd⟩
    · rename_i hsq
      rw [ih ht]
      constructor
      · rintro ⟨hw, q, hq, hs, hd⟩
        exact ⟨hw, q, List.mem_cons_of_mem _ hq, hs, hd⟩
      · rintro ⟨hw, q, hq, hs, hd⟩
        have hq' := List.mem_cons.mp hq
        rcases hq' with rfl | hq'
        · omega
        · exact ⟨hw, q, hq', hs, hd⟩

theorem primeDivisorMask_eq {a width : ℕ} (ha : 2 ≤ a) (hcap : a+width ≤ 2^24+1) :
    primeDivisorMask a width smallPrimeDivisors = thetaSieveMask a width := by
  apply Nat.eq_of_testBit_eq
  intro i
  apply Bool.eq_iff_iff.mpr
  rw [primeDivisorMask_testBit (by omega) _ (fun p hp => (mem_smallPrimeDivisors.mp hp).1.pos),
    thetaSieveMask_testBit ha]
  constructor
  · rintro ⟨hi, p, hp, hs, hd⟩
    exact ⟨hi, fun hn => (Nat.prime_def_le_sqrt.mp hn).2 p
      (mem_smallPrimeDivisors.mp hp).1.two_le (Nat.le_sqrt.mpr hs) hd⟩
  · rintro ⟨hi, hn⟩
    have hf := Nat.minFac_prime (n := a+i) (by omega)
    have hs := Nat.minFac_sq_le_self (n := a+i) (by omega) hn
    have h' : (a+i).minFac * (a+i).minFac ≤ 4096*4096 := by
      calc
        _ ≤ a+i := by simpa [pow_two] using hs
        _ ≤ _ := by omega
    have hle : (a+i).minFac ≤ 4096 := by
      nlinarith
    exact ⟨hi, _, mem_smallPrimeDivisors.mpr ⟨hf, hle⟩, by simpa [pow_two] using hs, Nat.minFac_dvd _⟩

end A046675

namespace A046675

theorem log_ratio_series_bounds (a b : ℝ) (hb : 0 < b) (hab : b ≤ a) (m : ℕ) :
    let z := (a - b) / (a + b)
    let lower := 2 * ∑ i ∈ Finset.range m, z ^ (2 * i + 1) / (2 * i + 1)
    lower ≤ Real.log (a / b) ∧
      Real.log (a / b) ≤ lower + 2 * z ^ (2 * m + 1) / (1 - z ^ 2) := by
  let z := (a - b) / (a + b)
  have hd : 0 < a + b := by linarith
  have hz0 : 0 ≤ z := div_nonneg (sub_nonneg.mpr hab) hd.le
  have hz1 : z < 1 := by
    dsimp [z]
    apply (div_lt_iff₀ hd).mpr
    linarith
  have hp : 1 + z = 2 * a / (a + b) := by
    dsimp [z]
    field_simp
    ring
  have hm : 1 - z = 2 * b / (a + b) := by
    dsimp [z]
    field_simp
    ring
  have hratio : (1 + z) / (1 - z) = a / b := by
    rw [hp, hm]
    field_simp
  have hlo := Real.sum_range_le_log_div hz0 hz1 m
  have hhi := Real.log_div_le_sum_range_add hz0 hz1 m
  rw [hratio] at hlo hhi
  change 2 * (∑ i ∈ Finset.range m, z ^ (2 * i + 1) / (2 * i + 1)) ≤ Real.log (a / b) ∧
    Real.log (a / b) ≤ 2 * (∑ i ∈ Finset.range m, z ^ (2 * i + 1) / (2 * i + 1)) +
      2 * z ^ (2 * m + 1) / (1 - z ^ 2)
  constructor
  · linarith
  · rw [mul_div_assoc]
    linarith

theorem theta_grid_segment (a x b : ℝ) (ha : a ≤ x) (hb : x ≤ b)
    (hlo : (24 / 25 : ℝ) * b ≤ Chebyshev.theta a)
    (hhi : Chebyshev.theta b ≤ (51 / 50 : ℝ) * a) :
    (24 / 25 : ℝ) * x ≤ Chebyshev.theta x ∧
      Chebyshev.theta x ≤ (51 / 50 : ℝ) * x := by
  exact ⟨(mul_le_mul_of_nonneg_left hb (by norm_num)).trans
      (hlo.trans (Chebyshev.theta_mono ha)),
    (Chebyshev.theta_mono hb).trans (hhi.trans (mul_le_mul_of_nonneg_left ha (by norm_num)))⟩

end A046675

namespace A046675

def thetaLogScale : ℕ := 10^6

private theorem directed_div (a b : ℕ) (hb : 0 < b) :
    ((a / b : ℕ) : ℝ) ≤ (a : ℝ) / b ∧
      (a : ℝ) / b ≤ ((a / b : ℕ) : ℝ) + 1 := by
  have hbR : (0 : ℝ) < b := by exact_mod_cast hb
  have h₁ := Nat.div_mul_le_self a b
  have h₂ : a ≤ (a / b + 1) * b := by
    have h := Nat.mod_add_div a b
    have hm := (Nat.mod_lt a hb).le
    rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm (a / b) b]
    omega
  constructor
  · apply (le_div_iff₀ hbR).mpr
    exact_mod_cast h₁
  · apply (div_le_iff₀ hbR).mpr
    exact_mod_cast h₂

private theorem log_two_bounds :
    (693147 : ℝ) / 1000000 ≤ Real.log 2 ∧
      Real.log 2 ≤ (693148 : ℝ) / 1000000 := by
  have h := log_ratio_series_bounds 2 1 (by norm_num) (by norm_num) 8
  norm_num [Finset.sum_range_succ] at h
  constructor <;> linarith [h.1, h.2]

private def logRatioFloor (a b : ℕ) : ℕ :=
  2 * thetaLogScale * (a - b) / (a + b) +
    2 * thetaLogScale * (a - b)^3 / (3 * (a + b)^3)

private theorem log_ratio_floor_bounds (a b : ℕ) (hb : 0 < b)
    (hab : b ≤ a) (ha2 : a ≤ 2*b) :
    (logRatioFloor a b : ℝ) ≤ (thetaLogScale : ℝ) * Real.log ((a : ℝ) / b) ∧
      (thetaLogScale : ℝ) * Real.log ((a : ℝ) / b) ≤ (logRatioFloor a b : ℝ) + 10002 := by
  let z : ℝ := ((a : ℝ) - b) / (a + b)
  have hbR : (0 : ℝ) < b := by exact_mod_cast hb
  have habR : (b : ℝ) ≤ a := by exact_mod_cast hab
  have ha2R : (a : ℝ) ≤ 2*b := by exact_mod_cast ha2
  have hd : 0 < (a : ℝ) + b := by linarith
  have hz0 : 0 ≤ z := div_nonneg (sub_nonneg.mpr habR) hd.le
  have hz3 : z ≤ 1/3 := by
    apply (div_le_iff₀ hd).mpr
    linarith
  have hs := log_ratio_series_bounds (a : ℝ) (b : ℝ) hbR habR 2
  change 2 * (∑ i ∈ Finset.range 2, z^(2*i+1) / (2*(i : ℝ)+1)) ≤ Real.log ((a : ℝ)/b) ∧
    Real.log ((a : ℝ)/b) ≤
      2 * (∑ i ∈ Finset.range 2, z^(2*i+1) / (2*(i : ℝ)+1)) + 2*z^5/(1-z^2) at hs
  norm_num [Finset.sum_range_succ] at hs
  have hz2 : z^2 ≤ (1/3 : ℝ)^2 := pow_le_pow_left₀ hz0 hz3 2
  have hz5 : z^5 ≤ (1/3 : ℝ)^5 := pow_le_pow_left₀ hz0 hz3 5
  have ht : 2*z^5/(1-z^2) ≤ (1 : ℝ)/100 := by
    apply (div_le_iff₀ (by linarith : 0 < 1-z^2)).mpr
    linarith
  have hdN : 0 < a+b := by omega
  have hx := directed_div (2 * thetaLogScale * (a-b)) (a+b) hdN
  have hy := directed_div (2 * thetaLogScale * (a-b)^3) (3*(a+b)^3) (by positivity)
  simp only [Nat.cast_mul, Nat.cast_add, Nat.cast_pow, Nat.cast_sub hab,
    Nat.cast_ofNat] at hx hy
  have hx' : (2 * (thetaLogScale : ℝ) * ((a : ℝ)-b)) / (a+b) = 2 * (thetaLogScale : ℝ) * z := by
    dsimp [z]
    ring
  have hy' : (2 * (thetaLogScale : ℝ) * ((a : ℝ)-b)^3) / (3*((a : ℝ)+b)^3) =
      2 * (thetaLogScale : ℝ) * (z^3/3) := by
    dsimp [z]
    rw [div_pow]
    field_simp <;> ring
  rw [hx'] at hx
  rw [hy'] at hy
  unfold logRatioFloor
  push_cast
  norm_num [thetaLogScale] at hx hy ⊢
  constructor <;> linarith [hx.1, hx.2, hy.1, hy.2, hs.1, hs.2, ht]

def logFloor (p : ℕ) : ℕ := p.log2 * 693147 + logRatioFloor p (2^p.log2)

def logCeil (p : ℕ) : ℕ := p.log2 * 693148 + logRatioFloor p (2^p.log2) + 10002

theorem prime_log_bounds (p : ℕ) (hp : 0 < p) :
    (logFloor p : ℝ) ≤ (thetaLogScale : ℝ) * Real.log p ∧
      (thetaLogScale : ℝ) * Real.log p ≤ (logCeil p : ℝ) := by
  let k := p.log2
  let b : ℕ := 2^k
  have hb : 0 < b := by dsimp [b]; positivity
  have hbp : b ≤ p := Nat.log2_self_le (by omega)
  have hpb : p ≤ 2*b := by
    have h := Nat.lt_log2_self (n := p)
    change p < 2^(k+1) at h
    rw [pow_succ, mul_comm] at h
    exact h.le
  have hpR : (0 : ℝ) < p := by exact_mod_cast hp
  have hbR : (0 : ℝ) < b := by exact_mod_cast hb
  have hlog : Real.log p = Real.log ((p : ℝ)/b) + k * Real.log 2 := by
    rw [Real.log_div hpR.ne' hbR.ne']
    have h : Real.log (b : ℝ) = k * Real.log 2 := by
      simp only [b, Nat.cast_pow, Nat.cast_ofNat, Real.log_pow]
    linarith
  have hr := log_ratio_floor_bounds p b hb hbp hpb
  have hl := mul_le_mul_of_nonneg_left log_two_bounds.1 (show 0 ≤ (k : ℝ) by positivity)
  have hu := mul_le_mul_of_nonneg_left log_two_bounds.2 (show 0 ≤ (k : ℝ) by positivity)
  change (((k * 693147 + logRatioFloor p b : ℕ)) : ℝ) ≤ _ ∧
      _ ≤ (((k * 693148 + logRatioFloor p b + 10002 : ℕ)) : ℝ)
  push_cast
  rw [hlog]
  norm_num [thetaLogScale] at hr ⊢
  constructor <;> linarith [hr.1, hr.2]

end A046675

namespace A046675

def thetaPrimeCount (a b : ℕ) : ℕ :=
  (Nat.primesLE b \ Nat.primesLE a).card

theorem theta_delta_integer_bounds (a b : ℕ) (ha : 0 < a) (hab : a ≤ b) :
    ((thetaPrimeCount a b * logFloor a : ℕ) : ℝ) ≤
      (thetaLogScale : ℝ) * (Chebyshev.theta b - Chebyshev.theta a) ∧
    (thetaLogScale : ℝ) * (Chebyshev.theta b - Chebyshev.theta a) ≤
      ((thetaPrimeCount a b * logCeil b : ℕ) : ℝ) := by
  let s := Nat.primesLE b \ Nat.primesLE a
  have hsum : (∑ p ∈ s, Real.log p) = Chebyshev.theta b - Chebyshev.theta a := by
    rw [Chebyshev.theta_eq_sum_primesLE_log, Chebyshev.theta_eq_sum_primesLE_log]
    have h := Finset.sum_sdiff (f := fun p : ℕ => Real.log p) (Nat.primesLE_mono hab)
    linarith
  rw [← hsum, Finset.mul_sum]
  have he₁ : ((thetaPrimeCount a b * logFloor a : ℕ) : ℝ) =
      ∑ _p ∈ s, (logFloor a : ℝ) := by
    simp [thetaPrimeCount, s, nsmul_eq_mul]
  have he₂ : ((thetaPrimeCount a b * logCeil b : ℕ) : ℝ) =
      ∑ _p ∈ s, (logCeil b : ℝ) := by
    simp [thetaPrimeCount, s, nsmul_eq_mul]
  rw [he₁, he₂]
  have hscale : 0 ≤ (thetaLogScale : ℝ) := by positivity
  constructor
  · apply Finset.sum_le_sum
    intro p hp
    have hp' := Nat.mem_primesLE.mp (Finset.mem_sdiff.mp hp).1
    have hpa : a < p := by
      by_contra! he
      exact (Finset.mem_sdiff.mp hp).2 (Nat.mem_primesLE.mpr ⟨he, hp'.2⟩)
    exact (prime_log_bounds a ha).1.trans
      (mul_le_mul_of_nonneg_left
        (Real.log_le_log (by exact_mod_cast ha) (by exact_mod_cast hpa.le)) hscale)
  · apply Finset.sum_le_sum
    intro p hp
    have hp' := Nat.mem_primesLE.mp (Finset.mem_sdiff.mp hp).1
    exact (mul_le_mul_of_nonneg_left
        (Real.log_le_log (by exact_mod_cast hp'.2.pos) (by exact_mod_cast hp'.1)) hscale).trans
      (prime_log_bounds b (ha.trans_le hab)).2

end A046675

namespace A046675

def thetaGridNext (last a : ℕ) : ℕ :=
  if a < 16384 then min 16384 (a + max 1 (a / 4))
  else min last (a + max 128 (a / 256))

end A046675

namespace A046675

def packedCount (mask offset width : ℕ) : ℕ :=
  width - thetaPopCount 16 ((width+15)/16) ((mask / 2^offset) % 2^width)

private theorem sieveMask_slice (a width off len : ℕ) (ha : 2 ≤ a) (hfit : off+len ≤ width) :
    (thetaSieveMask a width / 2^off) % 2^len = thetaSieveMask (a+off) len := by
  apply Nat.eq_of_testBit_eq
  intro i
  apply Bool.eq_iff_iff.mpr
  rw [Nat.testBit_mod_two_pow, Bool.and_eq_true, decide_eq_true_eq, Nat.testBit_div_two_pow,
    thetaSieveMask_testBit ha, thetaSieveMask_testBit (by omega : 2 ≤ a+off)]
  rw [show a + (i + off) = a + off + i by omega]
  constructor
  · rintro ⟨hi, _, hp⟩
    exact ⟨hi, hp⟩
  · rintro ⟨hi, hp⟩
    exact ⟨hi, by omega, hp⟩

theorem packedCount_eq (a width off len : ℕ) (ha : 2 ≤ a) (hfit : off+len ≤ width)
    (hcap : a+width ≤ 2^24+1) :
    packedCount (primeDivisorMask a width smallPrimeDivisors) off len =
      thetaSievedCount (a+off) len := by
  rw [packedCount, primeDivisorMask_eq ha hcap, sieveMask_slice _ _ _ _ ha hfit, thetaSievedCount]

def thetaBlockCount (start last : ℕ) : ℕ → ℕ → ℕ :=
  let mask := primeDivisorMask (start+1) (last-start) smallPrimeDivisors
  fun a b => packedCount mask (a-start) (b-a)

theorem thetaBlockCount_eq (start last a b : ℕ) (hs : 0 < start)
    (ha : start ≤ a) (hab : a ≤ b) (hb : b ≤ last) (hcap : last ≤ 2^24)
    (hw : b-a ≤ 65536) : thetaBlockCount start last a b = thetaPrimeCount a b := by
  unfold thetaBlockCount
  rw [packedCount_eq _ _ _ _ (by omega) (by omega) (by omega),
    show start + 1 + (a-start) = a+1 by omega, thetaSievedCount_eq_card a b (by omega) hw]
  rfl

end A046675

namespace A046675

def thetaGridBlockCheck (count : ℕ → ℕ → ℕ) (last endLo endHi : ℕ) : ℕ → ℕ → ℕ → ℕ → Bool
  | 0, a, lo, hi => decide (a = last ∧ lo = endLo ∧ hi = endHi)
  | fuel+1, a, lo, hi =>
    if last ≤ a then decide (a = last ∧ lo = endLo ∧ hi = endHi) else
      let b := thetaGridNext last a
      let k := count a b
      let lo' := lo + k * logFloor a
      let hi' := hi + k * logCeil b
      (if a < 16384 then true else
        decide (24 * b * thetaLogScale ≤ 25 * lo ∧ 50 * hi' ≤ 51 * a * thetaLogScale)) &&
      thetaGridBlockCheck count last endLo endHi fuel b lo' hi'

theorem thetaGridBlockCheck_sound (count : ℕ → ℕ → ℕ) (start last endLo endHi : ℕ)
    (hcount : ∀ a b, start ≤ a → 0 < a → a ≤ b → b ≤ last → b - a ≤ 65536 → count a b = thetaPrimeCount a b)
    (hlast : 16384 < last) (hcap : last ≤ 2^24)
    (fuel a lo hi : ℕ) (ha0 : 0 < a) (hsa : start ≤ a) (ha : a ≤ last)
    (hlo : (lo : ℝ) ≤ (thetaLogScale : ℝ) * Chebyshev.theta a)
    (hhi : (thetaLogScale : ℝ) * Chebyshev.theta a ≤ hi)
    (hcheck : thetaGridBlockCheck count last endLo endHi fuel a lo hi = true) :
    (((endLo : ℝ) ≤ (thetaLogScale : ℝ) * Chebyshev.theta last) ∧
      ((thetaLogScale : ℝ) * Chebyshev.theta last ≤ endHi)) ∧
    ∀ x : ℝ, 16384 ≤ x → (a : ℝ) ≤ x → x < last →
      (24 / 25 : ℝ) * x ≤ Chebyshev.theta x ∧
        Chebyshev.theta x ≤ (51 / 50 : ℝ) * x := by
  have finished (he : a = last ∧ lo = endLo ∧ hi = endHi) :
      (((endLo : ℝ) ≤ (thetaLogScale : ℝ) * Chebyshev.theta last) ∧
        ((thetaLogScale : ℝ) * Chebyshev.theta last ≤ endHi)) ∧
      ∀ x : ℝ, 16384 ≤ x → (a : ℝ) ≤ x → x < last →
        (24 / 25 : ℝ) * x ≤ Chebyshev.theta x ∧
          Chebyshev.theta x ≤ (51 / 50 : ℝ) * x := by
    obtain ⟨rfl, rfl, rfl⟩ := he
    exact ⟨⟨hlo, hhi⟩, fun _ _ h h' => (h.not_gt h').elim⟩
  induction fuel generalizing a lo hi with
  | zero => exact finished (of_decide_eq_true hcheck)
  | succ fuel ih =>
    by_cases he : a = last
    · apply finished
      simpa [thetaGridBlockCheck, he] using hcheck
    have ha' : a < last := lt_of_le_of_ne ha he
    let b := thetaGridNext last a
    have hab : a < b := by
      dsimp [b, thetaGridNext]
      split <;> omega
    have hbl : b ≤ last := by
      dsimp [b, thetaGridNext]
      split <;> omega
    let k := count a b
    let lo' := lo + k * logFloor a
    let hi' := hi + k * logCeil b
    have hc :
        ((if a < 16384 then true else
          decide (24 * b * thetaLogScale ≤ 25 * lo ∧ 50 * hi' ≤ 51 * a * thetaLogScale)) &&
          thetaGridBlockCheck count last endLo endHi fuel b lo' hi') = true := by
      simpa only [thetaGridBlockCheck, if_neg ha'.not_ge] using hcheck
    obtain ⟨hseg, htail⟩ := Bool.and_eq_true_iff.mp hc
    have hδ := theta_delta_integer_bounds a b ha0 hab.le
    have hw : b - a ≤ 65536 := by
      have hacap : a < 2^24 := ha'.trans_le hcap
      dsimp [b, thetaGridNext]
      split <;> omega
    rw [← hcount a b hsa ha0 hab.le hbl hw] at hδ
    change ((k * logFloor a : ℕ) : ℝ) ≤ _ ∧ _ ≤ ((k * logCeil b : ℕ) : ℝ) at hδ
    push_cast at hδ
    have hlo' : (lo' : ℝ) ≤ (thetaLogScale : ℝ) * Chebyshev.theta b := by
      dsimp [lo']
      push_cast
      linarith [hδ.1]
    have hhi' : (thetaLogScale : ℝ) * Chebyshev.theta b ≤ hi' := by
      dsimp [hi']
      push_cast
      linarith [hδ.2]
    have hnext := ih b lo' hi' (ha0.trans hab) (hsa.trans hab.le) hbl hlo' hhi' htail (by
      rintro ⟨heb, hel, heh⟩
      subst endLo
      subst endHi
      rw [← heb]
      exact ⟨⟨hlo', hhi'⟩, fun _ _ h h' => (h.not_gt h').elim⟩)
    refine ⟨hnext.1, ?_⟩
    intro x hx₀ hx₁ hx₂
    by_cases hx : 16384 ≤ a ∧ x ≤ (b : ℝ)
    · rw [if_neg (not_lt.mpr hx.1), decide_eq_true_eq] at hseg
      apply theta_grid_segment a x b hx₁ hx.2
      · have h := hseg.1
        have h' : (24 : ℝ) * b * thetaLogScale ≤ 25 * lo := by exact_mod_cast h
        norm_num [thetaLogScale] at hlo h' ⊢
        linarith
      · have h := hseg.2
        have h' : (50 : ℝ) * hi' ≤ 51 * a * thetaLogScale := by exact_mod_cast h
        norm_num [thetaLogScale] at hhi' h' ⊢
        linarith
    · have hxb : (b : ℝ) ≤ x := by
        by_cases hs : a < 16384
        · have hm : b ≤ 16384 := by simp [b, thetaGridNext, hs]
          exact (by exact_mod_cast hm : (b : ℝ) ≤ 16384).trans hx₀
        · exact (lt_of_not_ge (fun hh => hx ⟨by omega, hh⟩)).le
      exact hnext.2 x hx₀ hxb hx₂

end A046675

namespace A046675

structure ThetaGridPrefix (last lo hi : ℕ) : Prop where
  lower : (lo : ℝ) ≤ (thetaLogScale : ℝ) * Chebyshev.theta last
  upper : (thetaLogScale : ℝ) * Chebyshev.theta last ≤ hi
  bounds : ∀ x : ℝ, 16384 ≤ x → x < last →
    (24 / 25 : ℝ) * x ≤ Chebyshev.theta x ∧
      Chebyshev.theta x ≤ (51 / 50 : ℝ) * x

theorem thetaGridPrefix_one : ThetaGridPrefix 1 0 0 := by
  constructor
  · simp
  · simp
  · intro x hx hx'
    norm_num at hx'
    linarith

theorem thetaGridPrefix_extend {a b lo hi endLo endHi fuel : ℕ}
    (ha : 0 < a) (hab : a ≤ b) (hb : 16384 < b) (hcap : b ≤ 2^24)
    (hprev : ThetaGridPrefix a lo hi)
    (hc : thetaGridBlockCheck (thetaBlockCount a b) b endLo endHi fuel a lo hi = true) :
    ThetaGridPrefix b endLo endHi := by
  obtain ⟨⟨hl, hh⟩, hbnd⟩ :=
    thetaGridBlockCheck_sound (thetaBlockCount a b) a b endLo endHi
      (fun l r hal hl hlr hr hw => thetaBlockCount_eq a b l r ha hal hlr hr hcap hw)
      hb hcap fuel a lo hi ha le_rfl hab hprev.lower hprev.upper hc
  refine ⟨hl, hh, fun x hx₀ hx₁ => ?_⟩
  by_cases hx : (a : ℝ) ≤ x
  · exact hbnd x hx₀ hx hx₁
  · exact hprev.bounds x hx₀ (lt_of_not_ge hx)

theorem thetaGridPrefix_closed {b lo hi : ℕ} (h : ThetaGridPrefix b lo hi)
    (hl : 24 * b * thetaLogScale ≤ 25 * lo)
    (hu : 50 * hi ≤ 51 * b * thetaLogScale)
    {x : ℝ} (hx : 16384 ≤ x) (hxb : x ≤ b) :
    (24 / 25 : ℝ) * x ≤ Chebyshev.theta x ∧
      Chebyshev.theta x ≤ (51 / 50 : ℝ) * x := by
  rcases lt_or_eq_of_le hxb with hlt | rfl
  · exact h.bounds x hx hlt
  · have hl' : (24 : ℝ) * b * thetaLogScale ≤ 25 * lo := by exact_mod_cast hl
    have hu' : (50 : ℝ) * hi ≤ 51 * b * thetaLogScale := by exact_mod_cast hu
    have h₁ := h.lower
    have h₂ := h.upper
    norm_num [thetaLogScale] at hl' hu' h₁ h₂ ⊢
    constructor <;> linarith

end A046675

namespace A046675

private structure ThetaGridEnd where
  x : ℕ
  lo : ℕ
  hi : ℕ
  fuel : ℕ
  deriving Inhabited

private def thetaGridEnds : List ThetaGridEnd :=
  [⟨1, 0, 0, 0⟩,
   ⟨17024, 16637762149, 17077022216, 48⟩,
   ⟨23168, 22806460629, 23255957699, 48⟩,
   ⟨29312, 28908721485, 29367158303, 48⟩,
   ⟨35556, 35149400215, 35616274671, 48⟩,
   ⟨42846, 42488262027, 42964784529, 48⟩,
   ⟨51639, 51150757261, 51638470173, 48⟩,
   ⟨62241, 61778832504, 62280028926, 48⟩,
   ⟨75017, 74470738903, 74987829429, 48⟩,
   ⟨90429, 89854318965, 90390313039, 48⟩,
   ⟨109012, 108390571936, 108948965324, 48⟩,
   ⟨131419, 130723330932, 131308308974, 48⟩,
   ⟨158437, 157798115592, 158414803850, 48⟩,
   ⟨191016, 190260486815, 190914600926, 48⟩,
   ⟨230295, 229695150189, 230394003585, 48⟩,
   ⟨277666, 276871819981, 277623502357, 48⟩,
   ⟨334776, 334018050126, 334832704674, 48⟩,
   ⟨403643, 402502970673, 403391979918, 48⟩,
   ⟨486685, 485468246770, 486445948577, 48⟩,
   ⟨586814, 585717955990, 586801625106, 48⟩,
   ⟨707550, 706189404310, 707398421719, 48⟩,
   ⟨853128, 851795681159, 853154050973, 48⟩,
   ⟨1028666, 1027206500528, 1028742100822, 48⟩,
   ⟨1240332, 1238589717495, 1240336884031, 48⟩,
   ⟨1495553, 1494130148345, 1496129120718, 48⟩,
   ⟨1754752, 1752793021846, 1755043666318, 41⟩,
   ⟨2011278, 2009492766076, 2011990326920, 35⟩,
   ⟨2269638, 2267748031979, 2270493038181, 31⟩,
   ⟨2531413, 2528915110111, 2531907637902, 28⟩,
   ⟨2790548, 2787637721036, 2790873733837, 25⟩,
   ⟨3052322, 3049137713404, 3052618247232, 23⟩,
   ⟨3312722, 3310706229657, 3314429875752, 21⟩,
   ⟨3567418, 3563789598881, 3567747149180, 19⟩,
   ⟨3826748, 3823932240372, 3828128918283, 18⟩,
   ⟨4073050, 4070065911134, 4074487670521, 16⟩,
   ⟨4318334, 4314788823309, 4319435624700, 15⟩,
   ⟨4578390, 4574913503089, 4579796915657, 15⟩,
   ⟨4835221, 4831326869939, 4836442664101, 14⟩,
   ⟨5086592, 5083885411009, 5089229308283, 13⟩,
   ⟨5330211, 5327331124919, 5332894196261, 12⟩,
   ⟨5585497, 5582028653525, 5587820329796, 12⟩,
   ⟨5830236, 5825531075661, 5831540661298, 11⟩,
   ⟨6085699, 6081151868968, 6087389559034, 11⟩,
   ⟨6327639, 6324151018637, 6330604952482, 10⟩,
   ⟨6579197, 6574449919908, 6581126000165, 10⟩,
   ⟨6840756, 6836197361836, 6843105124126, 10⟩,
   ⟨7085039, 7081844125019, 7088968751169, 9⟩,
   ⟨7338044, 7334446723426, 7341793790566, 9⟩,
   ⟨7600086, 7595677592484, 7603254106920, 9⟩,
   ⟨7840858, 7836187411834, 7843974649447, 8⟩,
   ⟨8089257, 8084601486454, 8092605855234, 8⟩,
   ⟨8345526, 8340805725440, 8349033482407, 8⟩,
   ⟨8576413, 8571852314576, 8580285316026, 7⟩,
   ⟨8813687, 8809690950976, 8818331234786, 7⟩,
   ⟨9057525, 9052352607130, 9061204011883, 7⟩,
   ⟨9308110, 9303459904707, 9312529408271, 7⟩,
   ⟨9565627, 9560181317375, 9569473417057, 7⟩,
   ⟨9792019, 9786844961687, 9796333285322, 6⟩,
   ⟨10023771, 10017430405339, 10027118055398, 6⟩,
   ⟨10261006, 10254480269587, 10264372536921, 6⟩,
   ⟨10503857, 10498142117740, 10508244402083, 6⟩,
   ⟨10752454, 10747543771855, 10757860704468, 6⟩,
   ⟨11006934, 11001582941314, 11012118192638, 6⟩,
   ⟨11267438, 11262331852861, 11273090858569, 6⟩,
   ⟨11489229, 11483397066282, 11494345517123, 5⟩,
   ⟨11715386, 11710256726298, 11721399344458, 5⟩,
   ⟨11945994, 11940987385902, 11952327242192, 5⟩,
   ⟨12181143, 12175531675154, 12187071778809, 5⟩,
   ⟨12420920, 12416820138466, 12428565986818, 5⟩,
   ⟨12665417, 12660226955308, 12672180092326, 5⟩,
   ⟨12914726, 12910156720217, 12922322430199, 5⟩,
   ⟨13168944, 13162350038880, 13174729970259, 5⟩,
   ⟨13428165, 13421812746222, 13434412787543, 5⟩,
   ⟨13639210, 13632330291420, 13645108705961, 4⟩,
   ⟨13853573, 13847615434480, 13860576073288, 4⟩,
   ⟨14071305, 14064140150546, 14077283870213, 4⟩,
   ⟨14292459, 14285874917003, 14299205915425, 4⟩,
   ⟨14517088, 14510735633177, 14524256348022, 4⟩,
   ⟨14745248, 14738678501664, 14752391321227, 4⟩,
   ⟨14976994, 14969873493930, 14983780941298, 4⟩,
   ⟨15212382, 15204591068598, 15218695891797, 4⟩,
   ⟨15451470, 15442720830017, 15457025675372, 4⟩,
   ⟨15694316, 15687266434001, 15701776446621, 4⟩,
   ⟨15940978, 15934278492193, 15948995510085, 4⟩,
   ⟨16191517, 16183328677624, 16198254158463, 4⟩,
   ⟨16445995, 16438139746858, 16453278264633, 4⟩,
   ⟨16704472, 16696262507689, 16711616576127, 4⟩,
   ⟨16777216, 16769450482548, 16784864869665, 2⟩]

private def thetaGridEndAt (i : ℕ) : ThetaGridEnd := thetaGridEnds[i]!

set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
private theorem thetaGridEndCheck (i : Fin 87) :
    let a := thetaGridEndAt i.val
    let b := thetaGridEndAt (i.val+1)
    0 < a.x ∧ a.x ≤ b.x ∧ 16384 < b.x ∧ b.x ≤ 2^24 ∧
      thetaGridBlockCheck (thetaBlockCount a.x b.x) b.x b.lo b.hi b.fuel a.x a.lo a.hi = true := by
  fin_cases i <;> decide +kernel

private theorem thetaGridEndPrefix (i : ℕ) (h : i ≤ 87) :
    let a := thetaGridEndAt i
    ThetaGridPrefix a.x a.lo a.hi := by
  induction i with
  | zero => exact thetaGridPrefix_one
  | succ i ih =>
    have H := thetaGridEndCheck ⟨i, by omega⟩
    exact thetaGridPrefix_extend H.1 H.2.1 H.2.2.1 H.2.2.2.1 (ih (by omega)) H.2.2.2.2

theorem thetaBoundsFull {x : ℝ} (hx : 16384 ≤ x) (hx' : x ≤ 16777216) :
    (24 / 25 : ℝ) * x ≤ Chebyshev.theta x ∧ Chebyshev.theta x ≤ (51 / 50 : ℝ) * x :=
  thetaGridPrefix_closed (thetaGridEndPrefix 87 (by decide)) (by decide) (by decide) hx hx'

end A046675

namespace A046675

private theorem log_ge_pow2 (m : ℕ) {Y : ℝ} (hY : (2 : ℝ)^m ≤ Y) :
    (m : ℝ)*Real.log 2 ≤ Real.log Y := by
  rw [← Real.log_pow]
  exact Real.log_le_log (by positivity) hY

private def rowsStr4 : List VarianceLayer :=
  [⟨32, 256, 4⟩, ⟨38, 256, 4⟩, ⟨48, 256, 4⟩, ⟨57, 256, 4⟩, ⟨66, 256, 4⟩, ⟨74, 256, 4⟩, ⟨84, 252, 4⟩, ⟨94, 232, 4⟩, ⟨106, 211, 4⟩, ⟨122, 187, 4⟩]

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem rowsStr4_check : allLayerCells rowsStr4 4 = true := by decide +kernel

theorem varianceStr4 {Y : ℝ} (hY : 32768 ≤ Y) (hY' : Y ≤ 4194304) :
    (87/100 : ℝ) * Y^3 / Real.log Y ≤ varianceThrough Y 4 := by
  refine variance_layers_normalized (by linarith) 4 (by decide) rowsStr4 rowsStr4_check
    ?_ ?_ ?_ 15 2 (by decide) (log_ge_pow2 15 (by norm_num; exact hY))
    (by norm_num only [Nat.cast_ofNat]; rw [show (4 : ℝ) = 2^2 by norm_num, Real.log_pow]; norm_num)
    (87/100) (24/25) (51/50) ?_ ?_ ?_
  · intro i hi
    simp [rowsStr4] at hi
    interval_cases i <;> norm_num [rowsStr4] <;> linarith
  · intro i hi
    simp [rowsStr4] at hi
    interval_cases i <;> norm_num [rowsStr4]
  · intro i hi
    simp [rowsStr4] at hi
    interval_cases i <;> norm_num [rowsStr4]
  · intro i hi
    simp [rowsStr4] at hi
    interval_cases i <;> norm_num [rowsStr4]
    all_goals
      apply le_trans _ (thetaBoundsFull (x := _) (by linarith) (by linarith)).1
      ring_nf; rfl
  · intro i hi
    simp [rowsStr4] at hi
    interval_cases i <;> norm_num [rowsStr4]
    all_goals
      apply (thetaBoundsFull (x := _) (by linarith) (by linarith)).2.trans
      ring_nf; rfl
  · norm_num [rowsStr4, Finset.sum_range_succ]

private def rowsStr2 : List VarianceLayer :=
  [⟨32, 128, 4⟩, ⟨38, 128, 4⟩, ⟨48, 128, 4⟩, ⟨57, 128, 4⟩, ⟨66, 128, 4⟩, ⟨74, 128, 4⟩, ⟨84, 128, 4⟩, ⟨94, 128, 4⟩, ⟨106, 128, 4⟩]

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem rowsStr2_check : allLayerCells rowsStr2 2 = true := by decide +kernel

theorem varianceStr2 {Y : ℝ} (hY : 32768 ≤ Y) (hY' : Y ≤ 4194304) :
    (28/100 : ℝ) * Y^3 / Real.log Y ≤ varianceThrough Y 2 := by
  refine variance_layers_normalized (by linarith) 2 (by decide) rowsStr2 rowsStr2_check
    ?_ ?_ ?_ 15 1 (by decide) (log_ge_pow2 15 (by norm_num; exact hY))
    (by rw [show (2 : ℝ) = 2^1 by norm_num, Real.log_pow]; norm_num)
    (28/100) (24/25) (51/50) ?_ ?_ ?_
  · intro i hi
    simp [rowsStr2] at hi
    interval_cases i <;> norm_num [rowsStr2] <;> linarith
  · intro i hi
    simp [rowsStr2] at hi
    interval_cases i <;> norm_num [rowsStr2]
  · intro i hi
    simp [rowsStr2] at hi
    interval_cases i <;> norm_num [rowsStr2]
  · intro i hi
    simp [rowsStr2] at hi
    interval_cases i <;> norm_num [rowsStr2]
    all_goals
      apply le_trans _ (thetaBoundsFull (x := _) (by linarith) (by linarith)).1
      ring_nf; rfl
  · intro i hi
    simp [rowsStr2] at hi
    interval_cases i <;> norm_num [rowsStr2]
    all_goals
      apply (thetaBoundsFull (x := _) (by linarith) (by linarith)).2.trans
      ring_nf; rfl
  · norm_num [rowsStr2, Finset.sum_range_succ]

private def rowsWeak4 : List VarianceLayer :=
  [⟨27, 256, 4⟩, ⟨38, 256, 4⟩, ⟨48, 256, 4⟩, ⟨57, 256, 4⟩, ⟨66, 256, 4⟩, ⟨74, 256, 4⟩, ⟨84, 252, 4⟩, ⟨94, 232, 4⟩]

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem rowsWeak4_check : allLayerCells rowsWeak4 4 = true := by decide +kernel

theorem varianceWeak4 {Y : ℝ} (hY : 4194304 ≤ Y) :
    (33/100 : ℝ) * Y^3 / Real.log Y ≤ varianceThrough Y 4 := by
  refine variance_layers_normalized (by linarith) 4 (by decide) rowsWeak4 rowsWeak4_check
    ?_ ?_ ?_ 22 2 (by decide) (log_ge_pow2 22 (by norm_num; exact hY))
    (by norm_num only [Nat.cast_ofNat]; rw [show (4 : ℝ) = 2^2 by norm_num, Real.log_pow]; norm_num)
    (33/100) (63/100) (7/5) ?_ ?_ ?_
  · intro i hi
    simp [rowsWeak4] at hi
    interval_cases i <;> norm_num [rowsWeak4] <;> linarith
  · intro i hi
    simp [rowsWeak4] at hi
    interval_cases i <;> norm_num [rowsWeak4]
  · intro i hi
    simp [rowsWeak4] at hi
    interval_cases i <;> norm_num [rowsWeak4]
  · intro i hi
    simp [rowsWeak4] at hi
    interval_cases i <;> norm_num [rowsWeak4]
    all_goals
      apply le_trans _ (theta_lower_262144 _ (by linarith))
      ring_nf; rfl
  · intro i hi
    simp [rowsWeak4] at hi
    interval_cases i <;> norm_num [rowsWeak4]
    all_goals
      apply (theta_upper _ (by positivity)).trans
      ring_nf; rfl
  · norm_num [rowsWeak4, Finset.sum_range_succ]

private def rowsWeak2 : List VarianceLayer :=
  [⟨23, 128, 3⟩, ⟨33, 128, 3⟩, ⟨41, 128, 3⟩, ⟨48, 128, 3⟩, ⟨55, 128, 3⟩]

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
private theorem rowsWeak2_check : allLayerCells rowsWeak2 2 = true := by decide +kernel

theorem varianceWeak2 {Y : ℝ} (hY : 4194304 ≤ Y) :
    (5/100 : ℝ) * Y^3 / Real.log Y ≤ varianceThrough Y 2 := by
  refine variance_layers_normalized (by linarith) 2 (by decide) rowsWeak2 rowsWeak2_check
    ?_ ?_ ?_ 22 1 (by decide) (log_ge_pow2 22 (by norm_num; exact hY))
    (by rw [show (2 : ℝ) = 2^1 by norm_num, Real.log_pow]; norm_num)
    (5/100) (63/100) (7/5) ?_ ?_ ?_
  · intro i hi
    simp [rowsWeak2] at hi
    interval_cases i <;> norm_num [rowsWeak2] <;> linarith
  · intro i hi
    simp [rowsWeak2] at hi
    interval_cases i <;> norm_num [rowsWeak2]
  · intro i hi
    simp [rowsWeak2] at hi
    interval_cases i <;> norm_num [rowsWeak2]
  · intro i hi
    simp [rowsWeak2] at hi
    interval_cases i <;> norm_num [rowsWeak2]
    all_goals
      apply le_trans _ (theta_lower_262144 _ (by linarith))
      ring_nf; rfl
  · intro i hi
    simp [rowsWeak2] at hi
    interval_cases i <;> norm_num [rowsWeak2]
    all_goals
      apply (theta_upper _ (by positivity)).trans
      ring_nf; rfl
  · norm_num [rowsWeak2, Finset.sum_range_succ]

end A046675

namespace A046675

open Real Finset

noncomputable def saddleOdds (Y : ℝ) (p : ℕ) : ℝ := Real.exp (-(p : ℝ)/Y)

theorem oddPrimes_mem_iff {N p : ℕ} :
    p ∈ oddPrimes N ↔ p ≤ N ∧ p.Prime ∧ 2 < p := by
  simp only [oddPrimes, Finset.mem_erase, Finset.mem_filter, Finset.mem_range]
  constructor
  · rintro ⟨hp, hh, hpr⟩
    exact ⟨by omega, hpr, by have := hpr.two_le; omega⟩
  · rintro ⟨hle, hp, htwo⟩
    exact ⟨by omega, by omega, hp⟩

theorem oddPrimes_subset_primesLE (N : ℕ) : oddPrimes N ⊆ Nat.primesLE N := by
  intro p hp
  have h := oddPrimes_mem_iff.mp hp
  exact Nat.mem_primesLE.mpr ⟨h.1,h.2.1⟩

theorem saddleOdds_nonneg (Y : ℝ) (p : ℕ) : 0 ≤ saddleOdds Y p :=
  (Real.exp_pos _).le

theorem saddleOdds_lt_one {Y : ℝ} (hY : 0 < Y) {p : ℕ} (hp : 0 < p) :
    saddleOdds Y p < 1 := by
  unfold saddleOdds
  exact Real.exp_lt_one_iff.mpr (div_neg_of_neg_of_pos (neg_neg_of_pos (by exact_mod_cast hp)) hY)

theorem variancePrimeSet_subset {Y : ℝ} (hY : 0 < Y) (d N : ℕ)
    (hN : (d : ℝ)*Y ≤ N) : variancePrimeSet Y d ⊆ oddPrimes N := by
  intro p hp
  obtain ⟨hp, htwo⟩ := Finset.mem_filter.mp hp
  obtain ⟨hple, hpr⟩ := Nat.mem_primesLE.mp hp
  have hdY : 0 ≤ (d : ℝ)*Y := by positivity
  have hfloor := (Nat.floor_le hdY).trans hN
  exact oddPrimes_mem_iff.mpr ⟨hple.trans (by exact_mod_cast hfloor), hpr, htwo⟩

theorem tiltedVariance_saddleOdds_eq (S : Finset ℕ) (Y : ℝ) :
    tiltedVariance S (saddleOdds Y) (fun p => (p : ℝ)) =
      ∑ p ∈ S, varianceAt Y p := by
  simp only [tiltedVariance, varianceAt, logisticWeight, saddleOdds]
  refine Finset.sum_congr rfl fun p _ => ?_
  ring

theorem tiltedVariance_saddleOdds_ge {Y : ℝ} (hY : 0 < Y) (d N : ℕ)
    (hN : (d : ℝ)*Y ≤ N) :
    varianceThrough Y d ≤ tiltedVariance (oddPrimes N) (saddleOdds Y) (fun p => (p : ℝ)) := by
  rw [tiltedVariance_saddleOdds_eq, varianceThrough]
  apply Finset.sum_le_sum_of_subset_of_nonneg (variancePrimeSet_subset hY d N hN)
  intro p _ _
  unfold varianceAt logisticWeight
  positivity

theorem tiltedVariance_saddleOdds_le {Y : ℝ} (hY : 32768 ≤ Y) (N : ℕ) :
    tiltedVariance (oddPrimes N) (saddleOdds Y) (fun p => (p : ℝ)) ≤
      5 * Y^3 / Real.log Y := by
  rw [tiltedVariance_saddleOdds_eq]
  calc
    _ ≤ ∑ p ∈ oddPrimes N, saddleWeight 2 Y p := by
      apply Finset.sum_le_sum
      intro p _
      unfold varianceAt logisticWeight saddleWeight
      apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
      apply div_le_self (Real.exp_pos _).le
      nlinarith [Real.exp_pos (-(p : ℝ)/Y), sq_nonneg (Real.exp (-(p : ℝ)/Y))]
    _ ≤ ∑ p ∈ Nat.primesLE N, saddleWeight 2 Y p :=
      Finset.sum_le_sum_of_subset_of_nonneg (oddPrimes_subset_primesLE N)
        (fun p _ _ => saddleWeight_nonneg 2 (by positivity))
    _ ≤ _ := saddleMoment2_upper hY N

theorem saddleOddMoments_upper {Y : ℝ} (hY : 32768 ≤ Y) (N : ℕ) :
    (∑ p ∈ oddPrimes N, saddleWeight 3 Y p) ≤ 13 * Y^4 / Real.log Y ∧
      (∑ p ∈ oddPrimes N, saddleWeight 4 Y p) ≤ 49 * Y^5 / Real.log Y := by
  constructor
  · exact (Finset.sum_le_sum_of_subset_of_nonneg (oddPrimes_subset_primesLE N)
      (fun p _ _ => saddleWeight_nonneg 3 (by positivity : 0 ≤ (p : ℝ)))).trans
        (saddleMoment3_upper hY N)
  · exact (Finset.sum_le_sum_of_subset_of_nonneg (oddPrimes_subset_primesLE N)
      (fun p _ _ => saddleWeight_nonneg 4 (by positivity : 0 ≤ (p : ℝ)))).trans
        (saddleMoment4_upper hY N)

end A046675

namespace A046675

open Real Set Finset

noncomputable def saddleLog (Y : ℝ) (N : ℕ) (θ : ℝ) : ℂ :=
  centeredTiltedLog (oddPrimes N) (saddleOdds Y) (fun p => (p : ℝ))
    (tiltedMean (oddPrimes N) (saddleOdds Y) (fun p => (p : ℝ))) θ

noncomputable def saddleIntegrand (Y : ℝ) (N : ℕ) (A B θ : ℝ) : ℝ :=
  let L := saddleLog Y N θ
  A * Real.exp L.re * Real.cos θ * Real.cos L.im +
    B * Real.exp L.re * Real.sin θ * Real.sin L.im

theorem log_div_le_pow2 (m : ℕ) (hm : 2 ≤ m) {Y : ℝ}
    (hY : (2 : ℝ)^m ≤ Y) :
    Real.log Y / Y ≤ ((m : ℝ) * (7/10)) / (2 : ℝ)^m := by
  have h₂ : Real.exp 1 ≤ (2 : ℝ)^m :=
    (Real.exp_one_lt_three.le.trans (by norm_num : (3 : ℝ) ≤ 2^2)).trans
      (pow_le_pow_right₀ (by norm_num) hm)
  have hdec := Real.log_div_self_antitoneOn
    (show (2 : ℝ)^m ∈ Set.Ici (Real.exp 1) from h₂)
    (show Y ∈ Set.Ici (Real.exp 1) from h₂.trans hY) hY
  change Real.log Y / Y ≤ Real.log (2^m) / (2^m) at hdec
  rw [Real.log_pow] at hdec
  exact hdec.trans (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left (show Real.log 2 ≤ 7/10 by linarith [Real.log_two_lt_d9]) (by positivity)) (by positivity))

theorem log_div_le_32768 {Y : ℝ} (hY : 32768 ≤ Y) :
    Real.log Y / Y ≤ 11 / 32768 := by
  have h := log_div_le_pow2 15 (by decide) (Y := Y) (by norm_num; exact hY)
  norm_num at h ⊢
  linarith

theorem log_div_le_4194304 {Y : ℝ} (hY : 4194304 ≤ Y) :
    Real.log Y / Y ≤ 16 / 4194304 := by
  have h := log_div_le_pow2 22 (by decide) (Y := Y) (by norm_num; exact hY)
  norm_num at h ⊢
  linarith

theorem central_saddle_large {Y : ℝ} (hY : 32768 ≤ Y) (N : ℕ) (hN : 4*Y ≤ N)
    (A B : ℝ) (hA : 0 < A) (hB : 0 ≤ B) (hAB : B/A ≤ 2*Y) :
    (3/5 : ℝ) * A * gaussianMass
      (tiltedVariance (oddPrimes N) (saddleOdds Y) (fun p => (p : ℝ))) ≤
      ∫ θ in -(1/(3*Y))..(1/(3*Y)), saddleIntegrand Y N A B θ := by
  have hY0 : 0 < Y := by linarith
  have hlog : 0 < Real.log Y := Real.log_pos (by linarith)
  let S := oddPrimes N
  let P := fun p : ℕ => (p : ℝ)
  let Q := saddleOdds Y
  let v := tiltedVariance S Q P
  let h : ℝ := 1/(3*Y)
  let r := Y / Real.log Y
  have hr : 2500 ≤ r := by
    have hh := log_div_le_32768 hY
    have hh' := (div_le_iff₀ hY0).mp hh
    apply (le_div_iff₀ hlog).mpr
    linarith
  let c : ℝ := if Y ≤ 4194304 then 87/100 else 33/100
  let u := (4/5)*c
  have hc : 33/100 ≤ c := by dsimp [c]; split <;> norm_num
  have hc' : c ≤ 1 := by dsimp [c]; split <;> norm_num
  have hc0 : 0 < c := by linarith
  have hu : 0 < u := by dsimp [u]; positivity
  have hu' : u ≤ 1 := by dsimp [u]; linarith
  have hh : 0 < h := by dsimp [h]; positivity
  have hhcut : h ≤ Real.pi / 2 := by
    dsimp [h]
    apply (div_le_iff₀ (by positivity : 0 < 3*Y)).mpr
    nlinarith [mul_le_mul Real.pi_gt_three.le hY (by norm_num) Real.pi_pos.le]
  have hlow : c*Y^2*r ≤ varianceThrough Y 4 := by
    have he : c*Y^2*r = c*Y^3/Real.log Y := by dsimp [r]; ring
    rw [he]
    dsimp [c]
    split
    · exact varianceStr4 hY ‹Y ≤ 4194304›
    · exact varianceWeak4 (by linarith [not_le.mp ‹¬Y ≤ 4194304›])
  have hvmin : c*Y^2*r ≤ v := hlow.trans (tiltedVariance_saddleOdds_ge hY0 4 N (by exact_mod_cast hN))
  have hvmax : v ≤ 5*Y^2*r := by
    have he : 5*Y^2*r = 5*Y^3/Real.log Y := by dsimp [r]; ring
    rw [he]
    exact tiltedVariance_saddleOdds_le hY N
  have hp (p : ℕ) (hp : p ∈ S) : 0 < P p := by
    have ht := (oddPrimes_mem_iff.mp hp).2.2
    dsimp [P]
    exact_mod_cast (show 0 < p by omega)
  have hq (p : ℕ) (_ : p ∈ S) : 0 ≤ Q p := saddleOdds_nonneg Y p
  have hq' (p : ℕ) (hpS : p ∈ S) : Q p < 1 :=
    saddleOdds_lt_one hY0 (by have ht := (oddPrimes_mem_iff.mp hpS).2.2; omega)
  have hcont : Continuous (saddleLog Y N) :=
    (contDiff_centeredTiltedLog S Q P _ hq hq').continuous
  have hM := saddleOddMoments_upper hY N
  have hew (k p : ℕ) :
      (P p)^k * Real.exp (-(1/Y) * P p) = saddleWeight k Y p := by
    simp only [saddleWeight, P]
    congr 2
    ring
  have hpM₃ : (∑ p ∈ S, (P p)^3 * Real.exp (-(1/Y) * P p)) ≤ 13 * Y^3 * r := by
    simp_rw [hew]
    have he : (13 * Y^3 * r) = 13 * Y^4 / Real.log Y := by dsimp [r]; ring
    exact he ▸ hM.1
  have hpM₄ : (∑ p ∈ S, (P p)^4 * Real.exp (-(1/Y) * P p)) ≤ 49 * Y^4 * r := by
    simp_rw [hew]
    have he : (49 * Y^4 * r) = 49 * Y^5 / Real.log Y := by dsimp [r]; ring
    exact he ▸ hM.2
  have htaylor (θ : ℝ) (hθ : θ ∈ Icc (-h) h) :
      -v*θ^2/2 - (98*Y^4*r)*θ^4/24 ≤ (saddleLog Y N θ).re ∧
      |(saddleLog Y N θ).im| ≤ (20*Y^3*r)*|θ|^3/6 := by
    have H := centeredTiltedLog_saddle_taylor_bounds S P (1/Y) Y _ _ hp hY0 le_rfl
      hpM₃ hpM₄ θ (abs_le.mpr hθ)
    have hQ : (fun p => Real.exp (-(1/Y)*P p)) = Q := by
      funext p
      unfold Q saddleOdds P
      congr 1
      ring
    change |(centeredTiltedLog S _ P (tiltedMean S _ P) θ).re +
      tiltedVariance S _ P * θ^2/2| ≤ _ ∧ _ at H
    simp only [hQ] at H
    have H₁ := (abs_le.mp H.1).1
    change -(2 * (49*Y^4*r) * θ^4 / 24) ≤ (saddleLog Y N θ).re + v * θ^2 / 2 at H₁
    refine ⟨by linarith only [H₁], ?_⟩
    refine H.2.trans ?_
    have hn : 0 ≤ Y^3*r*|θ|^3 := by dsimp [r]; positivity
    nlinarith only [hn]
  have hdamp (θ : ℝ) (hθ : θ ∈ Icc (-h) h) :
      Real.exp (saddleLog Y N θ).re ≤ gaussianWeight (u*Y^2*r) θ := by
    have hsub := variancePrimeSet_subset hY0 4 N (by exact_mod_cast hN)
    refine exp_re_centeredTiltedLog_le_gaussianWeight S (variancePrimeSet Y 4) Q P _ θ _
      hsub hq hq' ?_ ?_
    · intro p hp'
      have hmem := (Nat.mem_primesLE.mp (Finset.mem_filter.mp hp').1).1
      have hpy : (p : ℝ) ≤ 4*Y := (Nat.le_floor_iff (by positivity : 0 ≤ (4 : ℝ)*Y)).mp hmem
      have ha : |θ| ≤ h := abs_le.mpr hθ
      rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2), abs_mul]
      rw [abs_of_nonneg (by dsimp [P]; positivity : 0 ≤ P p)]
      calc
        _ ≤ 4*Y*h/2 := div_le_div_of_nonneg_right
          (mul_le_mul hpy ha (abs_nonneg θ) (by positivity)) (by norm_num)
        _ = _ := by dsimp [h]; field_simp <;> norm_num
    · rw [tiltedVariance_saddleOdds_eq]
      exact (show u*Y^2*r = (4/5)*(c*Y^2*r) by dsimp [u]; ring).trans_le
        (mul_le_mul_of_nonneg_left hlow (by norm_num))
  have herr := central_scaled_error c u Y r hc hc' hu hu' (by linarith) hr
  have herr' : 1 / 40 + (1 + 98/(8*c^2) + 4500/(24*u^4) + 45/u^3)/r ≤ (2/5 : ℝ) := by
    rw [div_eq_mul_inv (1 + 98/(8*c^2) + 4500/(24*u^4) + 45/u^3), show r⁻¹ = Real.log Y/Y by simp [r]]
    by_cases hs : Y ≤ 4194304
    · norm_num [c, u, hs]
      linarith [log_div_le_32768 hY]
    · norm_num [c, u, hs]
      linarith [log_div_le_4194304 (not_le.mp hs).le]
  have H := central_integral_comparison_uniform A B v (c*Y^2*r) (5*Y^2*r) (u*Y^2*r)
    h (20*Y^3*r) (98*Y^4*r) (2*Y) (fun θ => (saddleLog Y N θ).re)
    (fun θ => (saddleLog Y N θ).im) hA hB (by dsimp [r]; positivity) (by dsimp [r]; positivity)
    hvmin hvmax hAB hh hhcut (by dsimp [r]; positivity) (by dsimp [r]; positivity)
    (Complex.continuous_re.comp hcont).continuousOn (Complex.continuous_im.comp hcont).continuousOn
    (fun θ hθ => (htaylor θ hθ).1) (fun θ hθ => (htaylor θ hθ).2) hdamp
  change _ ≤ ∫ θ in -h..h, saddleIntegrand Y N A B θ
  refine le_trans ?_ H
  rw [show (3/5 : ℝ)*A*gaussianMass v = (A*gaussianMass v)*(3/5) by ring]
  apply mul_le_mul_of_nonneg_left _ (by unfold gaussianMass; positivity)
  have hbounds := herr.trans herr'
  change _ + _ + _ + _ + _ ≤ _ at hbounds
  dsimp [h] at H ⊢
  linarith only [hbounds]

end A046675

namespace A046675

open Real

noncomputable def saddleA (Y : ℝ) : ℝ := 1 - Real.exp (-2/Y)
noncomputable def saddleB (Y : ℝ) : ℝ := 1 + Real.exp (-2/Y)

theorem saddleA_pos {Y : ℝ} (hY : 0 < Y) : 0 < saddleA Y := by
  unfold saddleA
  exact sub_pos.mpr (Real.exp_lt_one_iff.mpr (div_neg_of_neg_of_pos (by norm_num : (-2 : ℝ) < 0) hY))

theorem saddleB_nonneg (Y : ℝ) : 0 ≤ saddleB Y := by
  unfold saddleB
  positivity

private theorem saddleExp_upper {Y : ℝ} (hY : 0 < Y) :
    Real.exp (-2/Y) ≤ Y/(Y+2) := by
  rw [show -2/Y = -(2/Y) by ring, Real.exp_neg]
  apply (inv_le_iff_one_le_mul₀ (Real.exp_pos _)).mpr
  have ht := mul_le_mul_of_nonneg_right (Real.add_one_le_exp (2/Y))
    (by positivity : 0 ≤ Y/(Y+2))
  convert ht using 1
  · field_simp
    ring
  · ring

theorem saddleA_ge {Y : ℝ} (hY : 2 ≤ Y) : 1/Y ≤ saddleA Y := by
  have h0 : 0 < Y := by linarith
  have hb := saddleExp_upper h0
  unfold saddleA
  have he : 1/Y ≤ 1-Y/(Y+2) := by
    field_simp [h0.ne', (by positivity : 0 < Y+2).ne']
    nlinarith
  linarith

theorem saddleB_div_A_le {Y : ℝ} (hY : 0 < Y) :
    saddleB Y / saddleA Y ≤ Y+1 := by
  apply (div_le_iff₀ (saddleA_pos hY)).mpr
  have h := (le_div_iff₀ (by positivity : 0 < Y+2)).mp (saddleExp_upper hY)
  unfold saddleA saddleB
  nlinarith only [h]

theorem saddle_integrand_abs_le (A B s θ ψ : ℝ) (hA : 0 ≤ A) (hB : 0 ≤ B) :
    |A * Real.exp s * Real.cos θ * Real.cos ψ +
      B * Real.exp s * Real.sin θ * Real.sin ψ| ≤
      (A+B*|θ|) * Real.exp s := by
  have h₁ : |A * Real.exp s * Real.cos θ * Real.cos ψ| ≤ A*Real.exp s := by
    simp only [abs_mul, abs_of_nonneg hA, abs_of_pos (Real.exp_pos s)]
    calc
      _ ≤ (A*Real.exp s * 1) * 1 := by
        gcongr
        · exact Real.abs_cos_le_one θ
        · exact Real.abs_cos_le_one ψ
      _ = _ := by ring
  have h₂ : |B * Real.exp s * Real.sin θ * Real.sin ψ| ≤ B*Real.exp s*|θ| := by
    simp only [abs_mul, abs_of_nonneg hB, abs_of_pos (Real.exp_pos s)]
    calc
      _ ≤ (B*Real.exp s * |θ|) * 1 :=
        mul_le_mul (mul_le_mul_of_nonneg_left Real.abs_sin_le_abs (by positivity))
          (Real.abs_sin_le_one ψ) (abs_nonneg _) (by positivity)
      _ = _ := by ring
  exact (abs_add_le _ _).trans ((add_le_add h₁ h₂).trans_eq (by ring))

end A046675

namespace A046675

theorem exp_re_centeredTiltedLog_le_chord {ι : Type*}
    (parts retained : Finset ι) (q p : ι → ℝ) (μ θ : ℝ)
    (hsub : retained ⊆ parts) (hq : ∀ i ∈ parts, 0 ≤ q i) (hq' : ∀ i ∈ parts, q i < 1)
    (hangle : ∀ i ∈ retained, |p i * θ| ≤ Real.pi) :
    Real.exp (centeredTiltedLog parts q p μ θ).re ≤
      Real.exp (-(2 * θ^2 / Real.pi^2) * tiltedVariance retained q p) := by
  let w (i : ι) := q i / (1 + q i)^2
  have hw (i : ι) (hi : i ∈ parts) : 0 ≤ w i := by
    have := hq i hi
    dsimp [w]
    positivity
  have he (i : ι) (hi : i ∈ parts) :
      q i / (1+q i) * (1 - q i / (1+q i)) = w i := by
    have hd : 1 + q i ≠ 0 := by have := hq i hi; positivity
    dsimp [w]
    field_simp
    ring
  have hπ := Real.pi_pos
  have hmod := exp_re_centeredTiltedLog_le parts q p μ θ hq hq'
  refine hmod.trans (Real.exp_le_exp.mpr ?_)
  have hsum :
      (∑ i ∈ parts, -2 * (q i / (1 + q i)) * (1 - q i / (1 + q i)) *
        Real.sin (p i * θ / 2) ^ 2) =
      -2 * (∑ i ∈ parts, w i * Real.sin (p i * θ / 2) ^ 2) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [mul_assoc (-2), he i hi]
    ring
  rw [hsum]
  have hlower : θ^2 / Real.pi^2 * tiltedVariance retained q p ≤
      ∑ i ∈ retained, w i * Real.sin (p i * θ / 2)^2 := by
    unfold tiltedVariance
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun i hi => ?_
    have hlocal : |p i * θ / 2| ≤ Real.pi / 2 := by
      rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      exact div_le_div_of_nonneg_right (hangle i hi) (by norm_num)
    have hs := Real.mul_abs_le_abs_sin hlocal
    have hp := pow_le_pow_left₀ (by positivity : 0 ≤ 2 / Real.pi * |p i * θ / 2|) hs 2
    rw [mul_pow, sq_abs, sq_abs] at hp
    have hh := mul_le_mul_of_nonneg_left hp (hw i (hsub hi))
    convert hh using 1
    dsimp [w]
    field_simp
    <;> ring
  have hsubset := Finset.sum_le_sum_of_subset_of_nonneg hsub
    (f := fun i => w i * Real.sin (p i * θ / 2) ^ 2)
    (fun i hi _ => mul_nonneg (hw i hi) (sq_nonneg _))
  calc
    _ ≤ -2 * (θ^2 / Real.pi^2 * tiltedVariance retained q p) :=
      mul_le_mul_of_nonpos_left (hlower.trans hsubset) (by norm_num)
    _ = _ := by ring

end A046675

namespace A046675

open Real Finset Set MeasureTheory

theorem saddleLog_damp_chord {Y : ℝ} (hY : 0 < Y) (N d : ℕ) (hN : (d : ℝ)*Y ≤ N)
    {θ : ℝ} (hθ : (d : ℝ)*Y*|θ| ≤ Real.pi) :
    Real.exp (saddleLog Y N θ).re ≤
      Real.exp (-(2*θ^2/Real.pi^2) * varianceThrough Y d) := by
  let S := oddPrimes N
  let R := variancePrimeSet Y d
  let Q := saddleOdds Y
  have hsub : R ⊆ S := variancePrimeSet_subset hY d N hN
  have hq (p : ℕ) (_ : p ∈ S) : 0 ≤ Q p := saddleOdds_nonneg Y p
  have hq' (p : ℕ) (hp : p ∈ S) : Q p < 1 :=
    saddleOdds_lt_one hY (by have := (oddPrimes_mem_iff.mp hp).2.2; omega)
  rw [varianceThrough, ← tiltedVariance_saddleOdds_eq]
  refine exp_re_centeredTiltedLog_le_chord S R Q (fun p => (p : ℝ)) _ θ hsub hq hq' ?_
  intro p hp
  have hm := (Nat.mem_primesLE.mp (Finset.mem_filter.mp hp).1).1
  have hd : 0 ≤ (d : ℝ)*Y := by positivity
  have hle := (Nat.le_floor_iff hd).mp hm
  rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ (p : ℝ))]
  exact (mul_le_mul_of_nonneg_right hle (abs_nonneg θ)).trans hθ

private theorem arc_factor_ge {Y θ r c C : ℝ} (hY : 0 < Y) (hr : 0 ≤ r)
    (hc : 0 ≤ c) (hC : 0 < C) (hπ : Real.pi^2 ≤ 10)
    (hθ : 1/(3*Y) ≤ |θ|) (hcoef : 90 ≤ 2*c*C) :
    r/C ≤ 2*θ^2/Real.pi^2 * (c*Y^2*r) := by
  have hp := Real.pi_pos
  have hθ' : 1 ≤ |θ| * (3*Y) := (div_le_iff₀ (show 0 < 3*Y by positivity)).mp hθ
  have hθsq := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 1) hθ' 2
  rw [mul_pow, sq_abs] at hθsq
  have hθY : (1/9 : ℝ) ≤ θ^2*Y^2 := by nlinarith only [hθsq]
  have hd : 0 < Real.pi^2 := by positivity
  rw [show 2*θ^2/Real.pi^2*(c*Y^2*r) = ((2*c)* (θ^2*Y^2)*r)/Real.pi^2 by ring]
  apply (div_le_div_iff₀ hC hd).mpr
  have hstep : 10 ≤ (2*c*C)*(θ^2*Y^2) := by
    have hl := mul_le_mul hcoef hθY (by norm_num) (by positivity : 0 ≤ 2*c*C)
    linarith only [hl]
  have hg := mul_le_mul_of_nonneg_left (hπ.trans hstep) hr
  linarith only [hg]

private theorem arc_factor_second {Y θ r c C : ℝ} (hY : 0 < Y) (hr : 0 ≤ r)
    (hc : 0 ≤ c) (hC : 0 < C) (hθ : Real.pi/(4*Y) ≤ |θ|) (hcoef : 8 ≤ c*C) :
    r/C ≤ 2*θ^2/Real.pi^2 * (c*Y^2*r) := by
  have hπ := Real.pi_pos
  have hθ' := (div_le_iff₀ (show 0 < 4*Y by positivity)).mp hθ
  have hθsq := pow_le_pow_left₀ hπ.le hθ' 2
  rw [mul_pow, sq_abs] at hθsq
  have hf : Real.pi^2 ≤ 16*(θ^2*Y^2) := by nlinarith only [hθsq]
  rw [show 2*θ^2/Real.pi^2*(c*Y^2*r) = ((2*c)*(θ^2*Y^2)*r)/Real.pi^2 by ring]
  apply (div_le_div_iff₀ hC (by positivity)).mpr
  have hcc : 16 ≤ 2*c*C := by linarith
  have ha := mul_le_mul_of_nonneg_right hcc (show 0 ≤ θ^2*Y^2 by positivity)
  linarith only [mul_le_mul_of_nonneg_right (hf.trans ha) hr]

theorem saddleLog_damp_intermediate {Y : ℝ} (hY : 32768 ≤ Y) (N : ℕ) (hN : 4*Y ≤ N)
    {θ : ℝ} (hθ : 1/(3*Y) ≤ |θ|) (hθ' : |θ| ≤ Real.pi/(2*Y)) :
    Real.exp (saddleLog Y N θ).re ≤ Real.exp (-(Y / Real.log Y) /
      (if Y ≤ 4194304 then 64 else 160)) := by
  have hY0 : 0 < Y := by linarith
  have hlog : 0 < Real.log Y := Real.log_pos (by linarith)
  let r := Y / Real.log Y
  let C : ℝ := if Y ≤ 4194304 then 64 else 160
  have hC : 0 < C := by dsimp [C]; split <;> norm_num
  have hr : 0 ≤ r := by dsimp [r]; positivity
  have hπ : Real.pi^2 ≤ 10 := by
    nlinarith [pow_le_pow_left₀ Real.pi_pos.le Real.pi_lt_d2.le 2]
  change _ ≤ Real.exp (-r/C)
  by_cases hs : |θ| ≤ Real.pi/(4*Y)
  · let c : ℝ := if Y ≤ 4194304 then 87/100 else 33/100
    have hc : 0 ≤ c := by dsimp [c]; split <;> norm_num
    have hlower : c*Y^2*r ≤ varianceThrough Y 4 := by
      rw [show c*Y^2*r = c*Y^3/Real.log Y by dsimp [r]; ring]
      dsimp [c]
      split
      · exact varianceStr4 hY ‹Y ≤ 4194304›
      · exact varianceWeak4 (not_le.mp ‹¬Y ≤ 4194304›).le
    have hcoef : 90 ≤ 2*c*C := by
      by_cases h : Y ≤ 4194304 <;> norm_num [c,C,h]
    have ht : (4 : ℝ)*Y*|θ| ≤ Real.pi := by
      have hn := (le_div_iff₀ (by positivity : 0 < 4*Y)).mp hs
      linarith
    have hpoint := saddleLog_damp_chord hY0 N 4 (by exact_mod_cast hN) (by exact_mod_cast ht)
    refine hpoint.trans (Real.exp_le_exp.mpr ?_)
    have he := arc_factor_ge hY0 hr hc hC hπ hθ hcoef
    have he' := mul_le_mul_of_nonneg_left hlower (by positivity : 0 ≤ 2*θ^2/Real.pi^2)
    simpa only [neg_div, neg_mul] using neg_le_neg (he.trans he')
  · let c : ℝ := if Y ≤ 4194304 then 28/100 else 5/100
    have hc : 0 ≤ c := by dsimp [c]; split <;> norm_num
    have hlower : c*Y^2*r ≤ varianceThrough Y 2 := by
      rw [show c*Y^2*r = c*Y^3/Real.log Y by dsimp [r]; ring]
      dsimp [c]
      split
      · exact varianceStr2 hY ‹Y ≤ 4194304›
      · exact varianceWeak2 (not_le.mp ‹¬Y ≤ 4194304›).le
    have hcoef : 8 ≤ c*C := by
      by_cases h : Y ≤ 4194304 <;> norm_num [c,C,h]
    have hz : (2 : ℝ)*Y ≤ N := by linarith
    have ht : (2 : ℝ)*Y*|θ| ≤ Real.pi := by
      have hn := (le_div_iff₀ (by positivity : 0 < 2*Y)).mp hθ'
      linarith
    have hpoint := saddleLog_damp_chord hY0 N 2 (by exact_mod_cast hz) (by exact_mod_cast ht)
    refine hpoint.trans (Real.exp_le_exp.mpr ?_)
    have he := arc_factor_second hY0 hr hc hC (not_le.mp hs).le hcoef
    have he' := mul_le_mul_of_nonneg_left hlower (by positivity : 0 ≤ 2*θ^2/Real.pi^2)
    simpa only [neg_div, neg_mul] using neg_le_neg (he.trans he')

end A046675

namespace A046675

open Real Set MeasureTheory
open scoped Interval

theorem saddleIntegrand_continuous {Y : ℝ} (hY : 0 < Y) (N : ℕ) (A B : ℝ) :
    Continuous (saddleIntegrand Y N A B) := by
  have h : Continuous (saddleLog Y N) := (contDiff_centeredTiltedLog (oddPrimes N) (saddleOdds Y) (fun p => (p : ℝ)) _
    (fun p _ => saddleOdds_nonneg Y p)
    (fun p hp => saddleOdds_lt_one hY (by have := (oddPrimes_mem_iff.mp hp).2.2; omega))).continuous
  unfold saddleIntegrand
  dsimp only
  have hr := Real.continuous_exp.comp (Complex.continuous_re.comp h)
  have hc := Real.continuous_cos.comp (Complex.continuous_im.comp h)
  have hs := Real.continuous_sin.comp (Complex.continuous_im.comp h)
  exact (((continuous_const.mul hr).mul Real.continuous_cos).mul hc).add
    (((continuous_const.mul hr).mul Real.continuous_sin).mul hs)

private theorem sqrt_mul_exp_neg_scale {r C r₀ : ℝ} (hr₀ : 2500 ≤ r₀) (hr : r₀ ≤ r)
    (hC : 0 < C) (hc : 16*24*C^4 ≤ (1/100 : ℝ)*(50*r₀^3)) :
    16*Real.sqrt r * Real.exp (-r/C) ≤ (1/100 : ℝ) := by
  have hr0 : 0 < r₀ := by linarith
  have hr' : 0 < r := hr0.trans_le hr
  have hs : 50 ≤ Real.sqrt r := (Real.le_sqrt (by norm_num) hr'.le).mpr (by
    norm_num
    exact hr₀.trans hr)
  have hs' : Real.sqrt r ≤ r/50 := by
    apply (le_div_iff₀ (by norm_num : (0 : ℝ) < 50)).mpr
    have h := mul_le_mul_of_nonneg_left hs (Real.sqrt_nonneg r)
    rw [Real.mul_self_sqrt hr'.le] at h
    exact h
  have he : Real.exp (-r/C) ≤ 24*(C/r)^4 := by
    have h := Real.pow_div_factorial_le_exp (r/C) (show 0 ≤ r/C by positivity) 4
    norm_num at h
    rw [show -r/C = -(r/C) by ring, Real.exp_neg]
    have ht := (inv_le_inv₀ (Real.exp_pos (r/C))
      (show 0 < (r/C)^4/24 by positivity)).mpr h
    refine ht.trans_eq ?_
    field_simp
    <;> ring
  calc
    _ ≤ 16*(r/50)*(24*(C/r)^4) := by
      exact mul_le_mul (mul_le_mul_of_nonneg_left hs' (by norm_num)) he
        (Real.exp_pos _).le (by positivity)
    _ = (16*24*C^4)/(50*r^3) := by
      field_simp
      <;> ring
    _ ≤ _ := (div_le_iff₀ (by positivity)).mpr (hc.trans
      (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ hr0.le hr 3) (by norm_num)) (by norm_num)))

theorem saddle_intermediate_integrals {Y : ℝ} (hY : 32768 ≤ Y) (N : ℕ)
    (hN : 4*Y ≤ N) (A B : ℝ) (hA : 0 < A) (hB : 0 ≤ B) (hAB : B/A ≤ 2*Y) :
    let h : ℝ := 1/(3*Y)
    let H : ℝ := Real.pi/(2*Y)
    let v := tiltedVariance (oddPrimes N) (saddleOdds Y) (fun p => (p : ℝ));
    -(1/100 : ℝ)*A*gaussianMass v ≤
      (∫ θ in -H..(-h), saddleIntegrand Y N A B θ) +
      (∫ θ in h..H, saddleIntegrand Y N A B θ) := by
  intro h H v
  let r := Y / Real.log Y
  let C : ℝ := if Y ≤ 4194304 then 64 else 160
  let M := 5*A*Real.exp (-r/C)
  have hY0 : 0 < Y := by linarith
  have hlog : 0 < Real.log Y := Real.log_pos (by linarith)
  have hr : 0 < r := by dsimp [r]; positivity
  have hh : 0 < h := by dsimp [h]; positivity
  have hH : 0 < H := by dsimp [H]; positivity
  have hhH : h ≤ H := by
    dsimp [h,H]
    apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
    nlinarith [mul_le_mul_of_nonneg_right Real.pi_gt_three.le hY0.le]
  have hneg : -H ≤ -h := neg_le_neg hhH
  have hB' : B ≤ 2*Y*A := (div_le_iff₀ hA).mp hAB
  have habs (θ : ℝ) (hl : h ≤ |θ|) (hθ : |θ| ≤ H) :
      |saddleIntegrand Y N A B θ| ≤ M := by
    unfold saddleIntegrand
    dsimp only
    refine (saddle_integrand_abs_le A B _ θ _ hA.le hB).trans ?_
    have hAB' : A+B * |θ| ≤ 5*A := by
      have h := mul_le_mul hB' hθ (abs_nonneg _) (by positivity : 0 ≤ 2*Y*A)
      have he : 2*Y*A*H = A*Real.pi := by dsimp [H]; field_simp <;> ring
      rw [he] at h
      have hp : Real.pi ≤ 4 := by linarith [Real.pi_lt_d2]
      linarith only [h, mul_le_mul_of_nonneg_left hp hA.le]
    exact mul_le_mul hAB' (saddleLog_damp_intermediate hY N hN hl hθ)
      (Real.exp_pos _).le (by positivity)
  have hlbound (θ : ℝ) (hθ : θ ∈ Icc (-H) (-h)) :
      -M ≤ saddleIntegrand Y N A B θ := by
    have ht : θ ≤ 0 := by linarith [hθ.2]
    have h := habs θ (by rw [abs_of_nonpos ht]; linarith [hθ.2])
      (by rw [abs_of_nonpos ht]; linarith [hθ.1])
    exact (abs_le.mp h).1
  have hrbound (θ : ℝ) (hθ : θ ∈ Icc h H) :
      -M ≤ saddleIntegrand Y N A B θ := by
    have ht : 0 ≤ θ := hh.le.trans hθ.1
    have h := habs θ (by simpa [abs_of_nonneg ht] using hθ.1)
      (by simpa [abs_of_nonneg ht] using hθ.2)
    exact (abs_le.mp h).1
  have hf := saddleIntegrand_continuous hY0 N A B
  have hL : (∫ _ : ℝ in -H..(-h), -M) ≤ ∫ θ in -H..(-h), saddleIntegrand Y N A B θ :=
    intervalIntegral.integral_mono_on hneg (continuous_const.intervalIntegrable _ _)
      (hf.intervalIntegrable _ _) hlbound
  have hR : (∫ _ : ℝ in h..H, -M) ≤ ∫ θ in h..H, saddleIntegrand Y N A B θ :=
    intervalIntegral.integral_mono_on hhH (continuous_const.intervalIntegrable _ _)
      (hf.intervalIntegrable _ _) hrbound
  rw [intervalIntegral.integral_const, smul_eq_mul] at hL hR
  have hM : 0 ≤ M := by dsimp [M]; positivity
  have hsum : -(2*H)*M ≤
      (∫ θ in -H..(-h), saddleIntegrand Y N A B θ) +
      (∫ θ in h..H, saddleIntegrand Y N A B θ) := by
    nlinarith only [hL, hR, mul_nonneg hh.le hM]
  refine le_trans ?_ hsum
  have hnum : 16 * Real.sqrt r * Real.exp (-r/C) ≤ (1/100 : ℝ) := by
    by_cases hs : Y ≤ 4194304
    · have hrr : (2500 : ℝ) ≤ r := by
        apply (le_div_iff₀ hlog).mpr
        linarith [(div_le_iff₀ hY0).mp (log_div_le_32768 hY)]
      exact sqrt_mul_exp_neg_scale le_rfl hrr (by simp [C,hs]) (by norm_num [C,hs])
    · have hrr : (262144 : ℝ) ≤ r := by
        apply (le_div_iff₀ hlog).mpr
        linarith [(div_le_iff₀ hY0).mp (log_div_le_4194304 (not_le.mp hs).le)]
      exact sqrt_mul_exp_neg_scale (by norm_num) hrr (by simp [C,hs]) (by norm_num [C,hs])
  have hv0 : 0 < v := by
    have hv := tiltedVariance_saddleOdds_ge hY0 4 N (by exact_mod_cast hN)
    by_cases hs : Y ≤ 4194304
    · exact (by positivity : 0 < (87/100 : ℝ)*Y^3/Real.log Y).trans_le ((varianceStr4 hY hs).trans hv)
    · exact (by positivity : 0 < (33/100 : ℝ)*Y^3/Real.log Y).trans_le
        ((varianceWeak4 (not_le.mp hs).le).trans hv)
  have hvmax : v ≤ 5*Y^2*r := by
    rw [show 5*Y^2*r = 5*Y^3/Real.log Y by dsimp [r]; ring]
    exact tiltedVariance_saddleOdds_le hY N
  have hgauss : 1/(Y*Real.sqrt r) ≤ gaussianMass v := by
    unfold gaussianMass
    apply (sq_le_sq₀ (by positivity) (Real.sqrt_nonneg _)).mp
    rw [Real.sq_sqrt (by positivity), div_pow, one_pow, mul_pow, Real.sq_sqrt hr.le]
    apply (div_le_div_iff₀ (by positivity) hv0).mpr
    simp only [one_mul]
    have hp : (5 : ℝ) ≤ 2*Real.pi := by linarith [Real.pi_gt_three]
    exact hvmax.trans (show 5*Y^2*r ≤ 2*Real.pi*(Y^2*r) by
      rw [mul_assoc 5]
      exact mul_le_mul_of_nonneg_right hp (by positivity))
  have boundM : (2*H)*M ≤ (1/100 : ℝ)*A*gaussianMass v := by
    calc
      _ = (5*Real.pi)*A*Real.exp (-r/C)/Y := by dsimp [H,M]; field_simp <;> ring
      _ ≤ 16*A*Real.exp (-r/C)/Y := by
        gcongr
        linarith [Real.pi_lt_d2]
      _ ≤ (1/100 : ℝ)*A*(1/(Y*Real.sqrt r)) := by
        apply (mul_le_mul_iff_of_pos_right (show 0 < Y*Real.sqrt r by positivity)).mp
        rw [show 16*A*Real.exp (-r/C)/Y*(Y*Real.sqrt r) =
          A*(16*Real.sqrt r*Real.exp (-r/C)) by field_simp <;> ring]
        rw [show (1/100 : ℝ)*A*(1/(Y*Real.sqrt r))*(Y*Real.sqrt r) =
          A*(1/100) by field_simp <;> ring]
        exact mul_le_mul_of_nonneg_left hnum hA.le
      _ ≤ _ := mul_le_mul_of_nonneg_left hgauss (by positivity)
  linarith only [boundM]

end A046675

namespace A046675

open Real Finset Set

noncomputable def cutoffOddPrimes (D : ℝ) : Finset ℕ := oddPrimes ⌊D⌋₊

noncomputable def cutoffVariance (Y D : ℝ) : ℝ :=
  tiltedVariance (cutoffOddPrimes D) (saddleOdds Y) (fun p => (p : ℝ))

theorem cutoffOddPrimes_subset {D : ℝ} (hD : 0 ≤ D) (N : ℕ)
    (hN : D ≤ N) : cutoffOddPrimes D ⊆ oddPrimes N := by
  intro p hp
  have h := oddPrimes_mem_iff.mp hp
  exact oddPrimes_mem_iff.mpr
    ⟨h.1.trans (by exact_mod_cast (Nat.floor_le hD).trans hN), h.2.1, h.2.2⟩

private theorem oddsWeight_ge_of_le {Y : ℝ} (hY : 0 < Y) (p : ℕ) (hp : (p : ℝ) ≤ Y) :
    (19/100 : ℝ) ≤ logisticWeight (saddleOdds Y p) := by
  have he : (25/68 : ℝ) ≤ Real.exp (-1) := by
    rw [Real.exp_neg, show (25/68 : ℝ) = (68/25 : ℝ)⁻¹ by norm_num]
    exact (inv_le_inv₀ (by norm_num) (Real.exp_pos _)).2 (by linarith [Real.exp_one_lt_d9])
  have hq : Real.exp (-1) ≤ saddleOdds Y p :=
    Real.exp_le_exp.mpr ((le_div_iff₀ hY).mpr (by linarith))
  have hq' : saddleOdds Y p ≤ 1 :=
    Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (by positivity)) hY.le)
  exact (by norm_num [logisticWeight] : (19/100 : ℝ) ≤ logisticWeight (25/68)).trans
    (logisticWeight_mono (by norm_num) (he.trans hq) hq')

theorem cutoffVariance_band_lower {Y D a : ℝ} (hD : 1 < D) (hDY : D ≤ Y)
    (ha : 2 ≤ a) (haD : a ≤ D) (T : ℝ)
    (hT : T ≤ Chebyshev.theta D - Chebyshev.theta a) :
    (19/100 : ℝ) * a^2 * T / Real.log D ≤ cutoffVariance Y D := by
  let band := Nat.primesLE ⌊D⌋₊ \ Nat.primesLE ⌊a⌋₊
  have ha0 : 0 ≤ a := by linarith
  have hD0 : 0 ≤ D := by linarith
  have hY0 : 0 < Y := by linarith
  have hlog : 0 < Real.log D := Real.log_pos hD
  have hmem (p : ℕ) (hp : p ∈ band) : a < p ∧ (p : ℝ) ≤ D ∧ p.Prime := by
    obtain ⟨hp', ha'⟩ := Finset.mem_sdiff.mp hp
    obtain ⟨hple,hpr⟩ := Nat.mem_primesLE.mp hp'
    have alt : ¬p ≤ ⌊a⌋₊ := fun h => ha' (Nat.mem_primesLE.mpr ⟨h,hpr⟩)
    exact ⟨(Nat.floor_lt ha0).mp (lt_of_not_ge alt), (Nat.le_floor_iff hD0).mp hple,hpr⟩
  have hsub : band ⊆ cutoffOddPrimes D := by
    intro p hp
    have hh := hmem p hp
    exact oddPrimes_mem_iff.mpr
      ⟨(Nat.le_floor_iff hD0).mpr hh.2.1,hh.2.2,by exact_mod_cast ha.trans_lt hh.1⟩
  have hmass : T ≤ (band.card : ℝ)*Real.log D := by
    have he : (∑ p ∈ band, Real.log p) = Chebyshev.theta D - Chebyshev.theta a := by
      rw [Chebyshev.theta_eq_sum_primesLE, Chebyshev.theta_eq_sum_primesLE]
      have h := Finset.sum_sdiff (f := fun p : ℕ => Real.log p)
        (Nat.primesLE_mono (Nat.floor_le_floor haD))
      dsimp [band]
      linarith
    calc
      _ ≤ ∑ p ∈ band, Real.log p := he.symm ▸ hT
      _ ≤ ∑ _p ∈ band, Real.log D :=
        Finset.sum_le_sum fun p hp => Real.log_le_log (by have := (hmem p hp).1; linarith)
          (hmem p hp).2.1
      _ = _ := by rw [Finset.sum_const, nsmul_eq_mul]
  have hvar : (19/100 : ℝ)*a^2*(band.card : ℝ) ≤ cutoffVariance Y D := by
    unfold cutoffVariance
    rw [tiltedVariance_saddleOdds_eq]
    calc
      _ = ∑ p ∈ band, (19/100 : ℝ)*a^2 := by rw [Finset.sum_const,nsmul_eq_mul]; ring
      _ ≤ ∑ p ∈ band, varianceAt Y p := by
        apply Finset.sum_le_sum
        intro p hp
        have h := hmem p hp
        unfold varianceAt
        rw [show Real.exp (-(p : ℝ)/Y) = saddleOdds Y p by rfl]
        exact (mul_comm ((19/100 : ℝ)) _).le.trans (mul_le_mul
          (pow_le_pow_left₀ ha0 h.1.le 2)
          (oddsWeight_ge_of_le hY0 p (h.2.1.trans hDY)) (by norm_num) (sq_nonneg _))
      _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg hsub (by
        intro p _ _
        unfold varianceAt logisticWeight
        positivity)
  apply (div_le_iff₀ hlog).mpr
  have hh := mul_le_mul_of_nonneg_left hmass (show 0 ≤ (19/100 : ℝ)*a^2 by positivity)
  have hv := mul_le_mul_of_nonneg_right hvar hlog.le
  linarith only [hh, hv]

theorem cutoffVariance_strong {Y D : ℝ} (hD : 32768 ≤ D) (hDhi : D ≤ 16777216)
    (hDY : D ≤ Y) : D^3/(47*Real.log D) ≤ cutoffVariance Y D := by
  have hθD := (thetaBoundsFull (x := D) (by linarith) hDhi).1
  have hθh := (thetaBoundsFull (x := D/2) (by linarith) (by linarith)).2
  have H := cutoffVariance_band_lower (by linarith) hDY
    (a := D/2) (by linarith) (by linarith) ((45/100)*D) (by linarith)
  refine le_trans ?_ H
  have hd0 : 0 ≤ D := by linarith
  have hlog := Real.log_pos (by linarith : 1 < D)
  field_simp
  nlinarith only [pow_nonneg hd0 3]

theorem cutoffVariance_weak {Y D : ℝ} (hD : 16777216 ≤ D) (hDY : D ≤ Y) :
    D^3/(300*Real.log D) ≤ cutoffVariance Y D := by
  have hθD := theta_lower D (by linarith)
  have hθh := theta_upper (D/4) (by linarith)
  have H := cutoffVariance_band_lower (by linarith) hDY
    (a := D/4) (by linarith) (by linarith) ((3/10)*D) (by linarith)
  refine le_trans ?_ H
  have hd0 : 0 ≤ D := by linarith
  have hlog := Real.log_pos (by linarith : 1 < D)
  field_simp
  nlinarith only [pow_nonneg hd0 3]

theorem saddleLog_damp_cutoff {Y D : ℝ} (hY : 0 < Y) (hD : 0 ≤ D)
    (N : ℕ) (hN : D ≤ N) {θ : ℝ} (hθ : D * |θ| ≤ Real.pi) :
    Real.exp (saddleLog Y N θ).re ≤
      Real.exp (-(2*θ^2/Real.pi^2) * cutoffVariance Y D) := by
  let S := oddPrimes N
  let R := cutoffOddPrimes D
  let Q := saddleOdds Y
  have hsub : R ⊆ S := cutoffOddPrimes_subset hD N hN
  have hq (p : ℕ) (_ : p ∈ S) : 0 ≤ Q p := saddleOdds_nonneg Y p
  have hq' (p : ℕ) (hp : p ∈ S) : Q p < 1 :=
    saddleOdds_lt_one hY (by have := (oddPrimes_mem_iff.mp hp).2.2; omega)
  refine exp_re_centeredTiltedLog_le_chord S R Q (fun p => (p : ℝ)) _ θ hsub hq hq' ?_
  intro p hp
  have hn := (oddPrimes_mem_iff.mp hp).1
  have hle := (Nat.le_floor_iff hD).mp hn
  rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ (p : ℝ))]
  exact (mul_le_mul_of_nonneg_right hle (abs_nonneg θ)).trans hθ

end A046675

namespace A046675

open Real

theorem log_div_le_16777216 {D : ℝ} (hD : 16777216 ≤ D) :
    Real.log D / D ≤ 17 / 16777216 := by
  have h := log_div_le_pow2 24 (by decide) (Y := D) (by norm_num; exact hD)
  norm_num at h ⊢
  linarith

theorem saddleLog_damp_outer_chord {Y : ℝ} (hY : 32768 ≤ Y) (N : ℕ) (hN : Y ≤ N)
    {θ : ℝ} (ha : Real.pi/Y ≤ |θ|) (hb : |θ| ≤ Real.pi/32768) :
    Real.exp (saddleLog Y N θ).re ≤ Real.exp (-120) := by
  have hY0 : 0 < Y := by linarith
  have hθ : 0 < |θ| := (by positivity : 0 < Real.pi/Y).trans_le ha
  let D := Real.pi / |θ|
  have hD : 32768 ≤ D := by
    apply (le_div_iff₀ hθ).mpr
    have hh := (le_div_iff₀ (by norm_num : (0 : ℝ) < 32768)).mp hb
    linarith
  have hDY : D ≤ Y := by
    apply (div_le_iff₀ hθ).mpr
    have hh := (div_le_iff₀ hY0).mp ha
    linarith
  have hd0 : 0 < D := by linarith
  have hlog : 0 < Real.log D := Real.log_pos (by linarith)
  have heq : D*|θ| = Real.pi := by dsimp [D]; field_simp
  have hsq : D^2*θ^2 = Real.pi^2 := by
    rw [← sq_abs θ]
    rw [← mul_pow, heq]
  have hbound := saddleLog_damp_cutoff hY0 hd0.le N (hDY.trans hN) heq.le
  refine hbound.trans (Real.exp_le_exp.mpr ?_)
  rw [show -(2*θ^2/Real.pi^2)*cutoffVariance Y D = -(2*θ^2/Real.pi^2*cutoffVariance Y D) by ring]
  apply neg_le_neg
  have he (C : ℝ) (hC : 0 < C) :
      2*θ^2/Real.pi^2 * (D^3/(C*Real.log D)) = 2*D/(C*Real.log D) := by
    field_simp
    all_goals nlinarith only [hsq, congrArg (fun x : ℝ => x*D) hsq]
  by_cases hs : D ≤ 16777216
  · have H := (div_le_iff₀ hd0).mp (log_div_le_32768 hD)
    have hE : (120 : ℝ) ≤ 2*D/(47*Real.log D) := by
      exact (le_div_iff₀ (by positivity)).mpr (by linarith)
    rw [← he 47 (by norm_num)] at hE
    exact hE.trans (mul_le_mul_of_nonneg_left (cutoffVariance_strong hD hs hDY) (by positivity))
  · have H := (div_le_iff₀ hd0).mp (log_div_le_16777216 (not_le.mp hs).le)
    have hE : (120 : ℝ) ≤ 2*D/(300*Real.log D) := by
      exact (le_div_iff₀ (by positivity)).mpr (by linarith)
    rw [← he 300 (by norm_num)] at hE
    exact hE.trans (mul_le_mul_of_nonneg_left (cutoffVariance_weak (not_le.mp hs).le hDY)
      (by positivity))

theorem saddleLog_damp_outer_near {Y : ℝ} (hY : 32768 ≤ Y) (N : ℕ) (hN : Y ≤ N)
    {θ : ℝ} (ha : Real.pi/(2*Y) ≤ |θ|) (hb : |θ| ≤ Real.pi/Y) :
    Real.exp (saddleLog Y N θ).re ≤
      Real.exp (-(Y/Real.log Y)/(if Y ≤ 16777216 then 94 else 600)) := by
  have hY0 : 0 < Y := by linarith
  have hlog : 0 < Real.log Y := Real.log_pos (by linarith)
  have hπ := Real.pi_pos
  have hs : Y*|θ| ≤ Real.pi := by
    have := (le_div_iff₀ hY0).mp hb
    linarith
  have hlarge : Real.pi^2 ≤ 4*(θ^2*Y^2) := by
    have h := (div_le_iff₀ (by positivity : 0 < 2*Y)).mp ha
    have hh := pow_le_pow_left₀ hπ.le h 2
    rw [mul_pow, sq_abs] at hh
    nlinarith only [hh]
  have hbound := saddleLog_damp_cutoff hY0 hY0.le N hN hs
  refine hbound.trans (Real.exp_le_exp.mpr ?_)
  rw [neg_div, show -(2*θ^2/Real.pi^2)*cutoffVariance Y Y = -(2*θ^2/Real.pi^2*cutoffVariance Y Y) by ring]
  apply neg_le_neg
  have hfactor (C : ℝ) (hC : 0 < C) :
      (Y/Real.log Y)/(2*C) ≤
        (2*θ^2/Real.pi^2) * (Y^3/(C*Real.log Y)) := by
    rw [div_div, show (2*θ^2/Real.pi^2)*(Y^3/(C*Real.log Y)) =
      (2*θ^2*Y^3)/(Real.pi^2*(C*Real.log Y)) by ring]
    apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
    nlinarith only [mul_le_mul_of_nonneg_right hlarge (show 0 ≤ C*Real.log Y*Y by positivity)]
  split
  · norm_num at ⊢
    simpa only [show (2 : ℝ)*47 = 94 by norm_num] using (hfactor 47 (by norm_num)).trans (mul_le_mul_of_nonneg_left
      (cutoffVariance_strong hY ‹Y ≤ 16777216› le_rfl) (by positivity))
  · norm_num at ⊢
    simpa only [show (2 : ℝ)*300 = 600 by norm_num] using (hfactor 300 (by norm_num)).trans (mul_le_mul_of_nonneg_left
      (cutoffVariance_weak (not_le.mp ‹¬Y ≤ 16777216›).le le_rfl) (by positivity))

end A046675

namespace A046675

open Real Set MeasureTheory
open scoped Interval

theorem saddle_annulus_integrals_lower {Y : ℝ} (hY : 0 < Y) (N : ℕ) (A B : ℝ)
    {a b M : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hM : 0 ≤ M)
    (hpoint : ∀ θ : ℝ, a ≤ |θ| → |θ| ≤ b → |saddleIntegrand Y N A B θ| ≤ M) :
    -2*(b-a)*M ≤
      (∫ θ in -b..(-a), saddleIntegrand Y N A B θ) +
      (∫ θ in a..b, saddleIntegrand Y N A B θ) := by
  have hL (θ : ℝ) (hθ : θ ∈ Icc (-b) (-a)) : -M ≤ saddleIntegrand Y N A B θ := by
    have hneg : θ ≤ 0 := hθ.2.trans (neg_nonpos.mpr ha)
    apply (abs_le.mp (hpoint θ ?_ ?_)).1
    · rw [abs_of_nonpos hneg]
      linarith [hθ.2]
    · rw [abs_of_nonpos hneg]
      linarith [hθ.1]
  have hR (θ : ℝ) (hθ : θ ∈ Icc a b) : -M ≤ saddleIntegrand Y N A B θ :=
    (abs_le.mp (hpoint θ (by simpa [abs_of_nonneg (ha.trans hθ.1)] using hθ.1)
      (by simpa [abs_of_nonneg (ha.trans hθ.1)] using hθ.2))).1
  have hf := saddleIntegrand_continuous hY N A B
  have hl : (∫ _ : ℝ in -b..(-a), -M) ≤ ∫ θ in -b..(-a), saddleIntegrand Y N A B θ :=
    intervalIntegral.integral_mono_on (neg_le_neg hab) (continuous_const.intervalIntegrable _ _)
      (hf.intervalIntegrable _ _) hL
  have hr : (∫ _ : ℝ in a..b, -M) ≤ ∫ θ in a..b, saddleIntegrand Y N A B θ :=
    intervalIntegral.integral_mono_on hab (continuous_const.intervalIntegrable _ _)
      (hf.intervalIntegrable _ _) hR
  rw [intervalIntegral.integral_const, smul_eq_mul] at hl hr
  linarith only [hl,hr]

theorem gaussianMass_lower_for_saddle {Y : ℝ} (hY : 32768 ≤ Y) (N : ℕ) (hN : 4*Y ≤ N) :
    1/(Y*Real.sqrt (Y/Real.log Y)) ≤ gaussianMass
      (tiltedVariance (oddPrimes N) (saddleOdds Y) (fun p => (p : ℝ))) := by
  have hY0 : 0 < Y := by linarith
  have hlog : 0 < Real.log Y := Real.log_pos (by linarith)
  let v := tiltedVariance (oddPrimes N) (saddleOdds Y) (fun p => (p : ℝ))
  let r := Y/Real.log Y
  have hr : 0 < r := by dsimp [r]; positivity
  have hv0 : 0 < v := by
    have hv := tiltedVariance_saddleOdds_ge hY0 4 N (by exact_mod_cast hN)
    by_cases hs : Y ≤ 4194304
    · exact (by positivity : 0 < (87/100 : ℝ)*Y^3/Real.log Y).trans_le ((varianceStr4 hY hs).trans hv)
    · exact (by positivity : 0 < (33/100 : ℝ)*Y^3/Real.log Y).trans_le
        ((varianceWeak4 (not_le.mp hs).le).trans hv)
  have hvmax : v ≤ 5*Y^2*r := by
    rw [show 5*Y^2*r = 5*Y^3/Real.log Y by dsimp [r]; ring]
    exact tiltedVariance_saddleOdds_le hY N
  change 1/(Y*Real.sqrt r) ≤ gaussianMass v
  unfold gaussianMass
  apply (sq_le_sq₀ (by positivity) (Real.sqrt_nonneg _)).mp
  rw [Real.sq_sqrt (by positivity), div_pow, one_pow, mul_pow, Real.sq_sqrt hr.le]
  apply (div_le_div_iff₀ (by positivity) hv0).mpr
  simp only [one_mul]
  have hp : (5 : ℝ) ≤ 2*Real.pi := by linarith [Real.pi_gt_three]
  exact hvmax.trans (show 5*Y^2*r ≤ 2*Real.pi*(Y^2*r) by
    rw [mul_assoc 5]
    exact mul_le_mul_of_nonneg_right hp (by positivity))

private theorem outerNear_numeric {r C r₀ : ℝ} (hr₀ : 2500 ≤ r₀) (hr : r₀ ≤ r)
    (hC : 0 < C) (hc : 26*120*C^5 ≤ (1/100 : ℝ)*(50*r₀^4)) :
    26*Real.sqrt r * Real.exp (-r/C) ≤ (1/100 : ℝ) := by
  have hr0 : 0 < r₀ := by linarith
  have hr' := hr0.trans_le hr
  have hs : 50 ≤ Real.sqrt r := (Real.le_sqrt (by norm_num) hr'.le).mpr (by
    norm_num
    exact hr₀.trans hr)
  have hs' : Real.sqrt r ≤ r/50 := by
    apply (le_div_iff₀ (by norm_num : (0 : ℝ) < 50)).mpr
    have h := mul_le_mul_of_nonneg_left hs (Real.sqrt_nonneg r)
    rw [Real.mul_self_sqrt hr'.le] at h
    exact h
  have he : Real.exp (-r/C) ≤ 120*(C/r)^5 := by
    have h := Real.pow_div_factorial_le_exp (r/C) (by positivity) 5
    norm_num at h
    rw [show -r/C = -(r/C) by ring, Real.exp_neg]
    have ht := (inv_le_inv₀ (Real.exp_pos (r/C))
      (show 0 < (r/C)^5/120 by positivity)).mpr h
    refine ht.trans_eq ?_
    field_simp
    <;> ring
  calc
    _ ≤ 26*(r/50)*(120*(C/r)^5) :=
      mul_le_mul (mul_le_mul_of_nonneg_left hs' (by norm_num)) he
        (Real.exp_pos _).le (by positivity)
    _ = (26*120*C^5)/(50*r^4) := by
      field_simp
      <;> ring
    _ ≤ _ := (div_le_iff₀ (by positivity)).mpr (hc.trans
      (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ hr0.le hr 4) (by norm_num)) (by norm_num)))

theorem saddle_nearOuter_integrals {Y : ℝ} (hY : 32768 ≤ Y) (N : ℕ) (hN : 4*Y ≤ N)
    (A B : ℝ) (hA : 0 < A) (hB : 0 ≤ B) (hAB : B/A ≤ 2*Y) :
    let a : ℝ := Real.pi/(2*Y)
    let b : ℝ := Real.pi/Y
    let v := tiltedVariance (oddPrimes N) (saddleOdds Y) (fun p => (p : ℝ));
    -(1/100 : ℝ)*A*gaussianMass v ≤
      (∫ θ in -b..(-a), saddleIntegrand Y N A B θ) +
      (∫ θ in a..b, saddleIntegrand Y N A B θ) := by
  intro a b v
  have hY0 : 0 < Y := by linarith
  have hlog : 0 < Real.log Y := Real.log_pos (by linarith)
  have ha : 0 ≤ a := by dsimp [a]; positivity
  have hb : 0 < b := by dsimp [b]; positivity
  have hab : a ≤ b := by dsimp [a,b]; gcongr <;> linarith
  let r := Y/Real.log Y
  have hr : 0 < r := by dsimp [r]; positivity
  let C : ℝ := if Y ≤ 16777216 then 94 else 600
  let M := 8*A*Real.exp (-r/C)
  have hM : 0 ≤ M := by dsimp [M]; positivity
  have hB' := (div_le_iff₀ hA).mp hAB
  have hpoint (θ : ℝ) (haθ : a ≤ |θ|) (hbθ : |θ| ≤ b) :
      |saddleIntegrand Y N A B θ| ≤ M := by
    unfold saddleIntegrand
    dsimp only
    refine (saddle_integrand_abs_le A B _ θ _ hA.le hB).trans ?_
    have hmul := mul_le_mul hB' hbθ (abs_nonneg θ) (show 0 ≤ 2*Y*A by positivity)
    rw [show 2*Y*A*b = A*(2*Real.pi) by dsimp [b]; field_simp <;> ring] at hmul
    have hp : 2*Real.pi ≤ 7 := by linarith [Real.pi_lt_d2]
    have hf : A+B*|θ| ≤ 8*A := by linarith only [hmul, mul_le_mul_of_nonneg_left hp hA.le]
    exact mul_le_mul hf (saddleLog_damp_outer_near hY N (by linarith) haθ hbθ)
      (Real.exp_pos _).le (by positivity)
  have H := saddle_annulus_integrals_lower hY0 N A B ha hab hM hpoint
  refine le_trans ?_ H
  have Hnum : 26*Real.sqrt r*Real.exp (-r/C) ≤ (1/100 : ℝ) := by
    by_cases hs : Y ≤ 16777216
    · have hrr : (2900 : ℝ) ≤ r := by
        apply (le_div_iff₀ hlog).mpr
        linarith [(div_le_iff₀ hY0).mp (log_div_le_32768 hY)]
      exact outerNear_numeric (by norm_num) hrr (by simp [C,hs]) (by norm_num [C,hs])
    · have hrr : (900000 : ℝ) ≤ r := by
        apply (le_div_iff₀ hlog).mpr
        linarith [(div_le_iff₀ hY0).mp (log_div_le_16777216 (not_le.mp hs).le)]
      exact outerNear_numeric (by norm_num) hrr (by simp [C,hs]) (by norm_num [C,hs])
  have hW : 2*(b-a)*M ≤ (1/100 : ℝ)*A*gaussianMass v := by
    calc
      _ = 8*Real.pi*A*Real.exp (-r/C)/Y := by dsimp [M,a,b]; field_simp <;> ring
      _ ≤ 26*A*Real.exp (-r/C)/Y := by
        gcongr
        linarith [Real.pi_lt_d2]
      _ ≤ (1/100 : ℝ)*A*(1/(Y*Real.sqrt r)) := by
        apply (mul_le_mul_iff_of_pos_right (by positivity : 0 < Y*Real.sqrt r)).mp
        rw [show 26*A*Real.exp (-r/C)/Y*(Y*Real.sqrt r) =
          A*(26*Real.sqrt r*Real.exp (-r/C)) by field_simp <;> ring]
        rw [show (1/100 : ℝ)*A*(1/(Y*Real.sqrt r))*(Y*Real.sqrt r) =
          A*(1/100) by field_simp <;> ring]
        exact mul_le_mul_of_nonneg_left Hnum hA.le
      _ ≤ _ := mul_le_mul_of_nonneg_left (gaussianMass_lower_for_saddle hY N hN) (by positivity)
  linarith only [hW]

end A046675

namespace A046675

open MeasureTheory Polynomial

private noncomputable def differencePolynomial (N : ℕ) : ℤ[X] :=
  (1 - X ^ 2) * ∏ p ∈ oddPrimes N, (1 + X ^ p)

theorem coeff_differencePolynomial (n N : ℕ) (hn : 2 ≤ n) (hN : n ≤ N) :
    (differencePolynomial N).coeff n = (-1 : ℤ) ^ n * OMA.S_oeis_a046675.a n := by
  rw [coefficient_identity n hn, q_eq_cutoff n N hN, q_eq_cutoff (n - 2) N (by omega)]
  simp only [differencePolynomial, sub_mul, one_mul, coeff_sub, coeff_X_pow_mul', if_pos hn]

theorem target_iff_fourier_integral (n N : ℕ) (hn : 2 ≤ n) (hN : n ≤ N)
    (r : ℝ) (hr : 0 < r) :
    (0 ≤ (-1 : ℤ) ^ n * OMA.S_oeis_a046675.a n) ↔
      0 ≤ (∫ θ : ℝ in -Real.pi..Real.pi,
        ((differencePolynomial N).map (Int.castRingHom ℂ)).eval
          ((r : ℂ) * Complex.exp (Complex.I * θ)) *
          Complex.exp (-(n : ℂ) * Complex.I * θ)).re := by
  rw [fourier_coeff, coeff_map, coeff_differencePolynomial n N hn hN]
  have hcast (z : ℤ) :
      ((2 * (Real.pi : ℂ)) * (Int.castRingHom ℂ z) * (r : ℂ) ^ n).re =
      ((2 * Real.pi) * r ^ n) * (z : ℝ) := by
    rw [← Complex.ofReal_pow]
    push_cast
    norm_num [Complex.mul_re, ← Complex.ofReal_pow]
    ring
  rw [hcast, mul_nonneg_iff_of_pos_left (by positivity : 0 < (2 * Real.pi) * r ^ n)]
  norm_cast

end A046675

namespace A046675

noncomputable def saddleMean (s : List ℕ) (t : ℝ) : ℝ :=
  (s.map fun p => (p : ℝ) / (1 + Real.exp (t * p))).sum

private theorem continuous_saddleMean (s : List ℕ) : Continuous (saddleMean s) := by
  induction s with
  | nil =>
      change Continuous (fun _ : ℝ => (0 : ℝ))
      exact continuous_const
  | cons p s ih =>
      have h : Continuous (fun t : ℝ => (p : ℝ) / (1 + Real.exp (t * p))) :=
        continuous_const.div (by fun_prop) (fun _ => by positivity)
      change Continuous ((fun t : ℝ => (p : ℝ) / (1 + Real.exp (t * p))) + saddleMean s)
      exact h.add ih

private theorem saddleMean_zero (s : List ℕ) : saddleMean s 0 = (s.sum : ℝ) / 2 := by
  induction s with
  | nil => simp [saddleMean]
  | cons p s ih =>
      change (p : ℝ) / (1 + Real.exp (0 * p)) + saddleMean s 0 =
        ((p + s.sum : ℕ) : ℝ) / 2
      rw [ih, Nat.cast_add, zero_mul, Real.exp_zero]
      ring

private theorem saddleMean_le_length_div (s : List ℕ) {t : ℝ} (ht : 0 < t) :
    saddleMean s t ≤ (s.length : ℝ) / t := by
  have hterm (p : ℕ) : (p : ℝ) / (1 + Real.exp (t * p)) ≤ 1 / t := by
    have hden : (0 : ℝ) < 1 + Real.exp (t * p) := by positivity
    apply (div_le_div_iff₀ hden ht).2
    rw [one_mul, mul_comm (p : ℝ) t]
    linarith [Real.add_one_le_exp (t * p)]
  induction s with
  | nil => simp [saddleMean]
  | cons p s ih =>
      change (p : ℝ) / (1 + Real.exp (t * p)) + saddleMean s t ≤
        ((s.length + 1 : ℕ) : ℝ) / t
      calc
        _ ≤ 1 / t + (s.length : ℝ) / t := add_le_add (hterm p) ih
        _ = _ := by rw [Nat.cast_add, Nat.cast_one, add_div, add_comm]

theorem exists_pos_saddle (s : List ℕ) {n : ℝ} (hn : 0 < n)
    (hnHalf : n < (s.sum : ℝ) / 2) :
    ∃ t > 0, saddleMean s t = n := by
  let T : ℝ := ((s.length : ℝ) + 1) / n
  have hT : 0 < T := by dsimp [T]; positivity
  have hnT : (s.length : ℝ) / T < n := by
    apply (div_lt_iff₀ hT).2
    have h : n * T = (s.length : ℝ) + 1 := by
      dsimp [T]
      rw [mul_comm n, div_mul_cancel₀ _ (ne_of_gt hn)]
    rw [h]
    linarith
  have hzero : n < saddleMean s 0 := by rwa [saddleMean_zero]
  have hnMem : n ∈ Set.Icc (saddleMean s T) (saddleMean s 0) :=
    ⟨((saddleMean_le_length_div s hT).trans_lt hnT).le, hzero.le⟩
  obtain ⟨t, ht, hmean⟩ :=
    (intermediate_value_Icc' hT.le (continuous_saddleMean s).continuousOn) hnMem
  refine ⟨t, lt_of_le_of_ne ht.1 ?_, hmean⟩
  intro h
  subst t
  exact hzero.ne hmean.symm

end A046675

namespace A046675

open Complex MeasureTheory Polynomial

noncomputable section

def saddleTimeOdds (t : ℝ) (p : ℕ) : ℝ := Real.exp (-t * (p : ℝ))

def saddleNormalizer (parts : Finset ℕ) (t : ℝ) : ℝ :=
  ∏ p ∈ parts, (1 + saddleTimeOdds t p)

private theorem saddleNormalizer_pos (parts : Finset ℕ) (t : ℝ) :
    0 < saddleNormalizer parts t := by
  exact Finset.prod_pos (fun p _ => by unfold saddleTimeOdds; positivity)

theorem tiltedMean_saddleOdds (parts : Finset ℕ) (t : ℝ) :
    tiltedMean parts (saddleTimeOdds t) (fun p : ℕ => p) = saddleMean parts.toList t := by
  rw [tiltedMean, saddleMean]
  have hcast : (do let p ← parts.toList; pure (p : ℝ)) =
      parts.toList.map (fun p : ℕ => (p : ℝ)) := by
    change parts.toList.flatMap (fun p : ℕ => [(p : ℝ)]) = _
    exact List.map_eq_flatMap.symm
  rw [hcast, List.map_map, Finset.sum_map_toList]
  refine Finset.sum_congr rfl fun p _ => ?_
  have hex : 0 < Real.exp (t * (p : ℝ)) := Real.exp_pos _
  simp only [saddleTimeOdds, Function.comp_apply]
  rw [neg_mul, Real.exp_neg]
  have hden : 0 < 1 + Real.exp (t * (p : ℝ)) := by positivity
  field_simp [hex.ne', hden.ne']
  rw [add_comm (1 : ℝ)]

private def saddleContour (t θ : ℝ) : ℂ :=
  (Real.exp (-t) : ℂ) * Complex.exp (I * (θ : ℂ))

private theorem saddleContour_pow (t θ : ℝ) (p : ℕ) :
    saddleContour t θ ^ p = tiltedTerm (saddleTimeOdds t p) (p : ℝ) (θ : ℂ) := by
  unfold saddleContour saddleTimeOdds tiltedTerm
  rw [mul_pow, ← Complex.ofReal_pow, ← Real.exp_nat_mul, ← Complex.exp_nat_mul,
    Complex.ofReal_natCast]
  congr 2 <;> ring

private def saddleMultiplier (t θ : ℝ) : ℂ :=
  (((1 - Real.exp (-2 * t)) * Real.cos θ : ℝ) : ℂ) -
    I * (((1 + Real.exp (-2 * t)) * Real.sin θ : ℝ) : ℂ)

theorem saddle_difference_factor (t θ : ℝ) :
    (1 - saddleContour t θ ^ 2) * Complex.exp (-(I * (θ : ℂ))) = saddleMultiplier t θ := by
  rw [saddleContour_pow]
  unfold tiltedTerm saddleTimeOdds saddleMultiplier
  have hphase : Complex.exp (I * (↑(2 : ℕ) : ℂ) * (θ : ℂ)) *
      Complex.exp (-(I * (θ : ℂ))) = Complex.exp (I * (θ : ℂ)) := by
    rw [← Complex.exp_add]
    congr 1
    push_cast
    ring
  simp only [Nat.cast_ofNat, Complex.ofReal_ofNat] at hphase ⊢
  rw [sub_mul, one_mul, mul_assoc, hphase, show -t * 2 = -2 * t by ring]
  apply Complex.ext <;>
    simp only [Complex.exp_re, Complex.exp_im, Complex.mul_re, Complex.mul_im,
      Complex.neg_re, Complex.neg_im, Complex.sub_re, Complex.sub_im, Complex.I_re,
      Complex.I_im, Complex.ofReal_re, Complex.ofReal_im, Real.exp_zero, Real.cos_neg,
      Real.sin_neg, zero_mul, mul_zero, one_mul, sub_zero, zero_sub,
      add_zero, zero_add, neg_zero] <;> ring

private theorem saddleNormalizer_mul_exp_centeredLog (parts : Finset ℕ) (t μ θ : ℝ)
    (hq : ∀ p ∈ parts, saddleTimeOdds t p < 1) :
    (saddleNormalizer parts t : ℂ) *
        Complex.exp (centeredTiltedLog parts (saddleTimeOdds t) (fun p : ℕ => p) μ θ) =
      Complex.exp (-(I * (μ : ℂ) * (θ : ℂ))) *
        (∏ p ∈ parts, (1 + tiltedTerm (saddleTimeOdds t p) (p : ℝ) (θ : ℂ))) := by
  rw [exp_centeredTiltedLog parts (saddleTimeOdds t) (fun p : ℕ => p) μ θ
    (fun p _ => (Real.exp_pos (-t * (p : ℝ))).le) hq, saddleNormalizer, Complex.ofReal_prod]
  simp_rw [Complex.ofReal_add, Complex.ofReal_one]
  rw [mul_left_comm, ← Finset.prod_mul_distrib]
  congr 1
  refine Finset.prod_congr rfl fun p _ => ?_
  have hden : (1 + (saddleTimeOdds t p : ℂ)) ≠ 0 := by
    rw [← Complex.ofReal_one, ← Complex.ofReal_add]
    exact Complex.ofReal_ne_zero.mpr (by unfold saddleTimeOdds; positivity)
  unfold tiltedTerm
  push_cast
  rw [show I * ((p : ℂ) * (θ : ℂ)) = I * (p : ℂ) * (θ : ℂ) by ring]
  field_simp [hden]
  ring

def centeredSaddleIntegrand (parts : Finset ℕ) (t θ : ℝ) : ℝ :=
  let q := saddleTimeOdds t
  let μ := tiltedMean parts q (fun p : ℕ => p)
  let L := centeredTiltedLog parts q (fun p : ℕ => p) μ θ
  (1 - Real.exp (-2 * t)) * Real.exp L.re * Real.cos θ * Real.cos L.im +
    (1 + Real.exp (-2 * t)) * Real.exp L.re * Real.sin θ * Real.sin L.im

private def saddlePolynomial (N : ℕ) : ℤ[X] :=
  (1 - X ^ 2) * ∏ p ∈ oddPrimes N, (1 + X ^ p)

private def saddleFourierIntegrand (n N : ℕ) (t θ : ℝ) : ℂ :=
  ((saddlePolynomial N).map (Int.castRingHom ℂ)).eval (saddleContour t θ) *
    Complex.exp (-(n : ℂ) * I * (θ : ℂ))

private theorem saddlePolynomial_eval (N : ℕ) (z : ℂ) :
    ((saddlePolynomial N).map (Int.castRingHom ℂ)).eval z =
      (1 - z ^ 2) * ∏ p ∈ oddPrimes N, (1 + z ^ p) := by
  simp only [saddlePolynomial, Polynomial.eval_map, eval₂_mul, eval₂_sub,
    eval₂_one, eval₂_X_pow, eval₂_finsetProd, eval₂_add]

private theorem saddleFourierIntegrand_eq (n N : ℕ) (t θ : ℝ) (ht : 0 < t)
    (hmean : saddleMean (oddPrimes N).toList t = (n : ℝ) - 1) :
    saddleFourierIntegrand n N t θ = (saddleNormalizer (oddPrimes N) t : ℂ) *
      (saddleMultiplier t θ *
        Complex.exp (centeredTiltedLog (oddPrimes N) (saddleTimeOdds t) (fun p : ℕ => p)
          (tiltedMean (oddPrimes N) (saddleTimeOdds t) (fun p : ℕ => p)) θ)) := by
  let parts := oddPrimes N
  let μ := tiltedMean parts (saddleTimeOdds t) (fun p : ℕ => p)
  have hμ : μ = (n : ℝ) - 1 := (tiltedMean_saddleOdds parts t).trans hmean
  have hq (p : ℕ) (hp : p ∈ parts) : saddleTimeOdds t p < 1 := by
    change p ∈ ((Finset.range (N + 1)).filter Nat.Prime).erase 2 at hp
    have hp' : 0 < (p : ℝ) := by
      exact_mod_cast ((Finset.mem_filter.mp (Finset.mem_erase.mp hp).2).2).pos
    exact Real.exp_lt_one_iff.mpr (mul_neg_of_neg_of_pos (neg_neg_of_pos ht) hp')
  have hphase : Complex.exp (-(n : ℂ) * I * (θ : ℂ)) =
      Complex.exp (-(I * (μ : ℂ) * (θ : ℂ))) * Complex.exp (-(I * (θ : ℂ))) := by
    rw [← Complex.exp_add, hμ]
    congr 1
    push_cast
    ring
  have hnorm := saddleNormalizer_mul_exp_centeredLog parts t μ θ hq
  unfold saddleFourierIntegrand
  rw [saddlePolynomial_eval, hphase]
  calc
    _ = ((1 - saddleContour t θ ^ 2) * Complex.exp (-(I * (θ : ℂ)))) *
        (Complex.exp (-(I * (μ : ℂ) * (θ : ℂ))) *
          (∏ p ∈ parts, (1 + tiltedTerm (saddleTimeOdds t p) (p : ℝ) (θ : ℂ)))) := by
      simp_rw [saddleContour_pow t θ]
      dsimp only [parts]
      ring
    _ = _ := by
      rw [saddle_difference_factor, ← hnorm]
      dsimp only [parts, μ]
      ring

private theorem saddleFourierIntegrand_re (n N : ℕ) (t θ : ℝ) (ht : 0 < t)
    (hmean : saddleMean (oddPrimes N).toList t = (n : ℝ) - 1) :
    (saddleFourierIntegrand n N t θ).re =
      saddleNormalizer (oddPrimes N) t * centeredSaddleIntegrand (oddPrimes N) t θ := by
  rw [saddleFourierIntegrand_eq n N t θ ht hmean]
  simp only [saddleMultiplier, centeredSaddleIntegrand, Complex.mul_re, Complex.mul_im,
    Complex.exp_re, Complex.exp_im, Complex.sub_re, Complex.sub_im, Complex.I_re,
    Complex.I_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, mul_zero, one_mul,
    sub_zero, zero_sub, zero_add]
  ring

theorem target_iff_centeredSaddle_integral (n N : ℕ) (hn : 2 ≤ n) (hN : n ≤ N)
    (t : ℝ) (ht : 0 < t) (hmean : saddleMean (oddPrimes N).toList t = (n : ℝ) - 1) :
    (0 ≤ (-1 : ℤ) ^ n * OMA.S_oeis_a046675.a n) ↔
      0 ≤ ∫ θ : ℝ in -Real.pi..Real.pi, centeredSaddleIntegrand (oddPrimes N) t θ := by
  have hraw := target_iff_fourier_integral n N hn hN (Real.exp (-t)) (Real.exp_pos _)
  change _ ↔ 0 ≤ (∫ θ : ℝ in -Real.pi..Real.pi, saddleFourierIntegrand n N t θ).re at hraw
  refine hraw.trans ?_
  have hi : IntervalIntegrable (saddleFourierIntegrand n N t) volume (-Real.pi) Real.pi := by
    apply Continuous.intervalIntegrable
    unfold saddleFourierIntegrand saddleContour
    fun_prop
  have hre :
      (∫ θ : ℝ in -Real.pi..Real.pi, (saddleFourierIntegrand n N t θ).re) =
        (∫ θ : ℝ in -Real.pi..Real.pi, saddleFourierIntegrand n N t θ).re :=
    intervalIntegral.intervalIntegral_re hi
  rw [← hre]
  have hpoint (θ : ℝ) := saddleFourierIntegrand_re n N t θ ht hmean
  simp_rw [hpoint]
  rw [intervalIntegral.integral_const_mul, mul_nonneg_iff_of_pos_left
    (saddleNormalizer_pos (oddPrimes N) t)]

end

end A046675

namespace A046675

theorem exists_finite_prime_saddle (n : ℕ) (z K : ℝ) (hz : 0 < z) (hK : 0 ≤ K) :
    ∃ N ≥ n, ∃ t > 0, K < t * (N : ℝ) ∧ saddleMean (oddPrimes N).toList t = z := by
  let start : ℕ := n + 3 + ⌈(1 + Real.exp K) * z⌉₊ + 1
  obtain ⟨p, hpstart, hp⟩ := Nat.exists_infinite_primes start
  have hp3 : 3 ≤ p := by dsimp [start] at hpstart; omega
  have hpn : n ≤ p := by dsimp [start] at hpstart; omega
  have hthreshold : (1 + Real.exp K) * z < (p : ℝ) := by
    have hnat : ⌈(1 + Real.exp K) * z⌉₊ < p := by dsimp [start] at hpstart; omega
    exact (Nat.le_ceil _).trans_lt (by exact_mod_cast hnat)
  let s : Finset ℕ := oddPrimes p
  have hmem : p ∈ s := by
    unfold s oddPrimes
    exact Finset.mem_erase.mpr ⟨by omega,
      Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hp⟩⟩
  have hp_le_sum : p ≤ s.toList.sum := by
    rw [Finset.sum_toList]
    exact Finset.single_le_sum (fun i _ => Nat.zero_le i) hmem
  have hExp : 1 ≤ Real.exp K := by simpa using (Real.exp_le_exp.mpr hK)
  have hhalf : z < (s.toList.sum : ℝ) / 2 := by
    have hle : 2 * z ≤ (1 + Real.exp K) * z :=
      mul_le_mul_of_nonneg_right (by linarith) hz.le
    have hsum : (p : ℝ) ≤ (s.toList.sum : ℝ) := by exact_mod_cast hp_le_sum
    linarith [hle.trans_lt (hthreshold.trans_le hsum)]
  obtain ⟨t, ht, hmean⟩ := exists_pos_saddle s.toList hz hhalf
  refine ⟨p, hpn, t, ht, ?_, hmean⟩
  by_contra! h
  have hh : 1 + Real.exp (t * p) ≤ 1 + Real.exp K :=
    by linarith [Real.exp_le_exp.mpr h]
  have hterm : z < (p : ℝ) / (1 + Real.exp (t * p)) := by
    apply (lt_div_iff₀ (by positivity)).2
    rw [mul_comm z]
    exact (mul_le_mul_of_nonneg_right hh hz.le).trans_lt hthreshold
  have hsingle : (p : ℝ) / (1 + Real.exp (t * p)) ≤ saddleMean s.toList t := by
    unfold saddleMean
    have hcast : (do let i ← s.toList; pure (i : ℝ)) = s.toList.map (fun i : ℕ => (i : ℝ)) := by
      change s.toList.flatMap (fun i : ℕ => [(i : ℝ)]) = _
      exact List.map_eq_flatMap.symm
    rw [hcast, List.map_map, Finset.sum_map_toList]
    simpa only [Function.comp_apply] using
      (Finset.single_le_sum
        (f := fun i : ℕ => (i : ℝ) / (1 + Real.exp (t * i)))
        (fun i _ => by positivity) hmem)
  linarith

end A046675

namespace A046675

open Real Set MeasureTheory
open scoped Interval

theorem saddle_prefactorMass_lower {Y : ℝ} (hY : 32768 ≤ Y) (N : ℕ) (hN : 4*Y ≤ N) :
    1/Y^3 ≤ saddleA Y * gaussianMass
      (tiltedVariance (oddPrimes N) (saddleOdds Y) (fun p => (p : ℝ))) := by
  have hY0 : 0 < Y := by linarith
  have hL : 1 ≤ Real.log Y := by
    rw [← Real.log_exp 1]
    exact Real.log_le_log (Real.exp_pos _) ((Real.exp_one_lt_three.le.trans (by norm_num)).trans hY)
  let r := Y/Real.log Y
  have hr : 0 < r := by dsimp [r]; positivity
  have hs : Real.sqrt r ≤ Y := by
    apply (Real.sqrt_le_iff).mpr
    refine ⟨hY0.le, ?_⟩
    exact (div_le_self hY0.le hL).trans (by nlinarith [mul_nonneg hY0.le (by linarith : 0 ≤ Y-1)])
  have H : 1/Y^2 ≤ gaussianMass
      (tiltedVariance (oddPrimes N) (saddleOdds Y) (fun p => (p : ℝ))) := by
    refine le_trans ?_ (gaussianMass_lower_for_saddle hY N hN)
    apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
    simpa only [one_mul, pow_two] using mul_le_mul_of_nonneg_left hs hY0.le
  rw [show 1/Y^3 = (1/Y)*(1/Y^2) by ring]
  exact mul_le_mul (saddleA_ge (by linarith)) H (by positivity) (saddleA_pos hY0).le

theorem saddleLarge_nonneg_of_far_bound {Y : ℝ} (hY : 32768 ≤ Y) (N : ℕ) (hN : 4*Y ≤ N)
    (M : ℝ) (hM : 0 ≤ M)
    (hfar : ∀ θ : ℝ, Real.pi/Y ≤ |θ| → |θ| ≤ Real.pi →
      Real.exp (saddleLog Y N θ).re ≤ M)
    (hsmall : 72*M ≤ (1/10 : ℝ)/Y^3) :
    0 ≤ ∫ θ in -Real.pi..Real.pi, saddleIntegrand Y N (saddleA Y) (saddleB Y) θ := by
  let A := saddleA Y
  let B := saddleB Y
  let h : ℝ := 1/(3*Y)
  let a := Real.pi/(2*Y)
  let b := Real.pi/Y
  let v := tiltedVariance (oddPrimes N) (saddleOdds Y) (fun p => (p : ℝ))
  let K := A*gaussianMass v
  have hY0 : 0 < Y := by linarith
  have hA : 0 < A := saddleA_pos hY0
  have hB : 0 ≤ B := saddleB_nonneg Y
  have hAB : B/A ≤ 2*Y := (saddleB_div_A_le hY0).trans (by linarith)
  have hA' : A ≤ 1 := by unfold A saddleA; linarith [Real.exp_pos (-2/Y)]
  have hB' : B ≤ 2 := by
    unfold B saddleB
    linarith [Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (by norm_num : (-2:ℝ) ≤ 0) hY0.le)]
  have hh : 0 < h := by dsimp [h]; positivity
  have ha : 0 < a := by dsimp [a]; positivity
  have hb : 0 < b := by dsimp [b]; positivity
  have hhA : h ≤ a := by
    dsimp [h,a]
    apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
    nlinarith [mul_le_mul_of_nonneg_right Real.pi_gt_three.le hY0.le]
  have hab : a ≤ b := by
    dsimp [a,b]
    apply (div_le_div_iff₀ (by positivity) hY0).mpr
    nlinarith [mul_nonneg Real.pi_pos.le hY0.le]
  have hbπ : b ≤ Real.pi := by
    dsimp [b]
    exact div_le_self Real.pi_pos.le (by linarith)
  have hf (θ : ℝ) (hθ : b ≤ |θ|) (hθ' : |θ| ≤ Real.pi) :
      |saddleIntegrand Y N A B θ| ≤ 9*M := by
    unfold saddleIntegrand
    dsimp only
    refine (saddle_integrand_abs_le A B _ θ _ hA.le hB).trans ?_
    have hp : |θ| ≤ 4 := hθ'.trans (by linarith [Real.pi_lt_d2])
    have hbb : B * |θ| ≤ 8 := by
      have hu : B * |θ| ≤ (2 : ℝ)*4 :=
        mul_le_mul hB' hp (abs_nonneg θ) (by norm_num)
      norm_num at hu
      exact hu
    exact mul_le_mul (by linarith : A+B*|θ| ≤ 9) (hfar θ hθ hθ')
      (Real.exp_pos _).le (by norm_num)
  have Hfar := saddle_annulus_integrals_lower hY0 N A B hb.le hbπ
    (show 0 ≤ 9*M by positivity) hf
  have Hfar' : -(1/10 : ℝ)*K ≤
      (∫ θ in -Real.pi..(-b), saddleIntegrand Y N A B θ) +
      (∫ θ in b..Real.pi, saddleIntegrand Y N A B θ) := by
    refine le_trans ?_ Hfar
    have hhM := mul_le_mul_of_nonneg_right
      (show 2*(Real.pi-b) ≤ 8 by linarith [Real.pi_lt_d2]) (show 0 ≤ 9*M by positivity)
    have K' := saddle_prefactorMass_lower hY N hN
    change 1/Y^3 ≤ A*gaussianMass v at K'
    have hv : 2*(Real.pi-b)*(9*M) ≤ (1/10 : ℝ)*K := by
      calc
        _ ≤ 72*M := hhM.trans_eq (by ring)
        _ ≤ (1/10 : ℝ)*(1/Y^3) := hsmall.trans_eq (by ring)
        _ ≤ _ := mul_le_mul_of_nonneg_left K' (by norm_num)
    rw [show -(1/10 : ℝ)*K = -((1/10 : ℝ)*K) by ring,
      show -2*(Real.pi-b)*(9*M) = -(2*(Real.pi-b)*(9*M)) by ring]
    exact neg_le_neg hv
  have Hc := central_saddle_large hY N hN A B hA hB hAB
  have Hm := saddle_intermediate_integrals hY N hN A B hA hB hAB
  have Hn := saddle_nearOuter_integrals hY N hN A B hA hB hAB
  have hcont := saddleIntegrand_continuous hY0 N A B
  let G := saddleIntegrand Y N A B
  have hsplit (x z w : ℝ) :
      (∫ θ in x..z, G θ) + (∫ θ in z..w, G θ) = ∫ θ in x..w, G θ :=
    intervalIntegral.integral_add_adjacent_intervals (hcont.intervalIntegrable _ _)
      (hcont.intervalIntegrable _ _)
  have hAll :
      (∫ θ in -Real.pi..Real.pi, G θ) =
        ((∫ θ in -Real.pi..(-b), G θ) + ∫ θ in b..Real.pi, G θ) +
        ((∫ θ in -b..(-a), G θ) + ∫ θ in a..b, G θ) +
        ((∫ θ in -a..(-h), G θ) + ∫ θ in h..a, G θ) +
        (∫ θ in -h..h, G θ) := by
    linarith only [hsplit (-Real.pi) (-b) (-a), hsplit (-Real.pi) (-a) (-h),
      hsplit (-Real.pi) (-h) h, hsplit (-Real.pi) h a, hsplit (-Real.pi) a b,
      hsplit (-Real.pi) b Real.pi]
  change 0 ≤ (∫ θ in -Real.pi..Real.pi, G θ)
  rw [hAll]
  have hK : 0 ≤ K := by dsimp [K]; unfold gaussianMass; positivity
  change (3/5 : ℝ)*A*gaussianMass v ≤ (∫ θ in -h..h, G θ) at Hc
  change -(1/100 : ℝ)*A*gaussianMass v ≤ (∫ θ in -a..(-h), G θ) + ∫ θ in h..a, G θ at Hm
  change -(1/100 : ℝ)*A*gaussianMass v ≤ (∫ θ in -b..(-a), G θ) + ∫ θ in a..b, G θ at Hn
  change -(1/10 : ℝ)*K ≤ (∫ θ in -Real.pi..(-b), G θ) + ∫ θ in b..Real.pi, G θ at Hfar'
  dsimp [K] at hK Hfar'
  linarith only [Hc,Hm,Hn,Hfar',hK]

theorem saddleTime_integrand_eq {Y : ℝ} (N : ℕ) (θ : ℝ) :
    centeredSaddleIntegrand (oddPrimes N) (1/Y) θ =
      saddleIntegrand Y N (saddleA Y) (saddleB Y) θ := by
  have he : saddleTimeOdds (1/Y) = saddleOdds Y := by
    funext p
    unfold saddleTimeOdds saddleOdds
    congr 1
    ring
  simp only [centeredSaddleIntegrand, saddleIntegrand, saddleLog, he, saddleA, saddleB]
  have h : -(2 : ℝ)*(1/Y) = -2/Y := by ring
  rw [h]

end A046675

namespace A046675

noncomputable def outerBadIntegers (X : ℕ) (α δ : ℝ) : Finset ℕ := by
  classical
  exact (Finset.range (X + 1)).filter fun m => ∃ k : ℤ, |(m : ℝ) * α - k| ≤ δ

private def outerRemainder (m q : ℕ) (a k : ℤ) : ℤ := (m : ℤ) * a - (q : ℤ) * k

private theorem cast_outerRemainder (m q : ℕ) (a k : ℤ) :
    (outerRemainder m q a k : ZMod q) = (m : ZMod q) * (a : ZMod q) := by
  simp [outerRemainder]

private theorem outerRemainder_abs_le
    {X m q : ℕ} {a k : ℤ} {α δ : ℝ}
    (hX : 0 < X) (hm : m ≤ X) (happrox : |(q : ℝ) * α - a| ≤ 1 / (2 * (X : ℝ)))
    (hk : |(m : ℝ) * α - k| ≤ δ) :
    |(outerRemainder m q a k : ℝ)| ≤ (q : ℝ) * δ + 1 / 2 := by
  have hXr : 0 < (X : ℝ) := by exact_mod_cast hX
  have hmr : (m : ℝ) ≤ X := by exact_mod_cast hm
  have herror : |(m : ℝ) * ((q : ℝ) * α - a)| ≤ (1 / 2 : ℝ) := by
    rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg m)]
    calc
      _ ≤ (X : ℝ) * (1 / (2 * (X : ℝ))) :=
        mul_le_mul hmr happrox (abs_nonneg _) (by positivity)
      _ = _ := by field_simp
  have hfrac : |(q : ℝ) * ((m : ℝ) * α - k)| ≤ (q : ℝ) * δ := by
    rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg q)]
    exact mul_le_mul_of_nonneg_left hk (Nat.cast_nonneg q)
  have heq : (outerRemainder m q a k : ℝ) =
      (q : ℝ) * ((m : ℝ) * α - k) - (m : ℝ) * ((q : ℝ) * α - a) := by
    unfold outerRemainder
    push_cast
    ring
  rw [heq, sub_eq_add_neg]
  refine (abs_add_le _ _).trans ?_
  rw [abs_neg]
  exact add_le_add hfrac herror

private theorem outerRemainder_eq_of_pair_eq
    {m n q : ℕ} {a k l : ℤ} (ha : IsUnit (a : ZMod q))
    (hquot : m / q = n / q) (hrem : outerRemainder m q a k = outerRemainder n q a l) :
    m = n := by
  have hc := congrArg (fun r : ℤ => (r : ZMod q)) hrem
  rw [cast_outerRemainder, cast_outerRemainder] at hc
  have hmod := (ZMod.natCast_eq_natCast_iff' m n q).mp (ha.mul_right_cancel hc)
  calc
    m = m % q + q * (m / q) := (Nat.mod_add_div m q).symm
    _ = n % q + q * (n / q) := by rw [hmod, hquot]
    _ = n := Nat.mod_add_div n q

theorem outer_badIntegers_card_le (X q : ℕ) (a : ℤ) (α δ : ℝ)
    (hX : 0 < X) (hq : 0 < q) (hδ : 0 ≤ δ) (ha : IsUnit (a : ZMod q))
    (happrox : |(q : ℝ) * α - a| ≤ 1 / (2 * (X : ℝ))) :
    ((outerBadIntegers X α δ).card : ℝ) ≤
      (2 * (q : ℝ) * δ + 2) * ((X : ℝ) / q + 1) := by
  classical
  let bad := outerBadIntegers X α δ
  let B : ℝ := (q : ℝ) * δ + 1 / 2
  let F : ℤ := ⌊B⌋
  have hB : 0 ≤ B := by dsimp [B]; positivity
  have hF : 0 ≤ F := Int.floor_nonneg.mpr hB
  have hmem (m : ℕ) (hm : m ∈ bad) :
      m ≤ X ∧ ∃ k : ℤ, |(m : ℝ) * α - k| ≤ δ := by
    simpa only [bad, outerBadIntegers, Finset.mem_filter, Finset.mem_range,
      Nat.lt_succ_iff] using hm
  let k (m : {m // m ∈ bad}) : ℤ := Classical.choose (hmem m.1 m.2).2
  have hk (m : {m // m ∈ bad}) : |(m.1 : ℝ) * α - k m| ≤ δ :=
    Classical.choose_spec (hmem m.1 m.2).2
  let f (m : {m // m ∈ bad}) : ℕ × ℤ := (m.1 / q, outerRemainder m.1 q a (k m))
  let buckets := (Finset.range (X / q + 1)).product (Finset.Icc (-F) F)
  have hmap : Set.MapsTo f (bad.attach : Set {m // m ∈ bad}) (buckets : Set (ℕ × ℤ)) := by
    intro m _
    change f m ∈ buckets
    have hm := (hmem m.1 m.2).1
    refine Finset.mem_product.mpr ⟨Finset.mem_range.mpr
      (Nat.lt_succ_of_le (Nat.div_le_div_right hm)), ?_⟩
    have hz : |(outerRemainder m.1 q a (k m) : ℝ)| ≤ B :=
      outerRemainder_abs_le hX hm happrox (hk m)
    have hu : outerRemainder m.1 q a (k m) ≤ F := Int.le_floor.mpr (abs_le.mp hz).2
    have hl : -outerRemainder m.1 q a (k m) ≤ F := Int.le_floor.mpr
      (by rw [Int.cast_neg]; linarith [(abs_le.mp hz).1])
    have hlow : -F ≤ outerRemainder m.1 q a (k m) := by omega
    exact Finset.mem_Icc.mpr ⟨hlow, hu⟩
  have hinj : (bad.attach : Set {m // m ∈ bad}).InjOn f := by
    intro m _ n _ he
    apply Subtype.ext
    exact outerRemainder_eq_of_pair_eq ha (congrArg Prod.fst he) (congrArg Prod.snd he)
  have hcard := Finset.card_le_card_of_injOn f hmap hinj
  rw [Finset.card_attach] at hcard
  have hqr : 0 < (q : ℝ) := by exact_mod_cast hq
  have hquot : ((X / q + 1 : ℕ) : ℝ) ≤ (X : ℝ) / q + 1 := by
    rw [Nat.cast_succ]
    gcongr
    apply (le_div_iff₀ hqr).mpr
    exact_mod_cast Nat.div_mul_le_self X q
  have hinterval : ((Finset.Icc (-F) F).card : ℝ) ≤ 2 * (q : ℝ) * δ + 2 := by
    have hi : ((Finset.Icc (-F) F).card : ℤ) = F + 1 - (-F) :=
      Int.card_Icc_of_le (-F) F (by omega)
    have hi' := congrArg (fun z : ℤ => (z : ℝ)) hi
    push_cast at hi'
    have hfloor : (F : ℝ) ≤ B := Int.floor_le B
    dsimp only [B] at hfloor
    linarith
  calc
    (bad.card : ℝ) ≤ buckets.card := by exact_mod_cast hcard
    _ = ((Finset.Icc (-F) F).card : ℝ) * ((X / q + 1 : ℕ) : ℝ) := by
      dsimp only [buckets]
      rw [Finset.product_eq_sprod, Finset.card_product, Nat.cast_mul, Finset.card_range, mul_comm]
    _ ≤ _ := mul_le_mul hinterval hquot (Nat.cast_nonneg _) (by positivity)

theorem outer_smallDenominator_badPrime_eq (X q p : ℕ) (a : ℤ) (α δ : ℝ)
    (hX : 0 < X) (hq : 2 ≤ q) (hp : p.Prime) (hpX : p ≤ X)
    (ha : IsUnit (a : ZMod q)) (hqd : (q : ℝ) * δ < 1 / 2)
    (happrox : |(q : ℝ) * α - a| ≤ 1 / (2 * (X : ℝ)))
    (hbad : ∃ k : ℤ, |(p : ℝ) * α - k| ≤ δ) :
    p = q := by
  obtain ⟨k, hk⟩ := hbad
  have hz := outerRemainder_abs_le hX hpX happrox hk
  have hzlt : |outerRemainder p q a k| < (1 : ℤ) := by
    exact_mod_cast (show |(outerRemainder p q a k : ℝ)| < (1 : ℝ) by linarith)
  have hnon := abs_nonneg (outerRemainder p q a k)
  have heq : outerRemainder p q a k = 0 := abs_eq_zero.mp (by omega)
  have hmul : (p : ZMod q) * (a : ZMod q) = 0 * (a : ZMod q) := by
    rw [← cast_outerRemainder p q a k, heq, Int.cast_zero, zero_mul]
  have hdiv : q ∣ p := (ZMod.natCast_eq_zero_iff p q).mp (ha.mul_right_cancel hmul)
  exact ((hp.eq_one_or_self_of_dvd q hdiv).resolve_left (by omega)).symm

end A046675

namespace A046675

theorem exists_outer_dirichlet_approximation (X : ℕ) (α : ℝ)
    (hX : 1 < X) (hαlo : 1 / (2 * (X : ℝ)) < α) (hαhi : α ≤ 1 / 2) :
    ∃ (q : ℕ) (a : ℤ), 2 ≤ q ∧ q ≤ 2 * X ∧ IsUnit (a : ZMod q) ∧
      |(q : ℝ) * α - a| ≤ 1 / (2 * (X : ℝ)) := by
  have hXr : (1 : ℝ) < X := by exact_mod_cast hX
  have hXpos : 0 < (X : ℝ) := by linarith
  obtain ⟨r, hr, hqMax⟩ := Real.exists_rat_abs_sub_le_and_den_le α
    (n := 2 * X) (by omega)
  have hq : 0 < (r.den : ℝ) := by exact_mod_cast r.pos
  have hfrac : |α - (r : ℝ)| ≤ 1 / ((2 * (X : ℝ) + 1) * r.den) := by
    simpa only [Nat.cast_mul, Nat.cast_ofNat] using hr
  have hscaled : |(r.den : ℝ) * α - (r.num : ℝ)| ≤ 1 / (2 * (X : ℝ)) := by
    have heq : (r.den : ℝ) * α - (r.num : ℝ) = (r.den : ℝ) * (α - (r : ℝ)) := by
      rw [Rat.cast_def]
      field_simp [hq.ne']
    rw [heq, abs_mul, abs_of_pos hq]
    calc
      _ ≤ (r.den : ℝ) * (1 / ((2 * (X : ℝ) + 1) * r.den)) :=
        mul_le_mul_of_nonneg_left hfrac hq.le
      _ = 1 / (2 * (X : ℝ) + 1) := by field_simp [hq.ne']
      _ ≤ _ := one_div_le_one_div_of_le (by positivity) (by linarith)
  have hqMin : 2 ≤ r.den := by
    by_contra! h
    have hone : r.den = 1 := by have := r.pos; omega
    have hdist : |α - (r.num : ℝ)| ≤ 1 / (2 * (X : ℝ)) := by
      simpa only [hone, Nat.cast_one, one_mul] using hscaled
    have hnumPos : (0 : ℤ) < r.num := by
      exact_mod_cast (show (0 : ℝ) < (r.num : ℝ) by linarith [(abs_le.mp hdist).2])
    have hnumGe : (1 : ℝ) ≤ (r.num : ℝ) := by
      exact_mod_cast (show (1 : ℤ) ≤ r.num by omega)
    have hd : 1 / (2 * (X : ℝ)) < (1 / 2 : ℝ) :=
      one_div_lt_one_div_of_lt (by norm_num) (by linarith)
    linarith [(abs_le.mp hdist).1]
  have hunit : IsUnit (r.num : ZMod r.den) :=
    (ZMod.coe_int_isUnit_iff_isCoprime r.num r.den).mpr
      (Int.isCoprime_iff_gcd_eq_one.mpr (by simpa [Int.gcd] using r.reduced.symm.gcd_eq_one))
  exact ⟨r.den, r.num, hqMin, hqMax, hunit, hscaled⟩

theorem outer_badIntegers_card_le_largeDenominator (X q : ℕ) (a : ℤ) (α L : ℝ)
    (hX : 0 < X) (hL : 0 < L) (hq : 0 < q) (hqMax : q ≤ 2 * X)
    (hqLarge : 16 * L ≤ (q : ℝ)) (ha : IsUnit (a : ZMod q))
    (happrox : |(q : ℝ) * α - a| ≤ 1 / (2 * (X : ℝ))) :
    ((outerBadIntegers X α (1 / (64 * L))).card : ℝ) ≤
      (6 / 64 + 1 / 8 : ℝ) * (X : ℝ) / L + 2 := by
  let δ : ℝ := 1 / (64 * L)
  have hδ : 0 ≤ δ := by dsimp [δ]; positivity
  have hqr : 0 < (q : ℝ) := by exact_mod_cast hq
  have hqMaxr : (q : ℝ) ≤ 2 * (X : ℝ) := by exact_mod_cast hqMax
  have hprod := mul_le_mul_of_nonneg_right hqMaxr hδ
  have hdiv := div_le_div_of_nonneg_left (Nat.cast_nonneg X : (0 : ℝ) ≤ ↑X)
    (by positivity : (0 : ℝ) < 16 * L) hqLarge
  calc
    ((outerBadIntegers X α (1 / (64 * L))).card : ℝ) ≤
        (2 * (q : ℝ) * δ + 2) * ((X : ℝ) / q + 1) :=
      outer_badIntegers_card_le X q a α δ hX hq hδ ha happrox
    _ = 2 * (X : ℝ) * δ + 2 * (q : ℝ) * δ + 2 * ((X : ℝ) / q) + 2 := by
      field_simp [hqr.ne']
      ring
    _ ≤ 6 * (X : ℝ) * δ + 2 * ((X : ℝ) / (16 * L)) + 2 := by
      linarith [hprod, hdiv]
    _ = _ := by
      dsimp [δ]
      field_simp [hL.ne']
      ring

theorem outer_smallDenominator_badPrime_eq_scale (X q p : ℕ) (a : ℤ) (α L : ℝ)
    (hX : 0 < X) (hL : 0 < L) (hq : 2 ≤ q) (hqSmall : (q : ℝ) ≤ 16 * L)
    (hp : p.Prime) (hpX : p ≤ X) (ha : IsUnit (a : ZMod q))
    (happrox : |(q : ℝ) * α - a| ≤ 1 / (2 * (X : ℝ)))
    (hbad : ∃ k : ℤ, |(p : ℝ) * α - k| ≤ 1 / (64 * L)) :
    p = q := by
  refine outer_smallDenominator_badPrime_eq X q p a α (1 / (64 * L))
    hX hq hp hpX ha ?_ happrox hbad
  calc
    _ ≤ 16 * L * (1 / (64 * L)) := mul_le_mul_of_nonneg_right hqSmall (by positivity)
    _ = (1 / 4 : ℝ) := by field_simp [hL.ne']; norm_num
    _ < _ := by norm_num

end A046675

namespace A046675

theorem outer_large_log_scale {x : ℝ} (hx : 10000000000 ≤ x) :
    28000 * Real.log x ^ 4 ≤ x ∧ 96 ≤ x / Real.log x := by
  have hxpos : 0 < x := by linarith
  have hL1 : 1 ≤ Real.log x := by
    have h := Real.log_le_log (Real.exp_pos 1)
      (Real.exp_one_lt_three.le.trans (by linarith : (3 : ℝ) ≤ x))
    simpa only [Real.log_exp] using h
  have hL0 : 0 ≤ Real.log x := by linarith
  have he4 : Real.exp ((1 / 4 : ℝ)⁻¹) ≤ 10000000000 := by
    rw [show (1 / 4 : ℝ)⁻¹ = ((4 : ℕ) : ℝ) * 1 by norm_num, Real.exp_nat_mul]
    have he := pow_lt_pow_left₀ Real.exp_one_lt_three (Real.exp_pos 1).le
      (by decide : (4 : ℕ) ≠ 0)
    exact he.le.trans (by norm_num)
  have hlog0 : Real.log 10000000000 ≤ 24 := by
    apply (Real.log_le_log (by norm_num : (0 : ℝ) < 10000000000)
      (by norm_num : (10000000000 : ℝ) ≤ 2 ^ (34 : ℕ))).trans
    rw [Real.log_pow]
    norm_num
    linarith [Real.log_two_lt_d9]
  have hmono := Real.log_div_self_rpow_antitoneOn (a := (1 / 4 : ℝ)) (by norm_num)
    (show (10000000000 : ℝ) ∈ Set.Ici (Real.exp ((1 / 4 : ℝ)⁻¹)) from he4)
    (show x ∈ Set.Ici (Real.exp ((1 / 4 : ℝ)⁻¹)) from he4.trans hx) hx
  have hratio : Real.log x / x ^ (1 / 4 : ℝ) ≤
      24 / (10000000000 : ℝ) ^ (1 / 4 : ℝ) :=
    hmono.trans (div_le_div_of_nonneg_right hlog0 (by positivity))
  have hfour := pow_le_pow_left₀ (by positivity : 0 ≤ Real.log x / x ^ (1 / 4 : ℝ)) hratio 4
  have hpow (y : ℝ) (hy : 0 ≤ y) : (y ^ (1 / 4 : ℝ)) ^ (4 : ℕ) = y := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hy]
    norm_num
  rw [div_pow, div_pow, hpow x hxpos.le, hpow _ (by norm_num)] at hfour
  have hc : Real.log x ^ 4 / x ≤ (1 / 28000 : ℝ) :=
    hfour.trans (by norm_num)
  have ht := (div_le_iff₀ hxpos).mp hc
  have hscale : 28000 * Real.log x ^ 4 ≤ x := by linarith
  refine ⟨hscale, (le_div_iff₀ (by linarith : 0 < Real.log x)).mpr ?_⟩
  have hL3 : 1 ≤ Real.log x ^ 3 := one_le_pow₀ hL1
  have hL4 : Real.log x ≤ Real.log x ^ 4 := by
    rw [show (4 : ℕ) = 3 + 1 by decide, pow_succ]
    simpa only [one_mul] using mul_le_mul_of_nonneg_right hL3 hL0
  linarith

theorem outer_exp_le_inv_pow_four {x : ℝ} (hx : 10000000000 ≤ x) :
    Real.exp (-x / (7000 * Real.log x ^ 3)) ≤ 1 / x ^ 4 := by
  have hxpos : 0 < x := by linarith
  have hL : 0 < Real.log x := Real.log_pos (by linarith)
  have hlog : 4 * Real.log x ≤ x / (7000 * Real.log x ^ 3) := by
    apply (le_div_iff₀ (by positivity)).mpr
    calc
      _ = 28000 * Real.log x ^ 4 := by ring
      _ ≤ _ := (outer_large_log_scale hx).1
  calc
    _ ≤ Real.exp (-(4 * Real.log x)) := by
      apply Real.exp_le_exp.mpr
      rw [neg_div]
      exact neg_le_neg hlog
    _ = _ := by
      rw [Real.exp_neg, show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num,
        Real.exp_nat_mul, Real.exp_log hxpos, one_div]

end A046675

namespace A046675

noncomputable def outerGoodOddPrimes (X : ℕ) (α δ : ℝ) : Finset ℕ :=
  oddPrimes X \ outerBadIntegers X α δ

theorem outerGoodOddPrimes_mem_iff {X p : ℕ} {α δ : ℝ} :
    p ∈ outerGoodOddPrimes X α δ ↔
      p ∈ oddPrimes X ∧ ∀ k : ℤ, δ < |(p : ℝ) * α - k| := by
  classical
  unfold outerGoodOddPrimes
  rw [Finset.mem_sdiff]
  constructor
  · rintro ⟨hp, hn⟩
    refine ⟨hp, fun k => lt_of_not_ge ?_⟩
    intro hk
    apply hn
    have hpX := (oddPrimes_mem_iff.mp hp).1
    unfold outerBadIntegers
    exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le hpX), ⟨k, hk⟩⟩
  · rintro ⟨hp, hgood⟩
    refine ⟨hp, ?_⟩
    intro hb
    unfold outerBadIntegers at hb
    obtain ⟨k, hk⟩ := (Finset.mem_filter.mp hb).2
    exact (not_le_of_gt (hgood k)) hk

private theorem oddPrimeCount_lower (X : ℕ) (hX : 1000000 ≤ X) :
    (13 / 20 : ℝ) * (X : ℝ) / Real.log (X : ℝ) - 1 ≤ (oddPrimes X).card := by
  have hXr : (1000000 : ℝ) ≤ X := by exact_mod_cast hX
  have hL : 0 < Real.log (X : ℝ) := Real.log_pos (by linarith)
  have hθ := theta_lower (X : ℝ) hXr
  have hθupper : Chebyshev.theta (X : ℝ) ≤ ((Nat.primesLE X).card : ℝ) * Real.log X := by
    rw [Chebyshev.theta_eq_sum_primesLE_log]
    calc
      _ ≤ ∑ p ∈ Nat.primesLE X, Real.log (X : ℝ) := by
        refine Finset.sum_le_sum fun p hp => ?_
        obtain ⟨hpX, hpPrime⟩ := Nat.mem_primesLE.mp hp
        exact Real.log_le_log (by exact_mod_cast hpPrime.pos) (by exact_mod_cast hpX)
      _ = _ := by simp
  have hbound := (div_le_iff₀ hL).mpr (hθ.trans hθupper)
  have hc : oddPrimes X = (Nat.primesLE X).erase 2 := by
    ext p
    simp only [oddPrimes_mem_iff, Finset.mem_erase, Nat.mem_primesLE]
    constructor
    · rintro ⟨h₁, h₂, h₃⟩
      exact ⟨by omega, h₁, h₂⟩
    · rintro ⟨h₁, h₂, h₃⟩
      exact ⟨h₂, h₃, by have := h₃.two_le; omega⟩
  have hcard : (oddPrimes X).card + 1 = (Nat.primesLE X).card := by
    rw [hc]
    exact Finset.card_erase_add_one (Nat.mem_primesLE.mpr ⟨by omega, Nat.prime_two⟩)
  have hcardr : ((oddPrimes X).card : ℝ) + 1 = (Nat.primesLE X).card := by
    exact_mod_cast hcard
  linarith

theorem outer_goodOddPrime_count (X : ℕ) (α : ℝ)
    (hX : 10000000000 ≤ X) (hαlo : 1 / (2 * (X : ℝ)) < α) (hαhi : α ≤ 1 / 2) :
    (2 / 5 : ℝ) * (X : ℝ) / Real.log (X : ℝ) ≤
      (outerGoodOddPrimes X α (1 / (64 * Real.log (X : ℝ)))).card := by
  classical
  let L := Real.log (X : ℝ)
  let δ : ℝ := 1 / (64 * L)
  let P := oddPrimes X
  let B := outerBadIntegers X α δ
  have hXr : (10000000000 : ℝ) ≤ X := by exact_mod_cast hX
  have hL : 0 < L := Real.log_pos (by linarith)
  have hratio : 96 ≤ (X : ℝ) / L := (outer_large_log_scale hXr).2
  have hlow : (13 / 20 : ℝ) * (X : ℝ) / L - 1 ≤ P.card :=
    oddPrimeCount_lower X (by omega)
  obtain ⟨q, a, hq, hqMax, ha, happrox⟩ := exists_outer_dirichlet_approximation X α
    (by omega) hαlo hαhi
  have hcard : ((P \ B).card : ℝ) + ((P ∩ B).card : ℝ) = P.card := by
    exact_mod_cast Finset.card_sdiff_add_card_inter P B
  change (2 / 5 : ℝ) * (X : ℝ) / L ≤ ((P \ B).card : ℝ)
  rw [mul_div_assoc] at hlow ⊢
  by_cases hqSmall : (q : ℝ) ≤ 16 * L
  · have hPbad : P ∩ B ⊆ ({q} : Finset ℕ) := by
      intro p hp
      obtain ⟨hpP, hpB⟩ := Finset.mem_inter.mp hp
      have hprime := oddPrimes_mem_iff.mp hpP
      change p ∈ outerBadIntegers X α δ at hpB
      unfold outerBadIntegers at hpB
      have hbad : ∃ k : ℤ, |(p : ℝ) * α - k| ≤ δ := (Finset.mem_filter.mp hpB).2
      exact Finset.mem_singleton.mpr (outer_smallDenominator_badPrime_eq_scale X q p
        a α L (by omega) hL hq hqSmall hprime.2.1 hprime.1 ha happrox hbad)
    have hbadCard : ((P ∩ B).card : ℝ) ≤ 1 := by
      exact_mod_cast (by simpa using Finset.card_le_card hPbad : (P ∩ B).card ≤ 1)
    linarith only [hbadCard, hlow, hcard, hratio]
  · have hb := outer_badIntegers_card_le_largeDenominator X q a α L
      (by omega) hL (by omega) hqMax (le_of_not_ge hqSmall) ha happrox
    have hbadCard : ((P ∩ B).card : ℝ) ≤ B.card := by
      exact_mod_cast Finset.card_le_card (Finset.inter_subset_right : P ∩ B ⊆ B)
    change (B.card : ℝ) ≤ (6 / 64 + 1 / 8 : ℝ) * (X : ℝ) / L + 2 at hb
    rw [mul_div_assoc] at hb
    linarith only [hbadCard, hlow, hcard, hratio, hb]

end A046675

namespace A046675

private theorem sine_sq_ge_of_integer_distance (x δ : ℝ) (hδ : 0 ≤ δ)
    (hd : ∀ k : ℤ, δ < |x - k|) :
    4 * δ ^ 2 ≤ Real.sin (Real.pi * x) ^ 2 := by
  let k : ℤ := ⌊x + 1 / 2⌋
  let z : ℝ := x - k
  have hlo : (k : ℝ) ≤ x + 1 / 2 := Int.floor_le _
  have hhi : x + 1 / 2 < (k : ℝ) + 1 := Int.lt_floor_add_one _
  have hz : |z| ≤ 1 / 2 := abs_le.mpr ⟨by dsimp [z]; linarith, by dsimp [z]; linarith⟩
  have hπz : |Real.pi * z| ≤ Real.pi / 2 := by
    rw [abs_mul, abs_of_pos Real.pi_pos]
    linarith [mul_le_mul_of_nonneg_left hz Real.pi_pos.le]
  have hs : |Real.sin (Real.pi * z)| = |Real.sin (Real.pi * x)| := by
    rw [show Real.pi * z = Real.pi * x - (k : ℝ) * Real.pi by dsimp [z]; ring,
      Real.sin_sub_int_mul_pi, abs_mul, abs_zpow]
    simp
  have hsin := Real.mul_abs_le_abs_sin hπz
  rw [abs_mul, abs_of_pos Real.pi_pos, hs,
    show 2 / Real.pi * (Real.pi * |z|) = 2 * |z| by field_simp] at hsin
  have hbound : 2 * δ ≤ |Real.sin (Real.pi * x)| :=
    (mul_le_mul_of_nonneg_left (hd k).le (by norm_num : (0 : ℝ) ≤ 2)).trans hsin
  have hsq := pow_le_pow_left₀ (by positivity : (0 : ℝ) ≤ 2 * δ) hbound 2
  rw [mul_pow, sq_abs] at hsq
  linarith

private theorem logisticWeight_saddleOdds_lower {Y : ℝ} (hY : 0 < Y) {p : ℕ}
    (hp : 0 < p) (hpY : (p : ℝ) ≤ Y) :
    (19 / 100 : ℝ) ≤ logisticWeight (saddleOdds Y p) := by
  have hq : (4 / 11 : ℝ) ≤ saddleOdds Y p := by
    calc
      _ ≤ 1 / Real.exp 1 := by
        apply (le_div_iff₀ (Real.exp_pos 1)).mpr
        linarith [Real.exp_one_lt_d9]
      _ = Real.exp (-1) := by rw [Real.exp_neg, one_div]
      _ ≤ _ := by
        unfold saddleOdds
        apply Real.exp_le_exp.mpr
        apply (le_div_iff₀ hY).mpr
        linarith
  exact (by norm_num [logisticWeight] : (19 / 100 : ℝ) ≤ logisticWeight (4 / 11)).trans
    (logisticWeight_mono (by norm_num) hq (saddleOdds_lt_one hY hp).le)

private theorem outerFloor_large {Y : ℝ} (hY : 10000000001 < Y) : 10000000000 ≤ ⌊Y⌋₊ := by
  apply Nat.le_floor
  push_cast
  linarith

theorem exp_re_centeredTiltedLog_le_outerDirichlet (Y μ θ : ℝ) (N : ℕ)
    (hY : 10000000001 < Y) (hN : ⌊Y⌋₊ ≤ N)
    (hθlo : Real.pi / (⌊Y⌋₊ : ℝ) < |θ|) (hθhi : |θ| ≤ Real.pi) :
    Real.exp (centeredTiltedLog (oddPrimes N) (saddleOdds Y) (fun p : ℕ => p) μ θ).re ≤
      Real.exp (-(⌊Y⌋₊ : ℝ) / (7000 * Real.log (⌊Y⌋₊ : ℝ) ^ 3)) := by
  let X : ℕ := ⌊Y⌋₊
  let L := Real.log (X : ℝ)
  let α := |θ| / (2 * Real.pi)
  let δ : ℝ := 1 / (64 * L)
  let G := outerGoodOddPrimes X α δ
  have hYpos : 0 < Y := by linarith
  have hX : 10000000000 ≤ X := outerFloor_large hY
  have hXr : (10000000000 : ℝ) ≤ X := by exact_mod_cast hX
  have hXpos : 0 < (X : ℝ) := by linarith
  have hXY : (X : ℝ) ≤ Y := Nat.floor_le hYpos.le
  have hL : 0 < L := Real.log_pos (by linarith)
  have hδ : 0 ≤ δ := by dsimp [δ]; positivity
  have hαlo : 1 / (2 * (X : ℝ)) < α := by
    apply (lt_div_iff₀ (by positivity : (0 : ℝ) < 2 * Real.pi)).mpr
    change Real.pi / (X : ℝ) < |θ| at hθlo
    have heq : 1 / (2 * (X : ℝ)) * (2 * Real.pi) = Real.pi / (X : ℝ) := by
      field_simp [hXpos.ne']
    exact heq.trans_lt hθlo
  have hαhi : α ≤ 1 / 2 := by
    apply (div_le_iff₀ (by positivity : (0 : ℝ) < 2 * Real.pi)).mpr
    linarith
  have hGcard : (2 / 5 : ℝ) * (X : ℝ) / L ≤ G.card :=
    outer_goodOddPrime_count X α hX hαlo hαhi
  have hG (p : ℕ) (hp : p ∈ G) : p ≤ X ∧ p.Prime ∧ 2 < p :=
    oddPrimes_mem_iff.mp (outerGoodOddPrimes_mem_iff.mp hp).1
  have hsubset : G ⊆ oddPrimes N := by
    intro p hp
    have h := hG p hp
    exact oddPrimes_mem_iff.mpr ⟨h.1.trans hN, h.2.1, h.2.2⟩
  let w (p : ℕ) := logisticWeight (saddleOdds Y p) * Real.sin ((p : ℝ) * θ / 2) ^ 2
  have hw (p : ℕ) : 0 ≤ w p := by
    have := saddleOdds_nonneg Y p
    dsimp [w, logisticWeight]
    positivity
  have hgood (p : ℕ) (hp : p ∈ G) : (19 / 100 : ℝ) * (4 * δ ^ 2) ≤ w p := by
    have hsin := sine_sq_ge_of_integer_distance ((p : ℝ) * α) δ hδ
      (outerGoodOddPrimes_mem_iff.mp hp).2
    have hangle : Real.pi * ((p : ℝ) * α) = (p : ℝ) * |θ| / 2 := by
      dsimp [α]
      field_simp [Real.pi_ne_zero]
    rw [hangle] at hsin
    have hsinθ : 4 * δ ^ 2 ≤ Real.sin ((p : ℝ) * θ / 2) ^ 2 := by
      rcases le_total 0 θ with hpθ | hpθ
      · simpa only [abs_of_nonneg hpθ] using hsin
      · simpa only [abs_of_nonpos hpθ, mul_neg, neg_div, Real.sin_neg, neg_sq] using hsin
    have hpY : (p : ℝ) ≤ Y :=
      (show (p : ℝ) ≤ X by exact_mod_cast (hG p hp).1).trans hXY
    have hweight := logisticWeight_saddleOdds_lower hYpos
      (show 0 < p by have := (hG p hp).2.2; omega) hpY
    exact mul_le_mul hweight hsinθ (by positivity) (by linarith)
  have hsum :
      ((2 / 5 : ℝ) * (X : ℝ) / L) * ((19 / 100 : ℝ) * (4 * δ ^ 2)) ≤
        ∑ p ∈ oddPrimes N, w p := by
    calc
      _ ≤ (G.card : ℝ) * ((19 / 100 : ℝ) * (4 * δ ^ 2)) :=
        mul_le_mul_of_nonneg_right hGcard (by positivity)
      _ = ∑ _p ∈ G, (19 / 100 : ℝ) * (4 * δ ^ 2) := by simp
      _ ≤ ∑ p ∈ G, w p := Finset.sum_le_sum hgood
      _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg hsubset (fun p _ _ => hw p)
  have hconst :
      (X : ℝ) / (7000 * L ^ 3) ≤
        2 * (((2 / 5 : ℝ) * (X : ℝ) / L) * ((19 / 100 : ℝ) * (4 * δ ^ 2))) := by
    calc
      _ = (1 / 7000 : ℝ) * ((X : ℝ) / L ^ 3) := by field_simp [hL.ne']
      _ ≤ (19 / 128000 : ℝ) * ((X : ℝ) / L ^ 3) :=
        mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
      _ = _ := by
        dsimp [δ]
        field_simp [hL.ne']
        ring
  have hmod := exp_re_centeredTiltedLog_le (oddPrimes N) (saddleOdds Y) (fun p : ℕ => p) μ θ
    (fun p _ => saddleOdds_nonneg Y p)
    (fun p hp => saddleOdds_lt_one hYpos (oddPrimes_mem_iff.mp hp).2.1.pos)
  have hsum_eq :
      (∑ p ∈ oddPrimes N, -2 * (saddleOdds Y p / (1 + saddleOdds Y p)) *
        (1 - saddleOdds Y p / (1 + saddleOdds Y p)) * Real.sin ((p : ℝ) * θ / 2) ^ 2) =
        -2 * (∑ p ∈ oddPrimes N, w p) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun p _ => ?_
    have hpden : 1 + saddleOdds Y p ≠ 0 := by
      have := saddleOdds_nonneg Y p
      positivity
    dsimp [w, logisticWeight]
    field_simp [hpden]
    ring
  rw [hsum_eq] at hmod
  refine hmod.trans (Real.exp_le_exp.mpr ?_)
  change -2 * (∑ p ∈ oddPrimes N, w p) ≤ -(X : ℝ) / (7000 * L ^ 3)
  rw [neg_mul, neg_div]
  exact neg_le_neg (hconst.trans (mul_le_mul_of_nonneg_left hsum (by norm_num)))

theorem norm_exp_centeredTiltedLog_le_outerPow (Y μ θ : ℝ) (N : ℕ)
    (hY : 10000000001 < Y) (hN : ⌊Y⌋₊ ≤ N)
    (hθlo : Real.pi / (⌊Y⌋₊ : ℝ) < |θ|) (hθhi : |θ| ≤ Real.pi) :
    ‖Complex.exp (centeredTiltedLog (oddPrimes N) (saddleOdds Y) (fun p : ℕ => p) μ θ)‖ ≤
      1 / (⌊Y⌋₊ : ℝ) ^ 4 := by
  rw [Complex.norm_exp]
  exact (exp_re_centeredTiltedLog_le_outerDirichlet Y μ θ N hY hN hθlo hθhi).trans
    (outer_exp_le_inv_pow_four (by exact_mod_cast outerFloor_large hY))

end A046675

namespace A046675

open Real

private theorem saddleHuge_near_floor {Y : ℝ} (hY : 10000000001 < Y)
    (N : ℕ) (hN : Y ≤ N) {θ : ℝ} (ha : Real.pi/Y ≤ |θ|)
    (hb : |θ| ≤ Real.pi/(⌊Y⌋₊ : ℝ)) :
    Real.exp (saddleLog Y N θ).re ≤ 1/(⌊Y⌋₊ : ℝ)^4 := by
  let X : ℝ := (⌊Y⌋₊ : ℝ)
  have hY0 : 0 < Y := by linarith
  have hXn : 10000000000 ≤ ⌊Y⌋₊ :=
    (Nat.le_floor_iff hY0.le).mpr (by norm_num; linarith)
  have hX : 10000000000 ≤ X := by
    change (10000000000 : ℝ) ≤ (⌊Y⌋₊ : ℝ)
    exact_mod_cast hXn
  have hX0 : 0 < X := by linarith
  have hXY : X ≤ Y := Nat.floor_le hY0.le
  have hYX : Y < X+1 := Nat.lt_floor_add_one Y
  have hL : 0 < Real.log X := Real.log_pos (by linarith)
  have hL1 : 1 ≤ Real.log X := by
    rw [← Real.log_exp 1]
    exact Real.log_le_log (Real.exp_pos _) (by linarith [Real.exp_one_lt_three])
  have hθ : X*|θ| ≤ Real.pi := by
    have H := (le_div_iff₀ hX0).mp hb
    linarith
  have hθsq : Real.pi^2 ≤ θ^2*Y^2 := by
    have h := (div_le_iff₀ hY0).mp ha
    have H := pow_le_pow_left₀ Real.pi_pos.le h 2
    simpa only [mul_pow, sq_abs] using H
  have hXs : Y^2 ≤ 4*X^2 := by
    have H := pow_le_pow_left₀ hY0.le (by linarith : Y ≤ 2*X) 2
    nlinarith only [H]
  have hcoeff : (1/4 : ℝ) ≤ θ^2*X^2/Real.pi^2 := by
    apply (le_div_iff₀ (by positivity)).mpr
    have H := mul_le_mul_of_nonneg_left hXs (sq_nonneg θ)
    nlinarith only [H,hθsq]
  have hV := cutoffVariance_weak (by linarith : 16777216 ≤ X) hXY
  have hy := saddleLog_damp_cutoff hY0 hX0.le N (hXY.trans hN) hθ
  refine hy.trans ((Real.exp_le_exp.mpr ?_).trans (outer_exp_le_inv_pow_four hX))
  rw [neg_div, show -(2*θ^2/Real.pi^2)*cutoffVariance Y X =
    -(2*θ^2/Real.pi^2*cutoffVariance Y X) by ring]
  apply neg_le_neg
  calc
    X/(7000*Real.log X^3) ≤ X/(600*Real.log X) := by
      apply div_le_div_of_nonneg_left hX0.le (by positivity)
      have h := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 1) hL1 2) hL.le
      nlinarith [h]
    _ = (2*(1/4 : ℝ)) * (X/(300*Real.log X))  := by field_simp <;> norm_num
    _ ≤ (2*(θ^2*X^2/Real.pi^2))*(X/(300*Real.log X)) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hcoeff (by norm_num)) (by positivity)
    _ = (2*θ^2/Real.pi^2)*(X^3/(300*Real.log X)) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hV (by positivity)

theorem saddleHuge_nonneg {Y : ℝ} (hY : 10000000001 < Y) (N : ℕ) (hN : 4*Y ≤ N) :
    0 ≤ ∫ θ in -Real.pi..Real.pi, saddleIntegrand Y N (saddleA Y) (saddleB Y) θ := by
  let X : ℝ := (⌊Y⌋₊ : ℝ)
  have hY0 : 0 < Y := by linarith
  have hXn : 10000000000 ≤ ⌊Y⌋₊ :=
    (Nat.le_floor_iff hY0.le).mpr (by norm_num; linarith)
  have hX : 10000000000 ≤ X := by
    change (10000000000 : ℝ) ≤ (⌊Y⌋₊ : ℝ)
    exact_mod_cast hXn
  have hX0 : 0 < X := by linarith
  have hXY : X ≤ Y := Nat.floor_le hY0.le
  have hYX : Y ≤ 2*X := by
    have hc := Nat.lt_floor_add_one Y
    change Y < X+1 at hc
    linarith
  have hYN : Y ≤ N := by linarith
  refine saddleLarge_nonneg_of_far_bound (by linarith) N hN (1/X^4) (by positivity) ?_ ?_
  · intro θ ha hb
    by_cases hs : |θ| ≤ Real.pi/X
    · exact saddleHuge_near_floor hY N hYN ha hs
    · have hxN : ⌊Y⌋₊ ≤ N := by
        have hc : (⌊Y⌋₊ : ℝ) ≤ N := hXY.trans hYN
        exact_mod_cast hc
      rw [← Complex.norm_exp]
      exact norm_exp_centeredTiltedLog_le_outerPow Y _ θ N hY hxN (lt_of_not_ge hs) hb
  · apply (le_div_iff₀ (by positivity : 0 < Y^3)).mpr
    have hc := pow_le_pow_left₀ hY0.le hYX 3
    have hu : (72/X^4)*Y^3 ≤ (72/X^4)*(2*X)^3 :=
      mul_le_mul_of_nonneg_left hc (by positivity)
    rw [mul_one_div]
    refine hu.trans ?_
    rw [show 72/X^4*(2*X)^3 = 576/X by field_simp <;> ring]
    exact (div_le_iff₀ hX0).mpr (by linarith)

end A046675

namespace A046675

open Real Finset

theorem saddleMeanY_eq_time (s : Finset ℕ) {Y : ℝ} :
    tiltedMean s (saddleOdds Y) (fun p => (p : ℝ)) = saddleMean s.toList (1/Y) := by
  rw [← tiltedMean_saddleOdds]
  congr 1
  funext p
  unfold saddleOdds saddleTimeOdds
  congr 1
  ring

end A046675

namespace A046675

open Real

theorem saddleLarge_bounded_nonneg_of_grid80 {Y : ℝ} (hY : 32768 ≤ Y)
    (hY' : Y ≤ 10000000001) (N : ℕ) (hN : 4*Y ≤ N)
    (hgrid : ∀ θ : ℝ, Real.pi/32768 ≤ |θ| → |θ| ≤ Real.pi →
      Real.exp (saddleLog Y N θ).re ≤ Real.exp (-80)) :
    0 ≤ ∫ θ in -Real.pi..Real.pi, saddleIntegrand Y N (saddleA Y) (saddleB Y) θ := by
  have hY0 : 0 < Y := by linarith
  refine saddleLarge_nonneg_of_far_bound hY N hN (Real.exp (-80)) (Real.exp_pos _).le ?_ ?_
  · intro θ ha hb
    by_cases hs : |θ| ≤ Real.pi/32768
    · exact (saddleLog_damp_outer_chord hY N (by linarith) ha hs).trans
        (Real.exp_le_exp.mpr (by norm_num))
    · exact hgrid θ (not_le.mp hs).le hb
  · have he : Real.exp (-80) ≤ (10/27 : ℝ)^80 := by
      rw [Real.exp_neg, show (80 : ℝ) = (80 : ℕ)*1 by norm_num, Real.exp_nat_mul, ← inv_pow]
      apply pow_le_pow_left₀ (by positivity) _ _
      rw [show (10/27 : ℝ) = (27/10 : ℝ)⁻¹ by norm_num]
      exact (inv_le_inv₀ (Real.exp_pos _) (by positivity)).mpr (by linarith [Real.exp_one_gt_d9])
    apply (le_div_iff₀ (by positivity : 0 < Y^3)).mpr
    calc
      _ ≤ (72*(10/27 : ℝ)^80) * (10000000001 : ℝ)^3 :=
        mul_le_mul (mul_le_mul_of_nonneg_left he (by norm_num))
          (pow_le_pow_left₀ hY0.le hY' 3) (by positivity) (by positivity)
      _ ≤ _ := by norm_num

end A046675

namespace A046675

open Real Finset

def ceilNat (x d : ℕ) : ℕ := (x+d-1)/d

theorem le_ceilNat_mul (x d : ℕ) (hd : 0 < d) :
    x ≤ ceilNat x d * d := by
  have h := Nat.mod_add_div (x+d-1) d
  have hm := Nat.mod_lt (x+d-1) hd
  rw [Nat.mul_comm d] at h
  unfold ceilNat
  omega

private theorem div_le_ceilNat (x d : ℕ) (hd : 0 < d) :
    (x : ℝ)/d ≤ ceilNat x d := by
  apply (div_le_iff₀ (by exact_mod_cast hd)).mpr
  exact_mod_cast le_ceilNat_mul x d hd

def upperOddsStep (U q : ℕ) : ℕ := ceilNat (q*U) (U+1)

def upperOddsAt (U scale : ℕ) : ℕ → ℕ
  | 0 => scale
  | p+1 => upperOddsStep U (upperOddsAt U scale p)

theorem upperOddsAt_sound (U scale p : ℕ) (hU : 0 < U) :
    (scale : ℝ)*saddleOdds U p ≤ upperOddsAt U scale p := by
  have hU0 : 0 < (U : ℝ) := by exact_mod_cast hU
  have hstep : Real.exp (-(1/(U : ℝ))) ≤ (U : ℝ)/(U+1) := by
    rw [Real.exp_neg]
    apply (inv_le_iff_one_le_mul₀ (Real.exp_pos _)).mpr
    have h := mul_le_mul_of_nonneg_right (Real.add_one_le_exp (1/(U : ℝ)))
      (by positivity : 0 ≤ (U : ℝ)/(U+1))
    rw [mul_comm ((U : ℝ)/(U+1))]
    refine le_trans ?_ h
    field_simp
    linarith
  induction p with
  | zero => simp [upperOddsAt, saddleOdds]
  | succ p ih =>
    have he : saddleOdds U (p+1) = saddleOdds U p * Real.exp (-(1/(U : ℝ))) := by
      unfold saddleOdds
      rw [← Real.exp_add]
      push_cast
      congr 1
      ring
    rw [upperOddsAt, he, ← mul_assoc]
    calc
      _ ≤ (upperOddsAt U scale p : ℝ) * ((U : ℝ)/(U+1)) :=
        mul_le_mul ih hstep (Real.exp_pos _).le (by positivity)
      _ = ((upperOddsAt U scale p * U : ℕ) : ℝ) / ((U+1 : ℕ) : ℝ) := by push_cast; ring
      _ ≤ _ := div_le_ceilNat _ _ (by omega)

def meanUpperTerm (scale p q : ℕ) : ℕ := ceilNat (scale*p*q) (scale+q)

theorem meanUpperTerm_sound (U scale p : ℕ) (hU : 0 < U) (hs : 0 < scale) :
    (scale : ℝ) * ((p : ℝ)*saddleOdds U p/(1+saddleOdds U p)) ≤
      meanUpperTerm scale p (upperOddsAt U scale p) := by
  let q := saddleOdds (U : ℝ) p
  let a := upperOddsAt U scale p
  have hq : 0 ≤ q := saddleOdds_nonneg _ _
  have hsR : 0 < (scale : ℝ) := by exact_mod_cast hs
  have h₁ : q ≤ (a : ℝ)/scale := (le_div_iff₀ hsR).mpr (by
    rw [mul_comm]; exact upperOddsAt_sound U scale p hU)
  have h₂ : q/(1+q) ≤ ((a : ℝ)/scale)/(1+(a : ℝ)/scale) := by
    apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
    linarith only [h₁]
  change (scale : ℝ) * ((p : ℝ)*q/(1+q)) ≤ meanUpperTerm scale p a
  calc
    _ = ((scale : ℝ)*p)*(q/(1+q)) := by ring
    _ ≤ ((scale : ℝ)*p)*(((a : ℝ)/scale)/(1+(a : ℝ)/scale)) :=
      mul_le_mul_of_nonneg_left h₂ (by positivity)
    _ = ((scale*p*a : ℕ) : ℝ) / ((scale+a : ℕ) : ℝ) := by
      push_cast
      field_simp
      <;> ring
    _ ≤ _ := div_le_ceilNat _ _ (by omega)

def upperOddsFold (U : ℕ) (w : ℕ → ℕ → ℕ) :
    ℕ → ℕ → ℕ → ℕ → ℕ × ℕ
  | 0, _, q, acc => (q, acc)
  | k+1, p, q, acc =>
    let q' := upperOddsStep U q
    upperOddsFold U w k (p+1) q' (acc + w (p+1) q')

theorem upperOddsFold_eq (U scale : ℕ) (w : ℕ → ℕ → ℕ) (k p acc : ℕ) :
    upperOddsFold U w k p (upperOddsAt U scale p) acc =
      (upperOddsAt U scale (p+k),
        acc + ∑ j ∈ Finset.range k, w (p+1+j) (upperOddsAt U scale (p+1+j))) := by
  induction k generalizing p acc with
  | zero => simp [upperOddsFold]
  | succ k ih =>
    rw [upperOddsFold, ← upperOddsAt, ih, Finset.sum_range_succ']
    have he (j : ℕ) : p+1+1+j = p+1+(j+1) := by omega
    simp only [he, Nat.add_zero, Nat.succ_eq_add_one]
    have hend : p+1+k = p+(k+1) := by omega
    rw [hend]
    congr 1
    omega

theorem upperOddsFold_add (U : ℕ) (w : ℕ → ℕ → ℕ)
    (a b p q acc : ℕ) :
    upperOddsFold U w (a+b) p q acc =
      let t := upperOddsFold U w a p q acc
      upperOddsFold U w b (p+a) t.1 t.2 := by
  induction a generalizing p q acc with
  | zero => simp [upperOddsFold]
  | succ a ih =>
    rw [Nat.succ_add, upperOddsFold, ih, upperOddsFold]
    have h : p+1+a = p+(a+1) := by omega
    rw [h]

end A046675

namespace A046675

def mean950Mask : ℕ := primeDivisorMask 2 37999 smallPrimeDivisors

theorem mean950Mask_valid : mean950Mask = thetaSieveMask 2 37999 :=
  primeDivisorMask_eq (by decide) (by decide)

def mean950Weight (p q : ℕ) : ℕ :=
  if 2 < p ∧ mean950Mask.testBit (p-2) = false then meanUpperTerm 10000000000 p q else 0

private def mean950States : List (ℕ × ℕ) :=
  [(10000000000, 0),
   (3492113815, 257356623919596),
   (1219486087, 596177285048231),
   (425858699, 811141301829120),
   (148715009, 916201246823316),
   (51933283, 964421610958110),
   (18136003, 984214923655633),
   (6333614, 992620747211904),
   (2212084, 995705884995390),
   (772801, 996969078765750),
   (270184, 997478590686426),
   (94660, 997664644592770),
   (33365, 997732943042337),
   (11966, 997761017784918),
   (4499, 997771728135401),
   (1867, 997776012861483),
   (950, 997778303389801),
   (950, 997779839638503),
   (950, 997781569329999),
   (950, 997783217667305),
   (950, 997785144991101),
   (950, 997787052211003),
   (950, 997789175246199),
   (950, 997791310745321),
   (950, 997793631870613),
   (950, 997795817790025),
   (950, 997798192949429),
   (950, 997800736740477),
   (950, 997803194793089),
   (950, 997805848623593),
   (950, 997808424428709),
   (950, 997811176701069),
   (950, 997813926563285),
   (950, 997817198564473),
   (950, 997820381292196),
   (950, 997823462214114),
   (950, 997826564870138),
   (950, 997829999495091),
   (950, 997833348326509)]

private def mean950State (i : ℕ) : ℕ × ℕ := mean950States[i]!

set_option maxHeartbeats 0 in
set_option maxRecDepth 18000 in
private theorem mean950CheckedStep (i : Fin 38) :
    let s := mean950State i.val
    upperOddsFold 950 mean950Weight 1000 (1000*i.val) s.1 s.2 = mean950State (i.val+1) := by
  fin_cases i <;> decide +kernel

private theorem mean950Prefix (i : ℕ) (hi : i ≤ 38) :
    upperOddsFold 950 mean950Weight (1000*i) 0 10000000000 0 = mean950State i := by
  induction i with
  | zero => decide +kernel
  | succ i ih =>
    rw [Nat.mul_succ, upperOddsFold_add, ih (by omega), Nat.zero_add]
    exact mean950CheckedStep ⟨i,by omega⟩

private theorem oddsFold_initial_sum (U scale k q n : ℕ) (w : ℕ → ℕ → ℕ)
    (h : upperOddsFold U w k 0 scale 0 = (q,n)) :
    (∑ j ∈ Finset.range k, w (j+1) (upperOddsAt U scale (j+1))) = n := by
  have H := upperOddsFold_eq U scale w k 0 0
  rw [upperOddsAt, h] at H
  have H' := congrArg (fun t : ℕ × ℕ => t.2) H
  simpa only [Nat.zero_add, Nat.add_comm 1] using H'.symm

theorem mean950_rational_sum :
    (∑ j ∈ Finset.range 38000, mean950Weight (j+1) (upperOddsAt 950 10000000000 (j+1))) = 997833348326509 :=
  oddsFold_initial_sum 950 10000000000 38000 _ _ mean950Weight (mean950Prefix 38 (by decide))

end A046675

namespace A046675

open Real Set MeasureTheory Finset
open scoped Interval

theorem saddleWeight_discrete_tail {U : ℝ} (hU : 0 < U) (k c N : ℕ) :
    (∑ p ∈ Finset.Ico c (N+1), saddleWeight k U p) ≤
      Real.exp (1/U) * saddleMomentTail k U c := by
  by_cases hc : c ≤ N+1
  · have hf : Continuous (saddleWeight k U) := by unfold saddleWeight; fun_prop
    have hstep (p : ℕ) (hp : p ∈ Finset.Ico c (N+1)) :
        saddleWeight k U p ≤ Real.exp (1/U) * (∫ x in (p : ℝ)..((p+1 : ℕ) : ℝ), saddleWeight k U x) := by
      have hle : (p : ℝ) ≤ ((p+1 : ℕ) : ℝ) := by exact_mod_cast Nat.le_succ p
      have hpoint (x : ℝ) (hx : x ∈ Set.Icc (p : ℝ) ((p+1 : ℕ) : ℝ)) :
          Real.exp (-(1/U)) * saddleWeight k U p ≤ saddleWeight k U x := by
        unfold saddleWeight
        have he : Real.exp (-(1/U)) * ((p : ℝ)^k * Real.exp (-(p : ℝ)/U)) =
            (p : ℝ)^k * Real.exp (-((p+1 : ℕ) : ℝ)/U) := by
          rw [← mul_left_comm, ← Real.exp_add]
          push_cast
          congr 2
          ring
        rw [he]
        exact mul_le_mul (pow_le_pow_left₀ (by positivity) hx.1 _)
          (Real.exp_le_exp.mpr (div_le_div_of_nonneg_right (neg_le_neg hx.2) hU.le))
          (Real.exp_pos _).le (pow_nonneg ((by positivity : 0 ≤ (p : ℝ)).trans hx.1) _)
      have hi : (∫ _ : ℝ in (p : ℝ)..((p+1 : ℕ) : ℝ), Real.exp (-(1/U)) * saddleWeight k U p) ≤
          ∫ x in (p : ℝ)..((p+1 : ℕ) : ℝ), saddleWeight k U x :=
        intervalIntegral.integral_mono_on hle (continuous_const.intervalIntegrable _ _)
          (hf.intervalIntegrable _ _) hpoint
      have hone : ((p+1 : ℕ) : ℝ) - p = 1 := by push_cast; ring
      rw [intervalIntegral.integral_const, smul_eq_mul, hone, one_mul] at hi
      have h := mul_le_mul_of_nonneg_left hi (Real.exp_pos (1/U)).le
      rw [← mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul] at h
      exact h
    calc
      _ ≤ ∑ p ∈ Finset.Ico c (N+1), Real.exp (1/U) *
          (∫ x in (p : ℝ)..((p+1 : ℕ) : ℝ), saddleWeight k U x) := Finset.sum_le_sum hstep
      _ = Real.exp (1/U) * (∫ x in (c : ℝ)..((N+1 : ℕ) : ℝ), saddleWeight k U x) := by
        rw [← Finset.mul_sum]
        rw [intervalIntegral.sum_integral_adjacent_intervals_Ico (a := fun n : ℕ => (n : ℝ))
          hc (fun _ _ => hf.intervalIntegrable _ _)]
      _ ≤ _ := mul_le_mul_of_nonneg_left
        (saddleWeight_integral_upper hU (by positivity) (by exact_mod_cast hc) k) (Real.exp_pos _).le
  · rw [Finset.Ico_eq_empty (not_lt.mpr (lt_of_not_ge hc).le), Finset.sum_empty]
    exact mul_nonneg (Real.exp_pos _).le (saddleMomentTail_nonneg hU.le (by positivity) k)

theorem saddleWeight_upper_of_le {Y U : ℝ} (hY : 0 < Y) (hYU : Y ≤ U) (k p : ℕ) :
    saddleWeight k Y p ≤ saddleWeight k U p := by
  have hU := hY.trans_le hYU
  unfold saddleWeight
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply Real.exp_le_exp.mpr
  rw [neg_div, neg_div]
  exact neg_le_neg (div_le_div_of_nonneg_left (by positivity) hY hYU)

end A046675

namespace A046675

open Real Finset

private theorem mean950Weight_on_prime (p q : ℕ) (hp : p ∈ oddPrimes 38000) :
    mean950Weight p q = meanUpperTerm 10000000000 p q := by
  obtain ⟨hpc, hprime, htp⟩ := oddPrimes_mem_iff.mp hp
  have hm : mean950Mask.testBit (p-2) = false := by
    rw [← Bool.not_eq_true, mean950Mask_valid, thetaSieveMask_testBit (by decide : 2 ≤ 2)]
    simp [show 2+(p-2) = p by omega, hprime]
  simp [mean950Weight, htp, hm]

private theorem sum_range_shift (f : ℕ → ℕ) (k v : ℕ) (h₀ : f 0 = 0)
    (h : (∑ i ∈ Finset.range k, f (i+1)) = v) :
    (∑ i ∈ Finset.range (k+1), f i) = v := by
  rw [Finset.sum_range_succ', h₀, add_zero, h]

private theorem mean950Weight_total :
    (∑ p ∈ Finset.range 38001, mean950Weight p (upperOddsAt 950 10000000000 p)) =
      997833348326509 :=
  sum_range_shift _ 38000 _ (by simp only [mean950Weight]; decide) mean950_rational_sum

private theorem tiltedMean950_prefix (N : ℕ) :
    (∑ p ∈ (oddPrimes N).filter (fun p => p ≤ 38000),
      (p : ℝ)*saddleOdds 950 p/(1+saddleOdds 950 p)) ≤ 99784 := by
  let S := (oddPrimes N).filter (fun p => p ≤ 38000)
  have hs : S ⊆ oddPrimes 38000 := by
    intro p hp
    obtain ⟨h,pb⟩ := Finset.mem_filter.mp hp
    exact oddPrimes_mem_iff.mpr ⟨pb,(oddPrimes_mem_iff.mp h).2⟩
  have hsub : S ⊆ Finset.range 38001 :=
    fun p hp => Finset.mem_range.mpr (by have := (oddPrimes_mem_iff.mp (hs hp)).1; omega)
  have ht : (∑ p ∈ S, mean950Weight p (upperOddsAt 950 10000000000 p)) ≤
      997833348326509 :=
    (Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => Nat.zero_le _)).trans_eq
      mean950Weight_total
  have ht' : ((∑ p ∈ S, mean950Weight p (upperOddsAt 950 10000000000 p) : ℕ) : ℝ) ≤
      997833348326509 := by exact_mod_cast ht
  have H : (10000000000 : ℝ) * (∑ p ∈ S, (p : ℝ)*saddleOdds 950 p/(1+saddleOdds 950 p)) ≤
      997833348326509 := by
    rw [Finset.mul_sum]
    push_cast at ht'
    apply le_trans _ ht'
    apply Finset.sum_le_sum
    intro p hp
    rw [mean950Weight_on_prime _ _ (hs hp)]
    simpa only [Nat.cast_ofNat] using meanUpperTerm_sound 950 10000000000 p (by decide) (by decide)
  change (∑ p ∈ S, (p : ℝ)*saddleOdds 950 p/(1+saddleOdds 950 p)) ≤ _
  linarith

private theorem moderate_mean_tail_numeric :
    Real.exp (1/(950 : ℝ)) * saddleMomentTail 1 950 38001 ≤ 1 := by
  have htail (Y t : ℝ) : saddleMomentTail 1 Y t = Y * Real.exp (-t/Y) * (t+Y) := by
    unfold saddleMomentTail
    change _ * (t^(0+1 : ℕ) + (((0 : ℕ) : ℝ)+1)*Y*1) = _
    simp
  rw [htail]
  have he : Real.exp (1/(950 : ℝ)) *
      (950 * Real.exp (-38001/(950 : ℝ)) * (38001+950)) =
      (37003450 : ℝ) * Real.exp (-40) := by
    rw [show Real.exp (1/(950 : ℝ)) * (950 * Real.exp (-38001/(950 : ℝ)) * (38001+950)) =
      37003450 * (Real.exp (1/(950 : ℝ)) * Real.exp (-38001/(950 : ℝ))) by ring,
      ← Real.exp_add]
    norm_num
  rw [he, Real.exp_neg, ← div_eq_mul_inv]
  apply (div_le_iff₀ (Real.exp_pos _)).mpr
  have h := Real.pow_div_factorial_le_exp (40 : ℝ) (by norm_num) 8
  norm_num at h ⊢
  linarith

private theorem tiltedMean950_tail (N : ℕ) :
    (∑ p ∈ (oddPrimes N).filter (fun p => ¬ p ≤ 38000),
      (p : ℝ)*saddleOdds 950 p/(1+saddleOdds 950 p)) ≤ 1 := by
  let S := (oddPrimes N).filter (fun p => ¬ p ≤ 38000)
  have hs : S ⊆ Finset.Ico 38001 (N+1) := by
    intro p hp
    obtain ⟨h,hlarge⟩ := Finset.mem_filter.mp hp
    have hbound := (oddPrimes_mem_iff.mp h).1
    exact Finset.mem_Ico.mpr ⟨by omega, by omega⟩
  calc
    _ ≤ ∑ p ∈ S, saddleWeight 1 950 p := by
      apply Finset.sum_le_sum
      intro p _
      rw [saddleWeight, pow_one, ← show Real.exp (-(p : ℝ)/950) = saddleOdds 950 p by rfl]
      exact div_le_self (by positivity) (by linarith [Real.exp_pos (-(p : ℝ)/950)])
    _ ≤ ∑ p ∈ Finset.Ico 38001 (N+1), saddleWeight 1 950 p :=
      Finset.sum_le_sum_of_subset_of_nonneg hs (fun p _ _ => saddleWeight_nonneg 1 (by positivity))
    _ ≤ _ := (saddleWeight_discrete_tail (by norm_num) 1 38001 N).trans moderate_mean_tail_numeric

theorem tiltedMean950_bound (N : ℕ) :
    tiltedMean (oddPrimes N) (saddleOdds 950) (fun p => (p : ℝ)) ≤ 99785 := by
  unfold tiltedMean
  rw [← Finset.sum_filter_add_sum_filter_not (p := fun p : ℕ => p ≤ 38000)]
  linarith [tiltedMean950_prefix N, tiltedMean950_tail N]

theorem tiltedMean_mono {Y U : ℝ} (hY : 0 < Y) (hYU : Y ≤ U) (N : ℕ) :
    tiltedMean (oddPrimes N) (saddleOdds Y) (fun p => (p : ℝ)) ≤
      tiltedMean (oddPrimes N) (saddleOdds U) (fun p => (p : ℝ)) := by
  unfold tiltedMean
  apply Finset.sum_le_sum
  intro p _
  have hx := saddleOdds_nonneg Y p
  have hy := saddleOdds_nonneg U p
  have H := saddleWeight_upper_of_le hY hYU 0 p
  simp only [saddleWeight, pow_zero, one_mul] at H
  change saddleOdds Y p ≤ saddleOdds U p at H
  have H' : saddleOdds Y p/(1+saddleOdds Y p) ≤ saddleOdds U p/(1+saddleOdds U p) := by
    apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
    linarith only [H]
  simp only [mul_div_assoc]
  exact mul_le_mul_of_nonneg_left H' (by positivity)

end A046675

namespace A046675

theorem target_of_bounded_certificates80
    (hprefix : ∀ n : ℕ, 50 ≤ n → n ≤ 100000 →
      0 ≤ (-1 : ℤ)^n * OMA.S_oeis_a046675.a n)
    (hmoderate : ∀ Y : ℝ, 950 ≤ Y → Y ≤ 32768 → ∀ N : ℕ, 45*Y ≤ N →
      0 ≤ ∫ θ in -Real.pi..Real.pi, saddleIntegrand Y N (saddleA Y) (saddleB Y) θ)
    (hgrid : ∀ Y : ℝ, 32768 ≤ Y → Y ≤ 10000000001 → ∀ N : ℕ, 4*Y ≤ N →
      ∀ θ : ℝ, Real.pi/32768 ≤ |θ| → |θ| ≤ Real.pi →
        Real.exp (saddleLog Y N θ).re ≤ Real.exp (-80)) :
    ∀ n : ℕ, 50 ≤ n → 0 ≤ (-1 : ℤ)^n * OMA.S_oeis_a046675.a n := by
  intro n hn
  by_cases hsmall : n ≤ 100000
  · exact hprefix n hn hsmall
  have hn2 : 2 ≤ n := by omega
  have hn' : (100000 : ℝ) < n := by exact_mod_cast not_le.mp hsmall
  obtain ⟨N,hN,t,ht,hcut,hmean⟩ := exists_finite_prime_saddle n ((n:ℝ)-1) 50
    (by linarith) (by norm_num)
  let Y := 1/t
  have hY0 : 0 < Y := by dsimp [Y]; positivity
  have hYt : 1/Y = t := by simp [Y]
  have hN' : 45*Y ≤ N := by
    dsimp [Y]
    rw [show 45*(1/t) = 45/t by ring]
    apply (div_le_iff₀ ht).mpr
    linarith
  have hmy : tiltedMean (oddPrimes N) (saddleOdds Y) (fun p => (p : ℝ)) = (n : ℝ)-1 := by
    rw [saddleMeanY_eq_time, hYt, hmean]
  have hY : 950 ≤ Y := by
    by_contra! h
    have H := (tiltedMean_mono hY0 h.le N).trans (tiltedMean950_bound N)
    rw [hmy] at H
    linarith
  apply (target_iff_centeredSaddle_integral n N hn2 hN t ht hmean).mpr
  rw [← hYt]
  simp_rw [saddleTime_integrand_eq]
  by_cases hM : Y ≤ 32768
  · exact hmoderate Y hY hM N hN'
  have hYbig : 32768 ≤ Y := (not_le.mp hM).le
  have hN4 : 4*Y ≤ N := by linarith
  by_cases hcap : Y ≤ 10000000001
  · exact saddleLarge_bounded_nonneg_of_grid80 hYbig hcap N hN4 (hgrid Y hYbig hcap N hN4)
  · exact saddleHuge_nonneg (not_le.mp hcap) N hN4

end A046675

namespace A046675

open Real Finset

def primeBand (a b : ℕ) : Finset ℕ := Nat.primesLE b \ Nat.primesLE a

theorem mem_primeBand {a b p : ℕ} :
    p ∈ primeBand a b ↔ a < p ∧ p ≤ b ∧ p.Prime := by
  simp only [primeBand, Finset.mem_sdiff, Nat.mem_primesLE]
  constructor
  · rintro ⟨⟨hbp,hp⟩,hn⟩
    exact ⟨lt_of_not_ge (fun ha => hn ⟨ha,hp⟩),hbp,hp⟩
  · rintro ⟨ha,hbp,hp⟩
    exact ⟨⟨hbp,hp⟩,fun hh => ha.not_ge hh.1⟩

theorem primeBand_sum_split (f : ℕ → ℝ) {a b c : ℕ} (hab : a ≤ b) (hbc : b ≤ c) :
    (∑ p ∈ primeBand a c, f p) =
      (∑ p ∈ primeBand a b, f p) + (∑ p ∈ primeBand b c, f p) := by
  have h₁ := Finset.sum_sdiff (f := f) (Nat.primesLE_mono hab)
  have h₂ := Finset.sum_sdiff (f := f) (Nat.primesLE_mono hbc)
  have h₃ := Finset.sum_sdiff (f := f) (Nat.primesLE_mono (hab.trans hbc))
  unfold primeBand
  linarith

theorem saddleOdds_arg_antitone {Y : ℝ} (hY : 0 < Y) {p q : ℕ} (h : p ≤ q) :
    saddleOdds Y q ≤ saddleOdds Y p := by
  unfold saddleOdds
  exact Real.exp_le_exp.mpr (div_le_div_of_nonneg_right
    (neg_le_neg (by exact_mod_cast h)) hY.le)

theorem saddleOdds_scale_mono {Y U : ℝ} (hY : 0 < Y) (h : Y ≤ U) (p : ℕ) :
    saddleOdds Y p ≤ saddleOdds U p := by
  have H := saddleWeight_upper_of_le hY h 0 p
  simpa only [saddleOdds, saddleWeight, pow_zero, one_mul] using H

theorem saddleOdds_pow (Y : ℝ) (p : ℕ) :
    saddleOdds Y p = Real.exp (-(1/Y))^p := by
  rw [saddleOdds, ← Real.exp_nat_mul]
  congr 1
  ring

def lowerOddsJump (x q w : ℕ) : ℕ := q*(x-1)^w/x^w
def upperOddsJump (U q w : ℕ) : ℕ := ceilNat (q*U^w) ((U+1)^w)

theorem lowerOddsJump_sound (x scale q a w : ℕ) (hx : 0 < x)
    (h : (q : ℝ) ≤ (scale : ℝ)*saddleOdds x a) :
    (lowerOddsJump x q w : ℝ) ≤ (scale : ℝ)*saddleOdds x (a+w) := by
  have hx0 : 0 < (x : ℝ) := by exact_mod_cast hx
  have hx1 : 1 ≤ x := by omega
  have hrate : ((x-1 : ℕ) : ℝ)/(x : ℝ) ≤ Real.exp (-(1/(x:ℝ))) := by
    rw [Nat.cast_sub hx1]
    push_cast
    have he : ((x:ℝ)-1)/x = -(1/(x:ℝ))+1 := by field_simp <;> ring
    rw [he]
    exact Real.add_one_le_exp _
  have hq : (lowerOddsJump x q w : ℝ) ≤ (q : ℝ)*((((x-1 : ℕ) : ℝ)/(x:ℝ))^w) := by
    unfold lowerOddsJump
    rw [div_pow, ← mul_div_assoc]
    apply (le_div_iff₀ (by positivity)).mpr
    exact_mod_cast Nat.div_mul_le_self (q*(x-1)^w) (x^w)
  rw [saddleOdds_pow, pow_add, ← mul_assoc]
  refine hq.trans (mul_le_mul ?_ (pow_le_pow_left₀ (by positivity) hrate w)
    (by positivity) (by positivity))
  simpa only [saddleOdds_pow] using h

theorem upperOddsJump_sound (U scale q a w : ℕ) (hU : 0 < U)
    (h : (scale : ℝ)*saddleOdds U a ≤ q) :
    (scale : ℝ)*saddleOdds U (a+w) ≤ upperOddsJump U q w := by
  have hU0 : 0 < (U : ℝ) := by exact_mod_cast hU
  have hrate : Real.exp (-(1/(U : ℝ))) ≤ (U : ℝ)/(U+1) := by
    rw [Real.exp_neg]
    apply (inv_le_iff_one_le_mul₀ (Real.exp_pos _)).mpr
    have H := mul_le_mul_of_nonneg_right (Real.add_one_le_exp (1/(U:ℝ)))
      (by positivity : 0 ≤ (U:ℝ)/(U+1))
    have he : (1/(U:ℝ)+1)*((U:ℝ)/(U+1)) = 1 := by field_simp <;> ring
    rw [he, mul_comm] at H
    exact H
  have H : (q : ℝ)*((U:ℝ)/(U+1))^w ≤ upperOddsJump U q w := by
    rw [div_pow, ← mul_div_assoc]
    apply (div_le_iff₀ (by positivity)).mpr
    unfold upperOddsJump
    exact_mod_cast le_ceilNat_mul (q*U^w) ((U+1)^w) (by positivity)
  rw [saddleOdds_pow, pow_add, ← mul_assoc]
  apply le_trans _ H
  apply mul_le_mul _ (pow_le_pow_left₀ (Real.exp_pos _).le hrate w)
    (by positivity) (by positivity)
  simpa only [saddleOdds_pow] using h

theorem moderate_bin_moments {Y : ℝ} (hY : 0 < Y) (a b : ℕ) (l u : ℝ)
    (hl : 0 ≤ l) (hu : u ≤ 1)
    (hlow : l ≤ saddleOdds Y b) (hup : saddleOdds Y a ≤ u) :
    let k := (primeBand a b).card
    (k : ℝ)*(a : ℝ)^2*logisticWeight l ≤ ∑ p ∈ primeBand a b, varianceAt Y p
    ∧ (∑ p ∈ primeBand a b, varianceAt Y p) ≤ (k:ℝ)*(b:ℝ)^2*logisticWeight u
    ∧ (∑ p ∈ primeBand a b, saddleWeight 3 Y p) ≤ (k:ℝ)*(b:ℝ)^3*u
    ∧ (∑ p ∈ primeBand a b, saddleWeight 4 Y p) ≤ (k:ℝ)*(b:ℝ)^4*u := by
  intro k
  have hlo (p : ℕ) (hp : p ∈ primeBand a b) : l ≤ saddleOdds Y p :=
    hlow.trans (saddleOdds_arg_antitone hY (mem_primeBand.mp hp).2.1)
  have hhi (p : ℕ) (hp : p ∈ primeBand a b) : saddleOdds Y p ≤ u :=
    (saddleOdds_arg_antitone hY (mem_primeBand.mp hp).1.le).trans hup
  have hu0 : 0 ≤ u := (saddleOdds_nonneg Y a).trans hup
  have hmu (j : ℕ) :
      (∑ p ∈ primeBand a b, saddleWeight j Y p) ≤ (k:ℝ)*(b:ℝ)^j*u := by
    rw [mul_assoc, show (k:ℝ)*((b:ℝ)^j*u) = ∑ p ∈ primeBand a b, (b:ℝ)^j*u by
      rw [Finset.sum_const,nsmul_eq_mul]]
    refine Finset.sum_le_sum fun p hp => ?_
    have hp' : (p:ℝ) ≤ b := by exact_mod_cast (mem_primeBand.mp hp).2.1
    exact mul_le_mul (pow_le_pow_left₀ (by positivity) hp' j) (hhi p hp)
      (saddleOdds_nonneg Y p) (by positivity)
  refine ⟨?_,?_,hmu 3,hmu 4⟩
  · rw [mul_assoc, show (k:ℝ)*((a:ℝ)^2*logisticWeight l) =
      ∑ p ∈ primeBand a b, (a:ℝ)^2*logisticWeight l by rw [Finset.sum_const,nsmul_eq_mul]]
    refine Finset.sum_le_sum fun p hp => ?_
    have hp' : (a:ℝ) ≤ p := by exact_mod_cast (mem_primeBand.mp hp).1.le
    exact mul_le_mul (pow_le_pow_left₀ (by positivity) hp' 2)
      (logisticWeight_mono hl (hlo p hp) ((hhi p hp).trans hu))
      (by unfold logisticWeight; positivity) (by positivity)
  · rw [mul_assoc, show (k:ℝ)*((b:ℝ)^2*logisticWeight u) =
      ∑ p ∈ primeBand a b, (b:ℝ)^2*logisticWeight u by rw [Finset.sum_const,nsmul_eq_mul]]
    refine Finset.sum_le_sum fun p hp => ?_
    have hp' : (p:ℝ) ≤ b := by exact_mod_cast (mem_primeBand.mp hp).2.1
    exact mul_le_mul (pow_le_pow_left₀ (by positivity) hp' 2)
      (logisticWeight_mono (saddleOdds_nonneg Y p) (hhi p hp) hu)
      (by unfold logisticWeight; positivity) (by positivity)

end A046675

namespace A046675

structure SaddleBin where
  a : ℕ
  b : ℕ
  count : ℕ
  lowerOdds : ℕ
  upperOdds : ℕ
  deriving Inhabited

def moderateRows (x U last step : ℕ) (count : ℕ → ℕ → ℕ) :
    ℕ → ℕ → ℕ → ℕ → List SaddleBin
  | 0, _, _, _ => []
  | k+1, a, lo, hi =>
    if a < last then
      let b := min last (a+step)
      let lo' := lowerOddsJump x lo (b-a)
      let hi' := upperOddsJump U hi (b-a)
      ⟨a,b,count a b,lo',hi⟩ :: moderateRows x U last step count k b lo' hi'
    else []

structure SaddleBinValid (x U start last scale : ℕ) (row : SaddleBin) : Prop where
  ham : start ≤ row.a
  hab : row.a < row.b
  hbl : row.b ≤ last
  count : row.count = (primeBand row.a row.b).card
  lower : (row.lowerOdds : ℝ) ≤ (scale:ℝ)*saddleOdds x row.b
  upper : (scale:ℝ)*saddleOdds U row.a ≤ row.upperOdds
  upperCap : row.upperOdds ≤ scale

private theorem upperOddsJump_le (U q w S : ℕ) (hq : q ≤ S) :
    upperOddsJump U q w ≤ S := by
  unfold upperOddsJump ceilNat
  have hden : 0 < (U+1)^w := by positivity
  apply Nat.lt_succ_iff.mp
  apply (Nat.div_lt_iff_lt_mul hden).mpr
  rw [Nat.succ_mul]
  have h := mul_le_mul hq (Nat.pow_le_pow_left (by omega : U ≤ U+1) w)
    (Nat.zero_le _) (Nat.zero_le _)
  omega

theorem moderateRows_spec (x U start last step scale : ℕ) (count : ℕ → ℕ → ℕ)
    (hx : 0 < x) (hU : 0 < U) (hstep : 0 < step) (hstep' : step ≤ 65536)
    (hc : ∀ a b, start ≤ a → a < b → b ≤ last → b-a ≤ 65536 → count a b = (primeBand a b).card)
    (k a lo hi : ℕ) (hstart : start ≤ a) (ha : a ≤ last) (hsize : last ≤ a+k*step)
    (hlo : (lo:ℝ) ≤ (scale:ℝ)*saddleOdds x a)
    (hhi : (scale:ℝ)*saddleOdds U a ≤ hi) (hhi' : hi ≤ scale) :
    let rows := moderateRows x U last step count k a lo hi
    (∀ row ∈ rows, SaddleBinValid x U start last scale row) ∧
      ∀ f : ℕ → ℝ, (∑ p ∈ primeBand a last, f p) =
        (rows.map (fun r => ∑ p ∈ primeBand r.a r.b, f p)).sum := by
  have empty (hh : a = last) :
      (∀ f : ℕ → ℝ, (∑ p ∈ primeBand a last, f p) = [].sum) := by
    subst a
    simp [primeBand]
  induction k generalizing a lo hi with
  | zero =>
    have he : a = last := by omega
    simpa only [moderateRows, List.not_mem_nil, false_implies, implies_true, true_and,
      List.map_nil] using empty he
  | succ k ih =>
    by_cases he : a < last
    · let b := min last (a+step)
      have hab : a < b := by dsimp [b]; omega
      have hbl : b ≤ last := min_le_left _ _
      have hw : b-a ≤ 65536 := by dsimp [b]; omega
      have hs : last ≤ b+k*step := by
        rw [Nat.succ_mul] at hsize
        dsimp [b]
        omega
      let lo' := lowerOddsJump x lo (b-a)
      let hi' := upperOddsJump U hi (b-a)
      have hll : (lo':ℝ) ≤ (scale:ℝ)*saddleOdds x b := by
        simpa only [Nat.add_sub_cancel' hab.le] using lowerOddsJump_sound x scale lo a (b-a) hx hlo
      have hhh : (scale:ℝ)*saddleOdds U b ≤ hi' := by
        simpa only [Nat.add_sub_cancel' hab.le] using upperOddsJump_sound U scale hi a (b-a) hU hhi
      have hhcap : hi' ≤ scale := upperOddsJump_le U hi (b-a) scale hhi'
      have H := ih b lo' hi' (hstart.trans hab.le) hbl hs hll hhh hhcap (by
        intro hh f; rw [hh]; simp [primeBand])
      simp only [moderateRows, if_pos he]
      change (∀ row ∈ ⟨a,b,count a b,lo',hi⟩ :: moderateRows x U last step count k b lo' hi',
          SaddleBinValid x U start last scale row) ∧ _
      refine ⟨?_,?_⟩
      · intro row hrow
        rcases List.mem_cons.mp hrow with rfl | hrow
        · exact ⟨hstart,hab,hbl,hc a b hstart hab hbl hw,hll,hhi,hhi'⟩
        · exact H.1 row hrow
      · intro f
        simp only [List.map_cons,List.sum_cons]
        rw [primeBand_sum_split f hab.le hbl, H.2 f]
    · have hh : a = last := by omega
      simpa only [moderateRows, if_neg he, List.not_mem_nil, false_implies, implies_true,
        true_and, List.map_nil] using empty hh

def moderateScale : ℕ := 10^12
def moderateStep (x : ℕ) : ℕ := max 1 (x/16)
def moderateCut (U : ℕ) : ℕ := 40*U

def moderateGrid (x U : ℕ) : List SaddleBin :=
  let last := moderateCut U
  let width := moderateStep x
  moderateRows x U last width (thetaBlockCount 2 last) (ceilNat (last-2) width) 2
    (lowerOddsJump x moderateScale 2) (upperOddsJump U moderateScale 2)

theorem moderateGrid_spec (x U : ℕ) (hx : 0 < x) (hx' : x ≤ 32768)
    (hU : 0 < U) (hU' : U ≤ 32768) :
    (∀ row ∈ moderateGrid x U, SaddleBinValid x U 2 (moderateCut U) moderateScale row) ∧
      ∀ f : ℕ → ℝ, (∑ p ∈ primeBand 2 (moderateCut U), f p) =
        ((moderateGrid x U).map (fun r => ∑ p ∈ primeBand r.a r.b, f p)).sum := by
  let last := moderateCut U
  let width := moderateStep x
  have hl : 2 ≤ last := by dsimp [last,moderateCut]; omega
  have hcap : last ≤ 2^24 := by dsimp [last,moderateCut]; omega
  have hw : 0 < width := by dsimp [width,moderateStep]; omega
  have hw' : width ≤ 65536 := by dsimp [width,moderateStep]; omega
  have hu0 (y : ℕ) : saddleOdds y 0 = 1 := by simp [saddleOdds]
  have hlow := lowerOddsJump_sound x moderateScale moderateScale 0 2 hx
    (by simp [hu0])
  have hhigh := upperOddsJump_sound U moderateScale moderateScale 0 2 hU
    (by simp [hu0])
  have hhighCap := upperOddsJump_le U moderateScale 2 moderateScale le_rfl
  refine moderateRows_spec x U 2 last width moderateScale (thetaBlockCount 2 last)
    hx hU hw hw' ?_ (ceilNat (last-2) width) 2 _ _ le_rfl hl ?_ hlow hhigh hhighCap
  · intro a b ha hab hb hb'
    exact thetaBlockCount_eq 2 last a b (by decide) ha hab.le hb hcap hb'
  · have h := le_ceilNat_mul (last-2) width hw
    omega

end A046675

namespace A046675

open Real Finset

def tailPolynomialNat (U : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 1
  | k+1, t => t^(k+1) + (k+1)*U*tailPolynomialNat U k t

theorem saddleMomentTail_integer (k U t : ℕ) :
    saddleMomentTail k U t = (U : ℝ) * Real.exp (-(t : ℝ)/U) * (tailPolynomialNat U k t : ℝ) := by
  unfold saddleMomentTail
  congr 1
  induction k with
  | zero =>
    change (1 : ℝ) = ((1 : ℕ) : ℝ)
    norm_num
  | succ k ih =>
    change (t : ℝ)^(k+1) + ((k : ℝ)+1)*(U : ℝ)*_ =
        (tailPolynomialNat U (k+1) t : ℝ)
    rw [tailPolynomialNat]
    push_cast
    rw [ih]

private theorem exp_neg40_le : Real.exp (-40) ≤ (1 : ℝ)/2^56 := by
  rw [Real.exp_neg, show (40 : ℝ) = (40 : ℕ)*1 by norm_num, Real.exp_nat_mul]
  rw [one_div]
  apply (inv_le_inv₀ (by positivity) (by positivity)).mpr
  have h : (2718/1000 : ℝ) ≤ Real.exp 1 := by linarith [Real.exp_one_gt_d9]
  exact (by norm_num : (2 : ℝ)^56 ≤ (2718/1000 : ℝ)^40).trans
    (pow_le_pow_left₀ (by norm_num) h 40)

def moderateTailNat (U k : ℕ) : ℕ :=
  ceilNat (U * tailPolynomialNat U k (moderateCut U+1)) (2^56)

theorem moderateTailNat_sound (U k N : ℕ) (hU : 0 < U) :
    (∑ p ∈ Finset.Ico (moderateCut U+1) (N+1), saddleWeight k U p) ≤ moderateTailNat U k := by
  have hU0 : 0 < (U : ℝ) := by exact_mod_cast hU
  refine (saddleWeight_discrete_tail hU0 k (moderateCut U+1) N).trans ?_
  rw [saddleMomentTail_integer]
  have he : Real.exp (1/(U : ℝ)) * ((U : ℝ) *
      Real.exp (-((moderateCut U+1 : ℕ) : ℝ)/(U : ℝ)) *
        (tailPolynomialNat U k (moderateCut U+1) : ℝ)) =
      ((U : ℝ) * (tailPolynomialNat U k (moderateCut U+1) : ℝ))*Real.exp (-40) := by
    rw [show Real.exp (1/(U:ℝ)) * ((U:ℝ)*Real.exp (-((moderateCut U+1 : ℕ) : ℝ)/(U:ℝ)) *
          (tailPolynomialNat U k (moderateCut U+1) : ℝ)) =
        ((U:ℝ)*(tailPolynomialNat U k (moderateCut U+1) : ℝ)) *
          (Real.exp (1/(U:ℝ))*Real.exp (-((moderateCut U+1 : ℕ) : ℝ)/(U:ℝ))) by ring,
      ← Real.exp_add]
    congr 2
    unfold moderateCut
    push_cast
    field_simp
    <;> ring
  rw [he]
  refine (mul_le_mul_of_nonneg_left exp_neg40_le (by positivity)).trans ?_
  rw [← mul_div_assoc, mul_one]
  apply (div_le_iff₀ (by positivity)).mpr
  exact_mod_cast le_ceilNat_mul (U * tailPolynomialNat U k (moderateCut U+1)) (2^56) (by decide)

end A046675

namespace A046675

open Real Finset

def moderateWeightScale : ℕ := 10^9

def binVarLo (r : SaddleBin) : ℕ :=
  moderateWeightScale*moderateScale*r.lowerOdds/(moderateScale+r.lowerOdds)^2
def binVarHi (r : SaddleBin) : ℕ :=
  ceilNat (moderateWeightScale*moderateScale*r.upperOdds) ((moderateScale+r.upperOdds)^2)

def binVarianceLower (r : SaddleBin) : ℕ := r.count*r.a^2*binVarLo r
def binVarianceUpper (r : SaddleBin) : ℕ := r.count*r.b^2*binVarHi r
def binMomentUpper (k : ℕ) (r : SaddleBin) : ℕ := r.count*r.b^k*r.upperOdds

def moderateVLower (x U : ℕ) : ℕ :=
  ((moderateGrid x U).map binVarianceLower).sum / moderateWeightScale
def moderateU4Lower (x U : ℕ) : ℕ :=
  ((moderateGrid x U).map (fun r => if r.b ≤ 4*U then binVarianceLower r else 0)).sum /
    moderateWeightScale
def moderateVUpper (x U : ℕ) : ℕ :=
  ceilNat ((moderateGrid x U).map binVarianceUpper).sum moderateWeightScale + moderateTailNat U 2
def moderateMomentUpper (x U k : ℕ) : ℕ :=
  ceilNat ((moderateGrid x U).map (binMomentUpper k)).sum moderateScale + moderateTailNat U k

private theorem rationalWeight_eq (q : ℕ) :
    logisticWeight ((q : ℝ)/moderateScale) =
      (moderateScale : ℝ)*(q : ℝ)/((moderateScale : ℝ)+q)^2 := by
  unfold logisticWeight
  have hs : 0 < (moderateScale : ℝ) := by norm_num [moderateScale]
  field_simp
  <;> ring

theorem binVarLo_sound (r : SaddleBin) :
    (binVarLo r : ℝ)/moderateWeightScale ≤ logisticWeight ((r.lowerOdds:ℝ)/moderateScale) := by
  have hS : 0 < (moderateScale : ℝ) := by norm_num [moderateScale]
  have hw : 0 < (moderateWeightScale : ℝ) := by norm_num [moderateWeightScale]
  rw [rationalWeight_eq]
  apply (div_le_div_iff₀ hw (by positivity)).mpr
  unfold binVarLo
  have h := Nat.div_mul_le_self (moderateWeightScale*moderateScale*r.lowerOdds)
    ((moderateScale+r.lowerOdds)^2)
  exact_mod_cast (show _ ≤ _ from h.trans_eq (by ring))

private theorem binVarHi_sound (r : SaddleBin) :
    logisticWeight ((r.upperOdds:ℝ)/moderateScale) ≤ (binVarHi r : ℝ)/moderateWeightScale := by
  have hS : 0 < (moderateScale : ℝ) := by norm_num [moderateScale]
  have hw : 0 < (moderateWeightScale : ℝ) := by norm_num [moderateWeightScale]
  rw [rationalWeight_eq]
  apply (div_le_div_iff₀ (by positivity) hw).mpr
  unfold binVarHi
  have h := le_ceilNat_mul (moderateWeightScale*moderateScale*r.upperOdds)
    ((moderateScale+r.upperOdds)^2) (by unfold moderateScale; positivity)
  have he : moderateScale*r.upperOdds*moderateWeightScale = moderateWeightScale*moderateScale*r.upperOdds := by ring
  exact_mod_cast he.trans_le h

private theorem moderateRow_bounds {x U scaleLast : ℕ} {Y : ℝ}
    (hY : 0 < Y) (hx : 0 < x) (hxy : (x : ℝ) ≤ Y) (hyu : Y ≤ U)
    (r : SaddleBin) (hr : SaddleBinValid x U 2 scaleLast moderateScale r) :
    (binVarianceLower r : ℝ)/moderateWeightScale ≤ (∑ p ∈ primeBand r.a r.b, varianceAt Y p) ∧
      (∑ p ∈ primeBand r.a r.b, varianceAt Y p) ≤ (binVarianceUpper r : ℝ)/moderateWeightScale ∧
      (∑ p ∈ primeBand r.a r.b, saddleWeight 3 Y p) ≤ (binMomentUpper 3 r : ℝ)/moderateScale ∧
      (∑ p ∈ primeBand r.a r.b, saddleWeight 4 Y p) ≤ (binMomentUpper 4 r : ℝ)/moderateScale := by
  have hs : 0 < (moderateScale : ℝ) := by norm_num [moderateScale]
  have hx0 : 0 < (x:ℝ) := by exact_mod_cast hx
  have hl : (r.lowerOdds : ℝ)/moderateScale ≤ saddleOdds Y r.b :=
    ((div_le_iff₀ hs).mpr (by rw [mul_comm]; exact hr.lower)).trans
      (saddleOdds_scale_mono hx0 hxy r.b)
  have hu : saddleOdds Y r.a ≤ (r.upperOdds : ℝ)/moderateScale :=
    (saddleOdds_scale_mono hY hyu r.a).trans
      ((le_div_iff₀ hs).mpr (by rw [mul_comm]; exact hr.upper))
  have hcap : (r.upperOdds : ℝ)/moderateScale ≤ 1 := by
    exact (div_le_iff₀ hs).mpr (by rw [one_mul]; exact_mod_cast hr.upperCap)
  have hm := moderate_bin_moments hY r.a r.b _ _ (by positivity) hcap hl hu
  rw [← hr.count] at hm
  refine ⟨?_, ?_, ?_, ?_⟩
  · apply le_trans _ hm.1
    simpa only [binVarianceLower, Nat.cast_mul, Nat.cast_pow, mul_div_assoc] using
      mul_le_mul_of_nonneg_left (binVarLo_sound r) (by positivity : 0 ≤ (r.count : ℝ)*(r.a:ℝ)^2)
  · apply hm.2.1.trans
    simpa only [binVarianceUpper, Nat.cast_mul, Nat.cast_pow, mul_div_assoc] using
      mul_le_mul_of_nonneg_left (binVarHi_sound r) (by positivity : 0 ≤ (r.count : ℝ)*(r.b:ℝ)^2)
  · simpa only [binMomentUpper,Nat.cast_mul,Nat.cast_pow,mul_div_assoc] using hm.2.2.1
  · simpa only [binMomentUpper,Nat.cast_mul,Nat.cast_pow,mul_div_assoc] using hm.2.2.2

theorem list_map_sum_div {α : Type*} (rows : List α) (f : α → ℕ) (d : ℝ) :
    (((rows.map f).sum : ℕ) : ℝ)/d =
      (rows.map (fun r => (f r : ℝ)/d)).sum := by
  induction rows with
  | nil => simp
  | cons r rows ih => simp only [List.map_cons,List.sum_cons,Nat.cast_add,add_div,ih]

theorem list_map_sum_le {α : Type*} (rows : List α) (f g : α → ℝ)
    (h : ∀ r ∈ rows, f r ≤ g r) :
    (rows.map f).sum ≤ (rows.map g).sum := by
  induction rows with
  | nil => simp
  | cons r rows ih =>
    simp only [List.map_cons,List.sum_cons]
    exact add_le_add (h r (List.mem_cons_self ..))
      (ih (fun a ha => h a (List.mem_cons_of_mem _ ha)))

theorem moderate_prefix_moment_bounds (x U : ℕ) (hx : 0 < x) (hx' : x ≤ 32768)
    (hU : 0 < U) (hU' : U ≤ 32768) {Y : ℝ} (hxy : (x:ℝ) ≤ Y) (hyu : Y ≤ U) :
    let B := primeBand 2 (moderateCut U)
    let rows := moderateGrid x U
    (moderateVLower x U : ℝ) ≤ ∑ p ∈ B, varianceAt Y p
    ∧ (moderateU4Lower x U : ℝ) ≤ ∑ p ∈ B.filter (fun p => p ≤ 4*U), varianceAt Y p
    ∧ (∑ p ∈ B, varianceAt Y p) ≤ ((rows.map binVarianceUpper).sum : ℝ)/moderateWeightScale
    ∧ (∑ p ∈ B, saddleWeight 3 Y p) ≤ ((rows.map (binMomentUpper 3)).sum : ℝ)/moderateScale
    ∧ (∑ p ∈ B, saddleWeight 4 Y p) ≤ ((rows.map (binMomentUpper 4)).sum : ℝ)/moderateScale := by
  intro B rows
  have hY : 0 < Y := (by exact_mod_cast hx : 0 < (x:ℝ)).trans_le hxy
  have hw : 0 < (moderateWeightScale : ℝ) := by norm_num [moderateWeightScale]
  have ⟨hvalid, hsum⟩ := moderateGrid_spec x U hx hx' hU hU'
  have hrow (r : SaddleBin) (hr : r ∈ rows) :=
    moderateRow_bounds hY hx hxy hyu r (hvalid r hr)
  have hDiv (n : ℕ) : ((n/moderateWeightScale : ℕ) : ℝ) ≤ (n:ℝ)/moderateWeightScale :=
    (le_div_iff₀ hw).mpr (by exact_mod_cast Nat.div_mul_le_self n moderateWeightScale)
  refine ⟨?_,?_,?_,?_,?_⟩
  · unfold moderateVLower
    apply (hDiv _).trans
    rw [list_map_sum_div, hsum]
    exact list_map_sum_le rows _ _ fun r hr => (hrow r hr).1
  · unfold moderateU4Lower
    apply (hDiv _).trans
    rw [list_map_sum_div, Finset.sum_filter, hsum]
    refine list_map_sum_le rows _ _ ?_
    intro r hr
    by_cases hb : r.b ≤ 4*U
    · rw [if_pos hb]
      refine (hrow r hr).1.trans_eq ?_
      apply Finset.sum_congr rfl
      intro p hp
      rw [if_pos ((mem_primeBand.mp hp).2.1.trans hb)]
    · rw [if_neg hb]
      simp only [Nat.cast_zero,zero_div]
      apply sum_nonneg
      intro p _
      split
      · unfold varianceAt logisticWeight
        positivity
      · rfl
  · rw [list_map_sum_div, hsum]
    exact list_map_sum_le rows _ _ fun r hr => (hrow r hr).2.1
  · rw [list_map_sum_div, hsum]
    exact list_map_sum_le rows _ _ fun r hr => (hrow r hr).2.2.1
  · rw [list_map_sum_div, hsum]
    exact list_map_sum_le rows _ _ fun r hr => (hrow r hr).2.2.2

end A046675

namespace A046675

open Real Finset

theorem oddPrimes_eq_primeBand (N : ℕ) : oddPrimes N = primeBand 2 N := by
  ext p
  rw [oddPrimes_mem_iff,mem_primeBand]
  tauto

private theorem bandCut4_eq (U : ℕ) :
    (primeBand 2 (moderateCut U)).filter (fun p => p ≤ 4*U) = variancePrimeSet (U:ℝ) 4 := by
  ext p
  simp only [variancePrimeSet, Finset.mem_filter, mem_primeBand, Nat.mem_primesLE,
    ← Nat.cast_mul, Nat.floor_natCast]
  constructor
  · rintro ⟨⟨ha,hb,hp⟩,hpc⟩
    exact ⟨⟨hpc,hp⟩,ha⟩
  · rintro ⟨⟨hpc,hp⟩,ha⟩
    exact ⟨⟨ha, hpc.trans (by unfold moderateCut; omega), hp⟩,hpc⟩

private theorem varianceAt_le_moment2 (Y : ℝ) (p : ℕ) :
    varianceAt Y p ≤ saddleWeight 2 Y p := by
  unfold varianceAt logisticWeight saddleWeight
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply div_le_self (Real.exp_pos _).le
  nlinarith [Real.exp_pos (-(p:ℝ)/Y), sq_nonneg (Real.exp (-(p:ℝ)/Y))]

private theorem band_tail_le (k U N : ℕ) (hU : 0 < U) {Y : ℝ} (hY : 0 < Y) (hYU : Y ≤ U) :
    (∑ p ∈ primeBand (moderateCut U) N, saddleWeight k Y p) ≤ moderateTailNat U k := by
  have hsub : primeBand (moderateCut U) N ⊆ Finset.Ico (moderateCut U+1) (N+1) := by
    intro p hp
    have h := mem_primeBand.mp hp
    exact Finset.mem_Ico.mpr ⟨by omega, by omega⟩
  calc
    _ ≤ ∑ p ∈ primeBand (moderateCut U) N, saddleWeight k U p :=
      Finset.sum_le_sum fun p _ => saddleWeight_upper_of_le hY hYU k p
    _ ≤ ∑ p ∈ Finset.Ico (moderateCut U+1) (N+1), saddleWeight k U p :=
      Finset.sum_le_sum_of_subset_of_nonneg hsub (fun p _ _ =>
        saddleWeight_nonneg k (by positivity : 0 ≤ (p:ℝ)))
    _ ≤ _ := moderateTailNat_sound U k N hU

theorem rounded_grid_moment_bounds (x U N : ℕ) (hx : 0 < x) (hx' : x ≤ 32768)
    (hU : 0 < U) (hU' : U ≤ 32768) (hxU : x ≤ U) (hN : moderateCut U ≤ N)
    {Y : ℝ} (hxy : (x:ℝ) ≤ Y) (hyu : Y ≤ U) :
    let v := tiltedVariance (oddPrimes N) (saddleOdds Y) (fun p : ℕ => p)
    (moderateVLower x U : ℝ) ≤ v ∧ v ≤ moderateVUpper x U ∧
      (moderateU4Lower x U : ℝ) ≤ ∑ p ∈ variancePrimeSet U 4, varianceAt (x:ℝ) p
    ∧ (∑ p ∈ oddPrimes N, saddleWeight 3 Y p) ≤ moderateMomentUpper x U 3
    ∧ (∑ p ∈ oddPrimes N, saddleWeight 4 Y p) ≤ moderateMomentUpper x U 4 := by
  intro v
  have hY : 0 < Y := (by exact_mod_cast hx : 0 < (x:ℝ)).trans_le hxy
  have hcut : 2 ≤ moderateCut U := by unfold moderateCut; omega
  have hvAt : v = ∑ p ∈ primeBand 2 N, varianceAt Y p := by
    change tiltedVariance (oddPrimes N) (saddleOdds Y) (fun p : ℕ => (p:ℝ)) = _
    rw [tiltedVariance_saddleOdds_eq, oddPrimes_eq_primeBand]
  obtain ⟨hlo, _, hvar, hm3, hm4⟩ := moderate_prefix_moment_bounds x U hx hx' hU hU' hxy hyu
  have hu := (moderate_prefix_moment_bounds x U hx hx' hU hU' (Y := (x:ℝ)) le_rfl
    (by exact_mod_cast hxU)).2.1
  rw [bandCut4_eq] at hu
  have hnceil (n d : ℕ) (hd : 0 < d) : (n:ℝ)/d ≤ (ceilNat n d : ℝ) :=
    (div_le_iff₀ (by exact_mod_cast hd)).mpr (by exact_mod_cast le_ceilNat_mul n d hd)
  have hm_final (k : ℕ)
      (h : (∑ p ∈ primeBand 2 (moderateCut U), saddleWeight k Y p) ≤
        (((moderateGrid x U).map (binMomentUpper k)).sum:ℝ)/moderateScale) :
      (∑ p ∈ oddPrimes N, saddleWeight k Y p) ≤ moderateMomentUpper x U k := by
    rw [oddPrimes_eq_primeBand, primeBand_sum_split _ hcut hN, moderateMomentUpper,Nat.cast_add]
    exact add_le_add (h.trans (hnceil _ _ (by norm_num [moderateScale])))
      (band_tail_le k U N hU hY hyu)
  refine ⟨?_,?_,hu,hm_final 3 hm3,hm_final 4 hm4⟩
  · rw [hvAt,primeBand_sum_split _ hcut hN]
    apply hlo.trans
    simp only [le_add_iff_nonneg_right]
    exact sum_nonneg fun p _ => by unfold varianceAt logisticWeight; positivity
  · rw [hvAt, primeBand_sum_split _ hcut hN, moderateVUpper, Nat.cast_add]
    apply add_le_add (hvar.trans (hnceil _ _ (by norm_num [moderateWeightScale])))
    exact (Finset.sum_le_sum fun p _ => varianceAt_le_moment2 Y p).trans
      (band_tail_le 2 U N hU hY hyu)

end A046675

namespace A046675

open Set MeasureTheory
open scoped Interval

noncomputable def moderateCentralLoss (vLower vUpper uLower h K₃ K₄ R : ℝ) : ℝ :=
  gaussianWeight vLower h / (h * Real.sqrt vLower) + 1 / (2 * vLower) + K₄ / (8 * vLower ^ 2) +
    5 * K₃ ^ 2 * Real.sqrt vUpper / (24 * uLower ^ 3 * Real.sqrt uLower) +
    R * K₃ * Real.sqrt vUpper / (2 * uLower ^ 2 * Real.sqrt uLower)

private theorem moderate_varianceAt_mono {x Y : ℝ} (hx : 0 < x) (hxy : x ≤ Y)
    (p : ℕ) (hp : 0 < p) : varianceAt x p ≤ varianceAt Y p := by
  unfold varianceAt
  apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
  apply logisticWeight_mono (Real.exp_pos _).le _ (saddleOdds_lt_one (hx.trans_le hxy) hp).le
  apply Real.exp_le_exp.mpr
  have h := mul_le_mul_of_nonpos_left (one_div_le_one_div_of_le hx hxy)
    (neg_nonpos.mpr (Nat.cast_nonneg p : (0 : ℝ) ≤ p))
  simpa only [mul_one_div] using h

theorem saddle_moderateCentral_lower
    {x Y U vLower vUpper uLower M₃ M₄ K₃ K₄ : ℝ} (hx : 2 ≤ x) (hxy : x ≤ Y) (hYU : Y ≤ U)
    (N : ℕ) (hN : 4 * U ≤ N) (hvLower : 0 < vLower) (huLower : 0 < uLower)
    (hvMin : vLower ≤ tiltedVariance (oddPrimes N) (saddleOdds Y) (fun p : ℕ => p))
    (hvMax : tiltedVariance (oddPrimes N) (saddleOdds Y) (fun p : ℕ => p) ≤ vUpper)
    (huMin : uLower ≤ (4 / 5 : ℝ) * ∑ p ∈ variancePrimeSet U 4, varianceAt x p)
    (hM₃ : (∑ p ∈ oddPrimes N, saddleWeight 3 Y p) ≤ M₃)
    (hM₄ : (∑ p ∈ oddPrimes N, saddleWeight 4 Y p) ≤ M₄)
    (hK₃ : (3 / 2 : ℝ) * M₃ ≤ K₃) (hK₄ : 2 * M₄ ≤ K₄) (e : ℝ)
    (he : moderateCentralLoss vLower vUpper uLower (1 / (3 * U)) K₃ K₄ (U + 1) ≤ e) :
    let v := tiltedVariance (oddPrimes N) (saddleOdds Y) (fun p : ℕ => p);
    saddleA Y * gaussianMass v * (1 - e) ≤
      ∫ θ in -(1 / (3 * U))..(1 / (3 * U)), saddleIntegrand Y N (saddleA Y) (saddleB Y) θ := by
  let h : ℝ := 1 / (3 * U)
  let A := saddleA Y
  let B := saddleB Y
  let S := oddPrimes N
  let P := fun p : ℕ => (p : ℝ)
  let Q := saddleOdds Y
  let v := tiltedVariance S Q P
  have hx0 : 0 < x := by linarith
  have hY0 := hx0.trans_le hxy
  have hU0 := hY0.trans_le hYU
  have hA : 0 < A := saddleA_pos hY0
  have hB : 0 ≤ B := saddleB_nonneg Y
  have hratio : B / A ≤ U + 1 := (saddleB_div_A_le hY0).trans (by linarith)
  have hh : 0 < h := by dsimp [h]; positivity
  have hhcut : h ≤ Real.pi / 2 := by
    apply (div_le_iff₀ (show 0 < 3 * U by positivity)).mpr
    have hU₂ : (2 : ℝ) ≤ U := hx.trans (hxy.trans hYU)
    nlinarith [mul_le_mul Real.pi_gt_three.le hU₂ (by norm_num) Real.pi_pos.le]
  have hp (p : ℕ) (hp : p ∈ S) : 0 < P p :=
    Nat.cast_pos.mpr (oddPrimes_mem_iff.mp hp).2.1.pos
  have hq (p : ℕ) (_ : p ∈ S) : 0 ≤ Q p := saddleOdds_nonneg Y p
  have hq' (p : ℕ) (hp : p ∈ S) : Q p < 1 :=
    saddleOdds_lt_one hY0 (oddPrimes_mem_iff.mp hp).2.1.pos
  have hcont : Continuous (saddleLog Y N) :=
    (contDiff_centeredTiltedLog S Q P _ hq hq').continuous
  have hMnonneg (k : ℕ) : 0 ≤ ∑ p ∈ S, saddleWeight k Y p :=
    Finset.sum_nonneg fun p _ => saddleWeight_nonneg k (Nat.cast_nonneg p)
  have hK₃pos : 0 ≤ K₃ :=
    (mul_nonneg (by norm_num : (0 : ℝ) ≤ 3 / 2) ((hMnonneg 3).trans hM₃)).trans hK₃
  have hK₄pos : 0 ≤ K₄ :=
    (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) ((hMnonneg 4).trans hM₄)).trans hK₄
  have ht : 1 / U ≤ 1 / Y := one_div_le_one_div_of_le hY0 hYU
  have hew (k p : ℕ) : P p ^ k * Real.exp (-(1 / Y) * P p) = saddleWeight k Y p := by
    simp only [saddleWeight, P]
    congr 2
    ring
  have hQ : (fun p => Real.exp (-(1 / Y) * P p)) = Q := by
    funext p
    unfold Q saddleOdds P
    congr 1
    ring
  have htaylor (θ : ℝ) (hθ : θ ∈ Icc (-h) h) :
      -v * θ ^ 2 / 2 - K₄ * θ ^ 4 / 24 ≤ (saddleLog Y N θ).re ∧
      |(saddleLog Y N θ).im| ≤ K₃ * |θ| ^ 3 / 6 := by
    have H := centeredTiltedLog_saddle_taylor_bounds S P (1 / Y) U M₃ M₄ hp hU0 ht
      (by simp_rw [hew]; exact hM₃) (by simp_rw [hew]; exact hM₄) θ (abs_le.mpr hθ)
    change |(centeredTiltedLog S _ P (tiltedMean S _ P) θ).re +
      tiltedVariance S _ P * θ ^ 2 / 2| ≤ _ ∧ _ at H
    simp only [hQ] at H
    have H₁ := (abs_le.mp H.1).1
    change -(2 * M₄ * θ ^ 4 / 24) ≤ (saddleLog Y N θ).re + v * θ ^ 2 / 2 at H₁
    have hfour := mul_le_mul_of_nonneg_right hK₄ (by positivity : 0 ≤ θ ^ 4 / 24)
    exact ⟨by linarith only [H₁, hfour],
      H.2.trans (by nlinarith only
        [mul_le_mul_of_nonneg_right hK₃ (by positivity : 0 ≤ |θ| ^ 3 / 6)])⟩
  have huY : uLower ≤ (4 / 5 : ℝ) * tiltedVariance (variancePrimeSet U 4) Q P := by
    rw [tiltedVariance_saddleOdds_eq]
    refine huMin.trans (mul_le_mul_of_nonneg_left (Finset.sum_le_sum ?_) (by norm_num))
    intro p hp
    have htwo := (Finset.mem_filter.mp hp).2
    exact moderate_varianceAt_mono hx0 hxy p (by omega)
  have hdamp (θ : ℝ) (hθ : θ ∈ Icc (-h) h) :
      Real.exp (saddleLog Y N θ).re ≤ gaussianWeight uLower θ := by
    refine exp_re_centeredTiltedLog_le_gaussianWeight S (variancePrimeSet U 4) Q P _ θ _
      (variancePrimeSet_subset hU0 4 N (by exact_mod_cast hN)) hq hq' ?_ huY
    intro p hp'
    have hmem := (Nat.mem_primesLE.mp (Finset.mem_filter.mp hp').1).1
    have hpu : (p : ℝ) ≤ 4 * U := (Nat.le_floor_iff (by positivity : 0 ≤ (4 : ℝ) * U)).mp hmem
    rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2), abs_mul]
    rw [abs_of_nonneg (by dsimp [P]; positivity : 0 ≤ P p)]
    calc
      _ ≤ 4 * U * h / 2 := div_le_div_of_nonneg_right
        (mul_le_mul hpu (abs_le.mpr hθ) (abs_nonneg θ) (by positivity)) (by norm_num)
      _ = _ := by
        dsimp [h]
        field_simp
        norm_num
  have H := central_integral_comparison_uniform A B v vLower vUpper uLower h K₃ K₄ (U + 1)
    (fun θ => (saddleLog Y N θ).re) (fun θ => (saddleLog Y N θ).im)
    hA hB hvLower huLower hvMin hvMax hratio hh hhcut hK₃pos hK₄pos
    (Complex.continuous_re.comp hcont).continuousOn (Complex.continuous_im.comp hcont).continuousOn
    (fun θ hθ => (htaylor θ hθ).1) (fun θ hθ => (htaylor θ hθ).2) hdamp
  change A * gaussianMass v * (1 - e) ≤ ∫ θ in -h..h, saddleIntegrand Y N A B θ
  refine le_trans ?_ H
  apply mul_le_mul_of_nonneg_left _ (by unfold gaussianMass; positivity)
  dsimp only [moderateCentralLoss] at he
  linarith only [he]

private theorem moderate_integrand_abs_le_B
    (A B s θ ψ : ℝ) (hA : 0 ≤ A) (hAB : A ≤ B) :
    |A * Real.exp s * Real.cos θ * Real.cos ψ +
      B * Real.exp s * Real.sin θ * Real.sin ψ| ≤ B * Real.exp s := by
  have hB := hA.trans hAB
  have hc := sq_nonneg (|Real.cos θ| - |Real.cos ψ|)
  have hs := sq_nonneg (|Real.sin θ| - |Real.sin ψ|)
  have hunit : |Real.cos θ| * |Real.cos ψ| + |Real.sin θ| * |Real.sin ψ| ≤ 1 := by
    nlinarith only [hc, hs, sq_abs (Real.cos θ), sq_abs (Real.cos ψ), sq_abs (Real.sin θ),
      sq_abs (Real.sin ψ), Real.sin_sq_add_cos_sq θ, Real.sin_sq_add_cos_sq ψ]
  calc
    _ ≤ |A * Real.exp s * Real.cos θ * Real.cos ψ| +
        |B * Real.exp s * Real.sin θ * Real.sin ψ| := abs_add_le _ _
    _ = A * Real.exp s * |Real.cos θ| * |Real.cos ψ| +
        B * Real.exp s * |Real.sin θ| * |Real.sin ψ| := by
      simp only [abs_mul, abs_of_nonneg hA, abs_of_nonneg hB, abs_of_pos (Real.exp_pos _)]
    _ ≤ B * Real.exp s * (|Real.cos θ| * |Real.cos ψ| + |Real.sin θ| * |Real.sin ψ|) := by
      have h := mul_le_mul_of_nonneg_right hAB
        (show 0 ≤ Real.exp s * |Real.cos θ| * |Real.cos ψ| by positivity)
      linarith only [h]
    _ ≤ _ := by simpa only [mul_one] using mul_le_mul_of_nonneg_left hunit (by positivity)

theorem saddle_moderateOuter_lower
    {Y U v V H E : ℝ} (hY : 0 < Y) (hYU : Y ≤ U) (hv : 0 < v) (hV : v ≤ V)
    (N : ℕ) (hH : 0 ≤ H) (hHπ : H ≤ Real.pi)
    (hfar : ∀ θ : ℝ, H ≤ |θ| → |θ| ≤ Real.pi →
      Real.exp (saddleLog Y N θ).re ≤ Real.exp (-E)) :
    -(saddleA Y * gaussianMass v) * (4 * Real.sqrt V * (U + 2) * Real.exp (-E)) ≤
      (∫ θ in -Real.pi..(-H), saddleIntegrand Y N (saddleA Y) (saddleB Y) θ) +
        (∫ θ in H..Real.pi, saddleIntegrand Y N (saddleA Y) (saddleB Y) θ) := by
  let A := saddleA Y
  let B := saddleB Y
  let M := B * Real.exp (-E)
  have hA : 0 < A := saddleA_pos hY
  have hB : 0 ≤ B := saddleB_nonneg Y
  have hAB : A ≤ B := by dsimp [A,B,saddleA,saddleB]; linarith [Real.exp_pos (-2/Y)]
  have hU : 0 < U := hY.trans_le hYU
  have hratio : B ≤ A * (U + 2) := by
    have h := (div_le_iff₀ hA).mp ((saddleB_div_A_le hY).trans
      (by linarith : Y + 1 ≤ U + 2))
    simpa only [mul_comm A] using h
  have hM : 0 ≤ M := by dsimp [M]; positivity
  have hpoint (θ : ℝ) (hlo : H ≤ |θ|) (hhi : |θ| ≤ Real.pi) :
      |saddleIntegrand Y N A B θ| ≤ M := by
    unfold saddleIntegrand
    exact (moderate_integrand_abs_le_B A B _ θ _ hA.le hAB).trans
      (mul_le_mul_of_nonneg_left (hfar θ hlo hhi) hB)
  have hann := saddle_annulus_integrals_lower hY N A B hH hHπ hM hpoint
  have hmass : 2 ≤ gaussianMass v * Real.sqrt V := by
    have hV0 := hv.le.trans hV
    have hn : 0 ≤ 2 * Real.pi / v := by positivity
    unfold gaussianMass
    rw [← Real.sqrt_mul hn]
    apply (Real.le_sqrt (by norm_num : (0 : ℝ) ≤ 2) (by positivity)).mpr
    have hm := mul_le_mul_of_nonneg_left hV hn
    have he : 2 * Real.pi / v * v = 2 * Real.pi := by field_simp
    rw [he] at hm
    linarith [Real.pi_gt_three]
  have hcost : 2 * (Real.pi - H) * M ≤
      (A * gaussianMass v) * (4 * Real.sqrt V * (U + 2) * Real.exp (-E)) := by
    calc
      _ ≤ 8 * M := mul_le_mul_of_nonneg_right (by linarith [Real.pi_lt_d2]) hM
      _ ≤ 8 * (A * (U + 2) * Real.exp (-E)) := mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right hratio (Real.exp_pos _).le) (by norm_num)
      _ = 2 * (4 * A * (U + 2) * Real.exp (-E)) := by ring
      _ ≤ (gaussianMass v * Real.sqrt V) * (4 * A * (U + 2) * Real.exp (-E)) :=
        mul_le_mul_of_nonneg_right hmass (by positivity)
      _ = _ := by ring
  exact (by linarith only [hcost] : _ ≤ -2 * (Real.pi - H) * M).trans hann

theorem saddle_annulus_losses_combine
    {Y : ℝ} (hY : 0 < Y) (N : ℕ) (A B K : ℝ) (m : ℕ) (endpoint loss : ℕ → ℝ)
    (hbound : ∀ i < m, -K * (loss i) ≤
      (∫ θ in -(endpoint (i + 1))..(-(endpoint i)), saddleIntegrand Y N A B θ) +
        (∫ θ in (endpoint i)..(endpoint (i + 1)), saddleIntegrand Y N A B θ)) :
    -K * (∑ i ∈ Finset.range m, loss i) ≤
      (∫ θ in -(endpoint m)..(-(endpoint 0)), saddleIntegrand Y N A B θ) +
        (∫ θ in (endpoint 0)..(endpoint m), saddleIntegrand Y N A B θ) := by
  have hcont := saddleIntegrand_continuous hY N A B
  have hsplit (a b c : ℝ) :
      (∫ θ in a..b, saddleIntegrand Y N A B θ) +
      (∫ θ in b..c, saddleIntegrand Y N A B θ) = ∫ θ in a..c, saddleIntegrand Y N A B θ :=
    intervalIntegral.integral_add_adjacent_intervals
      (hcont.intervalIntegrable _ _) (hcont.intervalIntegrable _ _)
  induction m with
  | zero => simp
  | succ m ih =>
    have hp := ih (fun i hi => hbound i (hi.trans (Nat.lt_succ_self m)))
    have hl := hbound m (Nat.lt_succ_self m)
    rw [Finset.sum_range_succ]
    linarith only [hp, hl, hsplit (-(endpoint (m + 1))) (-(endpoint m)) (-(endpoint 0)),
      hsplit (endpoint 0) (endpoint m) (endpoint (m + 1))]

theorem saddle_moderateBlock_nonneg
    {x Y U vLower vUpper uLower M₃ M₄ K₃ K₄ H E : ℝ} (hx : 2 ≤ x) (hxy : x ≤ Y) (hYU : Y ≤ U)
    (N : ℕ) (hN : 4 * U ≤ N) (hvLower : 0 < vLower) (huLower : 0 < uLower)
    (hvMin : vLower ≤ tiltedVariance (oddPrimes N) (saddleOdds Y) (fun p : ℕ => p))
    (hvMax : tiltedVariance (oddPrimes N) (saddleOdds Y) (fun p : ℕ => p) ≤ vUpper)
    (huMin : uLower ≤ (4 / 5 : ℝ) * ∑ p ∈ variancePrimeSet U 4, varianceAt x p)
    (hM₃ : (∑ p ∈ oddPrimes N, saddleWeight 3 Y p) ≤ M₃)
    (hM₄ : (∑ p ∈ oddPrimes N, saddleWeight 4 Y p) ≤ M₄)
    (hK₃ : (3 / 2 : ℝ) * M₃ ≤ K₃) (hK₄ : 2 * M₄ ≤ K₄)
    (hH : 1 / (3 * U) ≤ H) (hHπ : H ≤ Real.pi)
    (hfar : ∀ θ : ℝ, H ≤ |θ| → |θ| ≤ Real.pi →
      Real.exp (saddleLog Y N θ).re ≤ Real.exp (-E))
    (ec em eo : ℚ) (hbudget : ec + em + eo < 1)
    (hcentral : moderateCentralLoss vLower vUpper uLower (1 / (3 * U)) K₃ K₄ (U + 1) ≤ ec)
    (hmid :
      -(saddleA Y * gaussianMass
        (tiltedVariance (oddPrimes N) (saddleOdds Y) (fun p : ℕ => p))) * (em : ℝ) ≤
        (∫ θ in -H..(-(1 / (3 * U))), saddleIntegrand Y N (saddleA Y) (saddleB Y) θ) +
          (∫ θ in (1 / (3 * U))..H, saddleIntegrand Y N (saddleA Y) (saddleB Y) θ))
    (houter : 4 * Real.sqrt vUpper * (U + 2) * Real.exp (-E) ≤ eo) :
    0 ≤ ∫ θ in -Real.pi..Real.pi, saddleIntegrand Y N (saddleA Y) (saddleB Y) θ := by
  let h : ℝ := 1 / (3 * U)
  let v := tiltedVariance (oddPrimes N) (saddleOdds Y) (fun p : ℕ => (p : ℝ))
  let A := saddleA Y
  let B := saddleB Y
  let K := A * gaussianMass v
  let G := saddleIntegrand Y N A B
  have hY : 0 < Y := by linarith
  have hU := hY.trans_le hYU
  have hA : 0 < A := saddleA_pos hY
  have hK : 0 ≤ K := by dsimp only [K]; unfold gaussianMass; positivity
  have hC := saddle_moderateCentral_lower hx hxy hYU N hN hvLower huLower hvMin hvMax huMin
    hM₃ hM₄ hK₃ hK₄ (ec : ℝ) hcentral
  change K * (1 - (ec : ℝ)) ≤ ∫ θ in -h..h, G θ at hC
  change -K * (em : ℝ) ≤ (∫ θ in -H..(-h), G θ) + ∫ θ in h..H, G θ at hmid
  have hO := saddle_moderateOuter_lower hY hYU (hvLower.trans_le hvMin) hvMax N
    ((by positivity : 0 ≤ 1 / (3 * U)).trans hH) hHπ hfar
  have hO' : -K * (eo : ℝ) ≤ (∫ θ in -Real.pi..(-H), G θ) + ∫ θ in H..Real.pi, G θ := by
    refine le_trans ?_ hO
    change -K * (eo : ℝ) ≤ -K * (4 * Real.sqrt vUpper * (U + 2) * Real.exp (-E))
    exact mul_le_mul_of_nonpos_left houter (neg_nonpos.mpr hK)
  have hcont := saddleIntegrand_continuous hY N A B
  have hsplit (a b c : ℝ) :
      (∫ θ in a..b, G θ) + (∫ θ in b..c, G θ) = ∫ θ in a..c, G θ :=
    intervalIntegral.integral_add_adjacent_intervals
      (hcont.intervalIntegrable _ _) (hcont.intervalIntegrable _ _)
  have hbudgetR : (ec : ℝ) + (em : ℝ) + (eo : ℝ) < 1 := by exact_mod_cast hbudget
  have hkBudget := mul_nonneg hK (by linarith : 0 ≤ 1 - ((ec : ℝ) + em + eo))
  change 0 ≤ ∫ θ in -Real.pi..Real.pi, G θ
  linarith only [hC, hmid, hO', hkBudget, hsplit (-Real.pi) (-H) (-h),
    hsplit (-Real.pi) (-h) h, hsplit (-Real.pi) h H, hsplit (-Real.pi) H Real.pi]

end A046675

namespace A046675

open Real

def rationalExpUpper (z : ℚ) : ℚ :=
  ((1+min z 256/512)^512)⁻¹

theorem exp_neg_le_rationalExpUpper (z : ℚ) (hz : 0 ≤ z) :
    Real.exp (-(z : ℝ)) ≤ (rationalExpUpper z : ℝ) := by
  let c : ℝ := min (z : ℝ) 256
  have hc : 0 ≤ c := le_min (by exact_mod_cast hz) (by norm_num)
  have hle : c ≤ (z:ℝ) := min_le_left _ _
  refine (Real.exp_le_exp.mpr (neg_le_neg hle)).trans ?_
  have he : Real.exp c = Real.exp (c/512)^512 := by
    rw [← Real.exp_nat_mul]
    congr 1
    ring
  have hb : 1+c/512 ≤ Real.exp (c/512) := by linarith [Real.add_one_le_exp (c/512)]
  have h := pow_le_pow_left₀ (by positivity : 0 ≤ 1+c/512) hb 512
  have hpow : (1+c/512)^512 ≤ Real.exp c := h.trans_eq he.symm
  rw [Real.exp_neg]
  have H := (inv_le_inv₀ (Real.exp_pos c) (by positivity : 0 < (1+c/512)^512)).mpr hpow
  unfold rationalExpUpper
  push_cast
  exact H

def rationalCentralError (U vLo _vHi u k₃ k₄ sLo sHi sU : ℕ) : ℚ :=
  (rationalExpUpper ((vLo:ℚ)/(18*(U:ℚ)^2)) * (3*(U:ℚ))/(sLo:ℚ)) +
  1/(2*(vLo:ℚ)) +
  (k₄:ℚ)/(8*(vLo:ℚ)^2) +
  5*(k₃:ℚ)^2*(sHi:ℚ)/(24*(u:ℚ)^3*(sU:ℚ)) +
  ((U:ℚ)+1)*(k₃:ℚ)*(sHi:ℚ)/(2*(u:ℚ)^2*(sU:ℚ))

theorem moderateCentralLoss_rationalBound (U vLo vHi u k₃ k₄ sLo sHi sU : ℕ)
    (hU : 0 < U) (hsLo : 0 < sLo) (hsU : 0 < sU)
    (hlo : sLo^2 ≤ vLo) (hhi : vHi ≤ sHi^2) (hu : sU^2 ≤ u)
    (e : ℚ) (he : rationalCentralError U vLo vHi u k₃ k₄ sLo sHi sU ≤ e) :
    moderateCentralLoss vLo vHi u (1/(3*(U:ℝ))) k₃ k₄ ((U:ℝ)+1) ≤ (e:ℝ) := by
  have hUr : 0 < (U:ℝ) := by exact_mod_cast hU
  have hsLor : 0 < (sLo:ℝ) := by exact_mod_cast hsLo
  have hsUr : 0 < (sU:ℝ) := by exact_mod_cast hsU
  have hu0 : 0 < (u:ℝ) := by exact_mod_cast (pow_pos hsU 2).trans_le hu
  have hLo : (sLo : ℝ) ≤ Real.sqrt vLo :=
    (Real.le_sqrt (by positivity) (by positivity)).mpr (by exact_mod_cast hlo)
  have hHi : Real.sqrt vHi ≤ (sHi : ℝ) :=
    (Real.sqrt_le_iff).mpr ⟨by positivity, by exact_mod_cast hhi⟩
  have hU' : (sU : ℝ) ≤ Real.sqrt u :=
    (Real.le_sqrt (by positivity) (by positivity)).mpr (by exact_mod_cast hu)
  have hExp := exp_neg_le_rationalExpUpper ((vLo:ℚ)/(18*(U:ℚ)^2)) (by positivity)
  have hG : gaussianWeight vLo (1/(3*(U:ℝ))) ≤
      (rationalExpUpper ((vLo:ℚ)/(18*(U:ℚ)^2)) : ℝ) := by
    convert hExp using 1
    push_cast
    unfold gaussianWeight
    congr 1
    field_simp
    <;> ring
  have hExpPos : 0 ≤ (rationalExpUpper ((vLo:ℚ)/(18*(U:ℚ)^2)) : ℝ) :=
    (show 0 ≤ gaussianWeight vLo (1/(3*(U:ℝ))) by unfold gaussianWeight; positivity).trans hG
  have heR : (rationalCentralError U vLo vHi u k₃ k₄ sLo sHi sU : ℝ) ≤ (e:ℝ) := by exact_mod_cast he
  refine le_trans ?_ heR
  unfold moderateCentralLoss rationalCentralError
  push_cast
  apply add_le_add
  · apply add_le_add
    · apply add_le_add
      · apply add_le_add _ le_rfl
        calc
          _ ≤ (rationalExpUpper ((vLo:ℚ)/(18*(U:ℚ)^2)) : ℝ) /
                (1/(3*(U:ℝ))*(sLo:ℝ)) := by gcongr
          _ = _ := by field_simp <;> ring
      · rfl
    · gcongr <;> positivity
  · gcongr <;> positivity

def rationalMidError (x U sHi d : ℕ) (a b : ℚ) : ℚ :=
  ((sHi:ℚ)*(b-a)/x)*(1+((U:ℚ)+1)*b/x) *
    rationalExpUpper ((d:ℚ)*(a/x)^2/2)

theorem moderateMidError_rationalBound (x U vHi sHi d : ℕ) (hx : 0 < x)
    (hv : vHi ≤ sHi^2) (a b e : ℚ) (ha : 0 ≤ a) (hab : a ≤ b)
    (he : rationalMidError x U sHi d a b ≤ e) :
    Real.sqrt vHi * ((b-a : ℚ):ℝ)/(x:ℝ) * (1+((U:ℝ)+1)*(b:ℝ)/(x:ℝ)) *
      Real.exp (-(d:ℝ)*((a:ℝ)/(x:ℝ))^2/2) ≤ (e:ℝ) := by
  have hx0 : 0 < (x:ℝ) := by exact_mod_cast hx
  have hsq : Real.sqrt vHi ≤ (sHi:ℝ) :=
    (Real.sqrt_le_iff).mpr ⟨by positivity,by exact_mod_cast hv⟩
  have hag : 0 ≤ (a:ℝ) := by exact_mod_cast ha
  have hbg : 0 ≤ (b:ℝ) := by exact_mod_cast ha.trans hab
  have habg : (a:ℝ) ≤ b := by exact_mod_cast hab
  have heR : (rationalMidError x U sHi d a b : ℝ) ≤ (e:ℝ) := by exact_mod_cast he
  refine le_trans ?_ heR
  unfold rationalMidError
  push_cast
  have hExp := exp_neg_le_rationalExpUpper ((d:ℚ)*(a/x)^2/2) (by positivity)
  have hExp' : Real.exp (-(d:ℝ)*((a:ℝ)/(x:ℝ))^2/2) ≤
      (rationalExpUpper ((d:ℚ)*(a/x)^2/2):ℝ) := by
    convert hExp using 1
    push_cast
    congr 1
    ring
  gcongr

def rationalFarError (U sHi : ℕ) (E : ℚ) : ℚ :=
  4*(sHi:ℚ)*((U:ℚ)+2)*rationalExpUpper E

theorem moderateFarError_rationalBound (U vHi sHi : ℕ) (hv : vHi ≤ sHi^2)
    (E e : ℚ) (hE : 0 ≤ E) (he : rationalFarError U sHi E ≤ e) :
    4*Real.sqrt vHi*((U:ℝ)+2)*Real.exp (-(E:ℝ)) ≤ (e:ℝ) := by
  have hsq : Real.sqrt vHi ≤ (sHi:ℝ) :=
    (Real.sqrt_le_iff).mpr ⟨by positivity,by exact_mod_cast hv⟩
  have hExp := exp_neg_le_rationalExpUpper E hE
  have heR : (rationalFarError U sHi E : ℝ) ≤ (e:ℝ) := by exact_mod_cast he
  refine le_trans ?_ heR
  unfold rationalFarError
  push_cast
  gcongr

end A046675

namespace A046675

open Real

def OuterGridEvidence (j : ℕ) (E : ℚ) : Prop :=
  ∀ Y : ℝ, (j:ℝ) ≤ Y → ∀ N : ℕ, 4*(j:ℝ) ≤ N →
    ∀ θ : ℝ, Real.pi/(2*(j:ℝ)) ≤ |θ| → |θ| ≤ Real.pi →
      Real.exp (saddleLog Y N θ).re ≤ Real.exp (-(E:ℝ))

theorem moderateBlock_from_numbers
    (x U j : ℕ) (vLo vHi u4 uLo m₃ m₄ K₃ K₄ sLo sHi sU : ℕ)
    (hx : 950 ≤ x) (hxU : x ≤ U) (hU : U ≤ 32768)
    (hratio : 40*U ≤ 45*x) (hj : 0 < j) (hjx : j ≤ x) (hxj : x ≤ 2*j)
    (hmom : moderateVLower x U = vLo ∧ moderateVUpper x U = vHi ∧
      moderateU4Lower x U = u4 ∧ moderateMomentUpper x U 3 = m₃ ∧
      moderateMomentUpper x U 4 = m₄)
    (huRatio : 5*uLo ≤ 4*u4) (hk₃ : 3*m₃ ≤ 2*K₃) (hk₄ : 2*m₄ ≤ K₄)
    (hsLo : 0 < sLo) (hsU : 0 < sU) (hlo : sLo^2 ≤ vLo) (hhi : vHi ≤ sHi^2)
    (hu : sU^2 ≤ uLo) (E ec em eo : ℚ) (hE : 0 ≤ E)
    (hbudget : ec+em+eo < 1)
    (hcenter : rationalCentralError U vLo vHi uLo K₃ K₄ sLo sHi sU ≤ ec)
    (houter : rationalFarError U sHi E ≤ eo)
    (hgrid : OuterGridEvidence j E)
    {Y : ℝ} (hxy : (x:ℝ) ≤ Y) (hYU : Y ≤ U) (N : ℕ) (hN : 45*Y ≤ N)
    (hmid :
      -(saddleA Y * gaussianMass
        (tiltedVariance (oddPrimes N) (saddleOdds Y) (fun p : ℕ => p))) * (em : ℝ) ≤
        (∫ θ in -(22/(7*(x:ℝ)))..(-(1/(3*(U:ℝ)))), saddleIntegrand Y N (saddleA Y) (saddleB Y) θ) +
          (∫ θ in (1/(3*(U:ℝ)))..(22/(7*(x:ℝ))), saddleIntegrand Y N (saddleA Y) (saddleB Y) θ)) :
    0 ≤ ∫ θ in -Real.pi..Real.pi, saddleIntegrand Y N (saddleA Y) (saddleB Y) θ := by
  have hx0 : 0 < x := by omega
  have hU0 : 0 < U := by omega
  have hxr : 0 < (x:ℝ) := by exact_mod_cast hx0
  have hUr : 0 < (U:ℝ) := by exact_mod_cast hU0
  have hjr : 0 < (j:ℝ) := by exact_mod_cast hj
  have hx2 : (2:ℝ) ≤ x := by exact_mod_cast (by omega : 2 ≤ x)
  have hxuR : (x:ℝ) ≤ U := by exact_mod_cast hxU
  have hX950 : (950:ℝ) ≤ x := by exact_mod_cast hx
  have hRatioR : (40:ℝ)*(U:ℝ) ≤ 45*(x:ℝ) := by exact_mod_cast hratio
  have hNcutR : (40:ℝ)*(U:ℝ) ≤ N := hRatioR.trans
    ((mul_le_mul_of_nonneg_left hxy (by norm_num)).trans hN)
  have hNcut : moderateCut U ≤ N := by
    unfold moderateCut
    exact_mod_cast hNcutR
  have hN4 : (4:ℝ)*(U:ℝ) ≤ N := by linarith
  have H := rounded_grid_moment_bounds x U N hx0 (hxU.trans hU) hU0 hU hxU hNcut hxy hYU
  rcases hmom with ⟨hm1,hm2,hm3,hm4,hm5⟩
  simp only [hm1,hm2,hm3,hm4,hm5] at H
  rcases H with ⟨hvL,hvU,hu₄,hM₃,hM₄⟩
  have hvLpos : 0 < (vLo:ℝ) := by exact_mod_cast (pow_pos hsLo 2).trans_le hlo
  have huLpos : 0 < (uLo:ℝ) := by exact_mod_cast (pow_pos hsU 2).trans_le hu
  have huLower : (uLo:ℝ) ≤ (4/5 : ℝ) * ∑ p ∈ variancePrimeSet (U:ℝ) 4, varianceAt (x:ℝ) p := by
    have huR : (5:ℝ)*(uLo:ℝ) ≤ 4*(u4:ℝ) := by exact_mod_cast huRatio
    linarith only [hu₄,huR]
  have hK₃ : (3/2 : ℝ)*(m₃:ℝ) ≤ K₃ := by
    have hh : (3:ℝ)*(m₃:ℝ) ≤ 2*(K₃:ℝ) := by exact_mod_cast hk₃
    linarith only [hh]
  have hK₄ : (2:ℝ)*(m₄:ℝ) ≤ K₄ := by exact_mod_cast hk₄
  let H := (22:ℝ)/(7*(x:ℝ))
  have hh : 1/(3*(U:ℝ)) ≤ H := by
    dsimp [H]
    apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
    linarith
  have hHπ : H ≤ Real.pi := by
    dsimp [H]
    apply (div_le_iff₀ (by positivity)).mpr
    have ht := mul_le_mul_of_nonneg_right Real.pi_gt_three.le
      (by positivity : 0 ≤ (7:ℝ)*(x:ℝ))
    nlinarith only [hX950,ht]
  have hjxR : (j:ℝ) ≤ x := by exact_mod_cast hjx
  have hxjR : (x:ℝ) ≤ 2*(j:ℝ) := by exact_mod_cast hxj
  have hNgrid : (4:ℝ)*(j:ℝ) ≤ N := by linarith
  have hHj : Real.pi/(2*(j:ℝ)) ≤ H := by
    have hπ : Real.pi ≤ 22/7 := by linarith [Real.pi_lt_d20]
    dsimp [H]
    calc
      _ ≤ (22/7)/(2*(j:ℝ)) := div_le_div_of_nonneg_right hπ (by positivity)
      _ ≤ _ := by
        rw [div_div]
        exact div_le_div_of_nonneg_left (by norm_num) (by positivity) (by linarith)
  have hfar (θ : ℝ) (hθ : H ≤ |θ|) (hθ' : |θ| ≤ Real.pi) :=
    hgrid Y (hjxR.trans hxy) N hNgrid θ (hHj.trans hθ) hθ'
  exact saddle_moderateBlock_nonneg hx2 hxy hYU N hN4 hvLpos huLpos hvL hvU huLower
    hM₃ hM₄ hK₃ hK₄ hh hHπ hfar ec em eo hbudget
    (moderateCentralLoss_rationalBound U vLo vHi uLo K₃ K₄ sLo sHi sU hU0 hsLo hsU
      hlo hhi hu ec hcenter) hmid (moderateFarError_rationalBound U vHi sHi hhi E eo hE houter)

end A046675

namespace A046675

open MeasureTheory
open scoped Interval

noncomputable def moderateArcPrimes (N : ℕ) (x b : ℝ) : Finset ℕ :=
  (oddPrimes N).filter fun p => (p : ℝ) * b ≤ 3 * x

noncomputable def moderateArcVariance (N : ℕ) (x b : ℝ) (w : ℕ → ℝ) : ℝ :=
  ∑ p ∈ moderateArcPrimes N x b, w p * (p : ℝ) ^ 2 * (1 - ((p : ℝ) * b / (2 * x)) ^ 2 / 6) ^ 2

private theorem sine_sq_ge_at_moderate_endpoint {z r : ℝ}
    (hz : |z| ≤ r) (hr : r ≤ 3 / 2) :
    z ^ 2 * (1 - r ^ 2 / 6) ^ 2 ≤ Real.sin z ^ 2 := by
  have hz0 := abs_nonneg z
  have hr0 := hz0.trans hz
  have hc : 0 ≤ 1 - r ^ 2 / 6 := by
    linarith [pow_le_pow_left₀ hr0 hr 2]
  have hcoeff : 1 - r ^ 2 / 6 ≤ 1 - |z| ^ 2 / 6 := by
    linarith [pow_le_pow_left₀ hz0 hz 2]
  have hsin : |z| * (1 - r ^ 2 / 6) ≤ |Real.sin z| := by
    rw [Real.abs_sin_eq_sin_abs_of_abs_le_pi (hz.trans (hr.trans (by linarith [Real.pi_gt_three])))]
    calc
      _ ≤ |z| * (1 - |z| ^ 2 / 6) := mul_le_mul_of_nonneg_left hcoeff hz0
      _ = _ := by ring
      _ ≤ Real.sin |z| := Real.sin_ge_sub_cube hz0
  have hsq := pow_le_pow_left₀ (mul_nonneg hz0 hc) hsin 2
  simpa only [mul_pow, sq_abs] using hsq

private theorem moderate_odds_mono {x Y : ℝ} (hx : 0 < x) (hxy : x ≤ Y) (p : ℕ) :
    saddleOdds x p ≤ saddleOdds Y p := by
  unfold saddleOdds
  apply Real.exp_le_exp.mpr
  have h := mul_le_mul_of_nonpos_left (one_div_le_one_div_of_le hx hxy)
    (neg_nonpos.mpr (Nat.cast_nonneg p))
  simpa only [mul_one_div] using h

theorem saddleLog_damp_moderateArc {x Y b d : ℝ} (hx : 0 < x) (hxy : x ≤ Y)
    (N : ℕ) (w : ℕ → ℝ)
    (hw : ∀ p ∈ moderateArcPrimes N x b, w p ≤ logisticWeight (saddleOdds x p))
    (hd : d ≤ moderateArcVariance N x b w) {θ : ℝ} (hθ : |θ| ≤ b / x) :
    Real.exp (saddleLog Y N θ).re ≤ Real.exp (-(d * θ ^ 2 / 2)) := by
  have hY : 0 < Y := hx.trans_le hxy
  let wY (p : ℕ) := logisticWeight (saddleOdds Y p)
  have hnonneg (p : ℕ) : 0 ≤ wY p := by
    have := saddleOdds_nonneg Y p
    dsimp [wY, logisticWeight]
    positivity
  have hsub : moderateArcPrimes N x b ⊆ oddPrimes N := Finset.filter_subset _ _
  have hweight (p : ℕ) (hp : p ∈ moderateArcPrimes N x b) : w p ≤ wY p := by
    have hp0 : 0 < p := by have := (oddPrimes_mem_iff.mp (hsub hp)).2.2; omega
    exact (hw p hp).trans (logisticWeight_mono (saddleOdds_nonneg x p)
      (moderate_odds_mono hx hxy p) (saddleOdds_lt_one hY hp0).le)
  have hpref :
      d ≤ moderateArcVariance N x b wY := hd.trans (by
    unfold moderateArcVariance
    exact Finset.sum_le_sum fun p hp =>
      mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (hweight p hp) (sq_nonneg _)) (sq_nonneg _))
  have hsum :
      θ ^ 2 / 4 * moderateArcVariance N x b wY ≤
        ∑ p ∈ oddPrimes N, wY p * Real.sin ((p : ℝ) * θ / 2) ^ 2 := by
    refine le_trans ?_ (Finset.sum_le_sum_of_subset_of_nonneg hsub
      (fun p _ _ => mul_nonneg (hnonneg p) (sq_nonneg _)))
    unfold moderateArcVariance
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun p hp => ?_
    have hcap : (p : ℝ) * b ≤ 3 * x := (Finset.mem_filter.mp hp).2
    have hr : ((p : ℝ) * b / (2 * x)) ≤ 3 / 2 := by
      apply (div_le_iff₀ (by positivity)).mpr
      linarith
    have hz : |(p : ℝ) * θ / 2| ≤ (p : ℝ) * b / (2 * x) := by
      rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2), abs_mul,
        abs_of_nonneg (Nat.cast_nonneg p)]
      calc
        _ ≤ (p : ℝ) * (b / x) / 2 := div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_left hθ (Nat.cast_nonneg p)) (by norm_num)
        _ = _ := by field_simp [hx.ne']
    have h := mul_le_mul_of_nonneg_left (sine_sq_ge_at_moderate_endpoint hz hr) (hnonneg p)
    convert h using 1
    ring
  have hmod := exp_re_centeredTiltedLog_le (oddPrimes N) (saddleOdds Y)
    (fun p : ℕ => (p : ℝ)) (tiltedMean (oddPrimes N) (saddleOdds Y) (fun p : ℕ => (p : ℝ))) θ
    (fun p _ => saddleOdds_nonneg Y p)
    (fun p hp => saddleOdds_lt_one hY (oddPrimes_mem_iff.mp hp).2.1.pos)
  have hrewrite :
      (∑ p ∈ oddPrimes N, -2 * (saddleOdds Y p / (1 + saddleOdds Y p)) *
        (1 - saddleOdds Y p / (1 + saddleOdds Y p)) * Real.sin ((p : ℝ) * θ / 2) ^ 2) =
        -2 * ∑ p ∈ oddPrimes N, wY p * Real.sin ((p : ℝ) * θ / 2) ^ 2 := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun p _ => ?_
    have hd : 1 + saddleOdds Y p ≠ 0 := by have := saddleOdds_nonneg Y p; positivity
    dsimp [wY, logisticWeight]
    field_simp [hd]
    ring
  rw [hrewrite] at hmod
  refine hmod.trans (Real.exp_le_exp.mpr ?_)
  have hl := (mul_le_mul_of_nonneg_left hpref (by positivity : 0 ≤ θ ^ 2 / 4)).trans hsum
  linarith only [hl]

private theorem sqrt_upper_mul_gaussianMass_ge_two {v V : ℝ} (hv : 0 < v) (hV : v ≤ V) :
    2 ≤ gaussianMass v * Real.sqrt V := by
  have hV0 : 0 ≤ V := hv.le.trans hV
  have hn : 0 ≤ 2 * Real.pi / v := by positivity
  unfold gaussianMass
  rw [← Real.sqrt_mul hn]
  apply (Real.le_sqrt (by norm_num : (0 : ℝ) ≤ 2) (by positivity)).mpr
  have hm := mul_le_mul_of_nonneg_left hV hn
  have he : 2 * Real.pi / v * v = 2 * Real.pi := by field_simp
  rw [he] at hm
  linarith [Real.pi_gt_three]

theorem saddle_moderateArc_integrals_lower {x Y U a b d V : ℝ} (hx : 0 < x)
    (hxy : x ≤ Y) (hYU : Y ≤ U) (ha : 0 ≤ a) (hab : a ≤ b) (hd0 : 0 ≤ d)
    (N : ℕ) (w : ℕ → ℝ)
    (hw : ∀ p ∈ moderateArcPrimes N x b, w p ≤ logisticWeight (saddleOdds x p))
    (hd : d ≤ moderateArcVariance N x b w)
    (hv : 0 < tiltedVariance (oddPrimes N) (saddleOdds Y) (fun p : ℕ => (p : ℝ)))
    (hV : tiltedVariance (oddPrimes N) (saddleOdds Y) (fun p : ℕ => (p : ℝ)) ≤ V) :
    let v := tiltedVariance (oddPrimes N) (saddleOdds Y) (fun p : ℕ => (p : ℝ));
    -(saddleA Y * gaussianMass v) *
        (Real.sqrt V * ((b - a) / x) * (1 + (U + 1) * (b / x)) *
          Real.exp (-(d * (a / x) ^ 2 / 2))) ≤
      (∫ θ in -(b / x)..(-(a / x)), saddleIntegrand Y N (saddleA Y) (saddleB Y) θ) +
        (∫ θ in (a / x)..(b / x), saddleIntegrand Y N (saddleA Y) (saddleB Y) θ) := by
  let v := tiltedVariance (oddPrimes N) (saddleOdds Y) (fun p : ℕ => (p : ℝ))
  let A := saddleA Y
  let B := saddleB Y
  let C := 1 + (U + 1) * (b / x)
  let E := Real.exp (-(d * (a / x) ^ 2 / 2))
  let M := A * C * E
  have hY := hx.trans_le hxy
  have hA : 0 < A := saddleA_pos hY
  have hB : 0 ≤ B := saddleB_nonneg Y
  have hU : 0 < U := hY.trans_le hYU
  have hb : 0 ≤ b := ha.trans hab
  have hC : 0 ≤ C := by dsimp [C]; positivity
  have hM : 0 ≤ M := by dsimp [M,E]; positivity
  have hratio : B ≤ A * (U + 1) := by
    have h := (div_le_iff₀ hA).mp ((saddleB_div_A_le hY).trans
      (by linarith : Y + 1 ≤ U + 1))
    simpa only [mul_comm A] using h
  have hpoint (θ : ℝ) (hθlo : a / x ≤ |θ|) (hθhi : |θ| ≤ b / x) :
      |saddleIntegrand Y N A B θ| ≤ M := by
    unfold saddleIntegrand
    refine (saddle_integrand_abs_le A B _ θ _ hA.le hB).trans ?_
    have hbθ := mul_le_mul hratio hθhi (abs_nonneg _) (by positivity)
    have hmult : A + B * |θ| ≤ A * C := by dsimp [C]; nlinarith only [hbθ]
    have hsq := pow_le_pow_left₀ (by positivity : 0 ≤ a / x) hθlo 2
    rw [sq_abs] at hsq
    have he : Real.exp (-(d * θ ^ 2 / 2)) ≤ E := by
      apply Real.exp_le_exp.mpr
      linarith only [mul_le_mul_of_nonneg_left hsq hd0]
    exact mul_le_mul hmult ((saddleLog_damp_moderateArc hx hxy N w hw hd hθhi).trans he)
      (Real.exp_pos _).le (by positivity)
  have hann := saddle_annulus_integrals_lower hY N A B (by positivity : 0 ≤ a / x)
    (div_le_div_of_nonneg_right hab hx.le) hM hpoint
  have hmass := sqrt_upper_mul_gaussianMass_ge_two hv hV
  have hspan : 0 ≤ (b - a) / x := div_nonneg (sub_nonneg.mpr hab) hx.le
  have hcost : 2 * (b / x - a / x) * M ≤
      (A * gaussianMass v) * (Real.sqrt V * ((b - a) / x) * C * E) := by
    calc
      _ = 2 * (A * ((b - a) / x) * C * E) := by dsimp [M]; ring
      _ ≤ (gaussianMass v * Real.sqrt V) * (A * ((b - a) / x) * C * E) :=
        mul_le_mul_of_nonneg_right hmass (by positivity)
      _ = _ := by ring
  change -(A * gaussianMass v) * (Real.sqrt V * ((b - a) / x) * C * E) ≤ _
  exact (by linarith only [hcost] : _ ≤ -2 * (b / x - a / x) * M).trans hann

end A046675

namespace A046675

def moderateArcBinValue (x : ℕ) (angle : ℚ) (row : SaddleBin) : ℚ :=
  if (row.b : ℚ) * angle ≤ 3 * (x : ℚ) then
    let l : ℚ := (row.lowerOdds : ℚ) / moderateScale
    (row.count : ℚ) * ((l / (1 + l) ^ 2) * (row.a : ℚ) ^ 2 *
      (1 - ((row.b : ℚ) * angle / (2 * (x : ℚ))) ^ 2 / 6) ^ 2)
  else 0

private noncomputable def moderateArcPrimeSummand (x : ℕ) (angle : ℝ) (p : ℕ) : ℝ :=
  if (p : ℝ) * angle ≤ 3 * (x : ℝ) then
    logisticWeight (saddleOdds x p) * (p : ℝ) ^ 2 *
      (1 - ((p : ℝ) * angle / (2 * (x : ℝ))) ^ 2 / 6) ^ 2
  else 0

private theorem moderateArcPrimeSummand_nonneg (x : ℕ) (angle : ℝ) (p : ℕ) :
    0 ≤ moderateArcPrimeSummand x angle p := by
  unfold moderateArcPrimeSummand
  split
  · have h := saddleOdds_nonneg x p
    unfold logisticWeight
    positivity
  · exact le_rfl

private theorem moderateArcBinValue_sound {x U last : ℕ} (hx : 0 < x)
    (angle : ℚ) (hangle : 0 ≤ angle) (row : SaddleBin)
    (hr : SaddleBinValid x U 2 last moderateScale row) :
    (moderateArcBinValue x angle row : ℝ) ≤
      ∑ p ∈ primeBand row.a row.b, moderateArcPrimeSummand x (angle : ℝ) p := by
  have hxR : 0 < (x : ℝ) := by exact_mod_cast hx
  have hangleR : (0 : ℝ) ≤ (angle : ℝ) := by exact_mod_cast hangle
  have hscale : 0 < (moderateScale : ℝ) := by norm_num [moderateScale]
  by_cases hb : (row.b : ℚ) * angle ≤ 3 * (x : ℚ)
  · let l : ℝ := (row.lowerOdds : ℝ) / moderateScale
    let z : ℝ := (row.b : ℝ) * (angle : ℝ) / (2 * (x : ℝ))
    have hbR : (row.b : ℝ) * (angle : ℝ) ≤ 3 * (x : ℝ) := by exact_mod_cast hb
    have hzn : 0 ≤ z := by dsimp [z]; positivity
    have hzc : z ≤ 3 / 2 := by
      apply (div_le_iff₀ (by positivity : (0 : ℝ) < 2 * x)).mpr
      linarith only [hbR]
    have hc : 0 ≤ 1 - z ^ 2 / 6 := by
      linarith only [pow_le_pow_left₀ hzn hzc 2]
    have hln : 0 ≤ l := by dsimp [l]; positivity
    have hlo : l ≤ saddleOdds x row.b :=
      (div_le_iff₀ hscale).mpr (by rw [mul_comm]; exact hr.lower)
    calc
      _ = (row.count : ℝ) * (logisticWeight l * (row.a : ℝ) ^ 2 * (1 - z ^ 2 / 6) ^ 2) := by
        rw [moderateArcBinValue, if_pos hb]
        dsimp [l, z, logisticWeight]
        push_cast
        rfl
      _ = ∑ _p ∈ primeBand row.a row.b,
          logisticWeight l * (row.a : ℝ) ^ 2 * (1 - z ^ 2 / 6) ^ 2 := by
        rw [hr.count, Finset.sum_const, nsmul_eq_mul]
      _ ≤ _ := by
        refine Finset.sum_le_sum fun p hp => ?_
        obtain ⟨hap, hpb, hprime⟩ := mem_primeBand.mp hp
        have hapR : (row.a : ℝ) ≤ p := by exact_mod_cast hap.le
        have hpbR : (p : ℝ) ≤ row.b := by exact_mod_cast hpb
        have hpangle := mul_le_mul_of_nonneg_right hpbR hangleR
        have hcap : (p : ℝ) * (angle : ℝ) ≤ 3 * (x : ℝ) := hpangle.trans hbR
        have hweight := logisticWeight_mono hln
          (hlo.trans (saddleOdds_arg_antitone hxR hpb)) (saddleOdds_lt_one hxR hprime.pos).le
        have hpn : 0 ≤ (p : ℝ) * (angle : ℝ) / (2 * (x : ℝ)) := by positivity
        have hpz : (p : ℝ) * (angle : ℝ) / (2 * (x : ℝ)) ≤ z :=
          div_le_div_of_nonneg_right hpangle (by positivity)
        have hcor : (1 - z ^ 2 / 6) ^ 2 ≤
            (1 - ((p : ℝ) * (angle : ℝ) / (2 * (x : ℝ))) ^ 2 / 6) ^ 2 :=
          pow_le_pow_left₀ hc (by linarith only [pow_le_pow_left₀ hpn hpz 2]) 2
        rw [moderateArcPrimeSummand, if_pos hcap]
        exact mul_le_mul
          (mul_le_mul hweight (pow_le_pow_left₀ (Nat.cast_nonneg row.a) hapR 2)
            (sq_nonneg _) (by unfold logisticWeight; have := saddleOdds_nonneg x p; positivity))
          hcor (sq_nonneg _) (by unfold logisticWeight; have := saddleOdds_nonneg x p; positivity)
  · rw [moderateArcBinValue, if_neg hb, Rat.cast_zero]
    exact Finset.sum_nonneg fun p _ => moderateArcPrimeSummand_nonneg x (angle : ℝ) p

private theorem rationalListSum_le {α : Type*} (rows : List α) (f : α → ℚ) (g : α → ℝ)
    (h : ∀ row ∈ rows, (f row : ℝ) ≤ g row) :
    (((rows.map f).sum : ℚ) : ℝ) ≤ (rows.map g).sum := by
  induction rows with
  | nil => simp
  | cons row rows ih =>
    simp only [List.map_cons, List.sum_cons, Rat.cast_add]
    exact add_le_add (h row (List.mem_cons_self ..))
      (ih fun r hr => h r (List.mem_cons_of_mem _ hr))

theorem moderateArcGrid_variance_lower (x U N : ℕ) (angle : ℚ)
    (hx : 0 < x) (hx' : x ≤ 32768) (hU : 0 < U) (hU' : U ≤ 32768)
    (hN : moderateCut U ≤ N) (hangle : 0 ≤ angle) :
    (((moderateGrid x U).map (moderateArcBinValue x angle)).sum : ℝ) ≤
      moderateArcVariance N x (angle : ℝ) (fun p => logisticWeight (saddleOdds x p)) := by
  have ⟨hvalid, hpart⟩ := moderateGrid_spec x U hx hx' hU hU'
  have hsub : primeBand 2 (moderateCut U) ⊆ oddPrimes N := by
    intro p hp
    obtain ⟨ha, hb, hc⟩ := mem_primeBand.mp hp
    exact oddPrimes_mem_iff.mpr ⟨hb.trans hN, hc, ha⟩
  calc
    _ ≤ ((moderateGrid x U).map
        (fun r => ∑ p ∈ primeBand r.a r.b, moderateArcPrimeSummand x (angle : ℝ) p)).sum :=
      rationalListSum_le _ _ _ fun r hr =>
        moderateArcBinValue_sound hx angle hangle r (hvalid r hr)
    _ = ∑ p ∈ primeBand 2 (moderateCut U), moderateArcPrimeSummand x (angle : ℝ) p :=
      (hpart (moderateArcPrimeSummand x (angle : ℝ))).symm
    _ ≤ ∑ p ∈ oddPrimes N, moderateArcPrimeSummand x (angle : ℝ) p :=
      Finset.sum_le_sum_of_subset_of_nonneg hsub
        (fun p _ _ => moderateArcPrimeSummand_nonneg x (angle : ℝ) p)
    _ = _ := by
      unfold moderateArcVariance moderateArcPrimes moderateArcPrimeSummand
      rw [Finset.sum_filter]

end A046675

namespace A046675

def moderateArcCorrectionDen (x bD : ℕ) : ℕ := 24 * (x * bD) ^ 2

def moderateArcIntegerBin (x bN bD : ℕ) (r : SaddleBin) : ℕ :=
  if r.b * bN ≤ 3 * x * bD then
    binVarianceLower r * (moderateArcCorrectionDen x bD - (r.b * bN) ^ 2) ^ 2
  else 0

def moderateArcIntegerVariance (x U bN bD : ℕ) : ℕ :=
  ((moderateGrid x U).map (moderateArcIntegerBin x bN bD)).sum /
    (moderateWeightScale * (moderateArcCorrectionDen x bD) ^ 2)

private theorem moderateArcIntegerBin_sound (x bN bD : ℕ) (r : SaddleBin)
    (hx : 0 < x) (hD : 0 < bD) :
    (moderateArcIntegerBin x bN bD r : ℝ) /
        (moderateWeightScale * (moderateArcCorrectionDen x bD) ^ 2 : ℕ) ≤
      (moderateArcBinValue x ((bN : ℚ) / bD) r : ℝ) := by
  let D := moderateArcCorrectionDen x bD
  let z := r.b * bN
  let c : ℝ := 1 - ((r.b : ℝ) * ((bN : ℝ) / bD) / (2 * (x : ℝ))) ^ 2 / 6
  have hxR : 0 < (x : ℝ) := by exact_mod_cast hx
  have hDR : 0 < (bD : ℝ) := by exact_mod_cast hD
  have hDQ : 0 < (bD : ℚ) := by exact_mod_cast hD
  have hW : 0 < (moderateWeightScale : ℝ) := by norm_num [moderateWeightScale]
  have hDn : 0 < (D : ℝ) := by dsimp [D, moderateArcCorrectionDen]; push_cast; positivity
  have hretained : (r.b : ℚ) * ((bN : ℚ) / bD) ≤ 3 * (x : ℚ) ↔ r.b * bN ≤ 3 * x * bD := by
    rw [← mul_div_assoc, div_le_iff₀ hDQ]
    exact_mod_cast (Iff.rfl : r.b * bN ≤ 3 * x * bD ↔ r.b * bN ≤ 3 * x * bD)
  by_cases hb : r.b * bN ≤ 3 * x * bD
  · have hz : z ^ 2 ≤ D := by
      calc
        _ ≤ (3 * x * bD) ^ 2 := Nat.pow_le_pow_left hb 2
        _ = 9 * (x * bD) ^ 2 := by ring
        _ ≤ _ := Nat.mul_le_mul_right _ (by decide)
    have hcor : (↑(D - z ^ 2 : ℕ) : ℝ) / D = c := by
      rw [Nat.cast_sub hz]
      dsimp [D, z, moderateArcCorrectionDen, c]
      push_cast
      field_simp [hxR.ne', hDR.ne']
      ring
    have hLHS :
        (moderateArcIntegerBin x bN bD r : ℝ) /
            (moderateWeightScale * D ^ 2 : ℕ) =
          (r.count : ℝ) * ((binVarLo r : ℝ) / moderateWeightScale * (r.a : ℝ) ^ 2 * c ^ 2) := by
      rw [moderateArcIntegerBin, if_pos hb]
      change (↑(binVarianceLower r * (D - z ^ 2) ^ 2 : ℕ) : ℝ) /
          (moderateWeightScale * D ^ 2 : ℕ) = _
      simp only [binVarianceLower, Nat.cast_mul, Nat.cast_pow]
      rw [← hcor]
      field_simp [hW.ne', hDn.ne']
    have hRHS : (moderateArcBinValue x ((bN : ℚ) / bD) r : ℝ) =
        (r.count : ℝ) * (logisticWeight ((r.lowerOdds : ℝ) / moderateScale) *
          (r.a : ℝ) ^ 2 * c ^ 2) := by
      rw [moderateArcBinValue, if_pos (hretained.mpr hb)]
      dsimp [logisticWeight, c]
      push_cast
      rfl
    change (moderateArcIntegerBin x bN bD r : ℝ) /
      ((moderateWeightScale * D ^ 2 : ℕ) : ℝ) ≤ _
    rw [hLHS, hRHS]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (binVarLo_sound r) (sq_nonneg _)) (sq_nonneg _))
      (Nat.cast_nonneg r.count)
  · rw [moderateArcIntegerBin, if_neg hb,
      moderateArcBinValue, if_neg (fun h => hb (hretained.mp h)), Nat.cast_zero, Rat.cast_zero, zero_div]

theorem moderateArcIntegerVariance_lower (x U N bN bD : ℕ)
    (hx : 0 < x) (hx' : x ≤ 32768) (hU : 0 < U) (hU' : U ≤ 32768)
    (hN : moderateCut U ≤ N) (hD : 0 < bD) :
    (moderateArcIntegerVariance x U bN bD : ℝ) ≤
      moderateArcVariance N x ((bN : ℝ) / bD) (fun p => logisticWeight (saddleOdds x p)) := by
  let rows := moderateGrid x U
  let f := moderateArcIntegerBin x bN bD
  let D := moderateWeightScale * (moderateArcCorrectionDen x bD) ^ 2
  have hD0 : 0 < D := by dsimp [D, moderateWeightScale, moderateArcCorrectionDen]; positivity
  have hdR : 0 < (D : ℝ) := by exact_mod_cast hD0
  have hdiv : (moderateArcIntegerVariance x U bN bD : ℝ) ≤
      (((rows.map f).sum : ℕ) : ℝ) / D := by
    apply (le_div_iff₀ hdR).mpr
    exact_mod_cast Nat.div_mul_le_self ((rows.map f).sum) D
  calc
    _ ≤ (((rows.map f).sum : ℕ) : ℝ) / D := hdiv
    _ = (rows.map (fun r => (f r : ℝ) / D)).sum := list_map_sum_div _ _ _
    _ ≤ (((rows.map (moderateArcBinValue x ((bN : ℚ) / bD))).sum : ℚ) : ℝ) := by
      rw [Rat.cast_list_sum, List.map_map]
      exact list_map_sum_le _ _ _ fun r _ => moderateArcIntegerBin_sound x bN bD r hx hD
    _ ≤ _ := by
      simpa only [Rat.cast_div, Rat.cast_natCast] using
        moderateArcGrid_variance_lower x U N ((bN : ℚ) / bD) hx hx' hU hU' hN (by positivity)

end A046675

namespace A046675

def moderateAnglePair (x U : ℕ) : ℕ → ℕ × ℕ
  | 0 => (x, 3 * U)
  | 1 => (3, 8)
  | 2 => (1, 2)
  | 3 => (3, 4)
  | 4 => (1, 1)
  | 5 => (5, 4)
  | 6 => (3, 2)
  | 7 => (2, 1)
  | 8 => (5, 2)
  | _ => (22, 7)

def moderateAngle (x U i : ℕ) : ℚ :=
  ((moderateAnglePair x U i).1 : ℚ) / (moderateAnglePair x U i).2

theorem moderateAngle_nonneg (x U i : ℕ) : 0 ≤ moderateAngle x U i := by
  unfold moderateAngle
  positivity

theorem moderateAngle_le_succ (x U i : ℕ) (hxU : x ≤ U) (hU : 0 < U) (hi : i < 9) :
    moderateAngle x U i ≤ moderateAngle x U (i + 1) := by
  by_cases hzero : i = 0
  · subst i
    change (x : ℚ) / ((3 * U : ℕ) : ℚ) ≤ 3 / 8
    push_cast
    have hUQ : 0 < (U : ℚ) := by exact_mod_cast hU
    apply (div_le_iff₀ (by positivity : (0 : ℚ) < 3 * U)).mpr
    have hxUQ : (x : ℚ) ≤ U := by exact_mod_cast hxU
    linarith
  · have hi0 := Nat.pos_of_ne_zero hzero
    interval_cases i <;> norm_num [moderateAngle, moderateAnglePair]

theorem moderateAngle_start (x U : ℕ) (hx : 0 < x) (hU : 0 < U) :
    (moderateAngle x U 0 : ℝ) / (x : ℝ) = 1 / (3 * (U : ℝ)) := by
  have hxR : 0 < (x : ℝ) := by exact_mod_cast hx
  have hUR : 0 < (U : ℝ) := by exact_mod_cast hU
  simp only [moderateAngle, moderateAnglePair, Rat.cast_div, Rat.cast_natCast, Nat.cast_mul,
    Nat.cast_ofNat]
  field_simp [hxR.ne', hUR.ne']
  push_cast
  rfl

theorem moderateAngle_end (x U : ℕ) (hx : 0 < x) :
    (moderateAngle x U 9 : ℝ) / (x : ℝ) = 22 / (7 * (x : ℝ)) := by
  have hxR : 0 < (x : ℝ) := by exact_mod_cast hx
  simp only [moderateAngle, moderateAnglePair, Rat.cast_div, Nat.cast_ofNat]
  field_simp [hxR.ne']
  norm_num

theorem moderateAnglePair_den_pos (x U i : ℕ) (hU : 0 < U) (hi : i ≤ 9) :
    0 < (moderateAnglePair x U i).2 := by
  interval_cases i <;> norm_num [moderateAnglePair] <;> omega

def moderateAngleRoundedVariance (x U i : ℕ) : ℕ :=
  let endpoint := moderateAnglePair x U i
  moderateArcIntegerVariance x U endpoint.1 endpoint.2

theorem moderateAngleRoundedVariance_lower (x U N i : ℕ)
    (hx : 0 < x) (hx' : x ≤ 32768) (hU : 0 < U) (hU' : U ≤ 32768)
    (hN : moderateCut U ≤ N) (hi : i ≤ 9) :
    (moderateAngleRoundedVariance x U i : ℝ) ≤
      moderateArcVariance N x (moderateAngle x U i : ℝ)
        (fun p => logisticWeight (saddleOdds x p)) := by
  have hD := moderateAnglePair_den_pos x U i hU hi
  simpa only [moderateAngleRoundedVariance, moderateAngle, Rat.cast_div, Rat.cast_natCast] using
    moderateArcIntegerVariance_lower x U N (moderateAnglePair x U i).1
      (moderateAnglePair x U i).2 hx hx' hU hU' hN hD

end A046675

namespace A046675

open MeasureTheory
open scoped Interval

theorem saddle_moderateNine_intervals_lower
    (x U N vHi sHi : ℕ) (Y : ℝ) (hx : 0 < x) (hU : 0 < U)
    (hxy : (x : ℝ) ≤ Y) (hYU : Y ≤ U)
    (hv : 0 < tiltedVariance (oddPrimes N) (saddleOdds Y) (fun p : ℕ => (p : ℝ)))
    (hvMax : tiltedVariance (oddPrimes N) (saddleOdds Y) (fun p : ℕ => (p : ℝ)) ≤ vHi)
    (hsqrt : vHi ≤ sHi ^ 2) (d : Fin 9 → ℕ) (error : Fin 9 → ℚ)
    (hd : ∀ i : Fin 9, (d i : ℝ) ≤
      moderateArcVariance N x (moderateAngle x U (i.val + 1) : ℝ)
        (fun p => logisticWeight (saddleOdds x p)))
    (herror : ∀ i : Fin 9, rationalMidError x U sHi (d i)
      (moderateAngle x U i.val) (moderateAngle x U (i.val + 1)) ≤ error i) :
    let v := tiltedVariance (oddPrimes N) (saddleOdds Y) (fun p : ℕ => (p : ℝ));
    -(saddleA Y * gaussianMass v) * (((∑ i : Fin 9, error i) : ℚ) : ℝ) ≤
      (∫ θ in -(22 / (7 * (x : ℝ)))..(-(1 / (3 * (U : ℝ)))),
        saddleIntegrand Y N (saddleA Y) (saddleB Y) θ) +
      (∫ θ in (1 / (3 * (U : ℝ)))..(22 / (7 * (x : ℝ))),
        saddleIntegrand Y N (saddleA Y) (saddleB Y) θ) := by
  let v := tiltedVariance (oddPrimes N) (saddleOdds Y) (fun p : ℕ => (p : ℝ))
  let A := saddleA Y
  let B := saddleB Y
  let K := A * gaussianMass v
  let endpoint (i : ℕ) : ℝ := (moderateAngle x U i : ℝ) / (x : ℝ)
  let loss (i : ℕ) : ℝ := if hi : i < 9 then (error ⟨i, hi⟩ : ℝ) else 0
  have hxR : 0 < (x : ℝ) := by exact_mod_cast hx
  have hY := hxR.trans_le hxy
  have hxU : x ≤ U := by exact_mod_cast hxy.trans hYU
  have hA : 0 < A := saddleA_pos hY
  have hK : 0 ≤ K := by dsimp [K]; unfold gaussianMass; positivity
  have hbound (i : ℕ) (hi : i < 9) : -K * loss i ≤
      (∫ θ in -(endpoint (i + 1))..(-(endpoint i)), saddleIntegrand Y N A B θ) +
        (∫ θ in (endpoint i)..(endpoint (i + 1)), saddleIntegrand Y N A B θ) := by
    let j : Fin 9 := ⟨i, hi⟩
    let a : ℚ := moderateAngle x U i
    let b : ℚ := moderateAngle x U (i + 1)
    have ha : 0 ≤ a := moderateAngle_nonneg x U i
    have hab : a ≤ b := moderateAngle_le_succ x U i hxU hU hi
    have haR : 0 ≤ (a : ℝ) := by exact_mod_cast ha
    have habR : (a : ℝ) ≤ (b : ℝ) := by exact_mod_cast hab
    have hArc := saddle_moderateArc_integrals_lower hxR hxy hYU haR habR
      (Nat.cast_nonneg (d j)) N (fun p => logisticWeight (saddleOdds x p))
      (fun _ _ => le_rfl) (hd j) hv hvMax
    have hLoss := moderateMidError_rationalBound x U vHi sHi (d j) hx hsqrt a b (error j)
      ha hab (herror j)
    have hLoss' :
        Real.sqrt vHi * (((b : ℝ) - (a : ℝ)) / (x : ℝ)) *
          (1 + ((U : ℝ) + 1) * ((b : ℝ) / (x : ℝ))) *
          Real.exp (-((d j : ℝ) * ((a : ℝ) / (x : ℝ)) ^ 2 / 2)) ≤ (error j : ℝ) := by
      rw [show -((d j : ℝ) * ((a : ℝ) / (x : ℝ)) ^ 2 / 2) =
        -(d j : ℝ) * ((a : ℝ) / (x : ℝ)) ^ 2 / 2 by ring]
      simpa only [Rat.cast_sub, mul_div_assoc] using hLoss
    have hloss : loss i = (error j : ℝ) := by simp [loss, hi, j]
    rw [hloss]
    exact (mul_le_mul_of_nonpos_left hLoss' (neg_nonpos.mpr hK)).trans hArc
  have hsum : (∑ i ∈ Finset.range 9, loss i) = (((∑ i : Fin 9, error i) : ℚ) : ℝ) := by
    rw [Rat.cast_sum, ← Fin.sum_univ_eq_sum_range]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp [loss, j.isLt]
  have h := saddle_annulus_losses_combine hY N A B K 9 endpoint loss hbound
  rw [hsum] at h
  dsimp only [endpoint] at h
  rw [moderateAngle_start x U hx hU, moderateAngle_end x U hx] at h
  exact h

theorem saddle_moderateNine_integer_lower
    (x U N vHi sHi : ℕ) (Y : ℝ) (hx : 0 < x) (hx' : x ≤ 32768)
    (hU : 0 < U) (hU' : U ≤ 32768) (hN : moderateCut U ≤ N)
    (hxy : (x : ℝ) ≤ Y) (hYU : Y ≤ U)
    (hv : 0 < tiltedVariance (oddPrimes N) (saddleOdds Y) (fun p : ℕ => (p : ℝ)))
    (hvMax : tiltedVariance (oddPrimes N) (saddleOdds Y) (fun p : ℕ => (p : ℝ)) ≤ vHi)
    (hsqrt : vHi ≤ sHi ^ 2) (error : Fin 9 → ℚ)
    (herror : ∀ i : Fin 9, rationalMidError x U sHi (moderateAngleRoundedVariance x U (i.val + 1))
      (moderateAngle x U i.val) (moderateAngle x U (i.val + 1)) ≤ error i) :
    let v := tiltedVariance (oddPrimes N) (saddleOdds Y) (fun p : ℕ => (p : ℝ));
    -(saddleA Y * gaussianMass v) * (((∑ i : Fin 9, error i) : ℚ) : ℝ) ≤
      (∫ θ in -(22 / (7 * (x : ℝ)))..(-(1 / (3 * (U : ℝ)))),
        saddleIntegrand Y N (saddleA Y) (saddleB Y) θ) +
      (∫ θ in (1 / (3 * (U : ℝ)))..(22 / (7 * (x : ℝ))),
        saddleIntegrand Y N (saddleA Y) (saddleB Y) θ) :=
  saddle_moderateNine_intervals_lower x U N vHi sHi Y hx hU hxy hYU hv hvMax hsqrt
    (fun i => moderateAngleRoundedVariance x U (i.val + 1)) error
    (fun i => moderateAngleRoundedVariance_lower x U N (i.val + 1) hx hx' hU hU' hN (by omega))
    herror

end A046675

namespace A046675

structure ModerateDatum where
  x : ℕ
  U : ℕ
  j : ℕ
  exponent : ℕ
  centerLoss : ℕ
  middleLoss : List ℕ
  outerLoss : ℕ

namespace ModerateDatum

def vLo (d : ModerateDatum) := moderateVLower d.x d.U
def vHi (d : ModerateDatum) := moderateVUpper d.x d.U
def u4 (d : ModerateDatum) := moderateU4Lower d.x d.U
def uLo (d : ModerateDatum) := 4*d.u4/5
def moment (d : ModerateDatum) (k : ℕ) := moderateMomentUpper d.x d.U k
def K3 (d : ModerateDatum) := ceilNat (3*d.moment 3) 2
def K4 (d : ModerateDatum) := 2*d.moment 4
def sLo (d : ModerateDatum) := d.vLo.sqrt
def sHi (d : ModerateDatum) := d.vHi.sqrt+1
def sU (d : ModerateDatum) := d.uLo.sqrt

def ec (d : ModerateDatum) : ℚ := (d.centerLoss : ℚ)/1000000
def eo (d : ModerateDatum) : ℚ := (d.outerLoss : ℚ)/1000000
def middle (d : ModerateDatum) (i : Fin 9) : ℚ := ((d.middleLoss[i.val]!) : ℚ)/1000000
def em (d : ModerateDatum) : ℚ := ∑ i : Fin 9, d.middle i

structure Checked (d : ModerateDatum) : Prop where
  hx : 950 ≤ d.x
  hxU : d.x ≤ d.U
  hU : d.U ≤ 32768
  ratio : 40*d.U ≤ 45*d.x
  hj : 0 < d.j
  hjx : d.j ≤ d.x
  hxj : d.x ≤ 2*d.j
  sLo : 0 < d.sLo
  sU : 0 < d.sU
  center : rationalCentralError d.U d.vLo d.vHi d.uLo d.K3 d.K4 d.sLo d.sHi d.sU ≤ d.ec
  mid : ∀ i : Fin 9, rationalMidError d.x d.U d.sHi
    (moderateAngleRoundedVariance d.x d.U (i.val+1))
    (moderateAngle d.x d.U i.val) (moderateAngle d.x d.U (i.val+1)) ≤ d.middle i
  outer : rationalFarError d.U d.sHi (d.exponent : ℚ) ≤ d.eo
  budget : d.ec+d.em+d.eo < 1

theorem check_sound (d : ModerateDatum) (hc : d.Checked)
    (hgrid : OuterGridEvidence d.j (d.exponent:ℚ))
    {Y : ℝ} (hxY : (d.x:ℝ) ≤ Y) (hYU : Y ≤ d.U) (N : ℕ) (hN : 45*Y ≤ N) :
    0 ≤ ∫ θ in -Real.pi..Real.pi, saddleIntegrand Y N (saddleA Y) (saddleB Y) θ := by
  have hx0 : 0 < d.x := by have := hc.hx; omega
  have hU0 : 0 < d.U := hx0.trans_le hc.hxU
  have hx' := hc.hxU.trans hc.hU
  have hNcut : moderateCut d.U ≤ N := by
    have h0 : (40:ℝ)*(d.U:ℝ) ≤ 45*(d.x:ℝ) := by exact_mod_cast hc.ratio
    have H := h0.trans ((mul_le_mul_of_nonneg_left hxY (by norm_num)).trans hN)
    unfold moderateCut
    exact_mod_cast H
  have H := rounded_grid_moment_bounds d.x d.U N hx0 hx' hU0 hc.hU hc.hxU hNcut hxY hYU
  have hsLo : d.sLo^2 ≤ d.vLo := by simpa only [sLo,pow_two] using Nat.sqrt_le d.vLo
  have hsHi : d.vHi ≤ d.sHi^2 := by
    unfold sHi
    have h := Nat.lt_succ_sqrt d.vHi
    simpa only [pow_two] using h.le
  have hsU : d.sU^2 ≤ d.uLo := by simpa only [sU,pow_two] using Nat.sqrt_le d.uLo
  have hu : 5*d.uLo ≤ 4*d.u4 := by
    simpa only [uLo,Nat.mul_comm 5] using Nat.div_mul_le_self (4*d.u4) 5
  have hk3 : 3*d.moment 3 ≤ 2*d.K3 := by
    simpa only [K3,Nat.mul_comm 2] using le_ceilNat_mul (3*d.moment 3) 2 (by decide)
  have hvLo : 0 < (d.vLo:ℝ) := by exact_mod_cast (pow_pos hc.sLo 2).trans_le hsLo
  have hv : 0 < tiltedVariance (oddPrimes N) (saddleOdds Y) (fun p : ℕ => (p:ℝ)) :=
    hvLo.trans_le H.1
  have hm := saddle_moderateNine_integer_lower d.x d.U N d.vHi d.sHi Y hx0 hx' hU0 hc.hU
    hNcut hxY hYU hv H.2.1 hsHi d.middle hc.mid
  exact moderateBlock_from_numbers d.x d.U d.j d.vLo d.vHi d.u4 d.uLo
    (d.moment 3) (d.moment 4) d.K3 d.K4 d.sLo d.sHi d.sU hc.hx hc.hxU hc.hU hc.ratio
    hc.hj hc.hjx hc.hxj ⟨rfl,rfl,rfl,rfl,rfl⟩ hu hk3 le_rfl hc.sLo hc.sU hsLo hsHi hsU
    d.exponent d.ec d.em d.eo (by positivity) hc.budget hc.center hc.outer hgrid hxY hYU N hN hm

end ModerateDatum

end A046675

namespace A046675

def compactModerate950 : ModerateDatum :=
  ⟨950,1068,950,20,723825,[1869,204,42,1,1,1,2,1,21],208372⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
theorem compactModerate950_checked : compactModerate950.Checked := by
  constructor <;> decide +kernel

def compactModerate1068 : ModerateDatum :=
  ⟨1068,1201,1024,21,665693,[936,74,13,1,1,1,1,1,9],106053⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
theorem compactModerate1068_checked : compactModerate1068.Checked := by
  constructor <;> decide +kernel

def compactModerate1201 : ModerateDatum :=
  ⟨1201,1351,1024,21,598118,[436,25,3,1,1,1,1,1,1],141326⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
theorem compactModerate1201_checked : compactModerate1201.Checked := by
  constructor <;> decide +kernel

def compactModerate1351 : ModerateDatum :=
  ⟨1351,1519,1024,21,536158,[180,8,1,1,1,1,1,1,1],188137⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
theorem compactModerate1351_checked : compactModerate1351.Checked := by
  constructor <;> decide +kernel

def compactModerate1519 : ModerateDatum :=
  ⟨1519,1708,1024,21,487972,[69,2,1,1,1,1,1,1,1],250432⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
theorem compactModerate1519_checked : compactModerate1519.Checked := by
  constructor <;> decide +kernel

def compactModerate1708 : ModerateDatum :=
  ⟨1708,1921,1024,21,437821,[24,1,1,1,1,1,1,1,1],333720⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
theorem compactModerate1708_checked : compactModerate1708.Checked := by
  constructor <;> decide +kernel

def compactModerate1921 : ModerateDatum :=
  ⟨1921,2161,1024,21,394255,[8,1,1,1,1,1,1,1,1],444950⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
theorem compactModerate1921_checked : compactModerate1921.Checked := by
  constructor <;> decide +kernel

def compactModerate2161 : ModerateDatum :=
  ⟨2161,2431,2048,27,351352,[2,1,1,1,1,1,1,1,1],1924⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
theorem compactModerate2161_checked : compactModerate2161.Checked := by
  constructor <;> decide +kernel

def compactModerate2431 : ModerateDatum :=
  ⟨2431,2734,2048,27,319540,[1,1,1,1,1,1,1,1,1],2564⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
theorem compactModerate2431_checked : compactModerate2431.Checked := by
  constructor <;> decide +kernel

def compactModerate2734 : ModerateDatum :=
  ⟨2734,3075,2048,27,290462,[1,1,1,1,1,1,1,1,1],3417⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
theorem compactModerate2734_checked : compactModerate2734.Checked := by
  constructor <;> decide +kernel

def compactModerate3075 : ModerateDatum :=
  ⟨3075,3459,2048,27,258134,[1,1,1,1,1,1,1,1,1],4557⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
theorem compactModerate3075_checked : compactModerate3075.Checked := by
  constructor <;> decide +kernel

def compactModerate3459 : ModerateDatum :=
  ⟨3459,3891,2048,27,232217,[1,1,1,1,1,1,1,1,1],6077⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
theorem compactModerate3459_checked : compactModerate3459.Checked := by
  constructor <;> decide +kernel

def compactModerate3891 : ModerateDatum :=
  ⟨3891,4377,2048,27,208950,[1,1,1,1,1,1,1,1,1],8106⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
theorem compactModerate3891_checked : compactModerate3891.Checked := by
  constructor <;> decide +kernel

def compactModerate4377 : ModerateDatum :=
  ⟨4377,4924,4096,32,190679,[1,1,1,1,1,1,1,1,1],96⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
theorem compactModerate4377_checked : compactModerate4377.Checked := by
  constructor <;> decide +kernel

def compactModerate4924 : ModerateDatum :=
  ⟨4924,5539,4096,32,170625,[1,1,1,1,1,1,1,1,1],128⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
theorem compactModerate4924_checked : compactModerate4924.Checked := by
  constructor <;> decide +kernel

def compactModerate5539 : ModerateDatum :=
  ⟨5539,6231,4096,32,153504,[1,1,1,1,1,1,1,1,1],171⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
theorem compactModerate5539_checked : compactModerate5539.Checked := by
  constructor <;> decide +kernel

def compactModerate6231 : ModerateDatum :=
  ⟨6231,7009,4096,32,138096,[1,1,1,1,1,1,1,1,1],228⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
theorem compactModerate6231_checked : compactModerate6231.Checked := by
  constructor <;> decide +kernel

def compactModerate7009 : ModerateDatum :=
  ⟨7009,7885,4096,32,124720,[1,1,1,1,1,1,1,1,1],304⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
theorem compactModerate7009_checked : compactModerate7009.Checked := by
  constructor <;> decide +kernel

def compactModerate7885 : ModerateDatum :=
  ⟨7885,8870,4096,32,111972,[1,1,1,1,1,1,1,1,1],405⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
theorem compactModerate7885_checked : compactModerate7885.Checked := by
  constructor <;> decide +kernel

def compactModerate8870 : ModerateDatum :=
  ⟨8870,9978,8192,32,100622,[1,1,1,1,1,1,1,1,1],540⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
theorem compactModerate8870_checked : compactModerate8870.Checked := by
  constructor <;> decide +kernel

def compactModerate9978 : ModerateDatum :=
  ⟨9978,11225,8192,32,90592,[1,1,1,1,1,1,1,1,1],721⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
theorem compactModerate9978_checked : compactModerate9978.Checked := by
  constructor <;> decide +kernel

def compactModerate11225 : ModerateDatum :=
  ⟨11225,12628,8192,32,81717,[1,1,1,1,1,1,1,1,1],962⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
theorem compactModerate11225_checked : compactModerate11225.Checked := by
  constructor <;> decide +kernel

def compactModerate12628 : ModerateDatum :=
  ⟨12628,14206,8192,32,73405,[1,1,1,1,1,1,1,1,1],1284⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
theorem compactModerate12628_checked : compactModerate12628.Checked := by
  constructor <;> decide +kernel

def compactModerate14206 : ModerateDatum :=
  ⟨14206,15981,8192,32,65911,[1,1,1,1,1,1,1,1,1],1714⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
theorem compactModerate14206_checked : compactModerate14206.Checked := by
  constructor <;> decide +kernel

def compactModerate15981 : ModerateDatum :=
  ⟨15981,17978,8192,32,59578,[1,1,1,1,1,1,1,1,1],2288⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
theorem compactModerate15981_checked : compactModerate15981.Checked := by
  constructor <;> decide +kernel

def compactModerate17978 : ModerateDatum :=
  ⟨17978,20225,16384,32,53491,[1,1,1,1,1,1,1,1,1],3055⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
theorem compactModerate17978_checked : compactModerate17978.Checked := by
  constructor <;> decide +kernel

def compactModerate20225 : ModerateDatum :=
  ⟨20225,22753,16384,32,48126,[1,1,1,1,1,1,1,1,1],4079⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
theorem compactModerate20225_checked : compactModerate20225.Checked := by
  constructor <;> decide +kernel

def compactModerate22753 : ModerateDatum :=
  ⟨22753,25597,16384,32,43142,[1,1,1,1,1,1,1,1,1],5446⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
theorem compactModerate22753_checked : compactModerate22753.Checked := by
  constructor <;> decide +kernel

def compactModerate25597 : ModerateDatum :=
  ⟨25597,28796,16384,32,38987,[1,1,1,1,1,1,1,1,1],7273⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
theorem compactModerate25597_checked : compactModerate25597.Checked := by
  constructor <;> decide +kernel

def compactModerate28796 : ModerateDatum :=
  ⟨28796,32395,16384,32,34953,[1,1,1,1,1,1,1,1,1],9712⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
theorem compactModerate28796_checked : compactModerate28796.Checked := by
  constructor <;> decide +kernel

def compactModerate32395 : ModerateDatum :=
  ⟨32395,32768,16384,32,17355,[1,1,1,1,1,1,1,1,1],10016⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
theorem compactModerate32395_checked : compactModerate32395.Checked := by
  constructor <;> decide +kernel

structure CompactModerateCoverage : Prop where
  grid_950: OuterGridEvidence 950 20
  grid_1024: OuterGridEvidence 1024 21
  grid_2048: OuterGridEvidence 2048 27
  grid_4096: OuterGridEvidence 4096 32
  grid_8192: OuterGridEvidence 8192 32
  grid_16384: OuterGridEvidence 16384 32

private theorem moderateNextBlock (d : ModerateDatum) (hc : d.Checked)
    (grid : OuterGridEvidence d.j (d.exponent:ℚ))
    {Y : ℝ} (hY : (d.x:ℝ) ≤ Y) (N : ℕ) (hN : 45*Y ≤ N)
    (rest : (d.U:ℝ) ≤ Y → 0 ≤ ∫ θ in -Real.pi..Real.pi, saddleIntegrand Y N (saddleA Y) (saddleB Y) θ) :
    0 ≤ ∫ θ in -Real.pi..Real.pi, saddleIntegrand Y N (saddleA Y) (saddleB Y) θ := by
  by_cases h : Y ≤ d.U
  · exact d.check_sound hc grid hY h N hN
  · exact rest (not_le.mp h).le

theorem fullModerateSaddle_compact (grids : CompactModerateCoverage) {Y : ℝ}
    (hY : 950 ≤ Y) (hY' : Y ≤ 32768) (N : ℕ) (hN : 45*Y ≤ N) :
    0 ≤ ∫ θ in -Real.pi..Real.pi, saddleIntegrand Y N (saddleA Y) (saddleB Y) θ := by
  refine moderateNextBlock _ compactModerate950_checked grids.grid_950 hY N hN fun h1 => ?_
  refine moderateNextBlock _ compactModerate1068_checked grids.grid_1024 h1 N hN fun h2 => ?_
  refine moderateNextBlock _ compactModerate1201_checked grids.grid_1024 h2 N hN fun h3 => ?_
  refine moderateNextBlock _ compactModerate1351_checked grids.grid_1024 h3 N hN fun h4 => ?_
  refine moderateNextBlock _ compactModerate1519_checked grids.grid_1024 h4 N hN fun h5 => ?_
  refine moderateNextBlock _ compactModerate1708_checked grids.grid_1024 h5 N hN fun h6 => ?_
  refine moderateNextBlock _ compactModerate1921_checked grids.grid_1024 h6 N hN fun h7 => ?_
  refine moderateNextBlock _ compactModerate2161_checked grids.grid_2048 h7 N hN fun h8 => ?_
  refine moderateNextBlock _ compactModerate2431_checked grids.grid_2048 h8 N hN fun h9 => ?_
  refine moderateNextBlock _ compactModerate2734_checked grids.grid_2048 h9 N hN fun h10 => ?_
  refine moderateNextBlock _ compactModerate3075_checked grids.grid_2048 h10 N hN fun h11 => ?_
  refine moderateNextBlock _ compactModerate3459_checked grids.grid_2048 h11 N hN fun h12 => ?_
  refine moderateNextBlock _ compactModerate3891_checked grids.grid_2048 h12 N hN fun h13 => ?_
  refine moderateNextBlock _ compactModerate4377_checked grids.grid_4096 h13 N hN fun h14 => ?_
  refine moderateNextBlock _ compactModerate4924_checked grids.grid_4096 h14 N hN fun h15 => ?_
  refine moderateNextBlock _ compactModerate5539_checked grids.grid_4096 h15 N hN fun h16 => ?_
  refine moderateNextBlock _ compactModerate6231_checked grids.grid_4096 h16 N hN fun h17 => ?_
  refine moderateNextBlock _ compactModerate7009_checked grids.grid_4096 h17 N hN fun h18 => ?_
  refine moderateNextBlock _ compactModerate7885_checked grids.grid_4096 h18 N hN fun h19 => ?_
  refine moderateNextBlock _ compactModerate8870_checked grids.grid_8192 h19 N hN fun h20 => ?_
  refine moderateNextBlock _ compactModerate9978_checked grids.grid_8192 h20 N hN fun h21 => ?_
  refine moderateNextBlock _ compactModerate11225_checked grids.grid_8192 h21 N hN fun h22 => ?_
  refine moderateNextBlock _ compactModerate12628_checked grids.grid_8192 h22 N hN fun h23 => ?_
  refine moderateNextBlock _ compactModerate14206_checked grids.grid_8192 h23 N hN fun h24 => ?_
  refine moderateNextBlock _ compactModerate15981_checked grids.grid_8192 h24 N hN fun h25 => ?_
  refine moderateNextBlock _ compactModerate17978_checked grids.grid_16384 h25 N hN fun h26 => ?_
  refine moderateNextBlock _ compactModerate20225_checked grids.grid_16384 h26 N hN fun h27 => ?_
  refine moderateNextBlock _ compactModerate22753_checked grids.grid_16384 h27 N hN fun h28 => ?_
  refine moderateNextBlock _ compactModerate25597_checked grids.grid_16384 h28 N hN fun h29 => ?_
  refine moderateNextBlock _ compactModerate28796_checked grids.grid_16384 h29 N hN fun h30 => ?_
  exact ModerateDatum.check_sound _ compactModerate32395_checked grids.grid_16384 h30 hY' N hN

end A046675

namespace A046675

def outerGridRleWidths (runs : List (ℕ × ℕ)) : List ℕ :=
  runs.flatMap (fun run => List.replicate run.2 run.1)

def outerGridRequiredRoot (variance grid target width : ℕ) : ℕ :=
  target + (((22000 * width) ^ 2 * variance) / (1000 * (14 * grid) ^ 2)).sqrt + 1

def outerGridEndpointNeeds (variance grid target : ℕ) : ℕ → List ℕ → List (ℕ × ℕ)
  | _, [] => []
  | lo, width :: widths =>
    let hi := lo + width
    let root := outerGridRequiredRoot variance grid target width
    (lo, root) :: (hi, root) :: outerGridEndpointNeeds variance grid target hi widths

def outerGridNeedCheck (accept : ℕ → Bool) (score : ℕ → ℕ)
    (needs : List (ℕ × ℕ)) : Bool :=
  needs.all (fun z => if accept z.1 then decide (1000 * z.2 ^ 2 ≤ score z.1) else true)

end A046675

namespace A046675

open Real

theorem sqrt_sine_sum_sub_le {ι : Type*} [Fintype ι]
    (w p : ι → ℝ) (hw : ∀ i, 0 ≤ w i) (a b : ℝ) :
    sqrt (∑ i, w i * sin (p i * a) ^ 2) -
      sqrt (∑ i, w i * sin (p i * b) ^ 2) ≤
        sqrt (∑ i, w i * p i ^ 2) * |a - b| := by
  let v (x : ℝ) : EuclideanSpace ℝ ι := WithLp.toLp 2 fun i => sqrt (w i) * sin (p i * x)
  have hv (x : ℝ) : ‖v x‖ = sqrt (∑ i, w i * sin (p i * x) ^ 2) := by
    rw [EuclideanSpace.norm_eq]
    congr 1
    apply Finset.sum_congr rfl
    intro i hi
    change ‖sqrt (w i) * sin (p i * x)‖ ^ 2 = _
    rw [Real.norm_eq_abs, sq_abs, mul_pow, Real.sq_sqrt (hw i)]
  rw [← hv a, ← hv b]
  refine (norm_sub_norm_le (v a) (v b)).trans ?_
  rw [EuclideanSpace.norm_eq, ← Real.sqrt_sq (abs_nonneg (a - b)),
    ← Real.sqrt_mul (Finset.sum_nonneg (fun i _ => mul_nonneg (hw i) (sq_nonneg _)))]
  apply Real.sqrt_le_sqrt
  rw [Finset.sum_mul]
  apply Finset.sum_le_sum
  intro i hi
  change ‖sqrt (w i) * sin (p i * a) - sqrt (w i) * sin (p i * b)‖ ^ 2 ≤ _
  rw [← mul_sub, Real.norm_eq_abs, sq_abs, mul_pow, Real.sq_sqrt (hw i)]
  rw [mul_assoc, ← mul_pow]
  apply mul_le_mul_of_nonneg_left _ (hw i)
  have hab := Real.abs_sin_sub_sin_le (p i * a) (p i * b)
  rw [← mul_sub, abs_mul] at hab
  have hs := (sq_le_sq₀ (abs_nonneg _) (mul_nonneg (abs_nonneg _) (abs_nonneg _))).mpr hab
  simpa only [sq_abs, mul_pow] using hs

end A046675

namespace A046675

open Real

noncomputable def sparseGridPoint (grid index : ℕ) : ℝ := (index : ℝ) / grid

noncomputable def sparseGridNorm {ι : Type*} [Fintype ι]
    (weight frequency : ι → ℝ) (α : ℝ) : ℝ :=
  Real.sqrt (∑ i, weight i * Real.sin (frequency i * α) ^ 2)

def sparseGridMargin (variance grid target lo hi loRoot hiRoot : ℕ) : Bool :=
  let lower := min loRoot hiRoot
  decide (target ≤ lower ∧
    (22 * 1000) ^ 2 * variance * (hi - lo) ^ 2 ≤ 1000 * (14 * grid) ^ 2 * (lower - target) ^ 2)

private theorem sparseGridNear (grid lo hi : ℕ) (hgrid : 0 < grid) (hlohi : lo ≤ hi)
    {α : ℝ} (hlo : sparseGridPoint grid lo ≤ α) (hhi : α ≤ sparseGridPoint grid hi) :
    (|sparseGridPoint grid lo - α| ≤ ((hi - lo : ℕ) : ℝ) / (2 * grid)) ∨
    (|sparseGridPoint grid hi - α| ≤ ((hi - lo : ℕ) : ℝ) / (2 * grid)) := by
  have hlength : ((hi - lo : ℕ) : ℝ) / (2 * grid) =
      (sparseGridPoint grid hi - sparseGridPoint grid lo) / 2 := by
    rw [sparseGridPoint, sparseGridPoint, Nat.cast_sub hlohi]
    have hg : (grid : ℝ) ≠ 0 := by exact_mod_cast hgrid.ne'
    field_simp [hg]
  rw [hlength]
  by_cases hm : α ≤ (sparseGridPoint grid lo + sparseGridPoint grid hi) / 2
  · left
    rw [abs_of_nonpos (sub_nonpos.mpr hlo)]
    linarith
  · right
    rw [abs_of_nonneg (sub_nonneg.mpr hhi)]
    linarith

theorem sparseGridMargin_sound {ι : Type*} [Fintype ι] (w p : ι → ℝ) (hw : ∀ i, 0 ≤ w i)
    (variance grid target lo hi loRoot hiRoot : ℕ) (hgrid : 0 < grid) (hlohi : lo ≤ hi)
    (hv : (∑ i, w i * p i ^ 2) ≤ Real.pi ^ 2 * ((variance : ℝ) / 1000))
    (hl : (loRoot : ℝ) / 1000 ≤ sparseGridNorm w p (sparseGridPoint grid lo))
    (hh : (hiRoot : ℝ) / 1000 ≤ sparseGridNorm w p (sparseGridPoint grid hi))
    (hmargin : sparseGridMargin variance grid target lo hi loRoot hiRoot = true)
    {α : ℝ} (hlo : sparseGridPoint grid lo ≤ α) (hhi : α ≤ sparseGridPoint grid hi) :
    (target : ℝ) / 1000 ≤ sparseGridNorm w p α := by
  let lower := min loRoot hiRoot
  let delta := hi - lo
  let margin := lower - target
  have hg : (0 : ℝ) < grid := by exact_mod_cast hgrid
  obtain ⟨ht, hsq⟩ := decide_eq_true_eq.mp hmargin
  change target ≤ lower at ht
  change (22 * 1000) ^ 2 * variance * delta ^ 2 ≤ 1000 * (14 * grid) ^ 2 * margin ^ 2 at hsq
  have hcast : (22 * 1000 : ℝ) ^ 2 * variance * (delta : ℝ) ^ 2 ≤
      1000 * (14 * (grid : ℝ)) ^ 2 * (margin : ℝ) ^ 2 := by exact_mod_cast hsq
  have hcast' : (22 * 1000 : ℝ) * Real.sqrt ((variance : ℝ) / 1000) * (delta : ℝ) ≤
      (14 * (grid : ℝ)) * (margin : ℝ) := by
    apply (sq_le_sq₀ (by positivity) (by positivity)).mp
    simp only [mul_pow, Real.sq_sqrt (show 0 ≤ (variance : ℝ) / 1000 by positivity)]
    nlinarith
  have hslope : Real.sqrt (∑ i, w i * p i ^ 2) ≤ (22 / 7 : ℝ) * Real.sqrt ((variance : ℝ) / 1000) := by
    calc
      _ ≤ Real.sqrt (Real.pi ^ 2 * ((variance : ℝ) / 1000)) := Real.sqrt_le_sqrt hv
      _ = Real.pi * Real.sqrt ((variance : ℝ) / 1000) := by
        rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq Real.pi_pos.le]
      _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith [Real.pi_lt_d4]) (Real.sqrt_nonneg _)
  have hdamage :
      ((22 / 7 : ℝ) * Real.sqrt ((variance : ℝ) / 1000)) * ((delta : ℝ) / (2 * grid)) ≤
        (margin : ℝ) / 1000 := by
    calc
      _ = ((22 * 1000 : ℝ) * Real.sqrt ((variance : ℝ) / 1000) * (delta : ℝ)) /
          (14 * (grid : ℝ) * 1000) := by field_simp [hg.ne']; ring
      _ ≤ ((14 * (grid : ℝ)) * (margin : ℝ)) / (14 * (grid : ℝ) * 1000) :=
        div_le_div_of_nonneg_right hcast' (by positivity)
      _ = _ := by field_simp [hg.ne']
  have hend (j : ℕ) (hj : |sparseGridPoint grid j - α| ≤ (delta : ℝ) / (2 * grid))
      (hr : (lower : ℝ) / 1000 ≤ sparseGridNorm w p (sparseGridPoint grid j)) :
      (target : ℝ) / 1000 ≤ sparseGridNorm w p α := by
    have htransfer := sqrt_sine_sum_sub_le w p hw (sparseGridPoint grid j) α
    change sparseGridNorm w p (sparseGridPoint grid j) - sparseGridNorm w p α ≤ _ at htransfer
    have hsmall := (mul_le_mul hslope hj (abs_nonneg _) (by positivity)).trans hdamage
    have hm : (margin : ℝ) = (lower : ℝ) - target := Nat.cast_sub ht
    linarith
  rcases sparseGridNear grid lo hi hgrid hlohi hlo hhi with hleft | hright
  · refine hend lo hleft ((div_le_div_of_nonneg_right ?_ (by norm_num)).trans hl)
    exact_mod_cast (min_le_left loRoot hiRoot)
  · refine hend hi hright ((div_le_div_of_nonneg_right ?_ (by norm_num)).trans hh)
    exact_mod_cast (min_le_right loRoot hiRoot)

end A046675

namespace A046675

open Real

def sparseGridDistance (grid p j : ℕ) : ℕ :=
  let residue := p * j % grid
  min residue (grid - residue)

private theorem sparseGridDistance_le_half (grid p j : ℕ) :
    2 * sparseGridDistance grid p j ≤ grid := by
  unfold sparseGridDistance
  rcases le_total (p * j % grid) (grid - p * j % grid) with h | h
  · rw [min_eq_left h]
    omega
  · rw [min_eq_right h]
    omega

theorem sparseGrid_sin_sq_mod (grid p j : ℕ) (hg : 0 < grid) :
    Real.sin (Real.pi * p * sparseGridPoint grid j) ^ 2 =
      Real.sin (Real.pi * sparseGridPoint grid (sparseGridDistance grid p j)) ^ 2 := by
  let r := p * j % grid
  let k := p * j / grid
  have hr : r ≤ grid := (Nat.mod_lt _ hg).le
  have hg' : (grid : ℝ) ≠ 0 := by exact_mod_cast hg.ne'
  have hmod : (p : ℝ) * j = (r : ℝ) + (grid : ℝ) * k := by
    exact_mod_cast (Nat.mod_add_div (p * j) grid).symm
  have hangle : Real.pi * p * sparseGridPoint grid j = Real.pi * r / grid + (k : ℝ) * Real.pi := by
    rw [sparseGridPoint]
    calc
      _ = Real.pi * ((p : ℝ) * j) / grid := by ring
      _ = _ := by rw [hmod]; field_simp [hg']
  rw [hangle, Real.sin_add_nat_mul_pi, mul_pow, ← pow_mul, Nat.mul_comm k 2, pow_mul]
  norm_num
  change Real.sin (Real.pi * r / grid) ^ 2 =
    Real.sin (Real.pi * (((min r (grid - r) : ℕ) : ℝ) / grid)) ^ 2
  by_cases hleft : r ≤ grid - r
  · rw [min_eq_left hleft, mul_div_assoc]
  · rw [min_eq_right (by omega), Nat.cast_sub hr]
    have hh : Real.pi * (((grid : ℝ) - r) / grid) = Real.pi - Real.pi * r / grid := by
      field_simp [hg']
    rw [hh, Real.sin_pi_sub]

private noncomputable def cubicSine (x : ℝ) : ℝ := x - x ^ 3 / 6

private theorem cubicSine_sq_le (q t : ℝ) (hq : 0 ≤ q) (hqt : q ≤ t) (ht : t ≤ 1 / 2) :
    cubicSine ((157 / 50 : ℝ) * q) ^ 2 ≤ Real.sin (Real.pi * t) ^ 2 := by
  let x := (157 / 50 : ℝ) * q
  let y := Real.pi * t
  have hx : 0 ≤ x := by dsimp [x]; positivity
  have hxy : x ≤ y := by
    exact (mul_le_mul_of_nonneg_right (show (157 / 50 : ℝ) ≤ Real.pi by
      linarith [Real.pi_gt_d2]) hq).trans (mul_le_mul_of_nonneg_left hqt Real.pi_pos.le)
  have hy : y ≤ Real.pi / 2 := by
    simpa only [y, mul_one_div, mul_one] using mul_le_mul_of_nonneg_left ht Real.pi_pos.le
  have he : x ≤ 2 := by dsimp [x]; linarith
  have hsq := (sq_le_sq₀ hx (show 0 ≤ (2 : ℝ) by norm_num)).mpr he
  have hpoly : 0 ≤ cubicSine x := by
    dsimp [cubicSine]
    nlinarith [mul_nonneg hx (show 0 ≤ 4 - x ^ 2 by linarith)]
  have hsin : cubicSine x ≤ Real.sin y := by
    apply (Real.sin_ge_sub_cube hx).trans
    apply Real.monotoneOn_sin
    · exact ⟨by linarith [Real.pi_pos], hxy.trans hy⟩
    · exact ⟨by linarith [Real.pi_pos], hy⟩
    · exact hxy
  exact (sq_le_sq₀ hpoly (hpoly.trans hsin)).mpr hsin

def sparseGridTableIndex (grid sineGrid p j : ℕ) : ℕ :=
  sparseGridDistance grid p j * sineGrid / grid

private def cubicSineNumerator (sineGrid index : ℕ) : ℕ :=
  let d := 50 * sineGrid
  let z := 157 * index
  z * (6 * d ^ 2 - z ^ 2)

private def cubicSineDenominator (sineGrid : ℕ) : ℕ := 6 * (50 * sineGrid) ^ 3

def sparseGridSineLower (sineGrid index : ℕ) : ℕ :=
  1000000 * cubicSineNumerator sineGrid index ^ 2 / cubicSineDenominator sineGrid ^ 2

private theorem cubicSine_fraction (D i : ℕ) (hD : 0 < D) (hi : 2 * i ≤ D) :
    (cubicSineNumerator D i : ℝ) / cubicSineDenominator D =
      cubicSine ((157 / 50 : ℝ) * ((i : ℝ) / D)) := by
  let d := 50 * D
  let z := 157 * i
  have hz : z ≤ 2 * d := by dsimp [z, d]; omega
  have hsq : z ^ 2 ≤ 6 * d ^ 2 := by
    calc
      _ ≤ (2 * d) ^ 2 := Nat.pow_le_pow_left hz _
      _ = 4 * d ^ 2 := by ring
      _ ≤ _ := Nat.mul_le_mul_right _ (by decide)
  have hd : (D : ℝ) ≠ 0 := by exact_mod_cast hD.ne'
  change ((z * (6 * d ^ 2 - z ^ 2) : ℕ) : ℝ) / ((6 * (50 * D) ^ 3 : ℕ) : ℝ) = _
  rw [Nat.cast_mul, Nat.cast_sub hsq]
  push_cast
  simp only [cubicSine, z, d, Nat.cast_mul, Nat.cast_ofNat]
  field_simp [hd]

theorem sparseGridSineLower_sound (grid sineGrid p j : ℕ) (hg : 0 < grid) (hD : 0 < sineGrid) :
    (sparseGridSineLower sineGrid (sparseGridTableIndex grid sineGrid p j) : ℝ) / 1000000 ≤
      Real.sin (Real.pi * p * sparseGridPoint grid j) ^ 2 := by
  let r := sparseGridDistance grid p j
  let i := sparseGridTableIndex grid sineGrid p j
  let d := cubicSineDenominator sineGrid
  let z := cubicSineNumerator sineGrid i
  have hg' : (0 : ℝ) < grid := by exact_mod_cast hg
  have hD' : (0 : ℝ) < sineGrid := by exact_mod_cast hD
  have hdiv : i * grid ≤ r * sineGrid := Nat.div_mul_le_self _ _
  have hr : 2 * r ≤ grid := sparseGridDistance_le_half grid p j
  have hi : 2 * i ≤ sineGrid := by
    apply Nat.le_of_mul_le_mul_right (c := grid) _ hg
    calc
      (2 * i) * grid = 2 * (i * grid) := by ring
      _ ≤ 2 * (r * sineGrid) := Nat.mul_le_mul_left _ hdiv
      _ = (2 * r) * sineGrid := by ring
      _ ≤ grid * sineGrid := Nat.mul_le_mul_right _ hr
      _ = _ := Nat.mul_comm _ _
  have hq : (i : ℝ) / sineGrid ≤ (r : ℝ) / grid := by
    apply (div_le_div_iff₀ hD' hg').mpr
    exact_mod_cast hdiv
  have ht : (r : ℝ) / grid ≤ 1 / 2 := by
    apply (div_le_iff₀ hg').mpr
    have hr' : (2 : ℝ) * r ≤ grid := by exact_mod_cast hr
    linarith
  have hd : (0 : ℝ) < d := by dsimp [d, cubicSineDenominator]; positivity
  have hfloor : (((1000000 * z ^ 2 / d ^ 2 : ℕ) : ℝ)) * (d : ℝ) ^ 2 ≤ 1000000 * (z : ℝ) ^ 2 := by
    exact_mod_cast Nat.div_mul_le_self (1000000 * z ^ 2) (d ^ 2)
  have hlower : (sparseGridSineLower sineGrid i : ℝ) / 1000000 ≤
      ((z : ℝ) / d) ^ 2 := by
    rw [div_pow]
    apply (div_le_div_iff₀ (by norm_num) (pow_pos hd _)).mpr
    change (((1000000 * z ^ 2 / d ^ 2 : ℕ) : ℝ)) * (d : ℝ) ^ 2 ≤ (z : ℝ) ^ 2 * 1000000
    exact hfloor.trans_eq (mul_comm _ _)
  rw [sparseGrid_sin_sq_mod grid p j hg]
  apply hlower.trans
  change ((cubicSineNumerator sineGrid i : ℝ) / cubicSineDenominator sineGrid) ^ 2 ≤
    Real.sin (Real.pi * ((r : ℝ) / grid)) ^ 2
  rw [cubicSine_fraction sineGrid i hD hi]
  exact cubicSine_sq_le _ _ (by positivity) hq ht

end A046675

namespace A046675

def gridZmodFold {M : ℕ} (z : ZMod M) : ℕ := min z.val (M - z.val)

theorem gridZmodFold_neg {M : ℕ} [NeZero M] (z : ZMod M) :
    gridZmodFold (-z) = gridZmodFold z := by
  by_cases hz : z = 0
  · simp [hz]
  · have hv := ZMod.val_lt z
    simp only [gridZmodFold, ZMod.neg_val, if_neg hz]
    rw [Nat.sub_sub_self hv.le, min_comm]

theorem sparseGridDistance_of_classes {M : ℕ} [NeZero M] (p u a b order : ℕ)
    (hperiod : (5 : ZMod M) ^ order = 1)
    (hp : (p : ZMod M) = 5 ^ a ∨ (p : ZMod M) = -(5 ^ a))
    (hu : (u : ZMod M) = 5 ^ b ∨ (u : ZMod M) = -(5 ^ b)) :
    sparseGridDistance M p u = gridZmodFold ((5 : ZMod M) ^ ((a + b) % order)) := by
  have he : (5 : ZMod M) ^ (a + b) = (5 : ZMod M) ^ ((a + b) % order) := by
    conv_lhs => rw [← Nat.mod_add_div (a + b) order, pow_add, pow_mul, hperiod, one_pow, mul_one]
  have hfold : sparseGridDistance M p u = gridZmodFold ((p : ZMod M) * (u : ZMod M)) := by
    rw [gridZmodFold, ← Nat.cast_mul, ZMod.val_natCast] <;> rfl
  rw [hfold, ← he, pow_add]
  rcases hp with hp | hp <;> rcases hu with hu | hu <;>
    simp only [hp, hu, neg_mul, mul_neg, neg_neg, gridZmodFold_neg]

theorem sparseGridTableIndex_of_classes {M : ℕ} [NeZero M] (sineGrid p u a b order : ℕ)
    (hperiod : (5 : ZMod M) ^ order = 1)
    (hp : (p : ZMod M) = 5 ^ a ∨ (p : ZMod M) = -(5 ^ a))
    (hu : (u : ZMod M) = 5 ^ b ∨ (u : ZMod M) = -(5 ^ b)) :
    sparseGridTableIndex M sineGrid p u =
      gridZmodFold ((5 : ZMod M) ^ ((a + b) % order)) * sineGrid / M := by
  rw [sparseGridTableIndex, sparseGridDistance_of_classes p u a b order hperiod hp hu]

theorem sparseGridTableIndex_cancel_factor (M sineGrid p u d : ℕ) (hd : 0 < d) :
    sparseGridTableIndex (M * d) sineGrid p (u * d) = sparseGridTableIndex M sineGrid p u := by
  unfold sparseGridTableIndex sparseGridDistance
  dsimp only
  rw [← Nat.mul_assoc p u d, Nat.mul_mod_mul_right, ← Nat.mul_sub_right_distrib,
    Nat.mul_min_mul_right, mul_right_comm _ d sineGrid, Nat.mul_div_mul_right _ _ hd]

end A046675

namespace A046675

def gridCheckAll (f : ℕ → Bool) : ℕ → ℕ → Bool
  | 0, start => f start
  | level + 1, start => gridCheckAll f level start && gridCheckAll f level (start + 2 ^ level)

theorem gridCheckAll_sound (f : ℕ → Bool) (level start : ℕ)
    (hf : gridCheckAll f level start = true) (i : ℕ) (hi : i < 2 ^ level) : f (start + i) = true := by
  induction level generalizing start i with
  | zero =>
    have hiz : i = 0 := by simp at hi; omega
    simpa [gridCheckAll, hiz] using hf
  | succ level ih =>
    rw [gridCheckAll] at hf
    have hp := Bool.and_eq_true_iff.mp hf
    by_cases hl : i < 2 ^ level
    · exact ih start hp.1 i hl
    · have hi' : i < 2 ^ level + 2 ^ level := by simpa [pow_succ, mul_two] using hi
      have hright := ih (start + 2 ^ level) hp.2 (i - 2 ^ level) (by omega)
      rwa [show start + 2 ^ level + (i - 2 ^ level) = start + i by omega] at hright

def readGridClass (bits data distance : ℕ) : ℕ :=
  (data >>> (bits * (distance / 2))) &&& ((1 <<< bits) - 1)

def gridClassAtOk (M order bits data i : ℕ) : Bool :=
  let r := 2 * i + 1
  let a := readGridClass bits data r
  let x := 5 ^ a % M
  decide (a < order ∧ (x = r ∨ x = M - r))

def gridClassRowOk (M level bits data : ℕ) : Bool :=
  gridCheckAll (gridClassAtOk M (2 ^ level) bits data) level 0

theorem readGridClass_sound {M : ℕ} [NeZero M] (level bits data r : ℕ)
    (hM : M = 4 * 2 ^ level) (hr : r < 2 * 2 ^ level) (hodd : r % 2 = 1)
    (hcheck : gridClassRowOk M level bits data = true) :
    let a := readGridClass bits data r
    a < 2 ^ level ∧ ((r : ZMod M) = 5 ^ a ∨ (r : ZMod M) = -(5 ^ a)) := by
  let k := r / 2
  let a := readGridClass bits data r
  have hk : k < 2 ^ level := by omega
  have he : 2 * k + 1 = r := by omega
  have hc := gridCheckAll_sound (gridClassAtOk M (2 ^ level) bits data) level 0 hcheck k hk
  rw [zero_add, gridClassAtOk, he, decide_eq_true_eq] at hc
  rcases hc with ⟨ha, hr | hr⟩
  · refine ⟨ha, Or.inl ?_⟩
    have hv : ((5 : ZMod M) ^ a).val = 5 ^ a % M := by
      have hh := ZMod.val_natCast M (5 ^ a)
      simpa only [Nat.cast_pow, Nat.cast_ofNat] using hh
    change (r : ZMod M) = 5 ^ a
    rw [← hr, ← hv, ZMod.natCast_zmod_val]
  · refine ⟨ha, Or.inr ?_⟩
    have hv : ((5 : ZMod M) ^ a).val = 5 ^ a % M := by
      have hh := ZMod.val_natCast M (5 ^ a)
      simpa only [Nat.cast_pow, Nat.cast_ofNat] using hh
    have hnr : 0 < M - r := by omega
    have hz : (5 : ZMod M) ^ a ≠ 0 := by
      intro heq
      have hh : ((5 : ZMod M) ^ a).val = 0 := by rw [heq, ZMod.val_zero]
      have heq' : 5 ^ a % M = M - r := hr
      omega
    have hn : (-(5 : ZMod M) ^ a).val = r := by
      rw [ZMod.neg_val, if_neg hz, hv, show 5 ^ a % M = M - r from hr,
        Nat.sub_sub_self (by omega : r ≤ M)]
    change (r : ZMod M) = -(5 ^ a)
    rw [← hn, ZMod.natCast_zmod_val]

theorem readGridOddNumerator_class {M : ℕ} [NeZero M] (level bits data u : ℕ)
    (hM : M = 4 * 2 ^ level) (hodd : u % 2 = 1) (hcheck : gridClassRowOk M level bits data = true) :
    let a := readGridClass bits data (sparseGridDistance M 1 u)
    a < 2 ^ level ∧ ((u : ZMod M) = 5 ^ a ∨ (u : ZMod M) = -(5 ^ a)) := by
  let r := u % M
  let t := min r (M - r)
  have hpos : 0 < M := NeZero.pos M
  have hrlt : r < M := Nat.mod_lt _ hpos
  have hrOdd : r % 2 = 1 := by
    change u % M % 2 = 1
    rw [Nat.mod_mod_of_dvd u (show 2 ∣ M from ⟨2 * 2 ^ level, by omega⟩), hodd]
  have htBound : t < 2 * 2 ^ level := by
    change min r (M - r) < _
    by_cases h : r ≤ M - r
    · rw [min_eq_left h]
      omega
    · rw [min_eq_right (by omega)]
      omega
  have htOdd : t % 2 = 1 := by
    change min r (M - r) % 2 = 1
    by_cases h : r ≤ M - r
    · rw [min_eq_left h, hrOdd]
    · rw [min_eq_right (by omega)]
      omega
  have hc := readGridClass_sound level bits data t hM htBound htOdd hcheck
  have hcast : (r : ZMod M) = (u : ZMod M) := by
    rw [show r = ((u : ZMod M)).val from (ZMod.val_natCast M u).symm, ZMod.natCast_zmod_val]
  have hsign : (u : ZMod M) = (t : ZMod M) ∨ (u : ZMod M) = - (t : ZMod M) := by
    change (u : ZMod M) = ((min r (M - r) : ℕ) : ZMod M) ∨
      (u : ZMod M) = -((min r (M - r) : ℕ) : ZMod M)
    by_cases h : r ≤ M - r
    · exact Or.inl (by rw [min_eq_left h, hcast])
    · exact Or.inr (by rw [min_eq_right (by omega), Nat.cast_sub hrlt.le,
        ZMod.natCast_self, zero_sub, neg_neg, hcast])
  simp only [sparseGridDistance, one_mul]
  change readGridClass bits data t < 2 ^ level ∧ _
  refine ⟨hc.1, ?_⟩
  rcases hsign with hs | hs
  · rw [hs]
    exact hc.2
  · rcases hc.2 with hp | hp
    · exact Or.inr (hs.trans (congrArg Neg.neg hp))
    · exact Or.inl (hs.trans (by rw [hp, neg_neg]))

theorem gridClassPeriod_sound {M : ℕ} [NeZero M] (order : ℕ) (hM : 1 < M)
    (hperiod : 5 ^ order % M = 1) : (5 : ZMod M) ^ order = 1 := by
  apply ZMod.val_injective M
  have hleft := ZMod.val_natCast M (5 ^ order)
  have hright := ZMod.val_natCast_of_lt (n := M) hM
  rw [hperiod] at hleft
  simpa only [Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one] using hleft.trans hright.symm

end A046675

namespace A046675

def gridClassSum (f : ℕ → ℕ) : ℕ → ℕ → ℕ
  | 0, start => f start
  | level + 1, start => gridClassSum f level start + gridClassSum f level (start + 2 ^ level)

def gridGeneratedClassData (level : ℕ) : ℕ :=
  let modulus := 4 * 2 ^ level
  gridClassSum (fun exponent =>
    let power := 5 ^ exponent % modulus
    let distance := min power (modulus - power)
    exponent <<< (level * (distance / 2))) level 0

def gridGeneratedClassCheck (level : ℕ) : Bool :=
  let modulus := 4 * 2 ^ level
  gridClassRowOk modulus level level (gridGeneratedClassData level) &&
    decide (5 ^ (2 ^ level) % modulus = 1)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 2000000 in
private theorem gridGeneratedClass_low : gridCheckAll gridGeneratedClassCheck 3 1 = true :=
  by decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 2000000 in
private theorem gridGeneratedClass_9 : gridGeneratedClassCheck 9 = true := by decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 2000000 in
private theorem gridGeneratedClass_10 : gridGeneratedClassCheck 10 = true := by decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 2000000 in
private theorem gridGeneratedClass_11 : gridGeneratedClassCheck 11 = true := by decide +kernel

theorem gridGeneratedClass_8192 (level : ℕ) (hlo : 0 < level) (hhi : level ≤ 11) :
    gridGeneratedClassCheck level = true := by
  by_cases h : level ≤ 8
  · have hp := gridCheckAll_sound gridGeneratedClassCheck 3 1 gridGeneratedClass_low (level - 1) (by omega)
    rwa [show 1 + (level - 1) = level by omega] at hp
  · have hp : level = 9 ∨ level = 10 ∨ level = 11 := by omega
    rcases hp with rfl | rfl | rfl
    · exact gridGeneratedClass_9
    · exact gridGeneratedClass_10
    · exact gridGeneratedClass_11

end A046675

namespace A046675

open Polynomial

private theorem productCoeff_eq_range (f g : ℕ[X]) (b : ℕ) :
    (f * g).coeff b = ∑ i ∈ Finset.range (b + 1), f.coeff i * g.coeff (b - i) := by
  rw [Polynomial.coeff_mul, Finset.Nat.antidiagonal_eq_map, Finset.sum_map]
  rfl

theorem cyclicProductCoeff (f g : ℕ[X]) (m b : ℕ) (hb : b < m)
    (hf : ∀ i, m ≤ i → f.coeff i = 0) (hg : ∀ i, m ≤ i → g.coeff i = 0) :
    (f * g).coeff b + (f * g).coeff (b + m) =
      ∑ i ∈ Finset.range m, f.coeff i * g.coeff ((b + m - i) % m) := by
  have hl : (f * g).coeff b = ∑ i ∈ Finset.range m,
      if i ≤ b then f.coeff i * g.coeff (b - i) else 0 := by
    rw [productCoeff_eq_range]
    calc
      _ = ∑ i ∈ Finset.range (b + 1),
          if i ≤ b then f.coeff i * g.coeff (b - i) else 0 := by
        apply Finset.sum_congr rfl
        intro i hi
        rw [if_pos (by have := Finset.mem_range.mp hi; omega)]
      _ = _ := by
        apply Finset.sum_subset (Finset.range_mono (by omega))
        intro i _ hi
        rw [if_neg (by rw [Finset.mem_range] at hi; omega)]
  have hh : (f * g).coeff (b + m) =
      ∑ i ∈ Finset.range m, f.coeff i * g.coeff (b + m - i) := by
    rw [productCoeff_eq_range]
    symm
    apply Finset.sum_subset (Finset.range_mono (by omega))
    intro i _ hi
    rw [Finset.mem_range, not_lt] at hi
    rw [hf i hi, zero_mul]
  rw [hl, hh, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i him
  have hi := Finset.mem_range.mp him
  by_cases h : i ≤ b
  · have he : b + m - i = (b - i) + m := by omega
    have hz : g.coeff ((b - i) + m) = 0 := hg _ (by omega)
    rw [if_pos h, he, hz, mul_zero, add_zero, Nat.add_mod_right,
      Nat.mod_eq_of_lt (by omega : b - i < m)]
  · rw [if_neg h, zero_add, Nat.mod_eq_of_lt (by omega : b + m - i < m)]

theorem cyclicProductPacked (f g : ℕ[X]) (radix m b : ℕ) (hRadix : 0 < radix) (hb : b < m)
    (hf : ∀ i, m ≤ i → f.coeff i = 0) (hg : ∀ i, m ≤ i → g.coeff i = 0)
    (hfit : ∀ i, (f * g).coeff i < radix) :
    (f.eval radix * g.eval radix / radix ^ b) % radix +
      (f.eval radix * g.eval radix / radix ^ (b + m)) % radix =
        ∑ i ∈ Finset.range m, f.coeff i * g.coeff ((b + m - i) % m) := by
  rw [← Polynomial.eval_mul, ← coeff_eq_digit_eval (f * g) radix hRadix hfit b,
    ← coeff_eq_digit_eval (f * g) radix hRadix hfit (b + m)]
  exact cyclicProductCoeff f g m b hb hf hg

end A046675

namespace A046675

open Real Finset

def sparseGridNatScore (s : Finset ℕ) (weight : ℕ → ℕ) (grid sineGrid j : ℕ) : ℕ :=
  ∑ p ∈ s, weight p * sparseGridSineLower sineGrid (sparseGridTableIndex grid sineGrid p j)

def sparseGridNatVariance (s : Finset ℕ) (weight : ℕ → ℕ) : ℕ :=
  ∑ p ∈ s, weight p * p ^ 2

def sparseGridSampleRoot (s : Finset ℕ) (weight : ℕ → ℕ) (grid sineGrid j : ℕ) : ℕ :=
  (sparseGridNatScore s weight grid sineGrid j / 1000).sqrt

noncomputable def sparseGridPrimeWeight (s : Finset ℕ) (weight : ℕ → ℕ) (p : s) : ℝ :=
  (weight p.1 : ℝ) / 1000

noncomputable def sparseGridPrimeFrequency (s : Finset ℕ) (p : s) : ℝ := Real.pi * p.1

theorem sparseGridNatVariance_sound (s : Finset ℕ) (weight : ℕ → ℕ) (variance : ℕ)
    (hvariance : sparseGridNatVariance s weight ≤ variance) :
    (∑ p : s, sparseGridPrimeWeight s weight p * sparseGridPrimeFrequency s p ^ 2) ≤
      Real.pi ^ 2 * ((variance : ℝ) / 1000) := by
  have he : (∑ p : s, sparseGridPrimeWeight s weight p * sparseGridPrimeFrequency s p ^ 2) =
      Real.pi ^ 2 * ((sparseGridNatVariance s weight : ℝ) / 1000) := by
    change (∑ p : s, (weight p.1 : ℝ) / 1000 * (Real.pi * (p.1 : ℝ)) ^ 2) = _
    rw [Finset.sum_coe_sort s (fun p : ℕ => (weight p : ℝ) / 1000 * (Real.pi * (p : ℝ)) ^ 2),
      sparseGridNatVariance, Nat.cast_sum, Finset.sum_div, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro p hp
    push_cast
    ring
  rw [he]
  apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
  exact div_le_div_of_nonneg_right (by exact_mod_cast hvariance) (by norm_num)

theorem sparseGridNatScore_lower (S : Finset ℕ) (w : ℕ → ℕ) (G D j : ℕ)
    (hG : 0 < G) (hD : 0 < D) :
    (sparseGridNatScore S w G D j : ℝ)/1000000000 ≤
      ∑ p : S, sparseGridPrimeWeight S w p *
        Real.sin (sparseGridPrimeFrequency S p * sparseGridPoint G j)^2 := by
  calc
    _ = ∑ p ∈ S, (w p:ℝ)/1000 *
        (sparseGridSineLower D (sparseGridTableIndex G D p j) : ℝ)/1000000 := by
      rw [sparseGridNatScore, Nat.cast_sum, Finset.sum_div]
      refine Finset.sum_congr rfl fun p _ => ?_
      push_cast
      ring
    _ ≤ _ := by
      simp only [sparseGridPrimeWeight, sparseGridPrimeFrequency]
      rw [Finset.sum_coe_sort S (fun p : ℕ => (w p : ℝ)/1000 *
        Real.sin (Real.pi*(p:ℝ)*sparseGridPoint G j)^2)]
      refine sum_le_sum fun p _ => ?_
      rw [mul_div_assoc]
      exact mul_le_mul_of_nonneg_left (sparseGridSineLower_sound G D p j hG hD) (by positivity)

theorem sparseGridSampleRoot_sound (s : Finset ℕ) (weight : ℕ → ℕ) (grid sineGrid j : ℕ)
    (hg : 0 < grid) (hD : 0 < sineGrid) :
    (sparseGridSampleRoot s weight grid sineGrid j : ℝ) / 1000 ≤
      sparseGridNorm (sparseGridPrimeWeight s weight) (sparseGridPrimeFrequency s)
        (sparseGridPoint grid j) := by
  let score := sparseGridNatScore s weight grid sineGrid j
  let root := (score / 1000).sqrt
  have hs : root ^ 2 ≤ score / 1000 := by simpa [root, pow_two] using Nat.sqrt_le (score / 1000)
  have hm := (Nat.mul_le_mul_right 1000 hs).trans (Nat.div_mul_le_self score 1000)
  have hm' : (root : ℝ) ^ 2 * 1000 ≤ (score : ℝ) := by exact_mod_cast hm
  apply Real.le_sqrt_of_sq_le
  refine le_trans ?_ (sparseGridNatScore_lower s weight grid sineGrid j hg hD)
  change ((root:ℝ)/1000)^2 ≤ (score:ℝ)/1000000000
  nlinarith

end A046675

namespace A046675

open Polynomial

private theorem reverseBin_wrap (m a b : ℕ) (ha : a < m) (hb : b < m) :
    (b + m - ((m - a) % m)) % m = (a + b) % m := by
  by_cases ha0 : a = 0
  · subst a
    simp [Nat.add_mod_right]
  · rw [Nat.mod_eq_of_lt (by omega : m - a < m), show b + m - (m - a) = a + b by omega]

theorem sparseGridNatScore_eq_correlation {M : ℕ} [NeZero M] (s : Finset ℕ) (weight classOf : ℕ → ℕ)
    (sineGrid u m b radix : ℕ) (hb : b < m) (hRadix : 0 < radix)
    (hperiod : (5 : ZMod M) ^ m = 1)
    (hclassBound : ∀ p ∈ s, classOf p < m)
    (hclass : ∀ p ∈ s, (p : ZMod M) = 5 ^ classOf p ∨ (p : ZMod M) = -(5 ^ classOf p))
    (hu : (u : ZMod M) = 5 ^ b ∨ (u : ZMod M) = -(5 ^ b))
    (f g : ℕ[X]) (hf : ∀ i, m ≤ i → f.coeff i = 0) (hg : ∀ i, m ≤ i → g.coeff i = 0)
    (hfit : ∀ i, (f * g).coeff i < radix)
    (hHistogram : ∀ i < m, f.coeff i =
      ∑ p ∈ s.filter (fun p => (m - classOf p) % m = i), weight p)
    (hValues : ∀ i < m, g.coeff i = sparseGridSineLower sineGrid
      (gridZmodFold ((5 : ZMod M) ^ i) * sineGrid / M)) :
    (f.eval radix * g.eval radix / radix ^ b) % radix +
      (f.eval radix * g.eval radix / radix ^ (b + m)) % radix =
        sparseGridNatScore s weight M sineGrid u := by
  let bin (p : ℕ) := (m - classOf p) % m
  let shift (i : ℕ) := (b + m - i) % m
  have hm : 0 < m := by omega
  rw [cyclicProductPacked f g radix m b hRadix hb hf hg hfit, sparseGridNatScore]
  change (∑ i ∈ Finset.range m, f.coeff i * g.coeff (shift i)) = _
  calc
    _ = ∑ i ∈ Finset.range m, ∑ p ∈ s.filter (fun p => bin p = i),
          weight p * g.coeff (shift i) := by
        apply Finset.sum_congr rfl
        intro i hi
        rw [hHistogram i (Finset.mem_range.mp hi), Finset.sum_mul]
    _ = ∑ i ∈ Finset.range m, ∑ p ∈ s.filter (fun p => bin p = i),
          weight p * g.coeff (shift (bin p)) := by
        apply Finset.sum_congr rfl
        intro i _
        apply Finset.sum_congr rfl
        intro p hp
        rw [(Finset.mem_filter.mp hp).2]
    _ = ∑ p ∈ s, weight p * g.coeff (shift (bin p)) := by
        exact Finset.sum_fiberwise_of_maps_to (g := bin)
          (fun p _ => Finset.mem_range.mpr (Nat.mod_lt _ hm)) _
    _ = _ := by
        apply Finset.sum_congr rfl
        intro p hp
        have hidx := sparseGridTableIndex_of_classes sineGrid p u (classOf p) b m hperiod (hclass p hp) hu
        have hwrap : shift (bin p) = (classOf p + b) % m :=
          reverseBin_wrap m (classOf p) b (hclassBound p hp) hb
        rw [hwrap, hValues _ (Nat.mod_lt _ hm), hidx]

end A046675

namespace A046675

open Polynomial

def gridPackBinary (radix : ℕ) (entry : ℕ → ℕ) : ℕ → ℕ → ℕ
  | 0, start => entry start
  | level + 1, start =>
      gridPackBinary radix entry level start +
        radix ^ (2 ^ level) * gridPackBinary radix entry level (start + 2 ^ level)

theorem gridPackBinary_eq_sum (radix : ℕ) (entry : ℕ → ℕ) (level start : ℕ) :
    gridPackBinary radix entry level start =
      ∑ i ∈ Finset.range (2 ^ level), radix ^ i * entry (start + i) := by
  induction level generalizing start with
  | zero => simp [gridPackBinary]
  | succ level ih =>
    rw [gridPackBinary, ih, ih, pow_succ, mul_two, Finset.sum_range_add, Finset.mul_sum]
    congr 1
    apply Finset.sum_congr rfl
    intro i _
    rw [pow_add, Nat.add_assoc, Nat.mul_assoc]

noncomputable def gridVectorPolynomial (entry : ℕ → ℕ) (count : ℕ) : ℕ[X] :=
  ∑ i ∈ Finset.range count, Polynomial.monomial i (entry i)

theorem gridVectorPolynomial_coeff (entry : ℕ → ℕ) (count i : ℕ) :
    (gridVectorPolynomial entry count).coeff i = if i < count then entry i else 0 := by
  simp [gridVectorPolynomial, Polynomial.coeff_monomial]

theorem gridPackBinary_eq_eval (radix : ℕ) (entry : ℕ → ℕ) (level : ℕ) :
    gridPackBinary radix entry level 0 = (gridVectorPolynomial entry (2 ^ level)).eval radix := by
  rw [gridPackBinary_eq_sum]
  change _ = (Polynomial.evalRingHom radix) (∑ i ∈ Finset.range (2 ^ level), monomial i (entry i))
  simp only [map_sum, coe_evalRingHom, eval_monomial, zero_add]
  apply Finset.sum_congr rfl
  intro i _
  exact Nat.mul_comm _ _

end A046675

namespace A046675

def gridNatDigit (radix index value : ℕ) : ℕ := (value / radix ^ index) % radix

theorem gridNatDigit_add_of_fit (radix count a b i : ℕ) (hRadix : 0 < radix) (hi : i < count)
    (hfit : ∀ j < count, gridNatDigit radix j a + gridNatDigit radix j b < radix) :
    gridNatDigit radix i (a + b) = gridNatDigit radix i a + gridNatDigit radix i b := by
  induction i generalizing a b count with
  | zero =>
    have hh := hfit 0 hi
    simp only [gridNatDigit, pow_zero, Nat.div_one] at hh ⊢
    rw [Nat.add_mod, Nat.mod_eq_of_lt hh]
  | succ i ih =>
    have hlo : a % radix + b % radix < radix := by
      simpa only [gridNatDigit, pow_zero, Nat.div_one] using hfit 0 (by omega)
    have hparts : a + b = radix * (a / radix + b / radix) + (a % radix + b % radix) := by
      conv_lhs => rw [← Nat.div_add_mod a radix, ← Nat.div_add_mod b radix]
      ring
    have hdiv : (a + b) / radix = a / radix + b / radix := by
      rw [hparts, Nat.mul_add_div hRadix, Nat.div_eq_of_lt hlo, add_zero]
    have hfit' (j : ℕ) (hj : j < count - 1) :
        gridNatDigit radix j (a / radix) + gridNatDigit radix j (b / radix) < radix := by
      simpa only [gridNatDigit, Nat.div_div_eq_div_mul, pow_succ'] using hfit (j + 1) (by omega)
    have hnext := ih (count - 1) (a / radix) (b / radix) (by omega) hfit'
    simp only [gridNatDigit, pow_succ', ← Nat.div_div_eq_div_mul, hdiv]
    exact hnext

theorem gridFoldPackedDigit (radix count product i : ℕ) (hRadix : 0 < radix) (hi : i < count)
    (hfit : ∀ j < count, gridNatDigit radix j product + gridNatDigit radix (count + j) product < radix) :
    gridNatDigit radix i (product % radix ^ count + product / radix ^ count) =
      gridNatDigit radix i product + gridNatDigit radix (count + i) product := by
  have hl (j : ℕ) (hj : j < count) :
      gridNatDigit radix j (product % radix ^ count) = gridNatDigit radix j product := by
    unfold gridNatDigit
    conv_lhs => rw [show count = count - 1 + 1 by omega]
    exact digit_mod product radix j (count - 1) (by omega)
  have hh (j : ℕ) : gridNatDigit radix j (product / radix ^ count) =
      gridNatDigit radix (count + j) product := by
    rw [gridNatDigit, gridNatDigit, Nat.div_div_eq_div_mul, ← pow_add]
  rw [gridNatDigit_add_of_fit radix count _ _ i hRadix hi (fun j hj => by
    rw [hl j hj, hh]; exact hfit j hj), hl i hi, hh]

end A046675

namespace A046675

open Polynomial

private noncomputable def gridHistogramPolynomial (s : Finset ℕ) (weight classOf : ℕ → ℕ)
    (count : ℕ) : ℕ[X] :=
  ∑ p ∈ s, monomial ((count - classOf p) % count) (weight p)

private theorem gridHistogramPolynomial_coeff (s : Finset ℕ) (weight classOf : ℕ → ℕ)
    (count i : ℕ) : (gridHistogramPolynomial s weight classOf count).coeff i =
      ∑ p ∈ s.filter (fun p => (count - classOf p) % count = i), weight p := by
  simp [gridHistogramPolynomial, Polynomial.coeff_monomial, Finset.sum_filter]

private theorem gridHistogramPolynomial_high (s : Finset ℕ) (weight classOf : ℕ → ℕ)
    (count i : ℕ) (hc : 0 < count) (hi : count ≤ i) :
    (gridHistogramPolynomial s weight classOf count).coeff i = 0 := by
  rw [gridHistogramPolynomial_coeff]
  apply Finset.sum_eq_zero
  intro p hp
  have he := (Finset.mem_filter.mp hp).2
  have hl := Nat.mod_lt (count - classOf p) hc
  omega

private theorem gridHistogramPolynomial_eval_one (s : Finset ℕ) (weight classOf : ℕ → ℕ)
    (count : ℕ) : (gridHistogramPolynomial s weight classOf count).eval 1 = ∑ p ∈ s, weight p := by
  change (Polynomial.evalRingHom 1) (∑ p ∈ s, monomial ((count - classOf p) % count) (weight p)) = _
  simp

def gridHistogramPack (s : Finset ℕ) (weight classOf : ℕ → ℕ) (count radixBits : ℕ) : ℕ :=
  ∑ p ∈ s, weight p <<< (radixBits * ((count - classOf p) % count))

private theorem gridHistogramPack_eq_eval (s : Finset ℕ) (weight classOf : ℕ → ℕ)
    (count radixBits : ℕ) : gridHistogramPack s weight classOf count radixBits =
      (gridHistogramPolynomial s weight classOf count).eval (2 ^ radixBits) := by
  change _ = (Polynomial.evalRingHom (2 ^ radixBits))
    (∑ p ∈ s, monomial ((count - classOf p) % count) (weight p))
  simp [gridHistogramPack, Nat.shiftLeft_eq, pow_mul]

def gridCorrelationSineValue (modulus sineGrid i : ℕ) : ℕ :=
  let residue := 5 ^ i % modulus
  sparseGridSineLower sineGrid (min residue (modulus - residue) * sineGrid / modulus)

private theorem gridCorrelationSineValue_eq (M : ℕ) [NeZero M] (sineGrid i : ℕ) :
    gridCorrelationSineValue M sineGrid i = sparseGridSineLower sineGrid
      (gridZmodFold ((5 : ZMod M) ^ i) * sineGrid / M) := by
  have hv := ZMod.val_natCast M (5 ^ i)
  unfold gridCorrelationSineValue gridZmodFold
  dsimp only
  rw [show ((5 : ZMod M) ^ i).val = 5 ^ i % M by
    simpa only [Nat.cast_pow, Nat.cast_ofNat] using hv]

private theorem sparseGridSineLower_le (sineGrid i : ℕ) (hD : 0 < sineGrid) (hi : 2 * i ≤ sineGrid) :
    sparseGridSineLower sineGrid i ≤ 1000000 := by
  have hidx : sparseGridTableIndex sineGrid sineGrid 1 i = i := by
    unfold sparseGridTableIndex sparseGridDistance
    simp only [one_mul, Nat.mod_eq_of_lt (show i < sineGrid by omega),
      min_eq_left (show i ≤ sineGrid - i by omega), Nat.mul_div_cancel _ hD]
  have hh := sparseGridSineLower_sound sineGrid sineGrid 1 i hD hD
  rw [hidx] at hh
  simp only [Nat.cast_one, mul_one] at hh
  let a := Real.pi * sparseGridPoint sineGrid i
  have hs := (sq_le_sq₀ (abs_nonneg (Real.sin a)) (show (0 : ℝ) ≤ 1 by norm_num)).mpr
    (Real.abs_sin_le_one a)
  rw [sq_abs, one_pow] at hs
  have ht : (sparseGridSineLower sineGrid i : ℝ) ≤ 1000000 := by linarith [hh.trans hs]
  exact_mod_cast ht

private theorem gridCorrelationSineValue_le (M sineGrid i : ℕ) (hM : 0 < M) (hD : 0 < sineGrid) :
    gridCorrelationSineValue M sineGrid i ≤ 1000000 := by
  let r := 5 ^ i % M
  let t := min r (M - r)
  let z := t * sineGrid / M
  have ht : 2 * t ≤ M := by
    change 2 * min r (M - r) ≤ M
    rcases le_total r (M - r) with h | h
    · rw [min_eq_left h]; omega
    · rw [min_eq_right h]; omega
  have hz : 2 * z ≤ sineGrid := by
    apply Nat.le_of_mul_le_mul_right (c := M) _ hM
    calc
      (2 * z) * M = 2 * (z * M) := by ring
      _ ≤ 2 * (t * sineGrid) := Nat.mul_le_mul_left _ (Nat.div_mul_le_self _ _)
      _ = (2 * t) * sineGrid := by ring
      _ ≤ M * sineGrid := Nat.mul_le_mul_right _ ht
      _ = _ := Nat.mul_comm _ _
  exact sparseGridSineLower_le sineGrid z hD hz

private theorem productCoeff_le_evalOne_times (f g : ℕ[X]) (upper : ℕ)
    (hg : ∀ i, g.coeff i ≤ upper) (n : ℕ) : (f * g).coeff n ≤ f.eval 1 * upper := by
  rw [Polynomial.coeff_mul, Finset.Nat.antidiagonal_eq_map, Finset.sum_map]
  change (∑ i ∈ Finset.range (n + 1), f.coeff i * g.coeff (n - i)) ≤ _
  have hpartial : (∑ i ∈ Finset.range (n + 1), f.coeff i) ≤ f.eval 1 := by
    rw [Polynomial.eval_eq_sum, Polynomial.sum]
    simp only [one_pow, mul_one]
    calc
      _ = ∑ i ∈ (Finset.range (n + 1)).filter (fun i => i ∈ f.support), f.coeff i := by
        rw [Finset.sum_filter]
        apply Finset.sum_congr rfl
        intro i _
        by_cases hi : i ∈ f.support
        · simp [hi]
        · have hzero : f.coeff i = 0 := by simpa only [mem_support_iff, not_not] using hi
          simp [hi, hzero]
      _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg
        (fun i hi => (Finset.mem_filter.mp hi).2) (fun _ _ _ => Nat.zero_le _)
  calc
    _ ≤ ∑ i ∈ Finset.range (n + 1), f.coeff i * upper :=
      Finset.sum_le_sum (fun i _ => Nat.mul_le_mul_left _ (hg (n - i)))
    _ = (∑ i ∈ Finset.range (n + 1), f.coeff i) * upper := (Finset.sum_mul _ _ _).symm
    _ ≤ _ := Nat.mul_le_mul_right _ hpartial

def correlationClassOf (modulus classBits classData p : ℕ) : ℕ :=
  readGridClass classBits classData (sparseGridDistance modulus 1 p)

def gridReadPackedDigit (radixBits index value : ℕ) : ℕ :=
  (value >>> (radixBits * index)) &&& ((1 <<< radixBits) - 1)

theorem gridReadPackedDigit_eq (radixBits index value : ℕ) :
    gridReadPackedDigit radixBits index value = (value / (2 ^ radixBits) ^ index) % 2 ^ radixBits := by
  rw [gridReadPackedDigit, Nat.shiftRight_eq_div_pow, Nat.shiftLeft_eq, one_mul,
    Nat.and_two_pow_sub_one_eq_mod, pow_mul]

def gridCorrelationPackedScore (s : Finset ℕ) (weight : ℕ → ℕ)
    (modulus sineGrid level radixBits classBits classData u : ℕ) : ℕ :=
  let count := 2 ^ level
  let classOf := correlationClassOf modulus classBits classData
  let b := classOf u
  let product := gridHistogramPack s weight classOf count radixBits *
    gridPackBinary (2 ^ radixBits) (gridCorrelationSineValue modulus sineGrid) level 0
  gridReadPackedDigit radixBits b product + gridReadPackedDigit radixBits (b + count) product

theorem gridCorrelationPackedScore_sound {M : ℕ} [NeZero M] (s : Finset ℕ) (weight : ℕ → ℕ)
    (sineGrid level radixBits classBits classData u : ℕ) (hD : 0 < sineGrid)
    (hM : M = 4 * 2 ^ level) (hperiod : (5 : ZMod M) ^ (2 ^ level) = 1)
    (hcheck : gridClassRowOk M level classBits classData = true)
    (hOddPrimes : ∀ p ∈ s, p % 2 = 1) (hOddU : u % 2 = 1)
    (hWeight : (∑ p ∈ s, weight p) * 1000000 < 2 ^ radixBits) :
    gridCorrelationPackedScore s weight M sineGrid level radixBits classBits classData u =
      sparseGridNatScore s weight M sineGrid u := by
  let classOf := correlationClassOf M classBits classData
  let b := classOf u
  let count := (2 : ℕ) ^ level
  let f := gridHistogramPolynomial s weight classOf count
  let g := gridVectorPolynomial (gridCorrelationSineValue M sineGrid) count
  have hc : 0 < count := Nat.two_pow_pos _
  have hclass (p : ℕ) (hp : p % 2 = 1) :
      classOf p < count ∧ ((p : ZMod M) = 5 ^ classOf p ∨ (p : ZMod M) = -(5 ^ classOf p)) :=
    readGridOddNumerator_class level classBits classData p hM hp hcheck
  have hfSupport (i : ℕ) (hi : count ≤ i) : f.coeff i = 0 :=
    gridHistogramPolynomial_high s weight classOf count i hc hi
  have hgSupport (i : ℕ) (hi : count ≤ i) : g.coeff i = 0 := by
    simp [g, gridVectorPolynomial_coeff, not_lt.mpr hi]
  have hgBound (i : ℕ) : g.coeff i ≤ 1000000 := by
    change (gridVectorPolynomial (gridCorrelationSineValue M sineGrid) count).coeff i ≤ _
    rw [gridVectorPolynomial_coeff]
    split_ifs
    · exact gridCorrelationSineValue_le M sineGrid i (NeZero.pos M) hD
    · omega
  have hfit (i : ℕ) : (f * g).coeff i < 2 ^ radixBits := by
    refine (productCoeff_le_evalOne_times f g 1000000 hgBound i).trans_lt ?_
    change (gridHistogramPolynomial s weight classOf count).eval 1 * 1000000 < _
    rw [gridHistogramPolynomial_eval_one]
    exact hWeight
  rw [gridCorrelationPackedScore, gridReadPackedDigit_eq, gridReadPackedDigit_eq,
    gridHistogramPack_eq_eval, gridPackBinary_eq_eval]
  exact sparseGridNatScore_eq_correlation s weight classOf sineGrid u count b (2 ^ radixBits)
    (hclass u hOddU).1 (Nat.two_pow_pos _) hperiod
    (fun p hp => (hclass p (hOddPrimes p hp)).1) (fun p hp => (hclass p (hOddPrimes p hp)).2)
    (hclass u hOddU).2 f g hfSupport hgSupport hfit
    (fun i _ => gridHistogramPolynomial_coeff s weight classOf count i)
    (fun i hi => (show g.coeff i = gridCorrelationSineValue M sineGrid i by
      simp [g, gridVectorPolynomial_coeff, hi]).trans (gridCorrelationSineValue_eq M sineGrid i))

def gridCorrelationRawProduct (s : Finset ℕ) (weight : ℕ → ℕ)
    (modulus sineGrid level radixBits classBits classData : ℕ) : ℕ :=
  gridHistogramPack s weight (correlationClassOf modulus classBits classData) (2 ^ level) radixBits *
    gridPackBinary (2 ^ radixBits) (gridCorrelationSineValue modulus sineGrid) level 0

def gridCorrelationFoldedProduct (s : Finset ℕ) (weight : ℕ → ℕ)
    (modulus sineGrid level radixBits classBits classData : ℕ) : ℕ :=
  let product := gridCorrelationRawProduct s weight modulus sineGrid level radixBits classBits classData
  let boundary := (2 ^ radixBits : ℕ) ^ (2 ^ level)
  product % boundary + product / boundary

theorem gridCorrelationFoldedDigit_eq (s : Finset ℕ) (weight : ℕ → ℕ)
    (modulus sineGrid level radixBits classBits classData b : ℕ) (hM : 0 < modulus) (hD : 0 < sineGrid)
    (hb : b < 2 ^ level) (hWeight : (∑ p ∈ s, weight p) * 1000000 < 2 ^ radixBits) :
    gridReadPackedDigit radixBits b
        (gridCorrelationFoldedProduct s weight modulus sineGrid level radixBits classBits classData) =
      gridReadPackedDigit radixBits b
        (gridCorrelationRawProduct s weight modulus sineGrid level radixBits classBits classData) +
      gridReadPackedDigit radixBits (b + 2 ^ level)
        (gridCorrelationRawProduct s weight modulus sineGrid level radixBits classBits classData) := by
  let count := (2 : ℕ) ^ level
  let radix := (2 : ℕ) ^ radixBits
  let classOf := correlationClassOf modulus classBits classData
  let f := gridHistogramPolynomial s weight classOf count
  let g := gridVectorPolynomial (gridCorrelationSineValue modulus sineGrid) count
  let product := gridCorrelationRawProduct s weight modulus sineGrid level radixBits classBits classData
  have hc : 0 < count := Nat.two_pow_pos _
  have hR : 0 < radix := Nat.two_pow_pos _
  have hfSupport (i : ℕ) (hi : count ≤ i) : f.coeff i = 0 :=
    gridHistogramPolynomial_high s weight classOf count i hc hi
  have hgSupport (i : ℕ) (hi : count ≤ i) : g.coeff i = 0 := by
    simp [g, gridVectorPolynomial_coeff, not_lt.mpr hi]
  have hgBound (i : ℕ) : g.coeff i ≤ 1000000 := by
    simp only [g, gridVectorPolynomial_coeff]
    split_ifs
    · exact gridCorrelationSineValue_le modulus sineGrid i hM hD
    · omega
  have hfit (i : ℕ) : (f * g).coeff i < radix := by
    refine (productCoeff_le_evalOne_times f g 1000000 hgBound i).trans_lt ?_
    change (gridHistogramPolynomial s weight classOf count).eval 1 * 1000000 < _
    rw [gridHistogramPolynomial_eval_one]
    exact hWeight
  have hsum : (∑ i ∈ Finset.range count, f.coeff i) = ∑ p ∈ s, weight p := by
    simp only [f, gridHistogramPolynomial_coeff]
    exact Finset.sum_fiberwise_of_maps_to (fun p _ => Finset.mem_range.mpr (Nat.mod_lt (count - classOf p) hc)) weight
  have hp : product = f.eval radix * g.eval radix := by
    change gridCorrelationRawProduct s weight modulus sineGrid level radixBits classBits classData = _
    unfold gridCorrelationRawProduct
    rw [gridHistogramPack_eq_eval, gridPackBinary_eq_eval]
  have hfits (j : ℕ) (hj : j < count) :
      gridNatDigit radix j product + gridNatDigit radix (count + j) product < radix := by
    rw [gridNatDigit, gridNatDigit, hp, Nat.add_comm count j,
      cyclicProductPacked f g radix count j hR hj hfSupport hgSupport hfit]
    refine (Finset.sum_le_sum (fun i _ => Nat.mul_le_mul_left _ (hgBound _))).trans_lt ?_
    rw [← Finset.sum_mul, hsum]
    exact hWeight
  simp only [gridReadPackedDigit_eq, gridCorrelationFoldedProduct]
  exact (gridFoldPackedDigit radix count product b hR hb hfits).trans
    (by rw [Nat.add_comm count b]; rfl)

end A046675

namespace A046675

def outerGridBatchAccept (gridLevel level j : ℕ) : Bool :=
  let factor := 2 ^ (gridLevel - level)
  decide (j % factor = 0 ∧ j / factor % 2 = 1)

def outerGridBatchScore (s : Finset ℕ) (weight : ℕ → ℕ)
    (gridLevel sineGrid radixBits level j : ℕ) : ℕ :=
  let modulus := 4 * 2 ^ level
  let data := gridGeneratedClassData level
  let divisor := 2 ^ (gridLevel - level)
  let index := correlationClassOf modulus level data (j / divisor)
  let packed := gridCorrelationFoldedProduct s weight modulus sineGrid level radixBits level data
  gridReadPackedDigit radixBits index packed

theorem outerGridBatchScore_eq (s : Finset ℕ) (weight : ℕ → ℕ)
    (gridLevel sineGrid radixBits level j : ℕ) (hD : 0 < sineGrid) (hlevel : level ≤ gridLevel)
    (hcheck : gridGeneratedClassCheck level = true) (hOdd : ∀ p ∈ s, p % 2 = 1)
    (hWeight : (∑ p ∈ s, weight p) * 1000000 < 2 ^ radixBits)
    (haccept : outerGridBatchAccept gridLevel level j = true) :
    outerGridBatchScore s weight gridLevel sineGrid radixBits level j =
      sparseGridNatScore s weight (4 * 2 ^ gridLevel) sineGrid j := by
  let modulus := 4 * 2 ^ level
  let data := gridGeneratedClassData level
  let divisor := 2 ^ (gridLevel - level)
  let u := j / divisor
  let b := correlationClassOf modulus level data u
  have hdivisor : 0 < divisor := Nat.two_pow_pos _
  have hgrid : modulus * divisor = 4 * 2 ^ gridLevel := by
    change (4 * 2 ^ level) * 2 ^ (gridLevel - level) = _
    rw [Nat.mul_assoc, ← pow_add, show level + (gridLevel - level) = gridLevel by omega]
  have hparts : j % divisor = 0 ∧ u % 2 = 1 := decide_eq_true_eq.mp haccept
  have hj : u * divisor = j := by
    have he := Nat.mod_add_div j divisor
    rw [hparts.1, zero_add, Nat.mul_comm] at he
    exact he
  have hmod : 1 < modulus := by
    change 1 < 4 * 2 ^ level
    have hp := Nat.two_pow_pos level
    omega
  letI : NeZero modulus := ⟨by omega⟩
  have hcert := Bool.and_eq_true_iff.mp hcheck
  have hperiod := gridClassPeriod_sound (M := modulus) (2 ^ level) hmod (decide_eq_true_eq.mp hcert.2)
  have hClassBound : b < 2 ^ level :=
    (readGridOddNumerator_class level level data u rfl hparts.2 hcert.1).1
  have hs := gridCorrelationPackedScore_sound (M := modulus) s weight
    sineGrid level radixBits level data u hD rfl hperiod hcert.1 hOdd hparts.2 hWeight
  change gridReadPackedDigit radixBits b
      (gridCorrelationFoldedProduct s weight modulus sineGrid level radixBits level data) = _
  rw [gridCorrelationFoldedDigit_eq _ _ _ _ _ _ _ _ _ (by omega) hD hClassBound hWeight]
  change gridCorrelationPackedScore s weight modulus sineGrid level radixBits level data u = _
  rw [hs, sparseGridNatScore, sparseGridNatScore]
  apply Finset.sum_congr rfl
  intro p hp
  rw [← hgrid, ← hj, sparseGridTableIndex_cancel_factor modulus sineGrid p u divisor hdivisor]

def outerGridScoreNeedCheck (accept : ℕ → Bool) (score : ℕ → ℕ)
    (needs : List (ℕ × ℕ)) : Bool :=
  needs.all (fun z => if accept z.1 then decide (z.2 ≤ score z.1) else true)

end A046675

namespace A046675

private def grid950PrimeList : List ℕ :=
  [
    3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67,
    71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157,
    163, 167, 173, 179, 181, 191, 193, 197, 199, 211, 223, 227, 229, 233, 239, 241, 251, 257,
    263, 269, 271, 277, 281, 283, 293, 307, 311, 313, 317, 331, 337, 347, 349, 353, 359, 367,
    373, 379, 383, 389, 397, 401, 409, 419, 421, 431, 433, 439, 443, 449, 457, 461, 463, 467,
    479, 487, 491, 499, 503, 509, 521, 523, 541, 547, 557, 563, 569, 571, 577, 587, 593, 599,
    601, 607, 613, 617, 619, 631, 641, 643, 647, 653, 659, 661, 673, 677, 683, 691, 701, 709,
    719, 727, 733, 739, 743, 751, 757, 761, 769, 773, 787, 797, 809, 811, 821, 823, 827, 829,
    839, 853, 857, 859, 863, 877, 881, 883, 887, 907, 911, 919, 929, 937, 941, 947, 953, 967,
    971, 977, 983, 991, 997, 1009, 1013, 1019, 1021, 1031, 1033, 1039, 1049, 1051, 1061, 1063, 1069, 1087,
    1091, 1093, 1097, 1103, 1109, 1117, 1123, 1129, 1151, 1153, 1163, 1171, 1181, 1187, 1193, 1201, 1213, 1217,
    1223, 1229, 1231, 1237, 1249, 1259, 1277, 1279, 1283, 1289, 1291, 1297, 1301, 1303, 1307, 1319, 1321, 1327,
    1361, 1367, 1373, 1381, 1399, 1409, 1423, 1427, 1429, 1433, 1439, 1447, 1451, 1453, 1459, 1471, 1481, 1483,
    1487, 1489, 1493, 1499, 1511, 1523, 1531, 1543, 1549, 1553, 1559, 1567, 1571, 1579, 1583, 1597, 1601, 1607,
    1609, 1613, 1619, 1621, 1627, 1637, 1657, 1663, 1667, 1669, 1693, 1697, 1699, 1709, 1721, 1723, 1733, 1741,
    1747, 1753, 1759, 1777, 1783, 1787, 1789, 1801, 1811, 1823, 1831, 1847, 1861, 1867, 1871, 1873, 1877, 1879,
    1889
  ]

def grid950PrimeSet : Finset ℕ := grid950PrimeList.toFinset

def grid950Weight (p : ℕ) : ℕ := if p ≤ 950 then 196 else 104

private def grid950PrimeCheck (p : ℕ) : Bool :=
  decide (3 ≤ p ∧ p ≤ 1900) && !(thetaSieveMask 3 1898).testBit (p - 3)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 2000000 in
private theorem grid950Primes_checked : grid950PrimeList.all grid950PrimeCheck = true := by decide +kernel

theorem grid950Primes_prime (p : ℕ) (hp : p ∈ grid950PrimeSet) : p.Prime := by
  have hm : p ∈ grid950PrimeList := by simpa [grid950PrimeSet] using hp
  have h := List.all_eq_true.mp grid950Primes_checked p hm
  change (decide (3 ≤ p ∧ p ≤ 1900) && !(thetaSieveMask 3 1898).testBit (p - 3)) = true at h
  have hbounds := decide_eq_true_eq.mp (Bool.and_eq_true_iff.mp h).1
  by_contra hnot
  have he : 3 + (p - 3) = p := by omega
  have ht := (thetaSieveMask_testBit (a := 3) (width := 1898) (i := p - 3) (by decide)).mpr
    ⟨by omega, by rwa [he]⟩
  simp [ht] at h

end A046675

namespace A046675

def grid950WidthRuns : List (ℕ × ℕ) :=
  [(2, 1), (4, 1), (8, 1), (16, 581), (8, 4), (16, 231), (8, 8), (16, 542), (8, 2), (4, 3), (2, 10), (4, 2), (8, 3), (16, 386), (8, 6), (16, 427), (8, 4), (16, 269), (8, 10), (16, 464), (8, 6), (16, 895), (8, 4), (16, 272)]

def grid950Widths : List ℕ := outerGridRleWidths grid950WidthRuns

def grid950Needs : List (ℕ × ℕ) := outerGridEndpointNeeds 36166920264 131072 3163 34 grid950Widths

def grid950BatchAccept (level j : ℕ) : Bool :=
  let factor := 2 ^ (15 - level)
  decide (j % factor = 0 ∧ j / factor % 2 = 1)

def grid950BatchFallback (j : ℕ) : Bool :=
  !((List.range 11).any fun k => grid950BatchAccept (k + 1) j)

def grid950BatchDirectScore : ℕ → ℕ := sparseGridNatScore grid950PrimeSet grid950Weight 131072 65536

def grid950BatchPackedScore (level j : ℕ) : ℕ :=
  let modulus := 4 * 2 ^ level
  let data := gridGeneratedClassData level
  let divisor := 2 ^ (15 - level)
  let index := correlationClassOf modulus level data (j / divisor)
  let packed := gridCorrelationFoldedProduct grid950PrimeSet grid950Weight modulus 65536 level 36 level data
  gridReadPackedDigit 36 index packed

def grid950BatchCheck (level : ℕ) : Bool :=
  outerGridNeedCheck (grid950BatchAccept level) (grid950BatchPackedScore level) grid950Needs

def grid950FallbackCheck : Bool :=
  outerGridNeedCheck grid950BatchFallback grid950BatchDirectScore grid950Needs

set_option maxRecDepth 12000 in
private theorem grid950BatchNoTwo : 2 ∉ grid950PrimeSet := by decide +kernel

set_option maxRecDepth 12000 in
private theorem grid950BatchWeightFits :
    (∑ p ∈ grid950PrimeSet, grid950Weight p) * 1000000 < 2 ^ 36 := by decide +kernel

theorem grid950BatchPackedScore_eq (level j : ℕ) (hlo : 0 < level) (hhi : level ≤ 11)
    (haccept : grid950BatchAccept level j = true) :
    grid950BatchPackedScore level j = grid950BatchDirectScore j := by
  have hodd (p : ℕ) (hp : p ∈ grid950PrimeSet) : p % 2 = 1 := by
    have ht : p ≠ 2 := fun he => grid950BatchNoTwo (he ▸ hp)
    exact Nat.odd_iff.mp ((grid950Primes_prime p hp).odd_of_ne_two ht)
  exact outerGridBatchScore_eq grid950PrimeSet grid950Weight 15 65536 36 level j
    (by decide) (by omega) (gridGeneratedClass_8192 level hlo hhi) hodd grid950BatchWeightFits haccept

theorem grid950Needs_of_batches (hpack : ∀ level, 0 < level → level ≤ 11 → grid950BatchCheck level = true)
    (hDirect : grid950FallbackCheck = true) :
    ∀ need ∈ grid950Needs, 1000 * need.2 ^ 2 ≤ grid950BatchDirectScore need.1 := by
  intro z hz
  by_cases h : (List.range 11).any (fun k => grid950BatchAccept (k + 1) z.1) = true
  · obtain ⟨k, hk, ha⟩ := List.any_eq_true.mp h
    have hk' := List.mem_range.mp hk
    have hcheck := List.all_eq_true.mp (hpack (k + 1) (by omega) (by omega)) z hz
    change (if grid950BatchAccept (k + 1) z.1 then
      decide (1000 * z.2 ^ 2 ≤ grid950BatchPackedScore (k + 1) z.1) else true) = true at hcheck
    rw [if_pos ha, decide_eq_true_eq, grid950BatchPackedScore_eq (k + 1) z.1 (by omega) (by omega) ha] at hcheck
    exact hcheck
  · have ha : grid950BatchFallback z.1 = true := by simp [grid950BatchFallback, h]
    have hcheck := List.all_eq_true.mp hDirect z hz
    change (if grid950BatchFallback z.1 then
      decide (1000 * z.2 ^ 2 ≤ grid950BatchDirectScore z.1) else true) = true at hcheck
    rwa [if_pos ha, decide_eq_true_eq] at hcheck

end A046675

namespace A046675

set_option maxRecDepth 50000 in
set_option maxHeartbeats 6000000 in
theorem grid950Batch1_checked : grid950BatchCheck 1 = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 6000000 in
theorem grid950Batch2_checked : grid950BatchCheck 2 = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 6000000 in
theorem grid950Batch3_checked : grid950BatchCheck 3 = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 6000000 in
theorem grid950Batch4_checked : grid950BatchCheck 4 = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 6000000 in
theorem grid950Batch5_checked : grid950BatchCheck 5 = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 6000000 in
theorem grid950Batch6_checked : grid950BatchCheck 6 = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 6000000 in
theorem grid950Batch7_checked : grid950BatchCheck 7 = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 6000000 in
theorem grid950Batch8_checked : grid950BatchCheck 8 = true := by decide +kernel

end A046675

namespace A046675

set_option maxRecDepth 50000 in
set_option maxHeartbeats 6000000 in
theorem grid950Batch9_checked : grid950BatchCheck 9 = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 6000000 in
theorem grid950Batch10_checked : grid950BatchCheck 10 = true := by decide +kernel

end A046675

namespace A046675

set_option maxRecDepth 50000 in
set_option maxHeartbeats 6000000 in
theorem grid950Batch11_checked : grid950BatchCheck 11 = true := by decide +kernel

end A046675

namespace A046675

set_option maxRecDepth 50000 in
set_option maxHeartbeats 6000000 in
theorem grid950Fallback_checked : grid950FallbackCheck = true := by decide +kernel

end A046675

namespace A046675

theorem grid950AllNeeds_checked : ∀ z ∈ grid950Needs, 1000 * z.2 ^ 2 ≤ grid950BatchDirectScore z.1 := by
  apply grid950Needs_of_batches _ grid950Fallback_checked
  intro level hlo hhi
  have h : level = 1 ∨ level = 2 ∨ level = 3 ∨ level = 4 ∨ level = 5 ∨ level = 6 ∨ level = 7 ∨ level = 8 ∨ level = 9 ∨ level = 10 ∨ level = 11 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact grid950Batch1_checked
  · exact grid950Batch2_checked
  · exact grid950Batch3_checked
  · exact grid950Batch4_checked
  · exact grid950Batch5_checked
  · exact grid950Batch6_checked
  · exact grid950Batch7_checked
  · exact grid950Batch8_checked
  · exact grid950Batch9_checked
  · exact grid950Batch10_checked
  · exact grid950Batch11_checked

set_option maxRecDepth 20000 in
theorem grid950Widths_end : 34 + grid950Widths.sum = 65536 := by decide +kernel

end A046675

namespace A046675

open Real Finset

def contourGridWeight (j p : ℕ) : ℕ :=
  if p ≤ j then 196 else if p ≤ 2*j then 104 else if p ≤ 3*j then 45 else 17

private theorem odds_ge_band {Y : ℝ} (hY : 0 < Y) (p k : ℕ) (h : (p : ℝ) ≤ k*Y) :
    (25/68 : ℝ)^k ≤ saddleOdds Y p := by
  have he : (25/68 : ℝ) ≤ Real.exp (-1) := by
    rw [Real.exp_neg, show (25/68 : ℝ) = (68/25 : ℝ)⁻¹ by norm_num]
    exact (inv_le_inv₀ (by norm_num) (Real.exp_pos _)).2 (by linarith [Real.exp_one_lt_d9])
  calc
    _ ≤ Real.exp (-1)^k := pow_le_pow_left₀ (by positivity) he k
    _ = Real.exp (-(k : ℝ)) := by rw [← Real.exp_nat_mul]; congr 1; ring
    _ ≤ _ := Real.exp_le_exp.mpr ((le_div_iff₀ hY).mpr (by linarith))

private theorem contourWeight_in_band {Y : ℝ} (hY : 0 < Y) (p : ℕ) (hp : 0 < p)
    (k w : ℕ) (h : (p:ℝ) ≤ k*Y)
    (hw : (w:ℝ)/1000 ≤ logisticWeight ((25/68 : ℝ)^k)) :
    (w:ℝ)/1000 ≤ logisticWeight (saddleOdds Y p) :=
  hw.trans (logisticWeight_mono (by positivity) (odds_ge_band hY p k h)
    (saddleOdds_lt_one hY hp).le)

theorem contourGridWeight_le {Y : ℝ} (j p : ℕ) (hj : 0 < j) (hjY : (j:ℝ) ≤ Y)
    (hp : 0 < p) (hc : p ≤ 4*j) :
    (contourGridWeight j p : ℝ)/1000 ≤ logisticWeight (saddleOdds Y p) := by
  unfold contourGridWeight
  have hY : 0 < Y := (by exact_mod_cast hj : 0 < (j:ℝ)).trans_le hjY
  split
  · exact contourWeight_in_band hY p hp 1 196 (by
      have h : (p:ℝ) ≤ j := by exact_mod_cast ‹p ≤ j›
      push_cast
      linarith) (by norm_num [logisticWeight])
  · split
    · exact contourWeight_in_band hY p hp 2 104 (by
        have h : (p:ℝ) ≤ 2*(j:ℝ) := by exact_mod_cast ‹p ≤ 2*j›
        push_cast
        linarith) (by norm_num [logisticWeight])
    · split
      · exact contourWeight_in_band hY p hp 3 45 (by
          have h : (p:ℝ) ≤ 3*(j:ℝ) := by exact_mod_cast ‹p ≤ 3*j›
          push_cast
          linarith) (by norm_num [logisticWeight])
      · exact contourWeight_in_band hY p hp 4 17 (by
          have h : (p:ℝ) ≤ 4*(j:ℝ) := by exact_mod_cast hc
          push_cast
          linarith) (by norm_num [logisticWeight])

theorem outerGridDamp_of_norm_at (j : ℕ) (E : ℚ) (R : ℝ) (hj : 0 < j) (hR : 0 ≤ R)
    (hE : (E:ℝ) ≤ 2*R^2)
    (parts : Finset ℕ) (weight : ℕ → ℕ)
    (hprime : ∀ p ∈ parts, p.Prime ∧ 2 < p ∧ p ≤ 4*j)
    (hweight : ∀ p ∈ parts, weight p ≤ contourGridWeight j p)
    {Y : ℝ} (hjY : (j:ℝ) ≤ Y) (N : ℕ) (hN : 4*(j:ℝ) ≤ N) (θ : ℝ)
    (hNorm : R ≤ sparseGridNorm (sparseGridPrimeWeight parts weight) (sparseGridPrimeFrequency parts)
      (|θ|/(2*Real.pi))) :
    Real.exp (saddleLog Y N θ).re ≤ Real.exp (-(E:ℝ)) := by
  have hY : 0 < Y := (by exact_mod_cast hj : 0 < (j:ℝ)).trans_le hjY
  let α : ℝ := |θ|/(2*Real.pi)
  have hn : ∑ p : parts, sparseGridPrimeWeight parts weight p *
      Real.sin (sparseGridPrimeFrequency parts p * α)^2 ≥ 0 :=
    Finset.sum_nonneg (by intro p _; unfold sparseGridPrimeWeight; positivity)
  have hsum : R^2 ≤ ∑ p ∈ parts, (weight p:ℝ)/1000 * Real.sin ((p:ℝ)*θ/2)^2 := by
    have h := pow_le_pow_left₀ hR hNorm 2
    unfold sparseGridNorm at h
    rw [Real.sq_sqrt hn] at h
    simp only [sparseGridPrimeWeight, sparseGridPrimeFrequency] at h
    rw [Finset.sum_coe_sort parts (fun p : ℕ => (weight p:ℝ)/1000 * Real.sin (Real.pi*(p:ℝ)*α)^2)] at h
    refine h.trans_eq ?_
    refine Finset.sum_congr rfl fun p _ => ?_
    have he : Real.pi*(p:ℝ)*α = (p:ℝ)*|θ|/2 := by dsimp [α]; field_simp
    rw [he]
    rcases le_total θ 0 with hθ | hθ
    · rw [abs_of_nonpos hθ, mul_neg, neg_div, Real.sin_neg, neg_sq]
    · rw [abs_of_nonneg hθ]
  have hsub : parts ⊆ oddPrimes N := by
    intro p hp
    have hp' := hprime p hp
    have hpR : (p:ℝ) ≤ 4*(j:ℝ) := by exact_mod_cast hp'.2.2
    exact oddPrimes_mem_iff.mpr ⟨by exact_mod_cast hpR.trans hN,hp'.1,hp'.2.1⟩
  let w := fun p : ℕ => logisticWeight (saddleOdds Y p) * Real.sin ((p:ℝ)*θ/2)^2
  have hu : R^2 ≤ ∑ p ∈ oddPrimes N, w p := by
    refine hsum.trans ((Finset.sum_le_sum ?_).trans
      (Finset.sum_le_sum_of_subset_of_nonneg hsub (fun p _ _ => by have := saddleOdds_nonneg Y p; dsimp [w,logisticWeight]; positivity)))
    intro p hp
    have hwt : (weight p:ℝ)/1000 ≤ (contourGridWeight j p:ℝ)/1000 :=
      div_le_div_of_nonneg_right (by exact_mod_cast hweight p hp) (by norm_num)
    have hwp := contourGridWeight_le j p hj hjY (hprime p hp).1.pos (hprime p hp).2.2
    exact mul_le_mul_of_nonneg_right (hwt.trans hwp) (sq_nonneg _)
  have h := exp_re_centeredTiltedLog_le (oddPrimes N) (saddleOdds Y) (fun p : ℕ => (p:ℝ))
    (tiltedMean (oddPrimes N) (saddleOdds Y) (fun p : ℕ => (p:ℝ))) θ
    (fun p _ => saddleOdds_nonneg Y p)
    (fun p hp => saddleOdds_lt_one hY (oddPrimes_mem_iff.mp hp).2.1.pos)
  have he : (∑ p ∈ oddPrimes N, -2 * (saddleOdds Y p / (1+saddleOdds Y p)) *
      (1-saddleOdds Y p/(1+saddleOdds Y p))*Real.sin ((p:ℝ)*θ/2)^2) =
      -2 * ∑ p ∈ oddPrimes N, w p := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun p _ => ?_
    dsimp [w,logisticWeight]
    have hq := saddleOdds_nonneg Y p
    field_simp
    <;> ring
  rw [he] at h
  refine h.trans (Real.exp_le_exp.mpr ?_)
  linarith only [hE,hu]

theorem sparseGridNorm_mono_of_cutoff (S : Finset ℕ) (w : ℕ → ℕ)
    (P : ℕ) (hS : ∀ p ∈ S, p ≤ P) {a b : ℝ}
    (ha : 0 ≤ a) (hab : a ≤ b) (hb : (P : ℝ)*b ≤ 1/2) :
    sparseGridNorm (sparseGridPrimeWeight S w) (sparseGridPrimeFrequency S) a ≤
      sparseGridNorm (sparseGridPrimeWeight S w) (sparseGridPrimeFrequency S) b := by
  unfold sparseGridNorm
  refine Real.sqrt_le_sqrt (Finset.sum_le_sum ?_)
  intro p _
  have hP : (p.1 : ℝ) ≤ P := by exact_mod_cast hS p.1 p.property
  have h₁ : 0 ≤ Real.pi*(p.1:ℝ)*a := by positivity
  have h₂ : Real.pi*(p.1:ℝ)*a ≤ Real.pi*(p.1:ℝ)*b :=
    mul_le_mul_of_nonneg_left hab (by positivity)
  have h₃ : Real.pi*(p.1:ℝ)*b ≤ Real.pi/2 := by
    rw [mul_assoc, show Real.pi/2 = Real.pi*(1/2) by ring]
    exact mul_le_mul_of_nonneg_left
      ((mul_le_mul_of_nonneg_right hP (ha.trans hab)).trans hb) Real.pi_pos.le
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀
    (Real.sin_nonneg_of_nonneg_of_le_pi h₁ (h₂.trans (h₃.trans (by linarith [Real.pi_pos]))))
    (Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith [Real.pi_pos]) h₃ h₂) 2)
    (by unfold sparseGridPrimeWeight; positivity)

theorem outerGridEvidence_of_norm (j : ℕ) (E : ℚ) (R : ℝ) (hj : 0 < j) (hR : 0 ≤ R)
    (hE : (E:ℝ) ≤ 2*R^2) (parts : Finset ℕ) (weight : ℕ → ℕ)
    (hprime : ∀ p ∈ parts, p.Prime ∧ 2 < p ∧ p ≤ 4*j)
    (hweight : ∀ p ∈ parts, weight p ≤ contourGridWeight j p)
    (hnorm : ∀ α : ℝ, 1/(4*(j:ℝ)) ≤ α → α ≤ 1/2 →
      R ≤ sparseGridNorm (sparseGridPrimeWeight parts weight) (sparseGridPrimeFrequency parts) α) :
    OuterGridEvidence j E := by
  intro Y hjY N hN θ hlo hhi
  have hαlo : 1/(4*(j:ℝ)) ≤ |θ|/(2*Real.pi) := by
    have hJ : 0 < (j:ℝ) := by exact_mod_cast hj
    have he : 1/(4*(j:ℝ))*(2*Real.pi) = Real.pi/(2*(j:ℝ)) := by field_simp <;> ring
    apply (le_div_iff₀ (by positivity)).mpr
    rwa [he]
  have hαhi : |θ|/(2*Real.pi) ≤ 1/2 := (div_le_iff₀ (by positivity)).mpr (by linarith)
  exact outerGridDamp_of_norm_at j E R hj hR hE parts weight hprime hweight
    hjY N hN θ (hnorm _ hαlo hαhi)

end A046675

namespace A046675

theorem outerGridRequiredRoot_margin (V G T lo width : ℕ) (hG : 0 < G) :
    sparseGridMargin V G T lo (lo + width)
      (outerGridRequiredRoot V G T width) (outerGridRequiredRoot V G T width) = true := by
  let A := (22000 * width)^2 * V
  let B := 1000 * (14 * G)^2
  have hB : 0 < B := by dsimp [B]; positivity
  have hlt := Nat.lt_succ_sqrt (A / B)
  have hsq : A < B * ((A / B).sqrt + 1)^2 := by
    rw [Nat.mul_comm B]
    apply (Nat.div_lt_iff_lt_mul hB).mp
    simpa only [pow_two] using hlt
  unfold sparseGridMargin outerGridRequiredRoot
  rw [min_self, Nat.add_sub_cancel_left]
  apply decide_eq_true_eq.mpr
  constructor
  · omega
  · change (22 * 1000)^2 * V * width^2 ≤ B * (T + (A / B).sqrt + 1 - T)^2
    rw [show T + (A / B).sqrt + 1 - T = (A / B).sqrt + 1 by omega]
    have he : (22 * 1000)^2 * V * width^2 = A := by dsimp [A]; ring
    rw [he]
    exact hsq.le

theorem outerGridWidths_sound (V G T lo : ℕ) (hG : 0 < G) (widths : List ℕ)
    (hne : widths ≠ []) (S : Finset ℕ) (weight : ℕ → ℕ) (D : ℕ) (hD : 0 < D)
    (hV : sparseGridNatVariance S weight ≤ V)
    (hchecks : ∀ point ∈ outerGridEndpointNeeds V G T lo widths,
      1000*point.2^2 ≤ sparseGridNatScore S weight G D point.1)
    {α : ℝ} (hl : sparseGridPoint G lo ≤ α)
    (hr : α ≤ sparseGridPoint G (lo + widths.sum)) :
    (T:ℝ)/1000 ≤ sparseGridNorm (sparseGridPrimeWeight S weight) (sparseGridPrimeFrequency S) α := by
  have hsample (j r : ℕ) (h : 1000*r^2 ≤ sparseGridNatScore S weight G D j) :
      (r:ℝ)/1000 ≤ sparseGridNorm (sparseGridPrimeWeight S weight) (sparseGridPrimeFrequency S)
        (sparseGridPoint G j) := by
    have hroot : r ≤ sparseGridSampleRoot S weight G D j := by
      unfold sparseGridSampleRoot
      apply Nat.le_sqrt.mpr
      apply (Nat.le_div_iff_mul_le (by decide : 0 < 1000)).mpr
      simpa [pow_two, Nat.mul_comm, Nat.mul_left_comm, Nat.mul_assoc] using h
    exact (div_le_div_of_nonneg_right (by exact_mod_cast hroot) (by norm_num)).trans
      (sparseGridSampleRoot_sound S weight G D j hG hD)
  induction widths generalizing lo with
  | nil => exact (hne rfl).elim
  | cons width rest ih =>
    let r := outerGridRequiredRoot V G T width
    by_cases hm : α ≤ sparseGridPoint G (lo + width)
    · apply sparseGridMargin_sound (sparseGridPrimeWeight S weight) (sparseGridPrimeFrequency S)
        (fun p => by unfold sparseGridPrimeWeight; positivity)
        V G T lo (lo + width) r r hG (by omega)
        (sparseGridNatVariance_sound S weight V hV) ?_ ?_
        (outerGridRequiredRoot_margin V G T lo width hG) hl hm
      · apply hsample
        exact hchecks (lo,r) (by simp [outerGridEndpointNeeds,r])
      · apply hsample
        exact hchecks (lo+width,r) (by simp [outerGridEndpointNeeds,r])
    · have hne' : rest ≠ [] := by
        intro he
        apply hm
        simpa [he] using hr
      refine ih (lo + width) hne' ?_ (not_le.mp hm).le ?_
      · intro point hp
        exact hchecks point (by simp [outerGridEndpointNeeds,hp])
      · simpa only [List.sum_cons, Nat.add_assoc] using hr

theorem outerGridEvidence_of_rle (j : ℕ) (E : ℚ) (V G D T lo : ℕ)
    (widthRuns : List (ℕ×ℕ))
    (hj : 0 < j) (hG : 0 < G) (hD : 0 < D)
    (hR : (E:ℝ) ≤ 2*((T:ℝ)/1000)^2)
    (hlo : sparseGridPoint G lo ≤ 1/(4*(j:ℝ)))
    (hhi : (1:ℝ)/2 ≤ sparseGridPoint G (lo + (outerGridRleWidths widthRuns).sum))
    (hne : outerGridRleWidths widthRuns ≠ [])
    (S : Finset ℕ) (weight : ℕ → ℕ)
    (hprime : ∀ p ∈ S, p.Prime ∧ 2 < p ∧ p ≤ 4*j)
    (hweight : ∀ p ∈ S, weight p ≤ contourGridWeight j p)
    (hV : sparseGridNatVariance S weight ≤ V)
    (hchecks : ∀ point ∈ outerGridEndpointNeeds V G T lo (outerGridRleWidths widthRuns),
      1000*point.2^2 ≤ sparseGridNatScore S weight G D point.1) :
    OuterGridEvidence j E := by
  refine outerGridEvidence_of_norm j E ((T:ℝ)/1000) hj (by positivity) hR S weight
    hprime hweight ?_
  intro α ha hb
  exact outerGridWidths_sound V G T lo hG _ hne S weight D hD hV hchecks
    (hlo.trans ha) (hb.trans hhi)

end A046675

namespace A046675

set_option maxRecDepth 20000 in
theorem grid950RleVariance : sparseGridNatVariance grid950PrimeSet grid950Weight ≤ 36166920264 := by
  decide +kernel

private theorem grid950RleSizes : ∀ p : grid950PrimeSet, 2 < p.1 ∧ p.1 ≤ 1900 := by
  decide +kernel

set_option maxRecDepth 20000 in
theorem grid950FullRleEvidence : OuterGridEvidence 950 20 := by
  refine outerGridEvidence_of_rle 950 20 36166920264 131072 65536 3163 34 grid950WidthRuns
    (by decide) (by decide) (by decide) (by norm_num) (by norm_num [sparseGridPoint])
    ?_ (by decide) grid950PrimeSet grid950Weight ?_ ?_ grid950RleVariance grid950AllNeeds_checked
  · change (1:ℝ)/2 ≤ sparseGridPoint 131072 (34 + grid950Widths.sum)
    rw [grid950Widths_end]
    norm_num [sparseGridPoint]
  · intro p hp
    have H := grid950RleSizes ⟨p,hp⟩
    exact ⟨grid950Primes_prime p hp,H.1,H.2.trans (by decide)⟩
  · intro p hp
    have H : p ≤ 2*950 := (grid950RleSizes ⟨p,hp⟩).2
    simp [grid950Weight,contourGridWeight,H]

end A046675

namespace A046675

end A046675

namespace A046675

def outerGridOddPrimeSet (bound : ℕ) : Finset ℕ :=
  ((Finset.range (bound - 2)).filter
    (fun i => (thetaSieveMask 3 (bound - 2)).testBit i = false)).map
      ⟨fun i => 3 + i, fun _ _ h => Nat.add_left_cancel h⟩

theorem mem_outerGridOddPrimeSet {bound p : ℕ} :
    p ∈ outerGridOddPrimeSet bound ↔ 3 ≤ p ∧ p ≤ bound ∧ p.Prime := by
  rw [outerGridOddPrimeSet, Finset.mem_map]
  constructor
  · rintro ⟨i, hi, rfl⟩
    rw [Finset.mem_filter, Finset.mem_range] at hi
    change 3 ≤ 3 + i ∧ 3 + i ≤ bound ∧ (3 + i).Prime
    refine ⟨by omega, by omega, ?_⟩
    by_contra hp
    have ht := (thetaSieveMask_testBit (a := 3) (width := bound - 2) (i := i) (by decide)).mpr
      ⟨hi.1, hp⟩
    simp [ht] at hi
  · rintro ⟨hlo, hhi, hp⟩
    let i := p - 3
    have he : 3 + i = p := by omega
    refine ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), ?_⟩, he⟩
    cases h : (thetaSieveMask 3 (bound - 2)).testBit i
    · rfl
    · have hn := ((thetaSieveMask_testBit (a := 3) (width := bound - 2) (i := i) (by decide)).mp h).2
      exact (hn (by simpa only [he] using hp)).elim

end A046675

namespace A046675

def outerGridCurvatureRequiredScore (variance grid target width : ℕ) : ℕ :=
  let denominator := 49 * grid ^ 2
  let numerator := 121000000 * variance * width ^ 2
  1000 * target ^ 2 + (numerator + denominator - 1) / denominator

def outerGridCurvatureEndpointNeeds (variance grid target : ℕ) : ℕ → List ℕ → List (ℕ × ℕ)
  | _, [] => []
  | lo, width :: widths =>
    let hi := lo + width
    let score := outerGridCurvatureRequiredScore variance grid target width
    (lo, score) :: (hi, score) :: outerGridCurvatureEndpointNeeds variance grid target hi widths

end A046675

namespace A046675

def grid1024CurvaturePrimes : Finset ℕ := outerGridOddPrimeSet 2048

def grid1024CurvatureWeight (p : ℕ) : ℕ := if p ≤ 1024 then 196 else 104

def grid1024CurvatureRuns : List (ℕ × ℕ) := [(16, 2), (32, 679), (16, 6), (32, 1364)]

def grid1024CurvatureNeeds : List (ℕ × ℕ) :=
  outerGridCurvatureEndpointNeeds 44878187988 131072 3241 32 (outerGridRleWidths grid1024CurvatureRuns)

def grid1024CurvatureDirectScore : ℕ → ℕ :=
  sparseGridNatScore grid1024CurvaturePrimes grid1024CurvatureWeight 131072 65536

def grid1024CurvatureBatchCheck (level : ℕ) : Bool :=
  outerGridScoreNeedCheck (outerGridBatchAccept 15 level)
    (outerGridBatchScore grid1024CurvaturePrimes grid1024CurvatureWeight 15 65536 40 level)
    grid1024CurvatureNeeds

def grid1024CurvatureFallbackAccept (j : ℕ) : Bool :=
  !((List.range 11).any fun k => outerGridBatchAccept 15 (k + 1) j)

def grid1024CurvatureFallbackCheck : Bool :=
  outerGridScoreNeedCheck grid1024CurvatureFallbackAccept grid1024CurvatureDirectScore grid1024CurvatureNeeds

theorem grid1024CurvatureOdd (p : ℕ) (hp : p ∈ grid1024CurvaturePrimes) : p % 2 = 1 := by
  obtain ⟨hl, _, hprime⟩ := mem_outerGridOddPrimeSet.mp hp
  exact Nat.odd_iff.mp (hprime.odd_of_ne_two (by omega))

set_option maxRecDepth 18000 in
theorem grid1024CurvatureWeightFits :
    (∑ p ∈ grid1024CurvaturePrimes, grid1024CurvatureWeight p) * 1000000 < 2 ^ 40 := by decide +kernel

set_option maxRecDepth 18000 in
theorem grid1024CurvatureVariance :
    sparseGridNatVariance grid1024CurvaturePrimes grid1024CurvatureWeight ≤ 44878187988 := by decide +kernel

set_option maxRecDepth 18000 in
theorem grid1024CurvatureEnd : 32 + (outerGridRleWidths grid1024CurvatureRuns).sum = 65536 := by decide +kernel

end A046675

namespace A046675

set_option maxRecDepth 50000 in
set_option maxHeartbeats 6000000 in
theorem grid1024CurvatureBatch1 : grid1024CurvatureBatchCheck 1 = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 6000000 in
theorem grid1024CurvatureBatch2 : grid1024CurvatureBatchCheck 2 = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 6000000 in
theorem grid1024CurvatureBatch3 : grid1024CurvatureBatchCheck 3 = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 6000000 in
theorem grid1024CurvatureBatch4 : grid1024CurvatureBatchCheck 4 = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 6000000 in
theorem grid1024CurvatureBatch5 : grid1024CurvatureBatchCheck 5 = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 6000000 in
theorem grid1024CurvatureBatch6 : grid1024CurvatureBatchCheck 6 = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 6000000 in
theorem grid1024CurvatureBatch7 : grid1024CurvatureBatchCheck 7 = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 6000000 in
theorem grid1024CurvatureBatch8 : grid1024CurvatureBatchCheck 8 = true := by decide +kernel

end A046675

namespace A046675

set_option maxRecDepth 50000 in
set_option maxHeartbeats 6000000 in
theorem grid1024CurvatureBatch9 : grid1024CurvatureBatchCheck 9 = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 6000000 in
theorem grid1024CurvatureBatch10 : grid1024CurvatureBatchCheck 10 = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 6000000 in
theorem grid1024CurvatureBatch11 : grid1024CurvatureBatchCheck 11 = true := by decide +kernel

end A046675

namespace A046675

set_option maxRecDepth 50000 in
set_option maxHeartbeats 6000000 in
theorem grid1024CurvatureFallback_checked : grid1024CurvatureFallbackCheck = true := by decide +kernel

end A046675

namespace A046675

theorem grid1024CurvatureBatches_checked (level : ℕ) (hlo : 0 < level) (hhi : level ≤ 11) :
    grid1024CurvatureBatchCheck level = true := by
  have hl : level = 1 ∨ level = 2 ∨ level = 3 ∨ level = 4 ∨ level = 5 ∨ level = 6 ∨ level = 7 ∨ level = 8 ∨ level = 9 ∨ level = 10 ∨ level = 11 := by omega
  rcases hl with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact grid1024CurvatureBatch1
  · exact grid1024CurvatureBatch2
  · exact grid1024CurvatureBatch3
  · exact grid1024CurvatureBatch4
  · exact grid1024CurvatureBatch5
  · exact grid1024CurvatureBatch6
  · exact grid1024CurvatureBatch7
  · exact grid1024CurvatureBatch8
  · exact grid1024CurvatureBatch9
  · exact grid1024CurvatureBatch10
  · exact grid1024CurvatureBatch11

end A046675

namespace A046675

def grid2048CurvaturePrimes : Finset ℕ := outerGridOddPrimeSet 4096

def grid2048CurvatureWeight (p : ℕ) : ℕ := if p ≤ 2048 then 196 else 104

def grid2048CurvatureRuns : List (ℕ × ℕ) := [(32, 1363), (16, 4), (32, 2730)]

def grid2048CurvatureNeeds : List (ℕ × ℕ) :=
  outerGridCurvatureEndpointNeeds 333416266792 262144 3675 32 (outerGridRleWidths grid2048CurvatureRuns)

def grid2048CurvatureDirectScore : ℕ → ℕ :=
  sparseGridNatScore grid2048CurvaturePrimes grid2048CurvatureWeight 262144 65536

def grid2048CurvatureBatchCheck (level : ℕ) : Bool :=
  outerGridScoreNeedCheck (outerGridBatchAccept 16 level)
    (outerGridBatchScore grid2048CurvaturePrimes grid2048CurvatureWeight 16 65536 40 level)
    grid2048CurvatureNeeds

def grid2048CurvatureFallbackAccept (j : ℕ) : Bool :=
  !((List.range 11).any fun k => outerGridBatchAccept 16 (k + 1) j)

def grid2048CurvatureFallbackCheck : Bool :=
  outerGridScoreNeedCheck grid2048CurvatureFallbackAccept grid2048CurvatureDirectScore grid2048CurvatureNeeds

theorem grid2048CurvatureOdd (p : ℕ) (hp : p ∈ grid2048CurvaturePrimes) : p % 2 = 1 := by
  obtain ⟨hl, _, hprime⟩ := mem_outerGridOddPrimeSet.mp hp
  exact Nat.odd_iff.mp (hprime.odd_of_ne_two (by omega))

set_option maxRecDepth 18000 in
theorem grid2048CurvatureWeightFits :
    (∑ p ∈ grid2048CurvaturePrimes, grid2048CurvatureWeight p) * 1000000 < 2 ^ 40 := by decide +kernel

set_option maxRecDepth 18000 in
theorem grid2048CurvatureVariance :
    sparseGridNatVariance grid2048CurvaturePrimes grid2048CurvatureWeight ≤ 333416266792 := by decide +kernel

set_option maxRecDepth 18000 in
theorem grid2048CurvatureEnd : 32 + (outerGridRleWidths grid2048CurvatureRuns).sum = 131072 := by decide +kernel

end A046675

namespace A046675

set_option maxRecDepth 50000 in
set_option maxHeartbeats 6000000 in
theorem grid2048CurvatureBatch1 : grid2048CurvatureBatchCheck 1 = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 6000000 in
theorem grid2048CurvatureBatch2 : grid2048CurvatureBatchCheck 2 = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 6000000 in
theorem grid2048CurvatureBatch3 : grid2048CurvatureBatchCheck 3 = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 6000000 in
theorem grid2048CurvatureBatch4 : grid2048CurvatureBatchCheck 4 = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 6000000 in
theorem grid2048CurvatureBatch5 : grid2048CurvatureBatchCheck 5 = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 6000000 in
theorem grid2048CurvatureBatch6 : grid2048CurvatureBatchCheck 6 = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 6000000 in
theorem grid2048CurvatureBatch7 : grid2048CurvatureBatchCheck 7 = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 6000000 in
theorem grid2048CurvatureBatch8 : grid2048CurvatureBatchCheck 8 = true := by decide +kernel

end A046675

namespace A046675

set_option maxRecDepth 50000 in
set_option maxHeartbeats 6000000 in
theorem grid2048CurvatureBatch9 : grid2048CurvatureBatchCheck 9 = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 6000000 in
theorem grid2048CurvatureBatch10 : grid2048CurvatureBatchCheck 10 = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 6000000 in
theorem grid2048CurvatureBatch11 : grid2048CurvatureBatchCheck 11 = true := by decide +kernel

end A046675

namespace A046675

set_option maxRecDepth 50000 in
set_option maxHeartbeats 6000000 in
theorem grid2048CurvatureFallback_checked : grid2048CurvatureFallbackCheck = true := by decide +kernel

end A046675

namespace A046675

theorem grid2048CurvatureBatches_checked (level : ℕ) (hlo : 0 < level) (hhi : level ≤ 11) :
    grid2048CurvatureBatchCheck level = true := by
  have hl : level = 1 ∨ level = 2 ∨ level = 3 ∨ level = 4 ∨ level = 5 ∨ level = 6 ∨ level = 7 ∨ level = 8 ∨ level = 9 ∨ level = 10 ∨ level = 11 := by omega
  rcases hl with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact grid2048CurvatureBatch1
  · exact grid2048CurvatureBatch2
  · exact grid2048CurvatureBatch3
  · exact grid2048CurvatureBatch4
  · exact grid2048CurvatureBatch5
  · exact grid2048CurvatureBatch6
  · exact grid2048CurvatureBatch7
  · exact grid2048CurvatureBatch8
  · exact grid2048CurvatureBatch9
  · exact grid2048CurvatureBatch10
  · exact grid2048CurvatureBatch11

end A046675

namespace A046675

open Real Set Finset

private theorem concave_sine_sq_sub_sq (k : ℝ) :
    ConcaveOn ℝ (univ : Set ℝ) (fun t : ℝ => Real.sin (k*t)^2 - k^2*t^2) := by
  refine concaveOn_of_hasDerivWithinAt2_nonpos (f' := fun t => k*Real.sin (2*(k*t))-2*k^2*t)
    (f'' := fun t => 2*k^2*(Real.cos (2*(k*t))-1)) convex_univ (by fun_prop) ?_ ?_ ?_
  · intro t _
    apply HasDerivAt.hasDerivWithinAt
    convert ((((hasDerivAt_id t).const_mul k).sin).pow 2).sub
      (((hasDerivAt_id t).pow 2).const_mul (k^2)) using 1
    · rfl
    · simp [Real.sin_two_mul]
      ring
  · intro t _
    apply HasDerivAt.hasDerivWithinAt
    have h := ((((hasDerivAt_id t).const_mul k).const_mul 2).sin.const_mul k).sub
      ((hasDerivAt_id t).const_mul (2*k^2))
    convert h using 1
    · rfl
    · simp
      ring
  · intro t _
    exact mul_nonpos_of_nonneg_of_nonpos (by positivity) (sub_nonpos.mpr (Real.cos_le_one _))

theorem sparseGridSquare_chord {ι : Type*} [Fintype ι] (w k : ι → ℝ)
    (hw : ∀ i, 0 ≤ w i) {a b x Q : ℝ} (ha : a ≤ x) (hb : x ≤ b)
    (hQa : Q ≤ ∑ i, w i * Real.sin (k i*a)^2)
    (hQb : Q ≤ ∑ i, w i * Real.sin (k i*b)^2) :
    Q - (∑ i, w i * (k i)^2)*((b-a)^2/4) ≤ ∑ i, w i * Real.sin (k i*x)^2 := by
  by_cases he : a = b
  · subst b
    rw [le_antisymm hb ha]
    simpa using hQa
  have hlen : 0 < b-a := sub_pos.mpr (lt_of_le_of_ne (ha.trans hb) he)
  let z := (x-a)/(b-a)
  have hz0 : 0 ≤ z := div_nonneg (sub_nonneg.mpr ha) hlen.le
  have hz1 : z ≤ 1 := (div_le_one hlen).mpr (by linarith)
  have hx : (1-z)*a+z*b = x := by
    dsimp [z]
    field_simp
    <;> ring
  have hzq : z*(1-z) ≤ 1/4 := by nlinarith [sq_nonneg (z-1/2)]
  have hmul := mul_le_mul_of_nonneg_right hzq (sq_nonneg (b-a))
  have hgap : (1-z)*a^2+z*b^2-x^2 ≤ (b-a)^2/4 := by
    rw [← hx]
    linarith only [hmul, show (1-z)*a^2+z*b^2-((1-z)*a+z*b)^2 = z*(1-z)*(b-a)^2 by ring]
  have hcompare (i : ι) :
      (1-z)*(w i*Real.sin (k i*a)^2) + z*(w i*Real.sin (k i*b)^2) -
        (w i*(k i)^2)*((b-a)^2/4) ≤ w i*Real.sin (k i*x)^2 := by
    have h := (concave_sine_sq_sub_sq (k i)).2
      (mem_univ a) (mem_univ b) (sub_nonneg.mpr hz1) hz0 (by ring : 1-z+z = 1)
    simp only [smul_eq_mul,hx] at h
    have hc := mul_le_mul_of_nonneg_right h (hw i)
    have hg := mul_le_mul_of_nonneg_left hgap (mul_nonneg (hw i) (sq_nonneg (k i)))
    linarith only [hc,hg]
  have H := sum_le_sum (fun i (_ : i ∈ Finset.univ) => hcompare i)
  rw [sum_sub_distrib, sum_add_distrib, ← mul_sum, ← mul_sum, ← sum_mul] at H
  have hleft := mul_le_mul_of_nonneg_left hQa (sub_nonneg.mpr hz1)
  have hright := mul_le_mul_of_nonneg_left hQb hz0
  linarith only [H,hleft,hright]

def outerGridCurvatureScore (V G T width : ℕ) : ℕ :=
  1000*T^2 + (121000000*V*width^2 + 49*G^2 - 1)/(49*G^2)

theorem sparseGridCurvature_sound (S : Finset ℕ) (w : ℕ → ℕ) (V G D T lo width : ℕ)
    (hG : 0 < G) (hD : 0 < D) (hV : sparseGridNatVariance S w ≤ V)
    (hlo : outerGridCurvatureScore V G T width ≤ sparseGridNatScore S w G D lo)
    (hhi : outerGridCurvatureScore V G T width ≤ sparseGridNatScore S w G D (lo+width))
    {α : ℝ} (ha : sparseGridPoint G lo ≤ α) (hb : α ≤ sparseGridPoint G (lo+width)) :
    (T:ℝ)/1000 ≤ sparseGridNorm (sparseGridPrimeWeight S w) (sparseGridPrimeFrequency S) α := by
  let cost := (121000000*V*width^2 + 49*G^2 - 1)/(49*G^2)
  have hg : 0 < (G:ℝ) := by exact_mod_cast hG
  have hpi : Real.pi^2 ≤ (22/7:ℝ)^2 :=
    pow_le_pow_left₀ Real.pi_pos.le (by linarith [Real.pi_lt_d4]) 2
  have hlen : sparseGridPoint G (lo+width)-sparseGridPoint G lo = (width:ℝ)/G := by
    simp only [sparseGridPoint, Nat.cast_add, add_div, add_sub_cancel_left]
  have hC : 0 < 49*G^2 := by positivity
  have hceil : 121000000*V*width^2 ≤ 49*G^2*cost := by
    have H := Nat.lt_mul_div_succ (121000000*V*width^2 + 49*G^2 - 1) hC
    change 121000000*V*width^2 + 49*G^2 - 1 < 49*G^2*(cost+1) at H
    rw [Nat.mul_add, Nat.mul_one] at H
    omega
  have hceilR : (121000000:ℝ)*V*width^2 ≤ 49*G^2*cost := by exact_mod_cast hceil
  have hterm : (Real.pi^2 * ((V:ℝ)/1000)) * (((width:ℝ)/G)^2/4) ≤ (cost:ℝ)/1000000000 := by
    trans ((22/7:ℝ)^2 * ((V:ℝ)/1000)) * (((width:ℝ)/G)^2/4)
    · gcongr
    · calc
        _ = (121000000:ℝ)*V*width^2/(49*G^2*1000000000) := by
          field_simp [hg.ne']
          <;> ring
        _ ≤ (49*(G:ℝ)^2*cost)/(49*G^2*1000000000) :=
          div_le_div_of_nonneg_right hceilR (by positivity)
        _ = _ := by field_simp [hg.ne']
  let Q := (outerGridCurvatureScore V G T width : ℝ)/1000000000
  have hloc : (outerGridCurvatureScore V G T width : ℝ) ≤ sparseGridNatScore S w G D lo := by exact_mod_cast hlo
  have hhic : (outerGridCurvatureScore V G T width : ℝ) ≤ sparseGridNatScore S w G D (lo+width) := by exact_mod_cast hhi
  have hQa := (div_le_div_of_nonneg_right hloc (by norm_num : (0:ℝ) ≤ 1000000000)).trans
    (sparseGridNatScore_lower S w G D lo hG hD)
  have hQb := (div_le_div_of_nonneg_right hhic (by norm_num : (0:ℝ) ≤ 1000000000)).trans
    (sparseGridNatScore_lower S w G D (lo+width) hG hD)
  have hchord := sparseGridSquare_chord (sparseGridPrimeWeight S w)
    (sparseGridPrimeFrequency S) (fun p => by unfold sparseGridPrimeWeight; positivity) ha hb hQa hQb
  have hdamage :=
    (mul_le_mul_of_nonneg_right (sparseGridNatVariance_sound S w V hV)
      (show 0 ≤ ((sparseGridPoint G (lo+width)-sparseGridPoint G lo)^2/4) by positivity))
  rw [hlen] at hdamage hchord
  have he : Q = ((T:ℝ)/1000)^2 + (cost:ℝ)/1000000000 := by
    change ((1000*T^2+cost : ℕ):ℝ)/1000000000 = _
    push_cast
    ring
  change Q - _ ≤ _ at hchord
  rw [he] at hchord
  apply Real.le_sqrt_of_sq_le
  linarith only [hchord, hdamage.trans hterm]

end A046675

namespace A046675

theorem outerGridCurvatureWidths_sound (V G T lo : ℕ) (hG : 0 < G) (widths : List ℕ)
    (hne : widths ≠ []) (S : Finset ℕ) (weight : ℕ → ℕ) (D : ℕ) (hD : 0 < D)
    (hV : sparseGridNatVariance S weight ≤ V)
    (hchecks : ∀ point ∈ outerGridCurvatureEndpointNeeds V G T lo widths,
      point.2 ≤ sparseGridNatScore S weight G D point.1)
    {α : ℝ} (hl : sparseGridPoint G lo ≤ α)
    (hr : α ≤ sparseGridPoint G (lo+widths.sum)) :
    (T:ℝ)/1000 ≤ sparseGridNorm (sparseGridPrimeWeight S weight) (sparseGridPrimeFrequency S) α := by
  induction widths generalizing lo with
  | nil => exact (hne rfl).elim
  | cons width rest ih =>
    let score := outerGridCurvatureScore V G T width
    by_cases hm : α ≤ sparseGridPoint G (lo+width)
    · refine sparseGridCurvature_sound S weight V G D T lo width hG hD hV ?_ ?_ hl hm
      · exact hchecks (lo,score) (by simp [outerGridCurvatureEndpointNeeds,outerGridCurvatureRequiredScore,outerGridCurvatureScore,score])
      · exact hchecks (lo+width,score) (by simp [outerGridCurvatureEndpointNeeds,outerGridCurvatureRequiredScore,outerGridCurvatureScore,score])
    · have hne' : rest ≠ [] := by
        intro he
        apply hm
        simpa [he] using hr
      refine ih (lo+width) hne' ?_ (not_le.mp hm).le ?_
      · intro point hp
        exact hchecks point (by simp [outerGridCurvatureEndpointNeeds,hp])
      · simpa only [List.sum_cons,Nat.add_assoc] using hr

end A046675

namespace A046675

set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
private theorem gridGeneratedClass_12 : gridGeneratedClassCheck 12 = true := by decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem gridGeneratedClass_13 : gridGeneratedClassCheck 13 = true := by decide +kernel

theorem gridGeneratedClass_32768 (level : ℕ) (hlo : 0 < level) (hhi : level ≤ 13) :
    gridGeneratedClassCheck level = true := by
  by_cases h : level ≤ 11
  · exact gridGeneratedClass_8192 level hlo h
  · have hp : level = 12 ∨ level = 13 := by omega
    rcases hp with rfl | rfl
    · exact gridGeneratedClass_12
    · exact gridGeneratedClass_13

end A046675

namespace A046675

structure SaddleGridBatch where
  primes : Finset ℕ
  weight : ℕ → ℕ
  gridExponent : ℕ
  highLevel : ℕ
  radixBits : ℕ
  needs : List (ℕ×ℕ)

namespace SaddleGridBatch

def grid (d : SaddleGridBatch) : ℕ := 4 * 2^d.gridExponent

def accept (d : SaddleGridBatch) : ℕ → ℕ → Bool := outerGridBatchAccept d.gridExponent

def fallback (d : SaddleGridBatch) (j : ℕ) : Bool :=
  !((List.range d.highLevel).any fun k => d.accept (k+1) j)

def direct (d : SaddleGridBatch) : ℕ → ℕ := sparseGridNatScore d.primes d.weight d.grid 65536

def packed (d : SaddleGridBatch) : ℕ → ℕ → ℕ :=
  outerGridBatchScore d.primes d.weight d.gridExponent 65536 d.radixBits

def levelCheck (d : SaddleGridBatch) (level : ℕ) : Bool :=
  outerGridScoreNeedCheck (d.accept level) (d.packed level) d.needs

def fallbackCheck (d : SaddleGridBatch) : Bool := outerGridScoreNeedCheck d.fallback d.direct d.needs

theorem packed_eq_direct (d : SaddleGridBatch) (level j : ℕ)
    (hlo : 0 < level) (hhi : level ≤ 13) (hExp : level ≤ d.gridExponent)
    (hodd : ∀ p ∈ d.primes, p % 2 = 1)
    (hWeight : (∑ p ∈ d.primes, d.weight p) * 1000000 < 2^d.radixBits)
    (ha : d.accept level j = true) : d.packed level j = d.direct j :=
  outerGridBatchScore_eq d.primes d.weight d.gridExponent 65536 d.radixBits level j
    (by decide) hExp (gridGeneratedClass_32768 level hlo hhi) hodd hWeight ha

theorem needs_of_batches (d : SaddleGridBatch) (hLevels : d.highLevel ≤ 13)
    (hExp : d.highLevel ≤ d.gridExponent) (hodd : ∀ p ∈ d.primes, p % 2 = 1)
    (hWeight : (∑ p ∈ d.primes, d.weight p) * 1000000 < 2^d.radixBits)
    (hpack : ∀ level, 0 < level → level ≤ d.highLevel → d.levelCheck level = true)
    (hDirect : d.fallbackCheck = true) :
    ∀ need ∈ d.needs, need.2 ≤ d.direct need.1 := by
  intro z hz
  by_cases h : (List.range d.highLevel).any (fun k => d.accept (k+1) z.1) = true
  · obtain ⟨k, hk, ha⟩ := List.any_eq_true.mp h
    have hk' := List.mem_range.mp hk
    have hcheck := List.all_eq_true.mp (hpack (k+1) (by omega) (by omega)) z hz
    change (if d.accept (k+1) z.1 then decide (z.2 ≤ d.packed (k+1) z.1) else true) = true at hcheck
    rwa [if_pos ha, decide_eq_true_eq,
      d.packed_eq_direct (k+1) z.1 (by omega) (by omega) (by omega) hodd hWeight ha] at hcheck
  · have ha : d.fallback z.1 = true := by simp [fallback, h]
    have hcheck := List.all_eq_true.mp hDirect z hz
    change (if d.fallback z.1 then decide (z.2 ≤ d.direct z.1) else true) = true at hcheck
    rwa [if_pos ha, decide_eq_true_eq] at hcheck

end SaddleGridBatch
end A046675

namespace A046675

def grid1024CurvatureRow : SaddleGridBatch :=
  ⟨grid1024CurvaturePrimes, grid1024CurvatureWeight, 15, 11, 40, grid1024CurvatureNeeds⟩

set_option maxRecDepth 40000 in
theorem grid1024CurvatureEvidence : OuterGridEvidence 1024 21 := by
  have hchecks := grid1024CurvatureRow.needs_of_batches (by decide) (by decide)
    grid1024CurvatureOdd grid1024CurvatureWeightFits
    grid1024CurvatureBatches_checked grid1024CurvatureFallback_checked
  refine outerGridEvidence_of_norm 1024 21 (3241/1000)
    (by decide) (by norm_num) (by norm_num) grid1024CurvaturePrimes grid1024CurvatureWeight ?_ ?_ ?_
  · intro p hp
    have H := mem_outerGridOddPrimeSet.mp hp
    exact ⟨H.2.2,by omega,H.2.1.trans (by decide)⟩
  · intro p hp
    have h : p ≤ 2*1024 := (mem_outerGridOddPrimeSet.mp hp).2.1
    simp [grid1024CurvatureWeight,contourGridWeight,h]
  · intro α ha hb
    refine outerGridCurvatureWidths_sound 44878187988 131072 3241 32 (by decide)
      (outerGridRleWidths grid1024CurvatureRuns) (by decide) _ _ 65536 (by decide)
      grid1024CurvatureVariance hchecks ?_ ?_
    · exact (show sparseGridPoint 131072 32 ≤ 1/(4*(1024:ℝ)) by norm_num [sparseGridPoint]).trans ha
    · rw [grid1024CurvatureEnd]
      exact hb.trans (by norm_num [sparseGridPoint])

def grid2048CurvatureRow : SaddleGridBatch :=
  ⟨grid2048CurvaturePrimes, grid2048CurvatureWeight, 16, 11, 40, grid2048CurvatureNeeds⟩

set_option maxRecDepth 40000 in
theorem grid2048CurvatureEvidence : OuterGridEvidence 2048 27 := by
  have hchecks := grid2048CurvatureRow.needs_of_batches (by decide) (by decide)
    grid2048CurvatureOdd grid2048CurvatureWeightFits
    grid2048CurvatureBatches_checked grid2048CurvatureFallback_checked
  refine outerGridEvidence_of_norm 2048 27 (3675/1000)
    (by decide) (by norm_num) (by norm_num) grid2048CurvaturePrimes grid2048CurvatureWeight ?_ ?_ ?_
  · intro p hp
    have H := mem_outerGridOddPrimeSet.mp hp
    exact ⟨H.2.2,by omega,H.2.1.trans (by decide)⟩
  · intro p hp
    have h : p ≤ 2*2048 := (mem_outerGridOddPrimeSet.mp hp).2.1
    simp [grid2048CurvatureWeight,contourGridWeight,h]
  · intro α ha hb
    refine outerGridCurvatureWidths_sound 333416266792 262144 3675 32 (by decide)
      (outerGridRleWidths grid2048CurvatureRuns) (by decide) _ _ 65536 (by decide)
      grid2048CurvatureVariance hchecks ?_ ?_
    · exact (show sparseGridPoint 262144 32 ≤ 1/(4*(2048:ℝ)) by norm_num [sparseGridPoint]).trans ha
    · rw [grid2048CurvatureEnd]
      exact hb.trans (by norm_num [sparseGridPoint])

end A046675

namespace A046675

open Real Finset Set

def sharedGridOddPrimes (n : ℕ) : Finset ℕ :=
  (Finset.range (n+1)).filter (fun p => 2 < p ∧ (thetaSieveMask 2 (n-1)).testBit (p-2) = false)

theorem sharedGridOddPrimes_eq (n : ℕ) :
    sharedGridOddPrimes n = oddPrimes n := by
  ext p
  simp only [sharedGridOddPrimes, Finset.mem_filter, Finset.mem_range, oddPrimes_mem_iff]
  constructor
  · rintro ⟨hpn,hp2,ht⟩
    have hle : p ≤ n := by omega
    have he : 2+(p-2) = p := by omega
    have hm := thetaSieveMask_testBit (a := 2) (width := n-1) (i := p-2) (by decide)
    rw [he] at hm
    have hp : p.Prime := by
      by_contra hn
      have hh := hm.mpr ⟨by omega,hn⟩
      rw [ht] at hh
      contradiction
    exact ⟨hle,hp,hp2⟩
  · rintro ⟨hpn,hp,hp2⟩
    have he : 2+(p-2) = p := by omega
    refine ⟨by omega,hp2,?_⟩
    rw [← Bool.not_eq_true, thetaSieveMask_testBit (by decide : 2 ≤ 2), he]
    exact fun H => H.2 hp

theorem outerGridEvidence_double (j : ℕ) (hj : 0 < j)
    (hprevious : OuterGridEvidence j 32)
    (hroot : 4000 ≤ sparseGridSampleRoot (sharedGridOddPrimes (2*j)) (fun _ => 196)
      (4*(2*j)) 65536 1) :
    OuterGridEvidence (2*j) 32 := by
  intro Y hY N hN θ hlo hhi
  have hjR : 0 < (j:ℝ) := by exact_mod_cast hj
  have hY' : (2:ℝ)*(j:ℝ) ≤ Y := by exact_mod_cast hY
  have hN' : 4*(2*(j:ℝ)) ≤ N := by exact_mod_cast hN
  by_cases hlarge : Real.pi/(2*(j:ℝ)) ≤ |θ|
  · exact hprevious Y (by linarith) N (by linarith) θ hlarge hhi
  let S := sharedGridOddPrimes (2*j)
  let w : ℕ → ℕ := fun _ => 196
  let α : ℝ := |θ|/(2*Real.pi)
  let a : ℝ := (1:ℝ)/(4*(2*(j:ℝ)))
  have haα : a ≤ α := by
    dsimp [a,α]
    apply (le_div_iff₀ (by positivity)).mpr
    have H : 1/(4*(2*(j:ℝ)))*(2*Real.pi) = Real.pi/(2*(2*(j:ℝ))) := by
      field_simp
      <;> ring
    rw [H]
    exact_mod_cast hlo
  have hα : α ≤ 1/(4*(j:ℝ)) := by
    apply (div_le_iff₀ (by positivity : 0 < 2*Real.pi)).mpr
    have hEq : 1/(4*(j:ℝ))*(2*Real.pi) = Real.pi/(2*(j:ℝ)) := by
      field_simp
      <;> ring
    rw [hEq]
    exact (lt_of_not_ge hlarge).le
  have ha : 0 ≤ a := by dsimp [a]; positivity
  have hs (p : ℕ) (hp : p ∈ S) : p ≤ 2*j ∧ p.Prime ∧ 2 < p := by
    dsimp only [S] at hp
    rw [sharedGridOddPrimes_eq] at hp
    exact oddPrimes_mem_iff.mp hp
  have hn : 4 ≤ sparseGridNorm (sparseGridPrimeWeight S w) (sparseGridPrimeFrequency S) a := by
    have h := sparseGridSampleRoot_sound S w (4*(2*j)) 65536 1
      (by omega) (by decide)
    have he : sparseGridPoint (4*(2*j)) 1 = a := by
      unfold sparseGridPoint a
      push_cast
      ring
    rw [he] at h
    exact (show (4:ℝ) ≤ (sparseGridSampleRoot S w (4*(2*j)) 65536 1 : ℝ)/1000 by
      apply (le_div_iff₀ (by norm_num)).mpr
      norm_num
      exact_mod_cast hroot).trans h
  have hn' : sparseGridNorm (sparseGridPrimeWeight S w) (sparseGridPrimeFrequency S) a ≤
      sparseGridNorm (sparseGridPrimeWeight S w) (sparseGridPrimeFrequency S) α := by
    have H (p : ℕ) (hp : p ∈ S) : p ≤ 2*j := (hs p hp).1
    apply sparseGridNorm_mono_of_cutoff S w (2*j) H ha haα
    push_cast
    calc
      _ ≤ 2*(j:ℝ)*(1/(4*(j:ℝ))) := mul_le_mul_of_nonneg_left hα (by positivity)
      _ = _ := by field_simp <;> ring
  refine outerGridDamp_of_norm_at (2*j) 32 4 (by omega) (by norm_num) (by norm_num)
    S w ?_ ?_ hY N hN θ (hn.trans hn')
  · intro p hp
    have H := hs p hp
    exact ⟨H.2.1,H.2.2,H.1.trans (by omega)⟩
  · intro p hp
    simp [w,contourGridWeight,(hs p hp).1]

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem grid8192_double (hprevious : OuterGridEvidence 4096 32) :
    OuterGridEvidence 8192 32 :=
  outerGridEvidence_double 4096 (by decide) hprevious (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem grid16384_double (hprevious : OuterGridEvidence 8192 32) :
    OuterGridEvidence 16384 32 :=
  outerGridEvidence_double 8192 (by decide) hprevious (by decide +kernel)

end A046675

namespace A046675

def grid4096CurveRuns : List (ℕ×ℕ) := [(16,2),(64,1363),(32,4),(64,2730)]

def grid4096CurveBatch : SaddleGridBatch :=
  ⟨sharedGridOddPrimes 4096, fun _ => 196, 17, 11, 40,
    outerGridCurvatureEndpointNeeds 561743541100 524288 4000 32
      (outerGridRleWidths grid4096CurveRuns)⟩

theorem grid4096CurveOdd (p : ℕ) (hp : p ∈ grid4096CurveBatch.primes) : p % 2 = 1 := by
  change p ∈ sharedGridOddPrimes 4096 at hp
  rw [sharedGridOddPrimes_eq] at hp
  have h := oddPrimes_mem_iff.mp hp
  exact Nat.odd_iff.mp (h.2.1.odd_of_ne_two (by omega))

set_option maxRecDepth 30000 in
theorem grid4096CurveFit :
    (∑ p ∈ grid4096CurveBatch.primes, grid4096CurveBatch.weight p) * 1000000 < 2^grid4096CurveBatch.radixBits := by
  decide +kernel

set_option maxRecDepth 50000 in
theorem grid4096CurveVariance :
    sparseGridNatVariance grid4096CurveBatch.primes grid4096CurveBatch.weight ≤ 561743541100 := by
  decide +kernel

set_option maxRecDepth 50000 in
theorem grid4096CurveEnd : 32 + (outerGridRleWidths grid4096CurveRuns).sum = 262144 := by
  decide +kernel

end A046675

namespace A046675

set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem grid4096CurveLevel1 : grid4096CurveBatch.levelCheck 1 = true := by
  decide +kernel

set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem grid4096CurveLevel2 : grid4096CurveBatch.levelCheck 2 = true := by
  decide +kernel

set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem grid4096CurveLevel3 : grid4096CurveBatch.levelCheck 3 = true := by
  decide +kernel

set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem grid4096CurveLevel4 : grid4096CurveBatch.levelCheck 4 = true := by
  decide +kernel

set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem grid4096CurveLevel5 : grid4096CurveBatch.levelCheck 5 = true := by
  decide +kernel

end A046675

namespace A046675

set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem grid4096CurveLevel6 : grid4096CurveBatch.levelCheck 6 = true := by
  decide +kernel

set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem grid4096CurveLevel7 : grid4096CurveBatch.levelCheck 7 = true := by
  decide +kernel

set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem grid4096CurveLevel8 : grid4096CurveBatch.levelCheck 8 = true := by
  decide +kernel

end A046675

namespace A046675

set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem grid4096CurveLevel9 : grid4096CurveBatch.levelCheck 9 = true := by
  decide +kernel

set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem grid4096CurveLevel10 : grid4096CurveBatch.levelCheck 10 = true := by
  decide +kernel

end A046675

namespace A046675

set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem grid4096CurveLevel11 : grid4096CurveBatch.levelCheck 11 = true := by
  decide +kernel

end A046675

namespace A046675

set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem grid4096CurveFallback : grid4096CurveBatch.fallbackCheck = true := by
  decide +kernel

end A046675

namespace A046675

theorem grid4096CurveAllNeeds : ∀ a ∈ grid4096CurveBatch.needs, a.2 ≤ grid4096CurveBatch.direct a.1 := by
  refine grid4096CurveBatch.needs_of_batches (by decide) (by decide) grid4096CurveOdd grid4096CurveFit ?_ grid4096CurveFallback
  intro i hi hb
  change i ≤ 11 at hb
  have h : i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨ i = 8 ∨ i = 9 ∨ i = 10 ∨ i = 11 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact grid4096CurveLevel1
  · exact grid4096CurveLevel2
  · exact grid4096CurveLevel3
  · exact grid4096CurveLevel4
  · exact grid4096CurveLevel5
  · exact grid4096CurveLevel6
  · exact grid4096CurveLevel7
  · exact grid4096CurveLevel8
  · exact grid4096CurveLevel9
  · exact grid4096CurveLevel10
  · exact grid4096CurveLevel11

theorem grid4096CurveNorm {α : ℝ} (ha : sparseGridPoint 524288 32 ≤ α)
    (hb : α ≤ 1/2) : (4000:ℝ)/1000 ≤ sparseGridNorm
      (sparseGridPrimeWeight grid4096CurveBatch.primes grid4096CurveBatch.weight)
      (sparseGridPrimeFrequency grid4096CurveBatch.primes) α := by
  refine outerGridCurvatureWidths_sound 561743541100 524288 4000 32 (by decide)
    (outerGridRleWidths grid4096CurveRuns) (by decide) _ _ 65536 (by decide) grid4096CurveVariance
    grid4096CurveAllNeeds ha ?_
  rw [grid4096CurveEnd]
  exact hb.trans (by norm_num [sparseGridPoint])

theorem grid4096CurveEvidence : OuterGridEvidence 4096 32 := by
  refine outerGridEvidence_of_norm 4096 32 (4000/1000)
    (by decide) (by norm_num) (by norm_num) grid4096CurveBatch.primes grid4096CurveBatch.weight ?_ ?_ ?_
  · intro p hp
    change p ∈ sharedGridOddPrimes 4096 at hp
    rw [sharedGridOddPrimes_eq] at hp
    have h := oddPrimes_mem_iff.mp hp
    exact ⟨h.2.1,h.2.2,h.1.trans (by decide)⟩
  · intro p hp
    change p ∈ sharedGridOddPrimes 4096 at hp
    rw [sharedGridOddPrimes_eq] at hp
    have h := (oddPrimes_mem_iff.mp hp).1
    simp [grid4096CurveBatch,contourGridWeight,h]
  · intro α ha hb
    apply grid4096CurveNorm _ hb
    exact (show sparseGridPoint 524288 32 ≤ 1/(4*(4096:ℝ)) by norm_num [sparseGridPoint]).trans ha

end A046675

namespace A046675

def grid11264CurveRuns : List (ℕ×ℕ) := [(2,1),(16,1),(64,10921),(128,2),(64,5458)]

def grid11264CurveBatch : SaddleGridBatch :=
  ⟨sharedGridOddPrimes 11264, fun _ => 196, 19, 13, 40,
    outerGridCurvatureEndpointNeeds 10304590754500 2097152 6325 46
      (outerGridRleWidths grid11264CurveRuns)⟩

theorem grid11264CurveOdd (p : ℕ) (hp : p ∈ grid11264CurveBatch.primes) : p % 2 = 1 := by
  change p ∈ sharedGridOddPrimes 11264 at hp
  rw [sharedGridOddPrimes_eq] at hp
  have h := oddPrimes_mem_iff.mp hp
  exact Nat.odd_iff.mp (h.2.1.odd_of_ne_two (by omega))

set_option maxRecDepth 30000 in
theorem grid11264CurveFit :
    (∑ p ∈ grid11264CurveBatch.primes, grid11264CurveBatch.weight p) * 1000000 < 2^grid11264CurveBatch.radixBits := by
  decide +kernel

set_option maxRecDepth 50000 in
theorem grid11264CurveVariance :
    sparseGridNatVariance grid11264CurveBatch.primes grid11264CurveBatch.weight ≤ 10304590754500 := by
  decide +kernel

set_option maxRecDepth 50000 in
theorem grid11264CurveEnd : 46 + (outerGridRleWidths grid11264CurveRuns).sum = 1048576 := by
  decide +kernel

end A046675

namespace A046675

set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem grid11264CurveLevel1 : grid11264CurveBatch.levelCheck 1 = true := by
  decide +kernel

set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem grid11264CurveLevel2 : grid11264CurveBatch.levelCheck 2 = true := by
  decide +kernel

set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem grid11264CurveLevel3 : grid11264CurveBatch.levelCheck 3 = true := by
  decide +kernel

set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem grid11264CurveLevel4 : grid11264CurveBatch.levelCheck 4 = true := by
  decide +kernel

end A046675

namespace A046675

set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem grid11264CurveLevel5 : grid11264CurveBatch.levelCheck 5 = true := by
  decide +kernel

set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem grid11264CurveLevel6 : grid11264CurveBatch.levelCheck 6 = true := by
  decide +kernel

set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem grid11264CurveLevel7 : grid11264CurveBatch.levelCheck 7 = true := by
  decide +kernel

end A046675

namespace A046675

set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem grid11264CurveLevel8 : grid11264CurveBatch.levelCheck 8 = true := by
  decide +kernel

set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem grid11264CurveLevel9 : grid11264CurveBatch.levelCheck 9 = true := by
  decide +kernel

end A046675

namespace A046675

set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem grid11264CurveLevel10 : grid11264CurveBatch.levelCheck 10 = true := by
  decide +kernel

set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem grid11264CurveLevel11 : grid11264CurveBatch.levelCheck 11 = true := by
  decide +kernel

end A046675

namespace A046675

set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem grid11264CurveLevel12 : grid11264CurveBatch.levelCheck 12 = true := by
  decide +kernel

end A046675

namespace A046675

set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem grid11264CurveLevel13 : grid11264CurveBatch.levelCheck 13 = true := by
  decide +kernel

end A046675

namespace A046675

private theorem outerGridLevelAny (e m j : ℕ) (hm : m ≤ e) :
    (List.range m).any (fun k => outerGridBatchAccept e (k + 1) j) = true ↔
      j % 2 ^ (e - m) = 0 ∧ j % 2 ^ e ≠ 0 := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [List.range_succ, List.any_append, Bool.or_eq_true_iff, ih (by omega)]
    simp only [List.any_cons, List.any_nil, Bool.or_false, outerGridBatchAccept, decide_eq_true_eq]
    let q := 2 ^ (e - (m + 1))
    have hq : 0 < q := Nat.two_pow_pos _
    have hPrev : 2 ^ (e - m) = q * 2 := by
      dsimp [q]
      rw [show e - m = e - (m + 1) + 1 by omega, pow_succ]
    change (j % 2 ^ (e - m) = 0 ∧ j % 2 ^ e ≠ 0 ∨
      j % q = 0 ∧ j / q % 2 = 1) ↔ j % q = 0 ∧ j % 2 ^ e ≠ 0
    rw [hPrev]
    constructor
    · rintro (h | h)
      · exact ⟨by simpa using congrArg (· % q) h.1, h.2⟩
      · refine ⟨h.1, ?_⟩
        intro hFull
        have hDiv : q * 2 ∣ 2 ^ e := hPrev ▸ Nat.pow_dvd_pow 2 (Nat.sub_le e m)
        have hZero := Nat.mod_eq_zero_of_dvd (hDiv.trans (Nat.dvd_of_mod_eq_zero hFull))
        rw [Nat.mod_mul, h.1, h.2] at hZero
        omega
    · intro h
      rcases Nat.mod_two_eq_zero_or_one (j / q) with he | ho
      · exact Or.inl ⟨by simp [Nat.mod_mul, h.1, he], h.2⟩
      · exact Or.inr ⟨h.1, ho⟩

namespace SaddleGridBatch

def fastFallback (d : SaddleGridBatch) (j : ℕ) : Bool :=
  decide (j % 2 ^ (d.gridExponent - d.highLevel) ≠ 0 ∨ j % 2 ^ d.gridExponent = 0)

theorem fastFallback_eq (d : SaddleGridBatch) (h : d.highLevel ≤ d.gridExponent) (j : ℕ) :
    d.fastFallback j = d.fallback j := by
  rw [Bool.eq_iff_iff]
  change decide (j % 2 ^ (d.gridExponent - d.highLevel) ≠ 0 ∨ j % 2 ^ d.gridExponent = 0) = true ↔
    (!((List.range d.highLevel).any (fun k => outerGridBatchAccept d.gridExponent (k + 1) j))) = true
  have hnot (b : Bool) : (!b) = true ↔ b ≠ true := by cases b <;> decide
  rw [decide_eq_true_eq, hnot]
  refine Iff.trans ?_ (not_congr (outerGridLevelAny d.gridExponent d.highLevel j h)).symm
  omega

def fastFallbackCheck (d : SaddleGridBatch) : Bool := outerGridScoreNeedCheck d.fastFallback d.direct d.needs

theorem fallbackCheck_of_fast (d : SaddleGridBatch) (h : d.highLevel ≤ d.gridExponent)
    (hc : d.fastFallbackCheck = true) : d.fallbackCheck = true := by
  have he : d.fastFallback = d.fallback := funext (d.fastFallback_eq h)
  unfold fastFallbackCheck at hc
  rw [he] at hc
  exact hc

end SaddleGridBatch
end A046675

namespace A046675

set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem grid11264CurveFastFallback : grid11264CurveBatch.fallbackCheck = true :=
  grid11264CurveBatch.fallbackCheck_of_fast (by decide) (by decide +kernel)

end A046675

namespace A046675

theorem grid11264CurveAllNeeds : ∀ a ∈ grid11264CurveBatch.needs, a.2 ≤ grid11264CurveBatch.direct a.1 := by
  refine grid11264CurveBatch.needs_of_batches (by decide) (by decide) grid11264CurveOdd grid11264CurveFit ?_ grid11264CurveFastFallback
  intro i hi hb
  change i ≤ 13 at hb
  have h : i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨ i = 8 ∨ i = 9 ∨ i = 10 ∨ i = 11 ∨ i = 12 ∨ i = 13 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact grid11264CurveLevel1
  · exact grid11264CurveLevel2
  · exact grid11264CurveLevel3
  · exact grid11264CurveLevel4
  · exact grid11264CurveLevel5
  · exact grid11264CurveLevel6
  · exact grid11264CurveLevel7
  · exact grid11264CurveLevel8
  · exact grid11264CurveLevel9
  · exact grid11264CurveLevel10
  · exact grid11264CurveLevel11
  · exact grid11264CurveLevel12
  · exact grid11264CurveLevel13

theorem grid11264CurveNorm {α : ℝ} (ha : sparseGridPoint 2097152 46 ≤ α)
    (hb : α ≤ 1/2) : (6325:ℝ)/1000 ≤ sparseGridNorm
      (sparseGridPrimeWeight grid11264CurveBatch.primes grid11264CurveBatch.weight)
      (sparseGridPrimeFrequency grid11264CurveBatch.primes) α := by
  refine outerGridCurvatureWidths_sound 10304590754500 2097152 6325 46 (by decide)
    (outerGridRleWidths grid11264CurveRuns) (by decide) _ _ 65536 (by decide) grid11264CurveVariance
    grid11264CurveAllNeeds ha ?_
  rw [grid11264CurveEnd]
  exact hb.trans (by norm_num [sparseGridPoint])

theorem grid11264CurveEvidence : OuterGridEvidence 11264 80 := by
  refine outerGridEvidence_of_norm 11264 80 (6325/1000)
    (by decide) (by norm_num) (by norm_num) grid11264CurveBatch.primes grid11264CurveBatch.weight ?_ ?_ ?_
  · intro p hp
    change p ∈ sharedGridOddPrimes 11264 at hp
    rw [sharedGridOddPrimes_eq] at hp
    have h := oddPrimes_mem_iff.mp hp
    exact ⟨h.2.1,h.2.2,h.1.trans (by decide)⟩
  · intro p hp
    change p ∈ sharedGridOddPrimes 11264 at hp
    rw [sharedGridOddPrimes_eq] at hp
    have h := (oddPrimes_mem_iff.mp hp).1
    simp [grid11264CurveBatch,contourGridWeight,h]
  · intro α ha hb
    apply grid11264CurveNorm _ hb
    exact (show sparseGridPoint 2097152 46 ≤ 1/(4*(11264:ℝ)) by norm_num [sparseGridPoint]).trans ha

end A046675

namespace A046675

open Real Finset Set

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem outerGridEighty_endpoint :
    6325 ≤ sparseGridSampleRoot (sharedGridOddPrimes 14336) (fun _ => 196) 65536 65536 1 := by
  decide +kernel

theorem outerGridEighty_of_row (hrow : OuterGridEvidence 11264 80) :
    OuterGridEvidence 16384 80 := by
  intro Y hY N hN θ hlo hhi
  have hY' : (16384:ℝ) ≤ Y := by exact hY
  have hN' : (65536:ℝ) ≤ N := by simpa only [Nat.cast_ofNat, show (4:ℝ)*16384 = 65536 by norm_num] using hN
  have hlo' : Real.pi/32768 ≤ |θ| := by
    simpa only [Nat.cast_ofNat, show (2:ℝ)*16384 = 32768 by norm_num] using hlo
  by_cases hs : Real.pi/22528 ≤ |θ|
  · apply hrow Y _ N _ θ _ hhi
    · norm_num
      linarith
    · apply le_trans _ hN'
      norm_num
    · simpa only [Nat.cast_ofNat, show (2:ℝ)*11264 = 22528 by norm_num] using hs
  let S := sharedGridOddPrimes 14336
  let w : ℕ → ℕ := fun _ => 196
  let α : ℝ := |θ|/(2*Real.pi)
  have haα : (1:ℝ)/65536 ≤ α := by
    apply (le_div_iff₀ (by positivity)).mpr
    rwa [show (1:ℝ)/65536*(2*Real.pi) = Real.pi/32768 by ring]
  have hα : α ≤ (1:ℝ)/45056 := by
    apply (div_le_iff₀ (by positivity)).mpr
    rw [show (1:ℝ)/45056*(2*Real.pi) = Real.pi/22528 by ring]
    exact (lt_of_not_ge hs).le
  have hP (p : ℕ) (hp : p ∈ S) : p ≤ 14336 ∧ p.Prime ∧ 2 < p := by
    dsimp only [S] at hp
    rw [sharedGridOddPrimes_eq] at hp
    exact oddPrimes_mem_iff.mp hp
  have hnorm : (6325:ℝ)/1000 ≤
      sparseGridNorm (sparseGridPrimeWeight S w) (sparseGridPrimeFrequency S) α := by
    have hpoint := sparseGridSampleRoot_sound S w 65536 65536 1 (by decide) (by decide)
    have hroot : (6325:ℝ)/1000 ≤ (sparseGridSampleRoot S w 65536 65536 1 : ℝ)/1000 :=
      div_le_div_of_nonneg_right (by exact_mod_cast outerGridEighty_endpoint) (by norm_num)
    have h := hroot.trans hpoint
    have hp : sparseGridPoint 65536 1 = (1:ℝ)/65536 := by norm_num [sparseGridPoint]
    rw [hp] at h
    refine h.trans (sparseGridNorm_mono_of_cutoff S w 14336
      (fun p hp => (hP p hp).1) (by norm_num) haα ?_)
    norm_num
    linarith
  apply outerGridDamp_of_norm_at 16384 80 (6325/1000) (by decide) (by norm_num)
    (by norm_num) S w _ _ hY N hN θ hnorm
  · intro p hp
    exact ⟨(hP p hp).2.1, (hP p hp).2.2, (hP p hp).1.trans (by decide)⟩
  · intro p hp
    have h : p ≤ 16384 := (hP p hp).1.trans (by decide)
    simp [w,contourGridWeight,h]

theorem saddleGridEighty_of_row (hrow : OuterGridEvidence 11264 80)
    (Y : ℝ) (hY : 32768 ≤ Y) (_hcap : Y ≤ 10000000001)
    (N : ℕ) (hN : 4*Y ≤ N) (θ : ℝ) (hlo : Real.pi/32768 ≤ |θ|)
    (hhi : |θ| ≤ Real.pi) : Real.exp (saddleLog Y N θ).re ≤ Real.exp (-80) := by
  have hjY : ((16384:ℕ):ℝ) ≤ Y := by norm_num; linarith
  have hjN : 4*((16384:ℕ):ℝ) ≤ N := le_trans
    (mul_le_mul_of_nonneg_left hjY (by norm_num)) hN
  have ha : Real.pi/(2*((16384:ℕ):ℝ)) ≤ |θ| := by
    simpa only [Nat.cast_ofNat, show (2:ℝ)*16384 = 32768 by norm_num] using hlo
  have H := outerGridEighty_of_row hrow Y hjY N hjN θ ha hhi
  simpa only [Rat.cast_ofNat] using H

end A046675

theorem OMA.solution : type_of% @OMA.S_oeis_a046675.main := by
  have grid8192 := A046675.grid8192_double A046675.grid4096CurveEvidence
  have grid16384 := A046675.grid16384_double grid8192
  have middle : A046675.CompactModerateCoverage :=
    ⟨A046675.grid950FullRleEvidence, A046675.grid1024CurvatureEvidence,
      A046675.grid2048CurvatureEvidence, A046675.grid4096CurveEvidence,
      grid8192, grid16384⟩
  exact A046675.target_of_bounded_certificates80 A046675.PrefixCompact.through_100000
    (fun _ hY hY' N hN => A046675.fullModerateSaddle_compact middle hY hY' N hN)
    (A046675.saddleGridEighty_of_row A046675.grid11264CurveEvidence)
