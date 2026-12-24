import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R2_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1

/-!
At valuation seven without a factor five, a proper-prefix common divisor
divides the full abundance excess. Subsets of the prefix divisors can
represent every admissible multiple and close the branch. The kernel
checks this rule and the remaining finite certificate using exact arithmetic.

Research by Maurizio Parton with Codex. Uses the coordinate lemmas from
#15985 and the arithmetic and central interval criteria of the direct ancestors.
-/

namespace OddWeirdSevenCertificate

open Finset

private abbrev Coordinates := List (ℕ × ℕ)

private def powerSum (p : ℕ) : ℕ → ℕ
  | 0 => 1
  | e + 1 => powerSum p e + p ^ (e + 1)

theorem powerSum_eq_sum (p e : ℕ) : powerSum p e = ∑ i ∈ range (e + 1), p ^ i := by
  induction e with
  | zero => simp [powerSum]
  | succ e ih => rw [powerSum, sum_range_succ, ih]

private def number (fs : Coordinates) : ℕ := (fs.map fun (p, e) => p ^ e).prod

private def divisorSum (fs : Coordinates) : ℕ := (fs.map fun (p, e) => powerSum p e).prod

private def index (p e : ℕ) : ℚ := (powerSum p e : ℚ) / (p : ℚ) ^ e

private def limitingIndex (p : ℕ) : ℚ := (p : ℚ) / ((p : ℚ) - 1)

private def TailFits : ℕ → Coordinates → Prop
  | _, [] => True
  | p, (q, e) :: qs => p ≤ q ∧ 2 < q ∧ q.Prime ∧ Odd q ∧ 0 < e ∧ TailFits (q + 2) qs

theorem index_le_limitingIndex {p e : ℕ} (hp : 1 < p) :
    index p e ≤ limitingIndex p := by
  have hpq : (1 : ℚ) < p := by exact_mod_cast hp
  have hpow : (0 : ℚ) < (p : ℚ) ^ e := pow_pos (by linarith) _
  unfold index limitingIndex
  rw [powerSum_eq_sum]
  push_cast
  rw [div_le_div_iff₀ hpow (sub_pos.mpr hpq), geom_sum_mul, pow_succ]
  linarith

theorem limitingIndex_antitone {p q : ℕ} (hp : 1 < p) (hpq : p ≤ q) :
    limitingIndex q ≤ limitingIndex p := OddHighExponent.limitingIndex_antitone hp hpq

theorem index_nonneg (p e : ℕ) : 0 ≤ index p e := by unfold index; positivity

theorem limitingIndex_nonneg {p : ℕ} (hp : 1 < p) : 0 ≤ limitingIndex p :=
  OddHighExponent.limitingIndex_nonneg hp

theorem coordinate_index_eq (xs : Coordinates) :
    (xs.map fun x => index x.1 x.2).prod = (divisorSum xs : ℚ) / (number xs : ℚ) := by
  induction xs with
  | nil => simp [divisorSum, number]
  | cons x xs ih =>
    rcases x with ⟨p, e⟩
    simp only [List.map_cons, List.prod_cons, ih]
    simp only [index, divisorSum, number, List.map_cons, List.prod_cons, Nat.cast_mul,
      Nat.cast_pow, div_mul_div_comm]

theorem coordinate_prod_nonneg (xs : Coordinates) :
    0 ≤ (xs.map fun x => index x.1 x.2).prod := by
  induction xs with
  | nil => norm_num
  | cons x xs ih => exact mul_nonneg (index_nonneg _ _) ih

theorem tailFits_of_sorted {xs : Coordinates} {p : ℕ}
    (hp : 2 < p)
    (hlo : ∀ x ∈ xs, p ≤ x.1)
    (hlocal : ∀ x ∈ xs, x.1.Prime ∧ Odd x.1 ∧ 0 < x.2)
    (horder : xs.Pairwise (fun x y => x.1 < y.1)) : TailFits p xs := by
  induction xs generalizing p with
  | nil => trivial
  | cons x xs ih =>
    obtain ⟨q, e⟩ := x
    have hq := hlo (q, e) (by simp)
    obtain ⟨hprime, hodd, he⟩ := hlocal (q, e) (by simp)
    change p ≤ q at hq
    obtain ⟨horder, htail⟩ := List.pairwise_cons.mp horder
    refine ⟨hq, by omega, hprime, hodd, he, ih (by omega) ?_ ?_ htail⟩
    · intro z hz
      have hlt := horder z hz
      have hzodd := (hlocal z (List.mem_cons_of_mem _ hz)).2.1
      obtain ⟨a, ha⟩ := hodd
      obtain ⟨b, hb⟩ := hzodd
      change q < z.1 at hlt
      omega
    · intro z hz
      exact hlocal z (List.mem_cons_of_mem _ hz)

private def PrimeCoordinates (xs : Coordinates) : Prop :=
  (∀ x ∈ xs, x.1.Prime) ∧ xs.Pairwise (fun x y => x.1 < y.1)

theorem number_cons (x : ℕ × ℕ) (xs : Coordinates) :
    number (x :: xs) = x.1 ^ x.2 * number xs := rfl

theorem number_append (xs ys : Coordinates) : number (xs ++ ys) = number xs * number ys := by
  simp [number, List.prod_append]

theorem divisorSum_append (xs ys : Coordinates) :
    divisorSum (xs ++ ys) = divisorSum xs * divisorSum ys := by
  simp [divisorSum, List.prod_append]

theorem number_pos {xs : Coordinates} (h : ∀ x ∈ xs, Nat.Prime x.1) : 0 < number xs := by
  induction xs with
  | nil => decide
  | cons x xs ih =>
    rw [number_cons]
    exact Nat.mul_pos (pow_pos (h x (by simp)).pos _)
      (ih (fun y hy => h y (List.mem_cons_of_mem _ hy)))

theorem divisorSum_eq {xs : Coordinates} (hs : PrimeCoordinates xs) :
    divisorSum xs = ∑ d ∈ (number xs).divisors, d := by
  induction xs with
  | nil => decide
  | cons x xs ih =>
    obtain ⟨hp, hlt⟩ := hs
    obtain ⟨horder, htail⟩ := List.pairwise_cons.mp hlt
    have hp' : ∀ y ∈ xs, Nat.Prime y.1 := fun y hy => hp y (List.mem_cons_of_mem _ hy)
    have hcop : (x.1 ^ x.2).Coprime (number xs) := by
      apply Nat.coprime_list_prod_right_iff.mpr
      intro m hm
      obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hm
      exact Nat.coprime_pow_primes _ _ (hp x (by simp)) (hp' y hy) (horder y hy).ne
    rw [number_cons, hcop.sum_divisors_mul, ← ih ⟨hp', htail⟩,
      ← ArithmeticFunction.sigma_one_apply, ArithmeticFunction.sigma_one_apply_prime_pow (hp x (by simp))]
    change powerSum x.1 x.2 * divisorSum xs = _
    rw [powerSum_eq_sum]

private def LastRepeated : Coordinates → Prop
  | [] => True
  | [x] => 2 ≤ x.2
  | _ :: y :: ys => LastRepeated (y :: ys)

theorem powerSum_ge_pow (p e : ℕ) : p^e ≤ powerSum p e := by
  cases e with
  | zero => simp [powerSum]
  | succ e => rw [powerSum]; omega

theorem tail_primes {p : ℕ} {xs : Coordinates} (h : TailFits p xs) :
    ∀ x ∈ xs, x.1.Prime := by
  induction xs generalizing p with
  | nil => simp
  | cons x xs ih =>
    rcases x with ⟨q,e⟩
    obtain ⟨_,_,hq,_,_,ht⟩ := h
    simpa using And.intro hq (ih ht)

theorem powerSum_succ_mul (p e : ℕ) : powerSum p (e+1)=p*powerSum p e+1 := by
  induction e with
  | zero => simp [powerSum,Nat.add_comm]
  | succ e ih =>
    calc
      powerSum p (e+1+1)=powerSum p (e+1)+p^(e+1+1) := rfl
      _=p*powerSum p e+1+p^(e+1)*p := by rw [ih,pow_succ]
      _=p*(powerSum p e+p^(e+1))+1 := by ring
      _=p*powerSum p (e+1)+1 := rfl

private def primeCoordinates (n : ℕ) : List (ℕ × ℕ) :=
  n.primeFactors.sort.map (fun p => (p, n.factorization p))

theorem mem_primeCoordinates {n p a : ℕ} :
    (p, a) ∈ primeCoordinates n ↔ p ∈ n.primeFactors ∧ a = n.factorization p :=
  OddHighExponent.mem_primeCoordinates

theorem primeCoordinates_pairwise (n : ℕ) :
    (primeCoordinates n).Pairwise (fun x y => x.1 < y.1) :=
  OddHighExponent.primeCoordinates_pairwise n

theorem primeCoordinates_length (n : ℕ) :
    (primeCoordinates n).length = n.primeFactors.card := by
  simp [primeCoordinates, Finset.length_sort]

theorem primeCoordinates_prime_pos {n : ℕ} {x : ℕ × ℕ}
    (hx : x ∈ primeCoordinates n) : x.1.Prime ∧ 0 < x.2 :=
  OddHighExponent.primeCoordinates_prime_pos hx

theorem primeCoordinates_odd {n : ℕ} (hn : Odd n) {x : ℕ × ℕ}
    (hx : x ∈ primeCoordinates n) : Odd x.1 :=
  OddHighExponent.primeCoordinates_odd hn hx

theorem primeCoordinates_prod {n : ℕ} (hn : n ≠ 0) :
    ((primeCoordinates n).map (fun x => x.1 ^ x.2)).prod = n :=
  OddHighExponent.primeCoordinates_prod hn

theorem primeCoordinates_three {n : ℕ} (hodd : Odd n) (hthree : 3 ∣ n) :
    ∃ xs : List (ℕ × ℕ), primeCoordinates n = (3, n.factorization 3) :: xs ∧
      ∀ x ∈ xs, 5 ≤ x.1 :=
  OddHighExponent.primeCoordinates_three hodd hthree

private def represented (D : Finset ℕ) (u : ℕ) : Prop :=
  ∃ S ⊆ D, ∑ d ∈ S, d = u

private def subsetBits : List ℕ → ℕ
  | [] => 1
  | d :: rest => let bits := subsetBits rest; bits ||| (bits <<< d)

theorem represented_of_testBit {D : List ℕ} (distinct : D.Nodup) {u : ℕ}
    (hit : (subsetBits D).testBit u = true) : represented D.toFinset u := by
  induction D generalizing u with
  | nil =>
    change (1 : ℕ).testBit u = true at hit
    have eq := Nat.testBit_one_eq_true_iff_self_eq_zero.mp hit
    subst u
    exact ⟨∅,empty_subset _,sum_empty⟩
  | cons d rest ih =>
    obtain ⟨fresh, nodup⟩ := List.nodup_cons.mp distinct
    simp only [subsetBits, Nat.testBit_or, Nat.testBit_shiftLeft, Bool.or_eq_true,
      Bool.and_eq_true, decide_eq_true_eq] at hit
    rcases hit with without | ⟨le,withHead⟩
    · obtain ⟨S,sub,total⟩ := ih nodup without
      rw [List.toFinset_cons]
      exact ⟨S,sub.trans (subset_insert d rest.toFinset),total⟩
    · obtain ⟨S,sub,total⟩ := ih nodup withHead
      have freshS : d ∉ S := fun h => fresh (List.mem_toFinset.mp (sub h))
      rw [List.toFinset_cons]
      refine ⟨insert d S,insert_subset_insert d sub,?_⟩
      rw [sum_insert freshS,total]
      omega

private def prefixDivisors (n : ℕ) : List ℕ :=
  (List.range 147).filter (fun d => decide (0<d ∧ d∣n))

private def closed (n s : ℕ) : Bool :=
  let g := n.gcd s
  let bits := subsetBits (prefixDivisors n)
  decide (74≤g) || (decide (3<g) && (List.range (146/g+1)).all fun k => bits.testBit (g*k))

private theorem singleDivisor {b g E : ℕ} (bPos : 0<b) (hi : E<147) (pos : 0<E)
    (large : 74≤g) (base : g∣b) (excess : g∣E) : ∃ S⊆b.divisors,∑ d∈S,d=E := by
  obtain ⟨k,eq⟩ := excess
  have one : k=1 := by
    by_contra! h
    have two : 2≤k := by
      by_contra! lt
      have zero : k=0 := by omega
      simp [zero] at eq
      omega
    have bigger := Nat.mul_le_mul large two
    omega
  refine ⟨{g},?_,by simpa [one] using eq.symm⟩
  exact Finset.singleton_subset_iff.mpr (Nat.mem_divisors.mpr ⟨base,bPos.ne'⟩)

theorem closed_sound {n s b E : ℕ} (checked : closed n s=true) (prefixDivides : n∣b) (bPos : 0<b)
    (pos : 0<E) (small : E<147) (divides : n.gcd s∣E) : ∃ S⊆b.divisors,∑ d∈S,d=E := by
  let g := n.gcd s
  have base : g∣b := (Nat.gcd_dvd_left _ _).trans prefixDivides
  simp only [closed,Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq] at checked
  rcases checked with large | ⟨gPos,table⟩
  · exact singleDivisor bPos small pos large base divides
  · change (List.range (146/g+1)).all (fun k => (subsetBits (prefixDivisors n)).testBit (g*k)) = true at table
    obtain ⟨k,rfl⟩ := divides
    have kBound : k≤146/g := (Nat.le_div_iff_mul_le (by omega : 0<g)).mpr (by
      change g*k<147 at small
      rw [Nat.mul_comm]
      omega)
    have inRange : k ∈ List.range (146/g+1) := List.mem_range.mpr (Nat.lt_succ_of_le kBound)
    have hit := List.all_eq_true.mp table k inRange
    obtain ⟨S,sub,total⟩ := represented_of_testBit (List.nodup_range.filter _) hit
    refine ⟨S,?_,total⟩
    intro d mem
    have recorded : d∈prefixDivisors n := List.mem_toFinset.mp (sub mem)
    have dvd : d∣n := (decide_eq_true_eq.mp (List.mem_filter.mp recorded).2).2
    exact Nat.mem_divisors.mpr ⟨dvd.trans prefixDivides,bPos.ne'⟩

private def Tiny (cap b s q e : ℕ) : Prop :=
  b*q^e < cap ∧ 2*(b*q^e) < s*powerSum q e ∧ s*powerSum q e < 2*(b*q^e)+147

private theorem large_excess_mono {b s q e d : ℕ} (positive : 0 < q) (order : e ≤ d)
    (large : 2*(b*q^e)+147 ≤ s*powerSum q e) : 2*(b*q^d)+147 ≤ s*powerSum q d := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le order
  clear order
  induction k with
  | zero => simpa using large
  | succ k ih =>
    have exp : e+(k+1) = e+k+1 := by omega
    rw [exp,pow_succ,powerSum_succ_mul]
    have scaled := Nat.mul_le_mul_right q ih
    have bound : 147 ≤ 147*q := Nat.le_mul_of_pos_right _ positive
    calc
      2*(b*(q^(e+k)*q))+147 ≤ (2*(b*q^(e+k))+147)*q := by
        simp only [add_mul,Nat.mul_assoc]
        exact Nat.add_le_add_left bound _
      _ ≤ s*powerSum q (e+k)*q := scaled
      _ ≤ s*(q*powerSum q (e+k)+1) := by
        rw [mul_add,mul_one]
        simpa only [Nat.mul_assoc,Nat.mul_comm,Nat.mul_left_comm] using
          (Nat.le_add_right (s*powerSum q (e+k)*q) s)

/-- Start at exponent two. Stop as soon as the size cap fails or the excess is positive. -/
private def checkPowers (cap b s q : ℕ) : ℕ → ℕ → Bool
  | 0, _ => false
  | fuel+1, e =>
      if cap ≤ b*q^e then true
      else if 2*(b*q^e) < s*powerSum q e then decide (2*(b*q^e)+147 ≤ s*powerSum q e)
      else checkPowers cap b s q fuel (e+1)

theorem checkPowers_sound {cap b s q fuel e : ℕ} (positive : 0 < q)
    (check : checkPowers cap b s q fuel e = true) : ∀ d ≥ e, ¬ Tiny cap b s q d := by
  induction fuel generalizing e with
  | zero => simp [checkPowers] at check
  | succ fuel ih =>
    intro d later tiny
    by_cases capEx : cap ≤ b*q^e
    · have large := capEx.trans (Nat.mul_le_mul_left b (Nat.pow_le_pow_right positive later))
      exact (not_lt_of_ge large) tiny.1
    · by_cases goes : 2*(b*q^e) < s*powerSum q e
      · have large : 2*(b*q^e)+147 ≤ s*powerSum q e := by simpa [checkPowers,capEx,goes] using check
        exact (not_lt_of_ge (large_excess_mono positive later large)) tiny.2.2
      · have step : checkPowers cap b s q fuel (e+1) = true := by simpa [checkPowers,capEx,goes] using check
        by_cases same : d=e
        · subst d
          exact goes tiny.2.1
        · exact ih step d (by omega) tiny

private def lastPrime (b s : ℕ) : ℕ := 2*(s-b)/(2*b-s)+2

theorem lastPrime_eq {b s q : ℕ} (low : b ≤ s) (high : s ≤ 2*b)
    (given : (q:ℤ) = 2*((s:ℤ)-b)/(2*(b:ℤ)-s)+2) : q = lastPrime b s := by
  have converted : (lastPrime b s : ℤ) = 2*((s:ℤ)-b)/(2*(b:ℤ)-s)+2 := by
    unfold lastPrime
    push_cast [Nat.cast_sub low,Nat.cast_sub high]
    rfl
  exact_mod_cast given.trans converted.symm

/-- Advance the current number and its divisor sum by one exponent. -/
private def checkPowersRec (cap q s : ℕ) : ℕ → ℕ → ℕ → Bool
  | 0, _, _ => false
  | fuel+1, n, t =>
      if cap ≤ n then true
      else if 2*n < t then decide (2*n+147 ≤ t)
      else checkPowersRec cap q s fuel (n*q) (t*q+s)

private theorem checkPowersRec_eq (cap b s q fuel e : ℕ) :
    checkPowersRec cap q s fuel (b*q^e) (s*powerSum q e) = checkPowers cap b s q fuel e := by
  induction fuel generalizing e with
  | zero => rfl
  | succ fuel ih =>
    have nextN : b*q^e*q = b*q^(e+1) := by rw [pow_succ,Nat.mul_assoc]
    have nextSum : s*powerSum q e*q+s = s*powerSum q (e+1) := by
      rw [powerSum_succ_mul]
      ring
    simp only [checkPowersRec,checkPowers,nextN,nextSum,ih]

private def checkTerminal (cap b s p : ℕ) : Bool :=
  let q := lastPrime b s
  decide (q < p) || checkPowersRec cap q s 44 (b*q^2) (s*powerSum q 2)

theorem checkTerminal_sound {cap b s p q e : ℕ} (check : checkTerminal cap b s p = true)
    (low : b ≤ s) (high : s ≤ 2*b) (qEq : (q:ℤ) = 2*((s:ℤ)-b)/(2*(b:ℤ)-s)+2)
    (lowerPrime : p ≤ q) (exponent : 2 ≤ e) : ¬ Tiny cap b s q e := by
  have eq := lastPrime_eq low high qEq
  unfold checkTerminal at check
  rw [← eq] at check
  simp only [checkPowersRec_eq,Bool.or_eq_true,decide_eq_true_eq] at check
  rcases check with tooSmall | powers
  · exact (not_lt_of_ge lowerPrime tooSmall).elim
  · have positive : 0 < q := by
      rw [eq,lastPrime]
      exact Nat.zero_lt_succ _
    exact checkPowers_sound positive powers e exponent

private def trial (n : ℕ) : ℕ → ℕ → Bool
  | 0, _ => true
  | fuel+1, p => decide (n%p ≠ 0) && trial n fuel (p+1)

private theorem trial_true (n fuel p : ℕ) : trial n fuel p = true ↔
    ∀ d, p ≤ d → d < p+fuel → ¬ d ∣ n := by
  induction fuel generalizing p with
  | zero =>
    simp only [trial,true_iff,Nat.add_zero]
    intro d lo hi
    omega
  | succ fuel ih =>
    have noFactor : n%p ≠ 0 ↔ ¬ p ∣ n := not_congr Nat.dvd_iff_mod_eq_zero.symm
    simp only [trial,Bool.and_eq_true,decide_eq_true_eq,noFactor,ih]
    constructor
    · rintro ⟨first,rest⟩ d lo hi
      by_cases same : d=p
      · exact same ▸ first
      · exact rest d (by omega) (by omega)
    · intro all
      exact ⟨all p (by omega) (by omega),fun d lo hi => all d (by omega) (by omega)⟩

private def primeTest (n : ℕ) : Bool := decide (2 ≤ n) && trial n (Nat.sqrt n-1) 2

theorem primeTest_true (n : ℕ) : primeTest n = true ↔ n.Prime := by
  simp only [primeTest,Bool.and_eq_true,decide_eq_true_eq,trial_true,Nat.prime_def_le_sqrt]
  constructor
  · exact fun ⟨minimum,trialPass⟩ => ⟨minimum,fun d lo hi => trialPass d lo (by omega)⟩
  · exact fun ⟨minimum,noDivisor⟩ => ⟨minimum,fun d lo hi => noDivisor d lo (by omega)⟩

private def advance : ℕ → ℕ → ℕ
  | 0, p => p
  | fuel+1, p => if primeTest p then p else advance fuel (p+1)

private theorem advance_ge (p fuel : ℕ) : p ≤ advance fuel p := by
  induction fuel generalizing p with
  | zero => rfl
  | succ fuel ih =>
    rw [advance]
    split
    · rfl
    · exact (Nat.le_succ p).trans (ih _)

private theorem advance_le {p q : ℕ} (bound : p ≤ q) (prime : Nat.Prime q) (fuel : ℕ) :
    advance fuel p ≤ q := by
  induction fuel generalizing p with
  | zero => exact bound
  | succ fuel ih =>
    rw [advance]
    split
    · exact bound
    · rename_i composite
      have different : p ≠ q := by
        rintro rfl
        exact composite ((primeTest_true p).mpr prime)
      exact ih (by omega)

private theorem weaken {p q : ℕ} {xs : Coordinates} (bound : p ≤ q) (fit : TailFits q xs) :
    TailFits p xs := by
  cases xs with
  | nil => trivial
  | cons x xs =>
    rcases x with ⟨r,e⟩
    exact ⟨bound.trans fit.1,fit.2⟩

private def minimum : ℕ → ℕ → ℕ
  | _, 0 => 1
  | p, 1 => (advance 32 p)^2
  | p, r+2 => let q := advance 32 p; q*minimum (q+1) (r+1)

private def ceiling : ℕ → ℕ → ℚ
  | _, 0 => 1
  | p, r+1 => let q := advance 32 p; limitingIndex q*ceiling (q+1) r

theorem minimum_le {p : ℕ} {xs : Coordinates} (fit : TailFits p xs) (rep : LastRepeated xs) :
    minimum p xs.length ≤ number xs := by
  induction xs generalizing p with
  | nil => simp [minimum,number]
  | cons x xs ih =>
    rcases x with ⟨q,e⟩
    obtain ⟨hpq,_,prime,_,positive,rest⟩ := fit
    have lower := advance_le hpq prime 32
    cases xs with
    | nil =>
      have product := (Nat.pow_le_pow_left lower 2).trans (Nat.pow_le_pow_right prime.pos rep)
      simpa [minimum,number] using product
    | cons y ys =>
      have base := lower.trans (Nat.le_self_pow positive.ne' q)
      have tail := ih (weaken (by omega : advance 32 p+1 ≤ q+2) rest) rep
      exact Nat.mul_le_mul base tail

theorem prod_le_ceiling {p : ℕ} {xs : Coordinates} (positive : 1 < p) (fit : TailFits p xs) :
    (xs.map fun x => index x.1 x.2).prod ≤ ceiling p xs.length := by
  induction xs generalizing p with
  | nil => simp [ceiling]
  | cons x xs ih =>
    rcases x with ⟨q,e⟩
    obtain ⟨hpq,_,prime,_,_,rest⟩ := fit
    have lower := advance_le hpq prime 32
    have qpos := positive.trans_le (advance_ge p 32)
    have first := (index_le_limitingIndex (e:=e) prime.one_lt).trans (limitingIndex_antitone qpos lower)
    have tail := ih (by omega : 1 < advance 32 p+1) (weaken (by omega : advance 32 p+1 ≤ q+2) rest)
    exact mul_le_mul first tail (coordinate_prod_nonneg xs) (limitingIndex_nonneg qpos)

private def numerator : ℕ → ℕ → ℕ
  | _, 0 => 1
  | p, r+1 => let q := advance 32 p; q * numerator (q+1) r

private def denominator : ℕ → ℕ → ℕ
  | _, 0 => 1
  | p, r+1 => let q := advance 32 p; (q-1) * denominator (q+1) r

theorem denominator_pos {p : ℕ} (pPos : 1<p) (r : ℕ) : 0<denominator p r := by
  induction r generalizing p with
  | zero => simp [denominator]
  | succ r ih =>
    have lower := advance_ge p 32
    exact Nat.mul_pos (by omega) (ih (by omega))

theorem ceiling_eq {p : ℕ} (pPos : 1<p) (r : ℕ) :
    ceiling p r = (numerator p r : ℚ) / denominator p r := by
  induction r generalizing p with
  | zero => simp [ceiling,numerator,denominator]
  | succ r ih =>
    have lower := advance_ge p 32
    simp only [ceiling,numerator,denominator]
    rw [ih (by omega), limitingIndex, div_mul_div_comm]
    push_cast [Nat.cast_sub (show 1 ≤ advance 32 p by omega)] <;> rfl

private def encodedAdvances : ℕ := 3191625899939981136322454631748419334970917974506736574612983370178193977180316812787976688361892203146826282547449566601237215519168548374386683986351410594246259041121277553776543614676147861983572849396882957225696403213078033900601724017588416118087027517633111768191950734066320479457603099103851293676033297127083704932050177099802495045704163485761763530689597527492571039449919010766292961213442506238901305382749968191918150216368681407441160353745903501121333304440922561516675446816816340987786730079781180766964051102891873232044308343197117818737724411904283879287784282348372704147310924898002130280660216044620948028370320944927170764284921758026975504426010964334919836093549803816800716531037651880919521199481947762079018442382984163559382449317971546686795680806606428611315329915833458761406074432668596550864685543662426377033924760229771272852677240689761123636706199990503145825684750324642252531871762161692943033346688180245916746927623476475798360689874775086762598150635357794252980780728464747741668622827104147474666806212222535700624144631309950898997052824903437944370757470172802943932193612781031804565991559021350898103088121474206549514838227124359365079418430352575673032762014869985921921435158173540578157847318414599326319831566840541138818358987531435208764160557243893568432748560648733536231330542902921304017647770750550935048655787982039293862675053401083272952212467721132966399142165839252874688241656038780232145835483835555884030312328496915496788277591286968855450297186788870957225188263908663855268119592359019536436894758291327802631678557987586903350854065089027466882006639617364450450038471548389601535327409089085956217628639482327957473119021120226339051702972138093564257192972813700722784176915414096961320971856797608432835468445089428283676195502871178353955178391364100130591232549176684680747986529006278912770429618405340817970907196346367770820679272711332359516871679731404343398543020420372881850172609919125705991267982040246152488447235809729234441984568282197709326325245057792603681629111078023457221366579960091297371520731497362572140565008431817190879448281923218454861994318379920707062658787611324717625453955606795881526006623170764896070833153499092386555780282576003788358354130478817295290077791903899733564144501186777822775874311737682711752467251979011724055525121318046672217823458788119585782085484285733663049957682401471491878177901719302236821414108704703136061888870929746091154493018935504335702359275662892903556217272445469456011320285679791990695068251062492956821815628917585976830916156630569826988996034376833897290139013583779254605085550299226133625675010192011094047968016689340279763218129277334974264078249733827801751985163962075761622913979256079766459183446695020730676708174822123921655997166937905205707997100022919895533306833391941382717557095952686906663386539523901990743705227517833372735952518943312076177625014010432364590603918333941628919719170855935655385045358218291038988959118784896024102902242133346570130982742449637442067858455281772728083564501966378679617505148086494935408403269004230805247236301980564419246719060268749797349868210980116197477524876738336554782402778529049099351234365311139526068582580985116312358916565990947915065959096133117532227666375531650156660741940002698049355997566684093244777297777735898213442696576979619575130536800323461138970841090

private def tableAdvance (p : ℕ) : ℕ := (encodedAdvances >>> (11*p)) % 2048

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem tableChecked :
    (List.range 1024).all (fun p => decide (tableAdvance p = advance 32 p)) = true := by decide +kernel

private def cachedAdvance (p : ℕ) : ℕ :=
  if p < 1024 then tableAdvance p else advance 32 p

private theorem cachedAdvance_eq (p : ℕ) : cachedAdvance p = advance 32 p := by
  unfold cachedAdvance
  split
  · rename_i small
    exact decide_eq_true_eq.mp (List.all_eq_true.mp tableChecked p (List.mem_range.mpr small))
  · rfl

private theorem advance_eq_self (p : ℕ) : advance 32 p = p ↔ primeTest p = true := by
  change (if primeTest p then p else advance 31 (p+1)) = p ↔
    primeTest p = true
  by_cases test : primeTest p = true
  · simp [test]
  · have notEqual : advance 31 (p+1) ≠ p := by have lower := advance_ge (p+1) 31; omega
    simp [test,notEqual]

private def primeFast (p : ℕ) : Bool :=
  if p < 1024 then decide (cachedAdvance p = p) else primeTest p

theorem primeFast_true (p : ℕ) : primeFast p = true ↔ p.Prime := by
  unfold primeFast
  split
  · rw [decide_eq_true_eq,cachedAdvance_eq,advance_eq_self,primeTest_true]
  · exact primeTest_true p

private def cachedMinimum : ℕ → ℕ → ℕ
  | _, 0 => 1
  | p, 1 => (cachedAdvance p)^2
  | p, r+2 => let q := cachedAdvance p; q*cachedMinimum (q+1) (r+1)

private def cachedNumerator : ℕ → ℕ → ℕ
  | _, 0 => 1
  | p, r+1 => let q := cachedAdvance p; q*cachedNumerator (q+1) r

private def cachedDenominator : ℕ → ℕ → ℕ
  | _, 0 => 1
  | p, r+1 => let q := cachedAdvance p; (q-1)*cachedDenominator (q+1) r

theorem cachedMinimum_eq (p r : ℕ) : cachedMinimum p r = minimum p r := by
  induction r using Nat.twoStepInduction generalizing p with
  | zero => rfl
  | one => simp [cachedMinimum,minimum,cachedAdvance_eq]
  | more r _ ih => simp only [cachedMinimum,minimum,cachedAdvance_eq,ih]

theorem cachedNumerator_eq (p r : ℕ) : cachedNumerator p r = numerator p r := by
  induction r generalizing p with
  | zero => rfl
  | succ r ih => simp only [cachedNumerator,numerator,cachedAdvance_eq,ih]

theorem cachedDenominator_eq (p r : ℕ) : cachedDenominator p r = denominator p r := by
  induction r generalizing p with
  | zero => rfl
  | succ r ih => simp only [cachedDenominator,denominator,cachedAdvance_eq,ih]

private def Candidate (b s q e : ℕ) : Prop :=
  (¬ ∃ S⊆b.divisors,∑ d∈S,d = s*powerSum q e-2*(b*q^e)) ∧
  b ≤ s ∧ s < 2*b ∧ (q : ℤ) = 2*((s:ℤ)-b)/(2*(b:ℤ)-s)+2 ∧
    Tiny (10^21) b s q e

/-- The first `r` remaining factors belong to the base. The last factor is repeated. -/
private def Search (n s p r : ℕ) : Prop :=
  ∀ xs : Coordinates, xs.length = r → ∀ q e : ℕ, 2 ≤ e →
    TailFits p (xs ++ [(q,e)]) → ¬ Candidate (n*number xs) (s*divisorSum xs) q e

private def Power (n s p e r : ℕ) : Prop :=
  ∀ a, e ≤ a → Search (n*p^a) (s*powerSum p a) (p+2) r

private theorem last_repeated (xs : Coordinates) {q e : ℕ} (rep : 2 ≤ e) :
    LastRepeated (xs ++ [(q,e)]) := by
  induction xs with
  | nil => simpa [LastRepeated] using rep
  | cons x xs ih =>
    cases xs with
    | nil => simpa [LastRepeated] using rep
    | cons y ys => simpa [LastRepeated] using ih

private theorem totalNumber (xs : Coordinates) (q e : ℕ) :
    number (xs ++ [(q,e)]) = number xs*q^e := by
  rw [number_append]
  simp [number]

private theorem totalSigma (xs : Coordinates) (q e : ℕ) :
    divisorSum (xs ++ [(q,e)]) = divisorSum xs*powerSum q e := by
  rw [divisorSum_append]
  simp [divisorSum]

theorem close_size {n s p r : ℕ} (bound : 10^21 ≤ n*minimum p (r+1)) :
    Search n s p r := by
  intro xs count q e repeated fits candidate
  have size := minimum_le fits (last_repeated xs repeated)
  simp only [List.length_append,List.length_singleton,count,totalNumber] at size
  have total := bound.trans (Nat.mul_le_mul_left n size)
  have actual := candidate.2.2.2.2.1
  simp only [Nat.mul_assoc] at actual
  exact (not_lt_of_ge total) actual

private theorem number_le_sigma (xs : Coordinates) : number xs ≤ divisorSum xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [number_cons,divisorSum,List.map_cons,List.prod_cons] at ⊢ ih
    exact Nat.mul_le_mul (powerSum_ge_pow x.1 x.2) ih

theorem close_high {n s p r : ℕ} (bound : 2*n ≤ s) : Search n s p r := by
  intro xs _ q e _ _ candidate
  have le := Nat.mul_le_mul bound (number_le_sigma xs)
  simp only [Nat.mul_assoc] at le
  exact (not_le_of_gt candidate.2.2.1) le

private theorem close_common {a b n s p r : ℕ} (check : closed a b=true)
    (first : a∣n) (second : b∣s) : Search n s p r := by
  intro xs _ q e _ _ candidate
  let g := a.gcd b
  let base := n*number xs
  let sigma := s*divisorSum xs
  let twice := 2*(base*q^e)
  let total := sigma*powerSum q e
  have lt : twice<total := candidate.2.2.2.2.2.1
  have cap : total<twice+147 := candidate.2.2.2.2.2.2
  have basePos : 0<base := by have := candidate.2.2.1; omega
  have intoBase : a∣base := first.trans (dvd_mul_right _ _)
  have gNum : g∣base := (Nat.gcd_dvd_left _ _).trans intoBase
  have gSum : g∣sigma := (Nat.gcd_dvd_right _ _).trans (second.trans (dvd_mul_right _ _))
  have gTwice : g∣twice := dvd_mul_of_dvd_right (gNum.trans (dvd_mul_right _ _)) _
  have gTotal : g∣total := gSum.trans (dvd_mul_right _ _)
  have positive : 0<total-twice := by omega
  have small : total-twice<147 := by omega
  exact candidate.1 (closed_sound check intoBase basePos positive small
    (Nat.dvd_sub gTotal gTwice))

private theorem close_gcd {n s p r : ℕ} (check : closed n s=true) : Search n s p r :=
  close_common check (dvd_refl _) (dvd_refl _)

private theorem close_power_gcd {n s p e r : ℕ} (check : closed n s=true) : Power n s p e r := by
  intro a _
  exact close_common check (dvd_mul_right _ _) (dvd_mul_right _ _)

private theorem prefix_index (n s : ℕ) (xs : Coordinates) :
    ((s*divisorSum xs:ℕ):ℚ)/((n*number xs:ℕ):ℚ) =
      (s:ℚ)/n * (xs.map fun x => index x.1 x.2).prod := by
  rw [coordinate_index_eq]
  push_cast
  rw [div_mul_div_comm]

theorem close_low {n s p r : ℕ} (positive : 1 < p)
    (bound : s*numerator p (r+1) ≤ 2*n*denominator p (r+1)) : Search n s p r := by
  intro xs count q e repeated fits candidate
  let tail := xs ++ [(q,e)]
  have length : tail.length = r+1 := by simp [tail,count]
  have hn : 0<n := by
    by_contra! h
    have zero : n=0 := by omega
    have absurd := candidate.2.2.1
    simp [zero] at absurd
  have denom : 0<n*denominator p (r+1) := Nat.mul_pos hn (denominator_pos positive _)
  have upper : (s:ℚ)/n * ceiling p (r+1) ≤ 2 := by
    rw [ceiling_eq positive _, div_mul_div_comm]
    have pos : (0:ℚ) < n*denominator p (r+1) := by exact_mod_cast denom
    rw [div_le_iff₀ pos]
    exact_mod_cast (show s*numerator p (r+1) ≤ 2*(n*denominator p (r+1)) by
      simpa only [Nat.mul_assoc] using bound)
  have ratio := prod_le_ceiling positive fits
  change (tail.map fun x => index x.1 x.2).prod ≤ ceiling p tail.length at ratio
  rw [length] at ratio
  have limit := (mul_le_mul_of_nonneg_left ratio (show 0≤(s:ℚ)/n by positivity)).trans upper
  have actual := candidate.2.2.2.2.2.1
  change 2*((n*number xs)*q^e) < (s*divisorSum xs)*powerSum q e at actual
  have full : 2*(n*number tail) < s*divisorSum tail := by
    simpa only [tail,totalNumber,totalSigma,Nat.mul_assoc] using actual
  have nTail : 0<n*number tail := Nat.mul_pos hn (number_pos (tail_primes fits))
  have excessive : (2:ℚ) < ((s*divisorSum tail:ℕ):ℚ)/((n*number tail:ℕ):ℚ) := by
    rw [lt_div_iff₀ (by exact_mod_cast nTail)]
    exact_mod_cast full
  rw [prefix_index] at excessive
  exact (not_lt_of_ge limit) excessive

private theorem prefix_high_mono (n s p : ℕ) {e a : ℕ} (order : e≤a)
    (bound : 2*(n*p^e) ≤ s*powerSum p e) : 2*(n*p^a) ≤ s*powerSum p a := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le order
  clear order
  induction k with
  | zero => simpa using bound
  | succ k ih =>
    have exp : e+(k+1)=e+k+1 := by omega
    rw [exp,pow_succ,powerSum_succ_mul]
    calc
      2*(n*(p^(e+k)*p)) = (2*(n*p^(e+k)))*p := by ac_rfl
      _ ≤ (s*powerSum p (e+k))*p := Nat.mul_le_mul_right p ih
      _ = s*(p*powerSum p (e+k)) := by ac_rfl
      _ ≤ s*(p*powerSum p (e+k)+1) := Nat.mul_le_mul_left _ (Nat.le_succ _)

theorem close_power_high {n s p e r : ℕ} (bound : 2*(n*p^e) ≤ s*powerSum p e) :
    Power n s p e r := by
  intro a order
  exact close_high (prefix_high_mono n s p order bound)

theorem close_power_size {n s p e r : ℕ} (positive : 0 < p)
    (bound : 10^21 ≤ (n*p^e)*minimum (p+2) (r+1)) : Power n s p e r := by
  intro a order
  have advanced := Nat.mul_le_mul_left n (Nat.pow_le_pow_right positive order)
  exact close_size (bound.trans (Nat.mul_le_mul_right _ advanced))

theorem close_power_low {n s p e r : ℕ} (positive : 1 < p)
    (bound : s*p*numerator (p+2) (r+1) ≤ 2*n*(p-1)*denominator (p+2) (r+1)) :
    Power n s p e r := by
  intro a _
  apply close_low (by omega : 1 < p+2)
  have hp : (1:ℚ) < p := by exact_mod_cast positive
  have hp0 : 0<p := by omega
  have h := index_le_limitingIndex (p:=p) (e:=a) positive
  unfold index limitingIndex at h
  rw [div_le_div_iff₀ (pow_pos (by exact_mod_cast hp0) _) (sub_pos.mpr hp)] at h
  have geom : powerSum p a*(p-1) ≤ p*p^a := by
    exact_mod_cast (show (powerSum p a : ℚ)*((p-1:ℕ):ℚ) ≤ (p:ℚ)*(p:ℚ)^a by
      rwa [Nat.cast_sub (by omega : 1≤p),Nat.cast_one])
  have le : (s*powerSum p a*numerator (p+2) (r+1))*(p-1) ≤
      (2*(n*p^a)*denominator (p+2) (r+1))*(p-1) := by
    calc
      _ = (s*numerator (p+2) (r+1))*(powerSum p a*(p-1)) := by ac_rfl
      _ ≤ (s*numerator (p+2) (r+1))*(p*p^a) := Nat.mul_le_mul_left _ geom
      _ = (s*p*numerator (p+2) (r+1))*p^a := by ac_rfl
      _ ≤ (2*n*(p-1)*denominator (p+2) (r+1))*p^a := Nat.mul_le_mul_right _ bound
      _ = _ := by ac_rfl
  exact Nat.le_of_mul_le_mul_right le (by omega : 0 < p-1)

theorem close_terminal {n s p : ℕ} (check : checkTerminal (10^21) n s p = true) :
    Search n s p 0 := by
  intro xs count q e repeated fits candidate
  have empty : xs=[] := List.eq_nil_iff_length_eq_zero.mpr count
  subst xs
  have lower : p ≤ q := fits.1
  have current : Candidate n s q e := by simpa [number,divisorSum] using candidate
  exact checkTerminal_sound check current.2.1 current.2.2.1.le
    current.2.2.2.1 lower repeated current.2.2.2.2

theorem split_power {n s p e r : ℕ}
    (fixed : Search (n*p^e) (s*powerSum p e) (p+2) r)
    (higher : Power n s p (e+1) r) : Power n s p e r := by
  intro a order
  by_cases equal : a=e
  · subst a
    exact fixed
  · exact higher a (by omega)

theorem split_prime {n s p r : ℕ} (odd : Odd p)
    (skip : Search n s (p+2) (r+1)) (take : p.Prime → Power n s p 1 r) :
    Search n s p (r+1) := by
  intro xs length q e repeated fits candidate
  cases xs with
  | nil => simp at length
  | cons x xs =>
    rcases x with ⟨p',a⟩
    obtain ⟨ordered,primeBound,prime,odd',positive,rest⟩ := fits
    by_cases same : p'=p
    · subst p'
      have size : xs.length = r := by simpa using length
      apply take prime a positive xs size q e repeated rest
      simpa only [number_cons,divisorSum,List.map_cons,List.prod_cons,Nat.mul_assoc] using candidate
    · have separated : p+2 ≤ p' := by
        obtain ⟨u,hu⟩ := odd
        obtain ⟨v,hv⟩ := odd'
        omega
      exact skip ((p',a)::xs) length q e repeated ⟨separated,primeBound,prime,odd',positive,rest⟩ candidate

theorem split_jump {n s p r B : ℕ} (oddB : Odd B) (bound : 2*n*B ≤ s*(1+B))
    (after : Search n s (B+2) (r+1)) : Search n s p (r+1) := by
  by_cases high : 2*n ≤ s
  · exact close_high high
  · intro xs length q e repeated fits candidate
    cases xs with
    | nil => simp at length
    | cons x xs =>
      rcases x with ⟨p',a⟩
      obtain ⟨ordered,primeBound,prime,odd',positive,rest⟩ := fits
      by_cases inside : p' ≤ B
      · let k := 2*n-s
        have eq : 2*n = s+k := by dsimp [k]; omega
        have boundary := bound
        rw [eq,Nat.add_mul,Nat.mul_add,Nat.mul_one] at boundary
        have gap : k*B ≤ s := by omega
        have step := (Nat.mul_le_mul_left k inside).trans gap
        have initial : 2*(n*p'^1) ≤ s*powerSum p' 1 := by
          calc
            2*(n*p'^1) = s*p' + k*p' := by rw [pow_one,← Nat.mul_assoc,eq,Nat.add_mul]
            _ ≤ s*p'+s := Nat.add_le_add_left step _
            _ = s*powerSum p' 1 := by simp [powerSum,Nat.mul_add,Nat.add_comm]
        have size : xs.length = r := by simpa using length
        apply close_power_high initial a positive xs size q e repeated rest
        simpa only [number_cons,divisorSum,List.map_cons,List.prod_cons,Nat.mul_assoc] using candidate
      · have separated : B+2 ≤ p' := by
          obtain ⟨u,hu⟩ := oddB
          obtain ⟨v,hv⟩ := odd'
          omega
        exact after ((p',a)::xs) length q e repeated ⟨separated,primeBound,prime,odd',positive,rest⟩ candidate

private def terminal (n s p : ℕ) : Bool :=
  closed n s || checkTerminal (10^21) n s p || !(primeFast (lastPrime n s))

theorem terminal_sound {n s p : ℕ} (verified : terminal n s p = true) : Search n s p 0 := by
  simp only [terminal,Bool.or_eq_true,decide_eq_true_eq] at verified
  rcases verified with (common | arithmetic) | composite
  · exact close_gcd common
  · exact close_terminal arithmetic
  · intro xs count q e repeated fits candidate
    have empty : xs=[] := List.eq_nil_iff_length_eq_zero.mpr count
    subst xs
    have current : Candidate n s q e := by simpa [number,divisorSum] using candidate
    have eq := lastPrime_eq current.2.1 current.2.2.1.le current.2.2.2.1
    have prime : q.Prime := fits.2.2.1
    have result := (primeFast_true q).mpr prime
    simp [←eq,result] at composite

private inductive State where
  | scan (n s p r : ℕ)
  | power (n s p e r : ℕ)
  deriving DecidableEq

private def State.Closed : State → Prop
  | .scan n s p r => Search n s p r
  | .power n s p e r => Power n s p e r

private def simpleBounds : State → Bool
  | .scan n s p r =>
      closed n s || decide (10^21 ≤ n*cachedMinimum p (r+1)) || decide (2*n ≤ s) ||
      decide (1<p ∧ s*cachedNumerator p (r+1) ≤ 2*n*cachedDenominator p (r+1))
  | .power n s p e r =>
      closed n s || decide (0<p ∧ 10^21 ≤ (n*p^e)*cachedMinimum (p+2) (r+1)) ||
      decide (2*(n*p^e) ≤ s*powerSum p e) ||
      decide (1<p ∧ s*p*cachedNumerator (p+2) (r+1) ≤ 2*n*(p-1)*cachedDenominator (p+2) (r+1))

theorem simpleBounds_sound {st : State} (verified : simpleBounds st = true) : st.Closed := by
  cases st with
  | scan n s p r =>
    simp only [simpleBounds,Bool.or_eq_true,decide_eq_true_eq,cachedMinimum_eq,cachedNumerator_eq,cachedDenominator_eq] at verified
    rcases verified with (((common | size) | high) | ⟨positive,low⟩)
    · exact close_gcd common
    · exact close_size size
    · exact close_high high
    · exact close_low positive low
  | power n s p e r =>
    simp only [simpleBounds,Bool.or_eq_true,decide_eq_true_eq,cachedMinimum_eq,cachedNumerator_eq,cachedDenominator_eq] at verified
    rcases verified with (((common | ⟨positive,size⟩) | high) | ⟨positive,low⟩)
    · exact close_power_gcd common
    · exact close_power_size positive size
    · exact close_power_high high
    · exact close_power_low positive low

private def bisectOdd (test : ℕ → Bool) (start : ℕ) : ℕ → ℕ → ℕ → ℕ
  | 0, lo, _ => start+2*lo
  | fuel+1, lo, hi =>
      if lo+1 < hi then
        let mid := (lo+hi)/2
        if test (start+2*mid) then bisectOdd test start fuel mid hi
        else bisectOdd test start fuel lo mid
      else start+2*lo

private def prefixHigh (n s p : ℕ) : Bool := decide (2*n*p ≤ s*(1+p))

private def automatic : ℕ → State → Bool
  | _, .scan n s p 0 => terminal n s p
  | 0, st => simpleBounds st
  | fuel+1, .power n s p e r => simpleBounds (.power n s p e r) ||
      (automatic fuel (.scan (n*p^e) (s*powerSum p e) (p+2) r) &&
        automatic fuel (.power n s p (e+1) r))
  | fuel+1, .scan n s p (r+1) => simpleBounds (.scan n s p (r+1)) ||
      if prefixHigh n s p then
        let high := bisectOdd (prefixHigh n s) p 64 0 ((Nat.sqrt ((10^21)/n)+2-p)/2+1)
        decide (Odd high) && prefixHigh n s high && automatic fuel (.scan n s (high+2) (r+1))
      else
        decide (Odd p) && automatic fuel (.scan n s (p+2) (r+1)) &&
          (if primeFast p then automatic fuel (.power n s p 1 r) else true)

theorem automatic_sound {fuel : ℕ} {st : State} (verified : automatic fuel st = true) :
    st.Closed := by
  induction fuel generalizing st with
  | zero =>
    cases st with
    | power n s p e r => exact simpleBounds_sound verified
    | scan n s p r =>
      cases r with
      | zero => exact terminal_sound verified
      | succ r => exact simpleBounds_sound verified
  | succ fuel ih =>
    cases st with
    | power n s p e r =>
      simp only [automatic,Bool.or_eq_true,Bool.and_eq_true] at verified
      rcases verified with simple | branch
      · exact simpleBounds_sound simple
      · exact split_power (ih branch.1) (ih branch.2)
    | scan n s p r =>
      cases r with
      | zero => exact terminal_sound verified
      | succ r =>
        simp only [automatic,Bool.or_eq_true] at verified
        rcases verified with simple | branch
        · exact simpleBounds_sound simple
        · by_cases upper : prefixHigh n s p = true
          · rw [if_pos upper] at branch
            simp only [Bool.and_eq_true,prefixHigh,decide_eq_true_eq] at branch
            exact split_jump branch.1.1 branch.1.2 (ih branch.2)
          · simp only [if_neg upper,Bool.and_eq_true,decide_eq_true_eq] at branch
            apply split_prime branch.1.1 (ih branch.1.2)
            intro prime
            exact ih (by simpa only [if_pos ((primeFast_true p).mpr prime)] using branch.2)

private inductive Certificate where
  | done
  | prime (skip take : Certificate)
  | exponent (fixed higher : Certificate)
  | jump (bound : ℕ) (rest : Certificate)
  | automatic
  | solved (index : ℕ)

private def KnownClosed : List State → Prop
  | [] => True
  | head :: tail => head.Closed ∧ KnownClosed tail

private theorem closed_at {states : List State} (known : KnownClosed states)
    {index : ℕ} {st : State} (matchState : states[index]? = some st) : st.Closed := by
  induction states generalizing index with
  | nil => simp at matchState
  | cons head tail ih =>
    cases index with
    | zero =>
      have equal : head = st := by simpa using matchState
      exact equal ▸ known.1
    | succ next => exact ih (index:=next) known.2 (by simpa using matchState)

private def checkCertificate (available : List State) : State → Certificate → Bool
  | st, .done => automatic 0 st
  | st, .automatic => automatic 16 st
  | st, .solved index => decide (available[index]? = some st)
  | .power n s p e r, .exponent fixed higher =>
      checkCertificate available (.scan (n*p^e) (s*powerSum p e) (p+2) r) fixed &&
      checkCertificate available (.power n s p (e+1) r) higher
  | .scan n s p (r+1), .prime skip take =>
      decide (Odd p) && checkCertificate available (.scan n s (p+2) (r+1)) skip &&
      (if primeFast p then checkCertificate available (.power n s p 1 r) take else true)
  | .scan n s _ (r+1), .jump B rest =>
      decide (Odd B) && prefixHigh n s B && checkCertificate available (.scan n s (B+2) (r+1)) rest
  | _, _ => false

theorem checkCertificate_sound (cert : Certificate) (st : State) (available : List State)
    (known : KnownClosed available) (verified : checkCertificate available st cert = true) : st.Closed := by
  induction cert generalizing st with
  | done => exact automatic_sound verified
  | automatic => exact automatic_sound verified
  | solved index =>
    simp only [checkCertificate,decide_eq_true_eq] at verified
    exact closed_at known verified
  | exponent fixed higher ihFirst ihSecond =>
    cases st with
    | scan n s p r => simp [checkCertificate] at verified
    | power n s p e r =>
      simp only [checkCertificate,Bool.and_eq_true] at verified
      exact split_power (ihFirst _ verified.1) (ihSecond _ verified.2)
  | prime skip take ihFirst ihSecond =>
    cases st with
    | power n s p e r => simp [checkCertificate] at verified
    | scan n s p r =>
      cases r with
      | zero => simp [checkCertificate] at verified
      | succ r =>
        simp only [checkCertificate,Bool.and_eq_true,decide_eq_true_eq] at verified
        apply split_prime verified.1.1 (ihFirst _ verified.1.2)
        intro prime
        exact ihSecond _ (by simpa only [if_pos ((primeFast_true p).mpr prime)] using verified.2)
  | jump B rest ih =>
    cases st with
    | power n s p e r => simp [checkCertificate] at verified
    | scan n s p r =>
      cases r with
      | zero => simp [checkCertificate] at verified
      | succ r =>
        simp only [checkCertificate,Bool.and_eq_true,prefixHigh,decide_eq_true_eq] at verified
        exact split_jump verified.1.1 verified.1.2 (ih _ verified.2)

private def readPositive : ℕ → ℕ → ℕ × ℕ
  | 0, code => (1, code)
  | fuel+1, code =>
      if code % 2 = 0 then (1, code / 2)
      else
        let result := readPositive fuel (code / 2)
        (2 * result.1 + result.2 % 2, result.2 / 2)

/-- Prefix decoding is untrusted data preparation: the existing logical
certificate checker verifies the resulting tree independently. -/
private def decodeAux : ℕ → ℕ → Certificate × ℕ
  | 0, code => (.done, code)
  | fuel+1, code =>
      if code % 2 = 0 then (.done, code / 2)
      else if code / 2 % 2 = 0 then
        let left := decodeAux fuel (code / 4)
        let right := decodeAux fuel left.2
        (.prime left.1 right.1, right.2)
      else if code / 4 % 2 = 0 then
        let left := decodeAux fuel (code / 8)
        let right := decodeAux fuel left.2
        (.exponent left.1 right.1, right.2)
      else if code / 8 % 2 = 0 then
        let bound := readPositive fuel (code / 16)
        let rest := decodeAux fuel bound.2
        (.jump bound.1 rest.1, rest.2)
      else if code / 16 % 2 = 0 then (.automatic, code / 32)
      else
        let index := readPositive fuel (code / 32)
        (.solved (index.1 - 1), index.2)

private def decode (fuel code : ℕ) : Certificate × ℕ :=
  decodeAux fuel code

private def dictionary : Array (Array (ℕ × ℕ)) := #[
  #[(0x5555,2), (0xaaaa,2), (0x55555555,4), (0xaaaaaaaa,4), (0x5555555555555555,8), (0xaaaaaaaaaaaaaaaa,8), (0xc18,2), (0x1830,2), (0x55555555555555555555555555555555,16), (0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa,16), (0x630,2), (0xc60,2), (0x555555,3), (0x1860,2), (0x3060,2), (0xaaaaaa,3)],
  #[(0x618,2), (0x6183,2), (0x3186,2), (0x618c,2), (0xc183,2), (0x3180,2), (0x1863,2), (0x18c,2), (0xc306,2), (0xc18c,2), (0xc618,2), (0xc0c,2), (0x8630,2), (0xc603,2), (0x5555555555,5), (0x1bd5,2)],
  #[(0xc063,2), (0xaaaaaaaaaa,5), (0x3183,2), (0xc060,2), (0x306,2), (0xdea,2), (0x180c,2), (0x5555555555555555555555555555555555555555555555555555555555555555,32), (0x30c,2), (0xc186,2), (0xaaaaaaaaaaaa,6), (0x3063,2), (0x63018,3), (0xc030,2), (0x55555555555555,7), (0xc181,2)],
  #[(0x183,2), (0xc3,2), (0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa,32), (0x618c3,3), (0x180,2), (0xc0c3,2), (0xaaaaaaaaaaaaaa,7), (0x555555555555,6), (0x60c,2), (0x61830,3), (0xc60c,2), (0x18630c,3), (0xc180,2), (0x6180,2), (0x60c18,3), (0xfdd8,2)],
  #[(0xf555,2), (0xfbb0,2), (0x3030,2), (0x618c30,3), (0xf3de,2), (0x7aaa,2), (0xf55555,3), (0x7aaaaa,3), (0x186,2), (0x30c18,3), (0x63060,3), (0x18630,3), (0xc3186,3), (0x603,2), (0x7eec,2), (0xfeec,2)],
  #[(0x180c60,3), (0x7bcf,2), (0x30c618,3), (0x6f55,2), (0x79ef,2), (0xbd55,2), (0xc79e,2), (0xaaab,2), (0xfbb3,2), (0x318630,3), (0x60,2), (0xe7bc,2), (0xd555,2), (0xf760,2), (0xc318,2), (0xcf1e,2)],
  #[(0xf79e,2), (0x3c78,2), (0xf555555555,5), (0xc31860,4), (0x79e3,2), (0xc3060c60,4), (0xfdd9,2), (0xbd5555,3), (0xdeaaaa,3), (0x6f5555,3), (0xaaaaaaaaaaaaaaaaab,9), (0xf5555555,4), (0x7aaaaaaa,4), (0xc3060,3), (0x3f76,2), (0x3de0,2)],
  #[(0xf1ef,2), (0x6181,2), (0xc6031830,4), (0x30c0,2), (0x181,2), (0x7f76,2), (0x1860c0,3), (0xeaaaaa,3), (0xeaaa,2), (0xc18630,3), (0xdeaa,2), (0xe78f,2), (0x55555555555555555555555555,13), (0xf78f,2), (0xc1830c18,4), (0x63018c,3)],
  #[(0xf3c7,2), (0x3de3,2), (0x78f0,2), (0xc1860c0c,4), (0xc0c18,3), (0x3d55,2), (0xbd55555555,5), (0xd55555,3), (0x3180c6,3), (0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa,24), (0x630c6,3), (0x60c60,3), (0xf766,2), (0x183060,3), (0xde3c,2), (0xf767,2)],
  #[(0xeaaaaaaaaa,5), (0x180c618c,4), (0x6f55555555,5), (0xc300,2), (0x30c6180,4), (0x618303,3), (0x3fbb,2), (0x7aaaaaaaaa,5), (0xcf78,2), (0xc18c063,4), (0xc6031863,4), (0x180c18,3), (0x3180c0,3), (0x18600c,3), (0x6300,2), (0xbf76,2)],
  #[(0x37aaaa,3), (0xd555555555,5), (0xc1818630,4), (0x600,2), (0xc6030,3), (0xc18186,3), (0x3c7b,2), (0x6f5,2), (0x60c18c,3), (0xdd9e,2), (0x555555555555555555555555555555555555555555555555,24), (0x60c0c3,3), (0x7aaaaaaaaaaa,6), (0xf1e3,2), (0xc1831830,4), (0x37aa,2)],
  #[(0x3063018c,4), (0x1860c60,4), (0xdd86,2), (0xf1e1,2), (0x55555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555,64), (0x3180c618,4), (0xdd83,2), (0x30c6183,4), (0xc6183,3), (0x18630c0,4), (0xbd555555,4), (0x555555555555555556,9), (0xc18c063060,5), (0x18630c18,4), (0x3018,2), (0xdeaaaaaaaa,5)],
  #[(0x6183063018,5), (0xeaaaaaaa,4), (0x3180c60c,4), (0x37aaaaaaaa,5), (0x186060,3), (0x1e78,2), (0x318060,3), (0xf55555555555,6), (0x3de7,2), (0xc61830,3), (0xaaaaaaaaaaaaaaaaac,9), (0xc03,2), (0xf763,2), (0xc78f,2), (0xc3180c,3), (0xf783,2)],
  #[(0x61bd5,3), (0xff76,2), (0x618c30,4), (0xfbb1,2), (0xeecc,2), (0x3d5555,3), (0xc0630c18,4), (0x1800,2), (0x3eec,2), (0xd5555555,4), (0x1e7bcf,3), (0x7dd8,2), (0x630618c,4), (0xc183180c618c,6), (0xeecf,2), (0xeaaaaaaaaaaa,6)],
  #[(0x7dd9,2), (0x18030c618,5), (0x3180c60c18,5), (0x183063,3), (0x1860c0c3,4), (0xbd56,2), (0xc030,3), (0x183018,3), (0xdd98,2), (0x7aaaaaaaaaaaaaaa,8), (0x1fbb,2), (0x1e3c,2), (0xdd8f,2), (0x600c31860,5), (0xdeaaaaaa,4), (0x6f555555,4)],
  #[(0xc01860,3), (0x18c3060,4), (0xc19e,2), (0xc0c1830,4), (0x3180c183,4), (0xbc1e,2), (0x3186300c,4), (0x303018,3), (0x79e0,2), (0xc6018,3), (0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa,64), (0x7aaaaaaaaaaaaa,7), (0xc18183,3), (0x60c3060,4), (0xc0600c3186,5), (0x1860c603183,6)]
]

private def inflate : ℕ → ℕ → ℕ
  | 0, _ => 0
  | count + 1, word =>
      let token := word % 512
      let index := token - 256
      let row := dictionary[index / 16]?.getD #[]
      let entry := if token < 256 then (token,1) else row[index % 16]?.getD (0,1)
      entry.1 + 256 ^ entry.2 * inflate count (word / 512)

private def s0 : State := .scan 168399 314880 17 2
private def z0 : Certificate := (decode 4096 (inflate 111 0xd8d06d462a691395cc34f7c2b28eb07878dec3cf0a89e03c074f60179eb3cf7ed451b327b5b5fb7d81e03c078f6f678d3356f862cb44a0f526183e3c5df50f3675b8907a42bab719d3c3c1e581e6c1efba2cd7b078f6b6f01ec78ae47ea5538af3ecaefbda66a977b15fc2977b0cc63a31ea6618bbcaa667bacc7b69)).1
private def s1 : State := .scan 224139069 422595200 19 2
private def z1 : Certificate := (decode 4096 (inflate 129 0x7404b635f4851851b78e525eba30a642e1d198b7864803bb31e43095917dba8d701e3b41e781e35b8ee7b02a83c9845c6192841705eee6f5befbc5b801d78f740b82a99782b02ea7831ce461bf70599de1ec1512c4c1ac062883c78ddd56b7db1e5ceaa64bdcde3c3d2ac4edd5e5c0aa591f3b5de3d752f0fadb679e5d4b4f03bc7aea5687cec336f1edaa5707aec3d46)).1
private def s2 : State := .power 15309 26240 11 6 2
private def z2 : Certificate := (decode 4096 (inflate 118 0xf0de3c0c1867a5c1f5b75c3daec62bc305cb815e03522d7bb01d6232336a992b078679edaa70ac570bcee633c51803b1c767d790c6521d1292c3e12ab42bf5b6c7faeb6bf6fb03c3972587f280f8f8e4465061c315c0fd431e61e6cf861dba6e3063d4b23e76decaa647dadd78f53c504c67a5a781de3d2b23d7619779e95c1f3b754f6bb)).1
private def s3 : State := .power 15309 26240 13 4 2
private def z3 : Certificate := (decode 4096 (inflate 87 0xf1e28692ab93e767a9653db341ca0c28dc83c2ccbc9581a805617aec3c3d752adcfa91e501a7de3d8ddf6ddaa998f1838970d56c3c63c6f60f1ed6ec45ef50dd3d6fb431798c75e1e6eef9e631d7b787ce3d1e1e552b93e760db6dc1580f2fb1f57)).1
private def s4 : State := .scan 15309 26240 17 3
private def z4 : Certificate := (decode 4096 (inflate 22 0x2ef3d9e99aef379bcb2bd76bf1ee6f73aecfa3d6cba99ae5)).1
private def s5 : State := .scan 15309 26240 11 3
private def z5 : Certificate := (decode 4096 (inflate 162 0x26f9461fcf6bb0dcb6990b874662de19200eedbf84aad8b3f0f01d3d80fad86fb6f184ceb5d68fc0a10785faec66c7faeb6bf6fb03c0780f1ec0a08fdac66300874f5acae07ea332a21e553271980aa992b1541e9591ebb18a7a88aa5c76deeb780aadbad957b6bbccc78a33c818c91590fd43787b05443defd5643c65f6c354e4485696e3781a4aab73fa2e1455f76ee1852bb3d761ec0d70bfd833a3f0a59ec3ddf7e87abdd761e5f63062ef2aadd761ea0158ced5)).1
private def s6 : State := .power 107163 186960 13 2 2
private def z6 : Certificate := (decode 4096 (inflate 115 0x1d78f15e5926a18c91590eeeab0f280d37731860cf2aa4ddcdec02a95e1f3b7550ebb1ba7a1d13894c47b37315398cf1bd83f90bdc82d2dc1e6369ab8b3ea6b6b8d377378de3c3d2ac4edd5edee8abcedbdd667ba3b0dba9b67d86a83d70a0f425ff50cc62ef0f1e956676ea6536c6c02a95e1f3b19ac07a55b1fd83759e1d0ebb)).1
private def s7 : State := .scan 107163 186960 11 3
private def z7 : Certificate := (decode 4096 (inflate 104 0x3c581e1f0b91853d05794fe883cd9b9f0cc1ac37b176862e307bc179fa1e765fb6df372b8837a6d055f87fd12dde59625a082ab8dedd4cbbc78074f5befbc57ac11cb4131ce6a5bf5783dba997787b0544b1306b0de0cb8f1d4645f50f3c15e630ccf94f3d8de1f779d8cd534db3cfebd6ca67cb53)).1
private def s8 : State := .scan 10982814381 21129760000 29 2
private def z8 : Certificate := (decode 4096 (inflate 101 0x170a322de19200eed7ee26207b1e841903eee61b028878fa773db06066543d0384aad4afd6db1b33f999c2b1b3a18a3e5d0434e581e7878dec3cf0a89e03c074f3c233a7be1b32c1ed9d6ec003afca9584fd48cd9f8297e19f7d40db657ced77878f6c1b39657cecbee059f0c3d74dc7d9)).1
private def s9 : State := .power 750141 1312000 11 3 2
private def z9 : Certificate := (decode 4096 (inflate 141 0x154019ec26f7898c6eeac5eb65c060deb00cf2a5d17dbabc85ca733f999c2a3f7c5853c31a28d4a1eb3744d61bd6488306ce5757aec3d6c59630fa975d8f0c13ace4ee61f13060fef209cd480dd0816a9407f5dc4b33f999c2b1b3a18af66f042b84eb0075e1e3008f3c0f6b60f01b3ec8de07df0ae43a0dc6391a9447e3c5653bb99ae361b3ea83c03a7a42ab09e3d78f75e5503d475637cec6363e192ebb)).1
private def s10 : State := .power 126773829 240096000 19 1 1
private def z10 : Certificate := (decode 4096 (inflate 117 0x361e93490e9e41b3d230c062683089e721cc08500faf0e3030f89209a0c20e0c8981a2e009d67181a39c8c007c48530229cbebcae73389141a7d49034e06000ebc8e2307ad061811b18032691a83c4e1d13a850983dffd7e9662be88dd3c0363a0dbd82d6d7f8a78b7df6c3541e03c1e3c1e3c5c07b607ac3da663a0d9f0c93ab0febb)).1
private def s11 : State := .power 750141 1312000 13 4 2
private def z11 : Certificate := (decode 4096 (inflate 103 0xdbd0d89c4801187acdd53418886340b13eb6d9fa72b93d76063db56ce6177335c060c1fde4139a901a21768ac1a0d229852abd4d86c66927a82cc956cce89e0c60c0f405e5664f76bf03cb87ed6b6e1e1827431b39717cecafbc5cf015617cec314787a806cac55954baedc9598f7f2d190ebb)).1
private def s12 : State := .power 750141 1312000 17 2 2
private def z12 : Certificate := (decode 4096 (inflate 79 0x19e0c1aab4fbc7f5eb6daa6678a0e0f685cf81c78e7bc055617d48f280d3ef035d607d49e961e077af5b6d5336017954801585ebbd3559ef0f62e3d1e78a2405585f3b1e1e37874e3d7abe07aec7a837731d7a5f3dac5d4ab)).1
private def s13 : State := .power 750141 1312000 19 1 2
private def z13 : Certificate := (decode 4096 (inflate 23 0x1edb29e7b3d9ea675eaf57abd2c1bcde667b3d4cebd5ea796eab)).1
private def s14 : State := .scan 750141 1312000 11 3
private def z14 : Certificate := (decode 4096 (inflate 175 0x27d98f14346fef209cd480d10bb4560d06914c2955ea6c3633490c46c0d4782cc958f3b32651e1878510f79330a7a54b1b718c3ddafc0f2e12e44d60f78ed9d6def862b21fa9441e6cdcf862faf9d964c73dece5617aec62e36f755e7de0cb9d54cc663dd676c71fb1ce7e3c18c193d186f1867a82ac33f51fc0f2e0075e41dbdca17fa1e144a8806f7fb5cdb818f031f42008b7757de2e75eddd63e047879e75c3e74d791f36560f0f1752accfa91e51575db19b7958f7f299d78f7552b28c61ea1f8df55)).1
private def s15 : State := .power 5250987 9187280 11 3 2
private def z15 : Certificate := (decode 4096 (inflate 161 0x1540346e25462e27d770b9d48a8eb3ed8c1ed6b2b179d8cfa642e1d198b7864803bb5fa1a6f97420ae6b7dade3818af5ade94f31ff735e68d4559f7c3965bd63cb03cd81f86f4a95c4fd4d672b2587aac078c85d7b40ab1bb757ae3cc3cf0e66e9b85daef2df64b27b59e4e8738857f273739045fc90d0c436220781e255823b32f5dfebd6b781f5401b028878e7b3ef872cb01a6745558cf183c1e581e6c0b23563c5713bbb30633c5107b7766e30781b6ce192ebb)).1
private def s16 : State := .scan 887416803 1681272240 19 2
private def z16 : Certificate := (decode 4096 (inflate 100 0x3c57fd76461b3c1e07fabc6f60fe4205c2e140a1b97d79e6bbc738e344a0cde9b4c9da3f6ec7235d534d3a8710f119e0aad17b7532e1add80075f7bca95653aeb1a16c38fc0196ee6f6059e7bc3b2fa878be8f6eebeed98183552df618da66f55ccfa91e51575db92b3cf4b3e42a96787)).1
private def s17 : State := .scan 5250987 9187280 17 3
private def z17 : Certificate := (decode 4096 (inflate 88 0xaf0febd6db54ccf141c1ed0b93eb6eacaa6ce3d3cf541f78faee6f2ac628c0c4a68ccb7737b02cfa3b95ee6f0f3c5cebdbbb971e8f0f2a95c9f3b065de58ec3cdaa83ef0f4b1d83d3ef52aa663d8cebd5e965de6f37958f6d95eaf4b2ef379bcacf5)).1
private def s18 : State := .scan 5250987 9187280 11 3
private def z18 : Certificate := (decode 4096 (inflate 152 0x5f8ce5333ce8c0df372d27d763361b3ea83c03a787aef9b9594eee66bbc3d82a25463ce1ac065de1ec15132eac07fb0f17d1ebbe005717aec66c75e552005617aec7818d7ab198cf3d8de1eae1eb6dbc78184663e552c2f9d830a9acddcc03795a8c875d8c3850ea1c6e853ccf41fc6069242ef20c854523f37d51b8bfde078f6b6f00f060628f9b958ceeeab6059f002c2f9d86060d54f8fb5ba3f0ab377559eeaab42c3187f079d8ced5)).1
private def s19 : State := .scan 36756909 64314240 11 3
private def z19 : Certificate := (decode 4096 (inflate 96 0xbbccc7b6341b518a9a44e5730d3df0aca3a0eae774892ca9c96677819ec6f5d8c5cf0f558bcec663186db07b59865c113894c6151f9b958ceeef9606d0c5ae982f4be3eb6d8fe567aec0c7b6ad9cc2ee66deec8c7aba9fd83d75332c0aab42c319512b1bc3ccc663d4ad53)).1
private def s20 : State := .scan 257298363 450202960 13 3
private def z20 : Certificate := (decode 4096 (inflate 137 0xf7434cf3b2b00af65c66a71ed8d255b76c66de56baaae0f3b1bfe7a5a6d423133004d6930a984c2950e6341b3dd618a05d52a992ad19d13cb86b76001d7def2a5594f98c618b8ef4ad4f9d8f0f36a95c9ebb00af4b29e7baaad0b0c606d8d255b781def75d9e958de95f40aa5717aecf17d1ebaaae976eaf0f2ea56a7cec7837963b0f36aa0fbc7d7737956315ea79ecf533a6db6d54f3d9eb53)).1
private def s21 : State := .scan 1801088541 3151424000 13 3
private def z21 : Certificate := (decode 4096 (inflate 100 0x1fe06eac2f9d832eb33b7500de56baaae0f3b1bfe7a5a6d423133004d6923d814218c7f5d8f1e1443c64e23fb6a4ff00bc3cbaaae176ea30c0c1aa96fb0f173aa95c9f3b031efe5a321d76306f0fdbced752ccf1190c5a4b8be76b8d9e55365619e7a60e3d7cf7a9a65daec7aa79eb53)).1
private def s22 : State := .power 2187 3280 7 9 3
private def z22 : Certificate := (decode 4096 (inflate 78 0x1e3d753799f618d60f86ac07eda0cc1b3a2ddd6871b751b7b3dd710ebb18b8db6d5331ec7b532b1edbd0d89e815653aeb0e1569313ed6e8692ab93e76019e96f01560f5b28678a0cf4ad4f9d8f6fd7737956375ea796f57)).1
private def s23 : State := .power 2187 3280 7 6 3
private def z23 : Certificate := (decode 4096 (inflate 177 0x2f67966b678318f28eab179d8f0c6875962431754a9721fdb01a679d181be6e5713f7ac9872c9ed67613044e24008c3d66ea9ac0323e78a7318f7561e0f1ef862c7a8070ab4b2fa9700f51d8b8f5e3de1eae1eb65f4b3cc4524aaa5691ebba28d4a23f3764d61bd0baf6815637db03f2465776618d06d462a6913958053d2182b92ea0c3c4ee7a3060af66e5c4faeedf3a18a3e00595f3b18e8759db1562f3b19d1e18c1c4b86ab61e30678ed9b9d7b90604fe4507b42e7c09ec0b3e8eb1f03bc79ee5c3dcdeab)).1
private def s24 : State := .power 2187 3280 11 4 3
private def z24 : Certificate := (decode 4096 (inflate 10 0xebd5eaf57aed76bb5daeb)).1
private def s25 : State := .power 2187 3280 11 1 3
private def z25 : Certificate := (decode 4096 (inflate 18 0xfae756bb5daed759edb6d9759e9bcf67b3d8f4cb)).1
private def z26 : Certificate := (decode 4096 (inflate 13 0xd7e2fd5a3f560fd5a7e58be99e95)).1

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem allRoots : Search (3^7) (powerSum 3 7) 7 4 := by
  have h0 :=
    checkCertificate_sound z0 s0 [] ⟨⟩ (by decide +kernel)
  have h1 :=
    checkCertificate_sound z1 s1 [] ⟨⟩ (by decide +kernel)
  have h2 :=
    checkCertificate_sound z2 s2 [] ⟨⟩ (by decide +kernel)
  have h3 :=
    checkCertificate_sound z3 s3 [] ⟨⟩ (by decide +kernel)
  have h4 :=
    checkCertificate_sound z4 s4 [] ⟨⟩ (by decide +kernel)
  have h5 :=
    checkCertificate_sound z5 s5 [s4,s3,s0,s1,s2] ⟨h4,h3,h0,h1,h2,⟨⟩⟩ (by decide +kernel)
  have h6 :=
    checkCertificate_sound z6 s6 [] ⟨⟩ (by decide +kernel)
  have h7 :=
    checkCertificate_sound z7 s7 [s6] ⟨h6,⟨⟩⟩ (by decide +kernel)
  have h8 :=
    checkCertificate_sound z8 s8 [] ⟨⟩ (by decide +kernel)
  have h9 :=
    checkCertificate_sound z9 s9 [s8] ⟨h8,⟨⟩⟩ (by decide +kernel)
  have h10 :=
    checkCertificate_sound z10 s10 [] ⟨⟩ (by decide +kernel)
  have h11 :=
    checkCertificate_sound z11 s11 [] ⟨⟩ (by decide +kernel)
  have h12 :=
    checkCertificate_sound z12 s12 [] ⟨⟩ (by decide +kernel)
  have h13 :=
    checkCertificate_sound z13 s13 [] ⟨⟩ (by decide +kernel)
  have h14 :=
    checkCertificate_sound z14 s14 [s13,s12,s10,s11,s9] ⟨h13,h12,h10,h11,h9,⟨⟩⟩ (by decide +kernel)
  have h15 :=
    checkCertificate_sound z15 s15 [] ⟨⟩ (by decide +kernel)
  have h16 :=
    checkCertificate_sound z16 s16 [] ⟨⟩ (by decide +kernel)
  have h17 :=
    checkCertificate_sound z17 s17 [] ⟨⟩ (by decide +kernel)
  have h18 :=
    checkCertificate_sound z18 s18 [s17,s16,s15] ⟨h17,h16,h15,⟨⟩⟩ (by decide +kernel)
  have h19 :=
    checkCertificate_sound z19 s19 [] ⟨⟩ (by decide +kernel)
  have h20 :=
    checkCertificate_sound z20 s20 [] ⟨⟩ (by decide +kernel)
  have h21 :=
    checkCertificate_sound z21 s21 [] ⟨⟩ (by decide +kernel)
  have h22 :=
    checkCertificate_sound z22 s22 [] ⟨⟩ (by decide +kernel)
  have h23 :=
    checkCertificate_sound z23 s23 [s20,s21,s22] ⟨h20,h21,h22,⟨⟩⟩ (by decide +kernel)
  have h24 :=
    checkCertificate_sound z24 s24 [] ⟨⟩ (by decide +kernel)
  have h25 :=
    checkCertificate_sound z25 s25 [s24] ⟨h24,⟨⟩⟩ (by decide +kernel)
  exact checkCertificate_sound z26 (.scan 2187 3280 7 4) [s25,s5,s7,s14,s18,s19,s23] ⟨h25,h5,h7,h14,h18,h19,h23,⟨⟩⟩ (by decide +kernel)

open ArithmeticFunction in
private theorem main : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R2_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.H1 := by
  intro b q j value noFive base prime coprime largest
  dsimp only
  intro bound odd _ count deficiency primeEq positive small noSubset
  have bPos : 0 < b := by omega
  have three : 3 ∣ b := (Nat.prime_three.dvd_iff_one_le_factorization bPos.ne').mpr (by omega)
  have oddB : Odd b := odd.of_dvd_nat (dvd_mul_right _ _)
  have oddQ : Odd q := odd.of_dvd_nat ((dvd_pow_self _ (by omega)).trans (dvd_mul_left _ _))
  obtain ⟨ys,coords,minimum⟩ := primeCoordinates_three oddB three
  have cardinal : (b*q^(j+2)).primeFactors.card = b.primeFactors.card+1 := by
    rw [Nat.primeFactors_mul oddB.pos.ne' (pow_ne_zero _ prime.ne_zero),
      Nat.primeFactors_prime_pow (by omega : j+2 ≠ 0) prime, Finset.union_singleton]
    exact Finset.card_insert_of_notMem fun mem => (Nat.lt_irrefl _) (largest q mem)
  have baseCard := primeCoordinates_length b
  rw [coords,List.length_cons] at baseCard
  have slotsLo : ys.length = 4 := by omega
  have inBase (x : ℕ×ℕ) (mem : x∈ys) : x∈primeCoordinates b := by rw [coords]; simp [mem]
  have lower x (mem : x∈ys) : 7≤x.1 := by
    have five := minimum x mem
    have xOdd := primeCoordinates_odd oddB (inBase x mem)
    have neq : x.1 ≠ 5 := by
      intro eq
      have divides := (Nat.mem_primeFactors.mp (mem_primeCoordinates.mp (inBase x mem)).1).2.1
      exact noFive (by simpa only [eq] using divides)
    obtain ⟨k,hk⟩ := xOdd
    omega
  have qLarge : 7≤q := by
    cases ys with
    | nil => simp at slotsLo
    | cons x ys =>
      have mem := inBase x (by simp)
      have below := largest x.1 (mem_primeCoordinates.mp mem).1
      exact (lower x (by simp)).trans below.le
  have sorted := primeCoordinates_pairwise b
  rw [coords] at sorted
  have suffixOrder : (ys++[(q,j+2)]).Pairwise (fun a z => a.1<z.1) := by
    refine List.pairwise_append.mpr ⟨(List.pairwise_cons.mp sorted).2,by simp,?_⟩
    intro x hx y hy
    rw [List.mem_singleton.mp hy]
    exact largest x.1 (mem_primeCoordinates.mp (inBase x hx)).1
  have factors (x : ℕ×ℕ) (mem : x∈ys++[(q,j+2)]) : x.1.Prime ∧ Odd x.1 ∧ 0<x.2 := by
    rcases List.mem_append.mp mem with left | right
    · have h := inBase x left
      exact ⟨(primeCoordinates_prime_pos h).1,primeCoordinates_odd oddB h,(primeCoordinates_prime_pos h).2⟩
    · rw [List.mem_singleton.mp right]
      exact ⟨prime,oddQ,by omega⟩
  have fit : TailFits 7 (ys++[(q,j+2)]) := by
    refine tailFits_of_sorted (by decide) (fun x mem => ?_) factors suffixOrder
    rcases List.mem_append.mp mem with left | right
    · exact lower x left
    · simpa only [List.mem_singleton.mp right] using qLarge
  have numCoordinates : number (primeCoordinates b) = b := primeCoordinates_prod bPos.ne'
  have num : 3^7*number ys=b := by
    simpa only [coords,number_cons,value] using numCoordinates
  have isCoordinates : PrimeCoordinates (primeCoordinates b) :=
    ⟨fun _ mem => (primeCoordinates_prime_pos mem).1, primeCoordinates_pairwise b⟩
  have sumB : divisorSum (primeCoordinates b) = sigma 1 b := by
    rw [divisorSum_eq isCoordinates,numCoordinates,sigma_one_apply]
  rw [coords,divisorSum,List.map_cons,List.prod_cons] at sumB
  change powerSum 3 (b.factorization 3)*divisorSum ys = _ at sumB
  rw [value] at sumB
  have sumMul : sigma 1 (b*q^(j+2)) = sigma 1 b*powerSum q (j+2) := by
    rw [isMultiplicative_sigma.map_mul_of_coprime (coprime.pow_right _),sigma_one_apply_prime_pow prime,
      powerSum_eq_sum]
  have partNat : sigma 1 b = (∑ d ∈ b.properDivisors,d)+b := by
    rw [sigma_one_apply,Nat.sum_divisors_eq_sum_properDivisors_add_self]
  have part := congrArg (fun x : ℕ => (x:ℤ)) partNat
  push_cast at part
  have candidate : Candidate b (sigma 1 b) q (j+2) := by
    refine ⟨?_,?_,?_,?_,bound,?_,?_⟩
    · rintro ⟨S,sub,total⟩
      apply noSubset
      refine ⟨S,sub,?_⟩
      have order : 2*(b*q^(j+2)) ≤ sigma 1 (b*q^(j+2)) := by
        exact_mod_cast (show 2*((b*q^(j+2):ℕ):ℤ)≤(sigma 1 (b*q^(j+2)):ℤ) by omega)
      rw [← Nat.cast_sum,total,← sumMul,Int.ofNat_sub order]
      push_cast <;> rfl
    · omega
    · exact_mod_cast (show (sigma 1 b : ℤ) < 2*(b:ℤ) by linarith)
    · convert primeEq using 2 <;> congr 1 <;> linarith
    · exact_mod_cast (show 2*((b*q^(j+2):ℕ):ℤ) < ((sigma 1 b*powerSum q (j+2):ℕ):ℤ)
        by rw [← sumMul]; linarith)
    · exact_mod_cast (show ((sigma 1 b*powerSum q (j+2):ℕ):ℤ) < 2*((b*q^(j+2):ℕ):ℤ)+147
        by rw [← sumMul]; linarith)
  apply allRoots ys slotsLo q (j+2) (by omega) fit
  rwa [num,sumB]

end OddWeirdSevenCertificate

theorem OMA.solution : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R2_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.H1 := by
  exact OddWeirdSevenCertificate.main
