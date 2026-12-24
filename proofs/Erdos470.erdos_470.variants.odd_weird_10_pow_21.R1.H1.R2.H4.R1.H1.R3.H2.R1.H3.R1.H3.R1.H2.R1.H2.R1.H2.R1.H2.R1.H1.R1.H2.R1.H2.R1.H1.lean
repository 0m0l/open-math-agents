import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H4_R1_H1_R3_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1
import Mathlib

/-!
# Six primes from 25 after 3ᵘ · 7ᵛ · 13ʸ · 23ᵇ

@sturdy4days proves the first step of @AndrewRegnier's reduction
(https://github.com/lefttosolve2/open-math-agents/pull/248094).
This is a case of Wenjie Fang's Theorem 1.1
(https://arxiv.org/abs/2207.12906) for a product below 10²¹.
Here u ≥ 2 and all other exponents are positive.

Use all seven supplied cases for u ≥ 3. The first three start
with 31, 37 or 47. For v = 1 the other four start at 59,
at a prime from 69, or at 67 or 43 followed by a prime from 75.

For the remaining cases, the first prime d is at least 29.
If u = 2 then d < 200 by the geometric divisor-sum bound.
Otherwise the size bound gives d < 550. The proper divisors
of 18837 represent every sum from 46 through 16061. Coprime
residues and a digit argument extend the interval through
half the final number. Paying the excess leaves proper
divisors summing to the number itself.

The only gaps below 46 are 2, 5, 6, 15 and 18. All divide 90.
For a prefix of product a and divisor sum w, any such excess
D would give w ∣ 2at + D for the remaining product t, which
is at most ⌊10²¹/a⌋. In particular gcd(2a,w) must divide 90.

Test the congruence after seven and eight primes. For a bound
0 ≤ t ≤ m and A·t + x ≡ y mod B, reduce A, x, y modulo B.
The quotient k then satisfies 0 ≤ k ≤ ⌊(A·m+x)/B⌋ and
B·k + y ≡ x mod A. Recursing with k is a necessary test.
The fuel limit always accepts an unresolved case. All cases
are excluded by eight primes without enumerating the last two.
The four cutoffs 186, 382, 605, 1309 are kernel-checked.

Thanks to @billylubanski for desk notes 2517909 and 2518852 on
the exceptional sums and final exponent split. The interval
arguments also use our cases https://lefttosolve.com/r/96592 and
https://lefttosolve.com/r/96593.

The digit argument and divisor-sum bounds adapt @sturdy4days' earlier cases
https://lefttosolve.com/r/96422, https://lefttosolve.com/r/96448,
https://lefttosolve.com/r/96511 and https://lefttosolve.com/r/96288
and our five-prime argument for 3⁸ · 7ᵘ · 23ᵛ · 37ʸ.
The divisor-sum, coprimality, complement and disjoint-union lemmas
adapt @tic-top's 311 case and its cited earlier work.
See proofs/Erdos470.erdos_470.variants.odd_weird_10_pow_21.R1.H1.R2.H3.R1.H3.R2.H4.R1.H1.R1.H4.R1.H3.R1.H2.R1.H2.R1.H1.lean
-/

namespace SevenThirteenTwentyThreeFromTwentyFive

private def sigmaPE (p : ℕ) : ℕ → ℕ
  | 0 => 1
  | e + 1 => sigmaPE p e + p ^ (e + 1)

/-- Stop once a monotone size or abundance bound rules out every remaining choice. -/
private def walk (cut test : ℕ → Bool) : List ℕ → Bool
  | [] => true
  | p :: l => cut p || (test p && walk cut test l)

private def gap (x : ℕ) : Bool := x == 2 || x == 5 || x == 6 || x == 15 || x == 18

/-- A necessary condition for a·t+x ≡ y modulo b with 0 ≤ t ≤ m.
After reducing a, x, y, use the quotient in place of t. Exhausting the
budget always returns true, so no valid solution can be lost. -/
private def room : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → Bool
  | 0, _, _, _, _, _ => true
  | n+1, a, b, x, y, m =>
      if m = 0 ∨ a % b = 0 then x % b == y % b
      else room n b (a % b) (y % b) (x % b) ((a % b*m + x % b) / b)

private theorem roomOK {a b x y m t : ℕ} (n : ℕ)
    (hb : 0 < b) (ht : t ≤ m) (he : (a*t+x) % b = y % b) :
    room n a b x y m = true := by
  induction n generalizing a b x y m t with
  | zero => rfl
  | succ n ih =>
    have eq : (a % b*t + x % b) % b = y % b := by
      rw [Nat.add_mod, Nat.mul_mod, Nat.mod_mod, Nat.mod_mod]
      rw [Nat.add_mod, Nat.mul_mod] at he
      exact he
    rw [room]
    split
    · rename_i stop
      apply beq_iff_eq.mpr
      rcases stop with rfl | h0
      · simpa [show t = 0 by omega] using eq
      · simpa [h0] using eq
    · rename_i go
      let k := (a % b*t+x % b) / b
      have rel : b*k + y % b = a % b*t + x % b := by
        rw [←eq, Nat.add_comm]
        exact Nat.mod_add_div _ _
      apply ih (t := k) (by omega)
      · exact Nat.div_le_div_right (Nat.add_le_add_right (Nat.mul_le_mul_left _ ht) _)
      · rw [rel, Nat.mul_add_mod]

/-- A prefix with product a and divisor sum w can only give a gap D
if its remaining product t satisfies 2at+D ≡ 0 modulo w. -/
private def possible (a w : ℕ) : Bool :=
  [2,5,6,15,18].any fun d => room 30 (2*a) w d 0 (10^21 / a)

private theorem possibleOK {a w t u : ℕ}
    (ha : 0 < a) (limit : a*t < 10^21) (ab : 2*(a*t) < w*u)
    (bad : gap (w*u-2*(a*t)) = true) :
    possible a w = true := by
  let x := w*u-2*(a*t)
  have hx : x = 2 ∨ x = 5 ∨ x = 6 ∨ x = 15 ∨ x = 18 := by
    simpa only [x, gap, Bool.or_eq_true, beq_iff_eq, or_assoc] using bad
  have hw : 0 < w := by
    by_cases h : w = 0
    · rw [h,Nat.zero_mul] at ab
      omega
    omega
  apply List.any_eq_true.mpr
  refine ⟨x,by simpa using hx,roomOK (t := t) _ hw ?_ ?_⟩
  · apply (Nat.le_div_iff_mul_le ha).mpr
    rw [Nat.mul_comm]
    exact Nat.le_of_lt limit
  · have he : 2*a*t+x = w*u := by unfold x; rw [Nat.mul_assoc]; omega
    rw [he,Nat.mul_mod_right,Nat.zero_mod]

private def eligible (x : ℕ) : Bool :=
  Nat.ble 29 x && x%2 != 0 && x%3 != 0 && x%5 != 0 && x%7 != 0 && x%11 != 0 && x%13 != 0 &&
    x%17 != 0 && x%19 != 0 && x%23 != 0

private def choices (lim : ℕ) : List ℕ := (List.range lim).filter eligible

private def indices : List ℕ := [1,2,3,4,5,6]

private def cutAt (n w m x : ℕ) : Bool :=
  Nat.ble (10^21) (n*x^(m+2)) ||
    (Nat.blt 1 x && Nat.ble (w*x^(m+2)) (2*n*(x-1)^(m+2)))

private def enter (next : ℕ → ℕ → ℕ → Bool) (x n w : ℕ) : Bool :=
  Nat.ble (2*n) w || (90 % Nat.gcd (2*n) w != 0) || next x n w

/-- The cutoff at lim itself certifies that the list covers all feasible primes. -/
private def grow (m lim : ℕ) (next : ℕ → ℕ → ℕ → Bool) (last n w : ℕ) : Bool :=
  cutAt n w m (last+2) || (cutAt n w m lim &&
    walk (fun x => Nat.ble (last+2) x && cutAt n w m x) (fun x => Nat.ble (x+1) (last+2) ||
      walk (fun e => Nat.ble (10^21) (n*x^e*x^(m+1)))
        (fun e => enter next x (n*x^e) (w*sigmaPE x e)) indices)
    (choices lim))

/-- After eight primes the remaining product is too small for the congruence.
After seven primes the same test eliminates all but one prefix. -/
private def stageR (_ a w : ℕ) : Bool := !possible a w

private def stageQ (p a w : ℕ) : Bool := !possible a w || grow 1 1309 stageR p a w

/-- These two tests omit exactly the ranges supplied by the seven hypotheses. -/
private def stageP (u v d f a w : ℕ) : Bool :=
  if 3 ≤ u ∧ v = 1 ∧ (d = 67 ∨ d = 43) ∧ 75 ≤ f then true else grow 2 605 stageQ f a w

private def stageF (u v d a w : ℕ) : Bool :=
  if 3 ≤ u ∧ (d = 31 ∨ d = 37 ∨ d = 47 ∨ (v = 1 ∧ (d = 59 ∨ 69 ≤ d))) then true else grow 3 382 (stageP u v d) d a w

private def initial (u v y b₀ : ℕ) := enter (grow 4 186 (stageF u v)) 27
  (3^u*7^v*13^y*23^b₀)
  (sigmaPE 3 u*sigmaPE 7 v*sigmaPE 13 y*sigmaPE 23 b₀)

private def row (u : ℕ) : Bool :=
  [1, 2, 3, 4, 5, 6, 7, 8, 9, 10].all fun v =>
  [1, 2, 3, 4, 5, 6, 7, 8].all fun y =>
  [1, 2, 3, 4, 5, 6].all (initial u v y)

private def mask : List ℕ → ℕ
  | [] => 1
  | d :: l => mask l ||| (mask l <<< d)

private def ordered (A : ℕ) : ℕ → List ℕ → Bool
  | _, [] => true
  | b, d :: l => Nat.blt d b && (A % d == 0) && ordered A d l

/-- Test a central interval in the exact subset-sum bitset of the small divisors. -/
private def central (l : List ℕ) (s : ℕ) : Bool :=
  let ones := 2 ^ (s - 91) - 1
  ((mask l >>> 46) &&& ones) == ones

private def spans : List ℕ → ℕ → Bool
  | [], _ => false
  | d :: l, s =>
    if d ≤ 800 then central (d :: l) s
    else Nat.ble (d + 91) (s - d) && spans l (s - d)
private def Reach (l : List ℕ) (t : ℕ) : Prop :=
  ∃ s ⊆ l.toFinset, ∑ d ∈ s, d = t

private def Paid (a t : ℕ) : Prop :=
  ∃ s ⊆ a.properDivisors, ∑ d ∈ s, d = t

private def Full (a : ℕ) : Prop := ∀ t, 46 ≤ t → 10 * t ≤ 5 * a → Paid a t

private lemma skip {l : List ℕ} {d t : ℕ} (ht : Reach l t) : Reach (d :: l) t := by
  obtain ⟨s, hs, he⟩ := ht
  exact ⟨s, by rw [List.toFinset_cons]; exact hs.trans (Finset.subset_insert _ _), he⟩

private lemma addHead {l : List ℕ} {d t : ℕ} (hd : d ∉ l) (ht : Reach l (t-d))
    (h : d ≤ t) : Reach (d :: l) t := by
  obtain ⟨s, hs, he⟩ := ht
  have hn : d ∉ s := fun hx => hd (List.mem_toFinset.mp (hs hx))
  refine ⟨insert d s, ?_, ?_⟩
  · rw [List.toFinset_cons]
    exact Finset.insert_subset_insert d hs
  · rw [Finset.sum_insert hn, he]; omega

private lemma ofMask {l : List ℕ} (hl : l.Nodup) (t : ℕ) (h : (mask l).testBit t = true) :
    Reach l t := by
  induction l generalizing t with
  | nil =>
    change (2 ^ 0 : ℕ).testBit t = true at h
    rw [Nat.testBit_two_pow, decide_eq_true_eq] at h
    exact ⟨∅, Finset.empty_subset _, by simp [h]⟩
  | cons x xs ih =>
    obtain ⟨hx, hn⟩ := List.nodup_cons.mp hl
    rw [mask, Nat.testBit_or, Nat.testBit_shiftLeft, Bool.or_eq_true, Bool.and_eq_true,
      decide_eq_true_eq] at h
    rcases h with hh | ⟨hh, hy⟩
    · exact skip (ih hn t hh)
    · exact addHead hx (ih hn _ hy) hh

private lemma ofOrdered {a b : ℕ} {l : List ℕ} (h : ordered a b l = true) :
    l.Nodup ∧ ∀ x ∈ l, x ∣ a ∧ x < b := by
  induction l generalizing b with
  | nil => simp
  | cons x xs ih =>
    simp only [ordered, Bool.and_eq_true, Nat.blt_eq, beq_iff_eq] at h
    obtain ⟨hn, hh⟩ := ih h.2
    refine ⟨List.nodup_cons.mpr ⟨fun hx => (Nat.lt_irrefl _) (hh x hx).2, hn⟩, ?_⟩
    intro y hy
    rcases List.mem_cons.mp hy with rfl | h'
    · exact ⟨Nat.dvd_of_mod_eq_zero h.1.2, h.1.1⟩
    · exact ⟨(hh y h').1, lt_trans (hh y h').2 h.1.1⟩

private lemma pay {l : List ℕ} {a n t : ℕ} (h : ordered a a l = true)
    (ha : a ∣ n) (hn : 0 < n) (hr : Reach l t) : Paid n t := by
  obtain ⟨s, hs, he⟩ := hr
  refine ⟨s, ?_, he⟩
  intro x hx
  obtain ⟨hd, hlt⟩ := (ofOrdered h).2 x (List.mem_toFinset.mp (hs hx))
  exact Nat.mem_properDivisors.mpr ⟨dvd_trans hd ha, lt_of_lt_of_le hlt (Nat.le_of_dvd hn ha)⟩

private lemma ofCentral {l : List ℕ} {t : ℕ} (hn : l.Nodup) (h : central l l.sum = true)
    (hl : 46 ≤ t) (hu : t + 46 ≤ l.sum) : Reach l t := by
  unfold central at h
  rw [beq_iff_eq] at h
  have hb := congrArg (fun x : ℕ => x.testBit (t - 46)) h
  simp only [Nat.testBit_and, Nat.testBit_shiftRight, Nat.testBit_two_pow_sub_one,
    show t - 46 < l.sum - 91 by omega, decide_true, Bool.and_true,
    show 46 + (t - 46) = t by omega] at hb
  exact ofMask hn t hb

/-- A new divisor joins the two intervals obtained by skipping it or taking it. -/
private lemma ofSpans {l : List ℕ} (hn : l.Nodup) (h : spans l l.sum = true)
    (t : ℕ) (hl : 46 ≤ t) (hu : t + 46 ≤ l.sum) : Reach l t := by
  induction l generalizing t with
  | nil => simp at hu
  | cons x xs ih =>
    rw [spans] at h
    split at h
    · exact ofCentral hn h hl hu
    · rw [Bool.and_eq_true, Nat.ble_eq, List.sum_cons, Nat.add_sub_cancel_left] at h
      rw [List.sum_cons] at hu
      obtain ⟨hx, hxs⟩ := List.nodup_cons.mp hn
      by_cases hz : t + 46 ≤ xs.sum
      · exact skip (ih hxs h.2 t hl hz)
      · exact addHead hx (ih hxs h.2 (t-x) (by omega) (by omega)) (by omega)

private lemma sigmaPE_eq_sum (p e : ℕ) :
    sigmaPE p e = ∑ i ∈ Finset.range (e + 1), p ^ i := by
  induction e with
  | zero => simp [sigmaPE]
  | succ e ih => rw [sigmaPE, Finset.sum_range_succ, ih]

private lemma sum_divisors_prime_pow_eq_sigmaPE {p : ℕ} (hp : p.Prime) (e : ℕ) :
    ∑ d ∈ (p ^ e).divisors, d = sigmaPE p e := by
  rw [Nat.sum_divisors_prime_pow hp, sigmaPE_eq_sum]

private lemma sum_divisors_mul_coprime {a b : ℕ} (h : Nat.Coprime a b) :
    ∑ d ∈ (a * b).divisors, d = (∑ d ∈ a.divisors, d) * (∑ d ∈ b.divisors, d) := by
  have h1 : (ArithmeticFunction.sigma 1) (a * b) =
      (ArithmeticFunction.sigma 1) a * (ArithmeticFunction.sigma 1) b :=
    ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime h
  simpa [ArithmeticFunction.sigma_apply] using h1

private lemma pseudoperfect_of_complement {n : ℕ} (hn : 0 < n)
    (hAb : 2 * n < ∑ d ∈ n.divisors, d)
    {T : Finset ℕ} (hT : T ⊆ n.properDivisors)
    (hsum : ∑ d ∈ T, d = (∑ d ∈ n.divisors, d) - 2 * n) :
    n.Pseudoperfect := by
  have hsplit : ∑ d ∈ n.divisors, d = (∑ d ∈ n.properDivisors, d) + n := by
    rw [← Nat.insert_self_properDivisors hn.ne', Finset.sum_insert Nat.self_notMem_properDivisors]; omega
  refine ⟨hn, n.properDivisors \ T, Finset.sdiff_subset, ?_⟩
  have hsdiff := Finset.sum_sdiff (f := fun d : ℕ => d) hT
  omega

private lemma combine {A q B : ℕ} (hA : 0 < A) (hq : q.Prime) (hqA : ¬ q ∣ A) (hAB : A ∣ B)
    (hB : 0 < B) {U V : Finset ℕ} (hU : U ⊆ A.divisors) (hV : V ⊆ B.properDivisors) :
    ∃ T ⊆ (q * B).properDivisors, ∑ d ∈ T, d = ∑ d ∈ U, d + q * ∑ d ∈ V, d := by
  refine ⟨U ∪ V.image (fun v => q * v), ?_, ?_⟩
  · intro x hx
    rcases Finset.mem_union.mp hx with hx | hx
    · have hxA := Nat.mem_divisors.mp (hU hx)
      have h1 := Nat.le_of_dvd hA hxA.1
      have h2 := Nat.le_of_dvd hB hAB
      have h3 := hq.two_le
      rw [Nat.mem_properDivisors]
      refine ⟨dvd_trans hxA.1 (dvd_trans hAB (dvd_mul_left B q)), ?_⟩
      nlinarith
    · obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hx
      have hv' := Nat.mem_properDivisors.mp (hV hv)
      rw [Nat.mem_properDivisors]
      exact ⟨Nat.mul_dvd_mul_left q hv'.1, Nat.mul_lt_mul_of_pos_left hv'.2 hq.pos⟩
  · have hdisj : Disjoint U (V.image (fun v => q * v)) := by
      rw [Finset.disjoint_left]
      intro x hxU hxV
      obtain ⟨v, _, rfl⟩ := Finset.mem_image.mp hxV
      exact hqA (dvd_trans (dvd_mul_right q v) (Nat.mem_divisors.mp (hU hxU)).1)
    rw [Finset.sum_union hdisj, Finset.sum_image
      (fun a _ b _ h => Nat.eq_of_mul_eq_mul_left hq.pos h), Finset.mul_sum]

private lemma sig_mul_pow {A q : ℕ} (hq : q.Prime) (hqA : ¬ q ∣ A) (j : ℕ) :
    ∑ d ∈ (A * q ^ j).divisors, d = (∑ d ∈ A.divisors, d) * sigmaPE q j := by
  rw [sum_divisors_mul_coprime
    (Nat.Coprime.pow_right _ ((Nat.Prime.coprime_iff_not_dvd hq).mpr hqA).symm),
    sum_divisors_prime_pow_eq_sigmaPE hq]

private lemma ndvd_mul2 {q a b : ℕ} (hq : q.Prime) (h1 : ¬ q ∣ a) (h2 : ¬ q ∣ b) : ¬ q ∣ a * b :=
  fun h => ((Nat.Prime.dvd_mul hq).mp h).elim h1 h2

private lemma ndvd_pow {q p e : ℕ} (hq : q.Prime) (hp : p.Prime) (hne : q ≠ p) : ¬ q ∣ p ^ e :=
  fun h => hne ((Nat.prime_dvd_prime_iff_eq hq hp).mp (hq.dvd_of_dvd_pow h))

/-- To pay t, write t = x + q*y with x paid by A. For a small quotient,
put the entire amount in x. This avoids any need to fill the small holes twice. -/
private lemma extend {a q : ℕ} (ha : 0 < a) (hp : q.Prime) (hna : ¬ q ∣ a)
    (cap : 460 * (q+1) ≤ 5*a) (base : Full a) (j : ℕ) : Full (a * q^j) := by
  induction j with
  | zero => simpa using base
  | succ j ih =>
    intro t hl ht
    have hq := hp.pos
    have hB : 0 < a * q^j := by positivity
    have he : a * q^(j+1) = q * (a * q^j) := by ring
    rw [he] at ht ⊢
    obtain ⟨x,y,hxy,hx,hx',hy⟩ : ∃ x y : ℕ, t = x + q*y ∧ 46 ≤ x ∧
        10*x ≤ 5*a ∧ (y = 0 ∨ 46 ≤ y) := by
      by_cases h : t < 46 * (q+1)
      · exact ⟨t,0,by simp,hl,by omega,Or.inl rfl⟩
      · have hdm := Nat.div_add_mod (t-46) q
        have hm := Nat.mod_lt (t-46) hq
        refine ⟨46 + (t-46)%q, (t-46)/q, by omega, by omega, by omega, Or.inr ?_⟩
        exact (Nat.le_div_iff_mul_le hq).mpr (by omega)
    have hyl : 10*y ≤ 5 * (a * q^j) := by
      apply Nat.le_of_mul_le_mul_left _ hq
      rw [show q * (10*y) = 10 * (q*y) by ring,
          show q * (5 * (a * q^j)) = 5 * (q * (a * q^j)) by ring]
      omega
    obtain ⟨u,hu,hs⟩ := base x hx hx'
    have hpay : Paid (a * q^j) y := by
      rcases hy with rfl | hh
      · exact ⟨∅, Finset.empty_subset _, by simp⟩
      · exact ih y hh hyl
    obtain ⟨v,hv,hs'⟩ := hpay
    obtain ⟨s,hsub,heq⟩ := combine ha hp hna (dvd_mul_right a (q^j)) hB
      (hu.trans Nat.properDivisors_subset_divisors) hv
    exact ⟨s, hsub, by rw [heq, hs, hs', ← hxy]⟩

private lemma grows {a b : ℕ} (ha : 0 < a) (h : 1 ≤ b) : a ≤ a^b := by
  simpa using Nat.pow_le_pow_right ha h

private lemma sigma_bound {p a : ℕ} (h : a+1 ≤ p) (e : ℕ) :
    a * sigmaPE p e ≤ (a+1)*p^e := by
  induction e with
  | zero => simp [sigmaPE]
  | succ e ih =>
    have h' : a * sigmaPE p e ≤ p^(e+1) :=
      ih.trans (by rw [pow_succ']; exact Nat.mul_le_mul_right _ h)
    rw [sigmaPE, Nat.mul_add, Nat.add_mul, one_mul]
    omega

private theorem seedTiny {n t : ℕ} (hd : 18837 ∣ n) (hn : 0 < n)
    (ht : t < 46) (hne : gap t = false) : Paid n t := by
  let l : List ℕ := [39, 23, 21, 13, 9, 7, 3, 1]
  have h : ordered 18837 18837 l = true := by decide +kernel
  have test : ∀ i : Fin 46, gap i.val = false → (mask l).testBit i.val = true :=
    by decide +kernel
  exact pay h hd hn (ofMask (ofOrdered h).1 t (test ⟨t,ht⟩ hne))

private def Pads (b q : ℕ) : Prop :=
  ∀ r < q, ∃ x ≤ 121, x % q = r ∧ Paid b x

private def padTest (b q : ℕ) (ds : List ℕ) : Bool :=
  ordered b b ds && (List.range q).all fun r =>
    (List.range 122).any fun x => x % q == r && (mask ds).testBit x

private lemma ofPadTest {b q : ℕ} {ds : List ℕ} (hb : 0 < b)
    (h : padTest b q ds = true) : Pads b q := by
  simp only [padTest, Bool.and_eq_true, List.all_eq_true, List.any_eq_true, List.mem_range,
    beq_iff_eq] at h
  intro r hr
  obtain ⟨x, hx, he, hbit⟩ := h.2 r hr
  exact ⟨x, by omega, he, pay h.1 (dvd_refl _) hb (ofMask (ofOrdered h.1).1 _ hbit)⟩

private lemma liftPaid {a n t : ℕ} (ha : a ∣ n) (hn : 0 < n) (ht : Paid a t) : Paid n t := by
  obtain ⟨s, h, hs⟩ := ht
  refine ⟨s, ?_, hs⟩
  intro d hd
  have h' := Nat.mem_properDivisors.mp (h hd)
  exact Nat.mem_properDivisors.mpr ⟨dvd_trans h'.1 ha, h'.2.trans_le (Nat.le_of_dvd hn ha)⟩

private lemma padStep {a b q : ℕ} (ha : 10143 ≤ a) (hb : 0 < b) (hd : b ∣ a)
    (hp : q.Prime) (hq : q ≤ 47) (hnd : ¬ q ∣ b) (rep : Pads b q)
    (base : Full a) : Full (q*a) := by
  intro t hl ht
  have hqp := hp.pos
  by_cases hsmall : t ≤ 2283
  · exact liftPaid (dvd_mul_left a q) (Nat.mul_pos hqp (by omega)) (base t hl (by omega))
  obtain ⟨x,hx,he,hpay⟩ := rep (t%q) (Nat.mod_lt t hqp)
  let y := (t-x)/q
  have heq : t = x + q*y := by
    have h1 := Nat.div_add_mod t q
    have h2 := Nat.div_add_mod x q
    have hm : (t-x)%q = 0 := by
      have h3 : q ∣ t-x := by
        rw [show t-x = q*(t/q)-q*(x/q) by omega, ← Nat.mul_sub]
        exact dvd_mul_right _ _
      exact Nat.mod_eq_zero_of_dvd h3
    have h3 := Nat.div_add_mod (t-x) q
    unfold y
    omega
  have hy : 46 ≤ y := (Nat.le_div_iff_mul_le hqp).mpr (by omega)
  have hy' : 10*y ≤ 5*a := by
    apply Nat.le_of_mul_le_mul_left _ hqp
    rw [show q*(10*y) = 10*(q*y) by ring, show q*(5*a) = 5*(q*a) by ring]
    omega
  obtain ⟨u,hu,hu'⟩ := hpay
  obtain ⟨v,hv,hv'⟩ := base y hy hy'
  obtain ⟨s,hsub,he'⟩ := combine hb hp hnd hd (by omega)
    (hu.trans Nat.properDivisors_subset_divisors) hv
  exact ⟨s,hsub,by rw [he',hu',hv',← heq]⟩

private lemma padPow {a b q : ℕ} (ha : 10143 ≤ a) (hb : 0 < b) (hd : b ∣ a)
    (hp : q.Prime) (hq : q ≤ 47) (hnd : ¬ q ∣ b) (rep : Pads b q)
    (base : Full a) (k : ℕ) : Full (a*q^k) := by
  induction k with
  | zero => simpa using base
  | succ k ih =>
    have hx : a ≤ a*q^k := Nat.le_mul_of_pos_right _ (pow_pos hp.pos _)
    rw [show a*q^(k+1) = q*(a*q^k) by ring]
    exact padStep (ha.trans hx) hb (dvd_trans hd (dvd_mul_right _ _)) hp hq hnd rep ih

private def Ready (z a : ℕ) : Prop := z ∣ a ∧ 0 < a ∧ Full a

private lemma readyPow {z a b q : ℕ} (old : Ready z a) (hz : 10143 ≤ z)
    (hb : 0 < b) (hd : b ∣ z) (hp : q.Prime) (hq : q ≤ 47) (hnd : ¬ q ∣ b)
    (rep : Pads b q) (k : ℕ) : Ready z (a*q^k) :=
  ⟨dvd_trans old.1 (dvd_mul_right _ _), Nat.mul_pos old.2.1 (pow_pos hp.pos k),
    padPow (hz.trans (Nat.le_of_dvd old.2.1 old.1)) hb
      (dvd_trans hd old.1) hp hq hnd rep old.2.2 k⟩

private def seedMain : List ℕ :=
  [6279, 2691, 2093, 1449, 897, 819, 483, 299, 273, 207, 161, 117, 91, 69, 63, 39, 23, 21, 13, 9, 7, 3, 1]

private theorem seedMainFull : Full 18837 := by
  have h : ordered 18837 18837 seedMain = true := by decide +kernel
  have sum : seedMain.sum = 16107 := by decide +kernel
  have cover : spans seedMain seedMain.sum = true := by decide +kernel
  intro t hl hu
  exact pay h (dvd_refl _) (by decide)
    (ofSpans (ofOrdered h).1 cover t hl (by omega))

private theorem coreMain {u v y b₀ : ℕ} (hu : 2 ≤ u) (hv : 1 ≤ v) (hy : 1 ≤ y) (hb₀ : 1 ≤ b₀) :
    Ready 18837 (3^u*7^v*13^y*23^b₀) := by
  have r0 : Ready 18837 18837 := ⟨dvd_refl _, by decide, seedMainFull⟩
  have hp3 : Pads 2093 3 :=
    ofPadTest (ds := [91, 23, 13, 7, 1]) (by decide) (by decide +kernel)
  have r1 := readyPow r0 (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) hp3 (u-2)
  have hp7 : Pads 2691 7 :=
    ofPadTest (ds := [117, 69, 39, 23, 13, 9, 3, 1]) (by decide) (by decide +kernel)
  have r2 := readyPow r1 (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) hp7 (v-1)
  have hp13 : Pads 1449 13 :=
    ofPadTest (ds := [69, 63, 23, 21, 9, 7, 3, 1]) (by decide) (by decide +kernel)
  have r3 := readyPow r2 (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) hp13 (y-1)
  have hp23 : Pads 819 23 :=
    ofPadTest (ds := [117, 91, 63, 39, 21, 13, 9, 7, 3, 1]) (by decide) (by decide +kernel)
  have r4 := readyPow r3 (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) hp23 (b₀-1)
  have heq : 3^u*7^v*13^y*23^b₀ = 18837*3^(u-2)*7^(v-1)*13^(y-1)*23^(b₀-1) := by
    nth_rw 1 [show u = 2+(u-2) by omega]
    nth_rw 1 [show v = 1+(v-1) by omega]
    nth_rw 1 [show y = 1+(y-1) by omega]
    nth_rw 1 [show b₀ = 1+(b₀-1) by omega]
    rw [pow_add, pow_add, pow_add, pow_add]
    ring
  rw [heq]
  exact r4

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def cert2 : PLift (row 2 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def cert3 : PLift (row 3 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def cert4 : PLift (row 4 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def cert5 : PLift (row 5 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def cert6 : PLift (row 6 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def cert7 : PLift (row 7 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def cert8 : PLift (row 8 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def cert9 : PLift (row 9 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def cert10 : PLift (row 10 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def cert11 : PLift (row 11 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def cert12 : PLift (row 12 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def cert13 : PLift (row 13 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def cert14 : PLift (row 14 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def cert15 : PLift (row 15 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def cert16 : PLift (row 16 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def cert17 : PLift (row 17 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def cert18 : PLift (row 18 = true) := ⟨by decide +kernel⟩

private lemma walkOK {l : List ℕ} {cut test : ℕ → Bool} {p : ℕ}
    (ord : l.Pairwise (· ≤ ·)) (hm : p ∈ l)
    (allowed : ∀ x ≤ p, cut x = false)
    (h : walk cut test l = true) : test p = true := by
  induction l with
  | nil => simp at hm
  | cons x xs ih =>
    obtain ⟨le,tail⟩ := List.pairwise_cons.mp ord
    rcases List.mem_cons.mp hm with rfl | hmem
    · rw [walk, allowed _ (le_refl _)] at h
      simp only [Bool.false_or, Bool.and_eq_true] at h
      exact h.1
    · rw [walk, allowed _ (le _ hmem)] at h
      simp only [Bool.false_or, Bool.and_eq_true] at h
      exact ih tail hmem h.2

private lemma bleFalse {a b : ℕ} : Nat.ble a b = false ↔ b < a := by
  rw [← Bool.not_eq_true, Nat.ble_eq, not_le]

private lemma stageOK {u v y b₀ : ℕ}
    (hu : 2 ≤ u) (hu' : u ≤ 18)
    (hv : 1 ≤ v) (hv' : v ≤ 10)
    (hy : 1 ≤ y) (hy' : y ≤ 8)
    (hb₀ : 1 ≤ b₀) (hb₀' : b₀ ≤ 6) :
    initial u v y b₀ = true := by
  have hr : row u = true := by
    rcases (show u = 2 ∨ u = 3 ∨ u = 4 ∨ u = 5 ∨ u = 6 ∨ u = 7 ∨ u = 8 ∨ u = 9 ∨ u = 10 ∨ u = 11 ∨ u = 12 ∨ u = 13 ∨ u = 14 ∨ u = 15 ∨ u = 16 ∨ u = 17 ∨ u = 18 by omega)
      with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact cert2.down
    · exact cert3.down
    · exact cert4.down
    · exact cert5.down
    · exact cert6.down
    · exact cert7.down
    · exact cert8.down
    · exact cert9.down
    · exact cert10.down
    · exact cert11.down
    · exact cert12.down
    · exact cert13.down
    · exact cert14.down
    · exact cert15.down
    · exact cert16.down
    · exact cert17.down
    · exact cert18.down
  simp only [row, List.all_eq_true] at hr
  exact hr v (by simp; omega) y (by simp; omega) b₀ (by simp; omega)

/-- A prefix can be discarded when its deficiency is nonpositive or when
the gcd of its two components fails to divide 90, a multiple of every gap. -/
private def Needed (n w : ℕ) : Prop :=
  w < 2*n ∧ ∀ d : ℕ, d ∣ 2*n → d ∣ w → d ∣ 90

private lemma neededDown {n w p e : ℕ} (h : Needed (n*p^e) (w*sigmaPE p e)) : Needed n w := by
  refine ⟨?_, ?_⟩
  · have hg : p^e ≤ sigmaPE p e := by
      cases e with
      | zero => simp [sigmaPE]
      | succ e => rw [sigmaPE]; omega
    by_contra! hh
    have hx := Nat.mul_le_mul hh hg
    rw [Nat.mul_assoc] at hx
    exact (not_le_of_gt h.1) hx
  · intro d hd hw
    apply h.2 d
    · rw [← Nat.mul_assoc]
      exact dvd_mul_of_dvd_left hd _
    · exact dvd_mul_of_dvd_left hw _

private lemma enterOK {next : ℕ → ℕ → ℕ → Bool} {x n w : ℕ}
    (need : Needed n w) (h : enter next x n w = true) : next x n w = true := by
  simp only [enter, Bool.or_eq_true, Nat.ble_eq, bne_iff_ne] at h
  have hsmall := need.2 _ (Nat.gcd_dvd_left _ _) (Nat.gcd_dvd_right _ _)
  have hmod := Nat.mod_eq_zero_of_dvd hsmall
  have hdef := need.1
  exact h.resolve_left (by omega)

private lemma choice {p lim : ℕ} (pp : p.Prime) (hp : 29 ≤ p) (hl : p < lim) :
    p ∈ choices lim := by
  have rem (d : ℕ) (h1 : 1 < d) (h2 : d < 29) : p % d ≠ 0 := by
    intro he
    rcases (Nat.dvd_prime pp).mp (Nat.dvd_of_mod_eq_zero he) with h | h <;> omega
  refine List.mem_filter.mpr ⟨List.mem_range.mpr hl, ?_⟩
  simp only [eligible, Bool.and_eq_true, Nat.ble_eq, bne_iff_ne]
  exact ⟨⟨⟨⟨⟨⟨⟨⟨⟨hp,rem 2 (by decide) (by decide)⟩,
    rem 3 (by decide) (by decide)⟩,rem 5 (by decide) (by decide)⟩,
    rem 7 (by decide) (by decide)⟩,rem 11 (by decide) (by decide)⟩,
    rem 13 (by decide) (by decide)⟩,rem 17 (by decide) (by decide)⟩,
    rem 19 (by decide) (by decide)⟩,rem 23 (by decide) (by decide)⟩

private lemma growOK {m lim last n w p e : ℕ} {next : ℕ → ℕ → ℕ → Bool}
    (pp : p.Prime) (hp : last+2 ≤ p) (hp' : 29 ≤ p)
    (he : 1 ≤ e) (he' : e ≤ 6)
    (bound : n*p^e*p^(m+1) < 10^21)
    (need : Needed (n*p^e) (w*sigmaPE p e))
    (ab : ∀ x, 1 < x → x ≤ p → 2*n*(x-1)^(m+2) < w*x^(m+2))
    (h : grow m lim next last n w = true) :
    next p (n*p^e) (w*sigmaPE p e) = true := by
  have allow : ∀ x ≤ p, cutAt n w m x = false := by
    intro x hx
    have b : n*x^(m+2) < 10^21 := calc
      _ = n*x*x^(m+1) := by ring
      _ ≤ n*p^e*p^(m+1) := Nat.mul_le_mul
        (Nat.mul_le_mul_left _ (hx.trans (grows pp.pos he))) (Nat.pow_le_pow_left hx _)
      _ < _ := bound
    simp only [cutAt, Bool.or_eq_false_iff, Bool.and_eq_false_imp, Nat.blt_eq, bleFalse]
    exact ⟨b,fun h1 => ab x h1 hx⟩
  have hstart := Bool.or_eq_true_iff.mp h
  rw [allow _ hp] at hstart
  obtain ⟨hlim,hw⟩ := Bool.and_eq_true_iff.mp (hstart.resolve_left (by decide))
  have low : p < lim := by
    by_contra! hn
    have hh := allow lim hn
    rw [hh] at hlim
    contradiction
  have ord : (choices lim).Pairwise (· ≤ ·) := List.Pairwise.filter _ List.pairwise_le_range
  have skipped : ∀ x ≤ p, (Nat.ble (last+2) x && cutAt n w m x) = false := by
    intro x hx
    rw [allow x hx, Bool.and_false]
  have top := walkOK ord (choice pp hp' low) skipped hw
  rw [show Nat.ble (p+1) (last+2) = false from bleFalse.mpr (by omega),
    Bool.false_or] at top
  have im : e ∈ indices := by simp [indices]; omega
  have step := walkOK (by decide +kernel : indices.Pairwise (· ≤ ·)) im
    (cut := fun d => Nat.ble (10^21) (n*p^d*p^(m+1)))
    (fun d hd => bleFalse.mpr <| lt_of_le_of_lt
      (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right pp.pos hd))) bound) top
  exact enterOK need step

private def value (d f p q r s u v y b₀ h z i j k l : ℕ) :=
  3^u*7^v*13^y*23^b₀*d^h*f^z*p^i*q^j*r^k*s^l

private def total (d f p q r s u v y b₀ h z i j k l : ℕ) :=
  sigmaPE 3 u*sigmaPE 7 v*sigmaPE 13 y*sigmaPE 23 b₀*
    sigmaPE d h*sigmaPE f z*sigmaPE p i*sigmaPE q j*sigmaPE r k*sigmaPE s l

private def prefixN (d f p q r u v y b₀ h z i j k : ℕ) :=
  3^u*7^v*13^y*23^b₀*d^h*f^z*p^i*q^j*r^k

private def prefixW (d f p q r u v y b₀ h z i j k : ℕ) :=
  sigmaPE 3 u*sigmaPE 7 v*sigmaPE 13 y*sigmaPE 23 b₀*
    sigmaPE d h*sigmaPE f z*sigmaPE p i*sigmaPE q j*sigmaPE r k

set_option maxHeartbeats 600000 in
private lemma limits {d f p q r s u v y b₀ h z i j k l : ℕ}
    (hd : 29 ≤ d) (hf : d+2 ≤ f) (hp : f+2 ≤ p) (hq : p+2 ≤ q) (hr : q+2 ≤ r) (hs : r+2 ≤ s)
    (hab : 2 * value d f p q r s u v y b₀ h z i j k l < total d f p q r s u v y b₀ h z i j k l) :
    10 * (total d f p q r s u v y b₀ h z i j k l - 2 * value d f p q r s u v y b₀ h z i j k l) ≤
      5 * value d f p q r s u v y b₀ h z i j k l := by
  have hr' : 1526628483072 * total d f p q r s u v y b₀ h z i j k l ≤
      3734895632559 * value d f p q r s u v y b₀ h z i j k l := by
    have h := (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (sigma_bound (p := 3) (a := 2) (by decide) u)
      (sigma_bound (p := 7) (a := 6) (by decide) v))
      (sigma_bound (p := 13) (a := 12) (by decide) y))
      (sigma_bound (p := 23) (a := 22) (by decide) b₀))
      (sigma_bound (p := d) (a := 28) (by omega) h))
      (sigma_bound (p := f) (a := 28) (by omega) z))
      (sigma_bound (p := p) (a := 28) (by omega) i))
      (sigma_bound (p := q) (a := 28) (by omega) j))
      (sigma_bound (p := r) (a := 28) (by omega) k))
      (sigma_bound (p := s) (a := 28) (by omega) l))
    unfold value total
    convert h using 1 <;> ring
  omega

private lemma estimateD {n w d f p q r s h z i j k l x : ℕ} (hx : 1 < x)
    (hd : x ≤ d) (hf : x ≤ f) (hp : x ≤ p) (hq : x ≤ q) (hr : x ≤ r) (hs : x ≤ s)
    (hab : 2*(n*d^h*f^z*p^i*q^j*r^k*s^l) < w*sigmaPE d h*sigmaPE f z*sigmaPE p i*sigmaPE q j*sigmaPE r k*sigmaPE s l) :
    2*n*(x-1)^6 < w*x^6 := by
  have hx' : 0 < x-1 := by omega
  have bound := (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (sigma_bound (a := x-1) (p := d) (by omega) h)
      (sigma_bound (a := x-1) (p := f) (by omega) z))
      (sigma_bound (a := x-1) (p := p) (by omega) i))
      (sigma_bound (a := x-1) (p := q) (by omega) j))
      (sigma_bound (a := x-1) (p := r) (by omega) k))
      (sigma_bound (a := x-1) (p := s) (by omega) l))
  rw [show x-1+1 = x by omega] at bound
  have scale := Nat.mul_lt_mul_of_pos_left hab (by positivity : 0 < (x-1)^6)
  apply Nat.lt_of_mul_lt_mul_right (a := d^h*f^z*p^i*q^j*r^k*s^l)
  have step := Nat.mul_le_mul_left w bound
  calc
    _ < (x-1)^6 * (w*sigmaPE d h*sigmaPE f z*sigmaPE p i*sigmaPE q j*sigmaPE r k*sigmaPE s l) := by convert scale using 1; ring
    _ ≤ _ := by convert step using 1 <;> ring

private lemma estimateF {n w f p q r s z i j k l x : ℕ} (hx : 1 < x)
    (hf : x ≤ f) (hp : x ≤ p) (hq : x ≤ q) (hr : x ≤ r) (hs : x ≤ s)
    (hab : 2*(n*f^z*p^i*q^j*r^k*s^l) < w*sigmaPE f z*sigmaPE p i*sigmaPE q j*sigmaPE r k*sigmaPE s l) :
    2*n*(x-1)^5 < w*x^5 := by
  have hx' : 0 < x-1 := by omega
  have bound := (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (sigma_bound (a := x-1) (p := f) (by omega) z)
      (sigma_bound (a := x-1) (p := p) (by omega) i))
      (sigma_bound (a := x-1) (p := q) (by omega) j))
      (sigma_bound (a := x-1) (p := r) (by omega) k))
      (sigma_bound (a := x-1) (p := s) (by omega) l))
  rw [show x-1+1 = x by omega] at bound
  have scale := Nat.mul_lt_mul_of_pos_left hab (by positivity : 0 < (x-1)^5)
  apply Nat.lt_of_mul_lt_mul_right (a := f^z*p^i*q^j*r^k*s^l)
  have step := Nat.mul_le_mul_left w bound
  calc
    _ < (x-1)^5 * (w*sigmaPE f z*sigmaPE p i*sigmaPE q j*sigmaPE r k*sigmaPE s l) := by convert scale using 1; ring
    _ ≤ _ := by convert step using 1 <;> ring

private lemma estimateP {n w p q r s i j k l x : ℕ} (hx : 1 < x)
    (hp : x ≤ p) (hq : x ≤ q) (hr : x ≤ r) (hs : x ≤ s)
    (hab : 2*(n*p^i*q^j*r^k*s^l) < w*sigmaPE p i*sigmaPE q j*sigmaPE r k*sigmaPE s l) :
    2*n*(x-1)^4 < w*x^4 := by
  have hx' : 0 < x-1 := by omega
  have bound := (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (sigma_bound (a := x-1) (p := p) (by omega) i)
      (sigma_bound (a := x-1) (p := q) (by omega) j))
      (sigma_bound (a := x-1) (p := r) (by omega) k))
      (sigma_bound (a := x-1) (p := s) (by omega) l))
  rw [show x-1+1 = x by omega] at bound
  have scale := Nat.mul_lt_mul_of_pos_left hab (by positivity : 0 < (x-1)^4)
  apply Nat.lt_of_mul_lt_mul_right (a := p^i*q^j*r^k*s^l)
  have step := Nat.mul_le_mul_left w bound
  calc
    _ < (x-1)^4 * (w*sigmaPE p i*sigmaPE q j*sigmaPE r k*sigmaPE s l) := by convert scale using 1; ring
    _ ≤ _ := by convert step using 1 <;> ring

private lemma estimateQ {n w q r s j k l x : ℕ} (hx : 1 < x)
    (hq : x ≤ q) (hr : x ≤ r) (hs : x ≤ s)
    (hab : 2*(n*q^j*r^k*s^l) < w*sigmaPE q j*sigmaPE r k*sigmaPE s l) :
    2*n*(x-1)^3 < w*x^3 := by
  have hx' : 0 < x-1 := by omega
  have bound := (Nat.mul_le_mul (Nat.mul_le_mul (sigma_bound (a := x-1) (p := q) (by omega) j)
      (sigma_bound (a := x-1) (p := r) (by omega) k))
      (sigma_bound (a := x-1) (p := s) (by omega) l))
  rw [show x-1+1 = x by omega] at bound
  have scale := Nat.mul_lt_mul_of_pos_left hab (by positivity : 0 < (x-1)^3)
  apply Nat.lt_of_mul_lt_mul_right (a := q^j*r^k*s^l)
  have step := Nat.mul_le_mul_left w bound
  calc
    _ < (x-1)^3 * (w*sigmaPE q j*sigmaPE r k*sigmaPE s l) := by convert scale using 1; ring
    _ ≤ _ := by convert step using 1 <;> ring

/- When the exponent of 3 is two, use its exact divisor sum.
The geometric bounds for the other nine primes then give d < 200. -/
set_option maxHeartbeats 650000 in
private theorem firstBound {d f p q r s u v y b₀ h z i j k l : ℕ}
    (_hd : 29 ≤ d) (hf : d+2 ≤ f) (hp : f+2 ≤ p) (hq : p+2 ≤ q) (hr : q+2 ≤ r) (hs : r+2 ≤ s)
    (u2 : u = 2) (hab : 2 * value d f p q r s u v y b₀ h z i j k l < total d f p q r s u v y b₀ h z i j k l) : d < 200 := by
  by_contra! bad
  have lim : 885352351576507056 * total d f p q r s u v y b₀ h z i j k l ≤
      1741376000000000000 * value d f p q r s u v y b₀ h z i j k l := by
    have h := (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (show 9*sigmaPE 3 u ≤ 13*3^u by rw [u2]; decide)
      (sigma_bound (p := 7) (a := 6) (by decide) v))
      (sigma_bound (p := 13) (a := 12) (by decide) y))
      (sigma_bound (p := 23) (a := 22) (by decide) b₀))
      (sigma_bound (p := d) (a := 199) (by omega) h))
      (sigma_bound (p := f) (a := 199) (by omega) z))
      (sigma_bound (p := p) (a := 199) (by omega) i))
      (sigma_bound (p := q) (a := 199) (by omega) j))
      (sigma_bound (p := r) (a := 199) (by omega) k))
      (sigma_bound (p := s) (a := 199) (by omega) l))
    unfold value total
    convert h using 1 <;> ring
  omega

/- Lowering the remaining primes to 29 bounds every exponent. -/
set_option maxHeartbeats 700000 in
private lemma sizes {d f p q r s u v y b₀ h z i j k l : ℕ}
    (hd : 29 ≤ d) (hf : d+2 ≤ f) (hp : f+2 ≤ p) (hq : p+2 ≤ q) (hr : q+2 ≤ r) (hs : r+2 ≤ s)
    (hu : 2 ≤ u) (hv : 1 ≤ v) (hy : 1 ≤ y) (hb₀ : 1 ≤ b₀)
    (hh : 1 ≤ h) (hz : 1 ≤ z) (hi : 1 ≤ i) (hj : 1 ≤ j) (hk : 1 ≤ k) (hl : 1 ≤ l)
    (bound : value d f p q r s u v y b₀ h z i j k l < 10^21) :
    u ≤ 18 ∧ v ≤ 10 ∧ y ≤ 8 ∧ b₀ ≤ 6 ∧ h ≤ 6 ∧ z ≤ 6 ∧ i ≤ 6 ∧ j ≤ 6 := by
  have low {a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 : ℕ}
      (ha0 : a0 ≤ u) (ha1 : a1 ≤ v) (ha2 : a2 ≤ y) (ha3 : a3 ≤ b₀) (ha4 : a4 ≤ h) (ha5 : a5 ≤ z) (ha6 : a6 ≤ i) (ha7 : a7 ≤ j) (ha8 : a8 ≤ k) (ha9 : a9 ≤ l) :
      3^a0*7^a1*13^a2*23^a3*29^a4*29^a5*29^a6*29^a7*29^a8*29^a9 < 10^21 := by
    have sq {o t j : ℕ} (ho : 29 ≤ o) (hj : j ≤ t) : 29^j ≤ o^t :=
      (Nat.pow_le_pow_left ho _).trans (Nat.pow_le_pow_right (by omega) hj)
    exact lt_of_le_of_lt (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.pow_le_pow_right (by decide : 0 < 3) ha0)
      (Nat.pow_le_pow_right (by decide : 0 < 7) ha1))
      (Nat.pow_le_pow_right (by decide : 0 < 13) ha2))
      (Nat.pow_le_pow_right (by decide : 0 < 23) ha3))
      (sq (by omega : 29 ≤ d) ha4))
      (sq (by omega : 29 ≤ f) ha5))
      (sq (by omega : 29 ≤ p) ha6))
      (sq (by omega : 29 ≤ q) ha7))
      (sq (by omega : 29 ≤ r) ha8))
      (sq (by omega : 29 ≤ s) ha9)) bound
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · by_contra! h
    exact (not_le_of_gt (low h hv hy hb₀ hh hz hi hj hk hl)) (by decide)
  · by_contra! h
    exact (not_le_of_gt (low hu h hy hb₀ hh hz hi hj hk hl)) (by decide)
  · by_contra! h
    exact (not_le_of_gt (low hu hv h hb₀ hh hz hi hj hk hl)) (by decide)
  · by_contra! h
    exact (not_le_of_gt (low hu hv hy h hh hz hi hj hk hl)) (by decide)
  · by_contra! h
    exact (not_le_of_gt (low hu hv hy hb₀ h hz hi hj hk hl)) (by decide)
  · by_contra! h
    exact (not_le_of_gt (low hu hv hy hb₀ hh h hi hj hk hl)) (by decide)
  · by_contra! h
    exact (not_le_of_gt (low hu hv hy hb₀ hh hz h hj hk hl)) (by decide)
  · by_contra! h
    exact (not_le_of_gt (low hu hv hy hb₀ hh hz hi h hk hl)) (by decide)

set_option maxHeartbeats 900000 in
private lemma checked {d f p q r s u v y b₀ h z i j k l : ℕ}
    (pd : d.Prime) (pf : f.Prime) (pp : p.Prime) (pq : q.Prime)
    (hd : 29 ≤ d) (hf : d+2 ≤ f) (hp : f+2 ≤ p) (hq : p+2 ≤ q) (hr : q+2 ≤ r) (hs : r+2 ≤ s)
    (hu : 2 ≤ u) (hv : 1 ≤ v) (hy : 1 ≤ y) (hb₀ : 1 ≤ b₀)
    (hfirst : ¬ (3 ≤ u ∧ (d = 31 ∨ d = 37 ∨ d = 47 ∨ (v = 1 ∧ (d = 59 ∨ 69 ≤ d)))))
    (hpair : ¬ (3 ≤ u ∧ v = 1 ∧ (d = 67 ∨ d = 43) ∧ 75 ≤ f))
    (hh : 1 ≤ h) (hz : 1 ≤ z) (hi : 1 ≤ i) (hj : 1 ≤ j) (hk : 1 ≤ k) (hl : 1 ≤ l)
    (bound : value d f p q r s u v y b₀ h z i j k l < 10^21)
    (hab : 2 * value d f p q r s u v y b₀ h z i j k l < total d f p q r s u v y b₀ h z i j k l)
    (bad : gap (total d f p q r s u v y b₀ h z i j k l - 2 * value d f p q r s u v y b₀ h z i j k l) = true)
    (need : Needed (prefixN d f p q r u v y b₀ h z i j k) (prefixW d f p q r u v y b₀ h z i j k)) :
    False := by
  obtain ⟨hu',hv',hy',hb₀',hh',hz',hi',hj'⟩ :=
    sizes hd hf hp hq hr hs hu hv hy hb₀ hh hz hi hj hk hl bound
  have pd0 := pd.pos
  have pf0 := pf.pos
  have pp0 := pp.pos
  have pq0 := pq.pos
  have growf := grows (by omega : 0 < f) hz
  have growp := grows (by omega : 0 < p) hi
  have growq := grows (by omega : 0 < q) hj
  have growr := grows (by omega : 0 < r) hk
  have grows := grows (by omega : 0 < s) hl
  let n := 3^u*7^v*13^y*23^b₀
  let w := sigmaPE 3 u*sigmaPE 7 v*sigmaPE 13 y*sigmaPE 23 b₀
  have d5 : Needed (n*d^h*f^z*p^i*q^j*r^k) (w*sigmaPE d h*sigmaPE f z*sigmaPE p i*sigmaPE q j*sigmaPE r k) := need
  have d4 := neededDown (p := r) (e := k) d5
  have d3 := neededDown (p := q) (e := j) d4
  have d2 := neededDown (p := p) (e := i) d3
  have d1 := neededDown (p := f) (e := z) d2
  have d0 := neededDown (p := d) (e := h) d1
  have c0 := enterOK (x := 27) (next := grow 4 186 (stageF u v)) d0
    (stageOK hu hu' hv hv' hy hy' hb₀ hb₀')
  have b0 : n*d^h*d^(4+1) < 10^21 := calc
    _ = n*d^h*d*d*d*d*d := by ring
    _ ≤ n*d^h*f^z*p^i*q^j*r^k*s^l := (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (le_refl (n*d^h))
      (by omega : d ≤ f^z))
      (by omega : d ≤ p^i))
      (by omega : d ≤ q^j))
      (by omega : d ≤ r^k))
      (by omega : d ≤ s^l))
    _ < _ := bound
  have c1 := growOK (m := 4) (lim := 186) (next := stageF u v) pd hd (by omega)
    hh hh' b0 d1
    (fun x h1 hx => estimateD h1 hx (by omega) (by omega) (by omega) (by omega) (by omega) hab) c0
  simp only [stageF, if_neg hfirst] at c1
  have b1 : n*d^h*f^z*f^(3+1) < 10^21 := calc
    _ = n*d^h*f^z*f*f*f*f := by ring
    _ ≤ n*d^h*f^z*p^i*q^j*r^k*s^l := (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (le_refl (n*d^h*f^z))
      (by omega : f ≤ p^i))
      (by omega : f ≤ q^j))
      (by omega : f ≤ r^k))
      (by omega : f ≤ s^l))
    _ < _ := bound
  have c2 := growOK (m := 3) (lim := 382) (next := stageP u v d) pf hf (by omega)
    hz hz' b1 d2
    (fun x h1 hx => estimateF h1 hx (by omega) (by omega) (by omega) (by omega) hab) c1
  simp only [stageP, if_neg hpair] at c2
  have b2 : n*d^h*f^z*p^i*p^(2+1) < 10^21 := calc
    _ = n*d^h*f^z*p^i*p*p*p := by ring
    _ ≤ n*d^h*f^z*p^i*q^j*r^k*s^l := (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (le_refl (n*d^h*f^z*p^i))
      (by omega : p ≤ q^j))
      (by omega : p ≤ r^k))
      (by omega : p ≤ s^l))
    _ < _ := bound
  have c3 := growOK (m := 2) (lim := 605) (next := stageQ) pp hp (by omega)
    hi hi' b2 d3
    (fun x h1 hx => estimateP h1 hx (by omega) (by omega) (by omega) hab) c2
  have goodQ := possibleOK (a := n*d^h*f^z*p^i) (w := w*sigmaPE d h*sigmaPE f z*sigmaPE p i)
    (t := q^j*r^k*s^l) (u := sigmaPE q j*sigmaPE r k*sigmaPE s l)
    (by unfold n; positivity)
    (by simpa only [value, n, Nat.mul_assoc] using bound)
    (by simpa only [value, total, n, w, Nat.mul_assoc] using hab)
    (by simpa only [value, total, n, w, Nat.mul_assoc] using bad)
  simp only [stageQ, goodQ, Bool.not_true, Bool.false_or] at c3
  have b3 : n*d^h*f^z*p^i*q^j*q^(1+1) < 10^21 := calc
    _ = n*d^h*f^z*p^i*q^j*q*q := by ring
    _ ≤ n*d^h*f^z*p^i*q^j*r^k*s^l := (Nat.mul_le_mul (Nat.mul_le_mul (le_refl (n*d^h*f^z*p^i*q^j))
      (by omega : q ≤ r^k))
      (by omega : q ≤ s^l))
    _ < _ := bound
  have c4 := growOK (m := 1) (lim := 1309) (next := stageR) pq hq (by omega)
    hj hj' b3 d4
    (fun x h1 hx => estimateQ h1 hx (by omega) (by omega) hab) c3
  have goodR := possibleOK (a := n*d^h*f^z*p^i*q^j) (w := w*sigmaPE d h*sigmaPE f z*sigmaPE p i*sigmaPE q j)
    (t := r^k*s^l) (u := sigmaPE r k*sigmaPE s l)
    (by unfold n; positivity)
    (by simpa only [value, n, Nat.mul_assoc] using bound)
    (by simpa only [value, total, n, w, Nat.mul_assoc] using hab)
    (by simpa only [value, total, n, w, Nat.mul_assoc] using bad)
  simp only [stageR, goodR, Bool.not_true, Bool.false_eq_true] at c4

/-- The size bound provides all four width estimates for the digit argument. -/
private lemma caps {a p q r s i j k l : ℕ}
    (ha : 16000000 ≤ a)
    (hp : 29 ≤ p) (hq : p+2 ≤ q) (hr : q+2 ≤ r) (hs : r+2 ≤ s)
    (hi : 1 ≤ i) (hj : 1 ≤ j) (hk : 1 ≤ k) (hl : 1 ≤ l)
    (bound : a*p^i*q^j*r^k*s^l < 10^21) :
    460*(p+1) ≤ 5*a ∧ 460*(q+1) ≤ 5*(a*p^i) ∧
    460*(r+1) ≤ 5*(a*p^i*q^j) ∧ 460*(s+1) ≤ 5*(a*p^i*q^j*r^k) := by
  have pi := grows (by omega : 0 < p) hi
  have qj := grows (by omega : 0 < q) hj
  have rk := grows (by omega : 0 < r) hk
  have sl := grows (by omega : 0 < s) hl
  have b : 450000000 ≤ a*p^i := le_trans (by decide : 450000000 ≤ 16000000*29)
    (Nat.mul_le_mul ha (by omega))
  have c : 13000000000 ≤ a*p^i*q^j := le_trans (by decide : 13000000000 ≤ 450000000*29)
    (Nat.mul_le_mul b (by omega))
  have d : 370000000000 ≤ a*p^i*q^j*r^k :=
    le_trans (by decide : 370000000000 ≤ 13000000000*29) (Nat.mul_le_mul c (by omega))
  refine ⟨?_,?_,?_,?_⟩
  · by_contra! h
    have hx : 16000000*4000*4000*4000*4000 ≤ a*p^i*q^j*r^k*s^l :=
      Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
        (Nat.mul_le_mul ha (by omega)) (by omega)) (by omega)) (by omega)
    omega
  · by_contra! h
    have hx : 450000000*14000*14000*14000 ≤ a*p^i*q^j*r^k*s^l :=
      Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul b (by omega)) (by omega)) (by omega)
    omega
  · by_contra! h
    have hx : 13000000000*300000*300000 ≤ a*p^i*q^j*r^k*s^l :=
      Nat.mul_le_mul (Nat.mul_le_mul c (by omega)) (by omega)
    omega
  · by_contra! h
    have hx : 370000000000*3000000000 ≤ a*p^i*q^j*r^k*s^l :=
      Nat.mul_le_mul d (by omega)
    omega

private theorem neededLast {a w s l : ℕ}
    (hw : w < 2*a) (hg : gap (w*sigmaPE s l - 2*(a*s^l)) = true) :
    Needed a w := by
  let t := w*sigmaPE s l - 2*(a*s^l)
  have hv : t = 2 ∨ t = 5 ∨ t = 6 ∨ t = 15 ∨ t = 18 := by
    simpa only [t, gap, Bool.or_eq_true, beq_iff_eq, or_assoc] using hg
  have need : Needed a w := by
    refine ⟨hw, ?_⟩
    intro d hd2 hdw
    have ht' : d ∣ t := by
      unfold t
      apply Nat.dvd_sub (dvd_mul_of_dvd_left hdw _)
      rw [← Nat.mul_assoc]
      exact dvd_mul_of_dvd_left hd2 _
    have divisor : t ∣ 90 := by
      rcases hv with e | e | e | e | e <;> rw [e] <;> decide
    exact dvd_trans ht' divisor
  exact need

private lemma lowDef {n a : ℕ} (ha : 0 < a) (hd : a ∣ n) (hlt : a < n)
    (proper : ∀ d ∈ n.properDivisors, d.Deficient) :
    ∑ d ∈ a.divisors, d < 2*a := by
  have h : ∑ d ∈ a.properDivisors, d < a :=
    proper a (Nat.mem_properDivisors.mpr ⟨hd,hlt⟩)
  rw [← Nat.insert_self_properDivisors ha.ne', Finset.sum_insert Nat.self_notMem_properDivisors]
  omega

private lemma noFixed {p u v y b₀ : ℕ} (pp : p.Prime) (hp : 29 ≤ p) :
    ¬ p ∣ 3^u*7^v*13^y*23^b₀ :=
  (ndvd_mul2 pp (ndvd_mul2 pp (ndvd_mul2 pp (ndvd_pow (p := 3) (e := u) pp (by decide) (by omega))
      (ndvd_pow (p := 7) (e := v) pp (by decide) (by omega)))
      (ndvd_pow (p := 13) (e := y) pp (by decide) (by omega)))
      (ndvd_pow (p := 23) (e := b₀) pp (by decide) (by omega)))

private lemma sigBase (u v y b₀ : ℕ) :
    ∑ d ∈ (3^u*7^v*13^y*23^b₀).divisors, d = sigmaPE 3 u*sigmaPE 7 v*sigmaPE 13 y*sigmaPE 23 b₀ := by
  have p3 : Nat.Prime 3 := by decide
  have p7 : Nat.Prime 7 := by decide
  have p13 : Nat.Prime 13 := by decide
  have p23 : Nat.Prime 23 := by decide
  have h7 : ¬ 7 ∣ 3^u :=
    (ndvd_pow (p := 3) (e := u) p7 p3 (by decide))
  have h13 : ¬ 13 ∣ 3^u*7^v :=
    (ndvd_mul2 p13 (ndvd_pow (p := 3) (e := u) p13 p3 (by decide))
      (ndvd_pow (p := 7) (e := v) p13 p7 (by decide)))
  have h23 : ¬ 23 ∣ 3^u*7^v*13^y :=
    (ndvd_mul2 p23 (ndvd_mul2 p23 (ndvd_pow (p := 3) (e := u) p23 p3 (by decide))
      (ndvd_pow (p := 7) (e := v) p23 p7 (by decide)))
      (ndvd_pow (p := 13) (e := y) p23 p13 (by decide)))
  rw [sig_mul_pow p23 h23,
    sig_mul_pow p13 h13,
    sig_mul_pow p7 h7,
    sum_divisors_prime_pow_eq_sigmaPE p3 u]

set_option maxHeartbeats 650000 in
theorem notWeird {d f p q r s u v y b₀ h z i j k l : ℕ}
    (pd : d.Prime) (pf : f.Prime) (pp : p.Prime) (pq : q.Prime) (pr : r.Prime) (ps : s.Prime)
    (hd : 29 ≤ d) (hf : d+2 ≤ f) (hp : f+2 ≤ p) (hq : p+2 ≤ q) (hr : q+2 ≤ r) (hs : r+2 ≤ s)
    (hu : 2 ≤ u) (hv : 1 ≤ v) (hy : 1 ≤ y) (hb₀ : 1 ≤ b₀)
    (hfirst : ¬ (3 ≤ u ∧ (d = 31 ∨ d = 37 ∨ d = 47 ∨ (v = 1 ∧ (d = 59 ∨ 69 ≤ d)))))
    (hpair : ¬ (3 ≤ u ∧ v = 1 ∧ (d = 67 ∨ d = 43) ∧ 75 ≤ f))
    (hh : 1 ≤ h) (hz : 1 ≤ z) (hi : 1 ≤ i) (hj : 1 ≤ j) (hk : 1 ≤ k) (hl : 1 ≤ l)
    (bound : value d f p q r s u v y b₀ h z i j k l < 10^21)
    (hw : (value d f p q r s u v y b₀ h z i j k l).Weird)
    (proper : ∀ x ∈ (value d f p q r s u v y b₀ h z i j k l).properDivisors, x.Deficient) : False := by
  have hnd : ¬ d ∣ 3^u*7^v*13^y*23^b₀ :=
    (noFixed pd (by omega))
  have hnf : ¬ f ∣ 3^u*7^v*13^y*23^b₀*d^h :=
    (ndvd_mul2 pf (noFixed pf (by omega))
      (ndvd_pow pf pd (by omega)))
  have hnp : ¬ p ∣ 3^u*7^v*13^y*23^b₀*d^h*f^z :=
    (ndvd_mul2 pp (ndvd_mul2 pp (noFixed pp (by omega))
      (ndvd_pow pp pd (by omega)))
      (ndvd_pow pp pf (by omega)))
  have hnq : ¬ q ∣ 3^u*7^v*13^y*23^b₀*d^h*f^z*p^i :=
    (ndvd_mul2 pq (ndvd_mul2 pq (ndvd_mul2 pq (noFixed pq (by omega))
      (ndvd_pow pq pd (by omega)))
      (ndvd_pow pq pf (by omega)))
      (ndvd_pow pq pp (by omega)))
  have hnr : ¬ r ∣ 3^u*7^v*13^y*23^b₀*d^h*f^z*p^i*q^j :=
    (ndvd_mul2 pr (ndvd_mul2 pr (ndvd_mul2 pr (ndvd_mul2 pr (noFixed pr (by omega))
      (ndvd_pow pr pd (by omega)))
      (ndvd_pow pr pf (by omega)))
      (ndvd_pow pr pp (by omega)))
      (ndvd_pow pr pq (by omega)))
  have hns : ¬ s ∣ 3^u*7^v*13^y*23^b₀*d^h*f^z*p^i*q^j*r^k :=
    (ndvd_mul2 ps (ndvd_mul2 ps (ndvd_mul2 ps (ndvd_mul2 ps (ndvd_mul2 ps (noFixed ps (by omega))
      (ndvd_pow ps pd (by omega)))
      (ndvd_pow ps pf (by omega)))
      (ndvd_pow ps pp (by omega)))
      (ndvd_pow ps pq (by omega)))
      (ndvd_pow ps pr (by omega)))
  let n := value d f p q r s u v y b₀ h z i j k l
  let w := total d f p q r s u v y b₀ h z i j k l
  let a := prefixN d f p q r u v y b₀ h z i j k
  let b := prefixW d f p q r u v y b₀ h z i j k
  have hpre : ∑ d ∈ a.divisors, d = b := by
    unfold a b prefixN prefixW
    rw [sig_mul_pow pr hnr, sig_mul_pow pq hnq, sig_mul_pow pp hnp, sig_mul_pow pf hnf, sig_mul_pow pd hnd, sigBase]
  have hsig : ∑ d ∈ n.divisors, d = w := by
    change ∑ d ∈ (a*s^l).divisors, d = b*sigmaPE s l
    rw [sig_mul_pow (A := a) ps hns, hpre]
  have hd1 := pd.pos
  have hf1 := pf.pos
  have hp1 := pp.pos
  have hq1 := pq.pos
  have hr1 := pr.pos
  have hs1 := ps.pos
  have hn : 0 < n := by unfold n value; positivity
  have hab : 2*n < w := by
    have ha : n < ∑ d ∈ n.properDivisors, d := hw.1
    rw [← hsig, ← Nat.insert_self_properDivisors hn.ne', Finset.sum_insert
      Nat.self_notMem_properDivisors]
    omega
  obtain ⟨hfixed,zeroC,fullC⟩ := coreMain hu hv hy hb₀
  have startC := Nat.le_of_dvd zeroC hfixed
  have capD : 460*(d+1) ≤ 5*(3^u*7^v*13^y*23^b₀) := by
    by_cases u2 : u = 2
    · have db := firstBound hd hf hp hq hr hs u2 hab
      omega
    have big : 56511 ≤ 3^u*7^v*13^y*23^b₀ :=
      Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
        (Nat.pow_le_pow_right (by decide : 0 < 3) (by omega : 3 ≤ u))
        (grows (by decide : 0 < 7) hv)) (grows (by decide : 0 < 13) hy))
        (grows (by decide : 0 < 23) hb₀)
    by_contra! bad
    have large : 550 ≤ d := by omega
    have grow {b e : ℕ} (hb : 550 ≤ b) (he : 1 ≤ e) : 550 ≤ b^e :=
      hb.trans (grows (by omega) he)
    have impossible : 56511*550*550*550*550*550*550 ≤ value d f p q r s u v y b₀ h z i j k l :=
      Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
        (Nat.mul_le_mul big (grow large hh)) (grow (by omega) hz)) (grow (by omega) hi))
        (grow (by omega) hj)) (grow (by omega) hk)) (grow (by omega) hl)
    exact (not_le_of_gt bound) (le_trans (by decide) impossible)
  have fullD := extend zeroC pd hnd capD fullC h
  have startD : 540000 ≤ 3^u*7^v*13^y*23^b₀*d^h :=
    le_trans (by decide : 540000 ≤ 18837*29)
      (Nat.mul_le_mul startC (le_trans (by omega : 29 ≤ d) (grows pd.pos hh)))
  have capF : 460*(f+1) ≤ 5*(3^u*7^v*13^y*23^b₀*d^h) := by
    by_contra! bad
    have large : 1200 ≤ f := by omega
    have grow {b e : ℕ} (hb : 1200 ≤ b) (he : 1 ≤ e) : 1200 ≤ b^e :=
      hb.trans (grows (by omega) he)
    have impossible : 540000*1200*1200*1200*1200*1200 ≤ value d f p q r s u v y b₀ h z i j k l :=
      Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
        (Nat.mul_le_mul startD (grow large hz)) (grow (by omega) hi)) (grow (by omega) hj))
        (grow (by omega) hk)) (grow (by omega) hl)
    exact (not_le_of_gt bound) (le_trans (by decide) impossible)
  have hB := extend (by positivity) pf hnf capF fullD z
  have hbase : 18837 ∣ 3^u*7^v*13^y*23^b₀*d^h*f^z :=
    dvd_trans (dvd_trans hfixed (dvd_mul_right _ _)) (dvd_mul_right _ _)
  have hpos : 0 < 3^u*7^v*13^y*23^b₀*d^h*f^z := by positivity
  have hb : 16000000 ≤ 3^u*7^v*13^y*23^b₀*d^h*f^z :=
    le_trans (by decide : 16000000 ≤ 540000*31)
      (Nat.mul_le_mul startD (le_trans (by omega : 31 ≤ f) (grows pf.pos hz)))
  obtain ⟨cp,cq,cr,cs⟩ := caps hb
    (by omega : 29 ≤ p) hq hr hs hi hj hk hl bound
  have hpay : Paid n (w-2*n) := by
    by_cases tiny : w-2*n < 46
    · have hcheck := checked pd pf pp pq hd hf hp hq hr hs hu hv hy hb₀ hfirst hpair hh hz hi hj hk hl bound hab
      have ha : 0 < a := by unfold a prefixN; positivity
      have hda : 18837 ∣ a := dvd_trans (dvd_trans (dvd_trans hbase
        (dvd_mul_right _ _)) (dvd_mul_right _ _)) (dvd_mul_right _ _)
      have han : a ∣ n := dvd_mul_right _ _
      have hlt : a < n := calc
        _ = a*1 := (Nat.mul_one _).symm
        _ < a*s^l := Nat.mul_lt_mul_of_pos_left
          (lt_of_lt_of_le (by omega : 1 < s) (grows hs1 hl)) ha
      have hw' := lowDef ha han hlt proper
      rw [hpre] at hw'
      have gapOK : gap (w-2*n) = false := by
        by_contra! hfalse
        have bad : gap (w-2*n) = true := by simpa using hfalse
        exact hcheck bad (neededLast (s := s) (l := l) hw' bad)
      exact seedTiny (dvd_trans hda han) hn tiny gapOK
    · have cap := limits hd hf hp hq hr hs hab
      have fP := extend hpos pp hnp cp hB i
      have fQ := extend (by positivity) pq hnq cq fP j
      have fR := extend (by positivity) pr hnr cr fQ k
      exact extend (by positivity) ps hns cs fR l (w-2*n) (by omega) cap
  obtain ⟨T,ht,he⟩ := hpay
  exact hw.2 (pseudoperfect_of_complement hn (by rw [hsig]; exact hab) ht (by rw [hsig]; exact he))

end SevenThirteenTwentyThreeFromTwentyFive

theorem OMA.solution : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H4_R1_H1_R3_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.H1 := by
  unfold OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H4_R1_H1_R3_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.H1
  intro closes known xs ys hm hall
  obtain ⟨p31,p37,p47,p59,p69,p67,p43⟩ := known
  obtain ⟨hx,hyList,hlen⟩ := hm
  rcases xs with _ | ⟨⟨a0,u⟩, _ | ⟨⟨a1,v⟩, _ | ⟨⟨a2,y⟩, _ | ⟨⟨a3,b₀⟩, _ | ⟨x,xs⟩⟩⟩⟩⟩ <;> simp at hx
  obtain ⟨⟨-, rfl, hu⟩, ⟨-, rfl, hv⟩, ⟨-, rfl, hy⟩, ⟨-, rfl, hb₀⟩⟩ := hx
  rcases ys with _ | ⟨⟨d,h⟩, _ | ⟨⟨f,z⟩, _ | ⟨⟨p,i⟩, _ | ⟨⟨q,j⟩, _ | ⟨⟨r,k⟩, _ | ⟨⟨s,l⟩, _ | ⟨x,xs⟩⟩⟩⟩⟩⟩⟩ <;> simp at hlen
  simp only [List.foldr_cons, List.foldr_nil] at hyList
  have entire := hyList
  obtain ⟨hd25, -, pd, -, hh, rest⟩ := hyList
  have hd : 29 ≤ d := by
    by_contra! bad
    have tab : ∀ m : Fin 29, 25 ≤ m.val → ¬ m.val.Prime := by decide +kernel
    exact tab ⟨d,bad⟩ hd25 pd
  by_cases hfirst : 3 ≤ u ∧ (d = 31 ∨ d = 37 ∨ d = 47 ∨ (v = 1 ∧ (d = 59 ∨ 69 ≤ d)))
  · obtain ⟨hu3,hcases⟩ := hfirst
    rcases hcases with rfl | rfl | rfl | ⟨rfl,rfl | h69⟩
    · exact p31 [(3,u),(7,v),(13,y),(23,b₀),(31,h)] [(f,z),(p,i),(q,j),(r,k),(s,l)]
        ⟨by norm_num; omega,rest,rfl⟩ hall
    · exact p37 [(3,u),(7,v),(13,y),(23,b₀),(37,h)] [(f,z),(p,i),(q,j),(r,k),(s,l)]
        ⟨by norm_num; omega,rest,rfl⟩ hall
    · exact p47 [(3,u),(7,v),(13,y),(23,b₀),(47,h)] [(f,z),(p,i),(q,j),(r,k),(s,l)]
        ⟨by norm_num; omega,rest,rfl⟩ hall
    · exact p59 [(3,u),(7,1),(13,y),(23,b₀),(59,h)] [(f,z),(p,i),(q,j),(r,k),(s,l)]
        ⟨by norm_num; omega,rest,rfl⟩ hall
    · exact p69 [(3,u),(7,1),(13,y),(23,b₀)] [(d,h),(f,z),(p,i),(q,j),(r,k),(s,l)]
        ⟨by norm_num; omega,⟨h69,entire.2⟩,rfl⟩ hall
  have afterD := rest
  obtain ⟨hf, -, pf, -, hz, hp, -, pp, -, hi, hq, -, pq, -, hj, hr, -, pr, -, hk, hs, -, ps, -, hl, -⟩ := rest
  by_cases hpair : 3 ≤ u ∧ v = 1 ∧ (d = 67 ∨ d = 43) ∧ 75 ≤ f
  · obtain ⟨hu3,rfl,hsplit,h75⟩ := hpair
    rcases hsplit with rfl | rfl
    · exact p67 [(3,u),(7,1),(13,y),(23,b₀),(67,h)] [(f,z),(p,i),(q,j),(r,k),(s,l)]
        ⟨by norm_num; omega,⟨h75,afterD.2⟩,rfl⟩ hall
    · exact p43 [(3,u),(7,1),(13,y),(23,b₀),(43,h)] [(f,z),(p,i),(q,j),(r,k),(s,l)]
        ⟨by norm_num; omega,⟨h75,afterD.2⟩,rfl⟩ hall
  suffices h : ∀ N : ℕ, N = SevenThirteenTwentyThreeFromTwentyFive.value d f p q r s u v y b₀ h z i j k l →
      N < 10^21 → N.Weird → (∀ d ∈ N.properDivisors, d.Deficient) → False by
    exact h _ (by simp only [SevenThirteenTwentyThreeFromTwentyFive.value, List.cons_append, List.nil_append,
      List.map_cons, List.map_nil, List.prod_cons, List.prod_nil]; ring)
  rintro N rfl hN hweird hproper
  exact SevenThirteenTwentyThreeFromTwentyFive.notWeird pd pf pp pq pr ps hd hf hp hq hr hs
    hu hv hy hb₀ hfirst hpair hh hz hi hj hk hl hN hweird hproper
