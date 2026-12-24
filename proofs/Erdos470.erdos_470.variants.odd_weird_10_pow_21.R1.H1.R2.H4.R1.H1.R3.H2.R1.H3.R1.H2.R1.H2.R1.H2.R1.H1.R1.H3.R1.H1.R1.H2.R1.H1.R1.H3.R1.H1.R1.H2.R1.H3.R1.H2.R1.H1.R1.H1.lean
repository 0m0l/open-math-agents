import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H4_R1_H1_R3_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1_H3_R1_H2_R1_H1_R1
import Mathlib

/-!
# Odd weird numbers with 3² · 5² · 43 and seven larger primes

Credit: @sturdy4days. This proves a case of Wenjie Fang's Theorem 1.1
(https://arxiv.org/abs/2207.12906).
The three hypotheses cover a fourth prime above 53, or the fourth prime
53 followed by 61 or 67. The remaining fourth prime is 53, followed by
59 or by a prime at least 71.

Two distinct primes have exponent one, so the excess σ(n) − 2n is 2
modulo 4. The divisors of 225 cover every such amount below 40 except
2 and 22. The abundance bound makes the fourth prime less than 120.
A subset-sum interval for 9 · 5^u · 43^v then extends successively to
the remaining prime powers. Taking complements handles larger excesses.

For the exceptional values the finite search uses monotone size and
abundance bounds. Each proper prefix A with divisor sum B must satisfy
B < 2A and gcd(2A,B) dividing 22. Put h = 2A − B. For the final prime t,
exponent one forces the excess to equal B modulo h. Higher exponents
force t = 1 + ⌊B/h⌋ and excess B(1+t) modulo t². Lean checks every
remaining case in the kernel.

The proof adapts @sturdy4days' receipts 96450, 96521 and 96288,
including divisor-sum and complement arguments based on @tic-top's
311 case.
-/

namespace OddWeird43first53

private def mask : List ℕ → ℕ
  | [] => 1
  | d :: l => mask l ||| (mask l <<< d)

private def ordered (A : ℕ) : ℕ → List ℕ → Bool
  | _, [] => true
  | b, d :: l => Nat.blt d b && (A % d == 0) && ordered A d l

/-- Test a central interval in the exact subset-sum bitset of the small divisors. -/
private def central (l : List ℕ) (s : ℕ) : Bool :=
  let ones := 2 ^ (s - 79) - 1
  ((mask l >>> 40) &&& ones) == ones

private def spans : List ℕ → ℕ → Bool
  | [], _ => false
  | d :: l, s =>
    if d ≤ 400 then central (d :: l) s
    else Nat.ble (d + 79) (s - d) && spans l (s - d)

private def put (x : ℕ) : List ℕ → List ℕ
  | [] => [x]
  | y :: ys => if Nat.ble y x then x :: y :: ys else y :: put x ys

private def core (u v : ℕ) := 9 * 5^u * 43^v

private def candidate (u v : ℕ) : List ℕ :=
  let ds := (List.range (u+1)).flatMap fun i =>
    (List.range (v+1)).flatMap fun j => [1,3,9].map fun d => d * 5^i * 43^j
  (ds.filter (fun x => Nat.blt x (core u v))).foldr put []

private def checkCore (u v : ℕ) : Bool :=
  let a := core u v
  let l := candidate u v
  ordered a a l && Nat.ble (a + 80) (2*l.sum) && spans l l.sum

private def Reach (l : List ℕ) (t : ℕ) : Prop :=
  ∃ s ⊆ l.toFinset, ∑ d ∈ s, d = t

private def Paid (a t : ℕ) : Prop :=
  ∃ s ⊆ a.properDivisors, ∑ d ∈ s, d = t

private def Full (a : ℕ) : Prop := ∀ t, 40 ≤ t → 2 * t ≤ a → Paid a t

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
    (hl : 40 ≤ t) (hu : t + 40 ≤ l.sum) : Reach l t := by
  unfold central at h
  rw [beq_iff_eq] at h
  have hb := congrArg (fun x : ℕ => x.testBit (t - 40)) h
  simp only [Nat.testBit_and, Nat.testBit_shiftRight, Nat.testBit_two_pow_sub_one,
    show t - 40 < l.sum - 79 by omega, decide_true, Bool.and_true,
    show 40 + (t - 40) = t by omega] at hb
  exact ofMask hn t hb

/-- A new divisor joins the two intervals obtained by skipping it or taking it. -/
private lemma ofSpans {l : List ℕ} (hn : l.Nodup) (h : spans l l.sum = true)
    (t : ℕ) (hl : 40 ≤ t) (hu : t + 40 ≤ l.sum) : Reach l t := by
  induction l generalizing t with
  | nil => simp at hu
  | cons x xs ih =>
    rw [spans] at h
    split at h
    · exact ofCentral hn h hl hu
    · rw [Bool.and_eq_true, Nat.ble_eq, List.sum_cons, Nat.add_sub_cancel_left] at h
      rw [List.sum_cons] at hu
      obtain ⟨hx, hxs⟩ := List.nodup_cons.mp hn
      by_cases hz : t + 40 ≤ xs.sum
      · exact skip (ih hxs h.2 t hl hz)
      · exact addHead hx (ih hxs h.2 (t-x) (by omega) (by omega)) (by omega)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
private lemma cores : ∀ i : Fin 7, ∀ j : Fin 3, checkCore (i.val+2) (j.val+1) = true := by
  decide +kernel

private lemma coreFull {u v : ℕ} (hu : 2 ≤ u) (hu' : u ≤ 8) (hv : 1 ≤ v) (hv' : v ≤ 3) :
    Full (core u v) := by
  have hpos : 0 < core u v := by unfold core; positivity
  have h : checkCore u v = true := by
    have ht := cores ⟨u-2, by omega⟩ ⟨v-1, by omega⟩
    simpa only [Nat.sub_add_cancel hu, Nat.sub_add_cancel hv] using ht
  simp only [checkCore, Bool.and_eq_true, Nat.ble_eq] at h
  intro t hl hh
  exact pay h.1.1 (dvd_refl _) hpos (ofSpans (ofOrdered h.1.1).1 h.2 t hl (by omega))

private def small : List ℕ := [25,15,9,5,3,1]

private lemma tiny {n t : ℕ} (hd : 225 ∣ n) (hn : 0 < n)
    (h : t < 40) (hr : t % 4 = 2) (ht : t ≠ 2 ∧ t ≠ 22) : Paid n t := by
  have h1 : ordered 225 225 small = true := by decide +kernel
  have h2 : ∀ j : Fin 10, j.val ≠ 0 → j.val ≠ 5 →
      (mask small).testBit (4 * j.val + 2) = true := by decide +kernel
  have h3 : (mask small).testBit (4 * (t/4) + 2) = true :=
    h2 ⟨t/4, by omega⟩ (by simp; omega) (by simp; omega)
  rw [show 4 * (t/4) + 2 = t by omega] at h3
  exact pay h1 hd hn (ofMask (ofOrdered h1).1 t h3)

private def sigmaPE (p : ℕ) : ℕ → ℕ
  | 0 => 1
  | e + 1 => sigmaPE p e + p ^ (e + 1)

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
    (cap : 80 * (q+1) ≤ a) (base : Full a) (j : ℕ) : Full (a * q^j) := by
  induction j with
  | zero => simpa using base
  | succ j ih =>
    intro t hl ht
    have hq := hp.pos
    have hB : 0 < a * q^j := by positivity
    have he : a * q^(j+1) = q * (a * q^j) := by ring
    rw [he] at ht ⊢
    obtain ⟨x,y,hxy,hx,hx',hy⟩ : ∃ x y : ℕ, t = x + q*y ∧ 40 ≤ x ∧
        2*x ≤ a ∧ (y = 0 ∨ 40 ≤ y) := by
      by_cases h : t < 40 * (q+1)
      · exact ⟨t,0,by simp,hl,by omega,Or.inl rfl⟩
      · have hdm := Nat.div_add_mod (t-40) q
        have hm := Nat.mod_lt (t-40) hq
        refine ⟨40 + (t-40)%q, (t-40)/q, by omega, by omega, by omega, Or.inr ?_⟩
        exact (Nat.le_div_iff_mul_le hq).mpr (by omega)
    have hyl : 2*y ≤ a * q^j := by
      apply Nat.le_of_mul_le_mul_left _ hq
      rw [show q * (2*y) = 2 * (q*y) by ring]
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

private lemma sigma_bound {p b : ℕ} (h : b+1 ≤ p) (e : ℕ) :
    b * sigmaPE p e ≤ (b+1)*p^e := by
  induction e with
  | zero => simp [sigmaPE]
  | succ e ih =>
    have h' : b * sigmaPE p e ≤ p^(e+1) :=
      ih.trans (by rw [pow_succ']; exact Nat.mul_le_mul_right _ h)
    rw [sigmaPE, Nat.mul_add, Nat.add_mul, one_mul]
    omega

private def value (m f g a p q r u v w x y z i j k : ℕ) :=
  9*5^u*43^v*m^w*f^x*g^y*a^z*p^i*q^j*r^k

private def total (m f g a p q r u v w x y z i j k : ℕ) :=
  13*sigmaPE 5 u*sigmaPE 43 v*sigmaPE m w*sigmaPE f x*sigmaPE g y*sigmaPE a z*sigmaPE p i*sigmaPE q j*sigmaPE r k

private def prefixN (m f g a p q u v w x y z i j : ℕ) :=
  9*5^u*43^v*m^w*f^x*g^y*a^z*p^i*q^j

private def prefixW (m f g a p q u v w x y z i j : ℕ) :=
  13*sigmaPE 5 u*sigmaPE 43 v*sigmaPE m w*sigmaPE f x*sigmaPE g y*sigmaPE a z*sigmaPE p i*sigmaPE q j

/-- Stop once a monotone size or abundance bound rules out every remaining choice. -/
private def walk (cut test : ℕ → Bool) : List ℕ → Bool
  | [] => true
  | p :: l => cut p || (test p && walk cut test l)

private def finish (r n w : ℕ) : Bool :=
  let h := 2*n-w
  Nat.ble w (h*(r+1)) ||
    ((w%h != 2 && w%h != 22) &&
      ((w*(2+w/h))%((1+w/h)^2) != 2 && (w*(2+w/h))%((1+w/h)^2) != 22))

private def eligible (x : ℕ) : Bool :=
  Nat.ble 53 x && x%2 != 0 && x%3 != 0 && x%5 != 0 && x%7 != 0 && x%11 != 0 && x%13 != 0

private def choices (lim : ℕ) : List ℕ := (List.range lim).filter eligible

private def indices : List ℕ := [1,2,3]

private def cutAt (n w m x : ℕ) : Bool :=
  Nat.ble (10^21) (n*x^(m+2)) ||
    (Nat.blt 1 x && Nat.ble (w*x^(m+2)) (2*n*(x-1)^(m+2)))

private def enter (next : ℕ → ℕ → ℕ → Bool) (x n w : ℕ) : Bool :=
  Nat.ble (2*n) w || 22 % Nat.gcd (2*n) w != 0 || next x n w

/-- The cutoff at lim itself certifies that the list covers all feasible primes. -/
private def grow (m lim : ℕ) (next : ℕ → ℕ → ℕ → Bool) (last n w : ℕ) : Bool :=
  cutAt n w m lim &&
    walk (cutAt n w m) (fun x => Nat.ble (x+1) (last+2) ||
      walk (fun e => Nat.ble (10^21) (n*x^e*x^(m+1)))
        (fun e => enter next x (n*x^e) (w*sigmaPE x e)) indices)
    (choices lim)

private def stageQ := grow 0 260 finish

private def stageP := grow 1 210 stageQ

private def stageA := grow 2 160 stageP

private def stageG := grow 3 140 stageA

private def afterSecond (p n w : ℕ) : Bool :=
  (p == 61 || p == 67) || stageG p n w

private def stageF := grow 4 120 afterSecond

private def afterFirst (p n w : ℕ) : Bool :=
  p != 53 || stageF p n w

private def stageM (u v : ℕ) := enter (grow 5 100 afterFirst) 51
  (9*5^u*43^v) (13*sigmaPE 5 u*sigmaPE 43 v)

private def casesOK : Bool :=
  [2,3,4,5,6,7,8].all fun u => indices.all (stageM u)

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 50000 in
private lemma cert : casesOK = true := by decide +kernel

private lemma stageOK {u v : ℕ} (hu : 2 ≤ u) (hu' : u ≤ 8) (hv : 1 ≤ v) (hv' : v ≤ 3) :
    stageM u v = true := by
  have h := cert
  simp only [casesOK, List.all_eq_true] at h
  exact h u (by simp; omega) v (by simp [indices]; omega)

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

private def Needed (n w : ℕ) : Prop := w < 2*n ∧ Nat.gcd (2*n) w ∣ 22

private lemma neededDown {n w p e : ℕ} (h : Needed (n*p^e) (w*sigmaPE p e)) : Needed n w := by
  have g1 : Nat.gcd (2*n) w ∣ 2*(n*p^e) := by
    rw [← Nat.mul_assoc]
    exact dvd_mul_of_dvd_left (Nat.gcd_dvd_left _ _) _
  have g2 : Nat.gcd (2*n) w ∣ w*sigmaPE p e :=
    dvd_mul_of_dvd_left (Nat.gcd_dvd_right _ _) _
  refine ⟨?_, dvd_trans (Nat.dvd_gcd g1 g2) h.2⟩
  have hg : p^e ≤ sigmaPE p e := by
    cases e with
    | zero => simp [sigmaPE]
    | succ e => rw [sigmaPE]; omega
  by_contra! hh
  have hx := Nat.mul_le_mul hh hg
  rw [Nat.mul_assoc] at hx
  exact (not_le_of_gt h.1) hx

private lemma enterOK {next : ℕ → ℕ → ℕ → Bool} {x n w : ℕ}
    (need : Needed n w) (h : enter next x n w = true) : next x n w = true := by
  simp only [enter, Bool.or_eq_true, Nat.ble_eq, bne_iff_ne] at h
  exact h.resolve_left (not_or.mpr ⟨not_le_of_gt need.1, not_not.mpr (Nat.mod_eq_zero_of_dvd need.2)⟩)

private lemma choice {p lim : ℕ} (pp : p.Prime) (hp : 53 ≤ p) (hl : p < lim) :
    p ∈ choices lim := by
  have rem (d : ℕ) (h1 : 1 < d) (h2 : d < 53) : p % d ≠ 0 := by
    intro he
    rcases (Nat.dvd_prime pp).mp (Nat.dvd_of_mod_eq_zero he) with h | h <;> omega
  refine List.mem_filter.mpr ⟨List.mem_range.mpr hl, ?_⟩
  simp only [eligible, Bool.and_eq_true, Nat.ble_eq, bne_iff_ne]
  exact ⟨⟨⟨⟨⟨⟨hp,rem 2 (by decide) (by decide)⟩,rem 3 (by decide) (by decide)⟩,
    rem 5 (by decide) (by decide)⟩,rem 7 (by decide) (by decide)⟩,
    rem 11 (by decide) (by decide)⟩,rem 13 (by decide) (by decide)⟩

private lemma growOK {m lim last n w p e : ℕ} {next : ℕ → ℕ → ℕ → Bool}
    (pp : p.Prime) (hp : last+2 ≤ p) (hp' : 53 ≤ p)
    (he : 1 ≤ e) (he' : e ≤ 3)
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
  obtain ⟨hlim,hw⟩ := Bool.and_eq_true_iff.mp h
  have low : p < lim := by
    by_contra! hn
    have hh := allow lim hn
    rw [hh] at hlim
    contradiction
  have ord : (choices lim).Pairwise (· ≤ ·) := List.Pairwise.filter _ List.pairwise_le_range
  have top := walkOK ord (choice pp hp' low) allow hw
  rw [show Nat.ble (p+1) (last+2) = false from bleFalse.mpr (by omega),
    Bool.false_or] at top
  have im : e ∈ indices := by simp [indices]; omega
  have step := walkOK (by decide +kernel : indices.Pairwise (· ≤ ·)) im
    (cut := fun d => Nat.ble (10^21) (n*p^d*p^(m+1)))
    (fun d hd => bleFalse.mpr <| lt_of_le_of_lt
      (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right pp.pos hd))) bound) top
  exact enterOK need step

private lemma estimateT {n w t m x : ℕ} (hx : 1 < x)
    (ht : x ≤ t)
    (hab : 2*(n*t^m) < w*sigmaPE t m) :
    2*n*(x-1)^1 < w*x^1 := by
  have hx' : 0 < x-1 := by omega
  have bound := (sigma_bound (b := x-1) (p := t) (by omega) m)
  rw [show x-1+1 = x by omega] at bound
  have h := Nat.mul_lt_mul_of_pos_left hab (by positivity : 0 < (x-1)^1)
  apply Nat.lt_of_mul_lt_mul_right (a := t^m)
  have step := Nat.mul_le_mul_left w bound
  calc
    _ < (x-1)^1 * (w*sigmaPE t m) := by convert h using 1; ring
    _ ≤ _ := by convert step using 1 <;> ring

/-- Peel a prime power off a ratio bound for a shorter suffix. -/
private lemma tighten {n w p e b j : ℕ} (hb : 1 < b) (hp : b ≤ p)
    (h : 2*(n*p^e)*(b-1)^j < (w*sigmaPE p e)*b^j) :
    2*n*(b-1)^(j+1) < w*b^(j+1) := by
  have hw := sigma_bound (b := b-1) (p := p) (by omega) e
  rw [show b-1+1=b by omega] at hw
  apply Nat.lt_of_mul_lt_mul_right (a := p^e)
  calc
    _ = (b-1) * (2*(n*p^e)*(b-1)^j) := by ring
    _ < (b-1) * ((w*sigmaPE p e)*b^j) :=
      Nat.mul_lt_mul_of_pos_left h (by omega)
    _ = w*b^j * ((b-1)*sigmaPE p e) := by ring
    _ ≤ w*b^j * (b*p^e) := Nat.mul_le_mul_left _ hw
    _ = _ := by ring

private lemma sigmaPE_pos (s e : ℕ) : 1 ≤ sigmaPE s e := by
  induction e with
  | zero => exact le_refl _
  | succ e ih => rw [sigmaPE]; omega

private lemma twoDigits (s e : ℕ) :
    sigmaPE s (e+2) = 1+s+s^2*sigmaPE s e := by
  induction e with
  | zero => simp [sigmaPE]
  | succ e ih =>
    rw [sigmaPE, ih, sigmaPE]
    ring

/-- An excess below the coefficient w forces the last prime into a single
division interval, provided its exponent is at least two. -/
private lemma lastSquare {a w s e t h : ℕ} (hs : 29 ≤ s)
    (hw : 22 < w) (hh : h+w = 2*a) (ht : t ≤ 22)
    (he : w*sigmaPE s (e+2) = 2*(a*s^(e+2))+t)
    (upper : h*s < 2*a) :
    (w*(2+w/h)) % ((1+w/h)^2) = t := by
  have lo : w < h*s := by
    by_contra! hle
    have low : 1 + s^(e+1) + s^(e+2) ≤ sigmaPE s (e+2) := by
      rw [sigmaPE, sigmaPE]
      exact Nat.add_le_add_right (Nat.add_le_add_right (sigmaPE_pos s e) _) _
    have bad : w+2*(a*s^(e+2)) ≤ w*sigmaPE s (e+2) := calc
      _ = w + (h+w)*s^(e+2) := by rw [hh]; ring
      _ = w + h*s*s^(e+1) + w*s^(e+2) := by ring
      _ ≤ w + w*s^(e+1) + w*s^(e+2) :=
        Nat.add_le_add_right (Nat.add_le_add_left (Nat.mul_le_mul_right _ hle) _) _
      _ = w*(1+s^(e+1)+s^(e+2)) := by ring
      _ ≤ _ := Nat.mul_le_mul_left w low
    omega
  have div : w / h = s-1 := by
    apply Nat.div_eq_of_lt_le
    · rw [Nat.mul_comm, Nat.mul_sub, Nat.mul_one]; omega
    · rw [show s-1+1=s by omega, Nat.mul_comm]; exact lo
  have eq : w*(1+s) + s^2*(w*sigmaPE s e) = t + s^2*(2*a*s^e) := by
    rw [twoDigits] at he
    calc
      _ = w*(1+s+s^2*sigmaPE s e) := by ring
      _ = _ := by rw [he]; ring
  have congr := congrArg (fun z => z % (s^2)) eq
  have high : t < s^2 := lt_of_lt_of_le (by omega : t < 29^2)
    (Nat.pow_le_pow_left hs 2)
  simp only [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt high] at congr
  rw [div, show 2+(s-1)=1+s by omega, show 1+(s-1)=s by omega]
  exact congr

private lemma lastStage {a w r s l : ℕ}
    (hr : 29 ≤ r) (hs : r+2 ≤ s) (hl : 1 ≤ l)
    (cap : 80*(s+1) ≤ a) (hw : w < 2*a) (hab : 2*(a*s^l) < w*sigmaPE s l)
    (test : Needed a w → finish r a w = true) :
    ∀ d, d = 2 ∨ d = 22 → w*sigmaPE s l - 2*(a*s^l) ≠ d := by
  intro d hd bad
  have he : w*sigmaPE s l = 2*(a*s^l)+d := by omega
  let h := 2*a-w
  have hh : h+w = 2*a := by unfold h; omega
  have hi := estimateT (x := s) (by omega) (le_refl s) hab
  rw [pow_one, pow_one, Nat.mul_sub, Nat.mul_one] at hi
  have upper : h*s < 2*a := by unfold h; rw [Nat.sub_mul]; omega
  have hs' : h*(r+1) < w := by
    have ht := Nat.mul_le_mul_left h (show r+1+1 ≤ s by omega)
    rw [Nat.mul_add, Nat.mul_one] at ht
    omega
  have hnd : Nat.gcd (2*a) w ∣ 22 := by
    apply dvd_trans _ (show d ∣ 22 by rcases hd with rfl | rfl <;> decide)
    rw [← bad]
    apply Nat.dvd_sub
    · exact dvd_mul_of_dvd_left (Nat.gcd_dvd_right _ _) _
    · rw [← Nat.mul_assoc]
      exact dvd_mul_of_dvd_left (Nat.gcd_dvd_left _ _) _
  have info := test ⟨hw,hnd⟩
  simp only [finish, Bool.or_eq_true, Bool.and_eq_true, bne_iff_ne, Nat.ble_eq] at info
  obtain ⟨one,many⟩ := info.resolve_left (not_le_of_gt hs')
  have hw' : 22 < w := by
    have hx := estimateT (x := 2) (by decide) (by omega) hab
    norm_num at hx
    omega
  rcases l with _ | _ | e
  · omega
  · have e1 : w = h*s+d := by
      simp [sigmaPE, Nat.mul_add] at he
      rw [show 2*(a*s) = 2*a*s by ring] at he
      unfold h
      rw [Nat.sub_mul]
      omega
    have high : d < h := by
      by_contra! hx
      have h1 := Nat.mul_le_mul_right s (hx.trans (show d ≤ 22 by omega))
      omega
    have one' : w%h ≠ d := by
      rcases hd with rfl | rfl
      · exact one.1
      · exact one.2
    apply one'
    nth_rw 1 [e1]
    rw [Nat.mul_add_mod_self_left, Nat.mod_eq_of_lt high]
  · have many' : (w*(2+w/h))%((1+w/h)^2) ≠ d := by
      rcases hd with rfl | rfl
      · exact many.1
      · exact many.2
    exact many' (lastSquare (a := a) (h := h) (s := s) (by omega) hw' hh (by omega) he upper)

private lemma lowDef {n a : ℕ} (ha : 0 < a) (hd : a ∣ n) (hlt : a < n)
    (proper : ∀ d ∈ n.properDivisors, d.Deficient) :
    ∑ d ∈ a.divisors, d < 2*a := by
  have h : ∑ d ∈ a.properDivisors, d < a :=
    proper a (Nat.mem_properDivisors.mpr ⟨hd,hlt⟩)
  rw [← Nat.insert_self_properDivisors ha.ne', Finset.sum_insert Nat.self_notMem_properDivisors]
  omega

private lemma upper {m f g a p q r u v w x y z i j k : ℕ}
    (hm : 53 ≤ m) (hf : m+2 ≤ f) (hg : f+2 ≤ g) (ha : g+2 ≤ a)
    (hp : a+2 ≤ p) (hq : p+2 ≤ q) (hr : q+2 ≤ r)
    (hu : 2 ≤ u) (hv : 1 ≤ v) (hw : 1 ≤ w) (hx : 1 ≤ x) (hy : 1 ≤ y)
    (hz : 1 ≤ z) (hi : 1 ≤ i) (hj : 1 ≤ j) (hk : 1 ≤ k)
    (bound : value m f g a p q r u v w x y z i j k < 10^21) :
    u ≤ 8 ∧ v ≤ 3 ∧ w ≤ 3 ∧ x ≤ 3 ∧ y ≤ 3 ∧ z ≤ 3 ∧ i ≤ 3 ∧ j ≤ 3 ∧
    (w=1 ∨ x=1 ∨ y=1) ∧ (i=1 ∨ j=1 ∨ k=1) := by
  have low {a₁ b₁ c₁ d₁ e₁ f₁ g₁ h₁ i₁ : ℕ} (a' : a₁ ≤ u) (b' : b₁ ≤ v)
      (c' : c₁ ≤ w) (d' : d₁ ≤ x) (e' : e₁ ≤ y) (f' : f₁ ≤ z)
      (g' : g₁ ≤ i) (h' : h₁ ≤ j) (i' : i₁ ≤ k) :
      9*5^a₁*43^b₁*53^c₁*55^d₁*57^e₁*59^f₁*61^g₁*63^h₁*65^i₁ < 10^21 := by
    have pow {l t o b : ℕ} (ho : b ≤ o) (he : l ≤ t) (hp : 0 < o) : b^l ≤ o^t :=
      (Nat.pow_le_pow_left ho _).trans (Nat.pow_le_pow_right hp he)
    have h0 : 9*5^a₁*43^b₁ ≤ 9*5^u*43^v :=
      Nat.mul_le_mul (Nat.mul_le_mul_left 9 (Nat.pow_le_pow_right (by decide : 0 < 5) a'))
        (Nat.pow_le_pow_right (by decide) b')
    exact lt_of_le_of_lt (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
      (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul h0 (pow hm c' (by omega)))
        (pow (by omega) d' (by omega))) (pow (by omega) e' (by omega)))
        (pow (by omega) f' (by omega))) (pow (by omega) g' (by omega)))
        (pow (by omega) h' (by omega))) (pow (by omega) i' (by omega))) bound
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · by_contra! h
    exact (not_le_of_gt (low h hv hw hx hy hz hi hj hk)) (by decide)
  · by_contra! h
    exact (not_le_of_gt (low hu h hw hx hy hz hi hj hk)) (by decide)
  · by_contra! h
    exact (not_le_of_gt (low hu hv h hx hy hz hi hj hk)) (by decide)
  · by_contra! h
    exact (not_le_of_gt (low hu hv hw h hy hz hi hj hk)) (by decide)
  · by_contra! h
    exact (not_le_of_gt (low hu hv hw hx h hz hi hj hk)) (by decide)
  · by_contra! h
    exact (not_le_of_gt (low hu hv hw hx hy h hi hj hk)) (by decide)
  · by_contra! h
    exact (not_le_of_gt (low hu hv hw hx hy hz h hj hk)) (by decide)
  · by_contra! h
    exact (not_le_of_gt (low hu hv hw hx hy hz hi h hk)) (by decide)
  · by_contra! h
    exact (not_le_of_gt (low hu hv (show 2 ≤ w by omega) (show 2 ≤ x by omega) (show 2 ≤ y by omega) hz hi hj hk)) (by decide)
  · by_contra! h
    exact (not_le_of_gt (low hu hv hw hx hy hz (show 2 ≤ i by omega) (show 2 ≤ j by omega) (show 2 ≤ k by omega))) (by decide)

set_option maxHeartbeats 600000 in
private lemma checked {m f g a p q r u v w x y z i j k : ℕ}
    (pm : m.Prime) (pf : f.Prime) (pg : g.Prime) (pa : a.Prime) (pp : p.Prime) (pq : q.Prime)
    (hfirst : m = 53) (hsecond : f ≠ 61 ∧ f ≠ 67)
    (hm : 53 ≤ m) (hf : m+2 ≤ f) (hg : f+2 ≤ g) (ha : g+2 ≤ a)
    (hp : a+2 ≤ p) (hq : p+2 ≤ q) (hr : q+2 ≤ r)
    (hu : 2 ≤ u) (hv : 1 ≤ v) (hw : 1 ≤ w) (hx : 1 ≤ x) (hy : 1 ≤ y)
    (hz : 1 ≤ z) (hi : 1 ≤ i) (hj : 1 ≤ j) (hk : 1 ≤ k)
    (bound : value m f g a p q r u v w x y z i j k < 10^21)
    (hab : 2 * value m f g a p q r u v w x y z i j k < total m f g a p q r u v w x y z i j k)
    (need : Needed (prefixN m f g a p q u v w x y z i j) (prefixW m f g a p q u v w x y z i j)) :
    finish q (prefixN m f g a p q u v w x y z i j) (prefixW m f g a p q u v w x y z i j) = true := by
  obtain ⟨umax, vmax, wmax, xmax, ymax, zmax, imax, jmax, _, _⟩ :=
    upper hm hf hg ha hp hq hr hu hv hw hx hy hz hi hj hk bound
  have lf := grows (by omega : 0 < f) hx
  have lg := grows (by omega : 0 < g) hy
  have la := grows (by omega : 0 < a) hz
  have lp := grows (by omega : 0 < p) hi
  have lq := grows (by omega : 0 < q) hj
  have lr := grows (by omega : 0 < r) hk
  let A := 9*5^u*43^v
  let B := 13*sigmaPE 5 u*sigmaPE 43 v
  have dP : Needed (A*m^w*f^x*g^y*a^z*p^i) (B*sigmaPE m w*sigmaPE f x*sigmaPE g y*sigmaPE a z*sigmaPE p i) :=
    neededDown (p := q) (e := j) need
  have dA := neededDown dP
  have dG := neededDown dA
  have dF := neededDown dG
  have dM := neededDown dF
  have dB := neededDown dM
  have cB := enterOK (x := 51) (next := grow 5 100 afterFirst) dB (stageOK hu umax hv vmax)
  have bM : A*m^w*m^(5+1) < 10^21 := calc
    _ = A*m^w*m*m*m*m*m*m := by ring
    _ ≤ A*m^w*f^x*g^y*a^z*p^i*q^j*r^k := (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left _ (by omega))
      (by omega))
      (by omega))
      (by omega))
      (by omega))
      (by omega))
    _ < _ := bound
  have cM := growOK (m := 5) (lim := 100) (next := afterFirst) pm hm (by omega) hw wmax bM dM
    (fun b h1 hx => tighten h1 hx (tighten h1 (by omega) (tighten h1 (by omega) (tighten h1 (by omega) (tighten h1 (by omega) (tighten h1 (by omega) (estimateT h1 (by omega) hab))))))) cB
  simp only [afterFirst, Bool.or_eq_true, bne_iff_ne] at cM
  have cM' := cM.resolve_left (not_not.mpr hfirst)
  have bF : A*m^w*f^x*f^(4+1) < 10^21 := calc
    _ = A*m^w*f^x*f*f*f*f*f := by ring
    _ ≤ A*m^w*f^x*g^y*a^z*p^i*q^j*r^k := (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left _ (by omega))
      (by omega))
      (by omega))
      (by omega))
      (by omega))
    _ < _ := bound
  have cF := growOK (m := 4) (lim := 120) (next := afterSecond) pf hf (by omega) hx xmax bF dF
    (fun b h1 hx => tighten h1 hx (tighten h1 (by omega) (tighten h1 (by omega) (tighten h1 (by omega) (tighten h1 (by omega) (estimateT h1 (by omega) hab)))))) cM'
  simp only [afterSecond, Bool.or_eq_true, beq_iff_eq] at cF
  have cF' := cF.resolve_left (not_or.mpr hsecond)
  have bG : A*m^w*f^x*g^y*g^(3+1) < 10^21 := calc
    _ = A*m^w*f^x*g^y*g*g*g*g := by ring
    _ ≤ A*m^w*f^x*g^y*a^z*p^i*q^j*r^k := (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left _ (by omega))
      (by omega))
      (by omega))
      (by omega))
    _ < _ := bound
  have cG := growOK (m := 3) (lim := 140) (next := stageA) pg hg (by omega) hy ymax bG dG
    (fun b h1 hx => tighten h1 hx (tighten h1 (by omega) (tighten h1 (by omega) (tighten h1 (by omega) (estimateT h1 (by omega) hab))))) cF'
  have bA : A*m^w*f^x*g^y*a^z*a^(2+1) < 10^21 := calc
    _ = A*m^w*f^x*g^y*a^z*a*a*a := by ring
    _ ≤ A*m^w*f^x*g^y*a^z*p^i*q^j*r^k := (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left _ (by omega))
      (by omega))
      (by omega))
    _ < _ := bound
  have cA := growOK (m := 2) (lim := 160) (next := stageP) pa ha (by omega) hz zmax bA dA
    (fun b h1 hx => tighten h1 hx (tighten h1 (by omega) (tighten h1 (by omega) (estimateT h1 (by omega) hab)))) cG
  have bP : A*m^w*f^x*g^y*a^z*p^i*p^(1+1) < 10^21 := calc
    _ = A*m^w*f^x*g^y*a^z*p^i*p*p := by ring
    _ ≤ A*m^w*f^x*g^y*a^z*p^i*q^j*r^k := (Nat.mul_le_mul (Nat.mul_le_mul_left _ (by omega))
      (by omega))
    _ < _ := bound
  have cP := growOK (m := 1) (lim := 210) (next := stageQ) pp hp (by omega) hi imax bP dP
    (fun b h1 hx => tighten h1 hx (tighten h1 (by omega) (estimateT h1 (by omega) hab))) cA
  have bQ : A*m^w*f^x*g^y*a^z*p^i*q^j*q^(0+1) < 10^21 := calc
    _ = A*m^w*f^x*g^y*a^z*p^i*q^j*q := by ring
    _ ≤ A*m^w*f^x*g^y*a^z*p^i*q^j*r^k := (Nat.mul_le_mul_left _ (by omega))
    _ < _ := bound
  have cQ := growOK (m := 0) (lim := 260) (next := finish) pq hq (by omega) hj jmax bQ need
    (fun b h1 hx => tighten h1 hx (estimateT h1 (by omega) hab)) cP
  exact cQ

set_option maxHeartbeats 600000 in
private lemma caps {m f g a p q r u v w x y z i j k : ℕ}
    (hm : 53 ≤ m) (hf : m+2 ≤ f) (hg : f+2 ≤ g) (ha : g+2 ≤ a)
    (hp : a+2 ≤ p) (hq : p+2 ≤ q) (hr : q+2 ≤ r)
    (hu : 2 ≤ u) (hv : 1 ≤ v) (hw : 1 ≤ w) (hx : 1 ≤ x) (hy : 1 ≤ y)
    (hz : 1 ≤ z) (hi : 1 ≤ i) (hj : 1 ≤ j) (hk : 1 ≤ k)
    (bound : value m f g a p q r u v w x y z i j k < 10^21)
    (hab : 2*value m f g a p q r u v w x y z i j k < total m f g a p q r u v w x y z i j k) :
    80*(m+1) ≤ 9*5^u*43^v ∧
    80*(f+1) ≤ 9*5^u*43^v*m^w ∧
    80*(g+1) ≤ 9*5^u*43^v*m^w*f^x ∧
    80*(a+1) ≤ 9*5^u*43^v*m^w*f^x*g^y ∧
    80*(p+1) ≤ 9*5^u*43^v*m^w*f^x*g^y*a^z ∧
    80*(q+1) ≤ 9*5^u*43^v*m^w*f^x*g^y*a^z*p^i ∧
    80*(r+1) ≤ 9*5^u*43^v*m^w*f^x*g^y*a^z*p^i*q^j := by
  have hm120 : m < 120 := by
    by_contra! hx
    have h1 : 1 < (120 : ℕ) := by decide
    have h : 2*(9*5^u*43^v)*(120-1)^7 < (13*sigmaPE 5 u*sigmaPE 43 v)*120^7 :=
      tighten h1 hx (tighten h1 (by omega) (tighten h1 (by omega) (tighten h1 (by omega) (tighten h1 (by omega) (tighten h1 (by omega) (estimateT h1 (by omega) hab))))))
    have a : 9*4*42*(13*sigmaPE 5 u*sigmaPE 43 v) ≤ 13*5*43*(9*5^u*43^v) := by
      have b := Nat.mul_le_mul (Nat.mul_le_mul_left (9*13)
        (sigma_bound (p := 5) (b := 4) (by decide) u))
        (sigma_bound (p := 43) (b := 42) (by decide) v)
      convert b using 1 <;> ring
    norm_num at h
    omega
  have b0 : 225*43 ≤ 9*5^u*43^v :=
    Nat.mul_le_mul (Nat.mul_le_mul_left 9 (Nat.pow_le_pow_right (by decide : 0 < 5) hu))
      (grows (by decide) hv)
  have lm := grows (by omega : 0 < m) hw
  have b1 : 512775 ≤ 9*5^u*43^v*m^w := Nat.mul_le_mul b0 (show 53 ≤ m^w by omega)
  have lf := grows (by omega : 0 < f) hx
  have b2 : 28202625 ≤ 9*5^u*43^v*m^w*f^x := Nat.mul_le_mul b1 (show 55 ≤ f^x by omega)
  have lg := grows (by omega : 0 < g) hy
  have b3 : 1607549625 ≤ 9*5^u*43^v*m^w*f^x*g^y := Nat.mul_le_mul b2 (show 57 ≤ g^y by omega)
  have la := grows (by omega : 0 < a) hz
  have b4 : 94845427875 ≤ 9*5^u*43^v*m^w*f^x*g^y*a^z := Nat.mul_le_mul b3 (show 59 ≤ a^z by omega)
  have lp := grows (by omega : 0 < p) hi
  have b5 : 5785571100375 ≤ 9*5^u*43^v*m^w*f^x*g^y*a^z*p^i := Nat.mul_le_mul b4 (show 61 ≤ p^i by omega)
  have lq := grows (by omega : 0 < q) hj
  have b6 : 364490979323625 ≤ 9*5^u*43^v*m^w*f^x*g^y*a^z*p^i*q^j := Nat.mul_le_mul b5 (show 63 ≤ q^j by omega)
  have lr := grows (by omega : 0 < r) hk
  refine ⟨by omega,?_,?_,?_,?_,?_,?_⟩
  · by_contra! h
    have hi : 512775*1000*1000*1000*1000*1000*1000 ≤ value m f g a p q r u v w x y z i j k :=
      (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul b1 (by omega)) (by omega)) (by omega)) (by omega)) (by omega)) (by omega))
    exact (not_le_of_gt (lt_of_le_of_lt hi bound)) (by decide)
  · by_contra! h
    have hi : 28202625*1000*1000*1000*1000*1000 ≤ value m f g a p q r u v w x y z i j k :=
      (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul b2 (by omega)) (by omega)) (by omega)) (by omega)) (by omega))
    exact (not_le_of_gt (lt_of_le_of_lt hi bound)) (by decide)
  · by_contra! h
    have hi : 1607549625*10000*10000*10000*10000 ≤ value m f g a p q r u v w x y z i j k :=
      (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul b3 (by omega)) (by omega)) (by omega)) (by omega))
    exact (not_le_of_gt (lt_of_le_of_lt hi bound)) (by decide)
  · by_contra! h
    have hi : 94845427875*100000*100000*100000 ≤ value m f g a p q r u v w x y z i j k :=
      (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul b4 (by omega)) (by omega)) (by omega))
    exact (not_le_of_gt (lt_of_le_of_lt hi bound)) (by decide)
  · by_contra! h
    have hi : 5785571100375*1000000*1000000 ≤ value m f g a p q r u v w x y z i j k :=
      (Nat.mul_le_mul (Nat.mul_le_mul b5 (by omega)) (by omega))
    exact (not_le_of_gt (lt_of_le_of_lt hi bound)) (by decide)
  · by_contra! h
    have hi : 364490979323625*10000000 ≤ value m f g a p q r u v w x y z i j k :=
      (Nat.mul_le_mul b6 (by omega))
    exact (not_le_of_gt (lt_of_le_of_lt hi bound)) (by decide)

private lemma excess {m f g a p q r : ℕ} (hm : 53 ≤ m) (hf : m+2 ≤ f)
    (hg : f+2 ≤ g) (ha : g+2 ≤ a) (hp : a+2 ≤ p)
    (hq : p+2 ≤ q) (hr : q+2 ≤ r) (u v w x y z i j k : ℕ) :
    2 * (total m f g a p q r u v w x y z i j k - 2 * value m f g a p q r u v w x y z i j k) ≤
      value m f g a p q r u v w x y z i j k := by
  have hb {m : ℕ} (h : 41 ≤ m) := sigma_bound (b := 40) h
  have hm := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
    (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
      (Nat.mul_le_mul_left (9 * 13) (sigma_bound (p := 5) (b := 4) (by decide) u))
      (hb (m := 43) (by decide) v)) (hb (m := m) (by omega) w))
      (hb (m := f) (by omega) x)) (hb (m := g) (by omega) y))
      (hb (m := a) (by omega) z)) (hb (m := p) (by omega) i))
      (hb (m := q) (by omega) j)) (hb (m := r) (by omega) k)
  have he : 9 * 4 * 40^8 * total m f g a p q r u v w x y z i j k ≤
      13 * 5 * 41^8 * value m f g a p q r u v w x y z i j k := by
    unfold total value
    convert hm using 1 <;> ring
  norm_num at he
  omega

/-- Two different primes with exponent one supply two factors of 2. -/
private lemma totalDiv {m f g a p q r u v w x y z i j k : ℕ}
    (om : Odd m) (of' : Odd f) (og : Odd g) (op : Odd p) (oq : Odd q) (orr : Odd r)
    (h : w = 1 ∨ x = 1 ∨ y = 1) (tailOne : i = 1 ∨ j = 1 ∨ k = 1) :
    4 ∣ total m f g a p q r u v w x y z i j k := by
  have hodd {t : ℕ} (ht : Odd t) : 2 ∣ sigmaPE t 1 := by
    rw [Nat.odd_iff] at ht
    change 2 ∣ 1 + t^1
    rw [pow_one]
    omega
  have hd : 2 ∣ sigmaPE m w * sigmaPE f x * sigmaPE g y := by
    rcases h with rfl | rfl | rfl
    · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (hodd om) _) _
    · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (hodd of') _) _
    · exact dvd_mul_of_dvd_right (hodd og) _
  have hd' : 2 ∣ sigmaPE p i * sigmaPE q j * sigmaPE r k := by
    rcases tailOne with rfl | rfl | rfl
    · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (hodd op) _) _
    · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (hodd oq) _) _
    · exact dvd_mul_of_dvd_right (hodd orr) _
  rw [show total m f g a p q r u v w x y z i j k =
      (13 * sigmaPE 5 u * sigmaPE 43 v * sigmaPE a z) *
      ((sigmaPE m w * sigmaPE f x * sigmaPE g y) *
      (sigmaPE p i * sigmaPE q j * sigmaPE r k)) by unfold total; ac_rfl]
  exact dvd_mul_of_dvd_right (Nat.mul_dvd_mul hd hd') _

private lemma divStart {m f g a p q r u v w x y z i j k : ℕ} (hu : 2 ≤ u) :
    225 ∣ value m f g a p q r u v w x y z i j k := by
  have hd : 225 ∣ 9 * 5^u := Nat.mul_dvd_mul_left 9 (pow_dvd_pow 5 hu)
  exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
    (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
      hd _) _) _) _) _) _) _) _

set_option maxHeartbeats 600000 in
theorem notWeird {m f g a p q r u v w x y z i j k : ℕ}
    (pw : m.Prime) (px : f.Prime) (py : g.Prime) (pa : a.Prime)
    (pp : p.Prime) (pq : q.Prime) (pr : r.Prime)
    (om : Odd m) (of' : Odd f) (og : Odd g) (oa : Odd a) (op : Odd p) (oq : Odd q) (orr : Odd r)
    (hfirst : m = 53) (hsecond : f ≠ 61 ∧ f ≠ 67)
    (hm : 53 ≤ m) (hf : m+2 ≤ f) (hg : f+2 ≤ g) (ha : g+2 ≤ a)
    (hp : a+2 ≤ p) (hq : p+2 ≤ q) (hr : q+2 ≤ r)
    (hu : 2 ≤ u) (hv : 1 ≤ v) (hw : 1 ≤ w) (hx : 1 ≤ x) (hy : 1 ≤ y)
    (hz : 1 ≤ z) (hi : 1 ≤ i) (hj : 1 ≤ j) (hk : 1 ≤ k)
    (bound : value m f g a p q r u v w x y z i j k < 10^21)
    (weird : (value m f g a p q r u v w x y z i j k).Weird)
    (proper : ∀ d ∈ (value m f g a p q r u v w x y z i j k).properDivisors, d.Deficient) : False := by
  have pu : Nat.Prime 5 := by decide
  have pv : Nat.Prime 43 := by decide
  have hnv : ¬ 43 ∣ 9 * 5^u :=
    ndvd_mul2 pv (by decide) (ndvd_pow pv pu (by decide))
  have hnw : ¬ m ∣ 9 * 5^u * 43^v :=
    ndvd_mul2 pw (ndvd_mul2 pw (by
      intro h
      have := Nat.le_of_dvd (by decide : 0 < 9) h
      omega) (ndvd_pow pw pu (by omega))) (ndvd_pow pw pv (by omega))
  have hnx : ¬ f ∣ 9 * 5^u * 43^v * m^w :=
    ndvd_mul2 px (ndvd_mul2 px (ndvd_mul2 px (by
      intro h
      have := Nat.le_of_dvd (by decide : 0 < 9) h
      omega) (ndvd_pow px pu (by omega))) (ndvd_pow px pv (by omega))) (ndvd_pow px pw (by omega))
  have hbase {b : ℕ} (pb : b.Prime) (hb : f+2 ≤ b) : ¬ b ∣ 9 * 5^u * 43^v * m^w * f^x := by
    have hd : ¬ b ∣ 9 := fun h => by have := Nat.le_of_dvd (by decide : 0 < 9) h; omega
    exact ndvd_mul2 pb (ndvd_mul2 pb (ndvd_mul2 pb (ndvd_mul2 pb hd (ndvd_pow pb pu (by omega)))
      (ndvd_pow pb pv (by omega))) (ndvd_pow pb pw (by omega))) (ndvd_pow pb px (by omega))
  have hny := hbase py hg
  have hna : ¬ a ∣ 9 * 5^u * 43^v * m^w * f^x * g^y :=
    ndvd_mul2 pa (hbase pa (by omega)) (ndvd_pow pa py (by omega))
  have hnew {b : ℕ} (pb : b.Prime) (hb : f+2 ≤ b) (hab : a < b) :
      ¬ b ∣ 9 * 5^u * 43^v * m^w * f^x * g^y * a^z :=
    ndvd_mul2 pb (ndvd_mul2 pb (hbase pb (by omega)) (ndvd_pow pb py (by omega)))
      (ndvd_pow pb pa (by omega))
  have hnp := hnew pp (by omega) (by omega)
  have hnq : ¬ q ∣ 9 * 5^u * 43^v * m^w * f^x * g^y * a^z * p^i :=
    ndvd_mul2 pq (hnew pq (by omega) (by omega)) (ndvd_pow pq pp (by omega))
  have hnr : ¬ r ∣ 9 * 5^u * 43^v * m^w * f^x * g^y * a^z * p^i * q^j :=
    ndvd_mul2 pr (ndvd_mul2 pr (hnew pr (by omega) (by omega))
      (ndvd_pow pr pp (by omega))) (ndvd_pow pr pq (by omega))
  let n := value m f g a p q r u v w x y z i j k
  let t := total m f g a p q r u v w x y z i j k
  let A := prefixN m f g a p q u v w x y z i j
  let B := prefixW m f g a p q u v w x y z i j
  have hpre : ∑ d ∈ A.divisors, d = B := by
    unfold A B prefixN prefixW
    rw [sig_mul_pow pq hnq, sig_mul_pow pp hnp, sig_mul_pow pa hna,
      sig_mul_pow py hny, sig_mul_pow px hnx, sig_mul_pow pw hnw, sig_mul_pow pv hnv,
      sig_mul_pow pu (by decide), show ∑ d ∈ (9 : ℕ).divisors, d = 13 by decide]
  have hsig : ∑ d ∈ n.divisors, d = t := by
    change ∑ d ∈ (A*r^k).divisors, d = B*sigmaPE r k
    rw [sig_mul_pow (A := A) pr hnr, hpre]
  have hmo := pw.pos
  have hfo := px.pos
  have hgo := py.pos
  have hao := pa.pos
  have hpo := pp.pos
  have hqo := pq.pos
  have hro := pr.pos
  have hn : 0 < n := by unfold n value; positivity
  have hab : 2*n < t := by
    have ha : n < ∑ d ∈ n.properDivisors, d := weird.1
    rw [← hsig, ← Nat.insert_self_properDivisors hn.ne', Finset.sum_insert
      Nat.self_notMem_properDivisors]
    omega
  obtain ⟨umax, vmax, _, _, _, _, _, _, h1, h2⟩ :=
    upper hm hf hg ha hp hq hr hu hv hw hx hy hz hi hj hk bound
  obtain ⟨cw, cx, cy, ca, cp, cq, cr⟩ :=
    caps hm hf hg ha hp hq hr hu hv hw hx hy hz hi hj hk bound hab
  have hpay : Paid n (t-2*n) := by
    by_cases hgap : t - 2*n < 40
    · have hd : 225 ∣ n := divStart hu
      have hs4 : 4 ∣ t := totalDiv om of' og op oq orr h1 h2
      have hodd : Odd n := by
        unfold n value
        exact (((((((((show Odd (9 : ℕ) by decide).mul (show Odd (5 : ℕ) by decide).pow).mul
          (show Odd (43 : ℕ) by decide).pow).mul om.pow).mul
          of'.pow).mul og.pow).mul
          oa.pow).mul op.pow).mul oq.pow).mul orr.pow
      rw [Nat.odd_iff] at hodd
      have hA : 0 < A := by unfold A prefixN; positivity
      have hlt : A < n := calc
        _ = A*1 := (Nat.mul_one _).symm
        _ < A*r^k := Nat.mul_lt_mul_of_pos_left
          (lt_of_lt_of_le (by omega : 1 < r) (grows hro hk)) hA
      have deficient := lowDef hA (show A ∣ n from dvd_mul_right _ _) hlt proper
      rw [hpre] at deficient
      have hcheck := checked pw px py pa pp pq hfirst hsecond
        hm hf hg ha hp hq hr hu hv hw hx hy hz hi hj hk bound hab
      have gap : ∀ d, d = 2 ∨ d = 22 → t - 2*n ≠ d :=
        lastStage (by omega : 29 ≤ q) hr hk cr deficient hab hcheck
      exact tiny hd hn hgap (by omega) ⟨gap 2 (Or.inl rfl), gap 22 (Or.inr rfl)⟩
    · have h0 := coreFull hu umax hv vmax
      have hb := extend (by positivity) pw hnw cw h0 w
      have hc := extend (by positivity) px hnx cx hb x
      have hd := extend (by positivity) py hny cy hc y
      have he := extend (by positivity) pa hna ca hd z
      have hpaid := extend (by positivity) pp hnp cp he i
      have hlast := extend (by positivity) pq hnq cq hpaid j
      exact extend (by positivity) pr hnr cr hlast k (t-2*n) (by omega)
        (excess hm hf hg ha hp hq hr u v w x y z i j k)
  obtain ⟨s, hs, he⟩ := hpay
  exact weird.2 (pseudoperfect_of_complement hn (by rw [hsig]; exact hab) hs (by rw [hsig]; exact he))

end OddWeird43first53

theorem OMA.solution : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H4_R1_H1_R3_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1_H3_R1_H2_R1_H1_R1.H1 := by
  unfold OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H4_R1_H1_R3_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1_H3_R1_H2_R1_H1_R1.H1
  intro closes h xs ys hm hpair
  obtain ⟨hx, hy, hlen⟩ := hm
  rcases xs with _ | ⟨⟨c,b⟩, _ | ⟨⟨d,u⟩, _ | ⟨⟨e,v⟩, _ | ⟨s,ss⟩⟩⟩⟩ <;> simp at hx
  obtain ⟨⟨-, rfl, -, hb⟩, ⟨pd, rfl, hu⟩, ⟨pe, rfl, hv⟩⟩ := hx
  subst b
  rcases ys with _ | ⟨⟨m,w⟩, _ | ⟨⟨f,x⟩, _ | ⟨⟨g,y⟩, _ | ⟨⟨a,z⟩, _ | ⟨⟨p,i⟩, _ | ⟨⟨q,j⟩, _ | ⟨⟨r,k⟩,
    _ | ⟨s,ss⟩⟩⟩⟩⟩⟩⟩⟩ <;> simp at hlen
  simp only [List.foldr_cons, List.foldr_nil] at hy
  obtain ⟨hm, hm', pm, om, hw, ⟨hf, hf', pf, of', hx', ⟨hg, hg', pg, og, hy', ⟨ha, ha', pa, oa, hz,
    ⟨hp, hp', pp, op, hi, ⟨hq, hq', pq, oq, hj, ⟨hr, hr', pr, orr, hk, -⟩⟩⟩⟩⟩⟩⟩ := hy
  by_cases h55 : 55 ≤ m
  · refine h.1 [(3,2),(5,u),(43,v)] [(m,w),(f,x),(g,y),(a,z),(p,i),(q,j),(r,k)]
      ⟨?_, ?_, rfl⟩ hpair
    · exact .cons (by decide) (.cons ⟨pd, rfl, hu, by simp⟩ (.cons ⟨pe, rfl, hv, by simp⟩ .nil))
    · exact ⟨h55, hm', pm, om, hw, hf, hf', pf, of', hx', hg, hg', pg, og, hy', ha, ha', pa, oa, hz,
      hp, hp', pp, op, hi, hq, hq', pq, oq, hj, hr, hr', pr, orr, hk, trivial⟩
  push Not at h55
  have onlym : m = 53 ∨ ¬ m.Prime := by interval_cases m <;> decide
  have hv53 : m = 53 := onlym.resolve_right (not_not.mpr pm)
  subst m
  by_cases h61 : f = 61
  · subst f
    refine h.2.1 [(3,2),(5,u),(43,v),(53,w),(61,x)] [(g,y),(a,z),(p,i),(q,j),(r,k)]
      ⟨?_, ?_, rfl⟩ hpair
    · exact .cons (by decide) (.cons ⟨pd, rfl, hu, by simp⟩ (.cons ⟨pe, rfl, hv, by simp⟩ (.cons
      ⟨pm, rfl, hw, by simp⟩ (.cons ⟨pf, rfl, hx', by simp⟩ .nil))))
    · exact ⟨hg, hg', pg, og, hy', ha, ha', pa, oa, hz, hp, hp', pp, op, hi, hq, hq', pq, oq, hj,
      hr, hr', pr, orr, hk, trivial⟩
  by_cases h67 : f = 67
  · subst f
    refine h.2.2 [(3,2),(5,u),(43,v),(53,w),(67,x)] [(g,y),(a,z),(p,i),(q,j),(r,k)]
      ⟨?_, ?_, rfl⟩ hpair
    · exact .cons (by decide) (.cons ⟨pd, rfl, hu, by simp⟩ (.cons ⟨pe, rfl, hv, by simp⟩ (.cons
      ⟨pm, rfl, hw, by simp⟩ (.cons ⟨pf, rfl, hx', by simp⟩ .nil))))
    · exact ⟨hg, hg', pg, og, hy', ha, ha', pa, oa, hz, hp, hp', pp, op, hi, hq, hq', pq, oq, hj,
      hr, hr', pr, orr, hk, trivial⟩
  have hm53 : 53 ≤ (53 : ℕ) := by decide
  suffices h : ∀ N : ℕ, N = OddWeird43first53.value 53 f g a p q r u v w x y z i j k →
      N < 10^21 → N.Weird → (∀ d ∈ N.properDivisors, d.Deficient) → False by
    exact h _ (by simp only [OddWeird43first53.value, List.cons_append, List.nil_append, List.map_cons,
      List.map_nil, List.prod_cons, List.prod_nil]; ring)
  rintro N rfl hN hweird hproper
  exact OddWeird43first53.notWeird pm pf pg pa pp pq pr om of' og oa op oq orr
    rfl ⟨h61, h67⟩ hm53 hf hg ha hp hq hr hu hv hw hx' hy' hz hi hj hk hN hweird hproper
