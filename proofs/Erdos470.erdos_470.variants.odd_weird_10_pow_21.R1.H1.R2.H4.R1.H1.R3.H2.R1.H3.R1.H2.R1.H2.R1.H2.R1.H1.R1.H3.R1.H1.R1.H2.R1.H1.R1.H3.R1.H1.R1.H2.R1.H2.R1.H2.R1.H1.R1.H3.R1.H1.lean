import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H4_R1_H1_R3_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1
import Mathlib

/-!
# Odd weird numbers divisible by 3² · 5² · 41 · 53 · 61 with five larger primes

Credit: @sturdy4days. This verifies a case of Wenjie Fang's Theorem 1.1
(https://arxiv.org/abs/2207.12906).

Two distinct primes occur to exponent one, so the excess σ(n) − 2n is
2 modulo 4. The divisors of 225 cover every such amount below 40
except 2 and 22. Larger amounts up to n/2 are covered by an interval
of subset sums, first for 9 · 5^u · 41^v and then after adjoining each
further prime power. Taking complements gives a pseudoperfect sum.

The supplied hypothesis handles a sixth prime of 71. Otherwise it
is at least 73. If the excess is 2 or 22, neither 3 nor 5 divides
σ(n). Consequently 41 and 53 each occur at least twice, which forces
all five larger primes to occur exactly once by the size bound.
Their successors are coprime to 15, so the primes are at least
73, 97, 103, 127 and 151 in order. This forces 5 to occur exactly
twice. The resulting upper bound for σ(n)/n is strictly below 2.

The subset sum and interval lemmas adapt @sturdy4days' receipts
96389, 96450 and 96288, including the divisor sum and complement
arguments based on @tic-top's 311 case.
-/

namespace OddWeird41and53above71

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

private def core (u v : ℕ) := 9 * 5^u * 41^v

private def candidate (u v : ℕ) : List ℕ :=
  let ds := (List.range (u+1)).flatMap fun i =>
    (List.range (v+1)).flatMap fun j => [1,3,9].map fun d => d * 5^i * 41^j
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

private def value (g a p q r u v w x y z i j k : ℕ) : ℕ :=
  9 * 5^u * 41^v * 53^w * 61^x * g^y * a^z * p^i * q^j * r^k

private def total (g a p q r u v w x y z i j k : ℕ) : ℕ :=
  13 * sigmaPE 5 u * sigmaPE 41 v * sigmaPE 53 w * sigmaPE 61 x * sigmaPE g y *
    sigmaPE a z * sigmaPE p i * sigmaPE q j * sigmaPE r k

private lemma grows {a b : ℕ} (ha : 0 < a) (h : 1 ≤ b) : a ≤ a^b := by
  simpa using Nat.pow_le_pow_right ha h

/- The upper bound on the product cuts down the initial exponent box.
It gives small enough bases to apply the interval extension at every step. -/
set_option maxHeartbeats 600000 in
private lemma sizes {g a p q r u v w x y z i j k : ℕ}
    (hg : 67 ≤ g) (hga : g+2 ≤ a)
    (ha : 67 ≤ a) (hp : 67 ≤ p) (hap : a+2 ≤ p) (hq : p+2 ≤ q) (hr : q+2 ≤ r)
    (hu : 2 ≤ u) (hv : 1 ≤ v) (hw : 1 ≤ w) (hx : 1 ≤ x) (hy : 1 ≤ y)
    (hz : 1 ≤ z) (hi : 1 ≤ i) (hj : 1 ≤ j) (hk : 1 ≤ k)
    (bound : value g a p q r u v w x y z i j k < 10^21) :
    u ≤ 8 ∧ v ≤ 3 ∧ (v = 1 ∨ w = 1 ∨ y = 1) ∧ (i = 1 ∨ j = 1 ∨ k = 1) ∧
    80 * (53+1) ≤ 9 * 5^u * 41^v ∧ 80 * (61+1) ≤ 9 * 5^u * 41^v * 53^w ∧
    80 * (g+1) ≤ 9 * 5^u * 41^v * 53^w * 61^x ∧
    80 * (a+1) ≤ 9 * 5^u * 41^v * 53^w * 61^x * g^y ∧
    80 * (p+1) ≤ 9 * 5^u * 41^v * 53^w * 61^x * g^y * a^z ∧
    80 * (q+1) ≤ 9 * 5^u * 41^v * 53^w * 61^x * g^y * a^z * p^i ∧
    80 * (r+1) ≤ 9 * 5^u * 41^v * 53^w * 61^x * g^y * a^z * p^i * q^j := by
  unfold value at bound
  have hg' : g ≤ g^y := grows (by omega) hy
  have ha' : a ≤ a^z := grows (by omega) hz
  have hp' : p ≤ p^i := grows (by omega) hi
  have hq' : q ≤ q^j := grows (by omega) hj
  have hr' : r ≤ r^k := grows (by omega) hk
  have hd : 225 * 41 ≤ 9 * 5^u * 41^v :=
    Nat.mul_le_mul (Nat.mul_le_mul_left 9 (Nat.pow_le_pow_right (by decide : 0 < 5) hu))
      (grows (by decide) hv)
  have he : 225 * 41 * 53 ≤ 9 * 5^u * 41^v * 53^w :=
    Nat.mul_le_mul hd (grows (by decide) hw)
  have hf : 225 * 41 * 53 * 61 ≤ 9 * 5^u * 41^v * 53^w * 61^x :=
    Nat.mul_le_mul he (grows (by decide) hx)
  have hA : 1400000000 ≤ 9 * 5^u * 41^v * 53^w * 61^x * g^y := calc
    _ ≤ 225 * 41 * 53 * 61 * 67 := by decide
    _ ≤ _ := Nat.mul_le_mul hf (by omega)
  have hB : 1400000000 * 67 ≤ 9 * 5^u * 41^v * 53^w * 61^x * g^y * a^z :=
    Nat.mul_le_mul hA (by omega)
  have hC : 1400000000 * 67 * 67 ≤ 9 * 5^u * 41^v * 53^w * 61^x * g^y * a^z * p^i :=
    Nat.mul_le_mul hB (by omega)
  have hD : 1400000000 * 67 * 67 * 67 ≤
      9 * 5^u * 41^v * 53^w * 61^x * g^y * a^z * p^i * q^j :=
    Nat.mul_le_mul hC (by omega)
  have cap : 9 * 5^u * 41^v * 53^w * 61^x * g^y * 67 * 67 * 67 * 67 < 10^21 :=
    lt_of_le_of_lt (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
      (Nat.mul_le_mul (le_refl _) (by omega)) (by omega)) (by omega)) (by omega)) bound
  have cap' : 9 * 5^u * 41^v * 53 * 61 * 67 * 67 * 67 * 67 * 67 < 10^21 := by
    have h₀ : 9 * 5^u * 41^v * 53 * 61 * 67 ≤ 9 * 5^u * 41^v * 53^w * 61^x * g^y :=
      Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left _ (grows (by decide) hw))
        (grows (by decide) hx)) (by omega)
    omega
  refine ⟨?_, ?_, ?_, ?_, by omega, by omega, ?_, ?_, ?_, ?_, ?_⟩
  · by_contra! h
    have h1 : 9 * 5^9 * 41 ≤ 9 * 5^u * 41^v := Nat.mul_le_mul
      (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) h)) (grows (by decide) hv)
    omega
  · by_contra! h
    have h1 : 9 * 5^2 * 41^4 ≤ 9 * 5^u * 41^v := Nat.mul_le_mul
      (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) hu))
      (Nat.pow_le_pow_right (by decide) h)
    omega
  · by_contra! h
    have hd2 : 225 * 41^2 ≤ 9 * 5^u * 41^v := Nat.mul_le_mul
      (Nat.mul_le_mul_left 9 (Nat.pow_le_pow_right (by decide : 0 < 5) hu))
      (Nat.pow_le_pow_right (by decide) (by omega))
    have h1 : 225 * 41^2 * 53^2 * 61 * 67^2 ≤ 9 * 5^u * 41^v * 53^w * 61^x * g^y :=
      Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul hd2
        (Nat.pow_le_pow_right (by decide) (by omega))) (grows (by decide) hx))
        ((Nat.pow_le_pow_left hg _).trans (Nat.pow_le_pow_right (by omega) (by omega)))
    omega
  · by_contra! h
    have sq {m e : ℕ} (hm : 67 ≤ m) (hh : 2 ≤ e) : 67^2 ≤ m^e :=
      (Nat.pow_le_pow_left hm _).trans (Nat.pow_le_pow_right (by omega) hh)
    have h1 : 1400000000 * 67 * 67^2 * 67^2 * 67^2 ≤
        9 * 5^u * 41^v * 53^w * 61^x * g^y * a^z * p^i * q^j * r^k :=
      Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul hB (sq hp (by omega)))
        (sq (by omega) (by omega))) (sq (by omega) (by omega))
    omega
  · by_contra! h
    have h1 : 225 * 41 * 53 * 61 * 10000 * 10000 * 10000 * 10000 * 10000 ≤
        9 * 5^u * 41^v * 53^w * 61^x * g^y * a^z * p^i * q^j * r^k :=
      Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
        (Nat.mul_le_mul hf (by omega)) (by omega)) (by omega)) (by omega)) (by omega)
    omega
  · by_contra! h
    have h1 : 1400000000 * 1000000 * 1000000 * 1000000 * 1000000 ≤
        9 * 5^u * 41^v * 53^w * 61^x * g^y * a^z * p^i * q^j * r^k :=
      Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
        hA (by omega)) (by omega)) (by omega)) (by omega)
    omega
  · by_contra! h
    have h1 : 1400000000 * 67 * 1000000 * 1000000 * 1000000 ≤
        9 * 5^u * 41^v * 53^w * 61^x * g^y * a^z * p^i * q^j * r^k :=
      Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul hB (by omega)) (by omega)) (by omega)
    omega
  · by_contra! h
    have h1 : 1400000000 * 67 * 67 * 1000000 * 1000000 ≤
        9 * 5^u * 41^v * 53^w * 61^x * g^y * a^z * p^i * q^j * r^k :=
      Nat.mul_le_mul (Nat.mul_le_mul hC (by omega)) (by omega)
    omega
  · by_contra! h
    have h1 : 1400000000 * 67 * 67 * 67 * 10000000 ≤
        9 * 5^u * 41^v * 53^w * 61^x * g^y * a^z * p^i * q^j * r^k :=
      Nat.mul_le_mul hD (by omega)
    omega

private lemma sigma_bound {p b : ℕ} (h : b+1 ≤ p) (e : ℕ) :
    b * sigmaPE p e ≤ (b+1)*p^e := by
  induction e with
  | zero => simp [sigmaPE]
  | succ e ih =>
    have h' : b * sigmaPE p e ≤ p^(e+1) :=
      ih.trans (by rw [pow_succ']; exact Nat.mul_le_mul_right _ h)
    rw [sigmaPE, Nat.mul_add, Nat.add_mul, one_mul]
    omega

private lemma excess {g a p q r : ℕ} (hg : 67 ≤ g) (ha : 67 ≤ a) (hp : 67 ≤ p)
    (hq : p+2 ≤ q) (hr : q+2 ≤ r) (u v w x y z i j k : ℕ) :
    2 * (total g a p q r u v w x y z i j k - 2 * value g a p q r u v w x y z i j k) ≤
      value g a p q r u v w x y z i j k := by
  have hb {m : ℕ} (h : 41 ≤ m) := sigma_bound (b := 40) h
  have hm := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
    (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
      (Nat.mul_le_mul_left (9 * 13) (sigma_bound (p := 5) (b := 4) (by decide) u))
      (hb (m := 41) (by decide) v)) (hb (m := 53) (by decide) w))
      (hb (m := 61) (by decide) x)) (hb (m := g) (by omega) y))
      (hb (m := a) (by omega) z)) (hb (m := p) (by omega) i))
      (hb (m := q) (by omega) j)) (hb (m := r) (by omega) k)
  have he : 9 * 4 * 40^8 * total g a p q r u v w x y z i j k ≤
      13 * 5 * 41^8 * value g a p q r u v w x y z i j k := by
    unfold total value
    convert hm using 1 <;> ring
  norm_num at he
  omega

/-- Two different primes with exponent one supply two factors of 2. -/
private lemma totalDiv {g a p q r u v w x y z i j k : ℕ}
    (og : Odd g) (op : Odd p) (oq : Odd q) (orr : Odd r)
    (h : v = 1 ∨ w = 1 ∨ y = 1) (tailOne : i = 1 ∨ j = 1 ∨ k = 1) :
    4 ∣ total g a p q r u v w x y z i j k := by
  have hodd {t : ℕ} (ht : Odd t) : 2 ∣ sigmaPE t 1 := by
    rw [Nat.odd_iff] at ht
    change 2 ∣ 1 + t^1
    rw [pow_one]
    omega
  have hd : 2 ∣ sigmaPE 41 v * sigmaPE 53 w * sigmaPE g y := by
    rcases h with rfl | rfl | rfl
    · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (by decide) _) _
    · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (by decide) _) _
    · exact dvd_mul_of_dvd_right (hodd og) _
  have hd' : 2 ∣ sigmaPE p i * sigmaPE q j * sigmaPE r k := by
    rcases tailOne with rfl | rfl | rfl
    · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (hodd op) _) _
    · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (hodd oq) _) _
    · exact dvd_mul_of_dvd_right (hodd orr) _
  rw [show total g a p q r u v w x y z i j k =
      (13 * sigmaPE 5 u * sigmaPE 61 x * sigmaPE a z) *
      ((sigmaPE 41 v * sigmaPE 53 w * sigmaPE g y) *
      (sigmaPE p i * sigmaPE q j * sigmaPE r k)) by unfold total; ac_rfl]
  exact dvd_mul_of_dvd_right (Nat.mul_dvd_mul hd hd') _

private lemma divStart {g a p q r u v w x y z i j k : ℕ} (hu : 2 ≤ u) :
    225 ∣ value g a p q r u v w x y z i j k := by
  have hd : 225 ∣ 9 * 5^u := Nat.mul_dvd_mul_left 9 (pow_dvd_pow 5 hu)
  exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
    (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
      hd _) _) _) _) _) _) _) _

/-- The only primes from 73 to 150 with successor coprime to 15. -/
private lemma nextPrime {b : ℕ} (hb : 73 ≤ b) (pb : b.Prime)
    (h3 : ¬ 3 ∣ 1+b) (h5 : ¬ 5 ∣ 1+b) :
    b = 73 ∨ b = 97 ∨ b = 103 ∨ b = 127 ∨ 151 ≤ b := by
  by_cases h : b < 151
  · have check : ∀ m : Fin 151, 73 ≤ m.val → m.val.Prime →
        (¬ 3 ∣ 1+m.val) → (¬ 5 ∣ 1+m.val) →
        m.val = 73 ∨ m.val = 97 ∨ m.val = 103 ∨ m.val = 127 ∨ 151 ≤ m.val := by
      decide +kernel
    exact check ⟨b,h⟩ hb pb h3 h5
  · omega

/-- Once 41 and 53 each occur at least twice, the last five exponents are one. -/
private lemma lastFive {g a p q r u v w x y z i j k : ℕ}
    (hg : 73 ≤ g) (hga : g+2 ≤ a) (hap : a+2 ≤ p) (hq : p+2 ≤ q) (hr : q+2 ≤ r)
    (hu : 2 ≤ u) (hv : 2 ≤ v) (hw : 2 ≤ w) (hx : 1 ≤ x) (hy : 1 ≤ y)
    (hz : 1 ≤ z) (hi : 1 ≤ i) (hj : 1 ≤ j) (hk : 1 ≤ k)
    (bound : value g a p q r u v w x y z i j k < 10^21) :
    y = 1 ∧ z = 1 ∧ i = 1 ∧ j = 1 ∧ k = 1 := by
  have hbase : 225 * 41^2 * 53^2 * 61 ≤ 9 * 5^u * 41^v * 53^w * 61^x :=
    Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
      (Nat.mul_le_mul_left 9 (Nat.pow_le_pow_right (by decide : 0 < 5) hu))
      (Nat.pow_le_pow_right (by decide) hv)) (Nat.pow_le_pow_right (by decide) hw))
      (grows (by decide) hx)
  have hmin : 225 * 41^2 * 53^2 * 61 * 73^(y+z+i+j+k) ≤
      value g a p q r u v w x y z i j k := by
    simp only [value, pow_add, ← mul_assoc]
    exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
      (Nat.mul_le_mul hbase (Nat.pow_le_pow_left hg _))
      (Nat.pow_le_pow_left (by omega) _)) (Nat.pow_le_pow_left (by omega) _))
      (Nat.pow_le_pow_left (by omega) _)) (Nat.pow_le_pow_left (by omega) _)
  have hsmall : y+z+i+j+k < 6 := by
    by_contra! h
    have hbig : 73^6 ≤ 73^(y+z+i+j+k) := Nat.pow_le_pow_right (by decide) h
    omega
  omega

/-- The geometric upper bounds already give strict deficiency for these primes. -/
private lemma deficient {g a p q r : ℕ}
    (hg : 73 ≤ g) (ha : 97 ≤ a) (hp : 103 ≤ p) (hq : 127 ≤ q) (hr : 151 ≤ r)
    (v w x : ℕ) :
    total g a p q r 2 v w x 1 1 1 1 1 ≤ 2 * value g a p q r 2 v w x 1 1 1 1 1 := by
  have hm := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
    (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
      (Nat.mul_le_mul_left (225 * 13 * 31) (sigma_bound (p := 41) (b := 40) (by decide) v))
      (sigma_bound (p := 53) (b := 52) (by decide) w))
      (sigma_bound (p := 61) (b := 60) (by decide) x))
      (sigma_bound (b := 72) hg 1)) (sigma_bound (b := 96) ha 1))
      (sigma_bound (b := 102) hp 1)) (sigma_bound (b := 126) hq 1))
      (sigma_bound (b := 150) hr 1)
  have he : 225 * 40 * 52 * 60 * 72 * 96 * 102 * 126 * 150 *
      total g a p q r 2 v w x 1 1 1 1 1 ≤
      13 * 31 * 41 * 53 * 61 * 73 * 97 * 103 * 127 * 151 *
      value g a p q r 2 v w x 1 1 1 1 1 := by
    unfold total value
    rw [show sigmaPE 5 2 = 31 by decide]
    convert hm using 1 <;> ring
  norm_num at he
  omega

/- The two putative gaps force such large prime factors that abundance fails. -/
set_option maxHeartbeats 600000 in
private lemma excluded {g a p q r u v w x y z i j k : ℕ}
    (pa : a.Prime) (pp : p.Prime) (pq : q.Prime) (pr : r.Prime)
    (hg : 73 ≤ g) (hga : g+2 ≤ a) (hap : a+2 ≤ p) (hq : p+2 ≤ q) (hr : q+2 ≤ r)
    (hu : 2 ≤ u) (hv : 1 ≤ v) (hw : 1 ≤ w) (hx : 1 ≤ x) (hy : 1 ≤ y)
    (hz : 1 ≤ z) (hi : 1 ≤ i) (hj : 1 ≤ j) (hk : 1 ≤ k)
    (bound : value g a p q r u v w x y z i j k < 10^21)
    (hab : 2 * value g a p q r u v w x y z i j k < total g a p q r u v w x y z i j k)
    (hd3 : 3 ∣ value g a p q r u v w x y z i j k)
    (hd5 : 5 ∣ value g a p q r u v w x y z i j k) :
    let d := total g a p q r u v w x y z i j k - 2 * value g a p q r u v w x y z i j k
    d ≠ 2 ∧ d ≠ 22 := by
  intro d
  suffices h : ¬ (d = 2 ∨ d = 22) from ⟨fun h2 => h (.inl h2), fun h22 => h (.inr h22)⟩
  intro h
  have h3 : ¬ 3 ∣ total g a p q r u v w x y z i j k := by
    intro hs
    have hbad : 3 ∣ d := Nat.dvd_sub hs (dvd_mul_of_dvd_right hd3 2)
    omega
  have h5 : ¬ 5 ∣ total g a p q r u v w x y z i j k := by
    intro hs
    have hbad : 5 ∣ d := Nat.dvd_sub hs (dvd_mul_of_dvd_right hd5 2)
    omega
  have hv2 : 2 ≤ v := by
    by_contra! hh
    apply h3
    have hf : 3 ∣ sigmaPE 41 v := by rw [show v = 1 by omega]; decide
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
      (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
        (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hf _) _) _) _) _) _) _) _
  have hw2 : 2 ≤ w := by
    by_contra! hh
    apply h3
    have hf : 3 ∣ sigmaPE 53 w := by rw [show w = 1 by omega]; decide
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
      (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
        (dvd_mul_of_dvd_right hf _) _) _) _) _) _) _
  obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ :=
    lastFive hg hga hap hq hr hu hv2 hw2 hx hy hz hi hj hk bound
  have choose {b : ℕ} (pb : b.Prime) (hb : 73 ≤ b)
      (ht : sigmaPE b 1 ∣ total g a p q r u v w x 1 1 1 1 1) :
      b = 73 ∨ b = 97 ∨ b = 103 ∨ b = 127 ∨ 151 ≤ b := by
    rw [show sigmaPE b 1 = 1+b by simp [sigmaPE]] at ht
    exact nextPrime hb pb (fun hd => h3 (dvd_trans hd ht)) (fun hd => h5 (dvd_trans hd ht))
  have ha97 : 97 ≤ a := by
    have := choose pa (by omega) (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
      (dvd_mul_of_dvd_left (dvd_mul_left _ _) _) _) _)
    omega
  have hp103 : 103 ≤ p := by
    have := choose pp (by omega) (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_left _ _) _) _)
    omega
  have hq127 : 127 ≤ q := by
    have := choose pq (by omega) (dvd_mul_of_dvd_left (dvd_mul_left _ _) _)
    omega
  have hr151 : 151 ≤ r := by
    have := choose pr (by omega) (dvd_mul_left _ _)
    omega
  have hu2 : u = 2 := by
    by_contra hn
    have hbase : 9 * 5^3 * 41^2 * 53^2 * 61 ≤ 9 * 5^u * 41^v * 53^w * 61^x :=
      Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
        (Nat.mul_le_mul_left 9 (Nat.pow_le_pow_right (by decide) (by omega)))
        (Nat.pow_le_pow_right (by decide) hv2)) (Nat.pow_le_pow_right (by decide) hw2))
        (grows (by decide) hx)
    simp only [value, pow_one] at bound
    have hbig := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
      (Nat.mul_le_mul hbase hg) ha97) hp103) hq127) hr151
    omega
  subst u
  exact (not_lt_of_ge (deficient hg ha97 hp103 hq127 hr151 v w x)) hab

set_option maxHeartbeats 600000 in
theorem notWeird {g a p q r u v w x y z i j k : ℕ}
    (py : g.Prime) (pa : a.Prime) (pp : p.Prime) (pq : q.Prime) (pr : r.Prime)
    (og : Odd g) (oa : Odd a) (op : Odd p) (oq : Odd q) (orr : Odd r)
    (hg73 : 73 ≤ g) (hga : g+2 ≤ a) (ha : 67 ≤ a) (hp : 67 ≤ p) (hap : a+2 ≤ p) (hq : p+2 ≤ q) (hr : q+2 ≤ r)
    (hu : 2 ≤ u) (hv : 1 ≤ v) (hw : 1 ≤ w) (hx : 1 ≤ x) (hy : 1 ≤ y)
    (hz : 1 ≤ z) (hi : 1 ≤ i) (hj : 1 ≤ j) (hk : 1 ≤ k)
    (bound : value g a p q r u v w x y z i j k < 10^21)
    (weird : (value g a p q r u v w x y z i j k).Weird) : False := by
  have hg : 67 ≤ g := by omega
  have pu : Nat.Prime 5 := by decide
  have pv : Nat.Prime 41 := by decide
  have pw : Nat.Prime 53 := by decide
  have px : Nat.Prime 61 := by decide
  have hnv : ¬ 41 ∣ 9 * 5^u :=
    ndvd_mul2 pv (by decide) (ndvd_pow pv pu (by decide))
  have hnw : ¬ 53 ∣ 9 * 5^u * 41^v :=
    ndvd_mul2 pw (ndvd_mul2 pw (by decide) (ndvd_pow pw pu (by decide)))
      (ndvd_pow pw pv (by decide))
  have hnx : ¬ 61 ∣ 9 * 5^u * 41^v * 53^w :=
    ndvd_mul2 px (ndvd_mul2 px (ndvd_mul2 px (by decide)
      (ndvd_pow px pu (by decide))) (ndvd_pow px pv (by decide))) (ndvd_pow px pw (by decide))
  have hbase {b : ℕ} (pb : b.Prime) (hb : 67 ≤ b) : ¬ b ∣ 9 * 5^u * 41^v * 53^w * 61^x := by
    have hd : ¬ b ∣ 9 := fun h => by have := Nat.le_of_dvd (by decide : 0 < 9) h; omega
    exact ndvd_mul2 pb (ndvd_mul2 pb (ndvd_mul2 pb (ndvd_mul2 pb hd (ndvd_pow pb pu (by omega)))
      (ndvd_pow pb pv (by omega))) (ndvd_pow pb pw (by omega))) (ndvd_pow pb px (by omega))
  have hny := hbase py hg
  have hna : ¬ a ∣ 9 * 5^u * 41^v * 53^w * 61^x * g^y :=
    ndvd_mul2 pa (hbase pa (by omega)) (ndvd_pow pa py (by omega))
  have hnew {b : ℕ} (pb : b.Prime) (hb : 67 ≤ b) (hab : a < b) :
      ¬ b ∣ 9 * 5^u * 41^v * 53^w * 61^x * g^y * a^z :=
    ndvd_mul2 pb (ndvd_mul2 pb (hbase pb (by omega)) (ndvd_pow pb py (by omega)))
      (ndvd_pow pb pa (by omega))
  have hnp := hnew pp hp (by omega)
  have hnq : ¬ q ∣ 9 * 5^u * 41^v * 53^w * 61^x * g^y * a^z * p^i :=
    ndvd_mul2 pq (hnew pq (by omega) (by omega)) (ndvd_pow pq pp (by omega))
  have hnr : ¬ r ∣ 9 * 5^u * 41^v * 53^w * 61^x * g^y * a^z * p^i * q^j :=
    ndvd_mul2 pr (ndvd_mul2 pr (hnew pr (by omega) (by omega))
      (ndvd_pow pr pp (by omega))) (ndvd_pow pr pq (by omega))
  let n := value g a p q r u v w x y z i j k
  let t := total g a p q r u v w x y z i j k
  have hsig : ∑ d ∈ n.divisors, d = t := by
    unfold n t value total
    rw [sig_mul_pow pr hnr, sig_mul_pow pq hnq, sig_mul_pow pp hnp, sig_mul_pow pa hna,
      sig_mul_pow py hny, sig_mul_pow px hnx, sig_mul_pow pw hnw, sig_mul_pow pv hnv,
      sig_mul_pow pu (by decide), show ∑ d ∈ (9 : ℕ).divisors, d = 13 by decide]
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
  obtain ⟨umax, vmax, h1, h2, cw, cx, cy, ca, cp, cq, cr⟩ :=
    sizes hg hga ha hp hap hq hr hu hv hw hx hy hz hi hj hk bound
  have hpay : Paid n (t-2*n) := by
    by_cases hgap : t - 2*n < 40
    · have hd : 225 ∣ n := divStart hu
      have hd3 : 3 ∣ n := dvd_trans (by decide) hd
      have hs4 : 4 ∣ t := totalDiv og op oq orr h1 h2
      have hodd : Odd n := by
        unfold n value
        exact (((((((((show Odd (9 : ℕ) by decide).mul (show Odd (5 : ℕ) by decide).pow).mul
          (show Odd (41 : ℕ) by decide).pow).mul (show Odd (53 : ℕ) by decide).pow).mul
          (show Odd (61 : ℕ) by decide).pow).mul og.pow).mul
          oa.pow).mul op.pow).mul oq.pow).mul orr.pow
      rw [Nat.odd_iff] at hodd
      have hex := excluded pa pp pq pr hg73 hga hap hq hr
        hu hv hw hx hy hz hi hj hk bound hab hd3 (dvd_trans (by decide : 5 ∣ 225) hd)
      exact tiny hd hn hgap (by omega) hex
    · have h0 := coreFull hu umax hv vmax
      have hb := extend (by positivity) pw hnw cw h0 w
      have hc := extend (by positivity) px hnx cx hb x
      have hd := extend (by positivity) py hny cy hc y
      have he := extend (by positivity) pa hna ca hd z
      have hf := extend (by positivity) pp hnp cp he i
      have hlast := extend (by positivity) pq hnq cq hf j
      exact extend (by positivity) pr hnr cr hlast k (t-2*n) (by omega)
        (excess hg ha hp hq hr u v w x y z i j k)
  obtain ⟨s, hs, he⟩ := hpay
  exact weird.2 (pseudoperfect_of_complement hn (by rw [hsig]; exact hab) hs (by rw [hsig]; exact he))

end OddWeird41and53above71

theorem OMA.solution : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H4_R1_H1_R3_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1.H1 := by
  unfold OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H4_R1_H1_R3_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1.H1
  intro closes h xs ys hm hpair
  obtain ⟨hx, hy, hlen⟩ := hm
  rcases xs with _ | ⟨⟨c,b⟩, _ | ⟨⟨d,u⟩, _ | ⟨⟨e,v⟩, _ | ⟨⟨m,w⟩, _ |
    ⟨⟨f,x⟩, _ | ⟨s,ss⟩⟩⟩⟩⟩⟩ <;> simp at hx
  obtain ⟨⟨-, rfl, -, hb⟩, ⟨pd, rfl, hu⟩, ⟨pe, rfl, hv⟩, ⟨pm, rfl, hw⟩, ⟨pf, rfl, hx'⟩⟩ := hx
  subst b
  rcases ys with _ | ⟨⟨g,y⟩, _ | ⟨⟨a,z⟩, _ | ⟨⟨p,i⟩, _ | ⟨⟨q,j⟩, _ |
    ⟨⟨r,k⟩, _ | ⟨s,ss⟩⟩⟩⟩⟩⟩ <;> simp at hlen
  simp only [List.foldr_cons, List.foldr_nil] at hy
  obtain ⟨hg, -, pg, og, hy', ⟨ha, ha', pa, oa, hz, ⟨hp, hp', pp, op, hi,
    ⟨hq, hq', pq, oq, hj, ⟨hr, hr', pr, orr, hk, -⟩⟩⟩⟩⟩ := hy
  by_cases h71 : g = 71
  · subst g
    refine h [(3,2),(5,u),(41,v),(53,w),(61,x),(71,y)] [(a,z),(p,i),(q,j),(r,k)]
      ⟨?_, ?_, rfl⟩ hpair
    · exact .cons (by decide) (.cons ⟨pd, rfl, hu, by simp⟩ (.cons ⟨pe, rfl, hv, by simp⟩
        (.cons ⟨pm, rfl, hw, by simp⟩ (.cons ⟨pf, rfl, hx', by simp⟩
        (.cons ⟨pg, rfl, hy', by simp⟩ .nil)))))
    · exact ⟨ha, ha', pa, oa, hz, hp, hp', pp, op, hi, hq, hq', pq, oq, hj, hr, hr', pr, orr, hk, trivial⟩
  have hlarge : 73 ≤ g := by
    have hn : g ≠ 69 := by rintro rfl; exact (by decide : ¬ Nat.Prime 69) pg
    rw [Nat.odd_iff] at og
    omega
  suffices h : ∀ N : ℕ, N = OddWeird41and53above71.value g a p q r u v w x y z i j k →
      N < 10^21 → N.Weird → (∀ d ∈ N.properDivisors, d.Deficient) → False by
    exact h _ (by simp only [OddWeird41and53above71.value, List.cons_append, List.nil_append, List.map_cons,
      List.map_nil, List.prod_cons, List.prod_nil]; ring)
  rintro N rfl hN hweird _
  exact OddWeird41and53above71.notWeird pg pa pp pq pr og oa op oq orr hlarge ha
    (by omega) (by omega) hp hq hr hu hv hw hx' hy' hz hi hj hk hN hweird
