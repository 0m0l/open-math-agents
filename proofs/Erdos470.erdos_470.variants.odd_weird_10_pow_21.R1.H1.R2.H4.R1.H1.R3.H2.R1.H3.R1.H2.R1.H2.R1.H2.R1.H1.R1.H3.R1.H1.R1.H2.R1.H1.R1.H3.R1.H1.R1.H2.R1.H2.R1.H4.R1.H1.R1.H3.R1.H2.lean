import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H4_R1_H1_R3_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1
import Mathlib

/-!
# Odd weird numbers with 3² · 5² · 41 · 43 · 61 and five primes at least 73

Credit: @sturdy4days. This verifies a case of Wenjie Fang's Theorem 1.1
(https://arxiv.org/abs/2207.12906). Thanks to the author of PR 279470
for the reduction of this case. One calculation covers both branches.

Two primes occur to exponent one, so the excess σ(n) − 2n is 2 modulo 4.
The divisors of 225 represent every such amount below 40 except 2 and 22.
A subset sum interval for 9 · 5^u · 41^v extends with each new prime
power to cover all larger amounts up to n/2. Taking complements
gives a pseudoperfect sum.

For either gap, 3 cannot divide σ(n). This and the size bound force
n = A P with A = 9 · 5^u · 41² · 43 · 61 and u equal to 2 or 4.
Then 11 divides σ(n) but does not divide n, excluding 22.
Among the five remaining primes of P, at least four occur once,
so 16 divides σ(P). For excess 2 this gives A P ≡ −1 modulo 8σ(A).

When u = 4, the least residue of P already exceeds the size cutoff.
When u = 2, only 67 products remain. The least prime g of P is at most
108 by abundance. The kernel checks that none of these products and
no g in [73,108] satisfy both g ∣ P and either g² ∣ P or g+1 ∣ σ(P).

The interval proof adapts @sturdy4days' receipts 96389, 96450 and 96288,
including divisor-sum and complement arguments based on @tic-top's
311 case.
-/

namespace OddWeird41x43x61From73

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
  9 * 5^u * 41^v * 43^w * 61^x * g^y * a^z * p^i * q^j * r^k

private def total (g a p q r u v w x y z i j k : ℕ) : ℕ :=
  13 * sigmaPE 5 u * sigmaPE 41 v * sigmaPE 43 w * sigmaPE 61 x * sigmaPE g y *
    sigmaPE a z * sigmaPE p i * sigmaPE q j * sigmaPE r k

private lemma grows {a b : ℕ} (ha : 0 < a) (h : 1 ≤ b) : a ≤ a^b := by
  simpa using Nat.pow_le_pow_right ha h

/- The upper bound on the product cuts down the initial exponent box.
It gives small enough bases to apply the interval extension at every step. -/
set_option maxHeartbeats 600000 in
private lemma sizes {g a p q r u v w x y z i j k : ℕ}
    (hg : 73 ≤ g) (hga : g+2 ≤ a)
    (ha : 73 ≤ a) (hp : 73 ≤ p) (hap : a+2 ≤ p) (hq : p+2 ≤ q) (hr : q+2 ≤ r)
    (hu : 2 ≤ u) (hv : 1 ≤ v) (hw : 1 ≤ w) (hx : 1 ≤ x) (hy : 1 ≤ y)
    (hz : 1 ≤ z) (hi : 1 ≤ i) (hj : 1 ≤ j) (hk : 1 ≤ k)
    (bound : value g a p q r u v w x y z i j k < 10^21) :
    u ≤ 8 ∧ v ≤ 3 ∧ (w = 1 ∨ x = 1 ∨ y = 1) ∧ (i = 1 ∨ j = 1 ∨ k = 1) ∧
    80 * (43+1) ≤ 9 * 5^u * 41^v ∧ 80 * (61+1) ≤ 9 * 5^u * 41^v * 43^w ∧
    80 * (g+1) ≤ 9 * 5^u * 41^v * 43^w * 61^x ∧
    80 * (a+1) ≤ 9 * 5^u * 41^v * 43^w * 61^x * g^y ∧
    80 * (p+1) ≤ 9 * 5^u * 41^v * 43^w * 61^x * g^y * a^z ∧
    80 * (q+1) ≤ 9 * 5^u * 41^v * 43^w * 61^x * g^y * a^z * p^i ∧
    80 * (r+1) ≤ 9 * 5^u * 41^v * 43^w * 61^x * g^y * a^z * p^i * q^j := by
  unfold value at bound
  have hg' : g ≤ g^y := grows (by omega) hy
  have ha' : a ≤ a^z := grows (by omega) hz
  have hp' : p ≤ p^i := grows (by omega) hi
  have hq' : q ≤ q^j := grows (by omega) hj
  have hr' : r ≤ r^k := grows (by omega) hk
  have hd : 225 * 41 ≤ 9 * 5^u * 41^v :=
    Nat.mul_le_mul (Nat.mul_le_mul_left 9 (Nat.pow_le_pow_right (by decide : 0 < 5) hu))
      (grows (by decide) hv)
  have he : 225 * 41 * 43 ≤ 9 * 5^u * 41^v * 43^w :=
    Nat.mul_le_mul hd (grows (by decide) hw)
  have hf : 225 * 41 * 43 * 61 ≤ 9 * 5^u * 41^v * 43^w * 61^x :=
    Nat.mul_le_mul he (grows (by decide) hx)
  have hA : 1400000000 ≤ 9 * 5^u * 41^v * 43^w * 61^x * g^y := calc
    _ ≤ 225 * 41 * 43 * 61 * 73 := by decide
    _ ≤ _ := Nat.mul_le_mul hf (by omega)
  have hB : 1400000000 * 73 ≤ 9 * 5^u * 41^v * 43^w * 61^x * g^y * a^z :=
    Nat.mul_le_mul hA (by omega)
  have hC : 1400000000 * 73 * 73 ≤ 9 * 5^u * 41^v * 43^w * 61^x * g^y * a^z * p^i :=
    Nat.mul_le_mul hB (by omega)
  have hD : 1400000000 * 73 * 73 * 73 ≤
      9 * 5^u * 41^v * 43^w * 61^x * g^y * a^z * p^i * q^j :=
    Nat.mul_le_mul hC (by omega)
  have cap : 9 * 5^u * 41^v * 43^w * 61^x * g^y * 73 * 73 * 73 * 73 < 10^21 :=
    lt_of_le_of_lt (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
      (Nat.mul_le_mul (le_refl _) (by omega)) (by omega)) (by omega)) (by omega)) bound
  have cap' : 9 * 5^u * 41^v * 43 * 61 * 73 * 73 * 73 * 73 * 73 < 10^21 := by
    have h₀ : 9 * 5^u * 41^v * 43 * 61 * 73 ≤ 9 * 5^u * 41^v * 43^w * 61^x * g^y :=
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
    have h1 : 225 * 41 * 43^2 * 61^2 * 73^2 ≤ 9 * 5^u * 41^v * 43^w * 61^x * g^y :=
      Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul hd
        (Nat.pow_le_pow_right (by decide) (by omega))) (Nat.pow_le_pow_right (by decide)
        (by omega))) ((Nat.pow_le_pow_left hg _).trans (Nat.pow_le_pow_right (by omega) (by omega)))
    omega
  · by_contra! h
    have sq {m e : ℕ} (hm : 73 ≤ m) (hh : 2 ≤ e) : 73^2 ≤ m^e :=
      (Nat.pow_le_pow_left hm _).trans (Nat.pow_le_pow_right (by omega) hh)
    have h1 : 1400000000 * 73 * 73^2 * 73^2 * 73^2 ≤
        9 * 5^u * 41^v * 43^w * 61^x * g^y * a^z * p^i * q^j * r^k :=
      Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul hB (sq hp (by omega)))
        (sq (by omega) (by omega))) (sq (by omega) (by omega))
    omega
  · by_contra! h
    have h1 : 225 * 41 * 43 * 61 * 10000 * 10000 * 10000 * 10000 * 10000 ≤
        9 * 5^u * 41^v * 43^w * 61^x * g^y * a^z * p^i * q^j * r^k :=
      Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
        (Nat.mul_le_mul hf (by omega)) (by omega)) (by omega)) (by omega)) (by omega)
    omega
  · by_contra! h
    have h1 : 1400000000 * 1000000 * 1000000 * 1000000 * 1000000 ≤
        9 * 5^u * 41^v * 43^w * 61^x * g^y * a^z * p^i * q^j * r^k :=
      Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
        hA (by omega)) (by omega)) (by omega)) (by omega)
    omega
  · by_contra! h
    have h1 : 1400000000 * 73 * 1000000 * 1000000 * 1000000 ≤
        9 * 5^u * 41^v * 43^w * 61^x * g^y * a^z * p^i * q^j * r^k :=
      Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul hB (by omega)) (by omega)) (by omega)
    omega
  · by_contra! h
    have h1 : 1400000000 * 73 * 73 * 1000000 * 1000000 ≤
        9 * 5^u * 41^v * 43^w * 61^x * g^y * a^z * p^i * q^j * r^k :=
      Nat.mul_le_mul (Nat.mul_le_mul hC (by omega)) (by omega)
    omega
  · by_contra! h
    have h1 : 1400000000 * 73 * 73 * 73 * 10000000 ≤
        9 * 5^u * 41^v * 43^w * 61^x * g^y * a^z * p^i * q^j * r^k :=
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

private lemma excess {g a p q r : ℕ} (hg : 73 ≤ g) (ha : 73 ≤ a) (hp : 73 ≤ p)
    (hq : p+2 ≤ q) (hr : q+2 ≤ r) (u v w x y z i j k : ℕ) :
    2 * (total g a p q r u v w x y z i j k - 2 * value g a p q r u v w x y z i j k) ≤
      value g a p q r u v w x y z i j k := by
  have hb {m : ℕ} (h : 41 ≤ m) := sigma_bound (b := 40) h
  have hm := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
    (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
      (Nat.mul_le_mul_left (9 * 13) (sigma_bound (p := 5) (b := 4) (by decide) u))
      (hb (m := 41) (by decide) v)) (hb (m := 43) (by decide) w))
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
    (h : w = 1 ∨ x = 1 ∨ y = 1) (tailOne : i = 1 ∨ j = 1 ∨ k = 1) :
    4 ∣ total g a p q r u v w x y z i j k := by
  have hodd {t : ℕ} (ht : Odd t) : 2 ∣ sigmaPE t 1 := by
    rw [Nat.odd_iff] at ht
    change 2 ∣ 1 + t^1
    rw [pow_one]
    omega
  have hd : 2 ∣ sigmaPE 43 w * sigmaPE 61 x * sigmaPE g y := by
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
      (13 * sigmaPE 5 u * sigmaPE 41 v * sigmaPE a z) *
      ((sigmaPE 43 w * sigmaPE 61 x * sigmaPE g y) *
      (sigmaPE p i * sigmaPE q j * sigmaPE r k)) by unfold total; ac_rfl]
  exact dvd_mul_of_dvd_right (Nat.mul_dvd_mul hd hd') _

private lemma divStart {g a p q r u v w x y z i j k : ℕ} (hu : 2 ≤ u) :
    225 ∣ value g a p q r u v w x y z i j k := by
  have hd : 225 ∣ 9 * 5^u := Nat.mul_dvd_mul_left 9 (pow_dvd_pow 5 hu)
  exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
    (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
      hd _) _) _) _) _) _) _) _

/- For an excess of two, the first prime of the remaining five must divide
P. It either occurs twice in P or has successor dividing the divisor sum W. -/
set_option maxRecDepth 4000 in
set_option maxHeartbeats 1000000 in
private lemma table : ∀ j : Fin 67, ∀ i : Fin 36,
    let P := 239476305 + 15153909056 * j.val
    let W := 16 * (15677846 + 992084175 * j.val)
    let g := 73 + i.val
    ¬ g ∣ P ∨ (¬ g^2 ∣ P ∧ ¬ (g+1) ∣ W) := by
  decide +kernel

/-- Multiplying the gap equation by k, the inverse of A modulo m,
recovers the progression of possible products and divisor sums. -/
private lemma recover {A s m k l b c P W : ℕ}
    (hm : s * 16 = 2*m) (hpos : 0 < m) (hk : k*A = 1 + l*m) (hk' : 0 < k)
    (hb : b+k = m) (hc : m*c = A*b + 1)
    (he : s * (16 * W) - 2 * (A * P) = 2) :
    ∃ j : ℕ, P = b + m*j ∧ W = c + A*j := by
  rw [← mul_assoc, hm, mul_assoc] at he
  have eq : m*W = A*P + 1 := by omega
  have inv : m*(k*W) = m*(l*P) + P + k := by
    calc
      _ = k*(m*W) := by ring
      _ = k*(A*P+1) := by rw [eq]
      _ = (k*A)*P+k := by ring
      _ = _ := by rw [hk]; ring
  have low : l*P + 1 ≤ k*W := by
    by_contra! h
    have := Nat.mul_le_mul_left m (show k*W ≤ l*P by omega)
    omega
  obtain ⟨j,hj⟩ := Nat.exists_eq_add_of_le low
  rw [hj, mul_add, mul_add, mul_one] at inv
  have hp : P = b+m*j := by omega
  refine ⟨j,hp,Nat.eq_of_mul_eq_mul_left hpos ?_⟩
  rw [eq, hp, mul_add m, hc]
  ring

private lemma progression {g P W : ℕ} (hg : 73 ≤ g) (hg' : g ≤ 108)
    (hd : 16 ∣ W) (hp : 992084175 * P < 10^21)
    (he : 1894238632 * W - 2 * (992084175 * P) = 2)
    (hgP : g ∣ P) (halt : g^2 ∣ P ∨ g+1 ∣ W) : False := by
  obtain ⟨w, rfl⟩ := hd
  obtain ⟨j,hj,hw⟩ := recover (m := 15153909056) (k := 14914432751) (l := 976406329)
    (b := 239476305) (c := 15677846) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) he
  have hj' : j < 67 := by
    rw [hj] at hp
    clear he
    omega
  have h := table ⟨j,hj'⟩ ⟨g-73,by omega⟩
  change (¬ (73 + (g-73)) ∣ 239476305 + 15153909056*j) ∨
    (¬ (73 + (g-73))^2 ∣ 239476305 + 15153909056*j) ∧
    (¬ (73 + (g-73))+1 ∣ 16 * (15677846 + 992084175*j)) at h
  rw [show 73 + (g-73) = g by omega, ← hj, ← hw] at h
  exact h.elim (fun hn => hn hgP) (fun hs => halt.elim hs.1 hs.2)

private lemma largePrefix {P W : ℕ} (hd : 16 ∣ W) (hp : 24802104375 * P < 10^21)
    (he : 47722592632 * W - 2 * (24802104375 * P) = 2) : False := by
  obtain ⟨w, rfl⟩ := hd
  obtain ⟨j,hj,_⟩ := recover (m := 381780741056) (k := 230329838599) (l := 14963208154)
    (b := 151450902457) (c := 9838896221) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) he
  rw [hj] at hp
  clear he
  omega

/-- The size cutoff permits at most one extra factor in the tail.
The four remaining odd primes supply a factor of 16 in its divisor sum. -/
private lemma sixteen {g a p q r y z i j k : ℕ}
    (og : Odd g) (oa : Odd a) (op : Odd p) (oq : Odd q) (orr : Odd r)
    (hy : 1 ≤ y) (hz : 1 ≤ z) (hi : 1 ≤ i) (hj : 1 ≤ j) (hk : 1 ≤ k)
    (cap : y + z + i + j + k ≤ 6) :
    16 ∣ sigmaPE g y * sigmaPE a z * sigmaPE p i * sigmaPE q j * sigmaPE r k := by
  have two {b e : ℕ} (hb : Odd b) (he : e = 1) : 2 ∣ sigmaPE b e := by
    subst e
    rw [Nat.odd_iff] at hb
    change 2 ∣ 1 + b^1
    rw [pow_one]
    omega
  have four {b c d f e₁ e₂ e₃ e₄ : ℕ}
      (hb : Odd b) (hc : Odd c) (hd : Odd d) (hf : Odd f)
      (h₁ : e₁ = 1) (h₂ : e₂ = 1) (h₃ : e₃ = 1) (h₄ : e₄ = 1) :
      16 ∣ sigmaPE b e₁ * sigmaPE c e₂ * sigmaPE d e₃ * sigmaPE f e₄ :=
    Nat.mul_dvd_mul (Nat.mul_dvd_mul (Nat.mul_dvd_mul (two hb h₁) (two hc h₂))
      (two hd h₃)) (two hf h₄)
  by_cases h₁ : y = 1
  · by_cases h₂ : z = 1
    · by_cases h₃ : i = 1
      · by_cases h₄ : j = 1
        · exact dvd_mul_of_dvd_left (four og oa op oq h₁ h₂ h₃ h₄) _
        · rw [mul_right_comm]
          exact dvd_mul_of_dvd_left (four og oa op orr h₁ h₂ h₃ (by omega)) _
      · rw [mul_right_comm _ (sigmaPE p i), mul_right_comm]
        exact dvd_mul_of_dvd_left (four og oa oq orr h₁ h₂ (by omega) (by omega)) _
    · rw [mul_right_comm _ (sigmaPE a z), mul_right_comm _ (sigmaPE a z), mul_right_comm]
      exact dvd_mul_of_dvd_left (four og op oq orr h₁ (by omega) (by omega) (by omega)) _
  · rw [mul_assoc (sigmaPE g y), mul_assoc (sigmaPE g y), mul_assoc (sigmaPE g y)]
    exact dvd_mul_of_dvd_right (four oa op oq orr (by omega) (by omega) (by omega) (by omega)) _

set_option maxHeartbeats 500000 in
private lemma tail {g a p q r u y z i j k : ℕ}
    (og : Odd g) (oa : Odd a) (op : Odd p) (oq : Odd q) (orr : Odd r)
    (hg : 73 ≤ g) (hga : g+2 ≤ a) (hap : a+2 ≤ p) (hq : p+2 ≤ q) (hr : q+2 ≤ r)
    (hu : u = 2 ∨ u = 4)
    (hy : 1 ≤ y) (hz : 1 ≤ z) (hi : 1 ≤ i) (hj : 1 ≤ j) (hk : 1 ≤ k)
    (bound : value g a p q r u 2 1 1 y z i j k < 10^21)
    (he : total g a p q r u 2 1 1 y z i j k - 2 * value g a p q r u 2 1 1 y z i j k = 2) :
    False := by
  let P := g^y * a^z * p^i * q^j * r^k
  let W := sigmaPE g y * sigmaPE a z * sigmaPE p i * sigmaPE q j * sigmaPE r k
  have hn : value g a p q r u 2 1 1 y z i j k = 9 * 5^u * 41^2 * 43 * 61 * P := by
    unfold value P
    ring
  have ht : total g a p q r u 2 1 1 y z i j k =
      13 * sigmaPE 5 u * sigmaPE 41 2 * sigmaPE 43 1 * sigmaPE 61 1 * W := by
    unfold total W
    ring
  rw [hn] at bound
  rw [hn, ht] at he
  have hp : 992084175 * P < 10^21 := by
    rcases hu with rfl | rfl
    · exact bound
    · change 24802104375 * P < 10^21 at bound
      omega
  have cap : y+z+i+j+k ≤ 6 := by
    have hlow : 73^(y+z+i+j+k) ≤ P := by
      simp only [pow_add]
      exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
        (Nat.pow_le_pow_left hg _) (Nat.pow_le_pow_left (by omega) _))
        (Nat.pow_le_pow_left (by omega) _)) (Nat.pow_le_pow_left (by omega) _))
        (Nat.pow_le_pow_left (by omega) _)
    by_contra! h
    have hh : 73^7 ≤ P := (Nat.pow_le_pow_right (by decide) h).trans hlow
    omega
  have hd : 16 ∣ W := sixteen og oa op oq orr hy hz hi hj hk cap
  rcases hu with rfl | rfl
  · change 1894238632 * W - 2 * (992084175 * P) = 2 at he
    have hg' : g ≤ 108 := by
      by_contra! h
      have hb {m : ℕ} (h : 109 ≤ m) := sigma_bound (b := 108) h
      have hm := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
        (Nat.mul_le_mul (hb (m := g) h y) (hb (m := a) (by omega) z))
        (hb (m := p) (by omega) i)) (hb (m := q) (by omega) j)) (hb (m := r) (by omega) k)
      have hh : 108^5 * W ≤ 109^5 * P := by
        unfold W P
        convert hm using 1 <;> ring
      have hle : 1894238632 * W ≤ 2 * (992084175 * P) := by
        apply Nat.le_of_mul_le_mul_left _ (by decide : 0 < 108^5)
        calc
          _ = 1894238632 * (108^5 * W) := by ring
          _ ≤ 1894238632 * (109^5 * P) := Nat.mul_le_mul_left _ hh
          _ = (1894238632 * 109^5) * P := (mul_assoc _ _ _).symm
          _ ≤ (108^5 * 2 * 992084175) * P := Nat.mul_le_mul_right _ (by decide)
          _ = _ := by ring
      rw [Nat.sub_eq_zero_of_le hle] at he
      contradiction
    have hgP : g ∣ P :=
      dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
        (dvd_mul_of_dvd_left (dvd_pow_self _ (by omega)) _) _) _) _
    apply progression hg hg' hd hp he hgP
    by_cases hy' : y = 1
    · right
      have hgW : g+1 ∣ sigmaPE g y := by rw [hy']; simp [sigmaPE, Nat.add_comm]
      exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
        (dvd_mul_of_dvd_left hgW _) _) _) _
    · left
      exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
        (dvd_mul_of_dvd_left (pow_dvd_pow g (by omega)) _) _) _) _
  · exact largePrefix hd bound he

/-- A factor 3 in the divisor sum excludes both gaps. Without one, 41 must
occur at least twice, leaving very little room for additional prime powers. -/
private lemma caps {g a p q r u v w x y z i j k : ℕ}
    (hg : 73 ≤ g) (hga : g+2 ≤ a) (hap : a+2 ≤ p) (hq : p+2 ≤ q) (hr : q+2 ≤ r)
    (hu : 2 ≤ u) (hv : 1 ≤ v) (hw : 1 ≤ w) (hx : 1 ≤ x)
    (hy : 1 ≤ y) (hz : 1 ≤ z) (hi : 1 ≤ i) (hj : 1 ≤ j) (hk : 1 ≤ k)
    (bound : value g a p q r u v w x y z i j k < 10^21)
    (h3 : ¬ 3 ∣ 13 * sigmaPE 5 u * sigmaPE 41 v * sigmaPE 43 w * sigmaPE 61 x) :
    (u = 2 ∨ u = 4) ∧ v = 2 ∧ w = 1 ∧ x = 1 := by
  have dv : ¬ 3 ∣ sigmaPE 41 v := fun hd => h3
    (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hd _) _) _)
  have hv2 : 2 ≤ v := by
    by_contra! h
    exact dv (by rw [show v = 1 by omega]; decide)
  have low {U V W X : ℕ} (hu' : U ≤ u) (hv' : V ≤ v) (hw' : W ≤ w) (hx' : X ≤ x) :
      9 * 5^U * 41^V * 43^W * 61^X * 73 * 73 * 73 * 73 * 73 < 10^21 := by
    have hl {b e : ℕ} (hb : 73 ≤ b) (he : 1 ≤ e) : 73 ≤ b^e :=
      hb.trans (grows (by omega) he)
    exact lt_of_le_of_lt (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
      (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
        (Nat.mul_le_mul_left 9 (Nat.pow_le_pow_right (by decide) hu'))
        (Nat.pow_le_pow_right (by decide) hv')) (Nat.pow_le_pow_right (by decide) hw'))
        (Nat.pow_le_pow_right (by decide) hx'))
        (hl hg hy)) (hl (by omega) hz)) (hl (by omega) hi)) (hl (by omega) hj))
        (hl (by omega) hk)) bound
  have hu5 : u ≤ 5 := by
    by_contra! h
    exact (not_le_of_gt (low h hv2 hw hx)) (by decide)
  have hv3 : v ≤ 3 := by
    by_contra! h
    exact (not_le_of_gt (low hu h hw hx)) (by decide)
  have hw2 : w ≤ 2 := by
    by_contra! h
    exact (not_le_of_gt (low hu hv2 h hx)) (by decide)
  have hx2 : x ≤ 2 := by
    by_contra! h
    exact (not_le_of_gt (low hu hv2 hw h)) (by decide)
  refine ⟨?_, ?_, ?_, ?_⟩
  · by_contra! h
    have h5 : 3 ∣ sigmaPE 5 u := by
      rcases (show u = 3 ∨ u = 5 by omega) with hh | hh <;> rw [hh] <;> decide
    exact h3 (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
      (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right h5 _) _) _) _)
  · by_contra h
    exact dv (by rw [show v = 3 by omega]; decide)
  · by_contra h
    have h43 : 3 ∣ sigmaPE 43 w := by rw [show w = 2 by omega]; decide
    exact h3 (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right h43 _) _)
  · by_contra h
    have h61 : 3 ∣ sigmaPE 61 x := by rw [show x = 2 by omega]; decide
    exact h3 (dvd_mul_of_dvd_right h61 _)

private lemma excluded {g a p q r u v w x y z i j k : ℕ}
    (pg : g.Prime) (pa : a.Prime) (pp : p.Prime) (pq : q.Prime) (pr : r.Prime)
    (og : Odd g) (oa : Odd a) (op : Odd p) (oq : Odd q) (orr : Odd r)
    (hg : 73 ≤ g) (hga : g+2 ≤ a) (hap : a+2 ≤ p) (hq : p+2 ≤ q) (hr : q+2 ≤ r)
    (hu : 2 ≤ u) (hv : 1 ≤ v) (hw : 1 ≤ w) (hx : 1 ≤ x)
    (hy : 1 ≤ y) (hz : 1 ≤ z) (hi : 1 ≤ i) (hj : 1 ≤ j) (hk : 1 ≤ k)
    (bound : value g a p q r u v w x y z i j k < 10^21) :
    let n := value g a p q r u v w x y z i j k
    let t := total g a p q r u v w x y z i j k
    t - 2*n ≠ 2 ∧ t - 2*n ≠ 22 := by
  intro n t
  by_cases h3 : 3 ∣ 13 * sigmaPE 5 u * sigmaPE 41 v * sigmaPE 43 w * sigmaPE 61 x
  · have hs : 3 ∣ t :=
      dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
        (dvd_mul_of_dvd_left h3 _) _) _) _) _
    have hd3 : 3 ∣ n := dvd_trans (by decide : 3 ∣ 225) (divStart hu)
    have hd := Nat.dvd_sub hs (dvd_mul_of_dvd_right hd3 2)
    exact ⟨fun e => (by decide : ¬ 3 ∣ 2) (e ▸ hd), fun e => (by decide : ¬ 3 ∣ 22) (e ▸ hd)⟩
  obtain ⟨hu', rfl, rfl, rfl⟩ := caps hg hga hap hq hr hu hv hw hx hy hz hi hj hk bound h3
  constructor
  · exact tail og oa op oq orr hg hga hap hq hr hu' hy hz hi hj hk bound
  · have h11 : Nat.Prime 11 := by decide
    have dn : ¬ 11 ∣ n := by
      have base : ¬ 11 ∣ 9 * 5^u * 41^2 * 43^1 * 61^1 := by
        rcases hu' with rfl | rfl <;> decide
      exact ndvd_mul2 h11 (ndvd_mul2 h11 (ndvd_mul2 h11 (ndvd_mul2 h11
        (ndvd_mul2 h11 base (ndvd_pow h11 pg (by omega))) (ndvd_pow h11 pa (by omega)))
        (ndvd_pow h11 pp (by omega))) (ndvd_pow h11 pq (by omega))) (ndvd_pow h11 pr (by omega))
    have dt : 11 ∣ t := by
      have h43 : 11 ∣ sigmaPE 43 1 := by decide
      exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
        (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
        (dvd_mul_of_dvd_right h43 _) _) _) _) _) _) _
    omega

set_option maxHeartbeats 600000 in
theorem notWeird {g a p q r u v w x y z i j k : ℕ}
    (py : g.Prime) (pa : a.Prime) (pp : p.Prime) (pq : q.Prime) (pr : r.Prime)
    (og : Odd g) (oa : Odd a) (op : Odd p) (oq : Odd q) (orr : Odd r)
    (hg : 73 ≤ g) (hga : g+2 ≤ a) (ha : 73 ≤ a) (hp : 73 ≤ p) (hap : a+2 ≤ p) (hq : p+2 ≤ q) (hr : q+2 ≤ r)
    (hu : 2 ≤ u) (hv : 1 ≤ v) (hw : 1 ≤ w) (hx : 1 ≤ x) (hy : 1 ≤ y)
    (hz : 1 ≤ z) (hi : 1 ≤ i) (hj : 1 ≤ j) (hk : 1 ≤ k)
    (bound : value g a p q r u v w x y z i j k < 10^21)
    (weird : (value g a p q r u v w x y z i j k).Weird) : False := by
  have pu : Nat.Prime 5 := by decide
  have pv : Nat.Prime 41 := by decide
  have pw : Nat.Prime 43 := by decide
  have px : Nat.Prime 61 := by decide
  have hnv : ¬ 41 ∣ 9 * 5^u :=
    ndvd_mul2 pv (by decide) (ndvd_pow pv pu (by decide))
  have hnw : ¬ 43 ∣ 9 * 5^u * 41^v :=
    ndvd_mul2 pw (ndvd_mul2 pw (by decide) (ndvd_pow pw pu (by decide)))
      (ndvd_pow pw pv (by decide))
  have hnx : ¬ 61 ∣ 9 * 5^u * 41^v * 43^w :=
    ndvd_mul2 px (ndvd_mul2 px (ndvd_mul2 px (by decide)
      (ndvd_pow px pu (by decide))) (ndvd_pow px pv (by decide))) (ndvd_pow px pw (by decide))
  have hbase {b : ℕ} (pb : b.Prime) (hb : 73 ≤ b) : ¬ b ∣ 9 * 5^u * 41^v * 43^w * 61^x := by
    have hd : ¬ b ∣ 9 := fun h => by have := Nat.le_of_dvd (by decide : 0 < 9) h; omega
    exact ndvd_mul2 pb (ndvd_mul2 pb (ndvd_mul2 pb (ndvd_mul2 pb hd (ndvd_pow pb pu (by omega)))
      (ndvd_pow pb pv (by omega))) (ndvd_pow pb pw (by omega))) (ndvd_pow pb px (by omega))
  have hny := hbase py hg
  have hna : ¬ a ∣ 9 * 5^u * 41^v * 43^w * 61^x * g^y :=
    ndvd_mul2 pa (hbase pa (by omega)) (ndvd_pow pa py (by omega))
  have hnew {b : ℕ} (pb : b.Prime) (hb : 73 ≤ b) (hab : a < b) :
      ¬ b ∣ 9 * 5^u * 41^v * 43^w * 61^x * g^y * a^z :=
    ndvd_mul2 pb (ndvd_mul2 pb (hbase pb (by omega)) (ndvd_pow pb py (by omega)))
      (ndvd_pow pb pa (by omega))
  have hnp := hnew pp hp (by omega)
  have hnq : ¬ q ∣ 9 * 5^u * 41^v * 43^w * 61^x * g^y * a^z * p^i :=
    ndvd_mul2 pq (hnew pq (by omega) (by omega)) (ndvd_pow pq pp (by omega))
  have hnr : ¬ r ∣ 9 * 5^u * 41^v * 43^w * 61^x * g^y * a^z * p^i * q^j :=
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
      have hs4 : 4 ∣ t := totalDiv og op oq orr h1 h2
      have hodd : Odd n := by
        unfold n value
        exact (((((((((show Odd (9 : ℕ) by decide).mul (show Odd (5 : ℕ) by decide).pow).mul
          (show Odd (41 : ℕ) by decide).pow).mul (show Odd (43 : ℕ) by decide).pow).mul
          (show Odd (61 : ℕ) by decide).pow).mul og.pow).mul
          oa.pow).mul op.pow).mul oq.pow).mul orr.pow
      rw [Nat.odd_iff] at hodd
      have hex := excluded py pa pp pq pr og oa op oq orr hg hga hap hq hr
        hu hv hw hx hy hz hi hj hk bound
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

end OddWeird41x43x61From73

theorem OMA.solution : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H4_R1_H1_R3_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1.H2 := by
  unfold OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H4_R1_H1_R3_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1.H2
  intro closes xs ys hm _
  obtain ⟨hx, hy, hlen⟩ := hm
  rcases xs with _ | ⟨⟨c,b⟩, _ | ⟨⟨d,u⟩, _ | ⟨⟨e,v⟩, _ | ⟨⟨m,w⟩, _ |
    ⟨⟨f,x⟩, _ | ⟨s,ss⟩⟩⟩⟩⟩⟩ <;> simp at hx
  obtain ⟨⟨-, rfl, -, hb⟩, ⟨-, rfl, hu⟩, ⟨-, rfl, hv⟩, ⟨-, rfl, hw⟩, ⟨-, rfl, hx'⟩⟩ := hx
  subst b
  rcases ys with _ | ⟨⟨g,y⟩, _ | ⟨⟨a,z⟩, _ | ⟨⟨p,i⟩, _ | ⟨⟨q,j⟩, _ |
    ⟨⟨r,k⟩, _ | ⟨s,ss⟩⟩⟩⟩⟩⟩ <;> simp at hlen
  simp only [List.foldr_cons, List.foldr_nil] at hy
  obtain ⟨hg, -, pg, og, hy', ⟨ha, -, pa, oa, hz, ⟨hp, -, pp, op, hi,
    ⟨hq, -, pq, oq, hj, ⟨hr, -, pr, orr, hk, -⟩⟩⟩⟩⟩ := hy
  suffices h : ∀ N : ℕ, N = OddWeird41x43x61From73.value g a p q r u v w x y z i j k →
      N < 10^21 → N.Weird → (∀ d ∈ N.properDivisors, d.Deficient) → False by
    exact h _ (by simp only [OddWeird41x43x61From73.value, List.cons_append, List.nil_append, List.map_cons,
      List.map_nil, List.prod_cons, List.prod_nil]; ring)
  rintro N rfl hN hweird _
  exact OddWeird41x43x61From73.notWeird pg pa pp pq pr og oa op oq orr hg ha
    (by omega) (by omega) hp hq hr hu hv hw hx' hy' hz hi hj hk hN hweird
