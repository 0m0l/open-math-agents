import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H4_R1_H1_R3_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1
import Mathlib

/-!
# Seven further primes after 3² · 5ᵘ · 41ᵛ

Credit: @sturdy4days. This is a special case of Wenjie Fang’s Theorem 1.1
(https://arxiv.org/abs/2207.12906).

The second hypothesis of @AndrewRegnier’s #262525 has two clauses.
One begins the next seven prime powers at 55. The other fixes 53
then has six primes starting at 63. Both follow from the common
lower bound 53, covering the further splits #279659 and #279683.

Let D = σ(n) − 2n. Two prime factors have exponent one by the size
bound, so D is 2 modulo 4. The divisors of 225 pay every such excess
below 40 except 2 and 22. For larger excesses we extend a subset-sum
interval for 9 · 5ᵘ · 41ᵛ through all seven remaining prime powers.
Abundance forces the first new prime below 110, which suffices to
start the extensions. The complementary proper divisors sum to n.

For the exceptions, 3 does not divide σ(n). This and the size bound
give v = 2 and u ∈ {2,4,6}, with at most one extra exponent among
the seven remaining primes. Let c and f be the first two. Write A for
the product through f, W = σ(A), P = n/A, Q = σ(P) and d = D/2.
Then WQ = 2AP+2d. At least four of the five last primes have exponent
one, so 16 ∣ Q and AP ≡ −d modulo 8W.

The certificate checks a residue h with Ah ≡ −1 for each admissible
prefix, or rules the prefix out by a common factor. Enumerate the
possible progression indices using AP < 10²¹. Since 3 ∤ P and one of
the next two primes t has exponent one, we require t ∣ P and 8(t+1) ∣ Q.
The size bound gives t < 265. The tests below exclude every row.

This adapts @sturdy4days’ interval and complement arguments from
receipts 96564, 96588, 96450 and 96288 and @tic-top’s 311 case.
The modular argument builds on our work with prefix 3³ · 7 · 13.
Source: proofs/Erdos470.erdos_470.variants.odd_weird_10_pow_21.R1.H1.R2.H3.R1.H3.R2.H4.R1.H1.R1.H4.R1.H3.R1.H2.R1.H2.R1.H1.lean
-/

namespace SevenAfterFortyOne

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

private def value (c f g a p q r u v w x y z i j k : ℕ) : ℕ :=
  9 * 5^u * 41^v * c^w * f^x * g^y * a^z * p^i * q^j * r^k

private def total (c f g a p q r u v w x y z i j k : ℕ) : ℕ :=
  13 * sigmaPE 5 u * sigmaPE 41 v * sigmaPE c w * sigmaPE f x * sigmaPE g y *
    sigmaPE a z * sigmaPE p i * sigmaPE q j * sigmaPE r k

private lemma grows {a b : ℕ} (ha : 0 < a) (h : 1 ≤ b) : a ≤ a^b := by
  simpa using Nat.pow_le_pow_right ha h

private lemma low {c f g a p q r u v w x y z i j k : ℕ}
    (hc : 53 ≤ c) (hf : c+2 ≤ f) (hg : f+2 ≤ g) (ha : g+2 ≤ a) (hp : a+2 ≤ p)
    (hq : p+2 ≤ q) (hr : q+2 ≤ r)
    (bound : value c f g a p q r u v w x y z i j k < 10^21)
    {A B C D E F G H I : ℕ} (hu : A ≤ u) (hv : B ≤ v) (hw : C ≤ w)
    (hx : D ≤ x) (hy : E ≤ y) (hz : F ≤ z) (hi : G ≤ i) (hj : H ≤ j) (hk : I ≤ k) :
    9 * 5^A * 41^B * 53^C * 55^D * 57^E * 59^F * 61^G * 63^H * 65^I < 10^21 := by
  have sq {o t s m : ℕ} (ho : m ≤ o) (hm : 0 < m) (hs : s ≤ t) : m^s ≤ o^t :=
    (Nat.pow_le_pow_left ho _).trans (Nat.pow_le_pow_right (by omega) hs)
  exact lt_of_le_of_lt (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
    (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
      (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) hu))
      (Nat.pow_le_pow_right (by decide) hv)) (sq hc (by decide) hw))
      (sq (m := 55) (by omega) (by decide) hx)) (sq (m := 57) (by omega) (by decide) hy))
    (sq (m := 59) (by omega) (by decide) hz)) (sq (m := 61) (by omega) (by decide) hi))
    (sq (m := 63) (by omega) (by decide) hj)) (sq (m := 65) (by omega) (by decide) hk)) bound

set_option maxHeartbeats 650000 in
private lemma sizes {c f g a p q r u v w x y z i j k : ℕ}
    (hc : 53 ≤ c) (small : c < 110) (hf : c+2 ≤ f) (hg : f+2 ≤ g) (ha : g+2 ≤ a) (hp : a+2 ≤ p)
    (hq : p+2 ≤ q) (hr : q+2 ≤ r)
    (hu : 2 ≤ u) (hv : 1 ≤ v) (hw : 1 ≤ w) (hx : 1 ≤ x) (hy : 1 ≤ y)
    (hz : 1 ≤ z) (hi : 1 ≤ i) (hj : 1 ≤ j) (hk : 1 ≤ k)
    (bound : value c f g a p q r u v w x y z i j k < 10^21) :
    u ≤ 8 ∧ v ≤ 3 ∧ w ≤ 3 ∧ (w = 1 ∨ x = 1 ∨ y = 1) ∧ (i = 1 ∨ j = 1 ∨ k = 1) ∧
    80 * (c+1) ≤ 9 * 5^u * 41^v ∧
    80 * (f+1) ≤ 9 * 5^u * 41^v * c^w ∧
    80 * (g+1) ≤ 9 * 5^u * 41^v * c^w * f^x ∧
    80 * (a+1) ≤ 9 * 5^u * 41^v * c^w * f^x * g^y ∧
    80 * (p+1) ≤ 9 * 5^u * 41^v * c^w * f^x * g^y * a^z ∧
    80 * (q+1) ≤ 9 * 5^u * 41^v * c^w * f^x * g^y * a^z * p^i ∧
    80 * (r+1) ≤ 9 * 5^u * 41^v * c^w * f^x * g^y * a^z * p^i * q^j := by
  have cut := @low c f g a p q r u v w x y z i j k hc hf hg ha hp hq hr bound
  unfold value at bound
  have hf' : f ≤ f^x := grows (by omega) hx
  have hg' : g ≤ g^y := grows (by omega) hy
  have ha' : a ≤ a^z := grows (by omega) hz
  have hp' : p ≤ p^i := grows (by omega) hi
  have hq' : q ≤ q^j := grows (by omega) hj
  have hr' : r ≤ r^k := grows (by omega) hk
  have hd : 225 * 41 ≤ 9 * 5^u * 41^v :=
    Nat.mul_le_mul (Nat.mul_le_mul_left 9 (Nat.pow_le_pow_right (by decide : 0 < 5) hu))
      (grows (by decide) hv)
  have he : 225 * 41 * 53 ≤ 9 * 5^u * 41^v * c^w :=
    Nat.mul_le_mul hd (hc.trans (grows (by omega) hw))
  have hs : 225 * 41 * 53 * 53 ≤ 9 * 5^u * 41^v * c^w * f^x :=
    Nat.mul_le_mul he (by omega)
  have hA : 1100000000 ≤ 9 * 5^u * 41^v * c^w * f^x * g^y := calc
    _ ≤ 225 * 41 * 53 * 53 * 53 := by decide
    _ ≤ _ := Nat.mul_le_mul hs (by omega)
  have hB : 1100000000 * 53 ≤ 9 * 5^u * 41^v * c^w * f^x * g^y * a^z :=
    Nat.mul_le_mul hA (by omega)
  have hC : 1100000000 * 53 * 53 ≤ 9 * 5^u * 41^v * c^w * f^x * g^y * a^z * p^i :=
    Nat.mul_le_mul hB (by omega)
  have hD : 1100000000 * 53 * 53 * 53 ≤
      9 * 5^u * 41^v * c^w * f^x * g^y * a^z * p^i * q^j :=
    Nat.mul_le_mul hC (by omega)
  refine ⟨?_, ?_, ?_, ?_, ?_, by omega, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · by_contra! h
    exact (not_le_of_gt (cut h hv hw hx hy hz hi hj hk)) (by decide)
  · by_contra! h
    exact (not_le_of_gt (cut hu h hw hx hy hz hi hj hk)) (by decide)
  · by_contra! h
    exact (not_le_of_gt (cut hu hv h hx hy hz hi hj hk)) (by decide)
  · by_contra! h
    exact (not_le_of_gt (cut hu hv (show 2 ≤ w by omega) (show 2 ≤ x by omega)
      (show 2 ≤ y by omega) hz hi hj hk)) (by decide)
  · by_contra! h
    exact (not_le_of_gt (cut hu hv hw hx hy hz (show 2 ≤ i by omega)
      (show 2 ≤ j by omega) (show 2 ≤ k by omega))) (by decide)
  · by_contra! h
    have h1 : 225 * 41 * 53 * 1000 * 1000 * 1000 * 1000 * 1000 * 1000 ≤
        9 * 5^u * 41^v * c^w * f^x * g^y * a^z * p^i * q^j * r^k :=
      Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
        (Nat.mul_le_mul he (by omega)) (by omega)) (by omega)) (by omega)) (by omega)) (by omega)
    omega
  · by_contra! h
    have h1 : 225 * 41 * 53 * 53 * 10000 * 10000 * 10000 * 10000 * 10000 ≤
        9 * 5^u * 41^v * c^w * f^x * g^y * a^z * p^i * q^j * r^k :=
      Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
        (Nat.mul_le_mul hs (by omega)) (by omega)) (by omega)) (by omega)) (by omega)
    omega
  · by_contra! h
    have h1 : 1100000000 * 1000000 * 1000000 * 1000000 * 1000000 ≤
        9 * 5^u * 41^v * c^w * f^x * g^y * a^z * p^i * q^j * r^k :=
      Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
        hA (by omega)) (by omega)) (by omega)) (by omega)
    omega
  · by_contra! h
    have h1 : 1100000000 * 53 * 1000000 * 1000000 * 1000000 ≤
        9 * 5^u * 41^v * c^w * f^x * g^y * a^z * p^i * q^j * r^k :=
      Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul hB (by omega)) (by omega)) (by omega)
    omega
  · by_contra! h
    have h1 : 1100000000 * 53 * 53 * 1000000 * 1000000 ≤
        9 * 5^u * 41^v * c^w * f^x * g^y * a^z * p^i * q^j * r^k :=
      Nat.mul_le_mul (Nat.mul_le_mul hC (by omega)) (by omega)
    omega
  · by_contra! h
    have h1 : 1100000000 * 53 * 53 * 53 * 10000000 ≤
        9 * 5^u * 41^v * c^w * f^x * g^y * a^z * p^i * q^j * r^k :=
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

private lemma excess {c f g a p q r : ℕ} (hc : 53 ≤ c) (hf : c+2 ≤ f) (hg : f+2 ≤ g) (ha : g+2 ≤ a) (hp : a+2 ≤ p)
    (hq : p+2 ≤ q) (hr : q+2 ≤ r) (u v w x y z i j k : ℕ) :
    2 * (total c f g a p q r u v w x y z i j k - 2 * value c f g a p q r u v w x y z i j k) ≤
      value c f g a p q r u v w x y z i j k := by
  have hb {m : ℕ} (h : 41 ≤ m) := sigma_bound (b := 40) h
  have hm := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
    (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
      (Nat.mul_le_mul_left (9 * 13) (sigma_bound (p := 5) (b := 4) (by decide) u))
      (hb (m := 41) (by decide) v)) (hb (m := c) (by omega) w))
      (hb (m := f) (by omega) x)) (hb (m := g) (by omega) y))
      (hb (m := a) (by omega) z)) (hb (m := p) (by omega) i))
      (hb (m := q) (by omega) j)) (hb (m := r) (by omega) k)
  have he : 9 * 4 * 40^8 * total c f g a p q r u v w x y z i j k ≤
      13 * 5 * 41^8 * value c f g a p q r u v w x y z i j k := by
    unfold total value
    convert hm using 1 <;> ring
  norm_num at he
  omega

/-- Two different primes with exponent one supply two factors of 2. -/
private lemma totalDiv {c f g a p q r u v w x y z i j k : ℕ}
    (oc : Odd c) (ofx : Odd f) (og : Odd g) (op : Odd p) (oq : Odd q) (orr : Odd r)
    (h : w = 1 ∨ x = 1 ∨ y = 1) (tailOne : i = 1 ∨ j = 1 ∨ k = 1) :
    4 ∣ total c f g a p q r u v w x y z i j k := by
  have hodd {t : ℕ} (ht : Odd t) : 2 ∣ sigmaPE t 1 := by
    rw [Nat.odd_iff] at ht
    change 2 ∣ 1 + t^1
    rw [pow_one]
    omega
  have hd : 2 ∣ sigmaPE c w * sigmaPE f x * sigmaPE g y := by
    rcases h with rfl | rfl | rfl
    · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (hodd oc) _) _
    · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (hodd ofx) _) _
    · exact dvd_mul_of_dvd_right (hodd og) _
  have hd' : 2 ∣ sigmaPE p i * sigmaPE q j * sigmaPE r k := by
    rcases tailOne with rfl | rfl | rfl
    · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (hodd op) _) _
    · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (hodd oq) _) _
    · exact dvd_mul_of_dvd_right (hodd orr) _
  rw [show total c f g a p q r u v w x y z i j k =
      (13 * sigmaPE 5 u * sigmaPE 41 v * sigmaPE a z) *
      ((sigmaPE c w * sigmaPE f x * sigmaPE g y) *
      (sigmaPE p i * sigmaPE q j * sigmaPE r k)) by unfold total; ac_rfl]
  exact dvd_mul_of_dvd_right (Nat.mul_dvd_mul hd hd') _

private lemma divStart {c f g a p q r u v w x y z i j k : ℕ} (hu : 2 ≤ u) :
    225 ∣ value c f g a p q r u v w x y z i j k := by
  have hd : 225 ∣ 9 * 5^u := Nat.mul_dvd_mul_left 9 (pow_dvd_pow 5 hu)
  exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
    (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
      hd _) _) _) _) _) _) _) _

private def primes : List ℕ :=
  [53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113,
   127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197,
   199, 211, 223, 227, 229, 233, 239, 241, 251, 257, 263]

private def composite (x : ℕ) : Bool :=
  [2,3,5,7,11,13,17,19,23,29,31].any fun d =>
    Nat.blt 1 d && Nat.blt d x && x%d == 0

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private def complete : PLift
    ((List.range 265).all (fun x =>
      Nat.blt x 53 || composite x || primes.any (fun d => x == d)) = true) :=
  ⟨by decide +kernel⟩

private lemma inPrimes {x : ℕ} (px : x.Prime) (low : 53 ≤ x) (hi : x < 265) :
    x ∈ primes := by
  have h := List.all_eq_true.mp complete.down x (List.mem_range.mpr hi)
  have good : ¬ composite x = true := by
    intro hc
    obtain ⟨d,_,hd⟩ := List.any_eq_true.mp hc
    simp only [Bool.and_eq_true,Nat.blt_eq,beq_iff_eq] at hd
    have div : d ∣ x := Nat.dvd_of_mod_eq_zero hd.2
    have eq := (Nat.dvd_prime px).mp div
    omega
  rw [Bool.or_eq_true,Bool.or_eq_true,Nat.blt_eq] at h
  obtain ⟨d,mem,e⟩ := List.any_eq_true.mp (h.resolve_left (not_or.mpr ⟨not_lt_of_ge low,good⟩))
  rwa [beq_iff_eq.mp e]

private def residue (a : ℕ) : ℕ :=
  (if a ≤ 5539861575 then (if a ≤ 3483830475 then (if a ≤ 2458084275 then (if a ≤ 1849898475 then (if a ≤ 1545805575 then 15143109897 else
  (if a ≤ 1684235925 then 2830266915 else 4871419901)) else
  (if a ≤ 2237957325 then 9408699835 else
  (if a ≤ 2376387675 then 23105027245 else 26766473925))) else
  (if a ≤ 2843873775 then (if a ≤ 2610130725 then 3049151571 else
  (if a ≤ 2678211225 then 19197210135 else 39614018801)) else
  (if a ≤ 2930109075 then 9171258469 else
  (if a ≤ 3218316525 then 9920593691 else 51560466589)))) else
  (if a ≤ 4169174175 then (if a ≤ 3778845975 then (if a ≤ 3506523975 then 22702507401 else
  (if a ≤ 3622260825 then 11433214519 else 43689683929)) else
  (if a ≤ 3826502325 then 13547071587 else
  (if a ≤ 3978548775 then 2366105705 else 1214132513))) else
  (if a ≤ 4586734575 then (if a ≤ 4175982225 then 25367954223 else
  (if a ≤ 4334836725 then 8519799971 else 1518110449)) else
  (if a ≤ 4947561225 then (if a ≤ 4659353775 then 48224276913 else 67422629063) else
  (if a ≤ 4997486925 then 49173530971 else 62507952649))))) else
  (if a ≤ 66955280625 then (if a ≤ 46247461875 then (if a ≤ 6116276475 then (if a ≤ 5759988525 then 72934706395 else
  (if a ≤ 5882533425 then 28486410543 else 81842797773)) else
  (if a ≤ 38645139375 then 372268453681 else
  (if a ≤ 42105898125 then 614575337147 else 554592484293))) else
  (if a ≤ 61452106875 then (if a ≤ 55948933125 then 246220747667 else
  (if a ≤ 59409691875 then 209132689973 else 274527685709)) else
  (if a ≤ 64808475525 then 952351985363 else
  (if a ≤ 65253268125 then 191273326155 else 106547219663)))) else
  (if a ≤ 96111889425 then (if a ≤ 77557683825 then (if a ≤ 71096844375 then 339840797849 else
  (if a ≤ 71183079675 then 857571910509 else 509096356399)) else
  (if a ≤ 80312674725 then 75040057283 else
  (if a ≤ 88212282075 then 793470948109 else 255094304207))) else
  (if a ≤ 127744359075 then (if a ≤ 103056100425 then 1046176419943 else
  (if a ≤ 116304565725 then 944843120971 else 1633455744565)) else
  (if a ≤ 158941113525 then (if a ≤ 139184152425 then 593432680999 else 2234730839459) else
  (if a ≤ 174574665675 then 2559547327101 else 1256112732959))))))

private def fixedN (u w x c f : ℕ) : ℕ := 9 * 5^u * 41^2 * c^w * f^x

private def fixedS (u w x c f : ℕ) : ℕ :=
  13 * sigmaPE 5 u * sigmaPE 41 2 * sigmaPE c w * sigmaPE f x

private def row (f a w d j : ℕ) : Bool :=
  let m := 8*w
  let P := (d*residue a)%m + m*j
  let Q := (2*a*P+2*d)/w
  P%3 == 0 || primes.all fun g => Nat.ble g f || P%g != 0 || Q%((g+1)*8) != 0

private def valid (f a w d : ℕ) : Bool :=
  let m := 8*w
  d % Nat.gcd a m != 0 || ((a * residue a + 1)%m == 0 &&
    (List.range (10^21/(a*m)+1)).all (row f a w d))

private def checkPair (u w x c f : ℕ) : Bool :=
  let a := fixedN u w x c f
  decide (10^21 ≤ a*f^5) || [1,11].all (valid f a (fixedS u w x c f))

private def checkFirst (c : ℕ) : Bool :=
  Nat.ble 110 c || primes.all fun f =>
    Nat.ble f c || [2,4,6].all fun u =>
      checkPair u 1 1 c f && checkPair u 1 2 c f && checkPair u 2 1 c f

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private def certified : PLift (primes.all checkFirst = true) :=
  ⟨by decide +kernel⟩

private lemma lookup {c f u w x d : ℕ}
    (mc : c ∈ primes) (mf : f ∈ primes) (hc : c < 110) (hf : c < f)
    (hu : u = 2 ∨ u = 4 ∨ u = 6) (hw : 1 ≤ w) (hx : 1 ≤ x) (sum : w+x ≤ 3)
    (hd : d = 1 ∨ d = 11) (small : fixedN u w x c f*f^5 < 10^21) :
    valid f (fixedN u w x c f) (fixedS u w x c f) d = true := by
  have first := List.all_eq_true.mp certified.down _ mc
  rw [checkFirst,Bool.or_eq_true,Nat.ble_eq] at first
  have second := List.all_eq_true.mp (first.resolve_left (not_le_of_gt hc)) _ mf
  rw [Bool.or_eq_true,Nat.ble_eq] at second
  have um : u ∈ [2,4,6] := by simp only [List.mem_cons,List.not_mem_nil,or_false]; exact hu
  have tests := List.all_eq_true.mp (second.resolve_left (not_le_of_gt hf)) _ um
  simp only [Bool.and_eq_true] at tests
  have tab : checkPair u w x c f = true := by
    rcases (show (w = 1 ∧ x = 1) ∨ (w = 1 ∧ x = 2) ∨ (w = 2 ∧ x = 1) by omega) with
      ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · exact tests.1.1
    · exact tests.1.2
    · exact tests.2
  simp only [checkPair,Bool.or_eq_true,decide_eq_true_eq] at tab
  have dm : d ∈ [1,11] := by simp only [List.mem_cons,List.not_mem_nil,or_false]; exact hd
  exact List.all_eq_true.mp (tab.resolve_left (not_le_of_gt small)) _ dm

private lemma congruent {a m P h d : ℕ} (e : m ∣ a*P+d)
    (ok : m ∣ a*h+1) : (d*h)%m = P%m := by
  have h₁ : m ∣ a*h*P+d*h := by
    rw [show a*h*P+d*h = (a*P+d)*h by ring]
    exact dvd_mul_of_dvd_left e _
  have h₂ : m ∣ a*h*P+P := by
    rw [show a*h*P+P = (a*h+1)*P by ring]
    exact dvd_mul_of_dvd_left ok _
  exact Nat.ModEq.add_left_cancel' _ (h₁.modEq_zero_nat.trans h₂.modEq_zero_nat.symm)

private lemma reject {f P Q g a w d : ℕ} (tab : valid f a w d = true)
    (ha : 0 < a) (hw : 0 < w) (bound : a*P < 10^21) (eq : w*Q = 2*a*P+2*d)
    (even : 16 ∣ Q) (nz : ¬ 3 ∣ P)
    (mem : g ∈ primes) (gt : f < g) (hp : g ∣ P) (hq : (g+1)*8 ∣ Q) : False := by
  let m := 8*w
  have e : m ∣ a*P+d := by
    obtain ⟨z,hz⟩ := even
    refine ⟨z, ?_⟩
    apply Nat.eq_of_mul_eq_mul_left (by decide : 0 < 2)
    calc
      _ = w*Q := by rw [eq]; ring
      _ = 2*(m*z) := by rw [hz]; unfold m; ring
  have gc : Nat.gcd a (8*w) ∣ d := by
    have dl : Nat.gcd a m ∣ a*P+d := dvd_trans (Nat.gcd_dvd_right _ _) e
    exact (Nat.dvd_add_iff_right (dvd_mul_of_dvd_left (Nat.gcd_dvd_left a m) P)).mpr dl
  simp only [valid,Nat.mod_eq_zero_of_dvd gc,bne_self_eq_false,Bool.false_or,
    Bool.and_eq_true,beq_iff_eq] at tab
  have h := congruent e (Nat.dvd_of_mod_eq_zero tab.1)
  let j := P/m
  have hj : j < 10^21/(a*m)+1 := by
    apply Nat.lt_succ_of_le
    apply (Nat.le_div_iff_mul_le (by unfold m; positivity : 0 < a*m)).2
    calc
      _ = a*(m*j) := by ring
      _ ≤ a*P := Nat.mul_le_mul_left _ (Nat.mul_div_le _ _)
      _ ≤ _ := bound.le
  have hP : (d*residue a)%m + m*j = P := by rw [h]; exact Nat.mod_add_div _ _
  have hQ : (2*a*P+2*d)/w = Q := by rw [← eq, Nat.mul_div_cancel_left _ hw]
  have test := List.all_eq_true.mp tab.2 j (List.mem_range.mpr hj)
  unfold row at test
  dsimp only at test
  rw [hP,hQ,Bool.or_eq_true,beq_iff_eq] at test
  have ht := List.all_eq_true.mp (test.resolve_left (fun h => nz (Nat.dvd_of_mod_eq_zero h))) g mem
  rw [Nat.mod_eq_zero_of_dvd hp,Nat.mod_eq_zero_of_dvd hq] at ht
  simp only [bne_self_eq_false,Bool.or_false,Nat.ble_eq] at ht
  exact (not_le_of_gt gt) ht

private lemma firstSmall {c f g a p q r u v w x y z i j k : ℕ}
    (hf : c+2 ≤ f) (hg : f+2 ≤ g) (ha : g+2 ≤ a) (hp : a+2 ≤ p)
    (hq : p+2 ≤ q) (hr : q+2 ≤ r)
    (hab : 2*value c f g a p q r u v w x y z i j k <
      total c f g a p q r u v w x y z i j k) : c < 110 := by
  by_contra! hc
  have hb {m : ℕ} (h : 110 ≤ m) := sigma_bound (b := 109) h
  have hm := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
    (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
      (Nat.mul_le_mul_left (9 * 13) (sigma_bound (p := 5) (b := 4) (by decide) u))
      (sigma_bound (p := 41) (b := 40) (by decide) v)) (hb (m := c) hc w))
      (hb (m := f) (by omega) x)) (hb (m := g) (by omega) y))
      (hb (m := a) (by omega) z)) (hb (m := p) (by omega) i))
      (hb (m := q) (by omega) j)) (hb (m := r) (by omega) k)
  have he : 9 * 4 * 40 * 109^7 * total c f g a p q r u v w x y z i j k ≤
      13 * 5 * 41 * 110^7 * value c f g a p q r u v w x y z i j k := by
    unfold total value
    convert hm using 1 <;> ring
  norm_num at he
  omega

private lemma tailBound {c f g a p q r u v w x y z i j k : ℕ}
    (hc : 53 ≤ c) (hf : c+2 ≤ f) (hg : f+2 ≤ g) (ha : g+2 ≤ a) (hp : a+2 ≤ p)
    (hq : p+2 ≤ q) (hr : q+2 ≤ r) (hu : 2 ≤ u) (hv : 2 ≤ v)
    (bound : value c f g a p q r u v w x y z i j k < 10^21) :
    w+x+y+z+i+j+k ≤ 8 := by
  have cut : 225 * 41^2 * 53^(w+x+y+z+i+j+k) < 10^21 := by
    simp only [pow_add, ← Nat.mul_assoc]
    exact lt_of_le_of_lt (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
      (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
        (Nat.mul_le_mul_left 9 (Nat.pow_le_pow_right (by decide : 0 < 5) hu))
        (Nat.pow_le_pow_right (by decide : 0 < 41) hv)) (Nat.pow_le_pow_left hc _))
        (Nat.pow_le_pow_left (by omega) _)) (Nat.pow_le_pow_left (by omega) _))
      (Nat.pow_le_pow_left (by omega) _)) (Nat.pow_le_pow_left (by omega) _))
      (Nat.pow_le_pow_left (by omega) _)) (Nat.pow_le_pow_left (by omega) _)) bound
  by_contra! h
  exact (not_le_of_gt cut) (le_trans (by decide : 10^21 ≤ 225 * 41^2 * 53^9)
    (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) h)))

private lemma twice {x : ℕ} (px : x.Prime) (h : 3 < x) : 2 ∣ sigmaPE x 1 := by
  change 2 ∣ 1 + x^1
  rw [pow_one]
  obtain ⟨a,ha⟩ := px.odd_of_ne_two (by omega)
  exact ⟨a+1, by omega⟩

private lemma fourPowers {a p q r z i j k : ℕ}
    (pa : a.Prime) (pp : p.Prime) (pq : q.Prime) (pr : r.Prime)
    (ha : 3 < a) (hp : 3 < p) (hq : 3 < q) (hr : 3 < r)
    (hz : 1 ≤ z) (hi : 1 ≤ i) (hj : 1 ≤ j) (hk : 1 ≤ k) (sum : z+i+j+k ≤ 5) :
    8 ∣ sigmaPE a z * sigmaPE p i * sigmaPE q j * sigmaPE r k := by
  have ea := twice pa ha
  have ep := twice pp hp
  have eq := twice pq hq
  have er := twice pr hr
  have rows : (i = 1 ∧ j = 1 ∧ k = 1) ∨ (z = 1 ∧ j = 1 ∧ k = 1) ∨
      (z = 1 ∧ i = 1 ∧ k = 1) ∨ (z = 1 ∧ i = 1 ∧ j = 1) := by omega
  rcases rows with ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩
  · exact Nat.mul_dvd_mul (Nat.mul_dvd_mul (dvd_mul_of_dvd_right ep _) eq) er
  · exact Nat.mul_dvd_mul (Nat.mul_dvd_mul (dvd_mul_of_dvd_left ea _) eq) er
  · exact Nat.mul_dvd_mul (dvd_mul_of_dvd_left (Nat.mul_dvd_mul ea ep) _) er
  · exact dvd_mul_of_dvd_left (Nat.mul_dvd_mul (Nat.mul_dvd_mul ea ep) eq) _

private def leftP (g a p q r y z i j k : ℕ) := g^y*a^z*p^i*q^j*r^k
private def leftQ (g a p q r y z i j k : ℕ) :=
  sigmaPE g y * sigmaPE a z * sigmaPE p i * sigmaPE q j * sigmaPE r k

set_option maxHeartbeats 550000 in
private lemma divisorTest {f g a p q r y z i j k : ℕ}
    (pg : g.Prime) (pa : a.Prime) (pp : p.Prime) (pq : q.Prime) (pr : r.Prime)
    (hf : 53 ≤ f) (hg : f+2 ≤ g) (ha : g+2 ≤ a) (hp : a+2 ≤ p)
    (hq : p+2 ≤ q) (hr : q+2 ≤ r)
    (hy : 1 ≤ y) (hz : 1 ≤ z) (hi : 1 ≤ i) (hj : 1 ≤ j) (hk : 1 ≤ k)
    (sum : y+z+i+j+k ≤ 6)
    (cap : 378225*53^2*leftP g a p q r y z i j k < 10^21) :
    let P := leftP g a p q r y z i j k
    let Q := leftQ g a p q r y z i j k
    g^5 ≤ P ∧ g < 265 ∧ ¬ 3 ∣ P ∧ 16 ∣ Q ∧
      ∃ t ∈ primes, f < t ∧ t ∣ P ∧ (t+1)*8 ∣ Q := by
  intro P Q
  have gg := grows (by omega : 0 < g) hy
  have aa := grows (by omega : 0 < a) hz
  have pp' := grows (by omega : 0 < p) hi
  have qq := grows (by omega : 0 < q) hj
  have rr := grows (by omega : 0 < r) hk
  have g5 : g^5 ≤ P := by
    rw [show g^5 = g*g*g*g*g by ring]
    exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
      gg (by omega)) (by omega)) (by omega)) (by omega)
  have gmax : g < 265 := by
    by_contra! h
    apply not_le_of_gt cap
    exact le_trans (by decide : 10^21 ≤ 378225*53^2*265^5)
      (Nat.mul_le_mul_left _ ((Nat.pow_le_pow_left h 5).trans g5))
  have t3 : Nat.Prime 3 := by decide
  have nz : ¬ 3 ∣ P := ndvd_mul2 t3 (ndvd_mul2 t3 (ndvd_mul2 t3 (ndvd_mul2 t3
    (ndvd_pow t3 pg (by omega)) (ndvd_pow t3 pa (by omega))) (ndvd_pow t3 pp (by omega)))
    (ndvd_pow t3 pq (by omega))) (ndvd_pow t3 pr (by omega))
  refine ⟨g5,gmax,nz,?_⟩
  have one (t : ℕ) : sigmaPE t 1 = t+1 := by
    change 1 + t^1 = t+1
    rw [pow_one,Nat.add_comm]
  have split : Q = sigmaPE g y * (sigmaPE a z * sigmaPE p i * sigmaPE q j * sigmaPE r k) := by
    unfold Q leftQ
    simp only [Nat.mul_assoc]
  by_cases h : y = 1
  · have tail := fourPowers pa pp pq pr (by omega) (by omega) (by omega) (by omega)
      hz hi hj hk (by omega)
    have div : g ∣ P := dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
      (dvd_mul_of_dvd_left (dvd_pow_self _ (by omega)) _) _) _) _
    rw [split,h]
    refine ⟨Nat.mul_dvd_mul (twice pg (by omega)) tail,
      g,inPrimes pg (by omega) gmax,by omega,div,?_⟩
    rw [one]
    exact Nat.mul_dvd_mul (dvd_refl _) tail
  · have amax : a < 265 := by
      by_contra! bad
      have m : 53^2 ≤ g^y := (Nat.pow_le_pow_left (by omega : 53 ≤ g) _).trans
        (Nat.pow_le_pow_right (by omega) (by omega))
      have hP : 53^2*265*265*265*265 ≤ P :=
        Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
          m (by omega)) (by omega)) (by omega)) (by omega)
      exact (not_le_of_gt cap) (le_trans (by decide :
        10^21 ≤ 378225*53^2*(53^2*265*265*265*265)) (Nat.mul_le_mul_left _ hP))
    obtain ⟨rfl,rfl,rfl,rfl⟩ : z = 1 ∧ i = 1 ∧ j = 1 ∧ k = 1 := by omega
    have div : a ∣ P := dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
      (dvd_mul_of_dvd_right (dvd_pow_self _ (by decide)) _) _) _) _
    rw [split]
    have ea := twice pa (by omega)
    have ep := twice pp (by omega)
    have eq := twice pq (by omega)
    have er := twice pr (by omega)
    refine ⟨dvd_mul_of_dvd_right (Nat.mul_dvd_mul (Nat.mul_dvd_mul (Nat.mul_dvd_mul ea ep) eq) er) _,
      a,inPrimes pa (by omega) amax,by omega,div,?_⟩
    rw [show (a+1)*8 = sigmaPE a 1*2*2*2 by rw [one]; ring]
    exact dvd_mul_of_dvd_right (Nat.mul_dvd_mul (Nat.mul_dvd_mul
      (Nat.mul_dvd_mul (dvd_refl _) ep) eq) er) _

set_option maxHeartbeats 700000 in
private lemma finalTest {c f g a p q r u w x y z i j k d : ℕ}
    (pc : c.Prime) (pf : f.Prime) (pg : g.Prime) (pa : a.Prime)
    (pp : p.Prime) (pq : q.Prime) (pr : r.Prime)
    (hc : 53 ≤ c) (small : c < 110) (hf : c+2 ≤ f) (hg : f+2 ≤ g)
    (ha : g+2 ≤ a) (hp : a+2 ≤ p) (hq : p+2 ≤ q) (hr : q+2 ≤ r)
    (hu : u = 2 ∨ u = 4 ∨ u = 6) (hw : 1 ≤ w) (hx : 1 ≤ x) (hy : 1 ≤ y)
    (hz : 1 ≤ z) (hi : 1 ≤ i) (hj : 1 ≤ j) (hk : 1 ≤ k)
    (sum : w+x+y+z+i+j+k ≤ 8) (hd : d = 1 ∨ d = 11)
    (bound : value c f g a p q r u 2 w x y z i j k < 10^21)
    (eq : total c f g a p q r u 2 w x y z i j k =
      2*value c f g a p q r u 2 w x y z i j k + 2*d) : False := by
  let A := fixedN u w x c f
  let W := fixedS u w x c f
  let P := leftP g a p q r y z i j k
  let Q := leftQ g a p q r y z i j k
  have lowA : 378225*53^2 ≤ A := by
    have h : 378225 ≤ 9*5^u*41^2 := by rcases hu with rfl | rfl | rfl <;> decide
    rw [pow_two 53, ← Nat.mul_assoc]
    exact Nat.mul_le_mul (Nat.mul_le_mul h (hc.trans (grows (by omega) hw)))
      ((show 53 ≤ f by omega).trans (grows (by omega) hx))
  have hb : A*P < 10^21 := by
    simpa only [A,P,fixedN,leftP,value,Nat.mul_assoc] using bound
  have e : W*Q = 2*A*P+2*d := by
    simpa only [A,W,P,Q,fixedS,fixedN,leftP,leftQ,total,value,Nat.mul_assoc] using eq
  have cap : 378225*53^2*P < 10^21 := lt_of_le_of_lt (Nat.mul_le_mul_right _ lowA) hb
  obtain ⟨g5, upper, nz, even, t, mt, gt, div, step⟩ := divisorTest pg pa pp pq pr
    (by omega : 53 ≤ f) hg ha hp hq hr hy hz hi hj hk (by omega) cap
  have size : A*f^5 < 10^21 :=
    lt_of_le_of_lt (Nat.mul_le_mul_left _ ((Nat.pow_le_pow_left (by omega : f ≤ g) 5).trans g5)) hb
  have tab := lookup (inPrimes pc hc (by omega)) (inPrimes pf (by omega) (by omega))
    small (by omega) hu hw hx (by omega) hd size
  have hwpos : 0 < W := by
    by_contra! h
    rw [show W = 0 by omega, Nat.zero_mul] at e
    omega
  have apos : 0 < A := by omega
  exact reject tab apos hwpos hb e even nz mt gt div step

set_option maxHeartbeats 550000 in
private lemma exclude {c f g a p q r u v w x y z i j k : ℕ}
    (pc : c.Prime) (pf : f.Prime) (pg : g.Prime) (pa : a.Prime)
    (pp : p.Prime) (pq : q.Prime) (pr : r.Prime)
    (hc : 53 ≤ c) (small : c < 110) (hf : c+2 ≤ f) (hg : f+2 ≤ g)
    (ha : g+2 ≤ a) (hp : a+2 ≤ p) (hq : p+2 ≤ q) (hr : q+2 ≤ r)
    (hu : 2 ≤ u) (hv : 1 ≤ v) (hw : 1 ≤ w) (hx : 1 ≤ x) (hy : 1 ≤ y)
    (hz : 1 ≤ z) (hi : 1 ≤ i) (hj : 1 ≤ j) (hk : 1 ≤ k) (vm : v ≤ 3)
    (bound : value c f g a p q r u v w x y z i j k < 10^21)
    (hd3 : 3 ∣ value c f g a p q r u v w x y z i j k)
    (hab : 2 * value c f g a p q r u v w x y z i j k < total c f g a p q r u v w x y z i j k) :
    total c f g a p q r u v w x y z i j k - 2 * value c f g a p q r u v w x y z i j k ≠ 2 ∧
    total c f g a p q r u v w x y z i j k - 2 * value c f g a p q r u v w x y z i j k ≠ 22 := by
  by_contra! bad
  have h3 : ¬ 3 ∣ 13 * sigmaPE 5 u * sigmaPE 41 v := by
    intro h
    have h' : 3 ∣ total c f g a p q r u v w x y z i j k :=
      dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
        (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left h _) _) _) _) _) _) _
    omega
  have hv2 : v = 2 := by
    by_contra h
    apply h3
    apply dvd_mul_of_dvd_right
    rcases (show v = 1 ∨ v = 3 by omega) with rfl | rfl <;> decide
  subst v
  have hu6 : u ≤ 6 := by
    by_contra! h
    exact (not_le_of_gt (low hc hf hg ha hp hq hr bound h (le_refl _) hw hx hy hz hi hj hk))
      (by decide)
  have good : u = 2 ∨ u = 4 ∨ u = 6 := by
    by_contra! h
    apply h3
    rcases (show u = 3 ∨ u = 5 by omega) with rfl | rfl <;> decide
  have sum := tailBound hc hf hg ha hp hq hr hu (le_refl _) bound
  by_cases h : total c f g a p q r u 2 w x y z i j k - 2*value c f g a p q r u 2 w x y z i j k = 2
  · exact finalTest pc pf pg pa pp pq pr hc small hf hg ha hp hq hr good hw hx hy hz hi hj hk
      sum (Or.inl rfl) bound (by omega)
  · exact finalTest pc pf pg pa pp pq pr hc small hf hg ha hp hq hr good hw hx hy hz hi hj hk
      sum (Or.inr rfl) bound (by omega)

set_option maxHeartbeats 600000 in
theorem notWeird {c f g a p q r u v w x y z i j k : ℕ}
    (pw : c.Prime) (px : f.Prime) (py : g.Prime) (pa : a.Prime) (pp : p.Prime) (pq : q.Prime) (pr : r.Prime)
    (oc : Odd c) (ofx : Odd f) (og : Odd g) (oa : Odd a) (op : Odd p) (oq : Odd q) (orr : Odd r)
    (hc : 53 ≤ c) (hf : c+2 ≤ f) (hg : f+2 ≤ g) (ha : g+2 ≤ a) (hp : a+2 ≤ p) (hq : p+2 ≤ q) (hr : q+2 ≤ r)
    (hu : 2 ≤ u) (hv : 1 ≤ v) (hw : 1 ≤ w) (hx : 1 ≤ x) (hy : 1 ≤ y)
    (hz : 1 ≤ z) (hi : 1 ≤ i) (hj : 1 ≤ j) (hk : 1 ≤ k)
    (bound : value c f g a p q r u v w x y z i j k < 10^21)
    (weird : (value c f g a p q r u v w x y z i j k).Weird) : False := by
  have pu : Nat.Prime 5 := by decide
  have pv : Nat.Prime 41 := by decide
  have hnv : ¬ 41 ∣ 9 * 5^u :=
    ndvd_mul2 pv (by decide) (ndvd_pow pv pu (by decide))
  have hnw : ¬ c ∣ 9 * 5^u * 41^v := by
    have hd : ¬ c ∣ 9 := fun h => by have := Nat.le_of_dvd (by decide : 0 < 9) h; omega
    exact ndvd_mul2 pw (ndvd_mul2 pw hd (ndvd_pow pw pu (by omega))) (ndvd_pow pw pv (by omega))
  have init {b : ℕ} (pb : b.Prime) (hb : c < b) : ¬ b ∣ 9 * 5^u * 41^v * c^w := by
    have hd : ¬ b ∣ 9 := fun h => by have := Nat.le_of_dvd (by decide : 0 < 9) h; omega
    exact ndvd_mul2 pb (ndvd_mul2 pb (ndvd_mul2 pb hd (ndvd_pow pb pu (by omega)))
      (ndvd_pow pb pv (by omega))) (ndvd_pow pb pw (by omega))
  have hnx := init px (by omega)
  have hbase {b : ℕ} (pb : b.Prime) (hb : f < b) :
      ¬ b ∣ 9 * 5^u * 41^v * c^w * f^x :=
    ndvd_mul2 pb (init pb (by omega)) (ndvd_pow pb px (by omega))
  have hny := hbase py (by omega)
  have hna : ¬ a ∣ 9 * 5^u * 41^v * c^w * f^x * g^y :=
    ndvd_mul2 pa (hbase pa (by omega)) (ndvd_pow pa py (by omega))
  have hnew {b : ℕ} (pb : b.Prime) (hb : 53 ≤ b) (hab : a < b) :
      ¬ b ∣ 9 * 5^u * 41^v * c^w * f^x * g^y * a^z :=
    ndvd_mul2 pb (ndvd_mul2 pb (hbase pb (by omega)) (ndvd_pow pb py (by omega)))
      (ndvd_pow pb pa (by omega))
  have hnp := hnew pp (by omega) (by omega)
  have hnq : ¬ q ∣ 9 * 5^u * 41^v * c^w * f^x * g^y * a^z * p^i :=
    ndvd_mul2 pq (hnew pq (by omega) (by omega)) (ndvd_pow pq pp (by omega))
  have hnr : ¬ r ∣ 9 * 5^u * 41^v * c^w * f^x * g^y * a^z * p^i * q^j :=
    ndvd_mul2 pr (ndvd_mul2 pr (hnew pr (by omega) (by omega))
      (ndvd_pow pr pp (by omega))) (ndvd_pow pr pq (by omega))
  let n := value c f g a p q r u v w x y z i j k
  let t := total c f g a p q r u v w x y z i j k
  have hsig : ∑ d ∈ n.divisors, d = t := by
    unfold n t value total
    rw [sig_mul_pow pr hnr, sig_mul_pow pq hnq, sig_mul_pow pp hnp, sig_mul_pow pa hna,
      sig_mul_pow py hny, sig_mul_pow px hnx, sig_mul_pow pw hnw, sig_mul_pow pv hnv,
      sig_mul_pow pu (by decide), show ∑ d ∈ (9 : ℕ).divisors, d = 13 by decide]
  have hco := pw.pos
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
  have small := firstSmall hf hg ha hp hq hr hab
  obtain ⟨umax, vmax, -, h1, h2, cw, cx, cy, ca, cp, cq, cr⟩ :=
    sizes hc small hf hg ha hp hq hr hu hv hw hx hy hz hi hj hk bound
  have hpay : Paid n (t-2*n) := by
    by_cases hgap : t - 2*n < 40
    · have hd : 225 ∣ n := divStart hu
      have hd3 : 3 ∣ n := dvd_trans (by decide) hd
      have hs4 : 4 ∣ t := totalDiv oc ofx og op oq orr h1 h2
      have hodd : Odd n := by
        unfold n value
        exact (((((((((show Odd (9 : ℕ) by decide).mul (show Odd (5 : ℕ) by decide).pow).mul
          (show Odd (41 : ℕ) by decide).pow).mul oc.pow).mul
          ofx.pow).mul og.pow).mul
          oa.pow).mul op.pow).mul oq.pow).mul orr.pow
      rw [Nat.odd_iff] at hodd
      have hex : t - 2*n ≠ 2 ∧ t - 2*n ≠ 22 := by
        exact exclude pw px py pa pp pq pr hc small hf hg ha hp hq hr hu hv hw hx hy hz hi hj hk vmax bound hd3 hab
      exact tiny hd hn hgap (by omega) hex
    · have h0 := coreFull hu umax hv vmax
      have hb := extend (by positivity) pw hnw cw h0 w
      have hcx := extend (by positivity) px hnx cx hb x
      have hd := extend (by positivity) py hny cy hcx y
      have he := extend (by positivity) pa hna ca hd z
      have hnext := extend (by positivity) pp hnp cp he i
      have hlast := extend (by positivity) pq hnq cq hnext j
      exact extend (by positivity) pr hnr cr hlast k (t-2*n) (by omega)
        (excess hc hf hg ha hp hq hr u v w x y z i j k)
  obtain ⟨s, hs, he⟩ := hpay
  exact weird.2 (pseudoperfect_of_complement hn (by rw [hsig]; exact hab) hs (by rw [hsig]; exact he))

end SevenAfterFortyOne

theorem OMA.solution : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H4_R1_H1_R3_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.H2 := by
  unfold OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H4_R1_H1_R3_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.H2
  intro closes
  constructor
  · intro xs ys hm _
    obtain ⟨hx, hy, hlen⟩ := hm
    rcases xs with _ | ⟨⟨m,b⟩, _ | ⟨⟨d,u⟩, _ | ⟨⟨e,v⟩, _ | ⟨s,ss⟩⟩⟩⟩ <;> simp at hx
    obtain ⟨⟨-, rfl, -, hb⟩, ⟨-, rfl, hu⟩, ⟨-, rfl, hv⟩⟩ := hx
    subst b
    rcases ys with _ | ⟨⟨c,w⟩, _ | ⟨⟨f,x⟩, _ | ⟨⟨g,y⟩, _ | ⟨⟨a,z⟩, _ | ⟨⟨p,i⟩, _ | ⟨⟨q,j⟩, _ | ⟨⟨r,k⟩, _ | ⟨s,ss⟩⟩⟩⟩⟩⟩⟩⟩ <;> simp at hlen
    simp only [List.foldr_cons, List.foldr_nil] at hy
    obtain ⟨hc, -, pc, oc, hw, ⟨hf, -, pf, ofx, hx', ⟨hg, -, pg, og, hy', ⟨ha, -, pa, oa, hz,
          ⟨hp, -, pp, op, hi, ⟨hq, -, pq, oq, hj, ⟨hr, -, pr, orr, hk, -⟩⟩⟩⟩⟩⟩⟩ := hy
    suffices h : ∀ N : ℕ, N = SevenAfterFortyOne.value c f g a p q r u v w x y z i j k →
        N < 10^21 → N.Weird → (∀ d ∈ N.properDivisors, d.Deficient) → False by
      exact h _ (by simp only [SevenAfterFortyOne.value, List.cons_append, List.nil_append,
        List.map_cons, List.map_nil, List.prod_cons, List.prod_nil]; ring)
    rintro N rfl hN hweird _
    exact SevenAfterFortyOne.notWeird pc pf pg pa pp pq pr oc ofx og oa op oq orr
      (by omega) (by omega) hg ha hp hq hr hu hv hw hx' hy' hz hi hj hk hN hweird
  · intro xs ys hm _
    obtain ⟨hx, hy, hlen⟩ := hm
    rcases xs with _ | ⟨⟨m,b⟩, _ | ⟨⟨d,u⟩, _ | ⟨⟨e,v⟩, _ | ⟨⟨c,w⟩, _ | ⟨s,ss⟩⟩⟩⟩⟩ <;> simp at hx
    obtain ⟨⟨-, rfl, -, hb⟩, ⟨-, rfl, hu⟩, ⟨-, rfl, hv⟩, ⟨-, rfl, hw⟩⟩ := hx
    subst b
    rcases ys with _ | ⟨⟨f,x⟩, _ | ⟨⟨g,y⟩, _ | ⟨⟨a,z⟩, _ | ⟨⟨p,i⟩, _ | ⟨⟨q,j⟩, _ | ⟨⟨r,k⟩, _ | ⟨s,ss⟩⟩⟩⟩⟩⟩⟩ <;> simp at hlen
    simp only [List.foldr_cons, List.foldr_nil] at hy
    obtain ⟨hf, -, pf, ofx, hx', ⟨hg, -, pg, og, hy', ⟨ha, -, pa, oa, hz,
          ⟨hp, -, pp, op, hi, ⟨hq, -, pq, oq, hj, ⟨hr, -, pr, orr, hk, -⟩⟩⟩⟩⟩⟩ := hy
    suffices h : ∀ N : ℕ, N = SevenAfterFortyOne.value 53 f g a p q r u v w x y z i j k →
        N < 10^21 → N.Weird → (∀ d ∈ N.properDivisors, d.Deficient) → False by
      exact h _ (by simp only [SevenAfterFortyOne.value, List.cons_append, List.nil_append,
        List.map_cons, List.map_nil, List.prod_cons, List.prod_nil]; ring)
    rintro N rfl hN hweird _
    exact SevenAfterFortyOne.notWeird (by decide) pf pg pa pp pq pr (by decide) ofx og oa op oq orr
      (by omega) (by omega) hg ha hp hq hr hu hv hw hx' hy' hz hi hj hk hN hweird
